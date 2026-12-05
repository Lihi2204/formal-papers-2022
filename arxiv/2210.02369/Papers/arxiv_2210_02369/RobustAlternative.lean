module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Flores-Bazán, Y. García, A. Pérez, "On a
   class of robust nonconvex quadratic optimization problems", arXiv:2210.02369 (v1),
   https://arxiv.org/abs/2210.02369. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.YakubovichSLemma
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Robust Nonconvex Quadratic Problem Formulation and Theorem of the Alternative

This module formalizes the two-sided robust nonconvex quadratic optimization framework and the
robust theorem of the alternative from Sections 1 and 3.1 of Flores-Bazán, García, and Pérez
(`arXiv:2210.02369v1`) under standard Lean axioms:

1. **Canonical quadratic problem data and homogenization**:
   the inhomogeneous quadratic objective `quadObj`, general and uncertain quadratic constraints
   `quadConstraint` and `paramConstraint`, box-product data uncertainty set `uncertaintySet`,
   robust feasibility (`IsRobustFeasible`, `robustFeasibleSet`), global robust optimality
   (`IsRobustOptimal`), strict two-sided Slater regularity (`HasTwoSidedSlater`), and symmetric
   `(Fin n ⊕ Unit)` homogenized block matrices `homogObjMatrix`, `homogBoundMatrix`,
   `homogPerturbMatrix`, and `homogCornerMatrix`.
2. **Epigraphical quadratic image sets and convexity transfer**:
   the open positive orthant `posOrthant`, interval quadratic extrema `intervalQuadMax` and
   `intervalQuadMin` with endpoint attainment on `[μ₁, μ₂]`, the five-dimensional epigraphical
   set `omegaW` ($\Omega_W$) and nine-dimensional corner image set `omegaMu` ($\Omega_\mu$), and
   the convexity implication `convex_omegaW_of_convex_omegaMu` via linear preimage.
3. **Conic separation and global quadratic nonnegativity**:
   Hahn--Banach separation from `Set.range Φ + posOrthant k`
   (`exists_nonneg_sep_of_zero_notMem_add_posOrthant`) and the exact characterization of global
   quadratic nonnegativity (`quad_nonneg_forall_iff_posSemidef_and_stationary` and
   `quad_nonneg_forall_and_nonpos_at_iff`) on arbitrary possibly singular symmetric matrices via
   orthogonal complements in `EuclideanSpace ℝ (Fin n)`.
4. **Two-sided robust theorem of the alternative**:
   `robust_alternative` and `robust_alternative_iff_not`, proved via homogenization, separation
   on `omegaW`, and Dines's joint-range convexity theorem (`Matrix.convex_image_quadFormPair`).
   Omitting the unused scalar hypothesis `α < β` from the theorem signature strictly generalizes
   Theorem 3 of the source paper. We also establish the repaired semidefinite and stationary-point
   reformulation `repaired_twoSidedLagrangian_nonneg_iff`.

## Main declarations

- `Papers.arxiv_2210_02369.quadObj`, `Papers.arxiv_2210_02369.quadConstraint`,
  `Papers.arxiv_2210_02369.paramConstraint`, `Papers.arxiv_2210_02369.uncertaintySet`:
  quadratic objective, constraint functional, and product interval uncertainty set.
- `Papers.arxiv_2210_02369.IsRobustFeasible`, `Papers.arxiv_2210_02369.robustFeasibleSet`,
  `Papers.arxiv_2210_02369.IsRobustOptimal`, `Papers.arxiv_2210_02369.HasTwoSidedSlater`:
  two-sided robust feasibility, feasible set, optimality, and Slater condition.
- `Papers.arxiv_2210_02369.homogObjMatrix`, `Papers.arxiv_2210_02369.homogBoundMatrix`,
  `Papers.arxiv_2210_02369.homogPerturbMatrix`, `Papers.arxiv_2210_02369.homogCornerMatrix`:
  symmetric `(Fin n ⊕ Unit)` homogenized block matrices.
- `Papers.arxiv_2210_02369.posOrthant`, `Papers.arxiv_2210_02369.intervalQuadMax`,
  `Papers.arxiv_2210_02369.intervalQuadMin`, `Papers.arxiv_2210_02369.omegaWMap`,
  `Papers.arxiv_2210_02369.omegaW`, `Papers.arxiv_2210_02369.omegaMuMap`,
  `Papers.arxiv_2210_02369.omegaMu`,
  `Papers.arxiv_2210_02369.convex_omegaW_of_convex_omegaMu`: epigraphical image sets and
  convexity transfer from `omegaMu` to `omegaW`.
- `Papers.arxiv_2210_02369.exists_nonneg_sep_of_zero_notMem_add_posOrthant`,
  `Papers.arxiv_2210_02369.quad_nonneg_forall_iff_posSemidef_and_stationary`,
  `Papers.arxiv_2210_02369.quad_nonneg_forall_and_nonpos_at_iff`: reusable conic separation and
  quadratic nonnegativity characterizations.
- `Papers.arxiv_2210_02369.twoSidedLagrangian`,
  `Papers.arxiv_2210_02369.robust_alternative`,
  `Papers.arxiv_2210_02369.robust_alternative_iff_not`,
  `Papers.arxiv_2210_02369.repaired_twoSidedLagrangian_nonneg_iff`: two-sided robust theorem of
  the alternative and repaired stationary-point equivalence.

## Source correspondence

- Section 1, Problem `(1.1)` (`\label{prob:00}`, lines 118--123) and Section 3 (`f(x)`, line 253;
  Slater condition `(3.3)` `\label{eq3}`, lines 515--516): `quadObj`, `quadConstraint`,
  `paramConstraint`, `uncertaintySet`, `IsRobustFeasible`, `robustFeasibleSet`, `IsRobustOptimal`,
  `HasTwoSidedSlater`.
- Section 3.1, homogenized matrices `H_0`, `W(\delta, \lambda)`, `W_2`, and `H_{i, j_\lambda}`
  (lines 266--284 and 463--474): `homogObjMatrix`, `homogBoundMatrix`, `homogPerturbMatrix`,
  `homogCornerMatrix`.
- Section 3.1, sets `\Omega_W` and `\Omega_\mu` and cited Corollary 1 of `[fbp2022]`
  (lines 292--321): `omegaW`, `omegaMu`, `convex_omegaW_of_convex_omegaMu`.
- Section 3.1, Theorem 3 (`\label{teoralt}`, lines 328--340): `twoSidedLagrangian`,
  `robust_alternative`, `robust_alternative_iff_not`.
- Section 3.1, post-statement reformulation of Theorem 3 `(b)` (lines 341--346):
  `repaired_twoSidedLagrangian_nonneg_iff`.

## Formalization Notes

In `arXiv:2210.02369v1`, Section 3.1:
1. In the post-statement observation of Theorem 3 (lines 341--346), assertion `(b)` is stated to
   be equivalent to positive semidefiniteness of the Hessian together with the existence of
   `x_bar` solving `(λ₀ A + λ₁(B₁ + μ_β B₂) - λ₂(B₁ + μ_α B₂)) x_bar + λ₀ a + λ₁(b₁ + δ_β b₂) +
   λ₂(b₁ + δ_α b₂) = 0`. Two adjustments are required for equivalence with `(b)`: the linear
   `λ₂` term carries a minus sign `- λ₂(b₁ + δ_α b₂)` matching line 336, and the minimum value at
   the stationary point `x_bar` must be nonnegative (`0 ≤ twoSidedLagrangian ... x_bar`). This
   repaired equivalence is formalized in `repaired_twoSidedLagrangian_nonneg_iff`.
2. Within the proof of Theorem 3, the displayed quadratic forms in Step 2--3 (lines 443--460 and
   479--486) write `β`-subscripts `W_{1_β}, W_{2_β}` (`H_{2,1_β}, H_{2,2_β}, H_{1,1_β},
   H_{1,2_β}`) on the `λ₃, λ₄` terms instead of the `α`-subscripts `W_{1_α}, W_{2_α}`
   (`H_{2,1_α}, H_{2,2_α}, H_{1,1_α}, H_{1,2_α}`) introduced on lines 469--474, and line 493
   writes `λ₃ δ₂ + λ₄ δ₁` in place of `λ₃ δ₁ + λ₄ δ₂` (with zero-denominator guards when
   `λ₁ + λ₂ = 0` or `λ₃ + λ₄ = 0`). The proof of `robust_alternative` uses the exact `α`-matrices
   and guarded convex combinations so that Theorem 3 `(a)` vs. `(b)` holds as stated.
-/

public section

noncomputable section

open Set
open scoped Matrix Pointwise InnerProductSpace

namespace Papers.arxiv_2210_02369

/-! ### Canonical Quadratic Problem Definitions and Homogenization -/

section ProblemDefinitions

variable {n : ℕ}

/-- The inhomogeneous quadratic objective function `(1 / 2) * (x ⬝ᵥ A *ᵥ x) + a ⬝ᵥ x`. -/
def quadObj (A : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ A *ᵥ x) + a ⬝ᵥ x

/-- Definitional expansion of `quadObj`. -/
lemma quadObj_def (A : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) :
    quadObj A a = fun x ↦ (1 / 2 : ℝ) * (x ⬝ᵥ A *ᵥ x) + a ⬝ᵥ x := by rfl

/-- Pointwise evaluation formula for `quadObj`. -/
@[simp, grind =]
lemma quadObj_apply (A : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (x : Fin n → ℝ) :
    quadObj A a x = (1 / 2 : ℝ) * (x ⬝ᵥ A *ᵥ x) + a ⬝ᵥ x := by rfl

/-- Evaluating `quadObj` at `0` yields `0`. -/
lemma quadObj_zero (A : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) : quadObj A a 0 = 0 := by
  simp

/-- The inhomogeneous quadratic constraint `(1 / 2) * (x ⬝ᵥ B *ᵥ x) + b ⬝ᵥ x` for data `(B, b)`. -/
def quadConstraint (B : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ B *ᵥ x) + b ⬝ᵥ x

/-- Definitional expansion of `quadConstraint`. -/
lemma quadConstraint_def (B : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    quadConstraint B b = fun x ↦ (1 / 2 : ℝ) * (x ⬝ᵥ B *ᵥ x) + b ⬝ᵥ x := by rfl

/-- Pointwise evaluation formula for `quadConstraint`. -/
@[simp, grind =]
lemma quadConstraint_apply (B : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (x : Fin n → ℝ) :
    quadConstraint B b x = (1 / 2 : ℝ) * (x ⬝ᵥ B *ᵥ x) + b ⬝ᵥ x := by rfl

/-- Evaluating `quadConstraint` at `0` yields `0`. -/
lemma quadConstraint_zero (B : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    quadConstraint B b 0 = 0 := by simp

/-- The parametrized uncertain quadratic constraint
`(1 / 2) * (x ⬝ᵥ (B₁ + μ • B₂) *ᵥ x) + (b₁ + δ • b₂) ⬝ᵥ x`. -/
def paramConstraint (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ) (μ δ : ℝ)
    (x : Fin n → ℝ) : ℝ := (1 / 2 : ℝ) * (x ⬝ᵥ (B₁ + μ • B₂) *ᵥ x) + (b₁ + δ • b₂) ⬝ᵥ x

/-- Definitional expansion of `paramConstraint`. -/
lemma paramConstraint_def (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ) (μ δ : ℝ) :
    paramConstraint B₁ B₂ b₁ b₂ μ δ =
      fun x ↦ (1 / 2 : ℝ) * (x ⬝ᵥ (B₁ + μ • B₂) *ᵥ x) + (b₁ + δ • b₂) ⬝ᵥ x := by rfl

/-- Pointwise evaluation formula for `paramConstraint`. -/
@[simp, grind =]
lemma paramConstraint_apply (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ) (μ δ : ℝ)
    (x : Fin n → ℝ) : paramConstraint B₁ B₂ b₁ b₂ μ δ x =
      (1 / 2 : ℝ) * (x ⬝ᵥ (B₁ + μ • B₂) *ᵥ x) + (b₁ + δ • b₂) ⬝ᵥ x := by rfl

/-- Evaluating `paramConstraint` at `0` yields `0`. -/
lemma paramConstraint_zero (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ)
    (μ δ : ℝ) : paramConstraint B₁ B₂ b₁ b₂ μ δ 0 = 0 := by simp

/-- `paramConstraint` agrees with `quadConstraint` at `(B₁ + μ • B₂, b₁ + δ • b₂)`. -/
lemma paramConstraint_eq_quadConstraint (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ)
    (μ δ : ℝ) (x : Fin n → ℝ) :
    paramConstraint B₁ B₂ b₁ b₂ μ δ x = quadConstraint (B₁ + μ • B₂) (b₁ + δ • b₂) x := by rfl

/-- Affine expansion of `paramConstraint` with respect to the scalar parameters `μ` and `δ`. -/
lemma paramConstraint_expand (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ) (μ δ : ℝ)
    (x : Fin n → ℝ) : paramConstraint B₁ B₂ b₁ b₂ μ δ x =
      (1 / 2 : ℝ) * (x ⬝ᵥ B₁ *ᵥ x) + μ * ((1 / 2 : ℝ) * (x ⬝ᵥ B₂ *ᵥ x)) +
        b₁ ⬝ᵥ x + δ * (b₂ ⬝ᵥ x) := by
  simp only [paramConstraint_apply, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]; ring

/-- The product interval uncertainty set
`((fun μ ↦ B₁ + μ • B₂) '' [μ₁, μ₂]) ×ˢ ((fun δ ↦ b₁ + δ • b₂) '' [δ₁, δ₂])`. -/
def uncertaintySet (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ)
    (μ₁ μ₂ δ₁ δ₂ : ℝ) : Set (Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)) :=
  ((fun μ ↦ B₁ + μ • B₂) '' Set.Icc μ₁ μ₂) ×ˢ ((fun δ ↦ b₁ + δ • b₂) '' Set.Icc δ₁ δ₂)

/-- Definitional expansion of `uncertaintySet`. -/
lemma uncertaintySet_def (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ)
    (μ₁ μ₂ δ₁ δ₂ : ℝ) : uncertaintySet B₁ B₂ b₁ b₂ μ₁ μ₂ δ₁ δ₂ =
      ((fun μ ↦ B₁ + μ • B₂) '' Set.Icc μ₁ μ₂) ×ˢ
        ((fun δ ↦ b₁ + δ • b₂) '' Set.Icc δ₁ δ₂) := by rfl

/-- Membership characterization for `uncertaintySet`. -/
@[simp, grind =]
lemma mem_uncertaintySet_iff {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} {b₁ b₂ : Fin n → ℝ}
    {μ₁ μ₂ δ₁ δ₂ : ℝ} {p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)} :
    p ∈ uncertaintySet B₁ B₂ b₁ b₂ μ₁ μ₂ δ₁ δ₂ ↔
      (∃ μ ∈ Set.Icc μ₁ μ₂, B₁ + μ • B₂ = p.1) ∧ (∃ δ ∈ Set.Icc δ₁ δ₂, b₁ + δ • b₂ = p.2) := by
  simp [uncertaintySet]

/-- When `μ₁ ≤ μ₂` and `δ₁ ≤ δ₂`, `uncertaintySet` is nonempty. -/
lemma uncertaintySet_nonempty (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ)
    {μ₁ μ₂ δ₁ δ₂ : ℝ} (hμ : μ₁ ≤ μ₂) (hδ : δ₁ ≤ δ₂) :
    (uncertaintySet B₁ B₂ b₁ b₂ μ₁ μ₂ δ₁ δ₂).Nonempty :=
  ⟨(B₁ + μ₁ • B₂, b₁ + δ₁ • b₂),
    mem_uncertaintySet_iff.mpr ⟨⟨μ₁, ⟨le_rfl, hμ⟩, rfl⟩, ⟨δ₁, ⟨le_rfl, hδ⟩, rfl⟩⟩⟩

/-- Two-sided robust feasibility of `x : Fin n → ℝ`: for all `μ ∈ [μ₁, μ₂]` and `δ ∈ [δ₁, δ₂]`,
`α ≤ paramConstraint B₁ B₂ b₁ b₂ μ δ x ≤ β`. -/
def IsRobustFeasible (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ)
    (α β μ₁ μ₂ δ₁ δ₂ : ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ μ ∈ Set.Icc μ₁ μ₂, ∀ δ ∈ Set.Icc δ₁ δ₂,
    α ≤ paramConstraint B₁ B₂ b₁ b₂ μ δ x ∧ paramConstraint B₁ B₂ b₁ b₂ μ δ x ≤ β

/-- Definitional expansion of `IsRobustFeasible`. -/
lemma isRobustFeasible_def (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ)
    (α β μ₁ μ₂ δ₁ δ₂ : ℝ) (x : Fin n → ℝ) : IsRobustFeasible B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ x =
      (∀ μ ∈ Set.Icc μ₁ μ₂, ∀ δ ∈ Set.Icc δ₁ δ₂,
        α ≤ paramConstraint B₁ B₂ b₁ b₂ μ δ x ∧ paramConstraint B₁ B₂ b₁ b₂ μ δ x ≤ β) := by rfl

/-- Unfolding equivalence for `IsRobustFeasible`. -/
@[simp, grind =]
lemma isRobustFeasible_iff {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} {b₁ b₂ : Fin n → ℝ}
    {α β μ₁ μ₂ δ₁ δ₂ : ℝ} {x : Fin n → ℝ} : IsRobustFeasible B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ x ↔
      ∀ μ ∈ Set.Icc μ₁ μ₂, ∀ δ ∈ Set.Icc δ₁ δ₂,
        α ≤ paramConstraint B₁ B₂ b₁ b₂ μ δ x ∧ paramConstraint B₁ B₂ b₁ b₂ μ δ x ≤ β := by rfl

/-- Equivalence between parameter-wise two-sided robust feasibility and uniform satisfaction of
`α ≤ quadConstraint p.1 p.2 x ≤ β` over `uncertaintySet`. -/
theorem isRobustFeasible_iff_uncertaintySet (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ)
    (b₁ b₂ : Fin n → ℝ) (α β μ₁ μ₂ δ₁ δ₂ : ℝ) (x : Fin n → ℝ) :
    IsRobustFeasible B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ x ↔
      ∀ p ∈ uncertaintySet B₁ B₂ b₁ b₂ μ₁ μ₂ δ₁ δ₂,
        α ≤ quadConstraint p.1 p.2 x ∧ quadConstraint p.1 p.2 x ≤ β := by
  constructor
  · rintro h ⟨B, b⟩ hp
    rcases mem_uncertaintySet_iff.mp hp with ⟨⟨μ, hμ, rfl⟩, ⟨δ, hδ, rfl⟩⟩; exact h μ hμ δ hδ
  · intro h μ hμ δ hδ
    exact h (B₁ + μ • B₂, b₁ + δ • b₂) (mem_uncertaintySet_iff.mpr ⟨⟨μ, hμ, rfl⟩, ⟨δ, hδ, rfl⟩⟩)

/-- The set of two-sided robust feasible vectors `x : Fin n → ℝ`. -/
def robustFeasibleSet (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ)
    (α β μ₁ μ₂ δ₁ δ₂ : ℝ) : Set (Fin n → ℝ) := {x | IsRobustFeasible B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ x}

/-- Definitional expansion of `robustFeasibleSet`. -/
lemma robustFeasibleSet_def (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ)
    (α β μ₁ μ₂ δ₁ δ₂ : ℝ) : robustFeasibleSet B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ =
      {x | IsRobustFeasible B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ x} := by rfl

/-- Membership characterization for `robustFeasibleSet`. -/
@[simp, grind =]
lemma mem_robustFeasibleSet_iff {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} {b₁ b₂ : Fin n → ℝ}
    {α β μ₁ μ₂ δ₁ δ₂ : ℝ} {x : Fin n → ℝ} : x ∈ robustFeasibleSet B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ ↔
      IsRobustFeasible B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ x := by rfl

/-- Global robust optimality of `x_bar : Fin n → ℝ` for minimizing `quadObj A a` over all two-sided
robust feasible vectors. -/
def IsRobustOptimal (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (α β μ₁ μ₂ δ₁ δ₂ : ℝ) (x_bar : Fin n → ℝ) : Prop :=
  IsRobustFeasible B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ x_bar ∧
    ∀ x, IsRobustFeasible B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ x → quadObj A a x_bar ≤ quadObj A a x

/-- Definitional expansion of `IsRobustOptimal`. -/
lemma isRobustOptimal_def (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (α β μ₁ μ₂ δ₁ δ₂ : ℝ) (x_bar : Fin n → ℝ) :
    IsRobustOptimal A B₁ B₂ a b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ x_bar =
      (IsRobustFeasible B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ x_bar ∧
        ∀ x, IsRobustFeasible B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ x →
          quadObj A a x_bar ≤ quadObj A a x) := by rfl

/-- Unfolding equivalence for `IsRobustOptimal`. -/
@[simp, grind =]
lemma isRobustOptimal_iff {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} {a b₁ b₂ : Fin n → ℝ}
    {α β μ₁ μ₂ δ₁ δ₂ : ℝ} {x_bar : Fin n → ℝ} :
    IsRobustOptimal A B₁ B₂ a b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ x_bar ↔
      IsRobustFeasible B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ x_bar ∧
        ∀ x, IsRobustFeasible B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ x →
          quadObj A a x_bar ≤ quadObj A a x := by rfl

/-- Strict two-sided Slater regularity: there exists `x₀ : Fin n → ℝ` satisfying
`α < paramConstraint B₁ B₂ b₁ b₂ μ δ x₀ < β` for all `μ ∈ [μ₁, μ₂]` and `δ ∈ [δ₁, δ₂]`. -/
def HasTwoSidedSlater (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ)
    (α β μ₁ μ₂ δ₁ δ₂ : ℝ) : Prop :=
  ∃ x₀ : Fin n → ℝ, ∀ μ ∈ Set.Icc μ₁ μ₂, ∀ δ ∈ Set.Icc δ₁ δ₂,
    α < paramConstraint B₁ B₂ b₁ b₂ μ δ x₀ ∧ paramConstraint B₁ B₂ b₁ b₂ μ δ x₀ < β

/-- Definitional expansion of `HasTwoSidedSlater`. -/
lemma hasTwoSidedSlater_def (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ)
    (α β μ₁ μ₂ δ₁ δ₂ : ℝ) : HasTwoSidedSlater B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ =
      (∃ x₀ : Fin n → ℝ, ∀ μ ∈ Set.Icc μ₁ μ₂, ∀ δ ∈ Set.Icc δ₁ δ₂,
        α < paramConstraint B₁ B₂ b₁ b₂ μ δ x₀ ∧ paramConstraint B₁ B₂ b₁ b₂ μ δ x₀ < β) := by rfl

/-- Unfolding equivalence for `HasTwoSidedSlater`. -/
@[simp, grind =]
lemma hasTwoSidedSlater_iff {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} {b₁ b₂ : Fin n → ℝ}
    {α β μ₁ μ₂ δ₁ δ₂ : ℝ} : HasTwoSidedSlater B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ ↔
      ∃ x₀ : Fin n → ℝ, ∀ μ ∈ Set.Icc μ₁ μ₂, ∀ δ ∈ Set.Icc δ₁ δ₂,
        α < paramConstraint B₁ B₂ b₁ b₂ μ δ x₀ ∧ paramConstraint B₁ B₂ b₁ b₂ μ δ x₀ < β := by rfl

/-- Reformulation of `HasTwoSidedSlater` over `uncertaintySet`. -/
theorem hasTwoSidedSlater_iff_uncertaintySet (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ)
    (b₁ b₂ : Fin n → ℝ) (α β μ₁ μ₂ δ₁ δ₂ : ℝ) :
    HasTwoSidedSlater B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ ↔
      ∃ x₀ : Fin n → ℝ, ∀ p ∈ uncertaintySet B₁ B₂ b₁ b₂ μ₁ μ₂ δ₁ δ₂,
        α < quadConstraint p.1 p.2 x₀ ∧ quadConstraint p.1 p.2 x₀ < β := by
  refine exists_congr fun x₀ ↦ ⟨fun h ⟨B, b⟩ hp ↦ ?_, fun h μ hμ δ hδ ↦ ?_⟩
  · rcases mem_uncertaintySet_iff.mp hp with ⟨⟨μ, hμ, rfl⟩, ⟨δ, hδ, rfl⟩⟩
    exact h μ hμ δ hδ
  · exact h (B₁ + μ • B₂, b₁ + δ • b₂) (mem_uncertaintySet_iff.mpr ⟨⟨μ, hμ, rfl⟩, ⟨δ, hδ, rfl⟩⟩)

/-- Under nonempty parameter intervals `μ₁ ≤ μ₂` and `δ₁ ≤ δ₂`, `HasTwoSidedSlater` implies
`α < β`. -/
lemma HasTwoSidedSlater.lt_of_le {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} {b₁ b₂ : Fin n → ℝ}
    {α β μ₁ μ₂ δ₁ δ₂ : ℝ} (hS : HasTwoSidedSlater B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂)
    (hμ : μ₁ ≤ μ₂) (hδ : δ₁ ≤ δ₂) : α < β := by
  obtain ⟨x₀, hx₀⟩ := hS
  have h1 := hx₀ μ₁ ⟨le_rfl, hμ⟩ δ₁ ⟨le_rfl, hδ⟩
  exact lt_trans h1.1 h1.2

/-- The `(Fin n ⊕ Unit)` homogenized objective block matrix `Matrix.homogQuadMatrix A a (2 * γ)`.
-/
def homogObjMatrix (A : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (γ : ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.homogQuadMatrix A a (2 * γ)

/-- Definitional expansion of `homogObjMatrix`. -/
lemma homogObjMatrix_def (A : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (γ : ℝ) :
    homogObjMatrix A a γ = Matrix.homogQuadMatrix A a (2 * γ) := by rfl

/-- Symmetry of `homogObjMatrix` when `A` is symmetric. -/
theorem isSymm_homogObjMatrix {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (a : Fin n → ℝ)
    (γ : ℝ) : (homogObjMatrix A a γ).IsSymm :=
  hA.homogQuadMatrix a (2 * γ)

/-- Quadratic evaluation of `homogObjMatrix` at a homogenized vector `x ⊕ᵥ fun _ ↦ t`. -/
theorem half_sumElim_dotProduct_homogObjMatrix_mulVec (A : Matrix (Fin n) (Fin n) ℝ)
    (a : Fin n → ℝ) (γ : ℝ) (x : Fin n → ℝ) (t : ℝ) :
    (1 / 2 : ℝ) *
        ((x ⊕ᵥ fun _ : Unit ↦ t) ⬝ᵥ homogObjMatrix A a γ *ᵥ (x ⊕ᵥ fun _ : Unit ↦ t)) =
      (1 / 2 : ℝ) * (x ⬝ᵥ A *ᵥ x) + t * (a ⬝ᵥ x) + γ * t ^ 2 := by
  rw [homogObjMatrix_def, Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec]
  ring

/-- Evaluating `(1 / 2)` times the quadratic form of `homogObjMatrix A a γ` at `x ⊕ᵥ fun _ ↦ 1`
recovers `quadObj A a x + γ`. -/
theorem half_sumElim_one_dotProduct_homogObjMatrix_mulVec (A : Matrix (Fin n) (Fin n) ℝ)
    (a : Fin n → ℝ) (γ : ℝ) (x : Fin n → ℝ) :
    (1 / 2 : ℝ) *
        ((x ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ homogObjMatrix A a γ *ᵥ
          (x ⊕ᵥ fun _ : Unit ↦ (1 : ℝ))) =
      quadObj A a x + γ := by
  rw [half_sumElim_dotProduct_homogObjMatrix_mulVec, quadObj_apply]
  ring

/-- Perspective scaling identity for `homogObjMatrix` when `t ≠ 0`. -/
theorem half_sumElim_dotProduct_homogObjMatrix_mulVec_eq_sq_mul (A : Matrix (Fin n) (Fin n) ℝ)
    (a : Fin n → ℝ) (γ : ℝ) (x : Fin n → ℝ) {t : ℝ} (ht : t ≠ 0) :
    (1 / 2 : ℝ) *
        ((x ⊕ᵥ fun _ : Unit ↦ t) ⬝ᵥ homogObjMatrix A a γ *ᵥ (x ⊕ᵥ fun _ : Unit ↦ t)) =
      t ^ 2 * (quadObj A a (t⁻¹ • x) + γ) := by
  rw [homogObjMatrix_def, Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec_eq_sq_mul A a (2 * γ)
    x ht, Matrix.inhomogQuad_apply, quadObj_apply]
  ring

/-- The `(Fin n ⊕ Unit)` homogenized nominal constraint block matrix
`Matrix.homogQuadMatrix B₁ (b₁ + δ • b₂) (-2 * lam)`. -/
def homogBoundMatrix (B₁ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ) (δ lam : ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.homogQuadMatrix B₁ (b₁ + δ • b₂) (-2 * lam)

/-- Definitional expansion of `homogBoundMatrix`. -/
lemma homogBoundMatrix_def (B₁ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ) (δ lam : ℝ) :
    homogBoundMatrix B₁ b₁ b₂ δ lam = Matrix.homogQuadMatrix B₁ (b₁ + δ • b₂) (-2 * lam) := by rfl

/-- Symmetry of `homogBoundMatrix` when `B₁` is symmetric. -/
theorem isSymm_homogBoundMatrix {B₁ : Matrix (Fin n) (Fin n) ℝ} (hB₁ : B₁.IsSymm)
    (b₁ b₂ : Fin n → ℝ) (δ lam : ℝ) : (homogBoundMatrix B₁ b₁ b₂ δ lam).IsSymm :=
  hB₁.homogQuadMatrix (b₁ + δ • b₂) (-2 * lam)

/-- The `(Fin n ⊕ Unit)` homogenized quadratic perturbation block matrix
`Matrix.homogQuadMatrix B₂ 0 0`. -/
def homogPerturbMatrix (B₂ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.homogQuadMatrix B₂ 0 0

/-- Definitional expansion of `homogPerturbMatrix`. -/
lemma homogPerturbMatrix_def (B₂ : Matrix (Fin n) (Fin n) ℝ) :
    homogPerturbMatrix B₂ = Matrix.homogQuadMatrix B₂ 0 0 := by rfl

/-- Symmetry of `homogPerturbMatrix` when `B₂` is symmetric. -/
theorem isSymm_homogPerturbMatrix {B₂ : Matrix (Fin n) (Fin n) ℝ} (hB₂ : B₂.IsSymm) :
    (homogPerturbMatrix B₂).IsSymm :=
  hB₂.homogQuadMatrix 0 0

/-- Evaluating the quadratic form of `homogPerturbMatrix B₂` at `y : Fin n ⊕ Unit → ℝ` recovers
`(y ∘ Sum.inl) ⬝ᵥ B₂ *ᵥ (y ∘ Sum.inl)`. -/
@[simp, grind =]
theorem dotProduct_homogPerturbMatrix_mulVec (B₂ : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n ⊕ Unit → ℝ) :
    y ⬝ᵥ homogPerturbMatrix B₂ *ᵥ y = (y ∘ Sum.inl) ⬝ᵥ B₂ *ᵥ (y ∘ Sum.inl) := by
  have hy : y = (y ∘ Sum.inl) ⊕ᵥ fun _ : Unit ↦ y (Sum.inr ()) := by ext (i | ⟨⟩) <;> rfl
  conv_lhs => rw [hy]
  rw [homogPerturbMatrix_def, Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec]
  simp

/-- Evaluating the quadratic form of `homogPerturbMatrix B₂` at `x ⊕ᵥ fun _ ↦ t` recovers
`x ⬝ᵥ B₂ *ᵥ x`. -/
theorem sumElim_dotProduct_homogPerturbMatrix_mulVec (B₂ : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (t : ℝ) :
    (x ⊕ᵥ fun _ : Unit ↦ t) ⬝ᵥ homogPerturbMatrix B₂ *ᵥ (x ⊕ᵥ fun _ : Unit ↦ t) =
      x ⬝ᵥ B₂ *ᵥ x := by
  simp

/-- The `(Fin n ⊕ Unit)` homogenized uncertain constraint matrix
`homogBoundMatrix B₁ b₁ b₂ δ lam + μ • homogPerturbMatrix B₂`. -/
def homogCornerMatrix (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ) (μ δ lam : ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  homogBoundMatrix B₁ b₁ b₂ δ lam + μ • homogPerturbMatrix B₂

/-- Definitional expansion of `homogCornerMatrix`. -/
lemma homogCornerMatrix_def (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ)
    (μ δ lam : ℝ) :
    homogCornerMatrix B₁ B₂ b₁ b₂ μ δ lam =
      homogBoundMatrix B₁ b₁ b₂ δ lam + μ • homogPerturbMatrix B₂ := by rfl

/-- Representation of `homogCornerMatrix` as a single `Matrix.homogQuadMatrix`. -/
theorem homogCornerMatrix_eq_homogQuadMatrix (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ)
    (b₁ b₂ : Fin n → ℝ) (μ δ lam : ℝ) :
    homogCornerMatrix B₁ B₂ b₁ b₂ μ δ lam =
      Matrix.homogQuadMatrix (B₁ + μ • B₂) (b₁ + δ • b₂) (-2 * lam) := by
  rw [homogCornerMatrix_def, homogBoundMatrix_def, homogPerturbMatrix_def,
    ← Matrix.homogQuadMatrix_smul, ← Matrix.homogQuadMatrix_add]
  simp

/-- Symmetry of `homogCornerMatrix` when `B₁` and `B₂` are symmetric. -/
theorem isSymm_homogCornerMatrix {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} (hB₁ : B₁.IsSymm)
    (hB₂ : B₂.IsSymm) (b₁ b₂ : Fin n → ℝ) (μ δ lam : ℝ) :
    (homogCornerMatrix B₁ B₂ b₁ b₂ μ δ lam).IsSymm := by
  rw [homogCornerMatrix_eq_homogQuadMatrix]
  exact (hB₁.add (hB₂.smul μ)).homogQuadMatrix (b₁ + δ • b₂) (-2 * lam)

/-- Quadratic evaluation of `homogCornerMatrix` at `x ⊕ᵥ fun _ ↦ t`. -/
theorem half_sumElim_dotProduct_homogCornerMatrix_mulVec (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ)
    (b₁ b₂ : Fin n → ℝ) (μ δ lam : ℝ) (x : Fin n → ℝ) (t : ℝ) :
    (1 / 2 : ℝ) *
        ((x ⊕ᵥ fun _ : Unit ↦ t) ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ δ lam *ᵥ
          (x ⊕ᵥ fun _ : Unit ↦ t)) =
      (1 / 2 : ℝ) * (x ⬝ᵥ (B₁ + μ • B₂) *ᵥ x) + t * ((b₁ + δ • b₂) ⬝ᵥ x) - lam * t ^ 2 := by
  rw [homogCornerMatrix_eq_homogQuadMatrix, Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec]
  ring

/-- Evaluating `(1 / 2)` times the quadratic form of `homogCornerMatrix` at `x ⊕ᵥ fun _ ↦ 1`
recovers `paramConstraint B₁ B₂ b₁ b₂ μ δ x - lam`. -/
theorem half_sumElim_one_dotProduct_homogCornerMatrix_mulVec (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ)
    (b₁ b₂ : Fin n → ℝ) (μ δ lam : ℝ) (x : Fin n → ℝ) :
    (1 / 2 : ℝ) *
        ((x ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ δ lam *ᵥ
          (x ⊕ᵥ fun _ : Unit ↦ (1 : ℝ))) =
      paramConstraint B₁ B₂ b₁ b₂ μ δ x - lam := by
  rw [half_sumElim_dotProduct_homogCornerMatrix_mulVec, paramConstraint_apply]
  ring

/-- Perspective scaling identity for `homogCornerMatrix` when `t ≠ 0`. -/
theorem half_sumElim_dotProduct_homogCornerMatrix_mulVec_eq_sq_mul
    (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ) (μ δ lam : ℝ) (x : Fin n → ℝ)
    {t : ℝ} (ht : t ≠ 0) :
    (1 / 2 : ℝ) *
        ((x ⊕ᵥ fun _ : Unit ↦ t) ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ δ lam *ᵥ
          (x ⊕ᵥ fun _ : Unit ↦ t)) =
      t ^ 2 * (paramConstraint B₁ B₂ b₁ b₂ μ δ (t⁻¹ • x) - lam) := by
  rw [homogCornerMatrix_eq_homogQuadMatrix,
    Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec_eq_sq_mul _ _ _ x ht,
    Matrix.inhomogQuad_apply, paramConstraint_apply]
  ring

end ProblemDefinitions

/-! ### Positive Orthant, Interval Extrema, and Epigraphical Image Sets -/

section ImageSets

/-- The strict positive orthant `{z : Fin k → ℝ | ∀ i, 0 < z i}` ($\mathrm{int}\,\mathbb{R}_+^k$).
-/
def posOrthant (k : ℕ) : Set (Fin k → ℝ) := {z | ∀ i, 0 < z i}

/-- Definitional expansion of `posOrthant`. -/
lemma posOrthant_def (k : ℕ) : posOrthant k = {z | ∀ i, 0 < z i} := by rfl

/-- Membership characterization for `posOrthant`. -/
@[simp, grind =]
lemma mem_posOrthant_iff {k : ℕ} {z : Fin k → ℝ} : z ∈ posOrthant k ↔ ∀ i, 0 < z i := by rfl

/-- `posOrthant k` is nonempty, witnessed by the all-ones vector. -/
lemma posOrthant_nonempty (k : ℕ) : (posOrthant k).Nonempty := ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩

/-- The strict positive orthant `posOrthant k` is open in `Fin k → ℝ`. -/
theorem isOpen_posOrthant (k : ℕ) : IsOpen (posOrthant k) := by
  have heq : posOrthant k = ⋂ i : Fin k, {z : Fin k → ℝ | 0 < z i} := by ext z; simp [posOrthant]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)

/-- The strict positive orthant `posOrthant k` is convex over `ℝ`. -/
theorem convex_posOrthant (k : ℕ) : Convex ℝ (posOrthant k) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : 0 < z₁ i := hz₁ i
  have h2 : 0 < z₂ i := hz₂ i
  by_cases ha0 : a = 0
  · subst ha0; nlinarith
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    nlinarith

/-- Coordinatewise strict-dominance characterization of membership in
`Set.range Φ + posOrthant k`. -/
@[simp, grind =]
theorem mem_range_add_posOrthant_iff {Y : Type*} {k : ℕ} (Φ : Y → Fin k → ℝ) (z : Fin k → ℝ) :
    z ∈ Set.range Φ + posOrthant k ↔ ∃ y : Y, ∀ i : Fin k, Φ y i < z i := by
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, u, hu, rfl⟩
    exact ⟨y, fun i ↦ lt_add_of_pos_right (Φ y i) (hu i)⟩
  · rintro ⟨y, hy⟩
    refine ⟨Φ y, ⟨y, rfl⟩, z - Φ y, fun i ↦ sub_pos.mpr (hy i), add_sub_cancel _ _⟩

variable {n : ℕ}

/-- Supremum over `μ ∈ [μ₁, μ₂]` of `(1 / 2) * (y ⬝ᵥ (W + μ • W₂) *ᵥ y)`. -/
def intervalQuadMax (W W₂ : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) (μ₁ μ₂ : ℝ)
    (y : Fin n ⊕ Unit → ℝ) : ℝ :=
  sSup ((fun μ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (W + μ • W₂) *ᵥ y)) '' Set.Icc μ₁ μ₂)

/-- Definitional expansion of `intervalQuadMax`. -/
lemma intervalQuadMax_def (W W₂ : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) (μ₁ μ₂ : ℝ)
    (y : Fin n ⊕ Unit → ℝ) :
    intervalQuadMax W W₂ μ₁ μ₂ y =
      sSup ((fun μ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (W + μ • W₂) *ᵥ y)) '' Set.Icc μ₁ μ₂) := by rfl

/-- Infimum over `μ ∈ [μ₁, μ₂]` of `(1 / 2) * (y ⬝ᵥ (W + μ • W₂) *ᵥ y)`. -/
def intervalQuadMin (W W₂ : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) (μ₁ μ₂ : ℝ)
    (y : Fin n ⊕ Unit → ℝ) : ℝ :=
  sInf ((fun μ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (W + μ • W₂) *ᵥ y)) '' Set.Icc μ₁ μ₂)

/-- Definitional expansion of `intervalQuadMin`. -/
lemma intervalQuadMin_def (W W₂ : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) (μ₁ μ₂ : ℝ)
    (y : Fin n ⊕ Unit → ℝ) :
    intervalQuadMin W W₂ μ₁ μ₂ y =
      sInf ((fun μ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (W + μ • W₂) *ᵥ y)) '' Set.Icc μ₁ μ₂) := by rfl

private lemma affine_quad_expand (W W₂ : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) (μ : ℝ)
    (y : Fin n ⊕ Unit → ℝ) :
    (1 / 2 : ℝ) * (y ⬝ᵥ (W + μ • W₂) *ᵥ y) =
      (1 / 2 : ℝ) * (y ⬝ᵥ W *ᵥ y) + μ * ((1 / 2 : ℝ) * (y ⬝ᵥ W₂ *ᵥ y)) := by
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

/-- When `μ₁ ≤ μ₂`, `intervalQuadMax` is attained at one of the endpoints `μ₁` or `μ₂`. -/
theorem intervalQuadMax_eq_max (W W₂ : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) {μ₁ μ₂ : ℝ}
    (hμ : μ₁ ≤ μ₂) (y : Fin n ⊕ Unit → ℝ) :
    intervalQuadMax W W₂ μ₁ μ₂ y =
      max ((1 / 2 : ℝ) * (y ⬝ᵥ (W + μ₁ • W₂) *ᵥ y))
        ((1 / 2 : ℝ) * (y ⬝ᵥ (W + μ₂ • W₂) *ᵥ y)) := by
  let g : ℝ → ℝ := fun μ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (W + μ • W₂) *ᵥ y)
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · rcases max_choice (g μ₁) (g μ₂) with h1 | h2
    · exact h1 ▸ ⟨μ₁, ⟨le_rfl, hμ⟩, rfl⟩
    · exact h2 ▸ ⟨μ₂, ⟨hμ, le_rfl⟩, rfl⟩
  · rintro _ ⟨μ, ⟨h1, h2⟩, rfl⟩
    dsimp [g]
    rw [affine_quad_expand W W₂ μ y, affine_quad_expand W W₂ μ₁ y, affine_quad_expand W W₂ μ₂ y]
    by_cases hs : 0 ≤ (1 / 2 : ℝ) * (y ⬝ᵥ W₂ *ᵥ y)
    · exact le_max_of_le_right (by nlinarith)
    · exact le_max_of_le_left (by nlinarith)

/-- When `μ₁ ≤ μ₂`, `intervalQuadMin` is attained at one of the endpoints `μ₁` or `μ₂`. -/
theorem intervalQuadMin_eq_min (W W₂ : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) {μ₁ μ₂ : ℝ}
    (hμ : μ₁ ≤ μ₂) (y : Fin n ⊕ Unit → ℝ) :
    intervalQuadMin W W₂ μ₁ μ₂ y =
      min ((1 / 2 : ℝ) * (y ⬝ᵥ (W + μ₁ • W₂) *ᵥ y))
        ((1 / 2 : ℝ) * (y ⬝ᵥ (W + μ₂ • W₂) *ᵥ y)) := by
  let g : ℝ → ℝ := fun μ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (W + μ • W₂) *ᵥ y)
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · rcases min_choice (g μ₁) (g μ₂) with h1 | h2
    · exact h1 ▸ ⟨μ₁, ⟨le_rfl, hμ⟩, rfl⟩
    · exact h2 ▸ ⟨μ₂, ⟨hμ, le_rfl⟩, rfl⟩
  · rintro _ ⟨μ, ⟨h1, h2⟩, rfl⟩
    dsimp [g]
    rw [affine_quad_expand W W₂ μ y, affine_quad_expand W W₂ μ₁ y, affine_quad_expand W W₂ μ₂ y]
    by_cases hs : 0 ≤ (1 / 2 : ℝ) * (y ⬝ᵥ W₂ *ᵥ y)
    · exact min_le_of_left_le (by nlinarith)
    · exact min_le_of_right_le (by nlinarith)

/-- When `μ₁ ≤ μ₂`, `-intervalQuadMin` equals the maximum of the negated endpoint values. -/
theorem neg_intervalQuadMin_eq_max (W W₂ : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) {μ₁ μ₂ : ℝ}
    (hμ : μ₁ ≤ μ₂) (y : Fin n ⊕ Unit → ℝ) :
    -intervalQuadMin W W₂ μ₁ μ₂ y =
      max (-(1 / 2 : ℝ) * (y ⬝ᵥ (W + μ₁ • W₂) *ᵥ y))
        (-(1 / 2 : ℝ) * (y ⬝ᵥ (W + μ₂ • W₂) *ᵥ y)) := by
  rw [intervalQuadMin_eq_min W W₂ hμ y]
  rcases le_total ((1 / 2 : ℝ) * (y ⬝ᵥ (W + μ₁ • W₂) *ᵥ y))
      ((1 / 2 : ℝ) * (y ⬝ᵥ (W + μ₂ • W₂) *ᵥ y)) with hle | hle
  · rw [min_eq_left hle, max_eq_left (by linarith)]; ring
  · rw [min_eq_right hle, max_eq_right (by linarith)]; ring

/-- Upper bound by `intervalQuadMax` for any `μ ∈ [μ₁, μ₂]`. -/
lemma le_intervalQuadMax (W W₂ : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) {μ₁ μ₂ μ : ℝ}
    (hμ : μ ∈ Set.Icc μ₁ μ₂) (y : Fin n ⊕ Unit → ℝ) :
    (1 / 2 : ℝ) * (y ⬝ᵥ (W + μ • W₂) *ᵥ y) ≤ intervalQuadMax W W₂ μ₁ μ₂ y := by
  rw [intervalQuadMax_eq_max W W₂ (le_trans hμ.1 hμ.2) y, affine_quad_expand W W₂ μ y,
    affine_quad_expand W W₂ μ₁ y, affine_quad_expand W W₂ μ₂ y]
  by_cases hs : 0 ≤ (1 / 2 : ℝ) * (y ⬝ᵥ W₂ *ᵥ y)
  · exact le_max_of_le_right (by nlinarith [hμ.2])
  · exact le_max_of_le_left (by nlinarith [hμ.1])

/-- Lower bound by `intervalQuadMin` for any `μ ∈ [μ₁, μ₂]`. -/
lemma intervalQuadMin_le (W W₂ : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) {μ₁ μ₂ μ : ℝ}
    (hμ : μ ∈ Set.Icc μ₁ μ₂) (y : Fin n ⊕ Unit → ℝ) :
    intervalQuadMin W W₂ μ₁ μ₂ y ≤ (1 / 2 : ℝ) * (y ⬝ᵥ (W + μ • W₂) *ᵥ y) := by
  rw [intervalQuadMin_eq_min W W₂ (le_trans hμ.1 hμ.2) y, affine_quad_expand W W₂ μ y,
    affine_quad_expand W W₂ μ₁ y, affine_quad_expand W W₂ μ₂ y]
  by_cases hs : 0 ≤ (1 / 2 : ℝ) * (y ⬝ᵥ W₂ *ᵥ y)
  · exact min_le_of_left_le (by nlinarith [hμ.1])
  · exact min_le_of_right_le (by nlinarith [hμ.2])

/-- The five-component homogenized mapping sending `y : Fin n ⊕ Unit → ℝ` to the objective value
and the four interval worst-case constraint values at `δ₁, δ₂` and `α, β`. -/
def omegaWMap (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ α β μ₁ μ₂ δ₁ δ₂ : ℝ) (y : Fin n ⊕ Unit → ℝ) : Fin 5 → ℝ :=
  ![(1 / 2 : ℝ) * (y ⬝ᵥ homogObjMatrix A a γ *ᵥ y),
    intervalQuadMax (homogBoundMatrix B₁ b₁ b₂ δ₁ β) (homogPerturbMatrix B₂) μ₁ μ₂ y,
    intervalQuadMax (homogBoundMatrix B₁ b₁ b₂ δ₂ β) (homogPerturbMatrix B₂) μ₁ μ₂ y,
    -intervalQuadMin (homogBoundMatrix B₁ b₁ b₂ δ₁ α) (homogPerturbMatrix B₂) μ₁ μ₂ y,
    -intervalQuadMin (homogBoundMatrix B₁ b₁ b₂ δ₂ α) (homogPerturbMatrix B₂) μ₁ μ₂ y]

/-- Definitional expansion of `omegaWMap`. -/
lemma omegaWMap_def (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ α β μ₁ μ₂ δ₁ δ₂ : ℝ) :
    omegaWMap A B₁ B₂ a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂ = fun y ↦
      ![(1 / 2 : ℝ) * (y ⬝ᵥ homogObjMatrix A a γ *ᵥ y),
        intervalQuadMax (homogBoundMatrix B₁ b₁ b₂ δ₁ β) (homogPerturbMatrix B₂) μ₁ μ₂ y,
        intervalQuadMax (homogBoundMatrix B₁ b₁ b₂ δ₂ β) (homogPerturbMatrix B₂) μ₁ μ₂ y,
        -intervalQuadMin (homogBoundMatrix B₁ b₁ b₂ δ₁ α) (homogPerturbMatrix B₂) μ₁ μ₂ y,
        -intervalQuadMin (homogBoundMatrix B₁ b₁ b₂ δ₂ α) (homogPerturbMatrix B₂) μ₁ μ₂ y] := by rfl

/-- Pointwise evaluation formula for `omegaWMap`. -/
@[simp, grind =]
lemma omegaWMap_apply (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ α β μ₁ μ₂ δ₁ δ₂ : ℝ) (y : Fin n ⊕ Unit → ℝ) :
    omegaWMap A B₁ B₂ a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂ y =
      ![(1 / 2 : ℝ) * (y ⬝ᵥ homogObjMatrix A a γ *ᵥ y),
        intervalQuadMax (homogBoundMatrix B₁ b₁ b₂ δ₁ β) (homogPerturbMatrix B₂) μ₁ μ₂ y,
        intervalQuadMax (homogBoundMatrix B₁ b₁ b₂ δ₂ β) (homogPerturbMatrix B₂) μ₁ μ₂ y,
        -intervalQuadMin (homogBoundMatrix B₁ b₁ b₂ δ₁ α) (homogPerturbMatrix B₂) μ₁ μ₂ y,
        -intervalQuadMin (homogBoundMatrix B₁ b₁ b₂ δ₂ α) (homogPerturbMatrix B₂) μ₁ μ₂ y] := by rfl

/-- The five-dimensional epigraphical image set
`Set.range (omegaWMap A B₁ B₂ a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂) + posOrthant 5`. -/
def omegaW (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ α β μ₁ μ₂ δ₁ δ₂ : ℝ) : Set (Fin 5 → ℝ) :=
  Set.range (omegaWMap A B₁ B₂ a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂) + posOrthant 5

/-- Definitional expansion of `omegaW`. -/
lemma omegaW_def (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ α β μ₁ μ₂ δ₁ δ₂ : ℝ) :
    omegaW A B₁ B₂ a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂ =
      Set.range (omegaWMap A B₁ B₂ a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂) + posOrthant 5 := by rfl

/-- Membership characterization for `omegaW`. -/
@[simp, grind =]
lemma mem_omegaW_iff {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} {a b₁ b₂ : Fin n → ℝ}
    {γ α β μ₁ μ₂ δ₁ δ₂ : ℝ} {z : Fin 5 → ℝ} :
    z ∈ omegaW A B₁ B₂ a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂ ↔
      ∃ y : Fin n ⊕ Unit → ℝ,
        ∀ i : Fin 5, omegaWMap A B₁ B₂ a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂ y i < z i :=
  mem_range_add_posOrthant_iff _ z

/-- The nine-component homogenized quadratic mapping evaluating the objective and all eight corner
constraint matrices at `(μ₁, μ₂) × (δ₁, δ₂)` for `β` and `α`. -/
def omegaMuMap (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ α β μ₁ μ₂ δ₁ δ₂ : ℝ) (y : Fin n ⊕ Unit → ℝ) : Fin 9 → ℝ :=
  ![y ⬝ᵥ homogObjMatrix A a γ *ᵥ y,
    y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₁ β *ᵥ y,
    y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₂ β *ᵥ y,
    y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₁ β *ᵥ y,
    y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₂ β *ᵥ y,
    -(y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₁ α *ᵥ y),
    -(y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₂ α *ᵥ y),
    -(y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₁ α *ᵥ y),
    -(y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₂ α *ᵥ y)]

/-- Definitional expansion of `omegaMuMap`. -/
lemma omegaMuMap_def (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ α β μ₁ μ₂ δ₁ δ₂ : ℝ) :
    omegaMuMap A B₁ B₂ a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂ = fun y ↦
      ![y ⬝ᵥ homogObjMatrix A a γ *ᵥ y,
        y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₁ β *ᵥ y,
        y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₂ β *ᵥ y,
        y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₁ β *ᵥ y,
        y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₂ β *ᵥ y,
        -(y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₁ α *ᵥ y),
        -(y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₂ α *ᵥ y),
        -(y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₁ α *ᵥ y),
        -(y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₂ α *ᵥ y)] := by rfl

/-- Pointwise evaluation formula for `omegaMuMap`. -/
@[simp, grind =]
lemma omegaMuMap_apply (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ α β μ₁ μ₂ δ₁ δ₂ : ℝ) (y : Fin n ⊕ Unit → ℝ) :
    omegaMuMap A B₁ B₂ a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂ y =
      ![y ⬝ᵥ homogObjMatrix A a γ *ᵥ y,
        y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₁ β *ᵥ y,
        y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₂ β *ᵥ y,
        y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₁ β *ᵥ y,
        y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₂ β *ᵥ y,
        -(y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₁ α *ᵥ y),
        -(y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₂ α *ᵥ y),
        -(y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₁ α *ᵥ y),
        -(y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₂ α *ᵥ y)] := by rfl

/-- The nine-dimensional epigraphical corner quadratic image set
`Set.range (omegaMuMap A B₁ B₂ a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂) + posOrthant 9`. -/
def omegaMu (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ α β μ₁ μ₂ δ₁ δ₂ : ℝ) : Set (Fin 9 → ℝ) :=
  Set.range (omegaMuMap A B₁ B₂ a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂) + posOrthant 9

/-- Definitional expansion of `omegaMu`. -/
lemma omegaMu_def (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ α β μ₁ μ₂ δ₁ δ₂ : ℝ) : omegaMu A B₁ B₂ a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂ =
      Set.range (omegaMuMap A B₁ B₂ a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂) + posOrthant 9 := by rfl

/-- Membership characterization for `omegaMu`. -/
@[simp, grind =]
lemma mem_omegaMu_iff {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} {a b₁ b₂ : Fin n → ℝ}
    {γ α β μ₁ μ₂ δ₁ δ₂ : ℝ} {w : Fin 9 → ℝ} :
    w ∈ omegaMu A B₁ B₂ a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂ ↔
      ∃ y : Fin n ⊕ Unit → ℝ,
        ∀ j : Fin 9, omegaMuMap A B₁ B₂ a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂ y j < w j :=
  mem_range_add_posOrthant_iff _ w

private def omegaLiftLinear : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 9 → ℝ) where
  toFun z := (2 : ℝ) • ![z 0, z 1, z 2, z 1, z 2, z 3, z 4, z 3, z 4]
  map_add' z₁ z₂ := by ext j; fin_cases j <;> simp [mul_add]
  map_smul' r z := by ext j; fin_cases j <;> simp [mul_left_comm]

/-- **Convexity transfer from `omegaMu` to `omegaW`**: when `μ₁ ≤ μ₂`, convexity of the
nine-dimensional corner quadratic epigraph `omegaMu` implies convexity of the five-dimensional
worst-case epigraph `omegaW`. -/
theorem convex_omegaW_of_convex_omegaMu {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    {a b₁ b₂ : Fin n → ℝ} {γ α β μ₁ μ₂ δ₁ δ₂ : ℝ} (hμ : μ₁ ≤ μ₂)
    (hconv : Convex ℝ (omegaMu A B₁ B₂ a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂)) :
    Convex ℝ (omegaW A B₁ B₂ a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂) := by
  have hpre : omegaW A B₁ B₂ a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂ =
      omegaLiftLinear ⁻¹' omegaMu A B₁ B₂ a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂ := by
    ext z
    rw [mem_preimage, mem_omegaW_iff, mem_omegaMu_iff]
    refine exists_congr fun y ↦ ⟨fun hi j ↦ ?_, fun hj i ↦ ?_⟩
    · have h0 := hi 0; have h1 := hi 1; have h2 := hi 2; have h3 := hi 3; have h4 := hi 4
      change (1 / 2 : ℝ) * (y ⬝ᵥ homogObjMatrix A a γ *ᵥ y) < z 0 at h0
      change intervalQuadMax _ _ μ₁ μ₂ y < z 1 at h1
      change intervalQuadMax _ _ μ₁ μ₂ y < z 2 at h2
      change -intervalQuadMin _ _ μ₁ μ₂ y < z 3 at h3
      change -intervalQuadMin _ _ μ₁ μ₂ y < z 4 at h4
      rw [intervalQuadMax_eq_max _ _ hμ, ← homogCornerMatrix_def, ← homogCornerMatrix_def,
        max_lt_iff] at h1 h2
      rw [neg_intervalQuadMin_eq_max _ _ hμ, ← homogCornerMatrix_def, ← homogCornerMatrix_def,
        max_lt_iff] at h3 h4
      fin_cases j
      · change y ⬝ᵥ homogObjMatrix A a γ *ᵥ y < 2 * z 0; linarith
      · change y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₁ β *ᵥ y < 2 * z 1; linarith
      · change y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₂ β *ᵥ y < 2 * z 2; linarith
      · change y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₁ β *ᵥ y < 2 * z 1; linarith
      · change y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₂ β *ᵥ y < 2 * z 2; linarith
      · change -(y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₁ α *ᵥ y) < 2 * z 3; linarith
      · change -(y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₂ α *ᵥ y) < 2 * z 4; linarith
      · change -(y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₁ α *ᵥ y) < 2 * z 3; linarith
      · change -(y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₂ α *ᵥ y) < 2 * z 4; linarith
    · have j0 := hj 0; have j1 := hj 1; have j2 := hj 2; have j3 := hj 3; have j4 := hj 4
      have j5 := hj 5; have j6 := hj 6; have j7 := hj 7; have j8 := hj 8
      change y ⬝ᵥ homogObjMatrix A a γ *ᵥ y < 2 * z 0 at j0
      change y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₁ β *ᵥ y < 2 * z 1 at j1
      change y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₂ β *ᵥ y < 2 * z 2 at j2
      change y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₁ β *ᵥ y < 2 * z 1 at j3
      change y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₂ β *ᵥ y < 2 * z 2 at j4
      change -(y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₁ α *ᵥ y) < 2 * z 3 at j5
      change -(y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₂ α *ᵥ y) < 2 * z 4 at j6
      change -(y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₁ α *ᵥ y) < 2 * z 3 at j7
      change -(y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₂ α *ᵥ y) < 2 * z 4 at j8
      fin_cases i
      · change (1 / 2 : ℝ) * (y ⬝ᵥ homogObjMatrix A a γ *ᵥ y) < z 0; linarith
      · change intervalQuadMax _ _ μ₁ μ₂ y < z 1
        rw [intervalQuadMax_eq_max _ _ hμ, ← homogCornerMatrix_def, ← homogCornerMatrix_def,
          max_lt_iff]; exact ⟨by linarith, by linarith⟩
      · change intervalQuadMax _ _ μ₁ μ₂ y < z 2
        rw [intervalQuadMax_eq_max _ _ hμ, ← homogCornerMatrix_def, ← homogCornerMatrix_def,
          max_lt_iff]; exact ⟨by linarith, by linarith⟩
      · change -intervalQuadMin _ _ μ₁ μ₂ y < z 3
        rw [neg_intervalQuadMin_eq_max _ _ hμ, ← homogCornerMatrix_def, ← homogCornerMatrix_def,
          max_lt_iff]; exact ⟨by linarith, by linarith⟩
      · change -intervalQuadMin _ _ μ₁ μ₂ y < z 4
        rw [neg_intervalQuadMin_eq_max _ _ hμ, ← homogCornerMatrix_def, ← homogCornerMatrix_def,
          max_lt_iff]; exact ⟨by linarith, by linarith⟩
  rw [hpre]
  exact hconv.linear_preimage omegaLiftLinear

end ImageSets

/-! ### Conic Separation and Global Quadratic Nonnegativity -/

section SeparationAndQuadratic

/-- **Conic Hahn--Banach separation for open-orthant epigraphs**: if `Set.range Φ + posOrthant k`
is convex and omits `0`, then there exists a nonzero nonnegative multiplier `lam : Fin k → ℝ` such
that `0 ≤ ∑ i, lam i * Φ y i` for every `y : Y`. -/
theorem exists_nonneg_sep_of_zero_notMem_add_posOrthant {Y : Type*} [Nonempty Y] {k : ℕ}
    (Φ : Y → Fin k → ℝ) (hconv : Convex ℝ (Set.range Φ + posOrthant k))
    (h0 : (0 : Fin k → ℝ) ∉ Set.range Φ + posOrthant k) :
    ∃ lam : Fin k → ℝ, (∀ i, 0 ≤ lam i) ∧ lam ≠ 0 ∧ ∀ y : Y, 0 ≤ ∑ i, lam i * Φ y i := by
  have hopen : IsOpen (Set.range Φ + posOrthant k) := (isOpen_posOrthant k).add_left
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hconv hopen h0
  let lam : Fin k → ℝ := fun i ↦ f (Pi.single i 1)
  have hf_eq : ∀ z : Fin k → ℝ, f z = ∑ i : Fin k, lam i * z i := fun z ↦ by
    have hz : z = ∑ i : Fin k, z i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hz]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hf_pos : ∀ z ∈ Set.range Φ + posOrthant k, 0 < ∑ i : Fin k, lam i * z i := fun z hz ↦ by
    have hlt := hf z hz
    rwa [map_zero, hf_eq] at hlt
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hlam_nn : ∀ i : Fin k, 0 ≤ lam i := fun i ↦ by
    by_contra! hneg
    let base : ℝ := ∑ j : Fin k, lam j * (Φ y₀ j + 1)
    let t : ℝ := (|base| + 1) / (-lam i)
    have ht_pos : 0 < t := div_pos (by positivity) (by linarith)
    let u : Fin k → ℝ := (fun _ ↦ 1) + t • Pi.single i 1
    have hu : u ∈ posOrthant k := fun j ↦ by
      simp only [u, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> linarith
    have hmem : Φ y₀ + u ∈ Set.range Φ + posOrthant k := ⟨Φ y₀, ⟨y₀, rfl⟩, u, hu, rfl⟩
    have hpos := hf_pos (Φ y₀ + u) hmem
    have hexp : (∑ j : Fin k, lam j * (Φ y₀ + u) j) = base + t * lam i := by
      simp only [u, base, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      ring
    have hcancel : t * lam i = -(|base| + 1) := by
      dsimp [t]
      field_simp [ne_of_lt hneg]
    linarith [le_abs_self base]
  have hlam_ne : lam ≠ 0 := by
    intro hzero
    let c1 : Fin k → ℝ := fun _ ↦ 1
    have hmem : Φ y₀ + c1 ∈ Set.range Φ + posOrthant k :=
      ⟨Φ y₀, ⟨y₀, rfl⟩, c1, fun _ ↦ zero_lt_one, rfl⟩
    have hpos := hf_pos (Φ y₀ + c1) hmem
    simp [hzero] at hpos
  refine ⟨lam, hlam_nn, hlam_ne, fun y ↦ ?_⟩
  by_contra! hlt
  let S : ℝ := ∑ i : Fin k, lam i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hlam_nn i
  let ε : ℝ := (-(∑ i : Fin k, lam i * Φ y i)) / (S + 1)
  have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
  let cε : Fin k → ℝ := fun _ ↦ ε
  have hmem : Φ y + cε ∈ Set.range Φ + posOrthant k :=
    ⟨Φ y, ⟨y, rfl⟩, cε, fun _ ↦ hε_pos, rfl⟩
  have hpos := hf_pos (Φ y + cε) hmem
  have hexp : (∑ i : Fin k, lam i * (Φ y + cε) i) =
      (∑ i : Fin k, lam i * Φ y i) + ε * S := by
    simp only [S, cε, Pi.add_apply, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_comm ε]
  have hmul : ε * (S + 1) = -(∑ i : Fin k, lam i * Φ y i) := div_mul_cancel₀ _ (by linarith)
  nlinarith

private lemma dotProduct_mulVec_comm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (x y : Fin n → ℝ) : x ⬝ᵥ Q *ᵥ y = y ⬝ᵥ Q *ᵥ x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ.eq, dotProduct_comm]

/-- Second-order Taylor expansion of an inhomogeneous quadratic function around any base point
`x_bar` when `Q` is symmetric. -/
theorem quad_taylor_expand {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (q : Fin n → ℝ) (c : ℝ) (x_bar x : Fin n → ℝ) :
    (1 / 2 : ℝ) * (x ⬝ᵥ Q *ᵥ x) + q ⬝ᵥ x + c =
      ((1 / 2 : ℝ) * (x_bar ⬝ᵥ Q *ᵥ x_bar) + q ⬝ᵥ x_bar + c) +
        (x - x_bar) ⬝ᵥ (Q *ᵥ x_bar + q) +
        (1 / 2 : ℝ) * ((x - x_bar) ⬝ᵥ Q *ᵥ (x - x_bar)) := by
  simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, dotProduct_add]
  rw [dotProduct_mulVec_comm hQ x x_bar, dotProduct_comm x q, dotProduct_comm x_bar q]
  ring

/-- **Global nonnegativity of an inhomogeneous real quadratic function**: for symmetric
`Q : Matrix (Fin n) (Fin n) ℝ`, `(1 / 2) * (x ⬝ᵥ Q *ᵥ x) + q ⬝ᵥ x + c ≥ 0` holds for all
`x : Fin n → ℝ` if and only if `Q` is positive semidefinite and there exists a stationary point
`x_bar` satisfying `Q *ᵥ x_bar + q = 0` with nonnegative value at `x_bar`. -/
theorem quad_nonneg_forall_iff_posSemidef_and_stationary {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (q : Fin n → ℝ) (c : ℝ) :
    (∀ x : Fin n → ℝ, 0 ≤ (1 / 2 : ℝ) * (x ⬝ᵥ Q *ᵥ x) + q ⬝ᵥ x + c) ↔
      Q.PosSemidef ∧ ∃ x_bar : Fin n → ℝ,
        Q *ᵥ x_bar + q = 0 ∧ 0 ≤ (1 / 2 : ℝ) * (x_bar ⬝ᵥ Q *ᵥ x_bar) + q ⬝ᵥ x_bar + c := by
  constructor
  · intro h
    have hpsd : Q.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
      refine ⟨hQ, fun x ↦ ?_⟩
      simp only [star_trivial]
      by_contra! hneg
      let p : ℝ := -(1 / 2 : ℝ) * (x ⬝ᵥ Q *ᵥ x)
      have hp : 0 < p := by dsimp [p]; linarith
      let r : ℝ := max 1 ((|q ⬝ᵥ x| + |c| + 1) / p)
      have hr1 : 1 ≤ r := le_max_left _ _
      have hr0 : 0 ≤ r := by linarith
      have hpr : |q ⬝ᵥ x| + |c| + 1 ≤ p * r := by
        have hdiv : (|q ⬝ᵥ x| + |c| + 1) / p ≤ r := le_max_right _ _
        linarith [(div_le_iff₀ hp).mp hdiv]
      have hval := h (r • x)
      simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at hval
      have hq_le : q ⬝ᵥ x ≤ |q ⬝ᵥ x| := le_abs_self (q ⬝ᵥ x)
      have hc_le : c ≤ |c| := le_abs_self c
      have h1 : |c| + 1 ≤ p * r - q ⬝ᵥ x := by linarith
      have h2 : r * (|c| + 1) ≤ r * (p * r - q ⬝ᵥ x) := mul_le_mul_of_nonneg_left h1 hr0
      have h3 : 1 ≤ r * (|c| + 1) - |c| := by nlinarith [abs_nonneg c]
      have h4 :
          r * (p * r - q ⬝ᵥ x) = -(1 / 2 : ℝ) * (r * (r * (x ⬝ᵥ Q *ᵥ x))) - r * (q ⬝ᵥ x) := by
        dsimp [p]; ring
      linarith
    have hker : ∀ v : Fin n → ℝ, Q *ᵥ v = 0 → q ⬝ᵥ v = 0 := fun v hv ↦ by
      by_contra hqv
      let t : ℝ := -(|c| + 1) / (q ⬝ᵥ v)
      have hval := h (t • v)
      simp only [Matrix.mulVec_smul, hv, smul_zero, dotProduct_zero, mul_zero, zero_add,
        dotProduct_smul, smul_eq_mul] at hval
      have hmul : t * (q ⬝ᵥ v) = -(|c| + 1) := div_mul_cancel₀ _ hqv
      linarith [le_abs_self c]
    let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := Q.toEuclideanLin
    have hmem : WithLp.toLp 2 (-q) ∈ (LinearMap.range T)ᗮᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      have hTw : T w = 0 := by
        have horth : ∀ u : EuclideanSpace ℝ (Fin n), ⟪u, T w⟫_ℝ = 0 := fun u ↦ by
          have hTu : ⟪T u, w⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).mp hw (T u) ⟨u, rfl⟩
          rw [real_inner_comm] at hTu
          rw [Matrix.inner_toEuclideanLin_eq_dotProduct] at hTu ⊢
          rw [← dotProduct_mulVec_comm hQ]
          exact hTu
        exact inner_self_eq_zero.mp (horth (T w))
      have hQw : Q *ᵥ w.ofLp = 0 := by
        change (T w).ofLp = 0
        rw [hTw]
        rfl
      have hqw := hker w.ofLp hQw
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Pi.neg_apply, neg_mul,
        Finset.sum_neg_distrib]
      change -(q ⬝ᵥ w.ofLp) = 0
      rw [hqw, neg_zero]
    rw [Submodule.orthogonal_orthogonal] at hmem
    obtain ⟨u, hu⟩ := hmem
    refine ⟨hpsd, u.ofLp, ?_, h u.ofLp⟩
    have hQu : Q *ᵥ u.ofLp = -q := by
      change (T u).ofLp = -q
      rw [hu]
    rw [hQu, neg_add_cancel]
  · rintro ⟨hpsd, x_bar, hstat, hval⟩ x
    rw [quad_taylor_expand hQ q c x_bar x, hstat, dotProduct_zero, add_zero]
    have hdx : 0 ≤ (x - x_bar) ⬝ᵥ Q *ᵥ (x - x_bar) := hpsd.dotProduct_mulVec_nonneg (x - x_bar)
    linarith

/-- **Global quadratic nonnegativity with attainment at a given point `x_bar`**: for symmetric `Q`,
`(1 / 2) * (x ⬝ᵥ Q *ᵥ x) + q ⬝ᵥ x + c ≥ 0` holds for all `x` with nonpositive value at `x_bar` if
and only if `Q` is positive semidefinite, `Q *ᵥ x_bar + q = 0`, and the value at `x_bar` is `0`. -/
theorem quad_nonneg_forall_and_nonpos_at_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (q : Fin n → ℝ) (c : ℝ) (x_bar : Fin n → ℝ) :
    ((∀ x : Fin n → ℝ, 0 ≤ (1 / 2 : ℝ) * (x ⬝ᵥ Q *ᵥ x) + q ⬝ᵥ x + c) ∧
        (1 / 2 : ℝ) * (x_bar ⬝ᵥ Q *ᵥ x_bar) + q ⬝ᵥ x_bar + c ≤ 0) ↔
      Q.PosSemidef ∧ Q *ᵥ x_bar + q = 0 ∧
        (1 / 2 : ℝ) * (x_bar ⬝ᵥ Q *ᵥ x_bar) + q ⬝ᵥ x_bar + c = 0 := by
  constructor
  · rintro ⟨hall, hle⟩
    have hpsd : Q.PosSemidef :=
      ((quad_nonneg_forall_iff_posSemidef_and_stationary hQ q c).mp hall).1
    have hzero : (1 / 2 : ℝ) * (x_bar ⬝ᵥ Q *ᵥ x_bar) + q ⬝ᵥ x_bar + c = 0 :=
      le_antisymm hle (hall x_bar)
    refine ⟨hpsd, ?_, hzero⟩
    let g : Fin n → ℝ := Q *ᵥ x_bar + q
    have hg0 : g ⬝ᵥ g = 0 := by
      by_contra hne
      have hgpos : 0 < g ⬝ᵥ g := lt_of_le_of_ne (dotProduct_self_star_nonneg g) (Ne.symm hne)
      let t : ℝ := -1 / (1 + |g ⬝ᵥ Q *ᵥ g| / (g ⬝ᵥ g))
      have ht_neg : t < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
      have hstep := hall (x_bar + t • g)
      rw [quad_taylor_expand hQ q c x_bar (x_bar + t • g), hzero, zero_add,
        add_sub_cancel_left] at hstep
      simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at hstep
      change 0 ≤ t * (g ⬝ᵥ g) + (1 / 2 : ℝ) * (t * (t * (g ⬝ᵥ Q *ᵥ g))) at hstep
      have hbound : |t| * |g ⬝ᵥ Q *ᵥ g| ≤ g ⬝ᵥ g := by
        have habs : |t| = 1 / (1 + |g ⬝ᵥ Q *ᵥ g| / (g ⬝ᵥ g)) := by
          rw [abs_of_neg ht_neg]; dsimp [t]; ring
        rw [habs]
        have hden : 0 < 1 + |g ⬝ᵥ Q *ᵥ g| / (g ⬝ᵥ g) := by positivity
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hden]
        have hmul : (|g ⬝ᵥ Q *ᵥ g| / (g ⬝ᵥ g)) * (g ⬝ᵥ g) = |g ⬝ᵥ Q *ᵥ g| :=
          div_mul_cancel₀ _ hgpos.ne'
        linarith
      have hquad : t * (t * (g ⬝ᵥ Q *ᵥ g)) ≤ (-t) * (g ⬝ᵥ g) := by
        calc t * (t * (g ⬝ᵥ Q *ᵥ g))
            ≤ |t * (t * (g ⬝ᵥ Q *ᵥ g))| := le_abs_self _
          _ = (-t) * (|t| * |g ⬝ᵥ Q *ᵥ g|) := by
              rw [abs_mul, abs_mul]; congr 1; exact abs_of_neg ht_neg
          _ ≤ (-t) * (g ⬝ᵥ g) := mul_le_mul_of_nonneg_left hbound (by linarith)
      nlinarith
    exact dotProduct_self_eq_zero.mp hg0
  · rintro ⟨hpsd, hstat, hzero⟩
    refine ⟨?_, le_of_eq hzero⟩
    exact (quad_nonneg_forall_iff_posSemidef_and_stationary hQ q c).mpr
      ⟨hpsd, x_bar, hstat, le_of_eq hzero.symm⟩

end SeparationAndQuadratic

/-! ### Two-Sided Robust Theorem of the Alternative -/

section RobustAlternative

variable {n : ℕ}

/-- The Fritz John / Lagrangian quadratic function for the two-sided robust optimization problem:
`lam₀ * (quadObj A a x + γ) + lam₁ * (paramConstraint B₁ B₂ b₁ b₂ μ_β δ_β x - β) +
lam₂ * (α - paramConstraint B₁ B₂ b₁ b₂ μ_α δ_α x)`. -/
def twoSidedLagrangian (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ α β lam₀ lam₁ lam₂ μ_α μ_β δ_α δ_β : ℝ) (x : Fin n → ℝ) : ℝ :=
  lam₀ * (quadObj A a x + γ) +
    lam₁ * (paramConstraint B₁ B₂ b₁ b₂ μ_β δ_β x - β) +
    lam₂ * (α - paramConstraint B₁ B₂ b₁ b₂ μ_α δ_α x)

/-- Definitional expansion of `twoSidedLagrangian`. -/
lemma twoSidedLagrangian_def (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ α β lam₀ lam₁ lam₂ μ_α μ_β δ_α δ_β : ℝ) :
    twoSidedLagrangian A B₁ B₂ a b₁ b₂ γ α β lam₀ lam₁ lam₂ μ_α μ_β δ_α δ_β = fun x ↦
      lam₀ * (quadObj A a x + γ) + lam₁ * (paramConstraint B₁ B₂ b₁ b₂ μ_β δ_β x - β) +
        lam₂ * (α - paramConstraint B₁ B₂ b₁ b₂ μ_α δ_α x) := by rfl

/-- Pointwise evaluation formula for `twoSidedLagrangian`. -/
@[simp, grind =]
lemma twoSidedLagrangian_apply (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ α β lam₀ lam₁ lam₂ μ_α μ_β δ_α δ_β : ℝ) (x : Fin n → ℝ) :
    twoSidedLagrangian A B₁ B₂ a b₁ b₂ γ α β lam₀ lam₁ lam₂ μ_α μ_β δ_α δ_β x =
      lam₀ * (quadObj A a x + γ) + lam₁ * (paramConstraint B₁ B₂ b₁ b₂ μ_β δ_β x - β) +
        lam₂ * (α - paramConstraint B₁ B₂ b₁ b₂ μ_α δ_α x) := by rfl

/-- Positive homogeneity of `twoSidedLagrangian` in the multipliers `(lam₀, lam₁, lam₂)`. -/
lemma mul_twoSidedLagrangian (c : ℝ) (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ α β lam₀ lam₁ lam₂ μ_α μ_β δ_α δ_β : ℝ) (x : Fin n → ℝ) :
    c * twoSidedLagrangian A B₁ B₂ a b₁ b₂ γ α β lam₀ lam₁ lam₂ μ_α μ_β δ_α δ_β x =
      twoSidedLagrangian A B₁ B₂ a b₁ b₂ γ α β (c * lam₀) (c * lam₁) (c * lam₂)
        μ_α μ_β δ_α δ_β x := by simp only [twoSidedLagrangian_apply]; ring

/-- Canonical quadratic-linear-constant decomposition of `twoSidedLagrangian`. -/
theorem twoSidedLagrangian_eq_quad (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ α β lam₀ lam₁ lam₂ μ_α μ_β δ_α δ_β : ℝ) (x : Fin n → ℝ) :
    twoSidedLagrangian A B₁ B₂ a b₁ b₂ γ α β lam₀ lam₁ lam₂ μ_α μ_β δ_α δ_β x =
      (1 / 2 : ℝ) * (x ⬝ᵥ (lam₀ • A + lam₁ • (B₁ + μ_β • B₂) - lam₂ • (B₁ + μ_α • B₂)) *ᵥ x) +
        (lam₀ • a + lam₁ • (b₁ + δ_β • b₂) - lam₂ • (b₁ + δ_α • b₂)) ⬝ᵥ x +
        (lam₀ * γ - lam₁ * β + lam₂ * α) := by
  simp only [twoSidedLagrangian_apply, quadObj_apply, paramConstraint_apply, Matrix.sub_mulVec,
    Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul,
    sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul]; ring

private lemma sumElim_one_homogObj (A : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (γ : ℝ)
    (x : Fin n → ℝ) :
    (x ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ homogObjMatrix A a γ *ᵥ (x ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) =
      2 * (quadObj A a x + γ) := by
  linarith [half_sumElim_one_dotProduct_homogObjMatrix_mulVec A a γ x]

private lemma sumElim_one_homogCorner (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ)
    (μ δ lam : ℝ) (x : Fin n → ℝ) :
    (x ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ δ lam *ᵥ
        (x ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) = 2 * (paramConstraint B₁ B₂ b₁ b₂ μ δ x - lam) := by
  linarith [half_sumElim_one_dotProduct_homogCornerMatrix_mulVec B₁ B₂ b₁ b₂ μ δ lam x]

private lemma lagrangian_combo_identity
    (f₀ q₁ q₂ l₁ l₂ α β μ₁ μ₂ δ₁ δ₂ l₀ m₁ m₂ m₃ m₄ ξ₁ ξ₂ μ_α μ_β δ_α δ_β : ℝ)
    (hμβ : (ξ₁ + ξ₂) * μ_β = ξ₁ * μ₁ + ξ₂ * μ₂) (hμα : (ξ₁ + ξ₂) * μ_α = ξ₁ * μ₂ + ξ₂ * μ₁)
    (hδβ : (m₁ + m₂) * δ_β = m₁ * δ₁ + m₂ * δ₂) (hδα : (m₃ + m₄) * δ_α = m₃ * δ₁ + m₄ * δ₂) :
    (l₀ * (ξ₁ + ξ₂)) * f₀ + ((m₁ + m₂) * (ξ₁ + ξ₂)) * (q₁ + μ_β * q₂ + l₁ + δ_β * l₂ - β) +
        ((m₃ + m₄) * (ξ₁ + ξ₂)) * (α - (q₁ + μ_α * q₂ + l₁ + δ_α * l₂)) =
      (1 / 2 : ℝ) *
        (ξ₁ * (l₀ * (2 * f₀) + m₁ * (2 * (q₁ + μ₁ * q₂ + l₁ + δ₁ * l₂ - β)) +
            m₂ * (2 * (q₁ + μ₁ * q₂ + l₁ + δ₂ * l₂ - β)) -
            m₃ * (2 * (q₁ + μ₂ * q₂ + l₁ + δ₁ * l₂ - α)) -
            m₄ * (2 * (q₁ + μ₂ * q₂ + l₁ + δ₂ * l₂ - α))) +
          ξ₂ * (l₀ * (2 * f₀) + m₁ * (2 * (q₁ + μ₂ * q₂ + l₁ + δ₁ * l₂ - β)) +
            m₂ * (2 * (q₁ + μ₂ * q₂ + l₁ + δ₂ * l₂ - β)) -
            m₃ * (2 * (q₁ + μ₁ * q₂ + l₁ + δ₁ * l₂ - α)) -
            m₄ * (2 * (q₁ + μ₁ * q₂ + l₁ + δ₂ * l₂ - α)))) := by
  linear_combination
    (q₂ * (m₁ + m₂)) * hμβ - (q₂ * (m₃ + m₄)) * hμα +
      (l₂ * (ξ₁ + ξ₂)) * hδβ - (l₂ * (ξ₁ + ξ₂)) * hδα

private lemma zero_notMem_omegaW_of_not_exists {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    {a b₁ b₂ : Fin n → ℝ} {γ α β μ₁ μ₂ δ₁ δ₂ : ℝ} (hμ : μ₁ ≤ μ₂)
    (hna : ¬ ∃ x : Fin n → ℝ, quadObj A a x + γ < 0 ∧
      ∀ μ ∈ Set.Icc μ₁ μ₂, ∀ δ ∈ Set.Icc δ₁ δ₂,
        α < paramConstraint B₁ B₂ b₁ b₂ μ δ x ∧ paramConstraint B₁ B₂ b₁ b₂ μ δ x < β) :
    (0 : Fin 5 → ℝ) ∉ omegaW A B₁ B₂ a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂ := by
  rw [mem_omegaW_iff]; rintro ⟨y, hy⟩
  let x : Fin n → ℝ := y ∘ Sum.inl; let t : ℝ := y (Sum.inr ())
  have hy_eq : y = x ⊕ᵥ fun _ : Unit ↦ t := by ext (i | ⟨⟩) <;> rfl
  have hy0 := hy 0; have hy1 := hy 1; have hy2 := hy 2; have hy3 := hy 3; have hy4 := hy 4
  simp only [omegaWMap_apply, Matrix.cons_val_zero, Pi.zero_apply] at hy0 hy1 hy2 hy3 hy4
  by_cases ht : t = 0
  · have hμ1_mem : μ₁ ∈ Set.Icc μ₁ μ₂ := ⟨le_rfl, hμ⟩
    have hub := lt_of_le_of_lt (le_intervalQuadMax _ _ hμ1_mem y) hy1
    have hlb : 0 < (1 / 2 : ℝ) *
        (y ⬝ᵥ (homogBoundMatrix B₁ b₁ b₂ δ₁ α + μ₁ • homogPerturbMatrix B₂) *ᵥ y) :=
      lt_of_lt_of_le (neg_lt_zero.mp hy3) (intervalQuadMin_le _ _ hμ1_mem y)
    rw [← homogCornerMatrix_def, hy_eq, ht,
      half_sumElim_dotProduct_homogCornerMatrix_mulVec] at hub hlb
    simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, sub_zero] at hub hlb; linarith
  · have htsq : 0 < t ^ 2 := sq_pos_of_ne_zero ht
    let x' : Fin n → ℝ := t⁻¹ • x
    have hobj : quadObj A a x' + γ < 0 := by
      rw [hy_eq, half_sumElim_dotProduct_homogObjMatrix_mulVec_eq_sq_mul A a γ x ht] at hy0
      nlinarith
    apply hna ⟨x', hobj, fun μ hμ_mem δ hδ_mem ↦ ?_⟩
    have hβ1 : paramConstraint B₁ B₂ b₁ b₂ μ δ₁ x' < β := by
      have hle := lt_of_le_of_lt (le_intervalQuadMax _ _ hμ_mem y) hy1
      rw [← homogCornerMatrix_def, hy_eq,
        half_sumElim_dotProduct_homogCornerMatrix_mulVec_eq_sq_mul _ _ _ _ _ _ _ x ht] at hle
      nlinarith
    have hβ2 : paramConstraint B₁ B₂ b₁ b₂ μ δ₂ x' < β := by
      have hle := lt_of_le_of_lt (le_intervalQuadMax _ _ hμ_mem y) hy2
      rw [← homogCornerMatrix_def, hy_eq,
        half_sumElim_dotProduct_homogCornerMatrix_mulVec_eq_sq_mul _ _ _ _ _ _ _ x ht] at hle
      nlinarith
    have hα1 : α < paramConstraint B₁ B₂ b₁ b₂ μ δ₁ x' := by
      have hge := lt_of_lt_of_le (neg_lt_zero.mp hy3) (intervalQuadMin_le _ _ hμ_mem y)
      rw [← homogCornerMatrix_def, hy_eq,
        half_sumElim_dotProduct_homogCornerMatrix_mulVec_eq_sq_mul _ _ _ _ _ _ _ x ht] at hge
      nlinarith
    have hα2 : α < paramConstraint B₁ B₂ b₁ b₂ μ δ₂ x' := by
      have hge := lt_of_lt_of_le (neg_lt_zero.mp hy4) (intervalQuadMin_le _ _ hμ_mem y)
      rw [← homogCornerMatrix_def, hy_eq,
        half_sumElim_dotProduct_homogCornerMatrix_mulVec_eq_sq_mul _ _ _ _ _ _ _ x ht] at hge
      nlinarith
    rw [paramConstraint_expand] at hβ1 hβ2 hα1 hα2 ⊢
    by_cases hb2 : 0 ≤ b₂ ⬝ᵥ x'
    · exact ⟨by nlinarith [hδ_mem.1], by nlinarith [hδ_mem.2]⟩
    · exact ⟨by nlinarith [hδ_mem.2], by nlinarith [hδ_mem.1]⟩

private lemma max_corner_eq_left (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ)
    {μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂) (δ lam : ℝ) {y : Fin n ⊕ Unit → ℝ}
    (hs : (y ∘ Sum.inl) ⬝ᵥ B₂ *ᵥ (y ∘ Sum.inl) ≤ 0) :
    intervalQuadMax (homogBoundMatrix B₁ b₁ b₂ δ lam) (homogPerturbMatrix B₂) μ₁ μ₂ y =
      (1 / 2 : ℝ) * (y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ lam *ᵥ y) := by
  rw [intervalQuadMax_eq_max _ _ hμ, ← homogCornerMatrix_def, ← homogCornerMatrix_def]
  apply max_eq_left
  simp only [homogCornerMatrix_def, affine_quad_expand, dotProduct_homogPerturbMatrix_mulVec]
  nlinarith

private lemma max_corner_eq_right (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ)
    {μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂) (δ lam : ℝ) {y : Fin n ⊕ Unit → ℝ}
    (hs : 0 ≤ (y ∘ Sum.inl) ⬝ᵥ B₂ *ᵥ (y ∘ Sum.inl)) :
    intervalQuadMax (homogBoundMatrix B₁ b₁ b₂ δ lam) (homogPerturbMatrix B₂) μ₁ μ₂ y =
      (1 / 2 : ℝ) * (y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ lam *ᵥ y) := by
  rw [intervalQuadMax_eq_max _ _ hμ, ← homogCornerMatrix_def, ← homogCornerMatrix_def]
  apply max_eq_right
  simp only [homogCornerMatrix_def, affine_quad_expand, dotProduct_homogPerturbMatrix_mulVec]
  nlinarith

private lemma neg_min_corner_eq_right (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ)
    {μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂) (δ lam : ℝ) {y : Fin n ⊕ Unit → ℝ}
    (hs : (y ∘ Sum.inl) ⬝ᵥ B₂ *ᵥ (y ∘ Sum.inl) ≤ 0) :
    -intervalQuadMin (homogBoundMatrix B₁ b₁ b₂ δ lam) (homogPerturbMatrix B₂) μ₁ μ₂ y =
      -(1 / 2 : ℝ) * (y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ lam *ᵥ y) := by
  rw [neg_intervalQuadMin_eq_max _ _ hμ, ← homogCornerMatrix_def, ← homogCornerMatrix_def]
  apply max_eq_right
  have e1 := affine_quad_expand (homogBoundMatrix B₁ b₁ b₂ δ lam) (homogPerturbMatrix B₂) μ₁ y
  have e2 := affine_quad_expand (homogBoundMatrix B₁ b₁ b₂ δ lam) (homogPerturbMatrix B₂) μ₂ y
  rw [dotProduct_homogPerturbMatrix_mulVec] at e1 e2
  simp only [homogCornerMatrix_def]; nlinarith

private lemma neg_min_corner_eq_left (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ)
    {μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂) (δ lam : ℝ) {y : Fin n ⊕ Unit → ℝ}
    (hs : 0 ≤ (y ∘ Sum.inl) ⬝ᵥ B₂ *ᵥ (y ∘ Sum.inl)) :
    -intervalQuadMin (homogBoundMatrix B₁ b₁ b₂ δ lam) (homogPerturbMatrix B₂) μ₁ μ₂ y =
      -(1 / 2 : ℝ) * (y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ lam *ᵥ y) := by
  rw [neg_intervalQuadMin_eq_max _ _ hμ, ← homogCornerMatrix_def, ← homogCornerMatrix_def]
  apply max_eq_left
  have e1 := affine_quad_expand (homogBoundMatrix B₁ b₁ b₂ δ lam) (homogPerturbMatrix B₂) μ₁ y
  have e2 := affine_quad_expand (homogBoundMatrix B₁ b₁ b₂ δ lam) (homogPerturbMatrix B₂) μ₂ y
  rw [dotProduct_homogPerturbMatrix_mulVec] at e1 e2
  simp only [homogCornerMatrix_def]; nlinarith

private lemma quadFormPair_or_of_sep_omegaW {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    {a b₁ b₂ : Fin n → ℝ} {γ α β μ₁ μ₂ δ₁ δ₂ : ℝ} (hμ : μ₁ ≤ μ₂) {lam : Fin 5 → ℝ}
    (hsep1 : ∀ y : Fin n ⊕ Unit → ℝ,
      0 ≤ ∑ i : Fin 5, lam i * omegaWMap A B₁ B₂ a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂ y i)
    (y : Fin n ⊕ Unit → ℝ) :
    0 ≤ y ⬝ᵥ (lam 0 • homogObjMatrix A a γ + lam 1 • homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₁ β +
        lam 2 • homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₂ β -
        lam 3 • homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₁ α -
        lam 4 • homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₂ α) *ᵥ y ∨
      0 ≤ y ⬝ᵥ (lam 0 • homogObjMatrix A a γ + lam 1 • homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₁ β +
        lam 2 • homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₂ β -
        lam 3 • homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₁ α -
        lam 4 • homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₂ α) *ᵥ y := by
  have hy := hsep1 y
  rw [Fin.sum_univ_five] at hy
  change 0 ≤ lam 0 * ((1 / 2 : ℝ) * (y ⬝ᵥ homogObjMatrix A a γ *ᵥ y)) +
    lam 1 * intervalQuadMax (homogBoundMatrix B₁ b₁ b₂ δ₁ β) (homogPerturbMatrix B₂) μ₁ μ₂ y +
    lam 2 * intervalQuadMax (homogBoundMatrix B₁ b₁ b₂ δ₂ β) (homogPerturbMatrix B₂) μ₁ μ₂ y +
    lam 3 * (-intervalQuadMin (homogBoundMatrix B₁ b₁ b₂ δ₁ α) (homogPerturbMatrix B₂) μ₁ μ₂ y) +
    lam 4 * (-intervalQuadMin (homogBoundMatrix B₁ b₁ b₂ δ₂ α) (homogPerturbMatrix B₂) μ₁ μ₂ y)
    at hy
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  rcases le_total ((y ∘ Sum.inl) ⬝ᵥ B₂ *ᵥ (y ∘ Sum.inl)) 0 with hs | hs
  · left
    rw [max_corner_eq_left B₁ B₂ b₁ b₂ hμ δ₁ β hs, max_corner_eq_left B₁ B₂ b₁ b₂ hμ δ₂ β hs,
      neg_min_corner_eq_right B₁ B₂ b₁ b₂ hμ δ₁ α hs,
      neg_min_corner_eq_right B₁ B₂ b₁ b₂ hμ δ₂ α hs] at hy
    linarith
  · right
    rw [max_corner_eq_right B₁ B₂ b₁ b₂ hμ δ₁ β hs, max_corner_eq_right B₁ B₂ b₁ b₂ hμ δ₂ β hs,
      neg_min_corner_eq_left B₁ B₂ b₁ b₂ hμ δ₁ α hs,
      neg_min_corner_eq_left B₁ B₂ b₁ b₂ hμ δ₂ α hs] at hy
    linarith

/-- **Two-sided robust theorem of the alternative (negation-equivalence form)**: for symmetric
matrices `A, B₁, B₂` and nonempty intervals `[μ₁, μ₂]` and `[δ₁, δ₂]`, if `omegaW` is convex, then
the strict two-sided robust system `quadObj A a x + γ < 0` and
`α < paramConstraint B₁ B₂ b₁ b₂ μ δ x < β` (`∀ μ ∈ [μ₁, μ₂], ∀ δ ∈ [δ₁, δ₂]`) has no solution if
and only if there exist `(lam₀, lam₁, lam₂) ∈ ℝ₊³ \ {0}`, `μ_α, μ_β ∈ [μ₁, μ₂]` with
`μ_α + μ_β = μ₁ + μ₂`, and `δ_α, δ_β ∈ [δ₁, δ₂]` making `twoSidedLagrangian` globally nonnegative.
-/
theorem robust_alternative_iff_not {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} {a b₁ b₂ : Fin n → ℝ}
    {γ α β μ₁ μ₂ δ₁ δ₂ : ℝ} (hA : A.IsSymm) (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm)
    (hμ : μ₁ ≤ μ₂) (hδ : δ₁ ≤ δ₂)
    (hΩ : Convex ℝ (omegaW A B₁ B₂ a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂)) :
    (¬ ∃ x : Fin n → ℝ,
        quadObj A a x + γ < 0 ∧
          ∀ μ ∈ Set.Icc μ₁ μ₂, ∀ δ ∈ Set.Icc δ₁ δ₂,
            α < paramConstraint B₁ B₂ b₁ b₂ μ δ x ∧ paramConstraint B₁ B₂ b₁ b₂ μ δ x < β) ↔
      ∃ lam₀ lam₁ lam₂ : ℝ,
        0 ≤ lam₀ ∧ 0 ≤ lam₁ ∧ 0 ≤ lam₂ ∧ (lam₀, lam₁, lam₂) ≠ (0, 0, 0) ∧
        ∃ μ_α ∈ Set.Icc μ₁ μ₂, ∃ μ_β ∈ Set.Icc μ₁ μ₂,
        ∃ δ_α ∈ Set.Icc δ₁ δ₂, ∃ δ_β ∈ Set.Icc δ₁ δ₂,
          μ_α + μ_β = μ₁ + μ₂ ∧
          ∀ x : Fin n → ℝ,
            0 ≤ twoSidedLagrangian A B₁ B₂ a b₁ b₂ γ α β lam₀ lam₁ lam₂ μ_α μ_β δ_α δ_β x := by
  constructor
  · intro hna
    obtain ⟨lam, hlam_nn, hlam_ne, hsep1⟩ :=
      exists_nonneg_sep_of_zero_notMem_add_posOrthant
        (omegaWMap A B₁ B₂ a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂) hΩ
        (zero_notMem_omegaW_of_not_exists hμ hna)
    let M₁ := lam 0 • homogObjMatrix A a γ + lam 1 • homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₁ β +
      lam 2 • homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₂ β -
      lam 3 • homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₁ α -
      lam 4 • homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₂ α
    let M₂ := lam 0 • homogObjMatrix A a γ + lam 1 • homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₁ β +
      lam 2 • homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₂ β -
      lam 3 • homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₁ α -
      lam 4 • homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₂ α
    have hM₁_symm : M₁.IsSymm :=
      ((((isSymm_homogObjMatrix hA a γ).smul (lam 0)).add
        ((isSymm_homogCornerMatrix hB₁ hB₂ b₁ b₂ μ₁ δ₁ β).smul (lam 1))).add
        ((isSymm_homogCornerMatrix hB₁ hB₂ b₁ b₂ μ₁ δ₂ β).smul (lam 2))).sub
        ((isSymm_homogCornerMatrix hB₁ hB₂ b₁ b₂ μ₂ δ₁ α).smul (lam 3)) |>.sub
        ((isSymm_homogCornerMatrix hB₁ hB₂ b₁ b₂ μ₂ δ₂ α).smul (lam 4))
    have hM₂_symm : M₂.IsSymm :=
      ((((isSymm_homogObjMatrix hA a γ).smul (lam 0)).add
        ((isSymm_homogCornerMatrix hB₁ hB₂ b₁ b₂ μ₂ δ₁ β).smul (lam 1))).add
        ((isSymm_homogCornerMatrix hB₁ hB₂ b₁ b₂ μ₂ δ₂ β).smul (lam 2))).sub
        ((isSymm_homogCornerMatrix hB₁ hB₂ b₁ b₂ μ₁ δ₁ α).smul (lam 3)) |>.sub
        ((isSymm_homogCornerMatrix hB₁ hB₂ b₁ b₂ μ₁ δ₂ α).smul (lam 4))
    let Ψ : (Fin n ⊕ Unit → ℝ) → Fin 2 → ℝ := fun y ↦ ![y ⬝ᵥ M₁ *ᵥ y, y ⬝ᵥ M₂ *ᵥ y]
    let pairLin : (Fin 2 → ℝ) →ₗ[ℝ] ℝ × ℝ :=
      { toFun := fun z ↦ (z 0, z 1), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hrange_eq : Set.range Ψ =
        pairLin ⁻¹' Set.range (fun y : Fin n ⊕ Unit → ℝ ↦ (y ⬝ᵥ M₁ *ᵥ y, y ⬝ᵥ M₂ *ᵥ y)) := by
      ext z
      simp only [Ψ, pairLin, mem_range, mem_preimage, LinearMap.coe_mk, AddHom.coe_mk, Prod.ext_iff]
      refine exists_congr fun y ↦ ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
      · rw [← h]; exact ⟨rfl, rfl⟩
      · ext i; fin_cases i <;> simp [h0, h1]
    have hconv2 : Convex ℝ (Set.range Ψ + posOrthant 2) := by
      rw [hrange_eq]
      exact ((Matrix.convex_image_quadFormPair hM₁_symm hM₂_symm).linear_preimage pairLin).add
        (convex_posOrthant 2)
    have h0_notMem2 : (0 : Fin 2 → ℝ) ∉ Set.range Ψ + posOrthant 2 := by
      rw [mem_range_add_posOrthant_iff]
      rintro ⟨y, hy⟩
      have h0 := hy 0; have h1 := hy 1
      simp only [Ψ, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
      rcases quadFormPair_or_of_sep_omegaW hμ hsep1 y with hM1 | hM2 <;> linarith
    obtain ⟨ξ, hξ_nn, hξ_ne, hsep2⟩ :=
      exists_nonneg_sep_of_zero_notMem_add_posOrthant Ψ hconv2 h0_notMem2
    let ξ₁ : ℝ := ξ 0; let ξ₂ : ℝ := ξ 1
    have hξ1_nn : 0 ≤ ξ₁ := hξ_nn 0; have hξ2_nn : 0 ≤ ξ₂ := hξ_nn 1
    have hξ_sum_pos : 0 < ξ₁ + ξ₂ := by
      by_contra! hle
      have z0 : ξ 0 = 0 := by dsimp [ξ₁, ξ₂] at *; linarith
      have z1 : ξ 1 = 0 := by dsimp [ξ₁, ξ₂] at *; linarith
      apply hξ_ne; ext i; fin_cases i
      · exact z0
      · exact z1
    let lam₀' : ℝ := lam 0 * (ξ₁ + ξ₂)
    let lam₁' : ℝ := (lam 1 + lam 2) * (ξ₁ + ξ₂)
    let lam₂' : ℝ := (lam 3 + lam 4) * (ξ₁ + ξ₂)
    let μ_β : ℝ := (ξ₁ * μ₁ + ξ₂ * μ₂) / (ξ₁ + ξ₂)
    let μ_α : ℝ := (ξ₁ * μ₂ + ξ₂ * μ₁) / (ξ₁ + ξ₂)
    let δ_β : ℝ := if lam 1 + lam 2 = 0 then δ₁ else (lam 1 * δ₁ + lam 2 * δ₂) / (lam 1 + lam 2)
    let δ_α : ℝ := if lam 3 + lam 4 = 0 then δ₁ else (lam 3 * δ₁ + lam 4 * δ₂) / (lam 3 + lam 4)
    have hlam0 := hlam_nn 0; have hlam1 := hlam_nn 1; have hlam2 := hlam_nn 2
    have hlam3 := hlam_nn 3; have hlam4 := hlam_nn 4
    have hne' : (lam₀', lam₁', lam₂') ≠ (0, 0, 0) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨heq0, heq12⟩
      rcases Prod.mk.inj heq12 with ⟨heq1, heq2⟩
      dsimp [lam₀', lam₁', lam₂'] at heq0 heq1 heq2
      have z0 : lam 0 = 0 := by nlinarith
      have z12 : lam 1 + lam 2 = 0 := by nlinarith
      have z34 : lam 3 + lam 4 = 0 := by nlinarith
      have z1 : lam 1 = 0 := by linarith
      have z2 : lam 2 = 0 := by linarith
      have z3 : lam 3 = 0 := by linarith
      have z4 : lam 4 = 0 := by linarith
      apply hlam_ne; ext i; fin_cases i
      · exact z0
      · exact z1
      · exact z2
      · exact z3
      · exact z4
    have hμβ_mem : μ_β ∈ Set.Icc μ₁ μ₂ :=
      ⟨(le_div_iff₀ hξ_sum_pos).mpr (by nlinarith), (div_le_iff₀ hξ_sum_pos).mpr (by nlinarith)⟩
    have hμα_mem : μ_α ∈ Set.Icc μ₁ μ₂ :=
      ⟨(le_div_iff₀ hξ_sum_pos).mpr (by nlinarith), (div_le_iff₀ hξ_sum_pos).mpr (by nlinarith)⟩
    have hδβ_mem : δ_β ∈ Set.Icc δ₁ δ₂ := by
      dsimp [δ_β]; split_ifs with h12
      · exact ⟨le_rfl, hδ⟩
      · have hp : 0 < lam 1 + lam 2 := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        exact ⟨(le_div_iff₀ hp).mpr (by nlinarith), (div_le_iff₀ hp).mpr (by nlinarith)⟩
    have hδα_mem : δ_α ∈ Set.Icc δ₁ δ₂ := by
      dsimp [δ_α]; split_ifs with h34
      · exact ⟨le_rfl, hδ⟩
      · have hp : 0 < lam 3 + lam 4 := lt_of_le_of_ne (by linarith) (Ne.symm h34)
        exact ⟨(le_div_iff₀ hp).mpr (by nlinarith), (div_le_iff₀ hp).mpr (by nlinarith)⟩
    have hμ_sum : μ_α + μ_β = μ₁ + μ₂ := by
      dsimp [μ_α, μ_β]; field_simp [hξ_sum_pos.ne']; ring
    have hμβ_clear : (ξ₁ + ξ₂) * μ_β = ξ₁ * μ₁ + ξ₂ * μ₂ := mul_div_cancel₀ _ hξ_sum_pos.ne'
    have hμα_clear : (ξ₁ + ξ₂) * μ_α = ξ₁ * μ₂ + ξ₂ * μ₁ := mul_div_cancel₀ _ hξ_sum_pos.ne'
    have hδβ_clear : (lam 1 + lam 2) * δ_β = lam 1 * δ₁ + lam 2 * δ₂ := by
      dsimp [δ_β]; split_ifs with h12
      · have z1 : lam 1 = 0 := by linarith
        have z2 : lam 2 = 0 := by linarith
        simp [z1, z2]
      · exact mul_div_cancel₀ _ h12
    have hδα_clear : (lam 3 + lam 4) * δ_α = lam 3 * δ₁ + lam 4 * δ₂ := by
      dsimp [δ_α]; split_ifs with h34
      · have z3 : lam 3 = 0 := by linarith
        have z4 : lam 4 = 0 := by linarith
        simp [z3, z4]
      · exact mul_div_cancel₀ _ h34
    refine ⟨lam₀', lam₁', lam₂', by positivity, by positivity, by positivity, hne',
      μ_α, hμα_mem, μ_β, hμβ_mem, δ_α, hδα_mem, δ_β, hδβ_mem, hμ_sum, fun x ↦ ?_⟩
    let y : Fin n ⊕ Unit → ℝ := x ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)
    have hy2 := hsep2 y
    rw [Fin.sum_univ_two] at hy2
    simp only [Ψ, Matrix.cons_val_zero, Matrix.cons_val_one] at hy2
    change 0 ≤ ξ₁ * (y ⬝ᵥ M₁ *ᵥ y) + ξ₂ * (y ⬝ᵥ M₂ *ᵥ y) at hy2
    have hM1y : y ⬝ᵥ M₁ *ᵥ y =
        lam 0 * (2 * (quadObj A a x + γ)) +
          lam 1 * (2 * (paramConstraint B₁ B₂ b₁ b₂ μ₁ δ₁ x - β)) +
          lam 2 * (2 * (paramConstraint B₁ B₂ b₁ b₂ μ₁ δ₂ x - β)) -
          lam 3 * (2 * (paramConstraint B₁ B₂ b₁ b₂ μ₂ δ₁ x - α)) -
          lam 4 * (2 * (paramConstraint B₁ B₂ b₁ b₂ μ₂ δ₂ x - α)) := by
      simp only [M₁, y, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_add, dotProduct_smul, smul_eq_mul, sumElim_one_homogObj, sumElim_one_homogCorner]
    have hM2y : y ⬝ᵥ M₂ *ᵥ y =
        lam 0 * (2 * (quadObj A a x + γ)) +
          lam 1 * (2 * (paramConstraint B₁ B₂ b₁ b₂ μ₂ δ₁ x - β)) +
          lam 2 * (2 * (paramConstraint B₁ B₂ b₁ b₂ μ₂ δ₂ x - β)) -
          lam 3 * (2 * (paramConstraint B₁ B₂ b₁ b₂ μ₁ δ₁ x - α)) -
          lam 4 * (2 * (paramConstraint B₁ B₂ b₁ b₂ μ₁ δ₂ x - α)) := by
      simp only [M₂, y, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_add, dotProduct_smul, smul_eq_mul, sumElim_one_homogObj, sumElim_one_homogCorner]
    have hident :
        twoSidedLagrangian A B₁ B₂ a b₁ b₂ γ α β lam₀' lam₁' lam₂' μ_α μ_β δ_α δ_β x =
          (1 / 2 : ℝ) * (ξ₁ * (y ⬝ᵥ M₁ *ᵥ y) + ξ₂ * (y ⬝ᵥ M₂ *ᵥ y)) := by
      rw [hM1y, hM2y, twoSidedLagrangian_apply]
      simp only [paramConstraint_expand]
      exact lagrangian_combo_identity (quadObj A a x + γ) ((1 / 2 : ℝ) * (x ⬝ᵥ B₁ *ᵥ x))
        ((1 / 2 : ℝ) * (x ⬝ᵥ B₂ *ᵥ x)) (b₁ ⬝ᵥ x) (b₂ ⬝ᵥ x) α β μ₁ μ₂ δ₁ δ₂
        (lam 0) (lam 1) (lam 2) (lam 3) (lam 4) ξ₁ ξ₂ μ_α μ_β δ_α δ_β
        hμβ_clear hμα_clear hδβ_clear hδα_clear
    rw [hident]
    linarith
  · rintro ⟨lam₀, lam₁, lam₂, hlam0, hlam1, hlam2, hne,
        μ_α, hμα, μ_β, hμβ, δ_α, hδα, δ_β, hδβ, _, hL⟩ ⟨x, hobj, hcon⟩
    have hβ_lt : paramConstraint B₁ B₂ b₁ b₂ μ_β δ_β x - β < 0 := by
      linarith [(hcon μ_β hμβ δ_β hδβ).2]
    have hα_lt : α - paramConstraint B₁ B₂ b₁ b₂ μ_α δ_α x < 0 := by
      linarith [(hcon μ_α hμα δ_α hδα).1]
    have hLx := hL x
    rw [twoSidedLagrangian_apply] at hLx
    have z0 : lam₀ = 0 := by nlinarith
    have z1 : lam₁ = 0 := by nlinarith
    have z2 : lam₂ = 0 := by nlinarith
    exact hne (by simp [z0, z1, z2])

/-- **Two-sided robust theorem of the alternative (exclusive-or form)**: for symmetric matrices
`A, B₁, B₂` and nonempty intervals `[μ₁, μ₂]` and `[δ₁, δ₂]`, if `omegaW` is convex, then
exactly one (`Xor`) of the strict primal system `(a)` and the dual Lagrangian certificate `(b)`
with `μ_α + μ_β = μ₁ + μ₂` holds. -/
theorem robust_alternative {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} {a b₁ b₂ : Fin n → ℝ}
    {γ α β μ₁ μ₂ δ₁ δ₂ : ℝ} (hA : A.IsSymm) (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm)
    (hμ : μ₁ ≤ μ₂) (hδ : δ₁ ≤ δ₂)
    (hΩ : Convex ℝ (omegaW A B₁ B₂ a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂)) :
    Xor
      (∃ x : Fin n → ℝ,
        quadObj A a x + γ < 0 ∧
          ∀ μ ∈ Set.Icc μ₁ μ₂, ∀ δ ∈ Set.Icc δ₁ δ₂,
            α < paramConstraint B₁ B₂ b₁ b₂ μ δ x ∧ paramConstraint B₁ B₂ b₁ b₂ μ δ x < β)
      (∃ lam₀ lam₁ lam₂ : ℝ,
        0 ≤ lam₀ ∧ 0 ≤ lam₁ ∧ 0 ≤ lam₂ ∧ (lam₀, lam₁, lam₂) ≠ (0, 0, 0) ∧
        ∃ μ_α ∈ Set.Icc μ₁ μ₂, ∃ μ_β ∈ Set.Icc μ₁ μ₂,
        ∃ δ_α ∈ Set.Icc δ₁ δ₂, ∃ δ_β ∈ Set.Icc δ₁ δ₂,
          μ_α + μ_β = μ₁ + μ₂ ∧
          ∀ x : Fin n → ℝ,
            0 ≤ twoSidedLagrangian A B₁ B₂ a b₁ b₂ γ α β lam₀ lam₁ lam₂ μ_α μ_β δ_α δ_β x) := by
  have hiff := robust_alternative_iff_not hA hB₁ hB₂ hμ hδ hΩ
  by_cases ha :
      ∃ x : Fin n → ℝ,
        quadObj A a x + γ < 0 ∧
          ∀ μ ∈ Set.Icc μ₁ μ₂, ∀ δ ∈ Set.Icc δ₁ δ₂,
            α < paramConstraint B₁ B₂ b₁ b₂ μ δ x ∧ paramConstraint B₁ B₂ b₁ b₂ μ δ x < β
  · exact Or.inl ⟨ha, fun hb ↦ hiff.mpr hb ha⟩
  · exact Or.inr ⟨hiff.mp ha, ha⟩

/-- **Repaired semidefinite and stationary-point equivalence for `twoSidedLagrangian`**: when
`A, B₁, B₂` are symmetric, `twoSidedLagrangian` is nonnegative on all of `Fin n → ℝ` if and only
if its Hessian matrix `lam₀ • A + lam₁ • (B₁ + μ_β • B₂) - lam₂ • (B₁ + μ_α • B₂)` is positive
semidefinite and there exists a stationary point `x_bar : Fin n → ℝ` solving
`(lam₀ • A + lam₁ • (B₁ + μ_β • B₂) - lam₂ • (B₁ + μ_α • B₂)) *ᵥ x_bar +
(lam₀ • a + lam₁ • (b₁ + δ_β • b₂) - lam₂ • (b₁ + δ_α • b₂)) = 0` at which
`twoSidedLagrangian` is nonnegative. -/
theorem repaired_twoSidedLagrangian_nonneg_iff {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm) (a b₁ b₂ : Fin n → ℝ)
    (γ α β lam₀ lam₁ lam₂ μ_α μ_β δ_α δ_β : ℝ) :
    (∀ x : Fin n → ℝ,
        0 ≤ twoSidedLagrangian A B₁ B₂ a b₁ b₂ γ α β lam₀ lam₁ lam₂ μ_α μ_β δ_α δ_β x) ↔
      (lam₀ • A + lam₁ • (B₁ + μ_β • B₂) - lam₂ • (B₁ + μ_α • B₂)).PosSemidef ∧
        ∃ x_bar : Fin n → ℝ,
          (lam₀ • A + lam₁ • (B₁ + μ_β • B₂) - lam₂ • (B₁ + μ_α • B₂)) *ᵥ x_bar +
              (lam₀ • a + lam₁ • (b₁ + δ_β • b₂) - lam₂ • (b₁ + δ_α • b₂)) = 0 ∧
            0 ≤ twoSidedLagrangian A B₁ B₂ a b₁ b₂ γ α β lam₀ lam₁ lam₂ μ_α μ_β δ_α δ_β x_bar := by
  have hQ : (lam₀ • A + lam₁ • (B₁ + μ_β • B₂) - lam₂ • (B₁ + μ_α • B₂)).IsSymm :=
    ((hA.smul lam₀).add ((hB₁.add (hB₂.smul μ_β)).smul lam₁)).sub
      ((hB₁.add (hB₂.smul μ_α)).smul lam₂)
  simp_rw [twoSidedLagrangian_eq_quad]
  exact quad_nonneg_forall_iff_posSemidef_and_stationary hQ
    (lam₀ • a + lam₁ • (b₁ + δ_β • b₂) - lam₂ • (b₁ + δ_α • b₂))
    (lam₀ * γ - lam₁ * β + lam₂ * α)

end RobustAlternative

end Papers.arxiv_2210_02369
