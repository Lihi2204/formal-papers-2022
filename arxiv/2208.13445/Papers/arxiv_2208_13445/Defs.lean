module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Biefel and Martin Schmidt,
   "On the Relation Between Affinely Adjustable Robust Linear Complementarity and Mixed-Integer
   Linear Feasibility Problems", arXiv:2208.13445 (v3), https://arxiv.org/abs/2208.13445.
   Original paper copyright (c) 2022 Christian Biefel and Martin Schmidt, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PrincipalSubmatrix.Basic
public import PaperLib.Optimization.Complementarity.Copositive
public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import Mathlib.Analysis.Convex.Intrinsic

import TauCeti.Analysis.Convex.Intrinsic

/-!
# Affinely Adjustable Robust Linear Complementarity Definitions and Preliminaries

This module formalizes the problem definitions, index-set submatrix operations, relative-interior
perturbation lemmas, and polyhedral linear-programming duality characterizations for affinely
adjustable robust linear complementarity problems (AAR-LCPs) from Christian Biefel and Martin
Schmidt, *"On the Relation Between Affinely Adjustable Robust Linear Complementarity and
Mixed-Integer Linear Feasibility Problems"* (`arXiv:2208.13445v3`).

Given $M \in \mathbb{R}^{n \times n}$, $q \in \mathbb{R}^n$, perturbation matrix
$T \in \mathbb{R}^{n \times k}$, and uncertainty set $\mathcal{U} \subseteq \mathbb{R}^k$, an
affine decision rule $z(u) = D u + r$ is an AAR-LCP solution if for every $u \in \mathcal{U}$,
$$0 \le D u + r \perp M D u + M r + q + T u \ge 0.$$

## Main declarations

- **Deterministic LCP solution set**: `Papers.arxiv_2208_13445.lcpSolSet`,
  `Papers.arxiv_2208_13445.lcpSolSet_def`, `Papers.arxiv_2208_13445.mem_lcpSolSet`,
  `Papers.arxiv_2208_13445.mem_lcpSolSet_iff_dotProduct`,
  `Papers.arxiv_2208_13445.lcpSolSet_eq_ncpSolutionSet`,
  `Papers.arxiv_2208_13445.isClosed_lcpSolSet`.
- **Affine decision rules and AAR-LCP solutions**:
  `Papers.arxiv_2208_13445.affineDecisionRule`,
  `Papers.arxiv_2208_13445.affineDecisionRule_def`,
  `Papers.arxiv_2208_13445.affineDecisionRule_apply`,
  `Papers.arxiv_2208_13445.affineDecisionRule_zero`,
  `Papers.arxiv_2208_13445.mulVec_affine_slack_eq`,
  `Papers.arxiv_2208_13445.affine_slack_eq_add_mulVec_add`,
  `Papers.arxiv_2208_13445.IsAARLCPSolution`,
  `Papers.arxiv_2208_13445.isAARLCPSolution_def`,
  `Papers.arxiv_2208_13445.isAARLCPSolution_iff`,
  `Papers.arxiv_2208_13445.isAARLCPSolution_iff_explicit`,
  `Papers.arxiv_2208_13445.IsAARLCPSolution.decision_nonneg`,
  `Papers.arxiv_2208_13445.IsAARLCPSolution.slack_nonneg`,
  `Papers.arxiv_2208_13445.IsAARLCPSolution.mul_eq_zero`,
  `Papers.arxiv_2208_13445.IsAARLCPSolution.dotProduct_eq_zero`,
  `Papers.arxiv_2208_13445.IsAARLCPSolution.nominal_isLCPSolution`,
  `Papers.arxiv_2208_13445.nominal_nonneg_of_forall_mem_add_nonneg`.
- **Here-and-now (non-adjustable) variables**: `Papers.arxiv_2208_13445.HasFixedFirstRows`,
  `Papers.arxiv_2208_13445.hasFixedFirstRows_def`,
  `Papers.arxiv_2208_13445.hasFixedFirstRows_iff`,
  `Papers.arxiv_2208_13445.hasFixedFirstRows_zero`,
  `Papers.arxiv_2208_13445.hasFixedFirstRows_zero_matrix`,
  `Papers.arxiv_2208_13445.HasFixedFirstRows.mono`,
  `Papers.arxiv_2208_13445.hasFixedFirstRows_iff_submatrix_eq_zero`,
  `Papers.arxiv_2208_13445.HasFixedFirstRows.mulVec_apply_eq_zero`,
  `Papers.arxiv_2208_13445.HasFixedFirstRows.affineDecisionRule_apply`.
- **Index-set subvectors and submatrices**: `Papers.arxiv_2208_13445.subvec`,
  `Papers.arxiv_2208_13445.subvec_def`, `Papers.arxiv_2208_13445.subvec_apply`,
  `Papers.arxiv_2208_13445.subvec_zero`, `Papers.arxiv_2208_13445.subvec_add`,
  `Papers.arxiv_2208_13445.subvec_smul`, `Papers.arxiv_2208_13445.subvec_eq_zero_iff`,
  `Papers.arxiv_2208_13445.rowSubmatrix`, `Papers.arxiv_2208_13445.rowSubmatrix_def`,
  `Papers.arxiv_2208_13445.rowSubmatrix_apply`,
  `Papers.arxiv_2208_13445.rowSubmatrix_mulVec`, `Papers.arxiv_2208_13445.rowSubmatrix_mul`,
  `Papers.arxiv_2208_13445.rowSubmatrix_add`, `Papers.arxiv_2208_13445.submat`,
  `Papers.arxiv_2208_13445.submat_def`, `Papers.arxiv_2208_13445.submat_apply`,
  `Papers.arxiv_2208_13445.hasFixedFirstRows_iff_rowSubmatrix_eq_zero`,
  `Papers.arxiv_2208_13445.rowSubmatrix_mulVec_add_subvec_eq_zero_iff`,
  `Papers.arxiv_2208_13445.rowSubmatrix_mul_add_mulVec_eq_zero_iff` (principal submatrices use
  `Matrix.principalSubmatrix` imported from
  `PaperLib.LinearAlgebra.Matrix.PrincipalSubmatrix.Basic`).
- **Relative-interior and linear-hull lemmas**:
  `Papers.arxiv_2208_13445.zero_mem_of_zero_mem_intrinsicInterior`,
  `Papers.arxiv_2208_13445.direction_affineSpan_eq_span_of_zero_mem`,
  `Papers.arxiv_2208_13445.direction_affineSpan_eq_span_of_zero_mem_intrinsicInterior`,
  `Papers.arxiv_2208_13445.exists_pos_smul_mem_and_forall_pos_of_zero_mem_intrinsicInterior`,
  `Papers.arxiv_2208_13445.affine_coord_eq_zero_of_nonneg_of_not_mem_posSupport`,
  `Papers.arxiv_2208_13445.span_basis_vanish_iff`,
  `Papers.arxiv_2208_13445.span_basis_vanish_on_iff`.
- **Polyhedral uncertainty sets and LP duality**:
  `Papers.arxiv_2208_13445.polyhedralUncertaintySet`,
  `Papers.arxiv_2208_13445.polyhedralUncertaintySet_def`,
  `Papers.arxiv_2208_13445.mem_polyhedralUncertaintySet_iff`,
  `Papers.arxiv_2208_13445.zero_mem_polyhedralUncertaintySet_iff`,
  `Papers.arxiv_2208_13445.polyhedralUncertaintySet_eq_matrixPolyhedron`,
  `Papers.arxiv_2208_13445.convex_polyhedralUncertaintySet`,
  `Papers.arxiv_2208_13445.isClosed_polyhedralUncertaintySet`,
  `Papers.arxiv_2208_13445.forall_mem_polyhedralUncertaintySet_dotProduct_add_nonneg_of_exists`,
  `Papers.arxiv_2208_13445.forall_mem_polyhedralUncertaintySet_dotProduct_add_nonneg_iff`,
  `Papers.arxiv_2208_13445.forall_mem_polyhedralUncertaintySet_mulVec_add_nonneg_of_exists`,
  `Papers.arxiv_2208_13445.forall_mem_polyhedralUncertaintySet_mulVec_add_nonneg_iff`.
- **Concrete `Fin 2` sanity benchmarks**:
  `Papers.arxiv_2208_13445.witness_polyhedralUncertaintySet_fin_two`,
  `Papers.arxiv_2208_13445.witness_isAARLCPSolution_and_fixedRows_fin_two`,
  `Papers.arxiv_2208_13445.witness_not_isAARLCPSolution_static_fin_two`.

## Source correspondence

- `arXiv:2208.13445v3`, Section 1:
  - Equations (1)–(2): `Complementarity.IsLCPSolution` (imported from
    `PaperLib.Optimization.Complementarity.Basic`), `Papers.arxiv_2208_13445.lcpSolSet`,
    `Papers.arxiv_2208_13445.mem_lcpSolSet_iff_dotProduct`.
- `arXiv:2208.13445v3`, Section 2:
  - Equation (4): `Papers.arxiv_2208_13445.affineDecisionRule`,
    `Papers.arxiv_2208_13445.IsAARLCPSolution`,
    `Papers.arxiv_2208_13445.isAARLCPSolution_iff_explicit`, and its nonnegativity,
    complementarity, and nominal-solution projections.
  - Here-and-now variables ($D_{[h], \cdot} = 0$): `Papers.arxiv_2208_13445.HasFixedFirstRows`,
    `Papers.arxiv_2208_13445.hasFixedFirstRows_iff_submatrix_eq_zero`,
    `Papers.arxiv_2208_13445.HasFixedFirstRows.affineDecisionRule_apply`.
  - Submatrix and subvector notation ($A_{I, J}$, $b_I$, $A_I$, $A_{I, \cdot}$):
    `Papers.arxiv_2208_13445.subvec`, `Papers.arxiv_2208_13445.rowSubmatrix`,
    `Papers.arxiv_2208_13445.submat`, `Matrix.principalSubmatrix`,
    `Papers.arxiv_2208_13445.rowSubmatrix_mulVec_add_subvec_eq_zero_iff`,
    `Papers.arxiv_2208_13445.rowSubmatrix_mul_add_mulVec_eq_zero_iff`.
- `arXiv:2208.13445v3`, Section 3 foundational tools:
  - Relative-interior rays ($0 \in \mathrm{relint}(\mathcal{U})$) and linear-hull basis vanishing:
    `Papers.arxiv_2208_13445.exists_pos_smul_mem_and_forall_pos_of_zero_mem_intrinsicInterior`,
    `Papers.arxiv_2208_13445.affine_coord_eq_zero_of_nonneg_of_not_mem_posSupport`,
    `Papers.arxiv_2208_13445.span_basis_vanish_iff`,
    `Papers.arxiv_2208_13445.span_basis_vanish_on_iff`.
  - Polyhedral uncertainty sets $\mathcal{U} = \{u \in \mathbb{R}^k : \Theta u \ge \zeta\}$ and
    strong LP duality: `Papers.arxiv_2208_13445.polyhedralUncertaintySet`,
    `Papers.arxiv_2208_13445.forall_mem_polyhedralUncertaintySet_dotProduct_add_nonneg_iff`,
    `Papers.arxiv_2208_13445.forall_mem_polyhedralUncertaintySet_mulVec_add_nonneg_iff`.
-/

public section

namespace Papers.arxiv_2208_13445

open Complementarity Filter Matrix
open scoped Topology

/-! ### 1. Deterministic LCP solution set -/

section DeterministicLCP

variable {ι : Type*} [Fintype ι]

/-- The solution set $\mathrm{SOL}(q, M) = \{z \mid 0 \le z \perp M z + q \ge 0\}$ of the
deterministic linear complementarity problem defined by `M : Matrix ι ι ℝ` and `q : ι → ℝ`. -/
@[expose] def lcpSolSet (M : Matrix ι ι ℝ) (q : ι → ℝ) : Set (ι → ℝ) :=
  {z | IsLCPSolution M q z}

/-- Definitional expansion of `Papers.arxiv_2208_13445.lcpSolSet`. -/
theorem lcpSolSet_def (M : Matrix ι ι ℝ) (q : ι → ℝ) :
    lcpSolSet M q = {z | IsLCPSolution M q z} := by
  rfl

/-- Membership in `Papers.arxiv_2208_13445.lcpSolSet M q` holds if and only if
`IsLCPSolution M q z`. -/
@[simp, grind =]
theorem mem_lcpSolSet {M : Matrix ι ι ℝ} {q z : ι → ℝ} :
    z ∈ lcpSolSet M q ↔ IsLCPSolution M q z :=
  Iff.rfl

/-- Dot-product characterization of membership in `Papers.arxiv_2208_13445.lcpSolSet M q`:
`z ≥ 0`, `M *ᵥ z + q ≥ 0`, and `z ⬝ᵥ (M *ᵥ z + q) = 0`. -/
theorem mem_lcpSolSet_iff_dotProduct {M : Matrix ι ι ℝ} {q z : ι → ℝ} :
    z ∈ lcpSolSet M q ↔
      (∀ i, 0 ≤ z i) ∧ (∀ i, 0 ≤ (M *ᵥ z + q) i) ∧ z ⬝ᵥ (M *ᵥ z + q) = 0 := by
  rw [mem_lcpSolSet, isLCPSolution_iff_dotProduct_eq_zero]

/-- `Papers.arxiv_2208_13445.lcpSolSet M q` coincides with `Complementarity.ncpSolutionSet` for
the affine map `z ↦ M *ᵥ z + q`. -/
theorem lcpSolSet_eq_ncpSolutionSet (M : Matrix ι ι ℝ) (q : ι → ℝ) :
    lcpSolSet M q = ncpSolutionSet (fun z ↦ M *ᵥ z + q) := by
  ext z
  rw [mem_lcpSolSet, mem_ncpSolutionSet, isLCPSolution_def]

/-- The deterministic LCP solution set `Papers.arxiv_2208_13445.lcpSolSet M q` is closed. -/
theorem isClosed_lcpSolSet (M : Matrix ι ι ℝ) (q : ι → ℝ) :
    IsClosed (lcpSolSet M q) := by
  rw [lcpSolSet_eq_ncpSolutionSet]
  refine isClosed_ncpSolutionSet ?_
  have hcont : Continuous (fun z : ι → ℝ ↦ M *ᵥ z + q) := by
    refine continuous_pi fun i ↦ ?_
    change Continuous fun z : ι → ℝ ↦ (∑ j : ι, M i j * z j) + q i
    fun_prop
  exact hcont.continuousOn

end DeterministicLCP

/-! ### 2. Affine decision rules and AAR-LCP solutions -/

section AffineDecisionRule

variable {ι κ : Type*} [Fintype κ]

/-- The affine decision rule $z(u) = D u + r$ associated with sensitivity matrix
`D : Matrix ι κ ℝ` and nominal decision vector `r : ι → ℝ`. -/
@[expose] def affineDecisionRule (D : Matrix ι κ ℝ) (r : ι → ℝ) (u : κ → ℝ) : ι → ℝ :=
  D *ᵥ u + r

/-- Definitional equality for `Papers.arxiv_2208_13445.affineDecisionRule`. -/
theorem affineDecisionRule_def (D : Matrix ι κ ℝ) (r : ι → ℝ) (u : κ → ℝ) :
    affineDecisionRule D r u = D *ᵥ u + r := by
  rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2208_13445.affineDecisionRule`. -/
@[simp, grind =]
theorem affineDecisionRule_apply (D : Matrix ι κ ℝ) (r : ι → ℝ) (u : κ → ℝ) (i : ι) :
    affineDecisionRule D r u i = (D *ᵥ u) i + r i := by
  rfl

/-- Evaluating an affine decision rule at zero uncertainty `0` yields the nominal vector `r`. -/
@[simp]
theorem affineDecisionRule_zero (D : Matrix ι κ ℝ) (r : ι → ℝ) :
    affineDecisionRule D r 0 = r := by
  rw [affineDecisionRule_def, mulVec_zero, zero_add]

/-- If `0 ∈ U` and `D *ᵥ u + r ≥ 0` for all `u ∈ U`, then the nominal vector `r` is nonnegative. -/
theorem nominal_nonneg_of_forall_mem_add_nonneg {U : Set (κ → ℝ)} {D : Matrix ι κ ℝ} {r : ι → ℝ}
    (h0 : (0 : κ → ℝ) ∈ U) (hz : ∀ u ∈ U, 0 ≤ D *ᵥ u + r) : 0 ≤ r := by
  simpa using hz 0 h0

end AffineDecisionRule

section AARLCP

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Expansion of the perturbed LCP slack vector along an affine decision rule:
`M *ᵥ (D *ᵥ u + r) + (q + T *ᵥ u) = (M * D) *ᵥ u + M *ᵥ r + q + T *ᵥ u`. -/
theorem mulVec_affine_slack_eq (M : Matrix ι ι ℝ) (q : ι → ℝ) (T D : Matrix ι κ ℝ)
    (r : ι → ℝ) (u : κ → ℝ) :
    M *ᵥ (D *ᵥ u + r) + (q + T *ᵥ u) = (M * D) *ᵥ u + M *ᵥ r + q + T *ᵥ u := by
  rw [mulVec_add, mulVec_mulVec]
  abel

/-- Grouping of `(M * D) *ᵥ u + M *ᵥ r + q + T *ᵥ u` into its uncertainty-linear term
`(M * D + T) *ᵥ u` and nominal slack `M *ᵥ r + q`. -/
theorem affine_slack_eq_add_mulVec_add (M : Matrix ι ι ℝ) (q : ι → ℝ) (T D : Matrix ι κ ℝ)
    (r : ι → ℝ) (u : κ → ℝ) :
    (M * D) *ᵥ u + M *ᵥ r + q + T *ᵥ u = (M * D + T) *ᵥ u + (M *ᵥ r + q) := by
  rw [add_mulVec]
  abel

/-- A pair `(D, r)` defines an **affinely adjustable robust LCP solution** (`AAR-LCP`) for
`(M, q, T, U)` if for every uncertainty realization `u ∈ U`, `D *ᵥ u + r` solves the perturbed
linear complementarity problem `LCP(M, q + T *ᵥ u)`. -/
@[expose] def IsAARLCPSolution (M : Matrix ι ι ℝ) (q : ι → ℝ) (T : Matrix ι κ ℝ) (U : Set (κ → ℝ))
    (D : Matrix ι κ ℝ) (r : ι → ℝ) : Prop :=
  ∀ u ∈ U, IsLCPSolution M (q + T *ᵥ u) (D *ᵥ u + r)

/-- Definitional expansion of `Papers.arxiv_2208_13445.IsAARLCPSolution`. -/
theorem isAARLCPSolution_def (M : Matrix ι ι ℝ) (q : ι → ℝ) (T : Matrix ι κ ℝ) (U : Set (κ → ℝ))
    (D : Matrix ι κ ℝ) (r : ι → ℝ) :
    IsAARLCPSolution M q T U D r ↔ ∀ u ∈ U, IsLCPSolution M (q + T *ᵥ u) (D *ᵥ u + r) :=
  Iff.rfl

/-- Logical equivalence unfolding `Papers.arxiv_2208_13445.IsAARLCPSolution`. -/
@[simp, grind =]
theorem isAARLCPSolution_iff {M : Matrix ι ι ℝ} {q : ι → ℝ} {T : Matrix ι κ ℝ} {U : Set (κ → ℝ)}
    {D : Matrix ι κ ℝ} {r : ι → ℝ} :
    IsAARLCPSolution M q T U D r ↔ ∀ u ∈ U, IsLCPSolution M (q + T *ᵥ u) (D *ᵥ u + r) :=
  Iff.rfl

/-- Explicit expanded characterization of `Papers.arxiv_2208_13445.IsAARLCPSolution`:
$0 \le D u + r \perp (M D) u + M r + q + T u \ge 0$ for all $u \in \mathcal{U}$. -/
theorem isAARLCPSolution_iff_explicit {M : Matrix ι ι ℝ} {q : ι → ℝ} {T : Matrix ι κ ℝ}
    {U : Set (κ → ℝ)} {D : Matrix ι κ ℝ} {r : ι → ℝ} :
    IsAARLCPSolution M q T U D r ↔
      ∀ u ∈ U, (∀ i, 0 ≤ (D *ᵥ u + r) i) ∧
        (∀ i, 0 ≤ ((M * D) *ᵥ u + M *ᵥ r + q + T *ᵥ u) i) ∧
        (D *ᵥ u + r) ⬝ᵥ ((M * D) *ᵥ u + M *ᵥ r + q + T *ᵥ u) = 0 := by
  rw [isAARLCPSolution_def]
  refine forall₂_congr fun u _ ↦ ?_
  rw [isLCPSolution_iff_dotProduct_eq_zero, mulVec_affine_slack_eq]

/-- Decision nonnegativity `0 ≤ (D *ᵥ u + r) i` for an AAR-LCP solution at `u ∈ U`. -/
theorem IsAARLCPSolution.decision_nonneg {M : Matrix ι ι ℝ} {q : ι → ℝ} {T : Matrix ι κ ℝ}
    {U : Set (κ → ℝ)} {D : Matrix ι κ ℝ} {r : ι → ℝ}
    (hsol : IsAARLCPSolution M q T U D r) {u : κ → ℝ} (hu : u ∈ U) (i : ι) :
    0 ≤ (D *ᵥ u + r) i :=
  (isLCPSolution_iff.mp (hsol u hu)).1 i

/-- Slack nonnegativity `0 ≤ ((M * D) *ᵥ u + M *ᵥ r + q + T *ᵥ u) i` for an AAR-LCP solution at
`u ∈ U`. -/
theorem IsAARLCPSolution.slack_nonneg {M : Matrix ι ι ℝ} {q : ι → ℝ} {T : Matrix ι κ ℝ}
    {U : Set (κ → ℝ)} {D : Matrix ι κ ℝ} {r : ι → ℝ}
    (hsol : IsAARLCPSolution M q T U D r) {u : κ → ℝ} (hu : u ∈ U) (i : ι) :
    0 ≤ ((M * D) *ᵥ u + M *ᵥ r + q + T *ᵥ u) i := by
  rw [← mulVec_affine_slack_eq]
  exact (isLCPSolution_iff.mp (hsol u hu)).2.1 i

/-- Coordinatewise complementarity product vanishing for an AAR-LCP solution at `u ∈ U`. -/
theorem IsAARLCPSolution.mul_eq_zero {M : Matrix ι ι ℝ} {q : ι → ℝ} {T : Matrix ι κ ℝ}
    {U : Set (κ → ℝ)} {D : Matrix ι κ ℝ} {r : ι → ℝ}
    (hsol : IsAARLCPSolution M q T U D r) {u : κ → ℝ} (hu : u ∈ U) (i : ι) :
    (D *ᵥ u + r) i * ((M * D) *ᵥ u + M *ᵥ r + q + T *ᵥ u) i = 0 := by
  rw [← mulVec_affine_slack_eq]
  exact (isLCPSolution_iff.mp (hsol u hu)).2.2 i

/-- Dot-product complementarity `(D *ᵥ u + r) ⬝ᵥ ((M * D) *ᵥ u + M *ᵥ r + q + T *ᵥ u) = 0` for an
AAR-LCP solution at `u ∈ U`. -/
theorem IsAARLCPSolution.dotProduct_eq_zero {M : Matrix ι ι ℝ} {q : ι → ℝ} {T : Matrix ι κ ℝ}
    {U : Set (κ → ℝ)} {D : Matrix ι κ ℝ} {r : ι → ℝ}
    (hsol : IsAARLCPSolution M q T U D r) {u : κ → ℝ} (hu : u ∈ U) :
    (D *ᵥ u + r) ⬝ᵥ ((M * D) *ᵥ u + M *ᵥ r + q + T *ᵥ u) = 0 :=
  (isAARLCPSolution_iff_explicit.mp hsol u hu).2.2

/-- Whenever `0 ∈ U`, the constant term `r` of any AAR-LCP solution `(D, r)` solves the nominal
deterministic problem `LCP(M, q)`. -/
theorem IsAARLCPSolution.nominal_isLCPSolution {M : Matrix ι ι ℝ} {q : ι → ℝ} {T : Matrix ι κ ℝ}
    {U : Set (κ → ℝ)} {D : Matrix ι κ ℝ} {r : ι → ℝ}
    (hsol : IsAARLCPSolution M q T U D r) (h0 : (0 : κ → ℝ) ∈ U) :
    IsLCPSolution M q r := by
  simpa using hsol 0 h0

end AARLCP

/-! ### 3. Here-and-now (non-adjustable) variables -/

section HereAndNow

/-- A sensitivity matrix `D : Matrix (Fin n) (Fin k) ℝ` fixes the first `h` decision variables as
here-and-now (non-adjustable) variables if `D i j = 0` for all `i : Fin n` with `(i : ℕ) < h` and
all `j : Fin k`. -/
@[expose] def HasFixedFirstRows {n k : ℕ} (h : ℕ) (D : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  ∀ (i : Fin n), (i : ℕ) < h → ∀ j : Fin k, D i j = 0

/-- Definitional expansion of `Papers.arxiv_2208_13445.HasFixedFirstRows`. -/
theorem hasFixedFirstRows_def {n k : ℕ} (h : ℕ) (D : Matrix (Fin n) (Fin k) ℝ) :
    HasFixedFirstRows h D ↔ ∀ (i : Fin n), (i : ℕ) < h → ∀ j : Fin k, D i j = 0 :=
  Iff.rfl

/-- Logical equivalence unfolding `Papers.arxiv_2208_13445.HasFixedFirstRows`. -/
@[simp, grind =]
theorem hasFixedFirstRows_iff {n k : ℕ} {h : ℕ} {D : Matrix (Fin n) (Fin k) ℝ} :
    HasFixedFirstRows h D ↔ ∀ (i : Fin n), (i : ℕ) < h → ∀ j : Fin k, D i j = 0 :=
  Iff.rfl

/-- Vacuously, every sensitivity matrix fixes its first `0` rows. -/
theorem hasFixedFirstRows_zero {n k : ℕ} (D : Matrix (Fin n) (Fin k) ℝ) :
    HasFixedFirstRows 0 D :=
  fun _ hi ↦ absurd hi (Nat.not_lt_zero _)

/-- The zero sensitivity matrix fixes its first `h` rows for every `h : ℕ`. -/
theorem hasFixedFirstRows_zero_matrix {n k : ℕ} (h : ℕ) :
    HasFixedFirstRows h (0 : Matrix (Fin n) (Fin k) ℝ) :=
  fun _ _ _ ↦ rfl

/-- Monotonicity of `Papers.arxiv_2208_13445.HasFixedFirstRows` when decreasing the prefix
length. -/
theorem HasFixedFirstRows.mono {n k h₁ h₂ : ℕ} {D : Matrix (Fin n) (Fin k) ℝ}
    (hD : HasFixedFirstRows h₂ D) (hle : h₁ ≤ h₂) :
    HasFixedFirstRows h₁ D :=
  fun i hi ↦ hD i (lt_of_lt_of_le hi hle)

/-- Submatrix reformulation of `Papers.arxiv_2208_13445.HasFixedFirstRows`: `D` has fixed first
`h` rows if and only if its restriction to `{i : Fin n | (i : ℕ) < h}` vanishes identically. -/
theorem hasFixedFirstRows_iff_submatrix_eq_zero {n k : ℕ} {h : ℕ}
    {D : Matrix (Fin n) (Fin k) ℝ} :
    HasFixedFirstRows h D ↔
      D.submatrix (Subtype.val : {i : Fin n | (i : ℕ) < h} → Fin n) id = 0 := by
  rw [hasFixedFirstRows_iff, ← Matrix.ext_iff]
  exact ⟨fun hD i j ↦ hD i.1 i.2 j, fun hsub i hi j ↦ hsub ⟨i, hi⟩ j⟩

/-- If `D` has fixed first `h` rows, `(D *ᵥ u) i = 0` for every `(i : ℕ) < h`. -/
theorem HasFixedFirstRows.mulVec_apply_eq_zero {n k : ℕ} {h : ℕ} {D : Matrix (Fin n) (Fin k) ℝ}
    (hD : HasFixedFirstRows h D) (u : Fin k → ℝ) {i : Fin n} (hi : (i : ℕ) < h) :
    (D *ᵥ u) i = 0 := by
  simp only [mulVec, dotProduct]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [hD i hi j, zero_mul]

/-- Any here-and-now coordinate `(i : ℕ) < h` of `affineDecisionRule D r u` is independent of the
uncertainty `u` and equals `r i`. -/
theorem HasFixedFirstRows.affineDecisionRule_apply {n k : ℕ} {h : ℕ} {D : Matrix (Fin n) (Fin k) ℝ}
    (hD : HasFixedFirstRows h D) (r : Fin n → ℝ) (u : Fin k → ℝ) {i : Fin n} (hi : (i : ℕ) < h) :
    affineDecisionRule D r u i = r i := by
  rw [affineDecisionRule_def, Pi.add_apply, hD.mulVec_apply_eq_zero u hi, zero_add]

end HereAndNow

/-! ### 4. Index-set subvectors and submatrices -/

section Submatrices

/-- The subvector $b_I \in \alpha^I$ obtained by restricting `b : ι → α` to `I : Set ι`. -/
@[expose] def subvec {ι α : Type*} (b : ι → α) (I : Set ι) : I → α :=
  fun i ↦ b i.1

/-- Definitional equality for `Papers.arxiv_2208_13445.subvec`. -/
theorem subvec_def {ι α : Type*} (b : ι → α) (I : Set ι) :
    subvec b I = fun i ↦ b i.1 := by
  rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2208_13445.subvec`. -/
@[simp, grind =]
theorem subvec_apply {ι α : Type*} (b : ι → α) (I : Set ι) (i : I) :
    subvec b I i = b i.1 := by
  rfl

/-- Restricting the zero vector to `I` yields the zero vector on `I`. -/
@[simp]
theorem subvec_zero {ι α : Type*} [Zero α] (I : Set ι) :
    subvec (0 : ι → α) I = 0 := by
  rfl

/-- `Papers.arxiv_2208_13445.subvec` commutes with pointwise addition. -/
@[simp]
theorem subvec_add {ι α : Type*} [Add α] (b₁ b₂ : ι → α) (I : Set ι) :
    subvec (b₁ + b₂) I = subvec b₁ I + subvec b₂ I := by
  rfl

/-- `Papers.arxiv_2208_13445.subvec` commutes with scalar multiplication. -/
@[simp]
theorem subvec_smul {ι R α : Type*} [SMul R α] (c : R) (b : ι → α) (I : Set ι) :
    subvec (c • b) I = c • subvec b I := by
  rfl

/-- A subvector `subvec b I` vanishes if and only if `b i = 0` for every `i ∈ I`. -/
theorem subvec_eq_zero_iff {ι α : Type*} [Zero α] {b : ι → α} {I : Set ι} :
    subvec b I = 0 ↔ ∀ i ∈ I, b i = 0 := by
  rw [funext_iff]
  exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h i ↦ h i.1 i.2⟩

/-- The row submatrix $A_{I, \cdot}$ obtained by restricting the rows of `A : Matrix ι κ α` to
`I : Set ι` while retaining all columns `κ`. -/
@[expose] def rowSubmatrix {ι κ α : Type*} (A : Matrix ι κ α) (I : Set ι) : Matrix I κ α :=
  A.submatrix Subtype.val id

/-- Definitional equality for `Papers.arxiv_2208_13445.rowSubmatrix`. -/
theorem rowSubmatrix_def {ι κ α : Type*} (A : Matrix ι κ α) (I : Set ι) :
    rowSubmatrix A I = A.submatrix Subtype.val id := by
  rfl

/-- Entry evaluation of `Papers.arxiv_2208_13445.rowSubmatrix`. -/
@[simp, grind =]
theorem rowSubmatrix_apply {ι κ α : Type*} (A : Matrix ι κ α) (I : Set ι) (i : I) (j : κ) :
    rowSubmatrix A I i j = A i.1 j := by
  rfl

/-- Multiplying `rowSubmatrix A I` by `x` restricts `A *ᵥ x` to `I`. -/
theorem rowSubmatrix_mulVec {ι κ α : Type*} [Semiring α] [Fintype κ]
    (A : Matrix ι κ α) (I : Set ι) (x : κ → α) :
    rowSubmatrix A I *ᵥ x = subvec (A *ᵥ x) I := by
  rfl

/-- Row restriction commutes with matrix multiplication on the right:
$(A B)_{I, \cdot} = A_{I, \cdot} B$. -/
theorem rowSubmatrix_mul {ι κ μ α : Type*} [Semiring α] [Fintype κ]
    (A : Matrix ι κ α) (B : Matrix κ μ α) (I : Set ι) :
    rowSubmatrix (A * B) I = rowSubmatrix A I * B := by
  rfl

/-- Row restriction commutes with matrix addition:
$(A + B)_{I, \cdot} = A_{I, \cdot} + B_{I, \cdot}$. -/
theorem rowSubmatrix_add {ι κ α : Type*} [Add α] (A B : Matrix ι κ α) (I : Set ι) :
    rowSubmatrix (A + B) I = rowSubmatrix A I + rowSubmatrix B I := by
  rfl

/-- The two-sided submatrix $A_{I, J}$ indexed by row subset `I : Set ι` and column subset
`J : Set κ`. -/
@[expose] def submat {ι κ α : Type*} (A : Matrix ι κ α) (I : Set ι) (J : Set κ) : Matrix I J α :=
  A.submatrix Subtype.val Subtype.val

/-- Definitional equality for `Papers.arxiv_2208_13445.submat`. -/
theorem submat_def {ι κ α : Type*} (A : Matrix ι κ α) (I : Set ι) (J : Set κ) :
    submat A I J = A.submatrix Subtype.val Subtype.val := by
  rfl

/-- Entry evaluation of `Papers.arxiv_2208_13445.submat`. -/
@[simp, grind =]
theorem submat_apply {ι κ α : Type*} (A : Matrix ι κ α) (I : Set ι) (J : Set κ) (i : I) (j : J) :
    submat A I J i j = A i.1 j.1 := by
  rfl

/-- `HasFixedFirstRows h D` is equivalent to `rowSubmatrix D {i : Fin n | (i : ℕ) < h} = 0`
($D_{[h], \cdot} = 0$). -/
theorem hasFixedFirstRows_iff_rowSubmatrix_eq_zero {n k : ℕ} {h : ℕ}
    {D : Matrix (Fin n) (Fin k) ℝ} :
    HasFixedFirstRows h D ↔ rowSubmatrix D {i : Fin n | (i : ℕ) < h} = 0 :=
  hasFixedFirstRows_iff_submatrix_eq_zero

/-- Coordinatewise reformulation of $M_{I, \cdot} r + q_I = 0$:
`rowSubmatrix M I *ᵥ r + subvec q I = 0 ↔ ∀ i ∈ I, (M *ᵥ r + q) i = 0`. -/
theorem rowSubmatrix_mulVec_add_subvec_eq_zero_iff {ι κ α : Type*} [Semiring α] [Fintype κ]
    {M : Matrix ι κ α} {q : ι → α} {r : κ → α} {I : Set ι} :
    rowSubmatrix M I *ᵥ r + subvec q I = 0 ↔ ∀ i ∈ I, (M *ᵥ r + q) i = 0 := by
  rw [rowSubmatrix_mulVec, ← subvec_add, subvec_eq_zero_iff]

/-- Coordinatewise reformulation of $(M_{I, \cdot} D + T_{I, \cdot}) v = 0$:
`(rowSubmatrix M I * D + rowSubmatrix T I) *ᵥ v = 0 ↔ ∀ i ∈ I, ((M * D + T) *ᵥ v) i = 0`. -/
theorem rowSubmatrix_mul_add_mulVec_eq_zero_iff {ι μ κ α : Type*} [Semiring α] [Fintype μ]
    [Fintype κ] {M : Matrix ι μ α} {D : Matrix μ κ α} {T : Matrix ι κ α} {I : Set ι}
    {v : κ → α} :
    (rowSubmatrix M I * D + rowSubmatrix T I) *ᵥ v = 0 ↔ ∀ i ∈ I, ((M * D + T) *ᵥ v) i = 0 := by
  rw [← rowSubmatrix_mul, ← rowSubmatrix_add, rowSubmatrix_mulVec, subvec_eq_zero_iff]

end Submatrices

/-! ### 5. Relative-interior (`intrinsicInterior ℝ U`) and linear-hull (`Submodule.span ℝ U`) -/

section RelativeInteriorAndSpan

/-- If `0` belongs to the relative interior `intrinsicInterior ℝ U`, then `0 ∈ U`. -/
theorem zero_mem_of_zero_mem_intrinsicInterior {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {U : Set E} (h0 : (0 : E) ∈ intrinsicInterior ℝ U) :
    (0 : E) ∈ U :=
  intrinsicInterior_subset h0

/-- When `0 ∈ U`, the direction of the affine hull `affineSpan ℝ U` coincides with the linear hull
`Submodule.span ℝ U`. -/
theorem direction_affineSpan_eq_span_of_zero_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {U : Set E} (h0 : (0 : E) ∈ U) :
    (affineSpan ℝ U).direction = Submodule.span ℝ U := by
  rw [direction_affineSpan]
  refine le_antisymm ?_ ?_
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact sub_mem (Submodule.subset_span hx) (Submodule.subset_span hy)
  · rw [Submodule.span_le]
    intro x hx
    exact SetLike.mem_coe.mpr
      (by simpa only [vsub_eq_sub, sub_zero] using vsub_mem_vectorSpan ℝ hx h0)

/-- When `0 ∈ intrinsicInterior ℝ U`, the direction of `affineSpan ℝ U` equals
`Submodule.span ℝ U`. -/
theorem direction_affineSpan_eq_span_of_zero_mem_intrinsicInterior {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] {U : Set E} (h0 : (0 : E) ∈ intrinsicInterior ℝ U) :
    (affineSpan ℝ U).direction = Submodule.span ℝ U :=
  direction_affineSpan_eq_span_of_zero_mem (zero_mem_of_zero_mem_intrinsicInterior h0)

/-- Ray perturbation inside the relative interior: if `0 ∈ intrinsicInterior ℝ U` and
`w ∈ Submodule.span ℝ U`, then for any `D : Matrix ι κ ℝ` and `r : ι → ℝ` over finite index types,
there exists `δ > 0` such that `δ • w ∈ U` and `(D *ᵥ (δ • w) + r) i > 0` for every
`i ∈ posSupport r`. -/
theorem exists_pos_smul_mem_and_forall_pos_of_zero_mem_intrinsicInterior {ι κ : Type*}
    [Finite ι] [Fintype κ] {U : Set (κ → ℝ)} (h0 : (0 : κ → ℝ) ∈ intrinsicInterior ℝ U)
    {w : κ → ℝ} (hw : w ∈ Submodule.span ℝ U) (D : Matrix ι κ ℝ) (r : ι → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ • w ∈ U ∧ ∀ i ∈ posSupport r, 0 < (D *ᵥ (δ • w) + r) i := by
  have hw_dir : w ∈ (affineSpan ℝ U).direction := by
    rwa [direction_affineSpan_eq_span_of_zero_mem_intrinsicInterior h0]
  have hmemU : ∀ᶠ δ in 𝓝 (0 : ℝ), δ • w ∈ U := by
    simpa only [zero_add] using
      TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior h0 hw_dir
  have hcoord : ∀ i : ι, ∀ᶠ δ in 𝓝 (0 : ℝ), i ∈ posSupport r → 0 < (D *ᵥ (δ • w) + r) i := by
    intro i
    by_cases hi : i ∈ posSupport r
    · have hri : 0 < r i := mem_posSupport.mp hi
      have hcont : Continuous (fun δ : ℝ ↦ δ * (D *ᵥ w) i + r i) := by fun_prop
      have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < δ * (D *ᵥ w) i + r i :=
        hcont.continuousAt.eventually (isOpen_Ioi.mem_nhds (by simpa using hri))
      filter_upwards [hev] with δ hδ _
      simpa only [mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hδ
    · exact Eventually.of_forall fun _ hmem ↦ absurd hmem hi
  have hall : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ i ∈ posSupport r, 0 < (D *ᵥ (δ • w) + r) i :=
    eventually_all.mpr hcoord
  obtain ⟨δ, ⟨hδU, hδpos_coord⟩, hδpos⟩ :=
    (((hmemU.and hall).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  exact ⟨δ, Set.mem_Ioi.mp hδpos, hδU, hδpos_coord⟩

/-- If `0 ∈ intrinsicInterior ℝ U`, `0 ≤ D *ᵥ u + r` for all `u ∈ U`, and `i ∉ posSupport r`,
then the `i`-th affine coordinate `(D *ᵥ u + r) i` vanishes identically on `U`. -/
theorem affine_coord_eq_zero_of_nonneg_of_not_mem_posSupport {ι κ : Type*} [Fintype κ]
    {U : Set (κ → ℝ)} {D : Matrix ι κ ℝ} {r : ι → ℝ}
    (h0 : (0 : κ → ℝ) ∈ intrinsicInterior ℝ U) (hz : ∀ u ∈ U, 0 ≤ D *ᵥ u + r)
    {i : ι} (hi : i ∉ posSupport r) {u : κ → ℝ} (hu : u ∈ U) :
    (D *ᵥ u + r) i = 0 := by
  have hr_nonneg : 0 ≤ r i :=
    nominal_nonneg_of_forall_mem_add_nonneg (zero_mem_of_zero_mem_intrinsicInterior h0) hz i
  have hr_le : r i ≤ 0 := le_of_not_gt (mt mem_posSupport.mpr hi)
  have hr0 : r i = 0 := le_antisymm hr_le hr_nonneg
  let g : (κ → ℝ) →ᵃ[ℝ] ℝ :=
    (LinearMap.proj i ∘ₗ D.mulVecLin).toAffineMap + AffineMap.const ℝ (κ → ℝ) (r i)
  have hg_apply : ∀ y : κ → ℝ, g y = (D *ᵥ y + r) i := fun y ↦ by simp [g]
  have hg_nonneg : ∀ y ∈ U, 0 ≤ g y := fun y hy ↦ by
    rw [hg_apply]
    exact hz y hy i
  have hg0 : g 0 = 0 := by
    rw [hg_apply, mulVec_zero, zero_add]
    exact hr0
  rw [← hg_apply]
  exact TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hg_nonneg h0 hg0 hu

/-- A matrix `A : Matrix m κ ℝ` annihilates every vector in the linear hull `Submodule.span ℝ U`
if and only if it annihilates every vector of a basis `v` of `Submodule.span ℝ U`. -/
theorem span_basis_vanish_iff {m κ ν : Type*} [Fintype κ] {U : Set (κ → ℝ)}
    (v : Module.Basis ν ℝ (Submodule.span ℝ U)) (A : Matrix m κ ℝ) :
    (∀ j : ν, A *ᵥ (v j : κ → ℝ) = 0) ↔ ∀ u ∈ Submodule.span ℝ U, A *ᵥ u = 0 := by
  refine ⟨fun hv u hu ↦ ?_, fun hall j ↦ hall (v j) (v j).2⟩
  let L : Submodule.span ℝ U →ₗ[ℝ] (m → ℝ) :=
    A.mulVecLin.comp (Submodule.subtype (Submodule.span ℝ U))
  have hL : L = 0 := v.ext fun j ↦ hv j
  exact DFunLike.congr_fun hL ⟨u, hu⟩

/-- Coordinatewise basis-vanishing equivalence on an index subset `I : Set m`: `(A *ᵥ u) i = 0`
holds for all `u ∈ Submodule.span ℝ U` and `i ∈ I` if and only if it holds on every basis vector
`v j`. -/
theorem span_basis_vanish_on_iff {m κ ν : Type*} [Fintype κ] {U : Set (κ → ℝ)}
    (v : Module.Basis ν ℝ (Submodule.span ℝ U)) (A : Matrix m κ ℝ) (I : Set m) :
    (∀ j : ν, ∀ i ∈ I, (A *ᵥ (v j : κ → ℝ)) i = 0) ↔
      ∀ u ∈ Submodule.span ℝ U, ∀ i ∈ I, (A *ᵥ u) i = 0 := by
  simp only [← subvec_eq_zero_iff, ← rowSubmatrix_mulVec]
  exact span_basis_vanish_iff v (rowSubmatrix A I)

end RelativeInteriorAndSpan

/-! ### 6. Polyhedral uncertainty sets and strong LP duality -/

section PolyhedralUncertainty

/-- The polyhedral uncertainty set
$\mathcal{U} = \{u \in \mathbb{R}^\kappa \mid \Theta u \ge \zeta\}$ defined by constraint matrix
`Θ : Matrix γ κ ℝ` and right-hand side `ζ : γ → ℝ`. -/
@[expose] def polyhedralUncertaintySet {γ κ : Type*} [Fintype κ] (Θ : Matrix γ κ ℝ) (ζ : γ → ℝ) :
    Set (κ → ℝ) :=
  {u | ζ ≤ Θ *ᵥ u}

/-- Definitional equality for `Papers.arxiv_2208_13445.polyhedralUncertaintySet`. -/
theorem polyhedralUncertaintySet_def {γ κ : Type*} [Fintype κ] (Θ : Matrix γ κ ℝ) (ζ : γ → ℝ) :
    polyhedralUncertaintySet Θ ζ = {u | ζ ≤ Θ *ᵥ u} := by
  rfl

/-- Membership in `Papers.arxiv_2208_13445.polyhedralUncertaintySet Θ ζ` holds iff
`ζ ≤ Θ *ᵥ u`. -/
@[simp, grind =]
theorem mem_polyhedralUncertaintySet_iff {γ κ : Type*} [Fintype κ] {Θ : Matrix γ κ ℝ}
    {ζ : γ → ℝ} {u : κ → ℝ} :
    u ∈ polyhedralUncertaintySet Θ ζ ↔ ζ ≤ Θ *ᵥ u :=
  Iff.rfl

/-- The origin `0` belongs to `polyhedralUncertaintySet Θ ζ` if and only if `ζ ≤ 0`. -/
theorem zero_mem_polyhedralUncertaintySet_iff {γ κ : Type*} [Fintype κ] {Θ : Matrix γ κ ℝ}
    {ζ : γ → ℝ} :
    (0 : κ → ℝ) ∈ polyhedralUncertaintySet Θ ζ ↔ ζ ≤ 0 := by
  simp [mem_polyhedralUncertaintySet_iff]

/-- Identification of `{u | ζ ≤ Θ *ᵥ u}` with `Matrix.matrixPolyhedron (-Θ) (-ζ)`
(`{u | (-Θ) *ᵥ u ≤ -ζ}`). -/
theorem polyhedralUncertaintySet_eq_matrixPolyhedron {γ κ : Type*} [Fintype κ]
    (Θ : Matrix γ κ ℝ) (ζ : γ → ℝ) :
    polyhedralUncertaintySet Θ ζ = Matrix.matrixPolyhedron (-Θ) (-ζ) := by
  ext u
  rw [mem_polyhedralUncertaintySet_iff, Matrix.mem_matrixPolyhedron_iff, neg_mulVec,
    neg_le_neg_iff]

/-- Every polyhedral uncertainty set `polyhedralUncertaintySet Θ ζ` is convex. -/
theorem convex_polyhedralUncertaintySet {γ κ : Type*} [Fintype κ]
    (Θ : Matrix γ κ ℝ) (ζ : γ → ℝ) :
    Convex ℝ (polyhedralUncertaintySet Θ ζ) := by
  rw [polyhedralUncertaintySet_eq_matrixPolyhedron]
  exact Matrix.convex_matrixPolyhedron (-Θ) (-ζ)

/-- Every polyhedral uncertainty set `polyhedralUncertaintySet Θ ζ` is closed. -/
theorem isClosed_polyhedralUncertaintySet {γ κ : Type*} [Fintype κ]
    (Θ : Matrix γ κ ℝ) (ζ : γ → ℝ) :
    IsClosed (polyhedralUncertaintySet Θ ζ) := by
  rw [polyhedralUncertaintySet_eq_matrixPolyhedron]
  exact Matrix.isClosed_matrixPolyhedron (-Θ) (-ζ)

/-- Weak LP duality for `polyhedralUncertaintySet Θ ζ` (requiring no nonemptiness hypothesis): if
there exists `a ≥ 0` with `Θᵀ *ᵥ a = d` and `0 ≤ ζ ⬝ᵥ a + ρ`, then `0 ≤ d ⬝ᵥ u + ρ` holds for
every `u ∈ polyhedralUncertaintySet Θ ζ`. -/
theorem forall_mem_polyhedralUncertaintySet_dotProduct_add_nonneg_of_exists {γ κ : Type*}
    [Fintype γ] [Fintype κ] {Θ : Matrix γ κ ℝ} {ζ : γ → ℝ} {d : κ → ℝ} {ρ : ℝ}
    (hdual : ∃ a : γ → ℝ, 0 ≤ a ∧ Θᵀ *ᵥ a = d ∧ 0 ≤ ζ ⬝ᵥ a + ρ) :
    ∀ u ∈ polyhedralUncertaintySet Θ ζ, 0 ≤ d ⬝ᵥ u + ρ := by
  rcases hdual with ⟨a, ha, rfl, hζa⟩
  intro u hu
  have hpair : (Θᵀ *ᵥ a) ⬝ᵥ u = a ⬝ᵥ (Θ *ᵥ u) := by
    rw [← vecMul_transpose, transpose_transpose, dotProduct_mulVec]
  have hle : ζ ⬝ᵥ a ≤ a ⬝ᵥ (Θ *ᵥ u) := by
    rw [dotProduct_comm ζ a]
    exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hu s) (ha s)
  linarith [hpair]

/-- **Strong LP duality for polyhedral uncertainty sets (scalar form)**: assuming
`polyhedralUncertaintySet Θ ζ` is nonempty, `0 ≤ d ⬝ᵥ u + ρ` holds for all
`u ∈ polyhedralUncertaintySet Θ ζ` if and only if there exists `a : γ → ℝ` with `0 ≤ a`,
`Θᵀ *ᵥ a = d`, and `0 ≤ ζ ⬝ᵥ a + ρ`. -/
theorem forall_mem_polyhedralUncertaintySet_dotProduct_add_nonneg_iff {γ κ : Type*}
    [Fintype γ] [Fintype κ] {Θ : Matrix γ κ ℝ} {ζ : γ → ℝ}
    (hne : (polyhedralUncertaintySet Θ ζ).Nonempty) (d : κ → ℝ) (ρ : ℝ) :
    (∀ u ∈ polyhedralUncertaintySet Θ ζ, 0 ≤ d ⬝ᵥ u + ρ) ↔
      ∃ a : γ → ℝ, 0 ≤ a ∧ Θᵀ *ᵥ a = d ∧ 0 ≤ ζ ⬝ᵥ a + ρ := by
  have hne' : (Matrix.matrixPolyhedron (-Θ) (-ζ)).Nonempty := by
    rwa [← polyhedralUncertaintySet_eq_matrixPolyhedron]
  have hprimal :
      (∀ u ∈ polyhedralUncertaintySet Θ ζ, 0 ≤ d ⬝ᵥ u + ρ) ↔
        ∀ u ∈ Matrix.matrixPolyhedron (-Θ) (-ζ), (-d) ⬝ᵥ u ≤ ρ := by
    rw [polyhedralUncertaintySet_eq_matrixPolyhedron]
    refine forall₂_congr fun u _ ↦ ?_
    rw [neg_dotProduct]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hprimal, Matrix.forall_mem_matrixPolyhedron_dotProduct_le_iff hne' (-d) ρ]
  refine exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
  have heq : (-Θ)ᵀ *ᵥ a = -d ↔ Θᵀ *ᵥ a = d := by
    rw [transpose_neg, neg_mulVec, neg_inj]
  have hobj : a ⬝ᵥ (-ζ) ≤ ρ ↔ 0 ≤ ζ ⬝ᵥ a + ρ := by
    rw [dotProduct_neg, dotProduct_comm a ζ]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact and_congr heq hobj

/-- Weak matrix-valued LP duality across all rows `i : ι`: if an entrywise nonnegative dual matrix
`A : Matrix γ ι ℝ` satisfies `0 ≤ ζ ⬝ᵥ (fun s ↦ A s i) + c i` and `Θᵀ *ᵥ (fun s ↦ A s i) = H i`
for every `i`, then `0 ≤ H *ᵥ u + c` for all `u ∈ polyhedralUncertaintySet Θ ζ`. -/
theorem forall_mem_polyhedralUncertaintySet_mulVec_add_nonneg_of_exists {ι γ κ : Type*}
    [Fintype γ] [Fintype κ] {Θ : Matrix γ κ ℝ} {ζ : γ → ℝ} {H : Matrix ι κ ℝ} {c : ι → ℝ}
    (hdual : ∃ A : Matrix γ ι ℝ, (∀ s i, 0 ≤ A s i) ∧
      (∀ i, 0 ≤ ζ ⬝ᵥ (fun s ↦ A s i) + c i) ∧ ∀ i, Θᵀ *ᵥ (fun s ↦ A s i) = H i) :
    ∀ u ∈ polyhedralUncertaintySet Θ ζ, 0 ≤ H *ᵥ u + c := by
  rcases hdual with ⟨A, hA_nn, hA_obj, hA_eq⟩
  intro u hu i
  exact forall_mem_polyhedralUncertaintySet_dotProduct_add_nonneg_of_exists
    ⟨fun s ↦ A s i, fun s ↦ hA_nn s i, hA_eq i, hA_obj i⟩ u hu

/-- **Strong LP duality for polyhedral uncertainty sets (matrix-column form)**: assuming
`polyhedralUncertaintySet Θ ζ` is nonempty, `0 ≤ H *ᵥ u + c` holds for all
`u ∈ polyhedralUncertaintySet Θ ζ` if and only if there exists a matrix `A : Matrix γ ι ℝ` with
nonnegative entries whose `i`-th column `fun s ↦ A s i` satisfies
`0 ≤ ζ ⬝ᵥ (fun s ↦ A s i) + c i` and `Θᵀ *ᵥ (fun s ↦ A s i) = H i` for every `i : ι`. -/
theorem forall_mem_polyhedralUncertaintySet_mulVec_add_nonneg_iff {ι γ κ : Type*}
    [Fintype γ] [Fintype κ] {Θ : Matrix γ κ ℝ} {ζ : γ → ℝ}
    (hne : (polyhedralUncertaintySet Θ ζ).Nonempty) (H : Matrix ι κ ℝ) (c : ι → ℝ) :
    (∀ u ∈ polyhedralUncertaintySet Θ ζ, 0 ≤ H *ᵥ u + c) ↔
      ∃ A : Matrix γ ι ℝ, (∀ s i, 0 ≤ A s i) ∧
        (∀ i, 0 ≤ ζ ⬝ᵥ (fun s ↦ A s i) + c i) ∧ ∀ i, Θᵀ *ᵥ (fun s ↦ A s i) = H i := by
  refine ⟨fun hrob ↦ ?_, forall_mem_polyhedralUncertaintySet_mulVec_add_nonneg_of_exists⟩
  have hrow : ∀ i : ι, ∃ a : γ → ℝ, 0 ≤ a ∧ Θᵀ *ᵥ a = H i ∧ 0 ≤ ζ ⬝ᵥ a + c i := fun i ↦
    (forall_mem_polyhedralUncertaintySet_dotProduct_add_nonneg_iff hne (H i) (c i)).mp
      fun u hu ↦ hrob u hu i
  choose col hcol_nn hcol_eq hcol_obj using hrow
  exact ⟨Matrix.of fun s i ↦ col i s, fun s i ↦ hcol_nn i s, hcol_obj, hcol_eq⟩

end PolyhedralUncertainty

/-! ### 7. Concrete `Fin 2` sanity benchmarks -/

section Benchmarks

/-- Positive and negative membership witnesses for the `Fin 2` diagonal segment polyhedral
uncertainty set $\mathcal{U} = \{(u_0, u_1) \in \mathbb{R}^2 \mid -2 \le u_0 = u_1 \le 2\}$. -/
theorem witness_polyhedralUncertaintySet_fin_two :
    let Θ : Matrix (Fin 4) (Fin 2) ℝ :=
      Matrix.of ![![(1 : ℝ), -1], ![-1, 1], ![1, 0], ![-1, 0]]
    let ζ : Fin 4 → ℝ := ![0, 0, -2, -2]
    (0 : Fin 2 → ℝ) ∈ polyhedralUncertaintySet Θ ζ ∧
      ![2, 2] ∈ polyhedralUncertaintySet Θ ζ ∧
      ![1, -1] ∉ polyhedralUncertaintySet Θ ζ ∧
      ![3, 3] ∉ polyhedralUncertaintySet Θ ζ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    fin_cases s <;> norm_num
  · intro s
    fin_cases s <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  · intro h
    have h1 := h 1
    norm_num [mulVec, dotProduct, Fin.sum_univ_two] at h1
  · intro h
    have h3 := h 3
    norm_num [mulVec, dotProduct, Fin.sum_univ_two] at h3

/-- Concrete `Fin 2` benchmark on the singular matrix
$M = \begin{bmatrix} 1 & -1 \\ 1 & -1 \end{bmatrix}$ with $q = (-1, -1)^\top$, $T = I_2$, and
$\mathcal{U} = \{-2 \le u_0 = u_1 \le 2\}$ (`det M = 0`): both $(D_1, r_1)$ with
$D_1 = \begin{bmatrix} -1 & 0 \\ 0 & 0 \end{bmatrix}$, $r_1 = (2, 1)^\top$ and the partial
here-and-now rule $(D_2, r_2)$ with $D_2 = \begin{bmatrix} 0 & 0 \\ 1 & 0 \end{bmatrix}$,
$r_2 = (3, 2)^\top$ satisfy `IsAARLCPSolution`, while `HasFixedFirstRows` separates their
adjustable row prefixes. -/
theorem witness_isAARLCPSolution_and_fixedRows_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -1], ![1, -1]]
    let q : Fin 2 → ℝ := ![-1, -1]
    let Θ : Matrix (Fin 4) (Fin 2) ℝ :=
      Matrix.of ![![(1 : ℝ), -1], ![-1, 1], ![1, 0], ![-1, 0]]
    let ζ : Fin 4 → ℝ := ![0, 0, -2, -2]
    let U : Set (Fin 2 → ℝ) := polyhedralUncertaintySet Θ ζ
    let D₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 0], ![0, 0]]
    let r₁ : Fin 2 → ℝ := ![2, 1]
    let D₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![1, 0]]
    let r₂ : Fin 2 → ℝ := ![3, 2]
    M.det = 0 ∧
      IsAARLCPSolution M q 1 U D₁ r₁ ∧
      IsAARLCPSolution M q 1 U D₂ r₂ ∧
      ¬ HasFixedFirstRows 1 D₁ ∧
      HasFixedFirstRows 1 D₂ ∧
      ¬ HasFixedFirstRows 2 D₂ := by
  intro M q Θ ζ U D₁ r₁ D₂ r₂
  have hu_bounds : ∀ u ∈ U, u 0 = u 1 ∧ -2 ≤ u 0 ∧ u 0 ≤ 2 := fun u hu ↦ by
    have h0 := hu 0
    have h1 := hu 1
    have h2 := hu 2
    have h3 := hu 3
    simp only [Θ, ζ, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one,
      cons_val] at h0 h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩
  have hdet : M.det = 0 := by
    rw [det_fin_two]
    norm_num [M]
  have hsol₁ : IsAARLCPSolution M q 1 U D₁ r₁ := by
    rw [isAARLCPSolution_iff]
    intro u hu
    obtain ⟨heq, _, hu_hi⟩ := hu_bounds u hu
    rw [isLCPSolution_iff]
    have hslack :
        ∀ i : Fin 2,
          (M *ᵥ (D₁ *ᵥ u + r₁) + (q + (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u)) i = 0 := fun i ↦ by
      fin_cases i <;>
        · simp only [Fin.zero_eta, Fin.mk_one, M, q, D₁, r₁, one_mulVec, Pi.add_apply, mulVec,
            dotProduct, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one]
          linarith
    refine ⟨fun i ↦ ?_, fun i ↦ by rw [hslack i], fun i ↦ by rw [hslack i, mul_zero]⟩
    fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one, D₁, r₁, Pi.add_apply, mulVec, dotProduct,
          Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one]
        linarith
  have hsol₂ : IsAARLCPSolution M q 1 U D₂ r₂ := by
    rw [isAARLCPSolution_iff]
    intro u hu
    obtain ⟨heq, hu_lo, _⟩ := hu_bounds u hu
    rw [isLCPSolution_iff]
    have hslack :
        ∀ i : Fin 2,
          (M *ᵥ (D₂ *ᵥ u + r₂) + (q + (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u)) i = 0 := fun i ↦ by
      fin_cases i <;>
        · simp only [Fin.zero_eta, Fin.mk_one, M, q, D₂, r₂, one_mulVec, Pi.add_apply, mulVec,
            dotProduct, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one]
          linarith
    refine ⟨fun i ↦ ?_, fun i ↦ by rw [hslack i], fun i ↦ by rw [hslack i, mul_zero]⟩
    fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one, D₂, r₂, Pi.add_apply, mulVec, dotProduct,
          Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one]
        linarith
  have hnot_fix₁ : ¬ HasFixedFirstRows 1 D₁ := fun h ↦ by
    have h00 := h 0 (by omega) 0
    norm_num [D₁] at h00
  have hfix₂ : HasFixedFirstRows 1 D₂ := fun i hi j ↦ by
    have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0
    fin_cases j <;> simp [D₂]
  have hnot_fix₂ : ¬ HasFixedFirstRows 2 D₂ := fun h ↦ by
    have h10 := h 1 (by omega) 0
    norm_num [D₂] at h10
  exact ⟨hdet, hsol₁, hsol₂, hnot_fix₁, hfix₂, hnot_fix₂⟩

/-- Negative benchmark: on the same `Fin 2` instance, no static decision rule (`D = 0`) solves the
AAR-LCP, demonstrating that affine adjustability is strictly required. -/
theorem witness_not_isAARLCPSolution_static_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -1], ![1, -1]]
    let q : Fin 2 → ℝ := ![-1, -1]
    let Θ : Matrix (Fin 4) (Fin 2) ℝ :=
      Matrix.of ![![(1 : ℝ), -1], ![-1, 1], ![1, 0], ![-1, 0]]
    let ζ : Fin 4 → ℝ := ![0, 0, -2, -2]
    let U : Set (Fin 2 → ℝ) := polyhedralUncertaintySet Θ ζ
    ∀ r : Fin 2 → ℝ, ¬ IsAARLCPSolution M q 1 U 0 r := by
  intro M q Θ ζ U r hsol
  have hu_neg : ![-2, -2] ∈ U := fun s ↦ by
    fin_cases s <;> norm_num [Θ, ζ, mulVec, dotProduct, Fin.sum_univ_two]
  have hu_pos : ![2, 2] ∈ U := fun s ↦ by
    fin_cases s <;> norm_num [Θ, ζ, mulVec, dotProduct, Fin.sum_univ_two]
  have hr1_nn : 0 ≤ r 1 := by simpa using hsol.decision_nonneg hu_neg 1
  have hslack_neg : 0 ≤ r 0 - r 1 - 3 := by
    have h := hsol.slack_nonneg hu_neg 0
    simp only [M, q, Matrix.mul_zero, zero_mulVec, zero_add, one_mulVec, Pi.add_apply, mulVec,
      dotProduct, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one] at h
    linarith
  have hr0_pos : 0 < r 0 := by linarith
  have hcomp_pos : r 0 * (r 0 - r 1 + 1) = 0 := by
    have h := hsol.mul_eq_zero hu_pos 0
    simp only [M, q, Matrix.mul_zero, zero_mulVec, zero_add, one_mulVec, Pi.add_apply,
      Pi.zero_apply, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val_zero,
      cons_val_one] at h
    convert h using 2
    ring
  have heq : r 0 - r 1 + 1 = 0 := (mul_eq_zero.mp hcomp_pos).resolve_left hr0_pos.ne'
  linarith

end Benchmarks

end Papers.arxiv_2208_13445
