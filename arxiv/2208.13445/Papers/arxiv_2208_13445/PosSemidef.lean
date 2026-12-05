module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Biefel and Martin Schmidt,
   "On the Relation Between Affinely Adjustable Robust Linear Complementarity and Mixed-Integer
   Linear Feasibility Problems", arXiv:2208.13445 (v2), https://arxiv.org/abs/2208.13445.
   Original paper copyright (c) 2022 Christian Biefel and Martin Schmidt, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.Q0Matrix
public import Papers.arxiv_2208_13445.MainResults

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Positive Semidefinite Matrices and Binary-Free Linear Programming for AAR-LCPs

This module formalizes Subsection 4.1 (*Positive Semidefinite $M$*) of Christian Biefel and Martin
Schmidt, *"On the Relation Between Affinely Adjustable Robust Linear Complementarity and
Mixed-Integer Linear Feasibility Problems"* (`arXiv:2208.13445v2`).

Following Cottle, Pang, and Stone (2009, Section 3.1), a matrix $M \in \mathbb{R}^{n \times n}$
(not necessarily symmetric) is positive semidefinite when $x^\top M x \ge 0$ for all
$x \in \mathbb{R}^n$, modeled by `Complementarity.IsMonotoneMatrix M` (which includes symmetric
positive semidefinite matrices `M.PosSemidef` via `Matrix.PosSemidef.isMonotoneMatrix`). When $M$
is positive semidefinite, cross-complementarity across solutions of $\mathrm{LCP}(q, M)$ yields an
a priori maximal positive support set
$$\mathcal{P} = \{i \in [n] \mid \exists z \in \mathrm{SOL}(q, M),\; z_i > 0\}$$
on which every nominal solution $r \in \mathrm{SOL}(q, M)$ has zero slack $M_{\mathcal{P}, \cdot} r
+ q_{\mathcal{P}} = 0$ and every AAR-LCP solution $(D, r)$ has zero uncertainty perturbation
$M_{\mathcal{P}, \cdot} D u + T_{\mathcal{P}, \cdot} u = 0$ for all $u \in \mathcal{U}$. Fixing the
inactive coordinates $r_{\bar{\mathcal{P}}} = 0$, the mixed-integer linear feasibility problem
simplifies to a purely continuous linear program with no binary variables or big-$M$ constant, and
$\mathcal{P}$ itself is characterized via a convex quadratic program for a reference nominal
solution $\bar{z}$ followed by $n$ coordinate-maximization linear programs over the polyhedral
solution set $\mathrm{SOL}(q, M)$.

## Main declarations

- **Cross-complementarity and maximal positive support $\mathcal{P}$**:
  `Papers.arxiv_2208_13445.mem_lcpSolSet_dotProduct_add_eq_zero`,
  `Papers.arxiv_2208_13445.PosSemidef.mem_lcpSolSet_dotProduct_add_eq_zero`,
  `Papers.arxiv_2208_13445.lcpMaximalSupport`,
  `Papers.arxiv_2208_13445.lcpMaximalSupport_def`,
  `Papers.arxiv_2208_13445.mem_lcpMaximalSupport_iff`,
  `Papers.arxiv_2208_13445.posSupport_subset_lcpMaximalSupport`,
  `Papers.arxiv_2208_13445.eq_zero_of_mem_lcpSolSet_of_not_mem_lcpMaximalSupport`,
  `Papers.arxiv_2208_13445.subvec_compl_lcpMaximalSupport_eq_zero`,
  `Papers.arxiv_2208_13445.coord_nominal_eq_zero_of_mem_lcpMaximalSupport`,
  `Papers.arxiv_2208_13445.rowSubmatrix_lcpMaximalSupport_nominal_eq_zero`,
  `Papers.arxiv_2208_13445.PosSemidef.rowSubmatrix_lcpMaximalSupport_nominal_eq_zero`,
  `Papers.arxiv_2208_13445.coord_perturbation_eq_zero_of_mem_lcpMaximalSupport`,
  `Papers.arxiv_2208_13445.rowSubmatrix_lcpMaximalSupport_perturbation_eq_zero`,
  `Papers.arxiv_2208_13445.rowSubmatrix_lcpMaximalSupport_basis_eq_zero`,
  `Papers.arxiv_2208_13445.PosSemidef.rowSubmatrix_lcpMaximalSupport_perturbation_eq_zero`,
  `Papers.arxiv_2208_13445.PosSemidef.rowSubmatrix_lcpMaximalSupport_basis_eq_zero`.
- **Repaired maximal-support AAR-LCP characterization and counterexample**:
  `Papers.arxiv_2208_13445.isAARLCPSolution_iff_coord_lcpMaximalSupport`,
  `Papers.arxiv_2208_13445.isAARLCPSolution_iff_lcpMaximalSupport`,
  `Papers.arxiv_2208_13445.PosSemidef.isAARLCPSolution_iff_lcpMaximalSupport`,
  `Papers.arxiv_2208_13445.exists_counterexample_lcpMaximalSupport_without_complement_zero`.
- **Binary-free linear feasibility formulation and MILP equivalence**:
  `Papers.arxiv_2208_13445.IsAARLCPPSDLPFeasible`,
  `Papers.arxiv_2208_13445.isAARLCPPSDLPFeasible_def`,
  `Papers.arxiv_2208_13445.isAARLCPPSDLPFeasible_iff`,
  `Papers.arxiv_2208_13445.IsAARLCPPSDLPFeasible.hasFixedFirstRows`,
  `Papers.arxiv_2208_13445.IsAARLCPPSDLPFeasible.isAARLCPSolution`,
  `Papers.arxiv_2208_13445.exists_aarLCPPSDLPFeasible`,
  `Papers.arxiv_2208_13445.isAARLCPSolution_and_hasFixedFirstRows_iff_psdLP`,
  `Papers.arxiv_2208_13445.PosSemidef.isAARLCPSolution_and_hasFixedFirstRows_iff_psdLP`,
  `Papers.arxiv_2208_13445.psdLP_iff_exists_bigM_milp`,
  `Papers.arxiv_2208_13445.PosSemidef.psdLP_iff_exists_bigM_milp`,
  `Papers.arxiv_2208_13445.exists_psdLP_iff_exists_aarLCPSolution`,
  `Papers.arxiv_2208_13445.exists_psdLP_zero_iff_exists_aarLCPSolution`,
  `Papers.arxiv_2208_13445.PosSemidef.exists_psdLP_iff_exists_aarLCPSolution`.
- **Polyhedral $\mathrm{SOL}(q, M)$, convex QP, and $n$-LP support characterization**:
  `Papers.arxiv_2208_13445.monotoneLCPPolyhedron`,
  `Papers.arxiv_2208_13445.monotoneLCPPolyhedron_def`,
  `Papers.arxiv_2208_13445.mem_monotoneLCPPolyhedron_iff`,
  `Papers.arxiv_2208_13445.lcpSolSet_eq_monotoneLCPPolyhedron`,
  `Papers.arxiv_2208_13445.PosSemidef.lcpSolSet_eq_monotoneLCPPolyhedron`,
  `Papers.arxiv_2208_13445.convexOn_lcpGapQuadratic`,
  `Papers.arxiv_2208_13445.PosSemidef.convexOn_lcpGapQuadratic`,
  `Papers.arxiv_2208_13445.mem_lcpSolSet_iff_isMinOn_lcpFeasible`,
  `Papers.arxiv_2208_13445.mem_lcpMaximalSupport_iff_pos_sSup_ereal`,
  `Papers.arxiv_2208_13445.PosSemidef.mem_lcpMaximalSupport_iff_pos_sSup_ereal`,
  `Papers.arxiv_2208_13445.mem_lcpMaximalSupport_iff_pos_sSup_real`,
  `Papers.arxiv_2208_13445.PosSemidef.mem_lcpMaximalSupport_iff_pos_sSup_real`,
  `Papers.arxiv_2208_13445.witness_psdLP_and_maximalSupport_fin_two`.

## Source correspondence

- `arXiv:2208.13445v2`, Subsection 4.1 (`remarks.tex`, lines 9–58):
  - `\label{eq:Cottle-a}` (`remarks.tex`, lines 18–24):
    `Papers.arxiv_2208_13445.mem_lcpSolSet_dotProduct_add_eq_zero`,
    `Papers.arxiv_2208_13445.PosSemidef.mem_lcpSolSet_dotProduct_add_eq_zero`.
  - Maximal positive support $\mathcal{P}$, nominal equation $M_{\mathcal{P}, \cdot} r +
    q_{\mathcal{P}} = 0$, and perturbation vanishing $M_{\mathcal{P}, \cdot} D u +
    T_{\mathcal{P}, \cdot} u = 0$ (`remarks.tex`, lines 25–36):
    `Papers.arxiv_2208_13445.lcpMaximalSupport`,
    `Papers.arxiv_2208_13445.posSupport_subset_lcpMaximalSupport`,
    `Papers.arxiv_2208_13445.eq_zero_of_mem_lcpSolSet_of_not_mem_lcpMaximalSupport`,
    `Papers.arxiv_2208_13445.rowSubmatrix_lcpMaximalSupport_nominal_eq_zero`,
    `Papers.arxiv_2208_13445.rowSubmatrix_lcpMaximalSupport_perturbation_eq_zero`,
    `Papers.arxiv_2208_13445.rowSubmatrix_lcpMaximalSupport_basis_eq_zero`.
  - Replacement of $I$ by $\mathcal{P}$ and simplification of `\eqref{eq:MIP}` to a binary-free LP
    (`remarks.tex`, lines 37–39):
    `Papers.arxiv_2208_13445.isAARLCPSolution_iff_lcpMaximalSupport`,
    `Papers.arxiv_2208_13445.exists_counterexample_lcpMaximalSupport_without_complement_zero`,
    `Papers.arxiv_2208_13445.IsAARLCPPSDLPFeasible`,
    `Papers.arxiv_2208_13445.isAARLCPSolution_and_hasFixedFirstRows_iff_psdLP`,
    `Papers.arxiv_2208_13445.psdLP_iff_exists_bigM_milp`,
    `Papers.arxiv_2208_13445.exists_psdLP_iff_exists_aarLCPSolution`.
  - Polyhedral representation of $\mathrm{SOL}(q, M)$, convex-quadratic optimization for a
    reference solution $\bar{z}$, and $n$-LP optimal-value characterization of $\mathcal{P}$
    (`remarks.tex`, lines 41–57):
    `Papers.arxiv_2208_13445.monotoneLCPPolyhedron`,
    `Papers.arxiv_2208_13445.lcpSolSet_eq_monotoneLCPPolyhedron`,
    `Papers.arxiv_2208_13445.convexOn_lcpGapQuadratic`,
    `Papers.arxiv_2208_13445.mem_lcpSolSet_iff_isMinOn_lcpFeasible`,
    `Papers.arxiv_2208_13445.mem_lcpMaximalSupport_iff_pos_sSup_ereal`,
    `Papers.arxiv_2208_13445.mem_lcpMaximalSupport_iff_pos_sSup_real`,
    `Papers.arxiv_2208_13445.witness_psdLP_and_maximalSupport_fin_two`.

## Formalization Notes

- **Inactive-coordinate condition $r_{\bar{\mathcal{P}}} = 0$ when replacing $I$ by $\mathcal{P}$**
  (`remarks.tex`, lines 37–38): Subsection 4.1 remarks that *"the set $I$ in [the active-support
  characterization] can be replaced by $\mathcal{P}$ and the MILP can be simplified to an LP as we
  do not need the binary variables anymore."* In the active-support characterization with
  $I = \{i \in [n] \mid r_i > 0\}$, a nonnegative vector $r$ automatically satisfies $r_i = 0$ for
  every $i \notin I$. Because $\mathcal{P}$ depends only on $(q, M)$ and not on the candidate
  vector $r$, replacing $I$ directly by $\mathcal{P}$ in the characterization requires adding the
  explicit condition $r_{\bar{\mathcal{P}}} = 0$ (`subvec r (lcpMaximalSupport M q)ᶜ = 0`); without
  it, a candidate $(D, r)$ can satisfy robust decision and slack nonnegativity together with
  $M_{\mathcal{P}, \cdot} r + q_{\mathcal{P}} = 0$ and $(M_{\mathcal{P}, \cdot} D +
  T_{\mathcal{P}, \cdot}) v^j = 0$ while failing complementarity on $[n] \setminus \mathcal{P}$, as
  demonstrated under all standing assumptions (`M.PosDef`, full column rank of $T$, compact convex
  box $\mathcal{U}$ with $0 \in \mathrm{relint}(\mathcal{U})$, and `HasFixedFirstRows 1 D`) by
  `Papers.arxiv_2208_13445.exists_counterexample_lcpMaximalSupport_without_complement_zero`.
  The LP simplification of the MILP (`Papers.arxiv_2208_13445.IsAARLCPPSDLPFeasible`) is
  completely unaffected, because fixing the binary variables to $x_i = 0$ for $i \notin \mathcal{P}$
  constraint $r_i \le b x_i$ together with $r \ge 0$ already enforces $r_i = 0$ for all
  $i \notin \mathcal{P}$.
-/

public section

namespace Papers.arxiv_2208_13445

open Complementarity Matrix

/-! ### 1. Cross-complementarity and maximal positive support $\mathcal{P}$ -/

section MaximalSupport

variable {ι : Type*} [Fintype ι]

/-- Cross-complementarity on `lcpSolSet M q`: for any monotone (not necessarily symmetric positive
semidefinite) matrix `M` and any two solutions `y, z ∈ lcpSolSet M q`, both cross inner products
`y ⬝ᵥ (M *ᵥ z + q)` and `z ⬝ᵥ (M *ᵥ y + q)` vanish. -/
theorem mem_lcpSolSet_dotProduct_add_eq_zero {M : Matrix ι ι ℝ} (hM : IsMonotoneMatrix M)
    {q y z : ι → ℝ} (hy : y ∈ lcpSolSet M q) (hz : z ∈ lcpSolSet M q) :
    y ⬝ᵥ (M *ᵥ z + q) = 0 ∧ z ⬝ᵥ (M *ᵥ y + q) = 0 :=
  hM.dotProduct_add_eq_zero_of_isLCPSolution (mem_lcpSolSet.mp hy) (mem_lcpSolSet.mp hz)

/-- Symmetric positive semidefinite specialization of `mem_lcpSolSet_dotProduct_add_eq_zero`. -/
theorem PosSemidef.mem_lcpSolSet_dotProduct_add_eq_zero {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {q y z : ι → ℝ} (hy : y ∈ lcpSolSet M q) (hz : z ∈ lcpSolSet M q) :
    y ⬝ᵥ (M *ᵥ z + q) = 0 ∧ z ⬝ᵥ (M *ᵥ y + q) = 0 :=
  Papers.arxiv_2208_13445.mem_lcpSolSet_dotProduct_add_eq_zero hM.isMonotoneMatrix hy hz

/-- The **maximal positive support** $\mathcal{P} = \{i \in \iota \mid \exists z \in
\mathrm{SOL}(q, M),\; z_i > 0\}$ of the deterministic linear complementarity problem
`LCP(M, q)`. -/
@[expose] def lcpMaximalSupport (M : Matrix ι ι ℝ) (q : ι → ℝ) : Set ι :=
  {i : ι | ∃ z ∈ lcpSolSet M q, 0 < z i}

/-- Definitional expansion of `Papers.arxiv_2208_13445.lcpMaximalSupport`. -/
theorem lcpMaximalSupport_def (M : Matrix ι ι ℝ) (q : ι → ℝ) :
    lcpMaximalSupport M q = {i : ι | ∃ z ∈ lcpSolSet M q, 0 < z i} :=
  rfl

/-- Coordinate `i` belongs to `lcpMaximalSupport M q` if and only if some solution
`z ∈ lcpSolSet M q` has `0 < z i`. -/
@[simp, grind =]
theorem mem_lcpMaximalSupport_iff {M : Matrix ι ι ℝ} {q : ι → ℝ} {i : ι} :
    i ∈ lcpMaximalSupport M q ↔ ∃ z ∈ lcpSolSet M q, 0 < z i :=
  Iff.rfl

/-- For every solution `r ∈ lcpSolSet M q`, its positive coordinate support `posSupport r` is
contained in `lcpMaximalSupport M q`. -/
theorem posSupport_subset_lcpMaximalSupport {M : Matrix ι ι ℝ} {q r : ι → ℝ}
    (hr : r ∈ lcpSolSet M q) :
    posSupport r ⊆ lcpMaximalSupport M q :=
  fun _ hi ↦ ⟨r, hr, mem_posSupport.mp hi⟩

/-- Every solution `r ∈ lcpSolSet M q` vanishes outside `lcpMaximalSupport M q`. -/
theorem eq_zero_of_mem_lcpSolSet_of_not_mem_lcpMaximalSupport {M : Matrix ι ι ℝ} {q r : ι → ℝ}
    (hr : r ∈ lcpSolSet M q) {i : ι} (hi : i ∉ lcpMaximalSupport M q) :
    r i = 0 := by
  have hr_nn : 0 ≤ r i := (isLCPSolution_iff.mp (mem_lcpSolSet.mp hr)).1 i
  have hr_le : r i ≤ 0 := le_of_not_gt fun hpos ↦ hi ⟨r, hr, hpos⟩
  exact le_antisymm hr_le hr_nn

/-- Subvector form of `eq_zero_of_mem_lcpSolSet_of_not_mem_lcpMaximalSupport`: for any
`r ∈ lcpSolSet M q`, `subvec r (lcpMaximalSupport M q)ᶜ = 0`. -/
theorem subvec_compl_lcpMaximalSupport_eq_zero {M : Matrix ι ι ℝ} {q r : ι → ℝ}
    (hr : r ∈ lcpSolSet M q) :
    subvec r (lcpMaximalSupport M q)ᶜ = 0 :=
  subvec_eq_zero_iff.mpr fun _ hi ↦ eq_zero_of_mem_lcpSolSet_of_not_mem_lcpMaximalSupport hr hi

/-- For a monotone matrix `M`, every nominal solution `r ∈ lcpSolSet M q` has zero slack
`(M *ᵥ r + q) i = 0` at every coordinate `i ∈ lcpMaximalSupport M q`. -/
theorem coord_nominal_eq_zero_of_mem_lcpMaximalSupport {M : Matrix ι ι ℝ} (hM : IsMonotoneMatrix M)
    {q r : ι → ℝ} (hr : r ∈ lcpSolSet M q) {i : ι} (hi : i ∈ lcpMaximalSupport M q) :
    (M *ᵥ r + q) i = 0 := by
  obtain ⟨z, hz, hzi⟩ := mem_lcpMaximalSupport_iff.mp hi
  exact hM.coord_add_eq_zero_of_isLCPSolution (mem_lcpSolSet.mp hz) (mem_lcpSolSet.mp hr) hzi

/-- Row-submatrix nominal active-slack vanishing on `lcpMaximalSupport M q`: if `M` is monotone and
`r ∈ lcpSolSet M q`, then $M_{\mathcal{P}, \cdot} r + q_{\mathcal{P}} = 0$. -/
theorem rowSubmatrix_lcpMaximalSupport_nominal_eq_zero {M : Matrix ι ι ℝ} (hM : IsMonotoneMatrix M)
    {q r : ι → ℝ} (hr : r ∈ lcpSolSet M q) :
    rowSubmatrix M (lcpMaximalSupport M q) *ᵥ r + subvec q (lcpMaximalSupport M q) = 0 :=
  rowSubmatrix_mulVec_add_subvec_eq_zero_iff.mpr fun _ hi ↦
    coord_nominal_eq_zero_of_mem_lcpMaximalSupport hM hr hi

/-- Symmetric positive semidefinite specialization of
`rowSubmatrix_lcpMaximalSupport_nominal_eq_zero`. -/
theorem PosSemidef.rowSubmatrix_lcpMaximalSupport_nominal_eq_zero {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) {q r : ι → ℝ} (hr : r ∈ lcpSolSet M q) :
    rowSubmatrix M (lcpMaximalSupport M q) *ᵥ r + subvec q (lcpMaximalSupport M q) = 0 :=
  Papers.arxiv_2208_13445.rowSubmatrix_lcpMaximalSupport_nominal_eq_zero hM.isMonotoneMatrix hr

end MaximalSupport

section PerturbationVanishing

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Coordinatewise perturbation vanishing on `lcpMaximalSupport M q`: if `M` is monotone,
`0 ∈ intrinsicInterior ℝ U`, and `(D, r)` solves the AAR-LCP, then `((M * D + T) *ᵥ u) i = 0` for
every `i ∈ lcpMaximalSupport M q` and every `u ∈ U`. -/
theorem coord_perturbation_eq_zero_of_mem_lcpMaximalSupport {M : Matrix ι ι ℝ}
    (hM : IsMonotoneMatrix M) {q : ι → ℝ} {T : Matrix ι κ ℝ} {U : Set (κ → ℝ)}
    (h0 : (0 : κ → ℝ) ∈ intrinsicInterior ℝ U) {D : Matrix ι κ ℝ} {r : ι → ℝ}
    (hsol : IsAARLCPSolution M q T U D r) {i : ι} (hi : i ∈ lcpMaximalSupport M q)
    {u : κ → ℝ} (hu : u ∈ U) :
    ((M * D + T) *ᵥ u) i = 0 := by
  have hr : r ∈ lcpSolSet M q :=
    mem_lcpSolSet.mpr (hsol.nominal_isLCPSolution (zero_mem_of_zero_mem_intrinsicInterior h0))
  have hnom_i : (M *ᵥ r + q) i = 0 := coord_nominal_eq_zero_of_mem_lcpMaximalSupport hM hr hi
  let g : (κ → ℝ) →ᵃ[ℝ] ℝ := (LinearMap.proj i ∘ₗ (M * D + T).mulVecLin).toAffineMap
  have hg_apply : ∀ y : κ → ℝ, g y = ((M * D + T) *ᵥ y) i := fun _ ↦ rfl
  have hg_nn : ∀ y ∈ U, 0 ≤ g y := fun y hy ↦ by
    have hsl := hsol.slack_nonneg hy i
    rw [affine_slack_eq_add_mulVec_add, Pi.add_apply, hnom_i, add_zero] at hsl
    exact hsl
  exact TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hg_nn h0
    (by simp only [hg_apply, mulVec_zero, Pi.zero_apply]) hu

/-- Row-submatrix perturbation vanishing on `lcpMaximalSupport M q`: if `M` is monotone,
`0 ∈ intrinsicInterior ℝ U`, and `(D, r)` solves the AAR-LCP, then
$M_{\mathcal{P}, \cdot} D u + T_{\mathcal{P}, \cdot} u = 0$ for every $u \in \mathcal{U}$. -/
theorem rowSubmatrix_lcpMaximalSupport_perturbation_eq_zero {M : Matrix ι ι ℝ}
    (hM : IsMonotoneMatrix M) {q : ι → ℝ} {T : Matrix ι κ ℝ} {U : Set (κ → ℝ)}
    (h0 : (0 : κ → ℝ) ∈ intrinsicInterior ℝ U) {D : Matrix ι κ ℝ} {r : ι → ℝ}
    (hsol : IsAARLCPSolution M q T U D r) {u : κ → ℝ} (hu : u ∈ U) :
    rowSubmatrix M (lcpMaximalSupport M q) *ᵥ (D *ᵥ u) +
      rowSubmatrix T (lcpMaximalSupport M q) *ᵥ u = 0 := by
  have hrow :
      rowSubmatrix M (lcpMaximalSupport M q) *ᵥ (D *ᵥ u) +
        rowSubmatrix T (lcpMaximalSupport M q) *ᵥ u =
      (rowSubmatrix M (lcpMaximalSupport M q) * D + rowSubmatrix T (lcpMaximalSupport M q)) *ᵥ u :=
    by rw [add_mulVec, mulVec_mulVec]
  rw [hrow, rowSubmatrix_mul_add_mulVec_eq_zero_iff]
  exact fun _ hi ↦ coord_perturbation_eq_zero_of_mem_lcpMaximalSupport hM h0 hsol hi hu

/-- Basis-vector perturbation vanishing on `lcpMaximalSupport M q`: if `M` is monotone,
`0 ∈ intrinsicInterior ℝ U`, and `(D, r)` solves the AAR-LCP, then
$(M_{\mathcal{P}, \cdot} D + T_{\mathcal{P}, \cdot}) v^j = 0$ for every basis vector `v j` of
`Submodule.span ℝ U`. -/
theorem rowSubmatrix_lcpMaximalSupport_basis_eq_zero {ν : Type*} {M : Matrix ι ι ℝ}
    (hM : IsMonotoneMatrix M) {q : ι → ℝ} {T : Matrix ι κ ℝ} {U : Set (κ → ℝ)}
    (h0 : (0 : κ → ℝ) ∈ intrinsicInterior ℝ U)
    (v : Module.Basis ν ℝ (Submodule.span ℝ U)) {D : Matrix ι κ ℝ} {r : ι → ℝ}
    (hsol : IsAARLCPSolution M q T U D r) (j : ν) :
    (rowSubmatrix M (lcpMaximalSupport M q) * D +
      rowSubmatrix T (lcpMaximalSupport M q)) *ᵥ (v j : κ → ℝ) = 0 := by
  let L : (κ → ℝ) →ₗ[ℝ] (lcpMaximalSupport M q → ℝ) :=
    (rowSubmatrix M (lcpMaximalSupport M q) * D + rowSubmatrix T (lcpMaximalSupport M q)).mulVecLin
  have hker : Submodule.span ℝ U ≤ LinearMap.ker L :=
    Submodule.span_le.mpr fun u hu ↦ by
      rw [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply,
        rowSubmatrix_mul_add_mulVec_eq_zero_iff]
      exact fun _ hi ↦ coord_perturbation_eq_zero_of_mem_lcpMaximalSupport hM h0 hsol hi hu
  exact LinearMap.mem_ker.mp (hker (v j).2)

/-- Symmetric positive semidefinite specialization of
`rowSubmatrix_lcpMaximalSupport_perturbation_eq_zero`. -/
theorem PosSemidef.rowSubmatrix_lcpMaximalSupport_perturbation_eq_zero {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) {q : ι → ℝ} {T : Matrix ι κ ℝ} {U : Set (κ → ℝ)}
    (h0 : (0 : κ → ℝ) ∈ intrinsicInterior ℝ U) {D : Matrix ι κ ℝ} {r : ι → ℝ}
    (hsol : IsAARLCPSolution M q T U D r) {u : κ → ℝ} (hu : u ∈ U) :
    rowSubmatrix M (lcpMaximalSupport M q) *ᵥ (D *ᵥ u) +
      rowSubmatrix T (lcpMaximalSupport M q) *ᵥ u = 0 :=
  Papers.arxiv_2208_13445.rowSubmatrix_lcpMaximalSupport_perturbation_eq_zero
    hM.isMonotoneMatrix h0 hsol hu

/-- Symmetric positive semidefinite specialization of
`rowSubmatrix_lcpMaximalSupport_basis_eq_zero`. -/
theorem PosSemidef.rowSubmatrix_lcpMaximalSupport_basis_eq_zero {ν : Type*} {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) {q : ι → ℝ} {T : Matrix ι κ ℝ} {U : Set (κ → ℝ)}
    (h0 : (0 : κ → ℝ) ∈ intrinsicInterior ℝ U)
    (v : Module.Basis ν ℝ (Submodule.span ℝ U)) {D : Matrix ι κ ℝ} {r : ι → ℝ}
    (hsol : IsAARLCPSolution M q T U D r) (j : ν) :
    (rowSubmatrix M (lcpMaximalSupport M q) * D +
      rowSubmatrix T (lcpMaximalSupport M q)) *ᵥ (v j : κ → ℝ) = 0 :=
  Papers.arxiv_2208_13445.rowSubmatrix_lcpMaximalSupport_basis_eq_zero
    hM.isMonotoneMatrix h0 v hsol j

end PerturbationVanishing

/-! ### 2. Sharp maximal-support AAR-LCP characterization and counterexample -/

section MaximalSupportCharacterization

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Coordinatewise maximal-support characterization of AAR-LCP solutions for monotone `M` under
`0 ∈ intrinsicInterior ℝ U` and robust decision and slack nonnegativity. -/
theorem isAARLCPSolution_iff_coord_lcpMaximalSupport {ν : Type*} {M : Matrix ι ι ℝ}
    (hM : IsMonotoneMatrix M) {q : ι → ℝ} {T : Matrix ι κ ℝ} {U : Set (κ → ℝ)}
    (h0 : (0 : κ → ℝ) ∈ intrinsicInterior ℝ U) (v : Module.Basis ν ℝ (Submodule.span ℝ U))
    {D : Matrix ι κ ℝ} {r : ι → ℝ}
    (hz : ∀ u ∈ U, 0 ≤ D *ᵥ u + r) (hslack : ∀ u ∈ U, 0 ≤ M *ᵥ (D *ᵥ u + r) + (q + T *ᵥ u)) :
    IsAARLCPSolution M q T U D r ↔
      (∀ i ∉ lcpMaximalSupport M q, r i = 0) ∧
        (∀ i ∈ lcpMaximalSupport M q, (M *ᵥ r + q) i = 0) ∧
        ∀ j : ν, ∀ i ∈ lcpMaximalSupport M q, ((M * D + T) *ᵥ (v j : κ → ℝ)) i = 0 := by
  constructor
  · intro hsol
    have hr : r ∈ lcpSolSet M q :=
      mem_lcpSolSet.mpr (hsol.nominal_isLCPSolution (zero_mem_of_zero_mem_intrinsicInterior h0))
    exact ⟨fun _ hi ↦ eq_zero_of_mem_lcpSolSet_of_not_mem_lcpMaximalSupport hr hi,
      fun _ hi ↦ coord_nominal_eq_zero_of_mem_lcpMaximalSupport hM hr hi,
      fun j ↦ rowSubmatrix_mul_add_mulVec_eq_zero_iff.mp
        (rowSubmatrix_lcpMaximalSupport_basis_eq_zero hM h0 v hsol j)⟩
  · rintro ⟨hr_compl, hnom_P, hbas_P⟩
    have hsub : posSupport r ⊆ lcpMaximalSupport M q := fun i hi ↦ by
      by_contra hnot
      exact (mem_posSupport.mp hi).ne' (hr_compl i hnot)
    rw [isAARLCPSolution_iff_coord_posSupport_and_basis h0 v hz hslack]
    exact ⟨fun i hi ↦ hnom_P i (hsub hi), fun j i hi ↦ hbas_P j i (hsub hi)⟩

/-- **Maximal-support characterization of AAR-LCP solutions**: for monotone `M`,
`0 ∈ intrinsicInterior ℝ U`, basis `v` of `Submodule.span ℝ U`, `∀ u ∈ U, 0 ≤ D *ᵥ u + r`, and
`∀ u ∈ U, 0 ≤ M *ᵥ (D *ᵥ u + r) + (q + T *ᵥ u)`, the affine decision rule `(D, r)` solves the
AAR-LCP if and only if $r_{\bar{\mathcal{P}}} = 0$, $M_{\mathcal{P}, \cdot} r + q_{\mathcal{P}} =
0$, and $(M_{\mathcal{P}, \cdot} D + T_{\mathcal{P}, \cdot}) v^j = 0$ for all `j : ν`. -/
theorem isAARLCPSolution_iff_lcpMaximalSupport {ν : Type*} {M : Matrix ι ι ℝ}
    (hM : IsMonotoneMatrix M) {q : ι → ℝ} {T : Matrix ι κ ℝ} {U : Set (κ → ℝ)}
    (h0 : (0 : κ → ℝ) ∈ intrinsicInterior ℝ U) (v : Module.Basis ν ℝ (Submodule.span ℝ U))
    {D : Matrix ι κ ℝ} {r : ι → ℝ}
    (hz : ∀ u ∈ U, 0 ≤ D *ᵥ u + r) (hslack : ∀ u ∈ U, 0 ≤ M *ᵥ (D *ᵥ u + r) + (q + T *ᵥ u)) :
    IsAARLCPSolution M q T U D r ↔
      subvec r (lcpMaximalSupport M q)ᶜ = 0 ∧
        rowSubmatrix M (lcpMaximalSupport M q) *ᵥ r + subvec q (lcpMaximalSupport M q) = 0 ∧
        ∀ j : ν,
          (rowSubmatrix M (lcpMaximalSupport M q) * D +
            rowSubmatrix T (lcpMaximalSupport M q)) *ᵥ (v j : κ → ℝ) = 0 := by
  simp only [subvec_eq_zero_iff, Set.mem_compl_iff, rowSubmatrix_mulVec_add_subvec_eq_zero_iff,
    rowSubmatrix_mul_add_mulVec_eq_zero_iff]
  exact isAARLCPSolution_iff_coord_lcpMaximalSupport hM h0 v hz hslack

/-- Symmetric positive semidefinite specialization of `isAARLCPSolution_iff_lcpMaximalSupport`. -/
theorem PosSemidef.isAARLCPSolution_iff_lcpMaximalSupport {ν : Type*} {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) {q : ι → ℝ} {T : Matrix ι κ ℝ} {U : Set (κ → ℝ)}
    (h0 : (0 : κ → ℝ) ∈ intrinsicInterior ℝ U) (v : Module.Basis ν ℝ (Submodule.span ℝ U))
    {D : Matrix ι κ ℝ} {r : ι → ℝ}
    (hz : ∀ u ∈ U, 0 ≤ D *ᵥ u + r) (hslack : ∀ u ∈ U, 0 ≤ M *ᵥ (D *ᵥ u + r) + (q + T *ᵥ u)) :
    IsAARLCPSolution M q T U D r ↔
      subvec r (lcpMaximalSupport M q)ᶜ = 0 ∧
        rowSubmatrix M (lcpMaximalSupport M q) *ᵥ r + subvec q (lcpMaximalSupport M q) = 0 ∧
        ∀ j : ν,
          (rowSubmatrix M (lcpMaximalSupport M q) * D +
            rowSubmatrix T (lcpMaximalSupport M q)) *ᵥ (v j : κ → ℝ) = 0 :=
  Papers.arxiv_2208_13445.isAARLCPSolution_iff_lcpMaximalSupport
    hM.isMonotoneMatrix h0 v hz hslack

end MaximalSupportCharacterization

section CounterexampleWithoutComplementZero

/-- **Sharpness counterexample on `Fin 2` for omitting $r_{\bar{\mathcal{P}}} = 0$**: for
$M = I_2$, $q = (2, -2)^\top$, $T = I_2$, $\mathcal{U} = [-1, 1]^2$,
$D = \begin{bmatrix} 0 & 0 \\ 0 & -1 \end{bmatrix}$, and $r = (1, 2)^\top$, every standing
assumption holds (`M.PosDef`, `M.PosSemidef`, `IsMonotoneMatrix M`, full column rank of `T`,
convexity and compactness of `U` with `0 ∈ intrinsicInterior ℝ U`, `HasFixedFirstRows 1 D`, robust
decision nonnegativity, and robust slack nonnegativity), $\mathcal{P} = \{1\}$, and both
$M_{\mathcal{P}, \cdot} r + q_{\mathcal{P}} = 0$ and $(M_{\mathcal{P}, \cdot} D +
T_{\mathcal{P}, \cdot}) v^j = 0$ hold on the box linear-hull basis, yet `(D, r)` is **not** an
AAR-LCP solution because $r_0 = 1 > 0$ violates complementarity on $[2] \setminus \mathcal{P}$. -/
theorem exists_counterexample_lcpMaximalSupport_without_complement_zero :
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    let q : Fin 2 → ℝ := ![2, -2]
    let T : Matrix (Fin 2) (Fin 2) ℝ := 1
    let uLo : Fin 2 → ℝ := ![-1, -1]
    let uHi : Fin 2 → ℝ := ![1, 1]
    let U : Set (Fin 2 → ℝ) := boxUncertaintySet uLo uHi
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![0, -1]]
    let r : Fin 2 → ℝ := ![1, 2]
    ∃ hbnd : ∀ j : Fin 2, uLo j < 0 ∧ 0 < uHi j,
      M.PosDef ∧
      M.PosSemidef ∧
      IsMonotoneMatrix M ∧
      Function.Injective T.mulVecLin ∧
      Convex ℝ U ∧
      IsCompact U ∧
      (0 : Fin 2 → ℝ) ∈ intrinsicInterior ℝ U ∧
      HasFixedFirstRows 1 D ∧
      (∀ u ∈ U, 0 ≤ D *ᵥ u + r) ∧
      (∀ u ∈ U, 0 ≤ M *ᵥ (D *ᵥ u + r) + (q + T *ᵥ u)) ∧
      lcpMaximalSupport M q = {(1 : Fin 2)} ∧
      rowSubmatrix M (lcpMaximalSupport M q) *ᵥ r + subvec q (lcpMaximalSupport M q) = 0 ∧
      (∀ j : Fin 2,
        (rowSubmatrix M (lcpMaximalSupport M q) * D + rowSubmatrix T (lcpMaximalSupport M q)) *ᵥ
          (boxSpanBasis hbnd j : Fin 2 → ℝ) = 0) ∧
      ¬ IsAARLCPSolution M q T U D r := by
  intro M q T uLo uHi U D r
  have hbnd : ∀ j : Fin 2, uLo j < 0 ∧ 0 < uHi j := fun j ↦ by
    fin_cases j <;> exact ⟨by norm_num [uLo], by norm_num [uHi]⟩
  have hpd : M.PosDef := Matrix.PosDef.one
  have hpsd : M.PosSemidef := hpd.posSemidef
  have hmon : IsMonotoneMatrix M := hpsd.isMonotoneMatrix
  have hinj : Function.Injective T.mulVecLin := by
    intro x y hxy
    simpa [T] using hxy
  have hfix : HasFixedFirstRows 1 D := by
    intro i hi j
    have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp hi)
    subst hi0
    fin_cases j <;> rfl
  have hz : ∀ u ∈ U, 0 ≤ D *ᵥ u + r := by
    intro u hu i
    obtain ⟨hlo, hhi⟩ := mem_boxUncertaintySet_iff.mp hu
    have hlo0 := hlo 0; have hhi0 := hhi 0; have hlo1 := hlo 1; have hhi1 := hhi 1
    simp only [uLo, uHi, cons_val_zero, cons_val_one, cons_val_fin_one] at hlo0 hhi0 hlo1 hhi1
    fin_cases i
    · change 0 ≤ (D *ᵥ u + r) 0
      simp only [D, r, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one,
        cons_val_fin_one, Pi.add_apply]
      linarith
    · change 0 ≤ (D *ᵥ u + r) 1
      simp only [D, r, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one,
        cons_val_fin_one, Pi.add_apply]
      linarith
  have hslack : ∀ u ∈ U, 0 ≤ M *ᵥ (D *ᵥ u + r) + (q + T *ᵥ u) := by
    intro u hu i
    obtain ⟨hlo, hhi⟩ := mem_boxUncertaintySet_iff.mp hu
    have hlo0 := hlo 0; have hhi0 := hhi 0; have hlo1 := hlo 1; have hhi1 := hhi 1
    simp only [uLo, uHi, cons_val_zero, cons_val_one, cons_val_fin_one] at hlo0 hhi0 hlo1 hhi1
    fin_cases i
    · change 0 ≤ (M *ᵥ (D *ᵥ u + r) + (q + T *ᵥ u)) 0
      simp only [M, T, D, r, q, one_mulVec, mulVec, dotProduct, Fin.sum_univ_two, of_apply,
        cons_val_zero, cons_val_one, cons_val_fin_one, Pi.add_apply]
      linarith
    · change 0 ≤ (M *ᵥ (D *ᵥ u + r) + (q + T *ᵥ u)) 1
      simp only [M, T, D, r, q, one_mulVec, mulVec, dotProduct, Fin.sum_univ_two, of_apply,
        cons_val_zero, cons_val_one, cons_val_fin_one, Pi.add_apply]
      linarith
  have hsol_nom : ![(0 : ℝ), 2] ∈ lcpSolSet M q := by
    rw [mem_lcpSolSet, isLCPSolution_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num [M, q, one_mulVec],
      fun i ↦ by fin_cases i <;> norm_num [M, q, one_mulVec]⟩
  have hP : lcpMaximalSupport M q = {(1 : Fin 2)} := by
    ext i
    rw [mem_lcpMaximalSupport_iff, Set.mem_singleton_iff]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, zero_ne_one, iff_false]
      rintro ⟨z, hz_sol, hz0_pos⟩
      obtain ⟨-, -, hcomp⟩ := isLCPSolution_iff.mp (mem_lcpSolSet.mp hz_sol)
      have hc0 := hcomp 0
      simp only [M, q, one_mulVec, Pi.add_apply, cons_val_zero] at hc0
      nlinarith
    · simp only [Fin.mk_one, Fin.isValue, iff_true]
      exact ⟨![0, 2], hsol_nom, by norm_num⟩
  have hnom_P : rowSubmatrix M (lcpMaximalSupport M q) *ᵥ r + subvec q (lcpMaximalSupport M q) =
      0 := by
    rw [rowSubmatrix_mulVec_add_subvec_eq_zero_iff, hP]
    intro i hi
    rw [Set.mem_singleton_iff.mp hi]
    norm_num [M, q, r, one_mulVec]
  have hbas_P : ∀ j : Fin 2,
      (rowSubmatrix M (lcpMaximalSupport M q) * D + rowSubmatrix T (lcpMaximalSupport M q)) *ᵥ
        (boxSpanBasis hbnd j : Fin 2 → ℝ) = 0 := by
    intro j
    rw [rowSubmatrix_mul_add_mulVec_eq_zero_iff, hP, coe_boxSpanBasis_apply]
    intro i hi
    rw [Set.mem_singleton_iff.mp hi]
    fin_cases j <;>
      norm_num [M, T, D, one_mul, mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply]
  have hnot_sol : ¬ IsAARLCPSolution M q T U D r := by
    intro hsol
    have h0U : (0 : Fin 2 → ℝ) ∈ U :=
      zero_mem_of_zero_mem_intrinsicInterior (zero_mem_intrinsicInterior_boxUncertaintySet hbnd)
    have hmul0 := (isLCPSolution_iff.mp (hsol.nominal_isLCPSolution h0U)).2.2 0
    norm_num [M, q, r, one_mulVec] at hmul0
  exact ⟨hbnd, hpd, hpsd, hmon, hinj, convex_boxUncertaintySet uLo uHi,
    isCompact_boxUncertaintySet uLo uHi, zero_mem_intrinsicInterior_boxUncertaintySet hbnd,
    hfix, hz, hslack, hP, hnom_P, hbas_P, hnot_sol⟩

end CounterexampleWithoutComplementZero

/-! ### 3. Binary-free linear program and MILP equivalence -/

section PSDLinearProgram

variable {n k g : ℕ} {ν : Type*}

/-- Purely continuous **linear feasibility predicate** for AAR-LCPs with positive semidefinite
(monotone) `M` over $\mathcal{U} = \{u \in \mathbb{R}^k \mid \Theta u \ge \zeta\}$, eliminating
both the binary vector $x \in \{0, 1\}^n$ and the big-$M$ constant $b$ from
`IsAARLCPMILPFeasible`. -/
def IsAARLCPPSDLPFeasible (M : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (T : Matrix (Fin n) (Fin k) ℝ) (Θ : Matrix (Fin g) (Fin k) ℝ) (ζ : Fin g → ℝ)
    (v : Module.Basis ν ℝ (Submodule.span ℝ (polyhedralUncertaintySet Θ ζ))) (h : ℕ)
    (D : Matrix (Fin n) (Fin k) ℝ) (r : Fin n → ℝ) (A C : Matrix (Fin g) (Fin n) ℝ) : Prop :=
  (∀ i, 0 ≤ r i) ∧
    (∀ s i, 0 ≤ A s i) ∧
    (∀ s i, 0 ≤ C s i) ∧
    (∀ i ∉ lcpMaximalSupport M q, r i = 0) ∧
    (∀ i ∈ lcpMaximalSupport M q, (M *ᵥ r + q) i = 0) ∧
    (∀ i, 0 ≤ (M *ᵥ r + q) i) ∧
    (∀ i ∈ lcpMaximalSupport M q, ∀ j : ν, ((M * D + T) *ᵥ (v j : Fin k → ℝ)) i = 0) ∧
    (∀ i, 0 ≤ ζ ⬝ᵥ (fun s ↦ A s i) + r i) ∧
    (∀ i, Θᵀ *ᵥ (fun s ↦ A s i) = D i) ∧
    (∀ i, 0 ≤ ζ ⬝ᵥ (fun s ↦ C s i) + (M *ᵥ r + q) i) ∧
    (∀ i, Θᵀ *ᵥ (fun s ↦ C s i) = (M * D + T) i) ∧
    HasFixedFirstRows h D

/-- Definitional expansion of `Papers.arxiv_2208_13445.IsAARLCPPSDLPFeasible`. -/
theorem isAARLCPPSDLPFeasible_def (M : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (T : Matrix (Fin n) (Fin k) ℝ) (Θ : Matrix (Fin g) (Fin k) ℝ) (ζ : Fin g → ℝ)
    (v : Module.Basis ν ℝ (Submodule.span ℝ (polyhedralUncertaintySet Θ ζ))) (h : ℕ)
    (D : Matrix (Fin n) (Fin k) ℝ) (r : Fin n → ℝ) (A C : Matrix (Fin g) (Fin n) ℝ) :
    IsAARLCPPSDLPFeasible M q T Θ ζ v h D r A C ↔
      (∀ i, 0 ≤ r i) ∧
        (∀ s i, 0 ≤ A s i) ∧
        (∀ s i, 0 ≤ C s i) ∧
        (∀ i ∉ lcpMaximalSupport M q, r i = 0) ∧
        (∀ i ∈ lcpMaximalSupport M q, (M *ᵥ r + q) i = 0) ∧
        (∀ i, 0 ≤ (M *ᵥ r + q) i) ∧
        (∀ i ∈ lcpMaximalSupport M q, ∀ j : ν, ((M * D + T) *ᵥ (v j : Fin k → ℝ)) i = 0) ∧
        (∀ i, 0 ≤ ζ ⬝ᵥ (fun s ↦ A s i) + r i) ∧
        (∀ i, Θᵀ *ᵥ (fun s ↦ A s i) = D i) ∧
        (∀ i, 0 ≤ ζ ⬝ᵥ (fun s ↦ C s i) + (M *ᵥ r + q) i) ∧
        (∀ i, Θᵀ *ᵥ (fun s ↦ C s i) = (M * D + T) i) ∧
        HasFixedFirstRows h D :=
  Iff.rfl

@[simp, grind =]
theorem isAARLCPPSDLPFeasible_iff {M : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {T : Matrix (Fin n) (Fin k) ℝ} {Θ : Matrix (Fin g) (Fin k) ℝ} {ζ : Fin g → ℝ}
    {v : Module.Basis ν ℝ (Submodule.span ℝ (polyhedralUncertaintySet Θ ζ))} {h : ℕ}
    {D : Matrix (Fin n) (Fin k) ℝ} {r : Fin n → ℝ} {A C : Matrix (Fin g) (Fin n) ℝ} :
    IsAARLCPPSDLPFeasible M q T Θ ζ v h D r A C ↔
      (∀ i, 0 ≤ r i) ∧
        (∀ s i, 0 ≤ A s i) ∧
        (∀ s i, 0 ≤ C s i) ∧
        (∀ i ∉ lcpMaximalSupport M q, r i = 0) ∧
        (∀ i ∈ lcpMaximalSupport M q, (M *ᵥ r + q) i = 0) ∧
        (∀ i, 0 ≤ (M *ᵥ r + q) i) ∧
        (∀ i ∈ lcpMaximalSupport M q, ∀ j : ν, ((M * D + T) *ᵥ (v j : Fin k → ℝ)) i = 0) ∧
        (∀ i, 0 ≤ ζ ⬝ᵥ (fun s ↦ A s i) + r i) ∧
        (∀ i, Θᵀ *ᵥ (fun s ↦ A s i) = D i) ∧
        (∀ i, 0 ≤ ζ ⬝ᵥ (fun s ↦ C s i) + (M *ᵥ r + q) i) ∧
        (∀ i, Θᵀ *ᵥ (fun s ↦ C s i) = (M * D + T) i) ∧
        HasFixedFirstRows h D :=
  Iff.rfl

/-- Extraction of `HasFixedFirstRows h D` from `IsAARLCPPSDLPFeasible`. -/
theorem IsAARLCPPSDLPFeasible.hasFixedFirstRows {M : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {T : Matrix (Fin n) (Fin k) ℝ} {Θ : Matrix (Fin g) (Fin k) ℝ} {ζ : Fin g → ℝ}
    {v : Module.Basis ν ℝ (Submodule.span ℝ (polyhedralUncertaintySet Θ ζ))} {h : ℕ}
    {D : Matrix (Fin n) (Fin k) ℝ} {r : Fin n → ℝ} {A C : Matrix (Fin g) (Fin n) ℝ}
    (hfeas : IsAARLCPPSDLPFeasible M q T Θ ζ v h D r A C) :
    HasFixedFirstRows h D :=
  hfeas.2.2.2.2.2.2.2.2.2.2.2

/-- **LP soundness**: assuming `0 ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ)` (even
without monotonicity of `M` for this direction), any tuple `(D, r, A, C)` satisfying
`IsAARLCPPSDLPFeasible M q T Θ ζ v h D r A C` defines an AAR-LCP solution `(D, r)`. -/
theorem IsAARLCPPSDLPFeasible.isAARLCPSolution {M : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {T : Matrix (Fin n) (Fin k) ℝ} {Θ : Matrix (Fin g) (Fin k) ℝ} {ζ : Fin g → ℝ}
    {v : Module.Basis ν ℝ (Submodule.span ℝ (polyhedralUncertaintySet Θ ζ))} {h : ℕ}
    {D : Matrix (Fin n) (Fin k) ℝ} {r : Fin n → ℝ} {A C : Matrix (Fin g) (Fin n) ℝ}
    (hfeas : IsAARLCPPSDLPFeasible M q T Θ ζ v h D r A C)
    (h0 : (0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ)) :
    IsAARLCPSolution M q T (polyhedralUncertaintySet Θ ζ) D r := by
  rcases hfeas with
    ⟨-, hA_nn, hC_nn, hr_compl, hnom_P, -, hbas_P, hA_obj, hA_eq, hC_obj, hC_eq, -⟩
  have hz :=
    forall_mem_polyhedralUncertaintySet_mulVec_add_nonneg_of_exists ⟨A, hA_nn, hA_obj, hA_eq⟩
  have hslack' :=
    forall_mem_polyhedralUncertaintySet_mulVec_add_nonneg_of_exists ⟨C, hC_nn, hC_obj, hC_eq⟩
  have hslack : ∀ u ∈ polyhedralUncertaintySet Θ ζ, 0 ≤ M *ᵥ (D *ᵥ u + r) + (q + T *ᵥ u) := by
    intro u hu
    rw [mulVec_affine_slack_eq, affine_slack_eq_add_mulVec_add]
    exact hslack' u hu
  have hsub : posSupport r ⊆ lcpMaximalSupport M q := fun i hi ↦ by
    by_contra hnot
    exact (mem_posSupport.mp hi).ne' (hr_compl i hnot)
  rw [isAARLCPSolution_iff_coord_posSupport_and_basis h0 v hz hslack]
  exact ⟨fun i hi ↦ hnom_P i (hsub hi), fun j i hi ↦ hbas_P i (hsub hi) j⟩

/-- **LP completeness for monotone `M`**: if `M` is monotone,
`0 ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ)`, and `(D, r)` solves the AAR-LCP while
fixing the first `h` rows, then there exist dual matrices `A, C` satisfying
`IsAARLCPPSDLPFeasible M q T Θ ζ v h D r A C`. -/
theorem exists_aarLCPPSDLPFeasible {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsMonotoneMatrix M)
    {q : Fin n → ℝ} {T : Matrix (Fin n) (Fin k) ℝ} {Θ : Matrix (Fin g) (Fin k) ℝ} {ζ : Fin g → ℝ}
    (v : Module.Basis ν ℝ (Submodule.span ℝ (polyhedralUncertaintySet Θ ζ))) {h : ℕ}
    (h0 : (0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ))
    {D : Matrix (Fin n) (Fin k) ℝ} {r : Fin n → ℝ}
    (hsol : IsAARLCPSolution M q T (polyhedralUncertaintySet Θ ζ) D r)
    (hfix : HasFixedFirstRows h D) :
    ∃ A C : Matrix (Fin g) (Fin n) ℝ, IsAARLCPPSDLPFeasible M q T Θ ζ v h D r A C := by
  have h0U := zero_mem_of_zero_mem_intrinsicInterior h0
  have hr_mem : r ∈ lcpSolSet M q := mem_lcpSolSet.mpr (hsol.nominal_isLCPSolution h0U)
  obtain ⟨hr_nn, hslack_nn, -⟩ := isLCPSolution_iff.mp (mem_lcpSolSet.mp hr_mem)
  have hz_rob : ∀ u ∈ polyhedralUncertaintySet Θ ζ, 0 ≤ D *ᵥ u + r :=
    fun _ hu i ↦ hsol.decision_nonneg hu i
  have hslack_rob : ∀ u ∈ polyhedralUncertaintySet Θ ζ, 0 ≤ (M * D + T) *ᵥ u + (M *ᵥ r + q) := by
    intro u hu i
    rw [← affine_slack_eq_add_mulVec_add]
    exact hsol.slack_nonneg hu i
  obtain ⟨A, hA_nn, hA_obj, hA_eq⟩ :=
    (forall_mem_polyhedralUncertaintySet_mulVec_add_nonneg_iff ⟨0, h0U⟩ D r).mp hz_rob
  obtain ⟨C, hC_nn, hC_obj, hC_eq⟩ :=
    (forall_mem_polyhedralUncertaintySet_mulVec_add_nonneg_iff ⟨0, h0U⟩ (M * D + T)
      (M *ᵥ r + q)).mp hslack_rob
  refine ⟨A, C, hr_nn, hA_nn, hC_nn,
    fun _ hi ↦ eq_zero_of_mem_lcpSolSet_of_not_mem_lcpMaximalSupport hr_mem hi,
    fun _ hi ↦ coord_nominal_eq_zero_of_mem_lcpMaximalSupport hM hr_mem hi,
    hslack_nn,
    fun i hi j ↦ rowSubmatrix_mul_add_mulVec_eq_zero_iff.mp
      (rowSubmatrix_lcpMaximalSupport_basis_eq_zero hM h0 v hsol j) i hi,
    hA_obj, hA_eq, hC_obj, hC_eq, hfix⟩

/-- **Exact equivalence between AAR-LCP solutions and binary-free LP feasibility** for fixed
`(D, r)` under monotone `M` and `0 ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ)`. -/
theorem isAARLCPSolution_and_hasFixedFirstRows_iff_psdLP {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsMonotoneMatrix M) {q : Fin n → ℝ} {T : Matrix (Fin n) (Fin k) ℝ}
    {Θ : Matrix (Fin g) (Fin k) ℝ} {ζ : Fin g → ℝ}
    (v : Module.Basis ν ℝ (Submodule.span ℝ (polyhedralUncertaintySet Θ ζ))) {h : ℕ}
    (h0 : (0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ))
    {D : Matrix (Fin n) (Fin k) ℝ} {r : Fin n → ℝ} :
    (IsAARLCPSolution M q T (polyhedralUncertaintySet Θ ζ) D r ∧ HasFixedFirstRows h D) ↔
      ∃ A C : Matrix (Fin g) (Fin n) ℝ, IsAARLCPPSDLPFeasible M q T Θ ζ v h D r A C :=
  ⟨fun ⟨hsol, hfix⟩ ↦ exists_aarLCPPSDLPFeasible hM v h0 hsol hfix,
    fun ⟨_, _, hfeas⟩ ↦ ⟨hfeas.isAARLCPSolution h0, hfeas.hasFixedFirstRows⟩⟩

/-- Symmetric positive semidefinite specialization of
`isAARLCPSolution_and_hasFixedFirstRows_iff_psdLP`. -/
theorem PosSemidef.isAARLCPSolution_and_hasFixedFirstRows_iff_psdLP {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) {q : Fin n → ℝ} {T : Matrix (Fin n) (Fin k) ℝ}
    {Θ : Matrix (Fin g) (Fin k) ℝ} {ζ : Fin g → ℝ}
    (v : Module.Basis ν ℝ (Submodule.span ℝ (polyhedralUncertaintySet Θ ζ))) {h : ℕ}
    (h0 : (0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ))
    {D : Matrix (Fin n) (Fin k) ℝ} {r : Fin n → ℝ} :
    (IsAARLCPSolution M q T (polyhedralUncertaintySet Θ ζ) D r ∧ HasFixedFirstRows h D) ↔
      ∃ A C : Matrix (Fin g) (Fin n) ℝ, IsAARLCPPSDLPFeasible M q T Θ ζ v h D r A C :=
  Papers.arxiv_2208_13445.isAARLCPSolution_and_hasFixedFirstRows_iff_psdLP
    hM.isMonotoneMatrix v h0

/-- **Equivalence between binary-free LP feasibility and big-$M$ MILP feasibility** for fixed
`(D, r)` under monotone `M` and `0 ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ)`. -/
theorem psdLP_iff_exists_bigM_milp {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsMonotoneMatrix M)
    {q : Fin n → ℝ} {T : Matrix (Fin n) (Fin k) ℝ} {Θ : Matrix (Fin g) (Fin k) ℝ} {ζ : Fin g → ℝ}
    (v : Module.Basis ν ℝ (Submodule.span ℝ (polyhedralUncertaintySet Θ ζ))) {h : ℕ}
    (h0 : (0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ))
    {D : Matrix (Fin n) (Fin k) ℝ} {r : Fin n → ℝ} :
    (∃ A C : Matrix (Fin g) (Fin n) ℝ, IsAARLCPPSDLPFeasible M q T Θ ζ v h D r A C) ↔
      ∃ (b : ℝ) (x : Fin n → ℝ) (A C : Matrix (Fin g) (Fin n) ℝ),
        IsAARLCPMILPFeasible M q T Θ ζ v h b x D r A C :=
  (isAARLCPSolution_and_hasFixedFirstRows_iff_psdLP hM v h0).symm.trans
    (isAARLCPSolution_and_hasFixedFirstRows_iff_exists_bigM_milp (v := v) h0)

/-- Symmetric positive semidefinite specialization of `psdLP_iff_exists_bigM_milp`. -/
theorem PosSemidef.psdLP_iff_exists_bigM_milp {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    {q : Fin n → ℝ} {T : Matrix (Fin n) (Fin k) ℝ} {Θ : Matrix (Fin g) (Fin k) ℝ} {ζ : Fin g → ℝ}
    (v : Module.Basis ν ℝ (Submodule.span ℝ (polyhedralUncertaintySet Θ ζ))) {h : ℕ}
    (h0 : (0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ))
    {D : Matrix (Fin n) (Fin k) ℝ} {r : Fin n → ℝ} :
    (∃ A C : Matrix (Fin g) (Fin n) ℝ, IsAARLCPPSDLPFeasible M q T Θ ζ v h D r A C) ↔
      ∃ (b : ℝ) (x : Fin n → ℝ) (A C : Matrix (Fin g) (Fin n) ℝ),
        IsAARLCPMILPFeasible M q T Θ ζ v h b x D r A C :=
  Papers.arxiv_2208_13445.psdLP_iff_exists_bigM_milp hM.isMonotoneMatrix v h0

/-- **Problem-level binary-free LP feasibility equivalence**: under monotone `M` and
`0 ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ)`, the linear program `IsAARLCPPSDLPFeasible`
is feasible if and only if an AAR-LCP solution `(D, r)` fixing the first `h` rows exists. -/
theorem exists_psdLP_iff_exists_aarLCPSolution {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsMonotoneMatrix M) {q : Fin n → ℝ} {T : Matrix (Fin n) (Fin k) ℝ}
    {Θ : Matrix (Fin g) (Fin k) ℝ} {ζ : Fin g → ℝ}
    (v : Module.Basis ν ℝ (Submodule.span ℝ (polyhedralUncertaintySet Θ ζ))) (h : ℕ)
    (h0 : (0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ)) :
    (∃ D r A C, IsAARLCPPSDLPFeasible M q T Θ ζ v h D r A C) ↔
      ∃ D r, IsAARLCPSolution M q T (polyhedralUncertaintySet Θ ζ) D r ∧ HasFixedFirstRows h D :=
  ⟨fun ⟨D, r, _, _, hfeas⟩ ↦ ⟨D, r, hfeas.isAARLCPSolution h0, hfeas.hasFixedFirstRows⟩,
    fun ⟨D, r, hsol, hfix⟩ ↦
      let ⟨A, C, hfeas⟩ := exists_aarLCPPSDLPFeasible hM v h0 hsol hfix
      ⟨D, r, A, C, hfeas⟩⟩

/-- Fully adjustable (`h = 0`) specialization of `exists_psdLP_iff_exists_aarLCPSolution`. -/
theorem exists_psdLP_zero_iff_exists_aarLCPSolution {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsMonotoneMatrix M) {q : Fin n → ℝ} {T : Matrix (Fin n) (Fin k) ℝ}
    {Θ : Matrix (Fin g) (Fin k) ℝ} {ζ : Fin g → ℝ}
    (v : Module.Basis ν ℝ (Submodule.span ℝ (polyhedralUncertaintySet Θ ζ)))
    (h0 : (0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ)) :
    (∃ D r A C, IsAARLCPPSDLPFeasible M q T Θ ζ v 0 D r A C) ↔
      ∃ D r, IsAARLCPSolution M q T (polyhedralUncertaintySet Θ ζ) D r :=
  (exists_psdLP_iff_exists_aarLCPSolution hM v 0 h0).trans
    ⟨fun ⟨D, r, hsol, _⟩ ↦ ⟨D, r, hsol⟩,
      fun ⟨D, r, hsol⟩ ↦ ⟨D, r, hsol, hasFixedFirstRows_zero D⟩⟩

/-- Symmetric positive semidefinite specialization of `exists_psdLP_iff_exists_aarLCPSolution`. -/
theorem PosSemidef.exists_psdLP_iff_exists_aarLCPSolution {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) {q : Fin n → ℝ} {T : Matrix (Fin n) (Fin k) ℝ}
    {Θ : Matrix (Fin g) (Fin k) ℝ} {ζ : Fin g → ℝ}
    (v : Module.Basis ν ℝ (Submodule.span ℝ (polyhedralUncertaintySet Θ ζ))) (h : ℕ)
    (h0 : (0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ)) :
    (∃ D r A C, IsAARLCPPSDLPFeasible M q T Θ ζ v h D r A C) ↔
      ∃ D r, IsAARLCPSolution M q T (polyhedralUncertaintySet Θ ζ) D r ∧ HasFixedFirstRows h D :=
  Papers.arxiv_2208_13445.exists_psdLP_iff_exists_aarLCPSolution hM.isMonotoneMatrix v h h0

end PSDLinearProgram

/-! ### 4. Polyhedral $\mathrm{SOL}(q, M)$, convex QP, and $n$-LP characterization of $\mathcal{P}$
-/

section PolyhedralQPAndSupportLP

variable {ι : Type*} [Fintype ι]

/-- Polyhedral description $\{z \ge 0 \mid M z + q \ge 0,\; q^\top(z - \bar{z}) = 0,\;
(M + M^\top)(z - \bar{z}) = 0\}$ of the monotone LCP solution set `lcpSolSet M q` relative to a
reference solution `zBar`. -/
@[expose] def monotoneLCPPolyhedron (M : Matrix ι ι ℝ) (q zBar : ι → ℝ) : Set (ι → ℝ) :=
  {z : ι → ℝ | (∀ i, 0 ≤ z i) ∧ (∀ i, 0 ≤ (M *ᵥ z + q) i) ∧
    q ⬝ᵥ (z - zBar) = 0 ∧ (M + Mᵀ) *ᵥ (z - zBar) = 0}

/-- Definitional expansion of `Papers.arxiv_2208_13445.monotoneLCPPolyhedron`. -/
theorem monotoneLCPPolyhedron_def (M : Matrix ι ι ℝ) (q zBar : ι → ℝ) :
    monotoneLCPPolyhedron M q zBar =
      {z : ι → ℝ | (∀ i, 0 ≤ z i) ∧ (∀ i, 0 ≤ (M *ᵥ z + q) i) ∧
        q ⬝ᵥ (z - zBar) = 0 ∧ (M + Mᵀ) *ᵥ (z - zBar) = 0} :=
  rfl

@[simp, grind =]
theorem mem_monotoneLCPPolyhedron_iff {M : Matrix ι ι ℝ} {q zBar z : ι → ℝ} :
    z ∈ monotoneLCPPolyhedron M q zBar ↔
      (∀ i, 0 ≤ z i) ∧ (∀ i, 0 ≤ (M *ᵥ z + q) i) ∧
        q ⬝ᵥ (z - zBar) = 0 ∧ (M + Mᵀ) *ᵥ (z - zBar) = 0 :=
  Iff.rfl

/-- **Polyhedral solution-set representation**: for any monotone matrix `M` and any reference
solution `zBar ∈ lcpSolSet M q`, `lcpSolSet M q = monotoneLCPPolyhedron M q zBar`. -/
theorem lcpSolSet_eq_monotoneLCPPolyhedron {M : Matrix ι ι ℝ} (hM : IsMonotoneMatrix M)
    {q zBar : ι → ℝ} (hzBar : zBar ∈ lcpSolSet M q) :
    lcpSolSet M q = monotoneLCPPolyhedron M q zBar :=
  hM.lcpSolutionSet_eq_polyhedron (mem_lcpSolSet.mp hzBar)

/-- Symmetric positive semidefinite specialization of `lcpSolSet_eq_monotoneLCPPolyhedron`. -/
theorem PosSemidef.lcpSolSet_eq_monotoneLCPPolyhedron {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {q zBar : ι → ℝ} (hzBar : zBar ∈ lcpSolSet M q) :
    lcpSolSet M q = monotoneLCPPolyhedron M q zBar :=
  Papers.arxiv_2208_13445.lcpSolSet_eq_monotoneLCPPolyhedron hM.isMonotoneMatrix hzBar

private lemma convex_combination_gap_identity (M : Matrix ι ι ℝ) (q x y : ι → ℝ) {a b : ℝ}
    (hab : a + b = 1) :
    a * (x ⬝ᵥ (M *ᵥ x + q)) + b * (y ⬝ᵥ (M *ᵥ y + q)) -
        (a • x + b • y) ⬝ᵥ (M *ᵥ (a • x + b • y) + q) =
      a * b * ((x - y) ⬝ᵥ (M *ᵥ (x - y))) := by
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have hlin :
      a * (x ⬝ᵥ q) + (1 - a) * (y ⬝ᵥ q) - (a • x + (1 - a) • y) ⬝ᵥ q = 0 := by
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  have hquad :
      a * (x ⬝ᵥ (M *ᵥ x)) + (1 - a) * (y ⬝ᵥ (M *ᵥ y)) -
          (a • x + (1 - a) • y) ⬝ᵥ (M *ᵥ (a • x + (1 - a) • y)) =
        a * (1 - a) * ((x - y) ⬝ᵥ (M *ᵥ (x - y))) := by
    rw [mulVec_add, mulVec_smul, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, mulVec_sub, sub_dotProduct,
      dotProduct_sub, dotProduct_sub]
    simp only [smul_eq_mul]
    ring
  rw [dotProduct_add, dotProduct_add, dotProduct_add]
  linear_combination hquad + hlin

/-- **Convexity of the LCP complementarity-gap quadratic objective**: for any monotone matrix `M`,
`fun z : ι → ℝ ↦ z ⬝ᵥ (M *ᵥ z + q)` is convex on `Set.univ`. -/
theorem convexOn_lcpGapQuadratic {M : Matrix ι ι ℝ} (hM : IsMonotoneMatrix M) (q : ι → ℝ) :
    ConvexOn ℝ Set.univ (fun z : ι → ℝ ↦ z ⬝ᵥ (M *ᵥ z + q)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hident := convex_combination_gap_identity M q x y hab
  have hnonneg : 0 ≤ a * b * ((x - y) ⬝ᵥ (M *ᵥ (x - y))) :=
    mul_nonneg (mul_nonneg ha hb) (hM (x - y))
  simp only [smul_eq_mul]
  linarith

/-- Symmetric positive semidefinite specialization of `convexOn_lcpGapQuadratic`. -/
theorem PosSemidef.convexOn_lcpGapQuadratic {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (q : ι → ℝ) :
    ConvexOn ℝ Set.univ (fun z : ι → ℝ ↦ z ⬝ᵥ (M *ᵥ z + q)) :=
  Papers.arxiv_2208_13445.convexOn_lcpGapQuadratic hM.isMonotoneMatrix q

/-- **Convex quadratic optimization characterization of nominal solutions**: whenever
`(lcpSolSet M q).Nonempty`, a vector `z` belongs to `lcpSolSet M q` if and only if `z` is feasible
for `LCP(M, q)` and minimizes the complementarity-gap quadratic objective
`fun w ↦ w ⬝ᵥ (M *ᵥ w + q)` over `{w | IsLCPFeasible M q w}`. -/
theorem mem_lcpSolSet_iff_isMinOn_lcpFeasible {M : Matrix ι ι ℝ} {q z : ι → ℝ}
    (hne : (lcpSolSet M q).Nonempty) :
    z ∈ lcpSolSet M q ↔
      IsLCPFeasible M q z ∧
        IsMinOn (fun w : ι → ℝ ↦ w ⬝ᵥ (M *ᵥ w + q)) {w : ι → ℝ | IsLCPFeasible M q w} z := by
  obtain ⟨zBar, hzBar⟩ := hne
  have hzBar_sol := mem_lcpSolSet.mp hzBar
  have hzBar_dot := (isLCPSolution_iff_dotProduct_eq_zero.mp hzBar_sol).2.2
  have hgap_nn : ∀ w : ι → ℝ, IsLCPFeasible M q w → 0 ≤ w ⬝ᵥ (M *ᵥ w + q) :=
    fun w hw ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw.nonneg i) (hw.map_nonneg i)
  constructor
  · intro hz
    have hz_sol := mem_lcpSolSet.mp hz
    have hz_dot := (isLCPSolution_iff_dotProduct_eq_zero.mp hz_sol).2.2
    refine ⟨hz_sol.isLCPFeasible, fun w hw ↦ ?_⟩
    change z ⬝ᵥ (M *ᵥ z + q) ≤ w ⬝ᵥ (M *ᵥ w + q)
    rw [hz_dot]
    exact hgap_nn w hw
  · rintro ⟨hz_feas, hmin⟩
    have hle : z ⬝ᵥ (M *ᵥ z + q) ≤ zBar ⬝ᵥ (M *ᵥ zBar + q) := hmin hzBar_sol.isLCPFeasible
    rw [hzBar_dot] at hle
    exact mem_lcpSolSet_iff_dotProduct.mpr
      ⟨hz_feas.nonneg, hz_feas.map_nonneg, le_antisymm hle (hgap_nn z hz_feas)⟩

/-- **$n$-LP optimal-value characterization of $\mathcal{P}$ in `EReal`** (safe for unbounded
polyhedral solution rays without boundedness hypotheses): for any monotone matrix `M` and any
reference solution `zBar ∈ lcpSolSet M q`, coordinate `i` lies in `lcpMaximalSupport M q` if and
only if the `EReal` supremum of `z i` over `monotoneLCPPolyhedron M q zBar` is strictly positive. -/
theorem mem_lcpMaximalSupport_iff_pos_sSup_ereal {M : Matrix ι ι ℝ} (hM : IsMonotoneMatrix M)
    {q zBar : ι → ℝ} (hzBar : zBar ∈ lcpSolSet M q) {i : ι} :
    i ∈ lcpMaximalSupport M q ↔
      (0 : EReal) < sSup ((fun z : ι → ℝ ↦ (z i : EReal)) '' monotoneLCPPolyhedron M q zBar) := by
  rw [mem_lcpMaximalSupport_iff, lcpSolSet_eq_monotoneLCPPolyhedron hM hzBar, lt_sSup_iff]
  refine ⟨fun ⟨z, hz, hzi⟩ ↦ ⟨(z i : EReal), ⟨z, hz, rfl⟩, EReal.coe_pos.mpr hzi⟩, ?_⟩
  rintro ⟨_, ⟨z, hz, rfl⟩, hzi⟩
  exact ⟨z, hz, EReal.coe_pos.mp hzi⟩

/-- Symmetric positive semidefinite specialization of `mem_lcpMaximalSupport_iff_pos_sSup_ereal`. -/
theorem PosSemidef.mem_lcpMaximalSupport_iff_pos_sSup_ereal {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {q zBar : ι → ℝ} (hzBar : zBar ∈ lcpSolSet M q) {i : ι} :
    i ∈ lcpMaximalSupport M q ↔
      (0 : EReal) < sSup ((fun z : ι → ℝ ↦ (z i : EReal)) '' monotoneLCPPolyhedron M q zBar) :=
  Papers.arxiv_2208_13445.mem_lcpMaximalSupport_iff_pos_sSup_ereal hM.isMonotoneMatrix hzBar

/-- **Real `sSup` companion for bounded coordinate-maximization LPs**: when the coordinate image
`(fun z ↦ z i) '' monotoneLCPPolyhedron M q zBar` is bounded above, `i ∈ lcpMaximalSupport M q`
holds if and only if `0 < sSup ((fun z ↦ z i) '' monotoneLCPPolyhedron M q zBar)`. -/
theorem mem_lcpMaximalSupport_iff_pos_sSup_real {M : Matrix ι ι ℝ} (hM : IsMonotoneMatrix M)
    {q zBar : ι → ℝ} (hzBar : zBar ∈ lcpSolSet M q) {i : ι}
    (hbdd : BddAbove ((fun z : ι → ℝ ↦ z i) '' monotoneLCPPolyhedron M q zBar)) :
    i ∈ lcpMaximalSupport M q ↔
      0 < sSup ((fun z : ι → ℝ ↦ z i) '' monotoneLCPPolyhedron M q zBar) := by
  have hpoly_eq := lcpSolSet_eq_monotoneLCPPolyhedron hM hzBar
  have hzBar_mem : zBar ∈ monotoneLCPPolyhedron M q zBar := hpoly_eq ▸ hzBar
  rw [mem_lcpMaximalSupport_iff, hpoly_eq,
    lt_csSup_iff hbdd ⟨zBar i, zBar, hzBar_mem, rfl⟩]
  refine ⟨fun ⟨z, hz, hzi⟩ ↦ ⟨z i, ⟨z, hz, rfl⟩, hzi⟩, ?_⟩
  rintro ⟨_, ⟨z, hz, rfl⟩, hzi⟩
  exact ⟨z, hz, hzi⟩

/-- Symmetric positive semidefinite specialization of `mem_lcpMaximalSupport_iff_pos_sSup_real`. -/
theorem PosSemidef.mem_lcpMaximalSupport_iff_pos_sSup_real {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {q zBar : ι → ℝ} (hzBar : zBar ∈ lcpSolSet M q) {i : ι}
    (hbdd : BddAbove ((fun z : ι → ℝ ↦ z i) '' monotoneLCPPolyhedron M q zBar)) :
    i ∈ lcpMaximalSupport M q ↔
      0 < sSup ((fun z : ι → ℝ ↦ z i) '' monotoneLCPPolyhedron M q zBar) :=
  Papers.arxiv_2208_13445.mem_lcpMaximalSupport_iff_pos_sSup_real hM.isMonotoneMatrix hzBar hbdd

end PolyhedralQPAndSupportLP

/-! ### 5. Concrete `Fin 2` positive intended-domain witness -/

section PositiveWitness

/-- Concrete `Fin 2` positive intended-domain witness on the singular symmetric positive
semidefinite matrix $M = \begin{bmatrix} 1 & 0 \\ 0 & 0 \end{bmatrix}$ (`M.det = 0`,
`M.PosSemidef`) with $q = (-2, 1)^\top$, $T = \begin{bmatrix} 1 & 0 \\ 0 & 0 \end{bmatrix}$, and
box uncertainty $[-1, 1]^2$: $\mathcal{P} = \{0\}$ is nontrivial, `IsAARLCPPSDLPFeasible` holds
explicitly for $D = \begin{bmatrix} -1 & 0 \\ 0 & 0 \end{bmatrix}$, $r = (2, 0)^\top$, and explicit
nonnegative dual matrices $A, C \in \mathbb{R}^{4 \times 2}$, and `(D, r)` is an AAR-LCP solution.
-/
theorem witness_psdLP_and_maximalSupport_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 0]
    let q : Fin 2 → ℝ := ![-2, 1]
    let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 0]]
    let uLo : Fin 2 → ℝ := ![-1, -1]
    let uHi : Fin 2 → ℝ := ![1, 1]
    let Θ : Matrix (Fin 4) (Fin 2) ℝ := boxPolyhedralMatrix 2
    let ζ : Fin 4 → ℝ := boxPolyhedralRHS uLo uHi
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 0], ![0, 0]]
    let r : Fin 2 → ℝ := ![2, 0]
    let A : Matrix (Fin 4) (Fin 2) ℝ :=
      Matrix.of ![![(0 : ℝ), 0], ![0, 0], ![1, 0], ![0, 0]]
    let C : Matrix (Fin 4) (Fin 2) ℝ := 0
    ∃ hbnd : ∀ j : Fin 2, uLo j < 0 ∧ 0 < uHi j,
      M.PosSemidef ∧
      M.det = 0 ∧
      lcpMaximalSupport M q = {(0 : Fin 2)} ∧
      IsAARLCPPSDLPFeasible M q T Θ ζ (boxSpanBasis hbnd) 0 D r A C ∧
      IsAARLCPSolution M q T (boxUncertaintySet uLo uHi) D r := by
  intro M q T uLo uHi Θ ζ D r A C
  have hbnd : ∀ j : Fin 2, uLo j < 0 ∧ 0 < uHi j := fun j ↦ by
    fin_cases j <;> exact ⟨by norm_num [uLo], by norm_num [uHi]⟩
  have hpsd : M.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hdet : M.det = 0 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  have hr_sol : r ∈ lcpSolSet M q := by
    rw [mem_lcpSolSet, isLCPSolution_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [r],
      fun i ↦ by fin_cases i <;> norm_num [M, q, r, mulVec_diagonal],
      fun i ↦ by fin_cases i <;> norm_num [M, q, r, mulVec_diagonal]⟩
  have hP : lcpMaximalSupport M q = {(0 : Fin 2)} := by
    ext i
    rw [mem_lcpMaximalSupport_iff, Set.mem_singleton_iff]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, iff_true]
      exact ⟨r, hr_sol, by norm_num [r]⟩
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, iff_false]
      rintro ⟨z, hz_sol, hz1_pos⟩
      have hc1 := (isLCPSolution_iff.mp (mem_lcpSolSet.mp hz_sol)).2.2 1
      simp only [M, q, mulVec_diagonal, Pi.add_apply, cons_val_one, cons_val_fin_one] at hc1
      linarith
  have hsymm2 : (finSumFinEquiv.symm (2 : Fin 4) : Fin 2 ⊕ Fin 2) = Sum.inr 0 :=
    finSumFinEquiv_symm_apply_natAdd 0
  have hLP : IsAARLCPPSDLPFeasible M q T Θ ζ (boxSpanBasis hbnd) 0 D r A C := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [r],
      fun s i ↦ by fin_cases s <;> fin_cases i <;> norm_num [A],
      fun _ _ ↦ le_rfl,
      fun i hi ↦ ?_,
      fun i hi ↦ ?_,
      fun i ↦ by fin_cases i <;> norm_num [M, q, r, mulVec_diagonal],
      fun i hi j ↦ ?_,
      fun i ↦ ?_,
      fun i ↦ ?_,
      fun i ↦ by fin_cases i <;> norm_num [C, M, q, r, mulVec_diagonal],
      fun i ↦ ?_,
      hasFixedFirstRows_zero D⟩
    · rw [hP, Set.mem_singleton_iff] at hi
      fin_cases i
      · exact absurd rfl hi
      · rfl
    · rw [hP] at hi
      rw [Set.mem_singleton_iff.mp hi]
      norm_num [M, q, r, mulVec_diagonal]
    · rw [hP] at hi
      rw [Set.mem_singleton_iff.mp hi, coe_boxSpanBasis_apply]
      fin_cases j <;>
        norm_num [M, T, D, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Pi.single_apply]
    · fin_cases i <;>
        norm_num [ζ, A, r, uLo, uHi, boxPolyhedralRHS_apply, hsymm2, dotProduct, Fin.sum_univ_four]
    · ext j
      fin_cases i <;> fin_cases j <;>
        norm_num [Θ, A, D, boxPolyhedralMatrix_apply, hsymm2, mulVec, dotProduct, Fin.sum_univ_four]
    · ext j
      fin_cases i <;> fin_cases j <;>
        norm_num [Θ, C, M, D, T, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
          Fin.sum_univ_four]
  have h0_poly : (0 : Fin 2 → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ) := by
    rw [← boxUncertaintySet_eq_polyhedralUncertaintySet]
    exact zero_mem_intrinsicInterior_boxUncertaintySet hbnd
  have hAAR : IsAARLCPSolution M q T (boxUncertaintySet uLo uHi) D r := by
    rw [boxUncertaintySet_eq_polyhedralUncertaintySet]
    exact hLP.isAARLCPSolution h0_poly
  exact ⟨hbnd, hpsd, hdet, hP, hLP, hAAR⟩

end PositiveWitness

end Papers.arxiv_2208_13445
