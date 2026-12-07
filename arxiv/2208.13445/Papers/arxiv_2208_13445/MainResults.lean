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

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Papers.arxiv_2208_13445.Defs

import TauCeti.Analysis.Convex.Intrinsic

/-!
# Active-Support Characterization and MILP Equivalence for AAR-LCPs

This module formalizes Section 3 (*Main Results*) of Christian Biefel and Martin Schmidt,
*"On the Relation Between Affinely Adjustable Robust Linear Complementarity and Mixed-Integer
Linear Feasibility Problems"* (`arXiv:2208.13445v3`): the active-support and linear-hull basis
characterization of AAR-LCP solutions under $0 \in \mathrm{relint}(\mathcal{U})$, the big-$M$
mixed-integer linear feasibility equivalence over polyhedral uncertainty sets with explicit
threshold `Papers.arxiv_2208_13445.aarLCPBigM`, the implicit-equality kernel identification
$\mathrm{lin}(\mathcal{U}) = \ker \Phi$ and relative-interior characterization of $0$, the singular
active-matrix example (including nontrivial here-and-now constraints), and full-dimensional box
uncertainty sets.

## Main declarations

- **Active-support characterization**:
  `Papers.arxiv_2208_13445.IsAARLCPSolution.rowSubmatrix_nominal_eq_zero`,
  `Papers.arxiv_2208_13445.IsAARLCPSolution.rowSubmatrix_basis_eq_zero`,
  `Papers.arxiv_2208_13445.isAARLCPSolution_iff_coord_posSupport_and_basis`,
  `Papers.arxiv_2208_13445.isAARLCPSolution_iff_active_nominal_and_basis`.
- **MILP equivalence**:
  `Papers.arxiv_2208_13445.isBinaryVec_indicator`,
  `Papers.arxiv_2208_13445.isBinaryVec_iff_mem_intPoints` (stated on
  `Optimization.IsBinaryVec`),
  `Papers.arxiv_2208_13445.IsAARLCPMILPFeasible`,
  `Papers.arxiv_2208_13445.IsAARLCPMILPFeasible.mono_bigM`,
  `Papers.arxiv_2208_13445.aarLCPBigM`,
  `Papers.arxiv_2208_13445.IsAARLCPMILPFeasible.isAARLCPSolution`,
  `Papers.arxiv_2208_13445.exists_aarLCPMILPFeasible_of_le`,
  `Papers.arxiv_2208_13445.isAARLCPSolution_and_hasFixedFirstRows_iff_milp_of_le`,
  `Papers.arxiv_2208_13445.isAARLCPSolution_and_hasFixedFirstRows_iff_exists_bigM_milp`,
  `Papers.arxiv_2208_13445.isAARLCPSolution_and_hasFixedFirstRows_iff_eventually_milp`,
  `Papers.arxiv_2208_13445.exists_bigM_aarLCPMILPFeasible_iff`,
  `Papers.arxiv_2208_13445.exists_bigM_aarLCPMILPFeasible_zero_iff`.
- **Polyhedral linear hull & examples**:
  `Papers.arxiv_2208_13445.polyhedralImplicitEqSet`,
  `Papers.arxiv_2208_13445.mem_polyhedralImplicitEqSet_iff_sSup_eq`,
  `Papers.arxiv_2208_13445.polyhedralUncertaintySet_eq_setOf_implicitEq_and_compl`,
  `Papers.arxiv_2208_13445.span_polyhedralUncertaintySet_eq_ker`,
  `Papers.arxiv_2208_13445.basisSpanPolyhedralOfKerBasis`,
  `Papers.arxiv_2208_13445.zero_mem_intrinsicInterior_polyhedralUncertaintySet_iff`,
  `Papers.arxiv_2208_13445.example1M`, `Papers.arxiv_2208_13445.example1Θ_def`,
  `Papers.arxiv_2208_13445.example1ζ_def`, `Papers.arxiv_2208_13445.example1U`,
  `Papers.arxiv_2208_13445.example1Basis`,
  `Papers.arxiv_2208_13445.interior_example1U_eq_empty`,
  `Papers.arxiv_2208_13445.polyhedralImplicitEqSet_example1`,
  `Papers.arxiv_2208_13445.zero_mem_intrinsicInterior_example1U`,
  `Papers.arxiv_2208_13445.det_principalSubmatrix_example1M_eq_zero`,
  `Papers.arxiv_2208_13445.not_isUnit_det_principalSubmatrix_example1M`,
  `Papers.arxiv_2208_13445.isAARLCPMILPFeasible_example1`,
  `Papers.arxiv_2208_13445.isAARLCPSolution_example1`,
  `Papers.arxiv_2208_13445.isAARLCPMILPFeasible_example1_fixedFirstRow`,
  `Papers.arxiv_2208_13445.boxUncertaintySet`,
  `Papers.arxiv_2208_13445.boxUncertaintySet_eq_polyhedralUncertaintySet`,
  `Papers.arxiv_2208_13445.zero_mem_intrinsicInterior_boxUncertaintySet`,
  `Papers.arxiv_2208_13445.span_boxUncertaintySet_eq_top`,
  `Papers.arxiv_2208_13445.boxSpanBasis`,
  `Papers.arxiv_2208_13445.exists_bigM_aarLCPMILPFeasible_box_iff`.

## Source correspondence

- `arXiv:2208.13445v3`, Section 3 (`\label{sec:main-results}`, `main-results.tex`):
  `\label{thm:complementarity}`, `\label{eq:compl-linhull}` (lines 7–70);
  `\label{thm:main}`, `\label{eq:MIP-d1}`–`\label{eq:MIP-nonadj}` (lines 82–164);
  Remark 1 (lines 166–180); Example 1 (lines 189–222); box specialization (lines 224–226).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_13445

open Complementarity Filter Matrix Optimization
open scoped Topology

/-! ### 1. Active-support and linear-hull basis characterization of AAR-LCP solutions -/

section ComplementarityCharacterization
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {M : Matrix ι ι ℝ} {q : ι → ℝ}
  {T : Matrix ι κ ℝ} {U : Set (κ → ℝ)} {D : Matrix ι κ ℝ} {r : ι → ℝ}

/-- If `(0 : κ → ℝ) ∈ intrinsicInterior ℝ U`, any AAR-LCP solution `(D, r)` satisfies the nominal
active-support equation `rowSubmatrix M (posSupport r) *ᵥ r + subvec q (posSupport r) = 0`. -/
theorem IsAARLCPSolution.rowSubmatrix_nominal_eq_zero (hsol : IsAARLCPSolution M q T U D r)
    (h0 : (0 : κ → ℝ) ∈ intrinsicInterior ℝ U) :
    rowSubmatrix M (posSupport r) *ᵥ r + subvec q (posSupport r) = 0 := by
  have hnom := hsol.nominal_isLCPSolution (zero_mem_of_zero_mem_intrinsicInterior h0)
  rw [rowSubmatrix_mulVec_add_subvec_eq_zero_iff]
  exact fun i hi ↦ (_root_.mul_eq_zero.mp ((isLCPSolution_iff.mp hnom).2.2 i)).resolve_left
    (mem_posSupport.mp hi).ne'

/-- If `(0 : κ → ℝ) ∈ intrinsicInterior ℝ U`, any AAR-LCP solution `(D, r)` annihilates every basis
vector `v j` of `Submodule.span ℝ U` along the active rows `posSupport r`. -/
theorem IsAARLCPSolution.rowSubmatrix_basis_eq_zero {ν : Type*}
    (hsol : IsAARLCPSolution M q T U D r) (h0 : (0 : κ → ℝ) ∈ intrinsicInterior ℝ U)
    (v : Module.Basis ν ℝ (Submodule.span ℝ U)) (j : ν) :
    (rowSubmatrix M (posSupport r) * D + rowSubmatrix T (posSupport r)) *ᵥ (v j : κ → ℝ) = 0 := by
  have hnom := rowSubmatrix_mulVec_add_subvec_eq_zero_iff.mp (hsol.rowSubmatrix_nominal_eq_zero h0)
  obtain ⟨δ, hδ_pos, hδU, hδ_coord⟩ :=
    exists_pos_smul_mem_and_forall_pos_of_zero_mem_intrinsicInterior h0 (v j).2 D r
  rw [rowSubmatrix_mul_add_mulVec_eq_zero_iff]
  intro i hi
  have hslack_zero :
      ((M * D) *ᵥ (δ • (v j : κ → ℝ)) + M *ᵥ r + q + T *ᵥ (δ • (v j : κ → ℝ))) i = 0 :=
    (_root_.mul_eq_zero.mp (hsol.mul_eq_zero hδU i)).resolve_left (hδ_coord i hi).ne'
  rw [affine_slack_eq_add_mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    hnom i hi, add_zero] at hslack_zero
  exact (_root_.mul_eq_zero.mp hslack_zero).resolve_left hδ_pos.ne'

/-- Coordinatewise active-support and basis characterization of AAR-LCP solutions under
`(0 : κ → ℝ) ∈ intrinsicInterior ℝ U` and robust decision/slack nonnegativity (requiring neither
convexity nor compactness of `U`). -/
theorem isAARLCPSolution_iff_coord_posSupport_and_basis {ν : Type*}
    (h0 : (0 : κ → ℝ) ∈ intrinsicInterior ℝ U) (v : Module.Basis ν ℝ (Submodule.span ℝ U))
    (hz : ∀ u ∈ U, 0 ≤ D *ᵥ u + r) (hslack : ∀ u ∈ U, 0 ≤ M *ᵥ (D *ᵥ u + r) + (q + T *ᵥ u)) :
    IsAARLCPSolution M q T U D r ↔
      (∀ i ∈ posSupport r, (M *ᵥ r + q) i = 0) ∧
        ∀ j : ν, ∀ i ∈ posSupport r, ((M * D + T) *ᵥ (v j : κ → ℝ)) i = 0 := by
  refine ⟨fun hsol ↦ ⟨rowSubmatrix_mulVec_add_subvec_eq_zero_iff.mp
      (hsol.rowSubmatrix_nominal_eq_zero h0),
    fun j ↦ rowSubmatrix_mul_add_mulVec_eq_zero_iff.mp
      (hsol.rowSubmatrix_basis_eq_zero h0 v j)⟩,
    fun ⟨hnom, hbas⟩ ↦ isAARLCPSolution_iff.mpr fun u hu ↦ ?_⟩
  have hspan := (span_basis_vanish_on_iff v (M * D + T) (posSupport r)).mp hbas
  refine isLCPSolution_iff.mpr ⟨fun i ↦ hz u hu i, fun i ↦ hslack u hu i, fun i ↦ ?_⟩
  by_cases hi : i ∈ posSupport r
  · have hslack_i : (M *ᵥ (D *ᵥ u + r) + (q + T *ᵥ u)) i = 0 := by
      rw [mulVec_affine_slack_eq, affine_slack_eq_add_mulVec_add, Pi.add_apply,
        hspan u (Submodule.subset_span hu) i hi, hnom i hi, add_zero]
    rw [hslack_i, mul_zero]
  · rw [affine_coord_eq_zero_of_nonneg_of_not_mem_posSupport h0 hz hi hu, zero_mul]

/-- **Active-support and linear-hull basis characterization of AAR-LCP solutions**: assuming
`(0 : κ → ℝ) ∈ intrinsicInterior ℝ U`, a basis `v` of `Submodule.span ℝ U`,
`∀ u ∈ U, 0 ≤ D *ᵥ u + r`, and `∀ u ∈ U, 0 ≤ M *ᵥ (D *ᵥ u + r) + (q + T *ᵥ u)`, `(D, r)` solves the
AAR-LCP iff $M_{I, \cdot} r + q_I = 0$ and $(M_{I, \cdot} D + T_{I, \cdot}) v^j = 0$ for all
`j : ν`, where $I = \mathrm{posSupport}(r)$ (without requiring convexity or compactness of `U`). -/
theorem isAARLCPSolution_iff_active_nominal_and_basis {ν : Type*}
    (h0 : (0 : κ → ℝ) ∈ intrinsicInterior ℝ U) (v : Module.Basis ν ℝ (Submodule.span ℝ U))
    (hz : ∀ u ∈ U, 0 ≤ D *ᵥ u + r) (hslack : ∀ u ∈ U, 0 ≤ M *ᵥ (D *ᵥ u + r) + (q + T *ᵥ u)) :
    IsAARLCPSolution M q T U D r ↔
      rowSubmatrix M (posSupport r) *ᵥ r + subvec q (posSupport r) = 0 ∧
        ∀ j : ν, (rowSubmatrix M (posSupport r) * D + rowSubmatrix T (posSupport r)) *ᵥ
          (v j : κ → ℝ) = 0 := by
  simp only [rowSubmatrix_mulVec_add_subvec_eq_zero_iff, rowSubmatrix_mul_add_mulVec_eq_zero_iff]
  exact isAARLCPSolution_iff_coord_posSupport_and_basis h0 v hz hslack
end ComplementarityCharacterization

/-! ### 2. Mixed-integer linear feasibility formulation and equivalence -/

section BinaryVectors
variable {ι : Type*}

/-- The indicator vector `fun i ↦ if i ∈ S then (1 : ℝ) else 0` of `S : Set ι` is binary. -/
theorem isBinaryVec_indicator (S : Set ι) [DecidablePred (· ∈ S)] :
    IsBinaryVec (fun i ↦ if i ∈ S then (1 : ℝ) else 0) :=
  isBinaryVec_iff.mpr fun i ↦ isBinary_ite (i ∈ S)

/-- Equivalence between `Optimization.IsBinaryVec x` and membership in `intPoints ι` inside
`[0, 1]^ι`. -/
theorem isBinaryVec_iff_mem_intPoints {x : ι → ℝ} :
    IsBinaryVec x ↔ x ∈ intPoints ι ∧ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
  rw [isBinaryVec_iff]
  refine ⟨fun hx ↦ ⟨mem_intPoints_iff.mpr fun i ↦ ?_, fun i ↦ ⟨(hx i).nonneg, (hx i).le_one⟩⟩, ?_⟩
  · rcases (isBinary_iff (x i)).mp (hx i) with h0 | h1 <;>
      [exact ⟨0, by simp [h0]⟩; exact ⟨1, by simp [h1]⟩]
  · rintro ⟨hint, hbnd⟩ i
    obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hint i
    obtain ⟨h0, h1⟩ := hbnd i
    rw [← hz] at h0 h1 ⊢
    have hz0 : 0 ≤ z := by exact_mod_cast h0
    have hz1 : z ≤ 1 := by exact_mod_cast h1
    rw [isBinary_iff]
    rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> simp
end BinaryVectors

section MILPPredicate
variable {n k g : ℕ} {ν : Type*} (M : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
  (T : Matrix (Fin n) (Fin k) ℝ) (Θ : Matrix (Fin g) (Fin k) ℝ) (ζ : Fin g → ℝ)
  (v : Module.Basis ν ℝ (Submodule.span ℝ (polyhedralUncertaintySet Θ ζ))) (h : ℕ)

/-- Mixed-integer linear feasibility predicate for AAR-LCPs over
$\mathcal{U} = \{u \in \mathbb{R}^k \mid \Theta u \ge \zeta\}$ with linear-hull basis `v`,
here-and-now prefix length `h`, and big-$M$ constant `b : ℝ`. -/
def IsAARLCPMILPFeasible (b : ℝ) (x : Fin n → ℝ) (D : Matrix (Fin n) (Fin k) ℝ) (r : Fin n → ℝ)
    (A C : Matrix (Fin g) (Fin n) ℝ) : Prop :=
  IsBinaryVec x ∧ (∀ i, 0 ≤ r i) ∧ (∀ s i, 0 ≤ A s i) ∧ (∀ s i, 0 ≤ C s i) ∧
    (∀ i, r i ≤ b * x i) ∧ (∀ i, 0 ≤ (M *ᵥ r + q) i ∧ (M *ᵥ r + q) i ≤ b * (1 - x i)) ∧
    (∀ i j, -b * (1 - x i) ≤ ((M * D + T) *ᵥ (v j : Fin k → ℝ)) i ∧
      ((M * D + T) *ᵥ (v j : Fin k → ℝ)) i ≤ b * (1 - x i)) ∧
    (∀ i, 0 ≤ ζ ⬝ᵥ (fun s ↦ A s i) + r i) ∧ (∀ i, Θᵀ *ᵥ (fun s ↦ A s i) = D i) ∧
    (∀ i, 0 ≤ ζ ⬝ᵥ (fun s ↦ C s i) + (M *ᵥ r + q) i) ∧
    (∀ i, Θᵀ *ᵥ (fun s ↦ C s i) = (M * D + T) i) ∧ HasFixedFirstRows h D

/-- Definitional expansion of `Papers.arxiv_2208_13445.IsAARLCPMILPFeasible`. -/
theorem isAARLCPMILPFeasible_def (b : ℝ) (x : Fin n → ℝ) (D : Matrix (Fin n) (Fin k) ℝ)
    (r : Fin n → ℝ) (A C : Matrix (Fin g) (Fin n) ℝ) :
    IsAARLCPMILPFeasible M q T Θ ζ v h b x D r A C ↔
      IsBinaryVec x ∧ (∀ i, 0 ≤ r i) ∧ (∀ s i, 0 ≤ A s i) ∧ (∀ s i, 0 ≤ C s i) ∧
        (∀ i, r i ≤ b * x i) ∧ (∀ i, 0 ≤ (M *ᵥ r + q) i ∧ (M *ᵥ r + q) i ≤ b * (1 - x i)) ∧
        (∀ i j, -b * (1 - x i) ≤ ((M * D + T) *ᵥ (v j : Fin k → ℝ)) i ∧
          ((M * D + T) *ᵥ (v j : Fin k → ℝ)) i ≤ b * (1 - x i)) ∧
        (∀ i, 0 ≤ ζ ⬝ᵥ (fun s ↦ A s i) + r i) ∧ (∀ i, Θᵀ *ᵥ (fun s ↦ A s i) = D i) ∧
        (∀ i, 0 ≤ ζ ⬝ᵥ (fun s ↦ C s i) + (M *ᵥ r + q) i) ∧
        (∀ i, Θᵀ *ᵥ (fun s ↦ C s i) = (M * D + T) i) ∧ HasFixedFirstRows h D := Iff.rfl
end MILPPredicate

section MILPPredicateAPI
variable {n k g : ℕ} {ν : Type*} {M : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
  {T : Matrix (Fin n) (Fin k) ℝ} {Θ : Matrix (Fin g) (Fin k) ℝ} {ζ : Fin g → ℝ}
  {v : Module.Basis ν ℝ (Submodule.span ℝ (polyhedralUncertaintySet Θ ζ))} {h : ℕ}

/-- Logical equivalence unfolding `Papers.arxiv_2208_13445.IsAARLCPMILPFeasible`. -/
@[simp, grind =] theorem isAARLCPMILPFeasible_iff {b : ℝ} {x : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin k) ℝ} {r : Fin n → ℝ} {A C : Matrix (Fin g) (Fin n) ℝ} :
    IsAARLCPMILPFeasible M q T Θ ζ v h b x D r A C ↔
      IsBinaryVec x ∧ (∀ i, 0 ≤ r i) ∧ (∀ s i, 0 ≤ A s i) ∧ (∀ s i, 0 ≤ C s i) ∧
        (∀ i, r i ≤ b * x i) ∧ (∀ i, 0 ≤ (M *ᵥ r + q) i ∧ (M *ᵥ r + q) i ≤ b * (1 - x i)) ∧
        (∀ i j, -b * (1 - x i) ≤ ((M * D + T) *ᵥ (v j : Fin k → ℝ)) i ∧
          ((M * D + T) *ᵥ (v j : Fin k → ℝ)) i ≤ b * (1 - x i)) ∧
        (∀ i, 0 ≤ ζ ⬝ᵥ (fun s ↦ A s i) + r i) ∧ (∀ i, Θᵀ *ᵥ (fun s ↦ A s i) = D i) ∧
        (∀ i, 0 ≤ ζ ⬝ᵥ (fun s ↦ C s i) + (M *ᵥ r + q) i) ∧
        (∀ i, Θᵀ *ᵥ (fun s ↦ C s i) = (M * D + T) i) ∧ HasFixedFirstRows h D := Iff.rfl

/-- Increasing `b₁ ≤ b₂` preserves `IsAARLCPMILPFeasible` for the same `(x, D, r, A, C)`. -/
theorem IsAARLCPMILPFeasible.mono_bigM {b₁ b₂ : ℝ} {x : Fin n → ℝ} {D : Matrix (Fin n) (Fin k) ℝ}
    {r : Fin n → ℝ} {A C : Matrix (Fin g) (Fin n) ℝ}
    (hfeas : IsAARLCPMILPFeasible M q T Θ ζ v h b₁ x D r A C) (hb : b₁ ≤ b₂) :
    IsAARLCPMILPFeasible M q T Θ ζ v h b₂ x D r A C := by
  rcases hfeas with ⟨hx, hr_nn, hA_nn, hC_nn, hr_ub, hnom, hbas, hA_obj, hA_eq, hC_obj, hC_eq,
    hfix⟩
  have hxb := isBinaryVec_iff.mp hx
  refine ⟨hx, hr_nn, hA_nn, hC_nn,
    fun i ↦ (hr_ub i).trans (mul_le_mul_of_nonneg_right hb (hxb i).nonneg),
    fun i ↦ ⟨(hnom i).1, (hnom i).2.trans (mul_le_mul_of_nonneg_right hb (hxb i).one_sub.nonneg)⟩,
    fun i j ↦ ⟨?_, (hbas i j).2.trans (mul_le_mul_of_nonneg_right hb (hxb i).one_sub.nonneg)⟩,
    hA_obj, hA_eq, hC_obj, hC_eq, hfix⟩
  linarith [(hbas i j).1, mul_le_mul_of_nonneg_right hb (hxb i).one_sub.nonneg]

/-- Extraction of `HasFixedFirstRows h D` from `IsAARLCPMILPFeasible`. -/
theorem IsAARLCPMILPFeasible.hasFixedFirstRows {b : ℝ} {x : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin k) ℝ} {r : Fin n → ℝ} {A C : Matrix (Fin g) (Fin n) ℝ}
    (hfeas : IsAARLCPMILPFeasible M q T Θ ζ v h b x D r A C) : HasFixedFirstRows h D :=
  hfeas.2.2.2.2.2.2.2.2.2.2.2

/-- **MILP soundness (for arbitrary `b : ℝ`)**: assuming
`(0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ)`, any tuple `(x, D, r, A, C)`
satisfying `IsAARLCPMILPFeasible M q T Θ ζ v h b x D r A C` yields an AAR-LCP solution `(D, r)`. -/
theorem IsAARLCPMILPFeasible.isAARLCPSolution {b : ℝ} {x : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin k) ℝ} {r : Fin n → ℝ} {A C : Matrix (Fin g) (Fin n) ℝ}
    (hfeas : IsAARLCPMILPFeasible M q T Θ ζ v h b x D r A C)
    (h0 : (0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ)) :
    IsAARLCPSolution M q T (polyhedralUncertaintySet Θ ζ) D r := by
  rcases hfeas with ⟨hx, -, hA_nn, hC_nn, hr_ub, hnom, hbas, hA_obj, hA_eq, hC_obj, hC_eq, -⟩
  have hz :=
    forall_mem_polyhedralUncertaintySet_mulVec_add_nonneg_of_exists ⟨A, hA_nn, hA_obj, hA_eq⟩
  have hslack' :=
    forall_mem_polyhedralUncertaintySet_mulVec_add_nonneg_of_exists ⟨C, hC_nn, hC_obj, hC_eq⟩
  have hslack : ∀ u ∈ polyhedralUncertaintySet Θ ζ, 0 ≤ M *ᵥ (D *ᵥ u + r) + (q + T *ᵥ u) := by
    intro u hu; rw [mulVec_affine_slack_eq, affine_slack_eq_add_mulVec_add]; exact hslack' u hu
  have hx_one : ∀ i ∈ posSupport r, x i = 1 := fun i hi ↦
    ((isBinary_iff (x i)).mp (isBinaryVec_iff.mp hx i)).resolve_left fun hx0 ↦ by
      have hub := hr_ub i; rw [hx0, mul_zero] at hub; linarith [mem_posSupport.mp hi]
  rw [isAARLCPSolution_iff_coord_posSupport_and_basis h0 v hz hslack]
  refine ⟨fun i hi ↦ ?_, fun j i hi ↦ ?_⟩
  · obtain ⟨hlo, hhi⟩ := hnom i; rw [hx_one i hi, sub_self, mul_zero] at hhi
    exact le_antisymm hhi hlo
  · obtain ⟨hlo, hhi⟩ := hbas i j; rw [hx_one i hi, sub_self, mul_zero] at hlo hhi
    exact le_antisymm hhi hlo
end MILPPredicateAPI

section BigMThreshold
variable {n k : ℕ} {ν : Type*} [Fintype ν] {U : Set (Fin k → ℝ)}
  (M : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) (T : Matrix (Fin n) (Fin k) ℝ)
  (v : Module.Basis ν ℝ (Submodule.span ℝ U)) (D : Matrix (Fin n) (Fin k) ℝ) (r : Fin n → ℝ)

/-- Explicit $\ell_1$ big-$M$ threshold associated with `(D, r)` and basis `v`, safe for `n = 0` and
empty `ν`. -/
noncomputable def aarLCPBigM : ℝ :=
  (∑ i : Fin n, (|r i| + |(M *ᵥ r + q) i|)) +
    ∑ i : Fin n, ∑ j : ν, |((M * D + T) *ᵥ (v j : Fin k → ℝ)) i|

/-- Definitional equality for `Papers.arxiv_2208_13445.aarLCPBigM`. -/
theorem aarLCPBigM_def : aarLCPBigM M q T v D r =
    (∑ i : Fin n, (|r i| + |(M *ᵥ r + q) i|)) +
      ∑ i : Fin n, ∑ j : ν, |((M * D + T) *ᵥ (v j : Fin k → ℝ)) i| := by
  rfl

/-- `Papers.arxiv_2208_13445.aarLCPBigM` is always nonnegative. -/
theorem aarLCPBigM_nonneg : 0 ≤ aarLCPBigM M q T v D r :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

private lemma nom_term_le_aarLCPBigM (i : Fin n) :
    |r i| + |(M *ᵥ r + q) i| ≤ aarLCPBigM M q T v D r := by
  have h1 := Finset.single_le_sum (f := fun i' : Fin n ↦ |r i'| + |(M *ᵥ r + q) i'|)
    (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
  have h2 : 0 ≤ ∑ i' : Fin n, ∑ j : ν, |((M * D + T) *ᵥ (v j : Fin k → ℝ)) i'| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [aarLCPBigM_def]; linarith

private lemma abs_basisSlack_le_aarLCPBigM (i : Fin n) (j : ν) :
    |((M * D + T) *ᵥ (v j : Fin k → ℝ)) i| ≤ aarLCPBigM M q T v D r := by
  have h0 : 0 ≤ ∑ i' : Fin n, (|r i'| + |(M *ᵥ r + q) i'|) :=
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have h1 := Finset.single_le_sum (f := fun j' : ν ↦ |((M * D + T) *ᵥ (v j' : Fin k → ℝ)) i|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
  have h2 := Finset.single_le_sum
    (f := fun i' : Fin n ↦ ∑ j' : ν, |((M * D + T) *ᵥ (v j' : Fin k → ℝ)) i'|)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  rw [aarLCPBigM_def]; linarith
end BigMThreshold

section MILPEquivalenceFixedRule
variable {n k g : ℕ} {ν : Type*} [Fintype ν] {M : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
  {T : Matrix (Fin n) (Fin k) ℝ} {Θ : Matrix (Fin g) (Fin k) ℝ} {ζ : Fin g → ℝ}
  {v : Module.Basis ν ℝ (Submodule.span ℝ (polyhedralUncertaintySet Θ ζ))}
  {h : ℕ} {D : Matrix (Fin n) (Fin k) ℝ} {r : Fin n → ℝ}

/-- **MILP completeness for fixed `(D, r)`**: if `(0 : Fin k → ℝ)` lies in the relative interior of
`polyhedralUncertaintySet Θ ζ`, `(D, r)` is an AAR-LCP solution with `HasFixedFirstRows h D`, and
`aarLCPBigM M q T v D r ≤ b`, then there exist `x, A, C` satisfying
`IsAARLCPMILPFeasible M q T Θ ζ v h b x D r A C`. -/
theorem exists_aarLCPMILPFeasible_of_le {b : ℝ}
    (h0 : (0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ))
    (hsol : IsAARLCPSolution M q T (polyhedralUncertaintySet Θ ζ) D r)
    (hfix : HasFixedFirstRows h D) (hb : aarLCPBigM M q T v D r ≤ b) :
    ∃ (x : Fin n → ℝ) (A C : Matrix (Fin g) (Fin n) ℝ),
      IsAARLCPMILPFeasible M q T Θ ζ v h b x D r A C := by
  classical
  have h0U := zero_mem_of_zero_mem_intrinsicInterior h0
  obtain ⟨hr_nn, hslack_nn, -⟩ := isLCPSolution_iff.mp (hsol.nominal_isLCPSolution h0U)
  have hnom_eq := rowSubmatrix_mulVec_add_subvec_eq_zero_iff.mp
    (hsol.rowSubmatrix_nominal_eq_zero h0)
  have hbas_eq : ∀ j : ν, ∀ i ∈ posSupport r, ((M * D + T) *ᵥ (v j : Fin k → ℝ)) i = 0 :=
    fun j ↦ rowSubmatrix_mul_add_mulVec_eq_zero_iff.mp (hsol.rowSubmatrix_basis_eq_zero h0 v j)
  have hz_rob : ∀ u ∈ polyhedralUncertaintySet Θ ζ, 0 ≤ D *ᵥ u + r :=
    fun u hu i ↦ hsol.decision_nonneg hu i
  have hslack_rob : ∀ u ∈ polyhedralUncertaintySet Θ ζ, 0 ≤ (M * D + T) *ᵥ u + (M *ᵥ r + q) := by
    intro u hu i; rw [← affine_slack_eq_add_mulVec_add]; exact hsol.slack_nonneg hu i
  obtain ⟨A, hA_nn, hA_obj, hA_eq⟩ :=
    (forall_mem_polyhedralUncertaintySet_mulVec_add_nonneg_iff ⟨0, h0U⟩ D r).mp hz_rob
  obtain ⟨C, hC_nn, hC_obj, hC_eq⟩ :=
    (forall_mem_polyhedralUncertaintySet_mulVec_add_nonneg_iff ⟨0, h0U⟩ (M * D + T)
      (M *ᵥ r + q)).mp hslack_rob
  let x : Fin n → ℝ := fun i ↦ if i ∈ posSupport r then 1 else 0
  have hx_pos : ∀ i ∈ posSupport r, x i = 1 := fun i hi ↦ by simp [x, mem_posSupport.mp hi]
  have hx_neg : ∀ i ∉ posSupport r, x i = 0 := fun i hi ↦ by simp [x, mt mem_posSupport.mpr hi]
  refine ⟨x, A, C, isBinaryVec_indicator (posSupport r), hr_nn, hA_nn, hC_nn,
    fun i ↦ ?_, fun i ↦ ⟨hslack_nn i, ?_⟩, fun i j ↦ ?_, hA_obj, hA_eq, hC_obj, hC_eq, hfix⟩
  · by_cases hi : i ∈ posSupport r
    · rw [hx_pos i hi, mul_one]
      linarith [le_abs_self (r i), abs_nonneg ((M *ᵥ r + q) i),
        nom_term_le_aarLCPBigM M q T v D r i, hb]
    · rw [hx_neg i hi, le_antisymm (le_of_not_gt (mt mem_posSupport.mpr hi)) (hr_nn i), mul_zero]
  · by_cases hi : i ∈ posSupport r
    · rw [hx_pos i hi, hnom_eq i hi, sub_self, mul_zero]
    · rw [hx_neg i hi, sub_zero, mul_one]
      linarith [le_abs_self ((M *ᵥ r + q) i), abs_nonneg (r i),
        nom_term_le_aarLCPBigM M q T v D r i, hb]
  · by_cases hi : i ∈ posSupport r
    · rw [hx_pos i hi, hbas_eq j i hi, sub_self, mul_zero, mul_zero]; exact ⟨le_rfl, le_rfl⟩
    · rw [hx_neg i hi, sub_zero, mul_one, mul_one]
      exact abs_le.mp ((abs_basisSlack_le_aarLCPBigM M q T v D r i j).trans hb)

/-- **Fixed-`(D, r)` MILP equivalence above `aarLCPBigM`**: for `b ≥ aarLCPBigM M q T v D r`,
`(D, r)` is an AAR-LCP solution fixing the first `h` rows iff there exist `x, A, C` solving
`IsAARLCPMILPFeasible M q T Θ ζ v h b x D r A C`. -/
theorem isAARLCPSolution_and_hasFixedFirstRows_iff_milp_of_le {b : ℝ}
    (h0 : (0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ))
    (hb : aarLCPBigM M q T v D r ≤ b) :
    (IsAARLCPSolution M q T (polyhedralUncertaintySet Θ ζ) D r ∧ HasFixedFirstRows h D) ↔
      ∃ (x : Fin n → ℝ) (A C : Matrix (Fin g) (Fin n) ℝ),
        IsAARLCPMILPFeasible M q T Θ ζ v h b x D r A C :=
  ⟨fun ⟨hsol, hfix⟩ ↦ exists_aarLCPMILPFeasible_of_le h0 hsol hfix hb,
    fun ⟨_, _, _, hfeas⟩ ↦ ⟨hfeas.isAARLCPSolution h0, hfeas.hasFixedFirstRows⟩⟩

end MILPEquivalenceFixedRule

section MILPEquivalenceNoFintype
variable {n k g : ℕ} {ν : Type*} {M : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
  {T : Matrix (Fin n) (Fin k) ℝ} {Θ : Matrix (Fin g) (Fin k) ℝ} {ζ : Fin g → ℝ}
  {v : Module.Basis ν ℝ (Submodule.span ℝ (polyhedralUncertaintySet Θ ζ))} {h : ℕ}
  {D : Matrix (Fin n) (Fin k) ℝ} {r : Fin n → ℝ}

/-- **Existential big-$M$ equivalence for fixed `(D, r)`**: `(D, r)` is an AAR-LCP solution fixing
the first `h` rows iff there exist `b, x, A, C` solving `IsAARLCPMILPFeasible`. -/
theorem isAARLCPSolution_and_hasFixedFirstRows_iff_exists_bigM_milp
    (h0 : (0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ)) :
    (IsAARLCPSolution M q T (polyhedralUncertaintySet Θ ζ) D r ∧ HasFixedFirstRows h D) ↔
      ∃ (b : ℝ) (x : Fin n → ℝ) (A C : Matrix (Fin g) (Fin n) ℝ),
        IsAARLCPMILPFeasible M q T Θ ζ v h b x D r A C := by
  have _ : Finite ν := Module.Finite.finite_basis v
  let _ : Fintype ν := Fintype.ofFinite ν
  exact ⟨fun ⟨hsol, hfix⟩ ↦
    ⟨aarLCPBigM M q T v D r, exists_aarLCPMILPFeasible_of_le h0 hsol hfix le_rfl⟩,
    fun ⟨_, _, _, _, hfeas⟩ ↦ ⟨hfeas.isAARLCPSolution h0, hfeas.hasFixedFirstRows⟩⟩

/-- **Asymptotic (`Filter.atTop`) big-$M$ equivalence for fixed `(D, r)`**. -/
theorem isAARLCPSolution_and_hasFixedFirstRows_iff_eventually_milp
    (h0 : (0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ)) :
    (IsAARLCPSolution M q T (polyhedralUncertaintySet Θ ζ) D r ∧ HasFixedFirstRows h D) ↔
      ∀ᶠ b in Filter.atTop, ∃ (x : Fin n → ℝ) (A C : Matrix (Fin g) (Fin n) ℝ),
        IsAARLCPMILPFeasible M q T Θ ζ v h b x D r A C := by
  have _ : Finite ν := Module.Finite.finite_basis v
  let _ : Fintype ν := Fintype.ofFinite ν
  refine ⟨fun ⟨hsol, hfix⟩ ↦ Filter.eventually_atTop.mpr
    ⟨aarLCPBigM M q T v D r, fun _ hb ↦ exists_aarLCPMILPFeasible_of_le h0 hsol hfix hb⟩,
    fun hev ↦ ?_⟩
  obtain ⟨_, _, _, _, hfeas⟩ := hev.exists
  exact ⟨hfeas.isAARLCPSolution h0, hfeas.hasFixedFirstRows⟩
end MILPEquivalenceNoFintype

section MILPProblemEquivalence
variable {n k g : ℕ} {ν : Type*} (M : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
  (T : Matrix (Fin n) (Fin k) ℝ) (Θ : Matrix (Fin g) (Fin k) ℝ) (ζ : Fin g → ℝ)
  (v : Module.Basis ν ℝ (Submodule.span ℝ (polyhedralUncertaintySet Θ ζ)))

/-- **Problem-level MILP feasibility equivalence for sufficiently large `b`**: assuming
`(0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ)`, there exists `b₀ ≥ 0` such
that for every `b ≥ b₀`, every MILP-feasible tuple yields an AAR-LCP solution `(D, r)` with
`HasFixedFirstRows h D`, and MILP feasibility holds iff such an AAR-LCP solution exists. -/
theorem exists_bigM_aarLCPMILPFeasible_iff (h : ℕ)
    (h0 : (0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ)) :
    ∃ b₀ : ℝ, 0 ≤ b₀ ∧ ∀ b ≥ b₀,
      (∀ x D r A C, IsAARLCPMILPFeasible M q T Θ ζ v h b x D r A C →
        IsAARLCPSolution M q T (polyhedralUncertaintySet Θ ζ) D r ∧ HasFixedFirstRows h D) ∧
      ((∃ x D r A C, IsAARLCPMILPFeasible M q T Θ ζ v h b x D r A C) ↔
        ∃ D r,
          IsAARLCPSolution M q T (polyhedralUncertaintySet Θ ζ) D r ∧ HasFixedFirstRows h D) := by
  classical
  have _ : Finite ν := Module.Finite.finite_basis v
  let _ : Fintype ν := Fintype.ofFinite ν
  by_cases hex :
      ∃ D r, IsAARLCPSolution M q T (polyhedralUncertaintySet Θ ζ) D r ∧ HasFixedFirstRows h D
  · obtain ⟨D₀, r₀, hsol₀, hfix₀⟩ := hex
    refine ⟨aarLCPBigM M q T v D₀ r₀, aarLCPBigM_nonneg M q T v D₀ r₀, fun b hb ↦
      ⟨fun _ _ _ _ _ hfeas ↦ ⟨hfeas.isAARLCPSolution h0, hfeas.hasFixedFirstRows⟩,
        ⟨fun ⟨_, D, r, _, _, hfeas⟩ ↦ ⟨D, r, hfeas.isAARLCPSolution h0, hfeas.hasFixedFirstRows⟩,
          fun _ ↦ ?_⟩⟩⟩
    obtain ⟨x, A, C, hfeas⟩ := exists_aarLCPMILPFeasible_of_le h0 hsol₀ hfix₀ hb
    exact ⟨x, D₀, r₀, A, C, hfeas⟩
  · exact ⟨0, le_rfl, fun _ _ ↦ ⟨fun _ _ _ _ _ hfeas ↦
      ⟨hfeas.isAARLCPSolution h0, hfeas.hasFixedFirstRows⟩,
      ⟨fun ⟨_, D, r, _, _, hfeas⟩ ↦
        absurd ⟨D, r, hfeas.isAARLCPSolution h0, hfeas.hasFixedFirstRows⟩ hex,
        fun h' ↦ absurd h' hex⟩⟩⟩

/-- Fully adjustable (`h = 0`) specialization of `exists_bigM_aarLCPMILPFeasible_iff`, where
`HasFixedFirstRows 0 D` holds automatically. -/
theorem exists_bigM_aarLCPMILPFeasible_zero_iff
    (h0 : (0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ)) :
    ∃ b₀ : ℝ, 0 ≤ b₀ ∧ ∀ b ≥ b₀,
      (∀ x D r A C, IsAARLCPMILPFeasible M q T Θ ζ v 0 b x D r A C →
        IsAARLCPSolution M q T (polyhedralUncertaintySet Θ ζ) D r) ∧
      ((∃ x D r A C, IsAARLCPMILPFeasible M q T Θ ζ v 0 b x D r A C) ↔
        ∃ D r, IsAARLCPSolution M q T (polyhedralUncertaintySet Θ ζ) D r) := by
  obtain ⟨b₀, hb₀, hall⟩ := exists_bigM_aarLCPMILPFeasible_iff M q T Θ ζ v 0 h0
  refine ⟨b₀, hb₀, fun b hb ↦ ?_⟩
  obtain ⟨hsound, hiff⟩ := hall b hb
  exact ⟨fun x D r A C hfeas ↦ (hsound x D r A C hfeas).1,
    hiff.trans ⟨fun ⟨D, r, hsol, _⟩ ↦ ⟨D, r, hsol⟩,
      fun ⟨D, r, hsol⟩ ↦ ⟨D, r, hsol, hasFixedFirstRows_zero D⟩⟩⟩
end MILPProblemEquivalence

/-! ### 3. Polyhedral implicit equalities and linear-hull computation -/

section PolyhedralImplicitEq
variable {γ κ : Type*} [Fintype κ]

/-- Implicit-equality row set $\{j \in \gamma \mid \forall u \in \mathcal{U},\, (\Theta u)_j =
\zeta_j\}$ of `polyhedralUncertaintySet Θ ζ`. -/
@[expose] def polyhedralImplicitEqSet (Θ : Matrix γ κ ℝ) (ζ : γ → ℝ) : Set γ :=
  {j : γ | ∀ u ∈ polyhedralUncertaintySet Θ ζ, (Θ *ᵥ u) j = ζ j}
theorem polyhedralImplicitEqSet_def (Θ : Matrix γ κ ℝ) (ζ : γ → ℝ) :
    polyhedralImplicitEqSet Θ ζ =
      {j : γ | ∀ u ∈ polyhedralUncertaintySet Θ ζ, (Θ *ᵥ u) j = ζ j} := rfl

variable {Θ : Matrix γ κ ℝ} {ζ : γ → ℝ}

@[simp, grind =] theorem mem_polyhedralImplicitEqSet_iff {j : γ} :
    j ∈ polyhedralImplicitEqSet Θ ζ ↔
      ∀ u ∈ polyhedralUncertaintySet Θ ζ, (Θ *ᵥ u) j = ζ j := Iff.rfl

/-- Row `j` is an implicit equality iff `(Θ *ᵥ u) j ≤ ζ j` on `polyhedralUncertaintySet Θ ζ`. -/
theorem mem_polyhedralImplicitEqSet_iff_forall_le {j : γ} :
    j ∈ polyhedralImplicitEqSet Θ ζ ↔ ∀ u ∈ polyhedralUncertaintySet Θ ζ, (Θ *ᵥ u) j ≤ ζ j :=
  ⟨fun hj u hu ↦ (hj u hu).le, fun hle u hu ↦ le_antisymm (hle u hu) (hu j)⟩
/-- If `(0 : κ → ℝ) ∈ polyhedralUncertaintySet Θ ζ`, every implicit equality `j` has `ζ j = 0`. -/
theorem zeta_eq_zero_of_mem_polyhedralImplicitEqSet
    (h0 : (0 : κ → ℝ) ∈ polyhedralUncertaintySet Θ ζ)
    {j : γ} (hj : j ∈ polyhedralImplicitEqSet Θ ζ) : ζ j = 0 := by simpa using (hj 0 h0).symm
/-- On a compact polyhedral uncertainty set, the image of `u ↦ (Θ *ᵥ u) j` is bounded above. -/
theorem bddAbove_image_mulVec_polyhedralUncertaintySet
    (hcomp : IsCompact (polyhedralUncertaintySet Θ ζ)) (j : γ) :
    BddAbove ((fun u ↦ (Θ *ᵥ u) j) '' polyhedralUncertaintySet Θ ζ) := by
  have hcont : Continuous (fun u : κ → ℝ ↦ (Θ *ᵥ u) j) := by
    change Continuous fun u : κ → ℝ ↦ ∑ l : κ, Θ j l * u l; fun_prop
  exact (hcomp.image hcont).bddAbove
/-- When `polyhedralUncertaintySet Θ ζ` is compact and contains `0`, the supremum of `(Θ *ᵥ u) j`
over `u ∈ polyhedralUncertaintySet Θ ζ` is at least `ζ j`. -/
theorem zeta_le_sSup_image_mulVec_polyhedralUncertaintySet
    (hcomp : IsCompact (polyhedralUncertaintySet Θ ζ))
    (h0 : (0 : κ → ℝ) ∈ polyhedralUncertaintySet Θ ζ) (j : γ) :
    ζ j ≤ sSup ((fun u ↦ (Θ *ᵥ u) j) '' polyhedralUncertaintySet Θ ζ) :=
  (h0 j).trans (le_csSup (bddAbove_image_mulVec_polyhedralUncertaintySet hcomp j) ⟨0, h0, rfl⟩)
/-- Directional LP-maximization characterization: for compact `polyhedralUncertaintySet Θ ζ`
containing `0`, `j ∈ polyhedralImplicitEqSet Θ ζ ↔ sSup ((fun u ↦ (Θ *ᵥ u) j) '' U) = ζ j`. -/
theorem mem_polyhedralImplicitEqSet_iff_sSup_eq (hcomp : IsCompact (polyhedralUncertaintySet Θ ζ))
    (h0 : (0 : κ → ℝ) ∈ polyhedralUncertaintySet Θ ζ) {j : γ} :
    j ∈ polyhedralImplicitEqSet Θ ζ ↔
      sSup ((fun u ↦ (Θ *ᵥ u) j) '' polyhedralUncertaintySet Θ ζ) = ζ j := by
  have hbdd := bddAbove_image_mulVec_polyhedralUncertaintySet hcomp j
  have hge := zeta_le_sSup_image_mulVec_polyhedralUncertaintySet hcomp h0 j
  rw [mem_polyhedralImplicitEqSet_iff_forall_le]
  refine ⟨fun hle ↦ le_antisymm ?_ hge, fun heq u hu ↦ heq ▸ le_csSup hbdd ⟨u, hu, rfl⟩⟩
  refine csSup_le ⟨_, ⟨0, h0, rfl⟩⟩ ?_; rintro _ ⟨u, hu, rfl⟩; exact hle u hu
/-- Strict-slackness negation of `mem_polyhedralImplicitEqSet_iff_sSup_eq`. -/
theorem not_mem_polyhedralImplicitEqSet_iff_zeta_lt_sSup
    (hcomp : IsCompact (polyhedralUncertaintySet Θ ζ))
    (h0 : (0 : κ → ℝ) ∈ polyhedralUncertaintySet Θ ζ) {j : γ} :
    j ∉ polyhedralImplicitEqSet Θ ζ ↔
      ζ j < sSup ((fun u ↦ (Θ *ᵥ u) j) '' polyhedralUncertaintySet Θ ζ) := by
  rw [mem_polyhedralImplicitEqSet_iff_sSup_eq hcomp h0]
  have hge := zeta_le_sSup_image_mulVec_polyhedralUncertaintySet hcomp h0 j
  exact ⟨fun hne ↦ lt_of_le_of_ne hge (Ne.symm hne), fun hlt heq ↦ hlt.ne' heq⟩
/-- Decomposition of a polyhedral uncertainty set containing `0` into homogeneous implicit
equalities $\Phi u = 0$ and remaining inequalities $\Theta' u \ge \zeta'$. -/
theorem polyhedralUncertaintySet_eq_setOf_implicitEq_and_compl
    (h0 : (0 : κ → ℝ) ∈ polyhedralUncertaintySet Θ ζ) :
    polyhedralUncertaintySet Θ ζ =
      {u | rowSubmatrix Θ (polyhedralImplicitEqSet Θ ζ) *ᵥ u = 0 ∧
        subvec ζ (polyhedralImplicitEqSet Θ ζ)ᶜ ≤
          rowSubmatrix Θ (polyhedralImplicitEqSet Θ ζ)ᶜ *ᵥ u} := by
  ext u
  rw [mem_polyhedralUncertaintySet_iff, Set.mem_ofPred_eq, rowSubmatrix_mulVec,
    subvec_eq_zero_iff, rowSubmatrix_mulVec]
  refine ⟨fun hu ↦ ⟨fun j hj ↦ ?_, fun j ↦ hu j.1⟩, fun ⟨heq, hineq⟩ j ↦ ?_⟩
  · rw [mem_polyhedralImplicitEqSet_iff.mp hj u hu,
      zeta_eq_zero_of_mem_polyhedralImplicitEqSet h0 hj]
  · by_cases hj : j ∈ polyhedralImplicitEqSet Θ ζ
    · rw [zeta_eq_zero_of_mem_polyhedralImplicitEqSet h0 hj, heq j hj]
    · exact hineq ⟨j, hj⟩
end PolyhedralImplicitEq

section PolyhedralSpanAndRelint
variable {γ κ : Type*} [Finite γ] [Fintype κ] {Θ : Matrix γ κ ℝ} {ζ : γ → ℝ}

/-- **Linear hull equals the implicit-equality kernel**: over finite row and column index types,
if `(0 : κ → ℝ) ∈ polyhedralUncertaintySet Θ ζ`, `Submodule.span ℝ (polyhedralUncertaintySet Θ ζ)`
coincides with `LinearMap.ker (rowSubmatrix Θ (polyhedralImplicitEqSet Θ ζ)).mulVecLin`. -/
theorem span_polyhedralUncertaintySet_eq_ker (h0 : (0 : κ → ℝ) ∈ polyhedralUncertaintySet Θ ζ) :
    Submodule.span ℝ (polyhedralUncertaintySet Θ ζ) =
      LinearMap.ker (rowSubmatrix Θ (polyhedralImplicitEqSet Θ ζ)).mulVecLin := by
  classical
  let _ : Fintype γ := Fintype.ofFinite γ
  let E : Set γ := polyhedralImplicitEqSet Θ ζ
  refine le_antisymm (Submodule.span_le.mpr fun u hu ↦ ?_) fun w hw ↦ ?_
  · rw [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply, rowSubmatrix_mulVec,
      subvec_eq_zero_iff]
    exact fun j hj ↦ by rw [mem_polyhedralImplicitEqSet_iff.mp hj u hu,
      zeta_eq_zero_of_mem_polyhedralImplicitEqSet h0 hj]
  · rw [LinearMap.mem_ker, mulVecLin_apply, rowSubmatrix_mulVec, subvec_eq_zero_iff] at hw
    have hwit : ∀ j : γ, j ∉ E → ∃ u ∈ polyhedralUncertaintySet Θ ζ, ζ j < (Θ *ᵥ u) j := by
      intro j hj; rw [mem_polyhedralImplicitEqSet_iff_forall_le] at hj; push Not at hj; exact hj
    let S : Finset γ := Finset.univ.filter (· ∉ E)
    choose uWit huWit_mem huWit_lt using fun j : S ↦ hwit j.1 (Finset.mem_filter.mp j.2).2
    let denom : ℝ := (Fintype.card S : ℝ) + 1
    have hdenom_pos : 0 < denom := by positivity
    let uStar : κ → ℝ := denom⁻¹ • ∑ j : S, uWit j
    have hζ_nonpos : ∀ i : γ, ζ i ≤ 0 := fun i ↦ by
      simpa using mem_polyhedralUncertaintySet_iff.mp h0 i
    have hΘ_uStar : ∀ i : γ, (Θ *ᵥ uStar) i = denom⁻¹ * ∑ j : S, (Θ *ᵥ uWit j) i := fun i ↦ by
      simp [uStar, mulVec_smul, mulVec_sum, Finset.sum_apply]
    have huStar_mem : uStar ∈ polyhedralUncertaintySet Θ ζ :=
      mem_polyhedralUncertaintySet_iff.mpr fun i ↦ by
        rw [hΘ_uStar i]
        have hsum : (Fintype.card S : ℝ) * ζ i ≤ ∑ j : S, (Θ *ᵥ uWit j) i :=
          calc (Fintype.card S : ℝ) * ζ i = ∑ _ : S, ζ i := by simp
            _ ≤ ∑ j : S, (Θ *ᵥ uWit j) i :=
                Finset.sum_le_sum fun j _ ↦ mem_polyhedralUncertaintySet_iff.mp (huWit_mem j) i
        exact (le_inv_mul_iff₀ hdenom_pos).mpr (by dsimp only [denom]; linarith [hζ_nonpos i])
    have huStar_strict : ∀ i : γ, i ∉ E → ζ i < (Θ *ᵥ uStar) i := fun i hi ↦ by
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hΘ_uStar i]
      have hsum_lt : (Fintype.card S : ℝ) * ζ i < ∑ j : S, (Θ *ᵥ uWit j) i :=
        calc (Fintype.card S : ℝ) * ζ i = ∑ _ : S, ζ i := by simp
          _ < ∑ j : S, (Θ *ᵥ uWit j) i :=
              Finset.sum_lt_sum (fun j _ ↦ mem_polyhedralUncertaintySet_iff.mp (huWit_mem j) i)
                ⟨⟨i, hiS⟩, Finset.mem_univ _, huWit_lt ⟨i, hiS⟩⟩
      exact (lt_inv_mul_iff₀ hdenom_pos).mpr (by dsimp only [denom]; linarith [hζ_nonpos i])
    have hcoord_ev : ∀ i : γ, ∀ᶠ ε in 𝓝 (0 : ℝ), i ∉ E → ζ i < (Θ *ᵥ (uStar + ε • w)) i := by
      intro i; by_cases hi : i ∈ E
      · exact Eventually.of_forall fun _ hnot ↦ absurd hi hnot
      · have hcont : Continuous (fun ε : ℝ ↦ (Θ *ᵥ uStar) i + ε * (Θ *ᵥ w) i) := by fun_prop
        have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ζ i < (Θ *ᵥ uStar) i + ε * (Θ *ᵥ w) i :=
          hcont.continuousAt.eventually (isOpen_Ioi.mem_nhds (by simpa using huStar_strict i hi))
        filter_upwards [hev] with ε hε _
        simpa only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hε
    obtain ⟨ε, hε_all, hε_pos⟩ :=
      (((eventually_all.mpr hcoord_ev).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    have hpert_mem : uStar + ε • w ∈ polyhedralUncertaintySet Θ ζ :=
      mem_polyhedralUncertaintySet_iff.mpr fun i ↦ by
        by_cases hi : i ∈ E
        · have hadd : (Θ *ᵥ (uStar + ε • w)) i = (Θ *ᵥ uStar) i + ε * (Θ *ᵥ w) i := by
            rw [mulVec_add, mulVec_smul Θ ε w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          change ζ i ≤ (Θ *ᵥ (uStar + ε • w)) i
          rw [hadd, mem_polyhedralImplicitEqSet_iff.mp hi uStar huStar_mem, hw i hi, mul_zero,
            add_zero]
        · exact (hε_all i hi).le
    have hdiff_mem : ε • w ∈ Submodule.span ℝ (polyhedralUncertaintySet Θ ζ) := by
      simpa using sub_mem (Submodule.subset_span hpert_mem) (Submodule.subset_span huStar_mem)
    simpa [inv_smul_smul₀ (Set.mem_Ioi.mp hε_pos).ne'] using Submodule.smul_mem _ ε⁻¹ hdiff_mem

/-- Transport any basis of `LinearMap.ker (rowSubmatrix Θ (polyhedralImplicitEqSet Θ ζ)).mulVecLin`
to a basis of `Submodule.span ℝ (polyhedralUncertaintySet Θ ζ)`. -/
@[expose] noncomputable def basisSpanPolyhedralOfKerBasis {ν : Type*}
    (h0 : (0 : κ → ℝ) ∈ polyhedralUncertaintySet Θ ζ)
    (v : Module.Basis ν ℝ
      (LinearMap.ker (rowSubmatrix Θ (polyhedralImplicitEqSet Θ ζ)).mulVecLin)) :
    Module.Basis ν ℝ (Submodule.span ℝ (polyhedralUncertaintySet Θ ζ)) :=
  v.map (LinearEquiv.ofEq _ _ (span_polyhedralUncertaintySet_eq_ker h0).symm)
theorem basisSpanPolyhedralOfKerBasis_def {ν : Type*}
    (h0 : (0 : κ → ℝ) ∈ polyhedralUncertaintySet Θ ζ)
    (v : Module.Basis ν ℝ
      (LinearMap.ker (rowSubmatrix Θ (polyhedralImplicitEqSet Θ ζ)).mulVecLin)) :
    basisSpanPolyhedralOfKerBasis h0 v =
      v.map (LinearEquiv.ofEq _ _ (span_polyhedralUncertaintySet_eq_ker h0).symm) := rfl
@[simp] theorem coe_basisSpanPolyhedralOfKerBasis_apply {ν : Type*}
    (h0 : (0 : κ → ℝ) ∈ polyhedralUncertaintySet Θ ζ)
    (v : Module.Basis ν ℝ
      (LinearMap.ker (rowSubmatrix Θ (polyhedralImplicitEqSet Θ ζ)).mulVecLin)) (j : ν) :
    (basisSpanPolyhedralOfKerBasis h0 v j : κ → ℝ) = (v j : κ → ℝ) := by
  simp [basisSpanPolyhedralOfKerBasis]

/-- **Relative-interior characterization of `0` in a polyhedral uncertainty set**: over finite row
and column index types, `(0 : κ → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ)` holds iff
`ζ j = 0` on `polyhedralImplicitEqSet Θ ζ` and `ζ j < 0` on `(polyhedralImplicitEqSet Θ ζ)ᶜ`. -/
theorem zero_mem_intrinsicInterior_polyhedralUncertaintySet_iff :
    (0 : κ → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ) ↔
      (∀ j ∈ polyhedralImplicitEqSet Θ ζ, ζ j = 0) ∧
        ∀ j ∉ polyhedralImplicitEqSet Θ ζ, ζ j < 0 := by
  let U : Set (κ → ℝ) := polyhedralUncertaintySet Θ ζ
  let E : Set γ := polyhedralImplicitEqSet Θ ζ
  refine ⟨fun h0 ↦ ?_, fun ⟨hζ_eq, hζ_lt⟩ ↦ ?_⟩
  · have h0U : (0 : κ → ℝ) ∈ U := zero_mem_of_zero_mem_intrinsicInterior h0
    refine ⟨fun j hj ↦ zeta_eq_zero_of_mem_polyhedralImplicitEqSet h0U hj, fun j hj ↦ ?_⟩
    refine lt_of_le_of_ne (by simpa using mem_polyhedralUncertaintySet_iff.mp h0U j) fun hζ0 ↦
      hj (mem_polyhedralImplicitEqSet_iff.mpr fun u hu ↦ ?_)
    let g : (κ → ℝ) →ᵃ[ℝ] ℝ :=
      (LinearMap.proj j ∘ₗ Θ.mulVecLin).toAffineMap - AffineMap.const ℝ (κ → ℝ) (ζ j)
    have hg_apply : ∀ y : κ → ℝ, g y = (Θ *ᵥ y) j - ζ j := fun y ↦ by simp [g]
    have hg_nn : ∀ y ∈ U, 0 ≤ g y := fun y hy ↦ by
      rw [hg_apply, sub_nonneg]
      exact mem_polyhedralUncertaintySet_iff.mp hy j
    have hgu := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hg_nn h0
      (by simp [hg_apply, hζ0]) hu
    rwa [hg_apply, sub_eq_zero] at hgu
  · have h0U : (0 : κ → ℝ) ∈ U := mem_polyhedralUncertaintySet_iff.mpr fun j ↦ by
      by_cases hj : j ∈ E <;> [simp [hζ_eq j hj]; simpa using (hζ_lt j hj).le]
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨subset_affineSpan ℝ U h0U, ?_⟩
    have hcoord : ∀ j : γ, ∀ᶠ y in 𝓝 (0 : κ → ℝ), j ∉ E → ζ j < (Θ *ᵥ y) j := fun j ↦ by
      by_cases hj : j ∈ E
      · exact Eventually.of_forall fun _ hnot ↦ absurd hj hnot
      · have hcont : Continuous (fun y : κ → ℝ ↦ (Θ *ᵥ y) j) := by
          change Continuous fun y : κ → ℝ ↦ ∑ l : κ, Θ j l * y l; fun_prop
        filter_upwards [hcont.continuousAt.eventually
          (isOpen_Ioi.mem_nhds (by simpa using hζ_lt j hj))] with y hy _ using hy
    filter_upwards [eventually_all.mpr hcoord] with y hy hy_aff j
    by_cases hj : j ∈ E
    · have hy_dir : y ∈ (affineSpan ℝ U).direction := by
        simpa [vsub_eq_sub] using
          AffineSubspace.vsub_mem_direction hy_aff (subset_affineSpan ℝ U h0U)
      rw [direction_affineSpan_eq_span_of_zero_mem h0U, span_polyhedralUncertaintySet_eq_ker h0U,
        LinearMap.mem_ker, mulVecLin_apply, rowSubmatrix_mulVec, subvec_eq_zero_iff] at hy_dir
      rw [hζ_eq j hj, hy_dir j hj]
    · exact (hy j hj).le
end PolyhedralSpanAndRelint

/-! ### 4. Singular active-matrix example and box uncertainty specialization -/

section Example1
/-- Singular $2 \times 2$ LCP matrix $M = \begin{bmatrix} 1 & -1 \\ 1 & -1 \end{bmatrix}$. -/
@[expose] def example1M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -1], ![1, -1]]
theorem example1M_def : example1M = Matrix.of ![![(1 : ℝ), -1], ![1, -1]] := rfl
@[simp, grind =] theorem example1M_apply (i j : Fin 2) :
    example1M i j = ![![(1 : ℝ), -1], ![1, -1]] i j := rfl
/-- Nominal right-hand side $q = (-1, -1)^\top$ of the singular active-matrix example. -/
@[expose] def example1q : Fin 2 → ℝ := ![-1, -1]
theorem example1q_def : example1q = ![-1, -1] := rfl
@[simp, grind =] theorem example1q_apply (i : Fin 2) : example1q i = ![(-1 : ℝ), -1] i := rfl
/-- Polyhedral constraint matrix $\Theta \in \mathbb{R}^{4 \times 2}$ for $-2 \le u_1 = u_2 \le 2$.
-/
@[expose] def example1Θ : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![(1 : ℝ), -1], ![-1, 1], ![1, 0], ![-1, 0]]
theorem example1Θ_def :
    example1Θ = Matrix.of ![![(1 : ℝ), -1], ![-1, 1], ![1, 0], ![-1, 0]] := rfl
@[simp, grind =] theorem example1Θ_apply (s : Fin 4) (j : Fin 2) :
    example1Θ s j = ![![(1 : ℝ), -1], ![-1, 1], ![1, 0], ![-1, 0]] s j := rfl
/-- Right-hand side $\zeta = (0, 0, -2, -2)^\top \in \mathbb{R}^4$ for `example1Θ`. -/
@[expose] def example1ζ : Fin 4 → ℝ := ![0, 0, -2, -2]
theorem example1ζ_def : example1ζ = ![0, 0, -2, -2] := rfl
@[simp, grind =] theorem example1ζ_apply (s : Fin 4) : example1ζ s = ![(0 : ℝ), 0, -2, -2] s := rfl
/-- Diagonal-segment polyhedral uncertainty set $\mathcal{U} = \{-2 \le u_1 = u_2 \le 2\}$. -/
@[expose] def example1U : Set (Fin 2 → ℝ) := polyhedralUncertaintySet example1Θ example1ζ
theorem example1U_def : example1U = polyhedralUncertaintySet example1Θ example1ζ := rfl
@[simp, grind =] theorem mem_example1U_iff {u : Fin 2 → ℝ} :
    u ∈ example1U ↔ example1ζ ≤ example1Θ *ᵥ u := Iff.rfl

/-- Coordinate characterization `u ∈ example1U ↔ u 0 = u 1 ∧ -2 ≤ u 0 ∧ u 0 ≤ 2`. -/
theorem mem_example1U_iff_coords {u : Fin 2 → ℝ} :
    u ∈ example1U ↔ u 0 = u 1 ∧ -2 ≤ u 0 ∧ u 0 ≤ 2 := by
  rw [mem_example1U_iff]
  refine ⟨fun hu ↦ ?_, fun ⟨heq, hlo, hhi⟩ s ↦ ?_⟩
  · have h0 := hu 0; have h1 := hu 1; have h2 := hu 2; have h3 := hu 3
    simp only [mulVec, dotProduct, Fin.sum_univ_two, example1Θ_apply, example1ζ_apply,
      cons_val_zero, cons_val_one, cons_val] at h0 h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩
  · fin_cases s <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mulVec, dotProduct, Fin.sum_univ_two,
          example1Θ_apply, example1ζ_apply, cons_val_zero, cons_val_one, cons_val]
        linarith

/-- Sensitivity matrix $D = \begin{bmatrix} -1 & 0 \\ 0 & 0 \end{bmatrix}$. -/
@[expose] def example1D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 0], ![0, 0]]
theorem example1D_def : example1D = Matrix.of ![![(-1 : ℝ), 0], ![0, 0]] := rfl
@[simp, grind =] theorem example1D_apply (i j : Fin 2) :
    example1D i j = ![![(-1 : ℝ), 0], ![0, 0]] i j := rfl
/-- Nominal decision vector $r = (2, 1)^\top$. -/
@[expose] def example1r : Fin 2 → ℝ := ![2, 1]
theorem example1r_def : example1r = ![2, 1] := rfl
@[simp, grind =] theorem example1r_apply (i : Fin 2) : example1r i = ![(2 : ℝ), 1] i := rfl

/-- `example1U` is convex. -/
theorem convex_example1U : Convex ℝ example1U :=
  convex_polyhedralUncertaintySet example1Θ example1ζ
/-- `example1U` is compact. -/
theorem isCompact_example1U : IsCompact example1U := by
  refine (isCompact_Icc (a := ![(-2 : ℝ), -2]) (b := ![(2 : ℝ), 2])).of_isClosed_subset
    (isClosed_polyhedralUncertaintySet example1Θ example1ζ) fun u hu ↦ ?_
  obtain ⟨heq, hlo, hhi⟩ := mem_example1U_iff_coords.mp hu
  exact ⟨fun i ↦ by fin_cases i <;> simp <;> linarith,
    fun i ↦ by fin_cases i <;> simp <;> linarith⟩

/-- Because `example1U` lies in the diagonal line $u_1 = u_2$, its ambient topological interior in
$\mathbb{R}^2$ is empty, illustrating why `intrinsicInterior` ($\mathrm{relint}$) is essential. -/
theorem interior_example1U_eq_empty : interior example1U = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_
  obtain ⟨hu_eq, -, -⟩ := mem_example1U_iff_coords.mp (interior_subset hu)
  let γ : ℝ → (Fin 2 → ℝ) := fun t i ↦ if i = 0 then u 0 + t else u 1
  have hγ_cont : Continuous γ := continuous_pi fun i ↦ by dsimp only [γ]; split_ifs <;> fun_prop
  have hγ0 : γ 0 = u := by ext i; fin_cases i <;> simp [γ]
  have hev := (hγ_cont.tendsto' 0 u hγ0).eventually (mem_interior_iff_mem_nhds.mp hu)
  obtain ⟨t, ht_mem, ht_pos⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  obtain ⟨ht_eq, -, -⟩ := mem_example1U_iff_coords.mp ht_mem
  simp only [γ, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at ht_eq
  linarith [Set.mem_Ioi.mp ht_pos]

/-- The implicit-equality row set of `(example1Θ, example1ζ)` consists of rows `{0, 1}`. -/
theorem polyhedralImplicitEqSet_example1 :
    polyhedralImplicitEqSet example1Θ example1ζ = {0, 1} := by
  have h0U : (0 : Fin 2 → ℝ) ∈ example1U :=
    mem_example1U_iff_coords.mpr ⟨rfl, by norm_num, by norm_num⟩
  ext s; fin_cases s <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mem_polyhedralImplicitEqSet_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, Fin.one_eq_zero_iff, Fin.reduceEq, true_or,
      or_true, or_self, iff_true, iff_false]
  · exact fun u hu ↦ by
      simp [mulVec, dotProduct, Fin.sum_univ_two, (mem_example1U_iff_coords.mp hu).1]
  · exact fun u hu ↦ by
      simp [mulVec, dotProduct, Fin.sum_univ_two, (mem_example1U_iff_coords.mp hu).1]
  · exact fun h2 ↦ by have h := zeta_eq_zero_of_mem_polyhedralImplicitEqSet h0U h2; norm_num at h
  · exact fun h3 ↦ by have h := zeta_eq_zero_of_mem_polyhedralImplicitEqSet h0U h3; norm_num at h
/-- The origin belongs to the relative interior `intrinsicInterior ℝ example1U`. -/
theorem zero_mem_intrinsicInterior_example1U :
    (0 : Fin 2 → ℝ) ∈ intrinsicInterior ℝ example1U := by
  rw [example1U_def, zero_mem_intrinsicInterior_polyhedralUncertaintySet_iff,
    polyhedralImplicitEqSet_example1]
  refine ⟨fun s hs ↦ by rcases hs with rfl | rfl <;> norm_num, fun s hs ↦ ?_⟩
  fin_cases s <;> first | exact absurd (Or.inl rfl) hs | exact absurd (Or.inr rfl) hs | norm_num
/-- The linear hull `Submodule.span ℝ example1U` is the diagonal line spanned by `![(1 : ℝ), 1]`. -/
theorem span_example1U_eq :
    Submodule.span ℝ example1U = Submodule.span ℝ {![(1 : ℝ), 1]} := by
  refine le_antisymm (Submodule.span_le.mpr fun u hu ↦ ?_) ?_
  · obtain ⟨heq, -, -⟩ := mem_example1U_iff_coords.mp hu
    have hu_smul : u = u 0 • ![(1 : ℝ), 1] := by ext i; fin_cases i <;> simp [heq]
    exact hu_smul ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span (mem_example1U_iff_coords.mpr (by norm_num))

/-- Explicit one-element basis of `Submodule.span ℝ example1U` mapping `0 : Fin 1` to `![1, 1]`. -/
noncomputable def example1Basis : Module.Basis (Fin 1) ℝ (Submodule.span ℝ example1U) :=
  let v₀ : Submodule.span ℝ example1U :=
    ⟨![(1 : ℝ), 1], Submodule.subset_span (mem_example1U_iff_coords.mpr (by norm_num))⟩
  have hmem_diag : ∀ u : Submodule.span ℝ example1U, u.1 0 = u.1 1 := fun u ↦ by
    have hu : u.1 ∈ Submodule.span ℝ {![(1 : ℝ), 1]} := by rw [← span_example1U_eq]; exact u.2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu
    have h0 := congrFun hc 0; have h1 := congrFun hc 1
    simp only [Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one, mul_one] at h0 h1; linarith
  let e : (Fin 1 → ℝ) ≃ₗ[ℝ] Submodule.span ℝ example1U :=
    { toFun := fun c ↦ c 0 • v₀, map_add' := fun _ _ ↦ by simp [add_smul]
      map_smul' := fun _ _ ↦ by simp [mul_smul], invFun := fun u _ ↦ u.1 0
      left_inv := fun c ↦ by ext i; fin_cases i; simp [v₀]
      right_inv := fun u ↦ Subtype.ext (by ext i; fin_cases i <;> simp [v₀, hmem_diag u]) }
  Module.Basis.ofRepr (e.symm.trans (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 1)).symm)
@[simp] theorem coe_example1Basis_zero : (example1Basis 0 : Fin 2 → ℝ) = ![(1 : ℝ), 1] := by
  simp [example1Basis]

/-- Both coordinates of `example1r = ![2, 1]` are strictly positive (`posSupport example1r = univ`).
-/
theorem posSupport_example1r_eq_univ : posSupport example1r = Set.univ := by
  ext i; fin_cases i <;> simp
/-- `Fintype` instance on `posSupport example1r` induced by `posSupport example1r = Set.univ`. -/
scoped instance instFintypePosSupportExample1r : Fintype (posSupport example1r) :=
  Fintype.ofEquiv (Fin 2) ⟨fun i ↦ ⟨i, posSupport_example1r_eq_univ ▸ Set.mem_univ i⟩, Subtype.val,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `example1M` has determinant `0`. -/
theorem det_example1M_eq_zero : example1M.det = 0 := by rw [det_fin_two]; norm_num
/-- `example1M` is singular (`¬ IsUnit example1M.det`). -/
theorem not_isUnit_det_example1M : ¬ IsUnit example1M.det := by
  rw [det_example1M_eq_zero]; exact not_isUnit_zero
/-- The active principal submatrix $M_I$ on `posSupport example1r` has determinant `0`. -/
theorem det_principalSubmatrix_example1M_eq_zero :
    (example1M.principalSubmatrix (posSupport example1r)).det = 0 := by
  let e : posSupport example1r ≃ Fin 2 := ⟨Subtype.val,
    fun i ↦ ⟨i, posSupport_example1r_eq_univ ▸ Set.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Matrix.principalSubmatrix_def]
  change (example1M.submatrix e e).det = 0
  rw [Matrix.det_submatrix_equiv_self e example1M, det_example1M_eq_zero]
/-- The active principal submatrix $M_I$ on `posSupport example1r` is not invertible. -/
theorem not_isUnit_det_principalSubmatrix_example1M :
    ¬ IsUnit (example1M.principalSubmatrix (posSupport example1r)).det := by
  rw [det_principalSubmatrix_example1M_eq_zero]; exact not_isUnit_zero

/-- Explicit joint MILP feasibility witness for `(example1D, example1r)` at `h = 0` and big-$M$
constant `b = 2`. -/
theorem isAARLCPMILPFeasible_example1 :
    IsAARLCPMILPFeasible example1M example1q 1 example1Θ example1ζ example1Basis 0 2 ![(1 : ℝ), 1]
      example1D example1r (Matrix.of ![![(0 : ℝ), 0], ![0, 0], ![0, 0], ![1, 0]])
      (Matrix.of ![![(0 : ℝ), 0], ![0, 1], ![0, 0], ![0, 0]]) := by
  refine ⟨isBinaryVec_iff.mpr fun i ↦ by fin_cases i <;> simp [isBinary_iff],
    fun i ↦ by fin_cases i <;> norm_num,
    fun s i ↦ by fin_cases s <;> fin_cases i <;> norm_num,
    fun s i ↦ by fin_cases s <;> fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num,
    fun i ↦ by fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two],
    fun i j ↦ ?_, fun i ↦ by fin_cases i <;> norm_num [dotProduct, Fin.sum_univ_four], fun i ↦ ?_,
    fun i ↦ by fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four],
    fun i ↦ ?_, hasFixedFirstRows_zero example1D⟩
  · obtain rfl : j = 0 := Subsingleton.elim j 0
    change -2 * (1 - ![(1 : ℝ), 1] i) ≤
        ((example1M * example1D + 1) *ᵥ (example1Basis 0 : Fin 2 → ℝ)) i ∧
      ((example1M * example1D + 1) *ᵥ (example1Basis 0 : Fin 2 → ℝ)) i ≤ 2 * (1 - ![(1 : ℝ), 1] i)
    rw [coe_example1Basis_zero]
    fin_cases i <;> norm_num [mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
  · ext k; fin_cases i <;> fin_cases k <;> norm_num [mulVec, dotProduct, Fin.sum_univ_four]
  · ext k; fin_cases i <;> fin_cases k <;>
      norm_num [mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four]

/-- `(example1D, example1r)` is an AAR-LCP solution for `(example1M, example1q, 1, example1U)`,
obtained directly from MILP soundness on `isAARLCPMILPFeasible_example1`. -/
theorem isAARLCPSolution_example1 :
    IsAARLCPSolution example1M example1q 1 example1U example1D example1r :=
  isAARLCPMILPFeasible_example1.isAARLCPSolution zero_mem_intrinsicInterior_example1U

/-- Non-vacuity witness for Theorem 2 with nontrivial here-and-now constraints (`h = 1`, `b = 3`):
the partial here-and-now rule $D_2 = \begin{bmatrix} 0 & 0 \\ 1 & 0 \end{bmatrix}$,
$r_2 = (3, 2)^\top$ satisfies `HasFixedFirstRows 1 D₂`, is MILP-feasible via
`IsAARLCPMILPFeasible`, and therefore yields an AAR-LCP solution by MILP soundness. -/
theorem isAARLCPMILPFeasible_example1_fixedFirstRow :
    let D₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![1, 0]]
    let r₂ : Fin 2 → ℝ := ![3, 2]
    let A : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![0, 0], ![0, 1], ![0, 0]]
    let C : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![0, 1], ![0, 0], ![0, 0]]
    let x : Fin 2 → ℝ := ![(1 : ℝ), 1]
    HasFixedFirstRows 1 D₂ ∧
      IsAARLCPMILPFeasible example1M example1q 1 example1Θ example1ζ example1Basis 1 3 x D₂ r₂ A C ∧
      IsAARLCPSolution example1M example1q 1 example1U D₂ r₂ := by
  intro D₂ r₂ A C x
  have hfix : HasFixedFirstRows 1 D₂ := hasFixedFirstRows_iff.mpr fun i hi j ↦ by
    have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0
    fin_cases j <;> simp [D₂]
  have hfeas :
      IsAARLCPMILPFeasible example1M example1q 1 example1Θ example1ζ example1Basis 1 3 x D₂ r₂ A
        C := by
    refine ⟨isBinaryVec_iff.mpr fun i ↦ by fin_cases i <;> simp [x, isBinary_iff],
      fun i ↦ by fin_cases i <;> norm_num [r₂],
      fun s i ↦ by fin_cases s <;> fin_cases i <;> norm_num [A],
      fun s i ↦ by fin_cases s <;> fin_cases i <;> norm_num [C],
      fun i ↦ by fin_cases i <;> norm_num [r₂, x],
      fun i ↦ by fin_cases i <;> norm_num [r₂, x, mulVec, dotProduct, Fin.sum_univ_two],
      fun i j ↦ ?_,
      fun i ↦ by fin_cases i <;> norm_num [A, r₂, dotProduct, Fin.sum_univ_four],
      fun i ↦ ?_,
      fun i ↦ by
        fin_cases i <;> norm_num [C, r₂, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four],
      fun i ↦ ?_, hfix⟩
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      change -3 * (1 - x i) ≤
          ((example1M * D₂ + 1) *ᵥ (example1Basis 0 : Fin 2 → ℝ)) i ∧
        ((example1M * D₂ + 1) *ᵥ (example1Basis 0 : Fin 2 → ℝ)) i ≤ 3 * (1 - x i)
      rw [coe_example1Basis_zero]
      fin_cases i <;> norm_num [D₂, x, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
    · ext k; fin_cases i <;> fin_cases k <;> norm_num [A, D₂, mulVec, dotProduct, Fin.sum_univ_four]
    · ext k; fin_cases i <;> fin_cases k <;>
        norm_num [C, D₂, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four]
  exact ⟨hfix, hfeas, hfeas.isAARLCPSolution zero_mem_intrinsicInterior_example1U⟩
end Example1

section BoxUncertainty
/-- Coordinate-box uncertainty set $\mathcal{U} = \{u \in \mathbb{R}^k \mid u^{\mathrm{lo}} \le u
\le u^{\mathrm{hi}}\}$. -/
@[expose] def boxUncertaintySet {k : ℕ} (uLo uHi : Fin k → ℝ) : Set (Fin k → ℝ) :=
  {u | uLo ≤ u ∧ u ≤ uHi}
theorem boxUncertaintySet_def {k : ℕ} (uLo uHi : Fin k → ℝ) :
    boxUncertaintySet uLo uHi = {u | uLo ≤ u ∧ u ≤ uHi} := rfl
@[simp, grind =] theorem mem_boxUncertaintySet_iff {k : ℕ} {uLo uHi u : Fin k → ℝ} :
    u ∈ boxUncertaintySet uLo uHi ↔ uLo ≤ u ∧ u ≤ uHi := Iff.rfl
/-- `boxUncertaintySet uLo uHi` coincides with `Set.Icc uLo uHi`. -/
theorem boxUncertaintySet_eq_Icc {k : ℕ} (uLo uHi : Fin k → ℝ) :
    boxUncertaintySet uLo uHi = Set.Icc uLo uHi := rfl
/-- Every box uncertainty set is convex. -/
theorem convex_boxUncertaintySet {k : ℕ} (uLo uHi : Fin k → ℝ) :
    Convex ℝ (boxUncertaintySet uLo uHi) := convex_Icc uLo uHi
/-- Every box uncertainty set is compact. -/
theorem isCompact_boxUncertaintySet {k : ℕ} (uLo uHi : Fin k → ℝ) :
    IsCompact (boxUncertaintySet uLo uHi) := isCompact_Icc

/-- Stacked $(k + k) \times k$ constraint matrix $\begin{bmatrix} I_k \\ -I_k \end{bmatrix}$
representing a box uncertainty set as a `polyhedralUncertaintySet`. -/
@[expose] def boxPolyhedralMatrix (k : ℕ) : Matrix (Fin (k + k)) (Fin k) ℝ :=
  Matrix.of fun s j ↦ Sum.elim (fun i ↦ if i = j then (1 : ℝ) else 0)
    (fun i ↦ if i = j then (-1 : ℝ) else 0) (finSumFinEquiv.symm s)
theorem boxPolyhedralMatrix_def (k : ℕ) :
    boxPolyhedralMatrix k = Matrix.of fun s j ↦ Sum.elim (fun i ↦ if i = j then (1 : ℝ) else 0)
      (fun i ↦ if i = j then (-1 : ℝ) else 0) (finSumFinEquiv.symm s) := rfl
@[simp, grind =] theorem boxPolyhedralMatrix_apply {k : ℕ} (s : Fin (k + k)) (j : Fin k) :
    boxPolyhedralMatrix k s j = Sum.elim (fun i ↦ if i = j then (1 : ℝ) else 0)
      (fun i ↦ if i = j then (-1 : ℝ) else 0) (finSumFinEquiv.symm s) := rfl
/-- Stacked right-hand side $(u^{\mathrm{lo}}, -u^{\mathrm{hi}}) \in \mathbb{R}^{k + k}$
representing `boxUncertaintySet uLo uHi` as a `polyhedralUncertaintySet`. -/
@[expose] def boxPolyhedralRHS {k : ℕ} (uLo uHi : Fin k → ℝ) : Fin (k + k) → ℝ :=
  fun s ↦ Sum.elim uLo (-uHi) (finSumFinEquiv.symm s)
theorem boxPolyhedralRHS_def {k : ℕ} (uLo uHi : Fin k → ℝ) :
    boxPolyhedralRHS uLo uHi = fun s ↦ Sum.elim uLo (-uHi) (finSumFinEquiv.symm s) := rfl
@[simp, grind =] theorem boxPolyhedralRHS_apply {k : ℕ} (uLo uHi : Fin k → ℝ) (s : Fin (k + k)) :
    boxPolyhedralRHS uLo uHi s = Sum.elim uLo (-uHi) (finSumFinEquiv.symm s) := rfl
/-- Representation of `boxUncertaintySet uLo uHi` as
`polyhedralUncertaintySet (boxPolyhedralMatrix k) (boxPolyhedralRHS uLo uHi)`. -/
theorem boxUncertaintySet_eq_polyhedralUncertaintySet {k : ℕ} (uLo uHi : Fin k → ℝ) :
    boxUncertaintySet uLo uHi =
      polyhedralUncertaintySet (boxPolyhedralMatrix k) (boxPolyhedralRHS uLo uHi) := by
  ext u
  rw [mem_boxUncertaintySet_iff, mem_polyhedralUncertaintySet_iff, Pi.le_def, Pi.le_def, Pi.le_def]
  have hinl : ∀ i : Fin k, (boxPolyhedralMatrix k *ᵥ u) (finSumFinEquiv (Sum.inl i)) = u i :=
    fun i ↦ by simp only [mulVec, dotProduct, boxPolyhedralMatrix_apply, Equiv.symm_apply_apply,
      Sum.elim_inl, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hinr : ∀ i : Fin k, (boxPolyhedralMatrix k *ᵥ u) (finSumFinEquiv (Sum.inr i)) = -u i :=
    fun i ↦ by simp only [mulVec, dotProduct, boxPolyhedralMatrix_apply, Equiv.symm_apply_apply,
      Sum.elim_inr, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  refine ⟨fun ⟨hlo, hhi⟩ s ↦ ?_, fun hall ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective s
    · rw [hinl i, boxPolyhedralRHS_apply, Equiv.symm_apply_apply, Sum.elim_inl]; exact hlo i
    · rw [hinr i, boxPolyhedralRHS_apply, Equiv.symm_apply_apply, Sum.elim_inr, Pi.neg_apply]
      exact neg_le_neg (hhi i)
  · have hi := hall (finSumFinEquiv (Sum.inl i))
    rwa [hinl i, boxPolyhedralRHS_apply, Equiv.symm_apply_apply, Sum.elim_inl] at hi
  · have hi := hall (finSumFinEquiv (Sum.inr i))
    rwa [hinr i, boxPolyhedralRHS_apply, Equiv.symm_apply_apply, Sum.elim_inr, Pi.neg_apply,
      neg_le_neg_iff] at hi
/-- When `uLo j < 0 < uHi j` for every coordinate `j`, the box polyhedral system has no implicit
equalities. -/
theorem polyhedralImplicitEqSet_box_eq_empty {k : ℕ} {uLo uHi : Fin k → ℝ}
    (hbnd : ∀ j : Fin k, uLo j < 0 ∧ 0 < uHi j) :
    polyhedralImplicitEqSet (boxPolyhedralMatrix k) (boxPolyhedralRHS uLo uHi) = ∅ := by
  have h0 : (0 : Fin k → ℝ) ∈
      polyhedralUncertaintySet (boxPolyhedralMatrix k) (boxPolyhedralRHS uLo uHi) := by
    rw [← boxUncertaintySet_eq_polyhedralUncertaintySet, mem_boxUncertaintySet_iff]
    exact ⟨fun j ↦ (hbnd j).1.le, fun j ↦ (hbnd j).2.le⟩
  refine Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦ ?_
  have hζ0 := zeta_eq_zero_of_mem_polyhedralImplicitEqSet h0 hs
  rw [boxPolyhedralRHS_apply] at hζ0
  cases h : finSumFinEquiv.symm s with
  | inl i => rw [h, Sum.elim_inl] at hζ0; exact (hbnd i).1.ne hζ0
  | inr i => rw [h, Sum.elim_inr, Pi.neg_apply, neg_eq_zero] at hζ0; exact (hbnd i).2.ne' hζ0
/-- When `uLo j < 0 < uHi j` for every coordinate `j`, the origin lies in
`intrinsicInterior ℝ (boxUncertaintySet uLo uHi)`. -/
theorem zero_mem_intrinsicInterior_boxUncertaintySet {k : ℕ} {uLo uHi : Fin k → ℝ}
    (hbnd : ∀ j : Fin k, uLo j < 0 ∧ 0 < uHi j) :
    (0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (boxUncertaintySet uLo uHi) := by
  rw [boxUncertaintySet_eq_polyhedralUncertaintySet,
    zero_mem_intrinsicInterior_polyhedralUncertaintySet_iff,
    polyhedralImplicitEqSet_box_eq_empty hbnd]
  refine ⟨fun _ h ↦ False.elim h, fun s _ ↦ ?_⟩
  rw [boxPolyhedralRHS_apply]
  cases finSumFinEquiv.symm s with
  | inl i => exact (hbnd i).1
  | inr i => exact neg_lt_zero.mpr (hbnd i).2
/-- When `uLo j < 0 < uHi j` for every coordinate `j`, the linear hull of
`boxUncertaintySet uLo uHi` spans `Fin k → ℝ`. -/
theorem span_boxUncertaintySet_eq_top {k : ℕ} {uLo uHi : Fin k → ℝ}
    (hbnd : ∀ j : Fin k, uLo j < 0 ∧ 0 < uHi j) :
    Submodule.span ℝ (boxUncertaintySet uLo uHi) = ⊤ := by
  have h0 : (0 : Fin k → ℝ) ∈
      polyhedralUncertaintySet (boxPolyhedralMatrix k) (boxPolyhedralRHS uLo uHi) := by
    rw [← boxUncertaintySet_eq_polyhedralUncertaintySet, mem_boxUncertaintySet_iff]
    exact ⟨fun j ↦ (hbnd j).1.le, fun j ↦ (hbnd j).2.le⟩
  rw [boxUncertaintySet_eq_polyhedralUncertaintySet, span_polyhedralUncertaintySet_eq_ker h0,
    polyhedralImplicitEqSet_box_eq_empty hbnd, eq_top_iff]
  intro u _; rw [LinearMap.mem_ker, mulVecLin_apply]; ext ⟨_, hi⟩; exact False.elim hi
/-- Standard coordinate basis of
`Submodule.span ℝ (polyhedralUncertaintySet (boxPolyhedralMatrix k) (boxPolyhedralRHS uLo uHi))`
when `∀ j, uLo j < 0 ∧ 0 < uHi j`. -/
noncomputable def boxSpanBasis {k : ℕ} {uLo uHi : Fin k → ℝ}
    (hbnd : ∀ j : Fin k, uLo j < 0 ∧ 0 < uHi j) :
    Module.Basis (Fin k) ℝ
      (Submodule.span ℝ
        (polyhedralUncertaintySet (boxPolyhedralMatrix k) (boxPolyhedralRHS uLo uHi))) :=
  (Pi.basisFun ℝ (Fin k)).map
    ((Submodule.topEquiv (R := ℝ) (M := Fin k → ℝ)).symm.trans
      (LinearEquiv.ofEq _ _
        ((boxUncertaintySet_eq_polyhedralUncertaintySet uLo uHi ▸
          span_boxUncertaintySet_eq_top hbnd).symm)))
@[simp] theorem coe_boxSpanBasis_apply {k : ℕ} {uLo uHi : Fin k → ℝ}
    (hbnd : ∀ j : Fin k, uLo j < 0 ∧ 0 < uHi j) (j : Fin k) :
    (boxSpanBasis hbnd j : Fin k → ℝ) = Pi.single j 1 := by simp [boxSpanBasis]
/-- Specialization of the big-$M$ MILP feasibility equivalence to identity perturbation `T = 1` and
a full-dimensional box uncertainty set `boxUncertaintySet uLo uHi` containing `0` in its interior.
-/
theorem exists_bigM_aarLCPMILPFeasible_box_iff {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (q uLo uHi : Fin n → ℝ) (h : ℕ)
    (hbnd : ∀ j : Fin n, uLo j < 0 ∧ 0 < uHi j) :
    ∃ b₀ : ℝ, 0 ≤ b₀ ∧ ∀ b ≥ b₀,
      (∀ x D r A C,
        IsAARLCPMILPFeasible M q 1 (boxPolyhedralMatrix n) (boxPolyhedralRHS uLo uHi)
          (boxSpanBasis hbnd) h b x D r A C →
        IsAARLCPSolution M q 1 (boxUncertaintySet uLo uHi) D r ∧ HasFixedFirstRows h D) ∧
      ((∃ x D r A C,
        IsAARLCPMILPFeasible M q 1 (boxPolyhedralMatrix n) (boxPolyhedralRHS uLo uHi)
          (boxSpanBasis hbnd) h b x D r A C) ↔
        ∃ D r, IsAARLCPSolution M q 1 (boxUncertaintySet uLo uHi) D r ∧ HasFixedFirstRows h D) := by
  have h0 : (0 : Fin n → ℝ) ∈ intrinsicInterior ℝ
      (polyhedralUncertaintySet (boxPolyhedralMatrix n) (boxPolyhedralRHS uLo uHi)) :=
    boxUncertaintySet_eq_polyhedralUncertaintySet uLo uHi ▸
      zero_mem_intrinsicInterior_boxUncertaintySet hbnd
  simpa only [← boxUncertaintySet_eq_polyhedralUncertaintySet] using
    exists_bigM_aarLCPMILPFeasible_iff M q 1 (boxPolyhedralMatrix n) (boxPolyhedralRHS uLo uHi)
      (boxSpanBasis hbnd) h h0
end BoxUncertainty

end Papers.arxiv_2208_13445
