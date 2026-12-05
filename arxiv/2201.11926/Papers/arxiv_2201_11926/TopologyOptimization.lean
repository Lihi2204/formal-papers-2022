module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Tarek, Yijiang Huang, "Simplifying
   deflation for non-convex optimization with applications in Bayesian inference and topology
   optimization", arXiv:2201.11926 (arXiv:2201.11926v1), https://arxiv.org/abs/2201.11926. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2201_11926.DistanceMeasures
public import Papers.arxiv_2201_11926.GeneralDeflation

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Deflated Volume-Constrained Compliance Minimization in Topology Optimization

Formalization of Section 5.3 (, ,
`arxiv_version.tex`, lines 431–456) of Mohamed Tarek and Yijiang
Huang, *"Simplifying deflation for non-convex optimization with applications in Bayesian inference
and topology optimization"* (`arXiv:2201.11926v1`):

1. **Structural compliance, equilibrium displacement, and feasibility**:
   compliance objective `compliance f u = f ⬝ᵥ u`, undeflated and hyper-ball deflated feasibility
   predicates `IsTopOptFeasible` and `IsDeflatedTopOptFeasible`, positive-mesh (`0 < n`) volume
   fraction characterizations (`isTopOptFeasible_iff_sum_le`, `volumeFraction_ones`), explicit
   equilibrium displacement operator `equilibriumDisp K f x = (K x)⁻¹ *ᵥ f` with specification and
   uniqueness under positive definiteness of `K x`, strain-energy quadratic form identity,
   nonnegativity/positivity of compliance, and Euclidean distance separation bounds.
2. **Nonlinear program encodings & KKT/LICQ transfer**:
   design-space program `topOptNLP` and slack-deflated program `deflatedTopOptNLP` via
   `deflateVarNLP`, full-space state-and-design (SAND) program `fullTopOptNLP` and
   `deflatedFullTopOptNLP`, exact feasibility equivalences, two-way LICQ preservation, and KKT +
   LICQ transfer theorems establishing vanishing deflation multipliers, projected KKT optimality,
   and strict exterior ball separation `r < ‖x - xs j‖` (plus `r + y ^ (-p⁻¹) ≤ ‖x - xs j‖` for
   `0 < p` and `0 < y`).
3. **Concrete 2D SIMP non-vacuity and KKT witness**:
   `witness_deflatedTopOpt_fin2` (`n = 2, d = 2`, `K(x) = diag(1 + x₀³, 1 + x₁³)`), verifying
   positive definiteness, exact equilibrium displacement, deflated feasibility, strict compliance
   positivity, design separation, KKT optimality in `deflatedTopOptNLP`, and regular (`HasLICQ` +
   `IsKKTPoint`) KKT optimality in `deflatedFullTopOptNLP`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_11926.compliance`,
  `Papers.arxiv_2201_11926.IsTopOptFeasible`,
  `Papers.arxiv_2201_11926.isTopOptFeasible_iff_sum_le`,
  `Papers.arxiv_2201_11926.vMax_nonneg_of_isTopOptFeasible`,
  `Papers.arxiv_2201_11926.IsDeflatedTopOptFeasible`,
  `Papers.arxiv_2201_11926.equilibriumDisp`,
  `Papers.arxiv_2201_11926.equilibriumDisp_spec`,
  `Papers.arxiv_2201_11926.equilibriumDisp_unique`,
  `Papers.arxiv_2201_11926.existsUnique_displacement_of_posDef`,
  `Papers.arxiv_2201_11926.compliance_eq_quadForm_of_state`,
  `Papers.arxiv_2201_11926.compliance_nonneg_of_posSemidef`,
  `Papers.arxiv_2201_11926.compliance_pos_of_posDef`,
  `Papers.arxiv_2201_11926.isDeflatedTopOptFeasible_dist_gt`,
  `Papers.arxiv_2201_11926.isDeflatedTopOptFeasible_dist_ge`.
- `Papers.arxiv_2201_11926.topOptNLP`,
  `Papers.arxiv_2201_11926.isFeasible_topOptNLP_iff`,
  `Papers.arxiv_2201_11926.deflatedTopOptNLP`,
  `Papers.arxiv_2201_11926.isFeasible_deflatedTopOptNLP_iff`,
  `Papers.arxiv_2201_11926.hasLICQ_deflatedTopOptNLP_iff`,
  `Papers.arxiv_2201_11926.isKKTPoint_of_isKKTPoint_deflatedTopOptNLP`,
  `Papers.arxiv_2201_11926.kkt_deflatedTopOptNLP_transfer`,
  `Papers.arxiv_2201_11926.kkt_deflatedTopOptNLP_dist_ge`.
- `Papers.arxiv_2201_11926.fullTopOptNLP`,
  `Papers.arxiv_2201_11926.deflatedFullTopOptNLP`,
  `Papers.arxiv_2201_11926.kkt_deflatedFullTopOptNLP_transfer`,
  `Papers.arxiv_2201_11926.witness_deflatedTopOpt_fin2`.

## Source correspondence

Anchored to `arxiv_version.tex` (`arXiv:2201.11926v1`), Section 5.3
(, lines 431–456):

- Undeflated volume-constrained compliance minimization (, lines 438–446):
  `compliance`, `IsTopOptFeasible`, `isTopOptFeasible_iff_sum_le`,
  `vMax_nonneg_of_isTopOptFeasible`, `equilibriumDisp`, `equilibriumDisp_spec`,
  `equilibriumDisp_unique`, `existsUnique_displacement_of_posDef`,
  `compliance_eq_quadForm_of_state`, `compliance_nonneg_of_posSemidef`,
  `compliance_pos_of_posDef`, `topOptNLP`, `isFeasible_topOptNLP_iff`, `fullTopOptNLP`.
- Hyper-ball deflated compliance minimization (lines 448–455):
  `IsDeflatedTopOptFeasible`, `isDeflatedTopOptFeasible_dist_gt`,
  `isDeflatedTopOptFeasible_dist_ge`, `deflatedTopOptNLP`, `isFeasible_deflatedTopOptNLP_iff`,
  `hasLICQ_deflatedTopOptNLP_iff`, `isKKTPoint_of_isKKTPoint_deflatedTopOptNLP`,
  `kkt_deflatedTopOptNLP_transfer`, `kkt_deflatedTopOptNLP_dist_ge`, `deflatedFullTopOptNLP`,
  `kkt_deflatedFullTopOptNLP_transfer`, `witness_deflatedTopOpt_fin2`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology Optimization
open scoped Matrix BigOperators

namespace Papers.arxiv_2201_11926

/-! ### 1. Structural Compliance, Equilibrium Displacement, and Feasibility -/

/-- Structural compliance objective `f ⬝ᵥ u` pairing external load `f` with displacement `u`. -/
def compliance {d : ℕ} (f u : Fin d → ℝ) : ℝ :=
  f ⬝ᵥ u

/-- Definitional unfolding of `compliance`. -/
theorem compliance_def {d : ℕ} :
    compliance (d := d) = fun f u : Fin d → ℝ ↦ f ⬝ᵥ u := by rfl

/-- Evaluation formula for `compliance`. -/
@[simp, grind =] theorem compliance_apply {d : ℕ} (f u : Fin d → ℝ) :
    compliance f u = f ⬝ᵥ u := by rfl

/-- Undeflated volume-constrained compliance minimization feasibility: discrete equilibrium
`K x *ᵥ u = f`, volume-fraction cap `(∑ i, x i) / n ≤ vMax`, and cell pseudo-density bounds
`0 ≤ x i ≤ 1`. -/
def IsTopOptFeasible {n d : ℕ} (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (f : Fin d → ℝ) (vMax : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : Fin d → ℝ) : Prop :=
  K x *ᵥ u = f ∧ (∑ i, x i) / (n : ℝ) ≤ vMax ∧ ∀ i, 0 ≤ x i ∧ x i ≤ 1

/-- Definitional unfolding of `IsTopOptFeasible`. -/
theorem isTopOptFeasible_def {n d : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (f : Fin d → ℝ) (vMax : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : Fin d → ℝ) :
    IsTopOptFeasible K f vMax x u =
      (K x *ᵥ u = f ∧ (∑ i, x i) / (n : ℝ) ≤ vMax ∧ ∀ i, 0 ≤ x i ∧ x i ≤ 1) := by rfl

/-- Equivalence characterization of `IsTopOptFeasible`. -/
@[simp, grind =] theorem isTopOptFeasible_iff {n d : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ) (vMax : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : Fin d → ℝ) :
    IsTopOptFeasible K f vMax x u ↔
      K x *ᵥ u = f ∧ (∑ i, x i) / (n : ℝ) ≤ vMax ∧ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by exact Iff.rfl

/-- For a nonempty finite-element mesh (`0 < n`), `IsTopOptFeasible` is equivalent to the
division-free total volume bound `∑ i, x i ≤ vMax * (n : ℝ)` together with equilibrium and box
bounds. -/
theorem isTopOptFeasible_iff_sum_le {n d : ℕ} (hn : 0 < n)
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ) (vMax : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : Fin d → ℝ) :
    IsTopOptFeasible K f vMax x u ↔
      K x *ᵥ u = f ∧ ∑ i, x i ≤ vMax * (n : ℝ) ∧ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [isTopOptFeasible_iff, div_le_iff₀ hn_pos]

/-- On a nonempty mesh (`0 < n`), the full-material design `x_i = 1` has unit volume fraction. -/
theorem volumeFraction_ones {n : ℕ} (hn : 0 < n) :
    (∑ _i : Fin n, (1 : ℝ)) / (n : ℝ) = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  simp [hn_ne]

/-- Volume-fraction bounds for any feasible topology optimization design on a nonempty mesh
(`0 < n`): `0 ≤ (∑ i, x i) / (n : ℝ) ≤ 1`, `∑ i, x i ≤ vMax * (n : ℝ)`, and `0 ≤ vMax`. -/
theorem vMax_nonneg_of_isTopOptFeasible {n d : ℕ} (hn : 0 < n)
    {K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    {f : Fin d → ℝ} {vMax : ℝ} {x : EuclideanSpace ℝ (Fin n)} {u : Fin d → ℝ}
    (hfeas : IsTopOptFeasible K f vMax x u) :
    0 ≤ (∑ i, x i) / (n : ℝ) ∧
      (∑ i, x i) / (n : ℝ) ≤ 1 ∧
      ∑ i, x i ≤ vMax * (n : ℝ) ∧
      0 ≤ vMax := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases hfeas with ⟨_, hvol, hbox⟩
  have hsum_nonneg : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ ↦ (hbox i).1
  have hsum_le_n : ∑ i, x i ≤ (n : ℝ) := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hbox i).2
  have hdiv_nonneg : 0 ≤ (∑ i, x i) / (n : ℝ) := div_nonneg hsum_nonneg hn_pos.le
  have hdiv_le_one : (∑ i, x i) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hsum_le_n
  exact ⟨hdiv_nonneg, hdiv_le_one, (div_le_iff₀ hn_pos).mp hvol, hdiv_nonneg.trans hvol⟩

/-- Deflated volume-constrained compliance minimization feasibility: `IsTopOptFeasible K f vMax x u`
together with the extended-real hyper-ball deflation constraint
`sumHyperballDeflationExt r p xs x ≤ (y : EReal)`. -/
def IsDeflatedTopOptFeasible {n d k : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ)
    (vMax r p : ℝ) (xs : Fin k → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : Fin d → ℝ) (y : ℝ) : Prop :=
  IsTopOptFeasible K f vMax x u ∧ sumHyperballDeflationExt r p xs x ≤ (y : EReal)

/-- Definitional unfolding of `IsDeflatedTopOptFeasible`. -/
theorem isDeflatedTopOptFeasible_def {n d k : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ)
    (vMax r p : ℝ) (xs : Fin k → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : Fin d → ℝ) (y : ℝ) :
    IsDeflatedTopOptFeasible K f vMax r p xs x u y =
      (IsTopOptFeasible K f vMax x u ∧ sumHyperballDeflationExt r p xs x ≤ (y : EReal)) := by rfl

/-- Equivalence characterization of `IsDeflatedTopOptFeasible`. -/
@[simp, grind =] theorem isDeflatedTopOptFeasible_iff {n d k : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ)
    (vMax r p : ℝ) (xs : Fin k → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : Fin d → ℝ) (y : ℝ) :
    IsDeflatedTopOptFeasible K f vMax r p xs x u y ↔
      IsTopOptFeasible K f vMax x u ∧ sumHyperballDeflationExt r p xs x ≤ (y : EReal) := by
  exact Iff.rfl

/-- Explicit equilibrium displacement map `u(x) = (K x)⁻¹ *ᵥ f` solving the discrete state
system `K x *ᵥ u = f` whenever `K x` is nonsingular. -/
def equilibriumDisp {n d : ℕ} (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (f : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin n)) : Fin d → ℝ :=
  (K x)⁻¹ *ᵥ f

/-- Definitional unfolding of `equilibriumDisp`. -/
theorem equilibriumDisp_def {n d : ℕ} :
    equilibriumDisp (n := n) (d := d) =
      fun (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
        (f : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin n)) ↦ (K x)⁻¹ *ᵥ f := by rfl

/-- Evaluation formula for `equilibriumDisp`. -/
@[simp, grind =] theorem equilibriumDisp_apply {n d : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (f : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    equilibriumDisp K f x = (K x)⁻¹ *ᵥ f := by rfl

/-- When the stiffness matrix `K x` is positive definite, `equilibriumDisp K f x` satisfies the
discrete equilibrium equation `K x *ᵥ equilibriumDisp K f x = f`. -/
theorem equilibriumDisp_spec {n d : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hK : (K x).PosDef) (f : Fin d → ℝ) :
    K x *ᵥ equilibriumDisp K f x = f := by
  have hunit : IsUnit (K x).det := (Matrix.isUnit_iff_isUnit_det _).mp hK.isUnit
  rw [equilibriumDisp_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
    Matrix.one_mulVec]

/-- When `K x` is positive definite, any solution `u` to `K x *ᵥ u = f` equals
`equilibriumDisp K f x`. -/
theorem equilibriumDisp_unique {n d : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hK : (K x).PosDef) {f u : Fin d → ℝ}
    (hu : K x *ᵥ u = f) :
    u = equilibriumDisp K f x := by
  have hunit : IsUnit (K x).det := (Matrix.isUnit_iff_isUnit_det _).mp hK.isUnit
  rw [equilibriumDisp_apply, ← hu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit,
    Matrix.one_mulVec]

/-- When the stiffness matrix `K x` is positive definite, the discrete equilibrium system
`K x *ᵥ u = f` admits the unique solution `equilibriumDisp K f x`. -/
theorem existsUnique_displacement_of_posDef {n d : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hK : (K x).PosDef) (f : Fin d → ℝ) :
    ∃! u : Fin d → ℝ, K x *ᵥ u = f :=
  ⟨equilibriumDisp K f x, equilibriumDisp_spec hK f, fun _ hu ↦ equilibriumDisp_unique hK hu⟩

/-- Under equilibrium `K x *ᵥ u = f` and symmetry `(K x).IsSymm`, the compliance `f ⬝ᵥ u` equals
the elastic strain energy quadratic form `u ⬝ᵥ (K x *ᵥ u)`. -/
theorem compliance_eq_quadForm_of_state {n d : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    {f : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin n)} {u : Fin d → ℝ}
    (hstate : K x *ᵥ u = f) (hSymm : (K x).IsSymm) :
    compliance f u = u ⬝ᵥ (K x *ᵥ u) := by
  rw [compliance_apply, ← hstate, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hSymm.eq,
    ← Matrix.dotProduct_mulVec, dotProduct_comm]

/-- For a positive-semidefinite stiffness matrix `K x`, any equilibrium displacement satisfies
`0 ≤ compliance f u`. -/
theorem compliance_nonneg_of_posSemidef {n d : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    {f : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin n)} {u : Fin d → ℝ}
    (hK : (K x).PosSemidef) (hstate : K x *ᵥ u = f) :
    0 ≤ compliance f u := by
  rw [compliance_eq_quadForm_of_state hstate hK.isHermitian]
  simpa using hK.dotProduct_mulVec_nonneg u

/-- For a positive-definite stiffness matrix `K x` and nonzero load `f ≠ 0`, any equilibrium
displacement satisfies strict positivity `0 < compliance f u`. -/
theorem compliance_pos_of_posDef {n d : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    {f : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin n)} {u : Fin d → ℝ}
    (hK : (K x).PosDef) (hstate : K x *ᵥ u = f) (hf : f ≠ 0) :
    0 < compliance f u := by
  have hu : u ≠ 0 := fun h0 ↦ hf (by rw [← hstate, h0, Matrix.mulVec_zero])
  rw [compliance_eq_quadForm_of_state hstate hK.isHermitian]
  simpa using hK.dotProduct_mulVec_pos hu

/-- Every deflated feasible design `(x, u, y)` satisfies undeflated feasibility and lies strictly
outside the closed ball of radius `r` around each prior design `xs j` (and with `0 ≤ r`, differs
from each `xs j`). -/
theorem isDeflatedTopOptFeasible_dist_gt {n d k : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ} {f : Fin d → ℝ}
    {vMax r p : ℝ} (hr : 0 ≤ r) {xs : Fin k → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {u : Fin d → ℝ} {y : ℝ}
    (hfeas : IsDeflatedTopOptFeasible K f vMax r p xs x u y) :
    IsTopOptFeasible K f vMax x u ∧ ∀ j, r < ‖x - xs j‖ ∧ x ≠ xs j := by
  rw [isDeflatedTopOptFeasible_iff] at hfeas
  have hall := ((sumHyperballDeflationExt_le_coe_iff r p y xs x).mp hfeas.2).1
  refine ⟨hfeas.1, fun j ↦ ⟨hall j, ?_⟩⟩
  have hpos : 0 < ‖x - xs j‖ := lt_of_le_of_lt hr (hall j)
  exact sub_ne_zero.mp (norm_pos_iff.mp hpos)

/-- For `p > 0` and `y > 0`, deflated feasibility enforces the explicit minimum Euclidean distance
bound `r + y ^ (-p⁻¹) ≤ ‖x - xs j‖` against every prior design `xs j`. -/
theorem isDeflatedTopOptFeasible_dist_ge {n d k : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ} {f : Fin d → ℝ}
    {vMax r p : ℝ} (hp : 0 < p) {xs : Fin k → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {u : Fin d → ℝ} {y : ℝ} (hy : 0 < y)
    (hfeas : IsDeflatedTopOptFeasible K f vMax r p xs x u y) :
    ∀ j, r + y ^ (-p⁻¹) ≤ ‖x - xs j‖ := by
  intro j
  rw [isDeflatedTopOptFeasible_iff] at hfeas
  have hj : hyperballDeflationExt r p (xs j) x ≤ (y : EReal) := by
    have hle : hyperballDeflationExt r p (xs j) x ≤ sumHyperballDeflationExt r p xs x := by
      rw [sumHyperballDeflationExt_apply]
      exact Finset.single_le_sum (fun i _ ↦ zero_le_hyperballDeflationExt r p (xs i) x)
        (Finset.mem_univ j)
    exact hle.trans hfeas.2
  exact (hyperballDeflationExt_le_iff_dist_ge hp hy (xs j) x).mp hj

/-! ### 2. Nonlinear Program Formulations and KKT/LICQ Transfer -/

/-- Design-space `NonlinearProgram` encoding of volume-constrained compliance minimization with
displacement map `uFun : EuclideanSpace ℝ (Fin n) → Fin d → ℝ`, equality constraint
`(K x *ᵥ uFun x) i - f i = 0`, upper/lower box bounds `1 - x j ≥ 0` and `x j ≥ 0`, and volume
constraint `vMax - (∑ j, x j) / (n : ℝ) ≥ 0`. -/
def topOptNLP {n d : ℕ} (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (uFun : EuclideanSpace ℝ (Fin n) → Fin d → ℝ) (f : Fin d → ℝ) (vMax : ℝ) :
    NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin d) ((Fin n ⊕ Fin n) ⊕ Unit) where
  obj x := compliance f (uFun x)
  eqCon i x := (K x *ᵥ uFun x) i - f i
  ineqCon :=
    Sum.elim (Sum.elim (fun j x ↦ 1 - x j) (fun j x ↦ x j))
      (fun _ x ↦ vMax - (∑ j, x j) / (n : ℝ))

/-- Definitional unfolding of `topOptNLP`. -/
theorem topOptNLP_def {n d : ℕ} (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (uFun : EuclideanSpace ℝ (Fin n) → Fin d → ℝ) (f : Fin d → ℝ) (vMax : ℝ) :
    topOptNLP K uFun f vMax =
      { obj := fun x ↦ compliance f (uFun x)
        eqCon := fun i x ↦ (K x *ᵥ uFun x) i - f i
        ineqCon := Sum.elim (Sum.elim (fun j x ↦ 1 - x j) (fun j x ↦ x j))
          (fun _ x ↦ vMax - (∑ j, x j) / (n : ℝ)) } := by rfl

@[simp, grind =] theorem topOptNLP_obj {n d : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (uFun : EuclideanSpace ℝ (Fin n) → Fin d → ℝ) (f : Fin d → ℝ) (vMax : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (topOptNLP K uFun f vMax).obj x = compliance f (uFun x) := by rfl

@[simp, grind =] theorem topOptNLP_eqCon {n d : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (uFun : EuclideanSpace ℝ (Fin n) → Fin d → ℝ) (f : Fin d → ℝ) (vMax : ℝ)
    (i : Fin d) (x : EuclideanSpace ℝ (Fin n)) :
    (topOptNLP K uFun f vMax).eqCon i x = (K x *ᵥ uFun x) i - f i := by rfl

@[simp, grind =] theorem topOptNLP_ineqCon_upper {n d : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (uFun : EuclideanSpace ℝ (Fin n) → Fin d → ℝ) (f : Fin d → ℝ) (vMax : ℝ)
    (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    (topOptNLP K uFun f vMax).ineqCon (Sum.inl (Sum.inl j)) x = 1 - x j := by rfl

@[simp, grind =] theorem topOptNLP_ineqCon_lower {n d : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (uFun : EuclideanSpace ℝ (Fin n) → Fin d → ℝ) (f : Fin d → ℝ) (vMax : ℝ)
    (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    (topOptNLP K uFun f vMax).ineqCon (Sum.inl (Sum.inr j)) x = x j := by rfl

@[simp, grind =] theorem topOptNLP_ineqCon_vol {n d : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (uFun : EuclideanSpace ℝ (Fin n) → Fin d → ℝ) (f : Fin d → ℝ) (vMax : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (topOptNLP K uFun f vMax).ineqCon (Sum.inr ()) x = vMax - (∑ j, x j) / (n : ℝ) := by rfl

/-- Feasibility of `x` in `topOptNLP K uFun f vMax` is equivalent to
`IsTopOptFeasible K f vMax x (uFun x)`. -/
@[grind =] theorem isFeasible_topOptNLP_iff {n d : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (uFun : EuclideanSpace ℝ (Fin n) → Fin d → ℝ) (f : Fin d → ℝ) (vMax : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (topOptNLP K uFun f vMax).IsFeasible x ↔ IsTopOptFeasible K f vMax x (uFun x) := by
  rw [(topOptNLP K uFun f vMax).isFeasible_iff, isTopOptFeasible_iff]
  constructor
  · rintro ⟨heq, hineq⟩
    refine ⟨funext fun i ↦ sub_eq_zero.mp (heq i), sub_nonneg.mp (hineq (Sum.inr ())),
      fun j ↦ ⟨hineq (Sum.inl (Sum.inr j)), sub_nonneg.mp (hineq (Sum.inl (Sum.inl j)))⟩⟩
  · rintro ⟨heq, hvol, hbox⟩
    refine ⟨fun i ↦ sub_eq_zero.mpr (congrFun heq i), ?_⟩
    rintro ((j | j) | ⟨⟩)
    · exact sub_nonneg.mpr (hbox j).2
    · exact (hbox j).1
    · exact sub_nonneg.mpr hvol

/-- Every inequality constraint of `topOptNLP` is globally smooth. -/
theorem contDiff_topOptNLP_ineqCon {n d : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (uFun : EuclideanSpace ℝ (Fin n) → Fin d → ℝ) (f : Fin d → ℝ) (vMax : ℝ)
    (j : (Fin n ⊕ Fin n) ⊕ Unit) :
    ContDiff ℝ ⊤ ((topOptNLP K uFun f vMax).ineqCon j) := by
  rcases j with (i | i) | ⟨⟩
  · exact contDiff_const.sub (contDiff_piLp_apply (p := 2))
  · exact contDiff_piLp_apply (p := 2)
  · exact contDiff_const.sub
      ((ContDiff.sum fun i _ ↦ contDiff_piLp_apply (p := 2) (i := i)).div_const (n : ℝ))

private lemma differentiableAt_topOptNLP_ineqCon {n d : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (uFun : EuclideanSpace ℝ (Fin n) → Fin d → ℝ) (f : Fin d → ℝ) (vMax : ℝ)
    (j : (Fin n ⊕ Fin n) ⊕ Unit) (x : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ ((topOptNLP K uFun f vMax).ineqCon j) x :=
  (contDiff_topOptNLP_ineqCon K uFun f vMax j).contDiffAt.differentiableAt (by simp)

/-- Hyper-ball slack-deflated topology optimization nonlinear program constructed from `topOptNLP`
and `sumHyperballDeflation r p xs` via `deflateVarNLP`. -/
def deflatedTopOptNLP {n d k : ℕ} (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (uFun : EuclideanSpace ℝ (Fin n) → Fin d → ℝ) (f : Fin d → ℝ) (vMax r p : ℝ)
    (xs : Fin k → EuclideanSpace ℝ (Fin n)) :
    NonlinearProgram (EuclideanSpace ℝ (Fin n) × ℝ) (Fin d)
      (((Fin n ⊕ Fin n) ⊕ Unit) ⊕ Unit) :=
  deflateVarNLP (topOptNLP K uFun f vMax) (sumHyperballDeflation r p xs)

/-- Definitional unfolding of `deflatedTopOptNLP`. -/
theorem deflatedTopOptNLP_def {n d k : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (uFun : EuclideanSpace ℝ (Fin n) → Fin d → ℝ) (f : Fin d → ℝ) (vMax r p : ℝ)
    (xs : Fin k → EuclideanSpace ℝ (Fin n)) :
    deflatedTopOptNLP K uFun f vMax r p xs =
      deflateVarNLP (topOptNLP K uFun f vMax) (sumHyperballDeflation r p xs) := by rfl

@[simp, grind =] theorem deflatedTopOptNLP_obj {n d k : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (uFun : EuclideanSpace ℝ (Fin n) → Fin d → ℝ) (f : Fin d → ℝ) (vMax r p : ℝ)
    (xs : Fin k → EuclideanSpace ℝ (Fin n)) (q : EuclideanSpace ℝ (Fin n) × ℝ) :
    (deflatedTopOptNLP K uFun f vMax r p xs).obj q = compliance f (uFun q.1) := by
  rw [deflatedTopOptNLP_def, deflateVarNLP_obj, topOptNLP_obj]

@[simp, grind =] theorem deflatedTopOptNLP_eqCon {n d k : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (uFun : EuclideanSpace ℝ (Fin n) → Fin d → ℝ) (f : Fin d → ℝ) (vMax r p : ℝ)
    (xs : Fin k → EuclideanSpace ℝ (Fin n)) (i : Fin d) (q : EuclideanSpace ℝ (Fin n) × ℝ) :
    (deflatedTopOptNLP K uFun f vMax r p xs).eqCon i q = (K q.1 *ᵥ uFun q.1) i - f i := by
  rw [deflatedTopOptNLP_def, deflateVarNLP_eqCon, topOptNLP_eqCon]

@[simp, grind =] theorem deflatedTopOptNLP_ineqCon_inl {n d k : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (uFun : EuclideanSpace ℝ (Fin n) → Fin d → ℝ) (f : Fin d → ℝ) (vMax r p : ℝ)
    (xs : Fin k → EuclideanSpace ℝ (Fin n)) (j : (Fin n ⊕ Fin n) ⊕ Unit)
    (q : EuclideanSpace ℝ (Fin n) × ℝ) :
    (deflatedTopOptNLP K uFun f vMax r p xs).ineqCon (Sum.inl j) q =
      (topOptNLP K uFun f vMax).ineqCon j q.1 := by
  rw [deflatedTopOptNLP_def, deflateVarNLP_ineqCon_inl]

@[simp, grind =] theorem deflatedTopOptNLP_ineqCon_inr {n d k : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (uFun : EuclideanSpace ℝ (Fin n) → Fin d → ℝ) (f : Fin d → ℝ) (vMax r p : ℝ)
    (xs : Fin k → EuclideanSpace ℝ (Fin n)) (q : EuclideanSpace ℝ (Fin n) × ℝ) :
    (deflatedTopOptNLP K uFun f vMax r p xs).ineqCon (Sum.inr ()) q =
      q.2 - sumHyperballDeflation r p xs q.1 := by
  rw [deflatedTopOptNLP_def, deflateVarNLP_ineqCon_inr]

/-- Feasibility of `(x, y)` in `deflatedTopOptNLP` is equivalent to `IsTopOptFeasible` together
with the real-valued sum bound `sumHyperballDeflation r p xs x ≤ y`. -/
@[grind =] theorem isFeasible_deflatedTopOptNLP_iff {n d k : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (uFun : EuclideanSpace ℝ (Fin n) → Fin d → ℝ) (f : Fin d → ℝ) (vMax r p : ℝ)
    (xs : Fin k → EuclideanSpace ℝ (Fin n)) (q : EuclideanSpace ℝ (Fin n) × ℝ) :
    (deflatedTopOptNLP K uFun f vMax r p xs).IsFeasible q ↔
      IsTopOptFeasible K f vMax q.1 (uFun q.1) ∧ sumHyperballDeflation r p xs q.1 ≤ q.2 := by
  rw [deflatedTopOptNLP_def, isFeasible_deflateVarNLP_iff, isFeasible_topOptNLP_iff]

private lemma isOpen_exterior_hyperball {n k : ℕ} (r : ℝ)
    (xs : Fin k → EuclideanSpace ℝ (Fin n)) :
    IsOpen {z : EuclideanSpace ℝ (Fin n) | ∀ j, r < ‖z - xs j‖} := by
  have heq : {z : EuclideanSpace ℝ (Fin n) | ∀ j, r < ‖z - xs j‖} =
      ⋂ j, {z : EuclideanSpace ℝ (Fin n) | r < ‖z - xs j‖} := by
    ext z; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))

private lemma differentiableAt_sumHyperballDeflation {n k : ℕ} {r : ℝ} (hr : 0 ≤ r) (p : ℝ)
    {xs : Fin k → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ j, r < ‖x - xs j‖) :
    DifferentiableAt ℝ (sumHyperballDeflation r p xs) x :=
  ((contDiffOn_sumHyperballDeflation hr p xs).contDiffAt
    ((isOpen_exterior_hyperball r xs).mem_nhds hx)).differentiableAt (by simp)

/-- On the exterior `∀ j, r < ‖x - xs j‖` (with `0 ≤ r`), LICQ for `deflatedTopOptNLP` at `(x, y)`
is equivalent to LICQ for the undeflated `topOptNLP` at `x`. -/
theorem hasLICQ_deflatedTopOptNLP_iff {n d k : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    {uFun : EuclideanSpace ℝ (Fin n) → Fin d → ℝ} {f : Fin d → ℝ} {vMax r p : ℝ}
    (hr : 0 ≤ r) {xs : Fin k → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (y : ℝ)
    (hEq : ∀ i, DifferentiableAt ℝ ((topOptNLP K uFun f vMax).eqCon i) x)
    (hx : ∀ j, r < ‖x - xs j‖) :
    (deflatedTopOptNLP K uFun f vMax r p xs).HasLICQ (x, y) ↔
      (topOptNLP K uFun f vMax).HasLICQ x := by
  rw [deflatedTopOptNLP_def]
  exact hasLICQ_deflateVarNLP_iff hEq
    (fun j ↦ differentiableAt_topOptNLP_ineqCon K uFun f vMax j x)
    (differentiableAt_sumHyperballDeflation hr p hx)

/-- KKT projection and design separation for `deflatedTopOptNLP` (without requiring LICQ): any KKT
point `(x, y)` with `0 ≤ r` and `sumHyperballDeflationExt r p xs x ≤ (y : EReal)` has vanishing
deflation multiplier, projects to a KKT point of `topOptNLP`, and satisfies `r < ‖x - xs j‖` and
`x ≠ xs j` for every `j`. -/
theorem isKKTPoint_of_isKKTPoint_deflatedTopOptNLP {n d k : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    {uFun : EuclideanSpace ℝ (Fin n) → Fin d → ℝ} {f : Fin d → ℝ} {vMax r p : ℝ}
    (hr : 0 ≤ r) {xs : Fin k → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {y : ℝ}
    {μ : Fin d → ℝ} {lam : ((Fin n ⊕ Fin n) ⊕ Unit) ⊕ Unit → ℝ}
    (hkkt : (deflatedTopOptNLP K uFun f vMax r p xs).IsKKTPoint (x, y) μ lam)
    (hObj : DifferentiableAt ℝ (topOptNLP K uFun f vMax).obj x)
    (hEq : ∀ i, DifferentiableAt ℝ ((topOptNLP K uFun f vMax).eqCon i) x)
    (hext : sumHyperballDeflationExt r p xs x ≤ (y : EReal)) :
    lam (Sum.inr ()) = 0 ∧
      (topOptNLP K uFun f vMax).IsKKTPoint x μ (fun j ↦ lam (Sum.inl j)) ∧
      IsDeflatedTopOptFeasible K f vMax r p xs x (uFun x) y ∧
      ∀ j, r < ‖x - xs j‖ ∧ x ≠ xs j := by
  have hx : ∀ j, r < ‖x - xs j‖ := ((sumHyperballDeflationExt_le_coe_iff r p y xs x).mp hext).1
  rw [deflatedTopOptNLP_def] at hkkt
  rcases isKKTPoint_of_isKKTPoint_deflateVarNLP hkkt hObj hEq
    (fun j ↦ differentiableAt_topOptNLP_ineqCon K uFun f vMax j x)
    (differentiableAt_sumHyperballDeflation hr p hx) with ⟨hη, hkkt_undefl⟩
  have hfeas_top : IsTopOptFeasible K f vMax x (uFun x) :=
    (isFeasible_topOptNLP_iff K uFun f vMax x).mp
      (((topOptNLP K uFun f vMax).isKKTPoint_iff x μ _).mp hkkt_undefl).1
  have hfeas_defl : IsDeflatedTopOptFeasible K f vMax r p xs x (uFun x) y := ⟨hfeas_top, hext⟩
  exact ⟨hη, hkkt_undefl, hfeas_defl, (isDeflatedTopOptFeasible_dist_gt hr hfeas_defl).2⟩

/-- **KKT and LICQ transfer for `deflatedTopOptNLP`**: any regular KKT point `(x, y)` (`0 ≤ r`,
`0 < n`) satisfying `sumHyperballDeflationExt r p xs x ≤ (y : EReal)` has vanishing deflation
multiplier, projects to a regular (`HasLICQ` + `IsKKTPoint`) point of the undeflated `topOptNLP`
with `∑ i, x i ≤ vMax * (n : ℝ)`, and satisfies `∀ j, r < ‖x - xs j‖ ∧ x ≠ xs j`. -/
theorem kkt_deflatedTopOptNLP_transfer {n d k : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    {uFun : EuclideanSpace ℝ (Fin n) → Fin d → ℝ} {f : Fin d → ℝ} {vMax r p : ℝ}
    (hr : 0 ≤ r) (hn : 0 < n) {xs : Fin k → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {y : ℝ}
    {μ : Fin d → ℝ} {lam : ((Fin n ⊕ Fin n) ⊕ Unit) ⊕ Unit → ℝ}
    (hlicq : (deflatedTopOptNLP K uFun f vMax r p xs).HasLICQ (x, y))
    (hkkt : (deflatedTopOptNLP K uFun f vMax r p xs).IsKKTPoint (x, y) μ lam)
    (hObj : DifferentiableAt ℝ (topOptNLP K uFun f vMax).obj x)
    (hEq : ∀ i, DifferentiableAt ℝ ((topOptNLP K uFun f vMax).eqCon i) x)
    (hext : sumHyperballDeflationExt r p xs x ≤ (y : EReal)) :
    lam (Sum.inr ()) = 0 ∧
      (topOptNLP K uFun f vMax).HasLICQ x ∧
      (topOptNLP K uFun f vMax).IsKKTPoint x μ (fun j ↦ lam (Sum.inl j)) ∧
      ∑ i, x i ≤ vMax * (n : ℝ) ∧
      ∀ j, r < ‖x - xs j‖ ∧ x ≠ xs j := by
  rcases isKKTPoint_of_isKKTPoint_deflatedTopOptNLP hr hkkt hObj hEq hext with
    ⟨hη, hkkt_u, hfeas_d, hdist⟩
  rw [deflatedTopOptNLP_def] at hlicq
  have hlicq_u : (topOptNLP K uFun f vMax).HasLICQ x :=
    hasLICQ_of_hasLICQ_deflateVarNLP hlicq hEq
      (fun j ↦ differentiableAt_topOptNLP_ineqCon K uFun f vMax j x)
  have hsum : ∑ i, x i ≤ vMax * (n : ℝ) :=
    (vMax_nonneg_of_isTopOptFeasible hn hfeas_d.1).2.2.1
  exact ⟨hη, hlicq_u, hkkt_u, hsum, hdist⟩

/-- Quantitative minimum Euclidean distance separation `r + y ^ (-p⁻¹) ≤ ‖x - xs j‖` at any KKT
point of `deflatedTopOptNLP` with `0 < p`, `0 < y`, and finite extended-real deflation sum. -/
theorem kkt_deflatedTopOptNLP_dist_ge {n d k : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    {uFun : EuclideanSpace ℝ (Fin n) → Fin d → ℝ} {f : Fin d → ℝ} {vMax r p : ℝ}
    (hp : 0 < p) {xs : Fin k → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {y : ℝ} (hy : 0 < y)
    {μ : Fin d → ℝ} {lam : ((Fin n ⊕ Fin n) ⊕ Unit) ⊕ Unit → ℝ}
    (hkkt : (deflatedTopOptNLP K uFun f vMax r p xs).IsKKTPoint (x, y) μ lam)
    (hext : sumHyperballDeflationExt r p xs x ≤ (y : EReal)) :
    ∀ j, r + y ^ (-p⁻¹) ≤ ‖x - xs j‖ := by
  have hfeas :=
    ((isFeasible_deflatedTopOptNLP_iff K uFun f vMax r p xs (x, y)).mp
      (((deflatedTopOptNLP K uFun f vMax r p xs).isKKTPoint_iff (x, y) μ lam).mp hkkt).1).1
  exact isDeflatedTopOptFeasible_dist_ge hp hy ⟨hfeas, hext⟩

/-- Full-space Simultaneous Analysis and Design (SAND) `NonlinearProgram` over joint design-state
pairs `(x, u) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)` with objective
`compliance f u.ofLp`, PDE equilibrium `K x *ᵥ u.ofLp = f`, box bounds `0 ≤ x_j ≤ 1`, and volume
cap `(∑ j, x j) / (n : ℝ) ≤ vMax`. -/
def fullTopOptNLP {n d : ℕ} (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (f : Fin d → ℝ) (vMax : ℝ) :
    NonlinearProgram (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))
      (Fin d) ((Fin n ⊕ Fin n) ⊕ Unit) where
  obj xu := compliance f xu.2.ofLp
  eqCon i xu := (K xu.1 *ᵥ xu.2.ofLp) i - f i
  ineqCon :=
    Sum.elim (Sum.elim (fun j xu ↦ 1 - xu.1 j) (fun j xu ↦ xu.1 j))
      (fun _ xu ↦ vMax - (∑ j, xu.1 j) / (n : ℝ))

/-- Definitional unfolding of `fullTopOptNLP`. -/
theorem fullTopOptNLP_def {n d : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ) (vMax : ℝ) :
    fullTopOptNLP K f vMax =
      { obj := fun xu ↦ compliance f xu.2.ofLp
        eqCon := fun i xu ↦ (K xu.1 *ᵥ xu.2.ofLp) i - f i
        ineqCon := Sum.elim (Sum.elim (fun j xu ↦ 1 - xu.1 j) (fun j xu ↦ xu.1 j))
          (fun _ xu ↦ vMax - (∑ j, xu.1 j) / (n : ℝ)) } := by rfl

@[simp, grind =] theorem fullTopOptNLP_obj {n d : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ) (vMax : ℝ)
    (xu : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :
    (fullTopOptNLP K f vMax).obj xu = compliance f xu.2.ofLp := by rfl

@[simp, grind =] theorem fullTopOptNLP_eqCon {n d : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ) (vMax : ℝ)
    (i : Fin d) (xu : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :
    (fullTopOptNLP K f vMax).eqCon i xu = (K xu.1 *ᵥ xu.2.ofLp) i - f i := by rfl

@[simp, grind =] theorem fullTopOptNLP_ineqCon_upper {n d : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ) (vMax : ℝ)
    (j : Fin n) (xu : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :
    (fullTopOptNLP K f vMax).ineqCon (Sum.inl (Sum.inl j)) xu = 1 - xu.1 j := by rfl

@[simp, grind =] theorem fullTopOptNLP_ineqCon_lower {n d : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ) (vMax : ℝ)
    (j : Fin n) (xu : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :
    (fullTopOptNLP K f vMax).ineqCon (Sum.inl (Sum.inr j)) xu = xu.1 j := by rfl

@[simp, grind =] theorem fullTopOptNLP_ineqCon_vol {n d : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ) (vMax : ℝ)
    (xu : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :
    (fullTopOptNLP K f vMax).ineqCon (Sum.inr ()) xu = vMax - (∑ j, xu.1 j) / (n : ℝ) := by rfl

/-- Feasibility of `(x, u)` in `fullTopOptNLP K f vMax` is equivalent to
`IsTopOptFeasible K f vMax x u.ofLp`. -/
@[grind =] theorem isFeasible_fullTopOptNLP_iff {n d : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ) (vMax : ℝ)
    (xu : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :
    (fullTopOptNLP K f vMax).IsFeasible xu ↔ IsTopOptFeasible K f vMax xu.1 xu.2.ofLp := by
  rw [(fullTopOptNLP K f vMax).isFeasible_iff, isTopOptFeasible_iff]
  constructor
  · rintro ⟨heq, hineq⟩
    refine ⟨funext fun i ↦ sub_eq_zero.mp (heq i), sub_nonneg.mp (hineq (Sum.inr ())),
      fun j ↦ ⟨hineq (Sum.inl (Sum.inr j)), sub_nonneg.mp (hineq (Sum.inl (Sum.inl j)))⟩⟩
  · rintro ⟨heq, hvol, hbox⟩
    refine ⟨fun i ↦ sub_eq_zero.mpr (congrFun heq i), ?_⟩
    rintro ((j | j) | ⟨⟩)
    · exact sub_nonneg.mpr (hbox j).2
    · exact (hbox j).1
    · exact sub_nonneg.mpr hvol

/-- Slack-deflated full-space topology optimization nonlinear program adjoining `y : ℝ` and the
design-space hyper-ball sum `sumHyperballDeflation r p xs xu.1 ≤ y`. -/
def deflatedFullTopOptNLP {n d k : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ)
    (vMax r p : ℝ) (xs : Fin k → EuclideanSpace ℝ (Fin n)) :
    NonlinearProgram ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) × ℝ)
      (Fin d) (((Fin n ⊕ Fin n) ⊕ Unit) ⊕ Unit) :=
  deflateVarNLP (fullTopOptNLP K f vMax) (fun xu ↦ sumHyperballDeflation r p xs xu.1)

/-- Definitional unfolding of `deflatedFullTopOptNLP`. -/
theorem deflatedFullTopOptNLP_def {n d k : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ)
    (vMax r p : ℝ) (xs : Fin k → EuclideanSpace ℝ (Fin n)) :
    deflatedFullTopOptNLP K f vMax r p xs =
      deflateVarNLP (fullTopOptNLP K f vMax) (fun xu ↦ sumHyperballDeflation r p xs xu.1) := by rfl

@[simp, grind =] theorem deflatedFullTopOptNLP_obj {n d k : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ)
    (vMax r p : ℝ) (xs : Fin k → EuclideanSpace ℝ (Fin n))
    (q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) × ℝ) :
    (deflatedFullTopOptNLP K f vMax r p xs).obj q = compliance f q.1.2.ofLp := by
  rw [deflatedFullTopOptNLP_def, deflateVarNLP_obj, fullTopOptNLP_obj]

@[simp, grind =] theorem deflatedFullTopOptNLP_eqCon {n d k : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ)
    (vMax r p : ℝ) (xs : Fin k → EuclideanSpace ℝ (Fin n)) (i : Fin d)
    (q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) × ℝ) :
    (deflatedFullTopOptNLP K f vMax r p xs).eqCon i q = (K q.1.1 *ᵥ q.1.2.ofLp) i - f i := by
  rw [deflatedFullTopOptNLP_def, deflateVarNLP_eqCon, fullTopOptNLP_eqCon]

@[simp, grind =] theorem deflatedFullTopOptNLP_ineqCon_inl {n d k : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ)
    (vMax r p : ℝ) (xs : Fin k → EuclideanSpace ℝ (Fin n))
    (j : (Fin n ⊕ Fin n) ⊕ Unit)
    (q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) × ℝ) :
    (deflatedFullTopOptNLP K f vMax r p xs).ineqCon (Sum.inl j) q =
      (fullTopOptNLP K f vMax).ineqCon j q.1 := by
  rw [deflatedFullTopOptNLP_def, deflateVarNLP_ineqCon_inl]

@[simp, grind =] theorem deflatedFullTopOptNLP_ineqCon_inr {n d k : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ)
    (vMax r p : ℝ) (xs : Fin k → EuclideanSpace ℝ (Fin n))
    (q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) × ℝ) :
    (deflatedFullTopOptNLP K f vMax r p xs).ineqCon (Sum.inr ()) q =
      q.2 - sumHyperballDeflation r p xs q.1.1 := by
  rw [deflatedFullTopOptNLP_def, deflateVarNLP_ineqCon_inr]

/-- Feasibility of `((x, u), y)` in `deflatedFullTopOptNLP` is equivalent to `IsTopOptFeasible`
together with `sumHyperballDeflation r p xs x ≤ y`. -/
@[grind =] theorem isFeasible_deflatedFullTopOptNLP_iff {n d k : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ)
    (vMax r p : ℝ) (xs : Fin k → EuclideanSpace ℝ (Fin n))
    (q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) × ℝ) :
    (deflatedFullTopOptNLP K f vMax r p xs).IsFeasible q ↔
      IsTopOptFeasible K f vMax q.1.1 q.1.2.ofLp ∧ sumHyperballDeflation r p xs q.1.1 ≤ q.2 := by
  rw [deflatedFullTopOptNLP_def, isFeasible_deflateVarNLP_iff, isFeasible_fullTopOptNLP_iff]

private lemma differentiableAt_fullTopOptNLP_obj {n d : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ) (vMax : ℝ)
    (xu : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fullTopOptNLP K f vMax).obj xu := by
  have hcd : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) ↦
      ∑ i, f i * q.2 i) :=
    ContDiff.sum fun i _ ↦
      contDiff_const.mul ((contDiff_piLp_apply (p := 2)).comp contDiff_snd)
  have hfun : (fullTopOptNLP K f vMax).obj = fun q ↦ ∑ i, f i * q.2 i := by
    ext q; simp [dotProduct]
  rw [hfun]
  exact hcd.contDiffAt.differentiableAt (by simp)

private lemma differentiableAt_fullTopOptNLP_ineqCon {n d : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ) (vMax : ℝ)
    (j : (Fin n ⊕ Fin n) ⊕ Unit)
    (xu : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ ((fullTopOptNLP K f vMax).ineqCon j) xu := by
  have hcomp : (fullTopOptNLP K f vMax).ineqCon j =
      fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) ↦
        (topOptNLP K (fun _ ↦ 0) f vMax).ineqCon j q.1 := by
    rcases j with (i | i) | ⟨⟩ <;> rfl
  rw [hcomp]
  exact ((contDiff_topOptNLP_ineqCon K (fun _ ↦ 0) f vMax j).comp
    contDiff_fst).contDiffAt.differentiableAt (by simp)

/-- **KKT and LICQ transfer for `deflatedFullTopOptNLP`**: any regular KKT point `((x, u), y)`
(`0 ≤ r`, `0 < n`) with `sumHyperballDeflationExt r p xs x ≤ (y : EReal)` has vanishing deflation
multiplier, projects to a regular (`HasLICQ` + `IsKKTPoint`) point of `fullTopOptNLP`, and
satisfies `∀ j, r < ‖x - xs j‖ ∧ x ≠ xs j`. -/
theorem kkt_deflatedFullTopOptNLP_transfer {n d k : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ} {f : Fin d → ℝ}
    {vMax r p : ℝ} (hr : 0 ≤ r) (hn : 0 < n) {xs : Fin k → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin d)} {y : ℝ}
    {μ : Fin d → ℝ} {lam : ((Fin n ⊕ Fin n) ⊕ Unit) ⊕ Unit → ℝ}
    (hlicq : (deflatedFullTopOptNLP K f vMax r p xs).HasLICQ ((x, u), y))
    (hkkt : (deflatedFullTopOptNLP K f vMax r p xs).IsKKTPoint ((x, u), y) μ lam)
    (hEq : ∀ i, DifferentiableAt ℝ ((fullTopOptNLP K f vMax).eqCon i) (x, u))
    (hext : sumHyperballDeflationExt r p xs x ≤ (y : EReal)) :
    lam (Sum.inr ()) = 0 ∧
      (fullTopOptNLP K f vMax).HasLICQ (x, u) ∧
      (fullTopOptNLP K f vMax).IsKKTPoint (x, u) μ (fun j ↦ lam (Sum.inl j)) ∧
      ∑ i, x i ≤ vMax * (n : ℝ) ∧
      ∀ j, r < ‖x - xs j‖ ∧ x ≠ xs j := by
  have hx : ∀ j, r < ‖x - xs j‖ := ((sumHyperballDeflationExt_le_coe_iff r p y xs x).mp hext).1
  have hm_diff : DifferentiableAt ℝ
      (fun xu : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) ↦
        sumHyperballDeflation r p xs xu.1) (x, u) :=
    (differentiableAt_sumHyperballDeflation hr p hx).comp (x, u) differentiableAt_fst
  rw [deflatedFullTopOptNLP_def] at hkkt hlicq
  rcases isKKTPoint_of_isKKTPoint_deflateVarNLP hkkt
    (differentiableAt_fullTopOptNLP_obj K f vMax (x, u)) hEq
    (fun j ↦ differentiableAt_fullTopOptNLP_ineqCon K f vMax j (x, u)) hm_diff
    with ⟨hη, hkkt_u⟩
  have hlicq_u : (fullTopOptNLP K f vMax).HasLICQ (x, u) :=
    hasLICQ_of_hasLICQ_deflateVarNLP hlicq hEq
      (fun j ↦ differentiableAt_fullTopOptNLP_ineqCon K f vMax j (x, u))
  have hfeas_top : IsTopOptFeasible K f vMax x u.ofLp :=
    (isFeasible_fullTopOptNLP_iff K f vMax (x, u)).mp
      (((fullTopOptNLP K f vMax).isKKTPoint_iff (x, u) μ _).mp hkkt_u).1
  have hfeas_defl : IsDeflatedTopOptFeasible K f vMax r p xs x u.ofLp y := ⟨hfeas_top, hext⟩
  exact ⟨hη, hlicq_u, hkkt_u, (vMax_nonneg_of_isTopOptFeasible hn hfeas_top).2.2.1,
    (isDeflatedTopOptFeasible_dist_gt hr hfeas_defl).2⟩

/-! ### 3. Concrete 2D SIMP Non-Vacuity and KKT Witness -/

private lemma simpDiag_posDef {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ i : Fin 2, 0 < 1 + (x i) ^ 3) :
    (Matrix.diagonal fun i : Fin 2 ↦ 1 + (x i) ^ 3).PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ by simp))
    fun v hv ↦ by
      have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h0
        push Not at h0
        exact hv (funext fun i ↦ by fin_cases i <;> [exact h0.1; exact h0.2])
      have hdot : star v ⬝ᵥ ((Matrix.diagonal fun i : Fin 2 ↦ 1 + (x i) ^ 3) *ᵥ v) =
          (1 + (x 0) ^ 3) * (v 0) ^ 2 + (1 + (x 1) ^ 3) * (v 1) ^ 2 := by
        simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
        ring
      rw [hdot]
      rcases hv_ne with h0 | h1
      · exact add_pos_of_pos_of_nonneg
          (mul_pos (hx 0) (sq_pos_of_ne_zero h0))
          (mul_nonneg (hx 1).le (sq_nonneg _))
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (hx 0).le (sq_nonneg _))
          (mul_pos (hx 1) (sq_pos_of_ne_zero h1))

/-- Concrete non-degenerate 2D SIMP topology-optimization witness (`n = 2, d = 2`):
stiffness `K(x) = diag(1 + x₀³, 1 + x₁³)`, load `f = ![1, 1]`, prior design `xs = ![(1, 0)]`,
deflated design `x₂ = (0, 1)`, equilibrium displacement `u₂ = ![1, 1 / 2]`, and slack `y = 100`.
Verifies positive definiteness, `equilibriumDisp K f x₂ = u₂`, `IsDeflatedTopOptFeasible`,
`compliance f u₂ = 3 / 2 > 0`, `x₂ ≠ xs 0`, KKT optimality of `(x₂, 100)` in
`deflatedTopOptNLP K (equilibriumDisp K f) f (1 / 2) (1 / 2) 4 xs`, and regular (`HasLICQ` +
`IsKKTPoint`) KKT optimality of `((x₂, WithLp.toLp 2 u₂), 100)` in
`deflatedFullTopOptNLP K f (3 / 4) (1 / 2) 4 xs`. -/
theorem witness_deflatedTopOpt_fin2 :
    let K : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun x ↦ Matrix.diagonal fun i ↦ 1 + (x i) ^ 3
    let f : Fin 2 → ℝ := ![1, 1]
    let xs : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0]]
    let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let u₂ : Fin 2 → ℝ := ![1, 1 / 2]
    let lam : ((Fin 2 ⊕ Fin 2) ⊕ Unit) ⊕ Unit → ℝ :=
      fun j ↦ if j = Sum.inl (Sum.inl (Sum.inl 1)) then 3 / 4 else 0
    (K x₂).PosDef ∧
      equilibriumDisp K f x₂ = u₂ ∧
      IsDeflatedTopOptFeasible K f (1 / 2) (1 / 2) 4 xs x₂ u₂ 100 ∧
      compliance f u₂ = 3 / 2 ∧
      0 < compliance f u₂ ∧
      x₂ ≠ xs 0 ∧
      (deflatedTopOptNLP K (equilibriumDisp K f) f (1 / 2) (1 / 2) 4 xs).IsKKTPoint
        (x₂, 100) (fun _ ↦ 0) lam ∧
      (deflatedFullTopOptNLP K f (3 / 4) (1 / 2) 4 xs).HasLICQ
        ((x₂, WithLp.toLp 2 u₂), 100) ∧
      (deflatedFullTopOptNLP K f (3 / 4) (1 / 2) 4 xs).IsKKTPoint
        ((x₂, WithLp.toLp 2 u₂), 100) u₂ lam := by
  intro K f xs x₂ u₂ lam
  have hdiag_pos : ∀ i : Fin 2, 0 < 1 + (x₂ i) ^ 3 := fun i ↦ by
    fin_cases i
    · change (0 : ℝ) < 1 + (0 : ℝ) ^ 3; norm_num
    · change (0 : ℝ) < 1 + (1 : ℝ) ^ 3; norm_num
  have hK_pd : (K x₂).PosDef := simpDiag_posDef hdiag_pos
  have hstate : K x₂ *ᵥ u₂ = f := by
    ext i
    fin_cases i
    · simp [K, x₂, u₂, f, Matrix.mulVec_diagonal]
    · simp [K, x₂, u₂, f, Matrix.mulVec_diagonal]; norm_num
  have heqDisp : equilibriumDisp K f x₂ = u₂ := (equilibriumDisp_unique hK_pd hstate).symm
  have hvol : (∑ i : Fin 2, x₂ i) / ((2 : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [Fin.sum_univ_two]
    change ((0 : ℝ) + 1) / 2 ≤ 1 / 2
    norm_num
  have hbox : ∀ i : Fin 2, 0 ≤ x₂ i ∧ x₂ i ≤ 1 := fun i ↦ by
    fin_cases i
    · change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1; norm_num
    · change (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1; norm_num
  have hnorm : ‖x₂ - xs 0‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h0 : (x₂ - xs 0) 0 = -1 := by change (0 : ℝ) - 1 = -1; norm_num
    have h1 : (x₂ - xs 0) 1 = 1 := by change (1 : ℝ) - 0 = 1; norm_num
    rw [h0, h1]; norm_num
  have hy_gt : (1 / 2 : ℝ) + (100 : ℝ) ^ (-(4 : ℝ)⁻¹) ≤ ‖x₂ - xs 0‖ := by
    have h100_le : (100 : ℝ) ^ (-(4 : ℝ)⁻¹) ≤ 1 / 2 := by
      have hpos : (0 : ℝ) < 100 := by norm_num
      have hexp : -(4 : ℝ)⁻¹ = -((4 : ℝ)⁻¹) := rfl
      rw [hexp, Real.rpow_neg hpos.le, inv_le_comm₀ (Real.rpow_pos_of_pos hpos _) (by norm_num)]
      have h2_le : (2 : ℝ) ≤ (100 : ℝ) ^ (4 : ℝ)⁻¹ := by
        rw [Real.le_rpow_inv_iff_of_pos (by norm_num) hpos.le (by norm_num)]; norm_num
      linarith
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt' (by norm_num)]; norm_num
    linarith [hnorm, h100_le, hsqrt_ge]
  have hdef_le : sumHyperballDeflationExt (1 / 2) 4 xs x₂ ≤ ((100 : ℝ) : EReal) := by
    rw [sumHyperballDeflationExt_apply, Fin.sum_univ_one]
    exact (hyperballDeflationExt_le_iff_dist_ge (by norm_num) (by norm_num) (xs 0) x₂).mpr hy_gt
  have hdef_real_le : sumHyperballDeflation (1 / 2) 4 xs x₂ ≤ 100 :=
    ((sumHyperballDeflationExt_le_coe_iff (1 / 2) 4 100 xs x₂).mp hdef_le).2
  have hdist_all : ∀ j : Fin 1, (1 / 2 : ℝ) < ‖x₂ - xs j‖ :=
    ((sumHyperballDeflationExt_le_coe_iff (1 / 2) 4 100 xs x₂).mp hdef_le).1
  have hfeas : IsDeflatedTopOptFeasible K f (1 / 2) (1 / 2) 4 xs x₂ u₂ 100 :=
    ⟨⟨hstate, hvol, hbox⟩, hdef_le⟩
  have hcomp : compliance f u₂ = 3 / 2 := by
    rw [compliance_apply, dotProduct, Fin.sum_univ_two]
    change (1 : ℝ) * 1 + 1 * (1 / 2) = 3 / 2; norm_num
  have hcomp_pos : 0 < compliance f u₂ := by rw [hcomp]; norm_num
  have hne : x₂ ≠ xs 0 := (isDeflatedTopOptFeasible_dist_gt (by norm_num) hfeas).2 0 |>.2
  -- Coordinate projections on `EuclideanSpace ℝ (Fin 2)`
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  -- Local formula for `equilibriumDisp K f` around `x₂`
  have hU_mem : {z : EuclideanSpace ℝ (Fin 2) |
      0 < 1 + (z 0) ^ 3 ∧ 0 < 1 + (z 1) ^ 3} ∈ 𝓝 x₂ := by
    have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 2) |
        0 < 1 + (z 0) ^ 3 ∧ 0 < 1 + (z 1) ^ 3} :=
      (isOpen_lt continuous_const (continuous_const.add ((π₀.continuous).pow 3))).inter
        (isOpen_lt continuous_const (continuous_const.add ((π₁.continuous).pow 3)))
    exact hopen.mem_nhds ⟨hdiag_pos 0, hdiag_pos 1⟩
  have hev_disp : ∀ᶠ z in 𝓝 x₂,
      equilibriumDisp K f z = ![(1 + (z 0) ^ 3)⁻¹, (1 + (z 1) ^ 3)⁻¹] := by
    filter_upwards [hU_mem] with z hz
    have hz_pd : (K z).PosDef := simpDiag_posDef fun i ↦ by
      fin_cases i <;> [exact hz.1; exact hz.2]
    refine (equilibriumDisp_unique hz_pd ?_).symm
    ext i
    fin_cases i
    · simp [K, f, Matrix.mulVec_diagonal, mul_inv_cancel₀ hz.1.ne']
    · simp [K, f, Matrix.mulVec_diagonal, mul_inv_cancel₀ hz.2.ne']
  have hev_obj : (topOptNLP K (equilibriumDisp K f) f (1 / 2)).obj =ᶠ[𝓝 x₂]
      fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 + (z 0) ^ 3)⁻¹ + (1 + (z 1) ^ 3)⁻¹ := by
    filter_upwards [hev_disp] with z hz
    rw [topOptNLP_obj, hz, compliance_apply]
    simp [f, dotProduct, Fin.sum_univ_two]
  have hc0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 1 + (z 0) ^ 3)
      ((3 * (x₂ 0) ^ 2) • π₀) x₂ := by
    simpa [π₀, pow_succ, pow_zero, mul_comm, mul_left_comm, mul_assoc] using
      (hasFDerivAt_const (1 : ℝ) x₂).fun_add (π₀.hasFDerivAt.pow 3)
  have hc1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 1 + (z 1) ^ 3)
      ((3 * (x₂ 1) ^ 2) • π₁) x₂ := by
    simpa [π₁, pow_succ, pow_zero, mul_comm, mul_left_comm, mul_assoc] using
      (hasFDerivAt_const (1 : ℝ) x₂).fun_add (π₁.hasFDerivAt.pow 3)
  have hinv0 := (hasDerivAt_inv (hdiag_pos 0).ne').comp_hasFDerivAt x₂ hc0
  have hinv1 := (hasDerivAt_inv (hdiag_pos 1).ne').comp_hasFDerivAt x₂ hc1
  have hinv_sum : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 + (z 0) ^ 3)⁻¹ + (1 + (z 1) ^ 3)⁻¹)
      (-((1 + (x₂ 0) ^ 3) ^ 2)⁻¹ • ((3 * (x₂ 0) ^ 2) • π₀) +
        -((1 + (x₂ 1) ^ 3) ^ 2)⁻¹ • ((3 * (x₂ 1) ^ 2) • π₁)) x₂ :=
    hinv0.fun_add hinv1
  have hfderiv_obj : fderiv ℝ (topOptNLP K (equilibriumDisp K f) f (1 / 2)).obj x₂ =
      (-3 / 4 : ℝ) • π₁ := by
    rw [hev_obj.fderiv_eq, hinv_sum.fderiv]
    ext v
    have hx0 : x₂ 0 = 0 := rfl
    have hx1 : x₂ 1 = 1 := rfl
    simp [hx0, hx1]
    ring
  have hfderiv_upper1 : fderiv ℝ
      ((topOptNLP K (equilibriumDisp K f) f (1 / 2)).ineqCon (Sum.inl (Sum.inl 1))) x₂ = -π₁ := by
    have hfun : (topOptNLP K (equilibriumDisp K f) f (1 / 2)).ineqCon (Sum.inl (Sum.inl 1)) =
        fun z : EuclideanSpace ℝ (Fin 2) ↦ 1 - π₁ z := by
      ext z; simp [π₁]
    rw [hfun]
    simpa using ((hasFDerivAt_const (1 : ℝ) x₂).fun_sub π₁.hasFDerivAt).fderiv
  have hlam_nonneg : ∀ j, 0 ≤ lam j := fun j ↦ by
    dsimp [lam]; split_ifs <;> norm_num
  have hkkt_top : (deflatedTopOptNLP K (equilibriumDisp K f) f (1 / 2) (1 / 2) 4 xs).IsKKTPoint
      (x₂, 100) (fun _ ↦ 0) lam := by
    rw [(deflatedTopOptNLP K (equilibriumDisp K f) f (1 / 2) (1 / 2) 4 xs).isKKTPoint_iff]
    refine ⟨?_, hlam_nonneg, ?_, ?_⟩
    · rw [isFeasible_deflatedTopOptNLP_iff, heqDisp]
      exact ⟨⟨hstate, hvol, hbox⟩, hdef_real_le⟩
    · intro j
      by_cases hj : j = Sum.inl (Sum.inl (Sum.inl 1))
      · subst hj
        have hx1 : x₂ 1 = 1 := rfl
        simp [lam, hx1]
      · simp [lam, hj]
    · have hdiff_obj : DifferentiableAt ℝ
          (topOptNLP K (equilibriumDisp K f) f (1 / 2)).obj x₂ :=
        hinv_sum.differentiableAt.congr_of_eventuallyEq hev_obj
      have hobj_d : fderiv ℝ
          (deflatedTopOptNLP K (equilibriumDisp K f) f (1 / 2) (1 / 2) 4 xs).obj (x₂, 100) =
          ((-3 / 4 : ℝ) • π₁).comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) := by
        have hfn : (deflatedTopOptNLP K (equilibriumDisp K f) f (1 / 2) (1 / 2) 4 xs).obj =
            (topOptNLP K (equilibriumDisp K f) f (1 / 2)).obj ∘
              ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ := by
          ext q; exact deflatedTopOptNLP_obj K (equilibriumDisp K f) f (1 / 2) (1 / 2) 4 xs q
        rw [hfn, (hdiff_obj.hasFDerivAt.comp (x₂, 100)
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt).fderiv,
          hfderiv_obj]
      have hsum_lam : (∑ j, lam j • fderiv ℝ
          ((deflatedTopOptNLP K (equilibriumDisp K f) f (1 / 2) (1 / 2) 4 xs).ineqCon j)
            (x₂, 100)) =
          (3 / 4 : ℝ) • ((-π₁).comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) := by
        rw [Finset.sum_eq_single (Sum.inl (Sum.inl (Sum.inl 1)))]
        · have hineq_d : fderiv ℝ ((deflatedTopOptNLP K (equilibriumDisp K f) f (1 / 2)
              (1 / 2) 4 xs).ineqCon (Sum.inl (Sum.inl (Sum.inl 1)))) (x₂, 100) =
              (-π₁).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) := by
            have hfn : (deflatedTopOptNLP K (equilibriumDisp K f) f (1 / 2) (1 / 2) 4 xs).ineqCon
                (Sum.inl (Sum.inl (Sum.inl 1))) =
                (topOptNLP K (equilibriumDisp K f) f (1 / 2)).ineqCon (Sum.inl (Sum.inl 1)) ∘
                  ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ := by
              ext q
              exact deflatedTopOptNLP_ineqCon_inl K (equilibriumDisp K f) f (1 / 2) (1 / 2) 4 xs
                (Sum.inl (Sum.inl 1)) q
            rw [hfn, ((differentiableAt_topOptNLP_ineqCon K (equilibriumDisp K f) f (1 / 2)
              (Sum.inl (Sum.inl 1)) x₂).hasFDerivAt.comp (x₂, 100)
              (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt).fderiv,
              hfderiv_upper1]
          rw [hineq_d]
          simp [lam]
        · intro j _ hj; simp [lam, hj]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      rw [hobj_d, hsum_lam]
      apply ContinuousLinearMap.ext
      rintro ⟨v, w⟩
      simp
      ring
  -- Full-space SAND witness at `vMax = 3 / 4` (`HasLICQ` + `IsKKTPoint`)
  let u₂Lp : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 u₂
  let pX : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
  let pU : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
  have hfderiv_eq0 : HasFDerivAt ((fullTopOptNLP K f (3 / 4)).eqCon 0)
      (π₀.comp pU) (x₂, u₂Lp) := by
    have hfun : (fullTopOptNLP K f (3 / 4)).eqCon 0 =
        fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          (1 + (π₀ (pX q)) ^ 3) * (π₀ (pU q)) - 1 := by
      ext q; simp [K, f, Matrix.mulVec_diagonal, π₀, pX, pU]
    rw [hfun]
    have hx_part : HasFDerivAt (fun q ↦ 1 + (π₀ (pX q)) ^ 3)
        ((3 * (x₂ 0) ^ 2) • (π₀.comp pX)) (x₂, u₂Lp) := by
      simpa [pX, π₀, pow_succ, pow_zero, mul_comm, mul_left_comm, mul_assoc] using
        (hasFDerivAt_const (1 : ℝ) (x₂, u₂Lp)).fun_add ((π₀.comp pX).hasFDerivAt.pow 3)
    have hmul := (hx_part.fun_mul (π₀.comp pU).hasFDerivAt).sub_const 1
    refine hmul.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨vx, vu⟩
    have hx0 : x₂ 0 = 0 := rfl
    have hu0 : u₂Lp 0 = 1 := rfl
    simp only [Fin.isValue, ContinuousLinearMap.coe_fst', PiLp.proj_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', add_apply, smul_apply,
      smul_eq_mul, π₀, pX, pU]
    rw [hx0, hu0]
    ring
  have hfderiv_eq1 : HasFDerivAt ((fullTopOptNLP K f (3 / 4)).eqCon 1)
      ((3 / 2 : ℝ) • (π₁.comp pX) + (2 : ℝ) • (π₁.comp pU)) (x₂, u₂Lp) := by
    have hfun : (fullTopOptNLP K f (3 / 4)).eqCon 1 =
        fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          (1 + (π₁ (pX q)) ^ 3) * (π₁ (pU q)) - 1 := by
      ext q; simp [K, f, Matrix.mulVec_diagonal, π₁, pX, pU]
    rw [hfun]
    have hx_part : HasFDerivAt (fun q ↦ 1 + (π₁ (pX q)) ^ 3)
        ((3 * (x₂ 1) ^ 2) • (π₁.comp pX)) (x₂, u₂Lp) := by
      simpa [pX, π₁, pow_succ, pow_zero, mul_comm, mul_left_comm, mul_assoc] using
        (hasFDerivAt_const (1 : ℝ) (x₂, u₂Lp)).fun_add ((π₁.comp pX).hasFDerivAt.pow 3)
    have hmul := (hx_part.fun_mul (π₁.comp pU).hasFDerivAt).sub_const 1
    refine hmul.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨vx, vu⟩
    have hx1 : x₂ 1 = 1 := rfl
    have hu1 : u₂Lp 1 = 1 / 2 := rfl
    simp only [Fin.isValue, ContinuousLinearMap.coe_fst', PiLp.proj_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', add_apply, smul_apply,
      smul_eq_mul, π₁, pX, pU]
    rw [hx1, hu1]
    ring
  have hfderiv_full_eq : ∀ i, DifferentiableAt ℝ
      ((fullTopOptNLP K f (3 / 4)).eqCon i) (x₂, u₂Lp) := fun i ↦ by
    fin_cases i
    · exact hfderiv_eq0.differentiableAt
    · exact hfderiv_eq1.differentiableAt
  have hfderiv_full_upper1 : fderiv ℝ
      ((fullTopOptNLP K f (3 / 4)).ineqCon (Sum.inl (Sum.inl 1))) (x₂, u₂Lp) = -(π₁.comp pX) := by
    have hfun : (fullTopOptNLP K f (3 / 4)).ineqCon (Sum.inl (Sum.inl 1)) =
        fun q ↦ 1 - (π₁.comp pX) q := by
      ext q; simp [π₁, pX]
    rw [hfun]
    simpa using ((hasFDerivAt_const (1 : ℝ) (x₂, u₂Lp)).fun_sub (π₁.comp pX).hasFDerivAt).fderiv
  have hfderiv_full_lower0 : fderiv ℝ
      ((fullTopOptNLP K f (3 / 4)).ineqCon (Sum.inl (Sum.inr 0))) (x₂, u₂Lp) = π₀.comp pX := by
    have hfun : (fullTopOptNLP K f (3 / 4)).ineqCon (Sum.inl (Sum.inr 0)) =
        fun q ↦ (π₀.comp pX) q := by
      ext q; simp [π₀, pX]
    rw [hfun]
    exact (π₀.comp pX).hasFDerivAt.fderiv
  have hlicq_base : (fullTopOptNLP K f (3 / 4)).HasLICQ (x₂, u₂Lp) := by
    classical
    rw [(fullTopOptNLP K f (3 / 4)).hasLICQ_iff, Fintype.linearIndependent_iff]
    intro g hg
    have hinact_u0 : (fullTopOptNLP K f (3 / 4)).ineqCon (Sum.inl (Sum.inl 0)) (x₂, u₂Lp) ≠ 0 := by
      rw [fullTopOptNLP_ineqCon_upper]; change (1 : ℝ) - 0 ≠ 0; norm_num
    have hinact_l1 : (fullTopOptNLP K f (3 / 4)).ineqCon (Sum.inl (Sum.inr 1)) (x₂, u₂Lp) ≠ 0 := by
      rw [fullTopOptNLP_ineqCon_lower]; change (1 : ℝ) ≠ 0; norm_num
    have hinact_v : (fullTopOptNLP K f (3 / 4)).ineqCon (Sum.inr ()) (x₂, u₂Lp) ≠ 0 := by
      rw [fullTopOptNLP_ineqCon_vol, Fin.sum_univ_two]
      change (3 / 4 : ℝ) - ((0 : ℝ) + 1) / 2 ≠ 0; norm_num
    have eval_at := fun vx vu : EuclideanSpace ℝ (Fin 2) ↦
      congr_arg (fun L ↦ L (vx, vu)) hg
    have e10_00 := eval_at (WithLp.toLp 2 ![1, 0]) 0
    have e01_00 := eval_at (WithLp.toLp 2 ![0, 1]) 0
    have e00_10 := eval_at 0 (WithLp.toLp 2 ![1, 0])
    have e00_01 := eval_at 0 (WithLp.toLp 2 ![0, 1])
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two, FunLike.coe_sum, Finset.sum_apply,
      add_apply, smul_apply, smul_eq_mul, zero_apply, Sum.elim_inl,
      Sum.elim_inr, hfderiv_eq0.fderiv, hfderiv_eq1.fderiv] at e10_00 e01_00 e00_10 e00_01
    have hact_l0 : (fullTopOptNLP K f (3 / 4)).ineqCon (Sum.inl (Sum.inr 0)) (x₂, u₂Lp) = 0 := by
      rw [fullTopOptNLP_ineqCon_lower]; rfl
    have hact_u1 : (fullTopOptNLP K f (3 / 4)).ineqCon (Sum.inl (Sum.inl 1)) (x₂, u₂Lp) = 0 := by
      rw [fullTopOptNLP_ineqCon_upper]; change (1 : ℝ) - 1 = 0; norm_num
    have hsub_sum : ∀ vx vu : EuclideanSpace ℝ (Fin 2),
        (∑ x : {j // (fullTopOptNLP K f (3 / 4)).ineqCon j (x₂, u₂Lp) = 0},
          g (Sum.inr x) * fderiv ℝ ((fullTopOptNLP K f (3 / 4)).ineqCon x.1) (x₂, u₂Lp) (vx, vu)) =
        g (Sum.inr ⟨Sum.inl (Sum.inl 1), hact_u1⟩) * (-(π₁.comp pX)) (vx, vu) +
          g (Sum.inr ⟨Sum.inl (Sum.inr 0), hact_l0⟩) * (π₀.comp pX) (vx, vu) := by
      intro vx vu
      rw [Finset.sum_eq_add ⟨Sum.inl (Sum.inl 1), hact_u1⟩ ⟨Sum.inl (Sum.inr 0), hact_l0⟩]
      · rw [hfderiv_full_upper1, hfderiv_full_lower0]
      · intro h; cases Subtype.mk.inj h
      · rintro ⟨(i | i) | ⟨⟩, hj⟩ _ hne
        · fin_cases i
          · exact False.elim (hinact_u0 hj)
          · exact False.elim (hne.1 (Subtype.ext rfl))
        · fin_cases i
          · exact False.elim (hne.2 (Subtype.ext rfl))
          · exact False.elim (hinact_l1 hj)
        · exact False.elim (hinact_v hj)
      · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hsub_sum] at e10_00 e01_00 e00_10 e00_01
    simp only [Fin.isValue, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      PiLp.proj_apply, PiLp.zero_apply, mul_zero, ContinuousLinearMap.coe_fst',
      Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero, neg_apply, neg_zero,
      Matrix.cons_val_zero, mul_one, zero_add, mul_neg, mul_eq_zero, OfNat.ofNat_ne_zero,
      or_false, π₀, pU, π₁, pX] at e10_00 e01_00 e00_10 e00_01
    have hg_eq0 : g (Sum.inl 0) = 0 := e00_10
    have hg_eq1 : g (Sum.inl 1) = 0 := by linarith
    have hg_l0 : g (Sum.inr ⟨Sum.inl (Sum.inr 0), hact_l0⟩) = 0 := e10_00
    have hg_u1 : g (Sum.inr ⟨Sum.inl (Sum.inl 1), hact_u1⟩) = 0 := by linarith
    rintro (i | ⟨(i | i) | ⟨⟩, hj⟩)
    · fin_cases i <;> [exact hg_eq0; exact hg_eq1]
    · fin_cases i
      · exact False.elim (hinact_u0 hj)
      · exact hg_u1
    · fin_cases i
      · exact hg_l0
      · exact False.elim (hinact_l1 hj)
    · exact False.elim (hinact_v hj)
  have hlicq_full : (deflatedFullTopOptNLP K f (3 / 4) (1 / 2) 4 xs).HasLICQ
      ((x₂, u₂Lp), 100) := by
    have hm_diff : DifferentiableAt ℝ
        (fun xu : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          sumHyperballDeflation (1 / 2) 4 xs xu.1) (x₂, u₂Lp) :=
      (differentiableAt_sumHyperballDeflation (by norm_num) 4 hdist_all).comp (x₂, u₂Lp)
        differentiableAt_fst
    rw [deflatedFullTopOptNLP_def, hasLICQ_deflateVarNLP_iff hfderiv_full_eq
      (fun j ↦ differentiableAt_fullTopOptNLP_ineqCon K f (3 / 4) j (x₂, u₂Lp)) hm_diff]
    exact hlicq_base
  have hkkt_full : (deflatedFullTopOptNLP K f (3 / 4) (1 / 2) 4 xs).IsKKTPoint
      ((x₂, u₂Lp), 100) u₂ lam := by
    rw [(deflatedFullTopOptNLP K f (3 / 4) (1 / 2) 4 xs).isKKTPoint_iff]
    refine ⟨?_, hlam_nonneg, ?_, ?_⟩
    · rw [isFeasible_deflatedFullTopOptNLP_iff]
      refine ⟨⟨hstate, ?_, hbox⟩, hdef_real_le⟩
      rw [Fin.sum_univ_two]; change ((0 : ℝ) + 1) / 2 ≤ 3 / 4; norm_num
    · intro j
      by_cases hj : j = Sum.inl (Sum.inl (Sum.inl 1))
      · subst hj
        have hx1 : x₂ 1 = 1 := rfl
        simp [lam, hx1]
      · simp [lam, hj]
    · have hfderiv_full_obj : fderiv ℝ (fullTopOptNLP K f (3 / 4)).obj (x₂, u₂Lp) =
          (π₀.comp pU) + (π₁.comp pU) := by
        have hfun : (fullTopOptNLP K f (3 / 4)).obj =
            fun q ↦ (π₀.comp pU) q + (π₁.comp pU) q := by
          ext q; simp [f, dotProduct, Fin.sum_univ_two, π₀, π₁, pU]
        rw [hfun]
        exact ((π₀.comp pU).hasFDerivAt.fun_add (π₁.comp pU).hasFDerivAt).fderiv
      let pXU := ContinuousLinearMap.fst ℝ
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ℝ
      have hobj_d : fderiv ℝ (deflatedFullTopOptNLP K f (3 / 4) (1 / 2) 4 xs).obj
          ((x₂, u₂Lp), 100) = ((π₀.comp pU) + (π₁.comp pU)).comp pXU := by
        have hfn : (deflatedFullTopOptNLP K f (3 / 4) (1 / 2) 4 xs).obj =
            (fullTopOptNLP K f (3 / 4)).obj ∘ pXU := by
          ext q; exact deflatedFullTopOptNLP_obj K f (3 / 4) (1 / 2) 4 xs q
        rw [hfn, ((differentiableAt_fullTopOptNLP_obj K f (3 / 4) (x₂, u₂Lp)).hasFDerivAt.comp
          ((x₂, u₂Lp), 100) pXU.hasFDerivAt).fderiv, hfderiv_full_obj]
      have heq0_d : fderiv ℝ ((deflatedFullTopOptNLP K f (3 / 4) (1 / 2) 4 xs).eqCon 0)
          ((x₂, u₂Lp), 100) = (π₀.comp pU).comp pXU := by
        have hfn : (deflatedFullTopOptNLP K f (3 / 4) (1 / 2) 4 xs).eqCon 0 =
            (fullTopOptNLP K f (3 / 4)).eqCon 0 ∘ pXU := by
          ext q; exact deflatedFullTopOptNLP_eqCon K f (3 / 4) (1 / 2) 4 xs 0 q
        rw [hfn]
        exact (hfderiv_eq0.comp ((x₂, u₂Lp), 100) pXU.hasFDerivAt).fderiv
      have heq1_d : fderiv ℝ ((deflatedFullTopOptNLP K f (3 / 4) (1 / 2) 4 xs).eqCon 1)
          ((x₂, u₂Lp), 100) =
          ((3 / 2 : ℝ) • (π₁.comp pX) + (2 : ℝ) • (π₁.comp pU)).comp pXU := by
        have hfn : (deflatedFullTopOptNLP K f (3 / 4) (1 / 2) 4 xs).eqCon 1 =
            (fullTopOptNLP K f (3 / 4)).eqCon 1 ∘ pXU := by
          ext q; exact deflatedFullTopOptNLP_eqCon K f (3 / 4) (1 / 2) 4 xs 1 q
        rw [hfn]
        exact (hfderiv_eq1.comp ((x₂, u₂Lp), 100) pXU.hasFDerivAt).fderiv
      have hsum_lam : (∑ j, lam j • fderiv ℝ
          ((deflatedFullTopOptNLP K f (3 / 4) (1 / 2) 4 xs).ineqCon j) ((x₂, u₂Lp), 100)) =
          (3 / 4 : ℝ) • ((-(π₁.comp pX)).comp pXU) := by
        rw [Finset.sum_eq_single (Sum.inl (Sum.inl (Sum.inl 1)))]
        · have hineq_d : fderiv ℝ ((deflatedFullTopOptNLP K f (3 / 4) (1 / 2) 4 xs).ineqCon
              (Sum.inl (Sum.inl (Sum.inl 1)))) ((x₂, u₂Lp), 100) =
              (-(π₁.comp pX)).comp pXU := by
            have hfn : (deflatedFullTopOptNLP K f (3 / 4) (1 / 2) 4 xs).ineqCon
                (Sum.inl (Sum.inl (Sum.inl 1))) =
                (fullTopOptNLP K f (3 / 4)).ineqCon (Sum.inl (Sum.inl 1)) ∘ pXU := by
              ext q
              exact deflatedFullTopOptNLP_ineqCon_inl K f (3 / 4) (1 / 2) 4 xs
                (Sum.inl (Sum.inl 1)) q
            rw [hfn, ((differentiableAt_fullTopOptNLP_ineqCon K f (3 / 4)
              (Sum.inl (Sum.inl 1)) (x₂, u₂Lp)).hasFDerivAt.comp
              ((x₂, u₂Lp), 100) pXU.hasFDerivAt).fderiv, hfderiv_full_upper1]
          rw [hineq_d]
          simp [lam]
        · intro j _ hj; simp [lam, hj]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      rw [Fin.sum_univ_two, hobj_d, heq0_d, heq1_d, hsum_lam]
      apply ContinuousLinearMap.ext
      rintro ⟨⟨vx, vu⟩, w⟩
      have hu0 : u₂ 0 = 1 := rfl
      have hu1 : u₂ 1 = 1 / 2 := rfl
      simp [hu0, hu1, π₀, π₁, pX, pU, pXU]
      ring
  exact ⟨hK_pd, heqDisp, hfeas, hcomp, hcomp_pos, hne, hkkt_top, hlicq_full, hkkt_full⟩

end Papers.arxiv_2201_11926
