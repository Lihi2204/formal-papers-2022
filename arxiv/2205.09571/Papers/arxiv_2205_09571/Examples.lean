module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyang Liu, Xiantao Xiao, Liwei Zhang,
   "Augmented Lagrangian Methods for Time-varying Constrained Online Convex Optimization",
   arXiv:2205.09571, https://arxiv.org/abs/2205.09571. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09571.Problem
public import Papers.arxiv_2205_09571.Models
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Tactic

/-!
# Concrete Online Optimization Applications: Network Resource Allocation and Delayed QCQP

Formalizes the concrete Section 4 applications (Sections 4.1 and 4.3) from Liu, Xiao, and Zhang,
*Augmented Lagrangian Methods for Time-varying Constrained Online Convex Optimization*
(`arXiv:2205.09571`), under standard Lean axioms:

1. **Online Network Resource Allocation (Section 4.1)**:
   - Equivalence `isMinOn_nraLinStepObj_iff_isMinOn_mospProjObj` between minimizing the linearized
     augmented-Lagrangian proximal objective (`nraLinStepObj`) and Euclidean projection onto `C`
     (`mospProjObj`) for MOSP with linear constraints `A x + b`.
   - Concrete 6-edge (`nraDim = 6`), 4-node (`nraConstrDim = 4`) cloud network resource allocation
     instance (`nraBox`, `nraIncidence`, `nraDemand`, `nraObj`, `nraConstr`, `nraSlater`) with
     closedness, convexity, bounded diameter (`hasBoundedDiam_nraBox`), uniform subgradient bounds
     (`hasBoundedSubgrad_nra`), uniform Slater feasibility (`hasSlaterPoint_nra`), and plain lower
     model verification (`isGlobalLowerModel_nra_plain`).
2. **Delayed Online QCQP (Section 4.3)**:
   - Concrete time-varying 2D (`oqcqpDim = 2`, `oqcqpConstrDim = 2`, `oqcqpDelay = 1`) delayed
     online quadratically constrained quadratic program (`oqcqpBall`, `oqcqpA`, `oqcqpB`,
     `oqcqpC`, `oqcqpD`, `oqcqpE`, `oqcqpF`, `oqcqpG`, `oqcqpSlater`) with positive-definiteness
     (`oqcqpA_posDef`, `oqcqpC_posDef`), non-degeneracy (`oqcqpB_ne_zero`, `oqcqpD_ne_zero`,
     `oqcqpSlater_ne_zero`, `oqcqpA_zero_ne_one`), bounded diameter (`hasBoundedDiam_oqcqpBall`),
     uniform subgradient bounds (`hasBoundedSubgrad_oqcqp`), uniform Slater feasibility
     (`hasSlaterPoint_oqcqp`), and plain lower model verification
     (`isGlobalLowerModel_oqcqp_plain`).

## Main declarations

- `Papers.arxiv_2205_09571.nraLinStepObj`, `mospProjObj`,
  `isMinOn_nraLinStepObj_iff_isMinOn_mospProjObj`, `nraBox`, `nraObj`, `nraConstr`, `nraSlater`,
  `hasBoundedDiam_nraBox`, `hasBoundedSubgrad_nra`, `hasSlaterPoint_nra`,
  `isGlobalLowerModel_nra_plain`.
- `Papers.arxiv_2205_09571.oqcqpBall`, `oqcqpA`, `oqcqpB`, `oqcqpC`, `oqcqpD`, `oqcqpE`, `oqcqpF`,
  `oqcqpG`, `oqcqpSlater`, `hasBoundedDiam_oqcqpBall`, `hasBoundedSubgrad_oqcqp`,
  `hasSlaterPoint_oqcqp`, `isGlobalLowerModel_oqcqp_plain`, `oqcqpA_zero_ne_one`.

## Source correspondence

Corresponds to Section 4.1 (`subsec:nra`, including the MOSP projection equivalence) and
Section 4.3 (`subsec:oqcqp`) of `arXiv:2205.09571`.

## Formalization Notes

The heuristic closed-form projection in Section 4.2 (`subsec:olg`) is analyzed in
`LogisticRegression.lean`.
-/

@[expose] public section

open Filter Set
open scoped BigOperators InnerProductSpace Matrix Topology

namespace Papers.arxiv_2205_09571

/-! ### Private helper lemmas for affine functions, diagonal matrices, and Euclidean norms -/

section Helpers

private lemma convexOn_const_add_inner {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) (u x : E) : ConvexOn ℝ Set.univ (fun y ↦ c + ⟪u, y - x⟫_ℝ) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b _ _ hab ↦ ?_⟩
  have hvec : a • y₁ + b • y₂ - x = a • (y₁ - x) + b • (y₂ - x) := by
    calc a • y₁ + b • y₂ - x = a • y₁ + b • y₂ - (a + b) • x := by rw [hab, one_smul]
      _ = a • (y₁ - x) + b • (y₂ - x) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  rw [hvec, inner_add_right, real_inner_smul_right, real_inner_smul_right]; linarith

private lemma euclideanSpace_norm_le_of_coord_abs_le {p : ℕ} {v : EuclideanSpace ℝ (Fin p)}
    {B : ℝ} (hB : 0 ≤ B) (hv : ∀ i : Fin p, |v i| ≤ B) : ‖v‖ ≤ √(p : ℝ) * B := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg p)]
  calc ∑ i : Fin p, v i ^ 2
      ≤ ∑ _i : Fin p, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs (v i)]; exact sq_le_sq' (by linarith [abs_nonneg (v i)]) (hv i)
    _ = (p : ℝ) * B ^ 2 := by simp

private lemma posSemidef_diagonal_real {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal d).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_trivial]
    split_ifs with h1 h2 <;> simp_all [eq_comm]
  · simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_nonneg fun i _ ↦ by nlinarith [hd i, sq_nonneg (x i)]

private lemma posDef_diagonal_real {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_trivial]
    split_ifs with h1 h2 <;> simp_all [eq_comm]
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_pos' (fun i _ ↦ by nlinarith [hd i, sq_nonneg (x i)])
      ⟨i₀, Finset.mem_univ i₀, ?_⟩
    have hsq : 0 < x i₀ ^ 2 := sq_pos_of_ne_zero hi₀; nlinarith [hd i₀]

end Helpers

/-! ### Section 4.1: MOSP projection equivalence and online network resource allocation -/

section NetworkResourceAllocation

/-- Linearized augmented-Lagrangian proximal objective appearing in MOSP for linear constraints
`x ↦ A x + b`. -/
noncomputable def nraLinStepObj {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (grad xRef : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin p)) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪grad, x⟫_ℝ + ⟪lam, A.toEuclideanLin x + b⟫_ℝ + ‖x - xRef‖ ^ 2 / (2 * α)

/-- Definitional unfolding of `nraLinStepObj`. -/
theorem nraLinStepObj_def {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (grad xRef : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin p)) (α : ℝ) :
    nraLinStepObj A b grad xRef lam α = fun x ↦
      ⟪grad, x⟫_ℝ + ⟪lam, A.toEuclideanLin x + b⟫_ℝ + ‖x - xRef‖ ^ 2 / (2 * α) := rfl

/-- Pointwise evaluation of `nraLinStepObj`. -/
@[simp, grind =]
theorem nraLinStepObj_apply {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (grad xRef : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin p)) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    nraLinStepObj A b grad xRef lam α x =
      ⟪grad, x⟫_ℝ + ⟪lam, A.toEuclideanLin x + b⟫_ℝ + ‖x - xRef‖ ^ 2 / (2 * α) := rfl

/-- Equivalent Euclidean projection objective `x ↦ ‖x - (xRef - α • (grad + Aᵀ lam))‖ ^ 2`. -/
noncomputable def mospProjObj {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (grad xRef : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p))
    (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x - (xRef - α • (grad + Aᵀ.toEuclideanLin lam))‖ ^ 2

/-- Definitional unfolding of `mospProjObj`. -/
theorem mospProjObj_def {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (grad xRef : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p)) (α : ℝ) :
    mospProjObj A grad xRef lam α = fun x ↦
      ‖x - (xRef - α • (grad + Aᵀ.toEuclideanLin lam))‖ ^ 2 := rfl

/-- Pointwise evaluation of `mospProjObj`. -/
@[simp, grind =]
theorem mospProjObj_apply {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (grad xRef : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p))
    (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    mospProjObj A grad xRef lam α x =
      ‖x - (xRef - α • (grad + Aᵀ.toEuclideanLin lam))‖ ^ 2 := rfl

/-- Projection equivalence for MOSP with linear constraints `A x + b`: minimizing
`nraLinStepObj A b grad xRef lam α` on `C` is equivalent to minimizing
`mospProjObj A grad xRef lam α` on `C` when `0 < α`. -/
theorem isMinOn_nraLinStepObj_iff_isMinOn_mospProjObj {p n : ℕ}
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (grad xRef : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p))
    {α : ℝ} (hα : 0 < α) (C : Set (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (nraLinStepObj A b grad xRef lam α) C w ↔
      IsMinOn (mospProjObj A grad xRef lam α) C w := by
  let gTot := grad + Aᵀ.toEuclideanLin lam
  let c : ℝ := α ^ 2 * ‖gTot‖ ^ 2 - 2 * α * (⟪gTot, xRef⟫_ℝ + ⟪lam, b⟫_ℝ)
  have hid : ∀ x, mospProjObj A grad xRef lam α x =
      (2 * α) * nraLinStepObj A b grad xRef lam α x + c := fun x ↦ by
    have hadj : ⟪lam, A.toEuclideanLin x⟫_ℝ = ⟪Aᵀ.toEuclideanLin lam, x⟫_ℝ :=
      (Optimization.isAdjointPair_toEuclideanLin_transpose A).inner_right x lam
    have hvec : x - (xRef - α • gTot) = (x - xRef) + α • gTot := by abel
    have hsq : ‖(x - xRef) + α • gTot‖ ^ 2 =
        ‖x - xRef‖ ^ 2 + 2 * α * ⟪x - xRef, gTot⟫_ℝ + α ^ 2 * ‖gTot‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hα.le, real_inner_smul_right, mul_pow]
      ring
    have hinner : ⟪x - xRef, gTot⟫_ℝ = ⟪gTot, x⟫_ℝ - ⟪gTot, xRef⟫_ℝ := by
      rw [real_inner_comm, inner_sub_right]
    have hlin : ⟪grad, x⟫_ℝ + ⟪lam, A.toEuclideanLin x + b⟫_ℝ = ⟪gTot, x⟫_ℝ + ⟪lam, b⟫_ℝ := by
      rw [inner_add_right, hadj]; simp only [gTot, inner_add_left]; ring
    rw [mospProjObj_apply]
    change ‖x - (xRef - α • gTot)‖ ^ 2 =
      (2 * α) * (⟪grad, x⟫_ℝ + ⟪lam, A.toEuclideanLin x + b⟫_ℝ + ‖x - xRef‖ ^ 2 / (2 * α)) + c
    rw [hvec, hsq, hinner, hlin]; have h2α : (2 * α) ≠ 0 := (mul_pos two_pos hα).ne'
    dsimp only [c]; field_simp [h2α]; ring
  simp only [isMinOn_iff]
  refine forall₂_congr fun x _ ↦ ?_; rw [hid w, hid x]
  have h2α : 0 < 2 * α := mul_pos two_pos hα
  exact ⟨fun h ↦ by linarith [mul_le_mul_of_nonneg_left h h2α.le],
    fun h ↦ le_of_mul_le_mul_left (by linarith) h2α⟩

/-- Decision dimension (`E = 6` edges) for the concrete `J = 2, K = 2` NRA instance. -/
def nraDim : ℕ := 6

/-- Constraint dimension (`I = 4` nodes) for the concrete `J = 2, K = 2` NRA instance. -/
def nraConstrDim : ℕ := 4

/-- Coordinate upper-bound vector for the concrete NRA box. -/
def nraCap (e : Fin 6) : ℝ := if e.1 < 4 then 4 else 10

/-- Definitional unfolding of `nraCap`. -/
theorem nraCap_def (e : Fin 6) : nraCap e = if e.1 < 4 then 4 else 10 := rfl

/-- Admissible box `C = {x | ∀ e, 0 ≤ x e ≤ nraCap e}` for the concrete NRA instance. -/
def nraBox : Set (EuclideanSpace ℝ (Fin 6)) := {x | ∀ e : Fin 6, 0 ≤ x e ∧ x e ≤ nraCap e}

/-- Membership characterization for `nraBox`. -/
theorem mem_nraBox_iff (x : EuclideanSpace ℝ (Fin 6)) :
    x ∈ nraBox ↔ ∀ e : Fin 6, 0 ≤ x e ∧ x e ≤ nraCap e := Iff.rfl

/-- `nraBox` is closed in `EuclideanSpace ℝ (Fin 6)`. -/
theorem isClosed_nraBox : IsClosed nraBox := by
  have hEq : nraBox = ⋂ e : Fin 6,
      ((fun x : EuclideanSpace ℝ (Fin 6) ↦ x e) ⁻¹' Icc 0 (nraCap e)) := by
    ext x; simp [mem_nraBox_iff]
  rw [hEq]; exact isClosed_iInter fun e ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ e)

/-- `nraBox` is convex. -/
theorem convex_nraBox : Convex ℝ nraBox := fun x hx y hy a b ha hb hab e ↦ by
  have hxe := (mem_nraBox_iff x).mp hx e; have hye := (mem_nraBox_iff y).mp hy e
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨add_nonneg (mul_nonneg ha hxe.1) (mul_nonneg hb hye.1),
    (add_le_add (mul_le_mul_of_nonneg_left hxe.2 ha)
      (mul_le_mul_of_nonneg_left hye.2 hb)).trans_eq (by rw [← add_mul, hab, one_mul])⟩

/-- `nraBox` has bounded diameter `20`. -/
theorem hasBoundedDiam_nraBox : HasBoundedDiam nraBox 20 := by
  rw [hasBoundedDiam_def]
  refine ⟨by norm_num, fun x hx y hy ↦ ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq]
  have hcoord : ∀ e : Fin 6, ((x - y) e) ^ 2 ≤ (nraCap e) ^ 2 := fun e ↦ by
    have hxe := (mem_nraBox_iff x).mp hx e; have hye := (mem_nraBox_iff y).mp hy e
    have habs : |x e - y e| ≤ nraCap e := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    change (x e - y e) ^ 2 ≤ _; rw [← sq_abs (x e - y e)]
    exact sq_le_sq' (by linarith [abs_nonneg (x e - y e)]) habs
  have hsum := Finset.sum_le_sum fun e (_ : e ∈ (Finset.univ : Finset (Fin 6))) ↦ hcoord e
  have hcap : ∑ e : Fin 6, (nraCap e) ^ 2 = 264 := by
    simp [Fin.sum_univ_six, nraCap_def]; norm_num
  linarith

/-- Node-incidence matrix `A ∈ ℝ^{4 × 6}` for the `J = 2, K = 2` cloud network. -/
def nraIncidence : Matrix (Fin 4) (Fin 6) ℝ :=
  Matrix.of fun i e ↦ match i.1, e.1 with
    | 0, 0 | 0, 1 | 1, 2 | 1, 3 | 2, 4 | 3, 5 => -1
    | 2, 0 | 2, 2 | 3, 1 | 3, 3 => 1
    | _, _ => 0

/-- Time-varying exogenous data request vector `b_t ∈ ℝ^4` (`0` at data center nodes). -/
noncomputable def nraDemand (t : ℕ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun i : Fin 4 ↦ match i.1 with
    | 0 => 2 + (1 / 2 : ℝ) * Real.sin t
    | 1 => 2 + (1 / 2 : ℝ) * Real.cos t
    | _ => 0

/-- Coordinatewise evaluation of `nraDemand`. -/
@[simp, grind =]
theorem nraDemand_apply (t : ℕ) (i : Fin 4) :
    nraDemand t i = match i.1 with
      | 0 => 2 + (1 / 2 : ℝ) * Real.sin t
      | 1 => 2 + (1 / 2 : ℝ) * Real.cos t
      | _ => 0 := rfl

/-- Time-varying bandwidth/energy cost coefficients for the concrete NRA instance. -/
noncomputable def nraPrice (t : ℕ) (e : Fin 6) : ℝ :=
  if e.1 < 4 then 1 else 2 + Real.sin (t + e.1)

/-- Definitional unfolding of `nraPrice`. -/
theorem nraPrice_def (t : ℕ) (e : Fin 6) :
    nraPrice t e = if e.1 < 4 then 1 else 2 + Real.sin (t + e.1) := rfl

/-- Time-varying convex quadratic objective `nraObj t x = ∑ e, nraPrice t e * x_e^2`. -/
noncomputable def nraObj (t : ℕ) (x : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  ∑ e : Fin 6, nraPrice t e * x e ^ 2

/-- Definitional unfolding of `nraObj`. -/
theorem nraObj_def (t : ℕ) (x : EuclideanSpace ℝ (Fin 6)) :
    nraObj t x = ∑ e : Fin 6, nraPrice t e * x e ^ 2 := rfl

/-- Diagonal Hessian matrix of `nraObj t`. -/
noncomputable def nraObjMat (t : ℕ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal fun e ↦ 2 * nraPrice t e

private lemma nraPrice_bounds (t : ℕ) (e : Fin 6) : 1 ≤ nraPrice t e ∧ nraPrice t e ≤ 3 := by
  rw [nraPrice_def]; split_ifs
  · norm_num
  · exact ⟨by linarith [Real.neg_one_le_sin (t + e.1)], by linarith [Real.sin_le_one (t + e.1)]⟩

private lemma nraObj_eq_quadFormObj (t : ℕ) (x : EuclideanSpace ℝ (Fin 6)) :
    nraObj t x = quadFormObj (nraObjMat t) 0 0 x := by
  rw [nraObj_def, quadFormObj_apply]
  have hinner :
      ⟪x, (nraObjMat t).toEuclideanLin x⟫_ℝ = ∑ e : Fin 6, 2 * nraPrice t e * x e ^ 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      nraObjMat, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hinner, inner_zero_left, add_zero, add_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by ring

private lemma nraObjMat_posSemidef (t : ℕ) : (nraObjMat t).PosSemidef :=
  posSemidef_diagonal_real fun e ↦ by linarith [(nraPrice_bounds t e).1]

/-- Time-varying affine flow-conservation constraint `nraConstr t x = A x + b_t`. -/
noncomputable def nraConstr (t : ℕ) (x : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 4) :=
  nraIncidence.toEuclideanLin x + nraDemand t

/-- Definitional unfolding of `nraConstr`. -/
theorem nraConstr_def (t : ℕ) (x : EuclideanSpace ℝ (Fin 6)) :
    nraConstr t x = nraIncidence.toEuclideanLin x + nraDemand t := rfl

private def nraIncidenceRow (i : Fin 4) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 fun e ↦ nraIncidence i e

private lemma nraConstr_apply_eq_inner (t : ℕ) (x : EuclideanSpace ℝ (Fin 6)) (i : Fin 4) :
    nraConstr t x i = ⟪nraIncidenceRow i, x⟫_ℝ + nraDemand t i := by
  rw [nraConstr_def, PiLp.add_apply, PiLp.inner_apply]; congr 1
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, nraIncidenceRow,
    RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun e _ ↦ by ring

/-- Concrete Slater point `xHat = (2, 2, 2, 2, 6, 6)` inside `nraBox`. -/
def nraSlater : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 fun e : Fin 6 ↦ if e.1 < 4 then 2 else 6

/-- `nraSlater` belongs to `nraBox`. -/
theorem nraSlater_mem_nraBox : nraSlater ∈ nraBox := fun e ↦ by
  dsimp only [nraSlater, nraCap]; split_ifs <;> norm_num

/-- `(0 : EuclideanSpace ℝ (Fin 6))` belongs to `nraBox`. -/
theorem zero_mem_nraBox : (0 : EuclideanSpace ℝ (Fin 6)) ∈ nraBox := fun e ↦ by
  dsimp only [nraCap]; split_ifs <;> norm_num

/-- Convexity and uniform subgradient bounds (`κf = 90`, `κg = 2`) for the concrete NRA instance
for every horizon `T : ℕ`. -/
theorem hasBoundedSubgrad_nra (T : ℕ) : HasBoundedSubgrad nraBox nraObj nraConstr T 90 2 := by
  rw [hasBoundedSubgrad_def]
  refine ⟨by norm_num, by norm_num, fun t _ ↦ ⟨?_, fun i ↦ ?_, fun x hx ↦ ⟨?_, ?_⟩⟩⟩
  · rw [show nraObj t = quadFormObj (nraObjMat t) 0 0 from funext (nraObj_eq_quadFormObj t)]
    exact convexOn_quadFormObj (nraObjMat_posSemidef t) 0 0
  · rw [show (fun z ↦ nraConstr t z i) = fun z ↦ ⟪nraIncidenceRow i, z⟫_ℝ + nraDemand t i
      from funext fun z ↦ nraConstr_apply_eq_inner t z i]
    simpa [add_comm] using convexOn_const_add_inner (nraDemand t i) (nraIncidenceRow i) 0
  · intro u hu
    rw [show nraObj t = quadFormObj (nraObjMat t) 0 0 from funext (nraObj_eq_quadFormObj t)] at hu
    rw [(hilbertSubdiff_quadFormObj (nraObjMat_posSemidef t) 0 0 x u).mp hu, add_zero,
      ← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq]
    have hcoord : ∀ e : Fin 6, ((nraObjMat t).toEuclideanLin x e) ^ 2 ≤
        if e.1 < 4 then (64 : ℝ) else 3600 := fun e ↦ by
      have hxe := (mem_nraBox_iff x).mp hx e; have hpr := nraPrice_bounds t e
      simp only [Matrix.toLpLin_apply, nraObjMat, Matrix.mulVec_diagonal]
      split_ifs with he4
      · have hval : nraPrice t e = 1 := by simp [nraPrice_def, he4]
        have hcap : nraCap e = 4 := by simp [nraCap_def, he4]
        rw [hval]; rw [hcap] at hxe; nlinarith [hxe.1, hxe.2]
      · have hcap : nraCap e = 10 := by simp [nraCap_def, he4]
        rw [hcap] at hxe
        have hle : 0 ≤ 2 * nraPrice t e * x e ∧ 2 * nraPrice t e * x e ≤ 60 :=
          ⟨mul_nonneg (by linarith [hpr.1]) hxe.1, by nlinarith [hpr.2, hxe.1, hxe.2]⟩
        nlinarith [hle.1, hle.2]
    have hsum := Finset.sum_le_sum fun e (_ : e ∈ (Finset.univ : Finset (Fin 6))) ↦ hcoord e
    have hval : ∑ e : Fin 6, (if e.1 < 4 then (64 : ℝ) else 3600) = 7456 := by
      simp [Fin.sum_univ_six]; norm_num
    linarith
  · intro i v hv
    rw [show (fun z ↦ nraConstr t z i) = fun z ↦ ⟪nraIncidenceRow i, z⟫_ℝ + nraDemand t i
      from funext fun z ↦ nraConstr_apply_eq_inner t z i] at hv
    rw [(hilbertSubdiff_inner_add_const (nraIncidenceRow i) (nraDemand t i) x v).mp hv,
      ← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq]
    fin_cases i <;> simp [nraIncidenceRow, nraIncidence, Fin.sum_univ_six] <;> norm_num

/-- Uniform Slater's condition (`ε₀ = 1`) for the concrete NRA instance for every `T : ℕ`. -/
theorem hasSlaterPoint_nra (T : ℕ) : HasSlaterPoint nraBox nraConstr T 1 nraSlater := by
  rw [hasSlaterPoint_def]
  refine ⟨one_pos, nraSlater_mem_nraBox, fun t _ i ↦ ?_⟩
  have hs := Real.sin_le_one (t : ℝ); have hc := Real.cos_le_one (t : ℝ)
  fin_cases i <;>
    simp [nraConstr_def, nraIncidence, nraSlater, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six] <;> linarith

/-- Global plain-model verification (`νg = 30`) for the concrete NRA instance for every
`T : ℕ`. -/
theorem isGlobalLowerModel_nra_plain (T : ℕ) :
    IsGlobalLowerModel nraBox nraObj nraConstr
      (plainModelF nraObj) (plainModelG nraConstr) T 30 := by
  have hSub := (hasBoundedSubgrad_def nraBox nraObj nraConstr T 90 2).mp (hasBoundedSubgrad_nra T)
  refine isGlobalLowerModel_plainModel (by norm_num)
    (fun t ht ↦ (hSub.2.2 t ht).1) (fun t ht ↦ (hSub.2.2 t ht).2.1) fun t _ y hy ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  have hyb : ∀ e : Fin 6, 0 ≤ y e ∧ y e ≤ if e.1 < 4 then (4 : ℝ) else 10 :=
    fun e ↦ (mem_nraBox_iff y).mp hy e
  have hy0 := hyb 0; have hy1 := hyb 1; have hy2 := hyb 2
  have hy3 := hyb 3; have hy4 := hyb 4; have hy5 := hyb 5
  norm_num at hy0 hy1 hy2 hy3 hy4 hy5
  have hs1 := Real.neg_one_le_sin (t : ℝ); have hs2 := Real.sin_le_one (t : ℝ)
  have hc1 := Real.neg_one_le_cos (t : ℝ); have hc2 := Real.cos_le_one (t : ℝ)
  have h0 : (nraConstr t y 0) ^ 2 ≤ 121 := by
    have hval : nraConstr t y 0 = -y 0 - y 1 + (2 + 1 / 2 * Real.sin t) := by
      simp [nraConstr_def, nraIncidence, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_six]; ring
    rw [hval]; nlinarith
  have h1 : (nraConstr t y 1) ^ 2 ≤ 121 := by
    have hval : nraConstr t y 1 = -y 2 - y 3 + (2 + 1 / 2 * Real.cos t) := by
      simp [nraConstr_def, nraIncidence, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_six]; ring
    rw [hval]; nlinarith
  have h2 : (nraConstr t y 2) ^ 2 ≤ 324 := by
    have hval : nraConstr t y 2 = y 0 + y 2 - y 4 := by
      simp [nraConstr_def, nraIncidence, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_six]; ring
    rw [hval]; nlinarith
  have h3 : (nraConstr t y 3) ^ 2 ≤ 324 := by
    have hval : nraConstr t y 3 = y 1 + y 3 - y 5 := by
      simp [nraConstr_def, nraIncidence, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_six]; ring
    rw [hval]; nlinarith
  linarith

end NetworkResourceAllocation

/-! ### Section 4.3: Concrete delayed online QCQP witness -/

section OnlineQCQP

/-- Ambient decision dimension `n = 2` for the concrete delayed OQCQP instance. -/
def oqcqpDim : ℕ := 2

/-- Number of quadratic constraints `p = 2` for the concrete delayed OQCQP instance. -/
def oqcqpConstrDim : ℕ := 2

/-- Feedback delay `τ = 1` for the concrete delayed OQCQP instance. -/
def oqcqpDelay : ℕ := 1

/-- Euclidean closed ball domain `C = {x ∈ ℝ² | ‖x‖ ≤ 2}`. -/
noncomputable def oqcqpBall : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2

/-- Definitional unfolding of `oqcqpBall`. -/
theorem oqcqpBall_def : oqcqpBall = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := rfl

/-- Membership characterization for `oqcqpBall`. -/
theorem mem_oqcqpBall_iff (x : EuclideanSpace ℝ (Fin 2)) : x ∈ oqcqpBall ↔ ‖x‖ ≤ 2 := by
  rw [oqcqpBall_def, Metric.mem_closedBall, dist_zero_right]

/-- `oqcqpBall` is closed. -/
theorem isClosed_oqcqpBall : IsClosed oqcqpBall := Metric.isClosed_closedBall

/-- `oqcqpBall` is convex. -/
theorem convex_oqcqpBall : Convex ℝ oqcqpBall := convex_closedBall 0 2

/-- `oqcqpBall` has bounded diameter `D = 4`. -/
theorem hasBoundedDiam_oqcqpBall : HasBoundedDiam oqcqpBall 4 := by
  rw [hasBoundedDiam_def]
  refine ⟨by norm_num, fun x hx y hy ↦ ?_⟩
  rw [mem_oqcqpBall_iff] at hx hy
  exact (norm_sub_le x y).trans (by linarith)

/-- `(0 : EuclideanSpace ℝ (Fin 2))` belongs to `oqcqpBall`. -/
theorem zero_mem_oqcqpBall : (0 : EuclideanSpace ℝ (Fin 2)) ∈ oqcqpBall := by
  simp [mem_oqcqpBall_iff]

/-- Time-varying diagonal positive-definite objective Hessian `A_t ∈ ℝ^{2 × 2}`. -/
noncomputable def oqcqpA (t : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun j : Fin 2 ↦
    cond (j.1 == 0) (1 + (1 / 4 : ℝ) * Real.sin t) (3 / 2 + (1 / 4 : ℝ) * Real.cos t)

/-- `oqcqpA t` is positive definite for every `t`. -/
theorem oqcqpA_posDef (t : ℕ) : (oqcqpA t).PosDef := by
  refine posDef_diagonal_real fun j ↦ ?_; fin_cases j
  · change 0 < 1 + (1 / 4 : ℝ) * Real.sin t; linarith [Real.neg_one_le_sin (t : ℝ)]
  · change 0 < 3 / 2 + (1 / 4 : ℝ) * Real.cos t; linarith [Real.neg_one_le_cos (t : ℝ)]

/-- Time-varying nonzero objective linear term `b_t ∈ ℝ²`. -/
noncomputable def oqcqpB (t : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun j : Fin 2 ↦ cond (j.1 == 0) (1 + (1 / 4 : ℝ) * Real.cos t) (-(1 / 2 : ℝ))

/-- `oqcqpB t` is nonzero for every `t`. -/
theorem oqcqpB_ne_zero (t : ℕ) : oqcqpB t ≠ 0 := fun h ↦ by
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  change -(1 / 2 : ℝ) = 0 at h1; norm_num at h1

/-- Time-varying diagonal positive-definite constraint Hessians `C_t^{(i)} ∈ ℝ^{2 × 2}`. -/
noncomputable def oqcqpC (t : ℕ) (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun j : Fin 2 ↦
    cond (i.1 == 0)
      (cond (j.1 == 0) (1 + (1 / 4 : ℝ) * Real.sin t) (1 / 2))
      (cond (j.1 == 0) (1 / 2) (1 + (1 / 4 : ℝ) * Real.cos t))

/-- `oqcqpC t i` is positive definite for every `t` and `i`. -/
theorem oqcqpC_posDef (t : ℕ) (i : Fin 2) : (oqcqpC t i).PosDef := by
  refine posDef_diagonal_real fun j ↦ ?_; fin_cases i <;> fin_cases j
  · change 0 < 1 + (1 / 4 : ℝ) * Real.sin t; linarith [Real.neg_one_le_sin (t : ℝ)]
  · change (0 : ℝ) < 1 / 2; norm_num
  · change (0 : ℝ) < 1 / 2; norm_num
  · change 0 < 1 + (1 / 4 : ℝ) * Real.cos t; linarith [Real.neg_one_le_cos (t : ℝ)]

/-- Time-varying nonzero constraint linear vectors `d_t^{(i)} ∈ ℝ²`. -/
noncomputable def oqcqpD (t : ℕ) (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun j : Fin 2 ↦
    cond (i.1 == 0)
      (cond (j.1 == 0) (1 / 2 + (1 / 4 : ℝ) * Real.cos t) (-(1 / 4 : ℝ)))
      (cond (j.1 == 0) (-(1 / 4 : ℝ)) (1 / 2 + (1 / 4 : ℝ) * Real.sin t))

/-- `oqcqpD t i` is nonzero for every `t` and `i`. -/
theorem oqcqpD_ne_zero (t : ℕ) (i : Fin 2) : oqcqpD t i ≠ 0 := by
  fin_cases i
  · intro h; have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    change -(1 / 4 : ℝ) = 0 at h1; norm_num at h1
  · intro h; have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    change -(1 / 4 : ℝ) = 0 at h0; norm_num at h0

/-- Nonzero Slater point `xHat = (1/2, 1/2)` inside `oqcqpBall`. -/
noncomputable def oqcqpSlater : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun _ : Fin 2 ↦ (1 / 2 : ℝ)

/-- `oqcqpSlater` is nonzero. -/
theorem oqcqpSlater_ne_zero : oqcqpSlater ≠ 0 := fun h ↦ by
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [oqcqpSlater] at h0

/-- `oqcqpSlater` belongs to `oqcqpBall`. -/
theorem oqcqpSlater_mem_oqcqpBall : oqcqpSlater ∈ oqcqpBall := by
  rw [oqcqpBall, Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
    EuclideanSpace.real_norm_sq_eq]; simp [oqcqpSlater]; norm_num

/-- Time-varying constraint offsets `e_t^{(i)}` calibrated so `oqcqpG t oqcqpSlater i = -1`. -/
noncomputable def oqcqpE (t : ℕ) (i : Fin 2) : ℝ :=
  -((1 / 2 : ℝ) * ⟪oqcqpSlater, (oqcqpC t i).toEuclideanLin oqcqpSlater⟫_ℝ +
    ⟪oqcqpD t i, oqcqpSlater⟫_ℝ + 1)

/-- Time-varying convex quadratic objective `oqcqpF t x = quadFormObj (oqcqpA t) (oqcqpB t) 0 x`.
-/
noncomputable def oqcqpF (t : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  quadFormObj (oqcqpA t) (oqcqpB t) 0 x

/-- Definitional unfolding of `oqcqpF`. -/
theorem oqcqpF_def (t : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    oqcqpF t x = quadFormObj (oqcqpA t) (oqcqpB t) 0 x := rfl

/-- Time-varying convex quadratic constraint vector `oqcqpG t x`. -/
noncomputable def oqcqpG (t : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ quadFormObj (oqcqpC t i) (oqcqpD t i) (oqcqpE t i) x

/-- Coordinatewise evaluation of `oqcqpG`. -/
@[simp, grind =]
theorem oqcqpG_apply (t : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    oqcqpG t x i = quadFormObj (oqcqpC t i) (oqcqpD t i) (oqcqpE t i) x := rfl

private lemma oqcqp_coord_sq_sum_le {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≤ 2) :
    x 0 ^ 2 + x 1 ^ 2 ≤ 4 := by
  have := EuclideanSpace.real_norm_sq_eq x; rw [Fin.sum_univ_two] at this; nlinarith [norm_nonneg x]

private lemma norm_oqcqpA_mul_le (t : ℕ) {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≤ 2) :
    ‖(oqcqpA t).toEuclideanLin x‖ ≤ 7 / 2 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hs1 := Real.neg_one_le_sin (t : ℝ); have hs2 := Real.sin_le_one (t : ℝ)
  have hc1 := Real.neg_one_le_cos (t : ℝ); have hc2 := Real.cos_le_one (t : ℝ)
  have ha0 : (1 + (1 / 4 : ℝ) * Real.sin t) ^ 2 ≤ (7 / 4) ^ 2 := by nlinarith
  have ha1 : (3 / 2 + (1 / 4 : ℝ) * Real.cos t) ^ 2 ≤ (7 / 4) ^ 2 := by nlinarith
  have hxsq := oqcqp_coord_sq_sum_le hx
  simp only [Matrix.toLpLin_apply, oqcqpA, Matrix.mulVec_diagonal, mul_pow]
  change (1 + (1 / 4 : ℝ) * Real.sin t) ^ 2 * x 0 ^ 2 +
    (3 / 2 + (1 / 4 : ℝ) * Real.cos t) ^ 2 * x 1 ^ 2 ≤ (7 / 2) ^ 2
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma norm_oqcqpB_le (t : ℕ) : ‖oqcqpB t‖ ≤ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hc1 := Real.neg_one_le_cos (t : ℝ); have hc2 := Real.cos_le_one (t : ℝ)
  change (1 + (1 / 4 : ℝ) * Real.cos t) ^ 2 + (-(1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2; nlinarith

private lemma norm_oqcqpC_mul_le (t : ℕ) (i : Fin 2) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ ≤ 2) : ‖(oqcqpC t i).toEuclideanLin x‖ ≤ 5 / 2 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hs1 := Real.neg_one_le_sin (t : ℝ); have hs2 := Real.sin_le_one (t : ℝ)
  have hc1 := Real.neg_one_le_cos (t : ℝ); have hc2 := Real.cos_le_one (t : ℝ)
  have hs : (1 + (1 / 4 : ℝ) * Real.sin t) ^ 2 ≤ (5 / 4) ^ 2 := by nlinarith
  have hc : (1 + (1 / 4 : ℝ) * Real.cos t) ^ 2 ≤ (5 / 4) ^ 2 := by nlinarith
  have hxsq := oqcqp_coord_sq_sum_le hx
  fin_cases i
  · simp only [Matrix.toLpLin_apply, oqcqpC, Matrix.mulVec_diagonal, mul_pow]
    change (1 + (1 / 4 : ℝ) * Real.sin t) ^ 2 * x 0 ^ 2 + (1 / 2 : ℝ) ^ 2 * x 1 ^ 2 ≤ (5 / 2) ^ 2
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  · simp only [Matrix.toLpLin_apply, oqcqpC, Matrix.mulVec_diagonal, mul_pow]
    change (1 / 2 : ℝ) ^ 2 * x 0 ^ 2 + (1 + (1 / 4 : ℝ) * Real.cos t) ^ 2 * x 1 ^ 2 ≤ (5 / 2) ^ 2
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma norm_oqcqpD_le (t : ℕ) (i : Fin 2) : ‖oqcqpD t i‖ ≤ 1 := by
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hs1 := Real.neg_one_le_sin (t : ℝ); have hs2 := Real.sin_le_one (t : ℝ)
  have hc1 := Real.neg_one_le_cos (t : ℝ); have hc2 := Real.cos_le_one (t : ℝ)
  fin_cases i
  · change (1 / 2 + (1 / 4 : ℝ) * Real.cos t) ^ 2 + (-(1 / 4 : ℝ)) ^ 2 ≤ 1 ^ 2; nlinarith
  · change (-(1 / 4 : ℝ)) ^ 2 + (1 / 2 + (1 / 4 : ℝ) * Real.sin t) ^ 2 ≤ 1 ^ 2; nlinarith

/-- Convexity and uniform subgradient bounds (`κf = 6`, `κg = 4`) for the concrete delayed
OQCQP witness for every horizon `T : ℕ`. -/
theorem hasBoundedSubgrad_oqcqp (T : ℕ) : HasBoundedSubgrad oqcqpBall oqcqpF oqcqpG T 6 4 := by
  rw [hasBoundedSubgrad_def]
  refine ⟨by norm_num, by norm_num, fun t _ ↦ ⟨?_, fun i ↦ ?_, fun x hx ↦ ⟨?_, ?_⟩⟩⟩
  · exact convexOn_quadFormObj (oqcqpA_posDef t).posSemidef (oqcqpB t) 0
  · exact convexOn_quadFormObj (oqcqpC_posDef t i).posSemidef (oqcqpD t i) (oqcqpE t i)
  · intro u hu
    rw [(hilbertSubdiff_quadFormObj (oqcqpA_posDef t).posSemidef (oqcqpB t) 0 x u).mp hu]
    rw [oqcqpBall, Metric.mem_closedBall, dist_zero_right] at hx
    exact (norm_add_le _ _).trans (by linarith [norm_oqcqpA_mul_le t hx, norm_oqcqpB_le t])
  · intro i v hv
    rw [(hilbertSubdiff_quadFormObj (oqcqpC_posDef t i).posSemidef
      (oqcqpD t i) (oqcqpE t i) x v).mp hv]
    rw [oqcqpBall, Metric.mem_closedBall, dist_zero_right] at hx
    exact (norm_add_le _ _).trans (by linarith [norm_oqcqpC_mul_le t i hx, norm_oqcqpD_le t i])

/-- Uniform Slater's condition (`ε₀ = 1`) at `oqcqpSlater` for the concrete OQCQP witness for
every `T : ℕ`. -/
theorem hasSlaterPoint_oqcqp (T : ℕ) : HasSlaterPoint oqcqpBall oqcqpG T 1 oqcqpSlater := by
  rw [hasSlaterPoint_def]
  refine ⟨one_pos, oqcqpSlater_mem_oqcqpBall, fun t _ i ↦ ?_⟩
  simp only [oqcqpG_apply, quadFormObj_apply, oqcqpE]; linarith

/-- Global plain-model verification (`νg = 12`) for the concrete OQCQP witness for every
`T : ℕ`. -/
theorem isGlobalLowerModel_oqcqp_plain (T : ℕ) :
    IsGlobalLowerModel oqcqpBall oqcqpF oqcqpG (plainModelF oqcqpF) (plainModelG oqcqpG) T 12 := by
  have hSub := (hasBoundedSubgrad_def oqcqpBall oqcqpF oqcqpG T 6 4).mp (hasBoundedSubgrad_oqcqp T)
  refine isGlobalLowerModel_plainModel (by norm_num)
    (fun t ht ↦ (hSub.2.2 t ht).1) (fun t ht ↦ (hSub.2.2 t ht).2.1) fun t _ y hy ↦ ?_
  rw [oqcqpBall, Metric.mem_closedBall, dist_zero_right] at hy
  have hsl_norm : ‖oqcqpSlater‖ ≤ 1 := by
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
    simp [oqcqpSlater]; norm_num
  have hsl_norm2 : ‖oqcqpSlater‖ ≤ 2 := hsl_norm.trans one_le_two
  have hcoord : ∀ i : Fin 2, |oqcqpG t y i| ≤ 8 := fun i ↦ by
    have hyC : |⟪y, (oqcqpC t i).toEuclideanLin y⟫_ℝ| ≤ 5 :=
      (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg y, norm_oqcqpC_mul_le t i hy])
    have hyD : |⟪oqcqpD t i, y⟫_ℝ| ≤ 2 := (abs_real_inner_le_norm _ _).trans
      (by nlinarith [norm_nonneg (oqcqpD t i), norm_nonneg y, norm_oqcqpD_le t i])
    have hsC : |⟪oqcqpSlater, (oqcqpC t i).toEuclideanLin oqcqpSlater⟫_ℝ| ≤ 5 / 2 :=
      (abs_real_inner_le_norm _ _).trans
        (by nlinarith [norm_nonneg oqcqpSlater, norm_oqcqpC_mul_le t i hsl_norm2])
    have hsD : |⟪oqcqpD t i, oqcqpSlater⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm _ _).trans
      (by nlinarith [norm_nonneg (oqcqpD t i), norm_nonneg oqcqpSlater, norm_oqcqpD_le t i])
    have hE : |oqcqpE t i| ≤ 13 / 4 := by
      dsimp only [oqcqpE]; rw [abs_neg]
      have ha1 := abs_add_le ((1 / 2 : ℝ) * ⟪oqcqpSlater,
        (oqcqpC t i).toEuclideanLin oqcqpSlater⟫_ℝ + ⟪oqcqpD t i, oqcqpSlater⟫_ℝ) 1
      have ha2 := abs_add_le ((1 / 2 : ℝ) * ⟪oqcqpSlater,
        (oqcqpC t i).toEuclideanLin oqcqpSlater⟫_ℝ) ⟪oqcqpD t i, oqcqpSlater⟫_ℝ
      rw [abs_one] at ha1; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at ha2
      linarith
    simp only [oqcqpG_apply, quadFormObj_apply]
    have ha1 := abs_add_le
      ((1 / 2 : ℝ) * ⟪y, (oqcqpC t i).toEuclideanLin y⟫_ℝ + ⟪oqcqpD t i, y⟫_ℝ) (oqcqpE t i)
    have ha2 := abs_add_le ((1 / 2 : ℝ) * ⟪y, (oqcqpC t i).toEuclideanLin y⟫_ℝ) ⟪oqcqpD t i, y⟫_ℝ
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at ha2; linarith
  have hnorm := euclideanSpace_norm_le_of_coord_abs_le (by norm_num : (0 : ℝ) ≤ 8) hcoord
  have hsqrt2 : √(2 : ℝ) * 8 ≤ 12 := by
    rw [← sq_le_sq₀ (by positivity) (by norm_num), mul_pow, Real.sq_sqrt zero_le_two]; norm_num
  exact hnorm.trans (by simpa using hsqrt2)

/-- The concrete OQCQP objective Hessian varies genuinely between `t = 0` and `t = 1`. -/
theorem oqcqpA_zero_ne_one : oqcqpA 0 ≠ oqcqpA 1 := by
  intro h; have h00 := congr_fun (congr_fun h 0) 0
  have hsin : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  simp [oqcqpA] at h00; linarith

end OnlineQCQP

end Papers.arxiv_2205_09571
