module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Zamolo, Davide Miotti, Enrico
   Nobile, "Accurate Stabilization Techniques for RBF-FD Meshless Discretizations with Neumann
   Boundary Conditions", arXiv:2207.06725 (v1), https://arxiv.org/abs/2207.06725v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2207_06725.CardinalLebesgue
public import Papers.arxiv_2207_06725.NeumannSchur
public import Papers.arxiv_2207_06725.OptimalDirections

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-! # Stabilization Techniques, Adjoint Boundary Sensitivities, and Planar Benchmark

Optimal-direction boundary node selection (`sections/Techniques.tex` `\label{sss:dot_product}`,
`\label{eq:dot_product}` and `sections/Appendix2.tex` `\label{App_comput_cost}`), adjoint
differentiation of the boundary Lebesgue placement cost (`sections/Appendix3.tex`
`\label{eq:card_no_poly}`–`\label{eq:adjoint_sensitivities}`), and a joint 2D non-collinear RBF-FD
Neumann benchmark from `arXiv:2207.06725v1` under standard Lean axioms. -/

public noncomputable section
namespace Papers.arxiv_2207_06725
open Filter Topology Matrix Set
open scoped InnerProductSpace Matrix
local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Boundary Node Selection Based on Optimal Directions -/

section BoundaryNodeSelection
variable {d : ℕ}

/-- Criterion `|⟪nActual, nOpt⟫_ℝ| < dMin` for discarding a boundary node whose normal `nActual`
deviates from the optimal direction `nOpt`. -/
def discardBoundaryNode (nActual nOpt : Euc[d]) (dMin : ℝ) : Prop := |⟪nActual, nOpt⟫_ℝ| < dMin
theorem discardBoundaryNode_def (nActual nOpt : Euc[d]) (dMin : ℝ) :
    discardBoundaryNode nActual nOpt dMin = (|⟪nActual, nOpt⟫_ℝ| < dMin) := by rfl
@[simp, grind =] theorem discardBoundaryNode_iff (nActual nOpt : Euc[d]) (dMin : ℝ) :
    discardBoundaryNode nActual nOpt dMin ↔ |⟪nActual, nOpt⟫_ℝ| < dMin := by rfl

/-- Complementary criterion `dMin ≤ |⟪nActual, nOpt⟫_ℝ|` for retaining a boundary node. -/
def keepBoundaryNode (nActual nOpt : Euc[d]) (dMin : ℝ) : Prop := dMin ≤ |⟪nActual, nOpt⟫_ℝ|
theorem keepBoundaryNode_def (nActual nOpt : Euc[d]) (dMin : ℝ) :
    keepBoundaryNode nActual nOpt dMin = (dMin ≤ |⟪nActual, nOpt⟫_ℝ|) := by rfl
@[simp, grind =] theorem keepBoundaryNode_iff (nActual nOpt : Euc[d]) (dMin : ℝ) :
    keepBoundaryNode nActual nOpt dMin ↔ dMin ≤ |⟪nActual, nOpt⟫_ℝ| := by rfl

/-- Logical complementarity between `discardBoundaryNode` and `keepBoundaryNode`. -/
theorem not_discardBoundaryNode_iff_keepBoundaryNode (nActual nOpt : Euc[d])
    (dMin : ℝ) : ¬ discardBoundaryNode nActual nOpt dMin ↔ keepBoundaryNode nActual nOpt dMin := by
  exact not_lt

/-- Sign-reversal invariance of `discardBoundaryNode` in the physical normal vector. -/
theorem discardBoundaryNode_neg_left (nActual nOpt : Euc[d]) (dMin : ℝ) :
    discardBoundaryNode (-nActual) nOpt dMin ↔ discardBoundaryNode nActual nOpt dMin := by simp

/-- Sign-reversal invariance of `discardBoundaryNode` in the optimal normal direction. -/
theorem discardBoundaryNode_neg_right (nActual nOpt : Euc[d]) (dMin : ℝ) :
    discardBoundaryNode nActual (-nOpt) dMin ↔ discardBoundaryNode nActual nOpt dMin := by simp

/-- Sign-reversal invariance of `keepBoundaryNode` in the physical normal vector. -/
theorem keepBoundaryNode_neg_left (nActual nOpt : Euc[d]) (dMin : ℝ) :
    keepBoundaryNode (-nActual) nOpt dMin ↔ keepBoundaryNode nActual nOpt dMin := by simp

/-- Sign-reversal invariance of `keepBoundaryNode` in the optimal normal direction. -/
theorem keepBoundaryNode_neg_right (nActual nOpt : Euc[d]) (dMin : ℝ) :
    keepBoundaryNode nActual (-nOpt) dMin ↔ keepBoundaryNode nActual nOpt dMin := by simp

private lemma normalDeriv_smul_dir (F : Euc[d] → ℝ) (xk nk : Euc[d]) (c : ℝ) :
    normalDeriv F xk (c • nk) = c * normalDeriv F xk nk := by
  rw [normalDeriv_def, map_smul, smul_eq_mul, ← normalDeriv_def]

private lemma interpMatrix_signFlip_normal {ιI ιB ιP : Type*} [Fintype ιI] [Fintype ιB]
    [Fintype ιP] [DecidableEq ιI] [DecidableEq ιB] [DecidableEq ιP] (Φ : ℝ → ℝ)
    (xI : ιI → Euc[d]) (xB nB : ιB → Euc[d]) (p : ιP → Euc[d] → ℝ) (σ : ιB → ℝ) :
    interpMatrix Φ xI xB (fun k ↦ σ k • nB k) p =
      Matrix.diagonal (Sum.elim (Sum.elim (fun _ : ιI ↦ 1) σ) (fun _ : ιP ↦ 1)) *
        interpMatrix Φ xI xB nB p := by
  have hpi : ∀ (n' : ιB → Euc[d]) i j, polyBCMatrix xI xB n' p (Sum.inl i) j = p j (xI i) :=
    fun n' i j ↦ by rw [polyBCMatrix_def]; exact polyInternalBlock_apply xI p i j
  have hpb : ∀ (n' : ιB → Euc[d]) k j,
      polyBCMatrix xI xB n' p (Sum.inr k) j = normalDeriv (p j) (xB k) (n' k) :=
    fun n' k j ↦ by rw [polyBCMatrix_def]; exact polyBoundaryDerivBlock_apply xB n' p k j
  ext ((i | k) | j) ((i' | k') | j')
  · simp [interpMatrix_def, rbfBCMatrix_def, Matrix.diagonal_mul]
  · simp [interpMatrix_def, rbfBCMatrix_def, Matrix.diagonal_mul]
  · simp [interpMatrix_def, Matrix.diagonal_mul, hpi]
  · simp [interpMatrix_def, rbfBCMatrix_def, Matrix.diagonal_mul, rbfBoundaryInternalBlock_apply,
      normalDeriv_smul_dir]
  · simp [interpMatrix_def, rbfBCMatrix_def, Matrix.diagonal_mul, rbfBoundaryBlock_apply,
      normalDeriv_smul_dir]
  · simp [interpMatrix_def, Matrix.diagonal_mul, hpb, normalDeriv_smul_dir]
  · simp [interpMatrix_def, Matrix.diagonal_mul]
  · simp [interpMatrix_def, Matrix.diagonal_mul]
  · simp [interpMatrix_def, Matrix.diagonal_mul]

private lemma cardinalFun_signFlip_normal {ιI ιB ιP : Type*} [Fintype ιI] [Fintype ιB]
    [Fintype ιP] [DecidableEq ιI] [DecidableEq ιB] [DecidableEq ιP] {Φ : ℝ → ℝ}
    {xI : ιI → Euc[d]} {xB nB : ιB → Euc[d]} {p : ιP → Euc[d] → ℝ} {σ : ιB → ℝ}
    (hM : IsUnit (interpMatrix Φ xI xB nB p).det) (hσ : ∀ k, σ k = 1 ∨ σ k = -1) (x : Euc[d]) :
    (∀ i : ιI, cardinalFun Φ xI xB (fun k ↦ σ k • nB k) p (Sum.inl i) x =
        cardinalFun Φ xI xB nB p (Sum.inl i) x) ∧
      ∀ k : ιB, cardinalFun Φ xI xB (fun l ↦ σ l • nB l) p (Sum.inr k) x =
        σ k * cardinalFun Φ xI xB nB p (Sum.inr k) x := by
  let dVec : (ιI ⊕ ιB) ⊕ ιP → ℝ := Sum.elim (Sum.elim (fun _ ↦ 1) σ) (fun _ ↦ 1)
  let D := Matrix.diagonal dVec
  have hsq : ∀ r, dVec r * dVec r = 1 := by
    rintro ((_ | k) | _) <;> [norm_num [dVec]; (rcases hσ k with h | h <;> simp [dVec, h]);
      norm_num [dVec]]
  have hD_sq : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext r s
    by_cases h : r = s <;> simp [Matrix.one_apply, h, hsq]
  let nB' : ιB → Euc[d] := fun k ↦ σ k • nB k
  have hM' : IsUnit (interpMatrix Φ xI xB nB' p).det := by
    rw [interpMatrix_signFlip_normal, Matrix.det_mul]
    exact (Matrix.isUnit_det_of_left_inverse hD_sq).mul hM
  have hMT' := Matrix.isUnit_det_transpose _ hM'
  let c := Sum.elim (fun s ↦ cardinalFun Φ xI xB nB p s x) (cardinalPolyMult Φ xI xB nB p · x)
  let c' := Sum.elim (fun s ↦ cardinalFun Φ xI xB nB' p s x) (cardinalPolyMult Φ xI xB nB' p · x)
  have h1 : (interpMatrix Φ xI xB nB' p)ᵀ *ᵥ c' = (interpMatrix Φ xI xB nB' p)ᵀ *ᵥ (D *ᵥ c) := by
    rw [transpose_interpMatrix_mulVec_cardinal hM' x, interpMatrix_signFlip_normal,
      Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      hD_sq, Matrix.mul_one, transpose_interpMatrix_mulVec_cardinal hM x]
  have heq : c' = D *ᵥ c := by
    calc c' = ((interpMatrix Φ xI xB nB' p)ᵀ)⁻¹ *ᵥ ((interpMatrix Φ xI xB nB' p)ᵀ *ᵥ c') := by
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMT', Matrix.one_mulVec]
      _ = D *ᵥ c := by
            rw [h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMT', Matrix.one_mulVec]
  refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩
  · simpa [c, c', nB', D, dVec, Matrix.mulVec_diagonal] using congrFun heq (Sum.inl (Sum.inl i))
  · simpa [c, c', nB', D, dVec, Matrix.mulVec_diagonal] using congrFun heq (Sum.inl (Sum.inr k))

/-- Reversing arbitrary subsets of boundary normals (`σ k ∈ {1, -1}`) leaves the RBF-FD Neumann
interpolant invariant. -/
theorem neumannInterpolant_signFlip_normal {ιI ιB ιP : Type*} [Fintype ιI] [Fintype ιB]
    [Fintype ιP] [DecidableEq ιI] [DecidableEq ιB] [DecidableEq ιP] {Φ : ℝ → ℝ}
    {xI : ιI → Euc[d]} {xB nB : ιB → Euc[d]} {p : ιP → Euc[d] → ℝ} {σ : ιB → ℝ}
    (hM : IsUnit (interpMatrix Φ xI xB nB p).det) (hσ : ∀ k, σ k = 1 ∨ σ k = -1)
    (u : Euc[d] → ℝ) : neumannInterpolant Φ xI xB (fun k ↦ σ k • nB k) p u =
      neumannInterpolant Φ xI xB nB p u := by
  ext x; obtain ⟨hI, hB⟩ := cardinalFun_signFlip_normal hM hσ x
  rw [neumannInterpolant_eq_cardinalExpansion, neumannInterpolant_eq_cardinalExpansion]
  congr 1; · exact Finset.sum_congr rfl fun i _ ↦ by rw [hI i]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsq : σ k * σ k = 1 := by rcases hσ k with h | h <;> simp [h]
  rw [normalDeriv_smul_dir, hB k]
  linear_combination normalDeriv u (xB k) (nB k) * cardinalFun Φ xI xB nB p (Sum.inr k) x * hsq

/-- Quantitative determinant lower bound and non-singularity when a single boundary node satisfies
`keepBoundaryNode` with positive threshold `0 < dMin`. -/
theorem abs_det_oneBoundaryMatrix_ge_of_keep {ιI : Type*} [Fintype ιI] [DecidableEq ιI]
    {Φ : ℝ → ℝ} (hΦ0 : HasDerivAt Φ 0 0) (hΦ : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ Φ r)
    {xI : ιI → Euc[d]} {xB0 n : Euc[d]} {dMin : ℝ} (hv : oneBoundaryOptimalVec Φ xI xB0 ≠ 0)
    (hdMin : 0 < dMin) (hkeep : keepBoundaryNode n
      (‖oneBoundaryOptimalVec Φ xI xB0‖⁻¹ • oneBoundaryOptimalVec Φ xI xB0) dMin) :
    dMin * ‖oneBoundaryOptimalVec Φ xI xB0‖ ≤ |(oneBoundaryMatrix Φ xI xB0 n).det| ∧
      IsUnit (oneBoundaryMatrix Φ xI xB0 n).det := by
  set v := oneBoundaryOptimalVec Φ xI xB0; have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [keepBoundaryNode_iff, inner_smul_right, real_inner_comm v n, abs_mul, abs_inv, abs_norm,
    ← det_oneBoundaryMatrix_eq_inner hΦ0 hΦ xI xB0 n] at hkeep
  have hbound : dMin * ‖v‖ ≤ |(oneBoundaryMatrix Φ xI xB0 n).det| :=
    (mul_le_mul_of_nonneg_right hkeep hv_pos.le).trans_eq <| by
      rw [mul_comm ‖v‖⁻¹, mul_assoc, inv_mul_cancel₀ hv_pos.ne', mul_one]
  exact ⟨hbound, isUnit_iff_ne_zero.mpr (abs_pos.mp ((mul_pos hdMin hv_pos).trans_le hbound))⟩

/-- Optimal-direction boundary node selection unconditionally rules out singular local matrices for
every `0 < dMin`: either the retained single-boundary matrix satisfies `dMin * ‖v‖ ≤ |det|` and is
nonsingular, or dropping the boundary row and column yields the nonsingular `rbfInternalBlock`. -/
theorem isUnit_after_approach1_selection {ιI : Type*} [Fintype ιI] [DecidableEq ιI]
    {Φ : ℝ → ℝ} (hΦ0 : HasDerivAt Φ 0 0) (hΦ : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ Φ r)
    {xI : ιI → Euc[d]} (hII : IsUnit (rbfInternalBlock Φ xI).det)
    {xB0 : Euc[d]} (hv : oneBoundaryOptimalVec Φ xI xB0 ≠ 0) {dMin : ℝ} (hdMin : 0 < dMin)
    (n : Euc[d]) :
    let nOpt := ‖oneBoundaryOptimalVec Φ xI xB0‖⁻¹ • oneBoundaryOptimalVec Φ xI xB0
    (keepBoundaryNode n nOpt dMin ∧
        dMin * ‖oneBoundaryOptimalVec Φ xI xB0‖ ≤ |(oneBoundaryMatrix Φ xI xB0 n).det| ∧
        IsUnit (oneBoundaryMatrix Φ xI xB0 n).det) ∨
      (discardBoundaryNode n nOpt dMin ∧
        (oneBoundaryMatrix Φ xI xB0 n).submatrix Sum.inl Sum.inl = rbfInternalBlock Φ xI ∧
        IsUnit ((oneBoundaryMatrix Φ xI xB0 n).submatrix Sum.inl Sum.inl).det) := by
  intro nOpt; rcases le_or_gt dMin |⟪n, nOpt⟫_ℝ| with hle | hlt
  · exact Or.inl ⟨hle, abs_det_oneBoundaryMatrix_ge_of_keep hΦ0 hΦ hv hdMin hle⟩
  · have hsub : (oneBoundaryMatrix Φ xI xB0 n).submatrix Sum.inl Sum.inl = rbfInternalBlock Φ xI :=
      by ext i j; simp [oneBoundaryMatrix_def, rbfBCMatrix_def]
    exact Or.inr ⟨hlt, hsub, hsub ▸ hII⟩

/-- Column restriction of `internalCardinalMatrix` commutes with reindexing boundary nodes. -/
theorem internalCardinalMatrix_submatrix {ιI ιB ιB' : Type*} [Fintype ιI] [DecidableEq ιI]
    (Φ : ℝ → ℝ) (xI : ιI → Euc[d]) (xB : ιB → Euc[d]) (f : ιB' → ιB) :
    (internalCardinalMatrix Φ xI xB).submatrix id f = internalCardinalMatrix Φ xI (xB ∘ f) := by
  ext i k; simp [internalCardinalMatrix_def, Matrix.mul_apply]

/-- Iterative elimination of boundary nodes along `f` commutes with `boundaryGradDiffDMatrix`, so
`G_BB` need only be computed once before deleting rows and columns of discarded boundary nodes. -/
theorem boundaryGradDiffDMatrix_submatrix {ιI ιB ιB' : Type*} [Fintype ιI] [DecidableEq ιI]
    (Φ : ℝ → ℝ) (xI : ιI → Euc[d]) (xB : ιB → Euc[d]) (f : ιB' → ιB) :
    (boundaryGradDiffDMatrix Φ xI xB).submatrix f f = boundaryGradDiffDMatrix Φ xI (xB ∘ f) := by
  refine Matrix.ext fun k l ↦ ?_
  rw [Matrix.submatrix_apply, boundaryGradDiffDMatrix_def, boundaryGradDiffDMatrix_def,
    Matrix.sub_apply, Matrix.sub_apply]
  congr 1; · simp [geomDMatrixBB_apply]
  simp only [dmatMul_apply, geomDMatrixBI_apply, Function.comp_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← internalCardinalMatrix_submatrix Φ xI xB f, Matrix.submatrix_apply, id_eq]

/-- Deleting boundary rows and columns of `rbfBCMatrix` along `f` yields `rbfBCMatrix` on the
restricted boundary stencil `(xB ∘ f, nB ∘ f)`. -/
theorem rbfBCMatrix_submatrix_boundary {ιI ιB ιB' : Type*}
    (Φ : ℝ → ℝ) (xI : ιI → Euc[d]) (xB nB : ιB → Euc[d]) (f : ιB' → ιB) :
    (rbfBCMatrix Φ xI xB nB).submatrix (Sum.map id f) (Sum.map id f) =
      rbfBCMatrix Φ xI (xB ∘ f) (nB ∘ f) := by ext (i | k) (j | l) <;> simp [rbfBCMatrix_def]
end BoundaryNodeSelection

/-! ### 2. Boundary Placement Cost Functional and Adjoint Sensitivities -/

section BoundaryPerturbation
variable {d : ℕ} {ιB : Type*} [DecidableEq ιB]

/-- Coordinate perturbation of boundary node `j` along axis `η`, setting coordinate `η` of `xB j`
to `t` while holding all remaining coordinates and boundary nodes fixed. -/
def perturbBoundaryCoord (xB : ιB → Euc[d]) (j : ιB) (η : Fin d) (t : ℝ) : ιB → Euc[d] :=
  Function.update xB j (xB j + (t - xB j η) • EuclideanSpace.single η (1 : ℝ))
theorem perturbBoundaryCoord_def (xB : ιB → Euc[d]) (j : ιB) (η : Fin d) (t : ℝ) :
    perturbBoundaryCoord xB j η t =
      Function.update xB j (xB j + (t - xB j η) • EuclideanSpace.single η (1 : ℝ)) := by rfl
@[simp, grind =] theorem perturbBoundaryCoord_self (xB : ιB → Euc[d]) (j : ιB) (η : Fin d) :
    perturbBoundaryCoord xB j η (xB j η) = xB := by simp [perturbBoundaryCoord_def]
@[simp, grind =] theorem perturbBoundaryCoord_same (xB : ιB → Euc[d]) (j : ιB) (η : Fin d)
    (t : ℝ) : perturbBoundaryCoord xB j η t j =
      xB j + (t - xB j η) • EuclideanSpace.single η (1 : ℝ) := by simp [perturbBoundaryCoord_def]
@[simp, grind =] theorem perturbBoundaryCoord_ne (xB : ιB → Euc[d]) {j k : ιB} (h : k ≠ j)
    (η : Fin d) (t : ℝ) : perturbBoundaryCoord xB j η t k = xB k := by
  simp [perturbBoundaryCoord_def, h]

private lemma differentiableAt_radial_and_normal_perturb {ιI : Type*} {Φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hΦ0 : HasDerivAt Φ 0 0) {xI : ιI → Euc[d]} {xB : ιB → Euc[d]}
    (hinj : Function.Injective (Sum.elim xI xB)) (j : ιB) (η : Fin d) (u v : ιI ⊕ ιB) (n : Euc[d]) :
    DifferentiableAt ℝ (fun t ↦ radialBasis Φ (Sum.elim xI (perturbBoundaryCoord xB j η t) v)
      (Sum.elim xI (perturbBoundaryCoord xB j η t) u)) (xB j η) ∧
    DifferentiableAt ℝ (fun t ↦ normalDeriv
      (radialBasis Φ (Sum.elim xI (perturbBoundaryCoord xB j η t) v))
      (Sum.elim xI (perturbBoundaryCoord xB j η t) u) n) (xB j η) := by
  let t0 : ℝ := xB j η
  have hpt : ∀ s : ιI ⊕ ιB, ∃ a w : Euc[d], ∀ t : ℝ,
      Sum.elim xI (perturbBoundaryCoord xB j η t) s = a + (t - t0) • w := by
    rintro (i | l); · exact ⟨xI i, 0, fun _ ↦ by simp⟩
    by_cases hlj : l = j
    · subst hlj; exact ⟨xB l, EuclideanSpace.single η 1, fun _ ↦ by simp [t0]⟩
    · exact ⟨xB l, 0, fun _ ↦ by simp [hlj]⟩
  obtain ⟨a1, w1, h1⟩ := hpt u; obtain ⟨a2, w2, h2⟩ := hpt v
  obtain ⟨δ0, w, hδ⟩ : ∃ δ0 w : Euc[d], ∀ t : ℝ,
      Sum.elim xI (perturbBoundaryCoord xB j η t) u -
        Sum.elim xI (perturbBoundaryCoord xB j η t) v = δ0 + (t - t0) • w :=
    ⟨a1 - a2, w1 - w2, fun t ↦ by rw [h1 t, h2 t, smul_sub]; abel⟩
  have hδ_diff : DifferentiableAt ℝ (fun t : ℝ ↦ δ0 + (t - t0) • w) t0 :=
    (differentiableAt_const δ0).add
      ((differentiableAt_id.sub (differentiableAt_const t0)).smul_const w)
  have hrad : DifferentiableAt ℝ
      (fun t ↦ radialBasis Φ (Sum.elim xI (perturbBoundaryCoord xB j η t) v)
        (Sum.elim xI (perturbBoundaryCoord xB j η t) u)) t0 := by
    have heq : (fun t ↦ radialBasis Φ (Sum.elim xI (perturbBoundaryCoord xB j η t) v)
        (Sum.elim xI (perturbBoundaryCoord xB j η t) u)) =
        (radialBasis Φ 0) ∘ fun t ↦ δ0 + (t - t0) • w := by ext t; simp [hδ t]
    exact heq ▸ ((contDiff_one_radialBasis (hΦ.of_le (by norm_num)) hΦ0.deriv 0).differentiable
      one_ne_zero _).comp t0 hδ_diff
  refine ⟨hrad, ?_⟩
  by_cases huv : u = v
  · subst huv
    exact (funext fun _ ↦ normalDeriv_radialBasis_self hΦ0 _ n) ▸ differentiableAt_const 0
  · have hδ0_ne : δ0 ≠ 0 :=
      (show δ0 = Sum.elim xI xB u - Sum.elim xI xB v by simpa [t0] using (hδ t0).symm) ▸
        sub_ne_zero.mpr (hinj.ne huv)
    have hnorm_diff : DifferentiableAt ℝ (fun t : ℝ ↦ ‖δ0 + (t - t0) • w‖) t0 :=
      (TauCeti.hasFDerivAt_norm_of_ne (by simpa using hδ0_ne)).differentiableAt.comp t0 hδ_diff
    have hnorm0_ne : ‖δ0 + (t0 - t0) • w‖ ≠ 0 := by simpa using norm_ne_zero_iff.mpr hδ0_ne
    have hlin : DifferentiableAt ℝ (fun t : ℝ ↦ ⟪δ0, n⟫_ℝ + (t - t0) * ⟪w, n⟫_ℝ) t0 :=
      (differentiableAt_const _).add
        ((differentiableAt_id.sub (differentiableAt_const t0)).mul_const _)
    refine (((hΦ.differentiable_deriv_two _).comp t0 hnorm_diff).mul
      ((hnorm_diff.inv hnorm0_ne).mul hlin)).congr_of_eventuallyEq ?_
    filter_upwards [hδ_diff.continuousAt.eventually_ne (by simpa using hδ0_ne)] with t ht
    have hne_t : Sum.elim xI (perturbBoundaryCoord xB j η t) u ≠
        Sum.elim xI (perturbBoundaryCoord xB j η t) v := sub_ne_zero.mp (by simpa [hδ t] using ht)
    rw [normalDeriv_radialBasis_of_ne hne_t (hΦ.differentiable (by norm_num) _).hasDerivAt,
      unitDir_def, inner_smul_left, RCLike.conj_to_real, hδ t, inner_add_left, inner_smul_left,
      RCLike.conj_to_real]
    rfl
end BoundaryPerturbation

section PlacementSensitivities
variable {d : ℕ} {ιI ιB : Type*} [Fintype ιI] [Fintype ιB] [DecidableEq ιI] [DecidableEq ιB]

/-- Bare-RBF cardinal vector `ψ(x) = ((rbfBCMatrix Φ xI xB nB)ᵀ)⁻¹ *ᵥ φ(x)` without polynomial
augmentation. -/
def bareCardinalVec (Φ : ℝ → ℝ) (xI : ιI → Euc[d]) (xB nB : ιB → Euc[d]) (x : Euc[d]) :
    ιI ⊕ ιB → ℝ := ((rbfBCMatrix Φ xI xB nB)ᵀ)⁻¹ *ᵥ fun s ↦ radialBasis Φ (Sum.elim xI xB s) x
theorem bareCardinalVec_def (Φ : ℝ → ℝ) (xI : ιI → Euc[d]) (xB nB : ιB → Euc[d]) (x : Euc[d]) :
    bareCardinalVec Φ xI xB nB x =
      ((rbfBCMatrix Φ xI xB nB)ᵀ)⁻¹ *ᵥ fun s ↦ radialBasis Φ (Sum.elim xI xB s) x := by rfl

/-- Bare-RBF cardinal linear system `Mᵀ *ᵥ ψ(x) = φ(x)` when `det M` is a unit. -/
theorem transpose_rbfBCMatrix_mulVec_bareCardinalVec {Φ : ℝ → ℝ} {xI : ιI → Euc[d]}
    {xB nB : ιB → Euc[d]} (hM : IsUnit (rbfBCMatrix Φ xI xB nB).det) (x : Euc[d]) :
    (rbfBCMatrix Φ xI xB nB)ᵀ *ᵥ bareCardinalVec Φ xI xB nB x =
      fun s ↦ radialBasis Φ (Sum.elim xI xB s) x := by
  rw [bareCardinalVec_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_det_transpose _ hM), Matrix.one_mulVec]

/-- Identification of `bareCardinalVec` with `cardinalFun` when `ιP` is empty. -/
theorem bareCardinalVec_eq_cardinalFun {ιP : Type*} [Fintype ιP] [DecidableEq ιP] [IsEmpty ιP]
    (Φ : ℝ → ℝ) (xI : ιI → Euc[d]) (xB nB : ιB → Euc[d]) (p : ιP → Euc[d] → ℝ) (x : Euc[d])
    (s : ιI ⊕ ιB) : bareCardinalVec Φ xI xB nB x s = cardinalFun Φ xI xB nB p s x := by
  rw [bareCardinalVec_def, cardinalFun_of_isEmpty_poly]

/-- Boundary Lebesgue placement cost functional `F(xB) = ∑ k : ιB, ∑ i : ιI, |ψ_{inl i}(xB k)|`. -/
def boundaryLebesgueCost (Φ : ℝ → ℝ) (xI : ιI → Euc[d]) (xB nB : ιB → Euc[d]) : ℝ :=
  ∑ k : ιB, ∑ i : ιI, |bareCardinalVec Φ xI xB nB (xB k) (Sum.inl i)|
theorem boundaryLebesgueCost_def (Φ : ℝ → ℝ) (xI : ιI → Euc[d]) (xB nB : ιB → Euc[d]) :
    boundaryLebesgueCost Φ xI xB nB =
      ∑ k : ιB, ∑ i : ιI, |bareCardinalVec Φ xI xB nB (xB k) (Sum.inl i)| := by rfl

/-- Equality of `boundaryLebesgueCost` with `∑ k : ιB, internalLebesgueFun Φ xI xB nB p (xB k)`
when the polynomial basis index type `ιP` is empty. -/
theorem boundaryLebesgueCost_eq_sum_internalLebesgueFun {ιP : Type*} [Fintype ιP]
    [DecidableEq ιP] [IsEmpty ιP] (Φ : ℝ → ℝ) (xI : ιI → Euc[d]) (xB nB : ιB → Euc[d])
    (p : ιP → Euc[d] → ℝ) :
    boundaryLebesgueCost Φ xI xB nB = ∑ k : ιB, internalLebesgueFun Φ xI xB nB p (xB k) := by
  rw [boundaryLebesgueCost_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [internalLebesgueFun_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [bareCardinalVec_eq_cardinalFun (p := p)]

/-- Sign vector `sgn(ψ_I(xB k))` having `Real.sign (ψ_{inl i}(xB k))` on internal indices and `0`
on boundary indices. -/
def internalSignVec (Φ : ℝ → ℝ) (xI : ιI → Euc[d]) (xB nB : ιB → Euc[d]) (k : ιB) :
    ιI ⊕ ιB → ℝ := Sum.elim (fun i ↦ Real.sign (bareCardinalVec Φ xI xB nB (xB k) (Sum.inl i))) 0
theorem internalSignVec_def (Φ : ℝ → ℝ) (xI : ιI → Euc[d]) (xB nB : ιB → Euc[d]) (k : ιB) :
    internalSignVec Φ xI xB nB k =
      Sum.elim (fun i ↦ Real.sign (bareCardinalVec Φ xI xB nB (xB k) (Sum.inl i))) 0 := by rfl
@[simp, grind =] theorem internalSignVec_inl (Φ : ℝ → ℝ) (xI : ιI → Euc[d]) (xB nB : ιB → Euc[d])
    (k : ιB) (i : ιI) : internalSignVec Φ xI xB nB k (Sum.inl i) =
      Real.sign (bareCardinalVec Φ xI xB nB (xB k) (Sum.inl i)) := by rfl
@[simp, grind =] theorem internalSignVec_inr (Φ : ℝ → ℝ) (xI : ιI → Euc[d]) (xB nB : ιB → Euc[d])
    (k l : ιB) : internalSignVec Φ xI xB nB k (Sum.inr l) = 0 := by rfl

/-- Adjoint sensitivity vector `c_k = (rbfBCMatrix Φ xI xB nB)⁻¹ *ᵥ internalSignVec Φ xI xB nB k`
associated with boundary node `k`. -/
def sensitivityAdjointVec (Φ : ℝ → ℝ) (xI : ιI → Euc[d]) (xB nB : ιB → Euc[d]) (k : ιB) :
    ιI ⊕ ιB → ℝ := (rbfBCMatrix Φ xI xB nB)⁻¹ *ᵥ internalSignVec Φ xI xB nB k
theorem sensitivityAdjointVec_def (Φ : ℝ → ℝ) (xI : ιI → Euc[d]) (xB nB : ιB → Euc[d]) (k : ιB) :
    sensitivityAdjointVec Φ xI xB nB k =
      (rbfBCMatrix Φ xI xB nB)⁻¹ *ᵥ internalSignVec Φ xI xB nB k := by rfl

/-- Adjoint linear system `M *ᵥ c_k = internalSignVec Φ xI xB nB k` when `det M` is a unit. -/
theorem rbfBCMatrix_mulVec_sensitivityAdjointVec {Φ : ℝ → ℝ} {xI : ιI → Euc[d]}
    {xB nB : ιB → Euc[d]} (hM : IsUnit (rbfBCMatrix Φ xI xB nB).det) (k : ιB) :
    rbfBCMatrix Φ xI xB nB *ᵥ sensitivityAdjointVec Φ xI xB nB k =
      internalSignVec Φ xI xB nB k := by
  rw [sensitivityAdjointVec_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM,
    Matrix.one_mulVec]

/-- Transpose-elimination identity `sgn(ψ_I(x_k)) ⬝ᵥ ((Mᵀ)⁻¹ *ᵥ w) = c_k ⬝ᵥ w`. -/
theorem internalSignVec_dotProduct_inv_transpose (Φ : ℝ → ℝ) (xI : ιI → Euc[d])
    (xB nB : ιB → Euc[d]) (k : ιB) (w : ιI ⊕ ιB → ℝ) :
    internalSignVec Φ xI xB nB k ⬝ᵥ (((rbfBCMatrix Φ xI xB nB)ᵀ)⁻¹ *ᵥ w) =
      sensitivityAdjointVec Φ xI xB nB k ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← Matrix.transpose_nonsing_inv,
    Matrix.transpose_transpose, ← sensitivityAdjointVec_def]

private lemma differentiableAt_det {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} {t0 : ℝ} (hA : ∀ r s : n, DifferentiableAt ℝ (fun t ↦ A t r s) t0) :
    DifferentiableAt ℝ (fun t ↦ (A t).det) t0 := by
  simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact DifferentiableAt.fun_sum fun σ _ ↦
    (DifferentiableAt.fun_finsetProd fun s _ ↦ hA (σ s) s).const_mul _

private lemma hasDerivAt_inv_transpose_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Matrix n n ℝ} {φ : ℝ → n → ℝ} {dM : Matrix n n ℝ} {dφ : n → ℝ} {t0 : ℝ}
    (hM : IsUnit (M t0).det) (hdM : ∀ r s : n, HasDerivAt (fun t ↦ M t r s) (dM r s) t0)
    (hdφ : ∀ s : n, HasDerivAt (fun t ↦ φ t s) (dφ s) t0) :
    HasDerivAt (fun t ↦ ((M t)ᵀ)⁻¹ *ᵥ φ t)
      (((M t0)ᵀ)⁻¹ *ᵥ (dφ - dMᵀ *ᵥ (((M t0)ᵀ)⁻¹ *ᵥ φ t0))) t0 := by
  let ψ : ℝ → n → ℝ := fun t ↦ ((M t)ᵀ)⁻¹ *ᵥ φ t
  have hAT : ∀ r s, DifferentiableAt ℝ (fun t ↦ (M t)ᵀ r s) t0 :=
    fun r s ↦ (hdM s r).differentiableAt
  have hMT_det : IsUnit ((M t0)ᵀ).det := Matrix.isUnit_det_transpose _ hM
  have hdet_diff : DifferentiableAt ℝ (fun t ↦ ((M t)ᵀ).det) t0 := differentiableAt_det hAT
  have hinv_diff : ∀ r s : n, DifferentiableAt ℝ (fun t ↦ ((M t)ᵀ)⁻¹ r s) t0 := fun r s ↦ by
    simp_rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
    refine (hdet_diff.inverse hMT_det).mul (differentiableAt_det fun i j ↦ ?_)
    by_cases his : i = s; · subst his; simp
    · simpa [his] using hAT i j
  have hψ_diff : ∀ s : n, DifferentiableAt ℝ (fun t ↦ ψ t s) t0 := fun s ↦ by
    simp_rw [ψ, Matrix.mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun u _ ↦ (hinv_diff s u).mul (hdφ u).differentiableAt
  let dψ : n → ℝ := fun s ↦ deriv (fun t ↦ ψ t s) t0
  have hdψ : ∀ s : n, HasDerivAt (fun t ↦ ψ t s) (dψ s) t0 := fun s ↦ (hψ_diff s).hasDerivAt
  have hnhds : ∀ᶠ t in 𝓝 t0, IsUnit ((M t)ᵀ).det :=
    (hdet_diff.continuousAt.eventually_ne (isUnit_iff_ne_zero.mp hMT_det)).mono
      fun _ ↦ isUnit_iff_ne_zero.mpr
  have hlin : (M t0)ᵀ *ᵥ dψ = dφ - dMᵀ *ᵥ ψ t0 := by
    ext r; simp only [Pi.sub_apply]
    have hprod : HasDerivAt (fun t ↦ ((M t)ᵀ *ᵥ ψ t) r)
        (∑ s : n, (dM s r * ψ t0 s + M t0 s r * dψ s)) t0 := by
      simp_rw [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact HasDerivAt.fun_sum fun s _ ↦ (hdM s r).mul (hdψ s)
    have hev : (fun t ↦ ((M t)ᵀ *ᵥ ψ t) r) =ᶠ[𝓝 t0] fun t ↦ φ t r :=
      hnhds.mono fun t ht ↦ by simp [ψ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ht]
    have hr := (hprod.congr_of_eventuallyEq hev.symm).unique (hdφ r)
    simp only [Finset.sum_add_distrib] at hr
    simpa [Matrix.mulVec, dotProduct, eq_sub_iff_add_eq'] using hr
  have hdψ_eq : dψ = ((M t0)ᵀ)⁻¹ *ᵥ (dφ - dMᵀ *ᵥ ψ t0) := by
    rw [← hlin, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMT_det, Matrix.one_mulVec]
  rw [← hdψ_eq, hasDerivAt_pi]; exact hdψ

/-- Implicit-differentiation formula for the partial derivative of `bareCardinalVec` at boundary
node `k` with respect to coordinate `η` of boundary node `j`. -/
theorem hasDerivAt_bareCardinalVec_boundaryCoord {Φ : ℝ → ℝ} {xI : ιI → Euc[d]}
    {xB nB : ιB → Euc[d]} {dM : Matrix (ιI ⊕ ιB) (ιI ⊕ ιB) ℝ} {dφ : ιI ⊕ ιB → ℝ}
    (j k : ιB) (η : Fin d) (hM : IsUnit (rbfBCMatrix Φ xI xB nB).det)
    (hM_deriv : ∀ r s : ιI ⊕ ιB,
      HasDerivAt (fun t ↦ rbfBCMatrix Φ xI (perturbBoundaryCoord xB j η t) nB r s)
        (dM r s) (xB j η))
    (hφ_deriv : ∀ s : ιI ⊕ ιB, HasDerivAt
      (fun t ↦ radialBasis Φ (Sum.elim xI (perturbBoundaryCoord xB j η t) s)
        (perturbBoundaryCoord xB j η t k)) (dφ s) (xB j η)) :
    HasDerivAt (fun t ↦ bareCardinalVec Φ xI (perturbBoundaryCoord xB j η t) nB
      (perturbBoundaryCoord xB j η t k))
      (((rbfBCMatrix Φ xI xB nB)ᵀ)⁻¹ *ᵥ (dφ - dMᵀ *ᵥ bareCardinalVec Φ xI xB nB (xB k)))
      (xB j η) := by
  simpa [bareCardinalVec_def] using hasDerivAt_inv_transpose_mulVec
    (M := fun t ↦ rbfBCMatrix Φ xI (perturbBoundaryCoord xB j η t) nB)
    (φ := fun t s ↦ radialBasis Φ (Sum.elim xI (perturbBoundaryCoord xB j η t) s)
      (perturbBoundaryCoord xB j η t k)) (by simpa using hM) hM_deriv hφ_deriv

private lemma hasDerivAt_abs_comp {f : ℝ → ℝ} {df t0 : ℝ}
    (hf : HasDerivAt f df t0) (hne : f t0 ≠ 0) :
    HasDerivAt (fun t ↦ |f t|) (Real.sign (f t0) * df) t0 := by
  rcases hne.lt_or_gt with hneg | hpos
  · rw [Real.sign_of_neg hneg, neg_one_mul]
    exact hf.neg.congr_of_eventuallyEq ((hf.continuousAt.eventually (gt_mem_nhds hneg)).mono
      fun _ ↦ abs_of_neg)
  · rw [Real.sign_of_pos hpos, one_mul]
    exact hf.congr_of_eventuallyEq ((hf.continuousAt.eventually (lt_mem_nhds hpos)).mono
      fun _ ↦ abs_of_pos)

/-- Adjoint sensitivity formula for the coordinate partial derivative of `boundaryLebesgueCost`
whenever `det M` is a unit and no internal cardinal value vanishes on the boundary nodes. -/
theorem hasDerivAt_boundaryLebesgueCost_eq_adjoint {Φ : ℝ → ℝ} {xI : ιI → Euc[d]}
    {xB nB : ιB → Euc[d]} {dM : Matrix (ιI ⊕ ιB) (ιI ⊕ ιB) ℝ} {dφ : ιB → ιI ⊕ ιB → ℝ}
    (j : ιB) (η : Fin d) (hM : IsUnit (rbfBCMatrix Φ xI xB nB).det)
    (hM_deriv : ∀ r s : ιI ⊕ ιB,
      HasDerivAt (fun t ↦ rbfBCMatrix Φ xI (perturbBoundaryCoord xB j η t) nB r s)
        (dM r s) (xB j η))
    (hφ_deriv : ∀ (k : ιB) (s : ιI ⊕ ιB), HasDerivAt
      (fun t ↦ radialBasis Φ (Sum.elim xI (perturbBoundaryCoord xB j η t) s)
        (perturbBoundaryCoord xB j η t k)) (dφ k s) (xB j η))
    (hnz : ∀ (k : ιB) (i : ιI), bareCardinalVec Φ xI xB nB (xB k) (Sum.inl i) ≠ 0) :
    HasDerivAt (fun t ↦ boundaryLebesgueCost Φ xI (perturbBoundaryCoord xB j η t) nB)
      (∑ k : ιB, sensitivityAdjointVec Φ xI xB nB k ⬝ᵥ
        (dφ k - dMᵀ *ᵥ bareCardinalVec Φ xI xB nB (xB k))) (xB j η) := by
  simp_rw [boundaryLebesgueCost_def]; refine HasDerivAt.fun_sum fun k _ ↦ ?_
  let w : ιI ⊕ ιB → ℝ := dφ k - dMᵀ *ᵥ bareCardinalVec Φ xI xB nB (xB k)
  have hψ := hasDerivAt_pi.mp
    (hasDerivAt_bareCardinalVec_boundaryCoord j k η hM hM_deriv (hφ_deriv k))
  have hterm := HasDerivAt.fun_sum (u := (Finset.univ : Finset ιI)) fun i _ ↦
    hasDerivAt_abs_comp (hψ (Sum.inl i)) (by simpa using hnz k i)
  have hdot : (∑ i : ιI, Real.sign
        (bareCardinalVec Φ xI (perturbBoundaryCoord xB j η (xB j η)) nB
          (perturbBoundaryCoord xB j η (xB j η) k) (Sum.inl i)) *
        (((rbfBCMatrix Φ xI xB nB)ᵀ)⁻¹ *ᵥ w) (Sum.inl i)) =
      sensitivityAdjointVec Φ xI xB nB k ⬝ᵥ w := by
    rw [perturbBoundaryCoord_self, ← internalSignVec_dotProduct_inv_transpose]
    simp [dotProduct, Fintype.sum_sum_type]
  rwa [hdot] at hterm

/-- Unconditional `C^2`-kernel adjoint sensitivity formula for `deriv (boundaryLebesgueCost ...)`
on any pairwise-distinct nonsingular bare-RBF stencil with nonvanishing boundary-evaluated internal
cardinal functions. -/
theorem deriv_boundaryLebesgueCost_eq_adjoint {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hΦ0 : HasDerivAt Φ 0 0) {xI : ιI → Euc[d]} {xB nB : ιB → Euc[d]}
    (hinj : Function.Injective (Sum.elim xI xB)) (hM : IsUnit (rbfBCMatrix Φ xI xB nB).det)
    (hnz : ∀ (k : ιB) (i : ιI), bareCardinalVec Φ xI xB nB (xB k) (Sum.inl i) ≠ 0)
    (j : ιB) (η : Fin d) :
    DifferentiableAt ℝ (fun t ↦ boundaryLebesgueCost Φ xI (perturbBoundaryCoord xB j η t) nB)
        (xB j η) ∧
      deriv (fun t ↦ boundaryLebesgueCost Φ xI (perturbBoundaryCoord xB j η t) nB) (xB j η) =
        ∑ k : ιB, sensitivityAdjointVec Φ xI xB nB k ⬝ᵥ
          ((fun s ↦ deriv (fun t ↦ radialBasis Φ (Sum.elim xI (perturbBoundaryCoord xB j η t) s)
              (perturbBoundaryCoord xB j η t k)) (xB j η)) -
            (Matrix.of fun r s ↦ deriv
              (fun t ↦ rbfBCMatrix Φ xI (perturbBoundaryCoord xB j η t) nB r s) (xB j η))ᵀ *ᵥ
              bareCardinalVec Φ xI xB nB (xB k)) := by
  have hM_diff : ∀ r s : ιI ⊕ ιB, DifferentiableAt ℝ
      (fun t ↦ rbfBCMatrix Φ xI (perturbBoundaryCoord xB j η t) nB r s) (xB j η) := by
    rintro (i | l) (i' | l'); · simp [rbfBCMatrix_def]
    · simpa [rbfBCMatrix_def] using
        (differentiableAt_radial_and_normal_perturb hΦ hΦ0 hinj j η (Sum.inl i) (Sum.inr l') 0).1
    · simpa [rbfBCMatrix_def] using (differentiableAt_radial_and_normal_perturb hΦ hΦ0 hinj j η
        (Sum.inr l) (Sum.inl i') (nB l)).2
    · simpa [rbfBCMatrix_def] using (differentiableAt_radial_and_normal_perturb hΦ hΦ0 hinj j η
        (Sum.inr l) (Sum.inr l') (nB l)).2
  have hφ_diff : ∀ (k : ιB) (s : ιI ⊕ ιB), DifferentiableAt ℝ
      (fun t ↦ radialBasis Φ (Sum.elim xI (perturbBoundaryCoord xB j η t) s)
        (perturbBoundaryCoord xB j η t k)) (xB j η) :=
    fun k s ↦ (differentiableAt_radial_and_normal_perturb hΦ hΦ0 hinj j η (Sum.inr k) s 0).1
  have hd := hasDerivAt_boundaryLebesgueCost_eq_adjoint j η hM
    (fun r s ↦ (hM_diff r s).hasDerivAt) (fun k s ↦ (hφ_diff k s).hasDerivAt) hnz
  exact ⟨hd.differentiableAt, hd.deriv⟩
end PlacementSensitivities

/-! ### 3. Concrete Planar RBF-FD Neumann Benchmark -/

section PlanarBenchmark
local notation "v2[" a ", " b "]" => WithLp.toLp 2 (![a, b] : Fin 2 → ℝ)

private lemma norm_sq_v2 (a b c d : ℝ) : ‖v2[a, b] - v2[c, d]‖ ^ 2 = (a - c) ^ 2 + (b - d) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma normalDeriv_invQuadratic_v2 {c0 c1 : ℝ} (hne : v2[0, -1] ≠ v2[c0, c1]) :
    normalDeriv (radialBasis (invQuadraticRBF 1) v2[c0, c1]) v2[0, -1] v2[0, -1] =
      -2 * (1 + c1) / (1 + (c0 ^ 2 + (-1 - c1) ^ 2)) ^ 2 := by
  rw [normalDeriv_radialBasis_of_ne hne (hasDerivAt_invQuadraticRBF 1 _), unitDir_def,
    inner_smul_left, RCLike.conj_to_real]
  have hsq : ‖v2[0, -1] - v2[c0, c1]‖ ^ 2 = c0 ^ 2 + (-1 - c1) ^ 2 := by rw [norm_sq_v2]; ring
  have hnz : ‖v2[0, -1] - v2[c0, c1]‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hin : ⟪v2[0, -1] - v2[c0, c1], v2[0, -1]⟫_ℝ = 1 + c1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring
  rw [hin, one_pow, one_mul]; field_simp [hnz]; rw [hsq]; ring

private lemma affine_decomp_euclideanPolySubspace_two_one {q : Euc[2] → ℝ}
    (hq : q ∈ RadialBasis.euclideanPolySubspace 2 1) (z : Euc[2]) :
    q z = q v2[0, 0] + (q v2[1, 0] - q v2[0, 0]) * z 0 + (q v2[0, 1] - q v2[0, 0]) * z 1 := by
  rw [RadialBasis.euclideanPolySubspace_def] at hq
  induction hq using Submodule.span_induction with
  | mem u hu =>
      obtain ⟨⟨α, hα⟩, rfl⟩ := hu; rw [Fin.sum_univ_two] at hα
      have h01 : (α 0 = 0 ∧ α 1 = 0) ∨ (α 0 = 1 ∧ α 1 = 0) ∨ (α 0 = 0 ∧ α 1 = 1) := by omega
      rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
        simp [RadialBasis.euclideanMonomial_def, Fin.prod_univ_two, h0, h1]
  | zero => simp
  | add _ _ _ _ hu hv => simp only [Pi.add_apply, hu, hv]; ring
  | smul _ _ _ hu => simp only [Pi.smul_apply, smul_eq_mul, hu]; ring

private lemma normalDeriv_affine_two_one {q : Euc[2] → ℝ}
    (hq : q ∈ RadialBasis.euclideanPolySubspace 2 1) :
    normalDeriv q v2[0, -1] v2[0, -1] = q v2[0, 0] - q v2[0, 1] := by
  let L : Euc[2] →L[ℝ] ℝ := (q v2[1, 0] - q v2[0, 0]) • EuclideanSpace.proj 0 +
    (q v2[0, 1] - q v2[0, 0]) • EuclideanSpace.proj 1
  have hq_eq : q = fun z ↦ q v2[0, 0] + L z := by
    ext z; simp [L, affine_decomp_euclideanPolySubspace_two_one hq z]; ring
  have hdf : HasFDerivAt q L v2[0, -1] := by
    rw [hq_eq]; simpa using (hasFDerivAt_const (q v2[0, 0]) v2[0, -1]).fun_add L.hasFDerivAt
  rw [normalDeriv_def, hdf.fderiv]; simp [L]

/-- Concrete planar (`d = 2`) RBF-FD Neumann benchmark with `m_I = 3` non-collinear internal nodes
`(0, 0), (1, 0), (0, 1)`, `m_B = 1` boundary node `(0, -1)` with outward unit normal `(0, -1)`,
and inverse-quadratic kernel `Φ = invQuadraticRBF 1`, jointly satisfying pairwise node
distinctness, `C^2` smoothness with `deriv Φ 0 = 0`, linear polynomial unisolvency, nonsingular
internal, bare-BC, and polynomial-augmented interpolation matrices, nonzero optimal normal vector,
nonvanishing boundary-evaluated internal cardinal values, compact nonempty stencil hull, and
strictly positive internal Lebesgue constant. -/
theorem exists_planar_rbffd_neumann_benchmark :
    let Φ := invQuadraticRBF 1
    let pB := fun α ↦ (RadialBasis.euclideanPolyBasis 2 1 α : Euc[2] → ℝ)
    ∃ (xI : Fin 3 → Euc[2]) (xB nB : Fin 1 → Euc[2]),
      Function.Injective (Sum.elim xI xB) ∧ (∀ k : Fin 1, ‖nB k‖ = 1) ∧
      ContDiff ℝ 1 Φ ∧ ContDiff ℝ 2 Φ ∧ deriv Φ 0 = 0 ∧
      RadialBasis.IsPolyUnisolventOn 2 1 xI ∧
      (rbfInternalBlock Φ xI).det = 5 / 9 ∧ IsUnit (rbfInternalBlock Φ xI).det ∧
      oneBoundaryOptimalVec Φ xI (xB 0) ≠ 0 ∧
      (rbfBCMatrix Φ xI xB nB).det = 476 / 3375 ∧ IsUnit (rbfBCMatrix Φ xI xB nB).det ∧
      (∀ (k : Fin 1) (i : Fin 3), bareCardinalVec Φ xI xB nB (xB k) (Sum.inl i) ≠ 0) ∧
      IsUnit (interpMatrix Φ xI xB nB pB).det ∧
      IsCompact (stencilHull xI xB) ∧ (stencilHull xI xB).Nonempty ∧
      0 < internalLebesgueConst Φ xI xB nB pB := by
  intro Φ pB
  let xI : Fin 3 → Euc[2] := fun | 0 => v2[0, 0] | 1 => v2[1, 0] | 2 => v2[0, 1]
  let xB : Fin 1 → Euc[2] := fun _ ↦ v2[0, -1]
  let nB : Fin 1 → Euc[2] := fun _ ↦ v2[0, -1]
  refine ⟨xI, xB, nB, ?_⟩
  have hinj : Function.Injective (Sum.elim xI xB) := by
    rintro (i | k) (j | l) h
    · by_cases hij : i = j; · exact congrArg Sum.inl hij
      have hsq : (xI i 0 - xI j 0) ^ 2 + (xI i 1 - xI j 1) ^ 2 = 0 := by
        have hx : xI i = xI j := h; simp [hx]
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [xI] at hsq
    · exfalso; have h1 := congrArg (· 1) h; fin_cases i <;> norm_num [xI, xB] at h1
    · exfalso; have h1 := congrArg (· 1) h; fin_cases j <;> norm_num [xI, xB] at h1
    · exact congrArg Sum.inr (Subsingleton.elim k l)
  have hnB : ∀ k : Fin 1, ‖nB k‖ = 1 := fun _ ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [nB]
  have hΦ1 : ContDiff ℝ 1 Φ := contDiff_invQuadraticRBF 1
  have hΦ0 : deriv Φ 0 = 0 := (hasDerivAt_zero_invQuadraticRBF 1).deriv
  have huni : RadialBasis.IsPolyUnisolventOn 2 1 xI := by
    rw [RadialBasis.isPolyUnisolventOn_iff]; intro q hq hvan; ext z
    rw [affine_decomp_euclideanPolySubspace_two_one hq z, hvan 0, hvan 1, hvan 2]; simp
  have hΦ_val : ∀ a b c d : ℝ,
      invQuadraticRBF 1 ‖v2[a, b] - v2[c, d]‖ = (1 + ((a - c) ^ 2 + (b - d) ^ 2))⁻¹ :=
    fun a b c d ↦ by rw [invQuadraticRBF_def, one_mul, norm_sq_v2]
  have hΦ_zero : invQuadraticRBF 1 0 = 1 := by norm_num [invQuadraticRBF_def]
  have hII_det : (rbfInternalBlock Φ xI).det = 5 / 9 := by
    rw [Matrix.det_fin_three]; dsimp only [Φ, xI]
    simp only [rbfInternalBlock_apply, radialBasis_apply, sub_self, norm_zero, hΦ_zero, hΦ_val]
    norm_num
  have hne0 : v2[0, -1] ≠ v2[0, 0] := fun h ↦ by have h1 := congrArg (· 1) h; norm_num at h1
  have hne1 : v2[0, -1] ≠ v2[1, 0] := fun h ↦ by have h0 := congrArg (· 0) h; norm_num at h0
  have hne2 : v2[0, -1] ≠ v2[0, 1] := fun h ↦ by have h1 := congrArg (· 1) h; norm_num at h1
  let e4 : Fin 3 ⊕ Fin 1 ≃ Fin 4 :=
    { toFun := fun | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inl 2 => 2 | Sum.inr _ => 3
      invFun := fun i ↦ if i = 0 then Sum.inl 0 else if i = 1 then Sum.inl 1
        else if i = 2 then Sum.inl 2 else Sum.inr 0
      left_inv := fun
        | Sum.inl i => by fin_cases i <;> rfl
        | Sum.inr k => by rw [Subsingleton.elim k 0]; rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let B4 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 1 / 2 | 0, 2 => 1 / 2 | 0, 3 => 1 / 2
    | 1, 0 => 1 / 2 | 1, 1 => 1 | 1, 2 => 1 / 3 | 1, 3 => 1 / 3
    | 2, 0 => 1 / 2 | 2, 1 => 1 / 3 | 2, 2 => 1 | 2, 3 => 1 / 5
    | 3, 0 => -1 / 2 | 3, 1 => -2 / 9 | 3, 2 => -4 / 25 | 3, 3 => 0
  have hentry : ∀ r c : Fin 3 ⊕ Fin 1, rbfBCMatrix Φ xI xB nB r c = B4 (e4 r) (e4 c) := by
    rintro (i | k) (j | l)
    · rw [rbfBCMatrix_def, Matrix.fromBlocks_apply₁₁, rbfInternalBlock_apply, radialBasis_apply]
      fin_cases i <;> fin_cases j <;>
        (dsimp only [Φ, xI, e4, B4]; first | (rw [sub_self, norm_zero, hΦ_zero]; norm_num) |
          (rw [hΦ_val]; norm_num))
    · rw [Fin.eq_zero l, rbfBCMatrix_def, Matrix.fromBlocks_apply₁₂,
        rbfInternalBoundaryBlock_apply, radialBasis_apply]
      fin_cases i <;> (dsimp only [Φ, xI, xB, e4, B4]; rw [hΦ_val]; norm_num)
    · rw [Fin.eq_zero k, rbfBCMatrix_def, Matrix.fromBlocks_apply₂₁, rbfBoundaryInternalBlock_apply]
      fin_cases j <;> dsimp only [Φ, xI, xB, nB, e4, B4]
      · rw [normalDeriv_invQuadratic_v2 hne0]; norm_num
      · rw [normalDeriv_invQuadratic_v2 hne1]; norm_num
      · rw [normalDeriv_invQuadratic_v2 hne2]; norm_num
    · rw [Fin.eq_zero k, Fin.eq_zero l, rbfBCMatrix_def, Matrix.fromBlocks_apply₂₂,
        rbfBoundaryBlock_apply]
      exact normalDeriv_radialBasis_self (hasDerivAt_zero_invQuadraticRBF 1) _ _
  have hBC_det : (rbfBCMatrix Φ xI xB nB).det = 476 / 3375 := by
    rw [← Matrix.det_reindex_self e4, show Matrix.reindex e4 e4 (rbfBCMatrix Φ xI xB nB) = B4 by
      ext i j; simpa using hentry (e4.symm i) (e4.symm j), Matrix.det_fin_four]
    norm_num [B4]
  have hBC : IsUnit (rbfBCMatrix Φ xI xB nB).det := by rw [hBC_det]; norm_num
  have hv_ne : oneBoundaryOptimalVec Φ xI (xB 0) ≠ 0 := fun hv0 ↦ by
    have hd := det_oneBoundaryMatrix_eq_inner (hasDerivAt_zero_invQuadraticRBF 1)
      (fun r _ ↦ (hasDerivAt_invQuadraticRBF 1 r).differentiableAt) xI (xB 0) (nB 0)
    rw [oneBoundaryMatrix_def, hBC_det, hv0, inner_zero_left] at hd; norm_num at hd
  let ψ0 : Fin 3 ⊕ Fin 1 → ℝ := Sum.elim ![254 / 119, 6 / 119, -50 / 119] ![345 / 119]
  have hψ_sys : (rbfBCMatrix Φ xI xB nB)ᵀ *ᵥ ψ0 =
      fun s ↦ radialBasis Φ (Sum.elim xI xB s) (xB 0) := by
    ext (i | k)
    · fin_cases i <;>
        (simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
          Fin.sum_univ_one, Matrix.transpose_apply, hentry, e4, B4, ψ0, Sum.elim_inl, Sum.elim_inr,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_fin_one, radialBasis_apply];
          dsimp only [Φ, xI, xB]; rw [hΦ_val]; norm_num)
    · rw [Fin.eq_zero k]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
        Fin.sum_univ_one, Matrix.transpose_apply, hentry, e4, B4, ψ0, Sum.elim_inl, Sum.elim_inr,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_fin_one, radialBasis_apply, sub_self, norm_zero]
      dsimp only [Φ]; rw [hΦ_zero]; norm_num
  have hnz : ∀ (k : Fin 1) (i : Fin 3), bareCardinalVec Φ xI xB nB (xB k) (Sum.inl i) ≠ 0 := by
    intro k i
    have hψ_eq : bareCardinalVec Φ xI xB nB (xB 0) = ψ0 := by
      rw [bareCardinalVec_def, ← hψ_sys, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_transpose _ hBC), Matrix.one_mulVec]
    rw [Fin.eq_zero k, hψ_eq]; fin_cases i <;> simp [ψ0]
  have hφ_diff : ∀ (k : Fin 1) (s : Fin 3 ⊕ Fin 1),
      DifferentiableAt ℝ (radialBasis Φ (Sum.elim xI xB s)) (xB k) :=
    fun k s ↦ (contDiff_one_radialBasis hΦ1 hΦ0 (Sum.elim xI xB s)).differentiable
      one_ne_zero (xB k)
  have hp_diff : ∀ (k : Fin 1) (j : MvPolynomial.PrincipalLattice 2 1),
      DifferentiableAt ℝ (pB j) (xB k) :=
    fun k j ↦ (RadialBasis.contDiff_of_mem_euclideanPolySubspace
      (RadialBasis.euclideanPolyBasis 2 1 j).2 1).differentiable one_ne_zero (xB k)
  have hM_aug : IsUnit (interpMatrix Φ xI xB nB pB).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]; intro c1 c2 hc_eq
    have hzero : interpMatrix Φ xI xB nB pB *ᵥ (c1 - c2) = 0 := by
      rw [Matrix.mulVec_sub, hc_eq, sub_self]
    let α : Fin 3 ⊕ Fin 1 → ℝ := fun s ↦ (c1 - c2) (Sum.inl s)
    let β : MvPolynomial.PrincipalLattice 2 1 → ℝ := fun j ↦ (c1 - c2) (Sum.inr j)
    have hsum_c : Sum.elim α β = c1 - c2 := by ext (_ | _) <;> rfl
    rw [← hsum_c, show (0 : ((Fin 3 ⊕ Fin 1) ⊕ _) → ℝ) =
      Sum.elim (Sum.elim (0 : Fin 3 → ℝ) (0 : Fin 1 → ℝ)) 0 by ext ((_ | _) | _) <;> rfl] at hzero
    obtain ⟨hval, hnd, hort⟩ :=
      (interpMatrix_mulVec_iff hφ_diff hp_diff α β (0 : Fin 3 → ℝ) (0 : Fin 1 → ℝ)).mp hzero
    let q : Euc[2] → ℝ := fun z ↦ ∑ j, β j * pB j z
    have hq_mem : q ∈ RadialBasis.euclideanPolySubspace 2 1 := by
      rw [show q = ∑ j, β j • pB j by ext z; simp [q]]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (RadialBasis.euclideanPolyBasis 2 1 j).2
    have hm0 := hort ⟨0, by simp⟩; have hm1 := hort ⟨Pi.single 0 1, by simp [Pi.single_apply]⟩
    have hm2 := hort ⟨Pi.single 1 1, by simp [Pi.single_apply]⟩
    simp only [pB, RadialBasis.coe_euclideanPolyBasis, RadialBasis.euclideanMonomial_zero_index,
      RadialBasis.euclideanMonomial_single_one, Fintype.sum_sum_type, Fin.sum_univ_three,
      Fin.sum_univ_one, Sum.elim_inl, Sum.elim_inr] at hm0 hm1 hm2
    dsimp only [xI, xB] at hm0 hm1 hm2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hm0 hm1 hm2
    have hv0 := hval 0; have hv1 := hval 1; have hv2 := hval 2; have hd0 := hnd 0
    have hnd_eq : normalDeriv (polyInterpolant Φ xI xB pB α β) (xB 0) (nB 0) =
        (∑ s : Fin 3 ⊕ Fin 1, α s * normalDeriv (radialBasis Φ (Sum.elim xI xB s)) (xB 0) (nB 0)) +
          normalDeriv q (xB 0) (nB 0) := by
      rw [normalDeriv_polyInterpolant (hφ_diff 0) (hp_diff 0)]; congr 1
      have hq_fderiv : fderiv ℝ q (xB 0) (nB 0) = ∑ j, β j * fderiv ℝ (pB j) (xB 0) (nB 0) := by
        rw [show q = ∑ j, fun y ↦ β j * pB j y by ext; simp [q],
          fderiv_sum fun j _ ↦ (hp_diff 0 j).const_mul (β j), sum_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [fderiv_const_mul (hp_diff 0 j), smul_apply, smul_eq_mul]
      simpa [normalDeriv_def] using hq_fderiv.symm
    rw [hnd_eq, show normalDeriv q (xB 0) (nB 0) = q (xI 0) - q (xI 2) by
      simpa [xI, xB] using normalDeriv_affine_two_one hq_mem] at hd0
    simp only [polyInterpolant_def, bareInterpolant_def, Fintype.sum_sum_type, Fin.sum_univ_three,
      Fin.sum_univ_one, Sum.elim_inl, Sum.elim_inr] at hv0 hv1 hv2 hd0
    change _ + q (xI 0) = 0 at hv0; change _ + q (xI 1) = 0 at hv1; change _ + q (xI 2) = 0 at hv2
    dsimp only [Φ, xI, xB, nB] at hv0 hv1 hv2 hd0
    simp only [radialBasis_apply, sub_self, norm_zero, hΦ_zero, hΦ_val] at hv0 hv1 hv2
    simp only [normalDeriv_invQuadratic_v2 hne0, normalDeriv_invQuadratic_v2 hne1,
      normalDeriv_invQuadratic_v2 hne2,
      normalDeriv_radialBasis_self (hasDerivAt_zero_invQuadraticRBF 1)] at hd0
    norm_num at hm0 hm1 hm2 hv0 hv1 hv2 hd0
    have hα0 : α (Sum.inl 0) = 0 := by linarith
    have hα1 : α (Sum.inl 1) = 0 := by linarith
    have hα2 : α (Sum.inl 2) = 0 := by linarith
    have hα3 : α (Sum.inr 0) = 0 := by linarith
    have hq_zero : q = 0 := huni q hq_mem fun i ↦ by fin_cases i <;> dsimp only [xI] <;> linarith
    have hβ_zero : ∀ j, β j = 0 :=
      Fintype.linearIndependent_iff.mp (RadialBasis.euclideanPolyBasis 2 1).linearIndependent β <|
        Subtype.ext <| by ext z; simpa [q, pB, Submodule.coe_sum] using congrFun hq_zero z
    refine sub_eq_zero.mp (hsum_c ▸ ?_)
    ext ((i | k) | j); · fin_cases i <;> simpa using ‹_›
    · exact Fin.eq_zero k ▸ hα3
    · exact hβ_zero j
  have hLeb_pos : 0 < internalLebesgueConst Φ xI xB nB pB := by
    have hc0 : cardinalFun Φ xI xB nB pB (Sum.inl 0) (xI 0) = 1 := by
      simpa using cardinalFun_inl_apply_xI hM_aug hφ_diff hp_diff 0 0
    have hge1 : 1 ≤ internalLebesgueFun Φ xI xB nB pB (xI 0) := by
      rw [internalLebesgueFun_def, Fin.sum_univ_three, hc0, abs_one]
      linarith [abs_nonneg (cardinalFun Φ xI xB nB pB (Sum.inl 1) (xI 0)),
        abs_nonneg (cardinalFun Φ xI xB nB pB (Sum.inl 2) (xI 0))]
    have hcont : Continuous (internalLebesgueFun Φ xI xB nB pB) := by
      rw [funext (internalLebesgueFun_def Φ xI xB nB pB),
        show (fun x ↦ ∑ i : Fin 3, |cardinalFun Φ xI xB nB pB (Sum.inl i) x|) = fun x ↦
          |cardinalFun Φ xI xB nB pB (Sum.inl 0) x| + |cardinalFun Φ xI xB nB pB (Sum.inl 1) x| +
            |cardinalFun Φ xI xB nB pB (Sum.inl 2) x| by
          ext x; simp [Fin.sum_univ_three, add_assoc]]
      have hc : ∀ i : Fin 3, Continuous fun x ↦ |cardinalFun Φ xI xB nB pB (Sum.inl i) x| :=
        fun i ↦ (continuous_cardinalFun hΦ1.continuous
          (fun j ↦ RadialBasis.continuous_of_mem_euclideanPolySubspace
            (RadialBasis.euclideanPolyBasis 2 1 j).2) (Sum.inl i)).abs
      exact ((hc 0).add (hc 1)).add (hc 2)
    have hle_sup : internalLebesgueFun Φ xI xB nB pB (xI 0) ≤
        internalLebesgueConst Φ xI xB nB pB := by
      rw [internalLebesgueConst_def]
      exact le_csSup ((isCompact_stencilHull xI xB).bddAbove_image hcont.continuousOn)
        ⟨xI 0, stencilHull_def xI xB ▸ subset_convexHull ℝ _ ⟨Sum.inl 0, rfl⟩, rfl⟩
    linarith
  exact ⟨hinj, hnB, hΦ1, contDiff_invQuadraticRBF 1, hΦ0, huni, hII_det,
    by rw [hII_det]; norm_num, hv_ne, hBC_det, hBC, hnz, hM_aug,
    isCompact_stencilHull xI xB, nonempty_stencilHull xI xB, hLeb_pos⟩
end PlanarBenchmark
end Papers.arxiv_2207_06725
