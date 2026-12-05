module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. E. Schwertner, F. N. C. Sobral, "On
   complexity constants of linear and quadratic models for derivative-free trust-region
   algorithms", arXiv:2205.11358, https://arxiv.org/abs/2205.11358. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11358.DeterminedBounds
public import Papers.arxiv_2205_11358.Poisedness
public import Papers.arxiv_2205_11358.UnderdeterminedMFN

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Intended-Domain Witnesses and Source Discrepancy Counterexamples

This module provides explicit finite-dimensional witnesses (`n = 2`) establishing joint
satisfiability of the hypotheses of the determined linear, determined quadratic, and
underdetermined minimum Frobenius norm (MFN) model error bounds, together with compiling
counterexamples for the two mathematical discrepancies documented in
`README.md#formalization-notes`, proved under standard Lean axioms:

1. **Intended-domain non-vacuity witnesses (`n = 2`)**:
   - `exists_determined_linear_witness_fin_two`: standard simplex sample set in `ℝ²` (`p = 2`)
     satisfying `(1 + √2)`-poisedness on the unit ball, unit scaled step-matrix inverse norm,
     and exact linear interpolation of `f(x) = (1/2) ‖x‖²`.
   - `exists_determined_quadratic_witness_fin_two`: 6-point poised quadratic sample set in `ℝ²`
     (`p = q = 5`) satisfying determined `Λ`-poisedness, invertible scaled quadratic step matrix,
     and the local quadratic error bounds.
   - `exists_underdetermined_mfn_witness_fin_two`: strictly underdetermined 4-point sample set in
     `ℝ²` (`n = 2 < p = 3 < q = 5`) satisfying `IsMFNPoised`, `IsMFNLambdaPoised` on the unit
     ball, full column rank of `subdetStepMatrix`, genuinely quadratic `relaxedMFNModel`, and all
     hypotheses of `underdetermined_quadratic_error_bounds`.
2. **Source discrepancy counterexamples**:
   - `erratum_kkt_transpose_pinv_counterexample`: on the strictly underdetermined `n = 2, p = 3`
     MFN-poised unit-ball sample set (`arxiv_paper.tex`, lines 497 and 508, `arXiv:2205.11358v1`),
     exhibits `x ∈ closedBall 0 1` and the exact MFN multiplier solution `lam` satisfying
     `Qᵀ *ᵥ (E⁻ᵀ *ᵥ lam) = natLinearVec 2 x` while `E⁻ᵀ *ᵥ lam ≠ Qᵀ.pinv *ᵥ natLinearVec 2 x`
     and `‖Qᵀ.pinv *ᵥ natLinearVec 2 x‖ < ‖E⁻ᵀ *ᵥ lam‖`.
   - `erratum_obs01_open_interval_counterexample`: for `n = 1` and the equal-coordinate unit
     vector `vBar = (1/√2, 1/√2)` (`arxiv_paper.tex`, line 357, `arXiv:2205.11358v1`), proves
     that no `β ∈ (0, √(1 + 1))` satisfies `‖β • vBar‖_∞ = 1` (attaining the upper endpoint
     `β = √(1 + 1)`).

## Main declarations

- `exists_determined_linear_witness_fin_two`
- `exists_determined_quadratic_witness_fin_two`
- `exists_underdetermined_mfn_witness_fin_two`
- `erratum_kkt_transpose_pinv_counterexample`
- `erratum_obs01_open_interval_counterexample`
-/

public section

noncomputable section

open Finset Set TauCeti
open scoped ComplexOrder Gradient InnerProductSpace Matrix

namespace Papers.arxiv_2205_11358

/-! ### 1. Shared Two-Dimensional Helpers -/

section Helpers

private lemma differentiableAt_half_norm_sq {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) z := by
  have hsum : DifferentiableAt ℝ
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, (x i) ^ 2) z :=
    DifferentiableAt.fun_sum fun i _ ↦
      DifferentiableAt.pow
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).differentiableAt (x := z)) 2
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) =
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ∑ i : Fin n, (x i) ^ 2) := by
    ext x
    simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact DifferentiableAt.const_mul hsum (1 / 2 : ℝ)

private lemma gradient_lipschitz_half_norm_sq {n : ℕ}
    (u v : EuclideanSpace ℝ (Fin n)) :
    ‖∇ (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) u -
      ∇ (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) v‖ ≤
      1 * ‖u - v‖ := by
  rw [(Optimization.gradHessian_half_norm_sq u).1,
    (Optimization.gradHessian_half_norm_sq v).1, one_mul]

private lemma differentiableAt_half_norm_sq_on_univ {n : ℕ} :
    ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
      DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) z :=
  fun z _ ↦ differentiableAt_half_norm_sq z

private lemma gradient_lipschitz_half_norm_sq_on_univ {n : ℕ} :
    ∀ u ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
      ∀ v ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
        ‖∇ (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) u -
          ∇ (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) v‖ ≤
          1 * ‖u - v‖ :=
  fun u _ v _ ↦ gradient_lipschitz_half_norm_sq u v

private lemma norm_sq_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma coord_abs_le_one_of_mem_unitBall {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |1 - x 0 - x 1| ≤ 1 + Real.sqrt 2 := by
  have hnorm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hx
  have hsq : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
    rw [← norm_sq_fin_two]
    nlinarith [norm_nonneg x]
  have hx0 : |x 0| ≤ 1 := by
    nlinarith [abs_nonneg (x 0), sq_abs (x 0), sq_nonneg (x 1)]
  have hx1 : |x 1| ≤ 1 := by
    nlinarith [abs_nonneg (x 1), sq_abs (x 1), sq_nonneg (x 0)]
  have hsum_sq : (x 0 + x 1) ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (x 0 - x 1)]
  have hsum_abs : |x 0 + x 1| ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsum_sq
  have htri : |1 - x 0 - x 1| ≤ 1 + |x 0 + x 1| := by
    have hrew : 1 - x 0 - x 1 = 1 - (x 0 + x 1) := by ring
    rw [hrew]
    simpa using abs_sub (1 : ℝ) (x 0 + x 1)
  exact ⟨hx0, hx1, by linarith⟩

private lemma abs_evalFull_le_on_unitBall (αL : Fin 1 ⊕ Fin 2 → ℝ) (αQ : QuadIdx 2 → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    |evalFull αL αQ x| ≤ ∑ k : Fin 1 ⊕ Fin 2, |αL k| + ∑ p : QuadIdx 2, |αQ p| := by
  obtain ⟨hx0, hx1, _⟩ := coord_abs_le_one_of_mem_unitBall hx
  have hcoord : ∀ i : Fin 2, |x i| ≤ 1 := fun i ↦ by fin_cases i <;> assumption
  have hlin_pt : ∀ k : Fin 1 ⊕ Fin 2, |natLinearVec 2 x k| ≤ 1 := fun k ↦ by
    rcases k with _ | i
    · simp
    · simpa using hcoord i
  have hquad_pt : ∀ p : QuadIdx 2, |natQuadVec 2 x p| ≤ 1 := fun p ↦ by
    rw [natQuadVec_def]
    have h1 := hcoord p.1.1
    have h2 := hcoord p.1.2
    have hmul : |x p.1.1| * |x p.1.2| ≤ 1 := by
      nlinarith [abs_nonneg (x p.1.1), abs_nonneg (x p.1.2)]
    split_ifs
    · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith [mul_nonneg (abs_nonneg (x p.1.1)) (abs_nonneg (x p.1.2))]
    · rw [abs_mul]
      exact hmul
  rw [evalFull_def]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hlin_pt k) (abs_nonneg _)).trans_eq (mul_one _)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hquad_pt p) (abs_nonneg _)).trans_eq (mul_one _)

private lemma sum_quadIdx_two (g : QuadIdx 2 → ℝ) :
    ∑ p : QuadIdx 2, g p =
      g ⟨(0, 0), le_rfl⟩ + g ⟨(0, 1), by decide⟩ + g ⟨(1, 1), le_rfl⟩ := by
  let q00 : QuadIdx 2 := ⟨(0, 0), le_rfl⟩
  let q01 : QuadIdx 2 := ⟨(0, 1), by decide⟩
  let q11 : QuadIdx 2 := ⟨(1, 1), le_rfl⟩
  have huniv : (Finset.univ : Finset (QuadIdx 2)) = {q00, q01, q11} := by
    ext ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;> simp [q00, q01, q11] at hij ⊢
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, add_assoc]

private lemma evalFull_fin_two_apply (αL : Fin 1 ⊕ Fin 2 → ℝ) (αQ : QuadIdx 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    evalFull αL αQ x =
      αL (Sum.inl 0) + αL (Sum.inr 0) * x 0 + αL (Sum.inr 1) * x 1 +
        ((1 / 2 : ℝ) * αQ ⟨(0, 0), le_rfl⟩ * x 0 ^ 2 +
          αQ ⟨(0, 1), by decide⟩ * (x 0 * x 1) +
          (1 / 2 : ℝ) * αQ ⟨(1, 1), le_rfl⟩ * x 1 ^ 2) := by
  rw [evalFull_def, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two, sum_quadIdx_two]
  simp only [natLinearVec_inl, mul_one, natLinearVec_inr, natQuadVec_def]
  have h01 : ((0 : Fin 2), (1 : Fin 2)).1 ≠ ((0 : Fin 2), (1 : Fin 2)).2 := by decide
  simp only [↓reduceIte, h01]
  ring

private def halfDiagVec : EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • EuclideanSpace.single 0 1 + (1 / 2 : ℝ) • EuclideanSpace.single 1 1

@[simp]
private lemma halfDiagVec_zero : halfDiagVec 0 = 1 / 2 := by
  simp [halfDiagVec, PiLp.add_apply, PiLp.smul_apply]

@[simp]
private lemma halfDiagVec_one : halfDiagVec 1 = 1 / 2 := by
  simp [halfDiagVec, PiLp.add_apply, PiLp.smul_apply]

private lemma halfDiagVec_mem_unitBall :
    halfDiagVec ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖halfDiagVec‖ ^ 2 = 1 / 2 := by
    rw [norm_sq_fin_two]
    norm_num
  nlinarith [norm_nonneg halfDiagVec]

private lemma single_mem_unitBall (i : Fin 2) :
    (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  simp [PiLp.norm_single]

private lemma neg_single_mem_unitBall (i : Fin 2) :
    -(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_neg]
  simp [PiLp.norm_single]

end Helpers

/-! ### 2. Intended-Domain Non-Vacuity Witnesses (`n = 2`) -/

section IntendedDomainWitnesses

private def detLinSampleFinTwo : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => 0
  | 1 => EuclideanSpace.single 0 1
  | 2 => EuclideanSpace.single 1 1

@[simp] private lemma detLinSampleFinTwo_zero : detLinSampleFinTwo 0 = 0 := rfl
@[simp] private lemma detLinSampleFinTwo_one :
    detLinSampleFinTwo 1 = EuclideanSpace.single 0 1 := rfl
@[simp] private lemma detLinSampleFinTwo_two :
    detLinSampleFinTwo 2 = EuclideanSpace.single 1 1 := rfl

/-- Two-dimensional intended-domain witness jointly satisfying all hypotheses and conclusions of
`determined_linear_error_bounds`, together with determined $\Lambda$-poisedness on the unit ball
and non-identical objective/model functions. -/
theorem exists_determined_linear_witness_fin_two :
    ∃ (f m : EuclideanSpace ℝ (Fin 2) → ℝ)
      (𝒳 : Set (EuclideanSpace ℝ (Fin 2)))
      (y : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (δ Λ L κL κ : ℝ),
      0 < δ ∧ 0 < Λ ∧ 0 ≤ L ∧ 0 < κL ∧ 0 ≤ κ ∧
      Metric.closedBall (y 0) δ ⊆ 𝒳 ∧
      (∀ j : Fin 3, y j ∈ Metric.closedBall (y 0) δ) ∧
      (∀ z ∈ 𝒳, DifferentiableAt ℝ f z) ∧
      (∀ u ∈ 𝒳, ∀ v ∈ 𝒳, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖) ∧
      IsDetLambdaPoised
        (fun k x ↦ (natLinearFinBasis 2 k : EuclideanSpace ℝ (Fin 2) → ℝ) x)
        y (Metric.closedBall (y 0) δ) Λ ∧
      IsUnit (scaledLinearStepMatrix y δ) ∧
      ‖(scaledLinearStepMatrix y δ)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ κL ∧
      m ∈ polynomialsDegLE (Fin 2) 1 ∧
      (∀ j : Fin 3, |m (y j) - f (y j)| ≤ κ * δ ^ 2) ∧
      (∃ x ∈ Metric.closedBall (y 0) δ, f x ≠ m x) ∧
      (∀ x ∈ Metric.closedBall (y 0) δ,
        ‖Optimization.gradHessian m x‖ = 0 ∧
        ‖∇ f x - ∇ m x‖ ≤ (L + (1 / 2 * L + 2 * κ) * κL * Real.sqrt 2) * δ ∧
        |f x - m x| ≤ (1 / 2 * L + κ + (1 / 2 * L + 2 * κ) * κL * Real.sqrt 2) * δ ^ 2) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let αL : Fin 1 ⊕ Fin 2 → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1 / 2)
  let m : EuclideanSpace ℝ (Fin 2) → ℝ := evalFull αL 0
  let y := detLinSampleFinTwo
  let φ : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun k x ↦ (natLinearFinBasis 2 k : EuclideanSpace ℝ (Fin 2) → ℝ) x
  have hy0 : y 0 = 0 := rfl
  have hy_mem : ∀ j : Fin 3, y j ∈ Metric.closedBall (y 0) 1 := by
    rw [hy0]
    intro j
    fin_cases j
    · exact Metric.mem_closedBall_self zero_le_one
    · exact single_mem_unitBall 0
    · exact single_mem_unitBall 1
  have hfs0 : finSuccSumEquiv 2 0 = Sum.inl 0 := rfl
  have hfs1 : finSuccSumEquiv 2 1 = Sum.inr 0 := rfl
  have hfs2 : finSuccSumEquiv 2 2 = Sum.inr 1 := rfl
  have heinv_col : ∀ (r c : Fin 3),
      elemShiftInvMatrix 2 r c =
        Fin.cases 1 (fun i ↦ (Pi.single r (1 : ℝ) : Fin 3 → ℝ) i.succ) c := by
    intro r c
    have h1 := congrFun (elemShiftInvMatrix_transpose_mulVec (Pi.single r (1 : ℝ))) c
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply] using h1
  have heinv00 : elemShiftInvMatrix 2 0 0 = 1 := by
    rw [heinv_col]; rfl
  have heinv01 : elemShiftInvMatrix 2 0 1 = 0 := by
    rw [heinv_col]; change (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 1 = 0; simp
  have heinv02 : elemShiftInvMatrix 2 0 2 = 0 := by
    rw [heinv_col]; change (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 2 = 0; simp
  have heinv10 : elemShiftInvMatrix 2 1 0 = 1 := by
    rw [heinv_col]; rfl
  have heinv11 : elemShiftInvMatrix 2 1 1 = 1 := by
    rw [heinv_col]; change (Pi.single (1 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 1 = 1; simp
  have heinv12 : elemShiftInvMatrix 2 1 2 = 0 := by
    rw [heinv_col]; change (Pi.single (1 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 2 = 0; simp
  have heinv20 : elemShiftInvMatrix 2 2 0 = 1 := by
    rw [heinv_col]; rfl
  have heinv21 : elemShiftInvMatrix 2 2 1 = 0 := by
    rw [heinv_col]; change (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 1 = 0; simp
  have heinv22 : elemShiftInvMatrix 2 2 2 = 1 := by
    rw [heinv_col]; change (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 2 = 1; simp
  have hM : sampleMatrix φ y = elemShiftInvMatrix 2 := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [sampleMatrix_apply, φ, coe_natLinearFinBasis_apply, y, hfs0, hfs1, hfs2,
        heinv00, heinv01, heinv02, heinv10, heinv11, heinv12, heinv20, heinv21, heinv22]
  have hMinv : (sampleMatrix φ y)⁻¹ = elemShiftMatrix 2 := by
    rw [hM]
    have hdet : IsUnit (elemShiftInvMatrix 2).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_elemShiftInvMatrix 2)
    calc (elemShiftInvMatrix 2)⁻¹
        = (elemShiftInvMatrix 2)⁻¹ * (elemShiftInvMatrix 2 * elemShiftMatrix 2) := by
          rw [elemShiftInvMatrix_mul, Matrix.mul_one]
      _ = ((elemShiftInvMatrix 2)⁻¹ * elemShiftInvMatrix 2) * elemShiftMatrix 2 := by
          rw [Matrix.mul_assoc]
      _ = elemShiftMatrix 2 := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  have hpoised : IsDetLambdaPoised φ y (Metric.closedBall (y 0) 1) (1 + Real.sqrt 2) := by
    refine ⟨?_, fun j x hx ↦ ?_⟩
    · rw [isDetPoised_iff, hM]
      exact isUnit_elemShiftInvMatrix 2
    · rw [hy0] at hx
      obtain ⟨hx0, hx1, hx01⟩ := coord_abs_le_one_of_mem_unitBall hx
      have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      have hmul_id : ∀ r c : Fin 3,
          elemShiftMatrix 2 r 0 * elemShiftInvMatrix 2 0 c +
            elemShiftMatrix 2 r 1 * elemShiftInvMatrix 2 1 c +
            elemShiftMatrix 2 r 2 * elemShiftInvMatrix 2 2 c =
          (1 : Matrix (Fin 3) (Fin 3) ℝ) r c := by
        intro r c
        have h := congrFun (congrFun (elemShiftMatrix_mul_inv 2) r) c
        rw [Matrix.mul_apply, Fin.sum_univ_three] at h
        exact h
      have h00 := hmul_id 0 0; have h01 := hmul_id 0 1; have h02 := hmul_id 0 2
      have h10 := hmul_id 1 0; have h11 := hmul_id 1 1; have h12 := hmul_id 1 2
      have h20 := hmul_id 2 0; have h21 := hmul_id 2 1; have h22 := hmul_id 2 2
      simp only [heinv00, heinv01, heinv02, heinv10, heinv11, heinv12,
        heinv20, heinv21, heinv22, Matrix.one_apply] at h00 h01 h02 h10 h11 h12 h20 h21 h22
      norm_num at h00 h01 h02 h10 h11 h12 h20 h21 h22
      have hm00 : elemShiftMatrix 2 0 0 = 1 := by linarith
      have hm10 : elemShiftMatrix 2 1 0 = -1 := by linarith
      have hm20 : elemShiftMatrix 2 2 0 = -1 := by linarith
      have hm01 : elemShiftMatrix 2 0 1 = 0 := by linarith
      have hm11 : elemShiftMatrix 2 1 1 = 1 := by linarith
      have hm21 : elemShiftMatrix 2 2 1 = 0 := by linarith
      have hm02 : elemShiftMatrix 2 0 2 = 0 := by linarith
      have hm12 : elemShiftMatrix 2 1 2 = 0 := by linarith
      have hm22 : elemShiftMatrix 2 2 2 = 1 := by linarith
      have hφ0 : φ 0 x = 1 := by simp [φ, coe_natLinearFinBasis_apply, hfs0]
      have hφ1 : φ 1 x = x 0 := by simp [φ, coe_natLinearFinBasis_apply, hfs1]
      have hφ2 : φ 2 x = x 1 := by simp [φ, coe_natLinearFinBasis_apply, hfs2]
      rw [detLagrangePoly_def, hMinv, Fin.sum_univ_three]
      fin_cases j
      · change |elemShiftMatrix 2 0 0 * φ 0 x + elemShiftMatrix 2 1 0 * φ 1 x +
            elemShiftMatrix 2 2 0 * φ 2 x| ≤ 1 + Real.sqrt 2
        have heq : elemShiftMatrix 2 0 0 * φ 0 x + elemShiftMatrix 2 1 0 * φ 1 x +
            elemShiftMatrix 2 2 0 * φ 2 x = 1 - x 0 - x 1 := by
          rw [hm00, hm10, hm20, hφ0, hφ1, hφ2]; ring
        rw [heq]
        exact hx01
      · change |elemShiftMatrix 2 0 1 * φ 0 x + elemShiftMatrix 2 1 1 * φ 1 x +
            elemShiftMatrix 2 2 1 * φ 2 x| ≤ 1 + Real.sqrt 2
        have heq : elemShiftMatrix 2 0 1 * φ 0 x + elemShiftMatrix 2 1 1 * φ 1 x +
            elemShiftMatrix 2 2 1 * φ 2 x = x 0 := by
          rw [hm01, hm11, hm21, hφ0, hφ1, hφ2]; ring
        rw [heq]
        linarith
      · change |elemShiftMatrix 2 0 2 * φ 0 x + elemShiftMatrix 2 1 2 * φ 1 x +
            elemShiftMatrix 2 2 2 * φ 2 x| ≤ 1 + Real.sqrt 2
        have heq : elemShiftMatrix 2 0 2 * φ 0 x + elemShiftMatrix 2 1 2 * φ 1 x +
            elemShiftMatrix 2 2 2 * φ 2 x = x 1 := by
          rw [hm02, hm12, hm22, hφ0, hφ1, hφ2]; ring
        rw [heq]
        linarith
  have hLmat : scaledLinearStepMatrix y 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [scaledLinearStepMatrix_def, scaledSubdetStepMatrix_apply, y]
  have hunit : IsUnit (scaledLinearStepMatrix y 1) := by
    rw [hLmat]
    exact isUnit_one
  have hinv_le : ‖(scaledLinearStepMatrix y 1)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
    rw [hLmat, inv_one]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    simp [Matrix.toLpLin_one]
  have hm_mem : m ∈ polynomialsDegLE (Fin 2) 1 :=
    evalFull_zero_quad_mem_polynomialsDegLE_one αL
  have hm_apply : ∀ x : EuclideanSpace ℝ (Fin 2), m x = (1 / 2 : ℝ) * x 0 + (1 / 2 : ℝ) * x 1 := by
    intro x
    dsimp only [m]
    rw [evalFull_fin_two_apply]
    simp [αL]
  have hinterp : ∀ j : Fin 3, |m (y j) - f (y j)| ≤ 0 * (1 : ℝ) ^ 2 := by
    intro j
    fin_cases j
    · simp [y, hm_apply, f]
    · change |m (y 1) - f (y 1)| ≤ 0 * (1 : ℝ) ^ 2
      have hf1 : f (y 1) = 1 / 2 := by simp [f, y, PiLp.norm_single]
      have hm1 : m (y 1) = 1 / 2 := by simp [hm_apply, y]
      rw [hm1, hf1]
      norm_num
    · change |m (y 2) - f (y 2)| ≤ 0 * (1 : ℝ) ^ 2
      have hf2 : f (y 2) = 1 / 2 := by simp [f, y, PiLp.norm_single]
      have hm2 : m (y 2) = 1 / 2 := by simp [hm_apply, y]
      rw [hm2, hf2]
      norm_num
  have hne : ∃ x ∈ Metric.closedBall (y 0) 1, f x ≠ m x := by
    refine ⟨halfDiagVec, by simpa [hy0] using halfDiagVec_mem_unitBall, ?_⟩
    have hf_hd : f halfDiagVec = 1 / 4 := by
      dsimp only [f]
      rw [norm_sq_fin_two]
      norm_num
    have hm_hd : m halfDiagVec = 1 / 2 := by
      rw [hm_apply]
      norm_num
    rw [hf_hd, hm_hd]
    norm_num
  refine ⟨f, m, Set.univ, y, 1, 1 + Real.sqrt 2, 1, 1, 0,
    by norm_num, by positivity, by norm_num, by norm_num, by norm_num,
    Set.subset_univ _, hy_mem, differentiableAt_half_norm_sq_on_univ,
    gradient_lipschitz_half_norm_sq_on_univ, hpoised, hunit, hinv_le, hm_mem, hinterp, hne, ?_⟩
  intro x hx
  exact determined_linear_error_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Set.subset_univ _) hy_mem differentiableAt_half_norm_sq_on_univ
    gradient_lipschitz_half_norm_sq_on_univ hunit hinv_le hm_mem hinterp hx

private def detQuadSampleFinTwo : Fin (quadDim 2 + 1) → EuclideanSpace ℝ (Fin 2)
  | 0 => 0
  | 1 => EuclideanSpace.single 0 1
  | 2 => -EuclideanSpace.single 0 1
  | 3 => EuclideanSpace.single 1 1
  | 4 => -EuclideanSpace.single 1 1
  | 5 => halfDiagVec

@[simp] private lemma detQuadSampleFinTwo_zero : detQuadSampleFinTwo 0 = 0 := rfl
@[simp] private lemma detQuadSampleFinTwo_one :
    detQuadSampleFinTwo 1 = EuclideanSpace.single 0 1 := rfl
@[simp] private lemma detQuadSampleFinTwo_two :
    detQuadSampleFinTwo 2 = -EuclideanSpace.single 0 1 := rfl
@[simp] private lemma detQuadSampleFinTwo_three :
    detQuadSampleFinTwo 3 = EuclideanSpace.single 1 1 := rfl
@[simp] private lemma detQuadSampleFinTwo_four :
    detQuadSampleFinTwo 4 = -EuclideanSpace.single 1 1 := rfl
@[simp] private lemma detQuadSampleFinTwo_five :
    detQuadSampleFinTwo 5 = halfDiagVec := rfl

/-- Two-dimensional intended-domain witness (`q = quadDim 2 = 5`) jointly satisfying determined
quadratic $\Lambda$-poisedness and all hypotheses and conclusions of
`determined_quadratic_error_bounds`. -/
theorem exists_determined_quadratic_witness_fin_two :
    ∃ (f m : EuclideanSpace ℝ (Fin 2) → ℝ)
      (𝒳 : Set (EuclideanSpace ℝ (Fin 2)))
      (y : Fin (quadDim 2 + 1) → EuclideanSpace ℝ (Fin 2))
      (δ Λ L κQ κ : ℝ),
      0 < δ ∧ 0 < Λ ∧ 0 ≤ L ∧ 0 < κQ ∧ 0 ≤ κ ∧
      Metric.closedBall (y 0) δ ⊆ 𝒳 ∧
      (∀ j : Fin (quadDim 2 + 1), y j ∈ Metric.closedBall (y 0) δ) ∧
      (∀ z ∈ 𝒳, DifferentiableAt ℝ f z) ∧
      (∀ u ∈ 𝒳, ∀ v ∈ 𝒳, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖) ∧
      IsDetLambdaPoised
        (fun k x ↦ (natFullFinBasis 2 k : EuclideanSpace ℝ (Fin 2) → ℝ) x)
        y (Metric.closedBall (y 0) δ) Λ ∧
      IsUnit (scaledQuadStepMatrix y δ) ∧
      ‖(scaledQuadStepMatrix y δ)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ κQ ∧
      m ∈ polynomialsDegLE (Fin 2) 2 ∧
      m ∉ polynomialsDegLE (Fin 2) 1 ∧
      (∀ j : Fin (quadDim 2 + 1), |m (y j) - f (y j)| ≤ κ * δ ^ 2) ∧
      (∀ x ∈ Metric.closedBall (y 0) δ,
        ‖Optimization.gradHessian m x‖ ≤ 2 * κQ * Real.sqrt (2 * quadDim 2) * (κ + L) ∧
        ‖∇ f x - ∇ m x‖ ≤ 2 * κQ * Real.sqrt (quadDim 2) * (1 + Real.sqrt 2) * (κ + L) * δ ∧
        |f x - m x| ≤
          (1 / 2 * L + κ + κQ * Real.sqrt (quadDim 2) * (2 + 3 * Real.sqrt 2) * (κ + L)) *
            δ ^ 2) := by
  let y := detQuadSampleFinTwo
  let φ : Fin (quadDim 2 + 1) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun k x ↦ (natFullFinBasis 2 k : EuclideanSpace ℝ (Fin 2) → ℝ) x
  have hy0 : y 0 = 0 := rfl
  have hy_mem : ∀ j : Fin (quadDim 2 + 1), y j ∈ Metric.closedBall (y 0) 1 := by
    rw [hy0]
    intro j
    fin_cases j
    · exact Metric.mem_closedBall_self zero_le_one
    · exact single_mem_unitBall 0
    · exact neg_single_mem_unitBall 0
    · exact single_mem_unitBall 1
    · exact neg_single_mem_unitBall 1
    · exact halfDiagVec_mem_unitBall
  have hpoised : IsDetPoised φ y := by
    rw [isDetPoised_iff]
    have hinj : Function.Injective (sampleMatrix φ y).mulVec := by
      intro c₁ c₂ hc
      have hdiff : sampleMatrix φ y *ᵥ (c₁ - c₂) = 0 := by
        rw [Matrix.mulVec_sub, hc, sub_self]
      let d := c₁ - c₂
      let g : (Fin 1 ⊕ Fin 2) ⊕ QuadIdx 2 → ℝ := fun u ↦ d ((fullIdxEquiv 2).symm u)
      let αL : Fin 1 ⊕ Fin 2 → ℝ := fun k ↦ g (Sum.inl k)
      let αQ : QuadIdx 2 → ℝ := fun p ↦ g (Sum.inr p)
      have heval : ∀ i : Fin (quadDim 2 + 1), evalFull αL αQ (y i) = 0 := by
        intro i
        have hi := congrFun hdiff i
        rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
        have hbij : ∑ k : Fin (quadDim 2 + 1), sampleMatrix φ y i k * d k =
            ∑ u : (Fin 1 ⊕ Fin 2) ⊕ QuadIdx 2, g u * natFullVec 2 (y i) u := by
          refine Fintype.sum_equiv (fullIdxEquiv 2) _ _ fun k ↦ ?_
          simp [φ, g, mul_comm]
        rw [hbij, Fintype.sum_sum_type] at hi
        simpa [evalFull_def, αL, αQ] using hi
      have h0 := heval 0
      have h1 := heval 1
      have h2 := heval 2
      have h3 := heval 3
      have h4 := heval 4
      have h5 := heval 5
      have he00 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by simp
      have he01 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0 := by simp
      have he10 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 0 := by simp
      have he11 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1 := by simp
      simp only [evalFull_fin_two_apply, y, detQuadSampleFinTwo_zero, detQuadSampleFinTwo_one,
        detQuadSampleFinTwo_two, detQuadSampleFinTwo_three, detQuadSampleFinTwo_four,
        detQuadSampleFinTwo_five, PiLp.zero_apply, PiLp.neg_apply,
        he00, he01, he10, he11, halfDiagVec_zero, halfDiagVec_one] at h0 h1 h2 h3 h4 h5
      have hα0 : αL (Sum.inl 0) = 0 := by linarith
      have hα1 : αL (Sum.inr 0) = 0 := by linarith
      have hα2 : αL (Sum.inr 1) = 0 := by linarith
      have hq00 : αQ ⟨(0, 0), le_rfl⟩ = 0 := by linarith
      have hq11 : αQ ⟨(1, 1), le_rfl⟩ = 0 := by linarith
      have hq01 : αQ ⟨(0, 1), by decide⟩ = 0 := by linarith
      have hg0 : ∀ u : (Fin 1 ⊕ Fin 2) ⊕ QuadIdx 2, g u = 0 := by
        rintro ((a | idx) | ⟨⟨r, s⟩, hrs⟩)
        · rw [Subsingleton.elim a 0]; exact hα0
        · fin_cases idx
          · exact hα1
          · exact hα2
        · fin_cases r <;> fin_cases s
          · exact hq00
          · exact hq01
          · exfalso; revert hrs; decide
          · exact hq11
      have hd0 : d = 0 := by
        ext k
        have hk := hg0 (fullIdxEquiv 2 k)
        simpa [g] using hk
      exact sub_eq_zero.mp hd0
    exact Matrix.mulVec_injective_iff_isUnit.mp hinj
  have hlag_repr : ∀ j : Fin (quadDim 2 + 1),
      ∃ (βL : Fin 1 ⊕ Fin 2 → ℝ) (βQ : QuadIdx 2 → ℝ),
        detLagrangePoly φ y j = evalFull βL βQ := fun j ↦
    exists_evalFull_eq_of_mem_polynomialsDegLE_two
      (detLagrangePoly_mem_polynomialsDegLE (natFullFinBasis 2) y j)
  let βL : Fin (quadDim 2 + 1) → Fin 1 ⊕ Fin 2 → ℝ := fun j ↦ (hlag_repr j).choose
  let βQ : Fin (quadDim 2 + 1) → QuadIdx 2 → ℝ := fun j ↦ (hlag_repr j).choose_spec.choose
  have hlag_eq : ∀ j : Fin (quadDim 2 + 1), detLagrangePoly φ y j = evalFull (βL j) (βQ j) :=
    fun j ↦ (hlag_repr j).choose_spec.choose_spec
  let Λ : ℝ := 1 + ∑ j : Fin (quadDim 2 + 1),
    (∑ k : Fin 1 ⊕ Fin 2, |βL j k| + ∑ p : QuadIdx 2, |βQ j p|)
  have hΛ_pos : 0 < Λ := by
    refine add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ ↦ add_nonneg ?_ ?_)
    · exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    · exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hΛ_poised : IsDetLambdaPoised φ y (Metric.closedBall (y 0) 1) Λ := by
    refine ⟨hpoised, fun j x hx ↦ ?_⟩
    rw [hy0] at hx
    rw [hlag_eq j]
    have hpt := abs_evalFull_le_on_unitBall (βL j) (βQ j) hx
    have hle_sum : ∑ k : Fin 1 ⊕ Fin 2, |βL j k| + ∑ p : QuadIdx 2, |βQ j p| ≤
        ∑ r : Fin (quadDim 2 + 1),
          (∑ k : Fin 1 ⊕ Fin 2, |βL r k| + ∑ p : QuadIdx 2, |βQ r p|) :=
      Finset.single_le_sum
        (f := fun r : Fin (quadDim 2 + 1) ↦
          ∑ k : Fin 1 ⊕ Fin 2, |βL r k| + ∑ p : QuadIdx 2, |βQ r p|)
        (fun r _ ↦ add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
        (Finset.mem_univ j)
    dsimp only [Λ]
    linarith
  obtain ⟨hQ_unit, hQ_inv⟩ := norm_inv_scaledQuadStepMatrix_le hΛ_pos zero_lt_one
    (natFullFinBasis 2) hΛ_poised
  let κQ : ℝ := 4 * Λ * Real.sqrt ((quadDim 2 + 1) ^ 3)
  have hκQ_pos : 0 < κQ := by positivity
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let mQ : QuadIdx 2 → ℝ := fun p ↦ if p.1.1 = p.1.2 then 1 else 0
  let m : EuclideanSpace ℝ (Fin 2) → ℝ := evalFull 0 mQ
  have hm_eq_f : ∀ x : EuclideanSpace ℝ (Fin 2), m x = f x := by
    intro x
    dsimp only [m, f]
    rw [evalFull_fin_two_apply, norm_sq_fin_two]
    have h01 : ((0 : Fin 2), (1 : Fin 2)).1 ≠ ((0 : Fin 2), (1 : Fin 2)).2 := by decide
    simp only [Pi.zero_apply, mQ, ↓reduceIte, h01]
    ring
  have hm_deg2 : m ∈ polynomialsDegLE (Fin 2) 2 := evalFull_mem_polynomialsDegLE 0 mQ
  have hm_not_deg1 : m ∉ polynomialsDegLE (Fin 2) 1 := by
    intro hm1
    obtain ⟨γL, hγ⟩ := exists_evalFull_zero_eq_of_mem_polynomialsDegLE_one hm1
    have h0 := congrFun hγ 0
    have h1 := congrFun hγ (EuclideanSpace.single 0 1)
    have h2 := congrFun hγ (-EuclideanSpace.single 0 1)
    rw [hm_eq_f] at h0 h1 h2
    simp only [f, evalFull_fin_two_apply, Pi.zero_apply, norm_zero, PiLp.zero_apply,
      PiLp.neg_apply] at h0 h1 h2
    have hn1 : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      simp [PiLp.norm_single]
    have hn2 : ‖-(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [norm_neg, hn1]
    have he00 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by simp
    have he01 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0 := by simp
    rw [hn1, he00, he01] at h1
    rw [hn2, he00, he01] at h2
    linarith
  have hinterp : ∀ j : Fin (quadDim 2 + 1), |m (y j) - f (y j)| ≤ 0 * (1 : ℝ) ^ 2 := by
    intro j
    rw [hm_eq_f]
    simp
  refine ⟨f, m, Set.univ, y, 1, Λ, 1, κQ, 0,
    zero_lt_one, hΛ_pos, zero_le_one, hκQ_pos, le_rfl,
    Set.subset_univ _, hy_mem, differentiableAt_half_norm_sq_on_univ,
    gradient_lipschitz_half_norm_sq_on_univ, hΛ_poised, hQ_unit, hQ_inv,
    hm_deg2, hm_not_deg1, hinterp, ?_⟩
  intro x hx
  exact determined_quadratic_error_bounds zero_lt_one zero_le_one hκQ_pos le_rfl
    (Set.subset_univ _) hy_mem differentiableAt_half_norm_sq_on_univ
    gradient_lipschitz_half_norm_sq_on_univ hQ_unit hQ_inv hm_deg2 hinterp hx

private def mfnSampleFinTwo : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => 0
  | 1 => EuclideanSpace.single 0 1
  | 2 => EuclideanSpace.single 1 1
  | 3 => halfDiagVec

@[simp] private lemma mfnSampleFinTwo_zero : mfnSampleFinTwo 0 = 0 := rfl
@[simp] private lemma mfnSampleFinTwo_one :
    mfnSampleFinTwo 1 = EuclideanSpace.single 0 1 := rfl
@[simp] private lemma mfnSampleFinTwo_two :
    mfnSampleFinTwo 2 = EuclideanSpace.single 1 1 := rfl
@[simp] private lemma mfnSampleFinTwo_three :
    mfnSampleFinTwo 3 = halfDiagVec := rfl

private lemma mfnSampleFinTwo_mem_unitBall (j : Fin 4) :
    mfnSampleFinTwo j ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  fin_cases j
  · exact Metric.mem_closedBall_self zero_le_one
  · exact single_mem_unitBall 0
  · exact single_mem_unitBall 1
  · exact halfDiagVec_mem_unitBall

private lemma isMFNPoised_mfnSampleFinTwo : IsMFNPoised mfnSampleFinTwo := by
  let y := mfnSampleFinTwo
  rw [isMFNPoised_iff_injective_and_posDef]
  have he00 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by simp
  have he01 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0 := by simp
  have he10 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 0 := by simp
  have he11 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1 := by simp
  refine ⟨?_, ?_⟩
  · intro α₁ α₂ hα
    have hdiff : sampleLinearMatrix y *ᵥ (α₁ - α₂) = 0 := by
      rw [Matrix.mulVec_sub, hα, sub_self]
    let v := α₁ - α₂
    have hv_row : ∀ i : Fin 4,
        v (Sum.inl 0) + v (Sum.inr 0) * y i 0 + v (Sum.inr 1) * y i 1 = 0 := by
      intro i
      have hi := congrFun hdiff i
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two,
        Pi.zero_apply] at hi
      simpa [v, mul_comm, add_assoc] using hi
    have hr0 := hv_row 0
    have hr1 := hv_row 1
    have hr2 := hv_row 2
    simp only [y, mfnSampleFinTwo_zero, mfnSampleFinTwo_one, mfnSampleFinTwo_two,
      PiLp.zero_apply, he00, he01, he10, he11] at hr0 hr1 hr2
    have hv0 : v (Sum.inl 0) = 0 := by linarith
    have hv1 : v (Sum.inr 0) = 0 := by linarith
    have hv2 : v (Sum.inr 1) = 0 := by linarith
    have hv_eq : v = 0 := by
      ext k
      rcases k with a | idx
      · rw [Subsingleton.elim a 0]; exact hv0
      · fin_cases idx
        · exact hv1
        · exact hv2
    exact sub_eq_zero.mp hv_eq
  · intro u hker hu
    have hk0 := congrFun hker (Sum.inl 0)
    have hk1 := congrFun hker (Sum.inr 0)
    have hk2 := congrFun hker (Sum.inr 1)
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sampleLinearMatrix_apply,
      natLinearVec_inl, natLinearVec_inr, Pi.zero_apply] at hk0 hk1 hk2
    rw [Fin.sum_univ_four] at hk0 hk1 hk2
    simp only [mfnSampleFinTwo_zero, mfnSampleFinTwo_one, mfnSampleFinTwo_two,
      mfnSampleFinTwo_three, PiLp.zero_apply, he00, he01, he10, he11,
      halfDiagVec_zero, halfDiagVec_one] at hk0 hk1 hk2
    have hu1 : u 1 = -(1 / 2 : ℝ) * u 3 := by linarith
    have hu2 : u 2 = -(1 / 2 : ℝ) * u 3 := by linarith
    have hu0 : u 0 = 0 := by linarith
    have hu3_ne : u 3 ≠ 0 := by
      intro h30
      apply hu
      ext i
      fin_cases i <;> simp [hu0, hu1, hu2, h30]
    let q01 : QuadIdx 2 := ⟨(0, 1), by decide⟩
    have hq01_val : ((sampleQuadMatrix y)ᵀ *ᵥ u) q01 = (1 / 4 : ℝ) * u 3 := by
      have h01 : q01.1.1 ≠ q01.1.2 := by decide
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sampleQuadMatrix_apply,
        natQuadVec_def, h01, ↓reduceIte, q01]
      rw [Fin.sum_univ_four]
      simp only [y, mfnSampleFinTwo_zero, mfnSampleFinTwo_one, mfnSampleFinTwo_two,
        mfnSampleFinTwo_three, PiLp.zero_apply, he00, he01, he10, he11,
        halfDiagVec_zero, halfDiagVec_one]
      ring
    have hpos_q01 : 0 < (((sampleQuadMatrix y)ᵀ *ᵥ u) q01) ^ 2 := by
      rw [hq01_val]
      positivity
    rw [dotProduct_sampleQuadMatrix_mul_transpose]
    exact lt_of_lt_of_le hpos_q01
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ q01))

private lemma exists_isMFNLambdaPoised_mfnSampleFinTwo :
    ∃ Λ : ℝ, 0 < Λ ∧ IsMFNLambdaPoised mfnSampleFinTwo (Metric.closedBall 0 1) Λ := by
  let y := mfnSampleFinTwo
  let Λ : ℝ := 1 + ∑ j : Fin 4,
    (∑ k : Fin 1 ⊕ Fin 2, |mfnLagrangeLinearCoeff y j k| +
      ∑ p : QuadIdx 2, |mfnLagrangeQuadCoeff y j p|)
  have hΛ_pos : 0 < Λ := by
    refine add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ ↦ add_nonneg ?_ ?_)
    · exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    · exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨Λ, hΛ_pos, ?_⟩
  rw [isMFNLambdaPoised_iff_abs_mfnLagrangePoly_le]
  refine ⟨isMFNPoised_mfnSampleFinTwo, fun x hx j ↦ ?_⟩
  rw [mfnLagrangePoly_apply]
  have hpt := abs_evalFull_le_on_unitBall (mfnLagrangeLinearCoeff y j)
    (mfnLagrangeQuadCoeff y j) hx
  have hle_sum : ∑ k : Fin 1 ⊕ Fin 2, |mfnLagrangeLinearCoeff y j k| +
      ∑ p : QuadIdx 2, |mfnLagrangeQuadCoeff y j p| ≤
      ∑ r : Fin 4, (∑ k : Fin 1 ⊕ Fin 2, |mfnLagrangeLinearCoeff y r k| +
        ∑ p : QuadIdx 2, |mfnLagrangeQuadCoeff y r p|) :=
    Finset.single_le_sum
      (f := fun r : Fin 4 ↦
        ∑ k : Fin 1 ⊕ Fin 2, |mfnLagrangeLinearCoeff y r k| +
          ∑ p : QuadIdx 2, |mfnLagrangeQuadCoeff y r p|)
      (fun r _ ↦ add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      (Finset.mem_univ j)
  dsimp only [Λ, y]
  linarith

/-- Strictly underdetermined two-dimensional MFN witness (`n = 2 < p = 3 < q = quadDim 2 = 5`)
jointly satisfying `IsMFNPoised`, `IsMFNLambdaPoised`, genuinely quadratic `relaxedMFNModel`, and
all hypotheses and conclusions of `underdetermined_quadratic_error_bounds`. -/
theorem exists_underdetermined_mfn_witness_fin_two :
    ∃ (f m : EuclideanSpace ℝ (Fin 2) → ℝ)
      (𝒳 : Set (EuclideanSpace ℝ (Fin 2)))
      (y : Fin 4 → EuclideanSpace ℝ (Fin 2))
      (δ Λ L κs κH κ : ℝ),
      2 < 3 ∧ 3 < quadDim 2 ∧
      0 < δ ∧ 0 < Λ ∧ 0 ≤ L ∧ 0 < κs ∧ 0 ≤ κH ∧ 0 ≤ κ ∧
      Metric.closedBall (y 0) δ ⊆ 𝒳 ∧
      (∀ j : Fin 4, y j ∈ Metric.closedBall (y 0) δ) ∧
      IsMFNPoised y ∧
      IsMFNLambdaPoised y (Metric.closedBall (y 0) δ) Λ ∧
      (∀ z ∈ 𝒳, DifferentiableAt ℝ f z) ∧
      (∀ u ∈ 𝒳, ∀ v ∈ 𝒳, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖) ∧
      Function.Injective (subdetStepMatrix y).mulVec ∧
      ‖(scaledSubdetStepMatrix y δ).pinv.toEuclideanLin.toContinuousLinearMap‖ ≤ κs ∧
      m = relaxedMFNModel y (fun j ↦ f (y j)) ∧
      m ∈ polynomialsDegLE (Fin 2) 2 ∧
      m ∉ polynomialsDegLE (Fin 2) 1 ∧
      (∀ z ∈ Metric.closedBall (y 0) δ, ‖Optimization.gradHessian m z‖ ≤ κH) ∧
      (∀ j : Fin 4, |m (y j) - f (y j)| ≤ κ * δ ^ 2) ∧
      (∀ x ∈ Metric.closedBall (y 0) δ,
        |f x - m x| ≤
          (1 / 2 * (L + κH) + κ + 2 * κs * Real.sqrt 3 * (L + κ + 3 / 4 * κH)) * δ ^ 2 ∧
        ‖∇ f x - ∇ m x‖ ≤ 2 * κs * Real.sqrt 3 * (L + κ + 3 / 4 * κH) * δ) := by
  let y := mfnSampleFinTwo
  have hy0 : y 0 = 0 := rfl
  have hy_mem : ∀ j : Fin 4, y j ∈ Metric.closedBall (y 0) 1 := by
    rw [hy0]
    exact mfnSampleFinTwo_mem_unitBall
  have hy_poised : IsMFNPoised y := isMFNPoised_mfnSampleFinTwo
  obtain ⟨Λ, hΛ_pos, hΛ_poised0⟩ := exists_isMFNLambdaPoised_mfnSampleFinTwo
  have hΛ_poised : IsMFNLambdaPoised y (Metric.closedBall (y 0) 1) Λ := by
    simpa [hy0, y] using hΛ_poised0
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let γ : Fin 4 → ℝ := fun j ↦ f (y j)
  let m : EuclideanSpace ℝ (Fin 2) → ℝ := relaxedMFNModel y γ
  let κs : ℝ := 1 + ‖(scaledSubdetStepMatrix y 1).pinv.toEuclideanLin.toContinuousLinearMap‖
  have hκs_pos : 0 < κs :=
    add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)
  have hpinv_le : ‖(scaledSubdetStepMatrix y 1).pinv.toEuclideanLin.toContinuousLinearMap‖ ≤ κs :=
    by dsimp only [κs]; linarith
  let αQ_m : QuadIdx 2 → ℝ := ∑ j : Fin 4, γ j • mfnLagrangeQuadCoeff y j
  let κH : ℝ := Real.sqrt 2 * ‖WithLp.toLp 2 αQ_m‖
  have hκH_nn : 0 ≤ κH := by positivity
  have hH_le : ∀ z ∈ Metric.closedBall (y 0) 1, ‖Optimization.gradHessian m z‖ ≤ κH := by
    intro z _
    dsimp only [m, κH, αQ_m]
    rw [relaxedMFNModel_eq_evalFull]
    exact norm_gradHessian_evalFull_le _ _ z
  have hm_deg2 : m ∈ polynomialsDegLE (Fin 2) 2 := relaxedMFNModel_mem_polynomialsDegLE y γ
  have hm_sample : ∀ j : Fin 4, m (y j) = f (y j) := fun j ↦
    hy_poised.relaxedMFNModel_apply_sample γ j
  have hm_not_deg1 : m ∉ polynomialsDegLE (Fin 2) 1 := by
    intro hm1
    obtain ⟨βL, hβ⟩ := exists_evalFull_zero_eq_of_mem_polynomialsDegLE_one hm1
    have h0 := (congrFun hβ (y 0)).symm.trans (hm_sample 0)
    have h1 := (congrFun hβ (y 1)).symm.trans (hm_sample 1)
    have h2 := (congrFun hβ (y 2)).symm.trans (hm_sample 2)
    have h3 := (congrFun hβ (y 3)).symm.trans (hm_sample 3)
    have he00 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by simp
    have he01 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0 := by simp
    have he10 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 0 := by simp
    have he11 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1 := by simp
    simp only [evalFull_fin_two_apply, Pi.zero_apply, f, norm_sq_fin_two,
      y, mfnSampleFinTwo_zero, mfnSampleFinTwo_one, mfnSampleFinTwo_two, mfnSampleFinTwo_three,
      PiLp.zero_apply, he00, he01, he10, he11, halfDiagVec_zero, halfDiagVec_one] at h0 h1 h2 h3
    linarith
  have hinterp : ∀ j : Fin 4, |m (y j) - f (y j)| ≤ 0 * (1 : ℝ) ^ 2 := by
    intro j
    rw [hm_sample j]
    simp
  have hinj : Function.Injective (subdetStepMatrix y).mulVec :=
    hy_poised.mulVec_subdetStepMatrix_injective
  refine ⟨f, m, Set.univ, y, 1, Λ, 1, κs, κH, 0,
    by decide, by norm_num [quadDim_def],
    zero_lt_one, hΛ_pos, zero_le_one, hκs_pos, hκH_nn, le_rfl,
    Set.subset_univ _, hy_mem, hy_poised, hΛ_poised,
    differentiableAt_half_norm_sq_on_univ, gradient_lipschitz_half_norm_sq_on_univ,
    hinj, hpinv_le, rfl, hm_deg2, hm_not_deg1, hH_le, hinterp, ?_⟩
  intro x hx
  exact underdetermined_quadratic_error_bounds zero_lt_one zero_le_one hκs_pos hκH_nn le_rfl
    (Set.subset_univ _) hy_mem differentiableAt_half_norm_sq_on_univ
    gradient_lipschitz_half_norm_sq_on_univ hinj hpinv_le hm_deg2 hH_le hinterp hx

end IntendedDomainWitnesses

/-! ### 3. Compiling Counterexamples for Source Discrepancies -/

section SourceErrataCounterexamples

/-- Strictly underdetermined MFN counterexample (`n = 2 < p = 3 < q = 5`) showing that for an
MFN-poised unit-ball sample set `y`, an evaluation point `x ∈ closedBall 0 1`, and the exact MFN
multiplier solution `lam` at `x`, the linear constraint
`Qᵀ *ᵥ ((elemShiftInvMatrix 3)ᵀ *ᵥ lam) = natLinearVec 2 x` holds while
`(elemShiftInvMatrix 3)ᵀ *ᵥ lam ≠ Qᵀ.pinv *ᵥ natLinearVec 2 x` and
`‖Qᵀ.pinv *ᵥ natLinearVec 2 x‖ < ‖(elemShiftInvMatrix 3)ᵀ *ᵥ lam‖`. -/
theorem erratum_kkt_transpose_pinv_counterexample :
    ∃ (y : Fin 4 → EuclideanSpace ℝ (Fin 2))
      (x : EuclideanSpace ℝ (Fin 2))
      (lam : Fin 4 → ℝ),
      let Q : Matrix (Fin 4) (Fin 1 ⊕ Fin 2) ℝ := elemShiftMatrix 3 * sampleLinearMatrix y
      2 < 3 ∧ 3 < quadDim 2 ∧
      y 0 = 0 ∧
      (∀ j : Fin 4, y j ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      IsMFNPoised y ∧
      (∃ Λ : ℝ, 0 < Λ ∧ IsMFNLambdaPoised y (Metric.closedBall 0 1) Λ) ∧
      x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      IsMFNMultiplierSol y x lam ∧
      (Q.pinv)ᵀ = Qᵀ.pinv ∧
      Qᵀ *ᵥ ((elemShiftInvMatrix 3)ᵀ *ᵥ lam) = natLinearVec 2 x ∧
      (elemShiftInvMatrix 3)ᵀ *ᵥ lam ≠ Qᵀ.pinv *ᵥ natLinearVec 2 x ∧
      ‖WithLp.toLp 2 (Qᵀ.pinv *ᵥ natLinearVec 2 x)‖ <
        ‖WithLp.toLp 2 ((elemShiftInvMatrix 3)ᵀ *ᵥ lam)‖ := by
  let y := mfnSampleFinTwo
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let lam : Fin 4 → ℝ := Pi.single 1 1
  let Q : Matrix (Fin 4) (Fin 1 ⊕ Fin 2) ℝ := elemShiftMatrix 3 * sampleLinearMatrix y
  have hx_eq_y1 : y 1 = x := rfl
  have hML_lam : (sampleLinearMatrix y)ᵀ *ᵥ lam = natLinearVec 2 x := by
    ext k
    simp [Matrix.mulVec, dotProduct, lam, Pi.single_apply, y, x]
  have hMQ_lam : (sampleQuadMatrix y)ᵀ *ᵥ lam = natQuadVec 2 x := by
    ext q
    simp [Matrix.mulVec, dotProduct, lam, Pi.single_apply, y, x]
  have hsol : IsMFNMultiplierSol y x lam := by
    rw [isMFNMultiplierSol_def]
    refine ⟨hML_lam, fun nu _ ↦ ?_⟩
    rw [hMQ_lam, sub_self]
    have hz : WithLp.toLp 2 (0 : QuadIdx 2 → ℝ) = 0 := rfl
    rw [hz, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  have hpinv_tr : (Q.pinv)ᵀ = Qᵀ.pinv := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.pinv_conjTranspose Q).symm
  let w : Fin 4 → ℝ := (elemShiftInvMatrix 3)ᵀ *ᵥ lam
  have hQTw : Qᵀ *ᵥ w = natLinearVec 2 x := by
    dsimp only [Q, w]
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← Matrix.mul_assoc,
      elemShiftInvMatrix_mul, Matrix.one_mul, hML_lam]
  let z : Fin 4 → ℝ := Qᵀ.pinv *ᵥ natLinearVec 2 x
  have hz_range : ∃ c : Fin 1 ⊕ Fin 2 → ℝ, z = Q *ᵥ c := by
    have hpinv_id : Qᵀ.pinv = Q * ((Qᵀ.pinv)ᵀ * Qᵀ.pinv) := by
      have hherm : (Qᵀ.pinv * Qᵀ)ᵀ = Qᵀ.pinv * Qᵀ := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.isHermitian_pinv_mul Qᵀ).eq
      calc Qᵀ.pinv
          = (Qᵀ.pinv * Qᵀ) * Qᵀ.pinv := (Matrix.pinv_mul_self_mul_pinv Qᵀ).symm
        _ = (Qᵀ.pinv * Qᵀ)ᵀ * Qᵀ.pinv := by rw [hherm]
        _ = (Q * (Qᵀ.pinv)ᵀ) * Qᵀ.pinv := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = Q * ((Qᵀ.pinv)ᵀ * Qᵀ.pinv) := Matrix.mul_assoc _ _ _
    refine ⟨((Qᵀ.pinv)ᵀ * Qᵀ.pinv) *ᵥ natLinearVec 2 x, ?_⟩
    calc z
        = Qᵀ.pinv *ᵥ natLinearVec 2 x := rfl
      _ = (Q * ((Qᵀ.pinv)ᵀ * Qᵀ.pinv)) *ᵥ natLinearVec 2 x := by
          conv_lhs => rw [hpinv_id]
      _ = Q *ᵥ (((Qᵀ.pinv)ᵀ * Qᵀ.pinv) *ᵥ natLinearVec 2 x) :=
          (Matrix.mulVec_mulVec _ _ _).symm
  have hw_ne_z : w ≠ z := by
    intro hwz
    obtain ⟨c, hc⟩ := hz_range
    have hQ_block : Q = shiftedLinearStepBlock y := elemShiftMatrix_mul_sampleLinearMatrix y
    have hQc : ∀ i' : Fin 3,
        (Q *ᵥ c) i'.succ =
          c (Sum.inr 0) * (y i'.succ 0 - y 0 0) + c (Sum.inr 1) * (y i'.succ 1 - y 0 1) := by
      intro i'
      rw [hQ_block, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
        Fin.sum_univ_two]
      change (0 : ℝ) * c (Sum.inl 0) +
          (subdetStepMatrix y i' 0 * c (Sum.inr 0) + subdetStepMatrix y i' 1 * c (Sum.inr 1)) =
        c (Sum.inr 0) * (y i'.succ 0 - y 0 0) + c (Sum.inr 1) * (y i'.succ 1 - y 0 1)
      simp only [subdetStepMatrix_apply]
      ring
    have he00 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by simp
    have he01 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0 := by simp
    have he10 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 0 := by simp
    have he11 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1 := by simp
    have hz1 : (Q *ᵥ c) 1 = c (Sum.inr 0) := by
      simpa [y, he00, he01] using hQc 0
    have hz2 : (Q *ᵥ c) 2 = c (Sum.inr 1) := by
      simpa [y, he10, he11] using hQc 1
    have hz3 : (Q *ᵥ c) 3 = (1 / 2 : ℝ) * c (Sum.inr 0) + (1 / 2 : ℝ) * c (Sum.inr 1) := by
      have h : (Q *ᵥ c) 3 =
          c (Sum.inr 0) * (y 3 0 - y 0 0) + c (Sum.inr 1) * (y 3 1 - y 0 1) := hQc 2
      simp only [y, mfnSampleFinTwo_three, mfnSampleFinTwo_zero, PiLp.zero_apply,
        halfDiagVec_zero, halfDiagVec_one, sub_zero] at h
      linarith
    have hz_rel : z 3 = (1 / 2 : ℝ) * z 1 + (1 / 2 : ℝ) * z 2 := by
      rw [hc]
      linarith
    have hw_vec : w = Fin.cases (∑ j : Fin 4, lam j) (fun i ↦ lam i.succ) :=
      elemShiftInvMatrix_transpose_mulVec lam
    have hw1 : w 1 = 1 := by
      change w (Fin.succ 0) = 1
      rw [hw_vec]
      dsimp only
      rw [Fin.cases_succ]
      simp [lam]
    have hw2 : w 2 = 0 := by
      change w (Fin.succ 1) = 0
      rw [hw_vec]
      dsimp only
      rw [Fin.cases_succ]
      simp [lam]
    have hw3 : w 3 = 0 := by
      change w (Fin.succ 2) = 0
      rw [hw_vec]
      dsimp only
      rw [Fin.cases_succ]
      simp [lam]
    rw [← hwz, hw1, hw2, hw3] at hz_rel
    norm_num at hz_rel
  have hnorm_lt : ‖WithLp.toLp 2 z‖ < ‖WithLp.toLp 2 w‖ := by
    let bE : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2) := WithLp.toLp 2 (natLinearVec 2 x)
    let wE : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 w
    have hls : Qᵀ.IsLeastSquaresSol bE wE := by
      apply Matrix.isLeastSquaresSol_of_toEuclideanLin_eq
      ext k
      exact congrFun hQTw k
    have hzE : Qᵀ.pinv.toEuclideanLin bE = WithLp.toLp 2 z := rfl
    have hpyth := Matrix.norm_sq_eq_norm_pinv_sq_add_norm_sub_sq hls
    rw [hzE] at hpyth
    have hsub_ne : wE - WithLp.toLp 2 z ≠ 0 := by
      intro h0
      exact hw_ne_z (congrArg WithLp.ofLp (sub_eq_zero.mp h0))
    have hsub_pos : 0 < ‖wE - WithLp.toLp 2 z‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr hsub_ne) 2
    have hsq_lt : ‖WithLp.toLp 2 z‖ ^ 2 < ‖wE‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 z), norm_nonneg wE]
  exact ⟨y, x, lam, by decide, by norm_num [quadDim_def], rfl,
    mfnSampleFinTwo_mem_unitBall, isMFNPoised_mfnSampleFinTwo,
    exists_isMFNLambdaPoised_mfnSampleFinTwo, single_mem_unitBall 0,
    hsol, hpinv_tr, hQTw, hw_ne_z, hnorm_lt⟩

/-- One-dimensional counterexample showing that the equal-coordinate Euclidean unit vector
`vBar = fun _ ↦ 1 / √2` on `Fin 1 ⊕ Fin 1` admits no positive rescaling `v = β • vBar` with
`‖v‖_∞ = 1` inside the open interval `(0, √(1 + 1))`, requiring the upper endpoint
`β = √(1 + 1)`. -/
theorem erratum_obs01_open_interval_counterexample :
    let vBar : Fin 1 ⊕ Fin 1 → ℝ := fun _ ↦ 1 / Real.sqrt 2
    ‖WithLp.toLp 2 vBar‖ = 1 ∧
      ∀ (β : ℝ) (v : Fin 1 ⊕ Fin 1 → ℝ),
        v = β • vBar → ‖WithLp.toLp ⊤ v‖ = 1 →
          (0 < β → β = Real.sqrt ((1 : ℕ) + 1)) ∧
          β ∉ Set.Ioo 0 (Real.sqrt ((1 : ℕ) + 1)) := by
  have h11 : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
  obtain ⟨hnorm, hscale⟩ := scale_inf_norm_eq_sqrt_of_const_unit 1
  simp only [h11] at hnorm hscale ⊢
  refine ⟨hnorm, fun β v hv htop ↦ ?_⟩
  rw [hv] at htop
  have hpos_eq : 0 < β → β = Real.sqrt 2 := fun hβ ↦ hscale β hβ htop
  refine ⟨hpos_eq, fun hmem ↦ ?_⟩
  exact hmem.2.ne (hpos_eq hmem.1)

end SourceErrataCounterexamples

end Papers.arxiv_2205_11358
