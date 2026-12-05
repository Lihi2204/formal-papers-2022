/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Taghvaei, Bamdad Hosseini, "An
   Optimal Transport Formulation of Bayes' Law for Nonlinear Filtering Algorithms",
   arXiv:2203.11869, https://arxiv.org/abs/2203.11869. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Papers.arxiv_2203_11869.Defs

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Quadratic Potentials and EnKF Dual Objective Reduction (Section 3.1)

This module formalizes the first half of Section 3.1 (, `main.tex` lines
378–420 and Appendix A lines 700–707) of Taghvaei and Hosseini (`arXiv:2203.11869v2`):

1. **Quadratic potentials (`eq:FQ`)**:
   `convexOn_quadPotential`, `hasGradientAt_quadPotential`, `gradient_quadPotential`,
   `realPartialFenchelConjugate_quadPotential`, `isDualPotential_quadPotential`, and
   `isDualIntegrable_quadPotential` (with matrix symmetry/positivity helpers
   `inner_toEuclideanLin_nonneg_of_posSemidef`, `isSymm_of_posSemidef`, and
   `isSymm_inv_of_posDef`).
2. **Reduction of the Monge–Kantorovich dual objective (`eq:J-FQ`)**:
   `mkDualObj_quadPotential`.

The finite-dimensional optimality analysis (`prop:quadratic`), Gaussian exactness, and empirical
EnKF comparisons follow in `Papers.arxiv_2203_11869.EnKFEmpirical`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Gradient

namespace Papers.arxiv_2203_11869

/-! ### Auxiliary Euclidean and Matrix Identities -/

section Helpers

private lemma inner_toEuclideanLin_eq_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : Matrix ι κ ℝ)
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    ⟪x, M.toEuclideanLin y⟫ = ⟪Mᵀ.toEuclideanLin x, y⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma inner_toEuclideanLin_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (x y : EuclideanSpace ℝ ι) :
    ⟪x, A.toEuclideanLin y⟫ = ⟪y, A.toEuclideanLin x⟫ := by
  rw [inner_toEuclideanLin_eq_transpose, hA.eq, real_inner_comm]

private lemma toEuclideanLin_mul_apply {ι κ τ : Type*} [Fintype κ] [Fintype τ]
    [DecidableEq κ] [DecidableEq τ]
    (A : Matrix ι κ ℝ) (B : Matrix κ τ ℝ) (x : EuclideanSpace ℝ τ) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) :
    (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
  ext i
  simp

/-- A positive-semidefinite matrix defines a nonnegative quadratic form on `EuclideanSpace ℝ ι`.
-/
theorem inner_toEuclideanLin_nonneg_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (x : EuclideanSpace ℝ ι) :
    0 ≤ ⟪x, A.toEuclideanLin x⟫ := by
  have h := (Matrix.isPositive_toEuclideanLin_iff.mpr hA).2 x
  simpa only [RCLike.re_to_real, real_inner_comm] using h

/-- A positive-semidefinite real matrix is symmetric. -/
theorem isSymm_of_posSemidef {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.PosSemidef) : A.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hA.isHermitian

/-- The inverse of a positive-definite real matrix is symmetric. -/
theorem isSymm_inv_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : A⁻¹.IsSymm :=
  isSymm_of_posSemidef hA.inv.posSemidef

private lemma trace_mul_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    (A * Matrix.vecMulVec v.ofLp v.ofLp).trace = ⟪v, A.toEuclideanLin v⟫ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end Helpers

/-! ### 1. Quadratic Potentials (`eq:FQ`) -/

section QuadPotentialProps

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- A quadratic potential `quadPotential A K b · y` is convex on `EuclideanSpace ℝ ι` whenever
`A` is positive semidefinite (`eq:FQ`). -/
theorem convexOn_quadPotential {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (K : Matrix ι κ ℝ) (b : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    ConvexOn ℝ Set.univ (fun x ↦ quadPotential A K b x y) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a bw ha hb hab ↦ ?_⟩
  have hsymm : A.IsSymm := isSymm_of_posSemidef hA
  set L := A.toEuclideanLin
  have hdiff :
      a * quadPotential A K b x₁ y + bw * quadPotential A K b x₂ y -
        quadPotential A K b (a • x₁ + bw • x₂) y =
      (1 / 2 : ℝ) * (a * bw) * ⟪x₁ - x₂, L (x₁ - x₂)⟫ := by
    simp only [quadPotential_def, map_add, map_sub, map_smul, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hcross : ⟪x₂, L x₁⟫ = ⟪x₁, L x₂⟫ := inner_toEuclideanLin_symm hsymm x₂ x₁
    have ha1 : a = 1 - bw := by linarith
    rw [hcross, ha1]
    ring
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * (a * bw) * ⟪x₁ - x₂, L (x₁ - x₂)⟫ :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg ha hb))
      (inner_toEuclideanLin_nonneg_of_posSemidef hA (x₁ - x₂))
  simp only [smul_eq_mul]
  linarith

/-- For symmetric `A`, the Fréchet gradient of `quadPotential A K b · y` at `x` is the affine
transport map `quadTransportMap A K b x y` (`main.tex` line 387). -/
theorem hasGradientAt_quadPotential {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (K : Matrix ι κ ℝ) (b : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ κ) :
    HasGradientAt (fun z ↦ quadPotential A K b z y) (quadTransportMap A K b x y) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  set L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  set c := K.toEuclideanLin y + b
  have hquad : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ ⟪z, L z⟫)
      ((fderivInnerCLM ℝ (x, L x)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)).prod L)) x :=
    (hasFDerivAt_id x).inner ℝ L.hasFDerivAt
  have hhalf : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ⟪z, L z⟫)
      (innerSL ℝ (A.toEuclideanLin x)) x := by
    convert hquad.const_mul (1 / 2 : ℝ) using 1
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, L, Matrix.toEuclideanCLM_apply]
    rw [inner_toEuclideanLin_symm hA x v, real_inner_comm v (A.toEuclideanLin x)]
    ring
  have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ ⟪z, c⟫) (innerSL ℝ c) x := by
    simpa [real_inner_comm] using (innerSL ℝ c).hasFDerivAt (x := x)
  have hfun : (fun z : EuclideanSpace ℝ ι ↦ quadPotential A K b z y) =
      (fun z ↦ (1 / 2 : ℝ) * ⟪z, L z⟫) + fun z ↦ ⟪z, c⟫ := by
    ext z
    simp [quadPotential_def, L, c]
  have hder : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (quadTransportMap A K b x y) =
      innerSL ℝ (A.toEuclideanLin x) + innerSL ℝ c := by
    ext v
    simp [quadTransportMap_def, c, add_assoc]
  rw [hfun, hder]
  exact hhalf.add hlin

/-- Gradient of `quadPotential A K b · y` for symmetric `A` (`main.tex` line 387). -/
theorem gradient_quadPotential {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (K : Matrix ι κ ℝ) (b : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ κ) :
    gradient (fun z ↦ quadPotential A K b z y) x = quadTransportMap A K b x y :=
  (hasGradientAt_quadPotential hA K b x y).gradient

/-- Exact partial Fenchel conjugate of a quadratic potential with positive-definite `A`:
`f^*(x, y) = (1/2) ⟪x - K y - b, A⁻¹ (x - K y - b)⟫` (`main.tex` Appendix A, lines 702–706). -/
theorem realPartialFenchelConjugate_quadPotential {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (K : Matrix ι κ ℝ) (b : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ κ) :
    realPartialFenchelConjugate (quadPotential A K b) x y =
      (((1 / 2 : ℝ) *
        ⟪x - K.toEuclideanLin y - b,
          A⁻¹.toEuclideanLin (x - K.toEuclideanLin y - b)⟫ : ℝ) : EReal) := by
  set u := x - K.toEuclideanLin y - b
  set z₀ := A⁻¹.toEuclideanLin u
  have hsymm : A.IsSymm := isSymm_of_posSemidef hA.posSemidef
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hAz₀ : A.toEuclideanLin z₀ = u := by
    rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv _ hAdet, toEuclideanLin_one_apply]
  have hval : (1 / 2 : ℝ) * ⟪z₀, A.toEuclideanLin z₀⟫ =
      (1 / 2 : ℝ) * ⟪u, A⁻¹.toEuclideanLin u⟫ := by
    rw [hAz₀, real_inner_comm]
  have hsq (z : EuclideanSpace ℝ ι) :
      ⟪z, x⟫ - quadPotential A K b z y =
        (1 / 2 : ℝ) * ⟪u, A⁻¹.toEuclideanLin u⟫ -
          (1 / 2 : ℝ) * ⟪z - z₀, A.toEuclideanLin (z - z₀)⟫ := by
    have h1 : ⟪z, x⟫ - quadPotential A K b z y =
        ⟪z, A.toEuclideanLin z₀⟫ - (1 / 2 : ℝ) * ⟪z, A.toEuclideanLin z⟫ := by
      rw [hAz₀, quadPotential_def]
      have hu : x - (K.toEuclideanLin y + b) = u := by simp only [u]; abel
      rw [← hu, inner_sub_right]
      ring
    rw [h1, ← hval]
    simp only [map_sub, inner_sub_left, inner_sub_right]
    have hcross : ⟪z₀, A.toEuclideanLin z⟫ = ⟪z, A.toEuclideanLin z₀⟫ :=
      inner_toEuclideanLin_symm hsymm z₀ z
    rw [hcross]
    ring
  rw [realPartialFenchelConjugate_def]
  apply le_antisymm
  · refine TauCeti.fenchelConjugate_le (innerₗ (EuclideanSpace ℝ ι)) fun z ↦ ?_
    rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff, hsq z]
    have hnn : 0 ≤ (1 / 2 : ℝ) * ⟪z - z₀, A.toEuclideanLin (z - z₀)⟫ :=
      mul_nonneg (by norm_num) (inner_toEuclideanLin_nonneg_of_posSemidef hA.posSemidef _)
    linarith
  · have hle := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ ι))
      (fun z ↦ (quadPotential A K b z y : EReal)) z₀ x
    rw [innerₗ_apply_apply, ← EReal.coe_sub, hsq z₀, sub_self, map_zero, inner_zero_right,
      mul_zero, sub_zero] at hle
    exact hle

/-- Every quadratic potential with positive-semidefinite `A` is an admissible dual potential
`f(·, y) ∈ CVX(μ)` when `μ` has finite second moment (`main.tex` lines 380–384). -/
theorem isDualPotential_quadPotential {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ]
    (hμ : MemLp id 2 μ) {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (K : Matrix ι κ ℝ) (b : EuclideanSpace ℝ ι) :
    IsDualPotential μ (quadPotential A K b) := by
  refine ⟨?_, convexOn_quadPotential hA K b, fun y ↦ ?_⟩
  · have hcont : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
        quadPotential A K b p.1 p.2) := by
      simp only [quadPotential_def]
      fun_prop
    rw [show Function.uncurry (quadPotential A K b) =
        fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ quadPotential A K b p.1 p.2 from
      funext fun ⟨_, _⟩ ↦ rfl]
    exact hcont.measurable
  · set c := K.toEuclideanLin y + b
    have hcont : Continuous (fun x ↦ quadPotential A K b x y) := by
      simp only [quadPotential_def]
      fun_prop
    have hint1 : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2) μ := hμ.norm.integrable_sq
    have hint2 : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖) μ :=
      (hμ.integrable one_le_two).norm
    have hdom : Integrable (fun x : EuclideanSpace ℝ ι ↦
        (1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖x‖ ^ 2 + ‖c‖ * ‖x‖) μ :=
      (hint1.const_mul _).add (hint2.const_mul _)
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, quadPotential_def]
    calc |(1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫ + ⟪x, c⟫|
        ≤ |(1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫| + |⟪x, c⟫| := abs_add_le _ _
      _ ≤ (1 / 2 : ℝ) * (‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖) + ‖x‖ * ‖c‖ := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          exact add_le_add
            (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num))
            (abs_real_inner_le_norm _ _)
      _ ≤ (1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖x‖ ^ 2 + ‖c‖ * ‖x‖ := by
          have hAx := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm x
          nlinarith [norm_nonneg x, norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) A)]

private lemma abs_quadPotential_le (A : Matrix ι ι ℝ) (K : Matrix ι κ ℝ)
    (b x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    |quadPotential A K b x y| ≤
      max ((1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ +
          ‖K.toEuclideanLin.toContinuousLinearMap‖ / 2 + 1)
        (‖K.toEuclideanLin.toContinuousLinearMap‖ / 2 + ‖b‖ ^ 2 / 4) *
        (‖x‖ ^ 2 + ‖y‖ ^ 2 + 1) := by
  set Kclm := K.toEuclideanLin.toContinuousLinearMap
  set C := max ((1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ + ‖Kclm‖ / 2 + 1)
    (‖Kclm‖ / 2 + ‖b‖ ^ 2 / 4)
  have h1 : |⟪x, A.toEuclideanLin x⟫| ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖x‖ ^ 2 := by
    have hAx : ‖A.toEuclideanLin x‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖x‖ :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm x
    calc |⟪x, A.toEuclideanLin x⟫| ≤ ‖x‖ * ‖A.toEuclideanLin x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left hAx (norm_nonneg _)
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖x‖ ^ 2 := by ring
  have h2 : |⟪x, K.toEuclideanLin y + b⟫| ≤ ‖Kclm‖ * (‖x‖ * ‖y‖) + ‖b‖ * ‖x‖ := by
    have hKy : ‖K.toEuclideanLin y‖ ≤ ‖Kclm‖ * ‖y‖ := Kclm.le_opNorm y
    have hKyb : ‖K.toEuclideanLin y + b‖ ≤ ‖Kclm‖ * ‖y‖ + ‖b‖ :=
      (norm_add_le _ _).trans (add_le_add_left hKy ‖b‖)
    calc |⟪x, K.toEuclideanLin y + b⟫|
        ≤ ‖x‖ * ‖K.toEuclideanLin y + b‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖Kclm‖ * ‖y‖ + ‖b‖) := mul_le_mul_of_nonneg_left hKyb (norm_nonneg _)
      _ = ‖Kclm‖ * (‖x‖ * ‖y‖) + ‖b‖ * ‖x‖ := by ring
  have hxy : ‖x‖ * ‖y‖ ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 := by
    have hsq : 0 ≤ (‖x‖ - ‖y‖) ^ 2 := sq_nonneg _
    linarith [show (‖x‖ - ‖y‖) ^ 2 = ‖x‖ ^ 2 - 2 * (‖x‖ * ‖y‖) + ‖y‖ ^ 2 by ring]
  have hxb : ‖b‖ * ‖x‖ ≤ ‖x‖ ^ 2 + ‖b‖ ^ 2 / 4 := by
    have hsq : 0 ≤ (‖x‖ - ‖b‖ / 2) ^ 2 := sq_nonneg _
    linarith [show (‖x‖ - ‖b‖ / 2) ^ 2 = ‖x‖ ^ 2 - ‖b‖ * ‖x‖ + ‖b‖ ^ 2 / 4 by ring]
  have hC1 : (1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ + ‖Kclm‖ / 2 + 1 ≤ C :=
    le_max_left _ _
  have hC2 : ‖Kclm‖ / 2 + ‖b‖ ^ 2 / 4 ≤ C := le_max_right _ _
  have hnK : 0 ≤ ‖Kclm‖ := norm_nonneg _
  have hnb4 : 0 ≤ ‖b‖ ^ 2 / 4 := by positivity
  rw [quadPotential_def]
  calc |(1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫ + ⟪x, K.toEuclideanLin y + b⟫|
      ≤ (1 / 2 : ℝ) * |⟪x, A.toEuclideanLin x⟫| + |⟪x, K.toEuclideanLin y + b⟫| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)])
    _ ≤ (1 / 2 : ℝ) * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖x‖ ^ 2) +
          (‖Kclm‖ * ((‖x‖ ^ 2 + ‖y‖ ^ 2) / 2) + (‖x‖ ^ 2 + ‖b‖ ^ 2 / 4)) := by
        have hkxy := mul_le_mul_of_nonneg_left hxy hnK
        linarith
    _ ≤ C * (‖x‖ ^ 2 + ‖y‖ ^ 2 + 1) := by
        have h1c := mul_le_mul_of_nonneg_right hC1 (sq_nonneg ‖x‖)
        have h2c := mul_le_mul_of_nonneg_right (by linarith : ‖Kclm‖ / 2 ≤ C) (sq_nonneg ‖y‖)
        linarith [show (1 / 2 : ℝ) * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖x‖ ^ 2) +
              (‖Kclm‖ * ((‖x‖ ^ 2 + ‖y‖ ^ 2) / 2) + (‖x‖ ^ 2 + ‖b‖ ^ 2 / 4)) =
            ((1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ + ‖Kclm‖ / 2 + 1) * ‖x‖ ^ 2 +
              (‖Kclm‖ / 2) * ‖y‖ ^ 2 + ‖b‖ ^ 2 / 4 by ring,
          show C * (‖x‖ ^ 2 + ‖y‖ ^ 2 + 1) = C * ‖x‖ ^ 2 + C * ‖y‖ ^ 2 + C by ring]

/-- Every quadratic potential with positive-definite `A` satisfies `IsDualIntegrable` when the
marginals and joint distribution have finite second moments. -/
theorem isDualIntegrable_quadPotential {P_X : Measure (EuclideanSpace ℝ ι)}
    {P_Y : Measure (EuclideanSpace ℝ κ)}
    {P_XY : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)}
    [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y] [IsFiniteMeasure P_XY]
    (hPX : MemLp id 2 P_X) (hPY : MemLp id 2 P_Y) (hPXY : MemLp id 2 P_XY)
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (K : Matrix ι κ ℝ) (b : EuclideanSpace ℝ ι) :
    IsDualIntegrable P_X P_Y P_XY (quadPotential A K b) := by
  set Kclm := K.toEuclideanLin.toContinuousLinearMap
  refine ⟨?_, ?_, ?_⟩
  · have hfst : MemLp (Prod.fst : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ → EuclideanSpace ℝ ι) 2
        (P_X.prod P_Y) :=
      hPX.comp_measurePreserving MeasureTheory.measurePreserving_fst
    have hsnd : MemLp (Prod.snd : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) 2
        (P_X.prod P_Y) :=
      hPY.comp_measurePreserving MeasureTheory.measurePreserving_snd
    have hcont : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
        quadPotential A K b p.1 p.2) := by
      simp only [quadPotential_def]
      fun_prop
    set C := max ((1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ + ‖Kclm‖ / 2 + 1)
      (‖Kclm‖ / 2 + ‖b‖ ^ 2 / 4)
    have hdom : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
        C * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 + 1)) (P_X.prod P_Y) :=
      ((hfst.norm.integrable_sq.add hsnd.norm.integrable_sq).add (integrable_const 1)).const_mul C
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_quadPotential_le A K b p.1 p.2
  · refine Eventually.of_forall fun p ↦ ?_
    rw [realPartialFenchelConjugate_quadPotential hA]
    exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  · simp_rw [realPartialFenchelConjugate_quadPotential hA, EReal.toReal_coe]
    set T : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι :=
      ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ) -
        Kclm.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ))
    have hu : MemLp (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
        p.1 - K.toEuclideanLin p.2 - b) 2 P_XY := by
      have hsub : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
          p.1 - K.toEuclideanLin p.2 - b) = ⇑T - fun _ ↦ b := by
        funext p
        rfl
      rw [hsub]
      exact (T.comp_memLp' hPXY).sub (memLp_const b)
    have hcont : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
        (1 / 2 : ℝ) * ⟪p.1 - K.toEuclideanLin p.2 - b,
          A⁻¹.toEuclideanLin (p.1 - K.toEuclideanLin p.2 - b)⟫) := by
      fun_prop
    set C := (1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹‖
    refine (hu.norm.integrable_sq.const_mul C).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    set u := p.1 - K.toEuclideanLin p.2 - b
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2 : ℝ) * |⟪u, A⁻¹.toEuclideanLin u⟫|
        ≤ (1 / 2 : ℝ) * (‖u‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ u‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (‖u‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹‖ * ‖u‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹).le_opNorm _)
              (norm_nonneg _))
            (by norm_num)
      _ = C * ‖u‖ ^ 2 := by ring

end QuadPotentialProps

/-! ### 2. Reduction of `mkDualObj` to `enkfQuadObj` (`eq:J-FQ`) -/

section DualObjectiveReduction

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
private lemma integrable_quad_ii {P_XY : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)}
    {U V : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hU : MemLp U 2 P_XY) (hV : MemLp V 2 P_XY)
    (M : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    Integrable (fun p ↦ ⟪U p, M (V p)⟫) P_XY := by
  have hMV : MemLp (fun p ↦ M (V p)) 2 P_XY := M.comp_memLp' hV
  refine ((hU.norm.integrable_mul hMV.norm).const_mul 1).mono'
    (hU.aestronglyMeasurable.inner hMV.aestronglyMeasurable)
    (Eventually.of_forall fun p ↦ ?_)
  simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (U p) (M (V p))

omit [DecidableEq ι] [DecidableEq κ] in
private lemma integrable_quad_ik {P_XY : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)}
    {U : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {V : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    (hU : MemLp U 2 P_XY) (hV : MemLp V 2 P_XY)
    (M : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι) :
    Integrable (fun p ↦ ⟪U p, M (V p)⟫) P_XY := by
  have hMV : MemLp (fun p ↦ M (V p)) 2 P_XY := M.comp_memLp' hV
  refine ((hU.norm.integrable_mul hMV.norm).const_mul 1).mono'
    (hU.aestronglyMeasurable.inner hMV.aestronglyMeasurable)
    (Eventually.of_forall fun p ↦ ?_)
  simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (U p) (M (V p))

omit [DecidableEq ι] [DecidableEq κ] in
private lemma memLp_fst_snd {P_XY : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)}
    (hPXY : MemLp id 2 P_XY) :
    MemLp (Prod.fst : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ → EuclideanSpace ℝ ι) 2 P_XY ∧
      MemLp (Prod.snd : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) 2 P_XY :=
  ⟨(ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)).comp_memLp' hPXY,
   (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)).comp_memLp' hPXY⟩

private lemma integral_prod_quadPotential
    {P_XY : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)} [IsProbabilityMeasure P_XY]
    (hPXY : MemLp id 2 P_XY)
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (K : Matrix ι κ ℝ) (b : EuclideanSpace ℝ ι) :
    ∫ p, quadPotential A K b p.1 p.2 ∂((P_XY.map Prod.fst).prod (P_XY.map Prod.snd)) =
      (1 / 2 : ℝ) * (A * TauCeti.covMatrix (P_XY.map Prod.fst)).trace +
        ⟪∫ p, p.1 ∂P_XY, A.toEuclideanLin (∫ p, p.1 ∂P_XY) +
          K.toEuclideanLin (∫ p, p.2 ∂P_XY) + b⟫ -
        (1 / 2 : ℝ) * ⟪∫ p, p.1 ∂P_XY, A.toEuclideanLin (∫ p, p.1 ∂P_XY)⟫ := by
  set P_X := P_XY.map Prod.fst
  set P_Y := P_XY.map Prod.snd
  set mx := ∫ p, p.1 ∂P_XY
  set my := ∫ p, p.2 ∂P_XY
  set covX := TauCeti.covMatrix P_X
  set bTilde := A.toEuclideanLin mx + K.toEuclideanLin my + b
  obtain ⟨hfst, hsnd⟩ := memLp_fst_snd hPXY
  have hPX_mem : MemLp id 2 P_X :=
    (memLp_map_measure_iff (g := id) aestronglyMeasurable_id measurable_fst.aemeasurable).2 hfst
  have hPY_mem : MemLp id 2 P_Y :=
    (memLp_map_measure_iff (g := id) aestronglyMeasurable_id measurable_snd.aemeasurable).2 hsnd
  have hmx : ∫ x, x ∂P_X = mx := integral_map measurable_fst.aemeasurable aestronglyMeasurable_id
  have hmy : ∫ y, y ∂P_Y = my := integral_map measurable_snd.aemeasurable aestronglyMeasurable_id
  set Kclm := K.toEuclideanLin.toContinuousLinearMap
  have hint_prod : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      quadPotential A K b p.1 p.2) (P_X.prod P_Y) :=
    (isDualIntegrable_quadPotential hPX_mem hPY_mem hPXY hA K b).1
  rw [integral_prod _ hint_prod]
  have hinner_y (x : EuclideanSpace ℝ ι) :
      ∫ y, quadPotential A K b x y ∂P_Y =
        (1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫ + ⟪x, K.toEuclideanLin my + b⟫ := by
    set Ly : EuclideanSpace ℝ κ →L[ℝ] ℝ := (innerSL ℝ x).comp Kclm
    have hLy_int : Integrable Ly P_Y := Ly.integrable_comp (hPY_mem.integrable one_le_two)
    have hpt_y (y : EuclideanSpace ℝ κ) :
        quadPotential A K b x y =
          ((1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫ + ⟪x, b⟫) + Ly y := by
      simp only [quadPotential_def, inner_add_right, Ly, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, Kclm, LinearMap.coe_toContinuousLinearMap']
      ring
    simp_rw [hpt_y]
    have hLy_val : ∫ y, Ly y ∂P_Y = Ly my := by
      simpa [hmy] using Ly.integral_comp_comm (hPY_mem.integrable one_le_two)
    rw [integral_add (integrable_const _) hLy_int, integral_const, probReal_univ, one_smul,
      hLy_val]
    simp only [Ly, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      Kclm, LinearMap.coe_toContinuousLinearMap', inner_add_right]
    ring
  simp_rw [hinner_y]
  have hint_q1 : Integrable (fun x : EuclideanSpace ℝ ι ↦
      (1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫) P_X := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦
        (1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫) := by
      fun_prop
    refine ((hPX_mem.norm.integrable_sq).const_mul
      ((1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2 : ℝ) * |⟪x, A.toEuclideanLin x⟫|
        ≤ (1 / 2 : ℝ) * (‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (‖x‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖x‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm _)
              (norm_nonneg _))
            (by norm_num)
      _ = (1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖x‖ ^ 2 := by ring
  set Lx : EuclideanSpace ℝ ι →L[ℝ] ℝ := innerSL ℝ (K.toEuclideanLin my + b)
  have hLx_int : Integrable Lx P_X := Lx.integrable_comp (hPX_mem.integrable one_le_two)
  have hLx_eq : ∀ x, ⟪x, K.toEuclideanLin my + b⟫ = Lx x := fun x ↦ real_inner_comm _ _
  simp_rw [hLx_eq]
  rw [integral_add hint_q1 hLx_int, integral_const_mul]
  have hq1_val : ∫ x, ⟪x, A.toEuclideanLin x⟫ ∂P_X =
      (A * covX).trace + ⟪mx, A.toEuclideanLin mx⟫ := by
    have h1 : ∀ x : EuclideanSpace ℝ ι,
        ⟪x, A.toEuclideanLin x⟫ =
          ⟪(1 : Matrix ι ι ℝ).toEuclideanLin x, A.toEuclideanLin x⟫ := fun x ↦ by
      rw [toEuclideanLin_one_apply]
    have htrace := integral_inner_toEuclideanLin_eq_trace_crossSecondMoment hPX_mem hPX_mem 1 A
    dsimp only [id_eq] at htrace
    simp_rw [h1]
    rw [htrace, Matrix.transpose_one, Matrix.one_mul,
      ← secondMomentMatrix_eq_crossSecondMomentMatrix_self,
      secondMomentMatrix_eq_covMatrix_add_outer hPX_mem, Measure.map_id]
    dsimp only [id_eq]
    rw [hmx, Matrix.mul_add, Matrix.trace_add, trace_mul_vecMulVec, toEuclideanLin_one_apply]
  have hq2_val : ∫ x, Lx x ∂P_X = ⟪mx, K.toEuclideanLin my + b⟫ := by
    have hcomm := Lx.integral_comp_comm (hPX_mem.integrable one_le_two)
    dsimp only [id_eq] at hcomm
    rw [hcomm, hmx]
    simp only [Lx, innerSL_apply_apply]
    exact real_inner_comm _ _
  rw [hq1_val, hq2_val]
  have hb_rel : ⟪mx, bTilde⟫ = ⟪mx, A.toEuclideanLin mx⟫ + ⟪mx, K.toEuclideanLin my + b⟫ := by
    simp only [bTilde, add_assoc, inner_add_right]
  linarith

private lemma integral_conjugate_quadPotential
    {P_XY : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)} [IsProbabilityMeasure P_XY]
    (hPXY : MemLp id 2 P_XY)
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (K : Matrix ι κ ℝ) (b : EuclideanSpace ℝ ι) :
    ∫ p, (realPartialFenchelConjugate (quadPotential A K b) p.1 p.2).toReal ∂P_XY =
      (1 / 2 : ℝ) * (A⁻¹ * TauCeti.covMatrix (P_XY.map Prod.fst)).trace +
        (1 / 2 : ℝ) * (A⁻¹ * K * TauCeti.covMatrix (P_XY.map Prod.snd) * Kᵀ).trace -
        (A⁻¹ * crossCovMatrix P_XY Prod.fst Prod.snd * Kᵀ).trace +
        (1 / 2 : ℝ) *
          ⟪(A.toEuclideanLin (∫ p, p.1 ∂P_XY) + K.toEuclideanLin (∫ p, p.2 ∂P_XY) + b) -
              ∫ p, p.1 ∂P_XY,
            A⁻¹.toEuclideanLin
              ((A.toEuclideanLin (∫ p, p.1 ∂P_XY) + K.toEuclideanLin (∫ p, p.2 ∂P_XY) + b) -
                ∫ p, p.1 ∂P_XY)⟫ -
        ⟪∫ p, p.1 ∂P_XY,
          A.toEuclideanLin (∫ p, p.1 ∂P_XY) + K.toEuclideanLin (∫ p, p.2 ∂P_XY) + b⟫ +
        (1 / 2 : ℝ) * ⟪∫ p, p.1 ∂P_XY, A.toEuclideanLin (∫ p, p.1 ∂P_XY)⟫ +
        ‖∫ p, p.1 ∂P_XY‖ ^ 2 := by
  set P_X := P_XY.map Prod.fst
  set P_Y := P_XY.map Prod.snd
  set mx := ∫ p, p.1 ∂P_XY
  set my := ∫ p, p.2 ∂P_XY
  set covX := TauCeti.covMatrix P_X
  set covY := TauCeti.covMatrix P_Y
  set covXY := crossCovMatrix P_XY Prod.fst Prod.snd
  set bTilde := A.toEuclideanLin mx + K.toEuclideanLin my + b
  obtain ⟨hfst, hsnd⟩ := memLp_fst_snd hPXY
  have hsymmAinv : A⁻¹.IsSymm := isSymm_inv_of_posDef hA
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  set Kclm := K.toEuclideanLin.toContinuousLinearMap
  have hX₀ : MemLp (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ p.1 - mx) 2 P_XY :=
    hfst.sub (memLp_const mx)
  have hY₀ : MemLp (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ p.2 - my) 2 P_XY :=
    hsnd.sub (memLp_const my)
  simp_rw [realPartialFenchelConjugate_quadPotential hA, EReal.toReal_coe]
  set c₀ := mx - K.toEuclideanLin my - b
  set d : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ → EuclideanSpace ℝ ι :=
    fun p ↦ (p.1 - mx) - K.toEuclideanLin (p.2 - my)
  have hd_eq : d = (fun p ↦ p.1 - mx) - ⇑Kclm ∘ (fun p ↦ p.2 - my) := by
    funext p
    rfl
  have hd_mem : MemLp d 2 P_XY := by
    rw [hd_eq]
    exact hX₀.sub (Kclm.comp_memLp' hY₀)
  have hd_int : ∫ p, d p ∂P_XY = 0 := by
    have h1 : ∫ p, (p.1 - mx) ∂P_XY = 0 := by
      rw [integral_sub (hfst.integrable one_le_two) (integrable_const mx), integral_const,
        probReal_univ, one_smul, sub_self]
    have h2_int : Integrable (fun p ↦ Kclm (p.2 - my)) P_XY :=
      (Kclm.comp_memLp' hY₀).integrable one_le_two
    have h2 : ∫ p, Kclm (p.2 - my) ∂P_XY = 0 := by
      rw [Kclm.integral_comp_comm (hY₀.integrable one_le_two),
        integral_sub (hsnd.integrable one_le_two) (integrable_const my), integral_const,
        probReal_univ, one_smul, sub_self, map_zero]
    change ∫ p, ((p.1 - mx) - Kclm (p.2 - my)) ∂P_XY = 0
    rw [integral_sub (hX₀.integrable one_le_two) h2_int, h1, h2, sub_zero]
  have hsplit (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :
      (1 / 2 : ℝ) * ⟪p.1 - K.toEuclideanLin p.2 - b,
        A⁻¹.toEuclideanLin (p.1 - K.toEuclideanLin p.2 - b)⟫ =
        (1 / 2 : ℝ) * ⟪d p, A⁻¹.toEuclideanLin (d p)⟫ +
          ⟪c₀, A⁻¹.toEuclideanLin (d p)⟫ +
          (1 / 2 : ℝ) * ⟪c₀, A⁻¹.toEuclideanLin c₀⟫ := by
    have hu : p.1 - K.toEuclideanLin p.2 - b = d p + c₀ := by
      simp only [d, c₀, map_sub]; abel
    rw [hu, map_add, inner_add_left, inner_add_right, inner_add_right,
      inner_toEuclideanLin_symm hsymmAinv (d p) c₀]
    ring
  simp_rw [hsplit]
  have hcross_zero : ∫ p, ⟪c₀, A⁻¹.toEuclideanLin (d p)⟫ ∂P_XY = 0 := by
    set Lc : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
      (innerSL ℝ c₀).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹)
    change ∫ p, Lc (d p) ∂P_XY = 0
    rw [Lc.integral_comp_comm (hd_mem.integrable one_le_two), hd_int, map_zero]
  have hi_dd : Integrable (fun p ↦ ⟪d p, A⁻¹.toEuclideanLin (d p)⟫) P_XY :=
    integrable_quad_ii hd_mem hd_mem (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹)
  have hi_cd : Integrable (fun p ↦ ⟪c₀, A⁻¹.toEuclideanLin (d p)⟫) P_XY :=
    integrable_quad_ii (memLp_const c₀) hd_mem (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹)
  have hint12 :
      Integrable (fun p ↦ (1 / 2 : ℝ) * ⟪d p, A⁻¹.toEuclideanLin (d p)⟫ +
        ⟪c₀, A⁻¹.toEuclideanLin (d p)⟫) P_XY :=
    (hi_dd.const_mul (1 / 2 : ℝ)).add hi_cd
  rw [integral_add hint12 (integrable_const _),
    integral_add (hi_dd.const_mul (1 / 2 : ℝ)) hi_cd, integral_const_mul, hcross_zero,
    add_zero, integral_const, probReal_univ, one_smul]
  have hdd_expand (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :
      ⟪d p, A⁻¹.toEuclideanLin (d p)⟫ =
        ⟪p.1 - mx, A⁻¹.toEuclideanLin (p.1 - mx)⟫ -
          2 * ⟪p.1 - mx, (A⁻¹ * K).toEuclideanLin (p.2 - my)⟫ +
          ⟪p.2 - my, (Kᵀ * A⁻¹ * K).toEuclideanLin (p.2 - my)⟫ := by
    dsimp only [d]
    rw [inner_sub_left, map_sub, inner_sub_right, inner_sub_right,
      inner_toEuclideanLin_symm hsymmAinv (K.toEuclideanLin (p.2 - my)) (p.1 - mx),
      real_inner_comm (A⁻¹.toEuclideanLin (K.toEuclideanLin (p.2 - my)))
        (K.toEuclideanLin (p.2 - my)),
      inner_toEuclideanLin_eq_transpose K,
      real_inner_comm (p.2 - my)
        (Kᵀ.toEuclideanLin (A⁻¹.toEuclideanLin (K.toEuclideanLin (p.2 - my))))]
    simp only [toEuclideanLin_mul_apply]
    ring
  simp_rw [hdd_expand]
  have hi1 : Integrable (fun p ↦ ⟪p.1 - mx, A⁻¹.toEuclideanLin (p.1 - mx)⟫) P_XY :=
    integrable_quad_ii hX₀ hX₀ (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹)
  have hi2 : Integrable (fun p ↦ ⟪p.1 - mx, (A⁻¹ * K).toEuclideanLin (p.2 - my)⟫) P_XY :=
    integrable_quad_ik hX₀ hY₀ (A⁻¹ * K).toEuclideanLin.toContinuousLinearMap
  have hi3 : Integrable (fun p ↦ ⟪p.2 - my, (Kᵀ * A⁻¹ * K).toEuclideanLin (p.2 - my)⟫) P_XY := by
    set M3 := Matrix.toEuclideanCLM (𝕜 := ℝ) (Kᵀ * A⁻¹ * K)
    have hMV : MemLp (fun p ↦ M3 (p.2 - my)) 2 P_XY := M3.comp_memLp' hY₀
    refine ((hY₀.norm.integrable_mul hMV.norm).const_mul 1).mono'
      (hY₀.aestronglyMeasurable.inner hMV.aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ ?_)
    simp only [Real.norm_eq_abs, one_mul]
    exact abs_real_inner_le_norm (p.2 - my) (M3 (p.2 - my))
  have hi12 : Integrable (fun p ↦
      ⟪p.1 - mx, A⁻¹.toEuclideanLin (p.1 - mx)⟫ -
        2 * ⟪p.1 - mx, (A⁻¹ * K).toEuclideanLin (p.2 - my)⟫) P_XY :=
    hi1.sub (hi2.const_mul 2)
  rw [integral_add hi12 hi3, integral_sub hi1 (hi2.const_mul 2), integral_const_mul]
  have hterm1 : ∫ p, ⟪p.1 - mx, A⁻¹.toEuclideanLin (p.1 - mx)⟫ ∂P_XY =
      (A⁻¹ * covX).trace := by
    have hcomm : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
        ⟪p.1 - mx, A⁻¹.toEuclideanLin (p.1 - mx)⟫) =
        fun p ↦ ⟪A⁻¹.toEuclideanLin (p.1 - mx), p.1 - mx⟫ :=
      funext fun _ ↦ real_inner_comm _ _
    rw [hcomm]
    dsimp only [covX, P_X, mx]
    exact TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix_map hfst A⁻¹
  have hterm3 : ∫ p, ⟪p.2 - my, (Kᵀ * A⁻¹ * K).toEuclideanLin (p.2 - my)⟫ ∂P_XY =
      (A⁻¹ * K * covY * Kᵀ).trace := by
    have hcomm : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
        ⟪p.2 - my, (Kᵀ * A⁻¹ * K).toEuclideanLin (p.2 - my)⟫) =
        fun p ↦ ⟪(Kᵀ * A⁻¹ * K).toEuclideanLin (p.2 - my), p.2 - my⟫ :=
      funext fun _ ↦ real_inner_comm _ _
    rw [hcomm]
    dsimp only [covY, P_Y, my]
    rw [TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix_map hsnd
        (Kᵀ * A⁻¹ * K),
      Matrix.mul_assoc (Kᵀ * A⁻¹) K (TauCeti.covMatrix (P_XY.map Prod.snd)),
      Matrix.mul_assoc Kᵀ A⁻¹ (K * TauCeti.covMatrix (P_XY.map Prod.snd)),
      Matrix.trace_mul_comm Kᵀ (A⁻¹ * (K * TauCeti.covMatrix (P_XY.map Prod.snd))),
      ← Matrix.mul_assoc A⁻¹ K (TauCeti.covMatrix (P_XY.map Prod.snd))]
  have hcross_mat : crossSecondMomentMatrix P_XY
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ p.2 - my)
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ p.1 - mx) = covXYᵀ := by
    ext j i
    have hmi : mx i = ∫ q, q.1 i ∂P_XY := by
      simpa only [EuclideanSpace.coe_proj] using
        ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
          (hfst.integrable one_le_two)).symm
    have hmj : my j = ∫ q, q.2 j ∂P_XY := by
      simpa only [EuclideanSpace.coe_proj] using
        ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm
          (hsnd.integrable one_le_two)).symm
    simp only [crossSecondMomentMatrix_apply, PiLp.sub_apply, Matrix.transpose_apply, covXY,
      crossCovMatrix_apply, covariance, hmi, hmj]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    ring
  have hterm2 : ∫ p, ⟪p.1 - mx, (A⁻¹ * K).toEuclideanLin (p.2 - my)⟫ ∂P_XY =
      (A⁻¹ * covXY * Kᵀ).trace := by
    have h1 : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
        ⟪p.1 - mx, (A⁻¹ * K).toEuclideanLin (p.2 - my)⟫) =
        fun p ↦ ⟪(1 : Matrix ι ι ℝ).toEuclideanLin (p.1 - mx),
          (A⁻¹ * K).toEuclideanLin (p.2 - my)⟫ :=
      funext fun _ ↦ by rw [toEuclideanLin_one_apply]
    rw [h1, integral_inner_toEuclideanLin_eq_trace_crossSecondMoment hX₀ hY₀ 1 (A⁻¹ * K),
      Matrix.transpose_one, Matrix.one_mul, hcross_mat,
      ← Matrix.trace_transpose (A⁻¹ * K * covXYᵀ), Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hsymmAinv.eq, Matrix.trace_mul_comm covXY (Kᵀ * A⁻¹),
      Matrix.mul_assoc Kᵀ A⁻¹ covXY, Matrix.trace_mul_comm Kᵀ (A⁻¹ * covXY)]
  have hc₀_eq : c₀ = A.toEuclideanLin mx - (bTilde - mx) := by
    simp only [c₀, bTilde]; abel
  have hAinv_A : A⁻¹.toEuclideanLin (A.toEuclideanLin mx) = mx := by
    rw [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul _ hAdet, toEuclideanLin_one_apply]
  have hc₀_quad : (1 / 2 : ℝ) * ⟪c₀, A⁻¹.toEuclideanLin c₀⟫ =
      (1 / 2 : ℝ) * ⟪mx, A.toEuclideanLin mx⟫ - ⟪mx, bTilde⟫ + ‖mx‖ ^ 2 +
        (1 / 2 : ℝ) * ⟪bTilde - mx, A⁻¹.toEuclideanLin (bTilde - mx)⟫ := by
    rw [hc₀_eq, map_sub, hAinv_A, inner_sub_left, inner_sub_right, inner_sub_right]
    have hcross_b : ⟪A.toEuclideanLin mx, A⁻¹.toEuclideanLin (bTilde - mx)⟫ =
        ⟪mx, bTilde - mx⟫ := by
      rw [inner_toEuclideanLin_symm hsymmAinv, hAinv_A]
      exact real_inner_comm mx (bTilde - mx)
    have hinner_mx : ⟪mx, mx⟫ = ‖mx‖ ^ 2 := real_inner_self_eq_norm_sq mx
    have hsub_b : ⟪mx, bTilde - mx⟫ = ⟪mx, bTilde⟫ - ‖mx‖ ^ 2 := by
      rw [inner_sub_right, hinner_mx]
    rw [hcross_b, real_inner_comm mx (bTilde - mx), hsub_b,
      real_inner_comm (A.toEuclideanLin mx) mx]
    ring
  rw [hterm1, hterm2, hterm3, hc₀_quad]
  ring

/-- Exact reduction of the Monge–Kantorovich dual objective `mkDualObj` on quadratic potentials
to the finite-dimensional EnKF objective `enkfQuadObj` plus `‖mx‖ ^ 2` (`eq:J-FQ`,
lines 396–401). -/
theorem mkDualObj_quadPotential
    {P_XY : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)} [IsProbabilityMeasure P_XY]
    (hPXY : MemLp id 2 P_XY)
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (K : Matrix ι κ ℝ) (b : EuclideanSpace ℝ ι) :
    let P_X := P_XY.map Prod.fst
    let P_Y := P_XY.map Prod.snd
    let mx := ∫ p, p.1 ∂P_XY
    let my := ∫ p, p.2 ∂P_XY
    let covX := TauCeti.covMatrix P_X
    let covY := TauCeti.covMatrix P_Y
    let covXY := crossCovMatrix P_XY Prod.fst Prod.snd
    mkDualObj P_X P_Y P_XY (quadPotential A K b) =
      enkfQuadObj covX covY covXY mx A K
        (A.toEuclideanLin mx + K.toEuclideanLin my + b) + ‖mx‖ ^ 2 := by
  intro P_X P_Y mx my covX covY covXY
  rw [mkDualObj_def, integral_prod_quadPotential hPXY hA K b,
    integral_conjugate_quadPotential hPXY hA K b, enkfQuadObj_def]
  ring

end DualObjectiveReduction

end Papers.arxiv_2203_11869
