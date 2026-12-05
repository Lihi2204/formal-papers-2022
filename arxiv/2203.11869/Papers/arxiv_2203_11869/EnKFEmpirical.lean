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

public import Papers.arxiv_2203_11869.Defs
public import Papers.arxiv_2203_11869.EnKF
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Optimal Transport EnKF Optimality, Gaussian Exactness, and Empirical Equivalence

This module formalizes the second half of Section 3.1 (, `main.tex` lines
420–460 and Appendix A lines 700–707) of Taghvaei and Hosseini (`arXiv:2203.11869v2`):

1. **Joint convexity and unique minimizer (`prop:quadratic`, `eq:optimal-K`, `eq:optimal-A`,
   `eq:T-Gaussian`, lines 420–434, 437, and Appendix A lines 700–707)**:
   `convexOn_enkfQuadObj`, `posSemidef_fromBlocks_covMatrix`, `convexOn_enkfQuadObj_of_measure`,
   `convexOn_mkDualObj_quadPotential`, `posDef_blocks_and_schur_of_fromBlocks_posDef`,
   `enkfQuadObj_eq_bures_add_squares`, `optimalEnkFA_posDef`, `bures_trace_le_enkfQuadObj`,
   `enkfQuadObj_eq_bures_trace_iff`, and `quadTransportMap_optimalEnkF`.
2. **Gaussian exactness (`main.tex` lines 437–440)**:
   `map_quadTransportMap_optimalEnkF_multivariateGaussian`.
3. **Empirical OT-EnKF vs. perturbed-observation EnKF (`eq:OT-EnKF`, `eq:EnKF`, lines 444–457)**:
   `empMean_otEnkFUpdate_eq`, `empMean_perturbedEnkFUpdate_eq`,
   `empMean_otEnkFUpdate_eq_empMean_perturbedEnkFUpdate`, `empCovX_otEnkFUpdate_eq`,
   `empCovX_perturbedEnkFUpdate_eq`, and `empCovX_otEnkFUpdate_eq_empCovX_perturbedEnkFUpdate`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Gradient

namespace Papers.arxiv_2203_11869

/-! ### Auxiliary Positive-Definite and Trace Identities -/

section Helpers

private lemma inner_toEuclideanLin_pos_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    0 < ⟪x, A.toEuclideanLin x⟫ := by
  have hpos := hA.re_dotProduct_pos (fun h ↦ hx (WithLp.ofLp_injective 2 h))
  simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    dotProduct, mul_comm] using hpos

private lemma trace_mul_nonneg_of_posSemidef {ι : Type*} [Fintype ι]
    {M A : Matrix ι ι ℝ} (hM : M.PosSemidef) (hA : A.PosSemidef) : 0 ≤ (M * A).trace := by
  classical
  have hsqrt : CFC.sqrt A * (CFC.sqrt A)ᵀ = A := hA.sqrt_mul_transpose_sqrt
  have hconj : ((CFC.sqrt A)ᵀ * M * CFC.sqrt A).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hM.conjTranspose_mul_mul_same (CFC.sqrt A)
  rw [← hsqrt, ← Matrix.mul_assoc, Matrix.trace_mul_comm (M * CFC.sqrt A) (CFC.sqrt A)ᵀ,
    ← Matrix.mul_assoc]
  exact hconj.trace_nonneg

private lemma eq_zero_of_trace_mul_transpose_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (D : Matrix ι κ ℝ) (h : (D * Dᵀ).trace = 0) : D = 0 := by
  have hsum : ∑ i : ι, ∑ j : κ, D i j ^ 2 = 0 := by
    simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq] using h
  have hi : ∀ i ∈ (Finset.univ : Finset ι), ∑ j : κ, D i j ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _).mp hsum
  ext i j
  have hj : ∀ k ∈ (Finset.univ : Finset κ), D i k ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp (hi i (Finset.mem_univ i))
  exact sq_eq_zero_iff.mp (hj j (Finset.mem_univ j))

end Helpers

/-! ### 3. Joint Convexity and Proposition 1 (`prop:quadratic`) -/

section PropQuadratic

private lemma trace_inv_mul_mul_posSemidef_mul_transpose_convex {ι τ : Type*}
    [Fintype ι] [Fintype τ] [DecidableEq ι]
    {S_cov : Matrix τ τ ℝ} (hS : S_cov.PosSemidef)
    {A₁ A₂ : Matrix ι ι ℝ} (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef)
    {a bw : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ bw) (hab : a + bw = 1) (M₁ M₂ : Matrix ι τ ℝ) :
    ((a • A₁ + bw • A₂)⁻¹ * (a • M₁ + bw • M₂) * S_cov * (a • M₁ + bw • M₂)ᵀ).trace ≤
      a * (A₁⁻¹ * M₁ * S_cov * M₁ᵀ).trace + bw * (A₂⁻¹ * M₂ * S_cov * M₂ᵀ).trace := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : bw = 1 := by linarith
    subst hb1; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  set A := a • A₁ + bw • A₂; set M := a • M₁ + bw • M₂
  have hA : A.PosDef := TauCeti.convex_setOfPred_posDef hA₁ hA₂ ha hb hab
  have hSsymm : S_cov.IsSymm := isSymm_of_posSemidef hS
  have hquad_bound (B : Matrix ι ι ℝ) (hB : B.PosDef) (N U : Matrix ι τ ℝ) :
      0 ≤ (U * S_cov * Uᵀ * B).trace - 2 * (U * S_cov * Nᵀ).trace +
        (B⁻¹ * N * S_cov * Nᵀ).trace := by
    have hBinv_symm : B⁻¹.IsSymm := isSymm_inv_of_posDef hB
    have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
    have hpos : 0 ≤ ((U - B⁻¹ * N) * S_cov * (U - B⁻¹ * N)ᵀ * B).trace := by
      have hconj : ((U - B⁻¹ * N) * S_cov * (U - B⁻¹ * N)ᵀ).PosSemidef := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          hS.mul_mul_conjTranspose_same (U - B⁻¹ * N)
      exact trace_mul_nonneg_of_posSemidef hconj hB.posSemidef
    have hexp :
        ((U - B⁻¹ * N) * S_cov * (U - B⁻¹ * N)ᵀ * B).trace =
          (U * S_cov * Uᵀ * B).trace - 2 * (U * S_cov * Nᵀ).trace +
            (B⁻¹ * N * S_cov * Nᵀ).trace := by
      have hmat : (U - B⁻¹ * N) * S_cov * (U - B⁻¹ * N)ᵀ * B =
          U * S_cov * Uᵀ * B - U * S_cov * (B⁻¹ * N)ᵀ * B -
            B⁻¹ * N * S_cov * Uᵀ * B + B⁻¹ * N * S_cov * (B⁻¹ * N)ᵀ * B := by
        rw [Matrix.transpose_sub]; simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
      have ht1 : (U * S_cov * (B⁻¹ * N)ᵀ * B).trace = (U * S_cov * Nᵀ).trace := by
        rw [Matrix.transpose_mul, hBinv_symm.eq, ← Matrix.mul_assoc (U * S_cov) Nᵀ B⁻¹,
          Matrix.mul_assoc (U * S_cov * Nᵀ) B⁻¹ B, Matrix.nonsing_inv_mul _ hBdet, Matrix.mul_one]
      have ht2 : (B⁻¹ * N * S_cov * Uᵀ * B).trace = (U * S_cov * Nᵀ).trace := by
        rw [Matrix.mul_assoc (B⁻¹ * N * S_cov) Uᵀ B,
          Matrix.trace_mul_comm (B⁻¹ * N * S_cov) (Uᵀ * B)]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc B B⁻¹ (N * S_cov), Matrix.mul_nonsing_inv _ hBdet,
          Matrix.one_mul, ← Matrix.trace_transpose (Uᵀ * (N * S_cov)), Matrix.transpose_mul,
          Matrix.transpose_mul, Matrix.transpose_transpose, hSsymm.eq,
          Matrix.trace_mul_comm (S_cov * Nᵀ) U]
      have ht3 : (B⁻¹ * N * S_cov * (B⁻¹ * N)ᵀ * B).trace = (B⁻¹ * N * S_cov * Nᵀ).trace := by
        rw [Matrix.transpose_mul, hBinv_symm.eq, ← Matrix.mul_assoc (B⁻¹ * N * S_cov) Nᵀ B⁻¹,
          Matrix.mul_assoc (B⁻¹ * N * S_cov * Nᵀ) B⁻¹ B, Matrix.nonsing_inv_mul _ hBdet,
          Matrix.mul_one]
      rw [hmat, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, ht1, ht2, ht3]; ring
    linarith
  set U := A⁻¹ * M
  have h1 := mul_nonneg ha (hquad_bound A₁ hA₁ M₁ U)
  have h2 := mul_nonneg hb (hquad_bound A₂ hA₂ M₂ U)
  have hA_lin : a * (U * S_cov * Uᵀ * A₁).trace + bw * (U * S_cov * Uᵀ * A₂).trace =
      (U * S_cov * Uᵀ * A).trace := by
    simp only [A, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  have hM_lin : a * (U * S_cov * M₁ᵀ).trace + bw * (U * S_cov * M₂ᵀ).trace =
      (U * S_cov * Mᵀ).trace := by
    simp only [M, Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  have hU_id :
      (U * S_cov * Uᵀ * A).trace - 2 * (U * S_cov * Mᵀ).trace = -(A⁻¹ * M * S_cov * Mᵀ).trace := by
    have hAinv_symm : A⁻¹.IsSymm := isSymm_inv_of_posDef hA
    have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
    have ht : (U * S_cov * Uᵀ * A).trace = (A⁻¹ * M * S_cov * Mᵀ).trace := by
      simp only [U, Matrix.transpose_mul, hAinv_symm.eq,
        ← Matrix.mul_assoc (A⁻¹ * M * S_cov) Mᵀ A⁻¹,
        Matrix.mul_assoc (A⁻¹ * M * S_cov * Mᵀ) A⁻¹ A, Matrix.nonsing_inv_mul _ hAdet,
        Matrix.mul_one]
    rw [ht]; ring
  linarith

/-- Joint convexity of `(A, K, bTilde) ↦ enkfQuadObj covX covY covXY mx A K bTilde` on
`{θ | θ.1.PosDef}` whenever the joint covariance block matrix
`Matrix.fromBlocks covX covXY covXYᵀ covY` is positive semidefinite
(`prop:quadratic`, lines 420–434). -/
theorem convexOn_enkfQuadObj {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {covX : Matrix ι ι ℝ} {covY : Matrix κ κ ℝ} {covXY : Matrix ι κ ℝ}
    (hS : (Matrix.fromBlocks covX covXY covXYᵀ covY).PosSemidef) (mx : EuclideanSpace ℝ ι) :
    ConvexOn ℝ {θ : Matrix ι ι ℝ × Matrix ι κ ℝ × EuclideanSpace ℝ ι | θ.1.PosDef}
      (fun θ ↦ enkfQuadObj covX covY covXY mx θ.1 θ.2.1 θ.2.2) := by
  refine ⟨fun _ hθ₁ _ hθ₂ _ _ ha hb hab ↦ TauCeti.convex_setOfPred_posDef hθ₁ hθ₂ ha hb hab, ?_⟩
  rintro ⟨A₁, K₁, b₁⟩ hA₁ ⟨A₂, K₂, b₂⟩ hA₂ a bw ha hb hab
  change A₁.PosDef at hA₁; change A₂.PosDef at hA₂
  set S_cov := Matrix.fromBlocks covX covXY covXYᵀ covY
  have hmat_id (A : Matrix ι ι ℝ) (hA : A.PosDef) (K : Matrix ι κ ℝ) :
      (1 / 2 : ℝ) * (A⁻¹ * Matrix.fromCols (1 : Matrix ι ι ℝ) (-K) * S_cov *
          (Matrix.fromCols (1 : Matrix ι ι ℝ) (-K))ᵀ).trace =
        (1 / 2 : ℝ) * (A⁻¹ * covX).trace +
          (1 / 2 : ℝ) * (A⁻¹ * K * covY * Kᵀ).trace - (A⁻¹ * covXY * Kᵀ).trace := by
    have hAinv_symm : A⁻¹.IsSymm := isSymm_inv_of_posDef hA
    have hblock : Matrix.fromCols (1 : Matrix ι ι ℝ) (-K) * S_cov *
          (Matrix.fromCols (1 : Matrix ι ι ℝ) (-K))ᵀ =
        covX - K * covXYᵀ - covXY * Kᵀ + K * covY * Kᵀ := by
      ext i j
      simp [S_cov, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
        Matrix.fromCols_apply_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply,
        Matrix.one_apply, mul_comm]
      simp only [mul_comm (K j _), add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      ring
    have ht_cross : (A⁻¹ * (K * covXYᵀ)).trace = (A⁻¹ * covXY * Kᵀ).trace := by
      rw [← Matrix.trace_transpose (A⁻¹ * (K * covXYᵀ)), Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, hAinv_symm.eq,
        Matrix.trace_mul_comm (covXY * Kᵀ) A⁻¹, ← Matrix.mul_assoc A⁻¹ covXY Kᵀ]
    rw [Matrix.mul_assoc A⁻¹ (Matrix.fromCols (1 : Matrix ι ι ℝ) (-K)) S_cov,
      Matrix.mul_assoc A⁻¹ (Matrix.fromCols (1 : Matrix ι ι ℝ) (-K) * S_cov)
        (Matrix.fromCols (1 : Matrix ι ι ℝ) (-K))ᵀ, hblock,
      Matrix.mul_add, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_add,
      Matrix.trace_sub, Matrix.trace_sub, ht_cross, ← Matrix.mul_assoc A⁻¹ covXY Kᵀ,
      ← Matrix.mul_assoc A⁻¹ (K * covY) Kᵀ, ← Matrix.mul_assoc A⁻¹ K covY]; ring
  have hvec_id (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
      (1 / 2 : ℝ) * ⟪v, A⁻¹.toEuclideanLin v⟫ =
        (1 / 2 : ℝ) * (A⁻¹ * Matrix.of (fun i (_ : Unit) ↦ v.ofLp i) *
          (1 : Matrix Unit Unit ℝ) * (Matrix.of (fun i (_ : Unit) ↦ v.ofLp i))ᵀ).trace := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hW_aff : Matrix.fromCols (1 : Matrix ι ι ℝ) (-(a • K₁ + bw • K₂)) =
      a • Matrix.fromCols (1 : Matrix ι ι ℝ) (-K₁) +
        bw • Matrix.fromCols (1 : Matrix ι ι ℝ) (-K₂) := by
    ext i (j | j)
    · simp only [Matrix.fromCols_apply_inl, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      calc (1 : Matrix ι ι ℝ) i j = (a + bw) * (1 : Matrix ι ι ℝ) i j := by rw [hab, one_mul]
        _ = a * (1 : Matrix ι ι ℝ) i j + bw * (1 : Matrix ι ι ℝ) i j := add_mul _ _ _
    · simp only [Matrix.fromCols_apply_inr, Matrix.add_apply, Matrix.smul_apply,
        Matrix.neg_apply, smul_eq_mul]; ring
  have hv_aff : Matrix.of (fun i (_ : Unit) ↦ ((a • b₁ + bw • b₂) - mx).ofLp i) =
      a • Matrix.of (fun i (_ : Unit) ↦ (b₁ - mx).ofLp i) +
        bw • Matrix.of (fun i (_ : Unit) ↦ (b₂ - mx).ofLp i) := by
    ext i _
    have h1 : (a • b₁ + bw • b₂) - mx = a • (b₁ - mx) + bw • (b₂ - mx) := by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
    simp [h1]
  have hA_comb : (a • A₁ + bw • A₂).PosDef := TauCeti.convex_setOfPred_posDef hA₁ hA₂ ha hb hab
  have hc1 :
      ((a • A₁ + bw • A₂) * covX).trace = a * (A₁ * covX).trace + bw * (A₂ * covX).trace := by
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  have hc2 := mul_le_mul_of_nonneg_left
    (trace_inv_mul_mul_posSemidef_mul_transpose_convex hS hA₁ hA₂ ha hb hab
      (Matrix.fromCols (1 : Matrix ι ι ℝ) (-K₁)) (Matrix.fromCols (1 : Matrix ι ι ℝ) (-K₂)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hc3 := mul_le_mul_of_nonneg_left
    (trace_inv_mul_mul_posSemidef_mul_transpose_convex
      (Matrix.PosSemidef.one (n := Unit) (R := ℝ)) hA₁ hA₂ ha hb hab
      (Matrix.of (fun i (_ : Unit) ↦ (b₁ - mx).ofLp i))
      (Matrix.of (fun i (_ : Unit) ↦ (b₂ - mx).ofLp i)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← hW_aff] at hc2; rw [← hv_aff] at hc3
  simp only [mul_add, mul_left_comm (1 / 2 : ℝ)] at hc2 hc3
  rw [hmat_id (a • A₁ + bw • A₂) hA_comb (a • K₁ + bw • K₂),
    hmat_id A₁ hA₁ K₁, hmat_id A₂ hA₂ K₂] at hc2
  rw [← hvec_id (a • A₁ + bw • A₂) (a • b₁ + bw • b₂ - mx),
    ← hvec_id A₁ (b₁ - mx), ← hvec_id A₂ (b₂ - mx)] at hc3
  simp only [mul_add, mul_sub] at hc2 hc3
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, enkfQuadObj_def]; linarith

/-- For any joint probability distribution `P_XY` with finite second moment (`MemLp id 2 P_XY`),
the joint block covariance matrix `Matrix.fromBlocks covX covXY covXYᵀ covY` is positive
semidefinite (`prop:quadratic`, `main.tex` lines 420–422, 437). -/
theorem posSemidef_fromBlocks_covMatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P_XY : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)} [IsProbabilityMeasure P_XY]
    (hPXY : MemLp id 2 P_XY) :
    let covX := TauCeti.covMatrix (P_XY.map Prod.fst)
    let covY := TauCeti.covMatrix (P_XY.map Prod.snd)
    let covXY := crossCovMatrix P_XY Prod.fst Prod.snd
    (Matrix.fromBlocks covX covXY covXYᵀ covY).PosSemidef := by
  intro covX covY covXY
  have hfst : MemLp (Prod.fst : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
      2 P_XY :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)).comp_memLp' hPXY
  have hsnd : MemLp (Prod.snd : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
      2 P_XY :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)).comp_memLp' hPXY
  set mx := ∫ q, q.1 ∂P_XY
  set my := ∫ q, q.2 ∂P_XY
  set X₀ : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ → EuclideanSpace ℝ ι := fun p ↦ p.1 - mx
  set Y₀ : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ → EuclideanSpace ℝ κ := fun p ↦ p.2 - my
  have hX₀ : MemLp X₀ 2 P_XY := hfst.sub (memLp_const mx)
  have hY₀ : MemLp Y₀ 2 P_XY := hsnd.sub (memLp_const my)
  have hmi (i : ι) : mx i = ∫ q, q.1 i ∂P_XY := by
    simpa only [EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
        (hfst.integrable one_le_two)).symm
  have hmj (j : κ) : my j = ∫ q, q.2 j ∂P_XY := by
    simpa only [EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm
        (hsnd.integrable one_le_two)).symm
  have h11 : secondMomentMatrix P_XY X₀ = covX := by
    dsimp only [covX]
    rw [← crossCovMatrix_self_eq_covMatrix_map measurable_fst.aemeasurable]
    ext i j
    simp only [X₀, secondMomentMatrix_apply, PiLp.sub_apply, crossCovMatrix_apply,
      covariance, hmi]
  have h22 : secondMomentMatrix P_XY Y₀ = covY := by
    dsimp only [covY]
    rw [← crossCovMatrix_self_eq_covMatrix_map measurable_snd.aemeasurable]
    ext i j
    simp only [Y₀, secondMomentMatrix_apply, PiLp.sub_apply, crossCovMatrix_apply,
      covariance, hmj]
  have h12 : crossSecondMomentMatrix P_XY X₀ Y₀ = covXY := by
    ext i j
    simp only [X₀, Y₀, covXY, crossSecondMomentMatrix_apply, PiLp.sub_apply,
      crossCovMatrix_apply, covariance, hmi, hmj]
  have h21 : crossSecondMomentMatrix P_XY Y₀ X₀ = covXYᵀ := by
    rw [← crossSecondMomentMatrix_transpose, h12]
  have hpsd := posSemidef_fromBlocks_secondMoment hX₀ hY₀
  rwa [h11, h12, h21, h22] at hpsd

/-- Joint convexity of `(A, K, bTilde) ↦ enkfQuadObj covX covY covXY mx A K bTilde` on
`{θ | θ.1.PosDef}` for any joint probability distribution `P_XY` with finite second moment
(`prop:quadratic`, `main.tex` lines 420–422, 437). -/
theorem convexOn_enkfQuadObj_of_measure {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {P_XY : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)} [IsProbabilityMeasure P_XY]
    (hPXY : MemLp id 2 P_XY) (mx : EuclideanSpace ℝ ι) :
    let covX := TauCeti.covMatrix (P_XY.map Prod.fst)
    let covY := TauCeti.covMatrix (P_XY.map Prod.snd)
    let covXY := crossCovMatrix P_XY Prod.fst Prod.snd
    ConvexOn ℝ {θ : Matrix ι ι ℝ × Matrix ι κ ℝ × EuclideanSpace ℝ ι | θ.1.PosDef}
      (fun θ ↦ enkfQuadObj covX covY covXY mx θ.1 θ.2.1 θ.2.2) :=
  convexOn_enkfQuadObj (posSemidef_fromBlocks_covMatrix hPXY) mx

/-- Joint convexity of the Monge–Kantorovich dual objective `(A, K, b) ↦ mkDualObj P_X P_Y P_XY
(quadPotential A K b)` in the raw quadratic parameters `(A, K, b)` on `{θ | θ.1.PosDef}`
(`prop:quadratic`, Appendix A, `main.tex` lines 700–707). -/
theorem convexOn_mkDualObj_quadPotential
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {P_XY : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)} [IsProbabilityMeasure P_XY]
    (hPXY : MemLp id 2 P_XY) :
    let P_X := P_XY.map Prod.fst
    let P_Y := P_XY.map Prod.snd
    ConvexOn ℝ {θ : Matrix ι ι ℝ × Matrix ι κ ℝ × EuclideanSpace ℝ ι | θ.1.PosDef}
      (fun θ ↦ mkDualObj P_X P_Y P_XY (quadPotential θ.1 θ.2.1 θ.2.2)) := by
  refine ⟨fun _ hθ₁ _ hθ₂ _ _ ha hb hab ↦ TauCeti.convex_setOfPred_posDef hθ₁ hθ₂ ha hb hab, ?_⟩
  rintro ⟨A₁, K₁, b₁⟩ hA₁ ⟨A₂, K₂, b₂⟩ hA₂ a c ha hc hac
  change A₁.PosDef at hA₁; change A₂.PosDef at hA₂
  set mx := ∫ p, p.1 ∂P_XY
  set my := ∫ p, p.2 ∂P_XY
  have hA : (a • A₁ + c • A₂).PosDef := TauCeti.convex_setOfPred_posDef hA₁ hA₂ ha hc hac
  have hφ_aff :
      (a • A₁ + c • A₂).toEuclideanLin mx + (a • K₁ + c • K₂).toEuclideanLin my +
          (a • b₁ + c • b₂) =
        a • (A₁.toEuclideanLin mx + K₁.toEuclideanLin my + b₁) +
          c • (A₂.toEuclideanLin mx + K₂.toEuclideanLin my + b₂) := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add]
    abel
  have hle := (convexOn_enkfQuadObj_of_measure hPXY mx).2
    (x := (A₁, K₁, A₁.toEuclideanLin mx + K₁.toEuclideanLin my + b₁)) hA₁
    (y := (A₂, K₂, A₂.toEuclideanLin mx + K₂.toEuclideanLin my + b₂)) hA₂ ha hc hac
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hle
  rw [← hφ_aff] at hle
  dsimp only
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  rw [mkDualObj_quadPotential hPXY hA, mkDualObj_quadPotential hPXY hA₁,
    mkDualObj_quadPotential hPXY hA₂]
  have hnorm : a * ‖mx‖ ^ 2 + c * ‖mx‖ ^ 2 = ‖mx‖ ^ 2 := by
    rw [← add_mul, hac, one_mul]
  linarith

/-- If the joint centered block covariance matrix `Matrix.fromBlocks covX covXY covXYᵀ covY` is
positive definite, then `covX`, `covY`, and the Schur complement `covX - covXY * covY⁻¹ * covXYᵀ`
are all positive definite (`prop:quadratic`, `main.tex` line 421). -/
theorem posDef_blocks_and_schur_of_fromBlocks_posDef
    {ι κ : Type*} [Finite ι] [Fintype κ] [DecidableEq κ]
    {covX : Matrix ι ι ℝ} {covY : Matrix κ κ ℝ} {covXY : Matrix ι κ ℝ}
    (hS : (Matrix.fromBlocks covX covXY covXYᵀ covY).PosDef) :
    covX.PosDef ∧ covY.PosDef ∧ (covX - covXY * covY⁻¹ * covXYᵀ).PosDef := by
  set S := Matrix.fromBlocks covX covXY covXYᵀ covY
  have h11 : S.submatrix Sum.inl Sum.inl = covX := by ext i j; rfl
  have h22 : S.submatrix Sum.inr Sum.inr = covY := by ext i j; rfl
  have h12 : S.submatrix Sum.inl Sum.inr = covXY := by ext i j; rfl
  have h21 : S.submatrix Sum.inr Sum.inl = covXYᵀ := by ext i j; rfl
  have hS₂₂ : (S.submatrix Sum.inr Sum.inr).PosDef := hS.submatrix Sum.inr_injective
  have hcovX : covX.PosDef := h11 ▸ hS.submatrix Sum.inl_injective
  have hcovY : covY.PosDef := h22 ▸ hS₂₂
  have hSchur : (covX - covXY * covY⁻¹ * covXYᵀ).PosDef := by
    have h := hS.gaussianCondCov
    rwa [Matrix.gaussianCondCov_of_posDef hS₂₂, h11, h12, h22, h21] at h
  exact ⟨hcovX, hcovY, hSchur⟩

section Optimality
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Exact Frobenius square-completion identity for `enkfQuadObj` (`prop:quadratic`,
lines 420–434). Decomposes `enkfQuadObj` into the Bures trace lower bound plus three nonnegative
quadratic penalties measuring deviations from `A*`, `K*`, and `mx`. -/
theorem enkfQuadObj_eq_bures_add_squares
    {covX : Matrix ι ι ℝ} {covY : Matrix κ κ ℝ} {covXY : Matrix ι κ ℝ}
    (hcovX : covX.PosDef) (hcovY : covY.PosDef)
    (hSchur : (covX - covXY * covY⁻¹ * covXYᵀ).PosDef)
    (mx : EuclideanSpace ℝ ι) {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (K : Matrix ι κ ℝ) (bTilde : EuclideanSpace ℝ ι) :
    let KStar := optimalEnkFGain covXY covY
    let AStar := optimalEnkFA covX covY covXY
    let D := CFC.sqrt A * CFC.sqrt covX - (CFC.sqrt A)⁻¹ * AStar * CFC.sqrt covX
    enkfQuadObj covX covY covXY mx A K bTilde =
      (CFC.sqrt (CFC.sqrt covX * (covX - covXY * covY⁻¹ * covXYᵀ) * CFC.sqrt covX)).trace +
        (1 / 2 : ℝ) * (D * Dᵀ).trace +
        (1 / 2 : ℝ) * (A⁻¹ * (K - KStar) * covY * (K - KStar)ᵀ).trace +
        (1 / 2 : ℝ) * ⟪bTilde - mx, A⁻¹.toEuclideanLin (bTilde - mx)⟫ := by
  open Ring in
  intro KStar AStar D
  set S_schur := covX - covXY * covY⁻¹ * covXYᵀ
  have hAinv_symm : A⁻¹.IsSymm := isSymm_inv_of_posDef hA
  have hcovYinv_symm : covY⁻¹.IsSymm := isSymm_inv_of_posDef hcovY
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hcovYdet : IsUnit covY.det := (Matrix.isUnit_iff_isUnit_det covY).mp hcovY.isUnit
  have hK_sq :
      (1 / 2 : ℝ) * (A⁻¹ * K * covY * Kᵀ).trace - (A⁻¹ * covXY * Kᵀ).trace +
        (1 / 2 : ℝ) * (A⁻¹ * covX).trace =
      (1 / 2 : ℝ) * (A⁻¹ * (K - KStar) * covY * (K - KStar)ᵀ).trace +
        (1 / 2 : ℝ) * (A⁻¹ * S_schur).trace := by
    have hK_exp :
        A⁻¹ * (K - KStar) * covY * (K - KStar)ᵀ =
          A⁻¹ * K * covY * Kᵀ - A⁻¹ * K * covXYᵀ - A⁻¹ * covXY * Kᵀ +
            A⁻¹ * covXY * covY⁻¹ * covXYᵀ := by
      have hK1 : KStar * covY = covXY := by
        simp only [KStar, optimalEnkFGain_def, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul _ hcovYdet, Matrix.mul_one]
      have hK1' : ∀ (P : Matrix ι ι ℝ) (Q : Matrix κ ι ℝ), P * KStar * covY * Q = P * covXY * Q :=
        fun P Q ↦ by
          calc P * KStar * covY * Q = P * (KStar * covY) * Q := by simp [Matrix.mul_assoc]
            _ = P * covXY * Q := by rw [hK1]
      have hK2 : covY * KStarᵀ = covXYᵀ := by
        simp only [KStar, optimalEnkFGain_def, Matrix.transpose_mul, hcovYinv_symm.eq,
          ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hcovYdet, Matrix.one_mul]
      have hK2' : ∀ (P : Matrix ι κ ℝ), P * covY * KStarᵀ = P * covXYᵀ :=
        fun P ↦ by rw [Matrix.mul_assoc P covY KStarᵀ, hK2]
      calc A⁻¹ * (K - KStar) * covY * (K - KStar)ᵀ
          = A⁻¹ * K * covY * Kᵀ - A⁻¹ * K * covY * KStarᵀ -
              A⁻¹ * KStar * covY * Kᵀ + A⁻¹ * KStar * covY * KStarᵀ := by
            rw [Matrix.transpose_sub]; simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
        _ = A⁻¹ * K * covY * Kᵀ - A⁻¹ * K * covXYᵀ - A⁻¹ * covXY * Kᵀ +
              A⁻¹ * covXY * covY⁻¹ * covXYᵀ := by
            rw [hK2' (A⁻¹ * K), hK1' A⁻¹ Kᵀ, hK1' A⁻¹ KStarᵀ]
            simp only [KStar, optimalEnkFGain_def, Matrix.transpose_mul, hcovYinv_symm.eq,
              Matrix.mul_assoc]
    have ht_cross : (A⁻¹ * K * covXYᵀ).trace = (A⁻¹ * covXY * Kᵀ).trace := by
      rw [← Matrix.trace_transpose (A⁻¹ * K * covXYᵀ), Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, hAinv_symm.eq,
        Matrix.trace_mul_comm covXY (Kᵀ * A⁻¹), Matrix.mul_assoc Kᵀ A⁻¹ covXY,
        Matrix.trace_mul_comm Kᵀ (A⁻¹ * covXY)]
    rw [hK_exp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, ht_cross]
    simp only [S_schur, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]; ring
  have hAStar_gm : AStar = TauCeti.geometricMean covX⁻¹ʳ S_schur :=
    (hcovX.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt (T := S_schur)).symm
  have hAStar_symm : AStar.IsSymm :=
    hAStar_gm ▸ Matrix.isHermitian_iff_isSymm.mp Matrix.isHermitian_geometricMean
  have hAStar_eq : AStar * covX * AStar = S_schur := by
    have h1 := hcovX.mul_mul_conjTranspose_geometricMean hSchur.posSemidef
    rw [← hAStar_gm, Matrix.conjTranspose_eq_transpose_of_trivial, hAStar_symm.eq] at h1; exact h1
  have hAStar_trace :
      (AStar * covX).trace = (CFC.sqrt (CFC.sqrt covX * S_schur * CFC.sqrt covX)).trace :=
    hAStar_gm ▸ hcovX.trace_geometricMean_ringInverse_mul
  set RX := CFC.sqrt covX; set RA := CFC.sqrt A
  have hRX_symm : RX.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (by simpa using (CFC.sqrt_nonneg covX).1)
  have hRA_symm : RA.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (by simpa using (CFC.sqrt_nonneg A).1)
  have hRX_sq : RX * RX = covX := CFC.sqrt_mul_sqrt_self covX hcovX.posSemidef.nonneg
  have hRA_sq : RA * RA = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hRA_unit : IsUnit RA := hA.isStrictlyPositive.isUnit_cfcSqrt A
  have hRAdet : IsUnit RA.det := (Matrix.isUnit_iff_isUnit_det RA).mp hRA_unit
  have hRAinv_symm : RA⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hRA_symm.eq]
  have hRAinv_sq : RA⁻¹ * RA⁻¹ = A⁻¹ := by
    have hmul : A * (RA⁻¹ * RA⁻¹) = 1 := by
      calc A * (RA⁻¹ * RA⁻¹) = (RA * RA) * (RA⁻¹ * RA⁻¹) := by rw [hRA_sq]
        _ = RA * (RA * RA⁻¹) * RA⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [Matrix.mul_nonsing_inv _ hRAdet, Matrix.mul_one, Matrix.mul_nonsing_inv _ hRAdet]
    calc RA⁻¹ * RA⁻¹ = (A⁻¹ * A) * (RA⁻¹ * RA⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ hAdet, Matrix.one_mul]
      _ = A⁻¹ * (A * (RA⁻¹ * RA⁻¹)) := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ := by rw [hmul, Matrix.mul_one]
  have hD_trace :
      (1 / 2 : ℝ) * (A * covX).trace + (1 / 2 : ℝ) * (A⁻¹ * S_schur).trace =
        (AStar * covX).trace + (1 / 2 : ℝ) * (D * Dᵀ).trace := by
    have hDT : Dᵀ = RX * RA - RX * AStar * RA⁻¹ := by
      change (RA * RX - RA⁻¹ * AStar * RX)ᵀ = RX * RA - RX * AStar * RA⁻¹
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, hRX_symm.eq, hRA_symm.eq,
        hAStar_symm.eq, hRAinv_symm.eq, Matrix.mul_assoc]
    have hDD :
        D * Dᵀ =
          RA * covX * RA - RA * covX * AStar * RA⁻¹ -
            RA⁻¹ * AStar * covX * RA + RA⁻¹ * AStar * covX * AStar * RA⁻¹ := by
      rw [hDT]
      calc (RA * RX - RA⁻¹ * AStar * RX) * (RX * RA - RX * AStar * RA⁻¹)
          = RA * (RX * RX) * RA - RA * (RX * RX) * AStar * RA⁻¹ -
              RA⁻¹ * AStar * (RX * RX) * RA + RA⁻¹ * AStar * (RX * RX) * AStar * RA⁻¹ := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
        _ = RA * covX * RA - RA * covX * AStar * RA⁻¹ -
              RA⁻¹ * AStar * covX * RA + RA⁻¹ * AStar * covX * AStar * RA⁻¹ := by rw [hRX_sq]
    have ht1 : (RA * covX * RA).trace = (A * covX).trace := by
      rw [Matrix.trace_mul_comm (RA * covX) RA, ← Matrix.mul_assoc RA RA covX, hRA_sq]
    have ht2 : (RA * covX * AStar * RA⁻¹).trace = (AStar * covX).trace := by
      rw [Matrix.trace_mul_comm (RA * covX * AStar) RA⁻¹,
        ← Matrix.mul_assoc RA⁻¹ (RA * covX) AStar, ← Matrix.mul_assoc RA⁻¹ RA covX,
        Matrix.nonsing_inv_mul _ hRAdet, Matrix.one_mul, Matrix.trace_mul_comm covX AStar]
    have ht3 : (RA⁻¹ * AStar * covX * RA).trace = (AStar * covX).trace := by
      rw [Matrix.trace_mul_comm (RA⁻¹ * AStar * covX) RA,
        ← Matrix.mul_assoc RA (RA⁻¹ * AStar) covX, ← Matrix.mul_assoc RA RA⁻¹ AStar,
        Matrix.mul_nonsing_inv _ hRAdet, Matrix.one_mul]
    have ht4 : (RA⁻¹ * AStar * covX * AStar * RA⁻¹).trace = (A⁻¹ * S_schur).trace := by
      rw [Matrix.trace_mul_comm (RA⁻¹ * AStar * covX * AStar) RA⁻¹,
        ← Matrix.mul_assoc RA⁻¹ (RA⁻¹ * AStar * covX) AStar,
        ← Matrix.mul_assoc RA⁻¹ (RA⁻¹ * AStar) covX, ← Matrix.mul_assoc RA⁻¹ RA⁻¹ AStar,
        hRAinv_sq, Matrix.mul_assoc A⁻¹ AStar covX,
        Matrix.mul_assoc A⁻¹ (AStar * covX) AStar, hAStar_eq]
    rw [hDD, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, ht1, ht2, ht3, ht4]; ring
  rw [enkfQuadObj_def]; linarith [hK_sq, hD_trace, hAStar_trace]

private lemma enkfQuadObj_penalties_nonneg
    (covX : Matrix ι ι ℝ) (covY : Matrix κ κ ℝ) (covXY : Matrix ι κ ℝ)
    (hcovY : covY.PosDef) (mx : EuclideanSpace ℝ ι) {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (K : Matrix ι κ ℝ) (bTilde : EuclideanSpace ℝ ι) :
    let KStar := optimalEnkFGain covXY covY
    let AStar := optimalEnkFA covX covY covXY
    let D := CFC.sqrt A * CFC.sqrt covX - (CFC.sqrt A)⁻¹ * AStar * CFC.sqrt covX
    0 ≤ (1 / 2 : ℝ) * (D * Dᵀ).trace ∧
      0 ≤ (1 / 2 : ℝ) * (A⁻¹ * (K - KStar) * covY * (K - KStar)ᵀ).trace ∧
      0 ≤ (1 / 2 : ℝ) * ⟪bTilde - mx, A⁻¹.toEuclideanLin (bTilde - mx)⟫ := by
  intro KStar AStar D
  refine ⟨?_, ?_, ?_⟩
  · exact mul_nonneg (by norm_num) (by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.posSemidef_self_mul_conjTranspose D).trace_nonneg)
  · have hconj : ((K - KStar) * covY * (K - KStar)ᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hcovY.posSemidef.mul_mul_conjTranspose_same (K - KStar)
    rw [Matrix.mul_assoc A⁻¹ (K - KStar) covY,
      Matrix.mul_assoc A⁻¹ ((K - KStar) * covY) (K - KStar)ᵀ]
    exact mul_nonneg (by norm_num) (trace_mul_nonneg_of_posSemidef hA.inv.posSemidef hconj)
  · exact mul_nonneg (by norm_num) (inner_toEuclideanLin_nonneg_of_posSemidef hA.inv.posSemidef _)

/-- Under positive-definite `covX` and Schur complement `covX - covXY * covY⁻¹ * covXYᵀ`,
the optimal EnKF linear gain matrix `optimalEnkFA covX covY covXY` is positive definite
(`prop:quadratic`, `eq:optimal-A`, lines 420–434). -/
theorem optimalEnkFA_posDef
    {covX : Matrix ι ι ℝ} {covY : Matrix κ κ ℝ} {covXY : Matrix ι κ ℝ}
    (hcovX : covX.PosDef) (hSchur : (covX - covXY * covY⁻¹ * covXYᵀ).PosDef) :
    (optimalEnkFA covX covY covXY).PosDef := by
  open Ring in
  rw [optimalEnkFA_def,
    ← hcovX.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt (T := covX - covXY * covY⁻¹ * covXYᵀ)]
  exact hcovX.posDef_geometricMean_ringInverse hSchur

/-- Bures-type lower bound on `enkfQuadObj` (`prop:quadratic`, lines 420–434). -/
theorem bures_trace_le_enkfQuadObj
    {covX : Matrix ι ι ℝ} {covY : Matrix κ κ ℝ} {covXY : Matrix ι κ ℝ}
    (hcovX : covX.PosDef) (hcovY : covY.PosDef)
    (hSchur : (covX - covXY * covY⁻¹ * covXYᵀ).PosDef)
    (mx : EuclideanSpace ℝ ι) {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (K : Matrix ι κ ℝ) (bTilde : EuclideanSpace ℝ ι) :
    (CFC.sqrt (CFC.sqrt covX * (covX - covXY * covY⁻¹ * covXYᵀ) * CFC.sqrt covX)).trace ≤
      enkfQuadObj covX covY covXY mx A K bTilde := by
  rw [enkfQuadObj_eq_bures_add_squares hcovX hcovY hSchur mx hA K bTilde]
  obtain ⟨h1, h2, h3⟩ := enkfQuadObj_penalties_nonneg covX covY covXY hcovY mx hA K bTilde; linarith

/-- Uniqueness characterization of the minimizer of `enkfQuadObj` (`prop:quadratic`,
`eq:optimal-K`, `eq:optimal-A`, lines 420–434). -/
theorem enkfQuadObj_eq_bures_trace_iff
    {covX : Matrix ι ι ℝ} {covY : Matrix κ κ ℝ} {covXY : Matrix ι κ ℝ}
    (hcovX : covX.PosDef) (hcovY : covY.PosDef)
    (hSchur : (covX - covXY * covY⁻¹ * covXYᵀ).PosDef)
    (mx : EuclideanSpace ℝ ι) {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (K : Matrix ι κ ℝ) (bTilde : EuclideanSpace ℝ ι) :
    enkfQuadObj covX covY covXY mx A K bTilde =
        (CFC.sqrt (CFC.sqrt covX * (covX - covXY * covY⁻¹ * covXYᵀ) * CFC.sqrt covX)).trace ↔
      bTilde = mx ∧ K = optimalEnkFGain covXY covY ∧ A = optimalEnkFA covX covY covXY := by
  set KStar := optimalEnkFGain covXY covY; set AStar := optimalEnkFA covX covY covXY
  set D := CFC.sqrt A * CFC.sqrt covX - (CFC.sqrt A)⁻¹ * AStar * CFC.sqrt covX
  obtain ⟨h1, h2, h3⟩ := enkfQuadObj_penalties_nonneg covX covY covXY hcovY mx hA K bTilde
  constructor
  · intro heq
    rw [enkfQuadObj_eq_bures_add_squares hcovX hcovY hSchur mx hA K bTilde] at heq
    have hD0 : (D * Dᵀ).trace = 0 := by linarith
    have hK0 : (A⁻¹ * (K - KStar) * covY * (K - KStar)ᵀ).trace = 0 := by linarith
    have hb0 : ⟪bTilde - mx, A⁻¹.toEuclideanLin (bTilde - mx)⟫ = 0 := by linarith
    have hb_eq : bTilde = mx := by
      by_contra hne
      have hpos := inner_toEuclideanLin_pos_of_posDef hA.inv (sub_ne_zero.mpr hne); linarith
    have hK_eq : K = KStar := by
      set RAinv := CFC.sqrt A⁻¹; set RY := CFC.sqrt covY; set E := RAinv * (K - KStar) * RY
      have hRAinv_symm : RAinv.IsSymm :=
        Matrix.isHermitian_iff_isSymm.mp (by simpa using (CFC.sqrt_nonneg A⁻¹).1)
      have hRAinv_sq : RAinv * RAinv = A⁻¹ := CFC.sqrt_mul_sqrt_self A⁻¹ hA.inv.posSemidef.nonneg
      have hRY_sqrt : RY * RYᵀ = covY := hcovY.posSemidef.sqrt_mul_transpose_sqrt
      have hEE : (E * Eᵀ).trace = 0 := by
        have h1 : E * Eᵀ = RAinv * (K - KStar) * covY * (K - KStar)ᵀ * RAinv := by
          calc E * Eᵀ = RAinv * (K - KStar) * (RY * RYᵀ) * (K - KStar)ᵀ * RAinv := by
                simp only [E, Matrix.transpose_mul, hRAinv_symm.eq, Matrix.mul_assoc]
            _ = RAinv * (K - KStar) * covY * (K - KStar)ᵀ * RAinv := by rw [hRY_sqrt]
        rw [h1, Matrix.trace_mul_comm (RAinv * (K - KStar) * covY * (K - KStar)ᵀ) RAinv,
          ← Matrix.mul_assoc RAinv (RAinv * (K - KStar) * covY) (K - KStar)ᵀ,
          ← Matrix.mul_assoc RAinv (RAinv * (K - KStar)) covY,
          ← Matrix.mul_assoc RAinv RAinv (K - KStar), hRAinv_sq]; exact hK0
      have hE0 : E = 0 := eq_zero_of_trace_mul_transpose_eq_zero E hEE
      have hRAinvdet : IsUnit RAinv.det :=
        (Matrix.isUnit_iff_isUnit_det RAinv).mp (hA.inv.isStrictlyPositive.isUnit_cfcSqrt A⁻¹)
      have hRYdet : IsUnit RY.det :=
        (Matrix.isUnit_iff_isUnit_det RY).mp (hcovY.isStrictlyPositive.isUnit_cfcSqrt covY)
      have hdiff0 : K - KStar = 0 := by
        calc K - KStar = (RAinv⁻¹ * RAinv) * (K - KStar) * (RY * RY⁻¹) := by
              rw [Matrix.nonsing_inv_mul _ hRAinvdet, Matrix.mul_nonsing_inv _ hRYdet,
                Matrix.one_mul, Matrix.mul_one]
          _ = RAinv⁻¹ * E * RY⁻¹ := by simp only [E, Matrix.mul_assoc]
          _ = 0 := by rw [hE0, Matrix.mul_zero, Matrix.zero_mul]
      exact sub_eq_zero.mp hdiff0
    have hA_eq : A = AStar := by
      have hD_mat : D = 0 := eq_zero_of_trace_mul_transpose_eq_zero D hD0
      set RA := CFC.sqrt A; set RX := CFC.sqrt covX
      have hRA_sq : RA * RA = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
      have hRAdet : IsUnit RA.det :=
        (Matrix.isUnit_iff_isUnit_det RA).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A)
      have hRXdet : IsUnit RX.det :=
        (Matrix.isUnit_iff_isUnit_det RX).mp (hcovX.isStrictlyPositive.isUnit_cfcSqrt covX)
      have h1 : RA * RX = RA⁻¹ * AStar * RX := sub_eq_zero.mp hD_mat
      have h2 : RA = RA⁻¹ * AStar := by
        calc RA = RA * (RX * RX⁻¹) := by rw [Matrix.mul_nonsing_inv _ hRXdet, Matrix.mul_one]
          _ = (RA * RX) * RX⁻¹ := (Matrix.mul_assoc RA RX RX⁻¹).symm
          _ = (RA⁻¹ * AStar * RX) * RX⁻¹ := by rw [h1]
          _ = RA⁻¹ * AStar * (RX * RX⁻¹) := Matrix.mul_assoc (RA⁻¹ * AStar) RX RX⁻¹
          _ = RA⁻¹ * AStar := by rw [Matrix.mul_nonsing_inv _ hRXdet, Matrix.mul_one]
      calc A = RA * RA := hRA_sq.symm
        _ = RA * (RA⁻¹ * AStar) := by nth_rw 2 [h2]
        _ = (RA * RA⁻¹) * AStar := (Matrix.mul_assoc RA RA⁻¹ AStar).symm
        _ = AStar := by rw [Matrix.mul_nonsing_inv _ hRAdet, Matrix.one_mul]
    exact ⟨hb_eq, hK_eq, hA_eq⟩
  · rintro ⟨hb_eq, hK_eq, hA_eq⟩
    subst hb_eq hK_eq hA_eq
    rw [enkfQuadObj_eq_bures_add_squares hcovX hcovY hSchur bTilde hA KStar bTilde]
    have hD_zero :
        CFC.sqrt AStar * CFC.sqrt covX - (CFC.sqrt AStar)⁻¹ * AStar * CFC.sqrt covX = 0 := by
      set RA := CFC.sqrt AStar; set RX := CFC.sqrt covX
      have hRA_sq : RA * RA = AStar := CFC.sqrt_mul_sqrt_self AStar hA.posSemidef.nonneg
      have hRAdet : IsUnit RA.det :=
        (Matrix.isUnit_iff_isUnit_det RA).mp (hA.isStrictlyPositive.isUnit_cfcSqrt AStar)
      have hcancel : RA * (RA * RX - RA⁻¹ * AStar * RX) = 0 := by
        rw [Matrix.mul_sub, ← Matrix.mul_assoc RA RA RX, ← Matrix.mul_assoc RA (RA⁻¹ * AStar) RX,
          ← Matrix.mul_assoc RA RA⁻¹ AStar, hRA_sq, Matrix.mul_nonsing_inv _ hRAdet,
          Matrix.one_mul, sub_self]
      calc RA * RX - RA⁻¹ * AStar * RX
          = (RA⁻¹ * RA) * (RA * RX - RA⁻¹ * AStar * RX) := by
            rw [Matrix.nonsing_inv_mul _ hRAdet, Matrix.one_mul]
        _ = RA⁻¹ * (RA * (RA * RX - RA⁻¹ * AStar * RX)) :=
            Matrix.mul_assoc RA⁻¹ RA (RA * RX - RA⁻¹ * AStar * RX)
        _ = 0 := by rw [hcancel, Matrix.mul_zero]
    rw [hD_zero, sub_self, sub_self]; simp

/-- Centered affine form of the optimal EnKF transport map (`eq:T-Gaussian`, line 432). -/
theorem quadTransportMap_optimalEnkF
    (covX : Matrix ι ι ℝ) (covY : Matrix κ κ ℝ) (covXY : Matrix ι κ ℝ)
    (mx : EuclideanSpace ℝ ι) (my : EuclideanSpace ℝ κ)
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    let AStar := optimalEnkFA covX covY covXY
    let KStar := optimalEnkFGain covXY covY
    let bStar := mx - AStar.toEuclideanLin mx - KStar.toEuclideanLin my
    quadTransportMap AStar KStar bStar x y =
      mx + AStar.toEuclideanLin (x - mx) + KStar.toEuclideanLin (y - my) := by
  intro AStar KStar bStar; simp only [quadTransportMap_def, bStar, map_sub]; abel

end Optimality
end PropQuadratic

/-! ### 4. Gaussian Exactness (`main.tex` lines 437–440) -/

section GaussianExactness
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- When `(X, Y)` has a nondegenerate joint Gaussian distribution `multivariateGaussian m S`
with `S.PosDef`, pushing the marginal distribution `P_X` forward under the optimal quadratic
transport map `x ↦ quadTransportMap A* K* b* x y` yields the exact Gaussian conditional law
`multivariateGaussian (m.gaussianCondMean S y) S.gaussianCondCov` (`main.tex` lines 437–440). -/
theorem map_quadTransportMap_optimalEnkF_multivariateGaussian
    (m : EuclideanSpace ℝ (ι ⊕ κ)) {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosDef)
    (y : EuclideanSpace ℝ κ) :
    let P_XY := multivariateGaussian m S
    let P_X := P_XY.map (fun z ↦ (EuclideanSpace.sumEquivProd z).1)
    let mX := (EuclideanSpace.sumEquivProd m).1; let mY := (EuclideanSpace.sumEquivProd m).2
    let covX := S.submatrix Sum.inl Sum.inl; let covY := S.submatrix Sum.inr Sum.inr
    let covXY := S.submatrix Sum.inl Sum.inr
    let AStar := optimalEnkFA covX covY covXY; let KStar := optimalEnkFGain covXY covY
    let bStar := mX - AStar.toEuclideanLin mX - KStar.toEuclideanLin mY
    P_X.map (fun x ↦ quadTransportMap AStar KStar bStar x y) =
      multivariateGaussian (m.gaussianCondMean S y) S.gaussianCondCov := by
  open Ring in
  intro P_XY P_X mX mY covX covY covXY AStar KStar bStar
  have hcovX : covX.PosDef := hS.submatrix Sum.inl_injective
  have hcovY : covY.PosDef := hS.submatrix Sum.inr_injective
  have hSchur_pos : S.gaussianCondCov.PosDef := hS.gaussianCondCov
  have hSchur_eq : S.gaussianCondCov = covX - covXY * covY⁻¹ * covXYᵀ := by
    have hS21 : S.submatrix Sum.inr Sum.inl = covXYᵀ := by
      ext j i; exact (hS.isHermitian.apply (Sum.inr j) (Sum.inl i)).symm
    rw [S.gaussianCondCov_of_posDef hcovY, hS21]
  have hSchur : (covX - covXY * covY⁻¹ * covXYᵀ).PosDef := hSchur_eq ▸ hSchur_pos
  have hPX : P_X = multivariateGaussian mX covX := by
    have hcomp : (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ (EuclideanSpace.sumEquivProd z).1) =
        fun z ↦ WithLp.toLp 2 fun i ↦ z (Sum.inl i) := rfl
    have hmX : mX = WithLp.toLp 2 fun i ↦ m (Sum.inl i) := rfl
    rw [show P_X = P_XY.map (fun z ↦ (EuclideanSpace.sumEquivProd z).1) from rfl, hcomp, hmX]
    exact TauCeti.Probability.map_comp_multivariateGaussian m hS.posSemidef Sum.inl
  have hmap_fn :
      (fun x : EuclideanSpace ℝ ι ↦ quadTransportMap AStar KStar bStar x y) =
        fun x ↦ AStar.toEuclideanLin x + (KStar.toEuclideanLin y + bStar) := by
    funext x; simp only [quadTransportMap_def, add_assoc]
  rw [hPX, hmap_fn, TauCeti.Probability.map_affine_multivariateGaussian mX hcovX.posSemidef AStar
    (KStar.toEuclideanLin y + bStar)]
  have hmean :
      AStar.toEuclideanLin mX + (KStar.toEuclideanLin y + bStar) = m.gaussianCondMean S y := by
    rw [m.gaussianCondMean_of_posDef hcovY y]
    simp only [bStar, KStar, optimalEnkFGain_def, map_sub]; dsimp only [mX, mY, covXY, covY]; abel
  have hcov : AStar * covX * AStarᵀ = S.gaussianCondCov := by
    have hAStar_gm : AStar = TauCeti.geometricMean covX⁻¹ʳ (covX - covXY * covY⁻¹ * covXYᵀ) :=
      (hcovX.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt).symm
    have hAStar_symm : AStar.IsSymm :=
      hAStar_gm ▸ Matrix.isHermitian_iff_isSymm.mp Matrix.isHermitian_geometricMean
    have hmul := hcovX.mul_mul_conjTranspose_geometricMean hSchur.posSemidef
    rw [← hAStar_gm, Matrix.conjTranspose_eq_transpose_of_trivial, hAStar_symm.eq] at hmul
    rw [hAStar_symm.eq, hmul, hSchur_eq]
  rw [hmean, hcov]

end GaussianExactness

/-! ### 5. Empirical OT-EnKF vs. Perturbed-Observation EnKF (`eq:OT-EnKF`, `eq:EnKF`) -/

section EmpiricalEnKF

private lemma sum_sub_empMean {ι : Type*} {N : ℕ} (hN : 1 ≤ N)
    (X : Fin N → EuclideanSpace ℝ ι) : ∑ i : Fin N, (X i - empMean N X) = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, empMean_def, smul_smul, mul_inv_cancel₀ hN0, one_smul, sub_self]

/-- Empirical mean of the deterministic OT-EnKF particle update (`eq:OT-EnKF`, lines 444–446). -/
theorem empMean_otEnkFUpdate_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {N : ℕ} (hN : 1 ≤ N)
    (X₀ : Fin N → EuclideanSpace ℝ ι) (Y₀ : Fin N → EuclideanSpace ℝ κ)
    (A : Matrix ι ι ℝ) (K : Matrix ι κ ℝ) (y : EuclideanSpace ℝ κ) :
    empMean N (fun i ↦ otEnkFUpdate (empMean N X₀) (empMean N Y₀) A K (X₀ i) y) =
      empMean N X₀ + K.toEuclideanLin (y - empMean N Y₀) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum :
      ∑ i : Fin N, otEnkFUpdate (empMean N X₀) (empMean N Y₀) A K (X₀ i) y =
        (N : ℝ) • (empMean N X₀ + K.toEuclideanLin (y - empMean N Y₀)) := by
    simp only [otEnkFUpdate_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, ← map_sum, sum_sub_empMean hN X₀, map_zero, add_zero, smul_add]
  rw [empMean_def, hsum, smul_smul, inv_mul_cancel₀ hN0, one_smul]

/-- Empirical mean of the perturbed-observation EnKF particle update (`eq:EnKF`, lines 454–456). -/
theorem empMean_perturbedEnkFUpdate_eq {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    {N : ℕ} (hN : 1 ≤ N)
    (X₀ : Fin N → EuclideanSpace ℝ ι) (Y₀ : Fin N → EuclideanSpace ℝ κ)
    (K : Matrix ι κ ℝ) (y : EuclideanSpace ℝ κ) :
    empMean N (fun i ↦ perturbedEnkFUpdate K (X₀ i) (Y₀ i) y) =
      empMean N X₀ + K.toEuclideanLin (y - empMean N Y₀) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_y : ∑ i : Fin N, (y - Y₀ i) = (N : ℝ) • (y - empMean N Y₀) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, empMean_def, smul_smul, mul_inv_cancel₀ hN0, one_smul]
  have hsum :
      ∑ i : Fin N, perturbedEnkFUpdate K (X₀ i) (Y₀ i) y =
        (N : ℝ) • (empMean N X₀ + K.toEuclideanLin (y - empMean N Y₀)) := by
    simp only [perturbedEnkFUpdate_def, Finset.sum_add_distrib, ← map_sum, hsum_y, map_smul,
      smul_add, empMean_def, smul_smul, mul_inv_cancel₀ hN0, one_smul]
  rw [empMean_def, hsum, smul_smul, inv_mul_cancel₀ hN0, one_smul]

/-- Both `otEnkFUpdate` (`eq:OT-EnKF`) and `perturbedEnkFUpdate` (`eq:EnKF`) produce the exact
same empirical ensemble mean (`main.tex` line 457). -/
theorem empMean_otEnkFUpdate_eq_empMean_perturbedEnkFUpdate {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {N : ℕ} (hN : 1 ≤ N)
    (X₀ : Fin N → EuclideanSpace ℝ ι) (Y₀ : Fin N → EuclideanSpace ℝ κ)
    (A : Matrix ι ι ℝ) (K : Matrix ι κ ℝ) (y : EuclideanSpace ℝ κ) :
    empMean N (fun i ↦ otEnkFUpdate (empMean N X₀) (empMean N Y₀) A K (X₀ i) y) =
      empMean N (fun i ↦ perturbedEnkFUpdate K (X₀ i) (Y₀ i) y) := by
  rw [empMean_otEnkFUpdate_eq hN, empMean_perturbedEnkFUpdate_eq hN]

/-- Empirical covariance of the deterministic OT-EnKF particle update (`eq:OT-EnKF`,
lines 444–446) with optimal matrix gain `A = optimalEnkFA empCovX empCovY empCovXY`. -/
theorem empCovX_otEnkFUpdate_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {N : ℕ} (hN : 1 ≤ N)
    (X₀ : Fin N → EuclideanSpace ℝ ι) (Y₀ : Fin N → EuclideanSpace ℝ κ)
    (hX : (empCovX N X₀).PosDef)
    (hSchur : (empCovX N X₀ -
      empCovXY N X₀ Y₀ * (empCovY N Y₀)⁻¹ * (empCovXY N X₀ Y₀)ᵀ).PosSemidef)
    (K : Matrix ι κ ℝ) (y : EuclideanSpace ℝ κ) :
    let A := optimalEnkFA (empCovX N X₀) (empCovY N Y₀) (empCovXY N X₀ Y₀)
    empCovX N (fun i ↦ otEnkFUpdate (empMean N X₀) (empMean N Y₀) A K (X₀ i) y) =
      empCovX N X₀ - empCovXY N X₀ Y₀ * (empCovY N Y₀)⁻¹ * (empCovXY N X₀ Y₀)ᵀ := by
  open Ring in
  intro A
  set S_schur := empCovX N X₀ - empCovXY N X₀ Y₀ * (empCovY N Y₀)⁻¹ * (empCovXY N X₀ Y₀)ᵀ
  have hcov_lin :
      empCovX N (fun i ↦ otEnkFUpdate (empMean N X₀) (empMean N Y₀) A K (X₀ i) y) =
        A * empCovX N X₀ * Aᵀ := by
    ext a b
    have hcent (i : Fin N) :
        otEnkFUpdate (empMean N X₀) (empMean N Y₀) A K (X₀ i) y -
          empMean N (fun j ↦ otEnkFUpdate (empMean N X₀) (empMean N Y₀) A K (X₀ j) y) =
          A.toEuclideanLin (X₀ i - empMean N X₀) := by
      rw [empMean_otEnkFUpdate_eq hN, otEnkFUpdate_def]; abel
    have hcent_apply (i : Fin N) (r : ι) :
        (otEnkFUpdate (empMean N X₀) (empMean N Y₀) A K (X₀ i) y).ofLp r -
          (empMean N (fun j ↦ otEnkFUpdate (empMean N X₀) (empMean N Y₀) A K (X₀ j) y)).ofLp r =
          ∑ c, A r c * ((X₀ i).ofLp c - (empMean N X₀).ofLp c) := by
      have hc := congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp r) (hcent i)
      simpa only [PiLp.sub_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hc
    simp only [empCovX_apply]; simp_rw [hcent_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, empCovX_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hA_gm : A = TauCeti.geometricMean (empCovX N X₀)⁻¹ʳ S_schur :=
    (hX.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt (T := S_schur)).symm
  have hA_symm : A.IsSymm :=
    hA_gm ▸ Matrix.isHermitian_iff_isSymm.mp Matrix.isHermitian_geometricMean
  have hmul := hX.mul_mul_conjTranspose_geometricMean hSchur
  rw [← hA_gm, Matrix.conjTranspose_eq_transpose_of_trivial, hA_symm.eq] at hmul
  rw [hcov_lin, hA_symm.eq, hmul]

/-- Empirical covariance of the perturbed-observation EnKF particle update (`eq:EnKF`,
lines 454–456) with optimal Kalman gain `K = optimalEnkFGain empCovXY empCovY`. -/
theorem empCovX_perturbedEnkFUpdate_eq {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    {N : ℕ} (hN : 1 ≤ N)
    (X₀ : Fin N → EuclideanSpace ℝ ι) (Y₀ : Fin N → EuclideanSpace ℝ κ)
    (hY : (empCovY N Y₀).PosDef) (y : EuclideanSpace ℝ κ) :
    let K := optimalEnkFGain (empCovXY N X₀ Y₀) (empCovY N Y₀)
    empCovX N (fun i ↦ perturbedEnkFUpdate K (X₀ i) (Y₀ i) y) =
      empCovX N X₀ - empCovXY N X₀ Y₀ * (empCovY N Y₀)⁻¹ * (empCovXY N X₀ Y₀)ᵀ := by
  intro K
  have hcov_quad :
      empCovX N (fun i ↦ perturbedEnkFUpdate K (X₀ i) (Y₀ i) y) =
        empCovX N X₀ - empCovXY N X₀ Y₀ * Kᵀ - K * (empCovXY N X₀ Y₀)ᵀ +
          K * empCovY N Y₀ * Kᵀ := by
    ext a b
    have hcent (i : Fin N) :
        perturbedEnkFUpdate K (X₀ i) (Y₀ i) y -
          empMean N (fun j ↦ perturbedEnkFUpdate K (X₀ j) (Y₀ j) y) =
          (X₀ i - empMean N X₀) - K.toEuclideanLin (Y₀ i - empMean N Y₀) := by
      rw [empMean_perturbedEnkFUpdate_eq hN, perturbedEnkFUpdate_def, add_sub_add_comm, ← map_sub,
        sub_sub_sub_cancel_left, ← neg_sub (Y₀ i), map_neg]; abel
    have hcent_apply (i : Fin N) (r : ι) :
        (perturbedEnkFUpdate K (X₀ i) (Y₀ i) y).ofLp r -
          (empMean N (fun j ↦ perturbedEnkFUpdate K (X₀ j) (Y₀ j) y)).ofLp r =
          ((X₀ i).ofLp r - (empMean N X₀).ofLp r) -
            ∑ c, K r c * ((Y₀ i).ofLp c - (empMean N Y₀).ofLp c) := by
      have hc := congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp r) (hcent i)
      simpa only [PiLp.sub_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hc
    set dx := fun (i : Fin N) (r : ι) ↦ (X₀ i).ofLp r - (empMean N X₀).ofLp r
    set dy := fun (i : Fin N) (c : κ) ↦ (Y₀ i).ofLp c - (empMean N Y₀).ofLp c
    have hsplit (i : Fin N) :
        (dx i a - ∑ c, K a c * dy i c) * (dx i b - ∑ d, K b d * dy i d) =
          dx i a * dx i b - (∑ d, dx i a * dy i d * K b d) -
            (∑ c, K a c * (dx i b * dy i c)) +
            (∑ c, ∑ d, K a c * (dy i c * dy i d) * K b d) := by
      have h1 : (dx i a - ∑ c, K a c * dy i c) * (dx i b - ∑ d, K b d * dy i d) =
          dx i a * dx i b - dx i a * (∑ d, K b d * dy i d) -
            (∑ c, K a c * dy i c) * dx i b +
            (∑ c, K a c * dy i c) * (∑ d, K b d * dy i d) := by ring
      have h2 : dx i a * (∑ d, K b d * dy i d) = ∑ d, dx i a * dy i d * K b d := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ ↦ by ring
      have h3 : (∑ c, K a c * dy i c) * dx i b = ∑ c, K a c * (dx i b * dy i c) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ ↦ by ring
      have h4 : (∑ c, K a c * dy i c) * (∑ d, K b d * dy i d) =
          ∑ c, ∑ d, K a c * (dy i c * dy i d) * K b d := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ ↦ by ring
      rw [h1, h2, h3, h4]
    have ht1 : (N : ℝ)⁻¹ * ∑ i : Fin N, dx i a * dx i b = empCovX N X₀ a b := by
      simp [empCovX_apply, dx]
    have ht2 :
        (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ d, dx i a * dy i d * K b d =
          (empCovXY N X₀ Y₀ * Kᵀ) a b := by
      rw [Finset.sum_comm, Finset.mul_sum]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, empCovXY_apply, dx, dy]
      refine Finset.sum_congr rfl fun d _ ↦ ?_; rw [← Finset.sum_mul, ← mul_assoc]
    have ht3 :
        (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ c, K a c * (dx i b * dy i c) =
          (K * (empCovXY N X₀ Y₀)ᵀ) a b := by
      rw [Finset.sum_comm, Finset.mul_sum]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, empCovXY_apply, dx, dy]
      refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [← Finset.mul_sum, mul_left_comm]
    have ht4 :
        (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ c, ∑ d, K a c * (dy i c * dy i d) * K b d =
          (K * empCovY N Y₀ * Kᵀ) a b := by
      have hswap : ∑ i : Fin N, ∑ c, ∑ d, K a c * (dy i c * dy i d) * K b d =
          ∑ d, ∑ c, ∑ i : Fin N, K a c * (dy i c * dy i d) * K b d := by
        rw [Finset.sum_comm, Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm, Finset.sum_comm]
      rw [hswap]; simp only [Matrix.mul_apply, Matrix.transpose_apply, empCovY_apply, dy,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hL : ∑ i : Fin N, (N : ℝ)⁻¹ * (K a c * (dy i c * dy i d) * K b d) =
          (∑ i : Fin N, dy i c * dy i d) * ((N : ℝ)⁻¹ * K a c * K b d) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hR : (∑ i : Fin N, K a c * ((N : ℝ)⁻¹ * (dy i c * dy i d))) * K b d =
          (∑ i : Fin N, dy i c * dy i d) * ((N : ℝ)⁻¹ * K a c * K b d) := by
        rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hL, hR]
    simp only [empCovX_apply]
    have hsum_eq :
        ∑ i : Fin N,
            ((perturbedEnkFUpdate K (X₀ i) (Y₀ i) y).ofLp a -
                (empMean N (fun j ↦ perturbedEnkFUpdate K (X₀ j) (Y₀ j) y)).ofLp a) *
              ((perturbedEnkFUpdate K (X₀ i) (Y₀ i) y).ofLp b -
                (empMean N (fun j ↦ perturbedEnkFUpdate K (X₀ j) (Y₀ j) y)).ofLp b) =
          ∑ i : Fin N, (dx i a * dx i b - (∑ d, dx i a * dy i d * K b d) -
            (∑ c, K a c * (dx i b * dy i c)) +
            (∑ c, ∑ d, K a c * (dy i c * dy i d) * K b d)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcent_apply i a, hcent_apply i b]; exact hsplit i
    rw [hsum_eq]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub,
      Matrix.sub_apply, Matrix.add_apply, ht1, ht2, ht3, ht4]
  have hYinv_symm : (empCovY N Y₀)⁻¹.IsSymm := isSymm_inv_of_posDef hY
  have hYdet : IsUnit (empCovY N Y₀).det :=
    (Matrix.isUnit_iff_isUnit_det (empCovY N Y₀)).mp hY.isUnit
  have hK1 : empCovXY N X₀ Y₀ * Kᵀ = empCovXY N X₀ Y₀ * (empCovY N Y₀)⁻¹ * (empCovXY N X₀ Y₀)ᵀ := by
    simp only [K, optimalEnkFGain_def, Matrix.transpose_mul, hYinv_symm.eq, Matrix.mul_assoc]
  have hK2 : K * (empCovXY N X₀ Y₀)ᵀ =
      empCovXY N X₀ Y₀ * (empCovY N Y₀)⁻¹ * (empCovXY N X₀ Y₀)ᵀ := by
    simp only [K, optimalEnkFGain_def]
  have hK3 : K * empCovY N Y₀ * Kᵀ = empCovXY N X₀ Y₀ * (empCovY N Y₀)⁻¹ * (empCovXY N X₀ Y₀)ᵀ := by
    simp only [K, optimalEnkFGain_def, Matrix.transpose_mul, hYinv_symm.eq]
    rw [Matrix.mul_assoc (empCovXY N X₀ Y₀) (empCovY N Y₀)⁻¹ (empCovY N Y₀),
      Matrix.nonsing_inv_mul _ hYdet, Matrix.mul_one, Matrix.mul_assoc]
  rw [hcov_quad, hK1, hK2, hK3]; abel

/-- Both `otEnkFUpdate` (`eq:OT-EnKF`) and `perturbedEnkFUpdate` (`eq:EnKF`) produce the exact
same empirical posterior covariance matrix `empCovX - empCovXY * empCovY⁻¹ * empCovXYᵀ`
(`main.tex` line 457). -/
theorem empCovX_otEnkFUpdate_eq_empCovX_perturbedEnkFUpdate {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {N : ℕ} (hN : 1 ≤ N)
    (X₀ : Fin N → EuclideanSpace ℝ ι) (Y₀ : Fin N → EuclideanSpace ℝ κ)
    (hX : (empCovX N X₀).PosDef) (hY : (empCovY N Y₀).PosDef)
    (hSchur : (empCovX N X₀ -
      empCovXY N X₀ Y₀ * (empCovY N Y₀)⁻¹ * (empCovXY N X₀ Y₀)ᵀ).PosSemidef)
    (y : EuclideanSpace ℝ κ) :
    let K := optimalEnkFGain (empCovXY N X₀ Y₀) (empCovY N Y₀)
    let A := optimalEnkFA (empCovX N X₀) (empCovY N Y₀) (empCovXY N X₀ Y₀)
    empCovX N (fun i ↦ otEnkFUpdate (empMean N X₀) (empMean N Y₀) A K (X₀ i) y) =
      empCovX N (fun i ↦ perturbedEnkFUpdate K (X₀ i) (Y₀ i) y) := by
  intro K A
  rw [empCovX_otEnkFUpdate_eq hN X₀ Y₀ hX hSchur K y, empCovX_perturbedEnkFUpdate_eq hN X₀ Y₀ hY y]

end EmpiricalEnKF
end Papers.arxiv_2203_11869
