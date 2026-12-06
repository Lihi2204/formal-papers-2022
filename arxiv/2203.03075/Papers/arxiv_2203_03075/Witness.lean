/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiru Li, Yong Xia, Zi Xu, "Simultaneous
   perturbation stochastic approximation: towards one-measurement per iteration",
   arXiv:2203.03075v1, https://arxiv.org/abs/2203.03075. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03075.WitnessModel

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation

/-!
# Joint Non-Vacuity Witness for Propositions 1 and 2

Proves almost-sure boundedness (`IsBoundedAndVisitsBasinIO`), uniform third-moment noise boundedness
(`HasBoundedSpsaNoiseMoment` with `δ = 1`, `α₁ > 0`), and the joint non-vacuity theorem
`spsa1A_prop1_prop2_joint_witness` simultaneously instantiating both `spsa1A_tendsto_ae` and
`spsa1A_tendstoInDistribution` on the nontrivial model
constructed in `Papers/arxiv_2203_03075/WitnessModel.lean` (`arXiv:2203.03075v1`).

## Main declarations

* `Papers.arxiv_2203_03075.witness_isBoundedAndVisitsBasinIO`: almost-sure boundedness and
  infinitely-often basin visits via the Robbins–Siegmund theorem (`IsAlmostSupermartingale`).
* `Papers.arxiv_2203_03075.witness_hasBoundedSpsaNoiseMoment`: Assumption 2'
  via uniform sixth-moment control on `(1 + ‖witnessXHat k‖²)³`.
* `Papers.arxiv_2203_03075.spsa1A_prop1_prop2_joint_witness`: joint non-vacuous witness of
  Propositions 1 and 2 with `σ² = 2 > 0`, `x̂_0 ≠ 0`, and
  nondegenerate asymptotic Gaussian covariance `Σ ≠ 0`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal ProbabilityTheory

namespace Papers.arxiv_2203_03075

/-! ### 1. Quadratic Objective, Gradient, Contraction, and Finite-Difference Identities -/

private lemma witnessRotMatrix_norm_mul (x : EuclideanSpace ℝ (Fin 2)) :
    ‖witnessRotMatrix.toEuclideanLin x‖ = ‖x‖ := by
  have hsq : ‖witnessRotMatrix.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply]
    change (witnessRotMatrix *ᵥ x.ofLp) ⬝ᵥ (witnessRotMatrix *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      witnessRotMatrix_orth.2, Matrix.one_mulVec]
  nlinarith [norm_nonneg (witnessRotMatrix.toEuclideanLin x), norm_nonneg x]

private lemma witnessRotMatrix_transpose_norm_mul (x : EuclideanSpace ℝ (Fin 2)) :
    ‖witnessRotMatrixᵀ.toEuclideanLin x‖ = ‖x‖ := by
  have hsq : ‖witnessRotMatrixᵀ.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply]
    change (witnessRotMatrixᵀ *ᵥ x.ofLp) ⬝ᵥ (witnessRotMatrixᵀ *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, witnessRotMatrix_orth.1, Matrix.one_mulVec]
  nlinarith [norm_nonneg (witnessRotMatrixᵀ.toEuclideanLin x), norm_nonneg x]

private lemma witnessMatrixH_inner_symm (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, witnessMatrixH.toEuclideanLin v⟫_ℝ = ⟪witnessMatrixH.toEuclideanLin u, v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply]
  change (witnessMatrixH *ᵥ v.ofLp) ⬝ᵥ u.ofLp = v.ofLp ⬝ᵥ (witnessMatrixH *ᵥ u.ofLp)
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    witnessMatrixH_isSymm, dotProduct_comm]

private lemma inner_witnessMatrixH_self (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, witnessMatrixH.toEuclideanLin x⟫_ℝ =
      4 * ∑ i : Fin 2, witnessLam i * (witnessRotMatrix.toEuclideanLin x i) ^ 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply]
  change (witnessMatrixH *ᵥ x.ofLp) ⬝ᵥ x.ofLp =
    4 * ∑ i : Fin 2, witnessLam i * (witnessRotMatrix *ᵥ x.ofLp) i ^ 2
  rw [witnessMatrixH_def, Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec, dotProduct_comm]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal]; ring

private lemma witnessLam_zero : witnessLam 0 = 1 / 2 := by
  change (1 / 2 : ℝ) = 1 / 2; rfl

private lemma witnessLam_one : witnessLam 1 = 1 := by
  change (1 : ℝ) = 1; rfl

private lemma witnessLam_bounds (i : Fin 2) : (1 / 2 : ℝ) ≤ witnessLam i ∧ witnessLam i ≤ 1 := by
  by_cases hi : i = 0
  · subst hi; rw [witnessLam_zero]; norm_num
  · have hi1 : i = 1 := Fin.ext (by omega)
    subst hi1; rw [witnessLam_one]; norm_num

private lemma two_mul_norm_sq_le_inner_witnessMatrixH (x : EuclideanSpace ℝ (Fin 2)) :
    2 * ‖x‖ ^ 2 ≤ ⟪x, witnessMatrixH.toEuclideanLin x⟫_ℝ := by
  rw [inner_witnessMatrixH_self, ← witnessRotMatrix_norm_mul x, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi : (1 / 2 : ℝ) ≤ witnessLam i := (witnessLam_bounds i).1
  nlinarith [sq_nonneg (witnessRotMatrix.toEuclideanLin x i)]

private lemma inner_witnessMatrixH_le_four_mul_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, witnessMatrixH.toEuclideanLin x⟫_ℝ ≤ 4 * ‖x‖ ^ 2 := by
  rw [inner_witnessMatrixH_self, ← witnessRotMatrix_norm_mul x, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi : witnessLam i ≤ 1 := (witnessLam_bounds i).2
  nlinarith [sq_nonneg (witnessRotMatrix.toEuclideanLin x i)]

private lemma witnessF_le_two_mul_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    witnessF x ≤ 2 * ‖x‖ ^ 2 := by
  rw [witnessF_def]; linarith [inner_witnessMatrixH_le_four_mul_norm_sq x]

private lemma witnessF_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ witnessF x := by
  rw [witnessF_def]
  linarith [two_mul_norm_sq_le_inner_witnessMatrixH x, sq_nonneg ‖x‖]

private lemma norm_witnessMatrixH_mul_le (x : EuclideanSpace ℝ (Fin 2)) :
    ‖witnessMatrixH.toEuclideanLin x‖ ≤ 4 * ‖x‖ := by
  let y : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 fun i ↦ witnessLam i * (witnessRotMatrix.toEuclideanLin x) i
  have heq : witnessMatrixH.toEuclideanLin x =
      (4 : ℝ) • witnessRotMatrixᵀ.toEuclideanLin y := by
    ext j
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    change (witnessMatrixH *ᵥ x.ofLp) j = 4 * (witnessRotMatrixᵀ *ᵥ y.ofLp) j
    rw [witnessMatrixH_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    congr 1
    congr 1
    ext i
    exact Matrix.mulVec_diagonal _ _ i
  have hy_norm : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← witnessRotMatrix_norm_mul x, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, y, mul_pow]
    have hlam_sq : witnessLam i ^ 2 ≤ 1 := by
      have hb := witnessLam_bounds i
      nlinarith
    exact mul_le_of_le_one_left (sq_nonneg _) hlam_sq
  have hsq : ‖witnessMatrixH.toEuclideanLin x‖ ^ 2 ≤ (4 * ‖x‖) ^ 2 := by
    rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      witnessRotMatrix_transpose_norm_mul, mul_pow]
    linarith
  nlinarith [norm_nonneg (witnessMatrixH.toEuclideanLin x), norm_nonneg x]

private lemma norm_sub_smul_witnessMatrixH_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 4)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x - a • witnessMatrixH.toEuclideanLin x‖ ≤ ‖x‖ := by
  have hsq : ‖x - a • witnessMatrixH.toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ha0, mul_pow]
    have h1 : 2 * ‖x‖ ^ 2 ≤ ⟪x, witnessMatrixH.toEuclideanLin x⟫_ℝ :=
      two_mul_norm_sq_le_inner_witnessMatrixH x
    have h2 : ‖witnessMatrixH.toEuclideanLin x‖ ^ 2 ≤ 16 * ‖x‖ ^ 2 := by
      have hn := norm_witnessMatrixH_mul_le x
      nlinarith [norm_nonneg (witnessMatrixH.toEuclideanLin x), norm_nonneg x]
    have hmul1 : 2 * a * (2 * ‖x‖ ^ 2) ≤ 2 * a * ⟪x, witnessMatrixH.toEuclideanLin x⟫_ℝ :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hmul2 : a ^ 2 * ‖witnessMatrixH.toEuclideanLin x‖ ^ 2 ≤ a ^ 2 * (16 * ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg a)
    have hquad : 4 * a * (1 - 4 * a) * ‖x‖ ^ 2 ≥ 0 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha0) (by linarith)) (sq_nonneg ‖x‖)
    linarith
  nlinarith [norm_nonneg (x - a • witnessMatrixH.toEuclideanLin x), norm_nonneg x]

private lemma witnessF_sub_witnessF_of_symm (x v : EuclideanSpace ℝ (Fin 2)) :
    witnessF (x + v) - witnessF (x - v) = 2 * ⟪v, witnessMatrixH.toEuclideanLin x⟫_ℝ := by
  simp only [witnessF_def, map_add, map_sub, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right]
  have h1 : ⟪v, witnessMatrixH.toEuclideanLin x⟫_ℝ = ⟪x, witnessMatrixH.toEuclideanLin v⟫_ℝ :=
    (witnessMatrixH_inner_symm v x).trans (real_inner_comm _ _)
  have h2 : ⟪witnessMatrixH.toEuclideanLin x, v⟫_ℝ = ⟪v, witnessMatrixH.toEuclideanLin x⟫_ℝ :=
    real_inner_comm _ _
  have h3 : ⟪witnessMatrixH.toEuclideanLin v, x⟫_ℝ = ⟪x, witnessMatrixH.toEuclideanLin v⟫_ℝ :=
    real_inner_comm _ _
  linarith

private lemma spsaDetGradAvg_witnessF {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    spsaDetGradAvg witnessF c x = witnessMatrixH.toEuclideanLin x := by
  rw [spsaDetGradAvg_def]
  have hcongr : ∑ d ∈ signVectors 2,
        ((witnessF (x + c • WithLp.toLp 2 d) - witnessF (x - c • WithLp.toLp 2 d)) /
          (2 * c)) • (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin 2)) =
      ∑ d ∈ signVectors 2, ((witnessMatrixH.toEuclideanLin x).ofLp ⬝ᵥ d) •
        (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin 2)) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [witnessF_sub_witnessF_of_symm, real_inner_smul_left]
    have hdiv : 2 * (c * ⟪WithLp.toLp 2 d, witnessMatrixH.toEuclideanLin x⟫_ℝ) / (2 * c) =
        ⟪WithLp.toLp 2 d, witnessMatrixH.toEuclideanLin x⟫_ℝ := by
      field_simp [hc]
    rw [hdiv, PiLp.inner_apply]
    congr 1
  rw [hcongr, sum_signVectors_dot_smul, inv_smul_smul₀ (by positivity)]

/-! ### 2. Gain Bounds, Pointwise Bounds, Integrability, and Bias Vanishing -/

private lemma witnessC_le_one (k : ℕ) : witnessC k ≤ 1 := by
  by_cases hk : k = 0
  · simp [hk]
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    rw [witnessC_of_pos (Nat.one_le_iff_ne_zero.mpr hk)]
    exact (div_le_one (Real.rpow_pos_of_pos (by linarith) _)).mpr
      (Real.one_le_rpow hk1 (by norm_num))

private lemma witnessA_le_quarter (k : ℕ) : witnessA k ≤ 1 / 4 := by
  by_cases hk : k = 0
  · simp [hk]
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    rw [witnessA_of_pos (Nat.one_le_iff_ne_zero.mpr hk)]
    have hpow1 : (1 : ℝ) ≤ (k : ℝ) ^ (1 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
    exact div_le_self (by norm_num) hpow1

private lemma witnessA_div_witnessC_le (k : ℕ) : witnessA k / witnessC k ≤ 1 / 4 := by
  by_cases hk : k = 0
  · simp [hk]
  · have hpos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpos
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    rw [witnessA_of_pos hpos, witnessC_of_pos hpos]
    have hpow_le : (k : ℝ) ^ (3 / 8 : ℝ) ≤ (k : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
    have h1 : 0 < (k : ℝ) ^ (1 : ℝ) := Real.rpow_pos_of_pos hk_pos 1
    have h2 : 0 < (k : ℝ) ^ (3 / 8 : ℝ) := Real.rpow_pos_of_pos hk_pos (3 / 8)
    have hdiv : ((1 / 4 : ℝ) / (k : ℝ) ^ (1 : ℝ)) / ((1 : ℝ) / (k : ℝ) ^ (3 / 8 : ℝ)) =
        (1 / 4 : ℝ) * ((k : ℝ) ^ (3 / 8 : ℝ) / (k : ℝ) ^ (1 : ℝ)) := by
      field_simp [h1.ne', h2.ne']
    rw [hdiv]
    exact mul_le_of_le_one_right (by norm_num) ((div_le_one h1).mpr hpow_le)

private lemma witnessA_le_div_witnessC (k : ℕ) : witnessA k ≤ witnessA k / witnessC k :=
  le_div_self (witness_isSpsa1AGainSchedule.1 k).le (witness_isSpsa1AGainSchedule.2.1 k)
    (witnessC_le_one k)

private lemma norm_witnessGProcess_le (k : ℕ) (ω : WitnessOmega) :
    ‖witnessGProcess k ω‖ ≤ 8 * ‖witnessXHat k ω‖ + Real.sqrt 2 / witnessC k := by
  have hc_pos : 0 < witnessC k := witness_isSpsa1AGainSchedule.2.1 k
  have hxi := witnessXi_mem_and_norm k ω
  have hg_smul : witnessGProcess k ω =
      (((witnessF (witnessXHat k ω + witnessC k • witnessXi k ω) + witnessEpsPlus k ω) -
        (witnessF (witnessXHat k ω - witnessC k • witnessXi k ω) + witnessEpsMinus k ω)) /
          (2 * witnessC k)) • witnessXi k ω := by
    rw [witnessGProcess_def, witnessGHat_def]
    exact spsaGradEst_eq_smul _ _ _ (mem_signVectors_iff.mp hxi.1)
  have hnum : (witnessF (witnessXHat k ω + witnessC k • witnessXi k ω) + witnessEpsPlus k ω) -
      (witnessF (witnessXHat k ω - witnessC k • witnessXi k ω) + witnessEpsMinus k ω) =
      2 * witnessC k * ⟪witnessXi k ω, witnessMatrixH.toEuclideanLin (witnessXHat k ω)⟫_ℝ +
        (witnessEpsPlus k ω - witnessEpsMinus k ω) := by
    have hfd := witnessF_sub_witnessF_of_symm (witnessXHat k ω) (witnessC k • witnessXi k ω)
    rw [real_inner_smul_left] at hfd
    linarith
  have hcs : |⟪witnessXi k ω, witnessMatrixH.toEuclideanLin (witnessXHat k ω)⟫_ℝ| ≤
      Real.sqrt 2 * (4 * ‖witnessXHat k ω‖) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hxi.2]
    exact mul_le_mul_of_nonneg_left (norm_witnessMatrixH_mul_le _) (Real.sqrt_nonneg 2)
  have heps : |witnessEpsPlus k ω - witnessEpsMinus k ω| ≤ 2 := by
    have h1 := (witnessEps_abs_eq_one k ω).1
    have h2 := (witnessEps_abs_eq_one k ω).2
    exact (abs_sub _ _).trans (by linarith)
  have hdiv_le : |((witnessF (witnessXHat k ω + witnessC k • witnessXi k ω) +
          witnessEpsPlus k ω) -
        (witnessF (witnessXHat k ω - witnessC k • witnessXi k ω) +
          witnessEpsMinus k ω)) / (2 * witnessC k)| ≤
      Real.sqrt 2 * (4 * ‖witnessXHat k ω‖) + 1 / witnessC k := by
    rw [hnum, abs_div, abs_of_pos (by positivity : 0 < 2 * witnessC k)]
    have habs : |2 * witnessC k *
          ⟪witnessXi k ω, witnessMatrixH.toEuclideanLin (witnessXHat k ω)⟫_ℝ +
        (witnessEpsPlus k ω - witnessEpsMinus k ω)| ≤
        2 * witnessC k * (Real.sqrt 2 * (4 * ‖witnessXHat k ω‖)) + 2 := by
      refine (abs_add_le _ _).trans (add_le_add ?_ heps)
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * witnessC k)]
      exact mul_le_mul_of_nonneg_left hcs (by positivity)
    have hdiv2 := div_le_div_of_nonneg_right habs (by positivity : 0 ≤ 2 * witnessC k)
    refine hdiv2.trans_eq ?_
    field_simp [hc_pos.ne']
  rw [hg_smul, norm_smul, Real.norm_eq_abs, hxi.2]
  have hmul := mul_le_mul_of_nonneg_right hdiv_le (Real.sqrt_nonneg 2)
  refine hmul.trans_eq ?_
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc (Real.sqrt 2 * (4 * ‖witnessXHat k ω‖) + 1 / witnessC k) * Real.sqrt 2
      = 4 * (Real.sqrt 2 * Real.sqrt 2) * ‖witnessXHat k ω‖ + Real.sqrt 2 / witnessC k := by ring
    _ = 8 * ‖witnessXHat k ω‖ + Real.sqrt 2 / witnessC k := by rw [hsq2]; norm_num

private noncomputable def witnessNormBound : ℕ → ℝ
  | 0 => Real.sqrt 2
  | k + 1 => witnessNormBound k +
      witnessA k * (8 * witnessNormBound k + Real.sqrt 2 / witnessC k + Real.sqrt 2)

private lemma witnessNormBound_nonneg (k : ℕ) : 0 ≤ witnessNormBound k := by
  induction k with
  | zero => simp [witnessNormBound]
  | succ k ih =>
    have ha := (witness_isSpsa1AGainSchedule.1 k).le
    have hc := (witness_isSpsa1AGainSchedule.2.1 k).le
    dsimp only [witnessNormBound]; positivity

private lemma ae_norm_witnessXHat_le (k : ℕ) :
    ∀ᵐ ω ∂witnessP, ‖witnessXHat k ω‖ ≤ witnessNormBound k := by
  induction k with
  | zero =>
    refine ae_of_all _ fun ω ↦ ?_
    rw [witnessXHat_zero, witnessNormBound, EuclideanSpace.norm_eq]
    norm_num [Fin.sum_univ_two]
  | succ k ih =>
    filter_upwards [ih, (witness_xiHat_supp_and_cond k).1] with ω hx_le hxiHat
    have ha_nn := (witness_isSpsa1AGainSchedule.1 k).le
    have hrho : 1 ≤ 1 + spsa1ARhoK (witnessGProcess k ω) :=
      le_add_of_nonneg_right (spsa1ARhoK_nonneg _)
    have hinv_le : (1 + spsa1ARhoK (witnessGProcess k ω))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hrho
    have hinv_nn : 0 ≤ (1 + spsa1ARhoK (witnessGProcess k ω))⁻¹ :=
      inv_nonneg.mpr (by linarith)
    have hxiHat_norm : ‖witnessXiHat k ω‖ = Real.sqrt 2 :=
      norm_toLp_signVectors (d := (witnessXiHat k ω).ofLp) (mem_halfSpaceSigns_iff.mp hxiHat).1
    have hdir_le : ‖spsa1ADir (witnessGProcess k ω) (witnessXiHat k ω)‖ ≤
        8 * witnessNormBound k + Real.sqrt 2 / witnessC k + Real.sqrt 2 := by
      rw [spsa1ADir_def, norm_smul, Real.norm_of_nonneg hinv_nn]
      refine (mul_le_of_le_one_left (norm_nonneg _) hinv_le).trans ?_
      refine (norm_add_le _ _).trans ?_
      rw [hxiHat_norm]
      linarith [norm_witnessGProcess_le k ω]
    rw [witnessXHat_succ, spsa1AStep_eq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg ha_nn]
    exact add_le_add hx_le (mul_le_mul_of_nonneg_left hdir_le ha_nn)

private lemma witnessXHat_measurable (k : ℕ) : Measurable (witnessXHat k) :=
  ((witness_adapted.1 k).mono (witnessFiltration.le k)).measurable

private lemma witnessGProcess_measurable (k : ℕ) : Measurable (witnessGProcess k) :=
  ((witness_adapted.2.1 k).mono (witnessFiltration.le (k + 1))).measurable

private lemma witnessXiHat_measurable (k : ℕ) : Measurable (witnessXiHat k) :=
  ((witness_adapted.2.2.1 k).mono (witnessFiltration.le (k + 1))).measurable

private lemma witnessF_add_smul_xi_le (k : ℕ) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    (ω : WitnessOmega) :
    witnessF (witnessXHat k ω + (sgn * witnessC k) • witnessXi k ω) ≤
      8 * (1 + ‖witnessXHat k ω‖ ^ 2) := by
  have hnorm_xi := (witnessXi_mem_and_norm k ω).2
  have hc_abs : |sgn * witnessC k| ≤ 1 := by
    rw [abs_mul]
    have hs1 : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    rw [hs1, one_mul, abs_of_pos (witness_isSpsa1AGainSchedule.2.1 k)]
    exact witnessC_le_one k
  have hsum : ‖witnessXHat k ω + (sgn * witnessC k) • witnessXi k ω‖ ≤
      ‖witnessXHat k ω‖ + Real.sqrt 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, hnorm_xi]
    linarith [mul_le_mul_of_nonneg_right hc_abs (Real.sqrt_nonneg 2)]
  have hsq : ‖witnessXHat k ω + (sgn * witnessC k) • witnessXi k ω‖ ^ 2 ≤
      2 * ‖witnessXHat k ω‖ ^ 2 + 4 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hsum 2
    have h2 : (‖witnessXHat k ω‖ + Real.sqrt 2) ^ 2 ≤ 2 * ‖witnessXHat k ω‖ ^ 2 + 4 := by
      nlinarith [sq_nonneg (‖witnessXHat k ω‖ - Real.sqrt 2),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact h1.trans h2
  linarith [witnessF_le_two_mul_norm_sq (witnessXHat k ω + (sgn * witnessC k) • witnessXi k ω),
    sq_nonneg ‖witnessXHat k ω‖]

private lemma witnessF_signed_le_bound (k : ℕ) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    {ω : WitnessOmega} (hx : ‖witnessXHat k ω‖ ≤ witnessNormBound k) :
    witnessF (witnessXHat k ω + (sgn * witnessC k) • witnessXi k ω) ≤
      8 * (1 + witnessNormBound k ^ 2) := by
  have h1 := witnessF_add_smul_xi_le k sgn hsgn ω
  have hnb : ‖witnessXHat k ω‖ ^ 2 ≤ witnessNormBound k ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hx 2
  linarith

private lemma integrable_witnessF_signed_rpow3 (k : ℕ) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    Integrable (fun ω ↦ |witnessF (witnessXHat k ω + (sgn * witnessC k) • witnessXi k ω)| ^
      (2 + (1 : ℝ))) witnessP := by
  have hm : Measurable (fun ω ↦
      witnessF (witnessXHat k ω + (sgn * witnessC k) • witnessXi k ω)) :=
    witnessF_measurable.comp ((witnessXHat_measurable k).add
      ((witness_adapted.2.2.2.1 k).const_smul (sgn * witnessC k)))
  let C : ℝ := 512 * (1 + witnessNormBound k ^ 2) ^ 3
  refine Integrable.of_bound
    ((continuous_abs.measurable.comp hm).pow_const (2 + (1 : ℝ))).aestronglyMeasurable C ?_
  filter_upwards [ae_norm_witnessXHat_le k] with ω hx_le
  have hf_nn := witnessF_nonneg (witnessXHat k ω + (sgn * witnessC k) • witnessXi k ω)
  have hf_le : |witnessF (witnessXHat k ω + (sgn * witnessC k) • witnessXi k ω)| ≤
      8 * (1 + witnessNormBound k ^ 2) := by
    rw [abs_of_nonneg hf_nn]
    exact witnessF_signed_le_bound k sgn hsgn hx_le
  have hrpow : |witnessF (witnessXHat k ω + (sgn * witnessC k) • witnessXi k ω)| ^
      (2 + (1 : ℝ)) = |witnessF (witnessXHat k ω + (sgn * witnessC k) • witnessXi k ω)| ^ 3 := by
    rw [show (2 + (1 : ℝ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), hrpow]
  refine (pow_le_pow_left₀ (abs_nonneg _) hf_le 3).trans_eq ?_
  dsimp only [C]; ring

private lemma integrable_witnessF_plus_rpow3 (k : ℕ) :
    Integrable (fun ω ↦ |witnessF (witnessXHat k ω + witnessC k • witnessXi k ω)| ^
      (2 + (1 : ℝ))) witnessP := by
  simpa only [one_mul] using integrable_witnessF_signed_rpow3 k 1 (Or.inl rfl)

private lemma integrable_witnessF_minus_rpow3 (k : ℕ) :
    Integrable (fun ω ↦ |witnessF (witnessXHat k ω - witnessC k • witnessXi k ω)| ^
      (2 + (1 : ℝ))) witnessP := by
  simpa only [neg_mul, one_mul, neg_smul, ← sub_eq_add_neg] using
    integrable_witnessF_signed_rpow3 k (-1) (Or.inr rfl)

private lemma integrable_witnessF_signed (k : ℕ) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    Integrable (fun ω ↦ witnessF (witnessXHat k ω + (sgn * witnessC k) • witnessXi k ω))
      witnessP := by
  have hm : Measurable (fun ω ↦
      witnessF (witnessXHat k ω + (sgn * witnessC k) • witnessXi k ω)) :=
    witnessF_measurable.comp ((witnessXHat_measurable k).add
      ((witness_adapted.2.2.2.1 k).const_smul (sgn * witnessC k)))
  refine Integrable.of_bound hm.aestronglyMeasurable (8 * (1 + witnessNormBound k ^ 2)) ?_
  filter_upwards [ae_norm_witnessXHat_le k] with ω hx_le
  rw [Real.norm_of_nonneg (witnessF_nonneg _)]
  exact witnessF_signed_le_bound k sgn hsgn hx_le

private lemma integrable_witnessF_plus (k : ℕ) :
    Integrable (fun ω ↦ witnessF (witnessXHat k ω + witnessC k • witnessXi k ω)) witnessP := by
  simpa only [one_mul] using integrable_witnessF_signed k 1 (Or.inl rfl)

private lemma integrable_witnessF_minus (k : ℕ) :
    Integrable (fun ω ↦ witnessF (witnessXHat k ω - witnessC k • witnessXi k ω)) witnessP := by
  simpa only [neg_mul, one_mul, neg_smul, ← sub_eq_add_neg] using
    integrable_witnessF_signed k (-1) (Or.inr rfl)

private lemma integrable_witnessEpsPlus (k : ℕ) : Integrable (witnessEpsPlus k) witnessP :=
  Integrable.of_bound (witness_adapted.2.2.2.2.1 k).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, (witnessEps_abs_eq_one k ω).1])

private lemma integrable_witnessEpsMinus (k : ℕ) : Integrable (witnessEpsMinus k) witnessP :=
  Integrable.of_bound (witness_adapted.2.2.2.2.2 k).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, (witnessEps_abs_eq_one k ω).2])

private lemma integrable_witnessGProcess (k : ℕ) : Integrable (witnessGProcess k) witnessP :=
  integrable_spsaGradEst k (witnessGProcess_measurable k)
    (ae_of_all _ fun ω ↦ (witnessXi_mem_and_norm k ω).1)
    (integrable_witnessF_plus k) (integrable_witnessF_minus k)
    (integrable_witnessEpsPlus k) (integrable_witnessEpsMinus k)
    (fun ω ↦ (witnessGProcess_def k ω).trans (witnessGHat_def (witnessXHat k ω) k ω))

private lemma integrable_spsa1ADir_witness (k : ℕ) :
    Integrable (fun ω ↦ spsa1ADir (witnessGProcess k ω) (witnessXiHat k ω)) witnessP :=
  integrable_spsa1ADir k ((witness_adapted.2.1 k).mono (witnessFiltration.le (k + 1)))
    (integrable_witnessGProcess k)
    ((witness_adapted.2.2.1 k).mono (witnessFiltration.le (k + 1)))
    (witness_xiHat_supp_and_cond k).1

private lemma integrable_witnessXHat_norm_sq (k : ℕ) :
    Integrable (fun ω ↦ ‖witnessXHat k ω‖ ^ 2) witnessP :=
  Integrable.of_bound ((witnessXHat_measurable k).norm.pow_const 2).aestronglyMeasurable
    (witnessNormBound k ^ 2) (by
      filter_upwards [ae_norm_witnessXHat_le k] with ω hx_le
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hx_le 2)

private lemma integrable_one_add_norm_sq_cube (k : ℕ) :
    Integrable (fun ω ↦ (1 + ‖witnessXHat k ω‖ ^ 2) ^ 3) witnessP :=
  Integrable.of_bound
    ((((measurable_const.add ((witnessXHat_measurable k).norm.pow_const 2)).pow_const
      3)).aestronglyMeasurable) ((1 + witnessNormBound k ^ 2) ^ 3) (by
      filter_upwards [ae_norm_witnessXHat_le k] with ω hx_le
      have hnn : 0 ≤ 1 + ‖witnessXHat k ω‖ ^ 2 := by positivity
      rw [Real.norm_of_nonneg (pow_nonneg hnn 3)]
      exact pow_le_pow_left₀ hnn (by gcongr) 3)

private noncomputable def witnessAStep (k : ℕ) (ω : WitnessOmega) : EuclideanSpace ℝ (Fin 2) :=
  witnessXHat k ω - witnessA k • witnessMatrixH.toEuclideanLin (witnessXHat k ω)

private noncomputable def witnessBStep (k : ℕ) (ω : WitnessOmega) : EuclideanSpace ℝ (Fin 2) :=
  -(witnessA k) • spsaNoise witnessP witnessXHat witnessGProcess witnessXiHat k ω

private lemma witnessAStep_stronglyMeasurable (k : ℕ) :
    StronglyMeasurable[witnessFiltration k] (witnessAStep k) := by
  have hx := witness_adapted.1 k
  have hH : StronglyMeasurable[witnessFiltration k]
      (fun ω ↦ witnessMatrixH.toEuclideanLin (witnessXHat k ω)) :=
    witnessMatrixH.toEuclideanLin.toContinuousLinearMap.continuous.comp_stronglyMeasurable hx
  exact hx.sub (hH.const_smul (witnessA k))

private lemma witness_spsaBias_ae_zero (k : ℕ) :
    spsaBias witnessF witnessP witnessXHat witnessGProcess witnessXiHat k =ᵐ[witnessP] 0 := by
  have hbias := spsaBias_ae_eq_detGradAvg witnessF_measurable k (witness_adapted.1 k)
    (witnessGProcess_measurable k) (integrable_witnessGProcess k)
    (witness_adapted.2.2.2.1 k) (witness_xi_indep k) (witnessXi_law k)
    (integrable_witnessF_plus k) (integrable_witnessF_minus k)
    (integrable_witnessEpsPlus k) (integrable_witnessEpsMinus k)
    (witness_eps_condExp k).1
    (fun ω ↦ (witnessGProcess_def k ω).trans (witnessGHat_def (witnessXHat k ω) k ω))
    ((witness_adapted.2.2.1 k).mono (witnessFiltration.le (k + 1)))
    (witness_xiHat_supp_and_cond k).1 (witness_xiHat_supp_and_cond k).2
  filter_upwards [hbias] with ω hω
  rw [hω, spsaDetGradAvg_witnessF (witness_isSpsa1AGainSchedule.2.1 k).ne', witnessF_gradient,
    sub_self]
  rfl

private lemma witness_ae_xHat_succ_eq (k : ℕ) :
    witnessXHat (k + 1) =ᵐ[witnessP] fun ω ↦ witnessAStep k ω + witnessBStep k ω := by
  filter_upwards [witness_spsaBias_ae_zero k] with ω hbias
  rw [witnessXHat_succ, spsa1AStep_decomposition witnessF witnessP witnessA witnessXHat
    witnessGProcess witnessXiHat k ω, hbias, Pi.zero_apply, add_zero, witnessF_gradient]
  dsimp only [witnessAStep, witnessBStep]
  rw [smul_add, neg_smul]
  abel

private lemma witness_ae_norm_BStep_le (k : ℕ) :
    ∀ᵐ ω ∂witnessP,
      ‖witnessBStep k ω‖ ≤
        12 * witnessA k * ‖witnessXHat k ω‖ + 2 * Real.sqrt 2 * (witnessA k / witnessC k) ∧
      ‖witnessBStep k ω‖ ≤
        12 * (witnessA k / witnessC k) * ‖witnessXHat k ω‖ +
          2 * Real.sqrt 2 * (witnessA k / witnessC k) := by
  have hpair := (condExp_dir_given_xHat_eq_detGradAvg witnessF_measurable k (witness_adapted.1 k)
    (witnessGProcess_measurable k) (integrable_witnessGProcess k)
    (witness_adapted.2.2.2.1 k) (witness_xi_indep k) (witnessXi_law k)
    (integrable_witnessF_plus k) (integrable_witnessF_minus k)
    (integrable_witnessEpsPlus k) (integrable_witnessEpsMinus k)
    (witness_eps_condExp k).1
    (fun ω ↦ (witnessGProcess_def k ω).trans (witnessGHat_def (witnessXHat k ω) k ω))
    ((witness_adapted.2.2.1 k).mono (witnessFiltration.le (k + 1)))
    (witness_xiHat_supp_and_cond k).1 (witness_xiHat_supp_and_cond k).2).2
  filter_upwards [hpair, (witness_xiHat_supp_and_cond k).1] with ω hce hxiHat
  have hrho : 1 ≤ 1 + spsa1ARhoK (witnessGProcess k ω) :=
    le_add_of_nonneg_right (spsa1ARhoK_nonneg _)
  have hinv_le : (1 + spsa1ARhoK (witnessGProcess k ω))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hrho
  have hinv_nn : 0 ≤ (1 + spsa1ARhoK (witnessGProcess k ω))⁻¹ :=
    inv_nonneg.mpr (by linarith)
  have hxiHat_norm : ‖witnessXiHat k ω‖ = Real.sqrt 2 :=
    norm_toLp_signVectors (d := (witnessXiHat k ω).ofLp) (mem_halfSpaceSigns_iff.mp hxiHat).1
  have hdir_le : ‖spsa1ADir (witnessGProcess k ω) (witnessXiHat k ω)‖ ≤
      8 * ‖witnessXHat k ω‖ + Real.sqrt 2 / witnessC k + Real.sqrt 2 := by
    rw [spsa1ADir_def, norm_smul, Real.norm_of_nonneg hinv_nn]
    refine (mul_le_of_le_one_left (norm_nonneg _) hinv_le).trans ?_
    refine (norm_add_le _ _).trans ?_
    rw [hxiHat_norm]
    linarith [norm_witnessGProcess_le k ω]
  have hsqrt_le : Real.sqrt 2 ≤ Real.sqrt 2 / witnessC k :=
    le_div_self (Real.sqrt_nonneg 2) (witness_isSpsa1AGainSchedule.2.1 k) (witnessC_le_one k)
  have hce_eq : witnessP[fun ω' ↦ spsa1ADir (witnessGProcess k ω') (witnessXiHat k ω') |
      MeasurableSpace.comap (witnessXHat k) inferInstance] ω =
      witnessMatrixH.toEuclideanLin (witnessXHat k ω) := by
    rw [hce, spsaDetGradAvg_witnessF (witness_isSpsa1AGainSchedule.2.1 k).ne']
  have hnoise_le : ‖spsaNoise witnessP witnessXHat witnessGProcess witnessXiHat k ω‖ ≤
      12 * ‖witnessXHat k ω‖ + 2 * Real.sqrt 2 / witnessC k := by
    rw [spsaNoise_def]
    refine (norm_sub_le _ _).trans ?_
    rw [hce_eq]
    have h2div : Real.sqrt 2 / witnessC k + Real.sqrt 2 / witnessC k =
        2 * Real.sqrt 2 / witnessC k := by ring
    linarith [hdir_le, norm_witnessMatrixH_mul_le (witnessXHat k ω), hsqrt_le, h2div]
  have ha_nn := (witness_isSpsa1AGainSchedule.1 k).le
  have hB1 : ‖witnessBStep k ω‖ ≤
      12 * witnessA k * ‖witnessXHat k ω‖ + 2 * Real.sqrt 2 * (witnessA k / witnessC k) := by
    rw [witnessBStep, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ha_nn]
    calc witnessA k * ‖spsaNoise witnessP witnessXHat witnessGProcess witnessXiHat k ω‖
        ≤ witnessA k * (12 * ‖witnessXHat k ω‖ + 2 * Real.sqrt 2 / witnessC k) :=
          mul_le_mul_of_nonneg_left hnoise_le ha_nn
      _ = 12 * witnessA k * ‖witnessXHat k ω‖ + 2 * Real.sqrt 2 * (witnessA k / witnessC k) := by
          ring
  refine ⟨hB1, hB1.trans ?_⟩
  have hadiv := witnessA_le_div_witnessC k
  nlinarith [norm_nonneg (witnessXHat k ω)]

private lemma integrable_witnessBStep (k : ℕ) : Integrable (witnessBStep k) witnessP := by
  have hnoise_int : Integrable (spsaNoise witnessP witnessXHat witnessGProcess witnessXiHat k)
      witnessP := by
    change Integrable (fun ω ↦ spsa1ADir (witnessGProcess k ω) (witnessXiHat k ω) -
      witnessP[fun ω' ↦ spsa1ADir (witnessGProcess k ω') (witnessXiHat k ω') |
        MeasurableSpace.comap (witnessXHat k) inferInstance] ω) witnessP
    exact (integrable_spsa1ADir_witness k).sub integrable_condExp
  exact hnoise_int.smul (-(witnessA k))

private lemma condExp_and_integral_inner_BStep_zero (k : ℕ) {s : WitnessOmega → ℝ}
    (hs_sm : StronglyMeasurable[witnessFiltration k] s)
    (hs_bdd : ∃ Ms : ℝ, ∀ᵐ ω ∂witnessP, |s ω| ≤ Ms)
    {u : WitnessOmega → EuclideanSpace ℝ (Fin 2)}
    (hu_sm : StronglyMeasurable[witnessFiltration k] u)
    (hu_bdd : ∃ Mu : ℝ, ∀ᵐ ω ∂witnessP, ‖u ω‖ ≤ Mu) :
    Integrable (fun ω ↦ s ω * ⟪u ω, witnessBStep k ω⟫_ℝ) witnessP ∧
      witnessP[fun ω ↦ s ω * ⟪u ω, witnessBStep k ω⟫_ℝ | witnessFiltration k] =ᵐ[witnessP] 0 ∧
      ∫ ω, s ω * ⟪u ω, witnessBStep k ω⟫_ℝ ∂witnessP = 0 := by
  obtain ⟨Ms, hs_le⟩ := hs_bdd
  obtain ⟨Mu, hu_le⟩ := hu_bdd
  have hmd := isMartingaleDifference_spsaNoise witnessF_measurable witness_adapted.1
    witness_adapted.2.1 witness_adapted.2.2.2.1 witness_xi_indep witnessXi_law
    integrable_witnessF_plus integrable_witnessF_minus
    integrable_witnessEpsPlus integrable_witnessEpsMinus
    (fun m ↦ (witness_eps_condExp m).1)
    (fun m ω ↦ (witnessGProcess_def m ω).trans (witnessGHat_def (witnessXHat m ω) m ω))
    witness_adapted.2.2.1 (fun m ↦ (witness_xiHat_supp_and_cond m).1)
    (fun m ↦ (witness_xiHat_supp_and_cond m).2)
  have hB_ce_zero : witnessP[witnessBStep k | witnessFiltration k] =ᵐ[witnessP] 0 := by
    have hsm := condExp_smul (-(witnessA k))
      (spsaNoise witnessP witnessXHat witnessGProcess witnessXiHat k) (witnessFiltration k)
      (μ := witnessP)
    filter_upwards [hsm, (isMartingaleDifference_iff.mp hmd).2.2 k] with ω h1 h2
    change witnessP[-(witnessA k) • spsaNoise witnessP witnessXHat witnessGProcess witnessXiHat k |
      witnessFiltration k] ω = 0
    rw [h1]
    change -(witnessA k) • witnessP[spsaNoise witnessP witnessXHat witnessGProcess witnessXiHat k |
      witnessFiltration k] ω = 0
    rw [h2, Pi.zero_apply, smul_zero]
  have hB_meas : Measurable (witnessBStep k) :=
    ((isMartingaleDifference_iff.mp hmd).1 k |>.mono
      (witnessFiltration.le (k + 1))).measurable.const_smul (-(witnessA k))
  have hB_ae_bdd : ∀ᵐ ω ∂witnessP,
      ‖witnessBStep k ω‖ ≤ 12 * witnessA k * witnessNormBound k +
        2 * Real.sqrt 2 * (witnessA k / witnessC k) := by
    filter_upwards [ae_norm_witnessXHat_le k, witness_ae_norm_BStep_le k] with ω hx hB
    have ha_nn := (witness_isSpsa1AGainSchedule.1 k).le
    linarith [hB.1, mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 12 * witnessA k)]
  let MB : ℝ := 12 * witnessA k * witnessNormBound k +
    2 * Real.sqrt 2 * (witnessA k / witnessC k)
  have hcoord_term : ∀ i : Fin 2,
      Integrable (fun ω ↦ (s ω * u ω i) * witnessBStep k ω i) witnessP ∧
      witnessP[fun ω ↦ (s ω * u ω i) * witnessBStep k ω i | witnessFiltration k] =ᵐ[witnessP] 0 :=
    fun i ↦ by
      have hu_i_sm : StronglyMeasurable[witnessFiltration k] (fun ω ↦ u ω i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_stronglyMeasurable hu_sm
      have hsu_sm : StronglyMeasurable[witnessFiltration k] (fun ω ↦ s ω * u ω i) :=
        hs_sm.mul hu_i_sm
      have hBi_meas : Measurable (fun ω ↦ witnessBStep k ω i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hB_meas
      have hBi_int : Integrable (fun ω ↦ witnessBStep k ω i) witnessP :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap.integrable_comp
          (integrable_witnessBStep k)
      have hprod_int : Integrable (fun ω ↦ (s ω * u ω i) * witnessBStep k ω i) witnessP := by
        refine Integrable.of_bound
          (((hsu_sm.mono (witnessFiltration.le k)).measurable.mul
            hBi_meas).aestronglyMeasurable) (max 0 Ms * max 0 Mu * max 0 MB) ?_
        filter_upwards [hs_le, hu_le, hB_ae_bdd] with ω hsω huω hBω
        have hui : |u ω i| ≤ max 0 Mu :=
          (PiLp.norm_apply_le (u ω) i).trans (huω.trans (le_max_right _ _))
        have hBi : |witnessBStep k ω i| ≤ max 0 MB :=
          (PiLp.norm_apply_le (witnessBStep k ω) i).trans (hBω.trans (le_max_right _ _))
        have hs' : |s ω| ≤ max 0 Ms := hsω.trans (le_max_right _ _)
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul hs' hui (abs_nonneg _) (le_max_left _ _)) hBi
          (abs_nonneg _) (mul_nonneg (le_max_left _ _) (le_max_left _ _))
      have hp := condExp_mul_of_stronglyMeasurable_left hsu_sm hprod_int hBi_int
      have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap.comp_condExp_comm
        (integrable_witnessBStep k) (m := witnessFiltration k)
      refine ⟨hprod_int, ?_⟩
      filter_upwards [hp, hcomm, hB_ce_zero] with ω h1 h2 h3
      change witnessP[(fun ω' ↦ s ω' * u ω' i) * (fun ω' ↦ witnessBStep k ω' i) |
        witnessFiltration k] ω = 0
      rw [h1]
      have h2' : witnessP[fun ω' ↦ witnessBStep k ω' i | witnessFiltration k] ω =
          (witnessP[witnessBStep k | witnessFiltration k] ω) i := h2.symm
      change (s ω * u ω i) * witnessP[fun ω' ↦ witnessBStep k ω' i | witnessFiltration k] ω = 0
      rw [h2', h3, Pi.zero_apply, PiLp.zero_apply, mul_zero]
  have hsum_eq : (fun ω ↦ s ω * ⟪u ω, witnessBStep k ω⟫_ℝ) =
      (fun ω ↦ (s ω * u ω 0) * witnessBStep k ω 0) +
      (fun ω ↦ (s ω * u ω 1) * witnessBStep k ω 1) := funext fun ω ↦ by
    dsimp only [Pi.add_apply]
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hadd_int : Integrable (fun ω ↦ s ω * ⟪u ω, witnessBStep k ω⟫_ℝ) witnessP := by
    rw [hsum_eq]; exact (hcoord_term 0).1.add (hcoord_term 1).1
  have hce_zero : witnessP[fun ω ↦ s ω * ⟪u ω, witnessBStep k ω⟫_ℝ |
      witnessFiltration k] =ᵐ[witnessP] 0 := by
    have hadd := condExp_add (hcoord_term 0).1 (hcoord_term 1).1 (witnessFiltration k)
    filter_upwards [condExp_congr_ae (EventuallyEq.of_eq hsum_eq), hadd,
      (hcoord_term 0).2, (hcoord_term 1).2] with ω h1 h2 h3 h4
    rw [h1, h2]
    change witnessP[fun ω' ↦ (s ω' * u ω' 0) * witnessBStep k ω' 0 | witnessFiltration k] ω +
      witnessP[fun ω' ↦ (s ω' * u ω' 1) * witnessBStep k ω' 1 | witnessFiltration k] ω = 0
    rw [h3, h4, Pi.zero_apply, add_zero]
  refine ⟨hadd_int, hce_zero, ?_⟩
  rw [← integral_condExp (witnessFiltration.le k), integral_congr_ae hce_zero]
  simp only [Pi.zero_apply, integral_zero]

/-! ### 3. Boundedness (`IsBoundedAndVisitsBasinIO`) and Assumption 2' (`HasBoundedSpsaNoiseMoment`)
-/

private lemma exists_norm_le_of_norm_sq_tendsto {n : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {v : ℝ} (hx : Tendsto (fun k ↦ ‖x k‖ ^ 2) atTop (𝓝 v)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ k : ℕ, ‖x k‖ ≤ R := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx.eventually (gt_mem_nhds (lt_add_one v)))
  let R0 : ℝ := Real.sqrt (max 0 (v + 1))
  let M : ℝ := ((Finset.range (N + 1)).image (fun k ↦ ‖x k‖)).max'
    (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩)
  refine ⟨max R0 M, le_trans (Real.sqrt_nonneg _) (le_max_left R0 M), fun k ↦ ?_⟩
  by_cases hk : N ≤ k
  · have hsq : ‖x k‖ ^ 2 ≤ max 0 (v + 1) := (hN k hk).le.trans (le_max_right 0 (v + 1))
    have hR0 : ‖x k‖ ≤ R0 := by
      have hn : ‖x k‖ ^ 2 ≤ R0 ^ 2 := by
        simpa only [R0, Real.sq_sqrt (le_max_left 0 (v + 1))] using hsq
      nlinarith [norm_nonneg (x k), Real.sqrt_nonneg (max 0 (v + 1))]
    exact hR0.trans (le_max_left R0 M)
  · have hlt : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    exact (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hlt)).trans (le_max_right R0 M)

/-- Almost-sure boundedness and infinitely-often basin visits (`IsBoundedAndVisitsBasinIO`) for
`witnessXHat`. -/
theorem witness_isBoundedAndVisitsBasinIO :
    IsBoundedAndVisitsBasinIO witnessP witnessFlow 0 witnessXHat := by
  let V : ℕ → WitnessOmega → ℝ := fun k ω ↦ ‖witnessXHat k ω‖ ^ 2
  let β : ℕ → WitnessOmega → ℝ := fun k _ ↦ 288 * witnessA k ^ 2
  let D : ℕ → WitnessOmega → ℝ := fun _ _ ↦ 0
  let ξ : ℕ → WitnessOmega → ℝ := fun k _ ↦ 16 * (witnessA k / witnessC k) ^ 2
  have hRS : IsAlmostSupermartingale V β D ξ witnessFiltration witnessP := by
    refine isAlmostSupermartingale_iff.mpr ⟨fun k ↦ ?_, fun _ ↦ stronglyMeasurable_const,
      fun _ ↦ stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const,
      integrable_witnessXHat_norm_sq, fun _ ↦ ae_of_all _ fun _ ↦ sq_nonneg _,
      fun _ ↦ ae_of_all _ fun _ ↦ by positivity, fun _ ↦ ae_of_all _ fun _ ↦ le_rfl,
      fun _ ↦ ae_of_all _ fun _ ↦ by positivity, fun k ↦ ?_⟩
    · exact ((witness_adapted.1 k).norm).pow 2
    · have hu_bdd : ∃ Mu : ℝ, ∀ᵐ ω ∂witnessP, ‖witnessAStep k ω‖ ≤ Mu := by
        refine ⟨witnessNormBound k, ?_⟩
        filter_upwards [ae_norm_witnessXHat_le k] with ω hx
        exact (norm_sub_smul_witnessMatrixH_le (witness_isSpsa1AGainSchedule.1 k).le
          (witnessA_le_quarter k) _).trans hx
      obtain ⟨hcross_int, hcross_ce, _⟩ := condExp_and_integral_inner_BStep_zero k
        (s := fun _ ↦ (2 : ℝ)) stronglyMeasurable_const ⟨2, ae_of_all _ fun _ ↦ by norm_num⟩
        (witnessAStep_stronglyMeasurable k) hu_bdd
      have hA_sq_sm : StronglyMeasurable[witnessFiltration k]
          (fun ω ↦ ‖witnessAStep k ω‖ ^ 2) := (witnessAStep_stronglyMeasurable k).norm.pow 2
      have hA_sq_int : Integrable (fun ω ↦ ‖witnessAStep k ω‖ ^ 2) witnessP :=
        Integrable.of_bound
          ((hA_sq_sm.mono (witnessFiltration.le k)).measurable.aestronglyMeasurable)
          (witnessNormBound k ^ 2) (by
            filter_upwards [ae_norm_witnessXHat_le k] with ω hx
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have hA := norm_sub_smul_witnessMatrixH_le (witness_isSpsa1AGainSchedule.1 k).le
              (witnessA_le_quarter k) (witnessXHat k ω)
            exact pow_le_pow_left₀ (norm_nonneg _) (hA.trans hx) 2)
      have hMaj_int : Integrable (fun ω ↦ (1 + β k ω) * V k ω - D k ω + ξ k ω) witnessP :=
        (((integrable_witnessXHat_norm_sq k).const_mul (1 + 288 * witnessA k ^ 2)).sub
          (integrable_const (0 : ℝ))).add
          (integrable_const (16 * (witnessA k / witnessC k) ^ 2))
      have hRhs_int : Integrable (fun ω ↦ ‖witnessAStep k ω‖ ^ 2 +
          2 * ⟪witnessAStep k ω, witnessBStep k ω⟫_ℝ +
          (β k ω * V k ω + ξ k ω)) witnessP :=
        (hA_sq_int.add hcross_int).add
          (((integrable_witnessXHat_norm_sq k).const_mul (288 * witnessA k ^ 2)).add
            (integrable_const (16 * (witnessA k / witnessC k) ^ 2)))
      have hpt : V (k + 1) ≤ᵐ[witnessP] fun ω ↦ ‖witnessAStep k ω‖ ^ 2 +
          2 * ⟪witnessAStep k ω, witnessBStep k ω⟫_ℝ + (β k ω * V k ω + ξ k ω) := by
        filter_upwards [witness_ae_xHat_succ_eq k, witness_ae_norm_BStep_le k] with ω hsucc hB
        have hB_sq : ‖witnessBStep k ω‖ ^ 2 ≤ β k ω * V k ω + ξ k ω := by
          have ha_nn := (witness_isSpsa1AGainSchedule.1 k).le
          have hc_pos := witness_isSpsa1AGainSchedule.2.1 k
          have h1 := pow_le_pow_left₀ (norm_nonneg _) hB.1 2
          have h2 : (12 * witnessA k * ‖witnessXHat k ω‖ +
              2 * Real.sqrt 2 * (witnessA k / witnessC k)) ^ 2 ≤
              2 * (12 * witnessA k * ‖witnessXHat k ω‖) ^ 2 +
              2 * (2 * Real.sqrt 2 * (witnessA k / witnessC k)) ^ 2 := by
            nlinarith [sq_nonneg (12 * witnessA k * ‖witnessXHat k ω‖ -
              2 * Real.sqrt 2 * (witnessA k / witnessC k))]
          refine (h1.trans h2).trans_eq ?_
          have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          dsimp only [β, V, ξ]
          nlinarith [hsq2]
        dsimp only [V]
        rw [hsucc, norm_add_sq_real]
        linarith
      have hpair_int : Integrable (fun ω ↦ ‖witnessAStep k ω‖ ^ 2 +
          2 * ⟪witnessAStep k ω, witnessBStep k ω⟫_ℝ) witnessP := hA_sq_int.add hcross_int
      have hMaj2_int : Integrable (fun ω ↦ β k ω * V k ω + ξ k ω) witnessP :=
        ((integrable_witnessXHat_norm_sq k).const_mul (288 * witnessA k ^ 2)).add
          (integrable_const (16 * (witnessA k / witnessC k) ^ 2))
      have hce_mono := condExp_mono (m := witnessFiltration k)
        (integrable_witnessXHat_norm_sq (k + 1)) hRhs_int hpt
      have hce_add1 := condExp_add hpair_int hMaj2_int (witnessFiltration k)
      have hce_add2 := condExp_add hA_sq_int hcross_int (witnessFiltration k)
      have hself1 : witnessP[fun ω ↦ ‖witnessAStep k ω‖ ^ 2 | witnessFiltration k] =
          fun ω ↦ ‖witnessAStep k ω‖ ^ 2 :=
        condExp_of_stronglyMeasurable (witnessFiltration.le k) hA_sq_sm hA_sq_int
      have hMaj_sm : StronglyMeasurable[witnessFiltration k]
          (fun ω ↦ β k ω * V k ω + ξ k ω) :=
        (((witness_adapted.1 k).norm.pow 2).const_mul (288 * witnessA k ^ 2)).add
          stronglyMeasurable_const
      have hself2 : witnessP[fun ω ↦ β k ω * V k ω + ξ k ω | witnessFiltration k] =
          fun ω ↦ β k ω * V k ω + ξ k ω :=
        condExp_of_stronglyMeasurable (witnessFiltration.le k) hMaj_sm hMaj2_int
      filter_upwards [hce_mono, hce_add1, hce_add2, hcross_ce] with ω hm ha1 ha2 hc0
      have hle1 : witnessP[V (k + 1) | witnessFiltration k] ω ≤
          ‖witnessAStep k ω‖ ^ 2 + 0 + (β k ω * V k ω + ξ k ω) := by
        calc witnessP[V (k + 1) | witnessFiltration k] ω
            ≤ witnessP[fun ω ↦ ‖witnessAStep k ω‖ ^ 2 +
                2 * ⟪witnessAStep k ω, witnessBStep k ω⟫_ℝ + (β k ω * V k ω + ξ k ω) |
                witnessFiltration k] ω := hm
          _ = witnessP[fun ω ↦ ‖witnessAStep k ω‖ ^ 2 +
                2 * ⟪witnessAStep k ω, witnessBStep k ω⟫_ℝ | witnessFiltration k] ω +
              witnessP[fun ω ↦ β k ω * V k ω + ξ k ω | witnessFiltration k] ω := ha1
          _ = (witnessP[fun ω ↦ ‖witnessAStep k ω‖ ^ 2 | witnessFiltration k] ω +
                witnessP[fun ω ↦ 2 * ⟪witnessAStep k ω, witnessBStep k ω⟫_ℝ |
                  witnessFiltration k] ω) +
              witnessP[fun ω ↦ β k ω * V k ω + ξ k ω | witnessFiltration k] ω :=
                congrArg (· + _) ha2
          _ = ‖witnessAStep k ω‖ ^ 2 + 0 + (β k ω * V k ω + ξ k ω) := by
                rw [hself1, hself2, hc0, Pi.zero_apply]
      have hA_le := pow_le_pow_left₀ (norm_nonneg _)
        (norm_sub_smul_witnessMatrixH_le (witness_isSpsa1AGainSchedule.1 k).le
          (witnessA_le_quarter k) (witnessXHat k ω)) 2
      dsimp only [V, D, witnessAStep] at hle1 ⊢
      linarith
  have hβ_sum : ∀ᵐ ω ∂witnessP, Summable (fun k ↦ β k ω) :=
    ae_of_all _ fun _ ↦ witness_isSpsa1AGainSchedule.summable_sq.mul_left 288
  have hξ_sum : ∀ᵐ ω ∂witnessP, Summable (fun k ↦ ξ k ω) :=
    ae_of_all _ fun _ ↦ witness_isSpsa1AGainSchedule.2.2.2.2.2.mul_left 16
  have hconv := (hRS.ae_summable_and_exists_tendsto hβ_sum hξ_sum).2
  filter_upwards [hconv] with ω ⟨v, _, hv⟩
  obtain ⟨R, hR_nn, hR⟩ := exists_norm_le_of_norm_sq_tendsto hv
  refine ⟨Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2)) |>.mpr
      ⟨R, fun x hx ↦ ?_⟩,
    Metric.closedBall 0 R, isCompact_closedBall 0 R, ?_, fun K ↦ ⟨K, le_rfl, ?_⟩⟩
  · rcases hx with ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]; exact hR k
  · rw [witness_basinOfAttraction]; exact Set.subset_univ _
  · rw [Metric.mem_closedBall, dist_zero_right]; exact hR K

/-- Uniform `(2 + 1)`-st moment bound on `witnessXHat` (`(1 + ‖x̂_k‖²)³`). -/
private lemma integral_one_add_norm_sq_cube_le (k : ℕ) :
    ∫ ω, (1 + ‖witnessXHat k ω‖ ^ 2) ^ 3 ∂witnessP ≤
      Real.exp (∑ m ∈ Finset.range k, 400000 * (witnessA m / witnessC m) ^ 2) * 27 := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Real.exp_zero, one_mul]
    have h0 : ∀ ω : WitnessOmega, (1 + ‖witnessXHat 0 ω‖ ^ 2) ^ 3 = 27 := fun ω ↦ by
      rw [witnessXHat_zero]
      have hnorm : ‖(WithLp.toLp 2 ![1, -1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq]; norm_num [Fin.sum_univ_two]
      rw [hnorm]; norm_num
    simp_rw [h0, integral_const, probReal_univ, one_smul]
    exact le_rfl
  | succ k ih =>
    let r : ℝ := witnessA k / witnessC k
    let w : WitnessOmega → ℝ := fun ω ↦ 1 + ‖witnessXHat k ω‖ ^ 2
    let u : WitnessOmega → ℝ := fun ω ↦ 1 + ‖witnessAStep k ω‖ ^ 2
    let t : WitnessOmega → ℝ := fun ω ↦ 2 * ⟪witnessAStep k ω, witnessBStep k ω⟫_ℝ
    let d : WitnessOmega → ℝ := fun ω ↦ ‖witnessBStep k ω‖ ^ 2
    have hu_sm : StronglyMeasurable[witnessFiltration k] (fun ω ↦ 3 * u ω ^ 2 * 2) :=
      (((witnessAStep_stronglyMeasurable k).norm.pow 2).const_add 1 |>.pow 2 |>.const_mul
        3).mul_const 2
    have hu_bdd : ∃ Ms : ℝ, ∀ᵐ ω ∂witnessP, |3 * u ω ^ 2 * 2| ≤ Ms := by
      refine ⟨6 * (1 + witnessNormBound k ^ 2) ^ 2, ?_⟩
      filter_upwards [ae_norm_witnessXHat_le k] with ω hx
      have hA := norm_sub_smul_witnessMatrixH_le (witness_isSpsa1AGainSchedule.1 k).le
        (witnessA_le_quarter k) (witnessXHat k ω)
      have h1 : 0 ≤ u ω := by positivity
      have h2 : u ω ≤ 1 + witnessNormBound k ^ 2 := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) (hA.trans hx) 2
        dsimp only [u, witnessAStep]; linarith
      rw [abs_of_nonneg (by positivity)]
      nlinarith [pow_le_pow_left₀ h1 h2 2]
    have hAStep_bdd : ∃ Mu : ℝ, ∀ᵐ ω ∂witnessP, ‖witnessAStep k ω‖ ≤ Mu := by
      refine ⟨witnessNormBound k, ?_⟩
      filter_upwards [ae_norm_witnessXHat_le k] with ω hx
      exact (norm_sub_smul_witnessMatrixH_le (witness_isSpsa1AGainSchedule.1 k).le
        (witnessA_le_quarter k) _).trans hx
    obtain ⟨hcross_int, _, hcross_zero⟩ := condExp_and_integral_inner_BStep_zero k
      hu_sm hu_bdd (witnessAStep_stronglyMeasurable k) hAStep_bdd
    have hcross_eq : (fun ω ↦ 3 * u ω ^ 2 * t ω) =
        fun ω ↦ (3 * u ω ^ 2 * 2) * ⟪witnessAStep k ω, witnessBStep k ω⟫_ℝ := funext fun ω ↦ by
      dsimp only [t]; ring
    have hcross_int' : Integrable (fun ω ↦ 3 * u ω ^ 2 * t ω) witnessP := by
      rw [hcross_eq]; exact hcross_int
    have hcross_zero' : ∫ ω, 3 * u ω ^ 2 * t ω ∂witnessP = 0 := by
      rw [hcross_eq]; exact hcross_zero
    have hr_nn : 0 ≤ r := div_nonneg (witness_isSpsa1AGainSchedule.1 k).le
      (witness_isSpsa1AGainSchedule.2.1 k).le
    have hr_le : r ≤ 1 / 4 := witnessA_div_witnessC_le k
    have hr_sq : r ^ 2 ≤ 1 / 16 := by nlinarith
    have hpt : (fun ω ↦ (1 + ‖witnessXHat (k + 1) ω‖ ^ 2) ^ 3) ≤ᵐ[witnessP]
        fun ω ↦ w ω ^ 3 + 3 * u ω ^ 2 * t ω + 400000 * r ^ 2 * w ω ^ 3 := by
      filter_upwards [witness_ae_xHat_succ_eq k, witness_ae_norm_BStep_le k] with ω hsucc hB
      have hA_le := norm_sub_smul_witnessMatrixH_le (witness_isSpsa1AGainSchedule.1 k).le
        (witnessA_le_quarter k) (witnessXHat k ω)
      have hw_ge1 : 1 ≤ w ω := by dsimp only [w]; linarith [sq_nonneg ‖witnessXHat k ω‖]
      have hu_ge1 : 1 ≤ u ω := by dsimp only [u]; linarith [sq_nonneg ‖witnessAStep k ω‖]
      have hu_le_w : u ω ≤ w ω := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hA_le 2
        dsimp only [u, w, witnessAStep]; linarith
      have hd_le_r : d ω ≤ 288 * r ^ 2 * w ω := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hB.2 2
        have h2 : (12 * r * ‖witnessXHat k ω‖ + 2 * Real.sqrt 2 * r) ^ 2 ≤
            2 * (12 * r * ‖witnessXHat k ω‖) ^ 2 + 2 * (2 * Real.sqrt 2 * r) ^ 2 := by
          nlinarith [sq_nonneg (12 * r * ‖witnessXHat k ω‖ - 2 * Real.sqrt 2 * r)]
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        dsimp only [d, w]
        nlinarith [h1, h2, hsq2]
      have hd_le_18 : d ω ≤ 18 * w ω := by
        have : 288 * r ^ 2 * w ω ≤ 18 * w ω := by nlinarith [hw_ge1]
        linarith
      have ht_sq : t ω ^ 2 ≤ 1152 * r ^ 2 * w ω ^ 2 := by
        have hcs : ⟪witnessAStep k ω, witnessBStep k ω⟫_ℝ ^ 2 ≤
            ‖witnessAStep k ω‖ ^ 2 * ‖witnessBStep k ω‖ ^ 2 := by
          have ha := abs_real_inner_le_norm (witnessAStep k ω) (witnessBStep k ω)
          have hsq := pow_le_pow_left₀ (abs_nonneg _) ha 2
          rwa [sq_abs, mul_pow] at hsq
        have hA_sq_le : ‖witnessAStep k ω‖ ^ 2 ≤ w ω := by
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hA_le 2
          dsimp only [w]; linarith
        dsimp only [t]
        calc (2 * ⟪witnessAStep k ω, witnessBStep k ω⟫_ℝ) ^ 2
            = 4 * ⟪witnessAStep k ω, witnessBStep k ω⟫_ℝ ^ 2 := by ring
          _ ≤ 4 * (‖witnessAStep k ω‖ ^ 2 * d ω) := by
              dsimp only [d]; exact mul_le_mul_of_nonneg_left hcs (by norm_num)
          _ ≤ 4 * (w ω * (288 * r ^ 2 * w ω)) := by gcongr
          _ = 1152 * r ^ 2 * w ω ^ 2 := by ring
      have ht_abs : |t ω| ≤ 9 * w ω := by
        have ht81 : t ω ^ 2 ≤ (9 * w ω) ^ 2 := by nlinarith [sq_nonneg (w ω)]
        exact abs_le.mpr (abs_le_of_sq_le_sq' ht81 (by linarith))
      have htd_sq : (t ω + d ω) ^ 2 ≤ 12672 * r ^ 2 * w ω ^ 2 := by
        have h1 : (t ω + d ω) ^ 2 ≤ 2 * t ω ^ 2 + 2 * d ω ^ 2 := by
          nlinarith [sq_nonneg (t ω - d ω)]
        have hd_sq : d ω ^ 2 ≤ 5184 * r ^ 2 * w ω ^ 2 := by
          have hd_nn : 0 ≤ d ω := sq_nonneg _
          calc d ω ^ 2 = d ω * d ω := by ring
            _ ≤ (18 * w ω) * (288 * r ^ 2 * w ω) := mul_le_mul hd_le_18 hd_le_r hd_nn (by linarith)
            _ = 5184 * r ^ 2 * w ω ^ 2 := by ring
        linarith
      have htd_cube : (t ω + d ω) ^ 3 ≤ 342144 * r ^ 2 * w ω ^ 3 := by
        have habs_td : |t ω + d ω| ≤ 27 * w ω := by
          have hd_nn : 0 ≤ d ω := sq_nonneg _
          exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hd_nn]; linarith)
        have hle_abs : (t ω + d ω) ^ 3 ≤ |t ω + d ω| * (t ω + d ω) ^ 2 := by
          have : (t ω + d ω) ^ 3 = (t ω + d ω) * (t ω + d ω) ^ 2 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
        refine hle_abs.trans ?_
        calc |t ω + d ω| * (t ω + d ω) ^ 2
            ≤ (27 * w ω) * (12672 * r ^ 2 * w ω ^ 2) :=
              mul_le_mul habs_td htd_sq (sq_nonneg _) (by linarith)
          _ = 342144 * r ^ 2 * w ω ^ 3 := by ring
      have hterm1 : 3 * u ω ^ 2 * d ω ≤ 864 * r ^ 2 * w ω ^ 3 := by
        have hu2_le : u ω ^ 2 ≤ w ω ^ 2 := pow_le_pow_left₀ (by linarith) hu_le_w 2
        calc 3 * u ω ^ 2 * d ω ≤ 3 * w ω ^ 2 * (288 * r ^ 2 * w ω) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hu2_le (by norm_num)) hd_le_r
                (sq_nonneg _) (by positivity)
          _ = 864 * r ^ 2 * w ω ^ 3 := by ring
      have hterm2 : 3 * u ω * (t ω + d ω) ^ 2 ≤ 38016 * r ^ 2 * w ω ^ 3 := by
        calc 3 * u ω * (t ω + d ω) ^ 2 ≤ 3 * w ω * (12672 * r ^ 2 * w ω ^ 2) :=
              mul_le_mul (by linarith) htd_sq (sq_nonneg _) (by linarith)
          _ = 38016 * r ^ 2 * w ω ^ 3 := by ring
      have hu3 : u ω ^ 3 ≤ w ω ^ 3 := pow_le_pow_left₀ (by linarith) hu_le_w 3
      have hexp : 1 + ‖witnessXHat (k + 1) ω‖ ^ 2 = u ω + (t ω + d ω) := by
        rw [hsucc, norm_add_sq_real]
        dsimp only [u, t, d]; ring
      rw [hexp, show (u ω + (t ω + d ω)) ^ 3 = u ω ^ 3 + 3 * u ω ^ 2 * t ω +
          (3 * u ω ^ 2 * d ω + 3 * u ω * (t ω + d ω) ^ 2 + (t ω + d ω) ^ 3) by ring]
      have h381 : 381024 * r ^ 2 * w ω ^ 3 ≤ 400000 * r ^ 2 * w ω ^ 3 := by
        have hw3 : 0 ≤ r ^ 2 * w ω ^ 3 := by positivity
        linarith
      linarith
    have hw3_int : Integrable (fun ω ↦ w ω ^ 3) witnessP := integrable_one_add_norm_sq_cube k
    have hrem_int : Integrable (fun ω ↦ w ω ^ 3 + 3 * u ω ^ 2 * t ω + 400000 * r ^ 2 * w ω ^ 3)
        witnessP :=
      (hw3_int.add hcross_int').add (hw3_int.const_mul (400000 * r ^ 2))
    have hint_mono := integral_mono_ae (integrable_one_add_norm_sq_cube (k + 1)) hrem_int hpt
    have hint_rhs : ∫ ω, (w ω ^ 3 + 3 * u ω ^ 2 * t ω + 400000 * r ^ 2 * w ω ^ 3) ∂witnessP =
        (1 + 400000 * r ^ 2) * ∫ ω, w ω ^ 3 ∂witnessP := by
      have ha1 := integral_add (hw3_int.add hcross_int') (hw3_int.const_mul (400000 * r ^ 2))
      have ha2 := integral_add hw3_int hcross_int'
      have hm := integral_const_mul (400000 * r ^ 2) (fun ω ↦ w ω ^ 3) (μ := witnessP)
      dsimp only [Pi.add_apply] at ha1 ha2
      rw [ha1, ha2, hcross_zero', add_zero, hm]
      ring
    have hexp_le : 1 + 400000 * r ^ 2 ≤ Real.exp (400000 * r ^ 2) := by
      linarith [Real.add_one_le_exp (400000 * r ^ 2)]
    have hw_nn : 0 ≤ ∫ ω, w ω ^ 3 ∂witnessP :=
      integral_nonneg fun ω ↦ pow_nonneg (by dsimp only [w]; positivity) 3
    calc ∫ ω, (1 + ‖witnessXHat (k + 1) ω‖ ^ 2) ^ 3 ∂witnessP
        ≤ (1 + 400000 * r ^ 2) * ∫ ω, w ω ^ 3 ∂witnessP := hint_mono.trans_eq hint_rhs
      _ ≤ Real.exp (400000 * r ^ 2) *
            (Real.exp (∑ m ∈ Finset.range k, 400000 * (witnessA m / witnessC m) ^ 2) * 27) :=
          mul_le_mul hexp_le ih hw_nn (Real.exp_pos _).le
      _ = Real.exp (∑ m ∈ Finset.range (k + 1), 400000 * (witnessA m / witnessC m) ^ 2) * 27 := by
          rw [Finset.sum_range_succ, Real.exp_add]
          dsimp only [r]; ring

/-- Assumption 2' for the joint witness model (`δ = 1`, uniform cubic moment).
-/
theorem witness_hasBoundedSpsaNoiseMoment :
    HasBoundedSpsaNoiseMoment witnessP witnessF witnessC witnessXHat witnessXi
      witnessEpsPlus witnessEpsMinus := by
  have hsum_r : Summable (fun m : ℕ ↦ 400000 * (witnessA m / witnessC m) ^ 2) :=
    witness_isSpsa1AGainSchedule.2.2.2.2.2.mul_left 400000
  let B : ℝ := Real.exp (∑' m : ℕ, 400000 * (witnessA m / witnessC m) ^ 2) * 27
  refine ⟨1, one_pos, 1, one_pos, 512 * B, by positivity, fun k ↦ ?_⟩
  have h_eps_int : ∀ (f : WitnessOmega → ℝ), Measurable f → (∀ ω, |f ω| = 1) →
      Integrable (fun ω ↦ |f ω| ^ (2 + (1 : ℝ))) witnessP ∧
      ∫ ω, |f ω| ^ (2 + (1 : ℝ)) ∂witnessP ≤ 1 := fun f hm hf1 ↦ by
    have heq : (fun ω ↦ |f ω| ^ (2 + (1 : ℝ))) = fun _ ↦ (1 : ℝ) := funext fun ω ↦ by
      rw [hf1 ω, Real.one_rpow]
    refine ⟨?_, ?_⟩
    · rw [heq]; exact integrable_const 1
    · rw [heq, integral_const, probReal_univ, one_smul]
  have hp_eps := h_eps_int (witnessEpsPlus k) (witness_adapted.2.2.2.2.1 k)
    (fun ω ↦ (witnessEps_abs_eq_one k ω).1)
  have hm_eps := h_eps_int (witnessEpsMinus k) (witness_adapted.2.2.2.2.2 k)
    (fun ω ↦ (witnessEps_abs_eq_one k ω).2)
  have hf_bound : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      ∫ ω, |witnessF (witnessXHat k ω + (sgn * witnessC k) • witnessXi k ω)| ^ (2 + (1 : ℝ))
        ∂witnessP ≤ 512 * B := fun sgn hsgn ↦ by
    have hpt : (fun ω ↦ |witnessF (witnessXHat k ω + (sgn * witnessC k) • witnessXi k ω)| ^
          (2 + (1 : ℝ))) ≤ᵐ[witnessP]
        fun ω ↦ 512 * (1 + ‖witnessXHat k ω‖ ^ 2) ^ 3 := by
      refine ae_of_all _ fun ω ↦ ?_
      dsimp only
      have hf_nn := witnessF_nonneg (witnessXHat k ω + (sgn * witnessC k) • witnessXi k ω)
      have hf_le : |witnessF (witnessXHat k ω + (sgn * witnessC k) • witnessXi k ω)| ≤
          8 * (1 + ‖witnessXHat k ω‖ ^ 2) := by
        rw [abs_of_nonneg hf_nn]
        exact witnessF_add_smul_xi_le k sgn hsgn ω
      rw [show (2 + (1 : ℝ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      refine (pow_le_pow_left₀ (abs_nonneg _) hf_le 3).trans_eq (by ring)
    have hcube_int : Integrable (fun ω ↦ 512 * (1 + ‖witnessXHat k ω‖ ^ 2) ^ 3) witnessP :=
      (integrable_one_add_norm_sq_cube k).const_mul 512
    have hrhs_int : Integrable (fun ω ↦ |witnessF (witnessXHat k ω +
        (sgn * witnessC k) • witnessXi k ω)| ^ (2 + (1 : ℝ))) witnessP := by
      rcases hsgn with rfl | rfl
      · simpa only [one_mul] using integrable_witnessF_plus_rpow3 k
      · simpa only [neg_mul, one_mul, neg_smul, ← sub_eq_add_neg] using
          integrable_witnessF_minus_rpow3 k
    have hsum_le : ∑ m ∈ Finset.range k, 400000 * (witnessA m / witnessC m) ^ 2 ≤
        ∑' m : ℕ, 400000 * (witnessA m / witnessC m) ^ 2 :=
      hsum_r.sum_le_tsum (Finset.range k) fun m _ ↦ by positivity
    have hB_le : ∫ ω, (1 + ‖witnessXHat k ω‖ ^ 2) ^ 3 ∂witnessP ≤ B :=
      (integral_one_add_norm_sq_cube_le k).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsum_le) (by norm_num))
    calc ∫ ω, |witnessF (witnessXHat k ω + (sgn * witnessC k) • witnessXi k ω)| ^
            (2 + (1 : ℝ)) ∂witnessP
        ≤ ∫ ω, 512 * (1 + ‖witnessXHat k ω‖ ^ 2) ^ 3 ∂witnessP :=
          integral_mono_ae hrhs_int hcube_int hpt
      _ = 512 * ∫ ω, (1 + ‖witnessXHat k ω‖ ^ 2) ^ 3 ∂witnessP := integral_const_mul _ _
      _ ≤ 512 * B := mul_le_mul_of_nonneg_left hB_le (by norm_num)
  have hfp_le : ∫ ω, |witnessF (witnessXHat k ω + witnessC k • witnessXi k ω)| ^
      (2 + (1 : ℝ)) ∂witnessP ≤ 512 * B := by
    simpa only [one_mul] using hf_bound 1 (Or.inl rfl)
  have hfm_le : ∫ ω, |witnessF (witnessXHat k ω - witnessC k • witnessXi k ω)| ^
      (2 + (1 : ℝ)) ∂witnessP ≤ 512 * B := by
    simpa only [neg_mul, one_mul, neg_smul, ← sub_eq_add_neg] using hf_bound (-1) (Or.inr rfl)
  exact ⟨hp_eps.1, hm_eps.1, integrable_witnessF_plus_rpow3 k, integrable_witnessF_minus_rpow3 k,
    hp_eps.2, hm_eps.2, hfp_le, hfm_le⟩

/-! ### 4. Joint Non-Vacuity Theorem for Propositions 1 and 2 -/

/-- **Joint non-vacuity witness** simultaneously instantiating Proposition 1 (`spsa1A_tendsto_ae`,
almost-sure convergence `witnessXHat k ω → 0`) and Proposition 2 (`spsa1A_tendstoInDistribution`,
`k ^ (1 / 8) • witnessXHat k → 𝒩(0, Σ)`) on the nontrivial `2`-dimensional rotated quadratic model
with nonzero start `witnessXHat 0 ω ≠ 0`, nonzero noise variance `σ² = 2 > 0`, and nondegenerate
asymptotic covariance `spsaProp2Cov witnessRotMatrix witnessLam (1 / 4) 1 2 1 (3 / 8) ≠ 0`. -/
theorem spsa1A_prop1_prop2_joint_witness :
    (∀ᵐ ω ∂witnessP, Tendsto (fun k ↦ witnessXHat k ω) atTop (𝓝 0)) ∧
    TendstoInDistribution
      (fun (k : ℕ) ω ↦ (k : ℝ) ^ ((1 - 2 * (3 / 8 : ℝ)) / 2) • (witnessXHat k ω - 0))
      atTop id (fun _ ↦ witnessP)
      (multivariateGaussian
        (spsaProp2Mean witnessF 0 (1 / 4) 1 1 (3 / 8))
        (spsaProp2Cov witnessRotMatrix witnessLam (1 / 4) 1 2 1 (3 / 8))) ∧
    (∀ ω : WitnessOmega, witnessXHat 0 ω ≠ 0) ∧
    spsaProp2Mean witnessF 0 (1 / 4) 1 1 (3 / 8) = 0 ∧
    spsaProp2Cov witnessRotMatrix witnessLam (1 / 4) 1 2 1 (3 / 8) ≠ 0 := by
  have hmom := witness_hasBoundedSpsaNoiseMoment
  have hnoise : HasBoundedSpsaNoise witnessP witnessF witnessC witnessXHat witnessXi
      witnessEpsPlus witnessEpsMinus :=
    hmom.hasBoundedSpsaNoise witnessF_measurable witness_adapted.1 witness_adapted.2.2.2.1
      witness_adapted.2.2.2.2.1 witness_adapted.2.2.2.2.2
  have hc3 := witnessF_hasUniformThirdDeriv witnessP witnessXHat
  have hbasin := witness_isBoundedAndVisitsBasinIO
  have hprop1 : ∀ᵐ ω ∂witnessP, Tendsto (fun k ↦ witnessXHat k ω) atTop (𝓝 0) :=
    spsa1A_tendsto_ae witnessF_measurable witness_adapted.1 witness_adapted.2.1
      witness_adapted.2.2.2.1 witness_xi_indep witnessXi_law witness_adapted.2.2.2.2.1
      witness_adapted.2.2.2.2.2 (fun k ↦ (witness_eps_condExp k).1)
      (fun k ω ↦ (witnessGProcess_def k ω).trans (witnessGHat_def (witnessXHat k ω) k ω))
      witness_adapted.2.2.1
      (fun k ↦ (witness_xiHat_supp_and_cond k).1) (fun k ↦ (witness_xiHat_supp_and_cond k).2)
      (fun k ↦ ae_of_all _ fun ω ↦ witnessXHat_succ k ω)
      witness_isSpsa1AGainSchedule hnoise hc3 witness_isAsymptoticallyStable hbasin
  have hσ_lim : ∀ᵐ ω ∂witnessP, Tendsto (fun k ↦
      witnessP[fun ω' ↦ (witnessEpsPlus k ω' - witnessEpsMinus k ω') ^ 2 |
        witnessFiltration k] ω) atTop (𝓝 (2 : ℝ)) := by
    filter_upwards [ae_all_iff.mpr fun k ↦ (witness_eps_condExp k).2.1] with ω hω
    exact tendsto_const_nhds.congr fun k ↦ (hω k).symm
  have hlam : ∀ i : Fin 2, spsaBetaPlus 1 (3 / 8) < 2 * witnessLam i := fun i ↦ by
    rw [spsaBetaPlus_one]
    by_cases hi : i = 0
    · subst hi; rw [witnessLam_zero]; norm_num
    · have hi1 : i = 1 := Fin.ext (by omega)
      subst hi1; rw [witnessLam_one]; norm_num
  have hprop2 := spsa1A_tendstoInDistribution witnessF_measurable (a₀ := 1 / 4) (c₀ := 1)
    (α := 1) (γ := 3 / 8) (σSq := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ hk ↦ witnessA_of_pos hk) (fun _ hk ↦ witnessC_of_pos hk) (by norm_num)
    witness_adapted.1 witness_adapted.2.1 witness_adapted.2.2.2.1 witness_xi_indep witnessXi_law
    witness_adapted.2.2.2.2.1 witness_adapted.2.2.2.2.2 (fun k ↦ (witness_eps_condExp k).1)
    (fun k ω ↦ (witnessGProcess_def k ω).trans (witnessGHat_def (witnessXHat k ω) k ω))
    witness_adapted.2.2.1
    (fun k ↦ (witness_xiHat_supp_and_cond k).1) (fun k ↦ (witness_xiHat_supp_and_cond k).2)
    (fun k ↦ ae_of_all _ fun ω ↦ witnessXHat_succ k ω)
    witness_isSpsa1AGainSchedule hmom hc3 witness_isAsymptoticallyStable hbasin
    hσ_lim witness_hasEquicontinuousCondVar witnessRotMatrix_orth.1 witnessF_hessian_diag hlam
  have hx0 : ∀ ω : WitnessOmega, witnessXHat 0 ω ≠ 0 := fun ω h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    rw [witnessXHat_zero] at h0
    norm_num at h0
  have hmean0 : spsaProp2Mean witnessF 0 (1 / 4) 1 1 (3 / 8) = 0 := by
    rw [spsaProp2Mean_def, ite_eq_left (by norm_num : 3 * (3 / 8 : ℝ) - 1 / 2 > 0)]
  have hcov_ne : spsaProp2Cov witnessRotMatrix witnessLam (1 / 4) 1 2 1 (3 / 8) ≠ 0 := by
    intro hzero
    have hconj : witnessRotMatrix *
        spsaProp2Cov witnessRotMatrix witnessLam (1 / 4) 1 2 1 (3 / 8) *
        witnessRotMatrixᵀ = 0 := by
      rw [hzero, Matrix.mul_zero, Matrix.zero_mul]
    rw [spsaProp2Cov_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, witnessRotMatrix_orth.1,
      Matrix.one_mul, Matrix.mul_assoc, witnessRotMatrix_orth.1, Matrix.mul_one] at hconj
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hconj
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq, spsaBetaPlus_one,
      Matrix.zero_apply] at h00
    rw [witnessLam_zero] at h00
    norm_num at h00
  exact ⟨hprop1, hprop2, hx0, hmean0, hcov_ne⟩

end Papers.arxiv_2203_03075
