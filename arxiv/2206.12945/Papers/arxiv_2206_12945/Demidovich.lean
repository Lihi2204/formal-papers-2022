/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Vrabel, "A novel criterion for
   global incremental stability of dynamical systems", arXiv:2206.12945 (v1),
   https://arxiv.org/abs/2206.12945, DOI: https://doi.org/10.1016/j.cnsns.2022.106700. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12945.MainTheorem

/-!
# Demidovich's Criterion, Weighted Logarithmic Norms, and Non-Inner-Product Generality

This module formalizes Demidovich's symmetric weighted Jacobian matrix criterion for uniform
exponential trajectory convergence, proves its exact equivalence with uniform negativity of the
weighted $P$-logarithmic norm, derives weighted $P$-norm and Euclidean contraction bounds as well
as convergence of all trajectories to the origin for non-equilibrium perturbations from the general
Banach-space logarithmic-norm theory, and establishes strict generality beyond inner-product norms
via the $\ell^\infty$ parallelogram obstruction and an explicit planar linear counterexample to the
unweighted Euclidean criterion.

## Main declarations

- **Demidovich symmetrized weighted Jacobian matrix**:
  - `Papers.arxiv_2206_12945.demidovichMatrix`,
    `Papers.arxiv_2206_12945.demidovichMatrix_def`,
    `Papers.arxiv_2206_12945.demidovichMatrix_apply`,
    `Papers.arxiv_2206_12945.isSymm_demidovichMatrix`,
    `Papers.arxiv_2206_12945.dotProduct_demidovichMatrix_mulVec`.
- **Equivalence with weighted logarithmic-norm negativity**:
  - `Papers.arxiv_2206_12945.isGreatest_demidovichMatrix_rayleigh_weightedLogNorm`,
    `Papers.arxiv_2206_12945.weightedLogNorm_jacobianMatrix_le_iff_demidovichMatrix_le`,
    `Papers.arxiv_2206_12945.exists_pos_qNormSq_bounds`,
    `Papers.arxiv_2206_12945.exists_demidovichMatrix_neg_def_on_iff_weightedLogNorm_le`,
    `Papers.arxiv_2206_12945.exists_demidovichMatrix_neg_def_iff_weightedLogNorm_le`,
    `Papers.arxiv_2206_12945.exists_demidovichMatrix_neg_def_Ici_iff_weightedLogNorm_le`.
- **Weighted $P$-norm contraction, Demidovich's Euclidean contraction bound, and attraction of
  `0`**:
  - `Papers.arxiv_2206_12945.sqrtWeightedEquiv`,
    `Papers.arxiv_2206_12945.sqrtWeightedEquiv_def`,
    `Papers.arxiv_2206_12945.sqrtWeightedEquiv_apply`,
    `Papers.arxiv_2206_12945.sqrtWeightedEquiv_symm_apply`,
    `Papers.arxiv_2206_12945.coe_sqrtWeightedEquiv`,
    `Papers.arxiv_2206_12945.coe_sqrtWeightedEquiv_symm`,
    `Papers.arxiv_2206_12945.norm_sqrtWeightedEquiv_apply`,
    `Papers.arxiv_2206_12945.norm_sqrtWeightedEquiv_toLp`,
    `Papers.arxiv_2206_12945.spatialJacobian_conj_sqrtWeightedEquiv`,
    `Papers.arxiv_2206_12945.logNorm_spatialJacobian_conj_sqrtWeightedEquiv`.
  - `Papers.arxiv_2206_12945.qNorm_sub_le_exp_of_weightedLogNorm_le`,
    `Papers.arxiv_2206_12945.euclidean_exp_decay_and_gis_of_demidovichMatrix_neg_def`,
    `Papers.arxiv_2206_12945.euclidean_exp_decay_and_gis_of_demidovichMatrix_neg_def_univ`,
    `Papers.arxiv_2206_12945.tendsto_zero_of_weightedLogNorm_le`,
    `Papers.arxiv_2206_12945.tendsto_zero_of_demidovichMatrix_neg_def`.
- **Strict generality beyond inner-product norms**:
  - `Papers.arxiv_2206_12945.qNormSq_parallelogram`,
    `Papers.arxiv_2206_12945.not_exists_posDef_qNorm_eq_lp_top`.
  - `Papers.arxiv_2206_12945.demidovichGapMatrix`,
    `Papers.arxiv_2206_12945.demidovichGapMatrix_def`,
    `Papers.arxiv_2206_12945.demidovichGapMatrix_apply`,
    `Papers.arxiv_2206_12945.lpLogNorm_top_demidovichGapMatrix`,
    `Papers.arxiv_2206_12945.lpLogNorm_two_demidovichGapMatrix_pos`,
    `Papers.arxiv_2206_12945.weightedLogNorm_one_demidovichGapMatrix_pos`,
    `Papers.arxiv_2206_12945.lp_top_exp_decay_and_gis_demidovichGapMatrix`.
- **Unconditional non-degenerate witness**:
  - `Papers.arxiv_2206_12945.exists_demidovich_nonDiag_weighted_witness`.

## Source correspondence

Corresponds to Robert Vrabel, *A novel criterion for global incremental stability of dynamical
systems* (`arXiv:2206.12945v1`, `ms.tex`), Remark 1 and Equation (7):

- Equation (7): `Papers.arxiv_2206_12945.demidovichMatrix`,
  `Papers.arxiv_2206_12945.isSymm_demidovichMatrix`.
- Equivalence of Demidovich's condition with $\mu_P[J_x F(x, t)] \le -\alpha < 0$ and Rayleigh
  quotient identity in Remark 1:
  `Papers.arxiv_2206_12945.isGreatest_demidovichMatrix_rayleigh_weightedLogNorm`,
  `Papers.arxiv_2206_12945.weightedLogNorm_jacobianMatrix_le_iff_demidovichMatrix_le`,
  `Papers.arxiv_2206_12945.exists_pos_qNormSq_bounds`,
  `Papers.arxiv_2206_12945.exists_demidovichMatrix_neg_def_on_iff_weightedLogNorm_le`,
  `Papers.arxiv_2206_12945.exists_demidovichMatrix_neg_def_iff_weightedLogNorm_le`,
  `Papers.arxiv_2206_12945.exists_demidovichMatrix_neg_def_Ici_iff_weightedLogNorm_le`.
- Demidovich's Euclidean contraction estimate $|x(t) - x^*(t)|_I \le K e^{-\alpha(t - t_0)}
  |x(t_0) - x^*(t_0)|_I$, weighted $P$-norm contraction, and attraction of $0$ when
  $f(0, t) + \delta(t) \ne 0$ in Remark 1:
  `Papers.arxiv_2206_12945.sqrtWeightedEquiv`,
  `Papers.arxiv_2206_12945.qNorm_sub_le_exp_of_weightedLogNorm_le`,
  `Papers.arxiv_2206_12945.euclidean_exp_decay_and_gis_of_demidovichMatrix_neg_def`,
  `Papers.arxiv_2206_12945.euclidean_exp_decay_and_gis_of_demidovichMatrix_neg_def_univ`,
  `Papers.arxiv_2206_12945.tendsto_zero_of_weightedLogNorm_le`,
  `Papers.arxiv_2206_12945.tendsto_zero_of_demidovichMatrix_neg_def`,
  `Papers.arxiv_2206_12945.exists_demidovich_nonDiag_weighted_witness`.
- Strict strengthening beyond inner-product norms in Remark 1:
  `Papers.arxiv_2206_12945.qNormSq_parallelogram`,
  `Papers.arxiv_2206_12945.not_exists_posDef_qNorm_eq_lp_top`,
  `Papers.arxiv_2206_12945.demidovichGapMatrix`,
  `Papers.arxiv_2206_12945.lpLogNorm_top_demidovichGapMatrix`,
  `Papers.arxiv_2206_12945.lpLogNorm_two_demidovichGapMatrix_pos`,
  `Papers.arxiv_2206_12945.weightedLogNorm_one_demidovichGapMatrix_pos`,
  `Papers.arxiv_2206_12945.lp_top_exp_decay_and_gis_demidovichGapMatrix`.
-/

public section

namespace Papers.arxiv_2206_12945

open Filter Set
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal Topology

/-! ### 1. Demidovich Symmetrized Weighted Jacobian Matrix -/

section DemidovichMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The **Demidovich symmetrized weighted Jacobian matrix**
`J(x, t) = (1 / 2) • (P * J_x F(x, t) + (J_x F(x, t))ᵀ * P)` associated with a weight matrix
`P : Matrix n n ℝ` and a time-dependent vector field `F : (n → ℝ) → ℝ → (n → ℝ)` at state `x` and
time `t`. -/
noncomputable def demidovichMatrix (P : Matrix n n ℝ) (F : (n → ℝ) → ℝ → (n → ℝ)) (x : n → ℝ)
    (t : ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (P * jacobianMatrix F x t + (jacobianMatrix F x t)ᵀ * P)

/-- Definitional unfolding of `Papers.arxiv_2206_12945.demidovichMatrix`. -/
theorem demidovichMatrix_def (P : Matrix n n ℝ) (F : (n → ℝ) → ℝ → (n → ℝ)) (x : n → ℝ)
    (t : ℝ) :
    demidovichMatrix P F x t =
      (1 / 2 : ℝ) • (P * jacobianMatrix F x t + (jacobianMatrix F x t)ᵀ * P) := by rfl

@[simp, grind =]
theorem demidovichMatrix_apply (P : Matrix n n ℝ) (F : (n → ℝ) → ℝ → (n → ℝ)) (x : n → ℝ)
    (t : ℝ) (i j : n) :
    demidovichMatrix P F x t i j =
      (1 / 2 : ℝ) * ((P * jacobianMatrix F x t) i j + ((jacobianMatrix F x t)ᵀ * P) i j) := by
  rw [demidovichMatrix_def, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]

/-- If the weight matrix `P` is symmetric, then `demidovichMatrix P F x t` is symmetric. -/
theorem isSymm_demidovichMatrix {P : Matrix n n ℝ} (hP : P.IsSymm)
    (F : (n → ℝ) → ℝ → (n → ℝ)) (x : n → ℝ) (t : ℝ) :
    (demidovichMatrix P F x t).IsSymm := by
  rw [Matrix.IsSymm, demidovichMatrix_def, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq, add_comm]

/-- Quadratic-form identity relating `demidovichMatrix P F x t` to the unscaled symmetrized
weighted Jacobian `P * J_x F(x, t) + (J_x F(x, t))ᵀ * P`. -/
theorem dotProduct_demidovichMatrix_mulVec (P : Matrix n n ℝ) (F : (n → ℝ) → ℝ → (n → ℝ))
    (x : n → ℝ) (t : ℝ) (v : n → ℝ) :
    dotProduct v (demidovichMatrix P F x t *ᵥ v) =
      (1 / 2 : ℝ) *
        dotProduct v ((P * jacobianMatrix F x t + (jacobianMatrix F x t)ᵀ * P) *ᵥ v) := by
  rw [demidovichMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

end DemidovichMatrix

/-! ### 2. Symmetric Square-Root Weighted Equivalence and Quadratic Norm Bounds -/

private lemma nontrivial_euclidean_local {n : Type*} [Nonempty n] :
    Nontrivial (EuclideanSpace ℝ n) := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  exact ⟨0, WithLp.toLp 2 (fun _ ↦ 1), fun h ↦
    zero_ne_one (congrArg (fun u : EuclideanSpace ℝ n ↦ u.ofLp i₀) h)⟩

section SqrtWeightedEquiv

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma sqrt_inv_mul_and_mul_inv {P : Matrix n n ℝ} (hP : P.PosDef) :
    IsUnit (CFC.sqrt P).det ∧
      CFC.sqrt P * (CFC.sqrt P)⁻¹ = 1 ∧ (CFC.sqrt P)⁻¹ * CFC.sqrt P = 1 := by
  have hH : (CFC.sqrt P).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have hT : (CFC.sqrt P)ᵀ = CFC.sqrt P := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH
  have hmul : (CFC.sqrt P)ᵀ * CFC.sqrt P = P := by
    rw [hT, CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
  have hdet : IsUnit (CFC.sqrt P).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hP.isUnit_of_eq_transpose_mul_self hmul.symm)
  exact ⟨hdet, Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet⟩

/-- The continuous linear equivalence on `EuclideanSpace ℝ n` induced by left multiplication by the
symmetric positive-definite square root `CFC.sqrt P` and its inverse `(CFC.sqrt P)⁻¹`. -/
noncomputable def sqrtWeightedEquiv {P : Matrix n n ℝ} (hP : P.PosDef) :
    EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n :=
  ContinuousLinearEquiv.equivOfInverse
    (Matrix.toLpCLM 2 (CFC.sqrt P))
    (Matrix.toLpCLM 2 (CFC.sqrt P)⁻¹)
    (fun u ↦ by
      have h := congrArg (fun T ↦ T u) (Matrix.toLpCLM_mul 2 (CFC.sqrt P)⁻¹ (CFC.sqrt P))
      simpa only [ContinuousLinearMap.comp_apply, (sqrt_inv_mul_and_mul_inv hP).2.2,
        Matrix.toLpCLM_one, one_apply_eq_self] using h.symm)
    (fun u ↦ by
      have h := congrArg (fun T ↦ T u) (Matrix.toLpCLM_mul 2 (CFC.sqrt P) (CFC.sqrt P)⁻¹)
      simpa only [ContinuousLinearMap.comp_apply, (sqrt_inv_mul_and_mul_inv hP).2.1,
        Matrix.toLpCLM_one, one_apply_eq_self] using h.symm)

/-- Definitional characterization of `Papers.arxiv_2206_12945.sqrtWeightedEquiv` via its
underlying continuous linear map `Matrix.toLpCLM 2 (CFC.sqrt P)`. -/
theorem sqrtWeightedEquiv_def {P : Matrix n n ℝ} (hP : P.PosDef) :
    (sqrtWeightedEquiv hP : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) =
      Matrix.toLpCLM 2 (CFC.sqrt P) := by rfl

@[simp, grind =]
theorem sqrtWeightedEquiv_apply {P : Matrix n n ℝ} (hP : P.PosDef) (u : EuclideanSpace ℝ n) :
    sqrtWeightedEquiv hP u = WithLp.toLp 2 (CFC.sqrt P *ᵥ u.ofLp) :=
  Matrix.toLpCLM_apply 2 (CFC.sqrt P) u

@[simp, grind =]
theorem sqrtWeightedEquiv_symm_apply {P : Matrix n n ℝ} (hP : P.PosDef)
    (u : EuclideanSpace ℝ n) :
    (sqrtWeightedEquiv hP).symm u = WithLp.toLp 2 ((CFC.sqrt P)⁻¹ *ᵥ u.ofLp) :=
  Matrix.toLpCLM_apply 2 (CFC.sqrt P)⁻¹ u

@[simp]
theorem coe_sqrtWeightedEquiv {P : Matrix n n ℝ} (hP : P.PosDef) :
    (sqrtWeightedEquiv hP : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) =
      Matrix.toLpCLM 2 (CFC.sqrt P) := by
  ext u i
  simp

@[simp]
theorem coe_sqrtWeightedEquiv_symm {P : Matrix n n ℝ} (hP : P.PosDef) :
    ((sqrtWeightedEquiv hP).symm : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) =
      Matrix.toLpCLM 2 (CFC.sqrt P)⁻¹ := by
  ext u i
  simp

/-- Isometric norm bridge: the Euclidean norm of `sqrtWeightedEquiv hP u` equals the weighted norm
`Matrix.qNorm P u.ofLp`. -/
theorem norm_sqrtWeightedEquiv_apply {P : Matrix n n ℝ} (hP : P.PosDef)
    (u : EuclideanSpace ℝ n) :
    ‖sqrtWeightedEquiv hP u‖ = Matrix.qNorm P u.ofLp := by
  rw [qNorm_eq_norm_toLpCLM_sqrt hP, sqrtWeightedEquiv_apply, Matrix.toLpCLM_apply]

/-- Isometric norm bridge on coordinate vectors: `‖sqrtWeightedEquiv hP (WithLp.toLp 2 v)‖` equals
`Matrix.qNorm P v`. -/
theorem norm_sqrtWeightedEquiv_toLp {P : Matrix n n ℝ} (hP : P.PosDef) (v : n → ℝ) :
    ‖sqrtWeightedEquiv hP (WithLp.toLp 2 v)‖ = Matrix.qNorm P v :=
  norm_sqrtWeightedEquiv_apply hP (WithLp.toLp 2 v)

/-- Conjugating the Euclidean spatial Jacobian of `F` by `sqrtWeightedEquiv hP` yields
`Matrix.toLpCLM 2 (CFC.sqrt P * jacobianMatrix F u.ofLp t * (CFC.sqrt P)⁻¹)`. -/
theorem spatialJacobian_conj_sqrtWeightedEquiv {P : Matrix n n ℝ} (hP : P.PosDef)
    {F : (n → ℝ) → ℝ → (n → ℝ)} {u : EuclideanSpace ℝ n} {t : ℝ}
    (hF : DifferentiableAt ℝ (fun y ↦ F y t) u.ofLp) :
    (sqrtWeightedEquiv hP : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) ∘L
        spatialJacobian (fun v s ↦ WithLp.toLp 2 (F v.ofLp s)) u t ∘L
        ((sqrtWeightedEquiv hP).symm : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) =
      Matrix.toLpCLM 2 (CFC.sqrt P * jacobianMatrix F u.ofLp t * (CFC.sqrt P)⁻¹) := by
  have hu : u = WithLp.toLp 2 u.ofLp := rfl
  rw [coe_sqrtWeightedEquiv, coe_sqrtWeightedEquiv_symm, hu,
    spatialJacobian_toLp_eq_toLpCLM_jacobianMatrix 2 hF, ← Matrix.toLpCLM_mul,
    ← Matrix.toLpCLM_mul, Matrix.mul_assoc]

end SqrtWeightedEquiv

/-! ### 3. Equivalence of the Demidovich Condition with Weighted Logarithmic-Norm Negativity -/

/-- **Two-sided quadratic norm comparison**: for `P.PosDef` on a nonempty finite index type, there
exist positive constants `c_min, c_max > 0` such that
`c_min * ‖WithLp.toLp 2 v‖ ^ 2 ≤ Matrix.qNormSq P v ≤ c_max * ‖WithLp.toLp 2 v‖ ^ 2` for every
`v : n → ℝ`. -/
theorem exists_pos_qNormSq_bounds {n : Type*} [Fintype n] [Nonempty n] {P : Matrix n n ℝ}
    (hP : P.PosDef) :
    ∃ c_min > (0 : ℝ), ∃ c_max > (0 : ℝ), ∀ v : n → ℝ,
      c_min * ‖WithLp.toLp 2 v‖ ^ 2 ≤ Matrix.qNormSq P v ∧
        Matrix.qNormSq P v ≤ c_max * ‖WithLp.toLp 2 v‖ ^ 2 := by
  classical
  have : Nontrivial (EuclideanSpace ℝ n) := nontrivial_euclidean_local
  let e := sqrtWeightedEquiv hP
  let T : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n := e
  let S : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n := e.symm
  have hcomp : S ∘L T = 1 := by ext u; simp [S, T]
  have h1 : (1 : ℝ) ≤ ‖S‖ * ‖T‖ := by
    calc (1 : ℝ) = ‖(1 : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)‖ :=
          ContinuousLinearMap.norm_id.symm
      _ = ‖S ∘L T‖ := by rw [hcomp]
      _ ≤ ‖S‖ * ‖T‖ := S.opNorm_comp_le T
  have hT_pos : 0 < ‖T‖ := by nlinarith [norm_nonneg S, norm_nonneg T]
  have hS_pos : 0 < ‖S‖ := by nlinarith [norm_nonneg S, norm_nonneg T]
  refine ⟨(‖S‖ ^ 2)⁻¹, inv_pos.mpr (sq_pos_of_pos hS_pos), ‖T‖ ^ 2, sq_pos_of_pos hT_pos,
    fun v ↦ ?_⟩
  let u : EuclideanSpace ℝ n := WithLp.toLp 2 v
  have hq : Matrix.qNorm P v = ‖T u‖ := (norm_sqrtWeightedEquiv_toLp hP v).symm
  have hupper : Matrix.qNormSq P v ≤ ‖T‖ ^ 2 * ‖u‖ ^ 2 := by
    rw [← Matrix.qNorm_sq hP.posSemidef, hq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm u) 2
  have hlower : (‖S‖ ^ 2)⁻¹ * ‖u‖ ^ 2 ≤ Matrix.qNormSq P v := by
    have hu_le : ‖u‖ ≤ ‖S‖ * ‖T u‖ := by
      have hSu : S (T u) = u := e.symm_apply_apply u
      simpa only [hSu] using S.le_opNorm (T u)
    have hsq : ‖u‖ ^ 2 ≤ ‖S‖ ^ 2 * Matrix.qNormSq P v := by
      rw [← Matrix.qNorm_sq hP.posSemidef, hq, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hu_le 2
    exact (inv_mul_le_iff₀ (sq_pos_of_pos hS_pos)).mpr hsq
  exact ⟨hlower, hupper⟩

section DemidovichEquivalence

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- On a nonempty finite index type, the operator logarithmic norm of the spatial Jacobian of `F`
conjugated by `sqrtWeightedEquiv hP` equals `weightedLogNorm P (jacobianMatrix F u.ofLp t)`. -/
theorem logNorm_spatialJacobian_conj_sqrtWeightedEquiv {P : Matrix n n ℝ} (hP : P.PosDef)
    {F : (n → ℝ) → ℝ → (n → ℝ)} {u : EuclideanSpace ℝ n} {t : ℝ}
    (hF : DifferentiableAt ℝ (fun y ↦ F y t) u.ofLp) :
    ((sqrtWeightedEquiv hP : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) ∘L
        spatialJacobian (fun v s ↦ WithLp.toLp 2 (F v.ofLp s)) u t ∘L
        ((sqrtWeightedEquiv hP).symm : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)).logNorm =
      weightedLogNorm P (jacobianMatrix F u.ofLp t) := by
  rw [spatialJacobian_conj_sqrtWeightedEquiv hP hF, ← Matrix.lpLogNorm_def,
    ← weightedLogNorm_eq_lpLogNorm_two_sqrtConj hP]

/-- **Rayleigh quotient characterization via `demidovichMatrix`**: for `P.PosDef` on a nonempty
finite index type, `weightedLogNorm P (jacobianMatrix F x t)` is the maximum of
`dotProduct v (demidovichMatrix P F x t *ᵥ v) / Matrix.qNormSq P v` over all nonzero `v : n → ℝ`. -/
theorem isGreatest_demidovichMatrix_rayleigh_weightedLogNorm {P : Matrix n n ℝ} (hP : P.PosDef)
    (F : (n → ℝ) → ℝ → (n → ℝ)) (x : n → ℝ) (t : ℝ) :
    IsGreatest
      {r : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧
        r = dotProduct v (demidovichMatrix P F x t *ᵥ v) / Matrix.qNormSq P v}
      (weightedLogNorm P (jacobianMatrix F x t)) := by
  have hset :
      {r : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧
        r = dotProduct v (demidovichMatrix P F x t *ᵥ v) / Matrix.qNormSq P v} =
      {r : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧
        r = dotProduct v ((P * jacobianMatrix F x t + (jacobianMatrix F x t)ᵀ * P) *ᵥ v) /
          (2 * Matrix.qNormSq P v)} := by
    ext r
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    rw [dotProduct_demidovichMatrix_mulVec]
    ring_nf
  rw [hset]
  exact isGreatest_symmQuad_div_two_qNormSq_weightedLogNorm hP (jacobianMatrix F x t)

/-- Pointwise equivalence between an upper bound `c` on `weightedLogNorm P (jacobianMatrix F x t)`
and the quadratic-form bound
`dotProduct v (demidovichMatrix P F x t *ᵥ v) ≤ c * Matrix.qNormSq P v` for all `v : n → ℝ`. -/
theorem weightedLogNorm_jacobianMatrix_le_iff_demidovichMatrix_le {P : Matrix n n ℝ}
    (hP : P.PosDef) (F : (n → ℝ) → ℝ → (n → ℝ)) (x : n → ℝ) (t c : ℝ) :
    weightedLogNorm P (jacobianMatrix F x t) ≤ c ↔
      ∀ v : n → ℝ, dotProduct v (demidovichMatrix P F x t *ᵥ v) ≤ c * Matrix.qNormSq P v := by
  rw [weightedLogNorm_le_iff_forall_symmQuad_le hP (jacobianMatrix F x t) c]
  refine forall_congr' fun v ↦ ?_
  rw [dotProduct_demidovichMatrix_mulVec]
  constructor <;> intro h <;> linarith

/-- **Domain-general equivalence of Demidovich's condition with weighted logarithmic-norm
negativity**: on any subset `S ⊆ ℝⁿ × ℝ`, uniform Euclidean negative definiteness of
`demidovichMatrix P F` on `S` is equivalent to a uniform negative upper bound on
`weightedLogNorm P (jacobianMatrix F p.1 p.2)` across `p ∈ S`. -/
theorem exists_demidovichMatrix_neg_def_on_iff_weightedLogNorm_le {P : Matrix n n ℝ}
    (hP : P.PosDef) (F : (n → ℝ) → ℝ → (n → ℝ)) (S : Set ((n → ℝ) × ℝ)) :
    (∃ γ > (0 : ℝ), ∀ p ∈ S, ∀ v : n → ℝ,
      dotProduct v (demidovichMatrix P F p.1 p.2 *ᵥ v) ≤ -γ * ‖WithLp.toLp 2 v‖ ^ 2) ↔
    (∃ α > (0 : ℝ), ∀ p ∈ S, weightedLogNorm P (jacobianMatrix F p.1 p.2) ≤ -α) := by
  obtain ⟨c_min, hc_min, c_max, hc_max, hbounds⟩ := exists_pos_qNormSq_bounds hP
  constructor
  · rintro ⟨γ, hγ, hquad⟩
    refine ⟨γ / c_max, div_pos hγ hc_max, fun p hp ↦ ?_⟩
    rw [weightedLogNorm_jacobianMatrix_le_iff_demidovichMatrix_le hP]
    intro v
    have h1 := hquad p hp v
    have h2 : (γ / c_max) * Matrix.qNormSq P v ≤ γ * ‖WithLp.toLp 2 v‖ ^ 2 := by
      calc (γ / c_max) * Matrix.qNormSq P v
        _ ≤ (γ / c_max) * (c_max * ‖WithLp.toLp 2 v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hbounds v).2 (div_pos hγ hc_max).le
        _ = γ * ‖WithLp.toLp 2 v‖ ^ 2 := by rw [← mul_assoc, div_mul_cancel₀ γ hc_max.ne']
    linarith
  · rintro ⟨α, hα, hlog⟩
    refine ⟨α * c_min, mul_pos hα hc_min, fun p hp v ↦ ?_⟩
    have h1 := (weightedLogNorm_jacobianMatrix_le_iff_demidovichMatrix_le hP F p.1 p.2 (-α)).mp
      (hlog p hp) v
    have h2 : (α * c_min) * ‖WithLp.toLp 2 v‖ ^ 2 ≤ α * Matrix.qNormSq P v := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hbounds v).1 hα.le
    linarith

/-- **Global equivalence on `ℝⁿ × ℝ`** between Demidovich's uniform negative-definiteness condition
and a uniform negative upper bound on `weightedLogNorm P (jacobianMatrix F x t)`. -/
theorem exists_demidovichMatrix_neg_def_iff_weightedLogNorm_le {P : Matrix n n ℝ}
    (hP : P.PosDef) (F : (n → ℝ) → ℝ → (n → ℝ)) :
    (∃ γ > (0 : ℝ), ∀ (x : n → ℝ) (t : ℝ) (v : n → ℝ),
      dotProduct v (demidovichMatrix P F x t *ᵥ v) ≤ -γ * ‖WithLp.toLp 2 v‖ ^ 2) ↔
    (∃ α > (0 : ℝ), ∀ (x : n → ℝ) (t : ℝ),
      weightedLogNorm P (jacobianMatrix F x t) ≤ -α) := by
  simpa only [Prod.forall, Set.mem_univ, forall_true_left] using
    exists_demidovichMatrix_neg_def_on_iff_weightedLogNorm_le hP F Set.univ

/-- **Forward-time equivalence on `ℝⁿ × [t₀, ∞)`** between Demidovich's uniform
negative-definiteness condition and a uniform negative upper bound on
`weightedLogNorm P (jacobianMatrix F x t)`. -/
theorem exists_demidovichMatrix_neg_def_Ici_iff_weightedLogNorm_le {P : Matrix n n ℝ}
    (hP : P.PosDef) (F : (n → ℝ) → ℝ → (n → ℝ)) (t₀ : ℝ) :
    (∃ γ > (0 : ℝ), ∀ x : n → ℝ, ∀ t ∈ Set.Ici t₀, ∀ v : n → ℝ,
      dotProduct v (demidovichMatrix P F x t *ᵥ v) ≤ -γ * ‖WithLp.toLp 2 v‖ ^ 2) ↔
    (∃ α > (0 : ℝ), ∀ x : n → ℝ, ∀ t ∈ Set.Ici t₀,
      weightedLogNorm P (jacobianMatrix F x t) ≤ -α) := by
  simpa only [Prod.forall, Set.mem_prod, Set.mem_univ, true_and] using
    exists_demidovichMatrix_neg_def_on_iff_weightedLogNorm_le hP F (Set.univ ×ˢ Set.Ici t₀)

end DemidovichEquivalence

/-! ### 4. Weighted $P$-Norm Contraction, Demidovich's Euclidean Bound, and Attraction of `0` -/

private noncomputable def coordToSqrtWeightedEquiv {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.PosDef) :
    (n → ℝ) ≃L[ℝ] EuclideanSpace ℝ n :=
  (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm.toContinuousLinearEquiv.trans (sqrtWeightedEquiv hP)

private lemma norm_coordToSqrtWeightedEquiv {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.PosDef) (v : n → ℝ) :
    ‖coordToSqrtWeightedEquiv hP v‖ = Matrix.qNorm P v :=
  norm_sqrtWeightedEquiv_toLp hP v

private lemma contDiff_toLp_field {n : Type*} [Fintype n] {f : (n → ℝ) → ℝ → (n → ℝ)} {t : ℝ}
    (hf : ContDiff ℝ 1 (fun y ↦ f y t)) :
    ContDiff ℝ 1 (fun u : EuclideanSpace ℝ n ↦ WithLp.toLp 2 (f u.ofLp t)) := by
  let toE : (n → ℝ) ≃L[ℝ] EuclideanSpace ℝ n :=
    (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm.toContinuousLinearEquiv
  exact (toE : (n → ℝ) →L[ℝ] EuclideanSpace ℝ n).contDiff.comp
    (hf.comp (toE.symm : EuclideanSpace ℝ n →L[ℝ] (n → ℝ)).contDiff)

section WeightedContractionAndDemidovich

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

private lemma conjugated_coord_field_hypotheses {P : Matrix n n ℝ} (hP : P.PosDef)
    {f : (n → ℝ) → ℝ → (n → ℝ)} {α : ℝ → ℝ} {t₀ : ℝ}
    (hf : ∀ t ∈ Set.Ici t₀, ContDiff ℝ 1 (fun y ↦ f y t))
    (hμ : ∀ y : n → ℝ, ∀ t ∈ Set.Ici t₀, weightedLogNorm P (jacobianMatrix f y t) ≤ -α t) :
    let e := coordToSqrtWeightedEquiv hP
    (∀ s ∈ Set.Ici t₀, ContDiff ℝ 1 (fun z : EuclideanSpace ℝ n ↦ e (f (e.symm z) s))) ∧
      ∀ z : EuclideanSpace ℝ n, ∀ s ∈ Set.Ici t₀,
        (spatialJacobian (fun w r ↦ e (f (e.symm w) r)) z s).logNorm ≤ -α s := by
  let e := coordToSqrtWeightedEquiv hP
  refine ⟨fun s hs ↦ (e : (n → ℝ) →L[ℝ] EuclideanSpace ℝ n).contDiff.comp
      ((hf s hs).comp (e.symm : EuclideanSpace ℝ n →L[ℝ] (n → ℝ)).contDiff),
    fun z s hs ↦ ?_⟩
  let u : EuclideanSpace ℝ n := (sqrtWeightedEquiv hP).symm z
  have hfun : (fun w : EuclideanSpace ℝ n ↦ e (f (e.symm w) s)) =
      fun w : EuclideanSpace ℝ n ↦
        sqrtWeightedEquiv hP (WithLp.toLp 2 (f ((sqrtWeightedEquiv hP).symm w).ofLp s)) := rfl
  have hdiff_lp : DifferentiableAt ℝ
      (fun v : EuclideanSpace ℝ n ↦ WithLp.toLp 2 (f v.ofLp s)) u :=
    (contDiff_toLp_field (hf s hs)).differentiable one_ne_zero u
  have hconj := spatialJacobian_conj_equiv (sqrtWeightedEquiv hP)
    (f := fun v r ↦ WithLp.toLp 2 (f v.ofLp r)) (y := z) (t := s) hdiff_lp
  change (spatialJacobian (fun w r ↦
      sqrtWeightedEquiv hP (WithLp.toLp 2 (f ((sqrtWeightedEquiv hP).symm w).ofLp r))) z s).logNorm
    ≤ -α s
  rw [hconj, logNorm_spatialJacobian_conj_sqrtWeightedEquiv hP
    ((hf s hs).differentiable one_ne_zero u.ofLp)]
  exact hμ u.ofLp s hs

/-- **Weighted $P$-norm exponential contraction of solution differences**: for `P.PosDef` on a
nonempty finite index type, if `y ↦ f y t` is `C¹` on `Set.Ici t₀`, `α` is continuous on
`Set.Ici t₀` with `α₀ ≤ α t`, and `weightedLogNorm P (jacobianMatrix f y t) ≤ -α t` for all `y` and
`t ∈ Set.Ici t₀`, then any two solutions `x`, `xStar` of `x'(t) = f(x(t), t) + δ(t)` satisfy
`Matrix.qNorm P (x t - xStar t) ≤ Real.exp (-α₀ * (t - t₀)) * Matrix.qNorm P (x t₀ - xStar t₀)` for
all `t ∈ Set.Ici t₀`. -/
theorem qNorm_sub_le_exp_of_weightedLogNorm_le {P : Matrix n n ℝ} (hP : P.PosDef)
    {f : (n → ℝ) → ℝ → (n → ℝ)} {δ : ℝ → n → ℝ} {α : ℝ → ℝ} {t₀ α₀ : ℝ}
    {x xStar : ℝ → n → ℝ} (hf : ∀ t ∈ Set.Ici t₀, ContDiff ℝ 1 (fun y ↦ f y t))
    (hα_cont : ContinuousOn α (Set.Ici t₀))
    (hμ : ∀ y : n → ℝ, ∀ t ∈ Set.Ici t₀, weightedLogNorm P (jacobianMatrix f y t) ≤ -α t)
    (hα_ge : ∀ t ∈ Set.Ici t₀, α₀ ≤ α t)
    (hx : IsPerturbedODESol f δ t₀ x) (hxStar : IsPerturbedODESol f δ t₀ xStar)
    {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    Matrix.qNorm P (x t - xStar t) ≤
      Real.exp (-α₀ * (t - t₀)) * Matrix.qNorm P (x t₀ - xStar t₀) := by
  let e := coordToSqrtWeightedEquiv hP
  obtain ⟨hfE, hμE⟩ := conjugated_coord_field_hypotheses hP hf hμ
  have hbound := norm_sub_le_exp_of_logNorm_le hfE hα_cont hμE hα_ge
    ((isPerturbedODESol_comp_equiv e f δ t₀ x).mp hx)
    ((isPerturbedODESol_comp_equiv e f δ t₀ xStar).mp hxStar) ht
  simpa only [e, ← map_sub, norm_coordToSqrtWeightedEquiv] using hbound

/-- **Demidovich's Euclidean exponential contraction and GIS theorem**: for `P.PosDef` on a nonempty
finite index type, if `y ↦ F y t` is `C¹` on `Set.Ici t₀` and `demidovichMatrix P F x t` is
uniformly Euclidean negative definite on `ℝⁿ × [t₀, ∞)`, then there exist constants `K > 0` and
`α > 0` independent of solutions and initial states such that any two solutions `x`, `xStar` of
`x'(t) = F(x(t), t)` on `EuclideanSpace ℝ n` satisfy
`‖x t - xStar t‖ ≤ K * Real.exp (-α * (t - t₀)) * ‖x t₀ - xStar t₀‖` for all `t ∈ Set.Ici t₀`,
and the system is globally incrementally stable. -/
theorem euclidean_exp_decay_and_gis_of_demidovichMatrix_neg_def {P : Matrix n n ℝ}
    (hP : P.PosDef) {F : (n → ℝ) → ℝ → (n → ℝ)} {t₀ : ℝ}
    (hF : ∀ t ∈ Set.Ici t₀, ContDiff ℝ 1 (fun y ↦ F y t))
    (hDem : ∃ γ > (0 : ℝ), ∀ x : n → ℝ, ∀ t ∈ Set.Ici t₀, ∀ v : n → ℝ,
      dotProduct v (demidovichMatrix P F x t *ᵥ v) ≤ -γ * ‖WithLp.toLp 2 v‖ ^ 2) :
    (∃ K > (0 : ℝ), ∃ α > (0 : ℝ),
      ∀ x xStar : ℝ → EuclideanSpace ℝ n,
        IsPerturbedODESol (fun u t ↦ WithLp.toLp 2 (F u.ofLp t)) 0 t₀ x →
        IsPerturbedODESol (fun u t ↦ WithLp.toLp 2 (F u.ofLp t)) 0 t₀ xStar →
        ∀ t ∈ Set.Ici t₀,
          ‖x t - xStar t‖ ≤ K * Real.exp (-α * (t - t₀)) * ‖x t₀ - xStar t₀‖) ∧
      IsGloballyIncrementallyStable (fun u t ↦ WithLp.toLp 2 (F u.ofLp t)) 0 t₀ := by
  have : Nontrivial (EuclideanSpace ℝ n) := nontrivial_euclidean_local
  obtain ⟨α, hα, hlog⟩ :=
    (exists_demidovichMatrix_neg_def_Ici_iff_weightedLogNorm_le hP F t₀).mp hDem
  let e := sqrtWeightedEquiv hP
  have hfE : ∀ t ∈ Set.Ici t₀, ContDiff ℝ 1 (fun u : EuclideanSpace ℝ n ↦
      WithLp.toLp 2 (F u.ofLp t)) := fun t ht ↦ contDiff_toLp_field (hF t ht)
  have hμE : ∀ u : EuclideanSpace ℝ n, ∀ t ∈ Set.Ici t₀,
      ((e : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) ∘L
        spatialJacobian (fun v s ↦ WithLp.toLp 2 (F v.ofLp s)) u t ∘L
        (e.symm : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)).logNorm ≤ -α := fun u t ht ↦ by
    rw [logNorm_spatialJacobian_conj_sqrtWeightedEquiv hP
      ((hF t ht).differentiable one_ne_zero u.ofLp)]
    exact hlog u.ofLp t ht
  let K : ℝ := ‖(e.symm : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)‖ *
    ‖(e : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)‖
  have hK : 0 < K := by
    have hcomp : (e.symm : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) ∘L
        (e : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) = 1 := by ext u; simp
    have h1 : (1 : ℝ) ≤ K := by
      calc (1 : ℝ) = ‖(1 : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)‖ :=
            ContinuousLinearMap.norm_id.symm
        _ = ‖(e.symm : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) ∘L
              (e : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)‖ := by rw [hcomp]
        _ ≤ K := (e.symm : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n).opNorm_comp_le _
    linarith
  refine ⟨⟨K, hK, α, hα, fun x xStar hx hxStar t ht ↦
    norm_sub_le_exp_of_equiv_logNorm_le e hfE continuousOn_const hμE (fun _ _ ↦ le_rfl)
      hx hxStar ht⟩,
    isGloballyIncrementallyStable_of_equiv_logNorm_le e hfE continuousOn_const hα hμE
      (fun _ _ ↦ le_rfl)⟩

/-- **Global-in-time specialization of Demidovich's theorem**: when `demidovichMatrix P F x t` is
uniformly Euclidean negative definite across all `(x, t) ∈ ℝⁿ × ℝ`, any two solutions on `[t₀, ∞)`
contract exponentially in the Euclidean norm and the system is globally incrementally stable. -/
theorem euclidean_exp_decay_and_gis_of_demidovichMatrix_neg_def_univ {P : Matrix n n ℝ}
    (hP : P.PosDef) {F : (n → ℝ) → ℝ → (n → ℝ)} {t₀ : ℝ}
    (hF : ∀ t ∈ Set.Ici t₀, ContDiff ℝ 1 (fun y ↦ F y t))
    (hDem : ∃ γ > (0 : ℝ), ∀ (x : n → ℝ) (t : ℝ) (v : n → ℝ),
      dotProduct v (demidovichMatrix P F x t *ᵥ v) ≤ -γ * ‖WithLp.toLp 2 v‖ ^ 2) :
    (∃ K > (0 : ℝ), ∃ α > (0 : ℝ),
      ∀ x xStar : ℝ → EuclideanSpace ℝ n,
        IsPerturbedODESol (fun u t ↦ WithLp.toLp 2 (F u.ofLp t)) 0 t₀ x →
        IsPerturbedODESol (fun u t ↦ WithLp.toLp 2 (F u.ofLp t)) 0 t₀ xStar →
        ∀ t ∈ Set.Ici t₀,
          ‖x t - xStar t‖ ≤ K * Real.exp (-α * (t - t₀)) * ‖x t₀ - xStar t₀‖) ∧
      IsGloballyIncrementallyStable (fun u t ↦ WithLp.toLp 2 (F u.ofLp t)) 0 t₀ :=
  euclidean_exp_decay_and_gis_of_demidovichMatrix_neg_def hP hF <|
    let ⟨γ, hγ, h⟩ := hDem
    ⟨γ, hγ, fun x t _ v ↦ h x t v⟩

/-- **Weighted $P$-logarithmic-norm criterion for attraction of the origin**: for `P.PosDef` on a
nonempty finite index type, if `weightedLogNorm P (jacobianMatrix f y t) ≤ -α t` and
`0 < α₀ ≤ α t` on `Set.Ici t₀` with `y ↦ f y t` `C¹` and `α` continuous on `Set.Ici t₀`, and if
`Matrix.qNorm P (f 0 t + δ t) / α t → 0` as `t → ∞`, then every solution `x` of
`x'(t) = f(x(t), t) + δ(t)` converges to `0` as `t → ∞` (even when `f 0 t + δ t ≠ 0`). -/
theorem tendsto_zero_of_weightedLogNorm_le {P : Matrix n n ℝ} (hP : P.PosDef)
    {f : (n → ℝ) → ℝ → (n → ℝ)} {δ : ℝ → n → ℝ} {α : ℝ → ℝ} {t₀ α₀ : ℝ} {x : ℝ → n → ℝ}
    (hf : ∀ t ∈ Set.Ici t₀, ContDiff ℝ 1 (fun y ↦ f y t))
    (hα_cont : ContinuousOn α (Set.Ici t₀)) (hα₀ : 0 < α₀)
    (hμ : ∀ y : n → ℝ, ∀ t ∈ Set.Ici t₀, weightedLogNorm P (jacobianMatrix f y t) ≤ -α t)
    (hα_ge : ∀ t ∈ Set.Ici t₀, α₀ ≤ α t)
    (hratio : Tendsto (fun t ↦ Matrix.qNorm P (f 0 t + δ t) / α t) atTop (𝓝 0))
    (hx : IsPerturbedODESol f δ t₀ x) :
    Tendsto x atTop (𝓝 0) := by
  let e := coordToSqrtWeightedEquiv hP
  obtain ⟨hfE, hμE⟩ := conjugated_coord_field_hypotheses hP hf hμ
  have hratioE : Tendsto (fun t ↦ ‖e (f (e.symm 0) t) + e (δ t)‖ / α t) atTop (𝓝 0) := by
    have heq : (fun t ↦ ‖e (f (e.symm 0) t) + e (δ t)‖ / α t) =
        fun t ↦ Matrix.qNorm P (f 0 t + δ t) / α t := by
      ext t
      rw [map_zero, ← map_add, norm_coordToSqrtWeightedEquiv]
    rwa [heq]
  have hlimE := tendsto_zero_of_logNorm_le hfE hα_cont hα₀ hμE hα_ge hratioE
    ((isPerturbedODESol_comp_equiv e f δ t₀ x).mp hx)
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply, map_zero] using
    (e.symm.continuous.tendsto (0 : EuclideanSpace ℝ n)).comp hlimE

/-- **Convergence to the origin under Demidovich's condition with vanishing non-equilibrium
forcing**: if `demidovichMatrix P f x t` is uniformly negative definite on `ℝⁿ × [t₀, ∞)` and
`f 0 t + δ t → 0` as `t → ∞`, then every solution `x` of `x'(t) = f(x(t), t) + δ(t)` satisfies
`x t → 0` as `t → ∞` without requiring `x* ≡ 0` to be a solution. -/
theorem tendsto_zero_of_demidovichMatrix_neg_def {P : Matrix n n ℝ} (hP : P.PosDef)
    {f : (n → ℝ) → ℝ → (n → ℝ)} {δ : ℝ → n → ℝ} {t₀ : ℝ} {x : ℝ → n → ℝ}
    (hf : ∀ t ∈ Set.Ici t₀, ContDiff ℝ 1 (fun y ↦ f y t))
    (hDem : ∃ γ > (0 : ℝ), ∀ y : n → ℝ, ∀ t ∈ Set.Ici t₀, ∀ v : n → ℝ,
      dotProduct v (demidovichMatrix P f y t *ᵥ v) ≤ -γ * ‖WithLp.toLp 2 v‖ ^ 2)
    (hforce : Tendsto (fun t ↦ f 0 t + δ t) atTop (𝓝 0))
    (hx : IsPerturbedODESol f δ t₀ x) :
    Tendsto x atTop (𝓝 0) := by
  obtain ⟨α, hα, hlog⟩ :=
    (exists_demidovichMatrix_neg_def_Ici_iff_weightedLogNorm_le hP f t₀).mp hDem
  let e := coordToSqrtWeightedEquiv hP
  have hq_cont : Continuous (Matrix.qNorm P : (n → ℝ) → ℝ) := by
    have hfun : (Matrix.qNorm P : (n → ℝ) → ℝ) = fun v ↦ ‖e v‖ :=
      funext fun v ↦ (norm_coordToSqrtWeightedEquiv hP v).symm
    rw [hfun]
    exact continuous_norm.comp e.continuous
  have hq_lim : Tendsto (fun t ↦ Matrix.qNorm P (f 0 t + δ t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Matrix.qNorm_zero] using (hq_cont.tendsto 0).comp hforce
  have hratio : Tendsto (fun t ↦ Matrix.qNorm P (f 0 t + δ t) / α) atTop (𝓝 0) := by
    simpa only [zero_div] using hq_lim.div_const α
  exact tendsto_zero_of_weightedLogNorm_le hP hf continuousOn_const hα hlog
    (fun _ _ ↦ le_rfl) hratio hx

end WeightedContractionAndDemidovich

/-! ### 5. Strict Generality Beyond Inner-Product Norms -/

section ParallelogramObstruction

/-- **Parallelogram identity for `Matrix.qNormSq`**: for any symmetric weight matrix `P`,
`Matrix.qNormSq P (u + v) + Matrix.qNormSq P (u - v)` equals
`2 * (Matrix.qNormSq P u + Matrix.qNormSq P v)`. -/
theorem qNormSq_parallelogram {n : Type*} [Fintype n] {P : Matrix n n ℝ} (hP : P.IsSymm)
    (u v : n → ℝ) :
    Matrix.qNormSq P (u + v) + Matrix.qNormSq P (u - v) =
      2 * (Matrix.qNormSq P u + Matrix.qNormSq P v) := by
  rw [Matrix.qNormSq_add hP, Matrix.qNormSq_sub hP]
  ring

private lemma lp_top_norm_fin_two_eq_one {x : Fin 2 → ℝ}
    (hle : ∀ i : Fin 2, |x i| ≤ 1) (h0 : |x 0| = 1) :
    ‖WithLp.toLp ∞ x‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [PiLp.norm_eq_ciSup]
    refine ciSup_le fun i ↦ ?_
    simpa only [Real.norm_eq_abs] using hle i
  · have h := PiLp.norm_apply_le (WithLp.toLp ∞ x) 0
    simpa only [Real.norm_eq_abs, h0] using h

/-- **No positive-definite matrix induces the planar $\ell^\infty$ norm**: `Matrix.qNorm P`
satisfies the parallelogram identity for every positive-definite `P`, whereas `WithLp.toLp ∞` on
`Fin 2 → ℝ` violates it on the standard basis vectors `Pi.single 0 1` and `Pi.single 1 1`. -/
theorem not_exists_posDef_qNorm_eq_lp_top :
    ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.PosDef ∧
      ∀ x : Fin 2 → ℝ, Matrix.qNorm P x = ‖WithLp.toLp ∞ x‖ := by
  rintro ⟨P, hP, hnorm⟩
  have hPsymm : P.IsSymm := by
    change Pᵀ = P
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP.isHermitian
  have hsq : ∀ x : Fin 2 → ℝ, Matrix.qNormSq P x = ‖WithLp.toLp ∞ x‖ ^ 2 := fun x ↦ by
    rw [← Matrix.qNorm_sq hP.posSemidef, hnorm]
  let u : Fin 2 → ℝ := Pi.single 0 1
  let v : Fin 2 → ℝ := Pi.single 1 1
  have hu : ‖WithLp.toLp ∞ u‖ = 1 :=
    lp_top_norm_fin_two_eq_one (fun i ↦ by fin_cases i <;> simp [u]) (by simp [u])
  have hv : ‖WithLp.toLp ∞ v‖ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [PiLp.norm_eq_ciSup]
      refine ciSup_le fun i ↦ ?_
      fin_cases i <;> simp [v]
    · have h := PiLp.norm_apply_le (WithLp.toLp ∞ v) 1
      simpa only [Real.norm_eq_abs, v, Pi.single_eq_same, abs_one] using h
  have huv_add : ‖WithLp.toLp ∞ (u + v)‖ = 1 :=
    lp_top_norm_fin_two_eq_one (fun i ↦ by fin_cases i <;> simp [u, v]) (by simp [u, v])
  have huv_sub : ‖WithLp.toLp ∞ (u - v)‖ = 1 :=
    lp_top_norm_fin_two_eq_one (fun i ↦ by fin_cases i <;> simp [u, v]) (by simp [u, v])
  have hpar := qNormSq_parallelogram hPsymm u v
  rw [hsq (u + v), hsq (u - v), hsq u, hsq v, huv_add, huv_sub, hu, hv] at hpar
  norm_num at hpar

end ParallelogramObstruction

section DemidovichGapWitness

/-- Concrete planar matrix witness `[[-1, 0], [10, -11]]` whose $\ell^\infty$ logarithmic norm
equals `-1 < 0`, while its unweighted Euclidean ($\ell^2$) logarithmic norm is strictly positive.
-/
def demidovichGapMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -1
    else if i = 1 ∧ j = 0 then 10
    else if i = 1 ∧ j = 1 then -11
    else 0

/-- Definitional unfolding of `Papers.arxiv_2206_12945.demidovichGapMatrix`. -/
theorem demidovichGapMatrix_def :
    demidovichGapMatrix =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then -1
        else if i = 1 ∧ j = 0 then 10
        else if i = 1 ∧ j = 1 then -11
        else 0 := by rfl

@[simp, grind =]
theorem demidovichGapMatrix_apply (i j : Fin 2) :
    demidovichGapMatrix i j =
      if i = 0 ∧ j = 0 then -1
      else if i = 1 ∧ j = 0 then 10
      else if i = 1 ∧ j = 1 then -11
      else 0 := by rfl

/-- The non-inner-product $\ell^\infty$ logarithmic norm of `demidovichGapMatrix` equals `-1`. -/
theorem lpLogNorm_top_demidovichGapMatrix :
    Matrix.lpLogNorm ∞ demidovichGapMatrix = -1 := by
  rw [Matrix.lpLogNorm_top_eq_sup']
  have h0_erase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have h1_erase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  refine le_antisymm (Finset.sup'_le _ _ ?_) ?_
  · rw [Fin.forall_fin_two]
    constructor <;> intro _
    · rw [h0_erase, Finset.sum_singleton]
      norm_num [demidovichGapMatrix_apply]
    · rw [h1_erase, Finset.sum_singleton]
      norm_num [demidovichGapMatrix_apply]
  · refine le_trans ?_
      (Finset.le_sup' (fun i : Fin 2 ↦ demidovichGapMatrix i i +
        ∑ j ∈ Finset.univ.erase i, |demidovichGapMatrix i j|) (Finset.mem_univ 0))
    rw [h0_erase, Finset.sum_singleton]
    norm_num [demidovichGapMatrix_apply]

/-- The unweighted Euclidean ($\ell^2$) logarithmic norm of `demidovichGapMatrix` is strictly
positive (`≥ 1 > 0`), witnessed at the vector `(2, 1)`. -/
theorem lpLogNorm_two_demidovichGapMatrix_pos :
    0 < Matrix.lpLogNorm 2 demidovichGapMatrix := by
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 2 else 1)
  have hAu0 : (Matrix.toLpCLM 2 demidovichGapMatrix u).ofLp 0 = -2 := by
    simp only [Matrix.toLpCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, u,
      demidovichGapMatrix_apply]
    norm_num
  have hAu1 : (Matrix.toLpCLM 2 demidovichGapMatrix u).ofLp 1 = 9 := by
    simp only [Matrix.toLpCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, u,
      demidovichGapMatrix_apply]
    norm_num
  have hinner : ⟪u, Matrix.toLpCLM 2 demidovichGapMatrix u⟫_ℝ = 5 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, hAu0, hAu1]
    simp only [RCLike.inner_apply, conj_trivial, u]
    norm_num
  have hnorm_sq : ‖u‖ ^ 2 = 5 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, u]
    norm_num
  have hle := ContinuousLinearMap.inner_le_logNorm_mul_norm_sq
    (Matrix.toLpCLM 2 demidovichGapMatrix) u
  rw [hinner, hnorm_sq, ← Matrix.lpLogNorm_def] at hle
  linarith

/-- Equivalently, the unweighted $P = 1$ logarithmic norm of `demidovichGapMatrix` is strictly
positive. -/
theorem weightedLogNorm_one_demidovichGapMatrix_pos :
    0 < weightedLogNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) demidovichGapMatrix := by
  rw [weightedLogNorm_one_eq_lpLogNorm_two]
  exact lpLogNorm_two_demidovichGapMatrix_pos

/-- **Planar $\ell^\infty$ contraction and GIS for `demidovichGapMatrix`**: although
`demidovichGapMatrix` fails the unweighted Euclidean logarithmic-norm condition, the planar
perturbed linear system `x'(t) = demidovichGapMatrix *ᵥ x(t) + δ(t)` on `WithLp ∞ (Fin 2 → ℝ)`
contracts uniformly with rate `α₀ = 1` and is globally incrementally stable for every `δ` and `t₀`.
-/
theorem lp_top_exp_decay_and_gis_demidovichGapMatrix
    (δ : ℝ → WithLp ∞ (Fin 2 → ℝ)) (t₀ : ℝ) :
    (∀ x xStar : ℝ → WithLp ∞ (Fin 2 → ℝ),
      IsPerturbedODESol (fun u _ ↦ Matrix.toLpCLM ∞ demidovichGapMatrix u) δ t₀ x →
      IsPerturbedODESol (fun u _ ↦ Matrix.toLpCLM ∞ demidovichGapMatrix u) δ t₀ xStar →
      ∀ t ∈ Set.Ici t₀,
        ‖x t - xStar t‖ ≤ Real.exp (-(1 : ℝ) * (t - t₀)) * ‖x t₀ - xStar t₀‖) ∧
      IsGloballyIncrementallyStable (fun u _ ↦ Matrix.toLpCLM ∞ demidovichGapMatrix u) δ t₀ := by
  let L := Matrix.toLpCLM ∞ demidovichGapMatrix
  have hf : ∀ t ∈ Set.Ici t₀, ContDiff ℝ 1 (fun u : WithLp ∞ (Fin 2 → ℝ) ↦ L u) :=
    fun _ _ ↦ L.contDiff
  have hμ : ∀ y : WithLp ∞ (Fin 2 → ℝ), ∀ t ∈ Set.Ici t₀,
      (spatialJacobian (fun u _ ↦ L u) y t).logNorm ≤ -(1 : ℝ) := fun y t _ ↦ by
    rw [spatialJacobian_def, L.fderiv]
    exact (Matrix.lpLogNorm_def ∞ demidovichGapMatrix).symm.trans_le
      lpLogNorm_top_demidovichGapMatrix.le
  exact ⟨fun x xStar hx hxStar t ht ↦
      norm_sub_le_exp_of_logNorm_le hf continuousOn_const hμ (fun _ _ ↦ le_rfl) hx hxStar ht,
    isGloballyIncrementallyStable_of_logNorm_le hf continuousOn_const zero_lt_one hμ
      (fun _ _ ↦ le_rfl)⟩

end DemidovichGapWitness

/-! ### 6. Unconditional Non-Degenerate Witness for Demidovich's Weighted Criterion -/

section Witnesses

/-- Unconditional non-degenerate witness for Demidovich's weighted criterion (Remark 1,
Equation (7)) on `Fin 2`: the non-diagonal positive-definite matrix
`P = Matrix.of ![![2, 1], ![1, 2]]` (`P.PosDef`, `P 0 1 = 1 ≠ 0`), the nonlinear time-varying
vector field
`F(x, t) = (-3 x₀ + x₁ - (x₀ - x₁)³ - t² (x₀ - x₁), x₀ - 3 x₁ + (x₀ - x₁)³ + t² (x₀ - x₁))`,
and the non-equilibrium perturbation `δ(t) = (e⁻ᵗ, e⁻ᵗ)` (`δ 0 ≠ 0`, `δ t → 0`) satisfy
`dotProduct v (demidovichMatrix P F x t *ᵥ v) ≤ -4 * ‖WithLp.toLp 2 v‖ ^ 2` globally, and both
`euclidean_exp_decay_and_gis_of_demidovichMatrix_neg_def_univ` and
`tendsto_zero_of_demidovichMatrix_neg_def` hold on concrete nontrivial trajectories `x`, `xStar`,
and `xForced`. -/
theorem exists_demidovich_nonDiag_weighted_witness :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ)
      (F : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ))
      (δ : ℝ → Fin 2 → ℝ)
      (x xStar : ℝ → EuclideanSpace ℝ (Fin 2))
      (xForced : ℝ → Fin 2 → ℝ),
      P.PosDef ∧ P 0 1 ≠ 0 ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ContDiff ℝ 1 (fun y ↦ F y t)) ∧
      (∃ γ > (0 : ℝ), ∀ (y : Fin 2 → ℝ) (t : ℝ) (v : Fin 2 → ℝ),
        dotProduct v (demidovichMatrix P F y t *ᵥ v) ≤ -γ * ‖WithLp.toLp 2 v‖ ^ 2) ∧
      δ 0 ≠ 0 ∧ Tendsto δ atTop (𝓝 0) ∧
      x 0 ≠ xStar 0 ∧ x 0 ≠ 0 ∧ xForced 0 ≠ 0 ∧
      IsPerturbedODESol (fun u t ↦ WithLp.toLp 2 (F u.ofLp t)) 0 0 x ∧
      IsPerturbedODESol (fun u t ↦ WithLp.toLp 2 (F u.ofLp t)) 0 0 xStar ∧
      (∃ K > (0 : ℝ), ∃ α > (0 : ℝ),
        ∀ t ∈ Set.Ici (0 : ℝ),
          ‖x t - xStar t‖ ≤ K * Real.exp (-α * (t - 0)) * ‖x 0 - xStar 0‖) ∧
      IsGloballyIncrementallyStable (fun u t ↦ WithLp.toLp 2 (F u.ofLp t)) 0 0 ∧
      IsPerturbedODESol F δ 0 xForced ∧
      Tendsto xForced atTop (𝓝 0) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  let F : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) := fun y t ↦
    ![-3 * y 0 + y 1 - (y 0 - y 1) ^ 3 - t ^ 2 * (y 0 - y 1),
      y 0 - 3 * y 1 + (y 0 - y 1) ^ 3 + t ^ 2 * (y 0 - y 1)]
  let u₁ : Fin 2 → ℝ := fun _ ↦ 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 u₁
  let δ : ℝ → Fin 2 → ℝ := fun t ↦ Real.exp (-t) • u₁
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.exp (-2 * t) • e₁
  let xStar : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (-Real.exp (-2 * t)) • e₁
  let xForced : ℝ → Fin 2 → ℝ := fun t ↦ Real.exp (-t) • u₁
  have hP_herm : P.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P]
  have hP : P.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hP_herm, fun v hv ↦ ?_⟩
    have hdot : dotProduct (star v) (P *ᵥ v) =
        (v 0 + v 1) ^ 2 + v 0 ^ 2 + v 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, P, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hdot]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hv
      ext i
      fin_cases i <;> simp [h.1, h.2]
    rcases hne with h0 | h1
    · have h0_pos : 0 < v 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 1)]
    · have h1_pos : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0)]
  have hP_nondiag : P 0 1 ≠ 0 := by norm_num [P]
  have hp0 : ContDiff ℝ 1 (fun y : Fin 2 → ℝ ↦ y 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff
  have hp1 : ContDiff ℝ 1 (fun y : Fin 2 → ℝ ↦ y 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff
  have hF_smooth : ∀ t ∈ Set.Ici (0 : ℝ), ContDiff ℝ 1 (fun y ↦ F y t) := by
    intro t _
    rw [contDiff_pi]
    intro i
    fin_cases i
    · change ContDiff ℝ 1 (fun y : Fin 2 → ℝ ↦
        -3 * y 0 + y 1 - (y 0 - y 1) ^ 3 - t ^ 2 * (y 0 - y 1))
      exact (((hp0.const_smul (-3 : ℝ)).add hp1).sub ((hp0.sub hp1).pow 3)).sub
        ((hp0.sub hp1).const_smul (t ^ 2))
    · change ContDiff ℝ 1 (fun y : Fin 2 → ℝ ↦
        y 0 - 3 * y 1 + (y 0 - y 1) ^ 3 + t ^ 2 * (y 0 - y 1))
      exact ((hp0.sub (hp1.const_smul (3 : ℝ))).add ((hp0.sub hp1).pow 3)).add
        ((hp0.sub hp1).const_smul (t ^ 2))
  let proj0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let proj1 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hjac : ∀ (y : Fin 2 → ℝ) (t : ℝ),
      let a : ℝ := 3 * (y 0 - y 1) ^ 2 + t ^ 2
      jacobianMatrix F y t 0 0 = -3 - a ∧
      jacobianMatrix F y t 0 1 = 1 + a ∧
      jacobianMatrix F y t 1 0 = 1 + a ∧
      jacobianMatrix F y t 1 1 = -3 - a := by
    intro y t a
    have hdiff_sub : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 0 - z 1) (proj0 - proj1) y :=
      proj0.hasFDerivAt.sub proj1.hasFDerivAt
    have hpow : HasFDerivAt (fun z : Fin 2 → ℝ ↦ (z 0 - z 1) ^ 3)
        ((3 * (y 0 - y 1) ^ 2) • (proj0 - proj1)) y :=
      (hdiff_sub.pow 3).congr_fderiv (by ext v; simp)
    have hd0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ F z t 0)
        ((-3 : ℝ) • proj0 + proj1 - (3 * (y 0 - y 1) ^ 2) • (proj0 - proj1) -
          t ^ 2 • (proj0 - proj1)) y := by
      change HasFDerivAt
        (fun z : Fin 2 → ℝ ↦ -3 * z 0 + z 1 - (z 0 - z 1) ^ 3 - t ^ 2 * (z 0 - z 1)) _ y
      exact (((proj0.hasFDerivAt.const_smul (-3 : ℝ)).add proj1.hasFDerivAt).sub hpow).sub
        (hdiff_sub.const_smul (t ^ 2))
    have hd1 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ F z t 1)
        (proj0 - (3 : ℝ) • proj1 + (3 * (y 0 - y 1) ^ 2) • (proj0 - proj1) +
          t ^ 2 • (proj0 - proj1)) y := by
      change HasFDerivAt
        (fun z : Fin 2 → ℝ ↦ z 0 - 3 * z 1 + (z 0 - z 1) ^ 3 + t ^ 2 * (z 0 - z 1)) _ y
      exact ((proj0.hasFDerivAt.sub (proj1.hasFDerivAt.const_smul (3 : ℝ))).add hpow).add
        (hdiff_sub.const_smul (t ^ 2))
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [jacobianMatrix_apply, hd0.fderiv]
      simp [proj0, proj1, a]
      ring
    · rw [jacobianMatrix_apply, hd0.fderiv]
      simp [proj0, proj1, a]
      ring
    · rw [jacobianMatrix_apply, hd1.fderiv]
      simp [proj0, proj1, a]
      ring
    · rw [jacobianMatrix_apply, hd1.fderiv]
      simp [proj0, proj1, a]
      ring
  have hDem : ∃ γ > (0 : ℝ), ∀ (y : Fin 2 → ℝ) (t : ℝ) (v : Fin 2 → ℝ),
      dotProduct v (demidovichMatrix P F y t *ᵥ v) ≤ -γ * ‖WithLp.toLp 2 v‖ ^ 2 := by
    refine ⟨4, by norm_num, fun y t v ↦ ?_⟩
    obtain ⟨h00, h01, h10, h11⟩ := hjac y t
    set a : ℝ := 3 * (y 0 - y 1) ^ 2 + t ^ 2
    have hnorm : ‖WithLp.toLp 2 v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs]
    have hquad : dotProduct v (demidovichMatrix P F y t *ᵥ v) =
        (-5 - a) * v 0 ^ 2 + 2 * (-1 + a) * v 0 * v 1 + (-5 - a) * v 1 ^ 2 := by
      rw [dotProduct_demidovichMatrix_mulVec]
      simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_two, P, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, h00, h01, h10, h11]
      ring
    rw [hnorm, hquad]
    have ha : 0 ≤ a := by positivity
    nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0 - v 1)]
  have hδ_ne : δ 0 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : Fin 2 → ℝ ↦ z 0) h
    simp [δ, u₁] at h0
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, zero_smul] using Real.tendsto_exp_neg_atTop_nhds_zero.smul_const u₁
  have hx_ne : x 0 ≠ xStar 0 := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h
    norm_num [x, xStar, e₁, u₁] at h0
  have hx_zero : x 0 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h
    norm_num [x, e₁, u₁] at h0
  have hxForced_zero : xForced 0 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : Fin 2 → ℝ ↦ z 0) h
    norm_num [xForced, u₁] at h0
  have hx_sol : IsPerturbedODESol (fun u t ↦ WithLp.toLp 2 (F u.ofLp t)) 0 0 x := by
    rw [isPerturbedODESol_iff]
    intro t _
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t :=
      ((Real.hasDerivAt_exp (-2 * t)).comp t ((hasDerivAt_id t).const_mul (-2))).congr_deriv
        (by ring)
    have hvec : HasDerivAt x ((-2 * Real.exp (-2 * t)) • e₁) t := hexp.smul_const e₁
    have hrhs : WithLp.toLp 2 (F (x t).ofLp t) + (0 : ℝ → EuclideanSpace ℝ (Fin 2)) t =
        (-2 * Real.exp (-2 * t)) • e₁ := by
      ext i
      fin_cases i <;> simp [F, x, e₁, u₁] <;> ring
    rw [hrhs]
    exact hvec.hasDerivWithinAt
  have hxStar_sol : IsPerturbedODESol (fun u t ↦ WithLp.toLp 2 (F u.ofLp t)) 0 0 xStar := by
    rw [isPerturbedODESol_iff]
    intro t _
    have hexp : HasDerivAt (fun s : ℝ ↦ -Real.exp (-2 * s)) (2 * Real.exp (-2 * t)) t :=
      (((Real.hasDerivAt_exp (-2 * t)).comp t
        ((hasDerivAt_id t).const_mul (-2))).neg).congr_deriv (by ring)
    have hvec : HasDerivAt xStar ((2 * Real.exp (-2 * t)) • e₁) t := hexp.smul_const e₁
    have hrhs : WithLp.toLp 2 (F (xStar t).ofLp t) + (0 : ℝ → EuclideanSpace ℝ (Fin 2)) t =
        (2 * Real.exp (-2 * t)) • e₁ := by
      ext i
      fin_cases i <;> simp [F, xStar, e₁, u₁] <;> ring
    rw [hrhs]
    exact hvec.hasDerivWithinAt
  have hxForced_sol : IsPerturbedODESol F δ 0 xForced := by
    rw [isPerturbedODESol_iff]
    intro t _
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
    have hvec : HasDerivAt xForced ((-Real.exp (-t)) • u₁) t := hexp.smul_const u₁
    have hrhs : F (xForced t) t + δ t = (-Real.exp (-t)) • u₁ := by
      ext i
      fin_cases i <;> simp [F, xForced, δ, u₁] <;> ring
    rw [hrhs]
    exact hvec.hasDerivWithinAt
  obtain ⟨⟨K, hK, α, hα, hdecay⟩, hgis⟩ :=
    euclidean_exp_decay_and_gis_of_demidovichMatrix_neg_def_univ hP hF_smooth hDem
  have hforce : Tendsto (fun t ↦ F 0 t + δ t) atTop (𝓝 0) := by
    have hF0 : ∀ t : ℝ, F 0 t = 0 := fun t ↦ by
      ext i
      fin_cases i <;> simp [F]
    simpa only [hF0, zero_add] using hδ_lim
  have hDem_Ici : ∃ γ > (0 : ℝ), ∀ (y : Fin 2 → ℝ), ∀ t ∈ Set.Ici (0 : ℝ), ∀ v : Fin 2 → ℝ,
      dotProduct v (demidovichMatrix P F y t *ᵥ v) ≤ -γ * ‖WithLp.toLp 2 v‖ ^ 2 :=
    let ⟨γ, hγ, h⟩ := hDem
    ⟨γ, hγ, fun y t _ v ↦ h y t v⟩
  have hxForced_lim : Tendsto xForced atTop (𝓝 0) :=
    tendsto_zero_of_demidovichMatrix_neg_def hP hF_smooth hDem_Ici hforce hxForced_sol
  exact ⟨P, F, δ, x, xStar, xForced, hP, hP_nondiag, hF_smooth, hDem, hδ_ne, hδ_lim,
    hx_ne, hx_zero, hxForced_zero, hx_sol, hxStar_sol,
    ⟨K, hK, α, hα, fun t ht ↦ hdecay x xStar hx_sol hxStar_sol t ht⟩,
    hgis, hxForced_sol, hxForced_lim⟩

end Witnesses

end Papers.arxiv_2206_12945
