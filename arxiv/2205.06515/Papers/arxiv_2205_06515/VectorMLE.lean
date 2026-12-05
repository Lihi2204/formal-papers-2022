module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyi Tong, Jian Xu, Shao-Lun Huang, "An
   Information-theoretic Method for Collaborative Distributed Learning with Limited
   Communication", arXiv:2205.06515 (v1), https://arxiv.org/abs/2205.06515. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06515.ScalarSpectral

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Vector Transmission MLE, Spectral Reduction, and Single-Node Optimality

This module formalizes the vector-transmission maximum likelihood estimator, orthonormalization,
spectral reduction, Lagrange stationarity, and single-node Ky Fan optimality from Section IV
(`\label{sec:4}`) of Xinyi Tong, Jian Xu, and Shao-Lun Huang, *"An Information-theoretic Method for
Collaborative Distributed Learning with Limited Communication"* (`arXiv:2205.06515v1`) under
standard Lean axioms.

## Main declarations

- General full-column-rank vector transmission MLE (eq. (25) `\label{eq:plk}`, orthonormalization
  $\bm{F}_i \mapsto \bm{F}_i (\bm{F}_i^{\mathrm{T}} \bm{F}_i)^{-1/2}$):
  `isSymm_vectorProjMatrix`, `vectorProjMatrix_mul_self`, `posSemidef_vectorProjMatrix`,
  `vectorProjMatrix_mul_right_inv`, `exists_orthonormal_eq_vectorProjMatrix`,
  `vectorProjMatrix_of_transpose_mul_self_eq_one`, `vectorProjMatrix_eq_sum_outerProd`,
  `vectorPrecisionMatrix_eq_orthonormalVectorPrecisionMatrix`, `posDef_vectorPrecisionMatrix`,
  `posDef_orthonormalVectorPrecisionMatrix`, `vectorMLE_const_self`,
  `vectorNegLogLikelihood_sub_mle_eq_quadratic`, `vectorNegLogLikelihood_mle_le`,
  `vectorMLELiteral_biased_counterexample`.
- Spectral reduction, Lagrange stationarity, and Ky Fan single-node global optimality (eq. (26)
  `\label{eq:qxcg}`):
  `IsOrthonormalEigenbasis.orthonormalVectorPrecisionMatrix_eq_sum`,
  `IsOrthonormalEigenbasis.orthonormalVectorPrecisionMatrix_inv_eq_sum`,
  `trace_mul_orthonormalVectorPrecisionMatrix_inv_eq_discreteVectorEPR`,
  `trace_mul_orthonormalVectorPrecisionMatrix_inv_of_signed_eigenvectors`,
  `vectorLagrangeStationarity_of_eigenvector_allocation`,
  `singleNode_vector_trace_inv_ge_top_eigenvectors`,
  `singleNode_vector_nonunique_of_two_le`.
-/

public section

noncomputable section

open Finset Matrix

namespace Papers.arxiv_2205_06515

/-! ### Part 1: General full-column-rank vector transmission MLE -/

section VectorMLETheory

variable {X : Type*}

/-- The column-space projection matrix $\bm{F} (\bm{F}^{\mathrm{T}} \bm{F})^{-1}
\bm{F}^{\mathrm{T}}$ of a full-column-rank matrix $\bm{F}$ is symmetric. -/
theorem isSymm_vectorProjMatrix [Fintype X] {m : ℕ} {F : Matrix X (Fin m) ℝ}
    (hF : IsUnit (F.transpose * F)) : (vectorProjMatrix F).IsSymm := by
  have hdet : IsUnit (F.transpose * F).det := (Matrix.isUnit_iff_isUnit_det _).mp hF
  have hGsymm : (F.transpose * F).transpose = F.transpose * F := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hGinv_symm : ((F.transpose * F)⁻¹).transpose = (F.transpose * F)⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    have hmul : (F.transpose * F) * (F.transpose * F)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
    have ht := congr_arg Matrix.transpose hmul
    rw [Matrix.transpose_mul, Matrix.transpose_one, hGsymm] at ht
    exact ht
  rw [Matrix.IsSymm, vectorProjMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hGinv_symm, Matrix.mul_assoc]

/-- The column-space projection matrix $\bm{F} (\bm{F}^{\mathrm{T}} \bm{F})^{-1}
\bm{F}^{\mathrm{T}}$ is idempotent when $\bm{F}^{\mathrm{T}} \bm{F}$ is invertible. -/
theorem vectorProjMatrix_mul_self [Fintype X] {m : ℕ} {F : Matrix X (Fin m) ℝ}
    (hF : IsUnit (F.transpose * F)) :
    vectorProjMatrix F * vectorProjMatrix F = vectorProjMatrix F := by
  have hdet : IsUnit (F.transpose * F).det := (Matrix.isUnit_iff_isUnit_det _).mp hF
  rw [vectorProjMatrix_def]
  calc
    F * (F.transpose * F)⁻¹ * F.transpose * (F * (F.transpose * F)⁻¹ * F.transpose)
        = F * ((F.transpose * F)⁻¹ * ((F.transpose * F) * (F.transpose * F)⁻¹)) * F.transpose := by
          simp only [Matrix.mul_assoc]
    _ = F * ((F.transpose * F)⁻¹ * 1) * F.transpose := by
          rw [Matrix.mul_nonsing_inv _ hdet]
    _ = F * (F.transpose * F)⁻¹ * F.transpose := by rw [Matrix.mul_one]

/-- The column-space projection matrix $\bm{F} (\bm{F}^{\mathrm{T}} \bm{F})^{-1}
\bm{F}^{\mathrm{T}}$ is positive semidefinite when $\bm{F}^{\mathrm{T}} \bm{F}$ is invertible. -/
theorem posSemidef_vectorProjMatrix [Fintype X] {m : ℕ} {F : Matrix X (Fin m) ℝ}
    (hF : IsUnit (F.transpose * F)) : (vectorProjMatrix F).PosSemidef := by
  have hsymm := isSymm_vectorProjMatrix hF
  refine PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun v ↦ ?_
  rw [star_trivial]
  have hidem := vectorProjMatrix_mul_self hF
  calc
    0 ≤ (vectorProjMatrix F *ᵥ v) ⬝ᵥ (vectorProjMatrix F *ᵥ v) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    _ = v ⬝ᵥ ((vectorProjMatrix F).transpose *ᵥ (vectorProjMatrix F *ᵥ v)) := by
      symm
      rw [dotProduct_mulVec, vecMul_transpose]
    _ = v ⬝ᵥ (vectorProjMatrix F *ᵥ v) := by
      rw [hsymm.eq, mulVec_mulVec, hidem]

/-- Right-multiplying a full-column-rank matrix $\bm{F}$ by any invertible $m \times m$ matrix
$\bm{R}$ leaves its column-space projection matrix invariant. -/
theorem vectorProjMatrix_mul_right_inv [Fintype X] {m : ℕ} {F : Matrix X (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hF : IsUnit (F.transpose * F)) (hR : IsUnit R) :
    vectorProjMatrix (F * R) = vectorProjMatrix F := by
  have hdetF : IsUnit (F.transpose * F).det := (Matrix.isUnit_iff_isUnit_det _).mp hF
  have hdetR : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det _).mp hR
  have hdetRT : IsUnit R.transpose.det := by rwa [Matrix.det_transpose]
  have hinv :
      ((F * R).transpose * (F * R))⁻¹ = R⁻¹ * (F.transpose * F)⁻¹ * R.transpose⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.transpose_mul]
    calc
      R.transpose * F.transpose * (F * R) * (R⁻¹ * (F.transpose * F)⁻¹ * R.transpose⁻¹)
          = R.transpose * (F.transpose * F) * (R * R⁻¹) *
              (F.transpose * F)⁻¹ * R.transpose⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = R.transpose * ((F.transpose * F) * (F.transpose * F)⁻¹) * R.transpose⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hdetR, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = R.transpose * R.transpose⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hdetF, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv _ hdetRT
  rw [vectorProjMatrix_def, vectorProjMatrix_def, hinv, Matrix.transpose_mul]
  calc
    F * R * (R⁻¹ * (F.transpose * F)⁻¹ * R.transpose⁻¹) * (R.transpose * F.transpose)
        = F * (R * R⁻¹) * (F.transpose * F)⁻¹ * (R.transpose⁻¹ * R.transpose) * F.transpose := by
          simp only [Matrix.mul_assoc]
    _ = F * (F.transpose * F)⁻¹ * F.transpose := by
          rw [Matrix.mul_nonsing_inv _ hdetR, Matrix.nonsing_inv_mul _ hdetRT,
            Matrix.mul_one, Matrix.mul_one]

/-- Every full-column-rank matrix $\bm{F}$ can be orthonormalized via
$\bm{Q} = \bm{F} (\bm{F}^{\mathrm{T}} \bm{F})^{-1/2}$ so that
$\bm{Q}^{\mathrm{T}} \bm{Q} = \mathbf{I}$ while preserving `vectorProjMatrix`. -/
theorem exists_orthonormal_eq_vectorProjMatrix [Fintype X] {m : ℕ} {F : Matrix X (Fin m) ℝ}
    (hF : IsUnit (F.transpose * F)) :
    ∃ Q : Matrix X (Fin m) ℝ, Q.transpose * Q = 1 ∧ vectorProjMatrix Q = vectorProjMatrix F := by
  set G : Matrix (Fin m) (Fin m) ℝ := F.transpose * F
  have hG_symm : G.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hG_psd : G.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg hG_symm fun v ↦ ?_
    rw [star_trivial]
    calc
      0 ≤ (F *ᵥ v) ⬝ᵥ (F *ᵥ v) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      _ = v ⬝ᵥ (G *ᵥ v) := by
        symm
        rw [show G = F.transpose * F from rfl, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  obtain ⟨u, hE, _, hlam_nn⟩ := exists_isOrthonormalEigenbasis_posSemidef hG_psd
  set lam := hG_psd.isHermitian.eigenvalues₀
  have hlam_pos : ∀ j, 0 < lam j := by
    intro j
    refine lt_of_le_of_ne (hlam_nn j) ?_
    intro h0
    have hzero : G *ᵥ u j = 0 := by
      rw [hE.mulVec_eigenvector j, ← h0, zero_smul]
    have hdetG : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det _).mp hF
    have hu0 : u j = 0 := by
      calc
        u j = (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ u j := (one_mulVec _).symm
        _ = (G⁻¹ * G) *ᵥ u j := by rw [Matrix.nonsing_inv_mul _ hdetG]
        _ = G⁻¹ *ᵥ (G *ᵥ u j) := (mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hzero, mulVec_zero]
    have h1 := hE.dotProduct_self j
    rw [hu0, dotProduct_zero] at h1
    norm_num at h1
  let R : Matrix (Fin m) (Fin m) ℝ :=
    ∑ j : Fin (Fintype.card (Fin m)), (Real.sqrt (lam j))⁻¹ • outerProd (u j)
  let S : Matrix (Fin m) (Fin m) ℝ :=
    ∑ j : Fin (Fintype.card (Fin m)), Real.sqrt (lam j) • outerProd (u j)
  have hRS : R * S = 1 := by
    rw [hE.sum_smul_outerProd_mul]
    calc
      ∑ j, ((Real.sqrt (lam j))⁻¹ * Real.sqrt (lam j)) • outerProd (u j)
          = ∑ j, outerProd (u j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr (hlam_pos j)).ne', one_smul]
      _ = 1 := hE.sum_outerProd
  have hSR : S * R = 1 := by
    rw [hE.sum_smul_outerProd_mul]
    calc
      ∑ j, (Real.sqrt (lam j) * (Real.sqrt (lam j))⁻¹) • outerProd (u j)
          = ∑ j, outerProd (u j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hlam_pos j)).ne', one_smul]
      _ = 1 := hE.sum_outerProd
  have hR_unit : IsUnit R := ⟨⟨R, S, hRS, hSR⟩, rfl⟩
  have hR_symm : R.transpose = R := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [R, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      outerProd_apply, mul_comm]
  refine ⟨F * R, ?_, vectorProjMatrix_mul_right_inv hF hR_unit⟩
  rw [Matrix.transpose_mul, hR_symm]
  calc
    R * F.transpose * (F * R) = R * G * R := by simp only [G, Matrix.mul_assoc]
    _ = ∑ j, ((Real.sqrt (lam j))⁻¹ * lam j * (Real.sqrt (lam j))⁻¹) • outerProd (u j) := by
          rw [hE.spectral, hE.sum_smul_outerProd_mul, hE.sum_smul_outerProd_mul]
    _ = ∑ j, outerProd (u j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hsq : Real.sqrt (lam j) * Real.sqrt (lam j) = lam j :=
            Real.mul_self_sqrt (hlam_nn j)
          have hne : Real.sqrt (lam j) ≠ 0 := (Real.sqrt_pos.mpr (hlam_pos j)).ne'
          have h1 : (Real.sqrt (lam j))⁻¹ * lam j * (Real.sqrt (lam j))⁻¹ = 1 := by
            field_simp [hne]
            rw [sq, hsq]
          rw [h1, one_smul]
    _ = 1 := hE.sum_outerProd

/-- When $\bm{F}$ has orthonormal columns ($\bm{F}^{\mathrm{T}} \bm{F} = \mathbf{I}$), its
projection matrix simplifies to $\bm{F} \bm{F}^{\mathrm{T}}$. -/
theorem vectorProjMatrix_of_transpose_mul_self_eq_one [Fintype X] {m : ℕ}
    {F : Matrix X (Fin m) ℝ} (hF : F.transpose * F = 1) :
    vectorProjMatrix F = F * F.transpose := by
  have hinv1 : (1 : Matrix (Fin m) (Fin m) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  rw [vectorProjMatrix_def, hF, hinv1, Matrix.mul_one]

/-- When $\bm{F}$ has orthonormal columns, its projection matrix equals the sum of rank-one outer
products of its columns. -/
theorem vectorProjMatrix_eq_sum_outerProd [Fintype X] {m : ℕ} {F : Matrix X (Fin m) ℝ}
    (hF : F.transpose * F = 1) :
    vectorProjMatrix F = ∑ j : Fin m, outerProd (fun x ↦ F x j) := by
  rw [vectorProjMatrix_of_transpose_mul_self_eq_one hF]
  refine Matrix.ext fun x₁ x₂ ↦ ?_
  simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, outerProd_apply]

/-- When every node's statistic matrix has orthonormal columns, `vectorPrecisionMatrix` coincides
with `orthonormalVectorPrecisionMatrix` applied to the column vectors. -/
theorem vectorPrecisionMatrix_eq_orthonormalVectorPrecisionMatrix [Fintype X] [DecidableEq X]
    {k m : ℕ} (n₀ : ℝ) (n : Fin k → ℝ) {F : Fin k → Matrix X (Fin m) ℝ}
    (hF : ∀ i, (F i).transpose * F i = 1) :
    vectorPrecisionMatrix n₀ n F =
      orthonormalVectorPrecisionMatrix n₀ n (fun i j x ↦ F i x j) := by
  rw [vectorPrecisionMatrix_def, orthonormalVectorPrecisionMatrix_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vectorProjMatrix_eq_sum_outerProd (hF i), Finset.smul_sum]

/-- When $n_0 > 0$, $n_i \ge 0$, and every $\bm{F}_i^{\mathrm{T}} \bm{F}_i$ is invertible, the
vector precision matrix is positive definite. -/
theorem posDef_vectorPrecisionMatrix [Fintype X] [DecidableEq X] {k m : ℕ} {n₀ : ℝ}
    {n : Fin k → ℝ} {F : Fin k → Matrix X (Fin m) ℝ}
    (hF : ∀ i, IsUnit ((F i).transpose * F i)) (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i) :
    (vectorPrecisionMatrix n₀ n F).PosDef := by
  rw [vectorPrecisionMatrix_def]
  exact (PosDef.one.smul hn₀).add_posSemidef
    (posSemidef_sum Finset.univ fun i _ ↦ (posSemidef_vectorProjMatrix (hF i)).smul (hn i))

/-- When $n_0 > 0$ and $n_i \ge 0$, `orthonormalVectorPrecisionMatrix` is positive definite for
arbitrary vectors $\boldsymbol{\mu}_i^{(j)}$. -/
theorem posDef_orthonormalVectorPrecisionMatrix [Finite X] [DecidableEq X] {k m : ℕ} {n₀ : ℝ}
    {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i) (μ : Fin k → Fin m → X → ℝ) :
    (orthonormalVectorPrecisionMatrix n₀ n μ).PosDef := by
  cases nonempty_fintype X
  rw [orthonormalVectorPrecisionMatrix_def]
  refine (PosDef.one.smul hn₀).add_posSemidef ?_
  exact posSemidef_sum Finset.univ fun i _ ↦
    posSemidef_sum Finset.univ fun j _ ↦ (posSemidef_outerProd (μ i j)).smul (hn i)

private theorem vectorPrecisionMatrix_mulVec [Fintype X] [DecidableEq X] {k m : ℕ} (n₀ : ℝ)
    (n : Fin k → ℝ) (F : Fin k → Matrix X (Fin m) ℝ) (v : X → ℝ) :
    vectorPrecisionMatrix n₀ n F *ᵥ v =
      n₀ • v + ∑ i : Fin k, n i • (vectorProjMatrix (F i) *ᵥ v) := by
  rw [vectorPrecisionMatrix_def, add_mulVec, smul_mulVec, one_mulVec, sum_mulVec]
  exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ smul_mulVec (n i) (vectorProjMatrix (F i)) v)

/-- On noiseless observations $\hat{\boldsymbol{\phi}}_0 = \hat{\boldsymbol{\phi}}_i =
\boldsymbol{\phi}$, the sample-size-weighted vector MLE recovers $\boldsymbol{\phi}$ exactly for
arbitrary full-column-rank statistic matrices $\bm{F}_i$. -/
theorem vectorMLE_const_self [Fintype X] [DecidableEq X] {k m : ℕ} {n₀ : ℝ} {n : Fin k → ℝ}
    {F : Fin k → Matrix X (Fin m) ℝ} (hF : ∀ i, IsUnit ((F i).transpose * F i))
    (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i) (φ : X → ℝ) :
    vectorMLE n₀ n F φ (fun _ ↦ φ) = φ := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (posDef_vectorPrecisionMatrix hF hn₀ hn).isUnit
  rw [vectorMLE_def, ← vectorPrecisionMatrix_mulVec, mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, one_mulVec]

/-- Completing the square for the vector Gaussian negative log-likelihood around `vectorMLE` for
arbitrary full-column-rank statistic matrices $\bm{F}_i$. -/
theorem vectorNegLogLikelihood_sub_mle_eq_quadratic [Fintype X] [DecidableEq X] {k m : ℕ} {n₀ : ℝ}
    {n : Fin k → ℝ} {F : Fin k → Matrix X (Fin m) ℝ} (hF : ∀ i, IsUnit ((F i).transpose * F i))
    (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i) (φHat₀ : X → ℝ) (φHat : Fin k → X → ℝ) (φ : X → ℝ) :
    vectorNegLogLikelihood n₀ n F φHat₀ φHat φ -
        vectorNegLogLikelihood n₀ n F φHat₀ φHat (vectorMLE n₀ n F φHat₀ φHat) =
      (1 / 2) * ((φ - vectorMLE n₀ n F φHat₀ φHat) ⬝ᵥ
        (vectorPrecisionMatrix n₀ n F *ᵥ (φ - vectorMLE n₀ n F φHat₀ φHat))) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (posDef_vectorPrecisionMatrix hF hn₀ hn).isUnit
  set est := vectorMLE n₀ n F φHat₀ φHat with hest_def
  set δ := φ - est
  have hest_eq : vectorPrecisionMatrix n₀ n F *ᵥ est =
      n₀ • φHat₀ + ∑ i : Fin k, n i • (vectorProjMatrix (F i) *ᵥ φHat i) := by
    rw [hest_def, vectorMLE_def, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  have hbase : (φHat₀ - φ) ⬝ᵥ (φHat₀ - φ) - (φHat₀ - est) ⬝ᵥ (φHat₀ - est) =
      δ ⬝ᵥ δ - 2 * (δ ⬝ᵥ (φHat₀ - est)) := by
    rw [show φHat₀ - φ = (φHat₀ - est) - δ by ext x; simp [δ]]
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (φHat₀ - est) δ]
    ring
  have hproj : ∀ i : Fin k,
      (φHat i - φ) ⬝ᵥ (vectorProjMatrix (F i) *ᵥ (φHat i - φ)) -
          (φHat i - est) ⬝ᵥ (vectorProjMatrix (F i) *ᵥ (φHat i - est)) =
        δ ⬝ᵥ (vectorProjMatrix (F i) *ᵥ δ) -
          2 * (δ ⬝ᵥ (vectorProjMatrix (F i) *ᵥ (φHat i - est))) := by
    intro i
    have hsym : (φHat i - est) ⬝ᵥ (vectorProjMatrix (F i) *ᵥ δ) =
        δ ⬝ᵥ (vectorProjMatrix (F i) *ᵥ (φHat i - est)) := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose,
        (isSymm_vectorProjMatrix (hF i)).eq]
    rw [show φHat i - φ = (φHat i - est) - δ by ext x; simp [δ], mulVec_sub]
    simp only [sub_dotProduct, dotProduct_sub, hsym]
    ring
  have hres :
      n₀ • (φHat₀ - est) + ∑ i : Fin k, n i • (vectorProjMatrix (F i) *ᵥ (φHat i - est)) = 0 := by
    have h1 :
        n₀ • (φHat₀ - est) + ∑ i : Fin k, n i • (vectorProjMatrix (F i) *ᵥ (φHat i - est)) =
          (n₀ • φHat₀ + ∑ i : Fin k, n i • (vectorProjMatrix (F i) *ᵥ φHat i)) -
            (n₀ • est + ∑ i : Fin k, n i • (vectorProjMatrix (F i) *ᵥ est)) := by
      ext x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        mulVec_sub, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [h1, ← vectorPrecisionMatrix_mulVec, hest_eq, sub_self]
  have hlin :
      n₀ * (δ ⬝ᵥ (φHat₀ - est)) +
        ∑ i : Fin k, n i * (δ ⬝ᵥ (vectorProjMatrix (F i) *ᵥ (φHat i - est))) = 0 := by
    have h0 :
        δ ⬝ᵥ (n₀ • (φHat₀ - est) +
          ∑ i : Fin k, n i • (vectorProjMatrix (F i) *ᵥ (φHat i - est))) = 0 := by
      rw [hres, dotProduct_zero]
    simpa only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_sum] using h0
  rw [vectorNegLogLikelihood_def, vectorNegLogLikelihood_def, vectorPrecisionMatrix_mulVec]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_sum]
  have hsum_diff :
      (∑ i : Fin k, (n i / 2) * ((φHat i - φ) ⬝ᵥ (vectorProjMatrix (F i) *ᵥ (φHat i - φ)))) -
          (∑ i : Fin k,
            (n i / 2) * ((φHat i - est) ⬝ᵥ (vectorProjMatrix (F i) *ᵥ (φHat i - est)))) =
        (1 / 2) * (∑ i : Fin k, n i * (δ ⬝ᵥ (vectorProjMatrix (F i) *ᵥ δ))) -
          ∑ i : Fin k, n i * (δ ⬝ᵥ (vectorProjMatrix (F i) *ᵥ (φHat i - est))) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sub, hproj i]
    ring
  calc
    (n₀ / 2) * ((φHat₀ - φ) ⬝ᵥ (φHat₀ - φ)) +
        ∑ i : Fin k, (n i / 2) * ((φHat i - φ) ⬝ᵥ (vectorProjMatrix (F i) *ᵥ (φHat i - φ))) -
      ((n₀ / 2) * ((φHat₀ - est) ⬝ᵥ (φHat₀ - est)) +
        ∑ i : Fin k, (n i / 2) * ((φHat i - est) ⬝ᵥ (vectorProjMatrix (F i) *ᵥ (φHat i - est))))
        = (n₀ / 2) * ((φHat₀ - φ) ⬝ᵥ (φHat₀ - φ) - (φHat₀ - est) ⬝ᵥ (φHat₀ - est)) +
            ((∑ i : Fin k,
                (n i / 2) * ((φHat i - φ) ⬝ᵥ (vectorProjMatrix (F i) *ᵥ (φHat i - φ)))) -
              ∑ i : Fin k,
                (n i / 2) * ((φHat i - est) ⬝ᵥ (vectorProjMatrix (F i) *ᵥ (φHat i - est)))) := by
          ring
    _ = (n₀ / 2) * (δ ⬝ᵥ δ - 2 * (δ ⬝ᵥ (φHat₀ - est))) +
          ((1 / 2) * (∑ i : Fin k, n i * (δ ⬝ᵥ (vectorProjMatrix (F i) *ᵥ δ))) -
            ∑ i : Fin k, n i * (δ ⬝ᵥ (vectorProjMatrix (F i) *ᵥ (φHat i - est)))) := by
          rw [hbase, hsum_diff]
    _ = (1 / 2) * (n₀ * (δ ⬝ᵥ δ) +
            ∑ i : Fin k, n i * (δ ⬝ᵥ (vectorProjMatrix (F i) *ᵥ δ))) -
          (n₀ * (δ ⬝ᵥ (φHat₀ - est)) +
            ∑ i : Fin k, n i * (δ ⬝ᵥ (vectorProjMatrix (F i) *ᵥ (φHat i - est)))) := by ring
    _ = (1 / 2) * (n₀ * (δ ⬝ᵥ δ) +
          ∑ i : Fin k, n i * (δ ⬝ᵥ (vectorProjMatrix (F i) *ᵥ δ))) := by rw [hlin, sub_zero]

/-- `vectorMLE` globally minimizes the vector Gaussian negative log-likelihood for arbitrary
full-column-rank statistic matrices $\bm{F}_i$. -/
theorem vectorNegLogLikelihood_mle_le [Fintype X] [DecidableEq X] {k m : ℕ} {n₀ : ℝ}
    {n : Fin k → ℝ} {F : Fin k → Matrix X (Fin m) ℝ} (hF : ∀ i, IsUnit ((F i).transpose * F i))
    (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i) (φHat₀ : X → ℝ) (φHat : Fin k → X → ℝ) (φ : X → ℝ) :
    vectorNegLogLikelihood n₀ n F φHat₀ φHat (vectorMLE n₀ n F φHat₀ φHat) ≤
      vectorNegLogLikelihood n₀ n F φHat₀ φHat φ := by
  have hdiff := vectorNegLogLikelihood_sub_mle_eq_quadratic hF hn₀ hn φHat₀ φHat φ
  have hpsd := (posDef_vectorPrecisionMatrix hF hn₀ hn).posSemidef
  have hquad :
      0 ≤ (φ - vectorMLE n₀ n F φHat₀ φHat) ⬝ᵥ
        (vectorPrecisionMatrix n₀ n F *ᵥ (φ - vectorMLE n₀ n F φHat₀ φHat)) := by
    simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg (φ - vectorMLE n₀ n F φHat₀ φHat)
  linarith

/-- Concrete counterexample showing that omitting the sample-size weight $n_i$ inside the second
sum of `vectorMLELiteral` produces a biased estimator (`2 / 3 ≠ 1`) even on noiseless
observations, whereas `vectorMLE` recovers $\boldsymbol{\phi}^*$ exactly. -/
theorem vectorMLELiteral_biased_counterexample :
    ∃ (n₀ : ℝ) (n : Fin 1 → ℝ) (F : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) (φStar : Fin 1 → ℝ),
      0 < n₀ ∧ (∀ i, 0 < n i) ∧ (∀ i, (F i).transpose * F i = 1) ∧
      vectorMLE n₀ n F φStar (fun _ ↦ φStar) = φStar ∧
      vectorMLELiteral n₀ n F φStar (fun _ ↦ φStar) 0 = 2 / 3 ∧
      vectorMLELiteral n₀ n F φStar (fun _ ↦ φStar) ≠ φStar := by
  let n₀ : ℝ := 1
  let n : Fin 1 → ℝ := ![2]
  let F : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let φStar : Fin 1 → ℝ := fun _ ↦ 1
  have hF_ortho : ∀ i, (F i).transpose * F i = 1 := fun _ ↦ by simp [F]
  have hF_unit : ∀ i, IsUnit ((F i).transpose * F i) := fun i ↦ by
    rw [hF_ortho i]
    exact isUnit_one
  have hP : vectorPrecisionMatrix n₀ n F = (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [vectorPrecisionMatrix_def, Fin.sum_univ_one]
    have hproj : vectorProjMatrix (F 0) = 1 := by
      rw [vectorProjMatrix_of_transpose_mul_self_eq_one (hF_ortho 0)]
      simp [F]
    rw [hproj]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i; fin_cases j
    simp [n₀, n]
    norm_num
  have hPinv : (vectorPrecisionMatrix n₀ n F)⁻¹ = (3⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hP]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  have hlit : vectorMLELiteral n₀ n F φStar (fun _ ↦ φStar) 0 = 2 / 3 := by
    rw [vectorMLELiteral_def, hPinv, Fin.sum_univ_one]
    have hproj : vectorProjMatrix (F 0) = 1 := by
      rw [vectorProjMatrix_of_transpose_mul_self_eq_one (hF_ortho 0)]
      simp [F]
    rw [hproj, one_mulVec, smul_mulVec, one_mulVec]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, n₀, φStar]
    norm_num
  refine ⟨n₀, n, F, φStar, by norm_num [n₀], fun i ↦ by fin_cases i; norm_num [n], hF_ortho,
    vectorMLE_const_self hF_unit (by norm_num [n₀]) (fun i ↦ by fin_cases i; norm_num [n]) φStar,
    hlit, ?_⟩
  intro hEq
  have h0 := congr_fun hEq 0
  rw [hlit] at h0
  norm_num [φStar] at h0

end VectorMLETheory

/-! ### Part 2: Spectral reduction, Lagrange stationarity, and Ky Fan single-node optimality -/

section VectorSpectralAndKyFan

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- When every node's orthonormal columns are chosen from an orthonormal eigenbasis, the
orthonormal vector precision matrix is diagonal in that eigenbasis. -/
theorem IsOrthonormalEigenbasis.orthonormalVectorPrecisionMatrix_eq_sum {d k m : ℕ}
    {H : Matrix X X ℝ} {lam : Fin d → ℝ} {v : Fin d → X → ℝ}
    (hE : IsOrthonormalEigenbasis H lam v) (n₀ : ℝ) (n : Fin k → ℝ) (c : Fin k → Fin m → Fin d) :
    orthonormalVectorPrecisionMatrix n₀ n (fun i j ↦ v (c i j)) =
      ∑ l : Fin d,
        (n₀ + ∑ i : Fin k, ∑ _ ∈ Finset.univ.filter (fun j ↦ c i j = l), n i) •
          outerProd (v l) := by
  rw [orthonormalVectorPrecisionMatrix_def, ← hE.sum_outerProd, Finset.smul_sum]
  have hinner : ∀ i : Fin k,
      (∑ j : Fin m, n i • outerProd (v (c i j))) =
        ∑ l : Fin d,
          (∑ _ ∈ Finset.univ.filter (fun j ↦ c i j = l), n i) • outerProd (v l) := by
    intro i
    have hfiber := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := c i) (fun _ _ ↦ Finset.mem_univ _) (f := fun j ↦ n i • outerProd (v (c i j)))
    rw [← hfiber]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(Finset.mem_filter.mp hj).2]
  have hgroup :
      (∑ i : Fin k, ∑ j : Fin m, n i • outerProd (v (c i j))) =
        ∑ l : Fin d,
          (∑ i : Fin k, ∑ _ ∈ Finset.univ.filter (fun j ↦ c i j = l), n i) •
            outerProd (v l) := by
    calc
      (∑ i : Fin k, ∑ j : Fin m, n i • outerProd (v (c i j)))
          = ∑ i : Fin k, ∑ l : Fin d,
              (∑ _ ∈ Finset.univ.filter (fun j ↦ c i j = l), n i) • outerProd (v l) :=
            Finset.sum_congr rfl fun i _ ↦ hinner i
      _ = ∑ l : Fin d, ∑ i : Fin k,
            (∑ _ ∈ Finset.univ.filter (fun j ↦ c i j = l), n i) • outerProd (v l) :=
            Finset.sum_comm
      _ = ∑ l : Fin d,
            (∑ i : Fin k, ∑ _ ∈ Finset.univ.filter (fun j ↦ c i j = l), n i) •
              outerProd (v l) :=
            Finset.sum_congr rfl fun l _ ↦ (Finset.sum_smul ..).symm
  rw [hgroup, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [add_smul]

/-- Inverse of the orthonormal vector precision matrix under an eigenvector allocation. -/
theorem IsOrthonormalEigenbasis.orthonormalVectorPrecisionMatrix_inv_eq_sum {d k m : ℕ}
    {H : Matrix X X ℝ} {lam : Fin d → ℝ} {v : Fin d → X → ℝ}
    (hE : IsOrthonormalEigenbasis H lam v) {n₀ : ℝ} {n : Fin k → ℝ} (hn₀ : 0 < n₀)
    (hn : ∀ i, 0 ≤ n i) (c : Fin k → Fin m → Fin d) :
    (orthonormalVectorPrecisionMatrix n₀ n (fun i j ↦ v (c i j)))⁻¹ =
      ∑ l : Fin d,
        (n₀ + ∑ i : Fin k, ∑ _ ∈ Finset.univ.filter (fun j ↦ c i j = l), n i)⁻¹ •
          outerProd (v l) := by
  rw [hE.orthonormalVectorPrecisionMatrix_eq_sum n₀ n c]
  refine hE.sum_smul_outerProd_inv fun l ↦ ?_
  have hsum :
      0 ≤ ∑ i : Fin k, ∑ _ ∈ Finset.univ.filter (fun j ↦ c i j = l), n i :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ hn i
  linarith

/-- Spectral reduction of the vector-transmission trace objective under eigenvector allocations. -/
theorem trace_mul_orthonormalVectorPrecisionMatrix_inv_eq_discreteVectorEPR {d k m : ℕ}
    {H : Matrix X X ℝ} {lam : Fin d → ℝ} {v : Fin d → X → ℝ}
    (hE : IsOrthonormalEigenbasis H lam v) {n₀ : ℝ} {n : Fin k → ℝ} (hn₀ : 0 < n₀)
    (hn : ∀ i, 0 ≤ n i) (c : Fin k → Fin m → Fin d) :
    (H * (orthonormalVectorPrecisionMatrix n₀ n (fun i j ↦ v (c i j)))⁻¹).trace =
      discreteVectorEPR lam n₀ n c := by
  rw [hE.orthonormalVectorPrecisionMatrix_inv_eq_sum hn₀ hn c, hE.spectral,
    hE.sum_smul_outerProd_mul, hE.trace_sum_smul_outerProd, discreteVectorEPR_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [div_eq_mul_inv]

/-- Signed eigenvector allocations `s i j • v (c i j)` with `s i j ^ 2 = 1` yield the same
discrete vector EPR objective as `v (c i j)`. -/
theorem trace_mul_orthonormalVectorPrecisionMatrix_inv_of_signed_eigenvectors {d k m : ℕ}
    {H : Matrix X X ℝ} {lam : Fin d → ℝ} {v : Fin d → X → ℝ}
    (hE : IsOrthonormalEigenbasis H lam v) {n₀ : ℝ} {n : Fin k → ℝ} (hn₀ : 0 < n₀)
    (hn : ∀ i, 0 ≤ n i) (c : Fin k → Fin m → Fin d) {s : Fin k → Fin m → ℝ}
    (hs : ∀ i j, s i j ^ 2 = 1) :
    (H * (orthonormalVectorPrecisionMatrix n₀ n (fun i j ↦ s i j • v (c i j)))⁻¹).trace =
      discreteVectorEPR lam n₀ n c := by
  have hprec :
      orthonormalVectorPrecisionMatrix n₀ n (fun i j ↦ s i j • v (c i j)) =
        orthonormalVectorPrecisionMatrix n₀ n (fun i j ↦ v (c i j)) := by
    simp only [orthonormalVectorPrecisionMatrix_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [outerProd_smul, hs i j, one_smul]
  rw [hprec]
  exact trace_mul_orthonormalVectorPrecisionMatrix_inv_eq_discreteVectorEPR hE hn₀ hn c

/-- Every eigenvector allocation satisfies the first-order Lagrange stationarity equation
`A⁻¹ H A⁻¹ μ_i^{(j)} = ξ_{i,j} μ_i^{(j)}` for the orthonormalized vector trace objective. -/
theorem vectorLagrangeStationarity_of_eigenvector_allocation {d k m : ℕ} {H : Matrix X X ℝ}
    {lam : Fin d → ℝ} {v : Fin d → X → ℝ} (hE : IsOrthonormalEigenbasis H lam v)
    {n₀ : ℝ} {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i) (c : Fin k → Fin m → Fin d)
    (i : Fin k) (j : Fin m) :
    ((orthonormalVectorPrecisionMatrix n₀ n (fun a b ↦ v (c a b)))⁻¹ * H *
        (orthonormalVectorPrecisionMatrix n₀ n (fun a b ↦ v (c a b)))⁻¹) *ᵥ v (c i j) =
      (lam (c i j) /
        (n₀ + ∑ a : Fin k, ∑ _ ∈ Finset.univ.filter (fun b ↦ c a b = c i j), n a) ^ 2) •
        v (c i j) := by
  rw [hE.orthonormalVectorPrecisionMatrix_inv_eq_sum hn₀ hn c, hE.spectral,
    hE.sum_smul_outerProd_mul, hE.sum_smul_outerProd_mul, hE.sum_smul_outerProd_mulVec]
  congr 1
  rw [div_eq_mul_inv, ← inv_pow]
  ring

omit [DecidableEq X] in
private theorem sum_outerProd_mul_self_of_orthonormal {m : ℕ} {μ : Fin m → X → ℝ}
    (hμ : ∀ j₁ j₂ : Fin m, μ j₁ ⬝ᵥ μ j₂ = if j₁ = j₂ then 1 else 0) :
    (∑ j : Fin m, outerProd (μ j)) * (∑ j : Fin m, outerProd (μ j)) =
      ∑ j : Fin m, outerProd (μ j) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.mul_sum]
  calc
    ∑ j₂ : Fin m, outerProd (μ j₁) * outerProd (μ j₂)
        = ∑ j₂ : Fin m, if j₁ = j₂ then outerProd (μ j₁) else 0 := by
          refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
          split_ifs with h
          · subst h
            rw [outerProd_mul_outerProd_self, hμ j₁ j₁]
            simp
          · exact outerProd_mul_outerProd_of_ortho (by simp [hμ j₁ j₂, h])
    _ = outerProd (μ j₁) := by simp

private theorem singleNode_vector_precision_inv {m : ℕ} {n₀ n₁ : ℝ} (hn₀ : n₀ ≠ 0)
    (hn01 : n₀ + n₁ ≠ 0) {μ : Fin m → X → ℝ}
    (hμ : ∀ j₁ j₂ : Fin m, μ j₁ ⬝ᵥ μ j₂ = if j₁ = j₂ then 1 else 0) :
    (orthonormalVectorPrecisionMatrix n₀ ![n₁] ![μ])⁻¹ =
      n₀⁻¹ • (1 : Matrix X X ℝ) -
        (n₁ / (n₀ * (n₀ + n₁))) • (∑ j : Fin m, outerProd (μ j)) := by
  set P : Matrix X X ℝ := ∑ j : Fin m, outerProd (μ j)
  have hP : P * P = P := sum_outerProd_mul_self_of_orthonormal hμ
  have hA : orthonormalVectorPrecisionMatrix n₀ ![n₁] ![μ] =
      n₀ • (1 : Matrix X X ℝ) + n₁ • P := by
    rw [orthonormalVectorPrecisionMatrix_def, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero, P, Finset.smul_sum]
  rw [hA]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hP, smul_smul, smul_smul,
    smul_smul, smul_smul, mul_inv_cancel₀ hn₀, one_smul]
  have hcoeff :
      n₁ * n₀⁻¹ - n₀ * (n₁ / (n₀ * (n₀ + n₁))) - n₁ * (n₁ / (n₀ * (n₀ + n₁))) = 0 := by
    field_simp
    ring
  calc
    (1 : Matrix X X ℝ) - (n₀ * (n₁ / (n₀ * (n₀ + n₁)))) • P +
        ((n₁ * n₀⁻¹) • P - (n₁ * (n₁ / (n₀ * (n₀ + n₁)))) • P)
        = (1 : Matrix X X ℝ) +
            (n₁ * n₀⁻¹ - n₀ * (n₁ / (n₀ * (n₀ + n₁))) -
              n₁ * (n₁ / (n₀ * (n₀ + n₁)))) • P := by
          simp only [sub_smul]
          abel
    _ = 1 := by rw [hcoeff, zero_smul, add_zero]

private theorem card_filter_val_lt {d m : ℕ} (hmd : m ≤ d) :
    (Finset.univ.filter (fun l : Fin d ↦ l.val < m)).card = m := by
  have hbij :
      (Finset.univ : Finset (Fin m)).card =
        (Finset.univ.filter (fun l : Fin d ↦ l.val < m)).card := by
    refine Finset.card_bij (fun j _ ↦ (⟨j.val, lt_of_lt_of_le j.isLt hmd⟩ : Fin d)) ?_ ?_ ?_
    · intro j _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
    · intro j₁ _ j₂ _ h
      exact Fin.ext (congr_arg (Fin.val (n := d)) h)
    · intro l hl
      have hlt : l.val < m := (Finset.mem_filter.mp hl).2
      exact ⟨⟨l.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [← hbij, Finset.card_fin]

/-- Ky Fan global optimality for single-node vector transmission (`k = 1`): selecting the top $m$
eigenvectors achieves the global minimum of the orthonormalized vector trace objective over all
orthonormal $m$-frames $\boldsymbol{\mu}$. -/
theorem singleNode_vector_trace_inv_ge_top_eigenvectors {d m : ℕ} (hmd : m ≤ d)
    {H : Matrix X X ℝ} {lam : Fin d → ℝ} {v : Fin d → X → ℝ}
    (hE : IsOrthonormalEigenbasis H lam v) (hlam : Antitone lam)
    {n₀ n₁ : ℝ} (hn₀ : 0 < n₀) (hn₁ : 0 ≤ n₁)
    {μ : Fin m → X → ℝ}
    (hμ : ∀ j₁ j₂ : Fin m, μ j₁ ⬝ᵥ μ j₂ = if j₁ = j₂ then 1 else 0) :
    (∑ l : Fin d, if l.val < m then lam l / (n₀ + n₁) else lam l / n₀) ≤
      (H * (orthonormalVectorPrecisionMatrix n₀ ![n₁] ![μ])⁻¹).trace := by
  have hn01 : n₀ + n₁ ≠ 0 := by linarith
  have hcoeff_nn : 0 ≤ n₁ / (n₀ * (n₀ + n₁)) := div_nonneg hn₁ (by positivity)
  set P : Matrix X X ℝ := ∑ j : Fin m, outerProd (μ j)
  have htr_rhs :
      (H * (orthonormalVectorPrecisionMatrix n₀ ![n₁] ![μ])⁻¹).trace =
        (∑ l : Fin d, lam l / n₀) - (n₁ / (n₀ * (n₀ + n₁))) * (H * P).trace := by
    rw [singleNode_vector_precision_inv hn₀.ne' hn01 hμ, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul, trace_smul, smul_eq_mul,
      smul_eq_mul, hE.spectral, hE.trace_sum_smul_outerProd, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [div_eq_inv_mul]
  have htr_lhs :
      (∑ l : Fin d, if l.val < m then lam l / (n₀ + n₁) else lam l / n₀) =
        (∑ l : Fin d, lam l / n₀) -
          (n₁ / (n₀ * (n₀ + n₁))) * (∑ l : Fin d, if l.val < m then lam l else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs
    · have hne₀ : n₀ ≠ 0 := hn₀.ne'
      field_simp [hne₀, hn01]
      ring
    · ring
  rw [htr_rhs, htr_lhs]
  set w : Fin d → ℝ := fun l ↦ ∑ j : Fin m, (v l ⬝ᵥ μ j) ^ 2
  have hHP : (H * P).trace = ∑ l : Fin d, lam l * w l := by
    calc
      (H * P).trace = (∑ j : Fin m, H * outerProd (μ j)).trace := by
            rw [Finset.mul_sum]
      _ = ∑ j : Fin m, (H * outerProd (μ j)).trace := trace_sum _ _
      _ = ∑ j : Fin m, μ j ⬝ᵥ (H *ᵥ μ j) :=
            Finset.sum_congr rfl fun j _ ↦ trace_mul_outerProd H (μ j)
      _ = ∑ j : Fin m, ∑ l : Fin d, lam l * (v l ⬝ᵥ μ j) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hE.spectral, sum_mulVec, dotProduct_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_outerProd_mulVec]
      _ = ∑ l : Fin d, ∑ j : Fin m, lam l * (v l ⬝ᵥ μ j) ^ 2 := Finset.sum_comm
      _ = ∑ l : Fin d, lam l * w l :=
            Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum ..).symm
  have hw_nn : ∀ l : Fin d, 0 ≤ w l := fun l ↦
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hw_le_one : ∀ l : Fin d, w l ≤ 1 := by
    intro l
    let proj : X → ℝ := ∑ j : Fin m, (v l ⬝ᵥ μ j) • μ j
    have hvp : v l ⬝ᵥ proj = w l := by
      simp only [proj, dotProduct_sum, dotProduct_smul, smul_eq_mul, w, sq]
    have hpp : proj ⬝ᵥ proj = w l := by
      simp only [proj, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, w]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.mul_sum]
      calc
        ∑ j₂ : Fin m, (v l ⬝ᵥ μ j₁) * ((v l ⬝ᵥ μ j₂) * (μ j₂ ⬝ᵥ μ j₁))
            = ∑ j₂ : Fin m, if j₂ = j₁ then (v l ⬝ᵥ μ j₁) ^ 2 else 0 := by
              refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
              rw [hμ j₂ j₁]
              split_ifs with h
              · subst h; ring
              · ring
        _ = (v l ⬝ᵥ μ j₁) ^ 2 := by simp
    have hnonneg : 0 ≤ (v l - proj) ⬝ᵥ (v l - proj) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hexpand : (v l - proj) ⬝ᵥ (v l - proj) = 1 - w l := by
      simp only [sub_dotProduct, dotProduct_sub, hE.dotProduct_self l, dotProduct_comm proj (v l),
        hvp, hpp]
      ring
    linarith
  have hw_sum : ∑ l : Fin d, w l = (m : ℝ) := by
    calc
      ∑ l : Fin d, w l = ∑ j : Fin m, ∑ l : Fin d, (v l ⬝ᵥ μ j) ^ 2 := Finset.sum_comm
      _ = ∑ j : Fin m, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have h1 : μ j ⬝ᵥ ((∑ l : Fin d, outerProd (v l)) *ᵥ μ j) = 1 := by
              rw [hE.sum_outerProd, one_mulVec, hμ j j]
              simp
            rw [sum_mulVec, dotProduct_sum] at h1
            simp_rw [dotProduct_outerProd_mulVec] at h1
            exact h1
      _ = (m : ℝ) := by simp
  have hkyfan : (H * P).trace ≤ ∑ l : Fin d, if l.val < m then lam l else 0 := by
    rw [hHP]
    by_cases hmlt : m < d
    · let c : ℝ := lam ⟨m, hmlt⟩
      have hcount : ∑ l : Fin d, (if l.val < m then (1 : ℝ) else 0) = (m : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_val_lt hmd]
      have hdiff :
          (∑ l : Fin d, if l.val < m then lam l else 0) - ∑ l : Fin d, lam l * w l =
            ∑ l : Fin d,
              if l.val < m then (lam l - c) * (1 - w l) else (c - lam l) * w l := by
        have hrhs :
            (∑ l : Fin d,
                if l.val < m then (lam l - c) * (1 - w l) else (c - lam l) * w l) =
              (∑ l : Fin d, if l.val < m then lam l else 0) - (∑ l : Fin d, lam l * w l) -
                c * (∑ l : Fin d, if l.val < m then (1 : ℝ) else 0) +
                c * (∑ l : Fin d, w l) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          split_ifs <;> ring
        rw [hrhs, hcount, hw_sum]
        ring
      have hnonneg :
          0 ≤ ∑ l : Fin d,
            if l.val < m then (lam l - c) * (1 - w l) else (c - lam l) * w l := by
        refine Finset.sum_nonneg fun l _ ↦ ?_
        split_ifs with hl
        · have hle : l ≤ (⟨m, hmlt⟩ : Fin d) := Fin.le_iff_val_le_val.mpr (le_of_lt hl)
          exact mul_nonneg (sub_nonneg.mpr (hlam hle)) (sub_nonneg.mpr (hw_le_one l))
        · have hle : (⟨m, hmlt⟩ : Fin d) ≤ l := Fin.le_iff_val_le_val.mpr (not_lt.mp hl)
          exact mul_nonneg (sub_nonneg.mpr (hlam hle)) (hw_nn l)
      linarith
    · have hmeq : m = d := le_antisymm hmd (not_lt.mp hmlt)
      have hsum_zero : ∑ l : Fin d, (1 - w l) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
          hw_sum, hmeq, sub_self]
      have hall_one : ∀ l : Fin d, w l = 1 := by
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg
          (fun l _ ↦ sub_nonneg.mpr (hw_le_one l))).mp hsum_zero
        intro l
        linarith [h0 l (Finset.mem_univ l)]
      have heq : ∑ l : Fin d, lam l * w l = ∑ l : Fin d, if l.val < m then lam l else 0 := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hlt : l.val < m := hmeq ▸ l.isLt
        rw [hall_one l, mul_one, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
      exact heq.le
  linarith [mul_le_mul_of_nonneg_left hkyfan hcoeff_nn]

/-- Non-uniqueness of single-node vector minimizers for $m = 2$: rotating the top two eigenvectors
by $\pi / 4$ produces a non-eigenvector orthonormal $2$-frame with the exact same precision matrix
and the exact same global minimum trace objective. -/
theorem singleNode_vector_nonunique_of_two_le {d : ℕ} (hd : 2 ≤ d)
    {H : Matrix X X ℝ} {lam : Fin d → ℝ} {v : Fin d → X → ℝ}
    (hE : IsOrthonormalEigenbasis H lam v) (hlam : Antitone lam)
    {n₀ n₁ : ℝ} (hn₀ : 0 < n₀) (hn₁ : 0 ≤ n₁) :
    ∃ μ : Fin 2 → X → ℝ,
      (∀ j₁ j₂ : Fin 2, μ j₁ ⬝ᵥ μ j₂ = if j₁ = j₂ then 1 else 0) ∧
      (H * (orthonormalVectorPrecisionMatrix n₀ ![n₁] ![μ])⁻¹).trace =
        (∑ l : Fin d, if l.val < 2 then lam l / (n₀ + n₁) else lam l / n₀) ∧
      (∀ μ' : Fin 2 → X → ℝ,
        (∀ j₁ j₂ : Fin 2, μ' j₁ ⬝ᵥ μ' j₂ = if j₁ = j₂ then 1 else 0) →
        (H * (orthonormalVectorPrecisionMatrix n₀ ![n₁] ![μ])⁻¹).trace ≤
          (H * (orthonormalVectorPrecisionMatrix n₀ ![n₁] ![μ'])⁻¹).trace) ∧
      (∀ l : Fin d, μ 0 ≠ v l ∧ μ 0 ≠ -(v l)) := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  let v0 : X → ℝ := v i0
  let v1 : X → ℝ := v i1
  have hv00 : v0 ⬝ᵥ v0 = 1 := hE.dotProduct_self i0
  have hv11 : v1 ⬝ᵥ v1 = 1 := hE.dotProduct_self i1
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hv01 : v0 ⬝ᵥ v1 = 0 := by simp [v0, v1, hE.ortho, h01]
  have hv10 : v1 ⬝ᵥ v0 = 0 := by rw [dotProduct_comm, hv01]
  let μ₀ : X → ℝ := (1 / Real.sqrt 2) • (v0 + v1)
  let μ₁ : X → ℝ := (1 / Real.sqrt 2) • (v0 - v1)
  let μ : Fin 2 → X → ℝ := ![μ₀, μ₁]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hμ_ortho : ∀ j₁ j₂ : Fin 2, μ j₁ ⬝ᵥ μ j₂ = if j₁ = j₂ then 1 else 0 := by
    intro j₁ j₂
    fin_cases j₁ <;> fin_cases j₂
    · change μ₀ ⬝ᵥ μ₀ = if (0 : Fin 2) = 0 then 1 else 0
      simp only [μ₀, smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add,
        smul_eq_mul, hv00, hv01, hv10, hv11, ↓reduceIte]
      field_simp [h2ne]
      linarith [h2]
    · change μ₀ ⬝ᵥ μ₁ = if (0 : Fin 2) = 1 then 1 else 0
      simp only [μ₀, μ₁, smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_sub,
        smul_eq_mul, hv00, hv01, hv10, hv11]
      ring_nf
      simp
    · change μ₁ ⬝ᵥ μ₀ = if (1 : Fin 2) = 0 then 1 else 0
      simp only [μ₀, μ₁, smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_add,
        smul_eq_mul, hv00, hv01, hv10, hv11]
      ring_nf
      simp
    · change μ₁ ⬝ᵥ μ₁ = if (1 : Fin 2) = 1 then 1 else 0
      simp only [μ₁, smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub,
        smul_eq_mul, hv00, hv01, hv10, hv11, ↓reduceIte]
      field_simp [h2ne]
      linarith [h2]
  have hsum_proj : outerProd μ₀ + outerProd μ₁ = outerProd v0 + outerProd v1 := by
    refine Matrix.ext fun x₁ x₂ ↦ ?_
    simp only [Matrix.add_apply, outerProd_apply, μ₀, μ₁, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, smul_eq_mul]
    field_simp [h2ne]
    rw [h2]
    ring
  have hprec_eq :
      orthonormalVectorPrecisionMatrix n₀ ![n₁] ![μ] =
        orthonormalVectorPrecisionMatrix n₀ ![n₁] ![fun j : Fin 2 ↦ v ⟨j.val, by omega⟩] := by
    simp only [orthonormalVectorPrecisionMatrix_def, Fin.sum_univ_one, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, μ, ← smul_add, Fin.val_zero, Fin.val_one]
    rw [hsum_proj]
  let c : Fin 1 → Fin 2 → Fin d := fun _ j ↦ ⟨j.val, by omega⟩
  have htr_eq :
      (H * (orthonormalVectorPrecisionMatrix n₀ ![n₁] ![μ])⁻¹).trace =
        ∑ l : Fin d, if l.val < 2 then lam l / (n₀ + n₁) else lam l / n₀ := by
    rw [hprec_eq]
    have hfun : (![fun j : Fin 2 ↦ v ⟨j.val, by omega⟩] : Fin 1 → Fin 2 → X → ℝ) =
        fun i j ↦ v (c i j) := by
      ext i j x
      fin_cases i
      rfl
    rw [hfun, trace_mul_orthonormalVectorPrecisionMatrix_inv_eq_discreteVectorEPR hE hn₀
      (fun i ↦ by fin_cases i; exact hn₁) c, discreteVectorEPR_def]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Finset.sum_filter, Fin.sum_univ_two, c,
      Fin.val_zero, Fin.val_one]
    by_cases hl : l.val < 2
    · have hl01 : l = i0 ∨ l = i1 := by
        cases hval : l.val with
        | zero => exact Or.inl (Fin.ext hval)
        | succ k =>
          have hk : k = 0 := by omega
          exact Or.inr (Fin.ext (by simp [i1, hval, hk]))
      rcases hl01 with rfl | rfl
      · simp [i0, i1, h01.symm]
      · simp [i0, i1, h01]
    · have hne0 : i0 ≠ l := fun h ↦ hl (by rw [← h]; simp [i0])
      have hne1 : i1 ≠ l := fun h ↦ hl (by rw [← h]; simp [i1])
      simp [i0, i1, hl, hne0, hne1]
  have hglobal :
      ∀ μ' : Fin 2 → X → ℝ,
        (∀ j₁ j₂ : Fin 2, μ' j₁ ⬝ᵥ μ' j₂ = if j₁ = j₂ then 1 else 0) →
        (H * (orthonormalVectorPrecisionMatrix n₀ ![n₁] ![μ])⁻¹).trace ≤
          (H * (orthonormalVectorPrecisionMatrix n₀ ![n₁] ![μ'])⁻¹).trace :=
    fun μ' hμ' ↦ htr_eq ▸ singleNode_vector_trace_inv_ge_top_eigenvectors hd hE hlam hn₀ hn₁ hμ'
  refine ⟨μ, hμ_ortho, htr_eq, hglobal, fun l ↦ ?_⟩
  have hdot : (μ 0 ⬝ᵥ v0) ^ 2 = 1 / 2 := by
    have h1 : μ 0 ⬝ᵥ v0 = 1 / Real.sqrt 2 := by
      simp only [μ, Matrix.cons_val_zero, μ₀, smul_dotProduct, add_dotProduct, smul_eq_mul,
        hv00, hv10, add_zero, mul_one]
    rw [h1, div_pow, one_pow, h2]
  have hnot : ∀ s : ℝ, s ^ 2 = 1 → μ 0 ≠ s • v l := by
    intro s hs hEq
    have hsq : (μ 0 ⬝ᵥ v0) ^ 2 = (v l ⬝ᵥ v0) ^ 2 := by
      rw [hEq, smul_dotProduct, smul_eq_mul, mul_pow, hs, one_mul]
    rw [hdot, hE.ortho l ⟨0, by omega⟩] at hsq
    split_ifs at hsq <;> norm_num at hsq
  exact ⟨by simpa using hnot 1 (by norm_num), by simpa using hnot (-1) (by norm_num)⟩

end VectorSpectralAndKyFan

end Papers.arxiv_2205_06515
