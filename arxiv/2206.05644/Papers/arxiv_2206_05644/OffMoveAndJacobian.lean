module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ildebrando Magnani, "Monte Carlo with Soft
   Constraints: the Surface Augmented Sampler", arXiv:2206.05644 (v4),
   https://arxiv.org/abs/2206.05644. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05644.Defs
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse

/-!
# Off-Move Proposal Densities and Surface Projection Jacobian

Formalization of SVD-based Moore-Penrose pseudoinverse identities for the degenerate normal
covariance matrix, existence of compact SVDs and orthonormal tangent frames, orthogonal
tangent-normal decomposition, equivalence of the three Off-move proposal density formulas, and
the linearized surface projection Jacobian factor for Ildebrando Magnani's *Surface Augmented
Sampler* (`arXiv:2206.05644v4`).

## Main declarations

* `Papers.arxiv_2206_05644.transpose_mul_normalPseudoinverse`,
  `normalPseudoinverse_transpose_mul`, `transpose_mul_normalPseudoinverse_eq_zero_of_ortho`,
  `normalPseudoinverseFromSVD_eq_mul_inv`:
  left/right inverse, orthogonality, and SVD-independence properties of $N_x = U \Sigma^{-1} V^T$.
* `Papers.arxiv_2206_05644.offNormalCov_eq_svd`, `offNormalCov_posSemidef`,
  `offNormalCovPinv`, `offNormalCovPseudoDet`, `offNormalCovPinv_isMoorePenrose`,
  `offNormalCovPinv_eq_covariancePseudoInverse`, `offNormalCovPinv_eq_gram`,
  `sqrt_det_gram_eq_prod_singularValues`, `offNormalCovPseudoDet_eq`,
  `gram_mulVec_normalStep_quad`, `norm_transpose_mulVec_normalStep`:
  spectral, Gram, and canonical `Matrix.covariancePseudoInverse` characterizations of the
  degenerate normal covariance $C$, its Moore-Penrose pseudoinverse $C^+$, its pseudo-determinant
  $\det^*(C)$, and the Euclidean normal step norm.
* `Papers.arxiv_2206_05644.exists_compactSVD_of_posDef`, `finrank_tangentSubspace`,
  `finrank_normalSubspace`, `exists_isOrthonormalTangentBasis`, `orthogonal_decomp_tangent_normal`:
  full-column-rank SVD and orthonormal tangent-frame existence, subspace dimensions, and unique
  orthogonal decomposition $z = v' + w'$ into $\mathcal{T}_x \oplus \mathcal{N}_x$.
* `Papers.arxiv_2206_05644.offNormalDensityCov_eq_gram`,
  `offNormalDensityGram_eq_coord`, `offTangentDensity_eq_coord`,
  `offProposalDensity_eq_coord`: equivalence of the covariance, Gram, and singular-value
  coordinate forms of the Off-move proposal density $h_{21}(x, y)$.
* `Papers.arxiv_2206_05644.linearized_tangent_step_eq`,
  `projection_jacobian_det_eq`, `linearized_projection_jacobian_inv`,
  `jacobian_factor_symm`: linearized projection map relation $(T_x^T T_y) c = a$, inverse matrix
  characterization, and symmetry $\det(T_y^T T_x) = \det(T_x^T T_y)$ of the Jacobian factor.
* `Papers.arxiv_2206_05644.offMove_joint_witness`: concrete non-diagonal full-column-rank
  $3 \times 2$ witness verifying `D.IsCompactSVD G`, `IsOrthonormalTangentBasis G T`,
  `offProposalDensity_eq_coord`, and `offNormalCovPinv_isMoorePenrose` jointly.

## Source correspondence

* `arXiv:2206.05644v4`, Section 1, Section 2.2 (Equations (2.5), (2.7)–(2.13), (2.15)),
  Section 2.3, Section 2.4 (Density for the Off move, Equations (2.17)–(2.20)), and
  Section 2.5 (Calculating the Jacobian, Equation (2.21)).
-/

public section

namespace Papers.arxiv_2206_05644

open MeasureTheory Set
open scoped Matrix InnerProductSpace

/-! ### 1. SVD and Moore-Penrose Pseudoinverse Identities -/

section OffMoveSVD

private lemma compactSVD_U_transpose_mul_self {d_a m : ℕ} {D : Matrix.CompactSVD d_a m m}
    {G : Matrix (Fin d_a) (Fin m) ℝ} (hD : D.IsCompactSVD G) :
    D.Uᵀ * D.U = 1 :=
  Matrix.isOrthonormalCols_iff.mp hD.1

private lemma compactSVD_V_transpose_mul_self {d_a m : ℕ} {D : Matrix.CompactSVD d_a m m}
    {G : Matrix (Fin d_a) (Fin m) ℝ} (hD : D.IsCompactSVD G) :
    D.Vᵀ * D.V = 1 :=
  Matrix.isOrthonormalCols_iff.mp hD.2.1

private lemma compactSVD_V_mul_transpose {d_a m : ℕ} {D : Matrix.CompactSVD d_a m m}
    {G : Matrix (Fin d_a) (Fin m) ℝ} (hD : D.IsCompactSVD G) :
    D.V * D.Vᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp
    ((Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mpr (compactSVD_V_transpose_mul_self hD))

private lemma diagonal_mul_diagonal_inv {m : ℕ} {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) :
    Matrix.diagonal s * Matrix.diagonal (fun i ↦ (s i)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · exact mul_inv_cancel₀ (hs i).ne'
  · rfl

private lemma diagonal_inv_mul_diagonal {m : ℕ} {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) :
    Matrix.diagonal (fun i ↦ (s i)⁻¹) * Matrix.diagonal s = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · exact inv_mul_cancel₀ (hs i).ne'
  · rfl

private lemma diagonal_inv_sq_mul_diagonal_sq {m : ℕ} {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) :
    Matrix.diagonal (fun i ↦ (s i ^ 2)⁻¹) * Matrix.diagonal (fun i ↦ s i ^ 2) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · exact inv_mul_cancel₀ (pow_ne_zero 2 (hs i).ne')
  · rfl

private lemma diagonal_sq_mul_diagonal_inv_sq {m : ℕ} {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) :
    Matrix.diagonal (fun i ↦ s i ^ 2) * Matrix.diagonal (fun i ↦ (s i ^ 2)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · exact mul_inv_cancel₀ (pow_ne_zero 2 (hs i).ne')
  · rfl

private lemma gram_self_transpose_eq_svd {d_a m : ℕ} {D : Matrix.CompactSVD d_a m m}
    {G : Matrix (Fin d_a) (Fin m) ℝ} (hD : D.IsCompactSVD G) :
    G * Gᵀ = D.U * Matrix.diagonal (fun i ↦ D.s i ^ 2) * D.Uᵀ := by
  have hV : D.Vᵀ * D.V = 1 := compactSVD_V_transpose_mul_self hD
  rw [hD.2.2.2, Matrix.CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose]
  calc
    D.U * Matrix.diagonal D.s * D.Vᵀ * (D.V * (Matrix.diagonal D.s * D.Uᵀ))
        = D.U * Matrix.diagonal D.s * (D.Vᵀ * D.V) * Matrix.diagonal D.s * D.Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = D.U * (Matrix.diagonal D.s * Matrix.diagonal D.s) * D.Uᵀ := by
          rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = D.U * Matrix.diagonal (fun i ↦ D.s i ^ 2) * D.Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 3
          funext i
          exact (sq (D.s i)).symm

private lemma transpose_mul_self_eq_svd {d_a m : ℕ} {D : Matrix.CompactSVD d_a m m}
    {G : Matrix (Fin d_a) (Fin m) ℝ} (hD : D.IsCompactSVD G) :
    Gᵀ * G = D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2) * D.Vᵀ := by
  have hU : D.Uᵀ * D.U = 1 := compactSVD_U_transpose_mul_self hD
  rw [hD.2.2.2, Matrix.CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose]
  calc
    D.V * (Matrix.diagonal D.s * D.Uᵀ) * (D.U * Matrix.diagonal D.s * D.Vᵀ)
        = D.V * Matrix.diagonal D.s * (D.Uᵀ * D.U) * Matrix.diagonal D.s * D.Vᵀ := by
          simp only [Matrix.mul_assoc]
    _ = D.V * (Matrix.diagonal D.s * Matrix.diagonal D.s) * D.Vᵀ := by
          rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2) * D.Vᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 3
          funext i
          exact (sq (D.s i)).symm

/-- Left inverse identity $\nabla q(x)^T N_x = I_m$ for the SVD-constructed pseudoinverse
transpose $N_x = U \Sigma^{-1} V^T$. -/
theorem transpose_mul_normalPseudoinverse {d_a m : ℕ} {D : Matrix.CompactSVD d_a m m}
    {G : Matrix (Fin d_a) (Fin m) ℝ} (hD : D.IsCompactSVD G) (hs : ∀ i, 0 < D.s i) :
    Gᵀ * normalPseudoinverseFromSVD D = 1 := by
  have hU : D.Uᵀ * D.U = 1 := compactSVD_U_transpose_mul_self hD
  have hV : D.V * D.Vᵀ = 1 := compactSVD_V_mul_transpose hD
  have hS : Matrix.diagonal D.s * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) = 1 :=
    diagonal_mul_diagonal_inv hs
  rw [hD.2.2.2, Matrix.CompactSVD.eval_def, normalPseudoinverseFromSVD_def,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose]
  calc
    D.V * (Matrix.diagonal D.s * D.Uᵀ) *
        (D.U * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Vᵀ)
        = D.V * Matrix.diagonal D.s * (D.Uᵀ * D.U) *
            Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Vᵀ := by
          simp only [Matrix.mul_assoc]
    _ = D.V * (Matrix.diagonal D.s * Matrix.diagonal (fun i ↦ (D.s i)⁻¹)) * D.Vᵀ := by
          rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = D.V * D.Vᵀ := by rw [hS, Matrix.mul_one]
    _ = 1 := hV

/-- Right inverse identity $N_x^T \nabla q(x) = I_m$ obtained by transposing
$\nabla q(x)^T N_x = I_m$. -/
theorem normalPseudoinverse_transpose_mul {d_a m : ℕ} {D : Matrix.CompactSVD d_a m m}
    {G : Matrix (Fin d_a) (Fin m) ℝ} (hD : D.IsCompactSVD G) (hs : ∀ i, 0 < D.s i) :
    (normalPseudoinverseFromSVD D)ᵀ * G = 1 := by
  have h := congrArg Matrix.transpose (transpose_mul_normalPseudoinverse hD hs)
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] using h

/-- Orthogonality of $N_x$ to any matrix $T$ satisfying $\nabla q(x)^T T = 0$. -/
theorem transpose_mul_normalPseudoinverse_eq_zero_of_ortho {d_a m d : ℕ}
    {D : Matrix.CompactSVD d_a m m} {G : Matrix (Fin d_a) (Fin m) ℝ}
    {T : Matrix (Fin d_a) (Fin d) ℝ} (hD : D.IsCompactSVD G) (hs : ∀ i, 0 < D.s i)
    (hGT : Gᵀ * T = 0) :
    Tᵀ * normalPseudoinverseFromSVD D = 0 := by
  have hV : D.Vᵀ * D.V = 1 := compactSVD_V_transpose_mul_self hD
  have hS : Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * Matrix.diagonal D.s = 1 :=
    diagonal_inv_mul_diagonal hs
  have hUT : D.Uᵀ * T = 0 := by
    have hmul := congrArg (fun M ↦ Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Vᵀ * M) hGT
    rw [Matrix.mul_zero, hD.2.2.2, Matrix.CompactSVD.eval_def, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose] at hmul
    calc
      D.Uᵀ * T = (Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * Matrix.diagonal D.s) *
          (D.Uᵀ * T) := by rw [hS, Matrix.one_mul]
      _ = Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * (D.Vᵀ * D.V) *
            Matrix.diagonal D.s * D.Uᵀ * T := by
          rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Vᵀ *
            (D.V * (Matrix.diagonal D.s * D.Uᵀ) * T) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := hmul
  have hNT : (normalPseudoinverseFromSVD D)ᵀ * T = 0 := by
    rw [normalPseudoinverseFromSVD_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose]
    calc
      D.V * (Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Uᵀ) * T
          = D.V * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * (D.Uᵀ * T) := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hUT, Matrix.mul_zero]
  have ht := congrArg Matrix.transpose hNT
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using ht

/-- Orthonormal tangent frames $T_x$ satisfy $T_x^T N_x = 0$. -/
theorem IsOrthonormalTangentBasis.transpose_mul_normalPseudoinverse {d_a m d : ℕ}
    {D : Matrix.CompactSVD d_a m m} {G : Matrix (Fin d_a) (Fin m) ℝ}
    {T : Matrix (Fin d_a) (Fin d) ℝ} (hT : IsOrthonormalTangentBasis G T)
    (hD : D.IsCompactSVD G) (hs : ∀ i, 0 < D.s i) :
    Tᵀ * normalPseudoinverseFromSVD D = 0 :=
  transpose_mul_normalPseudoinverse_eq_zero_of_ortho hD hs
    ((isOrthonormalTangentBasis_iff G T).mp hT).2

/-- Pseudoinverse transpose identity $N_x = \nabla q(x) (\nabla q(x)^T \nabla q(x))^{-1}$,
showing that $N_x = U \Sigma^{-1} V^T$ is independent of the choice of thin SVD
(Section 2.2). -/
theorem normalPseudoinverseFromSVD_eq_mul_inv {d_a m : ℕ} {D : Matrix.CompactSVD d_a m m}
    {G : Matrix (Fin d_a) (Fin m) ℝ} (hD : D.IsCompactSVD G) (hs : ∀ i, 0 < D.s i) :
    normalPseudoinverseFromSVD D = G * (Gᵀ * G)⁻¹ := by
  have hV : D.Vᵀ * D.V = 1 := compactSVD_V_transpose_mul_self hD
  have hVV : D.V * D.Vᵀ = 1 := compactSVD_V_mul_transpose hD
  have hright :
      (Gᵀ * G) * (D.V * Matrix.diagonal (fun i ↦ (D.s i ^ 2)⁻¹) * D.Vᵀ) = 1 := by
    rw [transpose_mul_self_eq_svd hD]
    calc
      D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2) * D.Vᵀ *
          (D.V * Matrix.diagonal (fun i ↦ (D.s i ^ 2)⁻¹) * D.Vᵀ)
          = D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2) * (D.Vᵀ * D.V) *
              Matrix.diagonal (fun i ↦ (D.s i ^ 2)⁻¹) * D.Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = D.V * (Matrix.diagonal (fun i ↦ D.s i ^ 2) *
            Matrix.diagonal (fun i ↦ (D.s i ^ 2)⁻¹)) * D.Vᵀ := by
          rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D.V * D.Vᵀ := by rw [diagonal_sq_mul_diagonal_inv_sq hs, Matrix.mul_one]
      _ = 1 := hVV
  have hinv : (Gᵀ * G)⁻¹ = D.V * Matrix.diagonal (fun i ↦ (D.s i ^ 2)⁻¹) * D.Vᵀ :=
    Matrix.inv_eq_right_inv hright
  have hdiag :
      Matrix.diagonal D.s * Matrix.diagonal (fun i ↦ (D.s i ^ 2)⁻¹) =
        Matrix.diagonal (fun i ↦ (D.s i)⁻¹) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    have hi : D.s i ≠ 0 := (hs i).ne'
    field_simp [hi]
  rw [hinv, hD.2.2.2, Matrix.CompactSVD.eval_def, normalPseudoinverseFromSVD_def]
  symm
  calc
    D.U * Matrix.diagonal D.s * D.Vᵀ *
        (D.V * Matrix.diagonal (fun i ↦ (D.s i ^ 2)⁻¹) * D.Vᵀ)
        = D.U * Matrix.diagonal D.s * (D.Vᵀ * D.V) *
            Matrix.diagonal (fun i ↦ (D.s i ^ 2)⁻¹) * D.Vᵀ := by
          simp only [Matrix.mul_assoc]
    _ = D.U * (Matrix.diagonal D.s * Matrix.diagonal (fun i ↦ (D.s i ^ 2)⁻¹)) * D.Vᵀ := by
        rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = D.U * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Vᵀ := by rw [hdiag]

/-! ### 2. Degenerate Normal Covariance, Pseudoinverse, and Pseudo-Determinant -/

/-- Spectral factorization $C = \sigma_{\mathrm{prp}}^2 U \Sigma^{-2} U^T$ of the Off-move
degenerate normal covariance matrix (Equation (2.7)). -/
theorem offNormalCov_eq_svd {d_a m : ℕ} {D : Matrix.CompactSVD d_a m m}
    {G : Matrix (Fin d_a) (Fin m) ℝ} (hD : D.IsCompactSVD G) (σ_prp : ℝ) :
    offNormalCov σ_prp (normalPseudoinverseFromSVD D) =
      (σ_prp ^ 2) • (D.U * Matrix.diagonal (fun i ↦ (D.s i ^ 2)⁻¹) * D.Uᵀ) := by
  have hV : D.Vᵀ * D.V = 1 := compactSVD_V_transpose_mul_self hD
  rw [offNormalCov_def, normalPseudoinverseFromSVD_def, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
  congr 1
  calc
    D.U * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Vᵀ *
        (D.V * (Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Uᵀ))
        = D.U * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * (D.Vᵀ * D.V) *
            Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = D.U * (Matrix.diagonal (fun i ↦ (D.s i)⁻¹) *
          Matrix.diagonal (fun i ↦ (D.s i)⁻¹)) * D.Uᵀ := by
          rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = D.U * Matrix.diagonal (fun i ↦ (D.s i ^ 2)⁻¹) * D.Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 3
          funext i
          rw [← mul_inv, sq]

/-- Moore-Penrose pseudoinverse $C^+ = \sigma_{\mathrm{prp}}^{-2} U \Sigma^2 U^T$ of the
degenerate normal covariance matrix $C$ (Equations (2.8) and (2.17)). -/
noncomputable def offNormalCovPinv {d_a m : ℕ}
    (D : Matrix.CompactSVD d_a m m) (σ_prp : ℝ) : Matrix (Fin d_a) (Fin d_a) ℝ :=
  (σ_prp ^ 2)⁻¹ • (D.U * Matrix.diagonal (fun i ↦ D.s i ^ 2) * D.Uᵀ)

theorem offNormalCovPinv_def {d_a m : ℕ}
    (D : Matrix.CompactSVD d_a m m) (σ_prp : ℝ) :
    offNormalCovPinv D σ_prp =
      (σ_prp ^ 2)⁻¹ • (D.U * Matrix.diagonal (fun i ↦ D.s i ^ 2) * D.Uᵀ) := by
  rw [offNormalCovPinv]

@[simp]
theorem offNormalCovPinv_apply {d_a m : ℕ}
    (D : Matrix.CompactSVD d_a m m) (σ_prp : ℝ) (i j : Fin d_a) :
    offNormalCovPinv D σ_prp i j =
      (σ_prp ^ 2)⁻¹ * (D.U * Matrix.diagonal (fun k ↦ D.s k ^ 2) * D.Uᵀ) i j := by
  rw [offNormalCovPinv, Matrix.smul_apply, smul_eq_mul]

/-- Pseudo-determinant $\det^*(C) = \prod_{i=1}^m (\sigma_{\mathrm{prp}}^2 \sigma_i^{-2})$ of
the rank-$m$ degenerate normal covariance matrix $C$ (Equations (2.8) and (2.19)). -/
noncomputable def offNormalCovPseudoDet {d_a m : ℕ}
    (D : Matrix.CompactSVD d_a m m) (σ_prp : ℝ) : ℝ :=
  ∏ i : Fin m, (σ_prp ^ 2 * (D.s i ^ 2)⁻¹)

theorem offNormalCovPseudoDet_def {d_a m : ℕ}
    (D : Matrix.CompactSVD d_a m m) (σ_prp : ℝ) :
    offNormalCovPseudoDet D σ_prp = ∏ i : Fin m, (σ_prp ^ 2 * (D.s i ^ 2)⁻¹) := by
  rw [offNormalCovPseudoDet]

@[simp]
theorem offNormalCovPseudoDet_apply {d_a m : ℕ}
    (D : Matrix.CompactSVD d_a m m) (σ_prp : ℝ) :
    offNormalCovPseudoDet D σ_prp = ∏ i : Fin m, (σ_prp ^ 2 * (D.s i ^ 2)⁻¹) := by
  rw [offNormalCovPseudoDet]

private lemma u_diag_uTranspose_mul {d_a m : ℕ} {D : Matrix.CompactSVD d_a m m}
    {G : Matrix (Fin d_a) (Fin m) ℝ} (hD : D.IsCompactSVD G) (a b : Fin m → ℝ) :
    (D.U * Matrix.diagonal a * D.Uᵀ) * (D.U * Matrix.diagonal b * D.Uᵀ) =
      D.U * Matrix.diagonal (fun i ↦ a i * b i) * D.Uᵀ := by
  have hU : D.Uᵀ * D.U = 1 := compactSVD_U_transpose_mul_self hD
  calc
    D.U * Matrix.diagonal a * D.Uᵀ * (D.U * Matrix.diagonal b * D.Uᵀ)
        = D.U * Matrix.diagonal a * (D.Uᵀ * D.U) * Matrix.diagonal b * D.Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = D.U * (Matrix.diagonal a * Matrix.diagonal b) * D.Uᵀ := by
          rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = D.U * Matrix.diagonal (fun i ↦ a i * b i) * D.Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]

/-- Positive semidefiniteness of the degenerate normal covariance matrix
$C = \sigma_{\mathrm{prp}}^2 N_x N_x^T$ (Equation (2.7)). -/
theorem offNormalCov_posSemidef {d_a m : ℕ} (σ_prp : ℝ) (D : Matrix.CompactSVD d_a m m) :
    (offNormalCov σ_prp (normalPseudoinverseFromSVD D)).PosSemidef := by
  rw [offNormalCov_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.posSemidef_self_mul_conjTranspose _).smul (sq_nonneg σ_prp)

/-- Verification of all four Moore-Penrose pseudoinverse axioms for `offNormalCovPinv D σ_prp`
with respect to `offNormalCov σ_prp (normalPseudoinverseFromSVD D)`. -/
theorem offNormalCovPinv_isMoorePenrose {d_a m : ℕ} {D : Matrix.CompactSVD d_a m m}
    {G : Matrix (Fin d_a) (Fin m) ℝ} (hD : D.IsCompactSVD G) (hs : ∀ i, 0 < D.s i)
    {σ_prp : ℝ} (hσ : σ_prp ≠ 0) :
    let C := offNormalCov σ_prp (normalPseudoinverseFromSVD D)
    let Cplus := offNormalCovPinv D σ_prp
    C * Cplus * C = C ∧ Cplus * C * Cplus = Cplus ∧
      (C * Cplus)ᵀ = C * Cplus ∧ (Cplus * C)ᵀ = Cplus * C := by
  have hU : D.Uᵀ * D.U = 1 := compactSVD_U_transpose_mul_self hD
  have hσ2 : σ_prp ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hinv_diag : Matrix.diagonal (fun i ↦ (D.s i ^ 2)⁻¹ * D.s i ^ 2) = 1 := by
    rw [← Matrix.diagonal_mul_diagonal]
    exact diagonal_inv_sq_mul_diagonal_sq hs
  have hdiag_inv : Matrix.diagonal (fun i ↦ D.s i ^ 2 * (D.s i ^ 2)⁻¹) = 1 := by
    rw [← Matrix.diagonal_mul_diagonal]
    exact diagonal_sq_mul_diagonal_inv_sq hs
  have hCCp :
      offNormalCov σ_prp (normalPseudoinverseFromSVD D) * offNormalCovPinv D σ_prp =
        D.U * D.Uᵀ := by
    rw [offNormalCov_eq_svd hD, offNormalCovPinv_def, smul_mul_smul_comm,
      mul_inv_cancel₀ hσ2, one_smul, u_diag_uTranspose_mul hD, hinv_diag, Matrix.mul_one]
  have hCpC :
      offNormalCovPinv D σ_prp * offNormalCov σ_prp (normalPseudoinverseFromSVD D) =
        D.U * D.Uᵀ := by
    rw [offNormalCov_eq_svd hD, offNormalCovPinv_def, smul_mul_smul_comm,
      inv_mul_cancel₀ hσ2, one_smul, u_diag_uTranspose_mul hD, hdiag_inv, Matrix.mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hCCp, offNormalCov_eq_svd hD, Matrix.mul_smul, Matrix.mul_assoc,
      ← Matrix.mul_assoc D.Uᵀ, ← Matrix.mul_assoc D.Uᵀ D.U, hU, Matrix.one_mul, ← Matrix.mul_assoc]
  · rw [hCpC, offNormalCovPinv_def, Matrix.mul_smul, Matrix.mul_assoc,
      ← Matrix.mul_assoc D.Uᵀ, ← Matrix.mul_assoc D.Uᵀ D.U, hU, Matrix.one_mul, ← Matrix.mul_assoc]
  · rw [hCCp, Matrix.transpose_mul, Matrix.transpose_transpose]
  · rw [hCpC, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Identification of `offNormalCovPinv D σ_prp` with the canonical covariance pseudoinverse
`Matrix.covariancePseudoInverse` (Equations (2.8) and (2.17)). -/
theorem offNormalCovPinv_eq_covariancePseudoInverse {d_a m : ℕ}
    {D : Matrix.CompactSVD d_a m m} {G : Matrix (Fin d_a) (Fin m) ℝ}
    (hD : D.IsCompactSVD G) (hs : ∀ i, 0 < D.s i) {σ_prp : ℝ} (hσ : σ_prp ≠ 0) :
    offNormalCovPinv D σ_prp =
      (offNormalCov σ_prp (normalPseudoinverseFromSVD D)).covariancePseudoInverse := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := offNormalCovPinv_isMoorePenrose hD hs hσ
  exact Matrix.eq_covariancePseudoInverse_of_penrose (offNormalCov_posSemidef σ_prp D)
    h₁ h₂ (Matrix.isHermitian_iff_isSymm.mpr h₃) (Matrix.isHermitian_iff_isSymm.mpr h₄)

/-- Equation (2.17): $C^+ = \sigma_{\mathrm{prp}}^{-2} \nabla q(x) \nabla q(x)^T$. -/
theorem offNormalCovPinv_eq_gram {d_a m : ℕ} {D : Matrix.CompactSVD d_a m m}
    {G : Matrix (Fin d_a) (Fin m) ℝ} (hD : D.IsCompactSVD G) (σ_prp : ℝ) :
    offNormalCovPinv D σ_prp = (σ_prp ^ 2)⁻¹ • (G * Gᵀ) := by
  rw [offNormalCovPinv_def, gram_self_transpose_eq_svd hD]

/-- Gram determinant identity $\det(\nabla q(x)^T \nabla q(x)) = (\prod_{i=1}^m \sigma_i)^2$. -/
theorem det_gram_eq_prod_singularValues_sq {d_a m : ℕ} {D : Matrix.CompactSVD d_a m m}
    {G : Matrix (Fin d_a) (Fin m) ℝ} (hD : D.IsCompactSVD G) :
    Matrix.det (Gᵀ * G) = (∏ i : Fin m, D.s i) ^ 2 := by
  have hV : D.V * D.Vᵀ = 1 := compactSVD_V_mul_transpose hD
  rw [transpose_mul_self_eq_svd hD, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, mul_right_comm, ← Matrix.det_mul, hV, Matrix.det_one, one_mul,
    Finset.prod_pow]

/-- Equation (2.18): $\det(\nabla q(x)^T \nabla q(x))^{1/2} = \prod_{i=1}^m \sigma_i$. -/
theorem sqrt_det_gram_eq_prod_singularValues {d_a m : ℕ} {D : Matrix.CompactSVD d_a m m}
    {G : Matrix (Fin d_a) (Fin m) ℝ} (hD : D.IsCompactSVD G) :
    Real.sqrt (Matrix.det (Gᵀ * G)) = ∏ i : Fin m, D.s i := by
  rw [det_gram_eq_prod_singularValues_sq hD]
  exact Real.sqrt_sq (Finset.prod_nonneg fun i _ ↦ hD.2.2.1 i)

/-- Equation (2.19):
$\det^*(C) = \sigma_{\mathrm{prp}}^{2m} / \det(\nabla q(x)^T \nabla q(x))$. -/
theorem offNormalCovPseudoDet_eq {d_a m : ℕ} {D : Matrix.CompactSVD d_a m m}
    {G : Matrix (Fin d_a) (Fin m) ℝ} (hD : D.IsCompactSVD G) (hs : ∀ i, 0 < D.s i)
    {σ_prp : ℝ} (hσ : σ_prp ≠ 0) :
    offNormalCovPseudoDet D σ_prp = σ_prp ^ (2 * m) / Matrix.det (Gᵀ * G) := by
  have hdet_ne : Matrix.det (Gᵀ * G) ≠ 0 := by
    rw [det_gram_eq_prod_singularValues_sq hD]
    exact pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hs i).ne')
  have hσ2 : σ_prp ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  rw [offNormalCovPseudoDet_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
    det_gram_eq_prod_singularValues_sq hD, ← Finset.prod_pow, div_eq_mul_inv,
    ← Finset.prod_inv_distrib, ← pow_mul]

/-- Quadratic-form identity $v_n^T \nabla q(x) \nabla q(x)^T v_n = r_n^T r_n$ for
$v_n = N_x r_n$ (Equation (2.20)). -/
theorem gram_mulVec_normalStep_quad {d_a m : ℕ} {D : Matrix.CompactSVD d_a m m}
    {G : Matrix (Fin d_a) (Fin m) ℝ} (hD : D.IsCompactSVD G) (hs : ∀ i, 0 < D.s i)
    (r_n : Fin m → ℝ) :
    dotProduct (normalPseudoinverseFromSVD D *ᵥ r_n)
        ((G * Gᵀ) *ᵥ (normalPseudoinverseFromSVD D *ᵥ r_n)) =
      dotProduct r_n r_n := by
  have hGN : Gᵀ *ᵥ (normalPseudoinverseFromSVD D *ᵥ r_n) = r_n := by
    rw [Matrix.mulVec_mulVec, transpose_mul_normalPseudoinverse hD hs, Matrix.one_mulVec]
  calc
    dotProduct (normalPseudoinverseFromSVD D *ᵥ r_n)
        ((G * Gᵀ) *ᵥ (normalPseudoinverseFromSVD D *ᵥ r_n))
        = dotProduct (normalPseudoinverseFromSVD D *ᵥ r_n)
            (G *ᵥ (Gᵀ *ᵥ (normalPseudoinverseFromSVD D *ᵥ r_n))) := by
          rw [← Matrix.mulVec_mulVec]
    _ = dotProduct (Gᵀ *ᵥ (normalPseudoinverseFromSVD D *ᵥ r_n))
          (Gᵀ *ᵥ (normalPseudoinverseFromSVD D *ᵥ r_n)) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = dotProduct r_n r_n := by rw [hGN]

/-- Euclidean norm identity $|\nabla q(x)^T v_n| = |r_n|$ for $v_n = N_x r_n$
(Equation (2.20)). -/
theorem norm_transpose_mulVec_normalStep {d_a m : ℕ} {D : Matrix.CompactSVD d_a m m}
    {G : Matrix (Fin d_a) (Fin m) ℝ} (hD : D.IsCompactSVD G) (hs : ∀ i, 0 < D.s i)
    (r_n : EuclideanSpace ℝ (Fin m)) :
    ‖WithLp.toLp 2 (Gᵀ *ᵥ (normalPseudoinverseFromSVD D *ᵥ r_n.ofLp))‖ = ‖r_n‖ := by
  have hGN : Gᵀ *ᵥ (normalPseudoinverseFromSVD D *ᵥ r_n.ofLp) = r_n.ofLp := by
    rw [Matrix.mulVec_mulVec, transpose_mul_normalPseudoinverse hD hs, Matrix.one_mulVec]
  rw [hGN]

/-! ### 3. SVD Existence, Subspace Dimensions, and Orthogonal Decomposition -/

/-- Under full column rank (`(Gᵀ * G).PosDef`) with `m ≤ d_a`, the Jacobian transpose `G`
admits an `m`-column compact SVD with strictly positive singular values (Section 1). -/
theorem exists_compactSVD_of_posDef {d_a m : ℕ} (hm : m ≤ d_a)
    {G : Matrix (Fin d_a) (Fin m) ℝ} (hG : (Gᵀ * G).PosDef) :
    ∃ D : Matrix.CompactSVD d_a m m, D.IsCompactSVD G ∧ ∀ i, 0 < D.s i := by
  have hord := Matrix.isOrderedThinSVD_canonicalThinSVD G
  have hthin : (Matrix.canonicalThinSVD G).IsCompactSVD G :=
    ((Matrix.CompactSVD.isOrderedThinSVD_iff _ _).mp hord).1
  let D : Matrix.CompactSVD d_a m m :=
    (Matrix.canonicalThinSVD G).castRank (min_eq_right hm)
  have hD : D.IsCompactSVD G := hthin.castRank (min_eq_right hm)
  refine ⟨D, hD, fun k ↦ lt_of_le_of_ne (hD.2.2.1 k) (fun hk ↦ ?_)⟩
  have hvec : (Gᵀ * G) *ᵥ (fun j ↦ D.V j k) = 0 := by
    rw [hD.transpose_mul_self_mulVec_col_V k, ← hk]
    simp
  have hv0 : (fun j ↦ D.V j k) = 0 :=
    hG.mulVec_injective (hvec.trans (Matrix.mulVec_zero _).symm)
  have hdot := hD.dotProduct_col_V k k
  simp [hv0] at hdot

/-- Under full column rank (`(Gᵀ * G).PosDef`), the tangent space
$\mathcal{T}_x = \ker(\nabla q(x)^T)$ has dimension $d_a - m$ (Section 2.2). -/
theorem finrank_tangentSubspace {d_a m : ℕ}
    {G : Matrix (Fin d_a) (Fin m) ℝ} (hG : (Gᵀ * G).PosDef) :
    Module.finrank ℝ (tangentSubspace G) + m = d_a := by
  let φ : EuclideanSpace ℝ (Fin d_a) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap.comp
      (Gᵀ.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin d_a → ℝ)).toLinearMap)
  have hker : tangentSubspace G = LinearMap.ker φ := tangentSubspace_def G
  have hsurj : Function.Surjective φ := by
    intro y
    refine ⟨WithLp.toLp 2 (G *ᵥ ((Gᵀ * G)⁻¹ *ᵥ y.ofLp)), ?_⟩
    have hinv : (Gᵀ * G) * (Gᵀ * G)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (Gᵀ * G) ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit)
    have hmul : Gᵀ *ᵥ (G *ᵥ ((Gᵀ * G)⁻¹ *ᵥ y.ofLp)) = y.ofLp := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    ext i
    change (Gᵀ *ᵥ (G *ᵥ ((Gᵀ * G)⁻¹ *ᵥ y.ofLp))) i = y.ofLp i
    rw [hmul]
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, ← hker] at hrn
  omega

/-- Under full column rank (`(Gᵀ * G).PosDef`), the normal space
$\mathcal{N}_x = \mathcal{T}_x^\perp$ has dimension $m$ (Section 2.2). -/
theorem finrank_normalSubspace {d_a m : ℕ}
    {G : Matrix (Fin d_a) (Fin m) ℝ} (hG : (Gᵀ * G).PosDef) :
    Module.finrank ℝ (normalSubspace G) = m := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (tangentSubspace G)
  have htan := finrank_tangentSubspace hG
  rw [finrank_euclideanSpace_fin, ← normalSubspace_def G] at hsum
  omega

/-- Under full column rank (`(Gᵀ * G).PosDef`) with $d + m = d_a$, there exists an orthonormal
tangent basis $T \in \mathbb{R}^{d_a \times d}$ satisfying $T^T T = I_d$ and $\nabla q(x)^T T = 0$
(Section 2.2). -/
theorem exists_isOrthonormalTangentBasis {d_a m d : ℕ}
    {G : Matrix (Fin d_a) (Fin m) ℝ} (hG : (Gᵀ * G).PosDef) (hdim : d + m = d_a) :
    ∃ T : Matrix (Fin d_a) (Fin d) ℝ, IsOrthonormalTangentBasis G T := by
  have htan := finrank_tangentSubspace hG
  have hfin : Module.finrank ℝ (tangentSubspace G) = d := by omega
  let b : OrthonormalBasis (Fin d) ℝ (tangentSubspace G) :=
    (stdOrthonormalBasis ℝ (tangentSubspace G)).reindex (finCongr hfin)
  let T : Matrix (Fin d_a) (Fin d) ℝ :=
    Matrix.of fun i j ↦ (b j : EuclideanSpace ℝ (Fin d_a)).ofLp i
  refine ⟨T, (isOrthonormalTangentBasis_iff G T).mpr ⟨?_, ?_⟩⟩
  · ext j₁ j₂
    have horth := orthonormal_iff_ite.mp b.orthonormal j₁ j₂
    change ⟪(b j₁ : EuclideanSpace ℝ (Fin d_a)), (b j₂ : EuclideanSpace ℝ (Fin d_a))⟫_ℝ =
      (if j₁ = j₂ then 1 else 0) at horth
    rw [PiLp.inner_apply] at horth
    simpa [T, Matrix.mul_apply, Matrix.one_apply, mul_comm] using horth
  · ext k j
    have hmem : (b j : EuclideanSpace ℝ (Fin d_a)) ∈ tangentSubspace G := (b j).2
    have hker := (mem_tangentSubspace_iff G _).mp hmem
    have hk := congrFun hker k
    simpa [T, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hk

/-- Unique orthogonal decomposition of any ambient vector $z \in \mathbb{R}^{d_a}$ (such as
$x - y$ in the Hard/On/Off reverse-move checks) into $v' \in \mathcal{T}_x$ and
$w' \in \mathcal{N}_x$ with $z = v' + w'$ (Sections 2.2 and 2.3). -/
theorem orthogonal_decomp_tangent_normal {d_a m : ℕ}
    (G : Matrix (Fin d_a) (Fin m) ℝ) (z : EuclideanSpace ℝ (Fin d_a)) :
    ∃! p : EuclideanSpace ℝ (Fin d_a) × EuclideanSpace ℝ (Fin d_a),
      p.1 ∈ tangentSubspace G ∧ p.2 ∈ normalSubspace G ∧ z = p.1 + p.2 := by
  refine ⟨((tangentSubspace G).starProjection z, z - (tangentSubspace G).starProjection z),
    ⟨Submodule.starProjection_apply_mem _ z, ?_, (add_sub_cancel _ _).symm⟩, ?_⟩
  · rw [normalSubspace_def]
    exact Submodule.sub_starProjection_mem_orthogonal z
  · rintro ⟨v', w'⟩ ⟨hv', hw', hzw⟩
    rw [normalSubspace_def] at hw'
    have hv_eq : (tangentSubspace G).starProjection z = v' :=
      Submodule.eq_starProjection_of_mem_orthogonal' hv' hw' hzw
    have hw_eq : z - (tangentSubspace G).starProjection z = w' := by
      rw [hv_eq, hzw, add_sub_cancel_left]
    exact Prod.ext hv_eq.symm hw_eq.symm

/-! ### 4. Equivalence of Off-Move Proposal Densities (Equations (2.8)–(2.13)) -/

/-- Equivalence of the pseudo-determinant/pseudoinverse normal density (Equation (2.8)) and the
Gram-determinant normal density (Equation (2.9)). -/
theorem offNormalDensityCov_eq_gram {d_a m : ℕ} {D : Matrix.CompactSVD d_a m m}
    {G : Matrix (Fin d_a) (Fin m) ℝ} (hD : D.IsCompactSVD G) (hs : ∀ i, 0 < D.s i)
    {σ_prp : ℝ} (hσ : 0 < σ_prp) (r_n : Fin m → ℝ) :
    offNormalDensityCov m (offNormalCovPseudoDet D σ_prp) (offNormalCovPinv D σ_prp)
        (normalPseudoinverseFromSVD D *ᵥ r_n) =
      offNormalDensityGram σ_prp G (normalPseudoinverseFromSVD D *ᵥ r_n) := by
  let v_n := normalPseudoinverseFromSVD D *ᵥ r_n
  let P := ∏ i : Fin m, D.s i
  have hP_pos : 0 < P := Finset.prod_pos fun i _ ↦ hs i
  have hdet : Matrix.det (Gᵀ * G) = P ^ 2 := det_gram_eq_prod_singularValues_sq hD
  have hsqrt_det : Real.sqrt (Matrix.det (Gᵀ * G)) = P :=
    sqrt_det_gram_eq_prod_singularValues hD
  have hpdet : offNormalCovPseudoDet D σ_prp = (σ_prp ^ m / P) ^ 2 := by
    rw [offNormalCovPseudoDet_eq hD hs hσ.ne', hdet, div_pow, ← pow_mul, mul_comm m 2]
  have h2pi_nonneg : 0 ≤ 2 * Real.pi := by positivity
  have h2pi_pow : (2 * Real.pi) ^ m = ((2 * Real.pi) ^ ((m : ℝ) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast (2 * Real.pi) m, ← Real.rpow_natCast ((2 * Real.pi) ^ ((m : ℝ) / 2)) 2,
      ← Real.rpow_mul h2pi_nonneg]
    ring_nf
  have hbase_nonneg : 0 ≤ (2 * Real.pi) ^ ((m : ℝ) / 2) * (σ_prp ^ m / P) := by positivity
  have hsqrt :
      Real.sqrt ((2 * Real.pi) ^ m * offNormalCovPseudoDet D σ_prp) =
        (2 * Real.pi) ^ ((m : ℝ) / 2) * (σ_prp ^ m / P) := by
    rw [h2pi_pow, hpdet, ← mul_pow, Real.sqrt_sq hbase_nonneg]
  have hexp :
      -(1 / 2 : ℝ) * dotProduct v_n (offNormalCovPinv D σ_prp *ᵥ v_n) =
        -dotProduct v_n ((G * Gᵀ) *ᵥ v_n) / (2 * σ_prp ^ 2) := by
    rw [offNormalCovPinv_eq_gram hD, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  rw [offNormalDensityCov_apply, offNormalDensityGram_apply]
  change (Real.sqrt ((2 * Real.pi) ^ m * offNormalCovPseudoDet D σ_prp))⁻¹ *
      Real.exp (-(1 / 2 : ℝ) * dotProduct v_n (offNormalCovPinv D σ_prp *ᵥ v_n)) =
    (Real.sqrt (Matrix.det (Gᵀ * G)) / ((2 * Real.pi) ^ ((m : ℝ) / 2) * σ_prp ^ m)) *
      Real.exp (-dotProduct v_n ((G * Gᵀ) *ᵥ v_n) / (2 * σ_prp ^ 2))
  rw [hsqrt, hexp, hsqrt_det]
  congr 1
  field_simp [hP_pos.ne', hσ.ne']

/-- Equivalence of the Gram-determinant normal density (Equation (2.9)) and the singular-value
coordinate normal density (Equation (2.10)). -/
theorem offNormalDensityGram_eq_coord {d_a m : ℕ} {D : Matrix.CompactSVD d_a m m}
    {G : Matrix (Fin d_a) (Fin m) ℝ} (hD : D.IsCompactSVD G) (hs : ∀ i, 0 < D.s i)
    (σ_prp : ℝ) (r_n : Fin m → ℝ) :
    offNormalDensityGram σ_prp G (normalPseudoinverseFromSVD D *ᵥ r_n) =
      offNormalDensityCoord σ_prp D.s r_n := by
  rw [offNormalDensityGram_apply, offNormalDensityCoord_apply,
    sqrt_det_gram_eq_prod_singularValues hD, gram_mulVec_normalStep_quad hD hs r_n]

/-- Orthonormal tangent frames preserve Euclidean squared norms: $|T_x r_t|^2 = |r_t|^2$. -/
theorem dotProduct_tangentStep {d_a d : ℕ} {T_x : Matrix (Fin d_a) (Fin d) ℝ}
    (hT : T_xᵀ * T_x = 1) (r_t : Fin d → ℝ) :
    dotProduct (T_x *ᵥ r_t) (T_x *ᵥ r_t) = dotProduct r_t r_t := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hT,
    Matrix.one_mulVec]

/-- Equivalence of the ambient tangent Off-move density (Equation (2.11)) and the tangent
coordinate density (Equation (2.12)). -/
theorem offTangentDensity_eq_coord {d_a d : ℕ} {T_x : Matrix (Fin d_a) (Fin d) ℝ}
    (hT : T_xᵀ * T_x = 1) (σ_tan : ℝ) (r_t : Fin d → ℝ) :
    offTangentDensity d σ_tan (T_x *ᵥ r_t) =
      tangentGaussianDensity d σ_tan (dotProduct r_t r_t) := by
  rw [offTangentDensity_apply, dotProduct_tangentStep hT r_t]

/-- Combined Off-move proposal density $h_{21}(x, y)$ in singular-value and tangent coordinates
(Equation (2.13)). -/
theorem offProposalDensity_eq_coord {d_a m d : ℕ} {D : Matrix.CompactSVD d_a m m}
    {G : Matrix (Fin d_a) (Fin m) ℝ} {T_x : Matrix (Fin d_a) (Fin d) ℝ}
    (hD : D.IsCompactSVD G) (hs : ∀ i, 0 < D.s i) (hT : T_xᵀ * T_x = 1)
    (σ_prp σ_tan : ℝ) (r_n : Fin m → ℝ) (r_t : Fin d → ℝ) :
    offProposalDensity d σ_prp σ_tan G
        (normalPseudoinverseFromSVD D *ᵥ r_n) (T_x *ᵥ r_t) =
      offNormalDensityCoord σ_prp D.s r_n *
        tangentGaussianDensity d σ_tan (dotProduct r_t r_t) := by
  rw [offProposalDensity_apply, offNormalDensityGram_eq_coord hD hs σ_prp r_n,
    offTangentDensity_eq_coord hT σ_tan r_t]

end OffMoveSVD

/-! ### 5. Surface Projection Jacobian (Section 2.5) -/

section SurfaceJacobian

/-- Linearized projection map identity $(T_x^T T_y) c = a$ derived from
$T_y c = T_x a + N_x b$ together with $T_x^T T_x = I_d$ and $T_x^T N_x = 0$
(Section 2.5, Equation (2.21)). -/
theorem linearized_tangent_step_eq {d_a m d : ℕ}
    {T_x T_y : Matrix (Fin d_a) (Fin d) ℝ} {N_x : Matrix (Fin d_a) (Fin m) ℝ}
    (hTx : T_xᵀ * T_x = 1) (hTN : T_xᵀ * N_x = 0)
    {a c : Fin d → ℝ} {b : Fin m → ℝ}
    (heq : T_y *ᵥ c = T_x *ᵥ a + N_x *ᵥ b) :
    (T_xᵀ * T_y) *ᵥ c = a := by
  calc
    (T_xᵀ * T_y) *ᵥ c = T_xᵀ *ᵥ (T_y *ᵥ c) := by rw [Matrix.mulVec_mulVec]
    _ = T_xᵀ *ᵥ (T_x *ᵥ a + N_x *ᵥ b) := by rw [heq]
    _ = (T_xᵀ * T_x) *ᵥ a + (T_xᵀ * N_x) *ᵥ b := by
          rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = a := by rw [hTx, hTN, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]

/-- Determinant of the inverse linearized projection map:
$(\det((T_x^T T_y)^{-1}))^{-1} = \det(T_x^T T_y)$ (Section 2.5). -/
theorem projection_jacobian_det_eq {d_a d : ℕ}
    {T_x T_y : Matrix (Fin d_a) (Fin d) ℝ} (hunit : IsUnit (T_xᵀ * T_y)) :
    (Matrix.det (T_xᵀ * T_y)⁻¹)⁻¹ = Matrix.det (T_xᵀ * T_y) := by
  have hu : IsUnit (Matrix.det (T_xᵀ * T_y)) := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [Matrix.det_nonsing_inv, ← hu.unit_spec, Ring.inverse_unit,
    ← Units.val_inv_eq_inv_val, inv_inv]

/-- If $M$ is a right inverse of $T_x^T T_y$, then $T_x^T T_y$ is invertible,
$M = (T_x^T T_y)^{-1}$, and $(\det M)^{-1} = \det(T_x^T T_y)$ (Section 2.5). -/
theorem linearized_projection_jacobian_inv {d_a d : ℕ}
    {T_x T_y : Matrix (Fin d_a) (Fin d) ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : (T_xᵀ * T_y) * M = 1) :
    IsUnit (T_xᵀ * T_y) ∧ M = (T_xᵀ * T_y)⁻¹ ∧
      (Matrix.det M)⁻¹ = Matrix.det (T_xᵀ * T_y) := by
  have hdet_mul : Matrix.det (T_xᵀ * T_y) * Matrix.det M = 1 := by
    rw [← Matrix.det_mul, hM, Matrix.det_one]
  have hdet_ne : Matrix.det (T_xᵀ * T_y) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdet_mul
    exact zero_ne_one hdet_mul
  have hunit : IsUnit (T_xᵀ * T_y) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hdet_ne.isUnit
  have hinv : M = (T_xᵀ * T_y)⁻¹ := (Matrix.inv_eq_right_inv hM).symm
  refine ⟨hunit, hinv, ?_⟩
  rw [hinv]
  exact projection_jacobian_det_eq hunit

/-- Symmetry $\det(T_y^T T_x) = \det(T_x^T T_y)$ of the projection Jacobian factor
(Sections 2.2 and 2.5). -/
theorem jacobian_factor_symm {d_a d : ℕ} (T_x T_y : Matrix (Fin d_a) (Fin d) ℝ) :
    Matrix.det (T_yᵀ * T_x) = Matrix.det (T_xᵀ * T_y) := by
  rw [← Matrix.det_transpose (T_xᵀ * T_y), Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Symmetry of the Jacobian factor inside the Hard-move point proposal density
$h_{22}$ (Equation (2.5)). -/
theorem hardProposalDensity_jacobian_symm {d_a d : ℕ}
    (σ_hrd : ℝ) (v : Fin d_a → ℝ) (T_x T_y : Matrix (Fin d_a) (Fin d) ℝ) :
    hardProposalDensity σ_hrd v T_y T_x = hardProposalDensity σ_hrd v T_x T_y := by
  rw [hardProposalDensity_apply, hardProposalDensity_apply, jacobian_factor_symm]

end SurfaceJacobian

/-! ### 6. Concrete Non-Degenerate Joint Witness -/

/-- Joint non-degenerate witness on a non-diagonal full-column-rank $3 \times 2$ constraint
Jacobian transpose $G$ with distinct singular values $(3, 2)$, orthonormal tangent frame $T$,
positive scales, and nonzero step coordinates $r_n, r_t$, simultaneously realizing the SVD,
orthonormal tangent-frame, proposal-density equivalence, and Moore-Penrose properties. -/
theorem offMove_joint_witness :
    ∃ (G : Matrix (Fin 3) (Fin 2) ℝ) (D : Matrix.CompactSVD 3 2 2)
      (T : Matrix (Fin 3) (Fin 1) ℝ) (σ_prp σ_tan : ℝ)
      (r_n : Fin 2 → ℝ) (r_t : Fin 1 → ℝ),
      G 0 1 ≠ 0 ∧ D.IsCompactSVD G ∧ (∀ i, 0 < D.s i) ∧ IsOrthonormalTangentBasis G T ∧
      0 < σ_prp ∧ 0 < σ_tan ∧ r_n ≠ 0 ∧ r_t ≠ 0 ∧
      offProposalDensity 1 σ_prp σ_tan G
          (normalPseudoinverseFromSVD D *ᵥ r_n) (T *ᵥ r_t) =
        offNormalDensityCoord σ_prp D.s r_n *
          tangentGaussianDensity 1 σ_tan (dotProduct r_t r_t) ∧
      let C := offNormalCov σ_prp (normalPseudoinverseFromSVD D)
      let Cplus := offNormalCovPinv D σ_prp
      C * Cplus * C = C ∧ Cplus * C * Cplus = Cplus ∧
        (C * Cplus)ᵀ = C * Cplus ∧ (Cplus * C)ᵀ = Cplus * C := by
  let U : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of ![![2 / 3, 2 / 3], ![2 / 3, -1 / 3], ![1 / 3, -2 / 3]]
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 5, -4 / 5], ![4 / 5, 3 / 5]]
  let s : Fin 2 → ℝ := ![3, 2]
  let D : Matrix.CompactSVD 3 2 2 := ⟨U, s, V⟩
  let T : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![-1 / 3], ![2 / 3], ![-2 / 3]]
  let G : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of ![![2 / 15, 12 / 5], ![26 / 15, 6 / 5], ![5 / 3, 0]]
  have hU : D.Uᵀ * D.U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, U, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hV : D.Vᵀ * D.V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, V, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hs : ∀ i, 0 < D.s i := fun i ↦ by fin_cases i <;> simp [D, s]
  have heval : G = D.eval := by
    rw [Matrix.CompactSVD.eval_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G, D, U, V, s, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two] <;>
      norm_num
  have hD : D.IsCompactSVD G :=
    (Matrix.CompactSVD.isCompactSVD_iff D G).mpr ⟨hU, hV, fun i ↦ (hs i).le, heval⟩
  have hTT : Tᵀ * T = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [T, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have hGT : Gᵀ * T = 0 := by
    ext i j
    fin_cases i <;>
      (fin_cases j; simp [G, T, Matrix.mul_apply, Fin.sum_univ_three]; norm_num)
  have hT : IsOrthonormalTangentBasis G T := (isOrthonormalTangentBasis_iff G T).mpr ⟨hTT, hGT⟩
  have hG01 : G 0 1 ≠ 0 := by simp [G]
  have hrn : (![1, 2] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have hrt : (![1] : Fin 1 → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  refine ⟨G, D, T, 2, 3, ![1, 2], ![1], hG01, hD, hs, hT, by norm_num, by norm_num, hrn, hrt,
    offProposalDensity_eq_coord hD hs hTT 2 3 ![1, 2] ![1],
    offNormalCovPinv_isMoorePenrose hD hs (by norm_num)⟩

end Papers.arxiv_2206_05644
