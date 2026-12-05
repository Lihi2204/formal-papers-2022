module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perfect Y. Gidisu, Michiel E. Hochstenbach,
   "A Restricted SVD Type CUR Decomposition for Matrix Triplets", arXiv:2204.02113 (v5),
   https://arxiv.org/abs/2204.02113, DOI: https://doi.org/10.1137/22m1500666. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_02113.Basic
public import PaperLib.Analysis.Matrix.CompactSVD

import Mathlib.Algebra.Order.Chebyshev

/-!
# Canonical Correlation Analysis, Constrained Gauss–Markov, and Covariance Models

Formalization of the motivating and covariance sections of *A Restricted SVD Type CUR
Decomposition for Matrix Triplets* (`arXiv:2204.02113v5`, Sections 1, 2, 3, and 5):

1. Canonical Correlation Analysis (`ccaRatio`, `cca_scale_invariant`,
   `cca_lagrange_stationary_eq_eig`, `cca_rsvd_connection` connecting `\eqref{eq: CCA-Eig}` and
   variational optimality `\eqref{eqn:cca}` to the RSVD of `(Gᵀ * B, Gᵀ, B)`).
2. Constrained generalized Gauss–Markov linear model `\eqref{eq:guass-markov}` (`gaussMarkovObj`,
   `IsGaussMarkovFeasible`, `gaussMarkov_consistent_iff`, `gaussMarkov_rsvd_equiv`,
   `gaussMarkov_reduced_feasible`).
3. Homogeneous compound symmetry `\eqref{cov:CS}` and first-order autoregressive `\eqref{cov:AR}`
   covariance matrices and their sharp positive-definiteness characterizations
   (`csCovariance_posDef_one`, `csCovariance_posDef_iff`, `ar1Covariance_posDef`).
-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2204_02113

/-! ### 1. Canonical Correlation Analysis and RSVD Equivalence (§2, §3 L259–263) -/

section CCA

/-- Sample canonical correlation coefficient `\rho(G z, B w)` (`\eqref{eqn:cca}`, L169). -/
noncomputable def ccaRatio {m l n : ℕ} (B : Matrix (Fin m) (Fin l) ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) (w : Fin l → ℝ) (z : Fin n → ℝ) : ℝ :=
  dotProduct z ((Gᵀ * B) *ᵥ w) /
    (Real.sqrt (dotProduct (G *ᵥ z) (G *ᵥ z)) * Real.sqrt (dotProduct (B *ᵥ w) (B *ᵥ w)))

/-- Positive scale invariance of `ccaRatio` (`RSVD_CUR.tex` L174). -/
theorem cca_scale_invariant {m l n : ℕ} (B : Matrix (Fin m) (Fin l) ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) (w : Fin l → ℝ) (z : Fin n → ℝ)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ccaRatio B G (d • w) (c • z) = ccaRatio B G w z := by
  simp only [ccaRatio, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  have h1 : Real.sqrt (c * (c * dotProduct (G *ᵥ z) (G *ᵥ z))) =
      c * Real.sqrt (dotProduct (G *ᵥ z) (G *ᵥ z)) := by
    rw [show c * (c * dotProduct (G *ᵥ z) (G *ᵥ z)) = c ^ 2 * dotProduct (G *ᵥ z) (G *ᵥ z) by
      ring, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have h2 : Real.sqrt (d * (d * dotProduct (B *ᵥ w) (B *ᵥ w))) =
      d * Real.sqrt (dotProduct (B *ᵥ w) (B *ᵥ w)) := by
    rw [show d * (d * dotProduct (B *ᵥ w) (B *ᵥ w)) = d ^ 2 * dotProduct (B *ᵥ w) (B *ᵥ w) by
      ring, Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd.le]
  rw [h1, h2]
  by_cases hdenom :
      Real.sqrt (dotProduct (G *ᵥ z) (G *ᵥ z)) * Real.sqrt (dotProduct (B *ᵥ w) (B *ᵥ w)) = 0
  · have hdenom' :
        c * Real.sqrt (dotProduct (G *ᵥ z) (G *ᵥ z)) *
          (d * Real.sqrt (dotProduct (B *ᵥ w) (B *ᵥ w))) = 0 := by
      calc c * Real.sqrt (dotProduct (G *ᵥ z) (G *ᵥ z)) *
            (d * Real.sqrt (dotProduct (B *ᵥ w) (B *ᵥ w)))
          = (c * d) * (Real.sqrt (dotProduct (G *ᵥ z) (G *ᵥ z)) *
              Real.sqrt (dotProduct (B *ᵥ w) (B *ᵥ w))) := by ring
        _ = 0 := by rw [hdenom, mul_zero]
    rw [hdenom, hdenom', div_zero, div_zero]
  · field_simp [hc.ne', hd.ne', hdenom]

/-- Lagrange multiplier equations (`RSVD_CUR.tex` L176–196): stationary conditions
`(Gᵀ * B) *ᵥ w = μ • ((Gᵀ * G) *ᵥ z)` and `(Bᵀ * G) *ᵥ z = lam • ((Bᵀ * B) *ᵥ w)` under
unit-norm constraints `‖B w‖² = 1`, `‖G z‖² = 1` force `lam = μ = ccaRatio B G w z` and solve
the block generalized eigenvalue equation `\eqref{eq: CCA-Eig}`. -/
theorem cca_lagrange_stationary_eq_eig {m l n : ℕ} (B : Matrix (Fin m) (Fin l) ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) (w : Fin l → ℝ) (z : Fin n → ℝ) (μ lam : ℝ)
    (hz : dotProduct z ((Gᵀ * G) *ᵥ z) = 1)
    (hw : dotProduct w ((Bᵀ * B) *ᵥ w) = 1)
    (hstat1 : (Gᵀ * B) *ᵥ w = μ • ((Gᵀ * G) *ᵥ z))
    (hstat2 : (Bᵀ * G) *ᵥ z = lam • ((Bᵀ * B) *ᵥ w)) :
    lam = μ ∧ lam = ccaRatio B G w z ∧
      Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) (Gᵀ * B) (Bᵀ * G) 0 *ᵥ Sum.elim z w =
        lam • (Matrix.fromBlocks (Gᵀ * G) 0 0 (Bᵀ * B) *ᵥ Sum.elim z w) := by
  have hGznorm : dotProduct (G *ᵥ z) (G *ᵥ z) = 1 := by
    rwa [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose] at hz
  have hBwnorm : dotProduct (B *ᵥ w) (B *ᵥ w) = 1 := by
    rwa [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose] at hw
  have hμ : dotProduct z ((Gᵀ * B) *ᵥ w) = μ := by
    rw [hstat1, dotProduct_smul, smul_eq_mul, hz, mul_one]
  have hlam : dotProduct w ((Bᵀ * G) *ᵥ z) = lam := by
    rw [hstat2, dotProduct_smul, smul_eq_mul, hw, mul_one]
  have hcross : dotProduct z ((Gᵀ * B) *ᵥ w) = dotProduct w ((Bᵀ * G) *ᵥ z) := by
    calc dotProduct z ((Gᵀ * B) *ᵥ w)
        = dotProduct (G *ᵥ z) (B *ᵥ w) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              Matrix.transpose_transpose]
      _ = dotProduct (B *ᵥ w) (G *ᵥ z) := dotProduct_comm _ _
      _ = dotProduct w ((Bᵀ * G) *ᵥ z) := by
            symm
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              Matrix.transpose_transpose]
  have hlam_eq : lam = μ := hlam.symm.trans (hcross.symm.trans hμ)
  have hratio : lam = ccaRatio B G w z := by
    rw [ccaRatio, hGznorm, hBwnorm, Real.sqrt_one, mul_one, div_one, hcross, hlam]
  refine ⟨hlam_eq, hratio, ?_⟩
  subst hlam_eq
  ext (i | j) <;>
    simp [Matrix.fromBlocks_mulVec, hstat1, hstat2]

private lemma extend_isOrthonormalCols_to_orthogonal {m k : ℕ} (hk : k ≤ m)
    {Q₁ : Matrix (Fin m) (Fin k) ℝ} (hQ₁ : Q₁.IsOrthonormalCols) :
    ∃ Q : Matrix (Fin m) (Fin m) ℝ,
      Q ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧ leftCols hk Q = Q₁ := by
  obtain ⟨Q₂, hQ₂, h12, hsum⟩ := Matrix.exists_isOrthonormalCols_compl hQ₁
  let Q : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j ↦ match (finSplitEquiv hk).symm j with
      | Sum.inl a => Q₁ i a
      | Sum.inr b => Q₂ i b
  have hleft : leftCols hk Q = Q₁ := by
    ext i a
    have heq : (finSplitEquiv hk).symm (Fin.castLE hk a) = Sum.inl a :=
      (finSplitEquiv hk).symm_apply_eq.mpr (finSplitEquiv_inl hk a).symm
    simp [leftCols_apply, Q, heq]
  have hright : rightCols hk Q = Q₂ := by
    ext i b
    have heq : (finSplitEquiv hk).symm (finSplitEquiv hk (Sum.inr b)) = Sum.inr b :=
      (finSplitEquiv hk).symm_apply_apply (Sum.inr b)
    simp [rightCols_apply, Q, heq]
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, mul_transpose_split hk Q Q, hleft, hright, hsum]
  exact ⟨Q, hQ_orth, hleft⟩

/-- **Connection between CCA and RSVD (`RSVD_CUR.tex` §3, L259–263)**: when `B : m × l` and
`G : m × n` have full column rank (`l ≤ m`, `n ≤ m`), thin QR + SVD yields an explicit
`RestrictedSVD` of `(Gᵀ * B, Gᵀ, B)` whose factors generate exact solutions `(z_i, w_i)` to the
CCA generalized eigenvalue problem `\eqref{eq: CCA-Eig}` with canonical correlation equal to the
`i`-th singular value of `Q_Gᵀ * Q_B`, together with sequential Courant–Fischer variational
optimality `\eqref{eqn:cca}`. -/
theorem cca_rsvd_connection {m l n : ℕ} (hl : l ≤ m) (hn : n ≤ m)
    (B : Matrix (Fin m) (Fin l) ℝ) (G : Matrix (Fin m) (Fin n) ℝ)
    (hB : B.rank = l) (hG : G.rank = n) :
    ∃ (R : RestrictedSVD n l m m) (σ : Fin (min n l) → ℝ),
      R.IsRestrictedSVD (Gᵀ * B) Gᵀ B ∧ Antitone σ ∧ (∀ i, 0 ≤ σ i) ∧
        (let zOf : Fin (min n l) → (Fin n → ℝ) := fun i ↦
          (R.Z⁻¹)ᵀ *ᵥ Pi.single (Fin.castLE (min_le_left n l) i) 1
         let wOf : Fin (min n l) → (Fin l → ℝ) := fun i ↦
          (R.W⁻¹)ᵀ *ᵥ Pi.single (Fin.castLE (min_le_right n l) i) 1
         (∀ i : Fin (min n l),
            dotProduct (zOf i) ((Gᵀ * G) *ᵥ zOf i) = 1 ∧
              dotProduct (wOf i) ((Bᵀ * B) *ᵥ wOf i) = 1 ∧
              ccaRatio B G (wOf i) (zOf i) = σ i ∧
              Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) (Gᵀ * B) (Bᵀ * G) 0 *ᵥ
                Sum.elim (zOf i) (wOf i) =
                σ i • (Matrix.fromBlocks (Gᵀ * G) 0 0 (Bᵀ * B) *ᵥ
                  Sum.elim (zOf i) (wOf i))) ∧
          (∀ i j : Fin (min n l), i ≠ j →
            dotProduct (G *ᵥ zOf i) (G *ᵥ zOf j) = 0 ∧
              dotProduct (B *ᵥ wOf i) (B *ᵥ wOf j) = 0) ∧
          (∀ (i : Fin (min n l)) (w : Fin l → ℝ) (z : Fin n → ℝ),
            B *ᵥ w ≠ 0 → G *ᵥ z ≠ 0 →
            (∀ j : Fin (min n l), j < i → dotProduct (B *ᵥ w) (B *ᵥ wOf j) = 0) →
            (∀ j : Fin (min n l), j < i → dotProduct (G *ᵥ z) (G *ᵥ zOf j) = 0) →
            ccaRatio B G w z ≤ σ i)) := by
  obtain ⟨Q_G, R_G, hQ_G_u, hR_G_tri, _, hG_eq, hR_G_pos⟩ :=
    Matrix.exists_thin_qr_factorization hn G
  obtain ⟨Q_B, R_B, hQ_B_u, hR_B_tri, _, hB_eq, hR_B_pos⟩ :=
    Matrix.exists_thin_qr_factorization hl B
  have hQ_G_on : Q_G.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    simpa [Matrix.isUnitaryCols_iff] using hQ_G_u
  have hQ_B_on : Q_B.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    simpa [Matrix.isUnitaryCols_iff] using hQ_B_u
  have hR_G_unit : IsUnit R_G := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hR_G_tri,
      isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hR_G_pos hG j).ne'
  have hR_B_unit : IsUnit R_B := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hR_B_tri,
      isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hR_B_pos hB j).ne'
  obtain ⟨F, hF⟩ := Matrix.exists_fullSVD (Q_Gᵀ * Q_B)
  rw [Matrix.FullSVD.isFullSVD_def] at hF
  rcases hF with ⟨hFU, hFV, hFs_nonneg, hFs_anti, hF_eval⟩
  have hFU_on : F.U.IsOrthonormalCols := isOrthonormalCols_of_mem_orthogonalGroup hFU
  have hFV_on : F.V.IsOrthonormalCols := isOrthonormalCols_of_mem_orthogonalGroup hFV
  have hQGU_on : (Q_G * F.U).IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Q_Gᵀ, (Matrix.isOrthonormalCols_iff).mp hQ_G_on, Matrix.one_mul,
      (Matrix.isOrthonormalCols_iff).mp hFU_on]
  have hQBV_on : (Q_B * F.V).IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Q_Bᵀ, (Matrix.isOrthonormalCols_iff).mp hQ_B_on, Matrix.one_mul,
      (Matrix.isOrthonormalCols_iff).mp hFV_on]
  obtain ⟨U_r, hU_r_orth, hU_r_left⟩ := extend_isOrthonormalCols_to_orthogonal hn hQGU_on
  obtain ⟨V_r, hV_r_orth, hV_r_left⟩ := extend_isOrthonormalCols_to_orthogonal hl hQBV_on
  let Z : Matrix (Fin n) (Fin n) ℝ := R_Gᵀ * F.U
  let W : Matrix (Fin l) (Fin l) ℝ := R_Bᵀ * F.V
  let DA : Matrix (Fin n) (Fin l) ℝ := F.sigmaMatrix
  let DB : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  let DG : Matrix (Fin m) (Fin l) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  let R : RestrictedSVD n l m m := ⟨U_r, V_r, Z, W, DA, DB, DG⟩
  have hZ_unit : IsUnit Z :=
    ((Matrix.isUnit_iff_isUnit_det _).mpr (by
      rw [Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det _).mp hR_G_unit)).mul
      (isUnit_of_mem_orthogonalGroup hFU)
  have hW_unit : IsUnit W :=
    ((Matrix.isUnit_iff_isUnit_det _).mpr (by
      rw [Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det _).mp hR_B_unit)).mul
      (isUnit_of_mem_orthogonalGroup hFV)
  have hDA_qd : IsQuasiDiagonal DA := (isQuasiDiagonal_def DA).mpr fun i j hij ↦ by
    simp [DA, Matrix.FullSVD.sigmaMatrix_apply, hij]
  have hDB_qd : IsQuasiDiagonal DB := (isQuasiDiagonal_def DB).mpr fun i j hij ↦ by
    simp [DB, hij]
  have hDG_qd : IsQuasiDiagonal DG := (isQuasiDiagonal_def DG).mpr fun i j hij ↦ by
    simp [DG, hij]
  have hA_eq : Gᵀ * B = Z * DA * Wᵀ := by
    calc Gᵀ * B = (R_Gᵀ * Q_Gᵀ) * (Q_B * R_B) := by
          rw [hG_eq, hB_eq, Matrix.transpose_mul]
      _ = R_Gᵀ * (Q_Gᵀ * Q_B) * R_B := by simp only [Matrix.mul_assoc]
      _ = R_Gᵀ * (F.U * F.sigmaMatrix * F.Vᵀ) * R_B := by
          rw [hF_eval, Matrix.FullSVD.eval_def]
      _ = Z * DA * Wᵀ := by
          simp only [Z, DA, W, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hDB_mul : DB * U_rᵀ = (Q_G * F.U)ᵀ := by
    rw [← hU_r_left, topRows_transpose]
    ext i j
    rw [Matrix.mul_apply, topRows_apply, Finset.sum_eq_single (Fin.castLE hn i)]
    · simp [DB]
    · intro k _ hk
      have hne : i.1 ≠ k.1 := fun h ↦ hk (Fin.ext (by simpa using h.symm))
      simp [DB, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hB_G : Gᵀ = Z * DB * U_rᵀ := by
    calc Gᵀ = R_Gᵀ * Q_Gᵀ := by rw [hG_eq, Matrix.transpose_mul]
      _ = R_Gᵀ * (F.U * F.Uᵀ) * Q_Gᵀ := by
          rw [(Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hFU, Matrix.mul_one]
      _ = Z * (Q_G * F.U)ᵀ := by
          simp only [Z, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Z * DB * U_rᵀ := by rw [← hDB_mul]; simp only [Z, Matrix.mul_assoc]
  have hDG_mul : V_r * DG = Q_B * F.V := by
    rw [← hV_r_left]
    ext i j
    rw [Matrix.mul_apply, leftCols_apply, Finset.sum_eq_single (Fin.castLE hl j)]
    · simp [DG]
    · intro k _ hk
      have hne : k.1 ≠ j.1 := fun h ↦ hk (Fin.ext (by simpa using h))
      simp [DG, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hG_B : B = V_r * DG * Wᵀ := by
    calc B = Q_B * R_B := hB_eq
      _ = Q_B * (F.V * F.Vᵀ) * R_B := by
          rw [(Matrix.mem_orthogonalGroup_iff (Fin l) ℝ).mp hFV, Matrix.mul_one]
      _ = (Q_B * F.V) * Wᵀ := by
          simp only [W, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = V_r * DG * Wᵀ := by rw [← hDG_mul]
  have hR_G_det : IsUnit R_G.det := (Matrix.isUnit_iff_isUnit_det _).mp hR_G_unit
  have hR_B_det : IsUnit R_B.det := (Matrix.isUnit_iff_isUnit_det _).mp hR_B_unit
  have hZ_det : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det _).mp hZ_unit
  have hW_det : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det _).mp hW_unit
  have hFU_orth : F.U * F.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hFU
  have hFV_orth : F.V * F.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin l) ℝ).mp hFV
  have hFU_orth' : F.Uᵀ * F.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hFU
  have hFV_orth' : F.Vᵀ * F.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin l) ℝ).mp hFV
  have hZ_inv_t : (Z⁻¹)ᵀ = R_G⁻¹ * F.U := by
    have hmul : Zᵀ * (R_G⁻¹ * F.U) = 1 := by
      calc Zᵀ * (R_G⁻¹ * F.U) = (F.Uᵀ * R_G) * (R_G⁻¹ * F.U) := by
            simp [Z, Matrix.transpose_mul]
        _ = F.Uᵀ * (R_G * R_G⁻¹) * F.U := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.mul_nonsing_inv R_G hR_G_det, Matrix.mul_one, hFU_orth']
    have hZ_t_det : IsUnit Zᵀ.det := by rwa [Matrix.det_transpose]
    rw [Matrix.transpose_nonsing_inv]
    exact Matrix.inv_eq_right_inv hmul
  have hW_inv_t : (W⁻¹)ᵀ = R_B⁻¹ * F.V := by
    have hmul : Wᵀ * (R_B⁻¹ * F.V) = 1 := by
      calc Wᵀ * (R_B⁻¹ * F.V) = (F.Vᵀ * R_B) * (R_B⁻¹ * F.V) := by
            simp [W, Matrix.transpose_mul]
        _ = F.Vᵀ * (R_B * R_B⁻¹) * F.V := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.mul_nonsing_inv R_B hR_B_det, Matrix.mul_one, hFV_orth']
    have hW_t_det : IsUnit Wᵀ.det := by rwa [Matrix.det_transpose]
    rw [Matrix.transpose_nonsing_inv]
    exact Matrix.inv_eq_right_inv hmul
  have hGz_basis : ∀ i : Fin (min n l),
      G *ᵥ ((R.Z⁻¹)ᵀ *ᵥ Pi.single (Fin.castLE (min_le_left n l) i) 1) =
        (Q_G * F.U) *ᵥ Pi.single (Fin.castLE (min_le_left n l) i) 1 := fun i ↦ by
    have hz' : ((Z⁻¹)ᵀ *ᵥ Pi.single (Fin.castLE (min_le_left n l) i) 1) =
        R_G⁻¹ *ᵥ (F.U *ᵥ Pi.single (Fin.castLE (min_le_left n l) i) 1) := by
      rw [hZ_inv_t, Matrix.mulVec_mulVec]
    change G *ᵥ ((Z⁻¹)ᵀ *ᵥ Pi.single (Fin.castLE (min_le_left n l) i) 1) = _
    rw [hz', Matrix.mulVec_mulVec, hG_eq, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv R_G hR_G_det, Matrix.mul_one, Matrix.mulVec_mulVec]
  have hBw_basis : ∀ i : Fin (min n l),
      B *ᵥ ((R.W⁻¹)ᵀ *ᵥ Pi.single (Fin.castLE (min_le_right n l) i) 1) =
        (Q_B * F.V) *ᵥ Pi.single (Fin.castLE (min_le_right n l) i) 1 := fun i ↦ by
    have hw' : ((W⁻¹)ᵀ *ᵥ Pi.single (Fin.castLE (min_le_right n l) i) 1) =
        R_B⁻¹ *ᵥ (F.V *ᵥ Pi.single (Fin.castLE (min_le_right n l) i) 1) := by
      rw [hW_inv_t, Matrix.mulVec_mulVec]
    change B *ᵥ ((W⁻¹)ᵀ *ᵥ Pi.single (Fin.castLE (min_le_right n l) i) 1) = _
    rw [hw', Matrix.mulVec_mulVec, hB_eq, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv R_B hR_B_det, Matrix.mul_one, Matrix.mulVec_mulVec]
  refine ⟨R, F.s, (RestrictedSVD.isRestrictedSVD_def R _ _ _).mpr
      ⟨hU_r_orth, hV_r_orth, hZ_unit, hW_unit, hDA_qd, hDB_qd, hDG_qd, hA_eq, hB_G, hG_B⟩,
    hFs_anti, hFs_nonneg, ⟨?_, ?_, ?_⟩⟩
  · intro i
    dsimp only
    let jL : Fin n := Fin.castLE (min_le_left n l) i
    let jR : Fin l := Fin.castLE (min_le_right n l) i
    let z : Fin n → ℝ := (R.Z⁻¹)ᵀ *ᵥ Pi.single jL 1
    let w : Fin l → ℝ := (R.W⁻¹)ᵀ *ᵥ Pi.single jR 1
    have hGz : G *ᵥ z = (Q_G * F.U) *ᵥ Pi.single jL 1 := hGz_basis i
    have hBw : B *ᵥ w = (Q_B * F.V) *ᵥ Pi.single jR 1 := hBw_basis i
    have hz_unit : dotProduct z ((Gᵀ * G) *ᵥ z) = 1 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose, hGz, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, (Matrix.isOrthonormalCols_iff).mp hQGU_on, Matrix.one_mulVec]
      rw [dotProduct, Finset.sum_eq_single jL]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hw_unit : dotProduct w ((Bᵀ * B) *ᵥ w) = 1 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose, hBw, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, (Matrix.isOrthonormalCols_iff).mp hQBV_on, Matrix.one_mulVec]
      rw [dotProduct, Finset.sum_eq_single jR]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hGtGz : (Gᵀ * G) *ᵥ z = Z *ᵥ Pi.single jL 1 := by
      rw [← Matrix.mulVec_mulVec, hGz, Matrix.mulVec_mulVec, hG_eq, Matrix.transpose_mul,
        Matrix.mul_assoc, ← Matrix.mul_assoc Q_Gᵀ Q_G F.U,
        (Matrix.isOrthonormalCols_iff).mp hQ_G_on, Matrix.one_mul]
    have hBtBw : (Bᵀ * B) *ᵥ w = W *ᵥ Pi.single jR 1 := by
      rw [← Matrix.mulVec_mulVec, hBw, Matrix.mulVec_mulVec, hB_eq, Matrix.transpose_mul,
        Matrix.mul_assoc, ← Matrix.mul_assoc Q_Bᵀ Q_B F.V,
        (Matrix.isOrthonormalCols_iff).mp hQ_B_on, Matrix.one_mul]
    have hDA_e : DA *ᵥ Pi.single jR 1 = F.s i • Pi.single jL 1 := by
      ext k
      simp only [Matrix.mulVec, dotProduct, DA, Matrix.FullSVD.sigmaMatrix_apply,
        Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hkj : k = jL
      · subst hkj; simp [jL, jR]
      · have hne : (k : ℕ) ≠ (jR : ℕ) := fun h ↦ hkj (Fin.ext (by simpa [jL, jR] using h))
        simp [hne, hkj]
    have hDAt_e : DAᵀ *ᵥ Pi.single jL 1 = F.s i • Pi.single jR 1 := by
      ext k
      simp only [Matrix.mulVec, dotProduct, DA, Matrix.transpose_apply,
        Matrix.FullSVD.sigmaMatrix_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hkj : k = jR
      · subst hkj; simp [jL, jR]
      · have hne : (jL : ℕ) ≠ (k : ℕ) := fun h ↦ hkj (Fin.ext (by simpa [jL, jR] using h.symm))
        simp [hne, hkj]
    have hstat1 : (Gᵀ * B) *ᵥ w = F.s i • ((Gᵀ * G) *ᵥ z) := by
      have hWt_w : Wᵀ *ᵥ w = Pi.single jR 1 := by
        change R.Wᵀ *ᵥ ((R.W⁻¹)ᵀ *ᵥ Pi.single jR 1) = Pi.single jR 1
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
          Matrix.nonsing_inv_mul R.W hW_det, Matrix.transpose_one, Matrix.one_mulVec]
      calc (Gᵀ * B) *ᵥ w = (Z * DA * Wᵀ) *ᵥ w := by rw [hA_eq]
        _ = (Z * DA) *ᵥ (Wᵀ *ᵥ w) := by rw [← Matrix.mulVec_mulVec]
        _ = Z *ᵥ (DA *ᵥ Pi.single jR 1) := by rw [hWt_w, ← Matrix.mulVec_mulVec]
        _ = F.s i • (Z *ᵥ Pi.single jL 1) := by rw [hDA_e, Matrix.mulVec_smul]
        _ = F.s i • ((Gᵀ * G) *ᵥ z) := congrArg (F.s i • ·) hGtGz.symm
    have hstat2 : (Bᵀ * G) *ᵥ z = F.s i • ((Bᵀ * B) *ᵥ w) := by
      have hZt_z : Zᵀ *ᵥ z = Pi.single jL 1 := by
        change R.Zᵀ *ᵥ ((R.Z⁻¹)ᵀ *ᵥ Pi.single jL 1) = Pi.single jL 1
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
          Matrix.nonsing_inv_mul R.Z hZ_det, Matrix.transpose_one, Matrix.one_mulVec]
      have hBtG : Bᵀ * G = W * DAᵀ * Zᵀ := by
        calc Bᵀ * G = (Gᵀ * B)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
          _ = (Z * DA * Wᵀ)ᵀ := by rw [hA_eq]
          _ = Wᵀᵀ * (Z * DA)ᵀ := Matrix.transpose_mul _ _
          _ = W * (DAᵀ * Zᵀ) := by rw [Matrix.transpose_transpose, Matrix.transpose_mul]
          _ = W * DAᵀ * Zᵀ := (Matrix.mul_assoc ..).symm
      calc (Bᵀ * G) *ᵥ z = (W * DAᵀ) *ᵥ (Zᵀ *ᵥ z) := by
            rw [hBtG, ← Matrix.mulVec_mulVec]
        _ = W *ᵥ (DAᵀ *ᵥ Pi.single jL 1) := by rw [hZt_z, ← Matrix.mulVec_mulVec]
        _ = F.s i • (W *ᵥ Pi.single jR 1) := by rw [hDAt_e, Matrix.mulVec_smul]
        _ = F.s i • ((Bᵀ * B) *ᵥ w) := congrArg (F.s i • ·) hBtBw.symm
    obtain ⟨_, hrat, heig⟩ := cca_lagrange_stationary_eq_eig B G w z (F.s i) (F.s i)
      hz_unit hw_unit hstat1 hstat2
    exact ⟨hz_unit, hw_unit, hrat.symm, heig⟩
  · intro i j hij
    dsimp only
    have hijL : Fin.castLE (min_le_left n l) i ≠ Fin.castLE (min_le_left n l) j :=
      fun h ↦ hij ((Fin.castLE_injective _) h)
    have hijR : Fin.castLE (min_le_right n l) i ≠ Fin.castLE (min_le_right n l) j :=
      fun h ↦ hij ((Fin.castLE_injective _) h)
    refine ⟨?_, ?_⟩
    · rw [hGz_basis i, hGz_basis j, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, (Matrix.isOrthonormalCols_iff).mp hQGU_on, Matrix.one_mulVec]
      exact Finset.sum_eq_zero fun k _ ↦ by
        simp only [Pi.single_apply]
        split_ifs with h1 h2
        · exact absurd (h1.symm.trans h2) hijL
        · simp
        · simp
        · simp
    · rw [hBw_basis i, hBw_basis j, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, (Matrix.isOrthonormalCols_iff).mp hQBV_on, Matrix.one_mulVec]
      exact Finset.sum_eq_zero fun k _ ↦ by
        simp only [Pi.single_apply]
        split_ifs with h1 h2
        · exact absurd (h1.symm.trans h2) hijR
        · simp
        · simp
        · simp
  · intro i w z hBw_ne hGz_ne hw_orth hz_orth
    let c : Fin n → ℝ := F.Uᵀ *ᵥ (R_G *ᵥ z)
    let d : Fin l → ℝ := F.Vᵀ *ᵥ (R_B *ᵥ w)
    have hGz_c : G *ᵥ z = (Q_G * F.U) *ᵥ c := by
      calc G *ᵥ z = Q_G *ᵥ (R_G *ᵥ z) := by rw [hG_eq, Matrix.mulVec_mulVec]
        _ = Q_G *ᵥ ((F.U * F.Uᵀ) *ᵥ (R_G *ᵥ z)) := by rw [hFU_orth, Matrix.one_mulVec]
        _ = (Q_G * F.U) *ᵥ c := by simp only [c, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hBw_d : B *ᵥ w = (Q_B * F.V) *ᵥ d := by
      calc B *ᵥ w = Q_B *ᵥ (R_B *ᵥ w) := by rw [hB_eq, Matrix.mulVec_mulVec]
        _ = Q_B *ᵥ ((F.V * F.Vᵀ) *ᵥ (R_B *ᵥ w)) := by rw [hFV_orth, Matrix.one_mulVec]
        _ = (Q_B * F.V) *ᵥ d := by simp only [d, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hc_sq : dotProduct (G *ᵥ z) (G *ᵥ z) = ∑ a : Fin n, c a ^ 2 := by
      rw [hGz_c, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, (Matrix.isOrthonormalCols_iff).mp hQGU_on, Matrix.one_mulVec]
      simp only [dotProduct, sq]
    have hd_sq : dotProduct (B *ᵥ w) (B *ᵥ w) = ∑ b : Fin l, d b ^ 2 := by
      rw [hBw_d, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, (Matrix.isOrthonormalCols_iff).mp hQBV_on, Matrix.one_mulVec]
      simp only [dotProduct, sq]
    have hc_zero : ∀ j : Fin (min n l), j < i → c (Fin.castLE (min_le_left n l) j) = 0 := by
      intro j hj
      have ho := hz_orth j hj
      rw [hGz_c, hGz_basis j, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, (Matrix.isOrthonormalCols_iff).mp hQGU_on, Matrix.one_mulVec] at ho
      simp only [dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at ho
      exact ho
    have hd_zero : ∀ j : Fin (min n l), j < i → d (Fin.castLE (min_le_right n l) j) = 0 := by
      intro j hj
      have ho := hw_orth j hj
      rw [hBw_d, hBw_basis j, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, (Matrix.isOrthonormalCols_iff).mp hQBV_on, Matrix.one_mulVec] at ho
      simp only [dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at ho
      exact ho
    have hnum_eq : dotProduct z ((Gᵀ * B) *ᵥ w) =
        ∑ t : Fin (min n l), F.s t * c (Fin.castLE (min_le_left n l) t) *
          d (Fin.castLE (min_le_right n l) t) := by
      have hmid : F.Uᵀ * (Q_Gᵀ * Q_B) * F.V = F.sigmaMatrix := by
        rw [hF_eval, Matrix.FullSVD.eval_def]
        calc F.Uᵀ * (F.U * F.sigmaMatrix * F.Vᵀ) * F.V
            = (F.Uᵀ * F.U) * F.sigmaMatrix * (F.Vᵀ * F.V) := by simp only [Matrix.mul_assoc]
          _ = F.sigmaMatrix := by rw [hFU_orth', hFV_orth', Matrix.one_mul, Matrix.mul_one]
      have hdot : dotProduct z ((Gᵀ * B) *ᵥ w) = dotProduct c (F.sigmaMatrix *ᵥ d) := by
        calc dotProduct z ((Gᵀ * B) *ᵥ w)
            = dotProduct (G *ᵥ z) (B *ᵥ w) := by
                rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                  Matrix.transpose_transpose]
          _ = dotProduct c (((Q_G * F.U)ᵀ * (Q_B * F.V)) *ᵥ d) := by
                rw [hGz_c, hBw_d]
                symm
                rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                  Matrix.transpose_transpose]
          _ = dotProduct c (F.sigmaMatrix *ᵥ d) := by
                have he : (Q_G * F.U)ᵀ * (Q_B * F.V) = F.sigmaMatrix := by
                  simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using hmid
                rw [he]
      rw [hdot, dotProduct]
      calc ∑ a : Fin n, c a * (F.sigmaMatrix *ᵥ d) a
          = ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ a.1 < min n l),
              c a * (F.sigmaMatrix *ᵥ d) a := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            split_ifs with ha
            · rfl
            · have hrow : (F.sigmaMatrix *ᵥ d) a = 0 := by
                rw [Matrix.mulVec, dotProduct]
                refine Finset.sum_eq_zero fun b _ ↦ ?_
                have hne : a.1 ≠ b.1 := fun h ↦ ha (Nat.lt_min.mpr ⟨a.2, h ▸ b.2⟩)
                simp [Matrix.FullSVD.sigmaMatrix_apply, hne]
              rw [hrow, mul_zero]
        _ = ∑ t : Fin (min n l), F.s t * c (Fin.castLE (min_le_left n l) t) *
              d (Fin.castLE (min_le_right n l) t) := by
            refine (Finset.sum_bij (fun t _ ↦ Fin.castLE (min_le_left n l) t)
              (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩)
              (fun _ _ _ _ h ↦ Fin.castLE_injective _ h)
              (fun a ha ↦ ⟨⟨a.1, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun t _ ↦ ?_)).symm
            have hsumd : (F.sigmaMatrix *ᵥ d) (Fin.castLE (min_le_left n l) t) =
                F.s t * d (Fin.castLE (min_le_right n l) t) := by
              rw [Matrix.mulVec, dotProduct,
                Finset.sum_eq_single (Fin.castLE (min_le_right n l) t)]
              · simp [Matrix.FullSVD.sigmaMatrix_apply]
              · intro b _ hb
                have hne : (t : ℕ) ≠ (b : ℕ) := fun h ↦ hb (Fin.ext h.symm)
                simp [Matrix.FullSVD.sigmaMatrix_apply, hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hsumd]
            ring
    have hterm_le : ∀ t : Fin (min n l),
        F.s t * c (Fin.castLE (min_le_left n l) t) * d (Fin.castLE (min_le_right n l) t) ≤
          F.s i * (|c (Fin.castLE (min_le_left n l) t)| *
            |d (Fin.castLE (min_le_right n l) t)|) := fun t ↦ by
      by_cases hti : t < i
      · rw [hc_zero t hti, mul_zero, zero_mul, abs_zero, zero_mul, mul_zero]
      · have hit : i ≤ t := le_of_not_gt hti
        have hcd : c (Fin.castLE (min_le_left n l) t) * d (Fin.castLE (min_le_right n l) t) ≤
            |c (Fin.castLE (min_le_left n l) t)| * |d (Fin.castLE (min_le_right n l) t)| := by
          rw [← abs_mul]
          exact le_abs_self _
        have h1 : F.s t * (c (Fin.castLE (min_le_left n l) t) *
              d (Fin.castLE (min_le_right n l) t)) ≤
            F.s t * (|c (Fin.castLE (min_le_left n l) t)| *
              |d (Fin.castLE (min_le_right n l) t)|) :=
          mul_le_mul_of_nonneg_left hcd (hFs_nonneg t)
        have h2 : F.s t * (|c (Fin.castLE (min_le_left n l) t)| *
              |d (Fin.castLE (min_le_right n l) t)|) ≤
            F.s i * (|c (Fin.castLE (min_le_left n l) t)| *
              |d (Fin.castLE (min_le_right n l) t)|) :=
          mul_le_mul_of_nonneg_right (hFs_anti hit) (by positivity)
        calc F.s t * c (Fin.castLE (min_le_left n l) t) * d (Fin.castLE (min_le_right n l) t)
            = F.s t * (c (Fin.castLE (min_le_left n l) t) *
                d (Fin.castLE (min_le_right n l) t)) := by ring
          _ ≤ F.s i * (|c (Fin.castLE (min_le_left n l) t)| *
                |d (Fin.castLE (min_le_right n l) t)|) := h1.trans h2
    have hcs_abs : (∑ t : Fin (min n l), |c (Fin.castLE (min_le_left n l) t)| *
          |d (Fin.castLE (min_le_right n l) t)|) ^ 2 ≤
        dotProduct (G *ᵥ z) (G *ᵥ z) * dotProduct (B *ᵥ w) (B *ᵥ w) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (min n l)))
        (fun t ↦ |c (Fin.castLE (min_le_left n l) t)|)
        (fun t ↦ |d (Fin.castLE (min_le_right n l) t)|)
      have hc_le : (∑ t : Fin (min n l), |c (Fin.castLE (min_le_left n l) t)| ^ 2) ≤
          ∑ a : Fin n, c a ^ 2 := by
        simp_rw [sq_abs]
        rw [← Finset.sum_image (f := fun a : Fin n ↦ c a ^ 2)
          (g := Fin.castLE (min_le_left n l)) (fun x _ y _ h ↦ Fin.castLE_injective _ h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
      have hd_le : (∑ t : Fin (min n l), |d (Fin.castLE (min_le_right n l) t)| ^ 2) ≤
          ∑ b : Fin l, d b ^ 2 := by
        simp_rw [sq_abs]
        rw [← Finset.sum_image (f := fun b : Fin l ↦ d b ^ 2)
          (g := Fin.castLE (min_le_right n l)) (fun x _ y _ h ↦ Fin.castLE_injective _ h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
      rw [hc_sq, hd_sq]
      exact hcs.trans (mul_le_mul hc_le hd_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hsum_le : ∑ t : Fin (min n l), |c (Fin.castLE (min_le_left n l) t)| *
          |d (Fin.castLE (min_le_right n l) t)| ≤
        Real.sqrt (dotProduct (G *ᵥ z) (G *ᵥ z)) * Real.sqrt (dotProduct (B *ᵥ w) (B *ᵥ w)) := by
      have hGz_nn : 0 ≤ dotProduct (G *ᵥ z) (G *ᵥ z) :=
        Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      rw [← Real.sqrt_mul hGz_nn]
      exact Real.le_sqrt_of_sq_le hcs_abs
    have hnum_le : dotProduct z ((Gᵀ * B) *ᵥ w) ≤
        F.s i * (Real.sqrt (dotProduct (G *ᵥ z) (G *ᵥ z)) *
          Real.sqrt (dotProduct (B *ᵥ w) (B *ᵥ w))) := by
      calc dotProduct z ((Gᵀ * B) *ᵥ w)
          = ∑ t : Fin (min n l), F.s t * c (Fin.castLE (min_le_left n l) t) *
              d (Fin.castLE (min_le_right n l) t) := hnum_eq
        _ ≤ ∑ t : Fin (min n l), F.s i * (|c (Fin.castLE (min_le_left n l) t)| *
              |d (Fin.castLE (min_le_right n l) t)|) := Finset.sum_le_sum fun t _ ↦ hterm_le t
        _ = F.s i * ∑ t : Fin (min n l), |c (Fin.castLE (min_le_left n l) t)| *
              |d (Fin.castLE (min_le_right n l) t)| := (Finset.mul_sum ..).symm
        _ ≤ F.s i * (Real.sqrt (dotProduct (G *ᵥ z) (G *ᵥ z)) *
              Real.sqrt (dotProduct (B *ᵥ w) (B *ᵥ w))) :=
            mul_le_mul_of_nonneg_left hsum_le (hFs_nonneg i)
    have hGz_pos : 0 < dotProduct (G *ᵥ z) (G *ᵥ z) := by
      simpa only [star_trivial] using Matrix.dotProduct_self_star_pos_iff.mpr hGz_ne
    have hBw_pos : 0 < dotProduct (B *ᵥ w) (B *ᵥ w) := by
      simpa only [star_trivial] using Matrix.dotProduct_self_star_pos_iff.mpr hBw_ne
    have hdenom_pos : 0 < Real.sqrt (dotProduct (G *ᵥ z) (G *ᵥ z)) *
        Real.sqrt (dotProduct (B *ᵥ w) (B *ᵥ w)) :=
      mul_pos (Real.sqrt_pos.mpr hGz_pos) (Real.sqrt_pos.mpr hBw_pos)
    rw [ccaRatio, div_le_iff₀ hdenom_pos]
    exact hnum_le

end CCA

/-! ### 2. Constrained Generalized Gauss–Markov Model (§1 L156, §5 L777–785) -/

section GaussMarkov

/-- Objective function `‖y‖² + ‖f‖²` in the constrained generalized Gauss–Markov problem
`\eqref{eq:guass-markov}` (`RSVD_CUR.tex` L156). -/
def gaussMarkovObj {l d : ℕ} (y : Fin l → ℝ) (f : Fin d → ℝ) : ℝ :=
  dotProduct y y + dotProduct f f

/-- Feasibility predicate for `\eqref{eq:guass-markov}`: `b = A x + B y` and `f = G x`. -/
def IsGaussMarkovFeasible {m n l d : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin l) ℝ) (G : Matrix (Fin d) (Fin n) ℝ)
    (b : Fin m → ℝ) (x : Fin n → ℝ) (y : Fin l → ℝ) (f : Fin d → ℝ) : Prop :=
  b = A *ᵥ x + B *ᵥ y ∧ f = G *ᵥ x

/-- Block-system consistency equivalence (`RSVD_CUR.tex` L779): `(x, y, f)` is feasible for
`\eqref{eq:guass-markov}` if and only if `[A, B; G, 0] *ᵥ [x; y] = [b; f]`. -/
theorem gaussMarkov_consistent_iff {m n l d : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin l) ℝ) (G : Matrix (Fin d) (Fin n) ℝ)
    (b : Fin m → ℝ) (x : Fin n → ℝ) (y : Fin l → ℝ) (f : Fin d → ℝ) :
    IsGaussMarkovFeasible A B G b x y f ↔
      Matrix.fromBlocks A B G (0 : Matrix (Fin d) (Fin l) ℝ) *ᵥ Sum.elim x y = Sum.elim b f := by
  rw [IsGaussMarkovFeasible]
  constructor
  · rintro ⟨hb, hf⟩
    ext (i | j)
    · simp [Matrix.fromBlocks_mulVec, ← hb]
    · simp [Matrix.fromBlocks_mulVec, ← hf]
  · intro h
    refine ⟨?_, ?_⟩
    · ext i; simpa [Matrix.fromBlocks_mulVec] using (congrFun h (Sum.inl i)).symm
    · ext j; simpa [Matrix.fromBlocks_mulVec] using (congrFun h (Sum.inr j)).symm

/-- RSVD decoupling of `\eqref{eq:guass-markov}`: orthogonal transformations `U, V` preserve the
objective `‖y‖² + ‖f‖²` while `Z, W` transform the linear constraints into quasi-diagonal
coordinates. -/
theorem gaussMarkov_rsvd_equiv {m n l d : ℕ} {R : RestrictedSVD m n l d}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin l) ℝ}
    {G : Matrix (Fin d) (Fin n) ℝ} (hR : R.IsRestrictedSVD A B G)
    (b : Fin m → ℝ) (x : Fin n → ℝ) (y : Fin l → ℝ) (f : Fin d → ℝ) :
    let xh : Fin n → ℝ := R.Wᵀ *ᵥ x
    let yh : Fin l → ℝ := R.Uᵀ *ᵥ y
    let fh : Fin d → ℝ := R.Vᵀ *ᵥ f
    let bh : Fin m → ℝ := R.Z⁻¹ *ᵥ b
    (IsGaussMarkovFeasible A B G b x y f ↔
      bh = R.DA *ᵥ xh + R.DB *ᵥ yh ∧ fh = R.DG *ᵥ xh) ∧
      (f = G *ᵥ x →
        gaussMarkovObj y f = dotProduct yh yh + dotProduct (R.DG *ᵥ xh) (R.DG *ᵥ xh)) := by
  rw [RestrictedSVD.isRestrictedSVD_def] at hR
  rcases hR with ⟨hU, hV, hZ, _, _, _, _, hA, hB, hG⟩
  have hZ_det : IsUnit R.Z.det := (Matrix.isUnit_iff_isUnit_det _).mp hZ
  have hUU : R.U * R.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin l) ℝ).mp hU
  have hVV : R.V * R.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hV
  have hVtV : R.Vᵀ * R.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hV
  intro xh yh fh bh
  constructor
  · constructor
    · rintro ⟨hb, hf⟩
      refine ⟨?_, ?_⟩
      · calc bh = R.Z⁻¹ *ᵥ b := rfl
          _ = R.Z⁻¹ *ᵥ (A *ᵥ x + B *ᵥ y) := by rw [hb]
          _ = (R.Z⁻¹ * R.Z) *ᵥ (R.DA *ᵥ xh) + (R.Z⁻¹ * R.Z) *ᵥ (R.DB *ᵥ yh) := by
              rw [Matrix.mulVec_add, hA, hB]
              simp only [xh, yh, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = R.DA *ᵥ xh + R.DB *ᵥ yh := by
              rw [Matrix.nonsing_inv_mul R.Z hZ_det, Matrix.one_mulVec, Matrix.one_mulVec]
      · calc fh = R.Vᵀ *ᵥ f := rfl
          _ = (R.Vᵀ * R.V) *ᵥ (R.DG *ᵥ xh) := by
              rw [hf, hG, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
              simp only [xh, ← Matrix.mulVec_mulVec]
          _ = R.DG *ᵥ xh := by rw [hVtV, Matrix.one_mulVec]
    · rintro ⟨hbh, hfh⟩
      refine ⟨?_, ?_⟩
      · calc b = (R.Z * R.Z⁻¹) *ᵥ b := by
              rw [Matrix.mul_nonsing_inv R.Z hZ_det, Matrix.one_mulVec]
          _ = R.Z *ᵥ bh := by rw [← Matrix.mulVec_mulVec]
          _ = R.Z *ᵥ (R.DA *ᵥ xh + R.DB *ᵥ yh) := by rw [hbh]
          _ = A *ᵥ x + B *ᵥ y := by
              rw [Matrix.mulVec_add, hA, hB]
              simp only [xh, yh, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      · calc f = (R.V * R.Vᵀ) *ᵥ f := by rw [hVV, Matrix.one_mulVec]
          _ = R.V *ᵥ fh := by rw [← Matrix.mulVec_mulVec]
          _ = R.V *ᵥ (R.DG *ᵥ xh) := by rw [hfh]
          _ = G *ᵥ x := by simp only [hG, xh, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · intro hf
    have hy_eq : dotProduct yh yh = dotProduct y y := by
      simp only [yh, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
    have hf_eq : dotProduct (R.DG *ᵥ xh) (R.DG *ᵥ xh) = dotProduct f f := by
      calc dotProduct (R.DG *ᵥ xh) (R.DG *ᵥ xh)
          = dotProduct (R.V *ᵥ (R.DG *ᵥ xh)) (R.V *ᵥ (R.DG *ᵥ xh)) := by
              symm
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                Matrix.mulVec_mulVec, hVtV, Matrix.one_mulVec]
        _ = dotProduct f f := by
              rw [hf, hG]; simp only [xh, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [gaussMarkovObj, hy_eq, hf_eq]

/-- Subset-reduced constrained Gauss–Markov feasibility (`RSVD_CUR.tex` L783): any solution
`(x_k, y_k)` to the column-selected system `(A E_p, B E_{p_B}, G E_p)` lifts to a full feasible
triple `(E_p x_k, E_{p_B} y_k, f)` with identical objective when `p_B` is injective. -/
theorem gaussMarkov_reduced_feasible {m n l d k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin l) ℝ) (G : Matrix (Fin d) (Fin n) ℝ)
    (p : Fin k → Fin n) (pB : Fin k → Fin l) (hpB : Function.Injective pB)
    (b : Fin m → ℝ) (f : Fin d → ℝ) (xk yk : Fin k → ℝ)
    (hred : Matrix.fromBlocks (A * Matrix.deimSelectionMatrix p)
      (B * Matrix.deimSelectionMatrix pB) (G * Matrix.deimSelectionMatrix p)
      (0 : Matrix (Fin d) (Fin k) ℝ) *ᵥ Sum.elim xk yk = Sum.elim b f) :
    let x := Matrix.deimSelectionMatrix p *ᵥ xk
    let y := Matrix.deimSelectionMatrix pB *ᵥ yk
    IsGaussMarkovFeasible A B G b x y f ∧ gaussMarkovObj y f = gaussMarkovObj yk f := by
  intro x y
  have hcons : IsGaussMarkovFeasible (A * Matrix.deimSelectionMatrix p)
      (B * Matrix.deimSelectionMatrix pB) (G * Matrix.deimSelectionMatrix p) b xk yk f :=
    (gaussMarkov_consistent_iff _ _ _ b xk yk f).mpr hred
  refine ⟨?_, ?_⟩
  · rcases hcons with ⟨hb, hf⟩
    refine ⟨?_, ?_⟩
    · simpa [x, y, Matrix.mulVec_mulVec] using hb
    · simpa [x, Matrix.mulVec_mulVec] using hf
  · have hy : dotProduct y y = dotProduct yk yk := by
      simp only [y, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, Matrix.deimSelectionMatrix_transpose_mul_self hpB, Matrix.one_mulVec]
    rw [gaussMarkovObj, gaussMarkovObj, hy]

end GaussMarkov

/-! ### 3. Compound Symmetry and AR(1) Covariance Matrices (§5) -/

section CovarianceStructures

/-- Homogeneous compound symmetry covariance matrix
`\nu^2 ((1 - \xi) I + \xi \mathbf{1}\mathbf{1}^T)` (`\eqref{cov:CS}`, `RSVD_CUR.tex` L502). -/
def csCovariance (n : ℕ) (ν ξ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ν ^ 2 * if i = j then 1 else ξ

/-- Unfolded definition of `csCovariance`. -/
theorem csCovariance_def (n : ℕ) (ν ξ : ℝ) :
    csCovariance n ν ξ = Matrix.of fun i j ↦ ν ^ 2 * if i = j then 1 else ξ := by rfl

/-- Unfolded entry formula for `csCovariance`. -/
@[simp] theorem csCovariance_apply (n : ℕ) (ν ξ : ℝ) (i j : Fin n) :
    csCovariance n ν ξ i j = ν ^ 2 * if i = j then 1 else ξ := by
  rw [csCovariance_def]; rfl

theorem csCovariance_isHermitian (n : ℕ) (ν ξ : ℝ) :
    (csCovariance n ν ξ).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, eq_comm]

/-- Quadratic form identity for `csCovariance`:
`x ⬝ᵥ (csCovariance n ν ξ *ᵥ x) = ν^2 * ((1 - ξ) * ∑ x_i^2 + ξ * (∑ x_i)^2)`. -/
theorem csCovariance_quadraticForm (n : ℕ) (ν ξ : ℝ) (x : Fin n → ℝ) :
    dotProduct x (csCovariance n ν ξ *ᵥ x) =
      ν ^ 2 * ((1 - ξ) * (∑ i : Fin n, x i ^ 2) + ξ * (∑ i : Fin n, x i) ^ 2) := by
  have h1 : ∀ i : Fin n, (∑ j : Fin n, (if i = j then (1 : ℝ) else ξ) * x j) =
      (1 - ξ) * x i + ξ * ∑ j : Fin n, x j := fun i ↦ by
    have hsplit : ∀ j : Fin n, (if i = j then (1 : ℝ) else ξ) * x j =
        (if i = j then (1 - ξ) * x j else 0) + ξ * x j := fun j ↦ by
      split_ifs <;> ring
    simp only [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  simp only [dotProduct, Matrix.mulVec, csCovariance_apply]
  calc ∑ i : Fin n, x i * ∑ j : Fin n, ν ^ 2 * (if i = j then 1 else ξ) * x j
      = ν ^ 2 * ∑ i : Fin n, x i * ∑ j : Fin n, (if i = j then (1 : ℝ) else ξ) * x j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ν ^ 2 * ∑ i : Fin n, x i * ((1 - ξ) * x i + ξ * ∑ j : Fin n, x j) := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [h1 i]
    _ = ν ^ 2 * ((1 - ξ) * (∑ i : Fin n, x i ^ 2) + ξ * (∑ i : Fin n, x i) ^ 2) := by
          congr 1
          simp_rw [mul_add, Finset.sum_add_distrib]
          have ha : (∑ i : Fin n, x i * ((1 - ξ) * x i)) = (1 - ξ) * ∑ i : Fin n, x i ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
          have hb : (∑ i : Fin n, x i * (ξ * ∑ j : Fin n, x j)) =
              ξ * (∑ i : Fin n, x i) ^ 2 := by
            rw [sq, Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          rw [ha, hb]

/-- For `n = 1`, `csCovariance 1 ν ξ` is positive definite iff `ν ≠ 0`. -/
theorem csCovariance_posDef_one (ν ξ : ℝ) : (csCovariance 1 ν ξ).PosDef ↔ ν ≠ 0 := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ h0 ↦ ?_, fun hν ↦ ⟨csCovariance_isHermitian 1 ν ξ, fun {x} hx ↦ ?_⟩⟩
  · have := hpos (x := fun _ ↦ 1) (fun h ↦ one_ne_zero (congrFun h 0))
    simp [h0, csCovariance_quadraticForm] at this
  · simp only [star_trivial]
    rw [csCovariance_quadraticForm, Fin.sum_univ_one, Fin.sum_univ_one]
    have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ Fin.fin_one_eq_zero i ▸ h)
    have hsimp : (1 - ξ) * x 0 ^ 2 + ξ * x 0 ^ 2 = x 0 ^ 2 := by ring
    rw [hsimp]
    exact mul_pos (sq_pos_of_ne_zero hν) (sq_pos_of_ne_zero hx0)

/-- Sharp positive-definiteness characterization of the homogeneous compound symmetry matrix
(`\eqref{cov:CS}`) for `2 ≤ n`: positive definite iff `ν ≠ 0` and `-1 / (n - 1) < ξ < 1`. -/
theorem csCovariance_posDef_iff {n : ℕ} (hn : 2 ≤ n) (ν ξ : ℝ) :
    (csCovariance n ν ξ).PosDef ↔ ν ≠ 0 ∧ -(1 : ℝ) / ((n : ℝ) - 1) < ξ ∧ ξ < 1 := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpos⟩
    let v₁ : Fin n → ℝ := fun _ ↦ 1
    have hv₁ : v₁ ≠ 0 := fun h ↦ one_ne_zero (congrFun h ⟨0, by omega⟩)
    have hq₁ := hpos (x := v₁) hv₁
    simp only [star_trivial, csCovariance_quadraticForm, v₁, one_pow, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, mul_one] at hq₁
    have hν2_pos : 0 < ν ^ 2 := by
      by_contra hle
      have h0 : ν ^ 2 = 0 := le_antisymm (le_of_not_gt hle) (sq_nonneg ν)
      rw [h0, zero_mul] at hq₁
      exact (lt_irrefl 0) hq₁
    have hν : ν ≠ 0 := sq_pos_iff.mp hν2_pos
    have hsum1 : (1 - ξ) * (n : ℝ) + ξ * (n : ℝ) ^ 2 =
        (n : ℝ) * (1 + ((n : ℝ) - 1) * ξ) := by ring
    rw [hsum1] at hq₁
    have hlow : 0 < 1 + ((n : ℝ) - 1) * ξ :=
      pos_of_mul_pos_right (pos_of_mul_pos_right hq₁ hν2_pos.le) hn0.le
    have hξ_low : -(1 : ℝ) / ((n : ℝ) - 1) < ξ := by
      rw [div_lt_iff₀ hn1]
      linarith
    let v₂ : Fin n → ℝ := fun i ↦ if i.1 = 0 then 1 else if i.1 = 1 then -1 else 0
    have hv₂ : v₂ ≠ 0 := fun h ↦ by
      have h0 := congrFun h ⟨0, by omega⟩
      simp [v₂] at h0
    have hq₂ := hpos (x := v₂) hv₂
    simp only [star_trivial, csCovariance_quadraticForm] at hq₂
    have hv₂_sum : ∑ i : Fin n, v₂ i = 0 := by
      rw [← Equiv.sum_comp (finSplitEquiv hn), Fintype.sum_sum_type]
      have htail : ∑ b : Fin (n - 2), v₂ (finSplitEquiv hn (Sum.inr b)) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by
          simp only [v₂, finSplitEquiv_inr]
          split_ifs <;> first | omega | simp
      rw [htail, add_zero, Fin.sum_univ_two]
      simp [v₂]
    have hv₂_sq : ∑ i : Fin n, v₂ i ^ 2 = 2 := by
      rw [← Equiv.sum_comp (finSplitEquiv hn), Fintype.sum_sum_type]
      have htail : ∑ b : Fin (n - 2), v₂ (finSplitEquiv hn (Sum.inr b)) ^ 2 = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by
          simp only [v₂, finSplitEquiv_inr]
          split_ifs <;> first | omega | simp
      rw [htail, add_zero, Fin.sum_univ_two]
      simp [v₂]; norm_num
    rw [hv₂_sum, hv₂_sq] at hq₂
    have hξ_high : ξ < 1 := by nlinarith
    exact ⟨hν, hξ_low, hξ_high⟩
  · rintro ⟨hν, hξ_low, hξ_high⟩
    refine ⟨csCovariance_isHermitian n ν ξ, fun {x} hx ↦ ?_⟩
    simp only [star_trivial, csCovariance_quadraticForm]
    have hxsq_pos : 0 < ∑ i : Fin n, x i ^ 2 := by
      obtain ⟨i₀, hi₀⟩ : ∃ i₀, x i₀ ≠ 0 := by
        by_contra h; push Not at h; exact hx (funext h)
      exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i))
        ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    have hcs : (∑ i : Fin n, x i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, x i ^ 2 := by
      simpa using
        (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := x))
    have hinner_pos : 0 < (1 - ξ) * (∑ i : Fin n, x i ^ 2) + ξ * (∑ i : Fin n, x i) ^ 2 := by
      by_cases hξ0 : 0 ≤ ξ
      · have h1 : 0 < (1 - ξ) * ∑ i : Fin n, x i ^ 2 :=
          mul_pos (sub_pos.mpr hξ_high) hxsq_pos
        have h2 : 0 ≤ ξ * (∑ i : Fin n, x i) ^ 2 := mul_nonneg hξ0 (sq_nonneg _)
        linarith
      · have hneg : ξ < 0 := lt_of_not_ge hξ0
        have hmult : ξ * ((n : ℝ) * ∑ i : Fin n, x i ^ 2) ≤ ξ * (∑ i : Fin n, x i) ^ 2 :=
          mul_le_mul_of_nonpos_left hcs hneg.le
        have hlow' : 0 < 1 + ((n : ℝ) - 1) * ξ := by
          have := (div_lt_iff₀ hn1).mp hξ_low
          linarith
        have hge : (1 + ((n : ℝ) - 1) * ξ) * ∑ i : Fin n, x i ^ 2 ≤
            (1 - ξ) * (∑ i : Fin n, x i ^ 2) + ξ * (∑ i : Fin n, x i) ^ 2 := by
          linarith
        exact lt_of_lt_of_le (mul_pos hlow' hxsq_pos) hge
    exact mul_pos (sq_pos_of_ne_zero hν) hinner_pos

/-- Homogeneous first-order autoregressive AR(1) covariance matrix
`(\mathrm{AR}(1)_{\mathrm{cov}})_{i,j} = \nu^2 \xi^{|i - j|}` (`\eqref{cov:AR}`, L510). -/
def ar1Covariance (n : ℕ) (ν ξ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ν ^ 2 * ξ ^ Int.natAbs ((i : ℤ) - (j : ℤ))

@[simp] theorem ar1Covariance_apply (n : ℕ) (ν ξ : ℝ) (i j : Fin n) :
    ar1Covariance n ν ξ i j = ν ^ 2 * ξ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := by
  rw [ar1Covariance]; rfl

/-- Explicit lower-triangular Cholesky factor `L` for `ar1Covariance n ν ξ` (`|ξ| < 1`). -/
noncomputable def ar1CholeskyFactor (n : ℕ) (ν ξ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.1 < j.1 then 0
    else if j.1 = 0 then ν * ξ ^ i.1
    else ν * Real.sqrt (1 - ξ ^ 2) * ξ ^ (i.1 - j.1)

private lemma geom_sum_one_sub_sq (ξ : ℝ) (k : ℕ) :
    (1 - ξ ^ 2) * ∑ j ∈ Finset.range k, (ξ ^ 2) ^ j = 1 - (ξ ^ 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring

/-- Exact Cholesky Gram factorization `L * Lᵀ = ar1Covariance n ν ξ` whenever `|ξ| ≤ 1`. -/
theorem ar1CholeskyFactor_mul_transpose (n : ℕ) (ν : ℝ) {ξ : ℝ} (hξ : |ξ| ≤ 1) :
    ar1CholeskyFactor n ν ξ * (ar1CholeskyFactor n ν ξ)ᵀ = ar1Covariance n ν ξ := by
  have h1ξ : 0 ≤ 1 - ξ ^ 2 := by nlinarith [sq_abs ξ, abs_le.mp hξ]
  have hsq : Real.sqrt (1 - ξ ^ 2) ^ 2 = 1 - ξ ^ 2 := Real.sq_sqrt h1ξ
  have hsymm : ∀ a b : Fin n, a.1 ≤ b.1 →
      (ar1CholeskyFactor n ν ξ * (ar1CholeskyFactor n ν ξ)ᵀ) a b =
        ar1Covariance n ν ξ a b := by
    intro a b hab
    rw [Matrix.mul_apply, ar1Covariance_apply]
    simp only [Matrix.transpose_apply]
    have hnat : Int.natAbs ((a : ℤ) - (b : ℤ)) = b.1 - a.1 := by omega
    rw [hnat]
    have hsplit : (∑ k : Fin n, ar1CholeskyFactor n ν ξ a k * ar1CholeskyFactor n ν ξ b k) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ a.1),
          ar1CholeskyFactor n ν ξ a k * ar1CholeskyFactor n ν ξ b k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · rfl
      · have hlt : a < k := Fin.lt_def.mpr (Nat.lt_of_not_le hk)
        simp [ar1CholeskyFactor, hlt]
    rw [hsplit]
    have h0mem : (⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) a.2⟩ : Fin n) ∈
        Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ a.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩
    rw [← Finset.add_sum_erase _ _ h0mem]
    have h0term : ar1CholeskyFactor n ν ξ a ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) a.2⟩ *
        ar1CholeskyFactor n ν ξ b ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) a.2⟩ =
        ν ^ 2 * ξ ^ (b.1 - a.1) * (ξ ^ 2) ^ a.1 := by
      simp only [ar1CholeskyFactor, Matrix.of_apply, Nat.not_lt_zero, ↓reduceIte]
      have hpow : ξ ^ a.1 * ξ ^ b.1 = ξ ^ (b.1 - a.1) * (ξ ^ 2) ^ a.1 := by
        rw [← pow_add, ← pow_mul, ← pow_add]
        congr 1
        omega
      linarith [show ν * ξ ^ a.1 * (ν * ξ ^ b.1) = ν ^ 2 * (ξ ^ a.1 * ξ ^ b.1) by ring,
        congrArg (ν ^ 2 * ·) hpow]
    have hrest : ∑ k ∈ (Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ a.1)).erase
        ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) a.2⟩,
        ar1CholeskyFactor n ν ξ a k * ar1CholeskyFactor n ν ξ b k =
        ν ^ 2 * ξ ^ (b.1 - a.1) * ((1 - ξ ^ 2) * ∑ j ∈ Finset.range a.1, (ξ ^ 2) ^ j) := by
      have hbi : (Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ a.1)).erase
          ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) a.2⟩ =
          (Finset.range a.1).image (fun j ↦ ⟨a.1 - j, by omega⟩) := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, Finset.mem_range, ne_eq]
        constructor
        · rintro ⟨hk0, hka⟩
          have hk0' : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
          refine ⟨a.1 - k.1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hk0') hka)
            (Nat.pos_of_ne_zero hk0'), Fin.ext ?_⟩
          dsimp only
          omega
        · rintro ⟨j, hj, rfl⟩
          refine ⟨fun h ↦ ?_, by dsimp only; omega⟩
          have hv := congrArg Fin.val h
          dsimp only at hv
          omega
      rw [hbi, Finset.sum_image]
      · rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hja : j < a.1 := Finset.mem_range.mp hj
        have h1 : ¬ a.1 < a.1 - j := by omega
        have h2 : ¬ b.1 < a.1 - j := by omega
        have h3 : a.1 - j ≠ 0 := by omega
        simp only [ar1CholeskyFactor, Matrix.of_apply, h1, h2, h3, ↓reduceIte]
        have he1 : a.1 - (a.1 - j) = j := by omega
        have he2 : b.1 - (a.1 - j) = (b.1 - a.1) + j := by omega
        rw [he1, he2, pow_add]
        calc ν * Real.sqrt (1 - ξ ^ 2) * ξ ^ j *
              (ν * Real.sqrt (1 - ξ ^ 2) * (ξ ^ (b.1 - a.1) * ξ ^ j))
            = ν ^ 2 * ξ ^ (b.1 - a.1) *
                (Real.sqrt (1 - ξ ^ 2) ^ 2 * (ξ ^ j * ξ ^ j)) := by ring
          _ = ν ^ 2 * ξ ^ (b.1 - a.1) * ((1 - ξ ^ 2) * (ξ ^ 2) ^ j) := by
                rw [hsq, ← pow_add, ← pow_mul, two_mul]
      · intro j₁ hj₁ j₂ hj₂ heq
        have hj₁' := Finset.mem_range.mp hj₁
        have hj₂' := Finset.mem_range.mp hj₂
        have hval := congrArg Fin.val heq
        dsimp at hval
        omega
    rw [h0term, hrest, geom_sum_one_sub_sq]
    ring
  ext i j
  rcases le_total i.1 j.1 with hij | hji
  · exact hsymm i j hij
  · have htr : (ar1CholeskyFactor n ν ξ * (ar1CholeskyFactor n ν ξ)ᵀ) i j =
        (ar1CholeskyFactor n ν ξ * (ar1CholeskyFactor n ν ξ)ᵀ) j i := by
      have hs : ((ar1CholeskyFactor n ν ξ * (ar1CholeskyFactor n ν ξ)ᵀ)ᵀ) =
          ar1CholeskyFactor n ν ξ * (ar1CholeskyFactor n ν ξ)ᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      exact congrFun (congrFun hs j) i
    have ha_symm : ar1Covariance n ν ξ j i = ar1Covariance n ν ξ i j := by
      simp only [ar1Covariance_apply]
      rw [← Int.natAbs_neg, neg_sub]
    rw [htr, hsymm j i hji, ha_symm]

/-- Positive definiteness of the homogeneous AR(1) covariance matrix (`\eqref{cov:AR}`) for every
`ν ≠ 0` and `|ξ| < 1`. -/
theorem ar1Covariance_posDef (n : ℕ) {ν ξ : ℝ} (hν : ν ≠ 0) (hξ : |ξ| < 1) :
    (ar1Covariance n ν ξ).PosDef := by
  have h1ξ : 0 < 1 - ξ ^ 2 := by nlinarith [sq_abs ξ, abs_lt.mp hξ]
  have hL_tri : (ar1CholeskyFactor n ν ξ)ᵀ.IsUpperTriangular := fun i j hij ↦ by
    have hji : j.1 < i.1 := hij
    simp only [Matrix.transpose_apply, ar1CholeskyFactor, Matrix.of_apply, hji, ↓reduceIte]
  have hL_det : (ar1CholeskyFactor n ν ξ)ᵀ.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hL_tri]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    have hii : ¬ i.1 < i.1 := lt_irrefl i.1
    simp only [Matrix.transpose_apply, ar1CholeskyFactor, Matrix.of_apply, hii, ↓reduceIte]
    split_ifs with hi0
    · simpa [hi0] using hν
    · rw [Nat.sub_self, pow_zero, mul_one]
      exact mul_ne_zero hν (Real.sqrt_pos.mpr h1ξ).ne'
  have hLt_inj : Function.Injective (ar1CholeskyFactor n ν ξ)ᵀ.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hL_det))
  rw [← ar1CholeskyFactor_mul_transpose n ν hξ.le]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun {x} hx ↦ ?_⟩
  · ext i j; simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
  · have hLtx : (ar1CholeskyFactor n ν ξ)ᵀ *ᵥ x ≠ 0 := fun h ↦
      hx (hLt_inj (h.trans (Matrix.mulVec_zero _).symm))
    have hdot : dotProduct x ((ar1CholeskyFactor n ν ξ * (ar1CholeskyFactor n ν ξ)ᵀ) *ᵥ x) =
        dotProduct ((ar1CholeskyFactor n ν ξ)ᵀ *ᵥ x) ((ar1CholeskyFactor n ν ξ)ᵀ *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simpa only [star_trivial, hdot] using Matrix.dotProduct_self_star_pos_iff.mpr hLtx

end CovarianceStructures

end Papers.arxiv_2204_02113
