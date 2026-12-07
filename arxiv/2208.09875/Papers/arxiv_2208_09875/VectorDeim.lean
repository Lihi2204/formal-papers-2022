module

public import Papers.arxiv_2208_09875.Prelims
public import PaperLib.NumericalAnalysis.LinearAlgebra.PivotedQR

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Farazmand, Arvind K. Saibaba,
   "Tensor-based flow reconstruction from optimally located sensor measurements",
   arXiv:2208.09875 (v2), https://arxiv.org/abs/2208.09875, DOI:
   https://doi.org/10.1017/jfm.2023.269. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# Vectorized POD-DEIM Sensor Placement and Error Bounds

Formalization of Section 2.2 (Eqs. (2.2)–(2.3)) and Section 3.2 (Eq. (3.2)) of
`arXiv:2208.09875v2`:
- CPQR sensor selection (`Matrix.IsColPivotedQR`, `Matrix.pivotedRowEmbed`), block factorization
  $U_r^\top [P_1\ P_2] = Q_1 [R_{11}\ R_{12}]$, unweighted orthonormality/projector bridges
  (`isQOrthonormal_one_iff`, `qOrthProj_one_eq`), and invertibility of $S^\top U_r$.
- Vectorized POD-DEIM reconstruction Eq. (2.2) and interpolation at selected sensors.
- Training-set Frobenius error bound Eq. (2.3) and test-set $\ell_2$ error bound Eq. (3.2).
-/

public section

namespace Papers.arxiv_2208_09875

open Matrix

/-! ### 1. Selection Matrices, CPQR Block Structure, and Invertibility -/

section VectorDeimSelection

/-- `Matrix.colSelectMatrix` and `Matrix.deimSelectionMatrix` coincide definitionally. -/
theorem colSelectMatrix_eq_deimSelectionMatrix {N r : ℕ} (σ : Fin r ↪ Fin N) :
    Matrix.colSelectMatrix (Fin N) σ = Matrix.deimSelectionMatrix σ := by
  ext i j
  simp

/-- Complementary `(N - r)`-column embedding extracted from a permutation `π : Equiv.Perm (Fin N)`
for `hr : r ≤ N`, forming the second block `P₂` alongside `Matrix.pivotedRowEmbed hr π`. -/
def complementEmbed {N r : ℕ} (hr : r ≤ N) (π : Equiv.Perm (Fin N)) : Fin (N - r) ↪ Fin N where
  toFun k := π ⟨r + k.1, by omega⟩
  inj' a b hab := Fin.ext (by have h := congrArg Fin.val (π.injective hab); dsimp at h; omega)

/-- Definitional unfolding of `complementEmbed`. -/
theorem complementEmbed_def {N r : ℕ} (hr : r ≤ N) (π : Equiv.Perm (Fin N)) :
    complementEmbed hr π =
      ⟨fun k ↦ π ⟨r + k.1, by omega⟩, fun a b hab ↦
        Fin.ext (by have h := congrArg Fin.val (π.injective hab); dsimp at h; omega)⟩ := by
  rfl

/-- Evaluation of `complementEmbed`. -/
@[simp] theorem complementEmbed_apply {N r : ℕ} (hr : r ≤ N) (π : Equiv.Perm (Fin N))
    (k : Fin (N - r)) : complementEmbed hr π k = π ⟨r + k.1, by omega⟩ := by rfl

/-- For `U : Matrix (Fin N) (Fin r) ℝ`, `Matrix.IsQOrthonormal 1 U` is equivalent to
`U.IsOrthonormalCols`. -/
theorem isQOrthonormal_one_iff {m r : Type*} [Fintype m] [DecidableEq m] [DecidableEq r]
    (U : Matrix m r ℝ) :
    Matrix.IsQOrthonormal (1 : Matrix m m ℝ) U ↔ U.IsOrthonormalCols := by
  rw [Matrix.isQOrthonormal_def, Matrix.mul_one, Matrix.isOrthonormalCols_iff]

/-- For `Q = 1`, `Matrix.qOrthProj 1 U = U * Uᵀ`. -/
theorem qOrthProj_one_eq {m r : Type*} [Fintype m] [DecidableEq m] [Fintype r]
    (U : Matrix m r ℝ) : Matrix.qOrthProj (1 : Matrix m m ℝ) U = U * Uᵀ := by
  rw [Matrix.qOrthProj_def, Matrix.mul_one]

/-- Block factorization `Uᵀ * [P₁ P₂] = Q₁ * [R₁₁ R₁₂]` from Golub column-pivoted QR
`Uᵀ.IsColPivotedQR π Q R`, together with `Sᵀ * S = 1` for `S = P₁`. -/
theorem cpqr_block_factorization {N r : ℕ} (hr : r ≤ N) (U : Matrix (Fin N) (Fin r) ℝ)
    {π : Equiv.Perm (Fin N)} {Q : Matrix (Fin r) (Fin r) ℝ} {R : Matrix (Fin r) (Fin N) ℝ}
    (hQR : Uᵀ.IsColPivotedQR π Q R) :
    let S := Matrix.colSelectMatrix (Fin N) (Matrix.pivotedRowEmbed hr π)
    let P₂ := Matrix.colSelectMatrix (Fin N) (complementEmbed hr π)
    let R₁₁ := R.submatrix id (Fin.castLE hr)
    let R₁₂ := R.submatrix id (fun k : Fin (N - r) ↦ ⟨r + k.1, by omega⟩)
    Q ∈ orthogonalGroup (Fin r) ℝ ∧ R₁₁.IsUpperTriangular ∧ Uᵀ * S = Q * R₁₁ ∧
      Uᵀ * P₂ = Q * R₁₂ ∧ Sᵀ * S = 1 := by
  refine ⟨hQR.orthogonal_mem, hQR.isUpperTriangular_submatrix_castLE hr,
    hQR.mul_colSelectMatrix_pivotedRowEmbed hr, ?_,
    Matrix.transpose_colSelectMatrix_mul_self _⟩
  rw [Matrix.mul_colSelectMatrix_transpose]
  ext i k
  simpa [Matrix.mul_apply] using congrFun (congrFun hQR.submatrix_eq i) ⟨r + k.1, by omega⟩

/-- When `U : Matrix (Fin N) (Fin r) ℝ` has orthonormal columns and `r ≤ N`, column-pivoted QR
`Uᵀ.IsColPivotedQR π Q R` guarantees that `Sᵀ * U` is invertible (`IsUnit`), where
`S = Matrix.colSelectMatrix (Fin N) (Matrix.pivotedRowEmbed hr π)`. -/
theorem isUnit_transpose_colSelectMatrix_mul_pivotedRowEmbed_of_isOrthonormalCols {N r : ℕ}
    (hr : r ≤ N) {U : Matrix (Fin N) (Fin r) ℝ} (hU : U.IsOrthonormalCols)
    {π : Equiv.Perm (Fin N)} {Q : Matrix (Fin r) (Fin r) ℝ} {R : Matrix (Fin r) (Fin N) ℝ}
    (hQR : Uᵀ.IsColPivotedQR π Q R) :
    IsUnit ((Matrix.colSelectMatrix (Fin N) (Matrix.pivotedRowEmbed hr π))ᵀ * U) := by
  have hrank : U.rank = r := hU.rank_eq_card.trans (Fintype.card_fin r)
  have hpos : ∀ k : Fin r, 0 < R.submatrix id (Fin.castLE hr) k k :=
    hQR.diag_submatrix_castLE_pos_of_rank_eq hr hrank
  have hdet_ne : ((Matrix.colSelectMatrix (Fin N) (Matrix.pivotedRowEmbed hr π))ᵀ * U).det ≠ 0 := by
    intro h0
    have habs := hQR.abs_det_colSelect_mul_eq_prod_diag hr
    rw [h0, abs_zero] at habs
    have hprod_pos : 0 < ∏ k : Fin r, R.submatrix id (Fin.castLE hr) k k :=
      Finset.prod_pos fun k _ ↦ hpos k
    linarith
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet_ne)

/-- Every `U : Matrix (Fin N) (Fin r) ℝ` with orthonormal columns (`r ≤ N`) admits a CPQR
sensor selection `σ : Fin r ↪ Fin N` with invertible `Sᵀ * U`. -/
theorem exists_cpqr_deim_selection {N r : ℕ} (hr : r ≤ N) {U : Matrix (Fin N) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) :
    ∃ σ : Fin r ↪ Fin N, IsUnit ((Matrix.colSelectMatrix (Fin N) σ)ᵀ * U) := by
  obtain ⟨π, Q, R, hQR⟩ := Matrix.exists_colPivoted_qr Uᵀ
  exact ⟨Matrix.pivotedRowEmbed hr π,
    isUnit_transpose_colSelectMatrix_mul_pivotedRowEmbed_of_isOrthonormalCols hr hU hQR⟩

end VectorDeimSelection

/-! ### 2. Vector-DEIM Reconstruction (Eq. 2.2) and Error Bounds (Eqs. 2.3 and 3.2) -/

section VectorDeimErrors

/-- **Vectorized POD-DEIM reconstruction** (Section 2.2, Eq. 2.2):
`f ≈ U_r *ᵥ (U_r(I, :)⁻¹ *ᵥ y)` given measurements `y : Fin r → ℝ` at sensor indices `σ`. -/
noncomputable def vectorDeimRecon {N r : ℕ} (U : Matrix (Fin N) (Fin r) ℝ)
    (σ : Fin r ↪ Fin N) (y : Fin r → ℝ) : Fin N → ℝ :=
  U *ᵥ (((Matrix.colSelectMatrix (Fin N) σ)ᵀ * U)⁻¹ *ᵥ y)

/-- Definitional unfolding of `vectorDeimRecon`. -/
theorem vectorDeimRecon_def {N r : ℕ} (U : Matrix (Fin N) (Fin r) ℝ) (σ : Fin r ↪ Fin N)
    (y : Fin r → ℝ) :
    vectorDeimRecon U σ y = U *ᵥ (((Matrix.colSelectMatrix (Fin N) σ)ᵀ * U)⁻¹ *ᵥ y) := by rfl

/-- Equivalent submatrix form `U_r *ᵥ ((U_r(I, :))⁻¹ *ᵥ y)` in Eq. (2.2). -/
theorem vectorDeimRecon_eq_submatrix_inv {N r : ℕ} (U : Matrix (Fin N) (Fin r) ℝ)
    (σ : Fin r ↪ Fin N) (y : Fin r → ℝ) :
    vectorDeimRecon U σ y = U *ᵥ ((U.rowSubmatrix σ)⁻¹ *ᵥ y) := by
  rw [vectorDeimRecon_def, Matrix.transpose_colSelectMatrix_mul]

/-- When fed sensor measurements `y = f ∘ σ = Sᵀ *ᵥ f`, `vectorDeimRecon` coincides with applying
the DEIM oblique projector `Matrix.deimProj U (Matrix.colSelectMatrix (Fin N) σ)` to `f`. -/
theorem vectorDeimRecon_measure_eq_deimProj {N r : ℕ} (U : Matrix (Fin N) (Fin r) ℝ)
    (σ : Fin r ↪ Fin N) (f : Fin N → ℝ) :
    vectorDeimRecon U σ (f ∘ σ) =
      Matrix.deimProj U (Matrix.colSelectMatrix (Fin N) σ) *ᵥ f := by
  rw [vectorDeimRecon_def, colSelectMatrix_eq_deimSelectionMatrix,
    ← Matrix.transpose_deimSelectionMatrix_mulVec σ f, Matrix.deimProj_def,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Interpolation property of vector-DEIM: when `Sᵀ * U` is invertible, the reconstruction
`vectorDeimRecon U σ (f ∘ σ)` matches `f` at every sensor location `σ j`. -/
theorem vectorDeimRecon_interp {N r : ℕ} {U : Matrix (Fin N) (Fin r) ℝ} {σ : Fin r ↪ Fin N}
    (hInv : IsUnit ((Matrix.colSelectMatrix (Fin N) σ)ᵀ * U)) (f : Fin N → ℝ) :
    vectorDeimRecon U σ (f ∘ σ) ∘ σ = f ∘ σ := by
  rw [vectorDeimRecon_measure_eq_deimProj, colSelectMatrix_eq_deimSelectionMatrix]
  have h1 := Matrix.deimProj_interp_eq (U := U) (E := Matrix.deimSelectionMatrix σ)
    (by simpa only [colSelectMatrix_eq_deimSelectionMatrix] using hInv) f
  rwa [Matrix.transpose_deimSelectionMatrix_mulVec,
    Matrix.transpose_deimSelectionMatrix_mulVec] at h1

open scoped Matrix.Norms.Frobenius in
/-- Exact Frobenius residual of a top-`r` left singular basis `U` of `G : Matrix (Fin N) (Fin T) ℝ`:
`‖G - U * Uᵀ * G‖_F = √(∑_{j ∈ [r, min N T)} σ_j(G)^2)`. -/
theorem frobenius_norm_one_sub_mul_transpose_mul_eq {N T r : ℕ} (G : Matrix (Fin N) (Fin T) ℝ)
    {U : Matrix (Fin N) (Fin r) ℝ} (hU : G.IsTopLeftSingularBasis r U) :
    ‖G - U * Uᵀ * G‖ = Real.sqrt (∑ j ∈ Finset.Ico r (min N T), G.singularValue j ^ 2) := by
  have hfac : G - U * Uᵀ * G = (1 - U * Uᵀ) * G := by rw [Matrix.sub_mul, Matrix.one_mul]
  rw [hfac]
  refine (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt ?_)
  rw [hU.frobenius_norm_one_sub_mul_transpose_mul_sq, Fintype.card_fin, Fintype.card_fin]

open scoped Matrix.Norms.Frobenius in
/-- **Vectorized POD-DEIM training error bound (Section 2.2, Eq. 2.3)**:
`‖G - U_r * (U_r(I, :))⁻¹ * G(I, :)‖_F ≤ ‖(Sᵀ * U_r)⁻¹‖_2 * (∑_{j=r}^{min(N,T)-1} σ_j(G)^2)^{1/2}`
for `1 ≤ r` and any sensor selection `σ : Fin r ↪ Fin N` with `IsUnit (Sᵀ * U_r)`. -/
theorem vectorDeim_training_frobenius_error_le {N T r : ℕ} (hr_pos : 1 ≤ r)
    (G : Matrix (Fin N) (Fin T) ℝ) {U : Matrix (Fin N) (Fin r) ℝ}
    (hU : G.IsTopLeftSingularBasis r U) {σ : Fin r ↪ Fin N}
    (hInv : IsUnit ((Matrix.colSelectMatrix (Fin N) σ)ᵀ * U)) :
    ‖G - U * (U.rowSubmatrix σ)⁻¹ * G.rowSubmatrix σ‖ ≤
      Matrix.spectralNorm ((Matrix.colSelectMatrix (Fin N) σ)ᵀ * U)⁻¹ *
        Real.sqrt (∑ j ∈ Finset.Ico r (min N T), G.singularValue j ^ 2) := by
  have _ : Nonempty (Fin r) := ⟨⟨0, hr_pos⟩⟩
  let S := Matrix.colSelectMatrix (Fin N) σ
  let P := Matrix.deimProj U S
  have hres : G - U * (U.rowSubmatrix σ)⁻¹ * G.rowSubmatrix σ = (1 - P) * G := by
    rw [Matrix.sub_mul, Matrix.one_mul, ← Matrix.transpose_colSelectMatrix_mul U σ,
      ← Matrix.transpose_colSelectMatrix_mul G σ]
    simp only [P, S, Matrix.deimProj_def, Matrix.mul_assoc]
  have hfac : (1 - P) * G = (1 - P) * ((1 - U * Uᵀ) * G) := by
    rw [← Matrix.mul_assoc, ← qOrthProj_one_eq U]
    rw [Matrix.one_sub_deimProj_mul_one_sub_qOrthProj 1 hInv]
  have hle_mul : ‖(1 - P) * G‖ ≤ Matrix.spectralNorm (1 - P) * ‖(1 - U * Uᵀ) * G‖ := by
    rw [hfac, Matrix.spectralNorm_def]
    exact Matrix.frobenius_norm_mul_le_opNorm_mul _ _
  have hU_orth : Matrix.IsQOrthonormal (1 : Matrix (Fin N) (Fin N) ℝ) U :=
    (isQOrthonormal_one_iff U).mpr hU.1
  have hP_norm : Matrix.spectralNorm (1 - P) ≤ Matrix.spectralNorm (Sᵀ * U)⁻¹ := by
    rw [spectralNorm_eq_l2OpNorm, spectralNorm_eq_l2OpNorm, ← qOpNorm_one_eq_l2_opNorm,
      ← qOpNorm_one_eq_l2_opNorm]
    have hszyld := Matrix.qOpNorm_one_sub_deimProj_le_qOpNorm_deimProj
      (Matrix.PosDef.one (n := Fin N) (R := ℝ)) hInv
    have hinv_eq : Matrix.qOpNorm (1 : Matrix (Fin N) (Fin N) ℝ) P =
        Matrix.qOpNorm (1 : Matrix (Fin r) (Fin r) ℝ) (Sᵀ * U)⁻¹ := by
      simpa only [P, S, colSelectMatrix_eq_deimSelectionMatrix] using
        Matrix.qOpNorm_deimProj_eq_qOpNorm_inv hU_orth σ.injective
    exact hszyld.trans_eq hinv_eq
  rw [hres]
  refine hle_mul.trans ?_
  have htail : ‖(1 - U * Uᵀ) * G‖ =
      Real.sqrt (∑ j ∈ Finset.Ico r (min N T), G.singularValue j ^ 2) := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    exact frobenius_norm_one_sub_mul_transpose_mul_eq G hU
  rw [htail]
  exact mul_le_mul_of_nonneg_right hP_norm (Real.sqrt_nonneg _)

open scoped Matrix.Norms.Frobenius in
/-- Vectorized POD-DEIM training error bound Eq. (2.3) specialized to the literal CPQR sensor
selection `Matrix.pivotedRowEmbed hr π` from `Uᵀ.IsColPivotedQR π Q R`. -/
theorem vectorDeim_training_frobenius_error_le_cpqr {N T r : ℕ} (hr_pos : 1 ≤ r) (hr : r ≤ N)
    (G : Matrix (Fin N) (Fin T) ℝ) {U : Matrix (Fin N) (Fin r) ℝ}
    (hU : G.IsTopLeftSingularBasis r U) {π : Equiv.Perm (Fin N)}
    {Q : Matrix (Fin r) (Fin r) ℝ} {R : Matrix (Fin r) (Fin N) ℝ}
    (hQR : Uᵀ.IsColPivotedQR π Q R) :
    let σ := Matrix.pivotedRowEmbed hr π
    ‖G - U * (U.rowSubmatrix σ)⁻¹ * G.rowSubmatrix σ‖ ≤
      Matrix.spectralNorm ((Matrix.colSelectMatrix (Fin N) σ)ᵀ * U)⁻¹ *
        Real.sqrt (∑ j ∈ Finset.Ico r (min N T), G.singularValue j ^ 2) := by
  exact vectorDeim_training_frobenius_error_le hr_pos G hU
    (isUnit_transpose_colSelectMatrix_mul_pivotedRowEmbed_of_isOrthonormalCols hr hU.1 hQR)

open scoped Matrix.Norms.Frobenius in
/-- Vectorized POD-DEIM training error bound Eq. (2.3) constructed directly from an ordered thin
SVD `D` of `G` and a CPQR factorization of the truncated POD basis `U_r := D.U[:, 0..r)`. -/
theorem vectorDeim_training_frobenius_error_le_orderedThinSVD {N T r : ℕ} (hr_pos : 1 ≤ r)
    (hr_min : r ≤ min N T) (G : Matrix (Fin N) (Fin T) ℝ)
    {D : Matrix.CompactSVD N T (min N T)} (hD : D.IsOrderedThinSVD G) :
    let U := D.U.submatrix id (Fin.castLE hr_min)
    ∃ σ : Fin r ↪ Fin N,
      IsUnit ((Matrix.colSelectMatrix (Fin N) σ)ᵀ * U) ∧
      ‖G - U * (U.rowSubmatrix σ)⁻¹ * G.rowSubmatrix σ‖ ≤
        Matrix.spectralNorm ((Matrix.colSelectMatrix (Fin N) σ)ᵀ * U)⁻¹ *
          Real.sqrt (∑ j ∈ Finset.Ico r (min N T), G.singularValue j ^ 2) := by
  let U := D.U.submatrix id (Fin.castLE hr_min)
  have hU : G.IsTopLeftSingularBasis r U := hD.isTopLeftSingularBasis_submatrix hr_min
  obtain ⟨π, Q, R, hQR⟩ := Matrix.exists_colPivoted_qr Uᵀ
  have hr : r ≤ N := hr_min.trans (min_le_left N T)
  refine ⟨Matrix.pivotedRowEmbed hr π,
    isUnit_transpose_colSelectMatrix_mul_pivotedRowEmbed_of_isOrthonormalCols hr hU.1 hQR, ?_⟩
  exact vectorDeim_training_frobenius_error_le_cpqr hr_pos hr G hU hQR

/-- **Vectorized POD-DEIM test-sample $\ell_2$ error bound (Section 3.2, Eq. 3.2 /
Chaturantabut–Sorensen 2010 Lemma 3.2)**:
`‖f - U_r *ᵥ (Sᵀ * U_r)⁻¹ *ᵥ (Sᵀ *ᵥ f)‖_2 ≤ ‖(Sᵀ * U_r)⁻¹‖_2 * ‖f - U_r *ᵥ U_rᵀ *ᵥ f‖_2`. -/
theorem vectorDeim_test_l2_error_le {N r : ℕ} (hr_pos : 1 ≤ r) {U : Matrix (Fin N) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) {σ : Fin r ↪ Fin N}
    (hInv : IsUnit ((Matrix.colSelectMatrix (Fin N) σ)ᵀ * U)) (f : Fin N → ℝ) :
    ‖WithLp.toLp 2 (f - vectorDeimRecon U σ (f ∘ σ))‖ ≤
      Matrix.spectralNorm ((Matrix.colSelectMatrix (Fin N) σ)ᵀ * U)⁻¹ *
        ‖WithLp.toLp 2 (f - (U * Uᵀ) *ᵥ f)‖ := by
  have _ : Nonempty (Fin r) := ⟨⟨0, hr_pos⟩⟩
  have hq := Matrix.qNorm_sub_deimProj_one_le
    ((isQOrthonormal_one_iff U).mpr hU) σ.injective
    (by simpa only [colSelectMatrix_eq_deimSelectionMatrix] using hInv) f
  simp only [← colSelectMatrix_eq_deimSelectionMatrix] at hq
  rw [← vectorDeimRecon_measure_eq_deimProj, qNorm_one_eq_norm_toLp,
    qNorm_one_eq_norm_toLp, qOpNorm_one_eq_l2_opNorm, ← spectralNorm_eq_l2OpNorm,
    qOrthProj_one_eq, Matrix.sub_mulVec, Matrix.one_mulVec] at hq
  exact hq

end VectorDeimErrors

end Papers.arxiv_2208_09875
