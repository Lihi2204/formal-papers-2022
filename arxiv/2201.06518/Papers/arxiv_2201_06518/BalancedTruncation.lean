module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quirin Aumann, Steffen W. R. Werner,
   "Structured model order reduction for vibro-acoustic problems using interpolation and
   balancing methods", arXiv:2201.06518v1, https://arxiv.org/abs/2201.06518, DOI:
   https://doi.org/10.1016/j.jsv.2022.117363. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Papers.arxiv_2201_06518.CompanionLyapunov

/-!
# Second-Order Balanced Truncation Formulas and Companion Structure Recovery

Truncated compact SVD algebra, all eight second-order balanced truncation formulas (`v`, `fv`,
`vpm`, `pm`, `pv`, `vp`, `p`, `so`), biorthogonality and partitioned Gramian diagonalization, and
first-order Petrov–Galerkin companion projection with second-order structure recovery under
standard Lean axioms.

## Main declarations
* `svdTruncU`, `svdTruncT`, `svdTruncSigma`, `svdTruncInvSqrt`, `isOrthonormalCols_svdTruncU`,
  `isOrthonormalCols_svdTruncT`, `svdTruncU_transpose_mul`, `mul_svdTruncT`,
  `svdTruncU_transpose_mul_svdTruncT`, `svdTrunc_biorthogonal`, `svdTrunc_left_gram`,
  `svdTrunc_right_gram`.
* `sobtVW`, `sobtVV`, `sobtV_properties`, `sobtFVV`, `sobtFVW`, `sobtFV_properties`, `sobtVPMW`,
  `sobtVPMV`, `sobtVPM_properties`, `sobtPMW`, `sobtPMV`, `sobtPM_properties`, `sobtPVW`,
  `sobtPVV`, `sobtPV_properties`, `sobtVPW`, `sobtVPV`, `sobtVP_properties`, `sobtPosW`,
  `sobtPosV`, `sobtPos_properties`.
* `sobtSOWp`, `sobtSOVp`, `sobtSOWv`, `sobtSOVv`, `sobtSOS`, `sobtSOM`, `sobtSOC`, `sobtSOK`,
  `sobtSOF`, `sobtSOG`, `sobtSO_gramian_properties`, `sobtSO_quad_inv_eq_companion_projected`,
  `sobtSO_transfer_eq_companion_projected`.

## Source correspondence
Formalizes Table 1 and the second-order structure-recovery transfer identity of Section 3.4
(Equation (18), `sections/mor.tex` lines 419–596) of Q. Aumann and S. W. R. Werner
(`arXiv:2201.06518v1`). In Equation (18) (`sections/mor.tex` line 593), the coupling matrix is
printed as `S = W_p V_v` without transposing `W_p` (and `T_v` omits the transpose superscript in
Table 1 Row 8, line 507); `sobtSOS W_p V_v = W_pᵀ * V_v` repairs this and recovers the projected
companion transfer function (`sobtSO_transfer_eq_companion_projected`; see `DominantSubspace.lean`
for the counterexample).
-/

public section
namespace Papers.arxiv_2201_06518
open Matrix

/-! ### 1. Truncated `Matrix.CompactSVD` Algebra -/

section TruncatedSVD
variable {k₁ k₂ q r : ℕ}

/-- Leading `r` left singular vectors `U₁ = D.U(:, 1:r)` of `D : CompactSVD k₁ k₂ q`. -/
def svdTruncU (D : CompactSVD k₁ k₂ q) (hr : r ≤ q) : Matrix (Fin k₁) (Fin r) ℝ :=
  D.U.submatrix id (Fin.castLE hr)
/-- Definitional expansion of `svdTruncU`. -/
theorem svdTruncU_def (D : CompactSVD k₁ k₂ q) (hr : r ≤ q) :
    svdTruncU D hr = D.U.submatrix id (Fin.castLE hr) := by rfl
/-- Leading `r` right singular vectors `T₁ = D.V(:, 1:r)` of `D : CompactSVD k₁ k₂ q`. -/
def svdTruncT (D : CompactSVD k₁ k₂ q) (hr : r ≤ q) : Matrix (Fin k₂) (Fin r) ℝ :=
  D.V.submatrix id (Fin.castLE hr)
/-- Definitional expansion of `svdTruncT`. -/
theorem svdTruncT_def (D : CompactSVD k₁ k₂ q) (hr : r ≤ q) :
    svdTruncT D hr = D.V.submatrix id (Fin.castLE hr) := by rfl
/-- Leading `r × r` singular-value diagonal matrix `Σ₁` of `D : CompactSVD k₁ k₂ q`. -/
def svdTruncSigma (D : CompactSVD k₁ k₂ q) (hr : r ≤ q) : Matrix (Fin r) (Fin r) ℝ :=
  diagonal fun i : Fin r ↦ D.s (Fin.castLE hr i)
/-- Definitional expansion of `svdTruncSigma`. -/
theorem svdTruncSigma_def (D : CompactSVD k₁ k₂ q) (hr : r ≤ q) :
    svdTruncSigma D hr = diagonal fun i : Fin r ↦ D.s (Fin.castLE hr i) := by rfl
/-- Inverse square-root diagonal matrix `Σ₁^{-1/2}` of the leading `r` singular values. -/
noncomputable def svdTruncInvSqrt (D : CompactSVD k₁ k₂ q) (hr : r ≤ q) :
    Matrix (Fin r) (Fin r) ℝ := diagonal fun i : Fin r ↦ (Real.sqrt (D.s (Fin.castLE hr i)))⁻¹
/-- Definitional expansion of `svdTruncInvSqrt`. -/
theorem svdTruncInvSqrt_def (D : CompactSVD k₁ k₂ q) (hr : r ≤ q) :
    svdTruncInvSqrt D hr = diagonal fun i : Fin r ↦ (Real.sqrt (D.s (Fin.castLE hr i)))⁻¹ := by
  rfl

private theorem isOrthonormalCols_submatrix_castLE {m : ℕ} {Q : Matrix (Fin m) (Fin q) ℝ}
    (hQ : Q.IsOrthonormalCols) (hr : r ≤ q) :
    (Q.submatrix id (Fin.castLE hr)).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff] at hQ ⊢; refine Matrix.ext fun i j ↦ ?_
  have hij := congrFun (congrFun hQ (Fin.castLE hr i)) (Fin.castLE hr j)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply] at hij ⊢
  simpa only [(Fin.castLE_injective hr).eq_iff] using hij

/-- Column orthonormality `(svdTruncU D hr)ᵀ * svdTruncU D hr = 1` for a compact SVD `D`. -/
theorem isOrthonormalCols_svdTruncU {D : CompactSVD k₁ k₂ q} {A : Matrix (Fin k₁) (Fin k₂) ℝ}
    (hD : D.IsCompactSVD A) (hr : r ≤ q) : (svdTruncU D hr).IsOrthonormalCols := by
  rw [svdTruncU_def]
  exact isOrthonormalCols_submatrix_castLE (D.isCompactSVD_def A |>.mp hD).1 hr
/-- Column orthonormality `(svdTruncT D hr)ᵀ * svdTruncT D hr = 1` for a compact SVD `D`. -/
theorem isOrthonormalCols_svdTruncT {D : CompactSVD k₁ k₂ q} {A : Matrix (Fin k₁) (Fin k₂) ℝ}
    (hD : D.IsCompactSVD A) (hr : r ≤ q) : (svdTruncT D hr).IsOrthonormalCols := by
  rw [svdTruncT_def]
  exact isOrthonormalCols_submatrix_castLE (D.isCompactSVD_def A |>.mp hD).2.1 hr

/-- Left-truncated SVD identity `(svdTruncU D hr)ᵀ * A = svdTruncSigma D hr * (svdTruncT D hr)ᵀ`.
-/
theorem svdTruncU_transpose_mul {D : CompactSVD k₁ k₂ q} {A : Matrix (Fin k₁) (Fin k₂) ℝ}
    (hD : D.IsCompactSVD A) (hr : r ≤ q) :
    (svdTruncU D hr)ᵀ * A = svdTruncSigma D hr * (svdTruncT D hr)ᵀ := by
  rcases (D.isCompactSVD_iff A).mp hD with ⟨hU, _, _, rfl⟩
  have hUTU : (svdTruncU D hr)ᵀ * D.U =
      (1 : Matrix (Fin q) (Fin q) ℝ).submatrix (Fin.castLE hr) id := by
    refine Matrix.ext fun i j ↦ ?_
    simpa only [svdTruncU_def, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
      id_eq, Matrix.one_apply] using congrFun (congrFun hU (Fin.castLE hr i)) j
  rw [CompactSVD.eval_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUTU]
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hr i)]
  · simp [svdTruncSigma_def, svdTruncT_def, mul_diagonal, Matrix.one_apply]
  · intro b _ hb
    have h0 : ((1 : Matrix (Fin q) (Fin q) ℝ).submatrix (Fin.castLE hr) id * diagonal D.s) i b =
        0 := by rw [mul_diagonal, submatrix_apply, id_eq, one_apply_ne (Ne.symm hb), zero_mul]
    rw [h0, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Right-truncated SVD identity `A * svdTruncT D hr = svdTruncU D hr * svdTruncSigma D hr`. -/
theorem mul_svdTruncT {D : CompactSVD k₁ k₂ q} {A : Matrix (Fin k₁) (Fin k₂) ℝ}
    (hD : D.IsCompactSVD A) (hr : r ≤ q) :
    A * svdTruncT D hr = svdTruncU D hr * svdTruncSigma D hr := by
  have ht := svdTruncU_transpose_mul hD.transpose hr
  rw [svdTruncU_def, CompactSVD.transpose_U, ← svdTruncT_def, svdTruncT_def D.transpose,
    CompactSVD.transpose_V, ← svdTruncU_def, svdTruncSigma_def, CompactSVD.transpose_s,
    ← svdTruncSigma_def] at ht
  simpa [transpose_mul, svdTruncSigma_def, diagonal_transpose] using congrArg Matrix.transpose ht

/-- Two-sided truncated SVD diagonalization `(svdTruncU D hr)ᵀ * A * svdTruncT D hr = Σ₁`. -/
theorem svdTruncU_transpose_mul_svdTruncT {D : CompactSVD k₁ k₂ q}
    {A : Matrix (Fin k₁) (Fin k₂) ℝ} (hD : D.IsCompactSVD A) (hr : r ≤ q) :
    (svdTruncU D hr)ᵀ * A * svdTruncT D hr = svdTruncSigma D hr := by
  rw [svdTruncU_transpose_mul hD hr, Matrix.mul_assoc,
    isOrthonormalCols_iff.mp (isOrthonormalCols_svdTruncT hD hr), Matrix.mul_one]

private theorem svdTruncInvSqrt_transpose (D : CompactSVD k₁ k₂ q) (hr : r ≤ q) :
    (svdTruncInvSqrt D hr)ᵀ = svdTruncInvSqrt D hr := by
  rw [svdTruncInvSqrt_def, diagonal_transpose]
private theorem svdTruncSigma_transpose (D : CompactSVD k₁ k₂ q) (hr : r ≤ q) :
    (svdTruncSigma D hr)ᵀ = svdTruncSigma D hr := by rw [svdTruncSigma_def, diagonal_transpose]

private theorem svdTruncInvSqrt_mul_sigma_mul {D : CompactSVD k₁ k₂ q} {hr : r ≤ q}
    (hpos : ∀ i : Fin r, 0 < D.s (Fin.castLE hr i)) :
    svdTruncInvSqrt D hr * svdTruncSigma D hr * svdTruncInvSqrt D hr = 1 := by
  rw [svdTruncInvSqrt_def, svdTruncSigma_def, diagonal_mul_diagonal, diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; simp only [diagonal_apply_eq, one_apply_eq]
    have hsq : Real.sqrt (D.s (Fin.castLE hr i)) ≠ 0 := (Real.sqrt_pos.mpr (hpos i)).ne'
    calc (Real.sqrt (D.s (Fin.castLE hr i)))⁻¹ * D.s (Fin.castLE hr i) *
          (Real.sqrt (D.s (Fin.castLE hr i)))⁻¹
        = (Real.sqrt (D.s (Fin.castLE hr i)) * Real.sqrt (D.s (Fin.castLE hr i))) *
            ((Real.sqrt (D.s (Fin.castLE hr i)))⁻¹ *
              (Real.sqrt (D.s (Fin.castLE hr i)))⁻¹) := by
            rw [Real.mul_self_sqrt (hpos i).le]; ring
      _ = 1 := by field_simp [hsq]
  · simp [hij]

private theorem svdTruncInvSqrt_mul_sigma_sq_mul {D : CompactSVD k₁ k₂ q} {hr : r ≤ q}
    (hpos : ∀ i : Fin r, 0 < D.s (Fin.castLE hr i)) :
    svdTruncInvSqrt D hr * (svdTruncSigma D hr * svdTruncSigma D hr) * svdTruncInvSqrt D hr =
      svdTruncSigma D hr := by
  have hc : svdTruncInvSqrt D hr * (svdTruncSigma D hr * svdTruncSigma D hr) *
      svdTruncInvSqrt D hr = (svdTruncInvSqrt D hr * svdTruncSigma D hr * svdTruncInvSqrt D hr) *
      svdTruncSigma D hr := by
    rw [svdTruncInvSqrt_def, svdTruncSigma_def]; simp only [diagonal_mul_diagonal]
    congr 1; funext i; ring
  rw [hc, svdTruncInvSqrt_mul_sigma_mul hpos, Matrix.one_mul]

/-- Master balanced biorthogonality identity `(Σ₁^{-1/2} U₁ᵀ) A (T₁ Σ₁^{-1/2}) = I_r`. -/
theorem svdTrunc_biorthogonal {D : CompactSVD k₁ k₂ q} {A : Matrix (Fin k₁) (Fin k₂) ℝ}
    (hD : D.IsCompactSVD A) {hr : r ≤ q} (hpos : ∀ i : Fin r, 0 < D.s (Fin.castLE hr i)) :
    (svdTruncInvSqrt D hr * (svdTruncU D hr)ᵀ) * A *
      (svdTruncT D hr * svdTruncInvSqrt D hr) = 1 := by
  calc (svdTruncInvSqrt D hr * (svdTruncU D hr)ᵀ) * A * (svdTruncT D hr * svdTruncInvSqrt D hr)
      = svdTruncInvSqrt D hr * ((svdTruncU D hr)ᵀ * A * svdTruncT D hr) *
          svdTruncInvSqrt D hr := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [svdTruncU_transpose_mul_svdTruncT hD hr, svdTruncInvSqrt_mul_sigma_mul hpos]

/-- Master left Gramian balancing identity `(Σ₁^{-1/2} U₁ᵀ A)(Σ₁^{-1/2} U₁ᵀ A)ᵀ = Σ₁`. -/
theorem svdTrunc_left_gram {D : CompactSVD k₁ k₂ q} {A : Matrix (Fin k₁) (Fin k₂) ℝ}
    (hD : D.IsCompactSVD A) {hr : r ≤ q} (hpos : ∀ i : Fin r, 0 < D.s (Fin.castLE hr i)) :
    (svdTruncInvSqrt D hr * (svdTruncU D hr)ᵀ * A) *
      (svdTruncInvSqrt D hr * (svdTruncU D hr)ᵀ * A)ᵀ = svdTruncSigma D hr := by
  have hT := isOrthonormalCols_iff.mp (isOrthonormalCols_svdTruncT hD hr)
  have hL : svdTruncInvSqrt D hr * (svdTruncU D hr)ᵀ * A =
      svdTruncInvSqrt D hr * svdTruncSigma D hr * (svdTruncT D hr)ᵀ := by
    rw [Matrix.mul_assoc, svdTruncU_transpose_mul hD hr, Matrix.mul_assoc]
  rw [hL, transpose_mul, transpose_mul, transpose_transpose, svdTruncInvSqrt_transpose,
    svdTruncSigma_transpose]
  calc svdTruncInvSqrt D hr * svdTruncSigma D hr * (svdTruncT D hr)ᵀ *
        (svdTruncT D hr * (svdTruncSigma D hr * svdTruncInvSqrt D hr))
      = svdTruncInvSqrt D hr * svdTruncSigma D hr * ((svdTruncT D hr)ᵀ * svdTruncT D hr) *
          svdTruncSigma D hr * svdTruncInvSqrt D hr := by simp only [Matrix.mul_assoc]
    _ = svdTruncSigma D hr := by
          rw [hT, Matrix.mul_one]
          simpa only [Matrix.mul_assoc] using svdTruncInvSqrt_mul_sigma_sq_mul hpos

/-- Master right Gramian balancing identity `(A T₁ Σ₁^{-1/2})ᵀ (A T₁ Σ₁^{-1/2}) = Σ₁`. -/
theorem svdTrunc_right_gram {D : CompactSVD k₁ k₂ q} {A : Matrix (Fin k₁) (Fin k₂) ℝ}
    (hD : D.IsCompactSVD A) {hr : r ≤ q} (hpos : ∀ i : Fin r, 0 < D.s (Fin.castLE hr i)) :
    (A * svdTruncT D hr * svdTruncInvSqrt D hr)ᵀ *
      (A * svdTruncT D hr * svdTruncInvSqrt D hr) = svdTruncSigma D hr := by
  have hU := isOrthonormalCols_iff.mp (isOrthonormalCols_svdTruncU hD hr)
  rw [mul_svdTruncT hD hr, transpose_mul, transpose_mul, svdTruncInvSqrt_transpose,
    svdTruncSigma_transpose]
  calc svdTruncInvSqrt D hr * (svdTruncSigma D hr * (svdTruncU D hr)ᵀ) *
        (svdTruncU D hr * svdTruncSigma D hr * svdTruncInvSqrt D hr)
      = svdTruncInvSqrt D hr * svdTruncSigma D hr * ((svdTruncU D hr)ᵀ * svdTruncU D hr) *
          svdTruncSigma D hr * svdTruncInvSqrt D hr := by simp only [Matrix.mul_assoc]
    _ = svdTruncSigma D hr := by
          rw [hU, Matrix.mul_one]
          simpa only [Matrix.mul_assoc] using svdTruncInvSqrt_mul_sigma_sq_mul hpos
end TruncatedSVD

/-! ### 2. Second-Order Balanced Truncation Formulas (`v`, `fv`, `vpm`, `pm`, `pv`, `vp`, `p`) -/

section SOBTFormulas
variable {n k_o k_c q q_p q_v r : ℕ}

/-- Velocity SOBT (`v`) left basis `W = L_v * U₁ * Σ₁^{-1/2}`. -/
noncomputable def sobtVW (L_v : Matrix (Fin n) (Fin k_o) ℝ) (D : CompactSVD k_o k_c q)
    (hr : r ≤ q) : Matrix (Fin n) (Fin r) ℝ := L_v * svdTruncU D hr * svdTruncInvSqrt D hr
/-- Definitional expansion of `sobtVW`. -/
theorem sobtVW_def (L_v : Matrix (Fin n) (Fin k_o) ℝ) (D : CompactSVD k_o k_c q) (hr : r ≤ q) :
    sobtVW L_v D hr = L_v * svdTruncU D hr * svdTruncInvSqrt D hr := by rfl
/-- Velocity SOBT (`v`) right basis `V = R_v * T₁ * Σ₁^{-1/2}`. -/
noncomputable def sobtVV (R_v : Matrix (Fin n) (Fin k_c) ℝ) (D : CompactSVD k_o k_c q)
    (hr : r ≤ q) : Matrix (Fin n) (Fin r) ℝ := R_v * svdTruncT D hr * svdTruncInvSqrt D hr
/-- Definitional expansion of `sobtVV`. -/
theorem sobtVV_def (R_v : Matrix (Fin n) (Fin k_c) ℝ) (D : CompactSVD k_o k_c q) (hr : r ≤ q) :
    sobtVV R_v D hr = R_v * svdTruncT D hr * svdTruncInvSqrt D hr := by rfl

/-- **Velocity SOBT (`v`) balancing**: `Wᵀ M V = I_r` and both velocity Gramians equal `Σ₁`. -/
theorem sobtV_properties {M : Matrix (Fin n) (Fin n) ℝ} {L_v : Matrix (Fin n) (Fin k_o) ℝ}
    {R_v : Matrix (Fin n) (Fin k_c) ℝ} {D : CompactSVD k_o k_c q}
    (hD : D.IsCompactSVD (L_vᵀ * M * R_v)) {hr : r ≤ q}
    (hpos : ∀ i : Fin r, 0 < D.s (Fin.castLE hr i)) :
    (sobtVW L_v D hr)ᵀ * M * sobtVV R_v D hr = 1 ∧
    (sobtVW L_v D hr)ᵀ * M * (R_v * R_vᵀ) * Mᵀ * sobtVW L_v D hr = svdTruncSigma D hr ∧
    (sobtVV R_v D hr)ᵀ * Mᵀ * (L_v * L_vᵀ) * M * sobtVV R_v D hr = svdTruncSigma D hr := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← svdTrunc_biorthogonal hD hpos, sobtVW_def, sobtVV_def, transpose_mul, transpose_mul,
      svdTruncInvSqrt_transpose]; simp only [Matrix.mul_assoc]
  · rw [← svdTrunc_left_gram hD hpos, sobtVW_def]
    simp only [transpose_mul, transpose_transpose, svdTruncInvSqrt_transpose, Matrix.mul_assoc]
  · rw [← svdTrunc_right_gram hD hpos, sobtVV_def]
    simp only [transpose_mul, transpose_transpose, svdTruncInvSqrt_transpose, Matrix.mul_assoc]

/-- Free-velocity SOBT (`fv`) right basis `V = R_p * T₁ * Σ₁^{-1/2}`. -/
noncomputable def sobtFVV (R_p : Matrix (Fin n) (Fin k_c) ℝ) (D : CompactSVD k_o k_c q)
    (hr : r ≤ q) : Matrix (Fin n) (Fin r) ℝ := R_p * svdTruncT D hr * svdTruncInvSqrt D hr
/-- Definitional expansion of `sobtFVV`. -/
theorem sobtFVV_def (R_p : Matrix (Fin n) (Fin k_c) ℝ) (D : CompactSVD k_o k_c q) (hr : r ≤ q) :
    sobtFVV R_p D hr = R_p * svdTruncT D hr * svdTruncInvSqrt D hr := by rfl
/-- Free-velocity SOBT (`fv`) left basis `W = V = sobtFVV R_p D hr`. -/
noncomputable def sobtFVW (R_p : Matrix (Fin n) (Fin k_c) ℝ) (D : CompactSVD k_o k_c q)
    (hr : r ≤ q) : Matrix (Fin n) (Fin r) ℝ := sobtFVV R_p D hr
/-- Definitional expansion of `sobtFVW`. -/
theorem sobtFVW_def (R_p : Matrix (Fin n) (Fin k_c) ℝ) (D : CompactSVD k_o k_c q) (hr : r ≤ q) :
    sobtFVW R_p D hr = sobtFVV R_p D hr := by rfl

/-- **Free-velocity SOBT (`fv`) balancing and SPD preservation**: `W = V`, the observability
position Gramian diagonalizes to `Σ₁`, and projection preserves `IsSymm` and `PosDef`. -/
theorem sobtFV_properties {L_p : Matrix (Fin n) (Fin k_o) ℝ} {R_p : Matrix (Fin n) (Fin k_c) ℝ}
    {D : CompactSVD k_o k_c q} (hD : D.IsCompactSVD (L_pᵀ * R_p)) {hr : r ≤ q}
    (hpos : ∀ i : Fin r, 0 < D.s (Fin.castLE hr i)) :
    sobtFVW R_p D hr = sobtFVV R_p D hr ∧
    (sobtFVV R_p D hr)ᵀ * (L_p * L_pᵀ) * sobtFVV R_p D hr = svdTruncSigma D hr ∧
    (∀ A : Matrix (Fin n) (Fin n) ℝ, A.IsSymm →
      ((sobtFVW R_p D hr)ᵀ * A * sobtFVV R_p D hr).IsSymm) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℝ, A.PosDef →
      ((sobtFVW R_p D hr)ᵀ * A * sobtFVV R_p D hr).PosDef) := by
  have hv := sobtV_properties (M := (1 : Matrix (Fin n) (Fin n) ℝ))
    (by simpa [Matrix.mul_one] using hD) hpos
  simp only [Matrix.mul_one, transpose_one] at hv; rw [sobtFVV_def, ← sobtVV_def]
  have hinj : Function.Injective (sobtVV R_p D hr).mulVec := fun u v huv ↦ by
    calc u = ((sobtVW L_p D hr)ᵀ * sobtVV R_p D hr) *ᵥ u := by rw [hv.1, one_mulVec]
      _ = (sobtVW L_p D hr)ᵀ *ᵥ (sobtVV R_p D hr *ᵥ v) := by rw [← mulVec_mulVec, huv]
      _ = v := by rw [mulVec_mulVec, hv.1, one_mulVec]
  refine ⟨sobtFVW_def R_p D hr, hv.2.2, fun A hA ↦ ?_, fun A hA ↦ ?_⟩
  · rw [sobtFVW_def, sobtFVV_def, ← sobtVV_def, Matrix.IsSymm, transpose_mul, transpose_mul,
      transpose_transpose, hA.eq, Matrix.mul_assoc]
  · rw [sobtFVW_def, sobtFVV_def, ← sobtVV_def, ← conjTranspose_eq_transpose_of_trivial]
    exact hA.conjTranspose_mul_mul_same hinj

/-- Velocity-position-mass SOBT (`vpm`) left basis `W = M⁻ᵀ * L_p * U₁ * Σ₁^{-1/2}`. -/
noncomputable def sobtVPMW (M : Matrix (Fin n) (Fin n) ℝ) (L_p : Matrix (Fin n) (Fin k_o) ℝ)
    (D : CompactSVD k_o k_c q) (hr : r ≤ q) : Matrix (Fin n) (Fin r) ℝ :=
  (M⁻¹)ᵀ * L_p * svdTruncU D hr * svdTruncInvSqrt D hr
/-- Definitional expansion of `sobtVPMW`. -/
theorem sobtVPMW_def (M : Matrix (Fin n) (Fin n) ℝ) (L_p : Matrix (Fin n) (Fin k_o) ℝ)
    (D : CompactSVD k_o k_c q) (hr : r ≤ q) :
    sobtVPMW M L_p D hr = (M⁻¹)ᵀ * L_p * svdTruncU D hr * svdTruncInvSqrt D hr := by rfl
/-- Velocity-position-mass SOBT (`vpm`) right basis `V = R_v * T₁ * Σ₁^{-1/2}`. -/
noncomputable def sobtVPMV (R_v : Matrix (Fin n) (Fin k_c) ℝ) (D : CompactSVD k_o k_c q)
    (hr : r ≤ q) : Matrix (Fin n) (Fin r) ℝ := R_v * svdTruncT D hr * svdTruncInvSqrt D hr
/-- Definitional expansion of `sobtVPMV`. -/
theorem sobtVPMV_def (R_v : Matrix (Fin n) (Fin k_c) ℝ) (D : CompactSVD k_o k_c q) (hr : r ≤ q) :
    sobtVPMV R_v D hr = R_v * svdTruncT D hr * svdTruncInvSqrt D hr := by rfl

/-- **Velocity-position-mass SOBT (`vpm`) balancing**: under `IsUnit M`, `Wᵀ M V = I_r`, and the
velocity controllability and position observability Gramians both diagonalize to `Σ₁`. -/
theorem sobtVPM_properties {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M)
    {L_p : Matrix (Fin n) (Fin k_o) ℝ} {R_v : Matrix (Fin n) (Fin k_c) ℝ}
    {D : CompactSVD k_o k_c q} (hD : D.IsCompactSVD (L_pᵀ * R_v)) {hr : r ≤ q}
    (hpos : ∀ i : Fin r, 0 < D.s (Fin.castLE hr i)) :
    (sobtVPMW M L_p D hr)ᵀ * M * sobtVPMV R_v D hr = 1 ∧
    (sobtVPMW M L_p D hr)ᵀ * M * (R_v * R_vᵀ) * Mᵀ * sobtVPMW M L_p D hr = svdTruncSigma D hr ∧
    (sobtVPMV R_v D hr)ᵀ * (L_p * L_pᵀ) * sobtVPMV R_v D hr = svdTruncSigma D hr := by
  have hMinvM : M⁻¹ * M = 1 := nonsing_inv_mul M ((isUnit_iff_isUnit_det M).mp hM)
  have hMTinv : Mᵀ * (M⁻¹)ᵀ = 1 := by rw [← transpose_mul, hMinvM, transpose_one]
  have hWM : (sobtVPMW M L_p D hr)ᵀ * M = svdTruncInvSqrt D hr * (svdTruncU D hr)ᵀ * L_pᵀ := by
    rw [sobtVPMW_def, transpose_mul, transpose_mul, transpose_mul, transpose_transpose,
      svdTruncInvSqrt_transpose, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hMinvM,
      Matrix.mul_one, ← Matrix.mul_assoc]
  have hMTW : Mᵀ * sobtVPMW M L_p D hr = L_p * svdTruncU D hr * svdTruncInvSqrt D hr := by
    rw [sobtVPMW_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hMTinv,
      Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [← svdTrunc_biorthogonal hD hpos, hWM, sobtVPMV_def]; simp only [Matrix.mul_assoc]
  · calc (sobtVPMW M L_p D hr)ᵀ * M * (R_v * R_vᵀ) * Mᵀ * sobtVPMW M L_p D hr
        = (sobtVPMW M L_p D hr)ᵀ * M * (R_v * R_vᵀ) * (Mᵀ * sobtVPMW M L_p D hr) := by
            simp only [Matrix.mul_assoc]
      _ = svdTruncSigma D hr := by
            rw [← svdTrunc_left_gram hD hpos, hWM, hMTW]
            simp only [transpose_mul, transpose_transpose, svdTruncInvSqrt_transpose,
              Matrix.mul_assoc]
  · rw [← svdTrunc_right_gram hD hpos, sobtVPMV_def]
    simp only [transpose_mul, transpose_transpose, svdTruncInvSqrt_transpose, Matrix.mul_assoc]

/-- Position-mass SOBT (`pm`) left basis `W = M⁻ᵀ * L_p * U₁ * Σ₁^{-1/2}`. -/
noncomputable def sobtPMW (M : Matrix (Fin n) (Fin n) ℝ) (L_p : Matrix (Fin n) (Fin k_o) ℝ)
    (D : CompactSVD k_o k_c q) (hr : r ≤ q) : Matrix (Fin n) (Fin r) ℝ :=
  (M⁻¹)ᵀ * L_p * svdTruncU D hr * svdTruncInvSqrt D hr
/-- Definitional expansion of `sobtPMW`. -/
theorem sobtPMW_def (M : Matrix (Fin n) (Fin n) ℝ) (L_p : Matrix (Fin n) (Fin k_o) ℝ)
    (D : CompactSVD k_o k_c q) (hr : r ≤ q) :
    sobtPMW M L_p D hr = (M⁻¹)ᵀ * L_p * svdTruncU D hr * svdTruncInvSqrt D hr := by rfl
/-- Position-mass SOBT (`pm`) right basis `V = R_p * T₁ * Σ₁^{-1/2}`. -/
noncomputable def sobtPMV (R_p : Matrix (Fin n) (Fin k_c) ℝ) (D : CompactSVD k_o k_c q)
    (hr : r ≤ q) : Matrix (Fin n) (Fin r) ℝ := R_p * svdTruncT D hr * svdTruncInvSqrt D hr
/-- Definitional expansion of `sobtPMV`. -/
theorem sobtPMV_def (R_p : Matrix (Fin n) (Fin k_c) ℝ) (D : CompactSVD k_o k_c q) (hr : r ≤ q) :
    sobtPMV R_p D hr = R_p * svdTruncT D hr * svdTruncInvSqrt D hr := by rfl

/-- **Position-mass SOBT (`pm`) balancing**: under `IsUnit M`, `Wᵀ M V = I_r` and both position
Gramians diagonalize to `Σ₁`. -/
theorem sobtPM_properties {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M)
    {L_p : Matrix (Fin n) (Fin k_o) ℝ} {R_p : Matrix (Fin n) (Fin k_c) ℝ}
    {D : CompactSVD k_o k_c q} (hD : D.IsCompactSVD (L_pᵀ * R_p)) {hr : r ≤ q}
    (hpos : ∀ i : Fin r, 0 < D.s (Fin.castLE hr i)) :
    (sobtPMW M L_p D hr)ᵀ * M * sobtPMV R_p D hr = 1 ∧
    (sobtPMW M L_p D hr)ᵀ * M * (R_p * R_pᵀ) * Mᵀ * sobtPMW M L_p D hr = svdTruncSigma D hr ∧
    (sobtPMV R_p D hr)ᵀ * (L_p * L_pᵀ) * sobtPMV R_p D hr = svdTruncSigma D hr := by
  rw [sobtPMW_def, sobtPMV_def, ← sobtVPMW_def, ← sobtVPMV_def]
  exact sobtVPM_properties hM hD hpos

/-- Position-velocity SOBT (`pv`) left basis `W = L_v * U₁ * Σ₁^{-1/2}`. -/
noncomputable def sobtPVW (L_v : Matrix (Fin n) (Fin k_o) ℝ) (D : CompactSVD k_o k_c q)
    (hr : r ≤ q) : Matrix (Fin n) (Fin r) ℝ := L_v * svdTruncU D hr * svdTruncInvSqrt D hr
/-- Definitional expansion of `sobtPVW`. -/
theorem sobtPVW_def (L_v : Matrix (Fin n) (Fin k_o) ℝ) (D : CompactSVD k_o k_c q) (hr : r ≤ q) :
    sobtPVW L_v D hr = L_v * svdTruncU D hr * svdTruncInvSqrt D hr := by rfl
/-- Position-velocity SOBT (`pv`) right basis `V = R_p * T₁ * Σ₁^{-1/2}`. -/
noncomputable def sobtPVV (R_p : Matrix (Fin n) (Fin k_c) ℝ) (D : CompactSVD k_o k_c q)
    (hr : r ≤ q) : Matrix (Fin n) (Fin r) ℝ := R_p * svdTruncT D hr * svdTruncInvSqrt D hr
/-- Definitional expansion of `sobtPVV`. -/
theorem sobtPVV_def (R_p : Matrix (Fin n) (Fin k_c) ℝ) (D : CompactSVD k_o k_c q) (hr : r ≤ q) :
    sobtPVV R_p D hr = R_p * svdTruncT D hr * svdTruncInvSqrt D hr := by rfl

/-- **Position-velocity SOBT (`pv`) balancing**: `Wᵀ M V = I_r`, and the position controllability
and velocity observability Gramians both diagonalize to `Σ₁`. -/
theorem sobtPV_properties {M : Matrix (Fin n) (Fin n) ℝ} {L_v : Matrix (Fin n) (Fin k_o) ℝ}
    {R_p : Matrix (Fin n) (Fin k_c) ℝ} {D : CompactSVD k_o k_c q}
    (hD : D.IsCompactSVD (L_vᵀ * M * R_p)) {hr : r ≤ q}
    (hpos : ∀ i : Fin r, 0 < D.s (Fin.castLE hr i)) :
    (sobtPVW L_v D hr)ᵀ * M * sobtPVV R_p D hr = 1 ∧
    (sobtPVW L_v D hr)ᵀ * M * (R_p * R_pᵀ) * Mᵀ * sobtPVW L_v D hr = svdTruncSigma D hr ∧
    (sobtPVV R_p D hr)ᵀ * Mᵀ * (L_v * L_vᵀ) * M * sobtPVV R_p D hr = svdTruncSigma D hr := by
  rw [sobtPVW_def, sobtPVV_def, ← sobtVW_def, ← sobtVV_def]; exact sobtV_properties hD hpos

/-- Velocity-position SOBT (`vp`) left basis `W = L_v * U_{vp,1} * Σ_{pv,1}^{-1/2}`. -/
noncomputable def sobtVPW (L_v : Matrix (Fin n) (Fin k_o) ℝ) (D_pv : CompactSVD k_o k_c q_p)
    (D_vp : CompactSVD k_o k_c q_v) (hr_pv : r ≤ q_p) (hr_vp : r ≤ q_v) :
    Matrix (Fin n) (Fin r) ℝ := L_v * svdTruncU D_vp hr_vp * svdTruncInvSqrt D_pv hr_pv
/-- Definitional expansion of `sobtVPW`. -/
theorem sobtVPW_def (L_v : Matrix (Fin n) (Fin k_o) ℝ) (D_pv : CompactSVD k_o k_c q_p)
    (D_vp : CompactSVD k_o k_c q_v) (hr_pv : r ≤ q_p) (hr_vp : r ≤ q_v) :
    sobtVPW L_v D_pv D_vp hr_pv hr_vp =
      L_v * svdTruncU D_vp hr_vp * svdTruncInvSqrt D_pv hr_pv := by rfl
/-- Velocity-position SOBT (`vp`) right basis `V = R_v * T_{pv,1} * Σ_{pv,1}^{-1/2}`. -/
noncomputable def sobtVPV (R_v : Matrix (Fin n) (Fin k_c) ℝ) (D_pv : CompactSVD k_o k_c q_p)
    (hr_pv : r ≤ q_p) : Matrix (Fin n) (Fin r) ℝ :=
  R_v * svdTruncT D_pv hr_pv * svdTruncInvSqrt D_pv hr_pv
/-- Definitional expansion of `sobtVPV`. -/
theorem sobtVPV_def (R_v : Matrix (Fin n) (Fin k_c) ℝ) (D_pv : CompactSVD k_o k_c q_p)
    (hr_pv : r ≤ q_p) :
    sobtVPV R_v D_pv hr_pv = R_v * svdTruncT D_pv hr_pv * svdTruncInvSqrt D_pv hr_pv := by rfl

/-- **Velocity-position SOBT (`vp`) Gramian diagonalization**: `Vᵀ L_p L_pᵀ V = Σ_{pv,1}` and
`Wᵀ M R_p R_pᵀ Mᵀ W = Σ_{pv,1}^{-1/2} Σ_{vp,1}² Σ_{pv,1}^{-1/2}`. -/
theorem sobtVP_properties {M : Matrix (Fin n) (Fin n) ℝ} {L_p L_v : Matrix (Fin n) (Fin k_o) ℝ}
    {R_p R_v : Matrix (Fin n) (Fin k_c) ℝ} {D_pv : CompactSVD k_o k_c q_p}
    {D_vp : CompactSVD k_o k_c q_v} (hD_pv : D_pv.IsCompactSVD (L_pᵀ * R_v))
    (hD_vp : D_vp.IsCompactSVD (L_vᵀ * M * R_p)) {hr_pv : r ≤ q_p} {hr_vp : r ≤ q_v}
    (hpos_pv : ∀ i : Fin r, 0 < D_pv.s (Fin.castLE hr_pv i)) :
    (sobtVPV R_v D_pv hr_pv)ᵀ * (L_p * L_pᵀ) * sobtVPV R_v D_pv hr_pv = svdTruncSigma D_pv hr_pv ∧
    (sobtVPW L_v D_pv D_vp hr_pv hr_vp)ᵀ * M * (R_p * R_pᵀ) * Mᵀ *
      sobtVPW L_v D_pv D_vp hr_pv hr_vp =
        svdTruncInvSqrt D_pv hr_pv * (svdTruncSigma D_vp hr_vp ^ 2) *
          svdTruncInvSqrt D_pv hr_pv := by
  have hT_vp := isOrthonormalCols_iff.mp (isOrthonormalCols_svdTruncT hD_vp hr_vp)
  refine ⟨?_, ?_⟩
  · rw [← svdTrunc_right_gram hD_pv hpos_pv, sobtVPV_def]
    simp only [transpose_mul, transpose_transpose, svdTruncInvSqrt_transpose, Matrix.mul_assoc]
  · have hmid : ((svdTruncU D_vp hr_vp)ᵀ * (L_vᵀ * M * R_p)) *
        ((svdTruncU D_vp hr_vp)ᵀ * (L_vᵀ * M * R_p))ᵀ = svdTruncSigma D_vp hr_vp ^ 2 := by
      rw [svdTruncU_transpose_mul hD_vp hr_vp, transpose_mul, transpose_transpose,
        svdTruncSigma_transpose]
      calc svdTruncSigma D_vp hr_vp * (svdTruncT D_vp hr_vp)ᵀ *
            (svdTruncT D_vp hr_vp * svdTruncSigma D_vp hr_vp)
          = svdTruncSigma D_vp hr_vp * ((svdTruncT D_vp hr_vp)ᵀ * svdTruncT D_vp hr_vp) *
              svdTruncSigma D_vp hr_vp := by simp only [Matrix.mul_assoc]
        _ = svdTruncSigma D_vp hr_vp ^ 2 := by rw [hT_vp, Matrix.mul_one, sq]
    rw [← hmid, sobtVPW_def]
    simp only [transpose_mul, transpose_transpose, svdTruncInvSqrt_transpose, Matrix.mul_assoc]

/-- Position SOBT (`p`) left basis `W = L_v * U_{v,1} * Σ_{p,1}^{-1/2}`. -/
noncomputable def sobtPosW (L_v : Matrix (Fin n) (Fin k_o) ℝ) (D_p : CompactSVD k_o k_c q_p)
    (D_v : CompactSVD k_o k_c q_v) (hr_p : r ≤ q_p) (hr_v : r ≤ q_v) : Matrix (Fin n) (Fin r) ℝ :=
  L_v * svdTruncU D_v hr_v * svdTruncInvSqrt D_p hr_p
/-- Definitional expansion of `sobtPosW`. -/
theorem sobtPosW_def (L_v : Matrix (Fin n) (Fin k_o) ℝ) (D_p : CompactSVD k_o k_c q_p)
    (D_v : CompactSVD k_o k_c q_v) (hr_p : r ≤ q_p) (hr_v : r ≤ q_v) :
    sobtPosW L_v D_p D_v hr_p hr_v = L_v * svdTruncU D_v hr_v * svdTruncInvSqrt D_p hr_p := by rfl
/-- Position SOBT (`p`) right basis `V = R_p * T_{p,1} * Σ_{p,1}^{-1/2}`. -/
noncomputable def sobtPosV (R_p : Matrix (Fin n) (Fin k_c) ℝ) (D_p : CompactSVD k_o k_c q_p)
    (hr_p : r ≤ q_p) : Matrix (Fin n) (Fin r) ℝ :=
  R_p * svdTruncT D_p hr_p * svdTruncInvSqrt D_p hr_p
/-- Definitional expansion of `sobtPosV`. -/
theorem sobtPosV_def (R_p : Matrix (Fin n) (Fin k_c) ℝ) (D_p : CompactSVD k_o k_c q_p)
    (hr_p : r ≤ q_p) :
    sobtPosV R_p D_p hr_p = R_p * svdTruncT D_p hr_p * svdTruncInvSqrt D_p hr_p := by rfl

/-- **Position SOBT (`p`) Gramian diagonalization**: `Vᵀ L_p L_pᵀ V = Σ_{p,1}` and
`Wᵀ M R_v R_vᵀ Mᵀ W = Σ_{p,1}^{-1/2} Σ_{v,1}² Σ_{p,1}^{-1/2}`. -/
theorem sobtPos_properties {M : Matrix (Fin n) (Fin n) ℝ} {L_p L_v : Matrix (Fin n) (Fin k_o) ℝ}
    {R_p R_v : Matrix (Fin n) (Fin k_c) ℝ} {D_p : CompactSVD k_o k_c q_p}
    {D_v : CompactSVD k_o k_c q_v} (hD_p : D_p.IsCompactSVD (L_pᵀ * R_p))
    (hD_v : D_v.IsCompactSVD (L_vᵀ * M * R_v)) {hr_p : r ≤ q_p} {hr_v : r ≤ q_v}
    (hpos_p : ∀ i : Fin r, 0 < D_p.s (Fin.castLE hr_p i)) :
    (sobtPosV R_p D_p hr_p)ᵀ * (L_p * L_pᵀ) * sobtPosV R_p D_p hr_p = svdTruncSigma D_p hr_p ∧
    (sobtPosW L_v D_p D_v hr_p hr_v)ᵀ * M * (R_v * R_vᵀ) * Mᵀ * sobtPosW L_v D_p D_v hr_p hr_v =
      svdTruncInvSqrt D_p hr_p * (svdTruncSigma D_v hr_v ^ 2) * svdTruncInvSqrt D_p hr_p := by
  rw [sobtPosW_def, sobtPosV_def, ← sobtVPW_def, ← sobtVPV_def]
  exact sobtVP_properties hD_p hD_v (hr_vp := hr_v) hpos_p
end SOBTFormulas

/-! ### 3. Second-Order Structure Recovery (`so`) and Companion Transfer Equivalence -/

section StructureRecovery
variable {n k_o k_c q_p q_v r : ℕ}

/-- Structure-recovery (`so`) position left basis `W_p = L_p * U_{p,1} * Σ_{p,1}^{-1/2}`. -/
noncomputable def sobtSOWp (L_p : Matrix (Fin n) (Fin k_o) ℝ) (D_p : CompactSVD k_o k_c q_p)
    (hr_p : r ≤ q_p) : Matrix (Fin n) (Fin r) ℝ :=
  L_p * svdTruncU D_p hr_p * svdTruncInvSqrt D_p hr_p
/-- Definitional expansion of `sobtSOWp`. -/
theorem sobtSOWp_def (L_p : Matrix (Fin n) (Fin k_o) ℝ) (D_p : CompactSVD k_o k_c q_p)
    (hr_p : r ≤ q_p) :
    sobtSOWp L_p D_p hr_p = L_p * svdTruncU D_p hr_p * svdTruncInvSqrt D_p hr_p := by rfl
/-- Structure-recovery (`so`) position right basis `V_p = R_p * T_{p,1} * Σ_{p,1}^{-1/2}`. -/
noncomputable def sobtSOVp (R_p : Matrix (Fin n) (Fin k_c) ℝ) (D_p : CompactSVD k_o k_c q_p)
    (hr_p : r ≤ q_p) : Matrix (Fin n) (Fin r) ℝ :=
  R_p * svdTruncT D_p hr_p * svdTruncInvSqrt D_p hr_p
/-- Definitional expansion of `sobtSOVp`. -/
theorem sobtSOVp_def (R_p : Matrix (Fin n) (Fin k_c) ℝ) (D_p : CompactSVD k_o k_c q_p)
    (hr_p : r ≤ q_p) :
    sobtSOVp R_p D_p hr_p = R_p * svdTruncT D_p hr_p * svdTruncInvSqrt D_p hr_p := by rfl
/-- Structure-recovery (`so`) velocity left basis `W_v = L_v * U_{v,1} * Σ_{v,1}^{-1/2}`. -/
noncomputable def sobtSOWv (L_v : Matrix (Fin n) (Fin k_o) ℝ) (D_v : CompactSVD k_o k_c q_v)
    (hr_v : r ≤ q_v) : Matrix (Fin n) (Fin r) ℝ :=
  L_v * svdTruncU D_v hr_v * svdTruncInvSqrt D_v hr_v
/-- Definitional expansion of `sobtSOWv`. -/
theorem sobtSOWv_def (L_v : Matrix (Fin n) (Fin k_o) ℝ) (D_v : CompactSVD k_o k_c q_v)
    (hr_v : r ≤ q_v) :
    sobtSOWv L_v D_v hr_v = L_v * svdTruncU D_v hr_v * svdTruncInvSqrt D_v hr_v := by rfl
/-- Structure-recovery (`so`) velocity right basis `V_v = R_v * T_{v,1} * Σ_{v,1}^{-1/2}`. -/
noncomputable def sobtSOVv (R_v : Matrix (Fin n) (Fin k_c) ℝ) (D_v : CompactSVD k_o k_c q_v)
    (hr_v : r ≤ q_v) : Matrix (Fin n) (Fin r) ℝ :=
  R_v * svdTruncT D_v hr_v * svdTruncInvSqrt D_v hr_v
/-- Definitional expansion of `sobtSOVv`. -/
theorem sobtSOVv_def (R_v : Matrix (Fin n) (Fin k_c) ℝ) (D_v : CompactSVD k_o k_c q_v)
    (hr_v : r ≤ q_v) :
    sobtSOVv R_v D_v hr_v = R_v * svdTruncT D_v hr_v * svdTruncInvSqrt D_v hr_v := by rfl

section ReducedMatrices
variable {ι ρ μ π R : Type*} [CommRing R]

/-- Repaired `r × r` position-velocity coupling matrix `S = W_pᵀ * V_v`. -/
def sobtSOS [Fintype ι] (W_p V_v : Matrix ι ρ R) : Matrix ρ ρ R := W_pᵀ * V_v
/-- Definitional expansion of `sobtSOS`. -/
theorem sobtSOS_def [Fintype ι] (W_p V_v : Matrix ι ρ R) : sobtSOS W_p V_v = W_pᵀ * V_v := by rfl
/-- Structure-recovered reduced mass matrix `S * (W_vᵀ * M * V_v) * S⁻¹`. -/
noncomputable def sobtSOM [Fintype ι] [Fintype ρ] [DecidableEq ρ] (S : Matrix ρ ρ R)
    (M : Matrix ι ι R) (V_v W_v : Matrix ι ρ R) : Matrix ρ ρ R := S * (W_vᵀ * M * V_v) * S⁻¹
/-- Definitional expansion of `sobtSOM`. -/
theorem sobtSOM_def [Fintype ι] [Fintype ρ] [DecidableEq ρ] (S : Matrix ρ ρ R)
    (M : Matrix ι ι R) (V_v W_v : Matrix ι ρ R) :
    sobtSOM S M V_v W_v = S * (W_vᵀ * M * V_v) * S⁻¹ := by rfl
/-- Structure-recovered reduced damping matrix `S * (W_vᵀ * C * V_v) * S⁻¹`. -/
noncomputable def sobtSOC [Fintype ι] [Fintype ρ] [DecidableEq ρ] (S : Matrix ρ ρ R)
    (C : Matrix ι ι R) (V_v W_v : Matrix ι ρ R) : Matrix ρ ρ R := S * (W_vᵀ * C * V_v) * S⁻¹
/-- Definitional expansion of `sobtSOC`. -/
theorem sobtSOC_def [Fintype ι] [Fintype ρ] [DecidableEq ρ] (S : Matrix ρ ρ R)
    (C : Matrix ι ι R) (V_v W_v : Matrix ι ρ R) :
    sobtSOC S C V_v W_v = S * (W_vᵀ * C * V_v) * S⁻¹ := by rfl
/-- Structure-recovered reduced stiffness matrix `S * (W_vᵀ * K * V_p)`. -/
def sobtSOK [Fintype ι] [Fintype ρ] (S : Matrix ρ ρ R) (K : Matrix ι ι R)
    (V_p W_v : Matrix ι ρ R) : Matrix ρ ρ R := S * (W_vᵀ * K * V_p)
/-- Definitional expansion of `sobtSOK`. -/
theorem sobtSOK_def [Fintype ι] [Fintype ρ] (S : Matrix ρ ρ R) (K : Matrix ι ι R)
    (V_p W_v : Matrix ι ρ R) : sobtSOK S K V_p W_v = S * (W_vᵀ * K * V_p) := by rfl
/-- Structure-recovered reduced input matrix `S * (W_vᵀ * F)`. -/
def sobtSOF [Fintype ι] [Fintype ρ] (S : Matrix ρ ρ R) (F : Matrix ι μ R)
    (W_v : Matrix ι ρ R) : Matrix ρ μ R := S * (W_vᵀ * F)
/-- Definitional expansion of `sobtSOF`. -/
theorem sobtSOF_def [Fintype ι] [Fintype ρ] (S : Matrix ρ ρ R) (F : Matrix ι μ R)
    (W_v : Matrix ι ρ R) : sobtSOF S F W_v = S * (W_vᵀ * F) := by rfl
/-- Structure-recovered reduced output matrix `G * V_p`. -/
def sobtSOG [Fintype ι] (G : Matrix π ι R) (V_p : Matrix ι ρ R) : Matrix π ρ R := G * V_p
/-- Definitional expansion of `sobtSOG`. -/
theorem sobtSOG_def [Fintype ι] (G : Matrix π ι R) (V_p : Matrix ι ρ R) :
    sobtSOG G V_p = G * V_p := by rfl

/-- **Algebraic structure-recovery transfer-function identity**: over any commutative ring `R`,
when `W_pᵀ * V_p = 1` and `S := sobtSOS W_p V_v` is invertible, the quadratic-pencil transfer
function of `(sobtSOM, sobtSOC, sobtSOK, sobtSOF, sobtSOG)` equals `compTransfer` of the
block-diagonal Petrov–Galerkin projected companion system at every `s : R`. -/
theorem sobtSO_quad_inv_eq_companion_projected [Fintype ι] [DecidableEq ι] [Fintype ρ]
    [DecidableEq ρ] (M C K : Matrix ι ι R) (F : Matrix ι μ R) (G : Matrix π ι R)
    {W_p V_p W_v V_v : Matrix ι ρ R} (hWpVp : W_pᵀ * V_p = 1) (hS : IsUnit (sobtSOS W_p V_v))
    (s : R) :
    let S := sobtSOS W_p V_v
    let W_fo : Matrix (ι ⊕ ι) (ρ ⊕ ρ) R := fromBlocks W_p 0 0 W_v
    let V_fo : Matrix (ι ⊕ ι) (ρ ⊕ ρ) R := fromBlocks V_p 0 0 V_v
    sobtSOG G V_p * ((s ^ 2) • sobtSOM S M V_v W_v + s • sobtSOC S C V_v W_v +
      sobtSOK S K V_p W_v)⁻¹ * sobtSOF S F W_v =
      compTransfer (W_foᵀ * compE M * V_fo) (W_foᵀ * compA K C * V_fo) (W_foᵀ * compB F)
        (compD G * V_fo) s := by
  intro S W_fo V_fo
  have hSdet : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS
  have hSSinv : S * S⁻¹ = 1 := mul_nonsing_inv S hSdet
  have hSinvS : S⁻¹ * S = 1 := nonsing_inv_mul S hSdet
  let P_L : Matrix (ρ ⊕ ρ) (ρ ⊕ ρ) R := fromBlocks 1 0 0 S
  let P_R : Matrix (ρ ⊕ ρ) (ρ ⊕ ρ) R := fromBlocks 1 0 0 S⁻¹
  have hPLR : P_L * P_R = 1 := by simp [P_L, P_R, fromBlocks_multiply, hSSinv, fromBlocks_one]
  have hPRL : P_R * P_L = 1 := by simp [P_L, P_R, fromBlocks_multiply, hSinvS, fromBlocks_one]
  have hE : P_L * (W_foᵀ * compE M * V_fo) * P_R = compE (sobtSOM S M V_v W_v) := by
    simp only [P_L, P_R, W_fo, V_fo, compE_def, sobtSOM_def, fromBlocks_transpose,
      fromBlocks_multiply, transpose_zero, hWpVp, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, Matrix.mul_one, Matrix.mul_assoc]
  have hA : P_L * (W_foᵀ * compA K C * V_fo) * P_R =
      compA (sobtSOK S K V_p W_v) (sobtSOC S C V_v W_v) := by
    simp only [P_L, P_R, W_fo, V_fo, compA_def, sobtSOK_def, sobtSOC_def, fromBlocks_transpose,
      fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, neg_zero, add_zero,
      zero_add, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    congr 1; rw [show W_pᵀ * (V_v * S⁻¹) = S * S⁻¹ by rw [← Matrix.mul_assoc]; rfl, hSSinv]
  let X := s • (W_foᵀ * compE M * V_fo) - (W_foᵀ * compA K C * V_fo)
  let Y := s • compE (sobtSOM S M V_v W_v) - compA (sobtSOK S K V_p W_v) (sobtSOC S C V_v W_v)
  have hY : Y = P_L * X * P_R := by
    dsimp [X, Y]
    rw [← hE, ← hA, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hYinv : Y⁻¹ = P_L * X⁻¹ * P_R := by
    rw [hY, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv hPRL, inv_eq_right_inv hPLR]
    simp only [Matrix.mul_assoc]
  have hD : compD (sobtSOG G V_p) * P_L = compD G * V_fo := by
    simp [compD_def, sobtSOG_def, P_L, V_fo, fromCols_mul_fromBlocks]
  have hB : P_R * compB (sobtSOF S F W_v) = W_foᵀ * compB F := by
    rw [compB_def, compB_def, sobtSOF_def]
    simp only [P_R, W_fo, fromBlocks_transpose, fromBlocks_mul_fromRows, transpose_zero,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [← Matrix.mul_assoc, hSinvS, Matrix.one_mul]
  rw [← compTransfer_eq_quad_inv, compTransfer_def, compTransfer_def]
  change compD (sobtSOG G V_p) * Y⁻¹ * compB (sobtSOF S F W_v) =
    (compD G * V_fo) * X⁻¹ * (W_foᵀ * compB F)
  rw [hYinv]
  calc compD (sobtSOG G V_p) * (P_L * X⁻¹ * P_R) * compB (sobtSOF S F W_v)
      = (compD (sobtSOG G V_p) * P_L) * X⁻¹ * (P_R * compB (sobtSOF S F W_v)) := by
          simp only [Matrix.mul_assoc]
    _ = (compD G * V_fo) * X⁻¹ * (W_foᵀ * compB F) := by rw [hD, hB]
end ReducedMatrices

/-- **Structure-recovery (`so`) biorthogonality and Gramian balancing**: `W_pᵀ V_p = I_r`,
`W_vᵀ M V_v = I_r` (so `sobtSOM S M V_v W_v = I_r` when `IsUnit S`), and all four position and
velocity Gramians diagonalize to `Σ_{p,1}` and `Σ_{v,1}`. -/
theorem sobtSO_gramian_properties {M : Matrix (Fin n) (Fin n) ℝ}
    {L_p L_v : Matrix (Fin n) (Fin k_o) ℝ} {R_p R_v : Matrix (Fin n) (Fin k_c) ℝ}
    {D_p : CompactSVD k_o k_c q_p} {D_v : CompactSVD k_o k_c q_v}
    (hD_p : D_p.IsCompactSVD (L_pᵀ * R_p)) (hD_v : D_v.IsCompactSVD (L_vᵀ * M * R_v))
    {hr_p : r ≤ q_p} {hr_v : r ≤ q_v}
    (hpos_p : ∀ i : Fin r, 0 < D_p.s (Fin.castLE hr_p i))
    (hpos_v : ∀ i : Fin r, 0 < D_v.s (Fin.castLE hr_v i)) :
    (sobtSOWp L_p D_p hr_p)ᵀ * sobtSOVp R_p D_p hr_p = 1 ∧
    (sobtSOWv L_v D_v hr_v)ᵀ * M * sobtSOVv R_v D_v hr_v = 1 ∧
    (∀ S : Matrix (Fin r) (Fin r) ℝ, IsUnit S →
      sobtSOM S M (sobtSOVv R_v D_v hr_v) (sobtSOWv L_v D_v hr_v) = 1) ∧
    (sobtSOWp L_p D_p hr_p)ᵀ * (R_p * R_pᵀ) * sobtSOWp L_p D_p hr_p = svdTruncSigma D_p hr_p ∧
    (sobtSOVp R_p D_p hr_p)ᵀ * (L_p * L_pᵀ) * sobtSOVp R_p D_p hr_p = svdTruncSigma D_p hr_p ∧
    (sobtSOWv L_v D_v hr_v)ᵀ * M * (R_v * R_vᵀ) * Mᵀ * sobtSOWv L_v D_v hr_v =
      svdTruncSigma D_v hr_v ∧
    (sobtSOVv R_v D_v hr_v)ᵀ * Mᵀ * (L_v * L_vᵀ) * M * sobtSOVv R_v D_v hr_v =
      svdTruncSigma D_v hr_v := by
  have hp := sobtV_properties (M := (1 : Matrix (Fin n) (Fin n) ℝ))
    (by simpa [Matrix.mul_one] using hD_p) hpos_p
  have hv := sobtV_properties hD_v hpos_v; simp only [Matrix.mul_one, transpose_one] at hp
  rw [sobtSOWp_def, sobtSOVp_def, sobtSOWv_def, sobtSOVv_def, ← sobtVW_def, ← sobtVV_def,
    ← sobtVW_def, ← sobtVV_def]
  refine ⟨hp.1, hv.1, fun S hS ↦ ?_, hp.2.1, hp.2.2, hv.2.1, hv.2.2⟩
  rw [sobtSOM_def, hv.1, Matrix.mul_one]
  exact mul_nonsing_inv S ((isUnit_iff_isUnit_det S).mp hS)

private theorem map_ofReal_mul {a b c : Type*} [Fintype b] (X : Matrix a b ℝ) (Y : Matrix b c ℝ) :
    (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := by
  refine Matrix.ext fun i j ↦ ?_; simp [Matrix.mul_apply]
private theorem map_ofReal_nonsing_inv {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    {S : Matrix ρ ρ ℝ} (hS : IsUnit S) : (S.map Complex.ofReal)⁻¹ = (S⁻¹).map Complex.ofReal := by
  apply inv_eq_right_inv
  rw [← map_ofReal_mul, mul_nonsing_inv S ((isUnit_iff_isUnit_det S).mp hS)]
  refine Matrix.ext fun i j ↦ ?_; by_cases h : i = j <;> simp [h, Matrix.one_apply]

/-- **Complex frequency-domain structure-recovery transfer-function theorem**: for real bases
`W_p, V_p, W_v, V_v` with `W_pᵀ * V_p = 1` and `IsUnit (sobtSOS W_p V_v)`, `sotfTransfer` of the
structure-recovered second-order reduced model equals `compTransfer` of the block-diagonal
Petrov–Galerkin projected companion system at every complex frequency `s : ℂ`. -/
theorem sobtSO_transfer_eq_companion_projected {ι ρ μ π : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ρ] [DecidableEq ρ] (M C K : Matrix ι ι ℝ) (F : Matrix ι μ ℝ) (G : Matrix π ι ℝ)
    {W_p V_p W_v V_v : Matrix ι ρ ℝ} (hWpVp : W_pᵀ * V_p = 1) (hS : IsUnit (sobtSOS W_p V_v))
    (s : ℂ) :
    let S := sobtSOS W_p V_v
    let W_fo : Matrix (ι ⊕ ι) (ρ ⊕ ρ) ℝ := fromBlocks W_p 0 0 W_v
    let V_fo : Matrix (ι ⊕ ι) (ρ ⊕ ρ) ℝ := fromBlocks V_p 0 0 V_v
    sotfTransfer ((sobtSOM S M V_v W_v).map Complex.ofReal)
      ((sobtSOC S C V_v W_v).map Complex.ofReal) ((sobtSOK S K V_p W_v).map Complex.ofReal)
      ((sobtSOF S F W_v).map Complex.ofReal) ((sobtSOG G V_p).map Complex.ofReal) s =
      compTransfer ((W_foᵀ * compE M * V_fo).map Complex.ofReal)
        ((W_foᵀ * compA K C * V_fo).map Complex.ofReal)
        ((W_foᵀ * compB F).map Complex.ofReal) ((compD G * V_fo).map Complex.ofReal) s := by
  intro S W_fo V_fo
  have hWpVpC : (W_p.map Complex.ofReal)ᵀ * V_p.map Complex.ofReal = 1 := by
    rw [← transpose_map, ← map_ofReal_mul, hWpVp]
    refine Matrix.ext fun i j ↦ ?_; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have hSC_eq : sobtSOS (W_p.map Complex.ofReal) (V_v.map Complex.ofReal) =
      S.map Complex.ofReal := by
    rw [sobtSOS_def, ← transpose_map, ← map_ofReal_mul, ← sobtSOS_def]
  have hSC : IsUnit (sobtSOS (W_p.map Complex.ofReal) (V_v.map Complex.ofReal)) := by
    rw [hSC_eq]
    have hu := RingHom.isUnit_map (Complex.ofRealHom.mapMatrix : Matrix ρ ρ ℝ →+* Matrix ρ ρ ℂ) hS
    rwa [RingHom.mapMatrix_apply] at hu
  have hWfo : W_fo.map Complex.ofReal =
      fromBlocks (W_p.map Complex.ofReal) 0 0 (W_v.map Complex.ofReal) := by
    refine Matrix.ext fun i j ↦ ?_; rcases i with i | i <;> rcases j with j | j <;> simp [W_fo]
  have hVfo : V_fo.map Complex.ofReal =
      fromBlocks (V_p.map Complex.ofReal) 0 0 (V_v.map Complex.ofReal) := by
    refine Matrix.ext fun i j ↦ ?_; rcases i with i | i <;> rcases j with j | j <;> simp [V_fo]
  have hSOM : (sobtSOM S M V_v W_v).map Complex.ofReal =
      sobtSOM (sobtSOS (W_p.map Complex.ofReal) (V_v.map Complex.ofReal)) (M.map Complex.ofReal)
        (V_v.map Complex.ofReal) (W_v.map Complex.ofReal) := by
    rw [hSC_eq, sobtSOM_def, sobtSOM_def, map_ofReal_mul, map_ofReal_mul, map_ofReal_mul,
      map_ofReal_mul, transpose_map, map_ofReal_nonsing_inv hS]
  have hSOC : (sobtSOC S C V_v W_v).map Complex.ofReal =
      sobtSOC (sobtSOS (W_p.map Complex.ofReal) (V_v.map Complex.ofReal)) (C.map Complex.ofReal)
        (V_v.map Complex.ofReal) (W_v.map Complex.ofReal) := by
    rw [hSC_eq, sobtSOC_def, sobtSOC_def, map_ofReal_mul, map_ofReal_mul, map_ofReal_mul,
      map_ofReal_mul, transpose_map, map_ofReal_nonsing_inv hS]
  have hSOK : (sobtSOK S K V_p W_v).map Complex.ofReal =
      sobtSOK (sobtSOS (W_p.map Complex.ofReal) (V_v.map Complex.ofReal)) (K.map Complex.ofReal)
        (V_p.map Complex.ofReal) (W_v.map Complex.ofReal) := by
    rw [hSC_eq, sobtSOK_def, sobtSOK_def, map_ofReal_mul, map_ofReal_mul, map_ofReal_mul,
      transpose_map]
  have hSOF : (sobtSOF S F W_v).map Complex.ofReal =
      sobtSOF (sobtSOS (W_p.map Complex.ofReal) (V_v.map Complex.ofReal)) (F.map Complex.ofReal)
        (W_v.map Complex.ofReal) := by
    rw [hSC_eq, sobtSOF_def, sobtSOF_def, map_ofReal_mul, map_ofReal_mul, transpose_map]
  have hSOG : (sobtSOG G V_p).map Complex.ofReal =
      sobtSOG (G.map Complex.ofReal) (V_p.map Complex.ofReal) := by
    rw [sobtSOG_def, sobtSOG_def, map_ofReal_mul]
  rw [sotfTransfer_eq_mul_inv_mul, hSOM, hSOC, hSOK, hSOF, hSOG,
    sobtSO_quad_inv_eq_companion_projected _ _ _ _ _ hWpVpC hSC s]
  congr 1 <;> simp only [map_ofReal_mul, transpose_map, hWfo, hVfo, compE_map_ofReal,
    compA_map_ofReal, compB_map_ofReal, compD_map_ofReal]
end StructureRecovery

end Papers.arxiv_2201_06518
