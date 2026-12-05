/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Merlini, Clément Henry, Davide
   Consoli, Lyes Rahmouni, Alexandre Dély, Francesco P. Andriulli, "Laplacian Filtered Loop-Star
   Decompositions and Quasi-Helmholtz Laplacian Filters: Definitions, Analysis, and Efficient
   Algorithms", arXiv:2211.07704 (v1), https://arxiv.org/abs/2211.07704v1. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07704.Preconditioning

/-!
# SVD Factorization, Conditioning Calculus, and Low-Frequency EFIE Limits

This module formalizes Section III.A, the Section VI.B SVD-to-projector
identities, the isometric and diagonal-scaling calculus for `pseudoCond`, the low-frequency
($k \to 0^+$) static limits of both full EFIE preconditioners, and the joint non-vacuity witness
on the genus-1 torus `torusMesh`:

1. **Full singular value decomposition and SVD-to-projector reductions**:
   `leftSingularUnitary`, `singularValueMatrix`,
   `eq_leftSingularUnitary_mul_singularValueMatrix_mul_transpose`,
   `svd_projector_exponent_reduction`, and `filteredProjectorPrecond_eq_svd`.
2. **Condition-number calculus**: rectangular isometry invariance (`pseudoCond_isometry_conj`),
   symmetric positive diagonal scaling (`pseudoCond_diagonal_conj_le`), and diagonal range/corange
   projectors from non-vanishing numerical range (`mul_pinv_eq_diagonal_of_nonvanishing_quadForm`).
3. **Low-frequency ($k \to 0^+$) static limits and genus-1 torus witness**: sharp $\beta = 2$
   staircase ratio on `octahedronMesh` (`octahedronMesh_logSampled_ratio_two`), entrywise static
   limits (`tendsto_efieWaveletPrecond_lowFreq`, `pseudoCond_efieWaveletStaticLimit_le`,
   `tendsto_efieProjectorPrecond_lowFreq`), and `torusMesh_joint_helmholtz_filter_precond_witness`.

## Main declarations

- `Papers.arxiv_2211_07704.leftSingularUnitary`,
  `Papers.arxiv_2211_07704.singularValueMatrix`,
  `Papers.arxiv_2211_07704.eq_leftSingularUnitary_mul_singularValueMatrix_mul_transpose`,
  `Papers.arxiv_2211_07704.svd_projector_exponent_reduction`,
  `Papers.arxiv_2211_07704.filteredProjectorPrecond_eq_svd`.
- `Papers.arxiv_2211_07704.pseudoCond_isometry_conj`,
  `Papers.arxiv_2211_07704.pseudoCond_diagonal_conj_le`,
  `Papers.arxiv_2211_07704.mul_pinv_eq_diagonal_of_nonvanishing_quadForm`.
- `Papers.arxiv_2211_07704.octahedronMesh_logSampled_ratio_two`,
  `Papers.arxiv_2211_07704.efieWaveletStaticLimit`,
  `Papers.arxiv_2211_07704.tendsto_efieWaveletPrecond_lowFreq`,
  `Papers.arxiv_2211_07704.pseudoCond_efieWaveletStaticLimit_le`,
  `Papers.arxiv_2211_07704.efieProjectorStaticLimit`,
  `Papers.arxiv_2211_07704.tendsto_efieProjectorPrecond_lowFreq`,
  `Papers.arxiv_2211_07704.torusMesh_joint_helmholtz_filter_precond_witness`.

## Source correspondence

- Section III.A (`\label{eq:svd}`, line 694) & Section VI.B (`LapFiltersTAP.tex`, lines 1241–1248):
  `eq_leftSingularUnitary_mul_singularValueMatrix_mul_transpose`,
  `svd_projector_exponent_reduction`, `filteredProjectorPrecond_eq_svd`.
- Section VI.A & VI.B low-frequency limits:
  `tendsto_efieWaveletPrecond_lowFreq`, `pseudoCond_efieWaveletStaticLimit_le`,
  `tendsto_efieProjectorPrecond_lowFreq`, `torusMesh_joint_helmholtz_filter_precond_witness`.

## Formalization Notes

None beyond those recorded in `Papers.arxiv_2211_07704.Preconditioning`.
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace Papers.arxiv_2211_07704

/-! ### 1. Full SVD factorization and Section VI.B SVD reductions -/

section FullSVD

variable {N N_x : ℕ}

private lemma inner_toLp_eq_dotProduct {k : ℕ} (u w : Fin k → ℝ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 w⟫_ℝ = u ⬝ᵥ w := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma mulVec_gramEigenUnitary_dotProduct (X : Matrix (Fin N) (Fin N_x) ℝ)
    (a b : Fin N_x) :
    (X *ᵥ fun k ↦ gramEigenUnitary X k a) ⬝ᵥ (X *ᵥ fun k ↦ gramEigenUnitary X k b) =
      if a = b then gramEigenvalues X a else 0 := by
  let V := gramEigenUnitary X
  have h1 : (X *ᵥ fun k ↦ V k a) ⬝ᵥ (X *ᵥ fun k ↦ V k b) = ((X * V)ᵀ * (X * V)) a b := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
  have h2 : (X * V)ᵀ * (X * V) = Matrix.diagonal (gramEigenvalues X) := by
    calc (X * V)ᵀ * (X * V)
        = Vᵀ * (Xᵀ * X) * V := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Vᵀ * (V * Matrix.diagonal (gramEigenvalues X) * Vᵀ) * V := by
            rw [gram_eq_spectral X]
      _ = (Vᵀ * V) * Matrix.diagonal (gramEigenvalues X) * (Vᵀ * V) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (gramEigenvalues X) := by
            rw [gramEigenUnitary_transpose_mul_self, Matrix.one_mul, Matrix.mul_one]
  rw [h1, h2, Matrix.diagonal_apply]

private lemma lt_height_of_gramEigenvalues_pos (X : Matrix (Fin N) (Fin N_x) ℝ) {j : Fin N_x}
    (hj : 0 < gramEigenvalues X j) : (j : ℕ) < N := by
  have hrank_le : X.rank ≤ N := (Submodule.finrank_le _).trans (by simp)
  suffices hlt : (j : ℕ) < X.rank from lt_of_lt_of_le hlt hrank_le
  by_contra hnot
  have hle : X.rank ≤ (j : ℕ) := not_lt.mp hnot
  have hr0 : (filteredGram X (N_x - (j : ℕ))).rank = 0 := by
    rw [rank_filteredGram]; omega
  have hbot : LinearMap.range (filteredGram X (N_x - (j : ℕ))).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp hr0
  have hfg0 : filteredGram X (N_x - (j : ℕ)) = 0 := by
    ext r s
    have hmem : (filteredGram X (N_x - (j : ℕ))).mulVecLin (Pi.single s 1) ∈
        (⊥ : Submodule ℝ (Fin N_x → ℝ)) := hbot ▸ ⟨Pi.single s 1, rfl⟩
    have hv := congrFun ((Submodule.mem_bot ℝ).mp hmem) r
    simpa [Matrix.mulVec_single] using hv
  let V := gramEigenUnitary X
  have hdiag0 : Vᵀ * filteredGram X (N_x - (j : ℕ)) * V = 0 := by
    rw [hfg0, Matrix.mul_zero, Matrix.zero_mul]
  have hdiag_eq : Vᵀ * filteredGram X (N_x - (j : ℕ)) * V =
      Matrix.diagonal (fun i ↦ filteredSingularDiag X (N_x - (j : ℕ)) i ^ 2) := by
    rw [filteredGram_def]
    calc Vᵀ * (V * Matrix.diagonal (fun i ↦ filteredSingularDiag X (N_x - (j : ℕ)) i ^ 2) *
            Vᵀ) * V
        = (Vᵀ * V) * Matrix.diagonal (fun i ↦ filteredSingularDiag X (N_x - (j : ℕ)) i ^ 2) *
            (Vᵀ * V) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [gramEigenUnitary_transpose_mul_self, Matrix.one_mul, Matrix.mul_one]
  have hjj := congrArg (fun M ↦ M j j) (hdiag_eq.symm.trans hdiag0)
  simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply, filteredSingularDiag_sq] at hjj
  have hcond : N_x - (N_x - (j : ℕ)) ≤ (j : ℕ) := by omega
  rw [ite_eq_left hcond] at hjj
  linarith

private def posSingSet (X : Matrix (Fin N) (Fin N_x) ℝ) : Set (Fin N) :=
  {i : Fin N | ∃ h : (i : ℕ) < N_x, 0 < gramEigenvalues X ⟨i, h⟩}

private noncomputable def rawLeftSingVec (X : Matrix (Fin N) (Fin N_x) ℝ) (i : Fin N) :
    EuclideanSpace ℝ (Fin N) :=
  if h : (i : ℕ) < N_x then
    WithLp.toLp 2 ((Real.sqrt (gramEigenvalues X ⟨i, h⟩))⁻¹ •
      (X *ᵥ fun k ↦ gramEigenUnitary X k ⟨i, h⟩))
  else 0

private lemma exists_leftSingularBasis (X : Matrix (Fin N) (Fin N_x) ℝ) :
    ∃ b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)),
      ∀ i ∈ posSingSet X, b i = rawLeftSingVec X i := by
  refine Orthonormal.exists_orthonormalBasis_extension_of_card_eq (by simp) ?_
  rw [orthonormal_iff_ite]
  rintro ⟨a, ha, hpa⟩ ⟨b, hb, hpb⟩
  simp only [Set.domRestrict_apply, rawLeftSingVec, dite_eq_left ha, dite_eq_left hb]
  rw [inner_toLp_eq_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    mulVec_gramEigenUnitary_dotProduct]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpa.le, inv_mul_cancel₀ hpa.ne']
  · have hne1 : (⟨a, ha⟩ : Fin N_x) ≠ ⟨b, hb⟩ := fun h ↦ hab (Fin.ext (Fin.mk.inj h))
    have hne2 : (⟨a, ha, hpa⟩ : posSingSet X) ≠ ⟨b, hb, hpb⟩ := fun h ↦ hab (Subtype.mk.inj h)
    rw [ite_eq_right hne1, ite_eq_right hne2, mul_zero, mul_zero]

/-- Left singular orthogonal matrix $\mathbf{U}_{\mathbf{X}} \in O(N)$ of a real rectangular matrix
`X : Matrix (Fin N) (Fin N_x) ℝ`, aligned with `gramEigenUnitary X`. -/
noncomputable def leftSingularUnitary (X : Matrix (Fin N) (Fin N_x) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  let b := (exists_leftSingularBasis X).choose
  Matrix.of fun r c ↦ (b c).ofLp r

/-- Rectangular singular-value diagonal matrix
$\mathbf{S}_{\mathbf{X}} \in \mathbb{R}^{N \times N_x}$ with entries
$\sigma_{\mathbf{X}, j} = \sqrt{\lambda_{\mathbf{X}, j}}$ on `(r : ℕ) = (j : ℕ)` and `0`
elsewhere. -/
noncomputable def singularValueMatrix (X : Matrix (Fin N) (Fin N_x) ℝ) :
    Matrix (Fin N) (Fin N_x) ℝ :=
  Matrix.of fun r j ↦ if (r : ℕ) = (j : ℕ) then Real.sqrt (gramEigenvalues X j) else 0

@[simp, grind =]
theorem singularValueMatrix_apply (X : Matrix (Fin N) (Fin N_x) ℝ) (r : Fin N) (j : Fin N_x) :
    singularValueMatrix X r j =
      if (r : ℕ) = (j : ℕ) then Real.sqrt (gramEigenvalues X j) else 0 := by rfl

/-- Orthogonality `U_Xᵀ * U_X = 1` and `U_X * U_Xᵀ = 1` of `leftSingularUnitary X`. -/
theorem leftSingularUnitary_orthogonal (X : Matrix (Fin N) (Fin N_x) ℝ) :
    (leftSingularUnitary X)ᵀ * leftSingularUnitary X = 1 ∧
      leftSingularUnitary X * (leftSingularUnitary X)ᵀ = 1 := by
  let b := (exists_leftSingularBasis X).choose
  have h1 : (leftSingularUnitary X)ᵀ * leftSingularUnitary X = 1 := by
    ext c₁ c₂
    have horth := orthonormal_iff_ite.mp b.orthonormal c₁ c₂
    have hdot : (b c₁).ofLp ⬝ᵥ (b c₂).ofLp = ⟪b c₁, b c₂⟫_ℝ :=
      (inner_toLp_eq_dotProduct (b c₁).ofLp (b c₂).ofLp).symm
    simp only [leftSingularUnitary, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply]
    exact hdot.trans horth
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

@[simp, grind =]
theorem leftSingularUnitary_transpose_mul_self (X : Matrix (Fin N) (Fin N_x) ℝ) :
    (leftSingularUnitary X)ᵀ * leftSingularUnitary X = 1 :=
  (leftSingularUnitary_orthogonal X).1

@[simp, grind =]
theorem leftSingularUnitary_mul_transpose_self (X : Matrix (Fin N) (Fin N_x) ℝ) :
    leftSingularUnitary X * (leftSingularUnitary X)ᵀ = 1 :=
  (leftSingularUnitary_orthogonal X).2

/-- Intertwining identity `X * V_X = U_X * S_X`. -/
theorem mul_gramEigenUnitary_eq_leftSingular (X : Matrix (Fin N) (Fin N_x) ℝ) :
    X * gramEigenUnitary X = leftSingularUnitary X * singularValueMatrix X := by
  let b := (exists_leftSingularBasis X).choose
  have hb := (exists_leftSingularBasis X).choose_spec
  ext r j
  by_cases hpos : 0 < gramEigenvalues X j
  · have hjN : (j : ℕ) < N := lt_height_of_gramEigenvalues_pos X hpos
    let c₀ : Fin N := ⟨j.1, hjN⟩
    have hmem : c₀ ∈ posSingSet X := ⟨j.2, by simpa [c₀] using hpos⟩
    have hbc₀ : b c₀ = rawLeftSingVec X c₀ := hb c₀ hmem
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single c₀]
    · have hc₀j : (c₀ : ℕ) = (j : ℕ) := rfl
      rw [singularValueMatrix_apply, ite_eq_left hc₀j]
      change _ = (b c₀).ofLp r * Real.sqrt (gramEigenvalues X j)
      rw [hbc₀]
      simp only [rawLeftSingVec, c₀, dite_eq_left j.2, Fin.eta, PiLp.toLp_apply, Pi.smul_apply,
        Matrix.mulVec, dotProduct, smul_eq_mul]
      have hsq_ne : Real.sqrt (gramEigenvalues X j) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      calc ∑ k : Fin N_x, X r k * gramEigenUnitary X k j
          = (Real.sqrt (gramEigenvalues X j))⁻¹ *
              (∑ k : Fin N_x, X r k * gramEigenUnitary X k j) *
              Real.sqrt (gramEigenvalues X j) := by
              rw [mul_assoc, mul_comm _ (Real.sqrt _), ← mul_assoc, inv_mul_cancel₀ hsq_ne,
                one_mul]
        _ = _ := rfl
    · intro c _ hc
      have hne : (c : ℕ) ≠ (j : ℕ) := fun h ↦ hc (Fin.ext h)
      simp [singularValueMatrix_apply, hne]
    · intro h; exact False.elim (h (Finset.mem_univ c₀))
  · have hz : gramEigenvalues X j = 0 :=
      le_antisymm (not_lt.mp hpos) (gramEigenvalues_nonneg X j)
    have hrhs : (leftSingularUnitary X * singularValueMatrix X) r j = 0 := by
      simp [Matrix.mul_apply, singularValueMatrix_apply, hz]
    have hdot0 : (X *ᵥ fun k ↦ gramEigenUnitary X k j) ⬝ᵥ
        (X *ᵥ fun k ↦ gramEigenUnitary X k j) = 0 := by
      rw [mulVec_gramEigenUnitary_dotProduct, ite_eq_left rfl, hz]
    have hv0 : (X *ᵥ fun k ↦ gramEigenUnitary X k j) = 0 := dotProduct_self_eq_zero.mp hdot0
    have hlhs : (X * gramEigenUnitary X) r j = 0 := by
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hv0 r
    rw [hlhs, hrhs]

/-- Full singular value decomposition `X = U_X * S_X * V_Xᵀ` (`\label{eq:svd}`, line 694). -/
theorem eq_leftSingularUnitary_mul_singularValueMatrix_mul_transpose
    (X : Matrix (Fin N) (Fin N_x) ℝ) :
    X = leftSingularUnitary X * singularValueMatrix X * (gramEigenUnitary X)ᵀ := by
  calc X = X * (gramEigenUnitary X * (gramEigenUnitary X)ᵀ) := by
          rw [gramEigenUnitary_mul_transpose_self, Matrix.mul_one]
    _ = (X * gramEigenUnitary X) * (gramEigenUnitary X)ᵀ := by simp only [Matrix.mul_assoc]
    _ = leftSingularUnitary X * singularValueMatrix X * (gramEigenUnitary X)ᵀ := by
          rw [mul_gramEigenUnitary_eq_leftSingular]

/-- Transpose SVD relation `S_Xᵀ * U_Xᵀ = V_Xᵀ * Xᵀ`. -/
theorem singularValueMatrix_transpose_mul_leftSingularUnitary_transpose
    (X : Matrix (Fin N) (Fin N_x) ℝ) :
    (singularValueMatrix X)ᵀ * (leftSingularUnitary X)ᵀ = (gramEigenUnitary X)ᵀ * Xᵀ := by
  have h := congrArg Matrix.transpose (mul_gramEigenUnitary_eq_leftSingular X)
  rw [Matrix.transpose_mul, Matrix.transpose_mul] at h
  exact h.symm

/-- Section VI.B SVD-to-projector exponent reduction (`LapFiltersTAP.tex`, lines 1241–1244):
`X * (Xᵀ * X)⁺ * (Xᵀ * X) * V_X * D_X^{-5/4} * V_Xᵀ * V_X * S_Xᵀ * U_Xᵀ =
 X * (Xᵀ * X)⁺ * V_X * D_X^{-1/4} * V_Xᵀ * Xᵀ`. -/
theorem svd_projector_exponent_reduction (X : Matrix (Fin N) (Fin N_x) ℝ) :
    let V := gramEigenUnitary X
    let Dm54 := Matrix.diagonal fun i ↦ pseudoRpow (gramEigenvalues X i) (-5 / 4)
    let Dm14 := Matrix.diagonal fun i ↦ pseudoRpow (gramEigenvalues X i) (-1 / 4)
    X * (Xᵀ * X).pinv * (Xᵀ * X) * (V * Dm54 * Vᵀ) * V *
        (singularValueMatrix X)ᵀ * (leftSingularUnitary X)ᵀ =
      X * (Xᵀ * X).pinv * (V * Dm14 * Vᵀ) * Xᵀ := by
  intro V Dm54 Dm14
  dsimp only [V, Dm54, Dm14]
  have hexp : (-1 / 4 : ℝ) - 1 = -5 / 4 := by ring
  have hadd := additional_laplacian_rpow_identity X (-1 / 4)
  rw [hexp] at hadd
  have hsub := hadd.symm
  calc X * (Xᵀ * X).pinv * (Xᵀ * X) *
          (gramEigenUnitary X *
            Matrix.diagonal (fun i ↦ pseudoRpow (gramEigenvalues X i) (-5 / 4)) *
            (gramEigenUnitary X)ᵀ) *
          gramEigenUnitary X * (singularValueMatrix X)ᵀ * (leftSingularUnitary X)ᵀ
      = (X * (Xᵀ * X).pinv *
          (gramEigenUnitary X *
            Matrix.diagonal (fun i ↦ pseudoRpow (gramEigenvalues X i) (-1 / 4)) *
            (gramEigenUnitary X)ᵀ)) *
          gramEigenUnitary X * ((singularValueMatrix X)ᵀ * (leftSingularUnitary X)ᵀ) := by
          rw [hsub]; simp only [Matrix.mul_assoc]
    _ = X * (Xᵀ * X).pinv * gramEigenUnitary X *
          Matrix.diagonal (fun i ↦ pseudoRpow (gramEigenvalues X i) (-1 / 4)) *
          ((gramEigenUnitary X)ᵀ * gramEigenUnitary X) *
          ((gramEigenUnitary X)ᵀ * Xᵀ) := by
          rw [singularValueMatrix_transpose_mul_leftSingularUnitary_transpose]
          simp only [Matrix.mul_assoc]
    _ = X * (Xᵀ * X).pinv *
          (gramEigenUnitary X *
            Matrix.diagonal (fun i ↦ pseudoRpow (gramEigenvalues X i) (-1 / 4)) *
            (gramEigenUnitary X)ᵀ) * Xᵀ := by
          rw [gramEigenUnitary_transpose_mul_self, Matrix.mul_one]
          simp only [Matrix.mul_assoc]

/-- Logarithmically sampled SVD-to-projector identity (`LapFiltersTAP.tex`, line 1248):
`filteredProjectorPrecond X α hα p =
 X * (Xᵀ * X)⁺ * V_X * diag(pseudoRpow (D_{X, α}) p) * S_Xᵀ * U_Xᵀ`. -/
theorem filteredProjectorPrecond_eq_svd (X : Matrix (Fin N) (Fin N_x) ℝ)
    (α : ℕ) (hα : 1 < α) (p : ℝ) :
    filteredProjectorPrecond X α hα p =
      X * (Xᵀ * X).pinv * gramEigenUnitary X *
        Matrix.diagonal (fun i ↦ pseudoRpow (logSampledEigenvalues X α hα i) p) *
        (singularValueMatrix X)ᵀ * (leftSingularUnitary X)ᵀ := by
  rw [filteredProjectorPrecond_eq_spectral]
  calc X * (Xᵀ * X).pinv *
          (gramEigenUnitary X *
            Matrix.diagonal (fun i ↦ pseudoRpow (logSampledEigenvalues X α hα i) p) *
            (gramEigenUnitary X)ᵀ) * Xᵀ
      = X * (Xᵀ * X).pinv * gramEigenUnitary X *
          Matrix.diagonal (fun i ↦ pseudoRpow (logSampledEigenvalues X α hα i) p) *
          ((gramEigenUnitary X)ᵀ * Xᵀ) := by simp only [Matrix.mul_assoc]
    _ = _ := by
          rw [← singularValueMatrix_transpose_mul_leftSingularUnitary_transpose]
          simp only [Matrix.mul_assoc]

end FullSVD

/-! ### 2. Isometric invariance and diagonal-scaling bounds for `pseudoCond` -/

section ConditionNumberCalculus

private lemma pinv_isometry_mul_mul_coisometry_gen {ι₁ ι₂ ι₃ ι₄ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype ι₃] [DecidableEq ι₃] [Fintype ι₄]
    {U : Matrix ι₁ ι₂ ℂ} (hUtU : Uᴴ * U = 1) (A : Matrix ι₂ ι₃ ℂ)
    {V : Matrix ι₃ ι₄ ℂ} (hVVt : V * Vᴴ = 1) :
    (U * A * V).pinv = Vᴴ * A.pinv * Uᴴ := by
  classical
  rcases Matrix.isMoorePenroseInverse_pinv A with ⟨h1A, h2A, h3A, h4A⟩
  have h1 : (U * A * V) * (Vᴴ * A.pinv * Uᴴ) * (U * A * V) = U * A * V := by
    calc (U * A * V) * (Vᴴ * A.pinv * Uᴴ) * (U * A * V)
        = U * A * (V * Vᴴ) * A.pinv * (Uᴴ * U) * A * V := by simp only [Matrix.mul_assoc]
      _ = U * (A * A.pinv * A) * V := by
            rw [hVVt, hUtU, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * A * V := by rw [h1A]
  have h2 : (Vᴴ * A.pinv * Uᴴ) * (U * A * V) * (Vᴴ * A.pinv * Uᴴ) = Vᴴ * A.pinv * Uᴴ := by
    calc (Vᴴ * A.pinv * Uᴴ) * (U * A * V) * (Vᴴ * A.pinv * Uᴴ)
        = Vᴴ * A.pinv * (Uᴴ * U) * A * (V * Vᴴ) * A.pinv * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = Vᴴ * (A.pinv * A * A.pinv) * Uᴴ := by
            rw [hUtU, hVVt, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Vᴴ * A.pinv * Uᴴ := by rw [h2A]
  have h3 : ((U * A * V) * (Vᴴ * A.pinv * Uᴴ)).IsHermitian := by
    have hprod : (U * A * V) * (Vᴴ * A.pinv * Uᴴ) = U * (A * A.pinv) * Uᴴ := by
      calc (U * A * V) * (Vᴴ * A.pinv * Uᴴ)
          = U * A * (V * Vᴴ) * A.pinv * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (A * A.pinv) * Uᴴ := by rw [hVVt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hprod, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, h3A.eq]
    simp only [Matrix.mul_assoc]
  have h4 : ((Vᴴ * A.pinv * Uᴴ) * (U * A * V)).IsHermitian := by
    have hprod : (Vᴴ * A.pinv * Uᴴ) * (U * A * V) = Vᴴ * (A.pinv * A) * V := by
      calc (Vᴴ * A.pinv * Uᴴ) * (U * A * V)
          = Vᴴ * A.pinv * (Uᴴ * U) * A * V := by simp only [Matrix.mul_assoc]
        _ = Vᴴ * (A.pinv * A) * V := by rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hprod, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, h4A.eq]
    simp only [Matrix.mul_assoc]
  exact (Matrix.eq_pinv_iff_isMoorePenroseInverse.mpr ⟨h1, h2, h3, h4⟩).symm

/-- Rectangular isometry/coisometry invariance of `pseudoCond`: whenever `Uᴴ * U = 1` and
`V * Vᴴ = 1`, `pseudoCond (U * A * V) = pseudoCond A`. -/
theorem pseudoCond_isometry_conj {l m n r : ℕ}
    {U : Matrix (Fin l) (Fin m) ℂ} (hUtU : Uᴴ * U = 1)
    (A : Matrix (Fin m) (Fin n) ℂ)
    {V : Matrix (Fin n) (Fin r) ℂ} (hVVt : V * Vᴴ = 1) :
    pseudoCond (U * A * V) = pseudoCond A := by
  rw [pseudoCond_def, pseudoCond_def, pinv_isometry_mul_mul_coisometry_gen hUtU A hVVt,
    l2_opNorm_mul_unitary (U * A) hVVt, l2_opNorm_unitary_mul hUtU A,
    l2_opNorm_mul_unitary (Vᴴ * A.pinv) (by simpa [Matrix.conjTranspose_conjTranspose] using hUtU),
    l2_opNorm_unitary_mul (by simpa [Matrix.conjTranspose_conjTranspose] using hVVt) A.pinv]

/-- Symmetric positive diagonal scaling of any matrix `M` whose left and right Moore–Penrose
projectors `M * M⁺` and `M⁺ * M` are diagonal: if `0 < c₁ ≤ δ i ≤ c₂` for all `i`, then
`pseudoCond (diag(δ) * M * diag(δ)) ≤ (c₂ / c₁) ^ 2 * pseudoCond M`. -/
theorem pseudoCond_diagonal_conj_le {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ)
    (hMMp : ∃ p₁ : Fin k → ℂ, M * M.pinv = Matrix.diagonal p₁)
    (hMpM : ∃ p₂ : Fin k → ℂ, M.pinv * M = Matrix.diagonal p₂)
    {δ : Fin k → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hlo : ∀ i, c₁ ≤ δ i) (hhi : ∀ i, δ i ≤ c₂) :
    let Δ : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal fun i ↦ (δ i : ℂ)
    pseudoCond (Δ * M * Δ) ≤ (c₂ / c₁) ^ 2 * pseudoCond M := by
  intro Δ
  obtain ⟨p₁, hp₁⟩ := hMMp
  obtain ⟨p₂, hp₂⟩ := hMpM
  by_cases hk0 : k = 0
  · subst hk0
    have hM0 : M = 0 := Subsingleton.elim _ _
    rw [hM0, Matrix.mul_zero, Matrix.zero_mul, pseudoCond_zero, mul_zero]
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  have hc₂ : 0 ≤ c₂ := le_trans hc₁.le (le_trans (hlo ⟨0, hk_pos⟩) (hhi ⟨0, hk_pos⟩))
  have hne : ∀ i : Fin k, (δ i : ℂ) ≠ 0 := fun i ↦
    Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hc₁ (hlo i)).ne'
  let Δinv : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal fun i ↦ ((δ i)⁻¹ : ℂ)
  have hmul1 : Δ * Δinv = 1 := by
    dsimp [Δ, Δinv]; rw [Matrix.diagonal_mul_diagonal]
    have hf : (fun i : Fin k ↦ (δ i : ℂ) * ((δ i)⁻¹ : ℂ)) = fun _ ↦ 1 := funext fun i ↦
      mul_inv_cancel₀ (hne i)
    rw [hf, Matrix.diagonal_one]
  have hmul2 : Δinv * Δ = 1 := by
    dsimp [Δ, Δinv]; rw [Matrix.diagonal_mul_diagonal]
    have hf : (fun i : Fin k ↦ ((δ i)⁻¹ : ℂ) * (δ i : ℂ)) = fun _ ↦ 1 := funext fun i ↦
      inv_mul_cancel₀ (hne i)
    rw [hf, Matrix.diagonal_one]
  rcases Matrix.isMoorePenroseInverse_pinv M with ⟨h1M, h2M, h3M, h4M⟩
  have hpinv : (Δ * M * Δ).pinv = Δinv * M.pinv * Δinv := by
    have h1 : (Δ * M * Δ) * (Δinv * M.pinv * Δinv) * (Δ * M * Δ) = Δ * M * Δ := by
      calc (Δ * M * Δ) * (Δinv * M.pinv * Δinv) * (Δ * M * Δ)
          = Δ * M * (Δ * Δinv) * M.pinv * (Δinv * Δ) * M * Δ := by simp only [Matrix.mul_assoc]
        _ = Δ * (M * M.pinv * M) * Δ := by
              rw [hmul1, hmul2, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Δ * M * Δ := by rw [h1M]
    have h2 : (Δinv * M.pinv * Δinv) * (Δ * M * Δ) * (Δinv * M.pinv * Δinv) =
        Δinv * M.pinv * Δinv := by
      calc (Δinv * M.pinv * Δinv) * (Δ * M * Δ) * (Δinv * M.pinv * Δinv)
          = Δinv * M.pinv * (Δinv * Δ) * M * (Δ * Δinv) * M.pinv * Δinv := by
              simp only [Matrix.mul_assoc]
        _ = Δinv * (M.pinv * M * M.pinv) * Δinv := by
              rw [hmul2, hmul1, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Δinv * M.pinv * Δinv := by rw [h2M]
    have h3 : ((Δ * M * Δ) * (Δinv * M.pinv * Δinv)).IsHermitian := by
      have heq : (Δ * M * Δ) * (Δinv * M.pinv * Δinv) = M * M.pinv := by
        calc (Δ * M * Δ) * (Δinv * M.pinv * Δinv)
            = Δ * M * (Δ * Δinv) * M.pinv * Δinv := by simp only [Matrix.mul_assoc]
          _ = Δ * (M * M.pinv) * Δinv := by rw [hmul1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Δ * Matrix.diagonal p₁ * Δinv := by rw [hp₁]
          _ = Matrix.diagonal p₁ := by
                dsimp [Δ, Δinv]
                rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
                exact congrArg Matrix.diagonal (funext fun i ↦ by
                  rw [mul_comm (δ i : ℂ) (p₁ i), mul_assoc, mul_inv_cancel₀ (hne i), mul_one])
          _ = M * M.pinv := hp₁.symm
      rw [heq]; exact h3M
    have h4 : ((Δinv * M.pinv * Δinv) * (Δ * M * Δ)).IsHermitian := by
      have heq : (Δinv * M.pinv * Δinv) * (Δ * M * Δ) = M.pinv * M := by
        calc (Δinv * M.pinv * Δinv) * (Δ * M * Δ)
            = Δinv * M.pinv * (Δinv * Δ) * M * Δ := by simp only [Matrix.mul_assoc]
          _ = Δinv * (M.pinv * M) * Δ := by rw [hmul2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Δinv * Matrix.diagonal p₂ * Δ := by rw [hp₂]
          _ = Matrix.diagonal p₂ := by
                dsimp [Δ, Δinv]
                rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
                exact congrArg Matrix.diagonal (funext fun i ↦ by
                  rw [mul_comm ((δ i : ℂ)⁻¹) (p₂ i), mul_assoc, inv_mul_cancel₀ (hne i), mul_one])
          _ = M.pinv * M := hp₂.symm
      rw [heq]; exact h4M
    exact (Matrix.eq_pinv_iff_isMoorePenroseInverse.mpr ⟨h1, h2, h3, h4⟩).symm
  have hΔ_le : ‖Δ‖ ≤ c₂ := by
    dsimp [Δ]; rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg hc₂).mpr fun i ↦ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (le_trans hc₁.le (hlo i))]
    exact hhi i
  have hΔinv_le : ‖Δinv‖ ≤ c₁⁻¹ := by
    dsimp [Δinv]; rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hc₁.le)).mpr fun i ↦ ?_
    have hpos : 0 < δ i := lt_of_lt_of_le hc₁ (hlo i)
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    exact inv_anti₀ hc₁ (hlo i)
  have hnorm1 : ‖Δ * M * Δ‖ ≤ c₂ * ‖M‖ * c₂ := by
    calc ‖Δ * M * Δ‖
        ≤ ‖Δ * M‖ * ‖Δ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Δ‖ * ‖M‖) * ‖Δ‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (c₂ * ‖M‖) * c₂ := by gcongr
  have hnorm2 : ‖(Δ * M * Δ).pinv‖ ≤ c₁⁻¹ * ‖M.pinv‖ * c₁⁻¹ := by
    rw [hpinv]
    calc ‖Δinv * M.pinv * Δinv‖
        ≤ ‖Δinv * M.pinv‖ * ‖Δinv‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Δinv‖ * ‖M.pinv‖) * ‖Δinv‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (c₁⁻¹ * ‖M.pinv‖) * c₁⁻¹ := by gcongr
  rw [pseudoCond_def, pseudoCond_def]
  calc ‖Δ * M * Δ‖ * ‖(Δ * M * Δ).pinv‖
      ≤ (c₂ * ‖M‖ * c₂) * (c₁⁻¹ * ‖M.pinv‖ * c₁⁻¹) :=
        mul_le_mul hnorm1 hnorm2 (norm_nonneg _) (by positivity)
    _ = (c₂ / c₁) ^ 2 * (‖M‖ * ‖M.pinv‖) := by rw [div_eq_mul_inv]; ring

private lemma quadForm_conjTranspose_mul {α β : Type*} [Fintype α] [Fintype β]
    (F : Matrix α β ℂ) (T : Matrix α α ℂ) (v : β → ℂ) :
    star (F *ᵥ v) ⬝ᵥ (T *ᵥ (F *ᵥ v)) = star v ⬝ᵥ ((Fᴴ * T * F) *ᵥ v) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.dotProduct_mulVec]

/-- When `T_op` has non-vanishing numerical range (`∀ w ≠ 0, star w ⬝ᵥ (T_op *ᵥ w) ≠ 0`, satisfied
in particular by every coercive/positive-definite BEM operator) and `B` has isometric columns
(`Bᴴ * B = 1`), the compressed operator `M = diag(b) * Bᴴ * T_op * B * diag(b)` has exact diagonal
left and right Moore–Penrose projectors onto `{i | b i ≠ 0}`. -/
theorem mul_pinv_eq_diagonal_of_nonvanishing_quadForm {m k : ℕ}
    {T_op : Matrix (Fin m) (Fin m) ℂ}
    (hTop : ∀ w : Fin m → ℂ, w ≠ 0 → star w ⬝ᵥ (T_op *ᵥ w) ≠ 0)
    {B : Matrix (Fin m) (Fin k) ℂ} (hB : Bᴴ * B = 1) (b : Fin k → ℝ) :
    let D : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal fun i ↦ (b i : ℂ)
    let M : Matrix (Fin k) (Fin k) ℂ := D * Bᴴ * T_op * B * D
    let p : Fin k → ℂ := fun i ↦ if b i = 0 then 0 else 1
    M * M.pinv = Matrix.diagonal p ∧ M.pinv * M = Matrix.diagonal p := by
  classical
  intro D M p
  let S := {i : Fin k // b i ≠ 0}
  let E : Matrix (Fin k) S ℂ := Matrix.of fun i j ↦ if i = j.1 then 1 else 0
  have hEtE : Eᴴ * E = 1 := by
    ext j₁ j₂
    simp only [E, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases h : j₁ = j₂
    · subst h
      rw [ite_eq_left rfl, Finset.sum_eq_single j₁.1]
      · simp
      · intro r _ hr; simp [hr]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hr : r = j₁.1
      · subst hr
        have h12 : j₁.1 ≠ j₂.1 := fun heq ↦ h (Subtype.ext heq)
        simp [h12]
      · simp [hr]
  have hEEt : E * Eᴴ = Matrix.diagonal p := by
    ext i₁ i₂
    simp only [E, p, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.diagonal_apply]
    by_cases h12 : i₁ = i₂
    · subst h12
      simp only [↓reduceIte]
      by_cases hb0 : b i₁ = 0
      · rw [ite_eq_left hb0]
        exact Finset.sum_eq_zero fun j _ ↦ by
          have hj : i₁ ≠ j.1 := fun heq ↦ j.2 (heq ▸ hb0)
          simp [hj]
      · rw [ite_eq_right hb0, Finset.sum_eq_single ⟨i₁, hb0⟩]
        · simp
        · intro j _ hj
          have hne : i₁ ≠ j.1 := fun heq ↦ hj (Subtype.ext heq.symm)
          simp [hne]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · rw [ite_eq_right h12]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : i₁ = j.1
      · subst hj; simp [Ne.symm h12]
      · simp [hj]
  have hPD : Matrix.diagonal p * D = D := by
    dsimp [D, p]; rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i ↦ by by_cases hi : b i = 0 <;> simp [hi])
  have hDP : D * Matrix.diagonal p = D := by
    dsimp [D, p]; rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i ↦ by by_cases hi : b i = 0 <;> simp [hi])
  let M_S : Matrix S S ℂ := Eᴴ * M * E
  have hM_fact : M = E * M_S * Eᴴ := by
    calc M = (Matrix.diagonal p * D) * Bᴴ * T_op * B * (D * Matrix.diagonal p) := by
            rw [hPD, hDP]
      _ = Matrix.diagonal p * M * Matrix.diagonal p := by simp only [M, Matrix.mul_assoc]
      _ = E * M_S * Eᴴ := by rw [← hEEt]; simp only [M_S, Matrix.mul_assoc]
  have hMS_unit : IsUnit M_S := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u₁ u₂ hu
    have hu0 : M_S *ᵥ (u₁ - u₂) = 0 := by rw [Matrix.mulVec_sub, hu, sub_self]
    suffices hd0 : u₁ - u₂ = 0 from sub_eq_zero.mp hd0
    let v : S → ℂ := u₁ - u₂
    change M_S *ᵥ v = 0 at hu0
    let w : Fin m → ℂ := (B * D * E) *ᵥ v
    have hw_quad : star w ⬝ᵥ (T_op *ᵥ w) = 0 := by
      have hM_S_eq : M_S = (B * D * E)ᴴ * T_op * (B * D * E) := by
        have hDh : Dᴴ = D := by
          dsimp [D]; ext i j
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Ne.symm hij]
        dsimp [M_S, M]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hDh]
        simp only [Matrix.mul_assoc]
      have hquad : star w ⬝ᵥ (T_op *ᵥ w) = star v ⬝ᵥ (M_S *ᵥ v) := by
        dsimp only [w]
        rw [hM_S_eq]
        exact quadForm_conjTranspose_mul (B * D * E) T_op v
      rw [hquad, hu0, dotProduct_zero]
    have hw0 : w = 0 := by
      by_contra hne
      exact hTop w hne hw_quad
    have hback : (Eᴴ * Bᴴ) *ᵥ w = 0 := by rw [hw0, Matrix.mulVec_zero]
    have hdiag_S : (Eᴴ * Bᴴ) * (B * D * E) = Matrix.diagonal (fun j : S ↦ (b j.1 : ℂ)) := by
      calc (Eᴴ * Bᴴ) * (B * D * E)
          = Eᴴ * (Bᴴ * B) * D * E := by simp only [Matrix.mul_assoc]
        _ = Eᴴ * D * E := by rw [hB, Matrix.mul_one]
        _ = Matrix.diagonal (fun j : S ↦ (b j.1 : ℂ)) := by
              ext j₁ j₂
              simp only [E, D, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
                Matrix.diagonal_apply, Finset.sum_mul]
              rw [Finset.sum_eq_single j₂.1]
              · simp only [↓reduceIte, mul_one]
                rw [Finset.sum_eq_single j₁.1]
                · by_cases h12 : j₁ = j₂
                  · subst h12; simp
                  · have hne : j₁.1 ≠ j₂.1 := fun h ↦ h12 (Subtype.ext h)
                    simp [h12, hne]
                · intro r _ hr; simp [hr]
                · intro hm; exact False.elim (hm (Finset.mem_univ _))
              · intro r _ hr; simp [hr]
              · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [Matrix.mulVec_mulVec, hdiag_S] at hback
    ext j
    have hj := congrFun hback j
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at hj
    exact (mul_eq_zero.mp hj).resolve_left (Complex.ofReal_ne_zero.mpr j.2)
  have hMS_pinv : M_S.pinv = M_S⁻¹ := Matrix.IsUnit.pinv_eq_inv hMS_unit
  have hMS_mul : M_S * M_S.pinv = 1 := by
    rw [hMS_pinv]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hMS_unit)
  have hpinv_MS : M_S.pinv * M_S = 1 := by
    rw [hMS_pinv]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hMS_unit)
  have hEEh : Eᴴ * (Eᴴ)ᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hEtE
  have hM_pinv : M.pinv = E * M_S.pinv * Eᴴ := by
    have hpinv := pinv_isometry_mul_mul_coisometry_gen hEtE M_S hEEh
    rw [Matrix.conjTranspose_conjTranspose] at hpinv
    conv_lhs => rw [hM_fact]
    exact hpinv
  refine ⟨?_, ?_⟩
  · calc M * M.pinv
        = (E * M_S * Eᴴ) * (E * M_S.pinv * Eᴴ) := by rw [← hM_fact, hM_pinv]
      _ = E * M_S * (Eᴴ * E) * M_S.pinv * Eᴴ := by simp only [Matrix.mul_assoc]
      _ = E * (M_S * M_S.pinv) * Eᴴ := by rw [hEtE, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal p := by rw [hMS_mul, Matrix.mul_one, hEEt]
  · calc M.pinv * M
        = (E * M_S.pinv * Eᴴ) * (E * M_S * Eᴴ) := by rw [← hM_fact, hM_pinv]
      _ = E * M_S.pinv * (Eᴴ * E) * M_S * Eᴴ := by simp only [Matrix.mul_assoc]
      _ = E * (M_S.pinv * M_S) * Eᴴ := by rw [hEtE, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal p := by rw [hpinv_MS, Matrix.mul_one, hEEt]

end ConditionNumberCalculus

/-! ### 3. Low-frequency ($k \to 0^+$) static limits and genus-1 torus joint witness -/

section LowFrequencyAndTorusWitness

variable {N N_S N_L : ℕ}

/-- At binary base `α = 2`, whenever `X.rank + 1 ≥ N_x` (as holds for `loopMatrix`, `starMatrix`,
`primalNormLoop`, and `primalNormStar` on every closed connected `OrientedSurfaceMesh`), every
strictly positive eigenvalue `gramEigenvalues X i > 0` maps to a strictly positive sampled
eigenvalue `logSampledEigenvalues X 2 _ i > 0`. -/
theorem logSampledEigenvalues_pos_of_rank_ge_pred {N_x : ℕ} (X : Matrix (Fin N) (Fin N_x) ℝ)
    (hrank : N_x ≤ X.rank + 1) {i : Fin N_x} (hi : 0 < gramEigenvalues X i) :
    0 < logSampledEigenvalues X 2 (by decide) i := by
  have hi_lt_rank : (i : ℕ) < X.rank := by
    by_contra hnot
    have hle : X.rank ≤ (i : ℕ) := not_lt.mp hnot
    have hr0 : (filteredGram X (N_x - (i : ℕ))).rank = 0 := by
      rw [rank_filteredGram]; omega
    have hbot : LinearMap.range (filteredGram X (N_x - (i : ℕ))).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hr0
    have hfg0 : filteredGram X (N_x - (i : ℕ)) = 0 := by
      ext r s
      have hmem : (filteredGram X (N_x - (i : ℕ))).mulVecLin (Pi.single s 1) ∈
          (⊥ : Submodule ℝ (Fin N_x → ℝ)) := hbot ▸ ⟨Pi.single s 1, rfl⟩
      simpa [Matrix.mulVec_single] using congrFun ((Submodule.mem_bot ℝ).mp hmem) r
    let V := gramEigenUnitary X
    have hdiag_eq : Vᵀ * filteredGram X (N_x - (i : ℕ)) * V =
        Matrix.diagonal (fun j ↦ filteredSingularDiag X (N_x - (i : ℕ)) j ^ 2) := by
      rw [filteredGram_def]
      calc Vᵀ * (V * Matrix.diagonal (fun j ↦ filteredSingularDiag X (N_x - (i : ℕ)) j ^ 2) *
              Vᵀ) * V
          = (Vᵀ * V) * Matrix.diagonal (fun j ↦ filteredSingularDiag X (N_x - (i : ℕ)) j ^ 2) *
              (Vᵀ * V) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [gramEigenUnitary_transpose_mul_self, Matrix.one_mul, Matrix.mul_one]
    have hfg_zero : Vᵀ * filteredGram X (N_x - (i : ℕ)) * V = 0 := by
      rw [hfg0, Matrix.mul_zero, Matrix.zero_mul]
    have hii := congrArg (fun M ↦ M i i) (hdiag_eq.symm.trans hfg_zero)
    simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply, filteredSingularDiag_sq] at hii
    rw [ite_eq_left (by omega : N_x - (N_x - (i : ℕ)) ≤ (i : ℕ))] at hii
    linarith
  have hi_lt : (i : ℕ) < N_x := i.2
  by_cases h1 : N_x - (i : ℕ) = 1
  · have hij : logSampleIndex 2 (by decide) i = i := by
      apply Fin.ext
      rw [logSampleIndex_val, h1]
      norm_num
      omega
    rw [logSampledEigenvalues_def, hij]
    exact hi
  have htwo_le : 2 ≤ N_x - (i : ℕ) := by omega
  have hlog_ge : 1 ≤ Nat.log 2 (N_x - (i : ℕ)) := Nat.le_log_of_pow_le (by decide) htwo_le
  have hpow_ge : 2 ≤ 2 ^ Nat.log 2 (N_x - (i : ℕ)) :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hlog_ge)
  have hpow_le : 2 ^ Nat.log 2 (N_x - (i : ℕ)) ≤ N_x - (i : ℕ) :=
    Nat.pow_log_le_self 2 (by omega)
  have hidx_lt : (logSampleIndex 2 (by decide) i : ℕ) < X.rank := by
    rw [logSampleIndex_val]; omega
  rw [logSampledEigenvalues_def]
  by_contra hnot_pos
  have hz : gramEigenvalues X (logSampleIndex 2 (by decide) i) = 0 :=
    le_antisymm (not_lt.mp hnot_pos) (gramEigenvalues_nonneg X _)
  let j := logSampleIndex 2 (by decide) i
  have hj_lt : (j : ℕ) < N_x := j.2
  have htail0 : ∀ k : Fin N_x, (j : ℕ) ≤ (k : ℕ) → gramEigenvalues X k = 0 := fun k hk ↦
    le_antisymm ((hz ▸ gramEigenvalues_antitone X hk)) (gramEigenvalues_nonneg X k)
  have hfg_rank : (filteredGram X (N_x - (j : ℕ))).rank = 0 := by
    have hfg0 : filteredGram X (N_x - (j : ℕ)) = 0 := by
      rw [filteredGram_def]
      have hd0 : (fun k : Fin N_x ↦ filteredSingularDiag X (N_x - (j : ℕ)) k ^ 2) = fun _ ↦ 0 := by
        funext k; rw [filteredSingularDiag_sq]
        split_ifs with hk
        · exact htail0 k (by omega)
        · rfl
      rw [hd0, Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]
    rw [hfg0, Matrix.rank_zero]
  rw [rank_filteredGram] at hfg_rank
  have hj_eq : (j : ℕ) = (logSampleIndex 2 (by decide) i : ℕ) := rfl
  omega

/-- Concrete sharp staircase ratio `β = 2` at `α = 2` on `octahedronMesh`:
`logSampledEigenvalues Σ 2 _ = ![6, 2, 2, 2, 2, 2, 2, 0]` and every positive eigenvalue satisfies
`gramEigenvalues Σ i ≤ 2 * logSampledEigenvalues Σ 2 _ i`. -/
theorem octahedronMesh_logSampled_ratio_two :
    let Smat := octahedronMesh.starMatrix
    logSampledEigenvalues Smat 2 (by decide) = ![6, 2, 2, 2, 2, 2, 2, 0] ∧
      ∀ i : Fin 8, 0 < gramEigenvalues Smat i →
        0 < logSampledEigenvalues Smat 2 (by decide) i ∧
          gramEigenvalues Smat i ≤ 2 * logSampledEigenvalues Smat 2 (by decide) i := by
  intro Smat
  have heig : gramEigenvalues Smat = ![6, 4, 4, 4, 2, 2, 2, 0] :=
    gramEigenvalues_octahedronMesh_starMatrix
  have hlog : logSampledEigenvalues Smat 2 (by decide) = ![6, 2, 2, 2, 2, 2, 2, 0] := by
    have hidx (j k : Fin 8) (hk : 8 - 2 ^ Nat.log 2 (8 - (j : ℕ)) = (k : ℕ)) :
        logSampleIndex 2 (by decide) j = k :=
      Fin.ext ((logSampleIndex_val 2 (by decide) j).trans hk)
    funext i
    rw [logSampledEigenvalues_def, heig]
    fin_cases i
    · dsimp only; rw [hidx _ 0 (by decide)]; rfl
    · dsimp only; rw [hidx _ 4 (by decide)]; rfl
    · dsimp only; rw [hidx _ 4 (by decide)]; rfl
    · dsimp only; rw [hidx _ 4 (by decide)]; rfl
    · dsimp only; rw [hidx _ 4 (by decide)]; rfl
    · dsimp only; rw [hidx _ 6 (by decide)]; rfl
    · dsimp only; rw [hidx _ 6 (by decide)]; rfl
    · dsimp only; rw [hidx _ 7 (by decide)]; rfl
  refine ⟨hlog, fun i hi ↦ ?_⟩
  rw [heig] at hi ⊢
  rw [hlog]
  fin_cases i <;> simp at hi ⊢ <;> norm_num


/-- Static ($k \to 0^+$) block-diagonal limit of the norm-rescaled filtered-basis EFIE system
`W(k)ᵀ * T(k) * W(k)` (`\label{eq:EFIE_wavelet}`, lines 1200–1224) under physical EFIE scaling
`T_s(k) = (i k) • T_{s, 0}` and `T_h(k) = (i k)⁻¹ • efieScalarPotential Σ R_0`. -/
noncomputable def efieWaveletStaticLimit (Smat : Matrix (Fin N) (Fin N_S) ℝ)
    (Lmat : Matrix (Fin N) (Fin N_L) ℝ) (Ts₀ : Matrix (Fin N) (Fin N) ℂ)
    (R₀ : Matrix (Fin N_S) (Fin N_S) ℂ) (α : ℕ) (hα : 1 < α) :
    Matrix (Fin N_L ⊕ Fin N_S) (Fin N_L ⊕ Fin N_S) ℂ :=
  let Lp := (filteredBasisPrecond Lmat α hα (-1 / 4)).map Complex.ofReal
  let Sp := (filteredBasisPrecond Smat α hα (-3 / 4)).map Complex.ofReal
  let AL := Lpᵀ * Ts₀ * Lp
  let AS := Spᵀ * efieScalarPotential Smat R₀ * Sp
  Matrix.fromBlocks ((Complex.I * (‖AL‖⁻¹ : ℂ)) • AL) 0 0 ((-Complex.I * (‖AS‖⁻¹ : ℂ)) • AS)

/-- Entrywise low-frequency ($k \to 0^+$) convergence of the norm-rescaled `efieWaveletPrecond`
system to `efieWaveletStaticLimit`. -/
theorem tendsto_efieWaveletPrecond_lowFreq
    {Smat : Matrix (Fin N) (Fin N_S) ℝ} {Lmat : Matrix (Fin N) (Fin N_L) ℝ}
    (hortho : Smatᵀ * Lmat = 0) (Ts₀ : Matrix (Fin N) (Fin N) ℂ)
    (R₀ : Matrix (Fin N_S) (Fin N_S) ℂ) (α : ℕ) (hα : 1 < α)
    (idx₁ idx₂ : Fin N_L ⊕ Fin N_S) :
    let Lp := (filteredBasisPrecond Lmat α hα (-1 / 4)).map Complex.ofReal
    let Sp := (filteredBasisPrecond Smat α hα (-3 / 4)).map Complex.ofReal
    let Th₀ := efieScalarPotential Smat R₀
    Filter.Tendsto
      (fun k : ℝ ↦
        let Ts_k := (Complex.I * (k : ℂ)) • Ts₀
        let Th_k := (Complex.I * (k : ℂ))⁻¹ • Th₀
        let c_L := ‖Lpᵀ * Ts_k * Lp‖⁻¹
        let c_S := ‖Spᵀ * Th_k * Sp‖⁻¹
        let W := efieWaveletPrecond Smat Lmat α hα c_L c_S
        (Wᵀ * efieImpedance Ts_k Th_k * W) idx₁ idx₂)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (efieWaveletStaticLimit Smat Lmat Ts₀ R₀ α hα idx₁ idx₂)) := by
  intro Lp Sp Th₀
  let AL := Lpᵀ * Ts₀ * Lp
  let AS := Spᵀ * Th₀ * Sp
  let cL₀ : ℝ := ‖AL‖⁻¹
  let cS₀ : ℝ := ‖AS‖⁻¹
  have hcongr : ∀ᶠ k : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (let Ts_k := (Complex.I * (k : ℂ)) • Ts₀
       let Th_k := (Complex.I * (k : ℂ))⁻¹ • Th₀
       let c_L := ‖Lpᵀ * Ts_k * Lp‖⁻¹
       let c_S := ‖Spᵀ * Th_k * Sp‖⁻¹
       let W := efieWaveletPrecond Smat Lmat α hα c_L c_S
       (Wᵀ * efieImpedance Ts_k Th_k * W) idx₁ idx₂) =
      (Matrix.fromBlocks
        ((Complex.I * (cL₀ : ℂ)) • AL)
        ((Complex.I * (k : ℂ) * (Real.sqrt cL₀ * Real.sqrt cS₀ : ℂ)) • (Lpᵀ * Ts₀ * Sp))
        ((Complex.I * (k : ℂ) * (Real.sqrt cS₀ * Real.sqrt cL₀ : ℂ)) • (Spᵀ * Ts₀ * Lp))
        (((-Complex.I * (cS₀ : ℂ)) • AS) +
          ((Complex.I * (k : ℂ) ^ 2 * (cS₀ : ℂ)) • (Spᵀ * Ts₀ * Sp)))) idx₁ idx₂ := by
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hk_pos : 0 < k := hk
    have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_pos.ne'
    let Ts_k := (Complex.I * (k : ℂ)) • Ts₀
    let Th_k := (Complex.I * (k : ℂ))⁻¹ • Th₀
    have hcL_eq : ‖Lpᵀ * Ts_k * Lp‖⁻¹ = k⁻¹ * cL₀ := by
      dsimp [Ts_k, AL, cL₀]
      rw [Matrix.mul_smul, Matrix.smul_mul, norm_smul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hk_pos.le, mul_inv]
    have hcS_eq : ‖Spᵀ * Th_k * Sp‖⁻¹ = k * cS₀ := by
      dsimp [Th_k, AS, cS₀]
      rw [Matrix.mul_smul, Matrix.smul_mul, norm_smul, norm_inv, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_of_nonneg hk_pos.le, mul_inv, inv_inv]
    have hcL_nn : 0 ≤ ‖Lpᵀ * Ts_k * Lp‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
    have hcS_nn : 0 ≤ ‖Spᵀ * Th_k * Sp‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
    have hTh_k : Th_k = efieScalarPotential Smat ((Complex.I * (k : ℂ))⁻¹ • R₀) := by
      dsimp [Th_k, Th₀]; rw [efieScalarPotential_def, efieScalarPotential_def, Matrix.mul_smul,
        Matrix.smul_mul]
    have hblk := (efieWaveletPrecond_transpose_mul_efieImpedance_mul hortho Ts_k
      ((Complex.I * (k : ℂ))⁻¹ • R₀) α hα hcL_nn hcS_nn).2
    rw [← hTh_k] at hblk
    dsimp only
    rw [hblk, hcL_eq, hcS_eq]
    congr 1
    · dsimp only [Ts_k, AL]
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]; congr 1
      push_cast; field_simp [hk_ne]
    · dsimp only [Ts_k]
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]; congr 1
      rw [Real.sqrt_mul (inv_nonneg.mpr hk_pos.le), Real.sqrt_mul hk_pos.le, Real.sqrt_inv]
      have hsqk_c : (Real.sqrt k : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hk_pos).ne'
      push_cast; field_simp [hsqk_c]
    · dsimp only [Ts_k]
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]; congr 1
      rw [Real.sqrt_mul hk_pos.le, Real.sqrt_mul (inv_nonneg.mpr hk_pos.le), Real.sqrt_inv k]
      have hsqk_c : (Real.sqrt k : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hk_pos).ne'
      push_cast; field_simp [hsqk_c]
    · rw [add_comm Ts_k Th_k, Matrix.mul_add, Matrix.add_mul, smul_add]
      congr 1
      · dsimp only [Th_k, AS]
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]; congr 1
        have hI : (Complex.I : ℂ)⁻¹ = -Complex.I := Complex.inv_I
        push_cast; rw [mul_inv, hI]; field_simp [hk_ne]
      · dsimp only [Ts_k]
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]; congr 1
        push_cast; ring
  refine Filter.Tendsto.congr' (hcongr.mono fun _ h ↦ h.symm) ?_
  have hk0 : Filter.Tendsto (fun k : ℝ ↦ (k : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  rcases idx₁ with i₁ | j₁ <;> rcases idx₂ with i₂ | j₂
  · have heq : efieWaveletStaticLimit Smat Lmat Ts₀ R₀ α hα (Sum.inl i₁) (Sum.inl i₂) =
        ((Complex.I * (cL₀ : ℂ)) • AL) i₁ i₂ := by
      dsimp only [efieWaveletStaticLimit, AL, cL₀, Lp]
      rw [Matrix.fromBlocks_apply₁₁, Complex.ofReal_inv]
    rw [heq]
    simp only [Matrix.fromBlocks_apply₁₁]
    exact tendsto_const_nhds
  · simp only [Matrix.fromBlocks_apply₁₂, efieWaveletStaticLimit, Matrix.smul_apply,
      Matrix.zero_apply, smul_eq_mul]
    simpa using (((tendsto_const_nhds (x := Complex.I)).mul hk0).mul
      (tendsto_const_nhds (x := (Real.sqrt cL₀ * Real.sqrt cS₀ : ℂ)))).mul
      (tendsto_const_nhds (x := (Lpᵀ * Ts₀ * Sp) i₁ j₂))
  · simp only [Matrix.fromBlocks_apply₂₁, efieWaveletStaticLimit, Matrix.smul_apply,
      Matrix.zero_apply, smul_eq_mul]
    simpa using (((tendsto_const_nhds (x := Complex.I)).mul hk0).mul
      (tendsto_const_nhds (x := (Real.sqrt cS₀ * Real.sqrt cL₀ : ℂ)))).mul
      (tendsto_const_nhds (x := (Spᵀ * Ts₀ * Lp) j₁ i₂))
  · have heq : efieWaveletStaticLimit Smat Lmat Ts₀ R₀ α hα (Sum.inr j₁) (Sum.inr j₂) =
        ((-Complex.I * (cS₀ : ℂ)) • AS) j₁ j₂ := by
      dsimp only [efieWaveletStaticLimit, AS, cS₀, Sp, Th₀]
      rw [Matrix.fromBlocks_apply₂₂, Complex.ofReal_inv]
    rw [heq]
    simp only [Matrix.fromBlocks_apply₂₂]
    let C₀ : ℂ := ((-Complex.I * (cS₀ : ℂ)) • AS) j₁ j₂
    change Filter.Tendsto
      (fun k : ℝ ↦ C₀ + (Complex.I * (k : ℂ) ^ 2 * (cS₀ : ℂ)) * (Spᵀ * Ts₀ * Sp) j₁ j₂)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds C₀)
    have h2 : Filter.Tendsto
        (fun k : ℝ ↦ (Complex.I * (k : ℂ) ^ 2 * (cS₀ : ℂ)) * (Spᵀ * Ts₀ * Sp) j₁ j₂)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (((tendsto_const_nhds (x := Complex.I)).mul (hk0.pow 2)).mul
        (tendsto_const_nhds (x := (cS₀ : ℂ)))).mul
        (tendsto_const_nhds (x := (Spᵀ * Ts₀ * Sp) j₁ j₂))
    simpa using (tendsto_const_nhds (x := C₀)).add h2

private lemma l2_opNorm_fromBlocks_diag_le {m₁ n₁ m₂ n₂ : ℕ}
    (D₁ : Matrix (Fin m₁) (Fin n₁) ℂ) (D₂ : Matrix (Fin m₂) (Fin n₂) ℂ) :
    ‖Matrix.fromBlocks D₁ (0 : Matrix (Fin m₁) (Fin n₂) ℂ)
        (0 : Matrix (Fin m₂) (Fin n₁) ℂ) D₂‖ ≤ max ‖D₁‖ ‖D₂‖ := by
  let M := Matrix.fromBlocks D₁ (0 : Matrix (Fin m₁) (Fin n₂) ℂ)
    (0 : Matrix (Fin m₂) (Fin n₁) ℂ) D₂
  let B := max ‖D₁‖ ‖D₂‖
  have hB0 : 0 ≤ B := le_max_of_le_left (norm_nonneg D₁)
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hB0 fun x ↦ ?_
  let x₁ : EuclideanSpace ℂ (Fin n₁) := WithLp.toLp 2 (x.ofLp ∘ Sum.inl)
  let x₂ : EuclideanSpace ℂ (Fin n₂) := WithLp.toLp 2 (x.ofLp ∘ Sum.inr)
  have hx_elim : x.ofLp = Sum.elim x₁.ofLp x₂.ofLp := by
    ext k; rcases k with i | j <;> rfl
  have hMx : (Matrix.toEuclideanLin M x).ofLp = Sum.elim (D₁ *ᵥ x₁.ofLp) (D₂ *ᵥ x₂.ofLp) := by
    change M *ᵥ x.ofLp = _
    rw [hx_elim, Matrix.fromBlocks_mulVec]
    simp
  have hnorm_x : ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, x₁, x₂, Function.comp_apply]
  have hnorm_Mx : ‖Matrix.toEuclideanLin M x‖ ^ 2 =
      ‖Matrix.toEuclideanLin D₁ x₁‖ ^ 2 + ‖Matrix.toEuclideanLin D₂ x₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, hMx]
    simp [EuclideanSpace.norm_sq_eq]
  have hd1 : ‖Matrix.toEuclideanLin D₁ x₁‖ ≤ B * ‖x₁‖ :=
    (Matrix.l2_opNorm_mulVec D₁ x₁).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x₁))
  have hd2 : ‖Matrix.toEuclideanLin D₂ x₂‖ ≤ B * ‖x₂‖ :=
    (Matrix.l2_opNorm_mulVec D₂ x₂).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x₂))
  have hsq : ‖Matrix.toEuclideanLin M x‖ ^ 2 ≤ (B * ‖x‖) ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hd1 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hd2 2
    calc ‖Matrix.toEuclideanLin M x‖ ^ 2
        ≤ (B * ‖x₁‖) ^ 2 + (B * ‖x₂‖) ^ 2 := by linarith
      _ = B ^ 2 * (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) := by ring
      _ = (B * ‖x‖) ^ 2 := by rw [← hnorm_x]; ring
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg hB0 (norm_nonneg _))] at hsqrt

private lemma pinv_smul_complex {m n : ℕ} {z : ℂ} (hz : z ≠ 0) (A : Matrix (Fin m) (Fin n) ℂ) :
    (z • A).pinv = z⁻¹ • A.pinv := by
  rcases Matrix.isMoorePenroseInverse_pinv A with ⟨h1A, h2A, h3A, h4A⟩
  have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  have hzz' : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
  refine (Matrix.eq_pinv_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩).symm
  · have h12 : (z • A) * (z⁻¹ • A.pinv) = A * A.pinv := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hzz, one_smul]
    rw [h12, Matrix.mul_smul, h1A]
  · have h21 : (z⁻¹ • A.pinv) * (z • A) = A.pinv * A := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hzz', one_smul]
    rw [h21, Matrix.mul_smul, h2A]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hzz, one_smul]; exact h3A
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hzz', one_smul]; exact h4A

private lemma pinv_fromBlocks_diag {m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) ℂ) (B₂ : Matrix (Fin m₂) (Fin n₂) ℂ) :
    (Matrix.fromBlocks B₁ (0 : Matrix (Fin m₁) (Fin n₂) ℂ)
        (0 : Matrix (Fin m₂) (Fin n₁) ℂ) B₂).pinv =
      Matrix.fromBlocks B₁.pinv 0 0 B₂.pinv := by
  rcases Matrix.isMoorePenroseInverse_pinv B₁ with ⟨h1₁, h2₁, h3₁, h4₁⟩
  rcases Matrix.isMoorePenroseInverse_pinv B₂ with ⟨h1₂, h2₂, h3₂, h4₂⟩
  refine (Matrix.eq_pinv_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩).symm
  · simp [Matrix.fromBlocks_multiply, h1₁, h1₂]
  · simp [Matrix.fromBlocks_multiply, h2₁, h2₂]
  · rw [Matrix.IsHermitian]
    simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_conjTranspose, h3₁.eq, h3₂.eq]
  · rw [Matrix.IsHermitian]
    simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_conjTranspose, h4₁.eq, h4₂.eq]

private lemma l2_opNorm_reindex_finSum {m₁ m₂ : ℕ}
    (M : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℂ) :
    let e := finSumFinEquiv (m := m₁) (n := m₂)
    ‖M.reindex e e‖ ≤ ‖M‖ := by
  intro e
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
  let y : EuclideanSpace ℂ (Fin m₁ ⊕ Fin m₂) := WithLp.toLp 2 (x.ofLp ∘ e)
  have hy_norm : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, y, Function.comp_apply]
    exact e.sum_comp fun j ↦ ‖x.ofLp j‖ ^ 2
  have hMy_norm : ‖Matrix.toEuclideanLin (M.reindex e e) x‖ ^ 2 =
      ‖Matrix.toEuclideanLin M y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    change (M.reindex e e *ᵥ x.ofLp) (e i) = (M *ᵥ y.ofLp) i
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, y, Function.comp_apply]
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply]
  have hbound := Matrix.l2_opNorm_mulVec M y
  have hsq : ‖Matrix.toEuclideanLin (M.reindex e e) x‖ ^ 2 ≤ (‖M‖ * ‖x‖) ^ 2 := by
    rw [hMy_norm, mul_pow, ← hy_norm, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hbound 2
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (norm_nonneg M) (norm_nonneg x))] at hrt

private lemma pinv_reindex_finSum {m₁ m₂ : ℕ}
    (M : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℂ) :
    let e := finSumFinEquiv (m := m₁) (n := m₂)
    (M.reindex e e).pinv = M.pinv.reindex e e := by
  intro e
  rcases Matrix.isMoorePenroseInverse_pinv M with ⟨h1, h2, h3, h4⟩
  refine (Matrix.eq_pinv_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩).symm
  · simp only [Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv _ _ _ e.symm _,
      Matrix.submatrix_mul_equiv _ _ _ e.symm _, h1]
  · simp only [Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv _ _ _ e.symm _,
      Matrix.submatrix_mul_equiv _ _ _ e.symm _, h2]
  · rw [Matrix.IsHermitian]
    simp only [Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv _ _ _ e.symm _, Matrix.conjTranspose_submatrix, h3.eq]
  · rw [Matrix.IsHermitian]
    simp only [Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv _ _ _ e.symm _, Matrix.conjTranspose_submatrix, h4.eq]

/-- Combined $(h, k)$ spectral condition-number bound for `efieWaveletStaticLimit`
(`\label{eq:EFIE_wavelet}`, line 1224): `pseudoCond` of the reindexed static EFIE limit is bounded
by the maximum of the filtered Loop and filtered Star condition numbers. -/
theorem pseudoCond_efieWaveletStaticLimit_le
    (Smat : Matrix (Fin N) (Fin N_S) ℝ) (Lmat : Matrix (Fin N) (Fin N_L) ℝ)
    (Ts₀ : Matrix (Fin N) (Fin N) ℂ) (R₀ : Matrix (Fin N_S) (Fin N_S) ℂ)
    (α : ℕ) (hα : 1 < α) :
    let Lp := (filteredBasisPrecond Lmat α hα (-1 / 4)).map Complex.ofReal
    let Sp := (filteredBasisPrecond Smat α hα (-3 / 4)).map Complex.ofReal
    pseudoCond
        ((efieWaveletStaticLimit Smat Lmat Ts₀ R₀ α hα).reindex finSumFinEquiv finSumFinEquiv) ≤
      max (pseudoCond (Lpᵀ * Ts₀ * Lp))
        (pseudoCond (Spᵀ * efieScalarPotential Smat R₀ * Sp)) := by
  intro Lp Sp
  let AL := Lpᵀ * Ts₀ * Lp
  let AS := Spᵀ * efieScalarPotential Smat R₀ * Sp
  let B₁ := (Complex.I * (‖AL‖⁻¹ : ℂ)) • AL
  let B₂ := (-Complex.I * (‖AS‖⁻¹ : ℂ)) • AS
  have hB1_norm : ‖B₁‖ ≤ 1 := by
    dsimp [B₁]
    by_cases hAL : ‖AL‖ = 0
    · simp [hAL]
    · rw [norm_smul, norm_mul, Complex.norm_I, one_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hAL]
  have hB2_norm : ‖B₂‖ ≤ 1 := by
    dsimp [B₂]
    by_cases hAS : ‖AS‖ = 0
    · simp [hAS]
    · rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hAS]
  have hB1_pinv : ‖B₁.pinv‖ = pseudoCond AL := by
    dsimp [B₁]
    by_cases hAL : ‖AL‖ = 0
    · have h0 : AL = 0 := norm_eq_zero.mp hAL
      simp [h0]
    · have hz : Complex.I * (‖AL‖⁻¹ : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hAL))
      rw [pinv_smul_complex hz, norm_smul, norm_inv, norm_mul, Complex.norm_I, one_mul,
        norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), inv_inv, pseudoCond_def]
  have hB2_pinv : ‖B₂.pinv‖ = pseudoCond AS := by
    dsimp [B₂]
    by_cases hAS : ‖AS‖ = 0
    · have h0 : AS = 0 := norm_eq_zero.mp hAS
      simp [h0]
    · have hz : -Complex.I * (‖AS‖⁻¹ : ℂ) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
          (inv_ne_zero (Complex.ofReal_ne_zero.mpr hAS))
      rw [pinv_smul_complex hz, norm_smul, norm_inv, norm_mul, norm_neg, Complex.norm_I, one_mul,
        norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), inv_inv, pseudoCond_def]
  let W_lim := efieWaveletStaticLimit Smat Lmat Ts₀ R₀ α hα
  have hW_norm : ‖W_lim.reindex finSumFinEquiv finSumFinEquiv‖ ≤ 1 :=
    (l2_opNorm_reindex_finSum W_lim).trans
      ((l2_opNorm_fromBlocks_diag_le B₁ B₂).trans (max_le hB1_norm hB2_norm))
  have hW_pinv : ‖(W_lim.reindex finSumFinEquiv finSumFinEquiv).pinv‖ ≤
      max (pseudoCond AL) (pseudoCond AS) := by
    rw [pinv_reindex_finSum]
    refine (l2_opNorm_reindex_finSum W_lim.pinv).trans ?_
    dsimp [W_lim, efieWaveletStaticLimit]
    rw [pinv_fromBlocks_diag]
    simpa only [AL, AS, B₁, B₂, hB1_pinv, hB2_pinv] using
      l2_opNorm_fromBlocks_diag_le B₁.pinv B₂.pinv
  rw [pseudoCond_def]
  calc ‖W_lim.reindex finSumFinEquiv finSumFinEquiv‖ *
          ‖(W_lim.reindex finSumFinEquiv finSumFinEquiv).pinv‖
      ≤ 1 * max (pseudoCond AL) (pseudoCond AS) :=
        mul_le_mul hW_norm hW_pinv (norm_nonneg _) zero_le_one
    _ = max (pseudoCond AL) (pseudoCond AS) := one_mul _

/-- Static ($k \to 0^+$) limit of the norm-rescaled quasi-Helmholtz filter EFIE system
`Q(k) * T(k) * Q(k)` (`\label{eq:EFIE_proj}`, lines 1269–1281), including the global harmonic
projector `P^H` on multiply-connected geometries. -/
noncomputable def efieProjectorStaticLimit (Smat : Matrix (Fin N) (Fin N_S) ℝ)
    (Lmat : Matrix (Fin N) (Fin N_L) ℝ) (Ts₀ : Matrix (Fin N) (Fin N) ℂ)
    (R₀ : Matrix (Fin N_S) (Fin N_S) ℂ) (α : ℕ) (hα : 1 < α) :
    Matrix (Fin N) (Fin N) ℂ :=
  let QL := (filteredProjectorPrecond Lmat α hα (1 / 4)).map Complex.ofReal
  let QS := (filteredProjectorPrecond Smat α hα (-1 / 4)).map Complex.ofReal
  let PH := (harmonicProjector Smat Lmat).map Complex.ofReal
  let Th₀ := efieScalarPotential Smat R₀
  let bL₀ := ‖QL * Ts₀ * QL‖⁻¹
  let bS₀ := ‖QS * Th₀ * QS‖⁻¹
  let bH₀ := ‖PH * Ts₀ * PH‖⁻¹
  let Qsol := (Real.sqrt bL₀ : ℂ) • QL + (Real.sqrt bH₀ : ℂ) • PH
  Complex.I • (Qsol * Ts₀ * Qsol) + (Complex.I * (bS₀ : ℂ)) • (QS * Th₀ * QS)

/-- Entrywise low-frequency ($k \to 0^+$) convergence of the norm-rescaled `efieProjectorPrecond`
system to `efieProjectorStaticLimit` on arbitrary (possibly
multiply-connected) geometries. -/
theorem tendsto_efieProjectorPrecond_lowFreq
    {Smat : Matrix (Fin N) (Fin N_S) ℝ} {Lmat : Matrix (Fin N) (Fin N_L) ℝ}
    (hortho : Smatᵀ * Lmat = 0) (Ts₀ : Matrix (Fin N) (Fin N) ℂ)
    (R₀ : Matrix (Fin N_S) (Fin N_S) ℂ) (α : ℕ) (hα : 1 < α) (r s : Fin N) :
    let QL := (filteredProjectorPrecond Lmat α hα (1 / 4)).map Complex.ofReal
    let QS := (filteredProjectorPrecond Smat α hα (-1 / 4)).map Complex.ofReal
    let PH := (harmonicProjector Smat Lmat).map Complex.ofReal
    let Th₀ := efieScalarPotential Smat R₀
    Filter.Tendsto
      (fun k : ℝ ↦
        let Ts_k := (Complex.I * (k : ℂ)) • Ts₀
        let Th_k := (Complex.I * (k : ℂ))⁻¹ • Th₀
        let b_L := ‖QL * Ts_k * QL‖⁻¹
        let b_S := ‖QS * Th_k * QS‖⁻¹
        let b_H := ‖PH * Ts_k * PH‖⁻¹
        let Q := efieProjectorPrecond Smat Lmat α hα b_L b_S b_H
        (Q * efieImpedance Ts_k Th_k * Q) r s)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (efieProjectorStaticLimit Smat Lmat Ts₀ R₀ α hα r s)) := by
  intro QL QS PH Th₀
  let bL₀ := ‖QL * Ts₀ * QL‖⁻¹
  let bS₀ := ‖QS * Th₀ * QS‖⁻¹
  let bH₀ := ‖PH * Ts₀ * PH‖⁻¹
  let Qsol := (Real.sqrt bL₀ : ℂ) • QL + (Real.sqrt bH₀ : ℂ) • PH
  have hcongr : ∀ᶠ k : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (let Ts_k := (Complex.I * (k : ℂ)) • Ts₀
       let Th_k := (Complex.I * (k : ℂ))⁻¹ • Th₀
       let b_L := ‖QL * Ts_k * QL‖⁻¹
       let b_S := ‖QS * Th_k * QS‖⁻¹
       let b_H := ‖PH * Ts_k * PH‖⁻¹
       let Q := efieProjectorPrecond Smat Lmat α hα b_L b_S b_H
       (Q * efieImpedance Ts_k Th_k * Q) r s) =
      (efieProjectorStaticLimit Smat Lmat Ts₀ R₀ α hα +
        (-(k : ℂ) * (Real.sqrt bS₀ : ℂ)) • (Qsol * Ts₀ * QS + QS * Ts₀ * Qsol) +
        (-Complex.I * (k : ℂ) ^ 2 * (bS₀ : ℂ)) • (QS * Ts₀ * QS)) r s := by
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hk_pos : 0 < k := hk
    have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_pos.ne'
    have hsqk_ne : (Real.sqrt k : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hk_pos).ne'
    let Ts_k := (Complex.I * (k : ℂ)) • Ts₀
    let Th_k := (Complex.I * (k : ℂ))⁻¹ • Th₀
    have hbL : ‖QL * Ts_k * QL‖⁻¹ = k⁻¹ * bL₀ := by
      dsimp [Ts_k, bL₀]
      rw [Matrix.mul_smul, Matrix.smul_mul, norm_smul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hk_pos.le, mul_inv]
    have hbH : ‖PH * Ts_k * PH‖⁻¹ = k⁻¹ * bH₀ := by
      dsimp [Ts_k, bH₀]
      rw [Matrix.mul_smul, Matrix.smul_mul, norm_smul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hk_pos.le, mul_inv]
    have hbS : ‖QS * Th_k * QS‖⁻¹ = k * bS₀ := by
      dsimp [Th_k, bS₀]
      rw [Matrix.mul_smul, Matrix.smul_mul, norm_smul, norm_inv, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_of_nonneg hk_pos.le, mul_inv, inv_inv]
    have hbS_nn : 0 ≤ ‖QS * Th_k * QS‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
    have hTh_k : Th_k = efieScalarPotential Smat ((Complex.I * (k : ℂ))⁻¹ • R₀) := by
      dsimp [Th_k, Th₀]; rw [efieScalarPotential_def, efieScalarPotential_def, Matrix.mul_smul,
        Matrix.smul_mul]
    have hiso := efieProjectorPrecond_mul_efieImpedance_mul_self hortho Ts_k
      ((Complex.I * (k : ℂ))⁻¹ • R₀) α hα ‖QL * Ts_k * QL‖⁻¹ hbS_nn ‖PH * Ts_k * PH‖⁻¹
    rw [← hTh_k] at hiso
    dsimp only
    rw [hiso, hbL, hbS, hbH]
    have hQ_split : efieProjectorPrecond Smat Lmat α hα (k⁻¹ * bL₀) (k * bS₀) (k⁻¹ * bH₀) =
        ((Real.sqrt k : ℂ)⁻¹) • Qsol +
          (Complex.I * (Real.sqrt k : ℂ) * (Real.sqrt bS₀ : ℂ)) • QS := by
      rw [efieProjectorPrecond_def]
      dsimp only [Qsol, QL, QS, PH]
      rw [Real.sqrt_mul (inv_nonneg.mpr hk_pos.le), Real.sqrt_mul (inv_nonneg.mpr hk_pos.le),
        Real.sqrt_mul hk_pos.le, Real.sqrt_inv, smul_add, smul_smul, smul_smul]
      push_cast
      rw [← mul_assoc Complex.I]
      abel
    rw [hQ_split]
    have hsq_k : (Real.sqrt k : ℂ) * (Real.sqrt k : ℂ) = (k : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hk_pos.le
    have hTh_part : -(((k * bS₀ : ℝ) : ℂ) • (QS * Th_k * QS)) =
        (Complex.I * (bS₀ : ℂ)) • (QS * Th₀ * QS) := by
      dsimp only [Th_k]
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← neg_smul]
      congr 1
      have hI : (Complex.I : ℂ)⁻¹ = -Complex.I := Complex.inv_I
      push_cast; rw [mul_inv, hI]; field_simp [hk_ne]
    have hTs_part : (((Real.sqrt k : ℂ)⁻¹ • Qsol +
          (Complex.I * (Real.sqrt k : ℂ) * (Real.sqrt bS₀ : ℂ)) • QS) * Ts_k *
        ((Real.sqrt k : ℂ)⁻¹ • Qsol +
          (Complex.I * (Real.sqrt k : ℂ) * (Real.sqrt bS₀ : ℂ)) • QS)) =
        Complex.I • (Qsol * Ts₀ * Qsol) +
          (-(k : ℂ) * (Real.sqrt bS₀ : ℂ)) • (Qsol * Ts₀ * QS + QS * Ts₀ * Qsol) +
          (-Complex.I * (k : ℂ) ^ 2 * (bS₀ : ℂ)) • (QS * Ts₀ * QS) := by
      dsimp only [Ts_k]
      have hc1 : (Real.sqrt k : ℂ)⁻¹ * Complex.I * (k : ℂ) * (Real.sqrt k : ℂ)⁻¹ = Complex.I := by
        rw [← hsq_k]; field_simp [hsqk_ne]
      have hc2 : (Real.sqrt k : ℂ)⁻¹ * Complex.I * (k : ℂ) * Complex.I *
          (Real.sqrt k : ℂ) * (Real.sqrt bS₀ : ℂ) =
          -(k : ℂ) * (Real.sqrt bS₀ : ℂ) := by
        have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
        calc (Real.sqrt k : ℂ)⁻¹ * Complex.I * (k : ℂ) * Complex.I *
              (Real.sqrt k : ℂ) * (Real.sqrt bS₀ : ℂ)
            = ((Real.sqrt k : ℂ)⁻¹ * (Real.sqrt k : ℂ)) * (Complex.I * Complex.I) *
                (k : ℂ) * (Real.sqrt bS₀ : ℂ) := by ring
          _ = -(k : ℂ) * (Real.sqrt bS₀ : ℂ) := by
                rw [inv_mul_cancel₀ hsqk_ne, hII]; ring
      have hc3 : Complex.I * (Real.sqrt k : ℂ) * (Real.sqrt bS₀ : ℂ) *
          Complex.I * (k : ℂ) * (Real.sqrt k : ℂ)⁻¹ =
          -(k : ℂ) * (Real.sqrt bS₀ : ℂ) := by
        rw [← hc2]; ring
      have hc4 : Complex.I * (Real.sqrt k : ℂ) * (Real.sqrt bS₀ : ℂ) *
          Complex.I * (k : ℂ) * Complex.I * (Real.sqrt k : ℂ) * (Real.sqrt bS₀ : ℂ) =
          -Complex.I * (k : ℂ) ^ 2 * (bS₀ : ℂ) := by
        have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
        have hsqb : (Real.sqrt bS₀ : ℂ) * (Real.sqrt bS₀ : ℂ) = (bS₀ : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt (inv_nonneg.mpr (norm_nonneg _))
        calc Complex.I * (Real.sqrt k : ℂ) * (Real.sqrt bS₀ : ℂ) *
              Complex.I * (k : ℂ) * Complex.I * (Real.sqrt k : ℂ) * (Real.sqrt bS₀ : ℂ)
            = (Complex.I * Complex.I) * Complex.I *
                ((Real.sqrt k : ℂ) * (Real.sqrt k : ℂ)) * (k : ℂ) *
                ((Real.sqrt bS₀ : ℂ) * (Real.sqrt bS₀ : ℂ)) := by ring
          _ = -Complex.I * (k : ℂ) ^ 2 * (bS₀ : ℂ) := by rw [hII, hsq_k, hsqb]; ring
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
        smul_smul, ← mul_assoc]
      rw [hc1, hc2, hc3, hc4]
      abel
    refine congrFun (congrFun ?_ r) s
    rw [sub_eq_add_neg, hTh_part, hTs_part]
    dsimp only [efieProjectorStaticLimit, bL₀, bS₀, bH₀, Qsol, QL, QS, PH, Th₀]
    abel
  refine Filter.Tendsto.congr' (hcongr.mono fun _ h ↦ h.symm) ?_
  have hk0 : Filter.Tendsto (fun k : ℝ ↦ (k : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  let L₀ : ℂ := efieProjectorStaticLimit Smat Lmat Ts₀ R₀ α hα r s
  change Filter.Tendsto
    (fun k : ℝ ↦ L₀ + (-(k : ℂ) * (Real.sqrt bS₀ : ℂ)) * (Qsol * Ts₀ * QS + QS * Ts₀ * Qsol) r s +
      (-Complex.I * (k : ℂ) ^ 2 * (bS₀ : ℂ)) * (QS * Ts₀ * QS) r s)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds L₀)
  have h1 : Filter.Tendsto
      (fun k : ℝ ↦ (-(k : ℂ) * (Real.sqrt bS₀ : ℂ)) * (Qsol * Ts₀ * QS + QS * Ts₀ * Qsol) r s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (hk0.neg.mul (tendsto_const_nhds (x := (Real.sqrt bS₀ : ℂ)))).mul
      (tendsto_const_nhds (x := (Qsol * Ts₀ * QS + QS * Ts₀ * Qsol) r s))
  have h2 : Filter.Tendsto
      (fun k : ℝ ↦ (-Complex.I * (k : ℂ) ^ 2 * (bS₀ : ℂ)) * (QS * Ts₀ * QS) r s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using ((((tendsto_const_nhds (x := Complex.I)).mul (hk0.pow 2)).mul
      (tendsto_const_nhds (x := (bS₀ : ℂ)))).mul
      (tendsto_const_nhds (x := (QS * Ts₀ * QS) r s))).neg
  simpa using ((tendsto_const_nhds (x := L₀)).add h1).add h2

/-- Joint non-vacuity witness on the genus-1 3D polyhedral Császár torus `torusMesh`
(`N_L = 7`, `N = 21`, `N_S = 14`, `χ = 0`, `2 N_H = 2`): verifies simultaneously that all three
assembled $L^2(\Gamma)$ Gram matrices are positive definite, the global harmonic $H_1$ subspace has
rank `2` (admitting a concrete non-zero harmonic current `h ≠ 0` with `Σᵀ h = 0` and `Λᵀ h = 0`),
the binary (`α = 2`) logarithmic sampling maps every positive eigenvalue of both normalized Loop and
Star operators to a strictly positive sampled eigenvalue, and the full Gram-normalized
`efieProjectorPrecond` system isolates the scalar potential and converges entrywise as `k → 0⁺`. -/
theorem torusMesh_joint_helmholtz_filter_precond_witness :
    let G := rwgGramMatrix torusMesh
    let Gp := patchGramMatrix torusMesh
    let Glam := pyramidGramMatrix torusMesh
    let S_tilde := primalNormStar G torusMesh.starMatrix Gp
    let L_tilde := primalNormLoop G torusMesh.loopMatrix Glam
    G.PosDef ∧ Gp.PosDef ∧ Glam.PosDef ∧
      (harmonicProjector torusMesh.starMatrix torusMesh.loopMatrix).rank = 2 ∧
      (∃ h : Fin 21 → ℝ, h ≠ 0 ∧ torusMesh.starMatrixᵀ *ᵥ h = 0 ∧
        torusMesh.loopMatrixᵀ *ᵥ h = 0) ∧
      (∀ i : Fin 14, 0 < gramEigenvalues S_tilde i →
        0 < logSampledEigenvalues S_tilde 2 (by decide) i) ∧
      (∀ i : Fin 7, 0 < gramEigenvalues L_tilde i →
        0 < logSampledEigenvalues L_tilde 2 (by decide) i) ∧
      (∀ (Ts₀ : Matrix (Fin 21) (Fin 21) ℂ) (R₀ : Matrix (Fin 14) (Fin 14) ℂ) (r s : Fin 21),
        let QL := (filteredProjectorPrecond L_tilde 2 (by decide) (1 / 4)).map Complex.ofReal
        let QS := (filteredProjectorPrecond S_tilde 2 (by decide) (-1 / 4)).map Complex.ofReal
        let PH := (harmonicProjector S_tilde L_tilde).map Complex.ofReal
        let Th₀ := efieScalarPotential S_tilde R₀
        Filter.Tendsto
          (fun k : ℝ ↦
            let Ts_k := (Complex.I * (k : ℂ)) • Ts₀
            let Th_k := (Complex.I * (k : ℂ))⁻¹ • Th₀
            let Q := efieProjectorPrecond S_tilde L_tilde 2 (by decide)
              ‖QL * Ts_k * QL‖⁻¹ ‖QS * Th_k * QS‖⁻¹ ‖PH * Ts_k * PH‖⁻¹
            (Q * efieImpedance Ts_k Th_k * Q) r s)
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (efieProjectorStaticLimit S_tilde L_tilde Ts₀ R₀ 2 (by decide) r s))) := by
  intro G Gp Glam S_tilde L_tilde
  have hG : G.PosDef := rwgGramMatrix_posDef torusMesh
  have hGp : Gp.PosDef := patchGramMatrix_posDef torusMesh
  have hGlam : Glam.PosDef := pyramidGramMatrix_posDef torusMesh
  have htorus := rank_harmonicProjector_torusMesh
  have hPH_ne : harmonicProjector torusMesh.starMatrix torusMesh.loopMatrix ≠ 0 := by
    intro h0
    have hr := congrArg Matrix.rank h0
    rw [htorus.2.2, Matrix.rank_zero] at hr
    omega
  have hex_h : ∃ h : Fin 21 → ℝ, h ≠ 0 ∧ torusMesh.starMatrixᵀ *ᵥ h = 0 ∧
      torusMesh.loopMatrixᵀ *ᵥ h = 0 := by
    have hex_col : ∃ j : Fin 21,
        harmonicProjector torusMesh.starMatrix torusMesh.loopMatrix *ᵥ Pi.single j 1 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hPH_ne
      ext i j
      have hij := congrFun (hall j) i
      simpa [Matrix.mulVec_single] using hij
    obtain ⟨j, hj⟩ := hex_col
    refine ⟨harmonicProjector torusMesh.starMatrix torusMesh.loopMatrix *ᵥ Pi.single j 1, hj,
      ?_, ?_⟩
    · rw [Matrix.mulVec_mulVec,
        star_transpose_mul_harmonicProjector_of_ortho torusMesh.starMatrix_transpose_mul_loopMatrix,
        Matrix.zero_mulVec]
    · rw [Matrix.mulVec_mulVec,
        loop_transpose_mul_harmonicProjector_of_ortho torusMesh.starMatrix_transpose_mul_loopMatrix,
        Matrix.zero_mulVec]
  have hS_rank : S_tilde.rank = 13 := by
    dsimp [S_tilde]; rw [rank_primalNormStar hG _ hGp, htorus.2.1]
  have hL_rank : L_tilde.rank = 6 := by
    dsimp [L_tilde]; rw [rank_primalNormLoop hG _ hGlam, htorus.1]
  have hortho_norm : S_tildeᵀ * L_tilde = 0 := by
    rw [← Matrix.transpose_zero,
      ← primalNormLoop_transpose_mul_primalNormStar hG
          torusMesh.starMatrix_transpose_mul_loopMatrix Gp Glam,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  exact ⟨hG, hGp, hGlam, htorus.2.2, hex_h,
    fun i hi ↦ logSampledEigenvalues_pos_of_rank_ge_pred S_tilde (by omega) hi,
    fun i hi ↦ logSampledEigenvalues_pos_of_rank_ge_pred L_tilde (by omega) hi,
    fun Ts₀ R₀ r s ↦ tendsto_efieProjectorPrecond_lowFreq hortho_norm Ts₀ R₀ 2 (by decide) r s⟩

end LowFrequencyAndTorusWitness

end Papers.arxiv_2211_07704
