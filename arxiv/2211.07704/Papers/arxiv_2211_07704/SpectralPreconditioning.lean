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

public import Papers.arxiv_2211_07704.SVDConditioning

/-!
# Section VI Spectral Preconditioning Condition-Number Bounds

This module formalizes the Section VI.A and Section VI.B spectral condition-number reductions of
`arXiv:2211.07704v1` (`\label{sec:EFIE_application}`, `LapFiltersTAP.tex`, lines 1108–1265) in
Lean with standard axioms:

1. **Fractional $1/4$-power Laplacian and unitary reductions**: `gramRpow`,
   `gramRpow_quarter_conj_eq` (line 1108), `stdStarPrecondOp`, `pseudoCond_conj_stdStarPrecondOp`
   (`\label{eq:standard_laplacian_precond_Th}`, lines 1116–1119), `stdLoopPrecondOp`, and
   `pseudoCond_conj_stdLoopPrecondOp` (line 1174).
2. **Section VI.A staircase and filtered-basis condition-number bounds**: `logStarPrecondOp`,
   `pseudoCond_logStarPrecondOp_le`,
   `pseudoCond_filteredBasisPrecond_Th_le`, and
   `pseudoCond_filteredBasisPrecond_Ts_le` (line 1179).
3. **Section VI.B quasi-Helmholtz filter condition-number bounds**:
   `pseudoCond_filteredProjectorPrecond_Th_le` and
   `pseudoCond_filteredProjectorPrecond_Ts_le`.

## Main declarations

- `Papers.arxiv_2211_07704.gramRpow`, `Papers.arxiv_2211_07704.gramRpow_quarter_conj_eq`,
  `Papers.arxiv_2211_07704.stdStarPrecondOp`, `Papers.arxiv_2211_07704.logStarPrecondOp`,
  `Papers.arxiv_2211_07704.stdLoopPrecondOp`.
- `Papers.arxiv_2211_07704.pseudoCond_logStarPrecondOp_le`,
  `Papers.arxiv_2211_07704.pseudoCond_filteredBasisPrecond_Th_le`,
  `Papers.arxiv_2211_07704.pseudoCond_filteredBasisPrecond_Ts_le`,
  `Papers.arxiv_2211_07704.pseudoCond_filteredProjectorPrecond_Th_le`,
  `Papers.arxiv_2211_07704.pseudoCond_filteredProjectorPrecond_Ts_le`.

## Source correspondence

- Section VI.A (`LapFiltersTAP.tex`, lines 1108–1195): `gramRpow_quarter_conj_eq`,
  `pseudoCond_conj_stdStarPrecondOp`, `pseudoCond_logStarPrecondOp_le`,
  `pseudoCond_filteredBasisPrecond_Th_le`, `pseudoCond_filteredBasisPrecond_Ts_le`.
- Section VI.B (`LapFiltersTAP.tex`, lines 1248–1266): `pseudoCond_filteredProjectorPrecond_Th_le`,
  `pseudoCond_filteredProjectorPrecond_Ts_le`.

## Formalization Notes

None beyond those recorded in `Papers.arxiv_2211_07704.Preconditioning`.
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace Papers.arxiv_2211_07704

/-! ### Section VI.A & VI.B spectral preconditioning bounds -/

section SpectralPreconditioningBounds

variable {N N_S N_L : ℕ}

private lemma map_ofReal_transpose' {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (A.map Complex.ofReal)ᵀ = Aᵀ.map Complex.ofReal := by ext i j; rfl

private lemma map_ofReal_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (A.map Complex.ofReal)ᴴ = Aᵀ.map Complex.ofReal := by
  ext i j; simp [Matrix.conjTranspose_apply]

private lemma map_ofReal_mul' {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

private lemma map_ofReal_one' {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal = 1 := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private lemma map_ofReal_diagonal' {n : ℕ} (d : Fin n → ℝ) :
    (Matrix.diagonal d).map Complex.ofReal = Matrix.diagonal fun i ↦ (d i : ℂ) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma gramEigenUnitary_complex_unitary {N_x : ℕ} (X : Matrix (Fin N) (Fin N_x) ℝ) :
    let Vc : Matrix (Fin N_x) (Fin N_x) ℂ := (gramEigenUnitary X).map Complex.ofReal
    Vcᴴ * Vc = 1 ∧ Vc * Vcᴴ = 1 := by
  intro Vc
  have h1 := congrArg (Matrix.map · Complex.ofReal) (gramEigenUnitary_transpose_mul_self X)
  have h2 := congrArg (Matrix.map · Complex.ofReal) (gramEigenUnitary_mul_transpose_self X)
  rw [map_ofReal_mul', ← map_ofReal_conjTranspose, map_ofReal_one'] at h1 h2
  exact ⟨h1, h2⟩

/-- Fractional pseudoinverse power `(Xᵀ * X)^p := V_X * diag(pseudoRpow λ_X p) * V_Xᵀ`. -/
noncomputable def gramRpow {N_x : ℕ} (X : Matrix (Fin N) (Fin N_x) ℝ) (p : ℝ) :
    Matrix (Fin N_x) (Fin N_x) ℝ :=
  gramEigenUnitary X * Matrix.diagonal (fun i ↦ pseudoRpow (gramEigenvalues X i) p) *
    (gramEigenUnitary X)ᵀ

/-- Section VI.A fractional $1/4$-power Laplacian identity (`LapFiltersTAP.tex`, line 1108):
`(Xᵀ * X)^{1/4} * R * (Xᵀ * X)^{1/4} = V_X * D_X^{1/4} * V_Xᵀ * R * V_X * D_X^{1/4} * V_Xᵀ`. -/
theorem gramRpow_quarter_conj_eq {N_x : ℕ} (X : Matrix (Fin N) (Fin N_x) ℝ)
    (R : Matrix (Fin N_x) (Fin N_x) ℂ) :
    let Vc : Matrix (Fin N_x) (Fin N_x) ℂ := (gramEigenUnitary X).map Complex.ofReal
    let D14 : Matrix (Fin N_x) (Fin N_x) ℂ :=
      Matrix.diagonal fun i ↦ (pseudoRpow (gramEigenvalues X i) (1 / 4) : ℂ)
    (gramRpow X (1 / 4)).map Complex.ofReal * R * (gramRpow X (1 / 4)).map Complex.ofReal =
      Vc * D14 * Vcᵀ * R * Vc * D14 * Vcᵀ := by
  intro Vc D14
  dsimp [gramRpow]
  rw [map_ofReal_mul', map_ofReal_mul', map_ofReal_diagonal', ← map_ofReal_transpose']
  simp only [Vc, D14, Matrix.mul_assoc]

/-- Standard Laplacian-preconditioned Star scalar-potential operator (`LapFiltersTAP.tex`,
lines 1117–1119):
`M_std^Σ := D_Σ^{1/4} * V_Σᵀ * (Σᵀ * Σ)⁺ * Σᵀ * T_h * Σ * (Σᵀ * Σ)⁺ * V_Σ * D_Σ^{1/4}`. -/
noncomputable def stdStarPrecondOp (Smat : Matrix (Fin N) (Fin N_S) ℝ)
    (Th : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N_S) (Fin N_S) ℂ :=
  let D14 : Matrix (Fin N_S) (Fin N_S) ℂ :=
    Matrix.diagonal fun i ↦ (pseudoRpow (gramEigenvalues Smat i) (1 / 4) : ℂ)
  let V : Matrix (Fin N_S) (Fin N_S) ℂ := (gramEigenUnitary Smat).map Complex.ofReal
  let K : Matrix (Fin N_S) (Fin N) ℂ := ((Smatᵀ * Smat).pinv * Smatᵀ).map Complex.ofReal
  D14 * Vᵀ * K * Th * Kᵀ * V * D14

/-- Unitary conjugation invariance of the standard Laplacian-preconditioned scalar potential
(`LapFiltersTAP.tex`, lines 1116–1119). -/
theorem pseudoCond_conj_stdStarPrecondOp (Smat : Matrix (Fin N) (Fin N_S) ℝ)
    (Th : Matrix (Fin N) (Fin N) ℂ) :
    let Vc : Matrix (Fin N_S) (Fin N_S) ℂ := (gramEigenUnitary Smat).map Complex.ofReal
    pseudoCond (Vc * stdStarPrecondOp Smat Th * Vcᵀ) = pseudoCond (stdStarPrecondOp Smat Th) := by
  intro Vc
  obtain ⟨h1, _⟩ := gramEigenUnitary_complex_unitary Smat
  have htr : Vcᵀ = Vcᴴ := by
    dsimp [Vc]; rw [map_ofReal_transpose', map_ofReal_conjTranspose]
  rw [htr]
  exact pseudoCond_isometry_conj h1 _ (by simpa [Matrix.conjTranspose_conjTranspose] using h1)

/-- Logarithmically sampled Laplacian-preconditioned Star scalar-potential operator
(`LapFiltersTAP.tex`, lines 1137–1142). -/
noncomputable def logStarPrecondOp (Smat : Matrix (Fin N) (Fin N_S) ℝ)
    (Th : Matrix (Fin N) (Fin N) ℂ) (α : ℕ) (hα : 1 < α) : Matrix (Fin N_S) (Fin N_S) ℂ :=
  let D14a : Matrix (Fin N_S) (Fin N_S) ℂ :=
    Matrix.diagonal fun i ↦ (pseudoRpow (logSampledEigenvalues Smat α hα i) (1 / 4) : ℂ)
  let V : Matrix (Fin N_S) (Fin N_S) ℂ := (gramEigenUnitary Smat).map Complex.ofReal
  let K : Matrix (Fin N_S) (Fin N) ℂ := ((Smatᵀ * Smat).pinv * Smatᵀ).map Complex.ofReal
  D14a * Vᵀ * K * Th * Kᵀ * V * D14a

private lemma stdStarPrecondOp_efieScalarPotential (Smat : Matrix (Fin N) (Fin N_S) ℝ)
    (R : Matrix (Fin N_S) (Fin N_S) ℂ) :
    let D14 : Matrix (Fin N_S) (Fin N_S) ℂ :=
      Matrix.diagonal fun i ↦ (pseudoRpow (gramEigenvalues Smat i) (1 / 4) : ℂ)
    let Vc : Matrix (Fin N_S) (Fin N_S) ℂ := (gramEigenUnitary Smat).map Complex.ofReal
    stdStarPrecondOp Smat (efieScalarPotential Smat R) = D14 * Vcᴴ * R * Vc * D14 := by
  intro D14 Vc
  have hcomp := efieScalarPotential_pinv_compression Smat R
  let P_real := (Smatᵀ * Smat).pinv * (Smatᵀ * Smat)
  have hKT : (((Smatᵀ * Smat).pinv * Smatᵀ).map Complex.ofReal)ᵀ =
      (Smat * (Smatᵀ * Smat).pinv).map Complex.ofReal := by
    have hpinvT : (Smatᵀ * Smat).pinvᵀ = (Smatᵀ * Smat).pinv := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.pinv_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    rw [map_ofReal_transpose', Matrix.transpose_mul, Matrix.transpose_transpose, hpinvT]
  have hPV : P_real * gramEigenUnitary Smat =
      gramEigenUnitary Smat * Matrix.diagonal
        (fun i ↦ if gramEigenvalues Smat i = 0 then 0 else 1) := by
    dsimp [P_real]
    rw [pinv_gram_eq_spectral Smat, gram_eq_spectral Smat]
    calc (gramEigenUnitary Smat * Matrix.diagonal (fun i ↦ (gramEigenvalues Smat i)⁻¹) *
            (gramEigenUnitary Smat)ᵀ) *
          (gramEigenUnitary Smat * Matrix.diagonal (gramEigenvalues Smat) *
            (gramEigenUnitary Smat)ᵀ) * gramEigenUnitary Smat
        = gramEigenUnitary Smat * Matrix.diagonal (fun i ↦ (gramEigenvalues Smat i)⁻¹) *
            ((gramEigenUnitary Smat)ᵀ * gramEigenUnitary Smat) *
            Matrix.diagonal (gramEigenvalues Smat) *
            ((gramEigenUnitary Smat)ᵀ * gramEigenUnitary Smat) := by simp only [Matrix.mul_assoc]
      _ = gramEigenUnitary Smat *
            (Matrix.diagonal (fun i ↦ (gramEigenvalues Smat i)⁻¹) *
              Matrix.diagonal (gramEigenvalues Smat)) := by
            rw [gramEigenUnitary_transpose_mul_self, Matrix.mul_one, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = _ := by
            rw [Matrix.diagonal_mul_diagonal]
            exact congrArg (gramEigenUnitary Smat * Matrix.diagonal ·) (funext fun i ↦ by
              by_cases hi : gramEigenvalues Smat i = 0 <;> simp [hi])
  have hPVc : P_real.map Complex.ofReal * Vc =
      Vc * Matrix.diagonal (fun i ↦ if gramEigenvalues Smat i = 0 then (0 : ℂ) else 1) := by
    have h := congrArg (Matrix.map · Complex.ofReal) hPV
    rw [map_ofReal_mul' P_real, map_ofReal_mul' (gramEigenUnitary Smat),
      map_ofReal_diagonal'] at h
    exact h.trans (congrArg (Vc * Matrix.diagonal ·) (funext fun i ↦ by split_ifs <;> simp))
  have hVcP : Vcᴴ * P_real.map Complex.ofReal =
      Matrix.diagonal (fun i ↦ if gramEigenvalues Smat i = 0 then (0 : ℂ) else 1) * Vcᴴ := by
    have hPsym : (P_real.map Complex.ofReal)ᴴ = P_real.map Complex.ofReal := by
      rw [map_ofReal_conjTranspose]
      dsimp [P_real]
      have hcomm : (Smatᵀ * Smat).pinv * (Smatᵀ * Smat) =
          (Smatᵀ * Smat) * (Smatᵀ * Smat).pinv := by
        rcases Matrix.isMoorePenroseInverse_pinv (Smatᵀ * Smat) with ⟨_, _, h3, _⟩
        have hs1 : (Smatᵀ * Smat)ᵀ = Smatᵀ * Smat := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        have hs2 : (Smatᵀ * Smat).pinvᵀ = (Smatᵀ * Smat).pinv := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.pinv_conjTranspose,
            Matrix.conjTranspose_eq_transpose_of_trivial, hs1]
        have h3' : ((Smatᵀ * Smat) * (Smatᵀ * Smat).pinv)ᵀ =
            (Smatᵀ * Smat) * (Smatᵀ * Smat).pinv := by
          simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h3
        calc (Smatᵀ * Smat).pinv * (Smatᵀ * Smat)
            = ((Smatᵀ * Smat) * (Smatᵀ * Smat).pinv)ᵀ := by rw [Matrix.transpose_mul, hs1, hs2]
          _ = (Smatᵀ * Smat) * (Smatᵀ * Smat).pinv := h3'
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      have hs2 : (Smatᵀ * Smat).pinvᵀ = (Smatᵀ * Smat).pinv := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.pinv_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
          Matrix.transpose_transpose]
      rw [hs2, ← hcomm]
    have h := congrArg Matrix.conjTranspose hPVc
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPsym] at h
    refine h.trans ?_
    congr 1; ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
      split_ifs <;> simp
    · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
  have hD14_mask : D14 * Matrix.diagonal
      (fun i ↦ if gramEigenvalues Smat i = 0 then (0 : ℂ) else 1) = D14 := by
    dsimp [D14]; rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i ↦ by
      by_cases hi : gramEigenvalues Smat i = 0 <;> simp [hi])
  have hmask_D14 : Matrix.diagonal
      (fun i ↦ if gramEigenvalues Smat i = 0 then (0 : ℂ) else 1) * D14 = D14 := by
    dsimp [D14]; rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i ↦ by
      by_cases hi : gramEigenvalues Smat i = 0 <;> simp [hi])
  have hVT : Vcᵀ = Vcᴴ := by dsimp [Vc]; rw [map_ofReal_transpose', map_ofReal_conjTranspose]
  dsimp [stdStarPrecondOp]
  rw [hKT, hVT]
  calc D14 * Vcᴴ * ((Smatᵀ * Smat).pinv * Smatᵀ).map Complex.ofReal *
          efieScalarPotential Smat R *
          (Smat * (Smatᵀ * Smat).pinv).map Complex.ofReal * Vc * D14
      = D14 * Vcᴴ * (((Smatᵀ * Smat).pinv * Smatᵀ).map Complex.ofReal *
          efieScalarPotential Smat R *
          (Smat * (Smatᵀ * Smat).pinv).map Complex.ofReal) * Vc * D14 := by
          simp only [Matrix.mul_assoc]
    _ = D14 * (Vcᴴ * P_real.map Complex.ofReal) * R *
          (P_real.map Complex.ofReal * Vc) * D14 := by
          rw [hcomp]; simp only [P_real, Matrix.mul_assoc]
    _ = (D14 * Matrix.diagonal (fun i ↦ if gramEigenvalues Smat i = 0 then (0 : ℂ) else 1)) *
          Vcᴴ * R * Vc *
          (Matrix.diagonal (fun i ↦ if gramEigenvalues Smat i = 0 then (0 : ℂ) else 1) * D14) := by
          rw [hVcP, hPVc]; simp only [Matrix.mul_assoc]
    _ = D14 * Vcᴴ * R * Vc * D14 := by rw [hD14_mask, hmask_D14]

/-- Section VI.A logarithmic staircase condition-number bound (`LapFiltersTAP.tex`, lines
1137–1142): when `T_h = efieScalarPotential Σ R` for a coercive/non-vanishing patch
operator `R` and adjacent logarithmic blocks satisfy `λ_i ≤ β * λ_{f(i)}` (`1 ≤ β`),
`pseudoCond (logStarPrecondOp Σ T_h α hα) ≤ √β * pseudoCond (stdStarPrecondOp Σ T_h)` and
conjugating by `V_Σ` preserves `pseudoCond`. -/
theorem pseudoCond_logStarPrecondOp_le (Smat : Matrix (Fin N) (Fin N_S) ℝ)
    {R : Matrix (Fin N_S) (Fin N_S) ℂ}
    (hR : ∀ w : Fin N_S → ℂ, w ≠ 0 → star w ⬝ᵥ (R *ᵥ w) ≠ 0)
    (α : ℕ) (hα : 1 < α) {β : ℝ} (hβ : 1 ≤ β)
    (hratio : ∀ i : Fin N_S, 0 < gramEigenvalues Smat i →
      0 < logSampledEigenvalues Smat α hα i ∧
        gramEigenvalues Smat i ≤ β * logSampledEigenvalues Smat α hα i) :
    let Th := efieScalarPotential Smat R
    let Vc : Matrix (Fin N_S) (Fin N_S) ℂ := (gramEigenUnitary Smat).map Complex.ofReal
    pseudoCond (logStarPrecondOp Smat Th α hα) ≤
        Real.sqrt β * pseudoCond (stdStarPrecondOp Smat Th) ∧
      pseudoCond (Vc * logStarPrecondOp Smat Th α hα * Vcᵀ) =
        pseudoCond (logStarPrecondOp Smat Th α hα) := by
  intro Th Vc
  obtain ⟨hV1, _⟩ := gramEigenUnitary_complex_unitary Smat
  have hVT : Vcᵀ = Vcᴴ := by dsimp [Vc]; rw [map_ofReal_transpose', map_ofReal_conjTranspose]
  have hconj : pseudoCond (Vc * logStarPrecondOp Smat Th α hα * Vcᵀ) =
      pseudoCond (logStarPrecondOp Smat Th α hα) := by
    rw [hVT]
    exact pseudoCond_isometry_conj hV1 _ (by simpa [Matrix.conjTranspose_conjTranspose] using hV1)
  refine ⟨?_, hconj⟩
  let δ : Fin N_S → ℝ := fun i ↦
    if h : 0 < gramEigenvalues Smat i then
      (logSampledEigenvalues Smat α hα i / gramEigenvalues Smat i) ^ (1 / 4 : ℝ)
    else 1
  let Δ : Matrix (Fin N_S) (Fin N_S) ℂ := Matrix.diagonal fun i ↦ (δ i : ℂ)
  have hscale : logStarPrecondOp Smat Th α hα = Δ * stdStarPrecondOp Smat Th * Δ := by
    have hdiag_mul : Matrix.diagonal (fun i ↦
        (pseudoRpow (logSampledEigenvalues Smat α hα i) (1 / 4) : ℂ)) =
        Δ * Matrix.diagonal (fun i ↦ (pseudoRpow (gramEigenvalues Smat i) (1 / 4) : ℂ)) := by
      dsimp [Δ]; rw [Matrix.diagonal_mul_diagonal]
      refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
      rw [← Complex.ofReal_mul]
      congr 1
      by_cases hi : 0 < gramEigenvalues Smat i
      · obtain ⟨hlog_pos, _⟩ := hratio i hi
        simp only [δ, dite_eq_left hi, pseudoRpow_of_pos hi, pseudoRpow_of_pos hlog_pos]
        rw [Real.div_rpow hlog_pos.le hi.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hi _).ne']
      · have hi0 : gramEigenvalues Smat i = 0 :=
          le_antisymm (not_lt.mp hi) (gramEigenvalues_nonneg Smat i)
        have hlog0 : logSampledEigenvalues Smat α hα i = 0 := by
          have hle := logSampledEigenvalues_le Smat α hα i
          have hnn := gramEigenvalues_nonneg Smat (logSampleIndex α hα i)
          rw [logSampledEigenvalues_def] at hle ⊢
          linarith
        simp [hi0, hlog0]
    have hcomm_D :
        Δ * Matrix.diagonal (fun i ↦ (pseudoRpow (gramEigenvalues Smat i) (1 / 4) : ℂ)) =
        Matrix.diagonal (fun i ↦ (pseudoRpow (gramEigenvalues Smat i) (1 / 4) : ℂ)) * Δ := by
      dsimp [Δ]; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      exact congrArg Matrix.diagonal (funext fun i ↦ mul_comm _ _)
    dsimp only [logStarPrecondOp, stdStarPrecondOp]
    rw [hdiag_mul]
    conv_lhs => rhs; rw [hcomm_D]
    simp only [Matrix.mul_assoc]
  have hM_form := stdStarPrecondOp_efieScalarPotential Smat R
  obtain ⟨hMMp, hMpM⟩ := mul_pinv_eq_diagonal_of_nonvanishing_quadForm hR hV1
    (fun i ↦ pseudoRpow (gramEigenvalues Smat i) (1 / 4))
  rw [← hM_form] at hMMp hMpM
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  let c₁ : ℝ := β ^ (-(1 / 4 : ℝ))
  have hc₁_pos : 0 < c₁ := Real.rpow_pos_of_pos hβ_pos _
  have hlo : ∀ i : Fin N_S, c₁ ≤ δ i := fun i ↦ by
    dsimp [δ, c₁]
    split_ifs with hi
    · obtain ⟨hlog_pos, hle_β⟩ := hratio i hi
      have hinv : β⁻¹ ≤ logSampledEigenvalues Smat α hα i / gramEigenvalues Smat i := by
        rw [le_div_iff₀ hi]
        calc β⁻¹ * gramEigenvalues Smat i
            ≤ β⁻¹ * (β * logSampledEigenvalues Smat α hα i) :=
              mul_le_mul_of_nonneg_left hle_β (inv_nonneg.mpr hβ_pos.le)
          _ = β⁻¹ * β * logSampledEigenvalues Smat α hα i := (mul_assoc _ _ _).symm
          _ = logSampledEigenvalues Smat α hα i := by rw [inv_mul_cancel₀ hβ_pos.ne', one_mul]
      calc β ^ (-(1 / 4 : ℝ))
          = (β⁻¹) ^ (1 / 4 : ℝ) := by rw [Real.inv_rpow hβ_pos.le, Real.rpow_neg hβ_pos.le]
        _ ≤ _ := Real.rpow_le_rpow (inv_nonneg.mpr hβ_pos.le) hinv (by norm_num)
    · calc β ^ (-(1 / 4 : ℝ)) ≤ β ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hβ (by norm_num)
        _ = 1 := Real.rpow_zero β
  have hhi : ∀ i : Fin N_S, δ i ≤ 1 := fun i ↦ by
    dsimp [δ]
    split_ifs with hi
    · obtain ⟨hlog_pos, _⟩ := hratio i hi
      have hdiv_le : logSampledEigenvalues Smat α hα i / gramEigenvalues Smat i ≤ 1 :=
        (div_le_one hi).mpr (logSampledEigenvalues_le Smat α hα i)
      calc (logSampledEigenvalues Smat α hα i / gramEigenvalues Smat i) ^ (1 / 4 : ℝ)
          ≤ (1 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (div_nonneg hlog_pos.le hi.le) hdiv_le
            (by norm_num)
        _ = 1 := Real.one_rpow _
    · exact le_rfl
  have hbound := pseudoCond_diagonal_conj_le (stdStarPrecondOp Smat Th)
    ⟨_, hMMp⟩ ⟨_, hMpM⟩ hc₁_pos hlo hhi
  rw [hscale]
  have hratio_sq : (1 / c₁) ^ 2 = Real.sqrt β := by
    dsimp [c₁]
    rw [one_div, ← Real.rpow_neg hβ_pos.le, neg_neg, ← Real.rpow_natCast,
      ← Real.rpow_mul hβ_pos.le, Real.sqrt_eq_rpow]
    congr 1; norm_num
  rwa [hratio_sq] at hbound

/-- Section VI.A filtered-basis scalar-potential condition-number bound (`\label{eq:precond_LS_Th}`,
line 1164): `pseudoCond (Σ_{p, α}ᵀ * T_h * Σ_{p, α}) ≤ β ^ (3 / 2) * pseudoCond (M_std^Σ)`. -/
theorem pseudoCond_filteredBasisPrecond_Th_le (Smat : Matrix (Fin N) (Fin N_S) ℝ)
    {R : Matrix (Fin N_S) (Fin N_S) ℂ}
    (hR : ∀ w : Fin N_S → ℂ, w ≠ 0 → star w ⬝ᵥ (R *ᵥ w) ≠ 0)
    (α : ℕ) (hα : 1 < α) {β : ℝ} (hβ : 1 ≤ β)
    (hratio : ∀ i : Fin N_S, 0 < gramEigenvalues Smat i →
      0 < logSampledEigenvalues Smat α hα i ∧
        gramEigenvalues Smat i ≤ β * logSampledEigenvalues Smat α hα i) :
    let Th := efieScalarPotential Smat R
    let Sp := (filteredBasisPrecond Smat α hα (-3 / 4)).map Complex.ofReal
    pseudoCond (Spᵀ * Th * Sp) ≤ β ^ ((3 : ℝ) / 2) * pseudoCond (stdStarPrecondOp Smat Th) := by
  intro Th Sp
  let Vc : Matrix (Fin N_S) (Fin N_S) ℂ := (gramEigenUnitary Smat).map Complex.ofReal
  obtain ⟨hV1, _⟩ := gramEigenUnitary_complex_unitary Smat
  let δ : Fin N_S → ℝ := fun i ↦
    if h : 0 < gramEigenvalues Smat i then
      (gramEigenvalues Smat i / logSampledEigenvalues Smat α hα i) ^ (3 / 4 : ℝ)
    else 1
  let Δ : Matrix (Fin N_S) (Fin N_S) ℂ := Matrix.diagonal fun i ↦ (δ i : ℂ)
  have hSp_real : filteredBasisPrecond Smat α hα (-3 / 4) =
      Smat * (Smatᵀ * Smat).pinv *
        (gramEigenUnitary Smat *
          Matrix.diagonal (fun i ↦ δ i * pseudoRpow (gramEigenvalues Smat i) (1 / 4)) *
          (gramEigenUnitary Smat)ᵀ) := by
    rw [filteredBasisPrecond_eq_spectral]
    have hmid : (Smatᵀ * Smat) *
        (gramEigenUnitary Smat *
          Matrix.diagonal (fun i ↦ pseudoRpow (logSampledEigenvalues Smat α hα i) (-3 / 4)) *
          (gramEigenUnitary Smat)ᵀ) =
        gramEigenUnitary Smat *
          Matrix.diagonal (fun i ↦ δ i * pseudoRpow (gramEigenvalues Smat i) (1 / 4)) *
          (gramEigenUnitary Smat)ᵀ := by
      rw [gram_eq_spectral Smat]
      calc (gramEigenUnitary Smat * Matrix.diagonal (gramEigenvalues Smat) *
              (gramEigenUnitary Smat)ᵀ) *
            (gramEigenUnitary Smat *
              Matrix.diagonal (fun i ↦ pseudoRpow (logSampledEigenvalues Smat α hα i) (-3 / 4)) *
              (gramEigenUnitary Smat)ᵀ)
          = gramEigenUnitary Smat * Matrix.diagonal (gramEigenvalues Smat) *
              ((gramEigenUnitary Smat)ᵀ * gramEigenUnitary Smat) *
              Matrix.diagonal (fun i ↦ pseudoRpow (logSampledEigenvalues Smat α hα i) (-3 / 4)) *
              (gramEigenUnitary Smat)ᵀ := by simp only [Matrix.mul_assoc]
        _ = gramEigenUnitary Smat *
              (Matrix.diagonal (gramEigenvalues Smat) *
                Matrix.diagonal (fun i ↦
                  pseudoRpow (logSampledEigenvalues Smat α hα i) (-3 / 4))) *
              (gramEigenUnitary Smat)ᵀ := by
              rw [gramEigenUnitary_transpose_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by
              rw [Matrix.diagonal_mul_diagonal]
              refine congrArg (fun f ↦ gramEigenUnitary Smat * Matrix.diagonal f *
                (gramEigenUnitary Smat)ᵀ) (funext fun i ↦ ?_)
              by_cases hi : 0 < gramEigenvalues Smat i
              · obtain ⟨hlog_pos, _⟩ := hratio i hi
                simp only [δ, dite_eq_left hi, pseudoRpow_of_pos hi, pseudoRpow_of_pos hlog_pos]
                have hg : gramEigenvalues Smat i ^ (3 / 4 : ℝ) *
                    gramEigenvalues Smat i ^ (1 / 4 : ℝ) = gramEigenvalues Smat i := by
                  rw [← Real.rpow_add hi, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num,
                    Real.rpow_one]
                have hl : (logSampledEigenvalues Smat α hα i ^ (3 / 4 : ℝ))⁻¹ =
                    logSampledEigenvalues Smat α hα i ^ (-3 / 4 : ℝ) := by
                  rw [← Real.rpow_neg hlog_pos.le, show -(3 / 4 : ℝ) = -3 / 4 by ring]
                calc gramEigenvalues Smat i *
                        logSampledEigenvalues Smat α hα i ^ (-3 / 4 : ℝ)
                    = (gramEigenvalues Smat i ^ (3 / 4 : ℝ) *
                        gramEigenvalues Smat i ^ (1 / 4 : ℝ)) *
                        (logSampledEigenvalues Smat α hα i ^ (3 / 4 : ℝ))⁻¹ := by rw [hg, hl]
                  _ = (gramEigenvalues Smat i ^ (3 / 4 : ℝ) /
                        logSampledEigenvalues Smat α hα i ^ (3 / 4 : ℝ)) *
                        gramEigenvalues Smat i ^ (1 / 4 : ℝ) := by rw [div_eq_mul_inv]; ring
                  _ = (gramEigenvalues Smat i /
                        logSampledEigenvalues Smat α hα i) ^ (3 / 4 : ℝ) *
                        gramEigenvalues Smat i ^ (1 / 4 : ℝ) := by
                        rw [Real.div_rpow hi.le hlog_pos.le]
              · have hi0 : gramEigenvalues Smat i = 0 :=
                  le_antisymm (not_lt.mp hi) (gramEigenvalues_nonneg Smat i)
                simp [hi0]
    calc Smat * (Smatᵀ * Smat).pinv * (Smatᵀ * Smat) *
            (gramEigenUnitary Smat *
              Matrix.diagonal (fun i ↦ pseudoRpow (logSampledEigenvalues Smat α hα i) (-3 / 4)) *
              (gramEigenUnitary Smat)ᵀ)
        = (Smat * (Smatᵀ * Smat).pinv) * ((Smatᵀ * Smat) *
            (gramEigenUnitary Smat *
              Matrix.diagonal (fun i ↦ pseudoRpow (logSampledEigenvalues Smat α hα i) (-3 / 4)) *
              (gramEigenUnitary Smat)ᵀ)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hmid]
  have hpinvT : (Smatᵀ * Smat).pinvᵀ = (Smatᵀ * Smat).pinv := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.pinv_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hprod : Spᵀ * Th * Sp = Vc * (Δ * stdStarPrecondOp Smat Th * Δ) * Vcᴴ := by
    have hD_split : Matrix.diagonal
        (fun i ↦ ((δ i * pseudoRpow (gramEigenvalues Smat i) (1 / 4) : ℝ) : ℂ)) =
        Δ * Matrix.diagonal (fun i ↦ (pseudoRpow (gramEigenvalues Smat i) (1 / 4) : ℂ)) := by
      dsimp [Δ]; rw [Matrix.diagonal_mul_diagonal]
      exact congrArg Matrix.diagonal (funext fun i ↦ Complex.ofReal_mul _ _)
    have hD_split_r : Matrix.diagonal
        (fun i ↦ ((δ i * pseudoRpow (gramEigenvalues Smat i) (1 / 4) : ℝ) : ℂ)) =
        Matrix.diagonal (fun i ↦ (pseudoRpow (gramEigenvalues Smat i) (1 / 4) : ℂ)) * Δ := by
      rw [hD_split]; dsimp [Δ]
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      exact congrArg Matrix.diagonal (funext fun i ↦ mul_comm _ _)
    have hVT : Vcᵀ = Vcᴴ := by dsimp [Vc]; rw [map_ofReal_transpose', map_ofReal_conjTranspose]
    have hΔT : Δᵀ = Δ := Matrix.diagonal_transpose _
    have hSp_c : Sp = (((Smatᵀ * Smat).pinv * Smatᵀ).map Complex.ofReal)ᵀ * Vc *
        Matrix.diagonal (fun i ↦ (pseudoRpow (gramEigenvalues Smat i) (1 / 4) : ℂ)) *
        Δ * Vcᴴ := by
      dsimp [Sp]
      rw [hSp_real, map_ofReal_mul' (Smat * (Smatᵀ * Smat).pinv),
        map_ofReal_mul' (gramEigenUnitary Smat * _), map_ofReal_mul' (gramEigenUnitary Smat),
        map_ofReal_diagonal', ← map_ofReal_conjTranspose (gramEigenUnitary Smat), hD_split_r]
      have hKT : (Smat * (Smatᵀ * Smat).pinv).map Complex.ofReal =
          (((Smatᵀ * Smat).pinv * Smatᵀ).map Complex.ofReal)ᵀ := by
        rw [map_ofReal_transpose', Matrix.transpose_mul, Matrix.transpose_transpose, hpinvT]
      rw [hKT]; simp only [Vc, Matrix.mul_assoc]
    have hSp_cT : Spᵀ = Vc * Δ *
        Matrix.diagonal (fun i ↦ (pseudoRpow (gramEigenvalues Smat i) (1 / 4) : ℂ)) *
        Vcᵀ * ((Smatᵀ * Smat).pinv * Smatᵀ).map Complex.ofReal := by
      rw [hSp_c, ← hVT, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose, hΔT,
        Matrix.diagonal_transpose]
      simp only [Matrix.mul_assoc]
    rw [hSp_cT, hSp_c]
    dsimp only [stdStarPrecondOp]
    simp only [Vc, Matrix.mul_assoc]
  rw [hprod, pseudoCond_isometry_conj hV1 _
    (by simpa [Matrix.conjTranspose_conjTranspose] using hV1)]
  have hM_form := stdStarPrecondOp_efieScalarPotential Smat R
  obtain ⟨hMMp, hMpM⟩ := mul_pinv_eq_diagonal_of_nonvanishing_quadForm hR hV1
    (fun i ↦ pseudoRpow (gramEigenvalues Smat i) (1 / 4))
  rw [← hM_form] at hMMp hMpM
  have hlo : ∀ i : Fin N_S, 1 ≤ δ i := fun i ↦ by
    dsimp [δ]
    split_ifs with hi
    · obtain ⟨hlog_pos, _⟩ := hratio i hi
      have h1 : 1 ≤ gramEigenvalues Smat i / logSampledEigenvalues Smat α hα i :=
        (one_le_div hlog_pos).mpr (logSampledEigenvalues_le Smat α hα i)
      exact Real.one_le_rpow h1 (by norm_num)
    · exact le_rfl
  have hhi : ∀ i : Fin N_S, δ i ≤ β ^ (3 / 4 : ℝ) := fun i ↦ by
    dsimp [δ]
    split_ifs with hi
    · obtain ⟨hlog_pos, hle_β⟩ := hratio i hi
      have hdiv : gramEigenvalues Smat i / logSampledEigenvalues Smat α hα i ≤ β :=
        (div_le_iff₀ hlog_pos).mpr hle_β
      exact Real.rpow_le_rpow (div_nonneg hi.le hlog_pos.le) hdiv (by norm_num)
    · exact Real.one_le_rpow hβ (by norm_num)
  have hbound := pseudoCond_diagonal_conj_le (stdStarPrecondOp Smat Th)
    ⟨_, hMMp⟩ ⟨_, hMpM⟩ zero_lt_one hlo hhi
  have hpow : (β ^ (3 / 4 : ℝ) / 1) ^ 2 = β ^ ((3 : ℝ) / 2) := by
    have hβ0 : 0 ≤ β := le_trans zero_le_one hβ
    rw [div_one, ← Real.rpow_natCast, ← Real.rpow_mul hβ0]
    congr 1; norm_num
  rwa [hpow] at hbound

/-- Standard Laplacian-preconditioned solenoidal vector-potential operator (`LapFiltersTAP.tex`,
lines 1170–1174): `M_std^Λ := D_Λ^{-1/4} * V_Λᵀ * Λᵀ * T_s * Λ * V_Λ * D_Λ^{-1/4}`. -/
noncomputable def stdLoopPrecondOp (Lmat : Matrix (Fin N) (Fin N_L) ℝ)
    (Ts : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N_L) (Fin N_L) ℂ :=
  let Dm14 : Matrix (Fin N_L) (Fin N_L) ℂ :=
    Matrix.diagonal fun i ↦ (pseudoRpow (gramEigenvalues Lmat i) (-1 / 4) : ℂ)
  let V : Matrix (Fin N_L) (Fin N_L) ℂ := (gramEigenUnitary Lmat).map Complex.ofReal
  let Lc : Matrix (Fin N) (Fin N_L) ℂ := Lmat.map Complex.ofReal
  Dm14 * Vᵀ * Lcᵀ * Ts * Lc * V * Dm14

/-- Unitary conjugation invariance of `stdLoopPrecondOp` (`LapFiltersTAP.tex`, line 1174). -/
theorem pseudoCond_conj_stdLoopPrecondOp (Lmat : Matrix (Fin N) (Fin N_L) ℝ)
    (Ts : Matrix (Fin N) (Fin N) ℂ) :
    let Vc : Matrix (Fin N_L) (Fin N_L) ℂ := (gramEigenUnitary Lmat).map Complex.ofReal
    pseudoCond (Vc * stdLoopPrecondOp Lmat Ts * Vcᵀ) = pseudoCond (stdLoopPrecondOp Lmat Ts) := by
  intro Vc
  obtain ⟨h1, _⟩ := gramEigenUnitary_complex_unitary Lmat
  have hVT : Vcᵀ = Vcᴴ := by dsimp [Vc]; rw [map_ofReal_transpose', map_ofReal_conjTranspose]
  rw [hVT]
  exact pseudoCond_isometry_conj h1 _ (by simpa [Matrix.conjTranspose_conjTranspose] using h1)

private noncomputable def truncIso {k : ℕ} (X : Matrix (Fin N) (Fin k) ℝ) :
    Matrix (Fin N) (Fin k) ℝ :=
  leftSingularUnitary X *
    Matrix.of fun (r : Fin N) (j : Fin k) ↦ if (r : ℕ) = (j : ℕ) then (1 : ℝ) else 0

private lemma truncIso_isometry {k : ℕ} (X : Matrix (Fin N) (Fin k) ℝ) (hk : k ≤ N) :
    let Wc : Matrix (Fin N) (Fin k) ℂ := (truncIso X).map Complex.ofReal
    Wcᴴ * Wc = 1 := by
  intro Wc
  let P_iso : Matrix (Fin N) (Fin k) ℝ :=
    Matrix.of fun (r : Fin N) (j : Fin k) ↦ if (r : ℕ) = (j : ℕ) then (1 : ℝ) else 0
  have hP_iso : P_isoᵀ * P_iso = 1 := by
    ext i j
    simp only [P_iso, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, Finset.sum_eq_single ⟨i.1, lt_of_lt_of_le i.2 hk⟩]
      · simp
      · intro r _ hr
        have hne : (r : ℕ) ≠ (i : ℕ) := fun h ↦ hr (Fin.ext h)
        simp [hne]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · rw [ite_eq_right hij]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hri : (r : ℕ) = (i : ℕ)
      · have hrj : (r : ℕ) ≠ (j : ℕ) := fun hrj ↦ hij (Fin.ext (hri.symm.trans hrj))
        simp [hrj]
      · simp [hri]
  have hreal : (truncIso X)ᵀ * truncIso X = 1 := by
    dsimp [truncIso]
    calc (leftSingularUnitary X * P_iso)ᵀ * (leftSingularUnitary X * P_iso)
        = P_isoᵀ * ((leftSingularUnitary X)ᵀ * leftSingularUnitary X) * P_iso := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [leftSingularUnitary_transpose_mul_self, Matrix.mul_one, hP_iso]
  have hc := congrArg (Matrix.map · Complex.ofReal) hreal
  rwa [map_ofReal_mul', ← map_ofReal_conjTranspose, map_ofReal_one'] at hc

private lemma mul_gramEigenUnitary_eq_truncIso_mul_diag {k : ℕ} (X : Matrix (Fin N) (Fin k) ℝ) :
    X * gramEigenUnitary X =
      truncIso X * Matrix.diagonal fun j ↦ Real.sqrt (gramEigenvalues X j) := by
  rw [mul_gramEigenUnitary_eq_leftSingular]
  dsimp [truncIso]
  rw [Matrix.mul_assoc]
  congr 1
  ext r j
  rw [Matrix.mul_diagonal, singularValueMatrix_apply, Matrix.of_apply]
  split_ifs <;> ring

private lemma stdLoopPrecondOp_eq_truncIso (Lmat : Matrix (Fin N) (Fin N_L) ℝ)
    (Ts : Matrix (Fin N) (Fin N) ℂ) :
    let D14 : Matrix (Fin N_L) (Fin N_L) ℂ :=
      Matrix.diagonal fun i ↦ (pseudoRpow (gramEigenvalues Lmat i) (1 / 4) : ℂ)
    let Wc : Matrix (Fin N) (Fin N_L) ℂ := (truncIso Lmat).map Complex.ofReal
    stdLoopPrecondOp Lmat Ts = D14 * Wcᴴ * Ts * Wc * D14 := by
  intro D14 Wc
  have hLV_real : Lmat * gramEigenUnitary Lmat *
      Matrix.diagonal (fun i ↦ pseudoRpow (gramEigenvalues Lmat i) (-1 / 4)) =
      truncIso Lmat * Matrix.diagonal (fun i ↦ pseudoRpow (gramEigenvalues Lmat i) (1 / 4)) := by
    rw [mul_gramEigenUnitary_eq_truncIso_mul_diag, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    congr 1; apply congrArg Matrix.diagonal; funext i
    by_cases hi : 0 < gramEigenvalues Lmat i
    · rw [pseudoRpow_of_pos hi, pseudoRpow_of_pos hi, Real.sqrt_eq_rpow, ← Real.rpow_add hi]
      congr 1; norm_num
    · have hi0 : gramEigenvalues Lmat i = 0 :=
        le_antisymm (not_lt.mp hi) (gramEigenvalues_nonneg Lmat i)
      simp [hi0]
  have hLV : Lmat.map Complex.ofReal * (gramEigenUnitary Lmat).map Complex.ofReal *
      Matrix.diagonal (fun i ↦ (pseudoRpow (gramEigenvalues Lmat i) (-1 / 4) : ℂ)) =
      Wc * D14 := by
    have h := congrArg (Matrix.map · Complex.ofReal) hLV_real
    rwa [map_ofReal_mul', map_ofReal_mul', map_ofReal_mul', map_ofReal_diagonal',
      map_ofReal_diagonal'] at h
  have hLV_T : Matrix.diagonal (fun i ↦ (pseudoRpow (gramEigenvalues Lmat i) (-1 / 4) : ℂ)) *
      ((gramEigenUnitary Lmat).map Complex.ofReal)ᵀ * (Lmat.map Complex.ofReal)ᵀ =
      D14 * Wcᴴ := by
    have h := congrArg Matrix.transpose hLV
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
      Matrix.diagonal_transpose] at h
    have hWT : Wcᵀ = Wcᴴ := by dsimp [Wc]; rw [map_ofReal_transpose', map_ofReal_conjTranspose]
    rw [hWT] at h
    simpa only [Matrix.mul_assoc] using h
  dsimp [stdLoopPrecondOp]
  calc Matrix.diagonal (fun i ↦ (pseudoRpow (gramEigenvalues Lmat i) (-1 / 4) : ℂ)) *
          ((gramEigenUnitary Lmat).map Complex.ofReal)ᵀ * (Lmat.map Complex.ofReal)ᵀ * Ts *
          Lmat.map Complex.ofReal * (gramEigenUnitary Lmat).map Complex.ofReal *
          Matrix.diagonal (fun i ↦ (pseudoRpow (gramEigenvalues Lmat i) (-1 / 4) : ℂ))
      = (Matrix.diagonal (fun i ↦ (pseudoRpow (gramEigenvalues Lmat i) (-1 / 4) : ℂ)) *
          ((gramEigenUnitary Lmat).map Complex.ofReal)ᵀ * (Lmat.map Complex.ofReal)ᵀ) * Ts *
          (Lmat.map Complex.ofReal * (gramEigenUnitary Lmat).map Complex.ofReal *
            Matrix.diagonal (fun i ↦ (pseudoRpow (gramEigenvalues Lmat i) (-1 / 4) : ℂ))) := by
          simp only [Matrix.mul_assoc]
    _ = D14 * Wcᴴ * Ts * Wc * D14 := by rw [hLV_T, hLV]; simp only [Matrix.mul_assoc]

/-- Section VI.A filtered-basis vector-potential condition-number bound (`LapFiltersTAP.tex`,
line 1179): `pseudoCond (Λ_{p, α}ᵀ * T_s * Λ_{p, α}) ≤ √β * pseudoCond (M_std^Λ)`. -/
theorem pseudoCond_filteredBasisPrecond_Ts_le (Lmat : Matrix (Fin N) (Fin N_L) ℝ)
    (hNL : N_L ≤ N) {Ts : Matrix (Fin N) (Fin N) ℂ}
    (hTs : ∀ w : Fin N → ℂ, w ≠ 0 → star w ⬝ᵥ (Ts *ᵥ w) ≠ 0)
    (α : ℕ) (hα : 1 < α) {β : ℝ} (hβ : 1 ≤ β)
    (hratio : ∀ i : Fin N_L, 0 < gramEigenvalues Lmat i →
      0 < logSampledEigenvalues Lmat α hα i ∧
        gramEigenvalues Lmat i ≤ β * logSampledEigenvalues Lmat α hα i) :
    let Lp := (filteredBasisPrecond Lmat α hα (-1 / 4)).map Complex.ofReal
    pseudoCond (Lpᵀ * Ts * Lp) ≤ Real.sqrt β * pseudoCond (stdLoopPrecondOp Lmat Ts) := by
  intro Lp
  let Vc : Matrix (Fin N_L) (Fin N_L) ℂ := (gramEigenUnitary Lmat).map Complex.ofReal
  obtain ⟨hV1, _⟩ := gramEigenUnitary_complex_unitary Lmat
  let δ : Fin N_L → ℝ := fun i ↦
    if h : 0 < gramEigenvalues Lmat i then
      (gramEigenvalues Lmat i / logSampledEigenvalues Lmat α hα i) ^ (1 / 4 : ℝ)
    else 1
  let Δ : Matrix (Fin N_L) (Fin N_L) ℂ := Matrix.diagonal fun i ↦ (δ i : ℂ)
  have hLid : Lmat * (Lmatᵀ * Lmat).pinv * (Lmatᵀ * Lmat) = Lmat := by
    have h := filteredLoopStar_of_le Lmat (le_rfl : N_L ≤ N_L)
    rwa [filteredLoopStar_def, filteredGram_of_le Lmat le_rfl] at h
  have hLp_real : filteredBasisPrecond Lmat α hα (-1 / 4) =
      Lmat * (gramEigenUnitary Lmat *
        Matrix.diagonal (fun i ↦ pseudoRpow (gramEigenvalues Lmat i) (-1 / 4) * δ i) *
        (gramEigenUnitary Lmat)ᵀ) := by
    rw [filteredBasisPrecond_eq_spectral, hLid]
    congr 1
    refine congrArg (fun f ↦ gramEigenUnitary Lmat * Matrix.diagonal f *
      (gramEigenUnitary Lmat)ᵀ) (funext fun i ↦ ?_)
    by_cases hi : 0 < gramEigenvalues Lmat i
    · obtain ⟨hlog_pos, _⟩ := hratio i hi
      simp only [δ, dite_eq_left hi, pseudoRpow_of_pos hi, pseudoRpow_of_pos hlog_pos]
      rw [Real.div_rpow hi.le hlog_pos.le,
        div_eq_mul_inv (gramEigenvalues Lmat i ^ (1 / 4 : ℝ)),
        ← Real.rpow_neg hlog_pos.le, show -(1 / 4 : ℝ) = -1 / 4 by ring,
        ← mul_assoc, ← Real.rpow_add hi, show (-1 / 4 : ℝ) + 1 / 4 = 0 by ring,
        Real.rpow_zero, one_mul]
    · have hi0 : gramEigenvalues Lmat i = 0 :=
        le_antisymm (not_lt.mp hi) (gramEigenvalues_nonneg Lmat i)
      have hlog0 : logSampledEigenvalues Lmat α hα i = 0 := by
        have hle := logSampledEigenvalues_le Lmat α hα i
        have hnn := gramEigenvalues_nonneg Lmat (logSampleIndex α hα i)
        rw [logSampledEigenvalues_def] at hle ⊢; linarith
      simp [hi0, hlog0]
  have hprod : Lpᵀ * Ts * Lp = Vc * (Δ * stdLoopPrecondOp Lmat Ts * Δ) * Vcᴴ := by
    dsimp [Lp]
    rw [hLp_real, map_ofReal_mul', map_ofReal_mul', map_ofReal_mul', map_ofReal_diagonal',
      ← map_ofReal_transpose', Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose]
    have hD_l : Matrix.diagonal
        (fun i ↦ ((pseudoRpow (gramEigenvalues Lmat i) (-1 / 4) * δ i : ℝ) : ℂ)) =
        Δ * Matrix.diagonal (fun i ↦ (pseudoRpow (gramEigenvalues Lmat i) (-1 / 4) : ℂ)) := by
      dsimp [Δ]; rw [Matrix.diagonal_mul_diagonal]
      exact congrArg Matrix.diagonal (funext fun i ↦ by rw [Complex.ofReal_mul, mul_comm])
    have hD_r : Matrix.diagonal
        (fun i ↦ ((pseudoRpow (gramEigenvalues Lmat i) (-1 / 4) * δ i : ℝ) : ℂ)) =
        Matrix.diagonal (fun i ↦ (pseudoRpow (gramEigenvalues Lmat i) (-1 / 4) : ℂ)) * Δ := by
      dsimp [Δ]; rw [Matrix.diagonal_mul_diagonal]
      exact congrArg Matrix.diagonal (funext fun i ↦ Complex.ofReal_mul _ _)
    have hVT : Vcᵀ = Vcᴴ := by dsimp [Vc]; rw [map_ofReal_transpose', map_ofReal_conjTranspose]
    dsimp [stdLoopPrecondOp]
    conv_lhs => lhs; lhs; rw [hD_l]
    conv_lhs => rhs; rw [hD_r]
    rw [← hVT]
    simp only [Vc, Matrix.mul_assoc]
  rw [hprod, pseudoCond_isometry_conj hV1 _
    (by simpa [Matrix.conjTranspose_conjTranspose] using hV1)]
  have hW_iso := truncIso_isometry Lmat hNL
  obtain ⟨hMMp, hMpM⟩ := mul_pinv_eq_diagonal_of_nonvanishing_quadForm hTs hW_iso
    (fun i ↦ pseudoRpow (gramEigenvalues Lmat i) (1 / 4))
  rw [← stdLoopPrecondOp_eq_truncIso Lmat Ts] at hMMp hMpM
  have hlo : ∀ i : Fin N_L, 1 ≤ δ i := fun i ↦ by
    dsimp [δ]
    split_ifs with hi
    · obtain ⟨hlog_pos, _⟩ := hratio i hi
      exact Real.one_le_rpow ((one_le_div hlog_pos).mpr (logSampledEigenvalues_le Lmat α hα i))
        (by norm_num)
    · exact le_rfl
  have hhi : ∀ i : Fin N_L, δ i ≤ β ^ (1 / 4 : ℝ) := fun i ↦ by
    dsimp [δ]
    split_ifs with hi
    · obtain ⟨hlog_pos, hle_β⟩ := hratio i hi
      exact Real.rpow_le_rpow (div_nonneg hi.le hlog_pos.le) ((div_le_iff₀ hlog_pos).mpr hle_β)
        (by norm_num)
    · exact Real.one_le_rpow hβ (by norm_num)
  have hbound := pseudoCond_diagonal_conj_le (stdLoopPrecondOp Lmat Ts)
    ⟨_, hMMp⟩ ⟨_, hMpM⟩ zero_lt_one hlo hhi
  have hpow : (β ^ (1 / 4 : ℝ) / 1) ^ 2 = Real.sqrt β := by
    have hβ0 : 0 ≤ β := le_trans zero_le_one hβ
    rw [div_one, ← Real.rpow_natCast, ← Real.rpow_mul hβ0, Real.sqrt_eq_rpow]
    congr 1; norm_num
  rwa [hpow] at hbound

/-- Section VI.B quasi-Helmholtz Star filter condition-number bound (`\label{eq:defSigmatilde}`,
line 1253): `pseudoCond (Q_{p, α}^Σ * T_h * Q_{p, α}^Σ) ≤ √β * pseudoCond (M_std^Σ)`. -/
theorem pseudoCond_filteredProjectorPrecond_Th_le (Smat : Matrix (Fin N) (Fin N_S) ℝ)
    (hNS : N_S ≤ N) {R : Matrix (Fin N_S) (Fin N_S) ℂ}
    (hR : ∀ w : Fin N_S → ℂ, w ≠ 0 → star w ⬝ᵥ (R *ᵥ w) ≠ 0)
    (α : ℕ) (hα : 1 < α) {β : ℝ} (hβ : 1 ≤ β)
    (hratio : ∀ i : Fin N_S, 0 < gramEigenvalues Smat i →
      0 < logSampledEigenvalues Smat α hα i ∧
        gramEigenvalues Smat i ≤ β * logSampledEigenvalues Smat α hα i) :
    let Th := efieScalarPotential Smat R
    let QS := (filteredProjectorPrecond Smat α hα (-1 / 4)).map Complex.ofReal
    pseudoCond (QS * Th * QS) ≤ Real.sqrt β * pseudoCond (stdStarPrecondOp Smat Th) := by
  intro Th QS
  let Wc : Matrix (Fin N) (Fin N_S) ℂ := (truncIso Smat).map Complex.ofReal
  have hW_iso : Wcᴴ * Wc = 1 := truncIso_isometry Smat hNS
  let Vc : Matrix (Fin N_S) (Fin N_S) ℂ := (gramEigenUnitary Smat).map Complex.ofReal
  obtain ⟨hV1, _⟩ := gramEigenUnitary_complex_unitary Smat
  let δ : Fin N_S → ℝ := fun i ↦
    if h : 0 < gramEigenvalues Smat i then
      (gramEigenvalues Smat i / logSampledEigenvalues Smat α hα i) ^ (1 / 4 : ℝ)
    else 1
  let Δ : Matrix (Fin N_S) (Fin N_S) ℂ := Matrix.diagonal fun i ↦ (δ i : ℂ)
  have hQS_Smat_real : filteredProjectorPrecond Smat α hα (-1 / 4) * Smat =
      truncIso Smat * Matrix.diagonal
        (fun i ↦ δ i * pseudoRpow (gramEigenvalues Smat i) (1 / 4)) *
        (gramEigenUnitary Smat)ᵀ := by
    rw [filteredProjectorPrecond_eq_spectral, pinv_gram_eq_spectral Smat]
    have h1 : Smat * (gramEigenUnitary Smat *
        Matrix.diagonal (fun i ↦ (gramEigenvalues Smat i)⁻¹) * (gramEigenUnitary Smat)ᵀ) *
        (gramEigenUnitary Smat *
          Matrix.diagonal (fun i ↦ pseudoRpow (logSampledEigenvalues Smat α hα i) (-1 / 4)) *
          (gramEigenUnitary Smat)ᵀ) * Smatᵀ * Smat =
        (Smat * gramEigenUnitary Smat) *
          (Matrix.diagonal (fun i ↦ (gramEigenvalues Smat i)⁻¹) *
            ((gramEigenUnitary Smat)ᵀ * gramEigenUnitary Smat) *
            Matrix.diagonal (fun i ↦ pseudoRpow (logSampledEigenvalues Smat α hα i) (-1 / 4)) *
            (gramEigenUnitary Smat)ᵀ * (Smatᵀ * Smat)) := by simp only [Matrix.mul_assoc]
    rw [h1, mul_gramEigenUnitary_eq_truncIso_mul_diag, gramEigenUnitary_transpose_mul_self,
      Matrix.mul_one, gram_eq_spectral Smat]
    calc (truncIso Smat * Matrix.diagonal (fun j ↦ Real.sqrt (gramEigenvalues Smat j))) *
          (Matrix.diagonal (fun i ↦ (gramEigenvalues Smat i)⁻¹) *
            Matrix.diagonal (fun i ↦ pseudoRpow (logSampledEigenvalues Smat α hα i) (-1 / 4)) *
            (gramEigenUnitary Smat)ᵀ *
            (gramEigenUnitary Smat * Matrix.diagonal (gramEigenvalues Smat) *
              (gramEigenUnitary Smat)ᵀ))
        = truncIso Smat *
            (Matrix.diagonal (fun j ↦ Real.sqrt (gramEigenvalues Smat j)) *
              Matrix.diagonal (fun i ↦ (gramEigenvalues Smat i)⁻¹) *
              Matrix.diagonal (fun i ↦ pseudoRpow (logSampledEigenvalues Smat α hα i) (-1 / 4)) *
              ((gramEigenUnitary Smat)ᵀ * gramEigenUnitary Smat) *
              Matrix.diagonal (gramEigenvalues Smat)) *
            (gramEigenUnitary Smat)ᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by
            rw [gramEigenUnitary_transpose_mul_self, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
              Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            congr 1; congr 1; apply congrArg Matrix.diagonal; funext i
            by_cases hi : 0 < gramEigenvalues Smat i
            · obtain ⟨hlog_pos, _⟩ := hratio i hi
              simp only [δ, dite_eq_left hi, pseudoRpow_of_pos hi, pseudoRpow_of_pos hlog_pos]
              have hg_cancel : Real.sqrt (gramEigenvalues Smat i) * (gramEigenvalues Smat i)⁻¹ *
                  logSampledEigenvalues Smat α hα i ^ (-1 / 4 : ℝ) * gramEigenvalues Smat i =
                  gramEigenvalues Smat i ^ (1 / 2 : ℝ) *
                    (logSampledEigenvalues Smat α hα i ^ (1 / 4 : ℝ))⁻¹ := by
                rw [Real.sqrt_eq_rpow, show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring,
                  Real.rpow_neg hlog_pos.le]
                calc gramEigenvalues Smat i ^ (1 / 2 : ℝ) * (gramEigenvalues Smat i)⁻¹ *
                        (logSampledEigenvalues Smat α hα i ^ (1 / 4 : ℝ))⁻¹ *
                        gramEigenvalues Smat i
                    = gramEigenvalues Smat i ^ (1 / 2 : ℝ) *
                        ((gramEigenvalues Smat i)⁻¹ * gramEigenvalues Smat i) *
                        (logSampledEigenvalues Smat α hα i ^ (1 / 4 : ℝ))⁻¹ := by ring
                  _ = _ := by rw [inv_mul_cancel₀ hi.ne', mul_one]
              have hg_split : gramEigenvalues Smat i ^ (1 / 4 : ℝ) *
                  gramEigenvalues Smat i ^ (1 / 4 : ℝ) =
                  gramEigenvalues Smat i ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_add hi]; congr 1; norm_num
              rw [hg_cancel, ← hg_split, Real.div_rpow hi.le hlog_pos.le, div_eq_mul_inv]
              ring
            · have hi0 : gramEigenvalues Smat i = 0 :=
                le_antisymm (not_lt.mp hi) (gramEigenvalues_nonneg Smat i)
              simp [hi0]
  have hSmatT_QS_real : Smatᵀ * filteredProjectorPrecond Smat α hα (-1 / 4) =
      gramEigenUnitary Smat *
        Matrix.diagonal (fun i ↦ pseudoRpow (gramEigenvalues Smat i) (1 / 4) * δ i) *
        (truncIso Smat)ᵀ := by
    have h := congrArg Matrix.transpose hQS_Smat_real
    rw [Matrix.transpose_mul, filteredProjectorPrecond_transpose, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose] at h
    rw [h, Matrix.mul_assoc]
    congr 1; congr 1; apply congrArg Matrix.diagonal; funext i; ring
  have hprod : QS * Th * QS = Wc * (Δ * stdStarPrecondOp Smat Th * Δ) * Wcᴴ := by
    dsimp [QS, Th]
    rw [stdStarPrecondOp_efieScalarPotential Smat R, efieScalarPotential_def]
    have hL : (filteredProjectorPrecond Smat α hα (-1 / 4)).map Complex.ofReal *
        Smat.map Complex.ofReal =
        Wc * Δ * Matrix.diagonal (fun i ↦ (pseudoRpow (gramEigenvalues Smat i) (1 / 4) : ℂ)) *
          Vcᴴ := by
      have h := congrArg (Matrix.map · Complex.ofReal) hQS_Smat_real
      rw [map_ofReal_mul', map_ofReal_mul', map_ofReal_mul', map_ofReal_diagonal',
        ← map_ofReal_conjTranspose] at h
      refine h.trans ?_
      have hD : Matrix.diagonal
          (fun i ↦ ((δ i * pseudoRpow (gramEigenvalues Smat i) (1 / 4) : ℝ) : ℂ)) =
          Δ * Matrix.diagonal (fun i ↦ (pseudoRpow (gramEigenvalues Smat i) (1 / 4) : ℂ)) := by
        dsimp [Δ]; rw [Matrix.diagonal_mul_diagonal]
        exact congrArg Matrix.diagonal (funext fun i ↦ Complex.ofReal_mul _ _)
      rw [hD]; simp only [Wc, Vc, Matrix.mul_assoc]
    have hR_side : (Smat.map Complex.ofReal)ᵀ *
        (filteredProjectorPrecond Smat α hα (-1 / 4)).map Complex.ofReal =
        Vc * Matrix.diagonal (fun i ↦ (pseudoRpow (gramEigenvalues Smat i) (1 / 4) : ℂ)) *
          Δ * Wcᴴ := by
      have h := congrArg (Matrix.map · Complex.ofReal) hSmatT_QS_real
      rw [map_ofReal_mul', ← map_ofReal_transpose', map_ofReal_mul', map_ofReal_mul',
        map_ofReal_diagonal', ← map_ofReal_conjTranspose] at h
      refine h.trans ?_
      have hD : Matrix.diagonal
          (fun i ↦ ((pseudoRpow (gramEigenvalues Smat i) (1 / 4) * δ i : ℝ) : ℂ)) =
          Matrix.diagonal (fun i ↦ (pseudoRpow (gramEigenvalues Smat i) (1 / 4) : ℂ)) * Δ := by
        dsimp [Δ]; rw [Matrix.diagonal_mul_diagonal]
        exact congrArg Matrix.diagonal (funext fun i ↦ Complex.ofReal_mul _ _)
      rw [hD]; simp only [Wc, Vc, Matrix.mul_assoc]
    calc (filteredProjectorPrecond Smat α hα (-1 / 4)).map Complex.ofReal *
            (Smat.map Complex.ofReal * R * (Smat.map Complex.ofReal)ᵀ) *
            (filteredProjectorPrecond Smat α hα (-1 / 4)).map Complex.ofReal
        = ((filteredProjectorPrecond Smat α hα (-1 / 4)).map Complex.ofReal *
            Smat.map Complex.ofReal) * R *
            ((Smat.map Complex.ofReal)ᵀ *
              (filteredProjectorPrecond Smat α hα (-1 / 4)).map Complex.ofReal) := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [hL, hR_side]; simp only [Vc, Matrix.mul_assoc]
  rw [hprod, pseudoCond_isometry_conj hW_iso _
    (by simpa [Matrix.conjTranspose_conjTranspose] using hW_iso)]
  have hM_form := stdStarPrecondOp_efieScalarPotential Smat R
  obtain ⟨hMMp, hMpM⟩ := mul_pinv_eq_diagonal_of_nonvanishing_quadForm hR hV1
    (fun i ↦ pseudoRpow (gramEigenvalues Smat i) (1 / 4))
  rw [← hM_form] at hMMp hMpM
  have hlo : ∀ i : Fin N_S, 1 ≤ δ i := fun i ↦ by
    dsimp [δ]
    split_ifs with hi
    · obtain ⟨hlog_pos, _⟩ := hratio i hi
      exact Real.one_le_rpow ((one_le_div hlog_pos).mpr (logSampledEigenvalues_le Smat α hα i))
        (by norm_num)
    · exact le_rfl
  have hhi : ∀ i : Fin N_S, δ i ≤ β ^ (1 / 4 : ℝ) := fun i ↦ by
    dsimp [δ]
    split_ifs with hi
    · obtain ⟨hlog_pos, hle_β⟩ := hratio i hi
      exact Real.rpow_le_rpow (div_nonneg hi.le hlog_pos.le) ((div_le_iff₀ hlog_pos).mpr hle_β)
        (by norm_num)
    · exact Real.one_le_rpow hβ (by norm_num)
  have hbound := pseudoCond_diagonal_conj_le (stdStarPrecondOp Smat Th)
    ⟨_, hMMp⟩ ⟨_, hMpM⟩ zero_lt_one hlo hhi
  have hpow : (β ^ (1 / 4 : ℝ) / 1) ^ 2 = Real.sqrt β := by
    have hβ0 : 0 ≤ β := le_trans zero_le_one hβ
    rw [div_one, ← Real.rpow_natCast, ← Real.rpow_mul hβ0, Real.sqrt_eq_rpow]
    congr 1; norm_num
  rwa [hpow] at hbound

/-- Section VI.B quasi-Helmholtz Loop filter condition-number bound (`\label{eq:defLambdatilde}`,
line 1264): `pseudoCond (Q_{p, α}^Λ * T_s * Q_{p, α}^Λ) ≤ √β * pseudoCond (M_std^Λ)`. -/
theorem pseudoCond_filteredProjectorPrecond_Ts_le (Lmat : Matrix (Fin N) (Fin N_L) ℝ)
    (hNL : N_L ≤ N) {Ts : Matrix (Fin N) (Fin N) ℂ}
    (hTs : ∀ w : Fin N → ℂ, w ≠ 0 → star w ⬝ᵥ (Ts *ᵥ w) ≠ 0)
    (α : ℕ) (hα : 1 < α) {β : ℝ} (hβ : 1 ≤ β)
    (hratio : ∀ i : Fin N_L, 0 < gramEigenvalues Lmat i →
      0 < logSampledEigenvalues Lmat α hα i ∧
        gramEigenvalues Lmat i ≤ β * logSampledEigenvalues Lmat α hα i) :
    let QL := (filteredProjectorPrecond Lmat α hα (1 / 4)).map Complex.ofReal
    pseudoCond (QL * Ts * QL) ≤ Real.sqrt β * pseudoCond (stdLoopPrecondOp Lmat Ts) := by
  intro QL
  let Wc : Matrix (Fin N) (Fin N_L) ℂ := (truncIso Lmat).map Complex.ofReal
  have hW_iso : Wcᴴ * Wc = 1 := truncIso_isometry Lmat hNL
  let Vc : Matrix (Fin N_L) (Fin N_L) ℂ := (gramEigenUnitary Lmat).map Complex.ofReal
  let δ : Fin N_L → ℝ := fun i ↦
    if h : 0 < gramEigenvalues Lmat i then
      (logSampledEigenvalues Lmat α hα i / gramEigenvalues Lmat i) ^ (1 / 4 : ℝ)
    else 1
  let Δ : Matrix (Fin N_L) (Fin N_L) ℂ := Matrix.diagonal fun i ↦ (δ i : ℂ)
  have hQL_real : filteredProjectorPrecond Lmat α hα (1 / 4) =
      truncIso Lmat *
        Matrix.diagonal (fun i ↦ δ i * pseudoRpow (gramEigenvalues Lmat i) (-1 / 4)) *
        (gramEigenUnitary Lmat)ᵀ * Lmatᵀ := by
    rw [filteredProjectorPrecond_eq_spectral, pinv_gram_eq_spectral Lmat]
    have h1 : Lmat * (gramEigenUnitary Lmat *
        Matrix.diagonal (fun i ↦ (gramEigenvalues Lmat i)⁻¹) * (gramEigenUnitary Lmat)ᵀ) *
        (gramEigenUnitary Lmat *
          Matrix.diagonal (fun i ↦ pseudoRpow (logSampledEigenvalues Lmat α hα i) (1 / 4)) *
          (gramEigenUnitary Lmat)ᵀ) =
        (Lmat * gramEigenUnitary Lmat) *
          (Matrix.diagonal (fun i ↦ (gramEigenvalues Lmat i)⁻¹) *
            ((gramEigenUnitary Lmat)ᵀ * gramEigenUnitary Lmat) *
            Matrix.diagonal (fun i ↦ pseudoRpow (logSampledEigenvalues Lmat α hα i) (1 / 4))) *
          (gramEigenUnitary Lmat)ᵀ := by simp only [Matrix.mul_assoc]
    rw [h1, mul_gramEigenUnitary_eq_truncIso_mul_diag, gramEigenUnitary_transpose_mul_self,
      Matrix.mul_one]
    congr 1; congr 1
    rw [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; apply congrArg Matrix.diagonal; funext i
    by_cases hi : 0 < gramEigenvalues Lmat i
    · obtain ⟨hlog_pos, _⟩ := hratio i hi
      simp only [δ, dite_eq_left hi, pseudoRpow_of_pos hi, pseudoRpow_of_pos hlog_pos]
      have hg_inv : Real.sqrt (gramEigenvalues Lmat i) *
          ((gramEigenvalues Lmat i)⁻¹ * logSampledEigenvalues Lmat α hα i ^ (1 / 4 : ℝ)) =
          (gramEigenvalues Lmat i ^ (1 / 4 : ℝ))⁻¹ *
            gramEigenvalues Lmat i ^ (-1 / 4 : ℝ) *
            logSampledEigenvalues Lmat α hα i ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one (gramEigenvalues Lmat i),
          ← Real.rpow_neg hi.le, ← mul_assoc, ← Real.rpow_add hi, ← Real.rpow_add hi]
        congr 1; congr 1; norm_num
      rw [hg_inv, Real.div_rpow hlog_pos.le hi.le, div_eq_mul_inv]
      ring
    · have hi0 : gramEigenvalues Lmat i = 0 :=
        le_antisymm (not_lt.mp hi) (gramEigenvalues_nonneg Lmat i)
      simp [hi0]
  have hQL_T_real : filteredProjectorPrecond Lmat α hα (1 / 4) =
      Lmat * gramEigenUnitary Lmat *
        Matrix.diagonal (fun i ↦ pseudoRpow (gramEigenvalues Lmat i) (-1 / 4) * δ i) *
        (truncIso Lmat)ᵀ := by
    have h := congrArg Matrix.transpose hQL_real
    rw [filteredProjectorPrecond_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
      Matrix.diagonal_transpose] at h
    refine h.trans ?_
    simp only [Matrix.mul_assoc]
    congr 1; congr 1
    have hcomm : Matrix.diagonal (fun i ↦ δ i * pseudoRpow (gramEigenvalues Lmat i) (-1 / 4)) =
        Matrix.diagonal (fun i ↦ pseudoRpow (gramEigenvalues Lmat i) (-1 / 4) * δ i) :=
      congrArg Matrix.diagonal (funext fun i ↦ mul_comm _ _)
    rw [hcomm]
  have hprod : QL * Ts * QL = Wc * (Δ * stdLoopPrecondOp Lmat Ts * Δ) * Wcᴴ := by
    have hL : QL = Wc * Δ *
        Matrix.diagonal (fun i ↦ (pseudoRpow (gramEigenvalues Lmat i) (-1 / 4) : ℂ)) *
        Vcᵀ * (Lmat.map Complex.ofReal)ᵀ := by
      dsimp [QL]
      rw [hQL_real, map_ofReal_mul', map_ofReal_mul', map_ofReal_mul', map_ofReal_diagonal',
        ← map_ofReal_transpose', ← map_ofReal_transpose']
      have hD : Matrix.diagonal
          (fun i ↦ ((δ i * pseudoRpow (gramEigenvalues Lmat i) (-1 / 4) : ℝ) : ℂ)) =
          Δ * Matrix.diagonal (fun i ↦ (pseudoRpow (gramEigenvalues Lmat i) (-1 / 4) : ℂ)) := by
        dsimp [Δ]; rw [Matrix.diagonal_mul_diagonal]
        exact congrArg Matrix.diagonal (funext fun i ↦ Complex.ofReal_mul _ _)
      rw [hD]; simp only [Wc, Vc, Matrix.mul_assoc]
    have hR_side : QL = Lmat.map Complex.ofReal * Vc *
        Matrix.diagonal (fun i ↦ (pseudoRpow (gramEigenvalues Lmat i) (-1 / 4) : ℂ)) *
        Δ * Wcᴴ := by
      dsimp [QL]
      rw [hQL_T_real, map_ofReal_mul', map_ofReal_mul', map_ofReal_mul', map_ofReal_diagonal',
        ← map_ofReal_conjTranspose]
      have hD : Matrix.diagonal
          (fun i ↦ ((pseudoRpow (gramEigenvalues Lmat i) (-1 / 4) * δ i : ℝ) : ℂ)) =
          Matrix.diagonal (fun i ↦ (pseudoRpow (gramEigenvalues Lmat i) (-1 / 4) : ℂ)) * Δ := by
        dsimp [Δ]; rw [Matrix.diagonal_mul_diagonal]
        exact congrArg Matrix.diagonal (funext fun i ↦ Complex.ofReal_mul _ _)
      rw [hD]; simp only [Wc, Vc, Matrix.mul_assoc]
    conv_lhs => lhs; lhs; rw [hL]
    conv_lhs => rhs; rw [hR_side]
    dsimp [stdLoopPrecondOp]
    simp only [Vc, Matrix.mul_assoc]
  rw [hprod, pseudoCond_isometry_conj hW_iso _
    (by simpa [Matrix.conjTranspose_conjTranspose] using hW_iso)]
  obtain ⟨hMMp, hMpM⟩ := mul_pinv_eq_diagonal_of_nonvanishing_quadForm hTs hW_iso
    (fun i ↦ pseudoRpow (gramEigenvalues Lmat i) (1 / 4))
  rw [← stdLoopPrecondOp_eq_truncIso Lmat Ts] at hMMp hMpM
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  let c₁ : ℝ := β ^ (-(1 / 4 : ℝ))
  have hc₁_pos : 0 < c₁ := Real.rpow_pos_of_pos hβ_pos _
  have hlo : ∀ i : Fin N_L, c₁ ≤ δ i := fun i ↦ by
    dsimp [δ, c₁]
    split_ifs with hi
    · obtain ⟨hlog_pos, hle_β⟩ := hratio i hi
      have hinv : β⁻¹ ≤ logSampledEigenvalues Lmat α hα i / gramEigenvalues Lmat i := by
        rw [le_div_iff₀ hi]
        calc β⁻¹ * gramEigenvalues Lmat i
            ≤ β⁻¹ * (β * logSampledEigenvalues Lmat α hα i) :=
              mul_le_mul_of_nonneg_left hle_β (inv_nonneg.mpr hβ_pos.le)
          _ = β⁻¹ * β * logSampledEigenvalues Lmat α hα i := (mul_assoc _ _ _).symm
          _ = logSampledEigenvalues Lmat α hα i := by rw [inv_mul_cancel₀ hβ_pos.ne', one_mul]
      calc β ^ (-(1 / 4 : ℝ))
          = (β⁻¹) ^ (1 / 4 : ℝ) := by rw [Real.inv_rpow hβ_pos.le, Real.rpow_neg hβ_pos.le]
        _ ≤ _ := Real.rpow_le_rpow (inv_nonneg.mpr hβ_pos.le) hinv (by norm_num)
    · calc β ^ (-(1 / 4 : ℝ)) ≤ β ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hβ (by norm_num)
        _ = 1 := Real.rpow_zero β
  have hhi : ∀ i : Fin N_L, δ i ≤ 1 := fun i ↦ by
    dsimp [δ]
    split_ifs with hi
    · obtain ⟨hlog_pos, _⟩ := hratio i hi
      exact (Real.rpow_le_rpow (div_nonneg hlog_pos.le hi.le)
        ((div_le_one hi).mpr (logSampledEigenvalues_le Lmat α hα i)) (by norm_num)).trans
        (by rw [Real.one_rpow])
    · exact le_rfl
  have hbound := pseudoCond_diagonal_conj_le (stdLoopPrecondOp Lmat Ts)
    ⟨_, hMMp⟩ ⟨_, hMpM⟩ hc₁_pos hlo hhi
  have hratio_sq : (1 / c₁) ^ 2 = Real.sqrt β := by
    dsimp [c₁]
    rw [one_div, ← Real.rpow_neg hβ_pos.le, neg_neg, ← Real.rpow_natCast,
      ← Real.rpow_mul hβ_pos.le, Real.sqrt_eq_rpow]
    congr 1; norm_num
  rwa [hratio_sq] at hbound

end SpectralPreconditioningBounds

end Papers.arxiv_2211_07704
