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

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2211_07704.FilteringAlgorithms

import TauCeti.Analysis.Matrix.Sqrt

/-!
# EFIE Preconditioning via Filtered Bases and Filters

This module formalizes Sections VI and VII of `arXiv:2211.07704v1` in Lean with standard axioms:

1. **Singular-matrix spectral condition number**: $\mathrm{cond}(A) := \|A\|_2 \|A^+\|_2$
   (`pseudoCond`, `pseudoCond_one`, `pseudoCond_unitary_conj`).
2. **Additional-Laplacian and scalar-potential compression** (`\label{eq:filt_star_add_lalpacian}`,
   lines 1105, 1149): `normalizedEFIE_efieScalarPotential`, `efieScalarPotential_pinv_compression`,
   and `additional_laplacian_rpow_identity`.
3. **Logarithmic sampling and telescoping preconditioners**:
   `logSampleIndex`, `logSampledEigenvalues_le`, `filteredBasisPrecond_eq_spectral`, and
   `filteredProjectorPrecond_eq_spectral`.
4. **Full EFIE decoupling and norm scaling**:
   `efieWaveletPrecond_transpose_mul_efieImpedance_mul`,
   `efieProjectorPrecond_mul_efieImpedance_mul_self`, and `normScaledBand_opNorm_eq_one`.

SVD reductions, low-frequency static limits, and Section VI spectral condition-number bounds are
proved in `Papers.arxiv_2211_07704.SVDConditioning` and
`Papers.arxiv_2211_07704.SpectralPreconditioning`.

## Main declarations

- `Papers.arxiv_2211_07704.pseudoCond`, `Papers.arxiv_2211_07704.pseudoCond_unitary_conj`,
  `Papers.arxiv_2211_07704.additional_laplacian_rpow_identity`,
  `Papers.arxiv_2211_07704.normalizedEFIE_efieScalarPotential`,
  `Papers.arxiv_2211_07704.efieScalarPotential_pinv_compression`.
- `Papers.arxiv_2211_07704.logSampleIndex`, `Papers.arxiv_2211_07704.logSampledEigenvalues`,
  `Papers.arxiv_2211_07704.filteredBasisPrecond_eq_spectral`,
  `Papers.arxiv_2211_07704.filteredProjectorPrecond_eq_spectral`.
- `Papers.arxiv_2211_07704.efieWaveletPrecond_transpose_mul_efieImpedance_mul`,
  `Papers.arxiv_2211_07704.efieProjectorPrecond_mul_efieImpedance_mul_self`,
  `Papers.arxiv_2211_07704.normScaledProjectorPrecond`,
  `Papers.arxiv_2211_07704.normScaledBand_opNorm_eq_one`.

## Source correspondence

- Section VI.A: `pseudoCond`,
  `additional_laplacian_rpow_identity`, `filteredBasisPrecond_eq_spectral`,
  `efieWaveletPrecond_transpose_mul_efieImpedance_mul`.
- Section VI.B & VII: `filteredProjectorPrecond_eq_spectral`,
  `efieProjectorPrecond_mul_efieImpedance_mul_self`, `normScaledBand_opNorm_eq_one`.

## Formalization Notes

1. **Section VI.A (`LapFiltersTAP.tex`, lines 1123–1127, 1189–1192)**: for $\alpha > 2$, displayed
   block sizes disagree with $f_{\tilde\Sigma}(i)$ (`source_block_sizes_mismatch_tetrahedronMesh`,
   `source_block_sizes_mismatch_alpha_three`).
2. **Sections VI.A, VI.B, VII (`\label{eqnolabel2}` et al.)**: telescoping sums start at $l = 2$
   instead of $l = 1$ and write upper limit $N_{X, \alpha}$ instead of $\lfloor \log_\alpha N_x
   \rfloor$ (`source_telescoping_sum_false_octahedronMesh`,
   `source_telescoping_sum_missing_finest_mode`).
-/

public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace Papers.arxiv_2211_07704

/-! ### 1. Spectral condition number of singular matrices and unitary invariance -/

section PseudoConditionNumber

/-- Singular-matrix spectral condition number $\mathrm{cond}(A) := \|A\|_2 \|A^+\|_2$
(`LapFiltersTAP.tex`, line 1072), defined using the $L^2$-operator norm
`Matrix.Norms.L2Operator`. -/
noncomputable def pseudoCond {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : ℝ := ‖A‖ * ‖A.pinv‖

theorem pseudoCond_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    pseudoCond A = ‖A‖ * ‖A.pinv‖ := by rfl

theorem pseudoCond_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : 0 ≤ pseudoCond A :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

@[simp, grind =]
theorem pseudoCond_zero {m n : ℕ} : pseudoCond (0 : Matrix (Fin m) (Fin n) ℂ) = 0 := by
  rw [pseudoCond_def, Matrix.pinv_zero, norm_zero, zero_mul]

/-- The spectral condition number of the $n \times n$ identity matrix ($n \ge 1$) is $1$,
independent of dimension $n$. -/
@[simp, grind =] theorem pseudoCond_one {n : ℕ} [NeZero n] :
    pseudoCond (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  rw [pseudoCond_def, Matrix.pinv_one, norm_one, mul_one]

/-- Left multiplication by an isometric matrix `U` (`Uᴴ * U = 1`) preserves the $L^2$-operator
norm. -/
theorem l2_opNorm_unitary_mul {l m n : ℕ} {U : Matrix (Fin l) (Fin m) ℂ}
    (hU : Uᴴ * U = 1) (A : Matrix (Fin m) (Fin n) ℂ) : ‖U * A‖ = ‖A‖ := by
  have hsq : ‖U * A‖ * ‖U * A‖ = ‖A‖ * ‖A‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      Matrix.conjTranspose_mul]
    have h : Aᴴ * Uᴴ * (U * A) = Aᴴ * A := by
      calc Aᴴ * Uᴴ * (U * A) = Aᴴ * (Uᴴ * U) * A := by simp only [Matrix.mul_assoc]
        _ = Aᴴ * A := by rw [hU, Matrix.mul_one]
    rw [h]
  nlinarith [norm_nonneg (U * A), norm_nonneg A]

/-- Right multiplication by a coisometric matrix `V` (`V * Vᴴ = 1`) preserves the $L^2$-operator
norm. -/
theorem l2_opNorm_mul_unitary {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    {V : Matrix (Fin n) (Fin l) ℂ} (hV : V * Vᴴ = 1) : ‖A * V‖ = ‖A‖ := by
  have hVt : (Vᴴ)ᴴ * Vᴴ = 1 := by simpa [Matrix.conjTranspose_conjTranspose] using hV
  rw [← Matrix.l2_opNorm_conjTranspose (A * V), Matrix.conjTranspose_mul,
    l2_opNorm_unitary_mul hVt, Matrix.l2_opNorm_conjTranspose]

private lemma pinv_unitary_mul_mul_unitary {m n : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hUtU : Uᴴ * U = 1) (A : Matrix (Fin m) (Fin n) ℂ)
    {V : Matrix (Fin n) (Fin n) ℂ} (hVVt : V * Vᴴ = 1) :
    (U * A * V).pinv = Vᴴ * A.pinv * Uᴴ := by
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

/-- Unitary conjugation invariance of the singular-matrix spectral condition number: when
`Uᴴ * U = 1` and `V * Vᴴ = 1`, `pseudoCond (U * A * V) = pseudoCond A`. -/
theorem pseudoCond_unitary_conj {m n : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hUtU : Uᴴ * U = 1) (A : Matrix (Fin m) (Fin n) ℂ)
    {V : Matrix (Fin n) (Fin n) ℂ} (hVVt : V * Vᴴ = 1) :
    pseudoCond (U * A * V) = pseudoCond A := by
  rw [pseudoCond_def, pseudoCond_def, pinv_unitary_mul_mul_unitary hUtU A hVVt,
    l2_opNorm_mul_unitary (U * A) hVVt, l2_opNorm_unitary_mul hUtU A,
    l2_opNorm_mul_unitary (Vᴴ * A.pinv)
      (by simpa [Matrix.conjTranspose_conjTranspose] using hUtU),
    l2_opNorm_unitary_mul
      (by simpa [Matrix.conjTranspose_conjTranspose] using hVVt) A.pinv]

end PseudoConditionNumber

/-! ### 2. Additional-Laplacian fractional power identity -/

section AdditionalLaplacianIdentity

/-- Pseudoinverse convention fractional power `pseudoRpow d p` on nonnegative diagonal entries:
`0` when `d = 0`, and `d ^ p` when `d ≠ 0` (so for `p < 0`,
`pseudoRpow d p = (d⁻¹) ^ (-p)`). -/
noncomputable def pseudoRpow (d p : ℝ) : ℝ := if d = 0 then 0 else d ^ p

theorem pseudoRpow_def (d p : ℝ) : pseudoRpow d p = if d = 0 then 0 else d ^ p := by rfl

@[simp, grind =] theorem pseudoRpow_zero_left (p : ℝ) : pseudoRpow 0 p = 0 := by simp [pseudoRpow]

theorem pseudoRpow_of_pos {d : ℝ} (hd : 0 < d) (p : ℝ) : pseudoRpow d p = d ^ p := by
  rw [pseudoRpow_def, ite_eq_right hd.ne']

/-- Exact additional-Laplacian fractional power identity: for any matrix
`X : Matrix (Fin N) (Fin N_x) ℝ` and any exponent `p : ℝ`
(in particular `p = 1 / 4`, where `p - 1 = -3 / 4`),
`X * (Xᵀ * X)⁺ * V_X * diag (pseudoRpow λ_X p) * V_Xᵀ =
 X * (Xᵀ * X)⁺ * (Xᵀ * X) * V_X * diag (pseudoRpow λ_X (p - 1)) * V_Xᵀ`. -/
theorem additional_laplacian_rpow_identity {N N_x : ℕ} (X : Matrix (Fin N) (Fin N_x) ℝ) (p : ℝ) :
    X * (Xᵀ * X).pinv *
        (gramEigenUnitary X * Matrix.diagonal (fun i ↦ pseudoRpow (gramEigenvalues X i) p) *
          (gramEigenUnitary X)ᵀ) =
      X * (Xᵀ * X).pinv * (Xᵀ * X) *
        (gramEigenUnitary X * Matrix.diagonal (fun i ↦ pseudoRpow (gramEigenvalues X i) (p - 1)) *
          (gramEigenUnitary X)ᵀ) := by
  have hVtV := gramEigenUnitary_transpose_mul_self X
  have hspec : (Xᵀ * X).pinv *
        (gramEigenUnitary X * Matrix.diagonal (fun i ↦ pseudoRpow (gramEigenvalues X i) p) *
          (gramEigenUnitary X)ᵀ) =
      (Xᵀ * X).pinv * (Xᵀ * X) *
        (gramEigenUnitary X * Matrix.diagonal (fun i ↦ pseudoRpow (gramEigenvalues X i) (p - 1)) *
          (gramEigenUnitary X)ᵀ) := by
    rw [pinv_gram_eq_spectral X, gram_eq_spectral X]
    have hmul : ∀ d₁ d₂ : Fin N_x → ℝ,
        (gramEigenUnitary X * Matrix.diagonal d₁ * (gramEigenUnitary X)ᵀ) *
          (gramEigenUnitary X * Matrix.diagonal d₂ * (gramEigenUnitary X)ᵀ) =
          gramEigenUnitary X * Matrix.diagonal (fun i ↦ d₁ i * d₂ i) * (gramEigenUnitary X)ᵀ := by
      intro d₁ d₂
      calc (gramEigenUnitary X * Matrix.diagonal d₁ * (gramEigenUnitary X)ᵀ) *
            (gramEigenUnitary X * Matrix.diagonal d₂ * (gramEigenUnitary X)ᵀ)
          = gramEigenUnitary X * Matrix.diagonal d₁ *
              ((gramEigenUnitary X)ᵀ * gramEigenUnitary X) *
              Matrix.diagonal d₂ * (gramEigenUnitary X)ᵀ := by simp only [Matrix.mul_assoc]
        _ = gramEigenUnitary X * (Matrix.diagonal d₁ * Matrix.diagonal d₂) *
              (gramEigenUnitary X)ᵀ := by rw [hVtV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = gramEigenUnitary X * Matrix.diagonal (fun i ↦ d₁ i * d₂ i) *
              (gramEigenUnitary X)ᵀ := by rw [Matrix.diagonal_mul_diagonal]
    rw [hmul, hmul, hmul]
    refine congrArg (fun f ↦ gramEigenUnitary X * Matrix.diagonal f * (gramEigenUnitary X)ᵀ)
      (funext fun i ↦ ?_)
    have hnonneg := gramEigenvalues_nonneg X i
    by_cases hi : gramEigenvalues X i = 0
    · simp [hi]
    · have hpos : 0 < gramEigenvalues X i := lt_of_le_of_ne hnonneg (Ne.symm hi)
      rw [pseudoRpow_of_pos hpos p, pseudoRpow_of_pos hpos (p - 1), inv_mul_cancel₀ hi, one_mul,
        sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_neg hpos.le, Real.rpow_one, mul_comm]
  calc X * (Xᵀ * X).pinv *
        (gramEigenUnitary X * Matrix.diagonal (fun i ↦ pseudoRpow (gramEigenvalues X i) p) *
          (gramEigenUnitary X)ᵀ)
      = X * ((Xᵀ * X).pinv *
          (gramEigenUnitary X * Matrix.diagonal (fun i ↦ pseudoRpow (gramEigenvalues X i) p) *
            (gramEigenUnitary X)ᵀ)) := by simp only [Matrix.mul_assoc]
    _ = X * ((Xᵀ * X).pinv * (Xᵀ * X) *
          (gramEigenUnitary X *
            Matrix.diagonal (fun i ↦ pseudoRpow (gramEigenvalues X i) (p - 1)) *
            (gramEigenUnitary X)ᵀ)) := by rw [hspec]
    _ = X * (Xᵀ * X).pinv * (Xᵀ * X) *
          (gramEigenUnitary X *
            Matrix.diagonal (fun i ↦ pseudoRpow (gramEigenvalues X i) (p - 1)) *
            (gramEigenUnitary X)ᵀ) := by simp only [Matrix.mul_assoc]

private lemma map_ofReal_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (A.map Complex.ofReal)ᵀ = Aᵀ.map Complex.ofReal := by ext i j; rfl

private lemma map_ofReal_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- Gram-normalized scalar-potential factorization (`LapFiltersTAP.tex`, line 1105): when `G` and
`G_p` are positive definite, defining `R̃ := normalizedEFIE G_p R = G_p^{-1/2} R G_p^{-1/2}` yields
`normalizedEFIE G (efieScalarPotential Σ R) = efieScalarPotential (primalNormStar G Σ G_p) R̃`. -/
theorem normalizedEFIE_efieScalarPotential {N N_S : ℕ}
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosDef)
    (Smat : Matrix (Fin N) (Fin N_S) ℝ)
    {G_p : Matrix (Fin N_S) (Fin N_S) ℝ} (hGp : G_p.PosDef)
    (R : Matrix (Fin N_S) (Fin N_S) ℂ) :
    normalizedEFIE G (efieScalarPotential Smat R) =
      efieScalarPotential (primalNormStar G Smat G_p) (normalizedEFIE G_p R) := by
  have hsymG : (CFC.sqrt G)⁻¹ᵀ = (CFC.sqrt G)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      hG.posDef_cfc_sqrt.isHermitian.eq]
  have hsymGp : (CFC.sqrt G_p)ᵀ = CFC.sqrt G_p := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hGp.posDef_cfc_sqrt.isHermitian.eq]
  have hGp_right : CFC.sqrt G_p * (CFC.sqrt G_p)⁻¹ = 1 := hGp.cfc_sqrt_mul_inv_cfc_sqrt
  have hGp_left : (CFC.sqrt G_p)⁻¹ * CFC.sqrt G_p = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hGp.posDef_cfc_sqrt.det_pos.ne')
  have hmap_one : (1 : Matrix (Fin N_S) (Fin N_S) ℝ).map Complex.ofReal = 1 := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have htr_norm : (primalNormStar G Smat G_p)ᵀ = CFC.sqrt G_p * Smatᵀ * (CFC.sqrt G)⁻¹ := by
    rw [primalNormStar_def, Matrix.transpose_mul, Matrix.transpose_mul, hsymGp, hsymG,
      Matrix.mul_assoc]
  rw [efieScalarPotential_def, efieScalarPotential_def, normalizedEFIE_def, normalizedEFIE_def]
  dsimp only
  rw [map_ofReal_transpose, map_ofReal_transpose, htr_norm, primalNormStar_def, map_ofReal_mul,
    map_ofReal_mul, map_ofReal_mul, map_ofReal_mul]
  have hc_right : (CFC.sqrt G_p).map Complex.ofReal * (CFC.sqrt G_p)⁻¹.map Complex.ofReal = 1 :=
    by rw [← map_ofReal_mul, hGp_right, hmap_one]
  have hc_left : (CFC.sqrt G_p)⁻¹.map Complex.ofReal * (CFC.sqrt G_p).map Complex.ofReal = 1 :=
    by rw [← map_ofReal_mul, hGp_left, hmap_one]
  symm
  calc (((CFC.sqrt G)⁻¹).map Complex.ofReal * Smat.map Complex.ofReal *
          (CFC.sqrt G_p).map Complex.ofReal) *
        (((CFC.sqrt G_p)⁻¹).map Complex.ofReal * R * ((CFC.sqrt G_p)⁻¹).map Complex.ofReal) *
        ((CFC.sqrt G_p).map Complex.ofReal * Smatᵀ.map Complex.ofReal *
          ((CFC.sqrt G)⁻¹).map Complex.ofReal)
      = ((CFC.sqrt G)⁻¹).map Complex.ofReal * Smat.map Complex.ofReal *
          ((CFC.sqrt G_p).map Complex.ofReal * ((CFC.sqrt G_p)⁻¹).map Complex.ofReal) * R *
          (((CFC.sqrt G_p)⁻¹).map Complex.ofReal * (CFC.sqrt G_p).map Complex.ofReal) *
          Smatᵀ.map Complex.ofReal * ((CFC.sqrt G)⁻¹).map Complex.ofReal := by
          simp only [Matrix.mul_assoc]
    _ = ((CFC.sqrt G)⁻¹).map Complex.ofReal *
          (Smat.map Complex.ofReal * R * Smatᵀ.map Complex.ofReal) *
          ((CFC.sqrt G)⁻¹).map Complex.ofReal := by
          rw [hc_right, hc_left]; simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- Pseudoinverse compression of `efieScalarPotential` (`LapFiltersTAP.tex`, line 1105):
`((Σᵀ Σ)⁺ Σᵀ) T_h (Σ (Σᵀ Σ)⁺) = P * R * P` where `P = (Σᵀ Σ)⁺ (Σᵀ Σ)` is the orthogonal projector
onto `(ker Σ)⊥` (equal to `R` itself when `Σᵀ Σ` is invertible, e.g. after removing redundant
columns). -/
theorem efieScalarPotential_pinv_compression {N N_S : ℕ}
    (Smat : Matrix (Fin N) (Fin N_S) ℝ) (R : Matrix (Fin N_S) (Fin N_S) ℂ) :
    let P : Matrix (Fin N_S) (Fin N_S) ℂ :=
      ((Smatᵀ * Smat).pinv * (Smatᵀ * Smat)).map Complex.ofReal
    ((Smatᵀ * Smat).pinv * Smatᵀ).map Complex.ofReal * efieScalarPotential Smat R *
        (Smat * (Smatᵀ * Smat).pinv).map Complex.ofReal = P * R * P := by
  intro P
  have hcomm : (Smatᵀ * Smat) * (Smatᵀ * Smat).pinv = (Smatᵀ * Smat).pinv * (Smatᵀ * Smat) := by
    rcases Matrix.isMoorePenroseInverse_pinv (Smatᵀ * Smat) with ⟨_, _, h3, _⟩
    have hsym_gram : (Smatᵀ * Smat)ᵀ = Smatᵀ * Smat := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hsym_pinv : (Smatᵀ * Smat).pinvᵀ = (Smatᵀ * Smat).pinv := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.pinv_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, hsym_gram]
    have h3T : ((Smatᵀ * Smat) * (Smatᵀ * Smat).pinv)ᵀ = (Smatᵀ * Smat) * (Smatᵀ * Smat).pinv := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h3
    calc (Smatᵀ * Smat) * (Smatᵀ * Smat).pinv
        = ((Smatᵀ * Smat) * (Smatᵀ * Smat).pinv)ᵀ := h3T.symm
      _ = (Smatᵀ * Smat).pinvᵀ * (Smatᵀ * Smat)ᵀ := Matrix.transpose_mul _ _
      _ = (Smatᵀ * Smat).pinv * (Smatᵀ * Smat) := by rw [hsym_pinv, hsym_gram]
  rw [efieScalarPotential_def, map_ofReal_transpose, map_ofReal_mul, map_ofReal_mul]
  calc (Smatᵀ * Smat).pinv.map Complex.ofReal * Smatᵀ.map Complex.ofReal *
          (Smat.map Complex.ofReal * R * Smatᵀ.map Complex.ofReal) *
          (Smat.map Complex.ofReal * (Smatᵀ * Smat).pinv.map Complex.ofReal)
      = ((Smatᵀ * Smat).pinv.map Complex.ofReal *
            (Smatᵀ.map Complex.ofReal * Smat.map Complex.ofReal)) * R *
          ((Smatᵀ.map Complex.ofReal * Smat.map Complex.ofReal) *
            (Smatᵀ * Smat).pinv.map Complex.ofReal) := by simp only [Matrix.mul_assoc]
    _ = P * R * P := by
          rw [← map_ofReal_mul Smatᵀ Smat, ← map_ofReal_mul (Smatᵀ * Smat).pinv (Smatᵀ * Smat),
            ← map_ofReal_mul (Smatᵀ * Smat) (Smatᵀ * Smat).pinv, hcomm]

end AdditionalLaplacianIdentity

/-! ### 3. Logarithmic eigenvalue sampling and telescoping band preconditioners -/

section LogarithmicTelescoping

/-- 0-based logarithmic sampling index
$f_{N_x, \alpha}(i) := N_x - \alpha^{\lfloor \log_\alpha(N_x - i) \rfloor}$ for `i : Fin N_x` and
base `α ≥ 2`, matching the 1-based source formula
$f(i_1) = N_x - \alpha^{\lfloor \log_\alpha(N_x - i_1 + 1) \rfloor} + 1$ under $i_1 = i + 1$. -/
def logSampleIndex {N_x : ℕ} (α : ℕ) (hα : 1 < α) (i : Fin N_x) : Fin N_x :=
  have hpos : N_x - (i : ℕ) ≠ 0 := by omega
  have hle : α ^ Nat.log α (N_x - (i : ℕ)) ≤ N_x - (i : ℕ) := Nat.pow_log_le_self α hpos
  have hp_pos : 0 < α ^ Nat.log α (N_x - (i : ℕ)) := Nat.pow_pos (by omega)
  ⟨N_x - α ^ Nat.log α (N_x - (i : ℕ)), by omega⟩

theorem logSampleIndex_val {N_x : ℕ} (α : ℕ) (hα : 1 < α) (i : Fin N_x) :
    (logSampleIndex α hα i : ℕ) = N_x - α ^ Nat.log α (N_x - (i : ℕ)) := by rfl

/-- For every `i : Fin N_x`, `i ≤ logSampleIndex α hα i`. -/
theorem le_logSampleIndex {N_x : ℕ} (α : ℕ) (hα : 1 < α) (i : Fin N_x) :
    i ≤ logSampleIndex α hα i := by
  change (i : ℕ) ≤ N_x - α ^ Nat.log α (N_x - (i : ℕ))
  have hpos : N_x - (i : ℕ) ≠ 0 := by omega
  have hle : α ^ Nat.log α (N_x - (i : ℕ)) ≤ N_x - (i : ℕ) := Nat.pow_log_le_self α hpos; omega

/-- Ordered Gram eigenvalues `gramEigenvalues X` are antitone, so
`gramEigenvalues X (logSampleIndex α hα i) ≤ gramEigenvalues X i`. -/
theorem gramEigenvalues_logSampleIndex_le {N N_x : ℕ} (X : Matrix (Fin N) (Fin N_x) ℝ)
    (α : ℕ) (hα : 1 < α) (i : Fin N_x) :
    gramEigenvalues X (logSampleIndex α hα i) ≤ gramEigenvalues X i :=
  gramEigenvalues_antitone X (le_logSampleIndex α hα i)

/-- Logarithmically sampled eigenvalue vector
`D_{X, α}(i) := gramEigenvalues X (logSampleIndex α hα i)`. -/
noncomputable def logSampledEigenvalues {N N_x : ℕ} (X : Matrix (Fin N) (Fin N_x) ℝ)
    (α : ℕ) (hα : 1 < α) (i : Fin N_x) : ℝ := gramEigenvalues X (logSampleIndex α hα i)

theorem logSampledEigenvalues_def {N N_x : ℕ} (X : Matrix (Fin N) (Fin N_x) ℝ)
    (α : ℕ) (hα : 1 < α) (i : Fin N_x) :
    logSampledEigenvalues X α hα i = gramEigenvalues X (logSampleIndex α hα i) := by rfl

/-- Logarithmic staircase bound `logSampledEigenvalues X α hα i ≤ gramEigenvalues X i`. -/
theorem logSampledEigenvalues_le {N N_x : ℕ} (X : Matrix (Fin N) (Fin N_x) ℝ)
    (α : ℕ) (hα : 1 < α) (i : Fin N_x) :
    logSampledEigenvalues X α hα i ≤ gramEigenvalues X i :=
  gramEigenvalues_logSampleIndex_le X α hα i

/-- Telescoping filtered-basis preconditioner over bands `l ∈ Finset.Icc 1 (Nat.log α N_x)` with
remainder cutoff `α ^ Nat.log α N_x - 1`:
$$\sum_{l=1}^{\lfloor \log_\alpha N_x \rfloor} w_{l-1} (X_{\alpha^l - 1} - X_{\alpha^{l-1} - 1})
  + w_{\lfloor \log_\alpha N_x \rfloor} (X - X_{\alpha^{\lfloor \log_\alpha N_x \rfloor} - 1}),$$
where $w_k = \mathrm{pseudoRpow}(\lambda_{N_x - \alpha^k}, p)$ (for instance $p = -3/4$ for
$\tilde\Sigma_{\mathrm{p}, \alpha}$ and $p = -1/4$ for $\tilde\Lambda_{\mathrm{p}, \alpha}$). -/
noncomputable def filteredBasisPrecond {N N_x : ℕ} (X : Matrix (Fin N) (Fin N_x) ℝ)
    (α : ℕ) (hα : 1 < α) (p : ℝ) : Matrix (Fin N) (Fin N_x) ℝ :=
  let L := Nat.log α N_x
  let w : ℕ → ℝ := fun k ↦
    if hk : α ^ k ≤ N_x then
      have hp : 0 < α ^ k := Nat.pow_pos (by omega)
      pseudoRpow (gramEigenvalues X ⟨N_x - α ^ k, by omega⟩) p
    else 0
  (∑ l ∈ Finset.Icc 1 L,
      w (l - 1) • (filteredLoopStar X (α ^ l - 1) - filteredLoopStar X (α ^ (l - 1) - 1))) +
    w L • (X - filteredLoopStar X (α ^ L - 1))

/-- Telescoping quasi-Helmholtz filter preconditioner over bands `l ∈ Finset.Icc 1 (Nat.log α N_x)`
with remainder cutoff `α ^ Nat.log α N_x - 1`:
$$Q_{p, \alpha}^X := \sum_{l=1}^{\lfloor \log_\alpha N_x \rfloor}
    w_{l-1} (P_{\alpha^l - 1}^X - P_{\alpha^{l-1} - 1}^X)
  + w_{\lfloor \log_\alpha N_x \rfloor}
    (P^X - P_{\alpha^{\lfloor \log_\alpha N_x \rfloor} - 1}^X),$$
where $p = -1/4$ for $Q_{\mathrm{p}, \alpha}^\Sigma$ and $p = 1/4$ for
$Q_{\mathrm{p}, \alpha}^\Lambda$. -/
noncomputable def filteredProjectorPrecond {N N_x : ℕ} (X : Matrix (Fin N) (Fin N_x) ℝ)
    (α : ℕ) (hα : 1 < α) (p : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  let L := Nat.log α N_x
  let w : ℕ → ℝ := fun k ↦
    if hk : α ^ k ≤ N_x then
      have hp : 0 < α ^ k := Nat.pow_pos (by omega)
      pseudoRpow (gramEigenvalues X ⟨N_x - α ^ k, by omega⟩) p
    else 0
  (∑ l ∈ Finset.Icc 1 L,
      w (l - 1) • (starFilter X (α ^ l - 1) - starFilter X (α ^ (l - 1) - 1))) +
    w L • (starProjector X - starFilter X (α ^ L - 1))

private lemma scalar_telescoping_log_identity {N_x : ℕ} (α : ℕ) (hα : 1 < α)
    (g : Fin N_x → ℝ) (i : Fin N_x) :
    let L := Nat.log α N_x
    let w : ℕ → ℝ := fun k ↦
      if hk : α ^ k ≤ N_x then
        have hp : 0 < α ^ k := Nat.pow_pos (by omega)
        g ⟨N_x - α ^ k, by omega⟩
      else 0
    let mask : ℕ → ℝ := fun n ↦ if N_x - n ≤ (i : ℕ) then 1 else 0
    (∑ l ∈ Finset.Icc 1 L, w (l - 1) * (mask (α ^ l - 1) - mask (α ^ (l - 1) - 1))) +
      w L * (1 - mask (α ^ L - 1)) = g (logSampleIndex α hα i) := by
  intro L w mask
  have hNx : N_x ≠ 0 := by have := i.isLt; omega
  have hm_pos : N_x - (i : ℕ) ≠ 0 := by omega
  let k₀ := Nat.log α (N_x - (i : ℕ))
  have hk₀_le_L : k₀ ≤ L := Nat.log_mono_right (by omega)
  have hpow_le : α ^ k₀ ≤ N_x - (i : ℕ) := Nat.pow_log_le_self α hm_pos
  have hlt_pow : N_x - (i : ℕ) < α ^ (k₀ + 1) := Nat.lt_pow_succ_log_self hα _
  have hpowL_le : α ^ L ≤ N_x := Nat.pow_log_le_self α hNx
  have hmask_iff : ∀ k : ℕ, (N_x - (α ^ k - 1) ≤ (i : ℕ)) ↔ N_x - (i : ℕ) < α ^ k := by
    intro k
    have hp : 1 ≤ α ^ k := Nat.one_le_pow k α (by omega)
    omega
  by_cases hkL : k₀ = L
  · have hsum0 : ∑ l ∈ Finset.Icc 1 L, w (l - 1) * (mask (α ^ l - 1) - mask (α ^ (l - 1) - 1)) =
        0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      rw [Finset.mem_Icc] at hl
      have hl_le : α ^ l ≤ α ^ k₀ := by rw [hkL]; exact Nat.pow_le_pow_right (by omega) hl.2
      have hl1_le : α ^ (l - 1) ≤ α ^ k₀ := by
        rw [hkL]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have hm1 : ¬ (N_x - (α ^ l - 1) ≤ (i : ℕ)) := by rw [hmask_iff]; omega
      have hm2 : ¬ (N_x - (α ^ (l - 1) - 1) ≤ (i : ℕ)) := by rw [hmask_iff]; omega
      dsimp [mask]
      rw [ite_eq_right hm1, ite_eq_right hm2, sub_self, mul_zero]
    have hmL : ¬ (N_x - (α ^ L - 1) ≤ (i : ℕ)) := by
      rw [hmask_iff, ← hkL]; omega
    rw [hsum0, zero_add]
    dsimp [mask, w]
    rw [ite_eq_right hmL, sub_zero, mul_one, dite_eq_left hpowL_le]
    congr 1; apply Fin.ext
    simp [logSampleIndex_val, ← hkL, k₀]
  · have hk₀_lt_L : k₀ < L := lt_of_le_of_ne hk₀_le_L hkL
    have hmL : N_x - (α ^ L - 1) ≤ (i : ℕ) := by
      rw [hmask_iff]
      exact lt_of_lt_of_le hlt_pow (Nat.pow_le_pow_right (by omega) hk₀_lt_L)
    have hrem0 : w L * (1 - mask (α ^ L - 1)) = 0 := by
      dsimp [mask]; rw [ite_eq_left hmL, sub_self, mul_zero]
    rw [hrem0, add_zero, Finset.sum_eq_single (k₀ + 1)]
    · have hm_hi : N_x - (α ^ (k₀ + 1) - 1) ≤ (i : ℕ) := (hmask_iff (k₀ + 1)).mpr hlt_pow
      have hm_lo : ¬ (N_x - (α ^ k₀ - 1) ≤ (i : ℕ)) := by rw [hmask_iff]; omega
      have hw_k₀ : w (k₀ + 1 - 1) = w k₀ := rfl
      rw [hw_k₀]
      dsimp [mask, w]
      have hk₀_Nx : α ^ k₀ ≤ N_x := le_trans hpow_le (Nat.sub_le _ _)
      rw [ite_eq_left hm_hi, ite_eq_right hm_lo, sub_zero, mul_one, dite_eq_left hk₀_Nx]
      rfl
    · intro l hl hne
      rw [Finset.mem_Icc] at hl
      rcases lt_trichotomy l (k₀ + 1) with hlt | heq | hgt
      · have hl_le : α ^ l ≤ α ^ k₀ := Nat.pow_le_pow_right (by omega) (by omega)
        have hl1_le : α ^ (l - 1) ≤ α ^ k₀ := Nat.pow_le_pow_right (by omega) (by omega)
        have hm1 : ¬ (N_x - (α ^ l - 1) ≤ (i : ℕ)) := by rw [hmask_iff]; omega
        have hm2 : ¬ (N_x - (α ^ (l - 1) - 1) ≤ (i : ℕ)) := by rw [hmask_iff]; omega
        dsimp [mask]; rw [ite_eq_right hm1, ite_eq_right hm2, sub_self, mul_zero]
      · exact False.elim (hne heq)
      · have hk1_le : α ^ (k₀ + 1) ≤ α ^ (l - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hk2_le : α ^ (k₀ + 1) ≤ α ^ l := Nat.pow_le_pow_right (by omega) (by omega)
        have hm1 : N_x - (α ^ l - 1) ≤ (i : ℕ) :=
          (hmask_iff l).mpr (lt_of_lt_of_le hlt_pow hk2_le)
        have hm2 : N_x - (α ^ (l - 1) - 1) ≤ (i : ℕ) :=
          (hmask_iff (l - 1)).mpr (lt_of_lt_of_le hlt_pow hk1_le)
        dsimp [mask]; rw [ite_eq_left hm1, ite_eq_left hm2, sub_self, mul_zero]
    · intro hmem
      exfalso; apply hmem; rw [Finset.mem_Icc]; omega

/-- Exact spectral-to-telescoping identity for `filteredBasisPrecond`:
`filteredBasisPrecond X α hα p =
 X * (Xᵀ * X)⁺ * (Xᵀ * X) * V_X * diag (pseudoRpow (D_{X, α} i) p) * V_Xᵀ`. -/
theorem filteredBasisPrecond_eq_spectral {N N_x : ℕ} (X : Matrix (Fin N) (Fin N_x) ℝ)
    (α : ℕ) (hα : 1 < α) (p : ℝ) :
    filteredBasisPrecond X α hα p =
      X * (Xᵀ * X).pinv * (Xᵀ * X) *
        (gramEigenUnitary X *
          Matrix.diagonal (fun i ↦ pseudoRpow (logSampledEigenvalues X α hα i) p) *
          (gramEigenUnitary X)ᵀ) := by
  let L := Nat.log α N_x
  let g : Fin N_x → ℝ := fun j ↦ pseudoRpow (gramEigenvalues X j) p
  let w : ℕ → ℝ := fun k ↦
    if hk : α ^ k ≤ N_x then
      have hp : 0 < α ^ k := Nat.pow_pos (by omega)
      g ⟨N_x - α ^ k, by omega⟩
    else 0
  have hX_id : X = X * (Xᵀ * X).pinv * (Xᵀ * X) := by
    have h := filteredLoopStar_of_le X (le_rfl : N_x ≤ N_x)
    rw [filteredLoopStar_def, filteredGram_of_le X le_rfl] at h
    exact h.symm
  have hfilt : ∀ n : ℕ, filteredLoopStar X n =
      (X * (Xᵀ * X).pinv) *
        (gramEigenUnitary X * Matrix.diagonal (fun i : Fin N_x ↦
          gramEigenvalues X i * (if N_x - n ≤ (i : ℕ) then 1 else 0)) * (gramEigenUnitary X)ᵀ) := by
    intro n
    rw [filteredLoopStar_def, filteredGram_def]
    congr 1
    refine congrArg (fun f ↦ gramEigenUnitary X * Matrix.diagonal f * (gramEigenUnitary X)ᵀ)
      (funext fun i ↦ ?_)
    rw [filteredSingularDiag_sq]; split_ifs <;> ring
  have hX_spec : X = (X * (Xᵀ * X).pinv) *
      (gramEigenUnitary X * Matrix.diagonal (fun i : Fin N_x ↦ gramEigenvalues X i * 1) *
        (gramEigenUnitary X)ᵀ) := by
    calc X = (X * (Xᵀ * X).pinv) * (Xᵀ * X) := hX_id
      _ = (X * (Xᵀ * X).pinv) *
            (gramEigenUnitary X * Matrix.diagonal (gramEigenvalues X) * (gramEigenUnitary X)ᵀ) :=
          congrArg (fun M ↦ (X * (Xᵀ * X).pinv) * M) (gram_eq_spectral X)
      _ = _ := congrArg (fun f ↦ (X * (Xᵀ * X).pinv) *
          (gramEigenUnitary X * Matrix.diagonal f * (gramEigenUnitary X)ᵀ))
          (funext fun i ↦ (mul_one _).symm)
  have hrhs : X * (Xᵀ * X).pinv * (Xᵀ * X) *
      (gramEigenUnitary X *
        Matrix.diagonal (fun i ↦ pseudoRpow (logSampledEigenvalues X α hα i) p) *
        (gramEigenUnitary X)ᵀ) =
      (X * (Xᵀ * X).pinv) *
        (gramEigenUnitary X * Matrix.diagonal (fun i : Fin N_x ↦
          gramEigenvalues X i * g (logSampleIndex α hα i)) * (gramEigenUnitary X)ᵀ) := by
    calc X * (Xᵀ * X).pinv * (Xᵀ * X) *
          (gramEigenUnitary X *
            Matrix.diagonal (fun i ↦ pseudoRpow (logSampledEigenvalues X α hα i) p) *
            (gramEigenUnitary X)ᵀ)
        = (X * (Xᵀ * X).pinv) * ((Xᵀ * X) *
            (gramEigenUnitary X * Matrix.diagonal (fun i ↦ g (logSampleIndex α hα i)) *
              (gramEigenUnitary X)ᵀ)) := by
            simp only [Matrix.mul_assoc, g, logSampledEigenvalues_def]
      _ = (X * (Xᵀ * X).pinv) *
            (gramEigenUnitary X * Matrix.diagonal (fun i : Fin N_x ↦
              gramEigenvalues X i * g (logSampleIndex α hα i)) * (gramEigenUnitary X)ᵀ) := by
            congr 1
            rw [gram_eq_spectral X]
            calc (gramEigenUnitary X * Matrix.diagonal (gramEigenvalues X) *
                    (gramEigenUnitary X)ᵀ) *
                  (gramEigenUnitary X * Matrix.diagonal (fun i ↦ g (logSampleIndex α hα i)) *
                    (gramEigenUnitary X)ᵀ)
                = gramEigenUnitary X * Matrix.diagonal (gramEigenvalues X) *
                    ((gramEigenUnitary X)ᵀ * gramEigenUnitary X) *
                    Matrix.diagonal (fun i ↦ g (logSampleIndex α hα i)) *
                    (gramEigenUnitary X)ᵀ := by simp only [Matrix.mul_assoc]
              _ = gramEigenUnitary X *
                    (Matrix.diagonal (gramEigenvalues X) *
                      Matrix.diagonal (fun i ↦ g (logSampleIndex α hα i))) *
                    (gramEigenUnitary X)ᵀ := by
                    rw [gramEigenUnitary_transpose_mul_self, Matrix.mul_one]
                    simp only [Matrix.mul_assoc]
              _ = _ := by rw [Matrix.diagonal_mul_diagonal]
  rw [hrhs]
  dsimp [filteredBasisPrecond]
  change (∑ l ∈ Finset.Icc 1 L,
      w (l - 1) • (filteredLoopStar X (α ^ l - 1) - filteredLoopStar X (α ^ (l - 1) - 1))) +
      w L • (X - filteredLoopStar X (α ^ L - 1)) = _
  have hterm : ∀ a b : ℕ, (c : ℝ) →
      c • (filteredLoopStar X a - filteredLoopStar X b) =
      (X * (Xᵀ * X).pinv) * (gramEigenUnitary X * Matrix.diagonal (fun i : Fin N_x ↦
        gramEigenvalues X i * (c * ((if N_x - a ≤ (i : ℕ) then (1 : ℝ) else 0) -
          (if N_x - b ≤ (i : ℕ) then 1 else 0)))) * (gramEigenUnitary X)ᵀ) := by
    intro a b c
    rw [hfilt a, hfilt b, ← Matrix.mul_sub, ← Matrix.mul_smul]
    congr 1
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    ext r s
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> ring
  have hrem_term : w L • (X - filteredLoopStar X (α ^ L - 1)) =
      (X * (Xᵀ * X).pinv) * (gramEigenUnitary X * Matrix.diagonal (fun i : Fin N_x ↦
        gramEigenvalues X i * (w L * (1 - (if N_x - (α ^ L - 1) ≤ (i : ℕ) then 1 else 0)))) *
        (gramEigenUnitary X)ᵀ) := by
    have hdiff : X - filteredLoopStar X (α ^ L - 1) =
        (X * (Xᵀ * X).pinv) * (gramEigenUnitary X * Matrix.diagonal (fun i : Fin N_x ↦
          gramEigenvalues X i * 1 -
            gramEigenvalues X i * (if N_x - (α ^ L - 1) ≤ (i : ℕ) then 1 else 0)) *
          (gramEigenUnitary X)ᵀ) := by
      exact (congrArg₂ HSub.hSub hX_spec (hfilt (α ^ L - 1))).trans
        (by rw [← Matrix.mul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub])
    rw [hdiff, ← Matrix.mul_smul]
    congr 1
    ext r s
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> ring
  simp_rw [hterm, hrem_term]
  rw [← Matrix.mul_sum, ← Matrix.mul_add]
  congr 1
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.add_mul, ← Matrix.mul_add]
  congr 1; congr 1
  ext i j
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, ← Finset.mul_sum, ← mul_add]
    congr 1
    exact scalar_telescoping_log_identity α hα g i
  · simp [hij]

/-- Exact spectral-to-telescoping identity for `filteredProjectorPrecond`:
`filteredProjectorPrecond X α hα p =
 X * (Xᵀ * X)⁺ * V_X * diag (pseudoRpow (D_{X, α} i) p) * V_Xᵀ * Xᵀ`. -/
theorem filteredProjectorPrecond_eq_spectral {N N_x : ℕ} (X : Matrix (Fin N) (Fin N_x) ℝ)
    (α : ℕ) (hα : 1 < α) (p : ℝ) :
    filteredProjectorPrecond X α hα p =
      X * (Xᵀ * X).pinv *
        (gramEigenUnitary X *
          Matrix.diagonal (fun i ↦ pseudoRpow (logSampledEigenvalues X α hα i) p) *
          (gramEigenUnitary X)ᵀ) * Xᵀ := by
  let L := Nat.log α N_x
  let g : Fin N_x → ℝ := fun j ↦ pseudoRpow (gramEigenvalues X j) p
  let w : ℕ → ℝ := fun k ↦
    if hk : α ^ k ≤ N_x then
      have hp : 0 < α ^ k := Nat.pow_pos (by omega)
      g ⟨N_x - α ^ k, by omega⟩
    else 0
  have hfilt : ∀ n : ℕ, starFilter X n =
      X * ((gramEigenUnitary X * Matrix.diagonal (fun i : Fin N_x ↦
        (gramEigenvalues X i)⁻¹ * (if N_x - n ≤ (i : ℕ) then 1 else 0)) *
        (gramEigenUnitary X)ᵀ) * Xᵀ) := by
    intro n
    rw [starFilter_def, pinv_filteredGram, Matrix.mul_assoc]
    congr 1; congr 1
    refine congrArg (fun f ↦ gramEigenUnitary X * Matrix.diagonal f * (gramEigenUnitary X)ᵀ)
      (funext fun i ↦ ?_)
    rw [filteredSingularDiag_sq]; split_ifs <;> simp
  have hproj : starProjector X =
      X * ((gramEigenUnitary X * Matrix.diagonal (fun i : Fin N_x ↦
        (gramEigenvalues X i)⁻¹ * 1) * (gramEigenUnitary X)ᵀ) * Xᵀ) := by
    rw [starProjector_def, pinv_gram_eq_spectral, Matrix.mul_assoc]
    congr 1; congr 1
    exact congrArg (fun f ↦ gramEigenUnitary X * Matrix.diagonal f * (gramEigenUnitary X)ᵀ)
      (funext fun i ↦ (mul_one _).symm)
  have hmid : (Xᵀ * X).pinv *
      (gramEigenUnitary X *
        Matrix.diagonal (fun i ↦ pseudoRpow (logSampledEigenvalues X α hα i) p) *
        (gramEigenUnitary X)ᵀ) =
      gramEigenUnitary X * Matrix.diagonal (fun i : Fin N_x ↦
        (gramEigenvalues X i)⁻¹ * g (logSampleIndex α hα i)) * (gramEigenUnitary X)ᵀ := by
    rw [pinv_gram_eq_spectral X]
    calc (gramEigenUnitary X * Matrix.diagonal (fun i ↦ (gramEigenvalues X i)⁻¹) *
            (gramEigenUnitary X)ᵀ) *
          (gramEigenUnitary X *
            Matrix.diagonal (fun i ↦ pseudoRpow (logSampledEigenvalues X α hα i) p) *
            (gramEigenUnitary X)ᵀ)
        = gramEigenUnitary X * Matrix.diagonal (fun i ↦ (gramEigenvalues X i)⁻¹) *
            ((gramEigenUnitary X)ᵀ * gramEigenUnitary X) *
            Matrix.diagonal (fun i ↦ g (logSampleIndex α hα i)) *
            (gramEigenUnitary X)ᵀ := by
            simp only [Matrix.mul_assoc, g, logSampledEigenvalues_def]
      _ = gramEigenUnitary X *
            (Matrix.diagonal (fun i ↦ (gramEigenvalues X i)⁻¹) *
              Matrix.diagonal (fun i ↦ g (logSampleIndex α hα i))) *
            (gramEigenUnitary X)ᵀ := by
            rw [gramEigenUnitary_transpose_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.diagonal_mul_diagonal]
  have hrhs : X * (Xᵀ * X).pinv *
      (gramEigenUnitary X *
        Matrix.diagonal (fun i ↦ pseudoRpow (logSampledEigenvalues X α hα i) p) *
        (gramEigenUnitary X)ᵀ) * Xᵀ =
      X * ((gramEigenUnitary X * Matrix.diagonal (fun i : Fin N_x ↦
        (gramEigenvalues X i)⁻¹ * g (logSampleIndex α hα i)) * (gramEigenUnitary X)ᵀ) * Xᵀ) := by
    calc X * (Xᵀ * X).pinv *
          (gramEigenUnitary X *
            Matrix.diagonal (fun i ↦ pseudoRpow (logSampledEigenvalues X α hα i) p) *
            (gramEigenUnitary X)ᵀ) * Xᵀ
        = X * (((Xᵀ * X).pinv *
            (gramEigenUnitary X *
              Matrix.diagonal (fun i ↦ pseudoRpow (logSampledEigenvalues X α hα i) p) *
              (gramEigenUnitary X)ᵀ)) * Xᵀ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hmid]
  rw [hrhs]
  dsimp [filteredProjectorPrecond]
  change (∑ l ∈ Finset.Icc 1 L,
      w (l - 1) • (starFilter X (α ^ l - 1) - starFilter X (α ^ (l - 1) - 1))) +
      w L • (starProjector X - starFilter X (α ^ L - 1)) = _
  have hterm : ∀ a b : ℕ, (c : ℝ) →
      c • (starFilter X a - starFilter X b) =
      X * ((gramEigenUnitary X * Matrix.diagonal (fun i : Fin N_x ↦
        (gramEigenvalues X i)⁻¹ * (c * ((if N_x - a ≤ (i : ℕ) then (1 : ℝ) else 0) -
          (if N_x - b ≤ (i : ℕ) then 1 else 0)))) * (gramEigenUnitary X)ᵀ) * Xᵀ) := by
    intro a b c
    rw [hfilt a, hfilt b, ← Matrix.mul_sub, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.smul_mul]
    congr 1; congr 1
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    ext r s
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> ring
  have hrem_term : w L • (starProjector X - starFilter X (α ^ L - 1)) =
      X * ((gramEigenUnitary X * Matrix.diagonal (fun i : Fin N_x ↦
        (gramEigenvalues X i)⁻¹ * (w L * (1 - (if N_x - (α ^ L - 1) ≤ (i : ℕ) then 1 else 0)))) *
        (gramEigenUnitary X)ᵀ) * Xᵀ) := by
    rw [hproj, hfilt (α ^ L - 1), ← Matrix.mul_sub, ← Matrix.mul_smul, ← Matrix.sub_mul,
      ← Matrix.smul_mul]
    congr 1; congr 1
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    ext r s
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> ring
  simp_rw [hterm, hrem_term]
  rw [← Matrix.mul_sum, ← Matrix.mul_add]
  congr 1
  rw [← Matrix.sum_mul, ← Matrix.add_mul]
  congr 1
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.add_mul, ← Matrix.mul_add]
  congr 1; congr 1
  ext i j
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, ← Finset.mul_sum, ← mul_add]
    congr 1
    exact scalar_telescoping_log_identity α hα g i
  · simp [hij]

/-! ### 4. Compiling source discrepancy counterexamples for Section VI -/

/-- Genuine 3D mesh comparison on `tetrahedronMesh` (`N_S = 4`, `gramEigenvalues Σ = ![4, 4, 4, 0]`)
for `α = 3`: the programmatic sampling vector `logSampledEigenvalues Σ 3 _` equals `![4, 4, 0, 0]`,
whereas the displayed block-diagonal formula (lines 1123–1127, with `N_rem = 3` copies of `λ_1 = 4`
and `1` copy of `λ_3 = 0`) yields `![4, 4, 4, 0] ≠ logSampledEigenvalues Σ 3 _`. -/
theorem source_block_sizes_mismatch_tetrahedronMesh :
    let Smat := tetrahedronMesh.starMatrix
    logSampledEigenvalues Smat 3 (by decide) = ![4, 4, 0, 0] ∧
      (![gramEigenvalues Smat 1, gramEigenvalues Smat 1, gramEigenvalues Smat 1,
          gramEigenvalues Smat 3] : Fin 4 → ℝ) ≠
        logSampledEigenvalues Smat 3 (by decide) := by
  intro Smat
  have heig : gramEigenvalues Smat = ![4, 4, 4, 0] := gramEigenvalues_tetrahedronMesh_starMatrix
  have hval : logSampledEigenvalues Smat 3 (by decide) = ![4, 4, 0, 0] := by
    funext i
    rw [logSampledEigenvalues_def, heig]
    fin_cases i
    · change (![4, 4, 4, 0] : Fin 4 → ℝ) (logSampleIndex 3 (by decide) 0) = 4
      rw [show logSampleIndex 3 (by decide) (0 : Fin 4) = 1 by decide]; rfl
    · change (![4, 4, 4, 0] : Fin 4 → ℝ) (logSampleIndex 3 (by decide) 1) = 4
      rw [show logSampleIndex 3 (by decide) (1 : Fin 4) = 1 by decide]; rfl
    · change (![4, 4, 4, 0] : Fin 4 → ℝ) (logSampleIndex 3 (by decide) 2) = 0
      rw [show logSampleIndex 3 (by decide) (2 : Fin 4) = 3 by decide]; rfl
    · change (![4, 4, 4, 0] : Fin 4 → ℝ) (logSampleIndex 3 (by decide) 3) = 0
      rw [show logSampleIndex 3 (by decide) (3 : Fin 4) = 3 by decide]; rfl
  refine ⟨hval, fun h ↦ ?_⟩
  have h2 := congrFun h 2
  rw [hval, heig] at h2
  norm_num at h2

/-- Block-size comparison for `α = 3` and `N_S = 9`:
`N_{S, α} = 3 ^ ⌊log_3 9⌋ = 9` and the displayed formula `N_S - (1 - N_{S, α}) / (1 - α)` gives
remainder block size `5` (and finest block size `1`), whereas the programmatic sampling map
`logSampleIndex 3 _ i` has remainder block `{i | logSampleIndex = 0}` of size `1` and finest block
`{i | logSampleIndex = 8}` of size `2`. -/
theorem source_block_sizes_mismatch_alpha_three :
    let N_S : ℕ := 9
    let α : ℕ := 3
    let N_S_α : ℕ := α ^ Nat.log α N_S
    let N_rem_formula : ℤ := (N_S : ℤ) - (1 - (N_S_α : ℤ)) / (1 - (α : ℤ))
    N_rem_formula = 5 ∧
      (Finset.univ.filter (fun i : Fin 9 ↦
        (logSampleIndex 3 (by decide) i : ℕ) = 0)).card = 1 ∧
      (Finset.univ.filter (fun i : Fin 9 ↦
        (logSampleIndex 3 (by decide) i : ℕ) = 8)).card = 2 := by
  decide

/-- Counterexample showing that starting the telescoping band sum at `l = 2` with remainder cutoff
`α ^ N_{S, α} - 1` omits the finest mode: for `α = 2`, `N_S = 4`, and `X = 1`, that sum has trace
`3`, whereas `filteredBasisPrecond X 2 _ (-3 / 4) = 1` has trace `4`. -/
theorem source_telescoping_sum_missing_finest_mode :
    let X : Matrix (Fin 4) (Fin 4) ℝ := 1
    let α : ℕ := 2
    let N_Sa : ℕ := 4
    let rhs_literal : Matrix (Fin 4) (Fin 4) ℝ :=
      (∑ l ∈ Finset.Icc 2 3,
          (filteredLoopStar X (α ^ l - 1) - filteredLoopStar X (α ^ (l - 1) - 1))) +
        (X - filteredLoopStar X (α ^ N_Sa - 1))
    rhs_literal ≠ filteredBasisPrecond X 2 (by decide) (-3 / 4) := by
  intro X α N_Sa rhs_literal
  have h15 : filteredLoopStar X (α ^ N_Sa - 1) = X :=
    filteredLoopStar_of_le X (by decide : 4 ≤ 2 ^ 4 - 1)
  have h7 : filteredLoopStar X (α ^ 3 - 1) = X :=
    filteredLoopStar_of_le X (by decide : 4 ≤ 2 ^ 3 - 1)
  have hXtX : Xᵀ * X = 1 := by simp [X]
  have hU_orth := gramEigenUnitary_mul_transpose_self X
  have hUt_orth := gramEigenUnitary_transpose_mul_self X
  have heig : ∀ i : Fin 4, gramEigenvalues X i = 1 := by
    have hdiag : Matrix.diagonal (gramEigenvalues X) = 1 := by
      have hspec := gram_eq_spectral X
      rw [hXtX] at hspec
      calc Matrix.diagonal (gramEigenvalues X)
          = 1 * Matrix.diagonal (gramEigenvalues X) * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = ((gramEigenUnitary X)ᵀ * gramEigenUnitary X) *
              Matrix.diagonal (gramEigenvalues X) *
              ((gramEigenUnitary X)ᵀ * gramEigenUnitary X) := by rw [hUt_orth]
        _ = (gramEigenUnitary X)ᵀ *
              (gramEigenUnitary X * Matrix.diagonal (gramEigenvalues X) *
                (gramEigenUnitary X)ᵀ) * gramEigenUnitary X := by simp only [Matrix.mul_assoc]
        _ = (gramEigenUnitary X)ᵀ * 1 * gramEigenUnitary X := by rw [← hspec]
        _ = 1 := by rw [Matrix.mul_one, hUt_orth]
    intro i
    have hi := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M i i) hdiag
    simpa [Matrix.diagonal_apply_eq] using hi
  have hlhs_spec : filteredBasisPrecond X 2 (by decide) (-3 / 4) = 1 := by
    rw [filteredBasisPrecond_eq_spectral]
    have hdiag1 : (fun i : Fin 4 ↦
        pseudoRpow (logSampledEigenvalues X 2 (by decide) i) (-3 / 4)) = fun _ ↦ 1 := by
      funext i
      rw [logSampledEigenvalues_def, heig, pseudoRpow_of_pos one_pos, Real.one_rpow]
    have hunit : gramEigenUnitary X *
        Matrix.diagonal (fun i ↦ pseudoRpow (logSampledEigenvalues X 2 (by decide) i) (-3 / 4)) *
        (gramEigenUnitary X)ᵀ = 1 := by
      rw [hdiag1, Matrix.diagonal_one, Matrix.mul_one, hU_orth]
    rw [hunit, Matrix.mul_one]
    dsimp [X]
    rw [Matrix.transpose_one, Matrix.mul_one, Matrix.pinv_one, Matrix.mul_one, Matrix.mul_one]
  have hX1 : filteredLoopStar X 1 =
      gramEigenUnitary X * Matrix.diagonal (fun i : Fin 4 ↦ if 3 ≤ (i : ℕ) then (1 : ℝ) else 0) *
        (gramEigenUnitary X)ᵀ := by
    rw [filteredLoopStar_def, filteredGram_def, hXtX, Matrix.pinv_one]
    simp only [X, Matrix.one_mul]
    exact congrArg (fun f ↦ gramEigenUnitary X * Matrix.diagonal f * (gramEigenUnitary X)ᵀ)
      (funext fun i ↦ by rw [filteredSingularDiag_sq, heig i])
  have htr_X1 : Matrix.trace (filteredLoopStar X 1) = 1 := by
    rw [hX1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUt_orth, Matrix.one_mul,
      Matrix.trace_diagonal, Fin.sum_univ_four]
    norm_num
  have hrhs_eq : rhs_literal = X - filteredLoopStar X 1 := by
    have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
    have hrem0 : X - filteredLoopStar X (α ^ N_Sa - 1) = 0 := by rw [h15, sub_self]
    dsimp [rhs_literal]
    rw [hIcc, Finset.sum_pair (by decide), hrem0, add_zero, h7]
    change (filteredLoopStar X 3 - filteredLoopStar X 1) + (X - filteredLoopStar X 3) =
      X - filteredLoopStar X 1
    abel
  intro heq
  have htr := congrArg Matrix.trace heq
  rw [hrhs_eq, hlhs_spec, Matrix.trace_sub, htr_X1] at htr
  have htr1 : Matrix.trace (1 : Matrix (Fin 4) (Fin 4) ℝ) = 4 := by simp [Matrix.trace_one]
  dsimp [X] at htr; rw [htr1] at htr; linarith

end LogarithmicTelescoping

/-! ### 5. Full EFIE preconditioners and exact low-frequency decoupling -/

section EFIEPreconditioning

variable {N N_S N_L : ℕ}

/-- Filtered-basis preconditioners lie in the column space of `X`: there exists a square
coefficient matrix `M` such that `filteredBasisPrecond X α hα p = X * M`. -/
theorem filteredBasisPrecond_eq_mul {N_x : ℕ} (X : Matrix (Fin N) (Fin N_x) ℝ)
    (α : ℕ) (hα : 1 < α) (p : ℝ) :
    ∃ M : Matrix (Fin N_x) (Fin N_x) ℝ, filteredBasisPrecond X α hα p = X * M := by
  refine ⟨(Xᵀ * X).pinv * (Xᵀ * X) *
    (gramEigenUnitary X *
      Matrix.diagonal (fun i ↦ pseudoRpow (logSampledEigenvalues X α hα i) p) *
      (gramEigenUnitary X)ᵀ), ?_⟩
  rw [filteredBasisPrecond_eq_spectral]
  simp only [Matrix.mul_assoc]

/-- Filtered-projector preconditioners have the symmetric factored form `X * K * Xᵀ`. -/
theorem filteredProjectorPrecond_eq_mul_mul_transpose {N_x : ℕ} (X : Matrix (Fin N) (Fin N_x) ℝ)
    (α : ℕ) (hα : 1 < α) (p : ℝ) :
    ∃ K : Matrix (Fin N_x) (Fin N_x) ℝ,
      Kᵀ = K ∧ filteredProjectorPrecond X α hα p = X * K * Xᵀ := by
  let D : Matrix (Fin N_x) (Fin N_x) ℝ :=
    gramEigenUnitary X *
      Matrix.diagonal (fun i ↦
        (gramEigenvalues X i)⁻¹ * pseudoRpow (logSampledEigenvalues X α hα i) p) *
      (gramEigenUnitary X)ᵀ
  refine ⟨D, ?_, ?_⟩
  · dsimp [D]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  · rw [filteredProjectorPrecond_eq_spectral, pinv_gram_eq_spectral X]
    congr 1
    rw [Matrix.mul_assoc]
    congr 1
    calc (gramEigenUnitary X * Matrix.diagonal (fun i ↦ (gramEigenvalues X i)⁻¹) *
            (gramEigenUnitary X)ᵀ) *
          (gramEigenUnitary X *
            Matrix.diagonal (fun i ↦ pseudoRpow (logSampledEigenvalues X α hα i) p) *
            (gramEigenUnitary X)ᵀ)
        = gramEigenUnitary X * Matrix.diagonal (fun i ↦ (gramEigenvalues X i)⁻¹) *
            ((gramEigenUnitary X)ᵀ * gramEigenUnitary X) *
            Matrix.diagonal (fun i ↦ pseudoRpow (logSampledEigenvalues X α hα i) p) *
            (gramEigenUnitary X)ᵀ := by simp only [Matrix.mul_assoc]
      _ = gramEigenUnitary X *
            (Matrix.diagonal (fun i ↦ (gramEigenvalues X i)⁻¹) *
              Matrix.diagonal (fun i ↦ pseudoRpow (logSampledEigenvalues X α hα i) p)) *
            (gramEigenUnitary X)ᵀ := by
            rw [gramEigenUnitary_transpose_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D := by rw [Matrix.diagonal_mul_diagonal]

/-- Symmetry `(Q_{p, α}^X)ᵀ = Q_{p, α}^X`. -/
@[simp]
theorem filteredProjectorPrecond_transpose {N_x : ℕ} (X : Matrix (Fin N) (Fin N_x) ℝ)
    (α : ℕ) (hα : 1 < α) (p : ℝ) :
    (filteredProjectorPrecond X α hα p)ᵀ = filteredProjectorPrecond X α hα p := by
  obtain ⟨K, hKT, hK⟩ := filteredProjectorPrecond_eq_mul_mul_transpose X α hα p
  rw [hK, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hKT,
    Matrix.mul_assoc]

/-- Mutual coefficient-orthogonality `Λ_{p, α}ᵀ * Σ_{p, α} = 0` whenever `Σᵀ * Λ = 0`. -/
theorem filteredBasisPrecond_transpose_mul_of_ortho
    {Smat : Matrix (Fin N) (Fin N_S) ℝ} {Lmat : Matrix (Fin N) (Fin N_L) ℝ}
    (hortho : Smatᵀ * Lmat = 0) (α : ℕ) (hα : 1 < α) (pL pS : ℝ) :
    (filteredBasisPrecond Lmat α hα pL)ᵀ * filteredBasisPrecond Smat α hα pS = 0 := by
  obtain ⟨ML, hML⟩ := filteredBasisPrecond_eq_mul Lmat α hα pL
  obtain ⟨MS, hMS⟩ := filteredBasisPrecond_eq_mul Smat α hα pS
  have hortho' : Lmatᵀ * Smat = 0 := by
    rw [← Matrix.transpose_transpose Smat, ← Matrix.transpose_mul, hortho, Matrix.transpose_zero]
  rw [hML, hMS, Matrix.transpose_mul]
  calc (MLᵀ * Lmatᵀ) * (Smat * MS)
      = MLᵀ * (Lmatᵀ * Smat) * MS := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hortho', Matrix.mul_zero, Matrix.zero_mul]

/-- Scalar-potential nullspace decoupling `Λ_{p, α}ᵀ * T_h = 0` and `T_h * Λ_{p, α} = 0`
whenever `T_h = Σ * R * Σᵀ` and `Σᵀ * Λ = 0`. -/
theorem filteredBasisPrecond_transpose_mul_Th
    {Smat : Matrix (Fin N) (Fin N_S) ℝ} {Lmat : Matrix (Fin N) (Fin N_L) ℝ}
    (hortho : Smatᵀ * Lmat = 0) (R : Matrix (Fin N_S) (Fin N_S) ℂ)
    (α : ℕ) (hα : 1 < α) (pL : ℝ) :
    let Sc := Smat.map Complex.ofReal
    let Th := Sc * R * Scᵀ
    let Lp := (filteredBasisPrecond Lmat α hα pL).map Complex.ofReal
    Lpᵀ * Th = 0 ∧ Th * Lp = 0 := by
  intro Sc Th Lp
  obtain ⟨ML, hML⟩ := filteredBasisPrecond_eq_mul Lmat α hα pL
  have hortho' : Lmatᵀ * Smat = 0 := by
    rw [← Matrix.transpose_transpose Smat, ← Matrix.transpose_mul, hortho, Matrix.transpose_zero]
  have hortho_LS : (Lmat.map Complex.ofReal)ᵀ * Sc = 0 := by
    dsimp [Sc]
    rw [map_ofReal_transpose, ← map_ofReal_mul, hortho', Matrix.map_zero _ Complex.ofReal_zero]
  have hortho_SL : Scᵀ * Lmat.map Complex.ofReal = 0 := by
    dsimp [Sc]
    rw [map_ofReal_transpose, ← map_ofReal_mul, hortho, Matrix.map_zero _ Complex.ofReal_zero]
  have hLp : Lp = (Lmat.map Complex.ofReal) * (ML.map Complex.ofReal) := by
    dsimp [Lp]; rw [hML, map_ofReal_mul]
  constructor
  · rw [hLp, Matrix.transpose_mul]
    calc (ML.map Complex.ofReal)ᵀ * (Lmat.map Complex.ofReal)ᵀ * (Sc * R * Scᵀ)
        = (ML.map Complex.ofReal)ᵀ * ((Lmat.map Complex.ofReal)ᵀ * Sc) * R * Scᵀ := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hortho_LS, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  · rw [hLp]
    calc (Sc * R * Scᵀ) * (Lmat.map Complex.ofReal * ML.map Complex.ofReal)
        = Sc * R * (Scᵀ * Lmat.map Complex.ofReal) * ML.map Complex.ofReal := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hortho_SL, Matrix.mul_zero, Matrix.zero_mul]

/-- Mutual orthogonality `Q_{p, α}^Σ * Q_{p, α}^Λ = 0` and `Q_{p, α}^Λ * Q_{p, α}^Σ = 0`
whenever `Σᵀ * Λ = 0`. -/
theorem filteredProjectorPrecond_mul_of_ortho
    {Smat : Matrix (Fin N) (Fin N_S) ℝ} {Lmat : Matrix (Fin N) (Fin N_L) ℝ}
    (hortho : Smatᵀ * Lmat = 0) (α : ℕ) (hα : 1 < α) (pS pL : ℝ) :
    filteredProjectorPrecond Smat α hα pS * filteredProjectorPrecond Lmat α hα pL = 0 ∧
      filteredProjectorPrecond Lmat α hα pL * filteredProjectorPrecond Smat α hα pS = 0 := by
  obtain ⟨KS, _, hKS⟩ := filteredProjectorPrecond_eq_mul_mul_transpose Smat α hα pS
  obtain ⟨KL, _, hKL⟩ := filteredProjectorPrecond_eq_mul_mul_transpose Lmat α hα pL
  have hortho' : Lmatᵀ * Smat = 0 := by
    rw [← Matrix.transpose_transpose Smat, ← Matrix.transpose_mul, hortho, Matrix.transpose_zero]
  rw [hKS, hKL]
  constructor
  · calc (Smat * KS * Smatᵀ) * (Lmat * KL * Lmatᵀ)
        = Smat * KS * (Smatᵀ * Lmat) * KL * Lmatᵀ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hortho, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  · calc (Lmat * KL * Lmatᵀ) * (Smat * KS * Smatᵀ)
        = Lmat * KL * (Lmatᵀ * Smat) * KS * Smatᵀ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hortho', Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]

/-- Exact annihilation `Q_{p, α}^Σ * P^H = 0`, `P^H * Q_{p, α}^Σ = 0`, `Q_{p, α}^Λ * P^H = 0`,
and `P^H * Q_{p, α}^Λ = 0` whenever `Σᵀ * Λ = 0`. -/
theorem filteredProjectorPrecond_mul_harmonicProjector
    {Smat : Matrix (Fin N) (Fin N_S) ℝ} {Lmat : Matrix (Fin N) (Fin N_L) ℝ}
    (hortho : Smatᵀ * Lmat = 0) (α : ℕ) (hα : 1 < α) (pS pL : ℝ) :
    filteredProjectorPrecond Smat α hα pS * harmonicProjector Smat Lmat = 0 ∧
      harmonicProjector Smat Lmat * filteredProjectorPrecond Smat α hα pS = 0 ∧
      filteredProjectorPrecond Lmat α hα pL * harmonicProjector Smat Lmat = 0 ∧
      harmonicProjector Smat Lmat * filteredProjectorPrecond Lmat α hα pL = 0 := by
  obtain ⟨KS, _, hKS⟩ := filteredProjectorPrecond_eq_mul_mul_transpose Smat α hα pS
  obtain ⟨KL, _, hKL⟩ := filteredProjectorPrecond_eq_mul_mul_transpose Lmat α hα pL
  have hSH := star_transpose_mul_harmonicProjector_of_ortho hortho
  have hHS : harmonicProjector Smat Lmat * Smat = 0 := by
    have hT := congrArg Matrix.transpose hSH
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, harmonicProjector_transpose,
      Matrix.transpose_zero] using hT
  have hLH := loop_transpose_mul_harmonicProjector_of_ortho hortho
  have hHL : harmonicProjector Smat Lmat * Lmat = 0 := by
    have hT := congrArg Matrix.transpose hLH
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, harmonicProjector_transpose,
      Matrix.transpose_zero] using hT
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hKS, Matrix.mul_assoc, hSH, Matrix.mul_zero]
  · rw [hKS, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hHS, Matrix.zero_mul, Matrix.zero_mul]
  · rw [hKL, Matrix.mul_assoc, hLH, Matrix.mul_zero]
  · rw [hKL, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hHL, Matrix.zero_mul, Matrix.zero_mul]

/-- Full complex symmetric EFIE projector-filter preconditioner
`Q := √b_Λ Q_{p, α}^Λ + i √b_Σ Q_{p, α}^Σ + √b_H P^H`. -/
noncomputable def efieProjectorPrecond
    (Smat : Matrix (Fin N) (Fin N_S) ℝ) (Lmat : Matrix (Fin N) (Fin N_L) ℝ)
    (α : ℕ) (hα : 1 < α) (b_L b_S b_H : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (Real.sqrt b_L : ℂ) • (filteredProjectorPrecond Lmat α hα (1 / 4)).map Complex.ofReal +
    (Complex.I * Real.sqrt b_S) •
      (filteredProjectorPrecond Smat α hα (-1 / 4)).map Complex.ofReal +
    (Real.sqrt b_H : ℂ) • (harmonicProjector Smat Lmat).map Complex.ofReal

theorem efieProjectorPrecond_def
    (Smat : Matrix (Fin N) (Fin N_S) ℝ) (Lmat : Matrix (Fin N) (Fin N_L) ℝ)
    (α : ℕ) (hα : 1 < α) (b_L b_S b_H : ℝ) :
    efieProjectorPrecond Smat Lmat α hα b_L b_S b_H =
      (Real.sqrt b_L : ℂ) • (filteredProjectorPrecond Lmat α hα (1 / 4)).map Complex.ofReal +
        (Complex.I * Real.sqrt b_S) •
          (filteredProjectorPrecond Smat α hα (-1 / 4)).map Complex.ofReal +
        (Real.sqrt b_H : ℂ) • (harmonicProjector Smat Lmat).map Complex.ofReal := by rfl

/-- Exact scalar-potential isolation under `efieProjectorPrecond`: when `T_h = Σ * R * Σᵀ` and
`Σᵀ * Λ = 0`, both `Q_{p, α}^Λ` and `P^H` annihilate
`T_h` on both sides, so for `b_S ≥ 0`,
`Q * T_h * Q = -(b_S : ℂ) • (Q_{p, α}^Σ * T_h * Q_{p, α}^Σ)`. -/
theorem efieProjectorPrecond_mul_Th_mul_self
    {Smat : Matrix (Fin N) (Fin N_S) ℝ} {Lmat : Matrix (Fin N) (Fin N_L) ℝ}
    (hortho : Smatᵀ * Lmat = 0) (R : Matrix (Fin N_S) (Fin N_S) ℂ)
    (α : ℕ) (hα : 1 < α) (b_L : ℝ) {b_S : ℝ} (hbS : 0 ≤ b_S) (b_H : ℝ) :
    let Sc := Smat.map Complex.ofReal
    let Th := Sc * R * Scᵀ
    let Q := efieProjectorPrecond Smat Lmat α hα b_L b_S b_H
    let QS := (filteredProjectorPrecond Smat α hα (-1 / 4)).map Complex.ofReal
    Q * Th * Q = (-(b_S : ℂ)) • (QS * Th * QS) := by
  intro Sc Th Q QS
  obtain ⟨KL, _, hKL⟩ := filteredProjectorPrecond_eq_mul_mul_transpose Lmat α hα (1 / 4)
  let QL := (filteredProjectorPrecond Lmat α hα (1 / 4)).map Complex.ofReal
  let PH := (harmonicProjector Smat Lmat).map Complex.ofReal
  have hortho' : Lmatᵀ * Smat = 0 := by
    rw [← Matrix.transpose_transpose Smat, ← Matrix.transpose_mul, hortho, Matrix.transpose_zero]
  have hLS : (Lmat.map Complex.ofReal)ᵀ * Sc = 0 := by
    dsimp [Sc]
    rw [map_ofReal_transpose, ← map_ofReal_mul, hortho', Matrix.map_zero _ Complex.ofReal_zero]
  have hSL : Scᵀ * Lmat.map Complex.ofReal = 0 := by
    dsimp [Sc]
    rw [map_ofReal_transpose, ← map_ofReal_mul, hortho, Matrix.map_zero _ Complex.ofReal_zero]
  have hQL_S : QL * Sc = 0 := by
    dsimp [QL]; rw [hKL, map_ofReal_mul, map_ofReal_mul, ← map_ofReal_transpose,
      Matrix.mul_assoc, hLS, Matrix.mul_zero]
  have hS_QL : Scᵀ * QL = 0 := by
    dsimp [QL]; rw [hKL, map_ofReal_mul, map_ofReal_mul, ← map_ofReal_transpose,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hSL, Matrix.zero_mul, Matrix.zero_mul]
  have hSH := star_transpose_mul_harmonicProjector_of_ortho hortho
  have hHS : harmonicProjector Smat Lmat * Smat = 0 := by
    have hT := congrArg Matrix.transpose hSH
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, harmonicProjector_transpose,
      Matrix.transpose_zero] using hT
  have hPH_S : PH * Sc = 0 := by
    dsimp [PH, Sc]
    rw [← map_ofReal_mul, hHS, Matrix.map_zero _ Complex.ofReal_zero]
  have hS_PH : Scᵀ * PH = 0 := by
    dsimp [PH, Sc]
    rw [map_ofReal_transpose, ← map_ofReal_mul, hSH, Matrix.map_zero _ Complex.ofReal_zero]
  have hQ_Th : Q * Th = (Complex.I * Real.sqrt b_S) • (QS * Th) := by
    dsimp [Q, efieProjectorPrecond, Th]
    change ((Real.sqrt b_L : ℂ) • QL + (Complex.I * Real.sqrt b_S) • QS +
        (Real.sqrt b_H : ℂ) • PH) * (Sc * R * Scᵀ) = _
    rw [Matrix.add_mul, Matrix.add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
    have h1 : QL * (Sc * R * Scᵀ) = 0 := by
      calc QL * (Sc * R * Scᵀ) = (QL * Sc) * R * Scᵀ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hQL_S, Matrix.zero_mul, Matrix.zero_mul]
    have h2 : PH * (Sc * R * Scᵀ) = 0 := by
      calc PH * (Sc * R * Scᵀ) = (PH * Sc) * R * Scᵀ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hPH_S, Matrix.zero_mul, Matrix.zero_mul]
    rw [h1, h2, smul_zero, smul_zero, zero_add, add_zero]
  have hTh_Q : (QS * Th) * Q = (Complex.I * Real.sqrt b_S) • (QS * Th * QS) := by
    dsimp [Q, efieProjectorPrecond, Th]
    change (QS * (Sc * R * Scᵀ)) * ((Real.sqrt b_L : ℂ) • QL +
        (Complex.I * Real.sqrt b_S) • QS + (Real.sqrt b_H : ℂ) • PH) = _
    rw [Matrix.mul_add, Matrix.mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm]
    have h1 : (QS * (Sc * R * Scᵀ)) * QL = 0 := by
      calc (QS * (Sc * R * Scᵀ)) * QL = QS * Sc * R * (Scᵀ * QL) := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hS_QL, Matrix.mul_zero]
    have h2 : (QS * (Sc * R * Scᵀ)) * PH = 0 := by
      calc (QS * (Sc * R * Scᵀ)) * PH = QS * Sc * R * (Scᵀ * PH) := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hS_PH, Matrix.mul_zero]
    rw [h1, h2, smul_zero, smul_zero, add_zero, zero_add]
  rw [hQ_Th, smul_mul_assoc, hTh_Q, smul_smul]
  congr 1
  have hsq : ((Real.sqrt b_S : ℝ) : ℂ) * (Real.sqrt b_S : ℂ) = (b_S : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hbS
  calc (Complex.I * (Real.sqrt b_S : ℂ)) * (Complex.I * (Real.sqrt b_S : ℂ))
      = (Complex.I * Complex.I) * ((Real.sqrt b_S : ℂ) * (Real.sqrt b_S : ℂ)) := by ring
    _ = -(b_S : ℂ) := by rw [Complex.I_mul_I, hsq, neg_one_mul]

/-- Full EFIE impedance preconditioning under `efieProjectorPrecond` (`\label{eq:EFIE_proj}`,
lines 1269–1281): on `efieImpedance Ts (efieScalarPotential Σ R)` with `Σᵀ * Λ = 0` and `0 ≤ b_S`,
`Q * (Ts + Th) * Q = Q * Ts * Q - (b_S : ℂ) • (Q_{p, α}^Σ * Th * Q_{p, α}^Σ)`. -/
theorem efieProjectorPrecond_mul_efieImpedance_mul_self
    {Smat : Matrix (Fin N) (Fin N_S) ℝ} {Lmat : Matrix (Fin N) (Fin N_L) ℝ}
    (hortho : Smatᵀ * Lmat = 0) (Ts : Matrix (Fin N) (Fin N) ℂ)
    (R : Matrix (Fin N_S) (Fin N_S) ℂ)
    (α : ℕ) (hα : 1 < α) (b_L : ℝ) {b_S : ℝ} (hbS : 0 ≤ b_S) (b_H : ℝ) :
    let Th := efieScalarPotential Smat R
    let Q := efieProjectorPrecond Smat Lmat α hα b_L b_S b_H
    let QS := (filteredProjectorPrecond Smat α hα (-1 / 4)).map Complex.ofReal
    Q * efieImpedance Ts Th * Q = Q * Ts * Q - (b_S : ℂ) • (QS * Th * QS) := by
  intro Th Q QS
  rw [efieImpedance_def, Matrix.mul_add, Matrix.add_mul]
  have hTh : Q * Th * Q = (-(b_S : ℂ)) • (QS * Th * QS) :=
    efieProjectorPrecond_mul_Th_mul_self hortho R α hα b_L hbS b_H
  rw [hTh, neg_smul, sub_eq_add_neg]

/-- Filtered-basis EFIE block preconditioner
`W := [√c_Λ Λ_{p, α} | √c_Σ Σ_{p, α}]` (`\label{eq:EFIE_wavelet}`, lines 1199–1204). -/
noncomputable def efieWaveletPrecond
    (Smat : Matrix (Fin N) (Fin N_S) ℝ) (Lmat : Matrix (Fin N) (Fin N_L) ℝ)
    (α : ℕ) (hα : 1 < α) (c_L c_S : ℝ) :
    Matrix (Fin N) (Fin N_L ⊕ Fin N_S) ℂ :=
  Matrix.fromCols
    ((Real.sqrt c_L : ℂ) • (filteredBasisPrecond Lmat α hα (-1 / 4)).map Complex.ofReal)
    ((Real.sqrt c_S : ℂ) • (filteredBasisPrecond Smat α hα (-3 / 4)).map Complex.ofReal)

theorem efieWaveletPrecond_def
    (Smat : Matrix (Fin N) (Fin N_S) ℝ) (Lmat : Matrix (Fin N) (Fin N_L) ℝ)
    (α : ℕ) (hα : 1 < α) (c_L c_S : ℝ) :
    efieWaveletPrecond Smat Lmat α hα c_L c_S =
      Matrix.fromCols
        ((Real.sqrt c_L : ℂ) • (filteredBasisPrecond Lmat α hα (-1 / 4)).map Complex.ofReal)
        ((Real.sqrt c_S : ℂ) •
          (filteredBasisPrecond Smat α hα (-3 / 4)).map Complex.ofReal) := by rfl

/-- Exact `2 × 2` block decoupling of `efieImpedance Ts (efieScalarPotential Σ R)` under
`efieWaveletPrecond` (`\label{eq:EFIE_wavelet}`, lines 1199–1204, 1221): when `Σᵀ * Λ = 0`,
`0 ≤ c_L`, and `0 ≤ c_S`, all three Loop-involving blocks of `Wᵀ * Th * W` vanish identically,
so `Wᵀ * (Ts + Th) * W` splits as the `Wᵀ * Ts * W` block matrix plus the isolated `(2, 2)`
Star block `(c_S : ℂ) • (Σ_{p, α}ᵀ * Th * Σ_{p, α})`. -/
theorem efieWaveletPrecond_transpose_mul_efieImpedance_mul
    {Smat : Matrix (Fin N) (Fin N_S) ℝ} {Lmat : Matrix (Fin N) (Fin N_L) ℝ}
    (hortho : Smatᵀ * Lmat = 0) (Ts : Matrix (Fin N) (Fin N) ℂ)
    (R : Matrix (Fin N_S) (Fin N_S) ℂ) (α : ℕ) (hα : 1 < α)
    {c_L c_S : ℝ} (hcL : 0 ≤ c_L) (hcS : 0 ≤ c_S) :
    let Th := efieScalarPotential Smat R
    let W := efieWaveletPrecond Smat Lmat α hα c_L c_S
    let Lp := (filteredBasisPrecond Lmat α hα (-1 / 4)).map Complex.ofReal
    let Sp := (filteredBasisPrecond Smat α hα (-3 / 4)).map Complex.ofReal
    Wᵀ * Th * W = Matrix.fromBlocks 0 0 0 ((c_S : ℂ) • (Spᵀ * Th * Sp)) ∧
      Wᵀ * efieImpedance Ts Th * W =
        Matrix.fromBlocks
          ((c_L : ℂ) • (Lpᵀ * Ts * Lp))
          ((Real.sqrt c_L * Real.sqrt c_S : ℂ) • (Lpᵀ * Ts * Sp))
          ((Real.sqrt c_S * Real.sqrt c_L : ℂ) • (Spᵀ * Ts * Lp))
          ((c_S : ℂ) • (Spᵀ * (Ts + Th) * Sp)) := by
  intro Th W Lp Sp
  obtain ⟨hLpTh, hThLp⟩ := filteredBasisPrecond_transpose_mul_Th hortho R α hα (-1 / 4)
  change Lpᵀ * Th = 0 at hLpTh
  change Th * Lp = 0 at hThLp
  have hsqL : ((Real.sqrt c_L : ℝ) : ℂ) * (Real.sqrt c_L : ℂ) = (c_L : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hcL
  have hsqS : ((Real.sqrt c_S : ℝ) : ℂ) * (Real.sqrt c_S : ℂ) = (c_S : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hcS
  have hW : W = Matrix.fromCols ((Real.sqrt c_L : ℂ) • Lp) ((Real.sqrt c_S : ℂ) • Sp) := rfl
  have hWThW : Wᵀ * Th * W = Matrix.fromBlocks 0 0 0 ((c_S : ℂ) • (Spᵀ * Th * Sp)) := by
    rw [hW, Matrix.transpose_fromCols, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
    congr 1
    · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, hLpTh, Matrix.zero_mul,
        smul_zero]
    · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, hLpTh, Matrix.zero_mul,
        smul_zero]
    · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_assoc, hThLp, Matrix.mul_zero, smul_zero, smul_zero]
    · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsqS]
  refine ⟨hWThW, ?_⟩
  rw [efieImpedance_def, Matrix.mul_add, Matrix.add_mul, hWThW, hW, Matrix.transpose_fromCols,
    Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_add]
  congr 1
  · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsqL,
      add_zero]
  · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      add_zero]
  · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      add_zero]
  · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsqS,
      ← smul_add, Matrix.mul_add, Matrix.add_mul]

/-! ### 6. Operator-norm scaled projector preconditioners -/

/-- Norm-scaled projector-filter preconditioner over bands `l ∈ Finset.Icc 1 (Nat.log α N_x)` with
remainder cutoff `α ^ Nat.log α N_x - 1`:
$$Q_{\mathrm{norm}, \alpha}^X :=
  \sum_{l=1}^{\lfloor \log_\alpha N_x \rfloor}
    b_l (P_{\alpha^l - 1}^X - P_{\alpha^{l-1} - 1}^X)
  + b_{\lfloor \log_\alpha N_x \rfloor + 1}
    (P^X - P_{\alpha^{\lfloor \log_\alpha N_x \rfloor} - 1}^X),$$
where $b_l = \| \Delta P_l^\top T_{\mathrm{op}} \Delta P_l \|_2^{-1/2}$ (with `0⁻¹ = 0` when a
band operator vanishes). -/
noncomputable def normScaledProjectorPrecond {N_x : ℕ} (X : Matrix (Fin N) (Fin N_x) ℝ)
    (T_op : Matrix (Fin N) (Fin N) ℂ) (α : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  let L := Nat.log α N_x
  let bandWeight : Matrix (Fin N) (Fin N) ℝ → ℝ := fun ΔP ↦
    let ΔPc := ΔP.map Complex.ofReal
    (Real.sqrt ‖ΔPcᵀ * T_op * ΔPc‖)⁻¹
  (∑ l ∈ Finset.Icc 1 L,
      let ΔP := starFilter X (α ^ l - 1) - starFilter X (α ^ (l - 1) - 1)
      bandWeight ΔP • ΔP) +
    (let ΔP_rem := starProjector X - starFilter X (α ^ L - 1)
     bandWeight ΔP_rem • ΔP_rem)

/-- Unit spectral-operator-norm normalization of any non-vanishing band in
`normScaledProjectorPrecond`: when `‖ΔPcᵀ * T_op * ΔPc‖ ≠ 0` and
`b = (Real.sqrt ‖ΔPcᵀ * T_op * ΔPc‖)⁻¹`, the rescaled band `b • ΔP` satisfies
`‖((b • ΔP)ᵀ * T_op * (b • ΔP))‖ = 1`. -/
theorem normScaledBand_opNorm_eq_one (ΔP : Matrix (Fin N) (Fin N) ℝ)
    (T_op : Matrix (Fin N) (Fin N) ℂ)
    (h0 : ‖(ΔP.map Complex.ofReal)ᵀ * T_op * ΔP.map Complex.ofReal‖ ≠ 0) :
    let ΔPc := ΔP.map Complex.ofReal
    let b := (Real.sqrt ‖ΔPcᵀ * T_op * ΔPc‖)⁻¹
    let B := (b • ΔP).map Complex.ofReal
    ‖Bᵀ * T_op * B‖ = 1 := by
  intro ΔPc b B
  have hB : B = (b : ℂ) • ΔPc := by ext i j; simp [B, ΔPc]
  have hpos : 0 < ‖ΔPcᵀ * T_op * ΔPc‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  have hb2 : b * b = ‖ΔPcᵀ * T_op * ΔPc‖⁻¹ := by
    dsimp [b]; rw [← mul_inv, Real.mul_self_sqrt hpos.le]
  rw [hB, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Complex.ofReal_mul, hb2, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ h0]

/-- Every `normScaledProjectorPrecond X T_op α` factors as `X * K * Xᵀ` with `Kᵀ = K`. -/
theorem normScaledProjectorPrecond_eq_mul_mul_transpose {N_x : ℕ} (X : Matrix (Fin N) (Fin N_x) ℝ)
    (T_op : Matrix (Fin N) (Fin N) ℂ) (α : ℕ) :
    ∃ K : Matrix (Fin N_x) (Fin N_x) ℝ,
      Kᵀ = K ∧ normScaledProjectorPrecond X T_op α = X * K * Xᵀ := by
  let L := Nat.log α N_x
  let bandWeight : Matrix (Fin N) (Fin N) ℝ → ℝ := fun ΔP ↦
    let ΔPc := ΔP.map Complex.ofReal
    (Real.sqrt ‖ΔPcᵀ * T_op * ΔPc‖)⁻¹
  let K_band : ℕ → Matrix (Fin N_x) (Fin N_x) ℝ := fun l ↦
    let ΔP := starFilter X (α ^ l - 1) - starFilter X (α ^ (l - 1) - 1)
    bandWeight ΔP • ((filteredGram X (α ^ l - 1)).pinv - (filteredGram X (α ^ (l - 1) - 1)).pinv)
  let ΔP_rem := starProjector X - starFilter X (α ^ L - 1)
  let K_rem : Matrix (Fin N_x) (Fin N_x) ℝ :=
    bandWeight ΔP_rem • ((Xᵀ * X).pinv - (filteredGram X (α ^ L - 1)).pinv)
  refine ⟨(∑ l ∈ Finset.Icc 1 L, K_band l) + K_rem, ?_, ?_⟩
  · have hpinvT : (Xᵀ * X).pinvᵀ = (Xᵀ * X).pinv := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.pinv_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    rw [Matrix.transpose_add, Matrix.transpose_sum]
    congr 1
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp [K_band]
      rw [Matrix.transpose_sub, pinv_filteredGram_transpose, pinv_filteredGram_transpose]
    · dsimp [K_rem]
      rw [Matrix.transpose_sub, hpinvT, pinv_filteredGram_transpose]
  · dsimp [normScaledProjectorPrecond]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp [K_band]
      rw [starFilter_def, starFilter_def, Matrix.mul_smul, Matrix.smul_mul,
        ← Matrix.sub_mul, ← Matrix.mul_sub]
    · dsimp [K_rem, ΔP_rem]
      rw [starProjector_def, starFilter_def, Matrix.mul_smul, Matrix.smul_mul,
        ← Matrix.sub_mul, ← Matrix.mul_sub]

/-- Mutual orthogonality `Q_{norm, α}^Σ * Q_{norm, α}^Λ = 0` for operator-norm scaled
preconditioners whenever `Σᵀ * Λ = 0`. -/
theorem normScaledProjectorPrecond_mul_of_ortho
    {Smat : Matrix (Fin N) (Fin N_S) ℝ} {Lmat : Matrix (Fin N) (Fin N_L) ℝ}
    (hortho : Smatᵀ * Lmat = 0)
    (T_h T_s : Matrix (Fin N) (Fin N) ℂ) (α : ℕ) :
    normScaledProjectorPrecond Smat T_h α * normScaledProjectorPrecond Lmat T_s α = 0 := by
  obtain ⟨KS, _, hKS⟩ := normScaledProjectorPrecond_eq_mul_mul_transpose Smat T_h α
  obtain ⟨KL, _, hKL⟩ := normScaledProjectorPrecond_eq_mul_mul_transpose Lmat T_s α
  rw [hKS, hKL]
  calc (Smat * KS * Smatᵀ) * (Lmat * KL * Lmatᵀ)
      = Smat * KS * (Smatᵀ * Lmat) * KL * Lmatᵀ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hortho, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]

/-- Genuine 3D mesh counterexample on `octahedronMesh` (`N_S = 8`, `N = 12`) for
`\label{eq:norm_star_proj_scaling}` (lines 1293–1295): at base `α = 3` (`N_{S, 3} = 3`) and
`Th = efieScalarPotential Σ 1`, starting the telescoping projector sum at `l = 2` annihilates the
non-zero `l = 1` Star mode `starFilter Σ 2` for **every** choice of weights `b` and `b_rem`, whereas
`normScaledProjectorPrecond Σ Th 3` acts non-trivially on `starFilter Σ 2`. -/
theorem source_telescoping_sum_false_octahedronMesh (b : ℕ → ℝ) (b_rem : ℝ) :
    let Smat := octahedronMesh.starMatrix
    let Th := efieScalarPotential Smat 1
    (∑ l ∈ Finset.Icc 2 3,
        b l • (starFilter Smat (3 ^ l - 1) - starFilter Smat (3 ^ (l - 1) - 1))) +
      b_rem • (starProjector Smat - starFilter Smat (3 ^ 3 - 1)) ≠
      normScaledProjectorPrecond Smat Th 3 := by
  intro Smat Th heq
  have hmul := congrArg (fun M ↦ starFilter Smat 2 * M) heq
  have hband0 : ∀ a c : ℕ, 2 ≤ a → 2 ≤ c →
      starFilter Smat 2 * (starFilter Smat a - starFilter Smat c) = 0 := fun a c ha hc ↦ by
    rw [Matrix.mul_sub, starFilter_mul_starFilter, starFilter_mul_starFilter,
      min_eq_left ha, min_eq_left hc, sub_self]
  have hrem0 : ∀ c : ℕ, 2 ≤ c →
      starFilter Smat 2 * (starProjector Smat - starFilter Smat c) = 0 := fun c hc ↦ by
    rw [← starFilter_full Smat]
    exact hband0 8 c (by decide) hc
  have hlhs0 : starFilter Smat 2 * ((∑ l ∈ Finset.Icc 2 3,
        b l • (starFilter Smat (3 ^ l - 1) - starFilter Smat (3 ^ (l - 1) - 1))) +
      b_rem • (starProjector Smat - starFilter Smat (3 ^ 3 - 1))) = 0 := by
    rw [Matrix.mul_add, Matrix.mul_sum, Matrix.mul_smul, hrem0 (3 ^ 3 - 1) (by decide),
      smul_zero, add_zero]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    rw [Matrix.mul_smul]
    rcases (by omega : l = 2 ∨ l = 3) with rfl | rfl
    · rw [hband0 (3 ^ 2 - 1) (3 ^ (2 - 1) - 1) (by decide) (by decide), smul_zero]
    · rw [hband0 (3 ^ 3 - 1) (3 ^ (3 - 1) - 1) (by decide) (by decide), smul_zero]
  have hP0 : starFilter Smat 0 = 0 := by
    have hdiag0 : (fun i : Fin 8 ↦ (filteredSingularDiag Smat 0 i ^ 2)⁻¹) = fun _ ↦ 0 := by
      funext i
      rw [filteredSingularDiag_sq, ite_eq_right (by have := i.isLt; omega), inv_zero]
    rw [starFilter_def, pinv_filteredGram, hdiag0, Matrix.diagonal_zero, Matrix.mul_zero,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul]
  have hL : Nat.log 3 8 = 1 := by decide
  have hIcc1 : Finset.Icc 1 (Nat.log 3 8) = {1} := by rw [hL]; decide
  have hrhs : starFilter Smat 2 * normScaledProjectorPrecond Smat Th 3 =
      (Real.sqrt ‖((starFilter Smat 2).map Complex.ofReal)ᵀ * Th *
        (starFilter Smat 2).map Complex.ofReal‖)⁻¹ • starFilter Smat 2 := by
    dsimp [normScaledProjectorPrecond]
    rw [Matrix.mul_add, hIcc1, Finset.sum_singleton, hL]
    change starFilter Smat 2 *
        ((Real.sqrt ‖((starFilter Smat 2 - starFilter Smat 0).map Complex.ofReal)ᵀ * Th *
            (starFilter Smat 2 - starFilter Smat 0).map Complex.ofReal‖)⁻¹ •
          (starFilter Smat 2 - starFilter Smat 0)) +
      starFilter Smat 2 *
        ((Real.sqrt ‖((starProjector Smat - starFilter Smat 2).map Complex.ofReal)ᵀ * Th *
            (starProjector Smat - starFilter Smat 2).map Complex.ofReal‖)⁻¹ •
          (starProjector Smat - starFilter Smat 2)) = _
    rw [hP0, sub_zero, Matrix.mul_smul, Matrix.mul_smul, hrem0 2 le_rfl, smul_zero, add_zero,
      starFilter_mul_self]
  rw [hlhs0, hrhs] at hmul
  have hP2_ne : starFilter Smat 2 ≠ 0 := by
    intro h0
    have hr := congrArg Matrix.rank h0
    rw [rank_starFilter, octahedronMesh.rank_starMatrix, Matrix.rank_zero] at hr
    omega
  have hM_ne : ((starFilter Smat 2).map Complex.ofReal)ᵀ * Th *
      (starFilter Smat 2).map Complex.ofReal ≠ 0 := by
    intro hM0
    let A : Matrix (Fin 12) (Fin 12) ℝ := starFilter Smat 2 * (Smat * Smatᵀ) * starFilter Smat 2
    have hM_eq : ((starFilter Smat 2).map Complex.ofReal)ᵀ * Th *
        (starFilter Smat 2).map Complex.ofReal = A.map Complex.ofReal := by
      dsimp only [Th, A]
      rw [efieScalarPotential_def, Matrix.mul_one, map_ofReal_transpose, map_ofReal_transpose,
        starFilter_transpose, map_ofReal_mul, map_ofReal_mul, map_ofReal_mul]
    rw [hM_eq] at hM0
    have hA0 : A = 0 := by
      ext i j
      exact Complex.ofReal_eq_zero.mp (by simpa using congrFun (congrFun hM0 i) j)
    have htrA0 : Matrix.trace A = 0 := by rw [hA0, Matrix.trace_zero]
    have hcyc : Matrix.trace A = Matrix.trace (Smatᵀ * starFilter Smat 2 * Smat) := by
      dsimp [A]
      calc Matrix.trace (starFilter Smat 2 * (Smat * Smatᵀ) * starFilter Smat 2)
          = Matrix.trace (starFilter Smat 2 * starFilter Smat 2 * (Smat * Smatᵀ)) := by
              rw [Matrix.trace_mul_comm _ (starFilter Smat 2), Matrix.mul_assoc]
        _ = Matrix.trace (starFilter Smat 2 * (Smat * Smatᵀ)) := by rw [starFilter_mul_self]
        _ = Matrix.trace (Smatᵀ * starFilter Smat 2 * Smat) := by
              rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ Smatᵀ, Matrix.mul_assoc]
    have hmid : Smatᵀ * starFilter Smat 2 * Smat = filteredGram Smat 2 := by
      rw [starFilter_def]
      calc Smatᵀ * (Smat * (filteredGram Smat 2).pinv * Smatᵀ) * Smat
          = (Smatᵀ * Smat) * (filteredGram Smat 2).pinv * (Smatᵀ * Smat) := by
              simp only [Matrix.mul_assoc]
        _ = filteredGram Smat 2 := by
              rw [gram_eq_spectral Smat, pinv_filteredGram Smat 2, filteredGram_def]
              have hVtV := gramEigenUnitary_transpose_mul_self Smat
              have hmul3 : ∀ d1 d2 : Fin 8 → ℝ,
                  (gramEigenUnitary Smat * Matrix.diagonal d1 * (gramEigenUnitary Smat)ᵀ) *
                    (gramEigenUnitary Smat * Matrix.diagonal d2 * (gramEigenUnitary Smat)ᵀ) =
                  gramEigenUnitary Smat * Matrix.diagonal (fun i ↦ d1 i * d2 i) *
                    (gramEigenUnitary Smat)ᵀ := fun d1 d2 ↦ by
                calc _ = gramEigenUnitary Smat * Matrix.diagonal d1 *
                      ((gramEigenUnitary Smat)ᵀ * gramEigenUnitary Smat) *
                      Matrix.diagonal d2 * (gramEigenUnitary Smat)ᵀ := by
                      simp only [Matrix.mul_assoc]
                  _ = _ := by
                      rw [hVtV, Matrix.mul_one, ← Matrix.diagonal_mul_diagonal]
                      simp only [Matrix.mul_assoc]
              rw [hmul3, hmul3]
              refine congrArg (fun f ↦ gramEigenUnitary Smat * Matrix.diagonal f *
                (gramEigenUnitary Smat)ᵀ) (funext fun i ↦ ?_)
              rw [filteredSingularDiag_sq]
              split_ifs with h
              · by_cases hi : gramEigenvalues Smat i = 0
                · simp [hi]
                · rw [mul_inv_cancel₀ hi, one_mul]
              · simp
    have hA_tr : Matrix.trace A = Matrix.trace (filteredGram Smat 2) := by rw [hcyc, hmid]
    have hfg2 : Matrix.trace (filteredGram Smat 2) = 2 := by
      dsimp [Smat]
      rw [filteredGram_def, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        gramEigenUnitary_transpose_mul_self, Matrix.one_mul, Matrix.trace_diagonal,
        Fin.sum_univ_eight]
      simp only [filteredSingularDiag_sq, gramEigenvalues_octahedronMesh_starMatrix]
      norm_num
    linarith
  have hnorm_pos : 0 < ‖((starFilter Smat 2).map Complex.ofReal)ᵀ * Th *
      (starFilter Smat 2).map Complex.ofReal‖ := norm_pos_iff.mpr hM_ne
  have hw_pos : 0 < (Real.sqrt ‖((starFilter Smat 2).map Complex.ofReal)ᵀ * Th *
      (starFilter Smat 2).map Complex.ofReal‖)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hnorm_pos)
  exact hP2_ne ((smul_eq_zero.mp hmul.symm).resolve_left hw_pos.ne')

/-- End-to-end instantiation of the EFIE projector-filter preconditioner on any
`OrientedSurfaceMesh` (such as `tetrahedronMesh` or `octahedronMesh`): for the positive-definite
RWG/patch/pyramid Gram matrices (`rwgGramMatrix M`, `patchGramMatrix M`, `pyramidGramMatrix M`) and
any single-layer patch matrix `R`, `efieProjectorPrecond` isolates the scalar potential on both
sides and keeps the solenoidal and non-solenoidal preconditioners mutually orthogonal. -/
theorem OrientedSurfaceMesh.efieProjectorPrecond_decoupling
    (M : OrientedSurfaceMesh N_L N N_S)
    (α : ℕ) (hα : 1 < α) (R : Matrix (Fin N_S) (Fin N_S) ℂ)
    (b_L : ℝ) {b_S : ℝ} (hbS : 0 ≤ b_S) (b_H : ℝ) :
    let G := rwgGramMatrix M
    let Gp := patchGramMatrix M
    let Glam := pyramidGramMatrix M
    let S_tilde := primalNormStar G M.starMatrix Gp
    let L_tilde := primalNormLoop G M.loopMatrix Glam
    let Th := efieScalarPotential S_tilde R
    let Q := efieProjectorPrecond S_tilde L_tilde α hα b_L b_S b_H
    let QS := (filteredProjectorPrecond S_tilde α hα (-1 / 4)).map Complex.ofReal
    filteredProjectorPrecond S_tilde α hα (-1 / 4) *
        filteredProjectorPrecond L_tilde α hα (1 / 4) = 0 ∧
      Q * Th * Q = (-(b_S : ℂ)) • (QS * Th * QS) := by
  have hG := rwgGramMatrix_posDef M
  have hortho_norm : (primalNormStar (rwgGramMatrix M) M.starMatrix (patchGramMatrix M))ᵀ *
      primalNormLoop (rwgGramMatrix M) M.loopMatrix (pyramidGramMatrix M) = 0 := by
    rw [← Matrix.transpose_zero,
      ← primalNormLoop_transpose_mul_primalNormStar hG M.starMatrix_transpose_mul_loopMatrix
          (patchGramMatrix M) (pyramidGramMatrix M),
      Matrix.transpose_mul, Matrix.transpose_transpose]
  exact ⟨(filteredProjectorPrecond_mul_of_ortho hortho_norm α hα (-1 / 4) (1 / 4)).1,
    efieProjectorPrecond_mul_Th_mul_self hortho_norm R α hα b_L hbS b_H⟩

end EFIEPreconditioning

end Papers.arxiv_2211_07704
