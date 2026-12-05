module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaohan Wu, "Impedance Variation Detection
   at MISO Receivers", arXiv:2211.03677 (v1), https://arxiv.org/abs/2211.03677v1, DOI:
   https://doi.org/10.1109/LCOMM.2022.3208875. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03677.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# MISO Impedance Variation Detection: Appendix Gaussian PDF Derivations

This module formalizes Appendix Equations (29)–(30) of
Shaohan Wu, *"Impedance Variation Detection at MISO Receivers"* (`arXiv:2211.03677v1`), and
bridges the vectorized observation density `obsPdfVec` to the canonical proper complex Gaussian
probability density `TauCeti.Probability.properComplexGaussianPDFReal` and Lebesgue density.

## Main declarations

- `Papers.arxiv_2211_03677.vecObsCovMatrix_inv_eq_kronecker`: Kronecker inverse identity
  $\mathbf{\Sigma}_{\mathbf{y}}^{-1} =
  (\sigma_h^2 \mathbf{C} + \sigma_n^2 \mathbf{I}_L)^{-1} \otimes \mathbf{I}_N$.
- `Papers.arxiv_2211_03677.obsPdfVec_eq_properComplexGaussianPDFReal`,
  `Papers.arxiv_2211_03677.properComplexGaussianMeasure_vecObsCovMatrix_eq_withDensity`,
  `Papers.arxiv_2211_03677.hasPDF_vec_obs`,
  `Papers.arxiv_2211_03677.pdf_vec_obs_ae_eq_obsPdfVec`: identification of `obsPdfVec` with
  `properComplexGaussianPDFReal` and the Radon–Nikodym Lebesgue density of
  $\mathrm{vec}(\mathbf{Y}_i) \sim \mathcal{CN}(\mathbf{0}_{NL}, \mathbf{\Sigma}_{\mathbf{y}})$.
- `Papers.arxiv_2211_03677.det_shiftedCov_eq_det_diagonal`,
  `Papers.arxiv_2211_03677.det_pi_smul_vecObsCovMatrix`,
  `Papers.arxiv_2211_03677.diagonal_eigenCovScale_inv`,
  `Papers.arxiv_2211_03677.shiftedCov_inv_eq`,
  `Papers.arxiv_2211_03677.trace_shiftedCov_inv_eq_trace_diagonal_inv`,
  `Papers.arxiv_2211_03677.trace_diagonal_inv_eq_sum_sufficientStat`: determinant, inverse,
  and trace reductions for the Appendix derivation.
- `Papers.arxiv_2211_03677.obsPdfVec_eq_obsPdfTrace`,
  `Papers.arxiv_2211_03677.obsPdfTrace_eq_obsPdfEigenTrace`,
  `Papers.arxiv_2211_03677.obsPdfEigenTrace_eq_obsPdfSufficientStat`,
  `Papers.arxiv_2211_03677.obsPdfVec_eq_obsPdfSufficientStat`,
  `Papers.arxiv_2211_03677.obsPdfSufficientStat_pos`,
  `Papers.arxiv_2211_03677.obsPdfVec_pos`: complete chain reducing $p(\mathbf{y})$ in
  Equation (29) to the factored sufficient-statistic density $p(\mathbf{s})$ in Equation (30).

## Source correspondence

- `\label{eq_pdf_y}` (`MISOdet_v10_11_7_2022.tex:585-599`): `vecObsCovMatrix_inv_eq_kronecker`,
  `obsPdfVec_eq_properComplexGaussianPDFReal`, `det_pi_smul_vecObsCovMatrix`,
  `obsPdfVec_eq_obsPdfTrace`, plus `Matrix.trace_mul_four_eq_vec_dotProduct_kronecker` and
  `Matrix.star_vec_dotProduct_kronecker_one_mulVec_vec` from
  `PaperLib.LinearAlgebra.Matrix.KroneckerTrace`.
- `\label{eq_pdf_s}` (`MISOdet_v10_11_7_2022.tex:602-607`): `det_shiftedCov_eq_det_diagonal`,
  `diagonal_eigenCovScale_inv`, `shiftedCov_inv_eq`,
  `trace_shiftedCov_inv_eq_trace_diagonal_inv`, `trace_diagonal_inv_eq_sum_sufficientStat`,
  `obsPdfTrace_eq_obsPdfEigenTrace`, `obsPdfEigenTrace_eq_obsPdfSufficientStat`,
  `obsPdfVec_eq_obsPdfSufficientStat`.

## Formalization Notes

None in the Appendix.
-/

public section

namespace Papers.arxiv_2211_03677

open Matrix Complex MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Kronecker Matrix ComplexConjugate ComplexOrder

variable {N L : ℕ}

/-- Kronecker inverse identity for the vectorized observation covariance:
$\mathbf{\Sigma}_{\mathbf{y}}^{-1} =
((\sigma_h^2 \mathbf{C} + \sigma_n^2 \mathbf{I}_L) \otimes \mathbf{I}_N)^{-1} =
(\sigma_h^2 \mathbf{C} + \sigma_n^2 \mathbf{I}_L)^{-1} \otimes \mathbf{I}_N$. -/
theorem vecObsCovMatrix_inv_eq_kronecker (N : ℕ) (σ_h_sq σ_n_sq : ℝ)
    (C : Matrix (Fin L) (Fin L) ℂ) :
    (vecObsCovMatrix N σ_h_sq σ_n_sq C)⁻¹ =
      ((((σ_h_sq : ℂ)) • C + ((σ_n_sq : ℂ)) • (1 : Matrix (Fin L) (Fin L) ℂ))⁻¹) ⊗ₖ
        (1 : Matrix (Fin N) (Fin N) ℂ) := by
  rw [vecObsCovMatrix_eq_kronecker]
  let A : Matrix (Fin L) (Fin L) ℂ :=
    ((σ_h_sq : ℂ)) • C + ((σ_n_sq : ℂ)) • (1 : Matrix (Fin L) (Fin L) ℂ)
  change (A ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ = A⁻¹ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · ext ⟨i, j⟩ _
    exact Fin.elim0 j
  · by_cases hA : IsUnit A.det
    · apply inv_eq_right_inv
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv A hA, Matrix.mul_one,
        Matrix.one_kronecker_one]
    · have hA0 : A.det = 0 := by simpa [isUnit_iff_ne_zero] using hA
      have hK0 : (A ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)).det = 0 := by
        rw [det_kronecker, Fintype.card_fin, Fintype.card_fin, det_one, one_pow, mul_one,
          hA0, zero_pow (Nat.ne_of_gt hN)]
      have hAinv : A⁻¹ = 0 := by rw [Matrix.inv_def, hA0, Ring.inverse_zero, zero_smul]
      have hKinv : (A ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ = 0 := by
        rw [Matrix.inv_def, hK0, Ring.inverse_zero, zero_smul]
      rw [hKinv, hAinv, Matrix.zero_kronecker]

/-- Exact identification of `obsPdfVec` with `TauCeti.Probability.properComplexGaussianPDFReal`
at mean zero and covariance `vecObsCovMatrix N σ_h_sq σ_n_sq C` whenever $\mathbf{C}$ is positive
semidefinite, $\sigma_h^2 \ge 0$, and $\sigma_n^2 > 0$. -/
theorem obsPdfVec_eq_properComplexGaussianPDFReal
    {C : Matrix (Fin L) (Fin L) ℂ} (hC : C.PosSemidef)
    (Y : Matrix (Fin N) (Fin L) ℂ) {σ_h_sq σ_n_sq : ℝ} (hσh : 0 ≤ σ_h_sq) (hσn : 0 < σ_n_sq) :
    obsPdfVec Y C σ_h_sq σ_n_sq =
      properComplexGaussianPDFReal 0 (vecObsCovMatrix N σ_h_sq σ_n_sq C) (Matrix.vec Y) := by
  have hpd := vecObsCovMatrix_posDef (N := N) hC hσh hσn
  rw [obsPdfVec_def, properComplexGaussianPDFReal_of_posDef 0 (Matrix.vec Y) hpd, sub_zero,
    det_smul, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hre :
      ((Real.pi : ℂ) ^ (L * N) * (vecObsCovMatrix N σ_h_sq σ_n_sq C).det).re =
        Real.pi ^ (L * N) * (vecObsCovMatrix N σ_h_sq σ_n_sq C).det.re := by
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rw [hre, div_eq_inv_mul]

/-- The proper complex Gaussian distribution $\mathcal{CN}(\mathbf{0}_{NL},
\mathbf{\Sigma}_{\mathbf{y}})$ equals the Lebesgue measure with density
`ENNReal.ofReal (obsPdfVec ...)` when $\mathbf{C}$ is positive semidefinite, $\sigma_h^2 \ge 0$,
and $\sigma_n^2 > 0$. -/
theorem properComplexGaussianMeasure_vecObsCovMatrix_eq_withDensity
    {C : Matrix (Fin L) (Fin L) ℂ} (hC : C.PosSemidef)
    {σ_h_sq σ_n_sq : ℝ} (hσh : 0 ≤ σ_h_sq) (hσn : 0 < σ_n_sq) :
    properComplexGaussianMeasure 0 (vecObsCovMatrix N σ_h_sq σ_n_sq C) =
      volume.withDensity
        (fun y : Fin L × Fin N → ℂ ↦
          ENNReal.ofReal (obsPdfVec (Matrix.of fun m k ↦ y (k, m)) C σ_h_sq σ_n_sq)) := by
  have hpd := vecObsCovMatrix_posDef (N := N) hC hσh hσn
  rw [properComplexGaussianMeasure_eq_withDensity 0 hpd]
  congr 1
  ext y
  rw [properComplexGaussianPDF_eq_ofReal]
  dsimp only
  have hvec : Matrix.vec (Matrix.of fun m k ↦ y (k, m)) = y := by
    ext ⟨k, m⟩
    rfl
  rw [obsPdfVec_eq_properComplexGaussianPDFReal hC _ hσh hσn, hvec]

/-- Whenever $\mathrm{vec}(\mathbf{Y}) \sim \mathcal{CN}(\mathbf{0}_{NL},
\mathbf{\Sigma}_{\mathbf{y}})$ with $\mathbf{C}$ positive semidefinite, $\sigma_h^2 \ge 0$, and
$\sigma_n^2 > 0$, $\mathrm{vec}(\mathbf{Y})$ admits a Lebesgue probability density function. -/
theorem hasPDF_vec_obs {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {Y : Ω → Matrix (Fin N) (Fin L) ℂ} {C : Matrix (Fin L) (Fin L) ℂ}
    (hC : C.PosSemidef) {σ_h_sq σ_n_sq : ℝ} (hσh : 0 ≤ σ_h_sq) (hσn : 0 < σ_n_sq)
    (hY : HasLaw (fun ω ↦ Matrix.vec (Y ω))
      (properComplexGaussianMeasure 0 (vecObsCovMatrix N σ_h_sq σ_n_sq C)) Pr) :
    HasPDF (fun ω ↦ Matrix.vec (Y ω)) Pr :=
  hasPDF_of_hasLaw_properComplexGaussianMeasure (vecObsCovMatrix_posDef hC hσh hσn) hY

/-- Almost-everywhere equality between the Radon–Nikodym Lebesgue density of
$\mathrm{vec}(\mathbf{Y}) \sim \mathcal{CN}(\mathbf{0}_{NL}, \mathbf{\Sigma}_{\mathbf{y}})$
and `ENNReal.ofReal (obsPdfVec · C σ_h_sq σ_n_sq)`. -/
theorem pdf_vec_obs_ae_eq_obsPdfVec {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {Y : Ω → Matrix (Fin N) (Fin L) ℂ} {C : Matrix (Fin L) (Fin L) ℂ}
    (hC : C.PosSemidef) {σ_h_sq σ_n_sq : ℝ} (hσh : 0 ≤ σ_h_sq) (hσn : 0 < σ_n_sq)
    (hY : HasLaw (fun ω ↦ Matrix.vec (Y ω))
      (properComplexGaussianMeasure 0 (vecObsCovMatrix N σ_h_sq σ_n_sq C)) Pr) :
    pdf (fun ω ↦ Matrix.vec (Y ω)) Pr =ᵐ[volume]
      fun y : Fin L × Fin N → ℂ ↦
        ENNReal.ofReal (obsPdfVec (Matrix.of fun m k ↦ y (k, m)) C σ_h_sq σ_n_sq) := by
  have hpd := vecObsCovMatrix_posDef (N := N) hC hσh hσn
  filter_upwards [pdf_eq_properComplexGaussianPDF_of_hasLaw_properComplexGaussianMeasure hpd hY]
    with y hy
  rw [hy, properComplexGaussianPDF_eq_ofReal]
  dsimp only
  have hvec : Matrix.vec (Matrix.of fun m k ↦ y (k, m)) = y := by
    ext ⟨k, m⟩
    rfl
  rw [obsPdfVec_eq_properComplexGaussianPDFReal hC _ hσh hσn, hvec]

/-- Inverse of the diagonal shifted eigenvalue matrix when every shifted eigenvalue
$\beta_k = \lambda_k \sigma_h^2 + \sigma_n^2$ is non-zero. -/
theorem diagonal_eigenCovScale_inv (lam : Fin L → ℝ) (σ_h_sq σ_n_sq : ℝ)
    (hβ : ∀ k : Fin L, eigenCovScale lam σ_h_sq σ_n_sq k ≠ 0) :
    (diagonal (fun k ↦ ((eigenCovScale lam σ_h_sq σ_n_sq k : ℝ) : ℂ)))⁻¹ =
      diagonal (fun k ↦ (((eigenCovScale lam σ_h_sq σ_n_sq k)⁻¹ : ℝ) : ℂ)) := by
  apply inv_eq_right_inv
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext k
  push_cast
  exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hβ k))

/-- Under a unitary eigendecomposition $\mathbf{C} = \mathbf{Q}\mathbf{\Lambda}\mathbf{Q}^H$,
the inverse of $\sigma_h^2 \mathbf{C} + \sigma_n^2 \mathbf{I}_L$ factors as
$\mathbf{Q} (\sigma_h^2 \mathbf{\Lambda} + \sigma_n^2 \mathbf{I}_L)^{-1} \mathbf{Q}^H$. -/
theorem shiftedCov_inv_eq {C Q : Matrix (Fin L) (Fin L) ℂ} {lam : Fin L → ℝ}
    (hC : IsUnitaryEigenDecomp C Q lam) (σ_h_sq σ_n_sq : ℝ) :
    (((σ_h_sq : ℂ)) • C + ((σ_n_sq : ℂ)) • (1 : Matrix (Fin L) (Fin L) ℂ))⁻¹ =
      Q * (diagonal (fun k ↦ ((eigenCovScale lam σ_h_sq σ_n_sq k : ℝ) : ℂ)))⁻¹ * Qᴴ := by
  have hQ_inv : Q⁻¹ = Qᴴ := inv_eq_left_inv hC.conjTranspose_mul_self
  have hQh_inv : (Qᴴ)⁻¹ = Q := inv_eq_left_inv hC.mul_conjTranspose_self
  rw [shiftedCov_eq_mul_diagonal hC σ_h_sq σ_n_sq]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hQ_inv, hQh_inv, Matrix.mul_assoc]

/-- Under a unitary eigendecomposition $\mathbf{C} = \mathbf{Q}\mathbf{\Lambda}\mathbf{Q}^H$,
the determinant of $\sigma_h^2 \mathbf{C} + \sigma_n^2 \mathbf{I}_L$ equals the determinant of
$\sigma_h^2 \mathbf{\Lambda} + \sigma_n^2 \mathbf{I}_L$. -/
theorem det_shiftedCov_eq_det_diagonal {C Q : Matrix (Fin L) (Fin L) ℂ} {lam : Fin L → ℝ}
    (hC : IsUnitaryEigenDecomp C Q lam) (σ_h_sq σ_n_sq : ℝ) :
    (((σ_h_sq : ℂ)) • C + ((σ_n_sq : ℂ)) • (1 : Matrix (Fin L) (Fin L) ℂ)).det =
      (diagonal (fun k ↦ ((eigenCovScale lam σ_h_sq σ_n_sq k : ℝ) : ℂ))).det := by
  rw [shiftedCov_eq_mul_diagonal hC σ_h_sq σ_n_sq, det_mul, det_mul,
    mul_right_comm, ← det_mul, hC.mul_conjTranspose_self, det_one, one_mul]

/-- Determinant of the vectorized observation covariance $\pi \mathbf{\Sigma}_{\mathbf{y}}$:
$$\det(\pi \mathbf{\Sigma}_{\mathbf{y}}) =
  \pi^{NL} \det(\sigma_h^2 \mathbf{C} + \sigma_n^2 \mathbf{I}_L)^N .$$ -/
theorem det_pi_smul_vecObsCovMatrix (N : ℕ) (σ_h_sq σ_n_sq : ℝ)
    (C : Matrix (Fin L) (Fin L) ℂ) :
    (((Real.pi : ℂ)) • vecObsCovMatrix N σ_h_sq σ_n_sq C).det =
      (Real.pi : ℂ) ^ (L * N) *
        (((σ_h_sq : ℂ)) • C + ((σ_n_sq : ℂ)) • (1 : Matrix (Fin L) (Fin L) ℂ)).det ^ N := by
  rw [det_smul, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    vecObsCovMatrix_eq_kronecker, det_kronecker, Fintype.card_fin, Fintype.card_fin,
    det_one, one_pow, mul_one]

/-- Trace reduction of the quadratic form under unitary eigendecomposition:
$$\mathrm{Tr}\left[\mathbf{Y}^* (\sigma_h^2 \mathbf{C} + \sigma_n^2 \mathbf{I}_L)^{-1}
  \mathbf{Y}^T\right]
  = \mathrm{Tr}\left[(\sigma_h^2 \mathbf{\Lambda} + \sigma_n^2 \mathbf{I}_L)^{-1}
      (\mathbf{Q}^H \mathbf{Y}^T \mathbf{Y}^* \mathbf{Q})\right] .$$ -/
theorem trace_shiftedCov_inv_eq_trace_diagonal_inv {C Q : Matrix (Fin L) (Fin L) ℂ}
    {lam : Fin L → ℝ} (hC : IsUnitaryEigenDecomp C Q lam)
    (Y : Matrix (Fin N) (Fin L) ℂ) (σ_h_sq σ_n_sq : ℝ) :
    (Y.map star *
        (((σ_h_sq : ℂ)) • C + ((σ_n_sq : ℂ)) • (1 : Matrix (Fin L) (Fin L) ℂ))⁻¹ *
        Yᵀ).trace =
      ((diagonal (fun k ↦ ((eigenCovScale lam σ_h_sq σ_n_sq k : ℝ) : ℂ)))⁻¹ *
        (Qᴴ * Yᵀ * Y.map star * Q)).trace := by
  rw [shiftedCov_inv_eq hC σ_h_sq σ_n_sq]
  have hcyc :=
    trace_mul_comm (Y.map star * Q)
      ((diagonal (fun k ↦ ((eigenCovScale lam σ_h_sq σ_n_sq k : ℝ) : ℂ)))⁻¹ * Qᴴ * Yᵀ)
  simpa [Matrix.mul_assoc] using hcyc

/-- Trace evaluation in terms of the decorrelated sample covariance sufficient statistic
$\mathbf{s} = \mathrm{diag}\left(\frac{1}{N}
\mathbf{Q}^H \mathbf{Y}^T \mathbf{Y}^* \mathbf{Q}\right)$:
$$\mathrm{Tr}\left[(\sigma_h^2 \mathbf{\Lambda} + \sigma_n^2 \mathbf{I}_L)^{-1}
    (\mathbf{Q}^H \mathbf{Y}^T \mathbf{Y}^* \mathbf{Q})\right]
  = N \sum_{k=1}^L \frac{s_k}{\lambda_k \sigma_h^2 + \sigma_n^2} .$$ -/
theorem trace_diagonal_inv_eq_sum_sufficientStat (Q : Matrix (Fin L) (Fin L) ℂ)
    (Y : Matrix (Fin N) (Fin L) ℂ) (lam : Fin L → ℝ) (σ_h_sq σ_n_sq : ℝ) (hN : N ≠ 0)
    (hβ : ∀ k : Fin L, eigenCovScale lam σ_h_sq σ_n_sq k ≠ 0) :
    ((diagonal (fun k ↦ ((eigenCovScale lam σ_h_sq σ_n_sq k : ℝ) : ℂ)))⁻¹ *
        (Qᴴ * Yᵀ * Y.map star * Q)).trace =
      ((N : ℝ) * ∑ k : Fin L,
        decorrelatedSampleCov Q Y k / eigenCovScale lam σ_h_sq σ_n_sq k : ℝ) := by
  rw [diagonal_eigenCovScale_inv lam σ_h_sq σ_n_sq hβ]
  change ∑ k : Fin L,
      (diagonal (fun k ↦ (((eigenCovScale lam σ_h_sq σ_n_sq k)⁻¹ : ℝ) : ℂ)) *
        (Qᴴ * Yᵀ * Y.map star * Q)) k k = _
  simp_rw [diagonal_mul]
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hterm : ∀ k : Fin L,
      (((eigenCovScale lam σ_h_sq σ_n_sq k)⁻¹ : ℝ) : ℂ) * (Qᴴ * Yᵀ * Y.map star * Q) k k =
        (N : ℂ) * ((decorrelatedSampleCov Q Y k / eigenCovScale lam σ_h_sq σ_n_sq k : ℝ) : ℂ) := by
    intro k
    have hs := decorrelatedSampleCovComplex_eq_ofReal Q Y k
    rw [decorrelatedSampleCovComplex_def] at hs
    change (((1 / (N : ℝ) : ℝ) : ℂ)) * (Qᴴ * Yᵀ * Y.map star * Q) k k =
      (decorrelatedSampleCov Q Y k : ℂ) at hs
    have hqk : (Qᴴ * Yᵀ * Y.map star * Q) k k = (N : ℂ) * (decorrelatedSampleCov Q Y k : ℂ) := by
      calc
        (Qᴴ * Yᵀ * Y.map star * Q) k k =
            (N : ℂ) * ((((1 / (N : ℝ) : ℝ) : ℂ)) * (Qᴴ * Yᵀ * Y.map star * Q) k k) := by
          push_cast
          field_simp [hN_ne]
        _ = (N : ℂ) * (decorrelatedSampleCov Q Y k : ℂ) := by rw [hs]
    rw [hqk]
    push_cast
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  push_cast
  rfl

/-- Equation (29), step 1: equality of the vectorized complex Gaussian density and its
matrix-trace representation `obsPdfVec Y C σ_h_sq σ_n_sq = obsPdfTrace Y C σ_h_sq σ_n_sq`. -/
theorem obsPdfVec_eq_obsPdfTrace {C Q : Matrix (Fin L) (Fin L) ℂ} {lam : Fin L → ℝ}
    (hC : IsUnitaryEigenDecomp C Q lam) (Y : Matrix (Fin N) (Fin L) ℂ)
    (σ_h_sq σ_n_sq : ℝ) :
    obsPdfVec Y C σ_h_sq σ_n_sq = obsPdfTrace Y C σ_h_sq σ_n_sq := by
  rw [obsPdfVec_def, obsPdfTrace_def, vecObsCovMatrix_inv_eq_kronecker,
    PaperLib.Matrix.star_vec_dotProduct_kronecker_one_mulVec_vec, det_pi_smul_vecObsCovMatrix]
  have hdet_real :
      (((σ_h_sq : ℂ)) • C + ((σ_n_sq : ℂ)) • (1 : Matrix (Fin L) (Fin L) ℂ)).det =
        ((∏ k : Fin L, eigenCovScale lam σ_h_sq σ_n_sq k : ℝ) : ℂ) := by
    rw [det_shiftedCov_eq_det_diagonal hC σ_h_sq σ_n_sq, det_diagonal]
    push_cast
    rfl
  rw [hdet_real]
  have hre :
      ((Real.pi : ℂ) ^ (L * N) *
          (((∏ k : Fin L, eigenCovScale lam σ_h_sq σ_n_sq k : ℝ) : ℂ) ^ N)).re =
        Real.pi ^ (N * L) * (∏ k : Fin L, eigenCovScale lam σ_h_sq σ_n_sq k) ^ N := by
    rw [mul_comm L N, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  rw [hre, Complex.ofReal_re, mul_inv, _root_.zpow_neg, zpow_natCast]

/-- Equation (30), step 1: equality of the matrix-trace observation density and the
eigendecomposed matrix-trace observation density. -/
theorem obsPdfTrace_eq_obsPdfEigenTrace {C Q : Matrix (Fin L) (Fin L) ℂ} {lam : Fin L → ℝ}
    (hC : IsUnitaryEigenDecomp C Q lam) (Y : Matrix (Fin N) (Fin L) ℂ)
    (σ_h_sq σ_n_sq : ℝ) :
    obsPdfTrace Y C σ_h_sq σ_n_sq = obsPdfEigenTrace Y Q lam σ_h_sq σ_n_sq := by
  rw [obsPdfTrace_def, obsPdfEigenTrace_def, det_shiftedCov_eq_det_diagonal hC σ_h_sq σ_n_sq,
    trace_shiftedCov_inv_eq_trace_diagonal_inv hC Y σ_h_sq σ_n_sq]

/-- Equation (30), step 2: equality of the eigendecomposed matrix-trace density and the factored
sufficient-statistic density. -/
theorem obsPdfEigenTrace_eq_obsPdfSufficientStat (Q : Matrix (Fin L) (Fin L) ℂ)
    (Y : Matrix (Fin N) (Fin L) ℂ) (lam : Fin L → ℝ) (σ_h_sq σ_n_sq : ℝ) (hN : N ≠ 0)
    (hβ : ∀ k : Fin L, eigenCovScale lam σ_h_sq σ_n_sq k ≠ 0) :
    obsPdfEigenTrace Y Q lam σ_h_sq σ_n_sq =
      obsPdfSufficientStat N (decorrelatedSampleCov Q Y) lam σ_h_sq σ_n_sq := by
  rw [obsPdfEigenTrace_def, obsPdfSufficientStat_def,
    trace_diagonal_inv_eq_sum_sufficientStat Q Y lam σ_h_sq σ_n_sq hN hβ,
    Complex.ofReal_re, neg_mul, det_diagonal]
  have hprod :
      ((∏ k : Fin L, ((eigenCovScale lam σ_h_sq σ_n_sq k : ℝ) : ℂ)).re ^ N)⁻¹ =
        ∏ k : Fin L, (eigenCovScale lam σ_h_sq σ_n_sq k) ^ (-(N : ℤ)) := by
    rw [← Complex.ofReal_prod, Complex.ofReal_re, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [_root_.zpow_neg, zpow_natCast]
  rw [hprod]

/-- Complete Appendix PDF reduction (Equations (29)–(30)): reducing $p(\mathbf{y})$ to
$p(\mathbf{s})$ in terms of `decorrelatedSampleCov Q Y`. -/
theorem obsPdfVec_eq_obsPdfSufficientStat {C Q : Matrix (Fin L) (Fin L) ℂ} {lam : Fin L → ℝ}
    (hC : IsUnitaryEigenDecomp C Q lam) (Y : Matrix (Fin N) (Fin L) ℂ)
    (σ_h_sq σ_n_sq : ℝ) (hN : N ≠ 0)
    (hβ : ∀ k : Fin L, eigenCovScale lam σ_h_sq σ_n_sq k ≠ 0) :
    obsPdfVec Y C σ_h_sq σ_n_sq =
      obsPdfSufficientStat N (decorrelatedSampleCov Q Y) lam σ_h_sq σ_n_sq := by
  rw [obsPdfVec_eq_obsPdfTrace hC Y σ_h_sq σ_n_sq,
    obsPdfTrace_eq_obsPdfEigenTrace hC Y σ_h_sq σ_n_sq,
    obsPdfEigenTrace_eq_obsPdfSufficientStat Q Y lam σ_h_sq σ_n_sq hN hβ]

/-- Positivity of the factored sufficient-statistic density `obsPdfSufficientStat` when every
shifted eigenvalue $\beta_k = \lambda_k \sigma_h^2 + \sigma_n^2$ is strictly positive. -/
theorem obsPdfSufficientStat_pos (N : ℕ) (s lam : Fin L → ℝ) (σ_h_sq σ_n_sq : ℝ)
    (hβ : ∀ k : Fin L, 0 < eigenCovScale lam σ_h_sq σ_n_sq k) :
    0 < obsPdfSufficientStat N s lam σ_h_sq σ_n_sq := by
  rw [obsPdfSufficientStat_def]
  refine mul_pos (mul_pos (zpow_pos Real.pi_pos _) ?_) (Real.exp_pos _)
  exact Finset.prod_pos fun k _ ↦ zpow_pos (hβ k) _

/-- Positivity of `obsPdfVec` under a unitary eigendecomposition with strictly positive shifted
eigenvalues and $N \neq 0$. -/
theorem obsPdfVec_pos {C Q : Matrix (Fin L) (Fin L) ℂ} {lam : Fin L → ℝ}
    (hC : IsUnitaryEigenDecomp C Q lam) (Y : Matrix (Fin N) (Fin L) ℂ)
    (σ_h_sq σ_n_sq : ℝ) (hN : N ≠ 0)
    (hβ : ∀ k : Fin L, 0 < eigenCovScale lam σ_h_sq σ_n_sq k) :
    0 < obsPdfVec Y C σ_h_sq σ_n_sq := by
  rw [obsPdfVec_eq_obsPdfSufficientStat hC Y σ_h_sq σ_n_sq hN (fun k ↦ ne_of_gt (hβ k))]
  exact obsPdfSufficientStat_pos N (decorrelatedSampleCov Q Y) lam σ_h_sq σ_n_sq hβ

end Papers.arxiv_2211_03677
