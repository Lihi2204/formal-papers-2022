module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary M. Pisano, "Conjugate Bayesian
   analysis of compound-symmetric Gaussian models", arXiv:2212.13612 (v1),
   https://arxiv.org/abs/2212.13612. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13612.KnownMeanPriors
import TauCeti.Probability.Distributions.InverseGamma.Basic

/-!
# Unknown-Mean Conjugate Bayesian Analysis for Compound-Symmetric Gaussian Models

Formalizes Section 4 (Theorems 4.1 and 4.2) and Appendix A of
`arXiv:2212.13612v1`, proved unconditionally under
standard Lean axioms:

1. **Unknown-mean Gaussian likelihood and sufficient-statistic decomposition**:
   `csPrecUnknownMeanLikelihood`, `csCovUnknownMeanLikelihood`, `scatter_around_eq_zero`,
   `scatter_around_eq_centeredScatter_add_mean_diff`, `normal_wishart_completion_of_squares`.
2. **Theorem 4**:
   `csPrecRateMat`, `trace_csMatrix_mul_csPrecRateMat`,
   `normalCsPrecPriorPDFReal`, posterior hyperparameter updates (`precUnknownMeanPostMμ`,
   `precUnknownMeanPostMH`, `precUnknownMeanPostNu`, `precUnknownMeanPostBeta1`,
   `precUnknownMeanPostBeta2`), cone-parameter preservation `precUnknownMeanPostBeta_mem_cone`,
   and the exact likelihood-prior kernel identity `thm_prec_prior_unknown_mean_kernel`.
3. **Theorem 5**:
   `normalCsCovPriorPDFReal`, repaired precision-covariance
   bijection `prec_cov_unknown_mean_bijection`, posterior hyperparameter updates
   (`covUnknownMeanPostMSigma`, `covUnknownMeanPostLam1`, `covUnknownMeanPostLam2`), and the
   exact likelihood-prior kernel identity `thm_var_prior_unknown_mean_kernel`.

## Formalization Notes

* In Theorem 4, the posterior updates for
  $m_{\boldsymbol\mu}$ and $\boldsymbol\nu$ print the subscript $m_{\boldsymbol\nu}$ in place of
  $m_{\boldsymbol\mu}$.
* In Appendix A, the reduction proof for Theorem 5
  inverts the scaling constants ($Y_1 = 2d^2 Z_1^{-1}$ and $Y_2 = \frac{2d^2}{(d-1)^2} Z_2^{-1}$
  instead of $Y_1 = \frac{1}{2d^2} Z_1^{-1}$ and $Y_2 = \frac{(d-1)^2}{2d^2} Z_2^{-1}$) and
  states inconsistent formulas for $\beta_1, \beta_2$. The theorem statement itself is exact;
  `prec_cov_unknown_mean_bijection` and `thm_var_prior_unknown_mean_kernel` formalize the
  repaired reduction $\beta_1 = 2d\lambda_1 + \frac{2d}{d-1}\lambda_2$ and
  $\beta_2 = 2d(d-1)\lambda_1 - \frac{2d}{d-1}\lambda_2$.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2212_13612

/-! ### 1. Unknown-Mean Gaussian Likelihood & Sufficient-Statistic Decomposition -/

section UnknownMeanLikelihood

private lemma two_le_cast_real {d : ℕ} (hd : 2 ≤ d) : (2 : ℝ) ≤ (d : ℝ) :=
  Nat.ofNat_le_cast.mpr hd

private lemma d_pos_real {d : ℕ} (hd : 2 ≤ d) : (0 : ℝ) < (d : ℝ) := by
  have := two_le_cast_real hd; linarith

private lemma d_sub_one_pos_real {d : ℕ} (hd : 2 ≤ d) : (0 : ℝ) < (d : ℝ) - 1 := by
  have := two_le_cast_real hd; linarith

private lemma inner_toEuclideanLin_eq_trace_mul_vecMulVec {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, H.toEuclideanLin v⟫ = (H * Matrix.vecMulVec v.ofLp u.ofLp).trace := by
  have h1 : ⟪u, H.toEuclideanLin v⟫ = u.ofLp ⬝ᵥ (H *ᵥ v.ofLp) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [h1, dotProduct, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.vecMulVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma posSemidef_vecMulVec_self {d : ℕ} (v : Fin d → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  refine ⟨?_, fun w ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  · have hsum :
        (w.sum fun i xi ↦ w.sum fun j xj ↦ star xi * Matrix.vecMulVec v v i j * xj) =
          (w.sum fun i xi ↦ xi * v i) ^ 2 := by
      simp only [star_trivial, Matrix.vecMulVec_apply, sq, Finsupp.sum_mul, Finsupp.mul_sum]
      refine Finsupp.sum_congr fun i _ ↦ Finsupp.sum_congr fun j _ ↦ ?_
      ring
    rw [hsum]; exact sq_nonneg _

private lemma sq_sum_le_fin_mul_sum_sq {d : ℕ} (f : Fin d → ℝ) :
    (∑ j : Fin d, f j) ^ 2 ≤ (d : ℝ) * ∑ j : Fin d, f j ^ 2 := by
  have hnonneg : 0 ≤ ∑ j : Fin d, ∑ k : Fin d, (f j - f k) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hexpand :
      ∑ j : Fin d, ∑ k : Fin d, (f j - f k) ^ 2 =
        2 * ((d : ℝ) * ∑ j : Fin d, f j ^ 2 - (∑ j : Fin d, f j) ^ 2) := by
    have hterm : ∀ j k : Fin d, (f j - f k) ^ 2 = f j ^ 2 + f k ^ 2 - 2 * (f j * f k) :=
      fun j k ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← sq]; ring
  linarith

private lemma csPriorNormConst_pos {d : ℕ} (hd : 2 ≤ d) {m β₁ β₂ : ℝ}
    (hm : 0 < m) (hlow : -β₁ < β₂) (hhigh : β₂ < ((d : ℝ) - 1) * β₁) :
    0 < csPriorNormConst d m β₁ β₂ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := d_pos_real hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := d_sub_one_pos_real hd
  rw [csPriorNormConst_apply]
  have h1 : 0 < β₁ + β₂ := by linarith
  have h2 : 0 < ((d : ℝ) - 1) * β₁ - β₂ := by linarith
  have hg1 : 0 < Real.Gamma ((m * ((d : ℝ) - 1) + 2) / 2) :=
    Real.Gamma_pos_of_pos (by nlinarith)
  have hg2 : 0 < Real.Gamma ((m + 2) / 2) := Real.Gamma_pos_of_pos (by linarith)
  positivity

private lemma csHalfPrecToCov_sub_and_sum {d : ℕ} (hd : 2 ≤ d) {η₁ η₂ : ℝ}
    (hη : (η₁, η₂) ∈ csCone d) :
    (csHalfPrecToCov d η₁ η₂).1 - (csHalfPrecToCov d η₁ η₂).2 = (2 * (η₁ - η₂))⁻¹ ∧
      (csHalfPrecToCov d η₁ η₂).1 + ((d : ℝ) - 1) * (csHalfPrecToCov d η₁ η₂).2 =
        (2 * (η₁ + ((d : ℝ) - 1) * η₂))⁻¹ := by
  obtain ⟨hsub, hsum⟩ := (mem_csCone_iff_sub_pos hd (η₁, η₂)).mp hη
  refine ⟨?_, ?_⟩
  · rw [csHalfPrecToCov_apply]
    have hnum : (η₁ + ((d : ℝ) - 2) * η₂) - (-η₂) = 1 * (η₁ + ((d : ℝ) - 1) * η₂) := by ring
    rw [← sub_div, hnum, mul_div_mul_right _ _ hsum.ne', one_div]
  · rw [csHalfPrecToCov_apply]
    have hnum : (η₁ + ((d : ℝ) - 2) * η₂) + ((d : ℝ) - 1) * (-η₂) = 1 * (η₁ - η₂) := by ring
    have hden : 2 * (η₁ - η₂) * (η₁ + ((d : ℝ) - 1) * η₂) =
        (2 * (η₁ + ((d : ℝ) - 1) * η₂)) * (η₁ - η₂) := by ring
    rw [mul_div_assoc', ← add_div, hnum, hden, mul_div_mul_right _ _ hsub.ne', one_div]

/-- Unknown-mean Gaussian likelihood $\prod_{i=1}^n \mathcal{N}_d(\mathbf{x}_i \mid
\boldsymbol\mu, \frac{1}{2}\boldsymbol{\mathcal{H}}^{-1})$ parameterized by half-precision
entries $(\eta_1, \eta_2)$. -/
def csPrecUnknownMeanLikelihood (n d : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (μ : EuclideanSpace ℝ (Fin d)) (η₁ η₂ : ℝ) : ℝ :=
  ∏ i : Fin n,
    TauCeti.Probability.multivariateGaussianPDFReal μ
      ((2 : ℝ)⁻¹ • (csMatrix d η₁ η₂)⁻¹) (x i)

/-- Definitional unfolding of `csPrecUnknownMeanLikelihood`. -/
theorem csPrecUnknownMeanLikelihood_def (n d : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (μ : EuclideanSpace ℝ (Fin d)) (η₁ η₂ : ℝ) :
    csPrecUnknownMeanLikelihood n d x μ η₁ η₂ =
      ∏ i : Fin n,
        TauCeti.Probability.multivariateGaussianPDFReal μ
          ((2 : ℝ)⁻¹ • (csMatrix d η₁ η₂)⁻¹) (x i) := by rfl

/-- Evaluation of `csPrecUnknownMeanLikelihood`. -/
@[simp, grind =]
theorem csPrecUnknownMeanLikelihood_apply (n d : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (μ : EuclideanSpace ℝ (Fin d)) (η₁ η₂ : ℝ) :
    csPrecUnknownMeanLikelihood n d x μ η₁ η₂ =
      ∏ i : Fin n,
        TauCeti.Probability.multivariateGaussianPDFReal μ
          ((2 : ℝ)⁻¹ • (csMatrix d η₁ η₂)⁻¹) (x i) := by rfl

/-- Unknown-mean Gaussian likelihood $\prod_{i=1}^n \mathcal{N}_d(\mathbf{x}_i \mid
\boldsymbol\mu, \boldsymbol\Sigma)$ parameterized by variance-covariance entries
$(\sigma_1, \sigma_2)$. -/
def csCovUnknownMeanLikelihood (n d : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (μ : EuclideanSpace ℝ (Fin d)) (σ₁ σ₂ : ℝ) : ℝ :=
  ∏ i : Fin n,
    TauCeti.Probability.multivariateGaussianPDFReal μ (csMatrix d σ₁ σ₂) (x i)

/-- Definitional unfolding of `csCovUnknownMeanLikelihood`. -/
theorem csCovUnknownMeanLikelihood_def (n d : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (μ : EuclideanSpace ℝ (Fin d)) (σ₁ σ₂ : ℝ) :
    csCovUnknownMeanLikelihood n d x μ σ₁ σ₂ =
      ∏ i : Fin n,
        TauCeti.Probability.multivariateGaussianPDFReal μ (csMatrix d σ₁ σ₂) (x i) := by rfl

/-- Evaluation of `csCovUnknownMeanLikelihood`. -/
@[simp, grind =]
theorem csCovUnknownMeanLikelihood_apply (n d : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (μ : EuclideanSpace ℝ (Fin d)) (σ₁ σ₂ : ℝ) :
    csCovUnknownMeanLikelihood n d x μ σ₁ σ₂ =
      ∏ i : Fin n,
        TauCeti.Probability.multivariateGaussianPDFReal μ (csMatrix d σ₁ σ₂) (x i) := by rfl

/-- Equality of precision-parameterized and covariance-parameterized unknown-mean Gaussian
likelihoods under $(\sigma_1, \sigma_2) = \mathrm{csHalfPrecToCov}_d(\eta_1, \eta_2)$. -/
theorem csPrecUnknownMeanLikelihood_eq_csCovUnknownMeanLikelihood {n d : ℕ} (hd : 2 ≤ d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (μ : EuclideanSpace ℝ (Fin d))
    {η₁ η₂ : ℝ} (hη : (η₁, η₂) ∈ csCone d) :
    csPrecUnknownMeanLikelihood n d x μ η₁ η₂ =
      csCovUnknownMeanLikelihood n d x μ
        (csHalfPrecToCov d η₁ η₂).1 (csHalfPrecToCov d η₁ η₂).2 := by
  simp only [csPrecUnknownMeanLikelihood_apply, csCovUnknownMeanLikelihood_apply,
    csMatrix_csHalfPrecToCov_eq_half_inv hd hη]

private lemma multivariateGaussianPDFReal_inv_smul_csMatrix {d : ℕ} (hd : 2 ≤ d)
    {η₁ η₂ : ℝ} (hη : (η₁, η₂) ∈ csCone d) {c : ℝ} (hc : 0 < c)
    (m x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.Probability.multivariateGaussianPDFReal m (c⁻¹ • (csMatrix d η₁ η₂)⁻¹) x =
      Real.pi ^ (-(d : ℝ) / 2) * (c / 2) ^ ((d : ℝ) / 2) *
        (η₁ - η₂) ^ (((d - 1 : ℕ) : ℝ) / 2) *
        (η₁ + ((d : ℝ) - 1) * η₂) ^ ((1 : ℝ) / 2) *
        Real.exp (-(c / 2) * ⟪x - m, (csMatrix d η₁ η₂).toEuclideanLin (x - m)⟫) := by
  obtain ⟨hsub, hsum⟩ := (mem_csCone_iff_sub_pos hd (η₁, η₂)).mp hη
  dsimp only at hsub hsum
  have hne : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hcard : Fintype.card (Fin d) = d := Fintype.card_fin d
  have hunit : IsUnit (csMatrix d η₁ η₂) := by
    rw [csMatrix_def]
    exact Matrix.isUnit_compoundSymmetric hsub.ne' (by simpa [hcard] using hsum.ne')
  let S : Matrix (Fin d) (Fin d) ℝ := c⁻¹ • (csMatrix d η₁ η₂)⁻¹
  have hS_inv : S⁻¹ = c • csMatrix d η₁ η₂ := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [S]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc.ne', one_smul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]
  have hdet_S :
      S.det = (c⁻¹) ^ d * ((η₁ - η₂) ^ (d - 1) * (η₁ + ((d : ℝ) - 1) * η₂))⁻¹ := by
    dsimp only [S]
    rw [Matrix.det_smul, hcard, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
      csMatrix_def, Matrix.det_compoundSymmetric, hcard]
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  change (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
      Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) = _
  rw [hcard, hdet_S]
  have h2pi : (2 * Real.pi) ^ (-(d : ℝ) / 2) =
      (2 : ℝ) ^ (-(d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 2) :=
    Real.mul_rpow (by norm_num) Real.pi_pos.le
  have hc_pow : ((c⁻¹) ^ d) ^ (-(1 : ℝ) / 2) = c ^ ((d : ℝ) / 2) := by
    rw [inv_pow, ← Real.rpow_natCast, Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), ← Real.rpow_mul hc.le]; congr 1; ring
  have hdet_rpow :
      ((c⁻¹) ^ d * ((η₁ - η₂) ^ (d - 1) * (η₁ + ((d : ℝ) - 1) * η₂))⁻¹) ^ (-(1 : ℝ) / 2) =
        c ^ ((d : ℝ) / 2) * (η₁ - η₂) ^ (((d - 1 : ℕ) : ℝ) / 2) *
          (η₁ + ((d : ℝ) - 1) * η₂) ^ ((1 : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) (by positivity), hc_pow,
      Real.inv_rpow (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (η₁ - η₂), ← Real.rpow_mul hsub.le,
      mul_inv, ← Real.rpow_neg hsub.le, ← Real.rpow_neg hsum.le]
    have ha1 : -(((d - 1 : ℕ) : ℝ) * (-(1 : ℝ) / 2)) = ((d - 1 : ℕ) : ℝ) / 2 := by ring
    have ha2 : -(-(1 : ℝ) / 2) = (1 : ℝ) / 2 := by ring
    rw [ha1, ha2, mul_assoc]
  have hc2 : (2 : ℝ) ^ (-(d : ℝ) / 2) * c ^ ((d : ℝ) / 2) = (c / 2) ^ ((d : ℝ) / 2) := by
    rw [Real.div_rpow hc.le (by norm_num), div_eq_mul_inv, mul_comm]
    congr 1; rw [← Real.rpow_neg (by norm_num)]
    exact congrArg (fun t : ℝ ↦ (2 : ℝ) ^ t) (by ring)
  have hexp :
      -⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2 =
        -(c / 2) * ⟪x - m, (csMatrix d η₁ η₂).toEuclideanLin (x - m)⟫ := by
    rw [hS_inv, map_smul, LinearMap.smul_apply, inner_smul_right]; ring
  rw [h2pi, hdet_rpow, hexp]
  calc
    (2 : ℝ) ^ (-(d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 2) *
        (c ^ ((d : ℝ) / 2) * (η₁ - η₂) ^ (((d - 1 : ℕ) : ℝ) / 2) *
          (η₁ + ((d : ℝ) - 1) * η₂) ^ ((1 : ℝ) / 2)) *
        Real.exp (-(c / 2) * ⟪x - m, (csMatrix d η₁ η₂).toEuclideanLin (x - m)⟫)
      = Real.pi ^ (-(d : ℝ) / 2) * ((2 : ℝ) ^ (-(d : ℝ) / 2) * c ^ ((d : ℝ) / 2)) *
          (η₁ - η₂) ^ (((d - 1 : ℕ) : ℝ) / 2) *
          (η₁ + ((d : ℝ) - 1) * η₂) ^ ((1 : ℝ) / 2) *
          Real.exp (-(c / 2) * ⟪x - m, (csMatrix d η₁ η₂).toEuclideanLin (x - m)⟫) := by ring
    _ = _ := by rw [hc2]

/-- Closed-form product expansion of `csPrecUnknownMeanLikelihood` on `csCone d`. -/
theorem csPrecUnknownMeanLikelihood_eq_prod_exp {n d : ℕ} (hd : 2 ≤ d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (μ : EuclideanSpace ℝ (Fin d))
    {η₁ η₂ : ℝ} (hη : (η₁, η₂) ∈ csCone d) :
    csPrecUnknownMeanLikelihood n d x μ η₁ η₂ =
      Real.pi ^ (-((n * d : ℕ) : ℝ) / 2) *
        (η₁ - η₂) ^ (((n * (d - 1) : ℕ) : ℝ) / 2) *
        (η₁ + ((d : ℝ) - 1) * η₂) ^ ((n : ℝ) / 2) *
        Real.exp (-∑ i : Fin n, ⟪x i - μ, (csMatrix d η₁ η₂).toEuclideanLin (x i - μ)⟫) := by
  obtain ⟨hsub, hsum⟩ := (mem_csCone_iff_sub_pos hd (η₁, η₂)).mp hη
  dsimp only at hsub hsum
  rw [csPrecUnknownMeanLikelihood_apply]
  simp_rw [multivariateGaussianPDFReal_inv_smul_csMatrix hd hη (by norm_num : (0 : ℝ) < 2)]
  norm_num
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum]
  have hpow :
      (Real.pi ^ (-(d : ℝ) / 2) * (η₁ - η₂) ^ (((d - 1 : ℕ) : ℝ) / 2) *
        (η₁ + ((d : ℝ) - 1) * η₂) ^ ((1 : ℝ) / 2)) ^ n =
      Real.pi ^ (-((n * d : ℕ) : ℝ) / 2) *
        (η₁ - η₂) ^ (((n * (d - 1) : ℕ) : ℝ) / 2) *
        (η₁ + ((d : ℝ) - 1) * η₂) ^ ((n : ℝ) / 2) := by
    rw [mul_pow, mul_pow,
      ← Real.rpow_natCast (Real.pi ^ _), ← Real.rpow_mul Real.pi_pos.le,
      ← Real.rpow_natCast ((η₁ - η₂) ^ _), ← Real.rpow_mul hsub.le,
      ← Real.rpow_natCast ((η₁ + ((d : ℝ) - 1) * η₂) ^ _), ← Real.rpow_mul hsum.le]
    simp only [Nat.cast_mul]; congr 1
    · congr 1 <;> congr 1 <;> ring
    · congr 1; ring
  rw [hpow, Finset.sum_neg_distrib]; simp only [Nat.cast_mul]

/-- Boundary case `n = 0` of the scatter-matrix decomposition. -/
theorem scatter_around_eq_zero {d : ℕ} (x : Fin 0 → EuclideanSpace ℝ (Fin d))
    (μ : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin 0, Matrix.vecMulVec (x i - μ).ofLp (x i - μ).ofLp = 0 := by simp

/-- Sufficient-statistic decomposition of the scatter matrix around an arbitrary mean vector
$\boldsymbol\mu$ when $1 \le n$. -/
theorem scatter_around_eq_centeredScatter_add_mean_diff {n d : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (μ : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin n, Matrix.vecMulVec (x i - μ).ofLp (x i - μ).ofLp =
      centeredScatter x +
        (n : ℝ) • Matrix.vecMulVec (sampleMean x - μ).ofLp (sampleMean x - μ).ofLp := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_zero : ∀ j : Fin d, ∑ i : Fin n, (x i j - sampleMean x j) = 0 := fun j ↦ by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      sampleMean_apply]
    field_simp [hn_pos.ne']; ring
  ext j k
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    centeredScatter_apply, PiLp.sub_apply, smul_eq_mul]
  have hterm : ∀ i : Fin n,
      (x i j - μ j) * (x i k - μ k) =
        (x i j - sampleMean x j) * (x i k - sampleMean x k) +
          (x i j - sampleMean x j) * (sampleMean x k - μ k) +
          (sampleMean x j - μ j) * (x i k - sampleMean x k) +
          (sampleMean x j - μ j) * (sampleMean x k - μ k) := fun i ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    hsum_zero, zero_mul, mul_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- Normal--Wishart completion of squares for the quadratic forms in $\boldsymbol\mu$ and
$\mathbf{x}_1, \dots, \mathbf{x}_n$. -/
theorem normal_wishart_completion_of_squares {n d : ℕ} (hn : 1 ≤ n) {m_μ : ℝ} (hm_μ : 0 < m_μ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (ν μ : EuclideanSpace ℝ (Fin d))
    (H : Matrix (Fin d) (Fin d) ℝ) :
    let m_μ' := m_μ + (n : ℝ)
    let ν' := (1 / m_μ') • (m_μ • ν + (n : ℝ) • sampleMean x)
    m_μ * ⟪μ - ν, H.toEuclideanLin (μ - ν)⟫ +
        ∑ i : Fin n, ⟪x i - μ, H.toEuclideanLin (x i - μ)⟫ =
      m_μ' * ⟪μ - ν', H.toEuclideanLin (μ - ν')⟫ +
        (H * (centeredScatter x +
          ((m_μ * (n : ℝ)) / m_μ') •
            Matrix.vecMulVec (sampleMean x - ν).ofLp (sampleMean x - ν).ofLp)).trace := by
  intro m_μ' ν'
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_μ'_pos : 0 < m_μ' := by dsimp only [m_μ']; linarith
  have hm_μ'_ne : m_μ' ≠ 0 := hm_μ'_pos.ne'
  have hsum_trace :
      ∑ i : Fin n, ⟪x i - μ, H.toEuclideanLin (x i - μ)⟫ =
        (H * centeredScatter x).trace +
          (n : ℝ) * ⟪μ - sampleMean x, H.toEuclideanLin (μ - sampleMean x)⟫ := by
    simp_rw [inner_toEuclideanLin_eq_trace_mul_vecMulVec]
    rw [← Matrix.trace_sum, ← Matrix.mul_sum,
      scatter_around_eq_centeredScatter_add_mean_diff hn x μ, Matrix.mul_add, Matrix.trace_add,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have hvv :
        Matrix.vecMulVec (sampleMean x - μ).ofLp (sampleMean x - μ).ofLp =
          Matrix.vecMulVec (μ - sampleMean x).ofLp (μ - sampleMean x).ofLp := by
      funext j k; simp only [Matrix.vecMulVec_apply, PiLp.sub_apply]; ring
    rw [hvv]
  have hdiff1 : ν' - ν = ((n : ℝ) / m_μ') • (sampleMean x - ν) := by
    ext j; simp only [ν', m_μ', PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    field_simp [hm_μ'_ne]; ring
  have hdiff2 : ν' - sampleMean x = -(m_μ / m_μ') • (sampleMean x - ν) := by
    ext j; simp only [ν', m_μ', PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    field_simp [hm_μ'_ne]; ring
  let B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u v ↦ ⟪u, H.toEuclideanLin v⟫
  have hB_add_l : ∀ u₁ u₂ v, B (u₁ + u₂) v = B u₁ v + B u₂ v := fun u₁ u₂ v ↦ inner_add_left _ _ _
  have hB_add_r : ∀ u v₁ v₂, B u (v₁ + v₂) = B u v₁ + B u v₂ := fun u v₁ v₂ ↦ by
    dsimp only [B]; rw [map_add, inner_add_right]
  have hB_smul_l : ∀ (c : ℝ) u v, B (c • u) v = c * B u v := fun c u v ↦ by
    dsimp only [B]; rw [real_inner_smul_left]
  have hB_smul_r : ∀ (c : ℝ) u v, B u (c • v) = c * B u v := fun c u v ↦ by
    dsimp only [B]; rw [map_smul, real_inner_smul_right]
  have hdecomp1 : μ - ν = (μ - ν') + ((n : ℝ) / m_μ') • (sampleMean x - ν) := by
    rw [← hdiff1]; abel
  have hdecomp2 : μ - sampleMean x = (μ - ν') + (-(m_μ / m_μ')) • (sampleMean x - ν) := by
    have : μ - sampleMean x = (μ - ν') + (ν' - sampleMean x) := by abel
    rw [this, hdiff2, neg_smul]
  have hq1 :
      B (μ - ν) (μ - ν) =
        B (μ - ν') (μ - ν') + ((n : ℝ) / m_μ') * B (μ - ν') (sampleMean x - ν) +
          ((n : ℝ) / m_μ') * B (sampleMean x - ν) (μ - ν') +
          ((n : ℝ) / m_μ') ^ 2 * B (sampleMean x - ν) (sampleMean x - ν) := by
    rw [hdecomp1, hB_add_l, hB_add_r, hB_add_r, hB_smul_l, hB_smul_r, hB_smul_l, hB_smul_r]; ring
  have hq2 :
      B (μ - sampleMean x) (μ - sampleMean x) =
        B (μ - ν') (μ - ν') - (m_μ / m_μ') * B (μ - ν') (sampleMean x - ν) -
          (m_μ / m_μ') * B (sampleMean x - ν) (μ - ν') +
          (m_μ / m_μ') ^ 2 * B (sampleMean x - ν) (sampleMean x - ν) := by
    rw [hdecomp2, hB_add_l, hB_add_r, hB_add_r, hB_smul_l, hB_smul_r, hB_smul_l, hB_smul_r]; ring
  rw [hsum_trace, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, ← inner_toEuclideanLin_eq_trace_mul_vecMulVec]
  change m_μ * B (μ - ν) (μ - ν) +
      ((H * centeredScatter x).trace + (n : ℝ) * B (μ - sampleMean x) (μ - sampleMean x)) =
    m_μ' * B (μ - ν') (μ - ν') +
      ((H * centeredScatter x).trace +
        ((m_μ * (n : ℝ)) / m_μ') * B (sampleMean x - ν) (sampleMean x - ν))
  rw [hq1, hq2]
  have hc2 :
      m_μ * ((n : ℝ) / m_μ') ^ 2 + (n : ℝ) * (m_μ / m_μ') ^ 2 = (m_μ * (n : ℝ)) / m_μ' := by
    dsimp only [m_μ']; field_simp [hm_μ'_ne]; ring
  calc
    m_μ * (B (μ - ν') (μ - ν') + ((n : ℝ) / m_μ') * B (μ - ν') (sampleMean x - ν) +
          ((n : ℝ) / m_μ') * B (sampleMean x - ν) (μ - ν') +
          ((n : ℝ) / m_μ') ^ 2 * B (sampleMean x - ν) (sampleMean x - ν)) +
        ((H * centeredScatter x).trace +
          (n : ℝ) * (B (μ - ν') (μ - ν') - (m_μ / m_μ') * B (μ - ν') (sampleMean x - ν) -
            (m_μ / m_μ') * B (sampleMean x - ν) (μ - ν') +
            (m_μ / m_μ') ^ 2 * B (sampleMean x - ν) (sampleMean x - ν)))
      = m_μ' * B (μ - ν') (μ - ν') + (H * centeredScatter x).trace +
          (m_μ * ((n : ℝ) / m_μ') ^ 2 + (n : ℝ) * (m_μ / m_μ') ^ 2) *
            B (sampleMean x - ν) (sampleMean x - ν) := by dsimp only [m_μ']; ring
    _ = _ := by rw [hc2]; ring

end UnknownMeanLikelihood

/-! ### 2. Theorem 4: Conjugate Prior for Unknown Mean and Compound-Symmetric Precision -/

section UnknownMeanPrecisionPrior

/-- Rate matrix $\mathbf{B} = \left(\frac{\beta_1}{d} - \frac{\beta_2}{d(d-1)}\right)\mathbf{I}_d
+ \frac{\beta_2}{d(d-1)}\mathbf{1}_d\mathbf{1}_d^\top$ from Appendix A. -/
def csPrecRateMat (d : ℕ) (β₁ β₂ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  csMatrix d (β₁ / (d : ℝ)) (β₂ / ((d : ℝ) * ((d : ℝ) - 1)))

/-- Definitional unfolding of `csPrecRateMat`. -/
theorem csPrecRateMat_def (d : ℕ) (β₁ β₂ : ℝ) :
    csPrecRateMat d β₁ β₂ =
      csMatrix d (β₁ / (d : ℝ)) (β₂ / ((d : ℝ) * ((d : ℝ) - 1))) := by rfl

/-- Entry evaluation of `csPrecRateMat`. -/
@[simp, grind =]
theorem csPrecRateMat_apply (d : ℕ) (β₁ β₂ : ℝ) (i j : Fin d) :
    csPrecRateMat d β₁ β₂ i j =
      if i = j then β₁ / (d : ℝ) else β₂ / ((d : ℝ) * ((d : ℝ) - 1)) :=
  csMatrix_apply d _ _ i j

/-- Trace identity $\mathrm{tr}(\boldsymbol{\mathcal{H}}\mathbf{B}) = \beta_1 \eta_1 +
\beta_2 \eta_2$ for `2 ≤ d`. -/
theorem trace_csMatrix_mul_csPrecRateMat {d : ℕ} (hd : 2 ≤ d) (η₁ η₂ β₁ β₂ : ℝ) :
    ((csMatrix d η₁ η₂) * csPrecRateMat d β₁ β₂).trace = β₁ * η₁ + β₂ * η₂ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := d_pos_real hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := d_sub_one_pos_real hd
  rw [csPrecRateMat_def, csMatrix_def, csMatrix_def, Matrix.mul_compoundSymmetric,
    Matrix.compoundSymmetric_trace, Fintype.card_fin]
  field_simp [hd_pos.ne', hd1_pos.ne']

/-- Positive definiteness of `csPrecRateMat d β₁ β₂` under the prior hyperparameter constraints
`2 ≤ d`, `0 < β₁`, `-β₁ < β₂`, and `β₂ < (d - 1) * β₁`. -/
theorem csPrecRateMat_posDef {d : ℕ} (hd : 2 ≤ d) {β₁ β₂ : ℝ}
    (_hβ₁ : 0 < β₁) (hlow : -β₁ < β₂) (hhigh : β₂ < ((d : ℝ) - 1) * β₁) :
    (csPrecRateMat d β₁ β₂).PosDef := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := d_pos_real hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := d_sub_one_pos_real hd
  rw [csPrecRateMat_def, csMatrix_posDef_iff_sub_pos hd]
  refine ⟨?_, ?_⟩
  · have hsub : β₁ / (d : ℝ) - β₂ / ((d : ℝ) * ((d : ℝ) - 1)) =
        (((d : ℝ) - 1) * β₁ - β₂) / ((d : ℝ) * ((d : ℝ) - 1)) := by
      field_simp [hd_pos.ne', hd1_pos.ne']
    rw [hsub]; exact div_pos (by linarith) (mul_pos hd_pos hd1_pos)
  · have hsum : β₁ / (d : ℝ) + ((d : ℝ) - 1) * (β₂ / ((d : ℝ) * ((d : ℝ) - 1))) =
        (β₁ + β₂) / (d : ℝ) := by
      field_simp [hd_pos.ne', hd1_pos.ne']
    rw [hsum]; exact div_pos (by linarith) hd_pos

/-- Equivalence between the Gamma-linear density `csGammaLinearPriorPDFReal` and
`csPrecPriorPDFReal` under Theorem 4's shape and rate parameterization. -/
theorem csGammaLinearPriorPDFReal_eq_csPrecPriorPDFReal {d : ℕ} (hd : 2 ≤ d)
    {m β₁ β₂ : ℝ} (hm : 0 < m) (hβ₁ : 0 < β₁) (hlow : -β₁ < β₂)
    (hhigh : β₂ < ((d : ℝ) - 1) * β₁) (η₁ η₂ : ℝ) :
    csGammaLinearPriorPDFReal d ((m + 2) / 2) ((m * ((d : ℝ) - 1) + 2) / 2)
        (β₁ + β₂) (β₁ - β₂ / ((d : ℝ) - 1)) η₁ η₂ =
      csPrecPriorPDFReal d m β₁ β₂ η₁ η₂ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := d_pos_real hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := d_sub_one_pos_real hd
  have hα₁ : 0 < (m + 2) / 2 := by positivity
  have hα₂ : 0 < (m * ((d : ℝ) - 1) + 2) / 2 := by positivity
  have hlam₁ : 0 < β₁ + β₂ := by linarith
  have hlam₂ : 0 < β₁ - β₂ / ((d : ℝ) - 1) := by
    have hdiv : β₂ / ((d : ℝ) - 1) < β₁ := (div_lt_iff₀ hd1_pos).mpr (by linarith)
    linarith
  by_cases hη : (η₁, η₂) ∈ csCone d
  · rw [csGammaLinearPriorPDFReal_of_mem hd hα₁ hα₂ hlam₁ hlam₂ hη,
      csPrecPriorPDFReal_of_mem hd hm hβ₁ hlow hhigh hη, csPriorNormConst_apply]
    have hlam2_eq : β₁ - β₂ / ((d : ℝ) - 1) = (((d : ℝ) - 1) * β₁ - β₂) / ((d : ℝ) - 1) := by
      field_simp [hd1_pos.ne']
    rw [hlam2_eq, Real.div_rpow (by linarith) hd1_pos.le]
    have hexp1 : ((m + 2) / 2) + ((m * ((d : ℝ) - 1) + 2) / 2) - 1 = (m * (d : ℝ) + 2) / 2 := by
      ring
    have hexp2 : ((m * ((d : ℝ) - 1) + 2) / 2) - 1 = m * ((d : ℝ) - 1) / 2 := by ring
    have hexp3 : ((m + 2) / 2) - 1 = m / 2 := by ring
    have hr1 :
        ((β₁ + β₂ + ((d : ℝ) - 1) * ((((d : ℝ) - 1) * β₁ - β₂) / ((d : ℝ) - 1))) / (d : ℝ)) =
          β₁ := by field_simp [hd_pos.ne', hd1_pos.ne']; ring
    have hr2 :
        (((d : ℝ) - 1) / (d : ℝ)) *
            (β₁ + β₂ - (((d : ℝ) - 1) * β₁ - β₂) / ((d : ℝ) - 1)) =
          β₂ := by field_simp [hd_pos.ne', hd1_pos.ne']; ring
    rw [hexp1, hexp2, hexp3, hr1, hr2]
    have hd1_pow_ne : ((d : ℝ) - 1) ^ ((m * ((d : ℝ) - 1) + 2) / 2) ≠ 0 := by positivity
    field_simp [hd1_pow_ne]
  · classical
    rw [csPrecPriorPDFReal_of_not_mem_cone hη, csGammaLinearPriorPDFReal_def, ite_eq_right]
    exact fun h ↦ hη h.2.2.2.2.2

/-- Joint normal--compound-symmetric-precision prior density on $(\boldsymbol\mu, \boldsymbol\eta)$
in Theorem 4. -/
def normalCsPrecPriorPDFReal (d : ℕ) (m_μ m_H : ℝ) (ν : EuclideanSpace ℝ (Fin d))
    (β₁ β₂ : ℝ) (μ : EuclideanSpace ℝ (Fin d)) (η₁ η₂ : ℝ) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal ν
      ((2 * m_μ)⁻¹ • (csMatrix d η₁ η₂)⁻¹) μ *
    csPrecPriorPDFReal d m_H β₁ β₂ η₁ η₂

/-- Definitional unfolding of `normalCsPrecPriorPDFReal`. -/
theorem normalCsPrecPriorPDFReal_def (d : ℕ) (m_μ m_H : ℝ) (ν : EuclideanSpace ℝ (Fin d))
    (β₁ β₂ : ℝ) (μ : EuclideanSpace ℝ (Fin d)) (η₁ η₂ : ℝ) :
    normalCsPrecPriorPDFReal d m_μ m_H ν β₁ β₂ μ η₁ η₂ =
      TauCeti.Probability.multivariateGaussianPDFReal ν
          ((2 * m_μ)⁻¹ • (csMatrix d η₁ η₂)⁻¹) μ *
        csPrecPriorPDFReal d m_H β₁ β₂ η₁ η₂ := by rfl

/-- Evaluation of `normalCsPrecPriorPDFReal`. -/
@[simp, grind =]
theorem normalCsPrecPriorPDFReal_apply (d : ℕ) (m_μ m_H : ℝ) (ν : EuclideanSpace ℝ (Fin d))
    (β₁ β₂ : ℝ) (μ : EuclideanSpace ℝ (Fin d)) (η₁ η₂ : ℝ) :
    normalCsPrecPriorPDFReal d m_μ m_H ν β₁ β₂ μ η₁ η₂ =
      TauCeti.Probability.multivariateGaussianPDFReal ν
          ((2 * m_μ)⁻¹ • (csMatrix d η₁ η₂)⁻¹) μ *
        csPrecPriorPDFReal d m_H β₁ β₂ η₁ η₂ := by rfl

/-- Equivalent expression of `normalCsPrecPriorPDFReal` using `csGammaLinearPriorPDFReal`. -/
theorem normalCsPrecPriorPDFReal_eq_mul_csGammaLinearPriorPDFReal {d : ℕ} (hd : 2 ≤ d)
    (m_μ : ℝ) {m_H β₁ β₂ : ℝ} (hm_H : 0 < m_H) (hβ₁ : 0 < β₁) (hlow : -β₁ < β₂)
    (hhigh : β₂ < ((d : ℝ) - 1) * β₁) (ν μ : EuclideanSpace ℝ (Fin d)) (η₁ η₂ : ℝ) :
    normalCsPrecPriorPDFReal d m_μ m_H ν β₁ β₂ μ η₁ η₂ =
      TauCeti.Probability.multivariateGaussianPDFReal ν
          ((2 * m_μ)⁻¹ • (csMatrix d η₁ η₂)⁻¹) μ *
        csGammaLinearPriorPDFReal d ((m_H + 2) / 2) ((m_H * ((d : ℝ) - 1) + 2) / 2)
          (β₁ + β₂) (β₁ - β₂ / ((d : ℝ) - 1)) η₁ η₂ := by
  rw [normalCsPrecPriorPDFReal_apply,
    csGammaLinearPriorPDFReal_eq_csPrecPriorPDFReal hd hm_H hβ₁ hlow hhigh]

/-- Posterior hyperparameter update $m_{\boldsymbol\mu} \mapsto m_{\boldsymbol\mu} + n$. -/
def precUnknownMeanPostMμ (n : ℕ) (m_μ : ℝ) : ℝ := m_μ + (n : ℝ)

/-- Posterior hyperparameter update $m_{\boldsymbol{\mathcal{H}}} \mapsto
m_{\boldsymbol{\mathcal{H}}} + n$. -/
def precUnknownMeanPostMH (n : ℕ) (m_H : ℝ) : ℝ := m_H + (n : ℝ)

/-- Posterior hyperparameter update $\boldsymbol\nu \mapsto
\frac{m_{\boldsymbol\mu}\boldsymbol\nu + n\overline{\mathbf{x}}}{m_{\boldsymbol\mu} + n}$. -/
def precUnknownMeanPostNu {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (m_μ : ℝ) (ν : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / (m_μ + (n : ℝ))) • (m_μ • ν + (n : ℝ) • sampleMean x)

/-- Posterior hyperparameter update $\beta_1 \mapsto \beta_1 + \mathrm{tr}(\mathbf{s}_n) +
\frac{m_{\boldsymbol\mu} n}{m_{\boldsymbol\mu} + n} \sum_{j=1}^d (\overline{x}_j - \nu_j)^2$. -/
def precUnknownMeanPostBeta1 {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (m_μ : ℝ) (ν : EuclideanSpace ℝ (Fin d)) (β₁ : ℝ) : ℝ :=
  β₁ + (centeredScatter x).trace +
    ((m_μ * (n : ℝ)) / (m_μ + (n : ℝ))) * ∑ j : Fin d, (sampleMean x j - ν j) ^ 2

/-- Posterior hyperparameter update $\beta_2 \mapsto \beta_2 + (\mathbf{1}^\top \mathbf{s}_n
\mathbf{1} - \mathrm{tr}(\mathbf{s}_n)) + \frac{m_{\boldsymbol\mu} n}{m_{\boldsymbol\mu} + n}
((\sum_{j=1}^d (\overline{x}_j - \nu_j))^2 - \sum_{j=1}^d (\overline{x}_j - \nu_j)^2)$. -/
def precUnknownMeanPostBeta2 {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (m_μ : ℝ) (ν : EuclideanSpace ℝ (Fin d)) (β₂ : ℝ) : ℝ :=
  β₂ + (onesDotMulVecOne (centeredScatter x) - (centeredScatter x).trace) +
    ((m_μ * (n : ℝ)) / (m_μ + (n : ℝ))) *
      ((∑ j : Fin d, (sampleMean x j - ν j)) ^ 2 - ∑ j : Fin d, (sampleMean x j - ν j) ^ 2)

/-- Posterior normalizing ratio for Theorem 4. -/
def precUnknownMeanPostConst (n d : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (m_μ m_H : ℝ) (ν : EuclideanSpace ℝ (Fin d)) (β₁ β₂ : ℝ) : ℝ :=
  Real.pi ^ (-((n * d : ℕ) : ℝ) / 2) *
    (m_μ / precUnknownMeanPostMμ n m_μ) ^ ((d : ℝ) / 2) *
    (csPriorNormConst d m_H β₁ β₂ /
      csPriorNormConst d (precUnknownMeanPostMH n m_H)
        (precUnknownMeanPostBeta1 x m_μ ν β₁) (precUnknownMeanPostBeta2 x m_μ ν β₂))

private lemma trace_updated_rate_mat {n d : ℕ} (hd : 2 ≤ d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (m_μ : ℝ) (ν : EuclideanSpace ℝ (Fin d))
    (β₁ β₂ : ℝ) :
    let Bn := csPrecRateMat d β₁ β₂ + centeredScatter x +
      ((m_μ * (n : ℝ)) / (m_μ + (n : ℝ))) •
        Matrix.vecMulVec (sampleMean x - ν).ofLp (sampleMean x - ν).ofLp
    Bn.trace = precUnknownMeanPostBeta1 x m_μ ν β₁ ∧
      onesDotMulVecOne Bn - Bn.trace = precUnknownMeanPostBeta2 x m_μ ν β₂ := by
  intro Bn
  have hd_pos : (0 : ℝ) < (d : ℝ) := d_pos_real hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := d_sub_one_pos_real hd
  have hB_tr : (csPrecRateMat d β₁ β₂).trace = β₁ := by
    rw [csPrecRateMat_def, csMatrix_def, Matrix.compoundSymmetric_trace, Fintype.card_fin]
    field_simp [hd_pos.ne']
  have hB_ones : onesDotMulVecOne (csPrecRateMat d β₁ β₂) = β₁ + β₂ := by
    rw [onesDotMulVecOne_apply, csPrecRateMat_def, csMatrix_def,
      Matrix.sum_compoundSymmetric, Fintype.card_fin]
    field_simp [hd_pos.ne', hd1_pos.ne']
  have hvec_tr :
      (Matrix.vecMulVec (sampleMean x - ν).ofLp (sampleMean x - ν).ofLp).trace =
        ∑ j : Fin d, (sampleMean x j - ν j) ^ 2 := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, sq]
  have hvec_ones :
      onesDotMulVecOne (Matrix.vecMulVec (sampleMean x - ν).ofLp (sampleMean x - ν).ofLp) =
        (∑ j : Fin d, (sampleMean x j - ν j)) ^ 2 := by
    rw [onesDotMulVecOne_apply]
    simp only [Matrix.vecMulVec_apply, PiLp.sub_apply, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hones_add : ∀ A B : Matrix (Fin d) (Fin d) ℝ,
      onesDotMulVecOne (A + B) = onesDotMulVecOne A + onesDotMulVecOne B := fun A B ↦ by
    simp only [onesDotMulVecOne_apply, Matrix.add_apply, Finset.sum_add_distrib]
  have hones_smul : ∀ (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ),
      onesDotMulVecOne (c • A) = c * onesDotMulVecOne A := fun c A ↦ by
    simp only [onesDotMulVecOne_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  have htr : Bn.trace = precUnknownMeanPostBeta1 x m_μ ν β₁ := by
    dsimp only [Bn]
    rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hB_tr, hvec_tr]; rfl
  refine ⟨htr, ?_⟩
  rw [htr]; dsimp only [Bn]
  rw [hones_add, hones_add, hones_smul, hB_ones, hvec_ones, precUnknownMeanPostBeta1,
    precUnknownMeanPostBeta2]; ring

/-- Verification that the posterior rate parameters $(\beta_1', \beta_2')$ satisfy the prior
cone-parameter bounds `0 < β₁'`, `-β₁' < β₂'`, and `β₂' < (d - 1) * β₁'` via the
positive-definite trace inequality (`csMatrix_trace_bounds_consequence`). -/
theorem precUnknownMeanPostBeta_mem_cone {n d : ℕ} (hd : 2 ≤ d)
    {m_μ β₁ β₂ : ℝ} (hm_μ : 0 < m_μ) (hβ₁ : 0 < β₁) (hlow : -β₁ < β₂)
    (hhigh : β₂ < ((d : ℝ) - 1) * β₁)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (ν : EuclideanSpace ℝ (Fin d)) :
    0 < precUnknownMeanPostBeta1 x m_μ ν β₁ ∧
      -precUnknownMeanPostBeta1 x m_μ ν β₁ < precUnknownMeanPostBeta2 x m_μ ν β₂ ∧
      precUnknownMeanPostBeta2 x m_μ ν β₂ <
        ((d : ℝ) - 1) * precUnknownMeanPostBeta1 x m_μ ν β₁ := by
  have hm_μ'_pos : 0 < m_μ + (n : ℝ) := by positivity
  let Bn := csPrecRateMat d β₁ β₂ + centeredScatter x +
    ((m_μ * (n : ℝ)) / (m_μ + (n : ℝ))) •
      Matrix.vecMulVec (sampleMean x - ν).ofLp (sampleMean x - ν).ofLp
  have hcs_psd : (centeredScatter x).PosSemidef := by
    rw [centeredScatter_def]
    exact Finset.sum_induction _ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.PosSemidef)
      (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero
      (fun i _ ↦ posSemidef_vecMulVec_self _)
  have hmean_psd :
      (((m_μ * (n : ℝ)) / (m_μ + (n : ℝ))) •
        Matrix.vecMulVec (sampleMean x - ν).ofLp (sampleMean x - ν).ofLp).PosSemidef :=
    (posSemidef_vecMulVec_self _).smul (by positivity)
  have hBn_pd : Bn.PosDef :=
    ((csPrecRateMat_posDef hd hβ₁ hlow hhigh).add_posSemidef hcs_psd).add_posSemidef hmean_psd
  obtain ⟨htr, hoff⟩ := trace_updated_rate_mat hd x m_μ ν β₁ β₂
  obtain ⟨hlow', hhigh'⟩ := csMatrix_trace_bounds_consequence hd hBn_pd
  have h1 : -Bn.trace < onesDotMulVecOne Bn - Bn.trace := hlow'
  have h2 : onesDotMulVecOne Bn - Bn.trace < ((d : ℝ) - 1) * Bn.trace := hhigh'
  have htr' : Bn.trace = precUnknownMeanPostBeta1 x m_μ ν β₁ := htr
  have hoff' : onesDotMulVecOne Bn - Bn.trace = precUnknownMeanPostBeta2 x m_μ ν β₂ := hoff
  rw [hoff', htr'] at h1 h2
  have hd_pos : (0 : ℝ) < (d : ℝ) := d_pos_real hd
  exact ⟨by nlinarith, h1, h2⟩

/-- Positivity of the normalizing ratio `precUnknownMeanPostConst`. -/
theorem precUnknownMeanPostConst_pos {n d : ℕ} (hd : 2 ≤ d)
    {m_μ m_H β₁ β₂ : ℝ} (hm_μ : 0 < m_μ) (hm_H : 0 < m_H)
    (hβ₁ : 0 < β₁) (hlow : -β₁ < β₂) (hhigh : β₂ < ((d : ℝ) - 1) * β₁)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (ν : EuclideanSpace ℝ (Fin d)) :
    0 < precUnknownMeanPostConst n d x m_μ m_H ν β₁ β₂ := by
  have hm_μ'_pos : 0 < precUnknownMeanPostMμ n m_μ := by
    dsimp only [precUnknownMeanPostMμ]; positivity
  have hm_H'_pos : 0 < precUnknownMeanPostMH n m_H := by
    dsimp only [precUnknownMeanPostMH]; positivity
  obtain ⟨_, hlow', hhigh'⟩ := precUnknownMeanPostBeta_mem_cone hd hm_μ hβ₁ hlow hhigh x ν
  have hnorm1 := csPriorNormConst_pos hd hm_H hlow hhigh
  have hnorm2 := csPriorNormConst_pos hd hm_H'_pos hlow' hhigh'
  have hpi : 0 < Real.pi ^ (-((n * d : ℕ) : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  dsimp only [precUnknownMeanPostConst]; positivity

/-- **Theorem 4**: exact likelihood-prior kernel
identity for the compound-symmetric normal--precision conjugate prior. -/
theorem thm_prec_prior_unknown_mean_kernel {n d : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    {m_μ m_H β₁ β₂ : ℝ} (hm_μ : 0 < m_μ) (hm_H : 0 < m_H)
    (hβ₁ : 0 < β₁) (hlow : -β₁ < β₂) (hhigh : β₂ < ((d : ℝ) - 1) * β₁)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (ν μ : EuclideanSpace ℝ (Fin d))
    (η₁ η₂ : ℝ) :
    csPrecUnknownMeanLikelihood n d x μ η₁ η₂ *
        normalCsPrecPriorPDFReal d m_μ m_H ν β₁ β₂ μ η₁ η₂ =
      precUnknownMeanPostConst n d x m_μ m_H ν β₁ β₂ *
        normalCsPrecPriorPDFReal d (precUnknownMeanPostMμ n m_μ)
          (precUnknownMeanPostMH n m_H) (precUnknownMeanPostNu x m_μ ν)
          (precUnknownMeanPostBeta1 x m_μ ν β₁)
          (precUnknownMeanPostBeta2 x m_μ ν β₂) μ η₁ η₂ := by
  by_cases hη : (η₁, η₂) ∈ csCone d
  · obtain ⟨hsub, hsum⟩ := (mem_csCone_iff_sub_pos hd (η₁, η₂)).mp hη
    dsimp only at hsub hsum
    have hd1 : 1 ≤ d := by omega
    let m_μ' := precUnknownMeanPostMμ n m_μ
    let m_H' := precUnknownMeanPostMH n m_H
    let ν' := precUnknownMeanPostNu x m_μ ν
    let β₁' := precUnknownMeanPostBeta1 x m_μ ν β₁
    let β₂' := precUnknownMeanPostBeta2 x m_μ ν β₂
    have hm_μ'_pos : 0 < m_μ' := by dsimp only [m_μ', precUnknownMeanPostMμ]; positivity
    have hm_H'_pos : 0 < m_H' := by dsimp only [m_H', precUnknownMeanPostMH]; positivity
    obtain ⟨hβ₁', hlow', hhigh'⟩ := precUnknownMeanPostBeta_mem_cone hd hm_μ hβ₁ hlow hhigh x ν
    rw [csPrecUnknownMeanLikelihood_eq_prod_exp hd x μ hη, normalCsPrecPriorPDFReal_apply,
      normalCsPrecPriorPDFReal_apply,
      csPrecPriorPDFReal_of_mem hd hm_H hβ₁ hlow hhigh hη,
      csPrecPriorPDFReal_of_mem hd hm_H'_pos hβ₁' hlow' hhigh' hη,
      multivariateGaussianPDFReal_inv_smul_csMatrix hd hη (by positivity : 0 < 2 * m_μ),
      multivariateGaussianPDFReal_inv_smul_csMatrix hd hη (by positivity : 0 < 2 * m_μ')]
    rw [show (2 * m_μ) / 2 = m_μ by ring, show (2 * m_μ') / 2 = m_μ' by ring]
    have hpow_sub :
        (η₁ - η₂) ^ (((n * (d - 1) : ℕ) : ℝ) / 2) *
          ((η₁ - η₂) ^ (((d - 1 : ℕ) : ℝ) / 2) *
            (η₁ - η₂) ^ (m_H * ((d : ℝ) - 1) / 2)) =
        (η₁ - η₂) ^ (((d - 1 : ℕ) : ℝ) / 2) *
          (η₁ - η₂) ^ (m_H' * ((d : ℝ) - 1) / 2) := by
      rw [← Real.rpow_add hsub, ← Real.rpow_add hsub, ← Real.rpow_add hsub]
      congr 1; dsimp only [m_H', precUnknownMeanPostMH]
      rw [Nat.cast_mul, Nat.cast_sub hd1, Nat.cast_one]; ring
    have hpow_sum :
        (η₁ + ((d : ℝ) - 1) * η₂) ^ ((n : ℝ) / 2) *
          ((η₁ + ((d : ℝ) - 1) * η₂) ^ ((1 : ℝ) / 2) *
            (η₁ + ((d : ℝ) - 1) * η₂) ^ (m_H / 2)) =
        (η₁ + ((d : ℝ) - 1) * η₂) ^ ((1 : ℝ) / 2) *
          (η₁ + ((d : ℝ) - 1) * η₂) ^ (m_H' / 2) := by
      rw [← Real.rpow_add hsum, ← Real.rpow_add hsum, ← Real.rpow_add hsum]
      congr 1; dsimp only [m_H', precUnknownMeanPostMH]; ring
    have hexp_eq :
        (-∑ i : Fin n, ⟪x i - μ, (csMatrix d η₁ η₂).toEuclideanLin (x i - μ)⟫) +
          (-m_μ * ⟪μ - ν, (csMatrix d η₁ η₂).toEuclideanLin (μ - ν)⟫) +
          (-β₁ * η₁ - β₂ * η₂) =
        (-m_μ' * ⟪μ - ν', (csMatrix d η₁ η₂).toEuclideanLin (μ - ν')⟫) +
          (-β₁' * η₁ - β₂' * η₂) := by
      have hsq := normal_wishart_completion_of_squares hn hm_μ x ν μ (csMatrix d η₁ η₂)
      dsimp only at hsq
      let Bn := csPrecRateMat d β₁ β₂ + centeredScatter x +
        ((m_μ * (n : ℝ)) / (m_μ + (n : ℝ))) •
          Matrix.vecMulVec (sampleMean x - ν).ofLp (sampleMean x - ν).ofLp
      obtain ⟨htrBn, hoffBn⟩ := trace_updated_rate_mat hd x m_μ ν β₁ β₂
      have htrBn' : Bn.trace = β₁' := htrBn
      have hoffBn' : onesDotMulVecOne Bn - Bn.trace = β₂' := hoffBn
      have htr_combine :
          (csMatrix d η₁ η₂ *
              (centeredScatter x +
                ((m_μ * (n : ℝ)) / (m_μ + (n : ℝ))) •
                  Matrix.vecMulVec (sampleMean x - ν).ofLp (sampleMean x - ν).ofLp)).trace +
            (β₁ * η₁ + β₂ * η₂) = β₁' * η₁ + β₂' * η₂ := by
        calc
          (csMatrix d η₁ η₂ *
              (centeredScatter x +
                ((m_μ * (n : ℝ)) / (m_μ + (n : ℝ))) •
                  Matrix.vecMulVec (sampleMean x - ν).ofLp (sampleMean x - ν).ofLp)).trace +
            (β₁ * η₁ + β₂ * η₂)
            = (csMatrix d η₁ η₂ * Bn).trace := by
                have hB_eq : csMatrix d η₁ η₂ * Bn =
                    csMatrix d η₁ η₂ * csPrecRateMat d β₁ β₂ +
                      csMatrix d η₁ η₂ *
                        (centeredScatter x +
                          ((m_μ * (n : ℝ)) / (m_μ + (n : ℝ))) •
                            Matrix.vecMulVec (sampleMean x - ν).ofLp
                              (sampleMean x - ν).ofLp) := by
                  dsimp only [Bn]
                  rw [add_assoc, Matrix.mul_add]
                rw [hB_eq, Matrix.trace_add, trace_csMatrix_mul_csPrecRateMat hd η₁ η₂ β₁ β₂]
                ring
          _ = (csMatrix d η₁ η₂ * optimalCsMatrix Bn).trace := cs_trace_lemma Bn η₁ η₂
          _ = (csMatrix d η₁ η₂ * csPrecRateMat d β₁' β₂').trace := by
                rw [optimalCsMatrix_eq_csMatrix, hoffBn', htrBn', ← csPrecRateMat_def]
          _ = β₁' * η₁ + β₂' * η₂ := trace_csMatrix_mul_csPrecRateMat hd η₁ η₂ β₁' β₂'
      dsimp only [m_μ', ν', precUnknownMeanPostMμ, precUnknownMeanPostNu]
      linarith
    have hm_ratio :
        m_μ ^ ((d : ℝ) / 2) = (m_μ / m_μ') ^ ((d : ℝ) / 2) * (m_μ') ^ ((d : ℝ) / 2) := by
      rw [Real.div_rpow hm_μ.le hm_μ'_pos.le, div_mul_cancel₀ _ (by positivity)]
    set Z₀ : ℝ := csPriorNormConst d m_H β₁ β₂
    set Z₁ : ℝ := csPriorNormConst d m_H' β₁' β₂'
    have hZ₁_ne : Z₁ ≠ 0 := (csPriorNormConst_pos hd hm_H'_pos hlow' hhigh').ne'
    have hZ_ratio : Z₀ = (Z₀ / Z₁) * Z₁ := (div_mul_cancel₀ _ hZ₁_ne).symm
    dsimp only [precUnknownMeanPostConst]
    change Real.pi ^ (-((n * d : ℕ) : ℝ) / 2) *
          (η₁ - η₂) ^ (((n * (d - 1) : ℕ) : ℝ) / 2) *
          (η₁ + ((d : ℝ) - 1) * η₂) ^ ((n : ℝ) / 2) *
          Real.exp (-∑ i : Fin n, ⟪x i - μ, (csMatrix d η₁ η₂).toEuclideanLin (x i - μ)⟫) *
        (Real.pi ^ (-(d : ℝ) / 2) * m_μ ^ ((d : ℝ) / 2) *
          (η₁ - η₂) ^ (((d - 1 : ℕ) : ℝ) / 2) *
          (η₁ + ((d : ℝ) - 1) * η₂) ^ ((1 : ℝ) / 2) *
          Real.exp (-m_μ * ⟪μ - ν, (csMatrix d η₁ η₂).toEuclideanLin (μ - ν)⟫) *
        (Z₀ * (η₁ - η₂) ^ (m_H * ((d : ℝ) - 1) / 2) *
          (η₁ + ((d : ℝ) - 1) * η₂) ^ (m_H / 2) * Real.exp (-β₁ * η₁ - β₂ * η₂))) =
      Real.pi ^ (-((n * d : ℕ) : ℝ) / 2) * (m_μ / m_μ') ^ ((d : ℝ) / 2) * (Z₀ / Z₁) *
        (Real.pi ^ (-(d : ℝ) / 2) * (m_μ') ^ ((d : ℝ) / 2) *
          (η₁ - η₂) ^ (((d - 1 : ℕ) : ℝ) / 2) *
          (η₁ + ((d : ℝ) - 1) * η₂) ^ ((1 : ℝ) / 2) *
          Real.exp (-m_μ' * ⟪μ - ν', (csMatrix d η₁ η₂).toEuclideanLin (μ - ν')⟫) *
        (Z₁ * (η₁ - η₂) ^ (m_H' * ((d : ℝ) - 1) / 2) *
          (η₁ + ((d : ℝ) - 1) * η₂) ^ (m_H' / 2) * Real.exp (-β₁' * η₁ - β₂' * η₂)))
    calc
      Real.pi ^ (-((n * d : ℕ) : ℝ) / 2) *
          (η₁ - η₂) ^ (((n * (d - 1) : ℕ) : ℝ) / 2) *
          (η₁ + ((d : ℝ) - 1) * η₂) ^ ((n : ℝ) / 2) *
          Real.exp (-∑ i : Fin n, ⟪x i - μ, (csMatrix d η₁ η₂).toEuclideanLin (x i - μ)⟫) *
        (Real.pi ^ (-(d : ℝ) / 2) * m_μ ^ ((d : ℝ) / 2) *
          (η₁ - η₂) ^ (((d - 1 : ℕ) : ℝ) / 2) *
          (η₁ + ((d : ℝ) - 1) * η₂) ^ ((1 : ℝ) / 2) *
          Real.exp (-m_μ * ⟪μ - ν, (csMatrix d η₁ η₂).toEuclideanLin (μ - ν)⟫) *
        (Z₀ * (η₁ - η₂) ^ (m_H * ((d : ℝ) - 1) / 2) *
          (η₁ + ((d : ℝ) - 1) * η₂) ^ (m_H / 2) * Real.exp (-β₁ * η₁ - β₂ * η₂)))
        = Real.pi ^ (-((n * d : ℕ) : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 2) *
            m_μ ^ ((d : ℝ) / 2) * Z₀ *
            ((η₁ - η₂) ^ (((n * (d - 1) : ℕ) : ℝ) / 2) *
              ((η₁ - η₂) ^ (((d - 1 : ℕ) : ℝ) / 2) *
                (η₁ - η₂) ^ (m_H * ((d : ℝ) - 1) / 2))) *
            ((η₁ + ((d : ℝ) - 1) * η₂) ^ ((n : ℝ) / 2) *
              ((η₁ + ((d : ℝ) - 1) * η₂) ^ ((1 : ℝ) / 2) *
                (η₁ + ((d : ℝ) - 1) * η₂) ^ (m_H / 2))) *
            (Real.exp (-∑ i : Fin n, ⟪x i - μ, (csMatrix d η₁ η₂).toEuclideanLin (x i - μ)⟫) *
              Real.exp (-m_μ * ⟪μ - ν, (csMatrix d η₁ η₂).toEuclideanLin (μ - ν)⟫) *
              Real.exp (-β₁ * η₁ - β₂ * η₂)) := by ring
      _ = _ := by
          rw [hpow_sub, hpow_sum, ← Real.exp_add, ← Real.exp_add, hexp_eq, Real.exp_add,
            hm_ratio, hZ_ratio]
          field_simp [hZ₁_ne]
  · simp [normalCsPrecPriorPDFReal_apply, csPrecPriorPDFReal_of_not_mem_cone hη]

end UnknownMeanPrecisionPrior

/-! ### 3. Theorem 5: Conjugate Prior for Unknown Mean and Compound-Symmetric Covariance -/

section UnknownMeanCovariancePrior

/-- Joint normal--compound-symmetric-covariance prior density on $(\boldsymbol\mu,
\boldsymbol\sigma)$ in Theorem 5. -/
def normalCsCovPriorPDFReal (d : ℕ) (m_μ mSigma lam₁ lam₂ : ℝ)
    (ν : EuclideanSpace ℝ (Fin d)) (μ : EuclideanSpace ℝ (Fin d)) (σ₁ σ₂ : ℝ) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal ν ((1 / m_μ) • csMatrix d σ₁ σ₂) μ *
    csInvGammaLinearPriorPDFReal d ((mSigma + 2) / 2) ((mSigma * ((d : ℝ) - 1) + 2) / 2)
      lam₁ lam₂ σ₁ σ₂

/-- Definitional unfolding of `normalCsCovPriorPDFReal`. -/
theorem normalCsCovPriorPDFReal_def (d : ℕ) (m_μ mSigma lam₁ lam₂ : ℝ)
    (ν : EuclideanSpace ℝ (Fin d)) (μ : EuclideanSpace ℝ (Fin d)) (σ₁ σ₂ : ℝ) :
    normalCsCovPriorPDFReal d m_μ mSigma lam₁ lam₂ ν μ σ₁ σ₂ =
      TauCeti.Probability.multivariateGaussianPDFReal ν ((1 / m_μ) • csMatrix d σ₁ σ₂) μ *
        csInvGammaLinearPriorPDFReal d ((mSigma + 2) / 2) ((mSigma * ((d : ℝ) - 1) + 2) / 2)
          lam₁ lam₂ σ₁ σ₂ := by rfl

/-- Evaluation of `normalCsCovPriorPDFReal`. -/
@[simp, grind =]
theorem normalCsCovPriorPDFReal_apply (d : ℕ) (m_μ mSigma lam₁ lam₂ : ℝ)
    (ν : EuclideanSpace ℝ (Fin d)) (μ : EuclideanSpace ℝ (Fin d)) (σ₁ σ₂ : ℝ) :
    normalCsCovPriorPDFReal d m_μ mSigma lam₁ lam₂ ν μ σ₁ σ₂ =
      TauCeti.Probability.multivariateGaussianPDFReal ν ((1 / m_μ) • csMatrix d σ₁ σ₂) μ *
        csInvGammaLinearPriorPDFReal d ((mSigma + 2) / 2) ((mSigma * ((d : ℝ) - 1) + 2) / 2)
          lam₁ lam₂ σ₁ σ₂ := by rfl

/-- Repaired precision rate parameter $\beta_1 = 2d\lambda_1 + \frac{2d}{d-1}\lambda_2$
induced by covariance inverse-Gamma rates $(\lambda_1, \lambda_2)$. -/
def covToPrecBeta1 (d : ℕ) (lam₁ lam₂ : ℝ) : ℝ :=
  2 * (d : ℝ) * lam₁ + 2 * (d : ℝ) / ((d : ℝ) - 1) * lam₂

/-- Repaired precision rate parameter $\beta_2 = 2d(d-1)\lambda_1 - \frac{2d}{d-1}\lambda_2$
induced by covariance inverse-Gamma rates $(\lambda_1, \lambda_2)$. -/
def covToPrecBeta2 (d : ℕ) (lam₁ lam₂ : ℝ) : ℝ :=
  2 * (d : ℝ) * ((d : ℝ) - 1) * lam₁ - 2 * (d : ℝ) / ((d : ℝ) - 1) * lam₂

/-- Repaired precision-covariance reduction (Appendix A, proof of Theorem 5):
under $(\sigma_1, \sigma_2) = \mathrm{csHalfPrecToCov}_d(\eta_1, \eta_2)$,
$\mathbf{Y} = \mathbf{C}_d^{-1}\boldsymbol\eta$, and
$\mathbf{Z} = \mathbf{C}_d^{-1}\boldsymbol\sigma$, we have $Y_1 = \frac{1}{2d^2} Z_1^{-1}$ and
$Y_2 = \frac{(d-1)^2}{2d^2} Z_2^{-1}$, with Gamma rates $\beta_1 + \beta_2 = 2d^2\lambda_1$ and
$\beta_1 - \frac{\beta_2}{d-1} = \frac{2d^2}{(d-1)^2}\lambda_2$. -/
theorem prec_cov_unknown_mean_bijection {d : ℕ} (hd : 2 ≤ d) {η₁ η₂ : ℝ}
    (hη : (η₁, η₂) ∈ csCone d) (lam₁ lam₂ : ℝ) :
    let σ := csHalfPrecToCov d η₁ η₂
    let Y := csLinTransInv d (η₁, η₂)
    let Z := csLinTransInv d σ
    let β₁ := covToPrecBeta1 d lam₁ lam₂
    let β₂ := covToPrecBeta2 d lam₁ lam₂
    Y.1 = (1 / (2 * (d : ℝ) ^ 2)) * Z.1⁻¹ ∧
      Y.2 = (((d : ℝ) - 1) ^ 2 / (2 * (d : ℝ) ^ 2)) * Z.2⁻¹ ∧
      β₁ + β₂ = 2 * (d : ℝ) ^ 2 * lam₁ ∧
      β₁ - β₂ / ((d : ℝ) - 1) = (2 * (d : ℝ) ^ 2 / ((d : ℝ) - 1) ^ 2) * lam₂ := by
  intro σ Y Z β₁ β₂
  obtain ⟨hsub, hsum⟩ := (mem_csCone_iff_sub_pos hd (η₁, η₂)).mp hη
  dsimp only at hsub hsum
  have hd_pos : (0 : ℝ) < (d : ℝ) := d_pos_real hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := d_sub_one_pos_real hd
  obtain ⟨hσ_sub, hσ_sum⟩ := csHalfPrecToCov_sub_and_sum hd hη
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Y, Z, σ, csLinTransInv_apply, hσ_sum]
    field_simp [hd_pos.ne', hsum.ne']
  · simp only [Y, Z, σ, csLinTransInv_apply, hσ_sub]
    field_simp [hd_pos.ne', hd1_pos.ne', hsub.ne']
  · dsimp only [β₁, β₂, covToPrecBeta1, covToPrecBeta2]; ring
  · dsimp only [β₁, β₂, covToPrecBeta1, covToPrecBeta2]; field_simp [hd1_pos.ne']; ring

/-- Bridge constant relating `csInvGammaLinearPriorPDFReal` at `csHalfPrecToCov d η₁ η₂`
to `csPrecPriorPDFReal` at `(η₁, η₂)`. -/
def covToPrecBridgeConst (d : ℕ) (mSigma lam₁ lam₂ : ℝ) : ℝ :=
  let α₁ := (mSigma + 2) / 2
  let α₂ := (mSigma * ((d : ℝ) - 1) + 2) / 2
  (((d : ℝ) ^ (α₁ + α₂ + 1) / ((d : ℝ) - 1) ^ α₂) *
      (lam₁ ^ α₁ * lam₂ ^ α₂ / (Real.Gamma α₁ * Real.Gamma α₂)) *
      (2 : ℝ) ^ (α₁ + α₂ + 2)) /
    csPriorNormConst d mSigma (covToPrecBeta1 d lam₁ lam₂) (covToPrecBeta2 d lam₁ lam₂)

/-- Cone-parameter validity of `(covToPrecBeta1 d lam₁ lam₂, covToPrecBeta2 d lam₁ lam₂)` for
`2 ≤ d` and `0 < lam₁, lam₂`. -/
theorem covToPrecBeta_mem_cone {d : ℕ} (hd : 2 ≤ d) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    0 < covToPrecBeta1 d lam₁ lam₂ ∧
      -covToPrecBeta1 d lam₁ lam₂ < covToPrecBeta2 d lam₁ lam₂ ∧
      covToPrecBeta2 d lam₁ lam₂ < ((d : ℝ) - 1) * covToPrecBeta1 d lam₁ lam₂ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := d_pos_real hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := d_sub_one_pos_real hd
  dsimp only [covToPrecBeta1, covToPrecBeta2]
  refine ⟨by positivity, ?_, ?_⟩
  · have hsum :
        2 * (d : ℝ) * lam₁ + 2 * (d : ℝ) / ((d : ℝ) - 1) * lam₂ +
          (2 * (d : ℝ) * ((d : ℝ) - 1) * lam₁ - 2 * (d : ℝ) / ((d : ℝ) - 1) * lam₂) =
        2 * (d : ℝ) ^ 2 * lam₁ := by ring
    linarith [show (0 : ℝ) < 2 * (d : ℝ) ^ 2 * lam₁ by positivity]
  · have hdiff :
        ((d : ℝ) - 1) * (2 * (d : ℝ) * lam₁ + 2 * (d : ℝ) / ((d : ℝ) - 1) * lam₂) -
          (2 * (d : ℝ) * ((d : ℝ) - 1) * lam₁ - 2 * (d : ℝ) / ((d : ℝ) - 1) * lam₂) =
        2 * (d : ℝ) ^ 2 * lam₂ / ((d : ℝ) - 1) := by field_simp [hd1_pos.ne']; ring
    linarith [show (0 : ℝ) < 2 * (d : ℝ) ^ 2 * lam₂ / ((d : ℝ) - 1) by positivity]

/-- Positivity of `covToPrecBridgeConst`. -/
theorem covToPrecBridgeConst_pos {d : ℕ} (hd : 2 ≤ d) {mSigma lam₁ lam₂ : ℝ}
    (hmSigma : 0 < mSigma) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    0 < covToPrecBridgeConst d mSigma lam₁ lam₂ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := d_pos_real hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := d_sub_one_pos_real hd
  obtain ⟨_, hlow, hhigh⟩ := covToPrecBeta_mem_cone hd hlam₁ hlam₂
  have hg1 : 0 < Real.Gamma ((mSigma + 2) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hg2 : 0 < Real.Gamma ((mSigma * ((d : ℝ) - 1) + 2) / 2) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hnorm := csPriorNormConst_pos hd hmSigma hlow hhigh
  dsimp only [covToPrecBridgeConst]; positivity

/-- Density bridge relating `csInvGammaLinearPriorPDFReal` at `csHalfPrecToCov d η₁ η₂`
to `csPrecPriorPDFReal` at `(η₁, η₂)` up to the Jacobian factor
$(\eta_1 - \eta_2)^2 (\eta_1 + (d - 1)\eta_2)^2$. -/
theorem csInvGammaLinearPriorPDFReal_csHalfPrecToCov {d : ℕ} (hd : 2 ≤ d)
    {mSigma lam₁ lam₂ : ℝ} (hmSigma : 0 < mSigma) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {η₁ η₂ : ℝ} (hη : (η₁, η₂) ∈ csCone d) :
    csInvGammaLinearPriorPDFReal d ((mSigma + 2) / 2) ((mSigma * ((d : ℝ) - 1) + 2) / 2)
        lam₁ lam₂ (csHalfPrecToCov d η₁ η₂).1 (csHalfPrecToCov d η₁ η₂).2 =
      covToPrecBridgeConst d mSigma lam₁ lam₂ *
        ((η₁ - η₂) ^ 2 * (η₁ + ((d : ℝ) - 1) * η₂) ^ 2) *
        csPrecPriorPDFReal d mSigma (covToPrecBeta1 d lam₁ lam₂) (covToPrecBeta2 d lam₁ lam₂)
          η₁ η₂ := by
  obtain ⟨hsub, hsum⟩ := (mem_csCone_iff_sub_pos hd (η₁, η₂)).mp hη
  dsimp only at hsub hsum
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := d_sub_one_pos_real hd
  have hσ := csHalfPrecToCov_mem_csCone hd hη
  have hα₁ : 0 < (mSigma + 2) / 2 := by positivity
  have hα₂ : 0 < (mSigma * ((d : ℝ) - 1) + 2) / 2 := by positivity
  obtain ⟨hβ₁, hlow, hhigh⟩ := covToPrecBeta_mem_cone hd hlam₁ hlam₂
  obtain ⟨hσ_sub, hσ_sum⟩ := csHalfPrecToCov_sub_and_sum hd hη
  rw [csInvGammaLinearPriorPDFReal_of_mem hd hα₁ hα₂ hlam₁ hlam₂ hσ,
    csPrecPriorPDFReal_of_mem hd hmSigma hβ₁ hlow hhigh hη, hσ_sub, hσ_sum]
  let α₁ := (mSigma + 2) / 2
  let α₂ := (mSigma * ((d : ℝ) - 1) + 2) / 2
  have hp1 :
      ((2 * (η₁ - η₂))⁻¹) ^ (-α₂ - 1) =
        (2 : ℝ) ^ (α₂ + 1) * ((η₁ - η₂) ^ 2 * (η₁ - η₂) ^ (mSigma * ((d : ℝ) - 1) / 2)) := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      show -(-α₂ - 1) = α₂ + 1 by ring, Real.mul_rpow (by norm_num) hsub.le]
    congr 1; rw [← Real.rpow_natCast (η₁ - η₂), ← Real.rpow_add hsub]
    congr 1; dsimp only [α₂]; ring
  have hp2 :
      ((2 * (η₁ + ((d : ℝ) - 1) * η₂))⁻¹) ^ (-α₁ - 1) =
        (2 : ℝ) ^ (α₁ + 1) *
          ((η₁ + ((d : ℝ) - 1) * η₂) ^ 2 * (η₁ + ((d : ℝ) - 1) * η₂) ^ (mSigma / 2)) := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      show -(-α₁ - 1) = α₁ + 1 by ring, Real.mul_rpow (by norm_num) hsum.le]
    congr 1; rw [← Real.rpow_natCast (η₁ + ((d : ℝ) - 1) * η₂), ← Real.rpow_add hsum]
    congr 1; dsimp only [α₁]; ring
  have hexp :
      -(d : ℝ) * lam₁ / (2 * (η₁ + ((d : ℝ) - 1) * η₂))⁻¹ -
          (((d : ℝ) / ((d : ℝ) - 1)) * lam₂) / (2 * (η₁ - η₂))⁻¹ =
        -covToPrecBeta1 d lam₁ lam₂ * η₁ - covToPrecBeta2 d lam₁ lam₂ * η₂ := by
    rw [div_inv_eq_mul, div_inv_eq_mul]
    dsimp only [covToPrecBeta1, covToPrecBeta2]; field_simp [hd1_pos.ne']; ring
  have hnorm_ne := (csPriorNormConst_pos hd hmSigma hlow hhigh).ne'
  have h2pow : (2 : ℝ) ^ (α₂ + 1) * (2 : ℝ) ^ (α₁ + 1) = (2 : ℝ) ^ (α₁ + α₂ + 2) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  rw [hp1, hp2, hexp]
  dsimp only [covToPrecBridgeConst]
  calc
    ((d : ℝ) ^ (α₁ + α₂ + 1) / ((d : ℝ) - 1) ^ α₂) *
        (lam₁ ^ α₁ * lam₂ ^ α₂ / (Real.Gamma α₁ * Real.Gamma α₂)) *
        ((2 : ℝ) ^ (α₂ + 1) * ((η₁ - η₂) ^ 2 * (η₁ - η₂) ^ (mSigma * ((d : ℝ) - 1) / 2))) *
        ((2 : ℝ) ^ (α₁ + 1) *
          ((η₁ + ((d : ℝ) - 1) * η₂) ^ 2 * (η₁ + ((d : ℝ) - 1) * η₂) ^ (mSigma / 2))) *
        Real.exp (-covToPrecBeta1 d lam₁ lam₂ * η₁ - covToPrecBeta2 d lam₁ lam₂ * η₂)
      = ((d : ℝ) ^ (α₁ + α₂ + 1) / ((d : ℝ) - 1) ^ α₂) *
          (lam₁ ^ α₁ * lam₂ ^ α₂ / (Real.Gamma α₁ * Real.Gamma α₂)) *
          ((2 : ℝ) ^ (α₂ + 1) * (2 : ℝ) ^ (α₁ + 1)) *
          ((η₁ - η₂) ^ 2 * (η₁ + ((d : ℝ) - 1) * η₂) ^ 2) *
          ((η₁ - η₂) ^ (mSigma * ((d : ℝ) - 1) / 2) *
            (η₁ + ((d : ℝ) - 1) * η₂) ^ (mSigma / 2) *
            Real.exp (-covToPrecBeta1 d lam₁ lam₂ * η₁ - covToPrecBeta2 d lam₁ lam₂ * η₂)) := by
        ring
    _ = _ := by rw [h2pow]; dsimp only [α₁, α₂]; field_simp [hnorm_ne]

/-- Posterior hyperparameter update $m_{\boldsymbol\Sigma} \mapsto m_{\boldsymbol\Sigma} + n$. -/
def covUnknownMeanPostMSigma (n : ℕ) (mSigma : ℝ) : ℝ := mSigma + (n : ℝ)

/-- Posterior hyperparameter update $\lambda_1 \mapsto \lambda_1 +
\frac{\mathbf{1}^\top \mathbf{s}_n \mathbf{1}}{2d^2} +
\frac{m_{\boldsymbol\mu} n}{2d^2(m_{\boldsymbol\mu} + n)}
(\mathbf{1}^\top(\overline{\mathbf{x}} - \boldsymbol\nu))^2$. -/
def covUnknownMeanPostLam1 {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (m_μ : ℝ) (ν : EuclideanSpace ℝ (Fin d)) (lam₁ : ℝ) : ℝ :=
  lam₁ + onesDotMulVecOne (centeredScatter x) / (2 * (d : ℝ) ^ 2) +
    ((m_μ * (n : ℝ)) / (2 * (d : ℝ) ^ 2 * (m_μ + (n : ℝ)))) *
      (∑ j : Fin d, (sampleMean x j - ν j)) ^ 2

/-- Posterior hyperparameter update $\lambda_2 \mapsto \lambda_2 +
\frac{(d-1)(d\,\mathrm{tr}(\mathbf{s}_n) - \mathbf{1}^\top \mathbf{s}_n \mathbf{1})}{2d^2} +
\left(\frac{(d-1)m_{\boldsymbol\mu} n}{m_{\boldsymbol\mu} + n}\right)
\frac{d\|\overline{\mathbf{x}} - \boldsymbol\nu\|^2 -
(\mathbf{1}^\top(\overline{\mathbf{x}} - \boldsymbol\nu))^2}{2d^2}$. -/
def covUnknownMeanPostLam2 {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (m_μ : ℝ) (ν : EuclideanSpace ℝ (Fin d)) (lam₂ : ℝ) : ℝ :=
  lam₂ +
    (((d : ℝ) - 1) * ((d : ℝ) * (centeredScatter x).trace - onesDotMulVecOne (centeredScatter x))) /
      (2 * (d : ℝ) ^ 2) +
    (((d : ℝ) - 1) * m_μ * (n : ℝ) / (m_μ + (n : ℝ))) *
      (((d : ℝ) * ∑ j : Fin d, (sampleMean x j - ν j) ^ 2 -
        (∑ j : Fin d, (sampleMean x j - ν j)) ^ 2) / (2 * (d : ℝ) ^ 2))

/-- Compatibility of `covToPrecBeta1` with the posterior updates in Theorems 4 and 5. -/
theorem covToPrecBeta1_covUnknownMeanPostLam {n d : ℕ} (hd : 2 ≤ d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (m_μ : ℝ) (ν : EuclideanSpace ℝ (Fin d))
    (lam₁ lam₂ : ℝ) :
    covToPrecBeta1 d (covUnknownMeanPostLam1 x m_μ ν lam₁)
        (covUnknownMeanPostLam2 x m_μ ν lam₂) =
      precUnknownMeanPostBeta1 x m_μ ν (covToPrecBeta1 d lam₁ lam₂) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := d_pos_real hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := d_sub_one_pos_real hd
  dsimp only [covToPrecBeta1, covUnknownMeanPostLam1, covUnknownMeanPostLam2,
    precUnknownMeanPostBeta1]
  field_simp [hd_pos.ne', hd1_pos.ne']; ring

/-- Compatibility of `covToPrecBeta2` with the posterior updates in Theorems 4 and 5. -/
theorem covToPrecBeta2_covUnknownMeanPostLam {n d : ℕ} (hd : 2 ≤ d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (m_μ : ℝ) (ν : EuclideanSpace ℝ (Fin d))
    (lam₁ lam₂ : ℝ) :
    covToPrecBeta2 d (covUnknownMeanPostLam1 x m_μ ν lam₁)
        (covUnknownMeanPostLam2 x m_μ ν lam₂) =
      precUnknownMeanPostBeta2 x m_μ ν (covToPrecBeta2 d lam₁ lam₂) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := d_pos_real hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := d_sub_one_pos_real hd
  dsimp only [covToPrecBeta2, covUnknownMeanPostLam1, covUnknownMeanPostLam2,
    precUnknownMeanPostBeta2]
  field_simp [hd_pos.ne', hd1_pos.ne']; ring

/-- Posterior normalizing ratio for Theorem 5. -/
def covUnknownMeanPostConst (n d : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (m_μ mSigma : ℝ) (ν : EuclideanSpace ℝ (Fin d)) (lam₁ lam₂ : ℝ) : ℝ :=
  precUnknownMeanPostConst n d x m_μ mSigma ν
      (covToPrecBeta1 d lam₁ lam₂) (covToPrecBeta2 d lam₁ lam₂) *
    (covToPrecBridgeConst d mSigma lam₁ lam₂ /
      covToPrecBridgeConst d (covUnknownMeanPostMSigma n mSigma)
        (covUnknownMeanPostLam1 x m_μ ν lam₁) (covUnknownMeanPostLam2 x m_μ ν lam₂))

/-- Positivity of the posterior rate parameters `covUnknownMeanPostLam1` and
`covUnknownMeanPostLam2` for `2 ≤ d`, `0 < m_μ`, `0 < lam₁`, and `0 < lam₂`. -/
theorem covUnknownMeanPostLam_pos {n d : ℕ} (hd : 2 ≤ d)
    {m_μ lam₁ lam₂ : ℝ} (hm_μ : 0 < m_μ) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (ν : EuclideanSpace ℝ (Fin d)) :
    0 < covUnknownMeanPostLam1 x m_μ ν lam₁ ∧ 0 < covUnknownMeanPostLam2 x m_μ ν lam₂ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := d_pos_real hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := d_sub_one_pos_real hd
  have hones_eq :
      onesDotMulVecOne (centeredScatter x) =
        ∑ i : Fin n, (∑ j : Fin d, (x i j - sampleMean x j)) ^ 2 := by
    rw [onesDotMulVecOne_apply]
    simp_rw [centeredScatter_apply, sq, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_comm (s := Finset.univ (α := Fin d)) (t := Finset.univ (α := Fin n))]
  have htr_eq :
      (centeredScatter x).trace = ∑ i : Fin n, ∑ j : Fin d, (x i j - sampleMean x j) ^ 2 := by
    rw [Matrix.trace]; simp_rw [Matrix.diag_apply, centeredScatter_apply, sq]
    rw [Finset.sum_comm]
  have hcs_ones : 0 ≤ onesDotMulVecOne (centeredScatter x) := by
    rw [hones_eq]; exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hcs_cs :
      onesDotMulVecOne (centeredScatter x) ≤ (d : ℝ) * (centeredScatter x).trace := by
    rw [hones_eq, htr_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ sq_sum_le_fin_mul_sum_sq _
  have hmean_cs :
      (∑ j : Fin d, (sampleMean x j - ν j)) ^ 2 ≤
        (d : ℝ) * ∑ j : Fin d, (sampleMean x j - ν j) ^ 2 :=
    sq_sum_le_fin_mul_sum_sq _
  dsimp only [covUnknownMeanPostLam1, covUnknownMeanPostLam2]
  have hterm1_a : 0 ≤ onesDotMulVecOne (centeredScatter x) / (2 * (d : ℝ) ^ 2) := by positivity
  have hterm1_b :
      0 ≤ ((m_μ * (n : ℝ)) / (2 * (d : ℝ) ^ 2 * (m_μ + (n : ℝ)))) *
        (∑ j : Fin d, (sampleMean x j - ν j)) ^ 2 := by positivity
  have hterm2_a :
      0 ≤ (((d : ℝ) - 1) *
          ((d : ℝ) * (centeredScatter x).trace - onesDotMulVecOne (centeredScatter x))) /
        (2 * (d : ℝ) ^ 2) :=
    div_nonneg (mul_nonneg hd1_pos.le (sub_nonneg.mpr hcs_cs)) (by positivity)
  have hterm2_b :
      0 ≤ (((d : ℝ) - 1) * m_μ * (n : ℝ) / (m_μ + (n : ℝ))) *
        (((d : ℝ) * ∑ j : Fin d, (sampleMean x j - ν j) ^ 2 -
          (∑ j : Fin d, (sampleMean x j - ν j)) ^ 2) / (2 * (d : ℝ) ^ 2)) :=
    mul_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr hmean_cs) (by positivity))
  exact ⟨by linarith, by linarith⟩

/-- Positivity of the normalizing ratio `covUnknownMeanPostConst`. -/
theorem covUnknownMeanPostConst_pos {n d : ℕ} (hd : 2 ≤ d)
    {m_μ mSigma lam₁ lam₂ : ℝ} (hm_μ : 0 < m_μ) (hmSigma : 0 < mSigma)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (ν : EuclideanSpace ℝ (Fin d)) :
    0 < covUnknownMeanPostConst n d x m_μ mSigma ν lam₁ lam₂ := by
  obtain ⟨hβ₁, hlow, hhigh⟩ := covToPrecBeta_mem_cone hd hlam₁ hlam₂
  obtain ⟨hlam₁', hlam₂'⟩ := covUnknownMeanPostLam_pos hd hm_μ hlam₁ hlam₂ x ν
  have hmSigma' : 0 < covUnknownMeanPostMSigma n mSigma := by
    dsimp only [covUnknownMeanPostMSigma]; positivity
  have h1 := precUnknownMeanPostConst_pos hd hm_μ hmSigma hβ₁ hlow hhigh x ν
  have h2 := covToPrecBridgeConst_pos hd hmSigma hlam₁ hlam₂
  have h3 := covToPrecBridgeConst_pos hd hmSigma' hlam₁' hlam₂'
  dsimp only [covUnknownMeanPostConst]; positivity

/-- **Theorem 5**: exact likelihood-prior kernel
identity for the compound-symmetric normal--inverse-Gamma conjugate prior. -/
theorem thm_var_prior_unknown_mean_kernel {n d : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    {m_μ mSigma lam₁ lam₂ : ℝ} (hm_μ : 0 < m_μ) (hmSigma : 0 < mSigma)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (ν μ : EuclideanSpace ℝ (Fin d))
    (σ₁ σ₂ : ℝ) :
    csCovUnknownMeanLikelihood n d x μ σ₁ σ₂ *
        normalCsCovPriorPDFReal d m_μ mSigma lam₁ lam₂ ν μ σ₁ σ₂ =
      covUnknownMeanPostConst n d x m_μ mSigma ν lam₁ lam₂ *
        normalCsCovPriorPDFReal d (precUnknownMeanPostMμ n m_μ)
          (covUnknownMeanPostMSigma n mSigma)
          (covUnknownMeanPostLam1 x m_μ ν lam₁)
          (covUnknownMeanPostLam2 x m_μ ν lam₂)
          (precUnknownMeanPostNu x m_μ ν) μ σ₁ σ₂ := by
  by_cases hσ : (σ₁, σ₂) ∈ csCone d
  · let η := csCovToHalfPrec d σ₁ σ₂
    have hη : (η.1, η.2) ∈ csCone d := csCovToHalfPrec_mem_csCone hd hσ
    have hσ_eq : csHalfPrecToCov d η.1 η.2 = (σ₁, σ₂) := csHalfPrecToCov_csCovToHalfPrec hd hσ
    have hσ₁ : (csHalfPrecToCov d η.1 η.2).1 = σ₁ := congrArg Prod.fst hσ_eq
    have hσ₂ : (csHalfPrecToCov d η.1 η.2).2 = σ₂ := congrArg Prod.snd hσ_eq
    have hlik :
        csCovUnknownMeanLikelihood n d x μ σ₁ σ₂ =
          csPrecUnknownMeanLikelihood n d x μ η.1 η.2 := by
      rw [csPrecUnknownMeanLikelihood_eq_csCovUnknownMeanLikelihood hd x μ hη, hσ₁, hσ₂]
    have hmat_prior :
        (1 / m_μ) • csMatrix d σ₁ σ₂ = (2 * m_μ)⁻¹ • (csMatrix d η.1 η.2)⁻¹ := by
      rw [← hσ₁, ← hσ₂, csMatrix_csHalfPrecToCov_eq_half_inv hd hη, smul_smul]; congr 1; ring
    let m_μ' := precUnknownMeanPostMμ n m_μ
    have hmat_post :
        (1 / m_μ') • csMatrix d σ₁ σ₂ = (2 * m_μ')⁻¹ • (csMatrix d η.1 η.2)⁻¹ := by
      rw [← hσ₁, ← hσ₂, csMatrix_csHalfPrecToCov_eq_half_inv hd hη, smul_smul]; congr 1; ring
    let β₁ := covToPrecBeta1 d lam₁ lam₂
    let β₂ := covToPrecBeta2 d lam₁ lam₂
    let mSigma' := covUnknownMeanPostMSigma n mSigma
    let lam₁' := covUnknownMeanPostLam1 x m_μ ν lam₁
    obtain ⟨hβ₁, hlow, hhigh⟩ := covToPrecBeta_mem_cone hd hlam₁ hlam₂
    obtain ⟨hlam₁_pos, hlam₂_pos⟩ := covUnknownMeanPostLam_pos hd hm_μ hlam₁ hlam₂ x ν
    have hmSigma'_pos : 0 < mSigma' := by dsimp only [mSigma', covUnknownMeanPostMSigma]; positivity
    have hbridge1 := csInvGammaLinearPriorPDFReal_csHalfPrecToCov hd hmSigma hlam₁ hlam₂ hη
    have hbridge2 :=
      csInvGammaLinearPriorPDFReal_csHalfPrecToCov hd hmSigma'_pos hlam₁_pos hlam₂_pos hη
    rw [hσ₁, hσ₂] at hbridge1 hbridge2
    have hthm4 :=
      thm_prec_prior_unknown_mean_kernel hd hn hm_μ hmSigma hβ₁ hlow hhigh x ν μ η.1 η.2
    have hm_H_eq : precUnknownMeanPostMH n mSigma = mSigma' := rfl
    have hβ₁_eq :
        precUnknownMeanPostBeta1 x m_μ ν β₁ =
          covToPrecBeta1 d lam₁' (covUnknownMeanPostLam2 x m_μ ν lam₂) :=
      (covToPrecBeta1_covUnknownMeanPostLam hd x m_μ ν lam₁ lam₂).symm
    have hβ₂_eq :
        precUnknownMeanPostBeta2 x m_μ ν β₂ =
          covToPrecBeta2 d lam₁' (covUnknownMeanPostLam2 x m_μ ν lam₂) :=
      (covToPrecBeta2_covUnknownMeanPostLam hd x m_μ ν lam₁ lam₂).symm
    rw [hlik, normalCsCovPriorPDFReal_apply, normalCsCovPriorPDFReal_apply, hmat_prior, hmat_post,
      hbridge1, hbridge2]
    dsimp only [covUnknownMeanPostConst, m_μ', mSigma', β₁, β₂, lam₁'] at *
    set J : ℝ := (η.1 - η.2) ^ 2 * (η.1 + ((d : ℝ) - 1) * η.2) ^ 2
    set B₁ : ℝ := covToPrecBridgeConst d mSigma lam₁ lam₂
    set B₂ : ℝ :=
      covToPrecBridgeConst d (covUnknownMeanPostMSigma n mSigma)
        (covUnknownMeanPostLam1 x m_μ ν lam₁) (covUnknownMeanPostLam2 x m_μ ν lam₂)
    have hB₂_ne : B₂ ≠ 0 := (covToPrecBridgeConst_pos hd hmSigma'_pos hlam₁_pos hlam₂_pos).ne'
    have hthm4' :
        csPrecUnknownMeanLikelihood n d x μ η.1 η.2 *
            (TauCeti.Probability.multivariateGaussianPDFReal ν
                ((2 * m_μ)⁻¹ • (csMatrix d η.1 η.2)⁻¹) μ *
              csPrecPriorPDFReal d mSigma (covToPrecBeta1 d lam₁ lam₂)
                (covToPrecBeta2 d lam₁ lam₂) η.1 η.2) =
          precUnknownMeanPostConst n d x m_μ mSigma ν
              (covToPrecBeta1 d lam₁ lam₂) (covToPrecBeta2 d lam₁ lam₂) *
            (TauCeti.Probability.multivariateGaussianPDFReal
                (precUnknownMeanPostNu x m_μ ν)
                ((2 * precUnknownMeanPostMμ n m_μ)⁻¹ • (csMatrix d η.1 η.2)⁻¹) μ *
              csPrecPriorPDFReal d (covUnknownMeanPostMSigma n mSigma)
                (covToPrecBeta1 d (covUnknownMeanPostLam1 x m_μ ν lam₁)
                  (covUnknownMeanPostLam2 x m_μ ν lam₂))
                (covToPrecBeta2 d (covUnknownMeanPostLam1 x m_μ ν lam₁)
                  (covUnknownMeanPostLam2 x m_μ ν lam₂))
                η.1 η.2) := by
      simpa only [normalCsPrecPriorPDFReal_apply, hm_H_eq, hβ₁_eq, hβ₂_eq] using hthm4
    calc
      csPrecUnknownMeanLikelihood n d x μ η.1 η.2 *
          (TauCeti.Probability.multivariateGaussianPDFReal ν
              ((2 * m_μ)⁻¹ • (csMatrix d η.1 η.2)⁻¹) μ *
            (B₁ * J *
              csPrecPriorPDFReal d mSigma (covToPrecBeta1 d lam₁ lam₂)
                (covToPrecBeta2 d lam₁ lam₂) η.1 η.2))
        = (B₁ * J) *
            (csPrecUnknownMeanLikelihood n d x μ η.1 η.2 *
              (TauCeti.Probability.multivariateGaussianPDFReal ν
                  ((2 * m_μ)⁻¹ • (csMatrix d η.1 η.2)⁻¹) μ *
                csPrecPriorPDFReal d mSigma (covToPrecBeta1 d lam₁ lam₂)
                  (covToPrecBeta2 d lam₁ lam₂) η.1 η.2)) := by ring
      _ = (B₁ * J) *
            (precUnknownMeanPostConst n d x m_μ mSigma ν
                (covToPrecBeta1 d lam₁ lam₂) (covToPrecBeta2 d lam₁ lam₂) *
              (TauCeti.Probability.multivariateGaussianPDFReal
                  (precUnknownMeanPostNu x m_μ ν)
                  ((2 * precUnknownMeanPostMμ n m_μ)⁻¹ • (csMatrix d η.1 η.2)⁻¹) μ *
                csPrecPriorPDFReal d (covUnknownMeanPostMSigma n mSigma)
                  (covToPrecBeta1 d (covUnknownMeanPostLam1 x m_μ ν lam₁)
                    (covUnknownMeanPostLam2 x m_μ ν lam₂))
                  (covToPrecBeta2 d (covUnknownMeanPostLam1 x m_μ ν lam₁)
                    (covUnknownMeanPostLam2 x m_μ ν lam₂))
                  η.1 η.2)) := by rw [hthm4']
      _ = _ := by field_simp [hB₂_ne]
  · simp [normalCsCovPriorPDFReal_apply, csInvGammaLinearPriorPDFReal_of_not_mem_cone hσ]

end UnknownMeanCovariancePrior

/-- Positivity of `precUnknownMeanPostMμ`. -/
theorem precUnknownMeanPostMμ_pos (n : ℕ) {m_μ : ℝ} (hm_μ : 0 < m_μ) :
    0 < precUnknownMeanPostMμ n m_μ := by
  dsimp only [precUnknownMeanPostMμ]
  positivity

/-- Positivity of `precUnknownMeanPostMH`. -/
theorem precUnknownMeanPostMH_pos (n : ℕ) {m_H : ℝ} (hm_H : 0 < m_H) :
    0 < precUnknownMeanPostMH n m_H := by
  dsimp only [precUnknownMeanPostMH]
  positivity

/-- Positivity of `covUnknownMeanPostMSigma`. -/
theorem covUnknownMeanPostMSigma_pos (n : ℕ) {mSigma : ℝ} (hmSigma : 0 < mSigma) :
    0 < covUnknownMeanPostMSigma n mSigma := by
  dsimp only [covUnknownMeanPostMSigma]
  positivity

end Papers.arxiv_2212_13612

end
