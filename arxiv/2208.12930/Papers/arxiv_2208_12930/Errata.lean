module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Cai, Stef van Buuren, Gerko Vink,
   "Joint distribution properties of Fully Conditional Specification under the normal linear
   model with normal inverse-gamma priors", arXiv:2208.12930 (v1),
   https://arxiv.org/abs/2208.12930, DOI: https://doi.org/10.1038/s41598-023-27786-y. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.NormalInverseGamma
public import Papers.arxiv_2208_12930.Compatibility

/-!
# Errata Counterexamples for Section 3 and Section 4 Formulas

Formalizes concrete, positive-definite counterexamples refuting seven literal formula
misstatements in Section 3 (Equations (3), (5), (7), (8), and lines 140, 148–149) and
Section 4 (lines 170–189) of Cai, van Buuren, and Vink (`arXiv:2208.12930v1`), together with the
exact corrected formulas under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2208.12930».erratum_eq3_inverse_scale_counterexample`: refutes the inverse
  scale matrix $\Lambda^{-1}$ inside the inverse-Wishart exponential $\exp\{-\frac{1}{2}
  \mathrm{tr}(\Lambda^{-1}\Sigma^{-1})\}$ in Equation (3) (line 98), showing that for $p = 2$,
  $\Lambda = 2 I_2 \succ 0$, and $\Sigma = I_2 \succ 0$, $\mathrm{tr}(\Lambda^{-1}\Sigma^{-1}) =
  1 \neq 4 = \mathrm{tr}(\Lambda \Sigma^{-1})$ and the conditional Schur scale satisfies
  $\lambda_0(\Lambda) = 2 \neq 1/2 = \lambda_0(\Lambda^{-1})$.
* `Papers.«arxiv-2208.12930».erratum_eq8_beta_covariance_counterexample`: refutes the conditional
  prior $\beta_j \mid \sigma_j \sim \mathcal{N}(\psi_j^T \Lambda_{-j}, \lambda_j \Lambda_{-j})$
  in Equation (8) (line 144) and Section 4 (lines 178–189), showing on the paper's $p = 3$,
  $\Lambda = 60 I_3$ setup ($\sigma_0 = 1$) that $\lambda_0 \Lambda_{-0} = 3600 I_2 \neq
  \frac{1}{60} I_2 = \sigma_0 \Lambda_{-0}^{-1}$, and on $p = 2$ with $\Lambda =
  \bigl(\begin{smallmatrix} 2 & 1 \\ 1 & 2 \end{smallmatrix}\bigr)$ that the true mean
  $\Lambda_{-0}^{-1}\psi_0 = (1/2) \neq (2) = \Lambda_{-0}\psi_0$.
* `Papers.«arxiv-2208.12930».erratum_eq8_alpha_conditional_variance_counterexample`: refutes the
  conditional variance $\tau^{-1}\sigma_j - (\mu_{0,-j})^2 \lambda_j \Lambda_{-j}^{-1}$ in
  Equation (8) (line 145), showing for $q = 1$, $\tau = 1$, $\Lambda = I_2$, $\mu_0 = (0, 2)^T$,
  and $\sigma_0 = 1$ that the paper's expression evaluates to $-3 < 0$ (invalid as a Gaussian
  variance), whereas the true variance $\sigma_0(\tau^{-1} + \mu_{0,-0}^T \Lambda_{-0}^{-1}
  \mu_{0,-0}) = 5 > 0$.
* `Papers.«arxiv-2208.12930».erratum_sec3_beta_marginal_studentT_counterexample`: refutes the
  marginal Student-$t$ parameters $t(\psi_j^T\Lambda_{-j}^{-1}, m\Lambda_{-j}^{-1}\lambda_j^{-1},
  2m - p + 1)$ for $\beta_j$ (Section 3, line 148), showing for $p = 3$, $m = 4$, and
  $\Lambda = 2 I_3$ that exact Inverse-Gamma–Gaussian marginalization yields
  $t_4(0, \frac{1}{4}I_2)$ rather than $t_6(0, I_2)$, and proving the two probability measures
  are distinct via their densities at $0$.
* `Papers.«arxiv-2208.12930».erratum_sec3_alpha_marginal_studentT_counterexample`: refutes the
  marginal Student-$t$ parameters $t(\mu_{0j} - \psi_j^T\Lambda_{-j}\mu_{0,-j},
  m(\tau^{-1} - (\mu_{0,-j})^2\Lambda_{-j}^{-1})\Lambda_j^{-1}, 2m - p + 1)$ for $\alpha_j$
  (Section 3, line 148), showing for $p = 3$, $m = 4$, $\tau = 1$, $\Lambda = I_3$, and
  $\mu_0 = (0, 2, 0)^T$ that the claimed scale evaluates to $-12 < 0$ and degrees of freedom to
  $6 \neq 4$, whereas the exact marginal law is $t_4(0, \frac{5}{4}I_1)$.
* `Papers.«arxiv-2208.12930».erratum_eq5_eq7_determinant_and_beta_cov_param_counterexample`:
  refutes the extra $|\Sigma_{-j}|$ factor in Equations (5) and (7) (lines 128 and 136) against
  the exact normal determinant factor $|\tau^{-1}\Sigma_{-j}|^{-1/2}$ ($4 \neq 1/2$ for $q = 1$,
  $\tau = 1$, $\Sigma_{-0} = 4 I_1$), and refutes using the fixed hyperparameter $\lambda_j$ in
  $\mathcal{N}(\psi_j^T \Lambda_{-j}^{-1}, \lambda_j \Lambda_{-j}^{-1})$ (line 140) instead of
  the conditioning variance $\sigma_j$ ($I_2 \neq \frac{1}{30} I_2$ at $\Lambda = 60 I_3$,
  $\sigma_0 = 2$).
* `Papers.«arxiv-2208.12930».erratum_sec3_normal_limit_variance_counterexample`: refutes the
  large-$m$ normal approximation variances $\frac{\lambda_j \Lambda_{-j}}{m - 1}$ for $\beta_j$
  and $\frac{1}{(\tau^{-1} - (\mu_{0,-j})^2 \Lambda_{-j}^{-1})(m - 1)}\Lambda_j$ for $\alpha_j$
  (lines 148–149), showing for $q = 2$, $m = 4$, and $\Lambda = 60 I_3$ that
  $\frac{\lambda_0}{m - 1}\Lambda_{-0} = 1200 I_2 \neq \frac{1}{4} I_2 =
  \frac{\lambda_0}{m}\Lambda_{-0}^{-1}$, and for $q = 2$, $m = 4$, $\tau = 1$, $\Lambda = I_3$,
  and $\mu_0 = (0, 2, 0)^T$ that the paper's $\alpha_0$ normal-limit variance evaluates to
  $-1/9 < 0$ whereas the true Student-$t$/normal scale factor evaluates to $5/4 > 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_12930

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

private lemma inv_smul_one_mat {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  simpa [Units.smul_def] using
    Matrix.inv_smul' (1 : Matrix (Fin n) (Fin n) ℝ) (Units.mk0 c hc)
      (by simp : IsUnit (1 : Matrix (Fin n) (Fin n) ℝ).det)

private lemma gamma_two : Real.Gamma (2 : ℝ) = 1 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]

private lemma gamma_three : Real.Gamma (3 : ℝ) = 2 := by
  rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), gamma_two, mul_one]

private lemma gamma_four : Real.Gamma (4 : ℝ) = 6 := by
  rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num), gamma_three]
  norm_num

private lemma continuous_multivariateTPDFReal_zero
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) {ν : ℝ} (hν : 0 < ν) :
    Continuous (multivariateTPDFReal (0 : EuclideanSpace ℝ (Fin 2)) S ν) := by
  rw [funext (multivariateTPDFReal_of_posDef 0 hν hS)]
  refine continuous_const.mul (Continuous.rpow (by fun_prop) continuous_const fun x ↦ ?_)
  have hq : 0 ≤ ⟪x - 0, S⁻¹.toEuclideanLin (x - 0)⟫ :=
    (Matrix.isPositive_toEuclideanLin_iff.mpr hS.inv.posSemidef).inner_nonneg_right (x - 0)
  exact Or.inl (by positivity)

private lemma multivariateTMeasure_fin_two_ne_of_pdf_zero_ne
    {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hpdf0 : multivariateTPDFReal 0 S₁ ν₁ 0 ≠ multivariateTPDFReal 0 S₂ ν₂ 0) :
    multivariateTMeasure (0 : EuclideanSpace ℝ (Fin 2)) S₁ ν₁ ≠
      multivariateTMeasure (0 : EuclideanSpace ℝ (Fin 2)) S₂ ν₂ := by
  intro heq
  have hrn1 := rnDeriv_multivariateTMeasure (0 : EuclideanSpace ℝ (Fin 2)) hν₁ hS₁
  have hrn2 := rnDeriv_multivariateTMeasure (0 : EuclideanSpace ℝ (Fin 2)) hν₂ hS₂
  have hae : multivariateTPDF (0 : EuclideanSpace ℝ (Fin 2)) S₁ ν₁ =ᵐ[volume]
      multivariateTPDF (0 : EuclideanSpace ℝ (Fin 2)) S₂ ν₂ := by
    refine hrn1.symm.trans ?_
    rw [heq]
    exact hrn2
  have hae_real : multivariateTPDFReal (0 : EuclideanSpace ℝ (Fin 2)) S₁ ν₁ =ᵐ[volume]
      multivariateTPDFReal (0 : EuclideanSpace ℝ (Fin 2)) S₂ ν₂ := by
    filter_upwards [hae] with x hx
    have h1 := congr_arg ENNReal.toReal hx
    simpa only [toReal_multivariateTPDF] using h1
  have hfun_eq : multivariateTPDFReal (0 : EuclideanSpace ℝ (Fin 2)) S₁ ν₁ =
      multivariateTPDFReal (0 : EuclideanSpace ℝ (Fin 2)) S₂ ν₂ :=
    ((continuous_multivariateTPDFReal_zero hS₁ hν₁).ae_eq_iff_eq volume
      (continuous_multivariateTPDFReal_zero hS₂ hν₂)).mp hae_real
  exact hpdf0 (congr_fun hfun_eq 0)

/-- **Erratum 1 (Section 3, Eq. (3), L98)**: under the inverse-Wishart parameterization
$\Sigma \sim W^{-1}(m, \Lambda)$ whose conditional residual variance satisfies
$\sigma_j \sim W^{-1}(m, \lambda_j)$ with $\lambda_j = \Lambda_j - \psi_j^T\Lambda_{-j}^{-1}\psi_j$
(L140), the joint prior exponential trace term must be $\exp\{-\frac{1}{2}\mathrm{tr}(\Lambda
\Sigma^{-1})\}$ rather than $\exp\{-\frac{1}{2}\mathrm{tr}(\Lambda^{-1}\Sigma^{-1})\}$.
For $p = 2$ ($q = 1$), $\Lambda = 2 I_2 \succ 0$, and $\Sigma = I_2 \succ 0$, we have
$\mathrm{tr}(\Lambda^{-1}\Sigma^{-1}) = 1 \neq 4 = \mathrm{tr}(\Lambda\Sigma^{-1})$ and
$\lambda_0(\Lambda) = 2 \neq 1/2 = \lambda_0(\Lambda^{-1})$. -/
theorem erratum_eq3_inverse_scale_counterexample :
    ∃ (Λ S : Matrix (Fin 2) (Fin 2) ℝ),
      Λ.PosDef ∧ S.PosDef ∧
      Matrix.trace (Λ⁻¹ * S⁻¹) = 1 ∧
      Matrix.trace (Λ * S⁻¹) = 4 ∧
      Matrix.trace (Λ⁻¹ * S⁻¹) ≠ Matrix.trace (Λ * S⁻¹) ∧
      schurScalar (0 : Fin 2) Λ = 2 ∧
      schurScalar (0 : Fin 2) Λ⁻¹ = 1 / 2 ∧
      schurScalar (0 : Fin 2) Λ ≠ schurScalar (0 : Fin 2) Λ⁻¹ := by
  let Λ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  let S : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hΛ : Λ.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hS : S.PosDef := Matrix.PosDef.one
  have hΛinv : Λ⁻¹ = (2⁻¹ : ℝ) • 1 := inv_smul_one_mat (by norm_num)
  have hSinv : S⁻¹ = 1 := inv_one
  have htr1 : Matrix.trace (Λ⁻¹ * S⁻¹) = 1 := by
    rw [hΛinv, hSinv, mul_one, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have htr2 : Matrix.trace (Λ * S⁻¹) = 4 := by
    rw [hSinv, mul_one]
    simp only [Λ, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    norm_num
  have hxiΛ : blockXi (0 : Fin 2) Λ = 0 := by
    ext k
    fin_cases k
    simp [Λ, blockXi_apply]
  have hxiΛinv : blockXi (0 : Fin 2) Λ⁻¹ = 0 := by
    ext k
    fin_cases k
    simp [hΛinv, blockXi_apply]
  have hschur1 : schurScalar (0 : Fin 2) Λ = 2 := by
    rw [schurScalar_def, hxiΛ, map_zero, inner_zero_left, sub_zero, blockOmega_apply]
    simp [Λ]
  have hschur2 : schurScalar (0 : Fin 2) Λ⁻¹ = 1 / 2 := by
    rw [schurScalar_def, hxiΛinv, map_zero, inner_zero_left, sub_zero, blockOmega_apply, hΛinv]
    simp
  refine ⟨Λ, S, hΛ, hS, htr1, htr2, ?_, hschur1, hschur2, ?_⟩
  · linarith
  · linarith

/-- **Erratum 2 (Section 3, Eq. (8), L144; Section 4, L178–189)**: the conditional prior of the
regression slope vector is $\beta_j \mid \sigma_j \sim \mathcal{N}(\psi_j^T \Lambda_{-j}^{-1},
\sigma_j \Lambda_{-j}^{-1})$, not $\mathcal{N}(\psi_j^T \Lambda_{-j}, \lambda_j \Lambda_{-j})$.
In the Section 4 simulation setup ($p = 3$, $q = 2$, $\Lambda = 60 I_3$, $\lambda_0 = 60$) at
$\sigma_0 = 1$, the paper's covariance $\lambda_0 \Lambda_{-0} = 3600 I_2$ differs from the true
covariance $\sigma_0 \Lambda_{-0}^{-1} = \frac{1}{60} I_2$; and for $q = 1$,
$\Lambda = \bigl(\begin{smallmatrix} 2 & 1 \\ 1 & 2 \end{smallmatrix}\bigr) \succ 0$, the true
mean $\Lambda_{-0}^{-1}\psi_0$ has entry $1/2 \neq 2 = (\Lambda_{-0}\psi_0)_0$. -/
theorem erratum_eq8_beta_covariance_counterexample :
    (∃ (Λ : Matrix (Fin 3) (Fin 3) ℝ) (σ₀ : ℝ),
      Λ.PosDef ∧ 0 < σ₀ ∧
      schurScalar (0 : Fin 3) Λ = 60 ∧
      schurScalar (0 : Fin 3) Λ • blockSubmatrix (0 : Fin 3) Λ =
        (3600 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      σ₀ • (blockSubmatrix (0 : Fin 3) Λ)⁻¹ =
        (1 / 60 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      schurScalar (0 : Fin 3) Λ • blockSubmatrix (0 : Fin 3) Λ ≠
        σ₀ • (blockSubmatrix (0 : Fin 3) Λ)⁻¹) ∧
    (∃ (Λ₂ : Matrix (Fin 2) (Fin 2) ℝ),
      Λ₂.PosDef ∧
      regressionSlope (0 : Fin 2) Λ₂ =
        (blockSubmatrix (0 : Fin 2) Λ₂)⁻¹.toEuclideanLin (blockXi (0 : Fin 2) Λ₂) ∧
      (regressionSlope (0 : Fin 2) Λ₂) 0 = 1 / 2 ∧
      ((blockSubmatrix (0 : Fin 2) Λ₂).toEuclideanLin (blockXi (0 : Fin 2) Λ₂)) 0 = 2 ∧
      regressionSlope (0 : Fin 2) Λ₂ ≠
        (blockSubmatrix (0 : Fin 2) Λ₂).toEuclideanLin (blockXi (0 : Fin 2) Λ₂)) := by
  refine ⟨?_, ?_⟩
  · let Λ : Matrix (Fin 3) (Fin 3) ℝ := (60 : ℝ) • 1
    have hΛ : Λ.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 60)
    have hsub : blockSubmatrix (0 : Fin 3) Λ = (60 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext k l
      fin_cases k <;> fin_cases l <;> simp [Λ, blockSubmatrix_apply]
    have hxi : blockXi (0 : Fin 3) Λ = 0 := by
      ext k
      fin_cases k <;> simp [Λ, blockXi_apply]
    have hschur : schurScalar (0 : Fin 3) Λ = 60 := by
      rw [schurScalar_def, hxi, map_zero, inner_zero_left, sub_zero, blockOmega_apply]
      simp [Λ]
    have hpaper : schurScalar (0 : Fin 3) Λ • blockSubmatrix (0 : Fin 3) Λ =
        (3600 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hschur, hsub, smul_smul]
      norm_num
    have htrue : (1 : ℝ) • (blockSubmatrix (0 : Fin 3) Λ)⁻¹ =
        (1 / 60 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [one_smul, hsub, inv_smul_one_mat (by norm_num)]
      norm_num
    refine ⟨Λ, 1, hΛ, zero_lt_one, hschur, hpaper, htrue, ?_⟩
    rw [hpaper, htrue]
    intro heq
    have h00 := congr_fun (congr_fun heq 0) 0
    simp at h00
    norm_num at h00
  · let Λ₂ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    have hΛ₂ : Λ₂.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x hx ↦ ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Λ₂]
      · simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.mulVec]
        have h00 : Λ₂ 0 0 = 2 := by norm_num [Λ₂]
        have h01 : Λ₂ 0 1 = 1 := by norm_num [Λ₂]
        have h10 : Λ₂ 1 0 = 1 := by norm_num [Λ₂]
        have h11 : Λ₂ 1 1 = 2 := by norm_num [Λ₂]
        rw [h00, h01, h10, h11]
        have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hx
          ext i
          fin_cases i <;> simp [hall]
        have hsq : 0 < x 0 ^ 2 + x 1 ^ 2 := by
          rcases hx01 with h0 | h1 <;> positivity
        nlinarith [sq_nonneg (x 0 + x 1)]
    have hsub₂ : blockSubmatrix (0 : Fin 2) Λ₂ = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext k l
      fin_cases k
      fin_cases l
      simp [Λ₂, blockSubmatrix_apply]
    have hxi₂ : blockXi (0 : Fin 2) Λ₂ = WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
      ext k
      fin_cases k
      simp [Λ₂, blockXi_apply]
    have hslopedef : regressionSlope (0 : Fin 2) Λ₂ =
        (blockSubmatrix (0 : Fin 2) Λ₂)⁻¹.toEuclideanLin (blockXi (0 : Fin 2) Λ₂) :=
      regressionSlope_def (0 : Fin 2) Λ₂
    have htrue_val : (regressionSlope (0 : Fin 2) Λ₂) 0 = 1 / 2 := by
      rw [hslopedef, hsub₂, inv_smul_one_mat (by norm_num), hxi₂]
      simp
    have hpaper_val :
        ((blockSubmatrix (0 : Fin 2) Λ₂).toEuclideanLin (blockXi (0 : Fin 2) Λ₂)) 0 = 2 := by
      rw [hsub₂, hxi₂]
      simp
    refine ⟨Λ₂, hΛ₂, hslopedef, htrue_val, hpaper_val, ?_⟩
    intro heq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    linarith

/-- **Erratum 3 (Section 3, Eq. (8), L145)**: the conditional prior variance of $\alpha_j$ given
$\sigma_j$ is $\sigma_j(\tau^{-1} + \mu_{0,-j}^T \Lambda_{-j}^{-1} \mu_{0,-j}) > 0$, not
$\tau^{-1}\sigma_j - (\mu_{0,-j})^2 \lambda_j \Lambda_{-j}^{-1}$. For $q = 1$, $\tau = 1$,
$\Lambda = I_2$, $\mu_0 = (0, 2)^T$, and $\sigma_0 = 1$, the paper's expression evaluates to
$-3 < 0$ (invalid as a Gaussian variance), whereas the true conditional variance is $5 > 0$. -/
theorem erratum_eq8_alpha_conditional_variance_counterexample :
    ∃ (τ σ₀ : ℝ) (Λ : Matrix (Fin 2) (Fin 2) ℝ) (μ₀ : EuclideanSpace ℝ (Fin 2)),
      0 < τ ∧ 0 < σ₀ ∧ Λ.PosDef ∧
      schurScalar (0 : Fin 2) Λ = 1 ∧
      τ⁻¹ * σ₀ -
        (coordsNegJ (0 : Fin 2) μ₀ 0) ^ 2 * schurScalar (0 : Fin 2) Λ *
          (blockSubmatrix (0 : Fin 2) Λ 0 0)⁻¹ = -3 ∧
      τ⁻¹ * σ₀ -
        (coordsNegJ (0 : Fin 2) μ₀ 0) ^ 2 * schurScalar (0 : Fin 2) Λ *
          (blockSubmatrix (0 : Fin 2) Λ 0 0)⁻¹ < 0 ∧
      σ₀ * (τ⁻¹ +
        ⟪coordsNegJ (0 : Fin 2) μ₀,
          (blockSubmatrix (0 : Fin 2) Λ)⁻¹.toEuclideanLin (coordsNegJ (0 : Fin 2) μ₀)⟫) = 5 ∧
      0 < σ₀ * (τ⁻¹ +
        ⟪coordsNegJ (0 : Fin 2) μ₀,
          (blockSubmatrix (0 : Fin 2) Λ)⁻¹.toEuclideanLin (coordsNegJ (0 : Fin 2) μ₀)⟫) := by
  let Λ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let μ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
  have hΛ : Λ.PosDef := Matrix.PosDef.one
  have hsub : blockSubmatrix (0 : Fin 2) Λ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext k l
    fin_cases k
    fin_cases l
    simp [Λ, blockSubmatrix_apply]
  have hxi : blockXi (0 : Fin 2) Λ = 0 := by
    ext k
    fin_cases k
    simp [Λ, blockXi_apply, Fin.succAbove]
  have hschur : schurScalar (0 : Fin 2) Λ = 1 := by
    rw [schurScalar_def, hxi, map_zero, inner_zero_left, sub_zero, blockOmega_apply]
    simp [Λ]
  have hneg0 : coordsNegJ (0 : Fin 2) μ₀ 0 = 2 := by
    simp [μ₀, coordsNegJ_apply]
  have hpaper : (1 : ℝ)⁻¹ * 1 -
      (coordsNegJ (0 : Fin 2) μ₀ 0) ^ 2 * schurScalar (0 : Fin 2) Λ *
        (blockSubmatrix (0 : Fin 2) Λ 0 0)⁻¹ = -3 := by
    rw [hneg0, hschur, hsub]
    simp
    norm_num
  have htrue : (1 : ℝ) * ((1 : ℝ)⁻¹ +
      ⟪coordsNegJ (0 : Fin 2) μ₀,
        (blockSubmatrix (0 : Fin 2) Λ)⁻¹.toEuclideanLin (coordsNegJ (0 : Fin 2) μ₀)⟫) = 5 := by
    rw [hsub, inv_one, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, μ₀]
    norm_num
  refine ⟨1, 1, Λ, μ₀, zero_lt_one, zero_lt_one, hΛ, hschur, hpaper, ?_, htrue, ?_⟩
  · linarith
  · linarith

/-- **Erratum 4 (Section 3, L148)**: mixing $\beta_j \mid \sigma_j \sim
\mathcal{N}(\Lambda_{-j}^{-1}\psi_j, \sigma_j \Lambda_{-j}^{-1})$ over $\sigma_j \sim
W^{-1}(m, \lambda_j) = \mathrm{InvGamma}(m/2, \lambda_j/2)$ gives the multivariate Student-$t$
marginal $t_m(\Lambda_{-j}^{-1}\psi_j, (\lambda_j / m)\Lambda_{-j}^{-1})$, not
$t_{2m - p + 1}(\Lambda_{-j}^{-1}\psi_j, m\Lambda_{-j}^{-1}\lambda_j^{-1})$. For $p = 3$
($q = 2$), $m = 4$, and $\Lambda = 2 I_3 \succ 0$, the exact marginal measure is
$t_4(0, \frac{1}{4}I_2)$ rather than $t_6(0, I_2)$ (degrees of freedom $4 \neq 6$, scale
$\frac{1}{4}I_2 \neq I_2$, and distinct densities $2/\pi \neq 1/(2\pi)$ at $0$). -/
theorem erratum_sec3_beta_marginal_studentT_counterexample :
    ∃ (Λ : Matrix (Fin 3) (Fin 3) ℝ) (m : ℝ),
      (3 : ℝ) - 1 < m ∧
      Λ.PosDef ∧
      schurScalar (0 : Fin 3) Λ = 2 ∧
      (inverseGammaMeasure (m / 2) (schurScalar (0 : Fin 3) Λ / 2)).bind
        (fun σ ↦ multivariateGaussian (regressionSlope (0 : Fin 3) Λ)
          (σ • (blockSubmatrix (0 : Fin 3) Λ)⁻¹)) =
        multivariateTMeasure (0 : EuclideanSpace ℝ (Fin 2))
          ((1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 4 ∧
      (4 : ℝ) ≠ 2 * m - 3 + 1 ∧
      (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠
        m • ((blockSubmatrix (0 : Fin 3) Λ)⁻¹ *
          ((schurScalar (0 : Fin 3) Λ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ∧
      multivariateTMeasure (0 : EuclideanSpace ℝ (Fin 2))
          ((1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 4 ≠
        multivariateTMeasure (regressionSlope (0 : Fin 3) Λ)
          (m • ((blockSubmatrix (0 : Fin 3) Λ)⁻¹ *
            ((schurScalar (0 : Fin 3) Λ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))))
          (2 * m - 3 + 1) := by
  let Λ : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • 1
  let m : ℝ := 4
  have hΛ : Λ.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hsub : blockSubmatrix (0 : Fin 3) Λ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext k l
    fin_cases k <;> fin_cases l <;> simp [Λ, blockSubmatrix_apply]
  have hsubinv : (blockSubmatrix (0 : Fin 3) Λ)⁻¹ =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hsub, inv_smul_one_mat (by norm_num)]
    norm_num
  have hxi : blockXi (0 : Fin 3) Λ = 0 := by
    ext k
    fin_cases k <;> simp [Λ, blockXi_apply]
  have hslope : regressionSlope (0 : Fin 3) Λ = 0 := by
    rw [regressionSlope_def, hxi, map_zero]
  have hschur : schurScalar (0 : Fin 3) Λ = 2 := by
    rw [schurScalar_def, hxi, map_zero, inner_zero_left, sub_zero, blockOmega_apply]
    simp [Λ]
  have hR_pos : (blockSubmatrix (0 : Fin 3) Λ)⁻¹.PosDef := by
    rw [hsubinv]
    exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2)
  have hbind : (inverseGammaMeasure (m / 2) (schurScalar (0 : Fin 3) Λ / 2)).bind
      (fun σ ↦ multivariateGaussian (regressionSlope (0 : Fin 3) Λ)
        (σ • (blockSubmatrix (0 : Fin 3) Λ)⁻¹)) =
      multivariateTMeasure (0 : EuclideanSpace ℝ (Fin 2))
        ((1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 4 := by
    rw [bind_inverseGammaMeasure_multivariateGaussian _ hR_pos.posSemidef
      (by norm_num [m]) (by rw [hschur]; norm_num), hslope, hschur, hsubinv]
    congr 1
    · rw [smul_smul]
      norm_num [m]
    · norm_num [m]
  have hpaper_scale : m • ((blockSubmatrix (0 : Fin 3) Λ)⁻¹ *
      ((schurScalar (0 : Fin 3) Λ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hsubinv, hschur, smul_mul_assoc, one_mul, smul_smul, smul_smul]
    norm_num [m]
  have hS₁ : ((1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 4)
  have hS₂ : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hpdf0 : multivariateTPDFReal (0 : EuclideanSpace ℝ (Fin 2))
      ((1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 4 0 ≠
      multivariateTPDFReal (0 : EuclideanSpace ℝ (Fin 2))
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 6 0 := by
    rw [multivariateTPDFReal_of_posDef 0 (by norm_num : (0 : ℝ) < 4) hS₁,
      multivariateTPDFReal_of_posDef 0 (by norm_num : (0 : ℝ) < 6) hS₂]
    simp only [sub_self, Fintype.card_fin, Nat.cast_ofNat, Matrix.det_smul, Matrix.det_one]
    have h1 : Real.Gamma ((4 + (2 : ℝ)) / 2) = 2 := by
      rw [show (4 + (2 : ℝ)) / 2 = 3 by norm_num]
      exact gamma_three
    have h2 : Real.Gamma ((4 : ℝ) / 2) = 1 := by
      rw [show (4 : ℝ) / 2 = 2 by norm_num]
      exact gamma_two
    have h3 : Real.Gamma ((6 + (2 : ℝ)) / 2) = 6 := by
      rw [show (6 + (2 : ℝ)) / 2 = 4 by norm_num]
      exact gamma_four
    have h4 : Real.Gamma ((6 : ℝ) / 2) = 2 := by
      rw [show (6 : ℝ) / 2 = 3 by norm_num]
      exact gamma_three
    rw [h1, h2, h3, h4]
    norm_num [Real.rpow_one, Real.sqrt_one]
    have hsqrt : √(16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    intro heq
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    field_simp [hpi.ne'] at heq
    linarith
  have hmeas_ne : multivariateTMeasure (0 : EuclideanSpace ℝ (Fin 2))
      ((1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 4 ≠
      multivariateTMeasure (regressionSlope (0 : Fin 3) Λ)
        (m • ((blockSubmatrix (0 : Fin 3) Λ)⁻¹ *
          ((schurScalar (0 : Fin 3) Λ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))))
        (2 * m - 3 + 1) := by
    rw [hslope, hpaper_scale, show 2 * m - 3 + 1 = (6 : ℝ) by norm_num [m]]
    exact multivariateTMeasure_fin_two_ne_of_pdf_zero_ne hS₁ hS₂ (by norm_num) (by norm_num) hpdf0
  refine ⟨Λ, m, by norm_num [m], hΛ, hschur, hbind, by norm_num [m], ?_, hmeas_ne⟩
  rw [hpaper_scale]
  intro heq
  have h00 := congr_fun (congr_fun heq 0) 0
  simp at h00

/-- **Erratum 5 (Section 3, L148)**: mixing $\alpha_j \mid \sigma_j \sim
\mathcal{N}(\mu_{0j} - \psi_j^T\Lambda_{-j}^{-1}\mu_{0,-j}, \sigma_j(\tau^{-1} +
\mu_{0,-j}^T\Lambda_{-j}^{-1}\mu_{0,-j}))$ over $\sigma_j \sim W^{-1}(m, \lambda_j)$ yields the
one-dimensional Student-$t$ marginal $t_m(\mu_{0j} - \psi_j^T\Lambda_{-j}^{-1}\mu_{0,-j},
(\lambda_j / m)(\tau^{-1} + \mu_{0,-j}^T\Lambda_{-j}^{-1}\mu_{0,-j}))$, not
$t_{2m - p + 1}(\mu_{0j} - \psi_j^T\Lambda_{-j}\mu_{0,-j},
m(\tau^{-1} - (\mu_{0,-j})^2\Lambda_{-j}^{-1})\Lambda_j^{-1})$. For $p = 3$ ($q = 2$), $m = 4$,
$\tau = 1$, $\Lambda = I_3$, and $\mu_0 = (0, 2, 0)^T$, the paper's scale evaluates to $-12 < 0$
and degrees of freedom to $6 \neq 4$, whereas the exact marginal law is
$t_4(0, \frac{5}{4} I_1)$. -/
theorem erratum_sec3_alpha_marginal_studentT_counterexample :
    ∃ (Λ : Matrix (Fin 3) (Fin 3) ℝ) (μ₀ : EuclideanSpace ℝ (Fin 3)) (m τ : ℝ),
      (3 : ℝ) - 1 < m ∧ 0 < τ ∧ Λ.PosDef ∧
      schurScalar (0 : Fin 3) Λ = 1 ∧
      m * (τ⁻¹ - (coordsNegJ (0 : Fin 3) μ₀ 0) ^ 2 * (blockSubmatrix (0 : Fin 3) Λ 0 0)⁻¹) *
        (Λ 0 0)⁻¹ = -12 ∧
      m * (τ⁻¹ - (coordsNegJ (0 : Fin 3) μ₀ 0) ^ 2 * (blockSubmatrix (0 : Fin 3) Λ 0 0)⁻¹) *
        (Λ 0 0)⁻¹ < 0 ∧
      2 * m - 3 + 1 = 6 ∧
      (2 * m - 3 + 1 : ℝ) ≠ m ∧
      (inverseGammaMeasure (m / 2) (schurScalar (0 : Fin 3) Λ / 2)).bind
        (fun σ ↦ multivariateGaussian
          (WithLp.toLp 2 fun _ : Fin 1 ↦ regressionIntercept (0 : Fin 3) μ₀ Λ)
          ((σ * (τ⁻¹ + ⟪coordsNegJ (0 : Fin 3) μ₀,
            (blockSubmatrix (0 : Fin 3) Λ)⁻¹.toEuclideanLin
              (coordsNegJ (0 : Fin 3) μ₀)⟫)) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) =
        multivariateTMeasure (0 : EuclideanSpace ℝ (Fin 1))
          ((5 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 4 := by
  let Λ : Matrix (Fin 3) (Fin 3) ℝ := 1
  let μ₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 2, 0]
  let m : ℝ := 4
  let τ : ℝ := 1
  have hΛ : Λ.PosDef := Matrix.PosDef.one
  have hsub : blockSubmatrix (0 : Fin 3) Λ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext k l
    fin_cases k <;> fin_cases l <;> simp [Λ, blockSubmatrix_apply, Fin.succAbove]
  have hxi : blockXi (0 : Fin 3) Λ = 0 := by
    ext k
    fin_cases k <;> simp [Λ, blockXi_apply, Fin.succAbove]
  have hslope : regressionSlope (0 : Fin 3) Λ = 0 := by
    rw [regressionSlope_def, hxi, map_zero]
  have hinter : regressionIntercept (0 : Fin 3) μ₀ Λ = 0 := by
    rw [regressionIntercept_def, hslope, inner_zero_left, sub_zero, coordJ_apply]
    simp [μ₀]
  have hschur : schurScalar (0 : Fin 3) Λ = 1 := by
    rw [schurScalar_def, hxi, map_zero, inner_zero_left, sub_zero, blockOmega_apply]
    simp [Λ]
  have hneg0 : coordsNegJ (0 : Fin 3) μ₀ 0 = 2 := by
    simp [μ₀, coordsNegJ_apply]
  have hpaper_scale : m * (τ⁻¹ - (coordsNegJ (0 : Fin 3) μ₀ 0) ^ 2 *
      (blockSubmatrix (0 : Fin 3) Λ 0 0)⁻¹) * (Λ 0 0)⁻¹ = -12 := by
    rw [hneg0, hsub]
    simp [Λ, m, τ]
    norm_num
  have hquad : τ⁻¹ + ⟪coordsNegJ (0 : Fin 3) μ₀,
      (blockSubmatrix (0 : Fin 3) Λ)⁻¹.toEuclideanLin (coordsNegJ (0 : Fin 3) μ₀)⟫ = 5 := by
    rw [hsub, inv_one, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, μ₀]
    norm_num
  have hbind : (inverseGammaMeasure (m / 2) (schurScalar (0 : Fin 3) Λ / 2)).bind
      (fun σ ↦ multivariateGaussian
        (WithLp.toLp 2 fun _ : Fin 1 ↦ regressionIntercept (0 : Fin 3) μ₀ Λ)
        ((σ * (τ⁻¹ + ⟪coordsNegJ (0 : Fin 3) μ₀,
          (blockSubmatrix (0 : Fin 3) Λ)⁻¹.toEuclideanLin
            (coordsNegJ (0 : Fin 3) μ₀)⟫)) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) =
      multivariateTMeasure (0 : EuclideanSpace ℝ (Fin 1))
        ((5 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 4 := by
    have hmean0 : (WithLp.toLp 2 fun _ : Fin 1 ↦ regressionIntercept (0 : Fin 3) μ₀ Λ) =
        (0 : EuclideanSpace ℝ (Fin 1)) := by
      ext k
      simp [hinter]
    simp_rw [hmean0, hquad, mul_smul]
    rw [bind_inverseGammaMeasure_multivariateGaussian _
      (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 5)).posSemidef
      (by norm_num [m]) (by rw [hschur]; norm_num), hschur, smul_smul]
    congr 1
    · norm_num [m]
    · norm_num [m]
  refine ⟨Λ, μ₀, m, τ, by norm_num [m], by norm_num [τ], hΛ, hschur, hpaper_scale, ?_,
    by norm_num [m], by norm_num [m], hbind⟩
  linarith

/-- **Erratum 6 (Section 3, Eq. (5) & (7), L128, L136; L140)**: first, in
Equations (5) and (7), the marginal factor $\pi(\theta_{-j})$ carries an extra trailing factor
$|\Sigma_{-j}|$ (whereas the Jacobian $|\Sigma_{-j}|$ is already absorbed into the
Inverse-Wishart shift $m \mapsto m - 1$ in $p_{\mathrm{NIW}}(\phi_j^{-1}(\theta_j,
\theta_{-j}))\,|\Sigma_{-j}| = p(\theta_j)\,p(\theta_{-j})$, and the multivariate normal
$\mathcal{N}_q(\mu_{0,-j}, \tau^{-1}\Sigma_{-j})$ factor is $|\tau^{-1}\Sigma_{-j}|^{-1/2}
\propto |\Sigma_{-j}|^{-1/2}$). For $q = 1$, $\tau = 1$, and $\Sigma_{-0} = 4 I_1 \succ 0$,
$|\det \Sigma_{-0}| = 4 \neq 1/2 = \det(\tau^{-1}\Sigma_{-0})^{-1/2}$. Second, on L140, the
prose states $p(\beta_j \mid \sigma_j) \sim \mathcal{N}(\psi_j^T \Lambda_{-j}^{-1}, \lambda_j
\Lambda_{-j}^{-1})$ using the fixed hyperparameter $\lambda_j$ instead of the random
conditioning variance $\sigma_j$: on the Section 4 prior ($p = 3$, $\Lambda = 60 I_3$,
$\lambda_0 = 60$) at $\sigma_0 = 2 > 0$, $\lambda_0 \Lambda_{-0}^{-1} = I_2 \neq
\frac{1}{30} I_2 = \sigma_0 \Lambda_{-0}^{-1}$. -/
theorem erratum_eq5_eq7_determinant_and_beta_cov_param_counterexample :
    (∃ (τ : ℝ) (S_neg : Matrix (Fin 1) (Fin 1) ℝ),
      0 < τ ∧ S_neg.PosDef ∧
      |S_neg.det| = 4 ∧
      (τ⁻¹ • S_neg).det ^ (-(1 : ℝ) / 2) = 1 / 2 ∧
      |S_neg.det| ≠ (τ⁻¹ • S_neg).det ^ (-(1 : ℝ) / 2)) ∧
    (∃ (Λ : Matrix (Fin 3) (Fin 3) ℝ) (σ₀ : ℝ),
      Λ.PosDef ∧ 0 < σ₀ ∧
      schurScalar (0 : Fin 3) Λ = 60 ∧
      schurScalar (0 : Fin 3) Λ • (blockSubmatrix (0 : Fin 3) Λ)⁻¹ =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      σ₀ • (blockSubmatrix (0 : Fin 3) Λ)⁻¹ =
        (1 / 30 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      schurScalar (0 : Fin 3) Λ • (blockSubmatrix (0 : Fin 3) Λ)⁻¹ ≠
        σ₀ • (blockSubmatrix (0 : Fin 3) Λ)⁻¹) := by
  refine ⟨?_, ?_⟩
  · let τ : ℝ := 1
    let S_neg : Matrix (Fin 1) (Fin 1) ℝ := (4 : ℝ) • 1
    have hS : S_neg.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 4)
    have hdet : S_neg.det = 4 := by simp [S_neg]
    have habs : |S_neg.det| = 4 := by
      rw [hdet]
      norm_num
    have hrpow : (τ⁻¹ • S_neg).det ^ (-(1 : ℝ) / 2) = 1 / 2 := by
      rw [show τ⁻¹ • S_neg = S_neg by simp [τ], hdet]
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    refine ⟨τ, S_neg, by norm_num [τ], hS, habs, hrpow, ?_⟩
    linarith
  · let Λ : Matrix (Fin 3) (Fin 3) ℝ := (60 : ℝ) • 1
    let σ₀ : ℝ := 2
    have hΛ : Λ.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 60)
    have hsub : blockSubmatrix (0 : Fin 3) Λ = (60 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext k l
      fin_cases k <;> fin_cases l <;> simp [Λ, blockSubmatrix_apply]
    have hsubinv : (blockSubmatrix (0 : Fin 3) Λ)⁻¹ =
        (1 / 60 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hsub, inv_smul_one_mat (by norm_num)]
      norm_num
    have hxi : blockXi (0 : Fin 3) Λ = 0 := by
      ext k
      fin_cases k <;> simp [Λ, blockXi_apply]
    have hschur : schurScalar (0 : Fin 3) Λ = 60 := by
      rw [schurScalar_def, hxi, map_zero, inner_zero_left, sub_zero, blockOmega_apply]
      simp [Λ]
    have hpaper : schurScalar (0 : Fin 3) Λ • (blockSubmatrix (0 : Fin 3) Λ)⁻¹ =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hschur, hsubinv, smul_smul]
      norm_num
    have htrue : σ₀ • (blockSubmatrix (0 : Fin 3) Λ)⁻¹ =
        (1 / 30 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hsubinv, smul_smul]
      norm_num [σ₀]
    refine ⟨Λ, σ₀, hΛ, by norm_num [σ₀], hschur, hpaper, htrue, ?_⟩
    rw [hpaper, htrue]
    intro heq
    have h00 := congr_fun (congr_fun heq 0) 0
    simp at h00

/-- **Erratum 7 (Section 3, L148–149)**: in the normal large-$m$ approximations to the marginal
Student-$t$ priors, first, $\beta_j$ is approximated by $\mathcal{N}(\psi_j^T \Lambda_{-j}^{-1},
\frac{\lambda_j \Lambda_{-j}}{m-1})$, using $\Lambda_{-j}$ instead of $\Lambda_{-j}^{-1}$ (and
$m - 1$ instead of $m$): for $q = 2$, $m = 4$, and $\Lambda = 60 I_3 \succ 0$ ($\lambda_0 = 60$),
$\frac{\lambda_0}{m-1}\Lambda_{-0} = 1200 I_2 \neq \frac{1}{4} I_2 =
\frac{\lambda_0}{m}\Lambda_{-0}^{-1}$. Second, $\alpha_j$ is approximated by
$\mathcal{N}(\mu_{0j} - \psi_j^T \Lambda_{-j}\mu_{0,-j}, \frac{1}{(\tau^{-1} -
(\mu_{0,-j})^2 \Lambda_{-j}^{-1})(m-1)}\Lambda_j)$: for $q = 2$, $m = 4$, $\tau = 1$, $\Lambda =
I_3$, and $\mu_0 = (0, 2, 0)^T$, the paper's variance expression evaluates to $-1/9 < 0$
(invalid as a variance), whereas the true Student-$t$/normal variance scale factor evaluates to
$\frac{\lambda_0}{m}(\tau^{-1} + \mu_{0,-0}^T \Lambda_{-0}^{-1} \mu_{0,-0}) = 5/4 > 0$. -/
theorem erratum_sec3_normal_limit_variance_counterexample :
    (∃ (Λ : Matrix (Fin 3) (Fin 3) ℝ) (m : ℝ),
      (3 : ℝ) - 1 < m ∧
      Λ.PosDef ∧
      schurScalar (0 : Fin 3) Λ = 60 ∧
      (schurScalar (0 : Fin 3) Λ / (m - 1)) • blockSubmatrix (0 : Fin 3) Λ =
        (1200 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (schurScalar (0 : Fin 3) Λ / m) • (blockSubmatrix (0 : Fin 3) Λ)⁻¹ =
        (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (schurScalar (0 : Fin 3) Λ / (m - 1)) • blockSubmatrix (0 : Fin 3) Λ ≠
        (schurScalar (0 : Fin 3) Λ / m) • (blockSubmatrix (0 : Fin 3) Λ)⁻¹) ∧
    (∃ (Λ : Matrix (Fin 3) (Fin 3) ℝ) (μ₀ : EuclideanSpace ℝ (Fin 3)) (m τ : ℝ),
      (3 : ℝ) - 1 < m ∧ 0 < τ ∧ Λ.PosDef ∧
      schurScalar (0 : Fin 3) Λ = 1 ∧
      ((τ⁻¹ - (coordsNegJ (0 : Fin 3) μ₀ 0) ^ 2 * (blockSubmatrix (0 : Fin 3) Λ 0 0)⁻¹) *
          (m - 1))⁻¹ * Λ 0 0 = -(1 / 9) ∧
      ((τ⁻¹ - (coordsNegJ (0 : Fin 3) μ₀ 0) ^ 2 * (blockSubmatrix (0 : Fin 3) Λ 0 0)⁻¹) *
          (m - 1))⁻¹ * Λ 0 0 < 0 ∧
      (schurScalar (0 : Fin 3) Λ / m) *
        (τ⁻¹ + ⟪coordsNegJ (0 : Fin 3) μ₀,
          (blockSubmatrix (0 : Fin 3) Λ)⁻¹.toEuclideanLin (coordsNegJ (0 : Fin 3) μ₀)⟫) =
        5 / 4 ∧
      0 < (schurScalar (0 : Fin 3) Λ / m) *
        (τ⁻¹ + ⟪coordsNegJ (0 : Fin 3) μ₀,
          (blockSubmatrix (0 : Fin 3) Λ)⁻¹.toEuclideanLin (coordsNegJ (0 : Fin 3) μ₀)⟫)) := by
  refine ⟨?_, ?_⟩
  · let Λ : Matrix (Fin 3) (Fin 3) ℝ := (60 : ℝ) • 1
    let m : ℝ := 4
    have hΛ : Λ.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 60)
    have hsub : blockSubmatrix (0 : Fin 3) Λ = (60 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext k l
      fin_cases k <;> fin_cases l <;> simp [Λ, blockSubmatrix_apply]
    have hsubinv : (blockSubmatrix (0 : Fin 3) Λ)⁻¹ =
        (1 / 60 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hsub, inv_smul_one_mat (by norm_num)]
      norm_num
    have hxi : blockXi (0 : Fin 3) Λ = 0 := by
      ext k
      fin_cases k <;> simp [Λ, blockXi_apply]
    have hschur : schurScalar (0 : Fin 3) Λ = 60 := by
      rw [schurScalar_def, hxi, map_zero, inner_zero_left, sub_zero, blockOmega_apply]
      simp [Λ]
    have hpaper : (schurScalar (0 : Fin 3) Λ / (m - 1)) • blockSubmatrix (0 : Fin 3) Λ =
        (1200 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hschur, hsub, smul_smul]
      norm_num [m]
    have htrue : (schurScalar (0 : Fin 3) Λ / m) • (blockSubmatrix (0 : Fin 3) Λ)⁻¹ =
        (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hschur, hsubinv, smul_smul]
      norm_num [m]
    refine ⟨Λ, m, by norm_num [m], hΛ, hschur, hpaper, htrue, ?_⟩
    rw [hpaper, htrue]
    intro heq
    have h00 := congr_fun (congr_fun heq 0) 0
    simp at h00
    norm_num at h00
  · let Λ : Matrix (Fin 3) (Fin 3) ℝ := 1
    let μ₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 2, 0]
    let m : ℝ := 4
    let τ : ℝ := 1
    have hΛ : Λ.PosDef := Matrix.PosDef.one
    have hsub : blockSubmatrix (0 : Fin 3) Λ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext k l
      fin_cases k <;> fin_cases l <;> simp [Λ, blockSubmatrix_apply, Fin.succAbove]
    have hxi : blockXi (0 : Fin 3) Λ = 0 := by
      ext k
      fin_cases k <;> simp [Λ, blockXi_apply, Fin.succAbove]
    have hschur : schurScalar (0 : Fin 3) Λ = 1 := by
      rw [schurScalar_def, hxi, map_zero, inner_zero_left, sub_zero, blockOmega_apply]
      simp [Λ]
    have hneg0 : coordsNegJ (0 : Fin 3) μ₀ 0 = 2 := by
      simp [μ₀, coordsNegJ_apply]
    have hpaper : ((τ⁻¹ - (coordsNegJ (0 : Fin 3) μ₀ 0) ^ 2 *
        (blockSubmatrix (0 : Fin 3) Λ 0 0)⁻¹) * (m - 1))⁻¹ * Λ 0 0 = -(1 / 9) := by
      rw [hneg0, hsub]
      simp [Λ, m, τ]
      norm_num
    have htrue : (schurScalar (0 : Fin 3) Λ / m) * (τ⁻¹ + ⟪coordsNegJ (0 : Fin 3) μ₀,
        (blockSubmatrix (0 : Fin 3) Λ)⁻¹.toEuclideanLin (coordsNegJ (0 : Fin 3) μ₀)⟫) =
        5 / 4 := by
      rw [hschur, hsub, inv_one, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two, μ₀, m]
      norm_num [τ]
    refine ⟨Λ, μ₀, m, τ, by norm_num [m], by norm_num [τ], hΛ, hschur, hpaper, ?_, htrue, ?_⟩
    · linarith
    · linarith

end Papers.arxiv_2208_12930
