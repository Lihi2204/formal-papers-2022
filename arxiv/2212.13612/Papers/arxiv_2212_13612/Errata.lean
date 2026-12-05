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

public import Papers.arxiv_2212_13612.Defs
public import Papers.arxiv_2212_13612.MatrixPrelims

/-!
# Counterexamples for Verified Errata in `arXiv:2212.13612v1`

Provides explicit, machine-checked counterexamples on genuine compound-symmetric carriers under all
standing assumptions of `arXiv:2212.13612v1` for each mathematical error documented in
`README.md#formalization-notes`.

## Main declarations

* `erratum1_thm_cs_prec_prior_counterexample`: disproves the transposed posterior shape updates
  $\alpha_1 \mapsto \alpha_1 + n(d-1)/2$, $\alpha_2 \mapsto \alpha_2 + n/2$ in Theorem 1
  (`\label{thm:cs_prec_prior}`, `main.tex` lines 231--232).
* `erratum2_thm_distribution_cgamma_args_counterexample` and
  `erratum2_thm_distribution_mgf_interval_counterexample`: disprove the transposed
  $(\beta, \lambda)$ arguments of $C\Gamma$ (`main.tex` lines 1045, 1058) and the MGF upper
  endpoint $\beta_2 - \beta_1$ (`main.tex` line 1070) in Theorem 3.
* `erratum3_cond_cov_sec5_counterexample`, `erratum3_cond_cov_appD_counterexample`, and
  `erratum3_estep_second_moment_counterexample`: disprove the conditional covariance formulas for
  $\boldsymbol\Sigma_j^*$ (`main.tex` lines 549 and 1129) and the E-step second-moment formulas
  (`main.tex` lines 1139--1140) in Section 5 and Appendix D.
* `erratum4_mstep_denominator_counterexample`: disproves the $J - 1$ denominators in the M-step
  MLEs $\hat\sigma_1, \hat\sigma_2$ (`main.tex` lines 1146--1147).
* `erratum5_unknown_mean_var_reduction_counterexample`: disproves the inverse-gamma-to-gamma
  scaling and $(\beta_1, \beta_2)$ reduction formulas in the Appendix A proof of Theorem 5
  (`main.tex` lines 785--790).

## Source correspondence

* `main.tex` (`arXiv:2212.13612v1`): lines 231--232, 549,
  785--790, 1045, 1058, 1070, 1129, 1139--1140, and 1146--1147.
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2212_13612

/-! ### Erratum 1: Transposed Shape Updates in Theorem 1 (`thm:cs_prec_prior`) -/

/-- Counterexample at $d = 3$, $n = 2$, $(\alpha_1, \alpha_2) = (1, 1)$, and
$(\eta_1, \eta_2) = (3, 1) \in \mathcal{C}_3$: the paper's shape update in Theorem 1
(`main.tex` lines 231--232) produces $(\alpha_1^{\mathrm{paper}}, \alpha_2^{\mathrm{paper}}) =
(3, 2)$ instead of $(2, 3)$, changing the kernel monomial $(\eta_1 - \eta_2)^{\alpha_2 - 1}
(\eta_1 + (d - 1)\eta_2)^{\alpha_1 - 1}$ from $20$ to $50$. -/
theorem erratum1_thm_cs_prec_prior_counterexample :
    let d : ℕ := 3
    let n : ℕ := 2
    let α₁ : ℝ := 1
    let α₂ : ℝ := 1
    let η₁ : ℝ := 3
    let η₂ : ℝ := 1
    let α₁_paper : ℝ := α₁ + ((n * (d - 1) : ℕ) : ℝ) / 2
    let α₂_paper : ℝ := α₂ + (n : ℝ) / 2
    let α₁_true : ℝ := α₁ + (n : ℝ) / 2
    let α₂_true : ℝ := α₂ + ((n * (d - 1) : ℕ) : ℝ) / 2
    2 ≤ d ∧ 1 ≤ n ∧ 0 < α₁ ∧ 0 < α₂ ∧ (η₁, η₂) ∈ csCone d ∧
      (α₁_paper, α₂_paper) ≠ (α₁_true, α₂_true) ∧
      (η₁ - η₂) ^ (α₂_paper - 1) * (η₁ + ((d : ℝ) - 1) * η₂) ^ (α₁_paper - 1) ≠
        (η₁ - η₂) ^ (α₂_true - 1) * (η₁ + ((d : ℝ) - 1) * η₂) ^ (α₁_true - 1) := by
  dsimp only
  refine ⟨by decide, by decide, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [mem_csCone_iff]
    norm_num
  · intro h
    have h1 := congrArg Prod.fst h
    norm_num at h1
  · norm_num

/-! ### Erratum 2: Transposed `C\Gamma` Arguments and MGF Interval in Theorem 3 -/

/-- Counterexample at $d = 3$, $m = 2$, $\beta_1 = 3$, $\beta_2 = -2 \in (-\beta_1,
(d - 1)\beta_1)$: transposing the second and third parameters of $C\Gamma(\alpha, \beta, \lambda,
\delta)$ (`main.tex` lines 1045 and 1058) places $\beta_{\mathrm{paper}} = \frac{m + 2}{2} = 2 <
3 = \delta$, violating the convolved-gamma parameter condition $\delta < \beta$. -/
theorem erratum2_thm_distribution_cgamma_args_counterexample :
    let d : ℕ := 3
    let m : ℝ := 2
    let β₁ : ℝ := 3
    let β₂ : ℝ := -2
    let β_paper : ℝ := (m + 2) / 2
    let β_true : ℝ := β₁ - β₂ / ((d : ℝ) - 1)
    let δ_true : ℝ := -((d : ℝ) * β₂) / ((d : ℝ) - 1)
    2 ≤ d ∧ 0 < m ∧ 0 < β₁ ∧ -β₁ < β₂ ∧ β₂ < ((d : ℝ) - 1) * β₁ ∧
      β_paper ≤ δ_true ∧ δ_true < β_true := by
  dsimp only
  norm_num

/-- Counterexample at $d = 3$, $\beta_1 = 2$, $\beta_2 = 0 \in (-2, 4)$: the paper's MGF interval
$(\beta_2 - (d - 1)\beta_1, \beta_2 - \beta_1) = (-4, -2)$ (`main.tex` line 1070) excludes both
$t = 0$ and $t = 1$, even though $-\beta_1 < \beta_2 - t < (d - 1)\beta_1$ holds at both points. -/
theorem erratum2_thm_distribution_mgf_interval_counterexample :
    let d : ℕ := 3
    let β₁ : ℝ := 2
    let β₂ : ℝ := 0
    2 ≤ d ∧ 0 < β₁ ∧ -β₁ < β₂ ∧ β₂ < ((d : ℝ) - 1) * β₁ ∧
      (-β₁ < β₂ - 0 ∧ β₂ - 0 < ((d : ℝ) - 1) * β₁) ∧
      (0 : ℝ) ∉ Ioo (β₂ - ((d : ℝ) - 1) * β₁) (β₂ - β₁) ∧
      (-β₁ < β₂ - 1 ∧ β₂ - 1 < ((d : ℝ) - 1) * β₁) ∧
      (1 : ℝ) ∉ Ioo (β₂ - ((d : ℝ) - 1) * β₁) (β₂ - β₁) := by
  dsimp only
  simp only [mem_Ioo, not_and_or, not_lt]
  norm_num

/-! ### Erratum 3: Conditional Covariance $\boldsymbol\Sigma_j^*$ and E-Step Second Moments -/

/-- Counterexample at $d_{\max} = 3$, $d_j = 2$, $(\sigma_1, \sigma_2) = (2, 1) \in \mathcal{C}_3$:
the conditional covariance off-diagonal coefficient in Section 5 (`main.tex` line 549) evaluates
to $-1/3$, whereas the true Schur-complement off-diagonal coefficient is $+1/3$. -/
theorem erratum3_cond_cov_sec5_counterexample :
    let d_max : ℕ := 3
    let d_j : ℕ := 2
    let σ₁ : ℝ := 2
    let σ₂ : ℝ := 1
    let off_paper : ℝ :=
      σ₂ * ((σ₁ ^ 2 - 2 * σ₁ * σ₂ - σ₂ ^ 2 * ((d_j : ℝ) - 1)) /
        ((σ₁ - σ₂) * (σ₁ + ((d_j : ℝ) - 1) * σ₂)))
    let off_true : ℝ := σ₂ * (σ₁ - σ₂) / (σ₁ + ((d_j : ℝ) - 1) * σ₂)
    2 ≤ d_max ∧ 1 ≤ d_j ∧ d_j < d_max ∧ (σ₁, σ₂) ∈ csCone d_max ∧ off_paper ≠ off_true := by
  dsimp only
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · rw [mem_csCone_iff]
    norm_num
  · norm_num

/-- Counterexample at $d_{\max} = 3$, $d_j = 2$, $(\sigma_1^*, \sigma_2^*) = (3, 1) \in
\mathcal{C}_3$: Appendix D (`main.tex` line 1129) omits $(\sigma_1^* - \sigma_2^*)$ in the
off-diagonal entry of $\boldsymbol\Sigma_j^*$, yielding $1/4$ instead of $1/2$. -/
theorem erratum3_cond_cov_appD_counterexample :
    let d_max : ℕ := 3
    let d_j : ℕ := 2
    let σ₁ : ℝ := 3
    let σ₂ : ℝ := 1
    let off_paper : ℝ := σ₂ / (σ₁ + ((d_j : ℝ) - 1) * σ₂)
    let off_true : ℝ := σ₂ * (σ₁ - σ₂) / (σ₁ + ((d_j : ℝ) - 1) * σ₂)
    2 ≤ d_max ∧ 1 ≤ d_j ∧ d_j < d_max ∧ (σ₁, σ₂) ∈ csCone d_max ∧ off_paper ≠ off_true := by
  dsimp only
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · rw [mem_csCone_iff]
    norm_num
  · norm_num

/-- Counterexample at $d_{\max} = 3$, $d_j = 2$, $(\sigma_1^*, \sigma_2^*) = (3, 1) \in
\mathcal{C}_3$, $\mu^* = 0$: the E-step conditional second moment $(Y_j^2)^*$ in Appendix D
(`main.tex` line 1139) evaluates to $11/4$, whereas the true conditional variance is $5/2$. -/
theorem erratum3_estep_second_moment_counterexample :
    let d_max : ℕ := 3
    let d_j : ℕ := 2
    let σ₁ : ℝ := 3
    let σ₂ : ℝ := 1
    let var_paper : ℝ :=
      ((σ₁ - σ₂) ^ 2 + ((d_j : ℝ) * σ₁ + 1) * σ₂) / (σ₁ + ((d_j : ℝ) - 1) * σ₂)
    let var_true : ℝ := (σ₁ - σ₂) + σ₂ * (σ₁ - σ₂) / (σ₁ + ((d_j : ℝ) - 1) * σ₂)
    2 ≤ d_max ∧ 1 ≤ d_j ∧ d_j < d_max ∧ (σ₁, σ₂) ∈ csCone d_max ∧ var_paper ≠ var_true := by
  dsimp only
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · rw [mem_csCone_iff]
    norm_num
  · norm_num

/-! ### Erratum 4: $J - 1$ Denominators in Appendix D M-Step MLEs -/

/-- Counterexample at $J = 2$, $d_{\max} = 2$, $T_\mu^* = 0$,
$\mathrm{tr}(\mathbf{T}_{\boldsymbol\sigma}^*) = 4$,
$\mathbf{1}^\top \mathbf{T}_{\boldsymbol\sigma}^* \mathbf{1} = 6$: dividing by $J - 1$ instead of
$J$ (`main.tex` lines 1146--1147) produces $(\hat\sigma_1^{\mathrm{paper}},
\hat\sigma_2^{\mathrm{paper}}) = (2, 1)$ instead of the interior Gaussian MLE
$(1, 1/2) \in \mathcal{C}_2$. -/
theorem erratum4_mstep_denominator_counterexample :
    let J : ℕ := 2
    let d_max : ℕ := 2
    let trT : ℝ := 4
    let onesT : ℝ := 6
    let σ₁_paper : ℝ := trT / ((d_max : ℝ) * ((J : ℝ) - 1))
    let σ₂_paper : ℝ := (onesT - trT) / ((d_max : ℝ) * ((d_max : ℝ) - 1) * ((J : ℝ) - 1))
    let σ₁_true : ℝ := trT / ((d_max : ℝ) * (J : ℝ))
    let σ₂_true : ℝ := (onesT - trT) / ((d_max : ℝ) * ((d_max : ℝ) - 1) * (J : ℝ))
    2 ≤ J ∧ 2 ≤ d_max ∧
      (σ₁_true, σ₂_true) ∈ csCone d_max ∧
      (σ₁_paper, σ₂_paper) ≠ (σ₁_true, σ₂_true) := by
  dsimp only
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rw [mem_csCone_iff]
    norm_num
  · intro h
    have h1 := congrArg Prod.fst h
    exact absurd h1 (by norm_num)

/-! ### Erratum 5: Inverted Scaling and $(\beta_1, \beta_2)$ Formulas in Appendix A Proof -/

/-- Counterexample at $d = 2$, $(Z_1, Z_2) = (1, 1) \in \mathbb{R}_{>0}^2$,
$(\lambda_1, \lambda_2) = (1, 1)$: under $\boldsymbol\sigma = \mathbf{C}_2 \boldsymbol Z = (2, 0)$
and $\boldsymbol{\mathcal{H}} = \frac{1}{2}\boldsymbol\Sigma^{-1} = \frac{1}{4}\mathbf{I}_2$,
the true inverse-gamma-to-gamma transformation is $(Y_1, Y_2) = (1/8, 1/8)$ with
$(\beta_1, \beta_2) = (8, 0)$, whereas Appendix A (`main.tex` lines 785--790) gives
$(Y_1^{\mathrm{paper}}, Y_2^{\mathrm{paper}}) = (8, 8)$ and
$(\beta_1^{\mathrm{paper}}, \beta_2^{\mathrm{paper}}) = (1, 0)$. -/
theorem erratum5_unknown_mean_var_reduction_counterexample :
    let d : ℕ := 2
    let Z₁ : ℝ := 1
    let Z₂ : ℝ := 1
    let lam₁ : ℝ := 1
    let lam₂ : ℝ := 1
    let Y₁_paper : ℝ := 2 * (d : ℝ) ^ 2 * Z₁⁻¹
    let Y₂_paper : ℝ := 2 * (d : ℝ) ^ 2 / ((d : ℝ) - 1) ^ 2 * Z₂⁻¹
    let Y₁_true : ℝ := (1 / (2 * (d : ℝ) ^ 2)) * Z₁⁻¹
    let Y₂_true : ℝ := (((d : ℝ) - 1) ^ 2 / (2 * (d : ℝ) ^ 2)) * Z₂⁻¹
    let β₁_paper : ℝ :=
      ((2 * (d : ℝ) ^ 3 - ((d : ℝ) - 1)) * lam₁ + ((d : ℝ) - 1) ^ 3 * lam₂) / (2 * (d : ℝ) ^ 3)
    let β₂_paper : ℝ :=
      (((d : ℝ) - 1) * lam₁ - ((d : ℝ) - 1) ^ 3 * lam₂) / (2 * (d : ℝ) ^ 3)
    let β₁_true : ℝ := 2 * (d : ℝ) * lam₁ + 2 * (d : ℝ) / ((d : ℝ) - 1) * lam₂
    let β₂_true : ℝ :=
      2 * (d : ℝ) * ((d : ℝ) - 1) * lam₁ - 2 * (d : ℝ) / ((d : ℝ) - 1) * lam₂
    2 ≤ d ∧ 0 < Z₁ ∧ 0 < Z₂ ∧ 0 < lam₁ ∧ 0 < lam₂ ∧
      csLinTransInv d (csHalfPrecToCov d (csLinTrans d (Z₁, Z₂)).1 (csLinTrans d (Z₁, Z₂)).2) =
        (Y₁_true, Y₂_true) ∧
      (Y₁_paper, Y₂_paper) ≠ (Y₁_true, Y₂_true) ∧
      (β₁_paper, β₂_paper) ≠ (β₁_true, β₂_true) := by
  dsimp only
  refine ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · simp only [csLinTrans_apply, csHalfPrecToCov_apply, csLinTransInv_apply]
    ext <;> norm_num
  · intro h
    have h1 := congrArg Prod.fst h
    exact absurd h1 (by norm_num)
  · intro h
    have h1 := congrArg Prod.fst h
    exact absurd h1 (by norm_num)

end Papers.arxiv_2212_13612
