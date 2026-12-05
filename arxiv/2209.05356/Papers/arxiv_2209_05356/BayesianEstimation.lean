module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiwei Liu, Yuxuan Zhang, "The E-Bayesian
   Estimation and its E-MSE of Lomax distribution under different loss functions",
   arXiv:2209.05356 (v1), https://arxiv.org/abs/2209.05356. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05356.Lomax
public import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Bayesian Estimation of the Lomax Shape Parameter

This module formalizes Section 2 and Equation (3.1) of Kaiwei Liu and Yuxuan Zhang,
*The E-Bayesian Estimation and its E-MSE of Lomax distribution under different loss functions*
(`arXiv:2209.05356v1`). It defines the squared error loss (SEL), K-loss (KL), and entropy loss
(EL) functions, proves their general Bayes-risk minimization characterizations, computes the
normalized conjugate Gamma posterior density for a Lomax sample, derives the closed-form Bayes
estimators under SEL, KL, and EL, and proves the derivative formula and strict decreasing
monotonicity of the Gamma prior density for $0 < a < 1$.

## Main declarations

* `Papers.arxiv_2209_05356.squaredErrorLoss`, `kLoss`, `entropyLoss`: the three loss functions
  $L_1(\alpha, \delta) = (\alpha - \delta)^2$,
  $L_2(\alpha, \delta) = (\sqrt{\alpha/\delta} - \sqrt{\delta/\alpha})^2$, and
  $L_3(\alpha, \delta) = \delta/\alpha - \ln(\delta/\alpha) - 1$.
* `Papers.arxiv_2209_05356.integral_squaredErrorLoss_ge`, `integral_kLoss_ge`,
  `integral_entropyLoss_ge`: Bayes-risk minimizer characterizations (Section 2, items 1–3).
* `Papers.arxiv_2209_05356.lomaxGammaPosteriorPDF_eq`: normalized posterior density identity
  showing the posterior under $\mathrm{Gamma}(a, b)$ prior is $\mathrm{Gamma}(a + n, b + T)$.
* `Papers.arxiv_2209_05356.bayesEstSEL`, `bayesEstKL`, `bayesEstEL`: closed-form Bayes
  estimators $(a+n)/(b+T)$, $\sqrt{(a+n)(a+n-1)}/(b+T)$, and $(a+n-1)/(b+T)$.
* `Papers.arxiv_2209_05356.hasDerivAt_gammaPDFReal` and `strictAntiOn_gammaPDFReal`: prior
  derivative formula (Eq. 3.1) and decreasing property for $0 < a < 1$ and $b > 0$.

## Source correspondence

* `EBLS.tex`: Section 2 (items 1–3, Eqs. 2.1–2.5) and Eq. (3.1).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace Papers.arxiv_2209_05356

/-- Squared error loss (SEL) function $L_1(\alpha, \delta) = (\alpha - \delta)^2$. -/
@[expose] def squaredErrorLoss (α delta : ℝ) : ℝ :=
  (α - delta) ^ 2

/-- Untagged unfolding lemma for `squaredErrorLoss`. -/
theorem squaredErrorLoss_def (α delta : ℝ) :
    squaredErrorLoss α delta = (α - delta) ^ 2 :=
  rfl

/-- K-loss (KL) function $L_2(\alpha, \delta) = (\sqrt{\alpha / \delta} - \sqrt{\delta / \alpha})^2$
for positive parameters and estimates. -/
@[expose] def kLoss (α delta : ℝ) : ℝ :=
  (Real.sqrt (α / delta) - Real.sqrt (delta / α)) ^ 2

/-- Untagged unfolding lemma for `kLoss`. -/
theorem kLoss_def (α delta : ℝ) :
    kLoss α delta = (Real.sqrt (α / delta) - Real.sqrt (delta / α)) ^ 2 :=
  rfl

/-- Algebraic expansion $L_2(\alpha, \delta) = \alpha / \delta + \delta / \alpha - 2$ for
$\alpha > 0$ and $\delta > 0$. -/
theorem kLoss_eq_add_sub_two {α delta : ℝ} (hα : 0 < α) (hdelta : 0 < delta) :
    kLoss α delta = α / delta + delta / α - 2 := by
  rw [kLoss_def]
  have h1 : 0 ≤ α / delta := div_nonneg hα.le hdelta.le
  have h2 : 0 ≤ delta / α := div_nonneg hdelta.le hα.le
  have hprod : Real.sqrt (α / delta) * Real.sqrt (delta / α) = 1 := by
    rw [← Real.sqrt_mul h1, div_mul_div_cancel₀ hdelta.ne', div_self hα.ne', Real.sqrt_one]
  calc
    (Real.sqrt (α / delta) - Real.sqrt (delta / α)) ^ 2
        = Real.sqrt (α / delta) ^ 2 -
            2 * (Real.sqrt (α / delta) * Real.sqrt (delta / α)) +
            Real.sqrt (delta / α) ^ 2 := by ring
    _ = α / delta + delta / α - 2 := by
          rw [Real.sq_sqrt h1, Real.sq_sqrt h2, hprod]
          ring

/-- Entropy loss (EL) function $L_3(\alpha, \delta) = \delta / \alpha - \ln(\delta / \alpha) - 1$
for positive parameters and estimates. -/
@[expose] def entropyLoss (α delta : ℝ) : ℝ :=
  delta / α - Real.log (delta / α) - 1

/-- Untagged unfolding lemma for `entropyLoss`. -/
theorem entropyLoss_def (α delta : ℝ) :
    entropyLoss α delta = delta / α - Real.log (delta / α) - 1 :=
  rfl

/-- Bayes optimality under SEL: for any probability measure `μ` with square-integrable identity,
the posterior mean `∫ α, α ∂μ` minimizes expected squared error loss. -/
theorem integral_squaredErrorLoss_ge (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmem : MemLp id 2 μ) (delta : ℝ) :
    ∫ α, squaredErrorLoss α (∫ t, t ∂μ) ∂μ ≤ ∫ α, squaredErrorLoss α delta ∂μ := by
  set m : ℝ := ∫ t, t ∂μ
  have hint_id : Integrable (fun α : ℝ ↦ α) μ := hmem.integrable one_le_two
  have hint_sq : Integrable (fun α : ℝ ↦ α ^ 2) μ :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mp hmem
  have hint_m : Integrable (fun α : ℝ ↦ squaredErrorLoss α m) μ := by
    have heq : (fun α : ℝ ↦ squaredErrorLoss α m) =
        fun α : ℝ ↦ α ^ 2 - 2 * m * α + m ^ 2 := by
      ext α
      rw [squaredErrorLoss_def]
      ring
    rw [heq]
    exact (hint_sq.sub (hint_id.const_mul (2 * m))).add (integrable_const (m ^ 2))
  have hint_d : Integrable (fun α : ℝ ↦ squaredErrorLoss α delta) μ := by
    have heq : (fun α : ℝ ↦ squaredErrorLoss α delta) =
        fun α : ℝ ↦ α ^ 2 - 2 * delta * α + delta ^ 2 := by
      ext α
      rw [squaredErrorLoss_def]
      ring
    rw [heq]
    exact (hint_sq.sub (hint_id.const_mul (2 * delta))).add (integrable_const (delta ^ 2))
  have hdiff_int : Integrable (fun α : ℝ ↦ 2 * (m - delta) * (α - m) + (m - delta) ^ 2) μ :=
    ((hint_id.sub (integrable_const m)).const_mul (2 * (m - delta))).add
      (integrable_const ((m - delta) ^ 2))
  have hpoint : ∀ α : ℝ,
      squaredErrorLoss α delta =
        squaredErrorLoss α m + (2 * (m - delta) * (α - m) + (m - delta) ^ 2) := by
    intro α
    simp only [squaredErrorLoss_def]
    ring
  have hdecomp : ∫ α, squaredErrorLoss α delta ∂μ =
      (∫ α, squaredErrorLoss α m ∂μ) +
        ∫ α, (2 * (m - delta) * (α - m) + (m - delta) ^ 2) ∂μ := by
    simp_rw [hpoint]
    exact integral_add hint_m hdiff_int
  have hcross : ∫ α, (2 * (m - delta) * (α - m) + (m - delta) ^ 2) ∂μ = (m - delta) ^ 2 := by
    have hlin : Integrable (fun α : ℝ ↦ 2 * (m - delta) * (α - m)) μ :=
      (hint_id.sub (integrable_const m)).const_mul (2 * (m - delta))
    rw [integral_add hlin (integrable_const ((m - delta) ^ 2)), integral_const_mul,
      integral_sub hint_id (integrable_const m), integral_const]
    simp [m]
  linarith [sq_nonneg (m - delta)]

/-- Bayes optimality under K-loss: for any probability measure `μ` supported on `(0, ∞)` with
finite positive moments `E[α]` and `E[α⁻¹]`, `√(E[α] / E[α⁻¹])` minimizes expected K-loss over
`delta > 0`. -/
theorem integral_kLoss_ge (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ α ∂μ, 0 < α)
    (hint1 : Integrable (fun α : ℝ ↦ α) μ)
    (hint_inv : Integrable (fun α : ℝ ↦ α⁻¹) μ)
    (hm1 : 0 < ∫ α, α ∂μ)
    (hminv : 0 < ∫ α, α⁻¹ ∂μ)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∫ α, kLoss α (Real.sqrt ((∫ t, t ∂μ) / (∫ t, t⁻¹ ∂μ))) ∂μ ≤
      ∫ α, kLoss α delta ∂μ := by
  set A : ℝ := ∫ t, t ∂μ
  set B : ℝ := ∫ t, t⁻¹ ∂μ
  set d0 : ℝ := Real.sqrt (A / B)
  have hd0 : 0 < d0 := Real.sqrt_pos.mpr (div_pos hm1 hminv)
  have heval : ∀ {d : ℝ}, 0 < d → ∫ α, kLoss α d ∂μ = A / d + d * B - 2 := by
    intro d hd
    have hae : (fun α : ℝ ↦ kLoss α d) =ᵐ[μ] fun α : ℝ ↦ α * d⁻¹ + d * α⁻¹ - 2 := by
      filter_upwards [hpos] with α hα
      rw [kLoss_eq_add_sub_two hα hd, div_eq_mul_inv, div_eq_mul_inv]
    rw [integral_congr_ae hae]
    have hint_sum : Integrable (fun α : ℝ ↦ α * d⁻¹ + d * α⁻¹) μ :=
      (hint1.mul_const d⁻¹).add (hint_inv.const_mul d)
    rw [integral_sub hint_sum (integrable_const (2 : ℝ)),
      integral_add (hint1.mul_const d⁻¹) (hint_inv.const_mul d),
      integral_mul_const, integral_const_mul, integral_const]
    simp [A, B, div_eq_mul_inv]
  rw [heval hd0, heval hdelta]
  have hd0_sq : d0 ^ 2 = A / B := Real.sq_sqrt (div_nonneg hm1.le hminv.le)
  have hA : A = B * d0 ^ 2 := by
    rw [hd0_sq]
    field_simp [hminv.ne']
  have hsq_nonneg : 0 ≤ B * (delta - d0) ^ 2 / delta :=
    div_nonneg (mul_nonneg hminv.le (sq_nonneg _)) hdelta.le
  have hdiff : (A / delta + delta * B - 2) - (A / d0 + d0 * B - 2) =
      B * (delta - d0) ^ 2 / delta := by
    rw [hA]
    field_simp [hdelta.ne', hd0.ne']
    ring
  linarith

/-- Bayes optimality under entropy loss: for any probability measure `μ` supported on `(0, ∞)` with
integrable `α⁻¹` and `ln α` and positive `E[α⁻¹]`, `[E(α⁻¹)]⁻¹` minimizes expected entropy loss
over `delta > 0`. -/
theorem integral_entropyLoss_ge (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ α ∂μ, 0 < α)
    (hint_inv : Integrable (fun α : ℝ ↦ α⁻¹) μ)
    (hint_log : Integrable (fun α : ℝ ↦ Real.log α) μ)
    (hminv : 0 < ∫ α, α⁻¹ ∂μ)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∫ α, entropyLoss α (∫ t, t⁻¹ ∂μ)⁻¹ ∂μ ≤ ∫ α, entropyLoss α delta ∂μ := by
  set B : ℝ := ∫ t, t⁻¹ ∂μ
  set d0 : ℝ := B⁻¹
  have hd0 : 0 < d0 := inv_pos.mpr hminv
  have heval : ∀ {d : ℝ}, 0 < d →
      ∫ α, entropyLoss α d ∂μ = d * B - Real.log d + (∫ α, Real.log α ∂μ) - 1 := by
    intro d hd
    have hae : (fun α : ℝ ↦ entropyLoss α d) =ᵐ[μ]
        fun α : ℝ ↦ d * α⁻¹ - Real.log d + Real.log α - 1 := by
      filter_upwards [hpos] with α hα
      rw [entropyLoss_def, div_eq_mul_inv, Real.log_mul hd.ne' (inv_ne_zero hα.ne'), Real.log_inv]
      ring
    rw [integral_congr_ae hae]
    have h0 : Integrable (fun α : ℝ ↦ d * α⁻¹ - Real.log d) μ :=
      (hint_inv.const_mul d).sub (integrable_const (Real.log d))
    have h1 : Integrable (fun α : ℝ ↦ d * α⁻¹ - Real.log d + Real.log α) μ :=
      h0.add hint_log
    rw [integral_sub h1 (integrable_const (1 : ℝ)), integral_add h0 hint_log,
      integral_sub (hint_inv.const_mul d) (integrable_const (Real.log d)),
      integral_const_mul, integral_const, integral_const]
    simp [B]
  rw [heval hd0, heval hdelta]
  have hlog_le : Real.log (delta / d0) ≤ delta / d0 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hdelta hd0)
  rw [Real.log_div hdelta.ne' hd0.ne'] at hlog_le
  have hB : B = d0⁻¹ := (inv_inv B).symm
  have hlin : delta / d0 - 1 = delta * B - d0 * B := by
    rw [hB]
    field_simp [hd0.ne']
  linarith

/-- Normalized posterior density identity (Eq. 2.2): combining the Lomax likelihood
$L(x \mid \alpha)$ with a $\mathrm{Gamma}(a, b)$ prior yields the $\mathrm{Gamma}(a + n, b + T)$
posterior density on $(0, \infty)$. -/
theorem lomaxGammaPosteriorPDF_eq {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {lam a b α : ℝ} (hlam : 0 < lam) (ha : 0 < a) (hb : 0 < b)
    (hα : 0 < α) :
    lomaxLikelihood x lam α * gammaPDFReal a b α /
      (∫ t in Ioi (0 : ℝ), lomaxLikelihood x lam t * gammaPDFReal a b t) =
      gammaPDFReal (a + n) (b + lomaxStat x lam) α := by
  set T : ℝ := lomaxStat x lam
  have hT : 0 < T := lomaxStat_pos hn hx hlam
  set C : ℝ := (1 / lam) ^ n * (∏ i : Fin n, (1 + x i / lam)⁻¹) * (b ^ a / Real.Gamma a)
  have hC_pos : 0 < C := by
    have h1 : 0 < (1 / lam) ^ n := pow_pos (one_div_pos.mpr hlam) n
    have h2 : 0 < ∏ i : Fin n, (1 + x i / lam)⁻¹ := by
      refine Finset.prod_pos fun i _ ↦ ?_
      have hxi : 0 < x i := hx i
      positivity
    have h3 : 0 < b ^ a / Real.Gamma a := div_pos (rpow_pos_of_pos hb a) (Real.Gamma_pos_of_pos ha)
    exact mul_pos (mul_pos h1 h2) h3
  have hprod : ∀ {t : ℝ}, 0 < t →
      lomaxLikelihood x lam t * gammaPDFReal a b t =
        C * (t ^ ((a + n) - 1) * Real.exp (-((b + T) * t))) := by
    intro t ht
    rw [lomaxLikelihood_eq hx hlam t, TauCeti.Probability.gammaPDFReal_of_nonneg ht.le]
    have hpow : (t / lam) ^ n * t ^ (a - 1) = (1 / lam) ^ n * t ^ ((a + n) - 1) := by
      rw [div_pow, one_div, inv_pow, ← rpow_natCast t n, div_eq_mul_inv,
        mul_comm (t ^ (n : ℝ)), mul_assoc, ← rpow_add ht]
      ring_nf
    have hexp : Real.exp (-t * T) * Real.exp (-(b * t)) = Real.exp (-((b + T) * t)) := by
      rw [← Real.exp_add]
      ring_nf
    calc
      (t / lam) ^ n * Real.exp (-t * T) * (∏ i : Fin n, (1 + x i / lam)⁻¹) *
          (b ^ a / Real.Gamma a * t ^ (a - 1) * Real.exp (-(b * t)))
          = ((1 / lam) ^ n * (∏ i : Fin n, (1 + x i / lam)⁻¹) * (b ^ a / Real.Gamma a)) *
              (((t / lam) ^ n * t ^ (a - 1)) * (Real.exp (-t * T) * Real.exp (-(b * t))) /
                (1 / lam) ^ n) := by
              field_simp [hlam.ne']
      _ = C * (t ^ ((a + n) - 1) * Real.exp (-((b + T) * t))) := by
            rw [hpow, hexp]
            have hlam_pow : (1 / lam) ^ n ≠ 0 := pow_ne_zero n (one_div_ne_zero hlam.ne')
            dsimp [C]
            field_simp [hlam_pow]
  have hint_eq : (∫ t in Ioi (0 : ℝ), lomaxLikelihood x lam t * gammaPDFReal a b t) =
      C * ((1 / (b + T)) ^ (a + n) * Real.Gamma (a + n)) := by
    have hae : EqOn (fun t : ℝ ↦ lomaxLikelihood x lam t * gammaPDFReal a b t)
        (fun t : ℝ ↦ C * (t ^ ((a + n) - 1) * Real.exp (-((b + T) * t)))) (Ioi 0) :=
      fun t ht ↦ hprod ht
    rw [setIntegral_congr_fun measurableSet_Ioi hae, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) (by positivity)]
  rw [hprod hα, hint_eq, TauCeti.Probability.gammaPDFReal_of_nonneg hα.le]
  have han : 0 < a + n := by positivity
  have hbT : 0 < b + T := by positivity
  have hG : Real.Gamma (a + n) ≠ 0 := (Real.Gamma_pos_of_pos han).ne'
  rw [one_div, inv_rpow hbT.le, ← rpow_neg hbT.le]
  field_simp [hC_pos.ne', hG, (rpow_pos_of_pos hbT (a + n)).ne']
  rw [← rpow_add hbT]
  ring_nf
  rw [rpow_zero]

/-- Bayes estimator of $\alpha$ under squared error loss (Eq. 2.3):
$\hat{\alpha}_{B1}(a, b) = (a + n) / (b + T)$. -/
@[expose] def bayesEstSEL (a b : ℝ) (n : ℕ) (T : ℝ) : ℝ :=
  (a + n) / (b + T)

/-- Untagged unfolding lemma for `bayesEstSEL`. -/
theorem bayesEstSEL_def (a b : ℝ) (n : ℕ) (T : ℝ) :
    bayesEstSEL a b n T = (a + n) / (b + T) :=
  rfl

/-- Bayes estimator of $\alpha$ under K-loss (Eq. 2.4):
$\hat{\alpha}_{B2}(a, b) = \sqrt{(a + n)(a + n - 1)} / (b + T)$. -/
@[expose] def bayesEstKL (a b : ℝ) (n : ℕ) (T : ℝ) : ℝ :=
  Real.sqrt ((a + n) * (a + n - 1)) / (b + T)

/-- Untagged unfolding lemma for `bayesEstKL`. -/
theorem bayesEstKL_def (a b : ℝ) (n : ℕ) (T : ℝ) :
    bayesEstKL a b n T = Real.sqrt ((a + n) * (a + n - 1)) / (b + T) :=
  rfl

/-- Bayes estimator of $\alpha$ under entropy loss (Eq. 2.5):
$\hat{\alpha}_{B3}(a, b) = (a + n - 1) / (b + T)$. -/
@[expose] def bayesEstEL (a b : ℝ) (n : ℕ) (T : ℝ) : ℝ :=
  (a + n - 1) / (b + T)

/-- Untagged unfolding lemma for `bayesEstEL`. -/
theorem bayesEstEL_def (a b : ℝ) (n : ℕ) (T : ℝ) :
    bayesEstEL a b n T = (a + n - 1) / (b + T) :=
  rfl

/-- Posterior expectation $\mathbb{E}[\alpha \mid x] = (a + n) / (b + T)$ under
$\mathrm{Gamma}(a + n, b + T)$ (Eq. 2.3). -/
theorem integral_id_gammaPosterior_eq_bayesEstSEL {a b T : ℝ} {n : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) :
    ∫ α, α ∂gammaMeasure (a + n) (b + T) = bayesEstSEL a b n T := by
  rw [TauCeti.Probability.integral_id_gammaMeasure (by positivity) (by positivity),
    bayesEstSEL_def]

/-- Posterior inverse expectation $\mathbb{E}[\alpha^{-1} \mid x] = (b + T) / (a + n - 1)$ under
$\mathrm{Gamma}(a + n, b + T)$ for `0 < a`, `0 < b`, `1 ≤ n`, and `0 < T`. -/
theorem integral_inv_gammaPosterior_eq {a b T : ℝ} {n : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hn : 1 ≤ n) (hT : 0 < T) :
    ∫ α, α⁻¹ ∂gammaMeasure (a + n) (b + T) = (b + T) / (a + n - 1) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have han : 0 < a + n := by linarith
  have han1 : 0 < a + n - 1 := by linarith
  have hbT : 0 < b + T := by linarith
  have hae : (fun α : ℝ ↦ α⁻¹) = fun α : ℝ ↦ α ^ (-1 : ℝ) := by
    ext α
    rw [rpow_neg_one]
  rw [hae, TauCeti.Probability.integral_rpow_gammaMeasure han hbT (by linarith)]
  have hG : Real.Gamma (a + n) = (a + n - 1) * Real.Gamma (a + n - 1) := by
    have hsub : a + n - 1 + 1 = a + n := by ring
    conv_lhs => rw [← hsub, Real.Gamma_add_one han1.ne']
  rw [neg_neg, rpow_one, ← sub_eq_add_neg, hG]
  have hG1 : Real.Gamma (a + n - 1) ≠ 0 := (Real.Gamma_pos_of_pos han1).ne'
  field_simp [hG1, han1.ne']

/-- Posterior K-loss Bayes estimator identity
$\sqrt{\mathbb{E}[\alpha \mid x] / \mathbb{E}[\alpha^{-1} \mid x]} = \hat{\alpha}_{B2}(a, b)$
(Eq. 2.4). -/
theorem kl_ratio_gammaPosterior_eq_bayesEstKL {a b T : ℝ} {n : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hn : 1 ≤ n) (hT : 0 < T) :
    Real.sqrt ((∫ α, α ∂gammaMeasure (a + n) (b + T)) /
      (∫ α, α⁻¹ ∂gammaMeasure (a + n) (b + T))) = bayesEstKL a b n T := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have han1 : 0 < a + n - 1 := by linarith
  have hbT : 0 < b + T := by linarith
  rw [integral_id_gammaPosterior_eq_bayesEstSEL ha hb hT,
    integral_inv_gammaPosterior_eq ha hb hn hT, bayesEstSEL_def, bayesEstKL_def]
  have hdiv : (a + n) / (b + T) / ((b + T) / (a + n - 1)) =
      ((a + n) * (a + n - 1)) / (b + T) ^ 2 := by
    field_simp [hbT.ne', han1.ne']
  rw [hdiv, Real.sqrt_div (by positivity), Real.sqrt_sq hbT.le]

/-- Posterior entropy-loss Bayes estimator identity
$[\mathbb{E}(\alpha^{-1} \mid x)]^{-1} = \hat{\alpha}_{B3}(a, b)$ (Eq. 2.5). -/
theorem inv_integral_inv_gammaPosterior_eq_bayesEstEL {a b T : ℝ} {n : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hn : 1 ≤ n) (hT : 0 < T) :
    (∫ α, α⁻¹ ∂gammaMeasure (a + n) (b + T))⁻¹ = bayesEstEL a b n T := by
  rw [integral_inv_gammaPosterior_eq ha hb hn hT, bayesEstEL_def, inv_div]

/-- Derivative of the Gamma prior density with respect to $\alpha > 0$ (Eq. 3.1):
$\frac{d\pi(\alpha)}{d\alpha} =
\frac{b^a}{\Gamma(a)} \alpha^{a-2} e^{-b\alpha} (a - 1 - b\alpha)$. -/
theorem hasDerivAt_gammaPDFReal {a b α : ℝ} (hα : 0 < α) :
    HasDerivAt (gammaPDFReal a b)
      ((b ^ a / Real.Gamma a) * α ^ (a - 2) * Real.exp (-b * α) * (a - 1 - b * α)) α := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ (b ^ a / Real.Gamma a) * t ^ (a - 1))
      ((b ^ a / Real.Gamma a) * ((a - 1) * α ^ ((a - 1) - 1))) α :=
    ((Real.hasDerivAt_rpow_const (Or.inl hα.ne')).const_mul _)
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(b * t)))
      (Real.exp (-(b * α)) * (-b)) α := by
    simpa using ((hasDerivAt_id α).const_mul b).neg.exp
  have hmul := hd1.mul hd2
  have hcongr : (fun t : ℝ ↦ (b ^ a / Real.Gamma a) * t ^ (a - 1) * Real.exp (-(b * t))) =ᶠ[nhds α]
      gammaPDFReal a b := by
    filter_upwards [eventually_gt_nhds hα] with t ht
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg ht.le]
  refine (hmul.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
  have hexp : α ^ (a - 1) = α ^ (a - 2) * α := by
    have hsplit : a - 1 = (a - 2) + 1 := by ring
    rw [hsplit, rpow_add hα, rpow_one]
  have hsub : (a - 1) - 1 = a - 2 := by ring
  rw [hsub, hexp]
  ring_nf

/-- For $0 < a < 1$ and $b > 0$, the Gamma prior density $\pi(\alpha)$ is strictly decreasing
on $(0, \infty)$ (`EBLS.tex:238–248`). -/
theorem strictAntiOn_gammaPDFReal {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b) :
    StrictAntiOn (gammaPDFReal a b) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun α hα ↦ ?_) (fun α hα ↦ ?_)
  · exact (hasDerivAt_gammaPDFReal hα).continuousAt.continuousWithinAt
  · rw [interior_Ioi] at hα
    rw [(hasDerivAt_gammaPDFReal hα).deriv]
    have h1 : 0 < (b ^ a / Real.Gamma a) * α ^ (a - 2) * Real.exp (-b * α) := by
      have hp1 : 0 < b ^ a / Real.Gamma a :=
        div_pos (rpow_pos_of_pos hb a) (Real.Gamma_pos_of_pos ha0)
      have hp2 : 0 < α ^ (a - 2) := rpow_pos_of_pos hα _
      have hp3 : 0 < Real.exp (-b * α) := Real.exp_pos _
      exact mul_pos (mul_pos hp1 hp2) hp3
    have h2 : a - 1 - b * α < 0 := by
      have hba : 0 < b * α := mul_pos hb hα
      linarith
    exact mul_neg_of_pos_of_neg h1 h2

end Papers.arxiv_2209_05356
