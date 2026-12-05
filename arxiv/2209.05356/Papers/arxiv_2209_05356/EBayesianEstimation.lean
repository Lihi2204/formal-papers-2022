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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2209_05356.BayesianEstimation

/-!
# E-Bayesian Estimation and Expected Mean Squared Error (E-MSE)

This module formalizes Sections 3 and 4 of Kaiwei Liu and Yuxuan Zhang,
*The E-Bayesian Estimation and its E-MSE of Lomax distribution under different loss functions*
(`arXiv:2209.05356v1`). It defines the product-measure E-Bayesian expectation operator over the
hyperparameter domain $Q = (0, 1) \times (0, c)$ with uniform density $\pi(a, b) = 1/c$, proves
the Fubini reduction to iterated interval integrals, and derives the closed-form E-Bayesian
estimators $\hat{\alpha}_{EB1}, \hat{\alpha}_{EB2}, \hat{\alpha}_{EB3}$ and expected mean
squared errors $\mathrm{E\text{-}MSE}(\hat{\alpha}_{EB1})$,
$\mathrm{E\text{-}MSE}(\hat{\alpha}_{EB2})$, and $\mathrm{E\text{-}MSE}(\hat{\alpha}_{EB3})$
under squared error loss (SEL), K-loss (KL), and entropy loss (EL).

## Main declarations

* `Papers.arxiv_2209_05356.eBayesExpectation` and `eBayesExpectation_eq_iterated`: E-Bayesian
  expectation $\iint_Q g(a, b) (1/c)\,da\,db$ and Fubini reduction to
  $(1/c) \int_0^1 (\int_0^c g(a, b)\,db)\,da$.
* `Papers.arxiv_2209_05356.eBayesEstSEL`, `eBayesEstKL`, `eBayesEstEL`: closed-form E-Bayesian
  estimators under SEL, KL, and EL (Eqs. 3.5–3.10).
* `Papers.arxiv_2209_05356.posteriorMSE`, `posteriorMSE_bayesEstSEL`, `posteriorMSE_bayesEstKL`,
  `posteriorMSE_bayesEstEL`: posterior MSE formulas under SEL, KL, and EL (Eqs. 4.1, 4.4, 4.7,
  4.10).
* `Papers.arxiv_2209_05356.eMSE_SEL`, `eMSE_KL`, `eMSE_EL` and `eBayesExpectation_mseSEL`,
  `eBayesExpectation_mseKL`, `eBayesExpectation_mseEL`: closed-form E-MSE formulas under SEL, KL,
  and EL (Eqs. 4.2, 4.5–4.6, 4.8–4.9, 4.11–4.12).

## Source correspondence

* `EBLS.tex`: Equations (3.2)–(3.10) and (4.1)–(4.12).

## Formalization Notes

* Subsection 4.3 (`EBLS.tex:393, 398`) prints `E-MSE(\hat{\alpha}_{EB1})` and
  `E-MSE(\hat{\alpha}_{EB2})` as typographical slips for `E-MSE(\hat{\alpha}_{EB3})`, resolved in
  Equation (4.12) (`EBLS.tex:400`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set intervalIntegral
open scoped ENNReal BigOperators

namespace Papers.arxiv_2209_05356

/-- E-Bayesian expectation operator $\iint_Q g(a, b) \pi(a, b)\,da\,db$ over the hyperparameter
rectangle $Q = (0, 1) \times (0, c)$ with uniform density $\pi(a, b) = 1 / c$ (Eqs. 3.3–3.4). -/
@[expose] def eBayesExpectation (c : ℝ) (g : ℝ → ℝ → ℝ) : ℝ :=
  ∫ p : ℝ × ℝ in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) c, g p.1 p.2 * (1 / c)

/-- Untagged unfolding lemma for `eBayesExpectation`. -/
theorem eBayesExpectation_def (c : ℝ) (g : ℝ → ℝ → ℝ) :
    eBayesExpectation c g =
      ∫ p : ℝ × ℝ in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) c, g p.1 p.2 * (1 / c) :=
  rfl

/-- Fubini reduction of `eBayesExpectation` to iterated interval integrals
$(1 / c) \int_0^1 (\int_0^c g(a, b)\,db)\,da$ for continuous integrands on $[0, 1] \times [0, c]$
with $c > 0$. -/
theorem eBayesExpectation_eq_iterated {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) c)) :
    eBayesExpectation c g =
      (1 / c) * ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..c, g a b := by
  have hg_mul : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2 * (1 / c))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) c) :=
    hg.mul continuousOn_const
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ g p.1 p.2 * (1 / c))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) c) (volume.prod volume) :=
    (hg_mul.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [eBayesExpectation_def, Measure.volume_eq_prod, setIntegral_prod _ hint_prod]
  have hinner : ∀ a : ℝ, (∫ b in Ioo (0 : ℝ) c, g a b * (1 / c)) =
      (1 / c) * ∫ b in (0 : ℝ)..c, g a b := by
    intro a
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hc.le,
      intervalIntegral.integral_mul_const, mul_comm]
  simp_rw [hinner]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul]

private theorem integral_inv_add_const {T c : ℝ} (hT : 0 < T) (hc : 0 < c) :
    ∫ b in (0 : ℝ)..c, (b + T)⁻¹ = Real.log ((T + c) / T) := by
  have hderiv : ∀ b ∈ uIcc (0 : ℝ) c, HasDerivAt (fun t : ℝ ↦ Real.log (t + T)) (b + T)⁻¹ b := by
    intro b hb
    rw [uIcc_of_le hc.le] at hb
    have hbT : b + T ≠ 0 := by linarith [hb.1]
    simpa using ((hasDerivAt_id b).add_const T).log hbT
  have hint : IntervalIntegrable (fun b : ℝ ↦ (b + T)⁻¹) volume 0 c := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hc.le]
    refine ContinuousOn.inv₀ (continuous_id.add continuous_const).continuousOn fun b hb ↦ ?_
    linarith [hb.1]
  rw [integral_eq_sub_of_hasDerivAt hderiv hint, zero_add, add_comm c T,
    Real.log_div (by positivity) hT.ne']

private theorem integral_sq_inv_add_const {T c : ℝ} (hT : 0 < T) (hc : 0 < c) :
    ∫ b in (0 : ℝ)..c, ((b + T) ^ 2)⁻¹ = c / (T * (T + c)) := by
  have hderiv : ∀ b ∈ uIcc (0 : ℝ) c, HasDerivAt (fun t : ℝ ↦ -(t + T)⁻¹) (((b + T) ^ 2)⁻¹) b := by
    intro b hb
    rw [uIcc_of_le hc.le] at hb
    have hbT : b + T ≠ 0 := by linarith [hb.1]
    refine (((hasDerivAt_id b).add_const T).inv hbT).neg.congr_deriv ?_
    dsimp
    field_simp [hbT]
  have hint : IntervalIntegrable (fun b : ℝ ↦ ((b + T) ^ 2)⁻¹) volume 0 c := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hc.le]
    refine ContinuousOn.inv₀ ((continuous_id.add continuous_const).pow 2).continuousOn fun b hb ↦ ?_
    have hbT : 0 < b + T := by linarith [hb.1]
    positivity
  rw [integral_eq_sub_of_hasDerivAt hderiv hint, zero_add, add_comm c T]
  field_simp [hT.ne', (add_pos hT hc).ne']
  ring

private theorem integral_add_const_zero_one (k : ℝ) :
    ∫ a in (0 : ℝ)..1, (a + k) = k + 1 / 2 := by
  have hderiv : ∀ a ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 + k * t) (a + k) a := by
    intro a _
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) ((2 * a ^ 1) / 2) a :=
      ((hasDerivAt_pow 2 a).div_const 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ k * t) (k * 1) a := (hasDerivAt_id a).const_mul k
    convert h1.add h2 using 1
    ring
  have hint : IntervalIntegrable (fun a : ℝ ↦ a + k) volume 0 1 :=
    (continuous_id.add continuous_const).intervalIntegrable 0 1
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- E-Bayesian estimator of $\alpha$ under squared error loss (Eq. 3.6):
$\hat{\alpha}_{EB1} = \frac{2n + 1}{2c} \ln\left(\frac{T + c}{T}\right)$. -/
@[expose] def eBayesEstSEL (n : ℕ) (T c : ℝ) : ℝ :=
  ((2 * (n : ℝ) + 1) / (2 * c)) * Real.log ((T + c) / T)

/-- Untagged unfolding lemma for `eBayesEstSEL`. -/
theorem eBayesEstSEL_def (n : ℕ) (T c : ℝ) :
    eBayesEstSEL n T c = ((2 * (n : ℝ) + 1) / (2 * c)) * Real.log ((T + c) / T) :=
  rfl

/-- E-Bayesian estimator of $\alpha$ under K-loss (Eq. 3.8):
$\hat{\alpha}_{EB2} = \frac{1}{c} \ln\left(\frac{T + c}{T}\right)
\int_0^1 \sqrt{(a+n)(a+n-1)}\,da$. -/
@[expose] def eBayesEstKL (n : ℕ) (T c : ℝ) : ℝ :=
  (1 / c) * Real.log ((T + c) / T) * ∫ a in (0 : ℝ)..1, Real.sqrt ((a + n) * (a + n - 1))

/-- Untagged unfolding lemma for `eBayesEstKL`. -/
theorem eBayesEstKL_def (n : ℕ) (T c : ℝ) :
    eBayesEstKL n T c =
      (1 / c) * Real.log ((T + c) / T) * ∫ a in (0 : ℝ)..1, Real.sqrt ((a + n) * (a + n - 1)) :=
  rfl

/-- E-Bayesian estimator of $\alpha$ under entropy loss (Eq. 3.10):
$\hat{\alpha}_{EB3} = \frac{2n - 1}{2c} \ln\left(\frac{T + c}{T}\right)$. -/
@[expose] def eBayesEstEL (n : ℕ) (T c : ℝ) : ℝ :=
  ((2 * (n : ℝ) - 1) / (2 * c)) * Real.log ((T + c) / T)

/-- Untagged unfolding lemma for `eBayesEstEL`. -/
theorem eBayesEstEL_def (n : ℕ) (T c : ℝ) :
    eBayesEstEL n T c = ((2 * (n : ℝ) - 1) / (2 * c)) * Real.log ((T + c) / T) :=
  rfl

/-- Closed-form E-Bayesian estimation under SEL (Eqs. 3.5–3.6):
$\iint_Q \hat{\alpha}_{B1}(a, b) (1/c)\,da\,db = \hat{\alpha}_{EB1}$. -/
theorem eBayesExpectation_bayesEstSEL (n : ℕ) {T c : ℝ} (hT : 0 < T) (hc : 0 < c) :
    eBayesExpectation c (fun a b ↦ bayesEstSEL a b n T) = eBayesEstSEL n T c := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ bayesEstSEL p.1 p.2 n T)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) c) := by
    refine ContinuousOn.div ((continuous_fst.add continuous_const).continuousOn)
      ((continuous_snd.add continuous_const).continuousOn) fun p hp ↦ ?_
    linarith [hp.2.1]
  rw [eBayesExpectation_eq_iterated hc hcont, eBayesEstSEL_def]
  have hinner : ∀ a : ℝ, ∫ b in (0 : ℝ)..c, bayesEstSEL a b n T =
      (a + n) * Real.log ((T + c) / T) := by
    intro a
    have hfun : (fun b : ℝ ↦ bayesEstSEL a b n T) = fun b : ℝ ↦ (a + n) * (b + T)⁻¹ := by
      ext b
      rw [bayesEstSEL_def, div_eq_mul_inv]
    rw [hfun, intervalIntegral.integral_const_mul, integral_inv_add_const hT hc]
  simp_rw [hinner]
  rw [intervalIntegral.integral_mul_const, integral_add_const_zero_one (n : ℝ)]
  field_simp [hc.ne']

/-- Closed-form E-Bayesian estimation under K-loss (Eqs. 3.7–3.8):
$\iint_Q \hat{\alpha}_{B2}(a, b) (1/c)\,da\,db = \hat{\alpha}_{EB2}$. -/
theorem eBayesExpectation_bayesEstKL (n : ℕ) {T c : ℝ} (hT : 0 < T) (hc : 0 < c) :
    eBayesExpectation c (fun a b ↦ bayesEstKL a b n T) = eBayesEstKL n T c := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ bayesEstKL p.1 p.2 n T)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) c) := by
    refine ContinuousOn.div
      ((((continuous_fst.add continuous_const).mul
        ((continuous_fst.add continuous_const).sub continuous_const)).sqrt).continuousOn)
      ((continuous_snd.add continuous_const).continuousOn) fun p hp ↦ ?_
    linarith [hp.2.1]
  rw [eBayesExpectation_eq_iterated hc hcont, eBayesEstKL_def]
  have hinner : ∀ a : ℝ, ∫ b in (0 : ℝ)..c, bayesEstKL a b n T =
      Real.sqrt ((a + n) * (a + n - 1)) * Real.log ((T + c) / T) := by
    intro a
    have hfun : (fun b : ℝ ↦ bayesEstKL a b n T) =
        fun b : ℝ ↦ Real.sqrt ((a + n) * (a + n - 1)) * (b + T)⁻¹ := by
      ext b
      rw [bayesEstKL_def, div_eq_mul_inv]
    rw [hfun, intervalIntegral.integral_const_mul, integral_inv_add_const hT hc]
  simp_rw [hinner]
  rw [intervalIntegral.integral_mul_const]
  ring

/-- Closed-form E-Bayesian estimation under entropy loss (Eqs. 3.9–3.10):
$\iint_Q \hat{\alpha}_{B3}(a, b) (1/c)\,da\,db = \hat{\alpha}_{EB3}$. -/
theorem eBayesExpectation_bayesEstEL (n : ℕ) {T c : ℝ} (hT : 0 < T) (hc : 0 < c) :
    eBayesExpectation c (fun a b ↦ bayesEstEL a b n T) = eBayesEstEL n T c := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ bayesEstEL p.1 p.2 n T)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) c) := by
    refine ContinuousOn.div
      (((continuous_fst.add continuous_const).sub continuous_const).continuousOn)
      ((continuous_snd.add continuous_const).continuousOn) fun p hp ↦ ?_
    linarith [hp.2.1]
  rw [eBayesExpectation_eq_iterated hc hcont, eBayesEstEL_def]
  have hinner : ∀ a : ℝ, ∫ b in (0 : ℝ)..c, bayesEstEL a b n T =
      (a + ((n : ℝ) - 1)) * Real.log ((T + c) / T) := by
    intro a
    have hfun : (fun b : ℝ ↦ bayesEstEL a b n T) =
        fun b : ℝ ↦ (a + ((n : ℝ) - 1)) * (b + T)⁻¹ := by
      ext b
      rw [bayesEstEL_def, add_sub_assoc, div_eq_mul_inv]
    rw [hfun, intervalIntegral.integral_const_mul, integral_inv_add_const hT hc]
  simp_rw [hinner]
  rw [intervalIntegral.integral_mul_const, integral_add_const_zero_one ((n : ℝ) - 1)]
  field_simp [hc.ne']
  ring

/-- Posterior mean squared error $\mathrm{MSE}[\hat{\alpha}_B(a, b)] =
\mathbb{E}[(\alpha - \hat{\alpha}_B(a, b))^2 \mid x]$ under $\mathrm{Gamma}(a + n, b + T)$
(Eq. 4.1). -/
@[expose] def posteriorMSE (a b : ℝ) (n : ℕ) (T delta : ℝ) : ℝ :=
  ∫ α, (α - delta) ^ 2 ∂gammaMeasure (a + n) (b + T)

/-- Untagged unfolding lemma for `posteriorMSE`. -/
theorem posteriorMSE_def (a b : ℝ) (n : ℕ) (T delta : ℝ) :
    posteriorMSE a b n T delta = ∫ α, (α - delta) ^ 2 ∂gammaMeasure (a + n) (b + T) :=
  rfl

private theorem posteriorMSE_eq_quad {a b T : ℝ} {n : ℕ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T)
    (delta : ℝ) :
    posteriorMSE a b n T delta =
      (a + n) * (a + n + 1) / (b + T) ^ 2 - 2 * delta * ((a + n) / (b + T)) + delta ^ 2 := by
  have han : 0 < a + n := by positivity
  have hbT : 0 < b + T := by positivity
  have _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure han hbT
  have hint1 : Integrable (fun α : ℝ ↦ α) (gammaMeasure (a + n) (b + T)) :=
    (TauCeti.Probability.integrable_pow_gammaMeasure han hbT 1).congr
      (ae_of_all _ fun α ↦ pow_one α)
  have hint2 : Integrable (fun α : ℝ ↦ α ^ 2) (gammaMeasure (a + n) (b + T)) :=
    TauCeti.Probability.integrable_pow_gammaMeasure han hbT 2
  have hsub1 : Integrable (fun α : ℝ ↦ α ^ 2 - 2 * delta * α) (gammaMeasure (a + n) (b + T)) :=
    hint2.sub (hint1.const_mul (2 * delta))
  have hexp : (fun α : ℝ ↦ (α - delta) ^ 2) =
      fun α : ℝ ↦ α ^ 2 - 2 * delta * α + delta ^ 2 := by
    ext α
    ring
  rw [posteriorMSE_def, hexp, integral_add hsub1 (integrable_const (delta ^ 2)),
    integral_sub hint2 (hint1.const_mul (2 * delta)), MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const, TauCeti.Probability.integral_sq_gammaMeasure han hbT,
    TauCeti.Probability.integral_id_gammaMeasure han hbT]
  simp

/-- Posterior MSE of $\hat{\alpha}_{B1}(a, b)$ under SEL (Eq. 4.4):
$\mathrm{MSE}[\hat{\alpha}_{B1}(a, b)] = (n + a) / (T + b)^2$. -/
theorem posteriorMSE_bayesEstSEL {a b T : ℝ} {n : ℕ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) :
    posteriorMSE a b n T (bayesEstSEL a b n T) = (n + a) / (T + b) ^ 2 := by
  have hbT : b + T ≠ 0 := by linarith
  rw [posteriorMSE_eq_quad ha hb hT, bayesEstSEL_def]
  field_simp [hbT]
  ring

/-- Posterior MSE of $\hat{\alpha}_{B2}(a, b)$ under K-loss (Eq. 4.7):
$\mathrm{MSE}[\hat{\alpha}_{B2}(a, b)] =
2(n + a)[(n + a) - \sqrt{(a + n)(a + n - 1)}] / (b + T)^2$. -/
theorem posteriorMSE_bayesEstKL {a b T : ℝ} {n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 1 ≤ n)
    (hT : 0 < T) :
    posteriorMSE a b n T (bayesEstKL a b n T) =
      2 * (n + a) * ((n + a) - Real.sqrt ((a + n) * (a + n - 1))) / (b + T) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hprod_nonneg : 0 ≤ (a + n) * (a + n - 1) := by nlinarith
  have hsq : Real.sqrt ((a + n) * (a + n - 1)) ^ 2 = (a + n) * (a + n - 1) :=
    Real.sq_sqrt hprod_nonneg
  have hbT : b + T ≠ 0 := by linarith
  rw [posteriorMSE_eq_quad ha hb hT, bayesEstKL_def, div_pow, hsq]
  field_simp [hbT]
  ring

/-- Posterior MSE of $\hat{\alpha}_{B3}(a, b)$ under entropy loss (Eq. 4.10):
$\mathrm{MSE}[\hat{\alpha}_{B3}(a, b)] = (a + n + 1) / (b + T)^2$. -/
theorem posteriorMSE_bayesEstEL {a b T : ℝ} {n : ℕ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) :
    posteriorMSE a b n T (bayesEstEL a b n T) = (a + n + 1) / (b + T) ^ 2 := by
  have hbT : b + T ≠ 0 := by linarith
  rw [posteriorMSE_eq_quad ha hb hT, bayesEstEL_def]
  field_simp [hbT]
  ring

/-- E-MSE of $\hat{\alpha}_{EB1}$ under squared error loss (Eq. 4.6):
$\mathrm{E\text{-}MSE}(\hat{\alpha}_{EB1}) = (2n + 1) / (2T(T + c))$. -/
@[expose] def eMSE_SEL (n : ℕ) (T c : ℝ) : ℝ :=
  (2 * (n : ℝ) + 1) / (2 * T * (T + c))

/-- Untagged unfolding lemma for `eMSE_SEL`. -/
theorem eMSE_SEL_def (n : ℕ) (T c : ℝ) :
    eMSE_SEL n T c = (2 * (n : ℝ) + 1) / (2 * T * (T + c)) :=
  rfl

/-- E-MSE of $\hat{\alpha}_{EB2}$ under K-loss (Eq. 4.9):
$\mathrm{E\text{-}MSE}(\hat{\alpha}_{EB2}) =
\frac{2}{T(T + c)} \int_0^1 (n + a)[(n + a) - \sqrt{(a + n)(a + n - 1)}]\,da$. -/
@[expose] def eMSE_KL (n : ℕ) (T c : ℝ) : ℝ :=
  (2 / (T * (T + c))) *
    ∫ a in (0 : ℝ)..1, ((n : ℝ) + a) * (((n : ℝ) + a) - Real.sqrt ((a + n) * (a + n - 1)))

/-- Untagged unfolding lemma for `eMSE_KL`. -/
theorem eMSE_KL_def (n : ℕ) (T c : ℝ) :
    eMSE_KL n T c =
      (2 / (T * (T + c))) *
        ∫ a in (0 : ℝ)..1, ((n : ℝ) + a) * (((n : ℝ) + a) - Real.sqrt ((a + n) * (a + n - 1))) :=
  rfl

/-- E-MSE of $\hat{\alpha}_{EB3}$ under entropy loss (Eq. 4.12):
$\mathrm{E\text{-}MSE}(\hat{\alpha}_{EB3}) = (2n + 3) / (2T(T + c))$. -/
@[expose] def eMSE_EL (n : ℕ) (T c : ℝ) : ℝ :=
  (2 * (n : ℝ) + 3) / (2 * T * (T + c))

/-- Untagged unfolding lemma for `eMSE_EL`. -/
theorem eMSE_EL_def (n : ℕ) (T c : ℝ) :
    eMSE_EL n T c = (2 * (n : ℝ) + 3) / (2 * T * (T + c)) :=
  rfl

/-- Closed-form E-MSE under SEL (Eqs. 4.5–4.6):
$\iint_Q ((n + a) / (T + b)^2) (1/c)\,da\,db = \mathrm{E\text{-}MSE}(\hat{\alpha}_{EB1})$. -/
theorem eBayesExpectation_mseSEL (n : ℕ) {T c : ℝ} (hT : 0 < T) (hc : 0 < c) :
    eBayesExpectation c (fun a b ↦ ((n : ℝ) + a) / (T + b) ^ 2) = eMSE_SEL n T c := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ ((n : ℝ) + p.1) / (T + p.2) ^ 2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) c) := by
    refine ContinuousOn.div ((continuous_const.add continuous_fst).continuousOn)
      (((continuous_const.add continuous_snd).pow 2).continuousOn) fun p hp ↦ ?_
    have hTp : 0 < T + p.2 := by linarith [hp.2.1]
    positivity
  rw [eBayesExpectation_eq_iterated hc hcont, eMSE_SEL_def]
  have hinner : ∀ a : ℝ, ∫ b in (0 : ℝ)..c, ((n : ℝ) + a) / (T + b) ^ 2 =
      (a + n) * (c / (T * (T + c))) := by
    intro a
    have hfun : (fun b : ℝ ↦ ((n : ℝ) + a) / (T + b) ^ 2) =
        fun b : ℝ ↦ (a + n) * ((b + T) ^ 2)⁻¹ := by
      ext b
      rw [div_eq_mul_inv]
      ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_sq_inv_add_const hT hc]
  simp_rw [hinner]
  rw [intervalIntegral.integral_mul_const, integral_add_const_zero_one (n : ℝ)]
  field_simp [hc.ne', hT.ne', (add_pos hT hc).ne']

/-- Closed-form E-MSE under K-loss (Eqs. 4.8–4.9):
$\iint_Q (2(n + a)[(n + a) - \sqrt{(a+n)(a+n-1)}] / (b + T)^2) (1/c)\,da\,db =
\mathrm{E\text{-}MSE}(\hat{\alpha}_{EB2})$. -/
theorem eBayesExpectation_mseKL (n : ℕ) {T c : ℝ} (hT : 0 < T) (hc : 0 < c) :
    eBayesExpectation c (fun a b ↦
      2 * ((n : ℝ) + a) * (((n : ℝ) + a) - Real.sqrt ((a + n) * (a + n - 1))) / (b + T) ^ 2) =
      eMSE_KL n T c := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
      2 * ((n : ℝ) + p.1) * (((n : ℝ) + p.1) - Real.sqrt ((p.1 + n) * (p.1 + n - 1))) /
        (p.2 + T) ^ 2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) c) := by
    refine ContinuousOn.div ?_ (((continuous_snd.add continuous_const).pow 2).continuousOn)
      fun p hp ↦ ?_
    · fun_prop
    · have hpT : 0 < p.2 + T := by linarith [hp.2.1]
      positivity
  rw [eBayesExpectation_eq_iterated hc hcont, eMSE_KL_def]
  have hinner : ∀ a : ℝ,
      ∫ b in (0 : ℝ)..c,
        2 * ((n : ℝ) + a) * (((n : ℝ) + a) - Real.sqrt ((a + n) * (a + n - 1))) / (b + T) ^ 2 =
      (2 * ((n : ℝ) + a) * (((n : ℝ) + a) - Real.sqrt ((a + n) * (a + n - 1)))) *
        (c / (T * (T + c))) := by
    intro a
    have hfun : (fun b : ℝ ↦
        2 * ((n : ℝ) + a) * (((n : ℝ) + a) - Real.sqrt ((a + n) * (a + n - 1))) / (b + T) ^ 2) =
        fun b : ℝ ↦
          (2 * ((n : ℝ) + a) * (((n : ℝ) + a) - Real.sqrt ((a + n) * (a + n - 1)))) *
            ((b + T) ^ 2)⁻¹ := by
      ext b
      rw [div_eq_mul_inv]
    rw [hfun, intervalIntegral.integral_const_mul, integral_sq_inv_add_const hT hc]
  simp_rw [hinner]
  rw [intervalIntegral.integral_mul_const]
  have h2 : (∫ a in (0 : ℝ)..1,
      2 * ((n : ℝ) + a) * (((n : ℝ) + a) - Real.sqrt ((a + n) * (a + n - 1)))) =
      2 * ∫ a in (0 : ℝ)..1,
        ((n : ℝ) + a) * (((n : ℝ) + a) - Real.sqrt ((a + n) * (a + n - 1))) := by
    have hmul : (fun a : ℝ ↦
        2 * ((n : ℝ) + a) * (((n : ℝ) + a) - Real.sqrt ((a + n) * (a + n - 1)))) =
        fun a : ℝ ↦ 2 * (((n : ℝ) + a) * (((n : ℝ) + a) - Real.sqrt ((a + n) * (a + n - 1)))) := by
      ext a
      ring
    rw [hmul, intervalIntegral.integral_const_mul]
  rw [h2]
  field_simp [hc.ne', hT.ne', (add_pos hT hc).ne']

/-- Closed-form E-MSE under entropy loss (Eqs. 4.11–4.12):
$\iint_Q ((a + n + 1) / (b + T)^2) (1/c)\,da\,db = \mathrm{E\text{-}MSE}(\hat{\alpha}_{EB3})$. -/
theorem eBayesExpectation_mseEL (n : ℕ) {T c : ℝ} (hT : 0 < T) (hc : 0 < c) :
    eBayesExpectation c (fun a b ↦ (a + (n : ℝ) + 1) / (b + T) ^ 2) = eMSE_EL n T c := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 + (n : ℝ) + 1) / (p.2 + T) ^ 2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) c) := by
    refine ContinuousOn.div
      (((continuous_fst.add continuous_const).add continuous_const).continuousOn)
      (((continuous_snd.add continuous_const).pow 2).continuousOn) fun p hp ↦ ?_
    have hpT : 0 < p.2 + T := by linarith [hp.2.1]
    positivity
  rw [eBayesExpectation_eq_iterated hc hcont, eMSE_EL_def]
  have hinner : ∀ a : ℝ, ∫ b in (0 : ℝ)..c, (a + (n : ℝ) + 1) / (b + T) ^ 2 =
      (a + ((n : ℝ) + 1)) * (c / (T * (T + c))) := by
    intro a
    have hfun : (fun b : ℝ ↦ (a + (n : ℝ) + 1) / (b + T) ^ 2) =
        fun b : ℝ ↦ (a + ((n : ℝ) + 1)) * ((b + T) ^ 2)⁻¹ := by
      ext b
      rw [div_eq_mul_inv]
      ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_sq_inv_add_const hT hc]
  simp_rw [hinner]
  rw [intervalIntegral.integral_mul_const, integral_add_const_zero_one ((n : ℝ) + 1)]
  field_simp [hc.ne', hT.ne', (add_pos hT hc).ne']
  ring

end Papers.arxiv_2209_05356
