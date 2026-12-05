module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyadarshi Mukherjee, Constantinos Psomas,
   Ioannis Krikidis, "On the Level Crossing Rate of Fluid Antenna Systems", arXiv:2205.01711
   (v1), https://arxiv.org/abs/2205.01711. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01711.LevelCrossingRate
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

/-!
# Two-Port Fluid Antenna System Level Crossing Rate: Series Representation

Formalizes the two-port bivariate Rayleigh envelope PDF, the reduction of the two-port level
crossing rate to a single modified Bessel integral, the power-series expansion and termwise
integration into lower incomplete gamma functions `TauCeti.lowerIncompleteGamma`, and the resulting
closed-form infinite series for the two-port fluid antenna system LCR of Priyadarshi Mukherjee,
Constantinos Psomas, and Ioannis Krikidis, *On the Level Crossing Rate of Fluid Antenna Systems*
(`arXiv:2205.01711v1`).

## Main declarations

* `Papers.arxiv_2205_01711.fasTwoPortJointPDF`,
  `Papers.arxiv_2205_01711.fasTwoPortJointPDF_comm`,
  `Papers.arxiv_2205_01711.fasJointEnvelopePDF_two_eq_fasTwoPortJointPDF`: bivariate Rayleigh
  envelope PDF $p_{\lvert h_1\rvert, \lvert h_2\rvert}(x_1, x_2)$, exchange symmetry, and
  specialization from the $N$-port joint envelope PDF at $N = 2$.
* `Papers.arxiv_2205_01711.twoPortLCRFromClosedForm`,
  `Papers.arxiv_2205_01711.fasLevelCrossingRateClosedForm_two`,
  `Papers.arxiv_2205_01711.twoPortLCRFromClosedForm_eq_sum_integrals`,
  `Papers.arxiv_2205_01711.twoPortLCRFromClosedForm_eq_two_mul_integral`,
  `Papers.arxiv_2205_01711.twoPortLCRFromClosedForm_eq_besselI_integral`: specialization of the
  $N$-port closed form at $N = 2$ and reduction to a modified Bessel integral.
* `Papers.arxiv_2205_01711.integral_exp_neg_sq_div_mul_pow_odd`,
  `Papers.arxiv_2205_01711.besselI_integral_eq_integral_tsum`,
  `Papers.arxiv_2205_01711.besselI_integral_eq_tsum_integral`,
  `Papers.arxiv_2205_01711.besselI_integral_eq_half_tsum_lowerIncompleteGamma`: power-series
  expansion of $I_0$, sum-integral interchange, and reduction to `TauCeti.lowerIncompleteGamma`.
* `Papers.arxiv_2205_01711.twoPortFASLCRTerm`,
  `Papers.arxiv_2205_01711.twoPortFASLCRSeries`,
  `Papers.arxiv_2205_01711.summable_twoPortFASLCRTerm`,
  `Papers.arxiv_2205_01711.twoPortLCRFromClosedForm_eq_twoPortFASLCRSeries`,
  `Papers.arxiv_2205_01711.fasLevelCrossingRateClosedForm_two_eq_twoPortFASLCRSeries`,
  `Papers.arxiv_2205_01711.fasLevelCrossingRate_two_eq_twoPortFASLCRSeries`,
  `Papers.arxiv_2205_01711.fasLevelCrossingRate_two_spatialCorrelationVec_eq_series`,
  `Papers.arxiv_2205_01711.twoPortFASLCRSeries_zero_corr`: exact lower-incomplete-gamma series
  for the two-port LCR, instantiation on `spatialCorrelationVec 2 W`, and consistency at $\mu = 0$.

## Source correspondence

* `Draft_SPAWC22.tex` (`arXiv:2205.01711v1`):
  - Appendix C, Eq. (19),  (lines 261–265): `fasTwoPortJointPDF`,
    `fasTwoPortJointPDF_comm`, `fasJointEnvelopePDF_two_eq_fasTwoPortJointPDF`,
    `fasJointEnvelopePDF_spatialCorrelationVec_two`.
  - Appendix C, Eq. (20),  (lines 266–280): `twoPortLCRFromClosedForm`,
    `fasLevelCrossingRateClosedForm_two`, `twoPortLCRFromClosedForm_eq_sum_integrals`,
    `twoPortLCRFromClosedForm_eq_two_mul_integral`,
    `twoPortLCRFromClosedForm_eq_besselI_integral`.
  - Appendix C, Eq. (21),  (lines 285–292): `integral_exp_neg_sq_div_mul_pow_odd`,
    `hasSum_besselI_zero_integrand`, `besselI_integral_eq_integral_tsum`,
    `hasSum_integral_besselI_zero_series`, `besselI_integral_eq_tsum_integral`,
    `besselI_integral_eq_half_tsum_lowerIncompleteGamma`.
  - Section III, Corollary 3, , Eq. (10),  (lines 143–155):
    `twoPortFASLCRTerm`, `twoPortFASLCRSeries`, `summable_twoPortFASLCRTerm`,
    `twoPortLCRFromClosedForm_eq_twoPortFASLCRSeries`,
    `fasLevelCrossingRateClosedForm_two_eq_twoPortFASLCRSeries`,
    `fasLevelCrossingRate_two_eq_twoPortFASLCRSeries`,
    `fasLevelCrossingRate_two_spatialCorrelationVec_eq_series`,
    `twoPortFASLCRSeries_zero_corr`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology Interval

namespace Papers.arxiv_2205_01711

/-! ### Two-port bivariate Rayleigh envelope PDF -/

/-- The two-port bivariate Rayleigh joint envelope PDF
$$p_{\lvert h_1\rvert, \lvert h_2\rvert}(x_1, x_2) =
  \frac{4 x_1 x_2}{\sigma^4 (1 - \mu_2^2)}
  \exp\left(-\frac{x_1^2 + x_2^2}{\sigma^2 (1 - \mu_2^2)}\right)
  I_0\left(\frac{2 \mu_2 x_1 x_2}{\sigma^2 (1 - \mu_2^2)}\right).$$ -/
def fasTwoPortJointPDF (σ μ₂ x₁ x₂ : ℝ) : ℝ :=
  4 * x₁ * x₂ / (σ ^ 4 * (1 - μ₂ ^ 2)) *
    Real.exp (-(x₁ ^ 2 + x₂ ^ 2) / (σ ^ 2 * (1 - μ₂ ^ 2))) *
    Real.besselI 0 (2 * μ₂ * x₁ * x₂ / (σ ^ 2 * (1 - μ₂ ^ 2)))

/-- Unfolds `fasTwoPortJointPDF` to its defining expression. -/
theorem fasTwoPortJointPDF_def (σ μ₂ x₁ x₂ : ℝ) :
    fasTwoPortJointPDF σ μ₂ x₁ x₂ =
      4 * x₁ * x₂ / (σ ^ 4 * (1 - μ₂ ^ 2)) *
        Real.exp (-(x₁ ^ 2 + x₂ ^ 2) / (σ ^ 2 * (1 - μ₂ ^ 2))) *
        Real.besselI 0 (2 * μ₂ * x₁ * x₂ / (σ ^ 2 * (1 - μ₂ ^ 2))) := by rfl

/-- Exchange symmetry $p_{\lvert h_1\rvert, \lvert h_2\rvert}(x_1, x_2) =
p_{\lvert h_1\rvert, \lvert h_2\rvert}(x_2, x_1)$ of the two-port bivariate envelope PDF. -/
theorem fasTwoPortJointPDF_comm (σ μ₂ x₁ x₂ : ℝ) :
    fasTwoPortJointPDF σ μ₂ x₁ x₂ = fasTwoPortJointPDF σ μ₂ x₂ x₁ := by
  unfold fasTwoPortJointPDF
  rw [show 4 * x₁ * x₂ = 4 * x₂ * x₁ by ring, show -(x₁ ^ 2 + x₂ ^ 2) = -(x₂ ^ 2 + x₁ ^ 2) by ring,
    show 2 * μ₂ * x₁ * x₂ = 2 * μ₂ * x₂ * x₁ by ring]

@[simp]
theorem fasTwoPortJointPDF_zero_left (σ μ₂ x₂ : ℝ) :
    fasTwoPortJointPDF σ μ₂ 0 x₂ = 0 := by simp [fasTwoPortJointPDF]

@[simp]
theorem fasTwoPortJointPDF_zero_right (σ μ₂ x₁ : ℝ) :
    fasTwoPortJointPDF σ μ₂ x₁ 0 = 0 := by simp [fasTwoPortJointPDF]

/-- `fasTwoPortJointPDF` depends on $\mu_2$ only through $\lvert\mu_2\rvert$. -/
theorem fasTwoPortJointPDF_abs_corr (σ μ₂ x₁ x₂ : ℝ) :
    fasTwoPortJointPDF σ |μ₂| x₁ x₂ = fasTwoPortJointPDF σ μ₂ x₁ x₂ := by
  unfold fasTwoPortJointPDF
  rw [sq_abs]
  congr 1
  rcases abs_cases μ₂ with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, ← besselI_zero_neg]; congr 1; ring

/-- For $\sigma > 0$, $\mu_2^2 < 1$, and $x_1, x_2 \ge 0$, `fasTwoPortJointPDF` is nonnegative. -/
theorem fasTwoPortJointPDF_nonneg {σ μ₂ x₁ x₂ : ℝ}
    (hσ : 0 < σ) (hμ₂ : μ₂ ^ 2 < 1) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    0 ≤ fasTwoPortJointPDF σ μ₂ x₁ x₂ := by
  unfold fasTwoPortJointPDF
  have h1 : 0 < 1 - μ₂ ^ 2 := sub_pos.mpr hμ₂
  have hI := Real.besselI_zero_left_pos (2 * μ₂ * x₁ * x₂ / (σ ^ 2 * (1 - μ₂ ^ 2)))
  positivity

/-- Factorization of `fasTwoPortJointPDF σ μ₂ x₁ x₂` into the reference-port Rayleigh density at
$x_1$ and the conditional Rician density `fasPortConditionalPDF σ μ₂ x₁ x₂` at $x_2$. -/
theorem fasTwoPortJointPDF_eq_rayleigh_mul_conditional {σ μ₂ : ℝ} (hσ : σ ≠ 0)
    (hμ₂ : μ₂ ^ 2 ≠ 1) (x₁ x₂ : ℝ) :
    fasTwoPortJointPDF σ μ₂ x₁ x₂ =
      (2 * x₁ / σ ^ 2 * Real.exp (-x₁ ^ 2 / σ ^ 2)) *
        fasPortConditionalPDF σ μ₂ x₁ x₂ := by
  rw [fasTwoPortJointPDF_def, fasPortConditionalPDF_def]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have h1μ : 1 - μ₂ ^ 2 ≠ 0 := sub_ne_zero.mpr hμ₂.symm
  have hexp : Real.exp (-(x₁ ^ 2 + x₂ ^ 2) / (σ ^ 2 * (1 - μ₂ ^ 2))) =
      Real.exp (-x₁ ^ 2 / σ ^ 2) *
        Real.exp (-(x₂ ^ 2 + μ₂ ^ 2 * x₁ ^ 2) / (σ ^ 2 * (1 - μ₂ ^ 2))) := by
    rw [← Real.exp_add]; congr 1; field_simp [hσ2, h1μ]; ring
  rw [hexp]; field_simp [hσ, hσ2, h1μ]; ring

/-- Setting $N = 2$ in the $N$-port joint envelope PDF `fasJointEnvelopePDF` with $\mu_1 = 0$
yields the bivariate Rayleigh joint PDF `fasTwoPortJointPDF`. -/
theorem fasJointEnvelopePDF_two_eq_fasTwoPortJointPDF {σ : ℝ} (hσ : σ ≠ 0)
    {μ : Fin 2 → ℝ} (hμ₀ : μ 0 = 0) (hμ₁ : μ 1 ^ 2 ≠ 1) (x : Fin 2 → ℝ) :
    fasJointEnvelopePDF σ μ x = fasTwoPortJointPDF σ (μ 1) (x 0) (x 1) := by
  rw [fasJointEnvelopePDF_def, Fin.prod_univ_two, hμ₀, fasPortConditionalPDF_zero_corr,
    fasTwoPortJointPDF_eq_rayleigh_mul_conditional hσ hμ₁]

/-- Specialization of the two-port bivariate Rayleigh PDF to `spatialCorrelationVec 2 W`. -/
theorem fasJointEnvelopePDF_spatialCorrelationVec_two {σ W : ℝ} (hσ : σ ≠ 0)
    (hW : spatialCorrelation 2 W 1 ^ 2 ≠ 1) (x : Fin 2 → ℝ) :
    fasJointEnvelopePDF σ (spatialCorrelationVec 2 W) x =
      fasTwoPortJointPDF σ (spatialCorrelation 2 W 1) (x 0) (x 1) := by
  have h1 : spatialCorrelationVec 2 W (1 : Fin 2) = spatialCorrelation 2 W 1 := by
    simp [spatialCorrelationVec_def]
  rw [fasJointEnvelopePDF_two_eq_fasTwoPortJointPDF hσ (spatialCorrelationVec_zero W)
    (by rwa [h1]) x, h1]

/-! ### Reduction of the two-port LCR to a modified Bessel integral -/

/-- Symmetry of the two-port marginal integrals over $[0, x_{\mathrm{th}}]$. -/
theorem integral_fasTwoPortJointPDF_left_eq_right (σ μ xth : ℝ) :
    (∫ x₁ in (0 : ℝ)..xth, fasTwoPortJointPDF σ μ x₁ xth) =
      ∫ x₂ in (0 : ℝ)..xth, fasTwoPortJointPDF σ μ xth x₂ :=
  intervalIntegral.integral_congr fun u _ ↦ fasTwoPortJointPDF_comm σ μ u xth

/-- The two-port specialization of the closed-form LCR expression `fasLevelCrossingRateClosedForm`
prior to series expansion. -/
def twoPortLCRFromClosedForm (σ fD μ xth : ℝ) : ℝ :=
  √(2 * π) * xth * fD / σ *
    (Real.exp (-xth ^ 2 / σ ^ 2) *
      (1 - marcumQ1 (√(2 * μ ^ 2 / (σ ^ 2 * (1 - μ ^ 2))) * xth)
        (√(2 / (σ ^ 2 * (1 - μ ^ 2))) * xth)) +
    1 / (1 - μ ^ 2) * Real.exp (-xth ^ 2 / (σ ^ 2 * (1 - μ ^ 2))) *
      ∫ x₁ in (0 : ℝ)..xth,
        2 * x₁ / σ ^ 2 * Real.exp (-x₁ ^ 2 / (σ ^ 2 * (1 - μ ^ 2))) *
          Real.besselI 0 (2 * μ * xth * x₁ / (σ ^ 2 * (1 - μ ^ 2))))

/-- Unfolds `twoPortLCRFromClosedForm`. -/
theorem twoPortLCRFromClosedForm_def (σ fD μ xth : ℝ) :
    twoPortLCRFromClosedForm σ fD μ xth =
      √(2 * π) * xth * fD / σ *
        (Real.exp (-xth ^ 2 / σ ^ 2) *
          (1 - marcumQ1 (√(2 * μ ^ 2 / (σ ^ 2 * (1 - μ ^ 2))) * xth)
            (√(2 / (σ ^ 2 * (1 - μ ^ 2))) * xth)) +
        1 / (1 - μ ^ 2) * Real.exp (-xth ^ 2 / (σ ^ 2 * (1 - μ ^ 2))) *
          ∫ x₁ in (0 : ℝ)..xth,
            2 * x₁ / σ ^ 2 * Real.exp (-x₁ ^ 2 / (σ ^ 2 * (1 - μ ^ 2))) *
              Real.besselI 0 (2 * μ * xth * x₁ / (σ ^ 2 * (1 - μ ^ 2)))) := by rfl

/-- Specializing `fasLevelCrossingRateClosedForm` to $N = 2$ yields
`twoPortLCRFromClosedForm σ fD (μ 1) xth`. -/
theorem fasLevelCrossingRateClosedForm_two (σ fD : ℝ) (μ : Fin 2 → ℝ) (xth : ℝ) :
    fasLevelCrossingRateClosedForm (N := 2) σ fD μ xth =
      twoPortLCRFromClosedForm σ fD (μ 1) xth := by
  rw [fasLevelCrossingRateClosedForm_def, twoPortLCRFromClosedForm_def]
  have herase0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  rw [herase0, Finset.prod_singleton, Finset.sum_singleton]
  simp only [Finset.erase_singleton, Finset.prod_empty, mul_one]

private lemma sqrt_two_mul_pi_eq_two_mul_sqrt_pi_div_two :
    √(2 * π) = 2 * √(π / 2) := by
  have h2 : (2 : ℝ) = √(2 ^ 2) := (Real.sqrt_sq two_pos.le).symm
  calc √(2 * π) = √(2 ^ 2 * (π / 2)) := by congr 1; ring
    _ = 2 * √(π / 2) := by rw [Real.sqrt_mul (by positivity), ← h2]

/-- Expresses `twoPortLCRFromClosedForm` as the sum of the two marginal integrals of
`fasTwoPortJointPDF`. -/
theorem twoPortLCRFromClosedForm_eq_sum_integrals {σ fD μ xth : ℝ}
    (hσ : 0 < σ) (hμ : μ ^ 2 < 1) (hxth : 0 ≤ xth) :
    twoPortLCRFromClosedForm σ fD μ xth =
      √(π / 2) * σ * fD *
        ((∫ x₂ in (0 : ℝ)..xth, fasTwoPortJointPDF σ μ xth x₂) +
          (∫ x₁ in (0 : ℝ)..xth, fasTwoPortJointPDF σ μ x₁ xth)) := by
  unfold twoPortLCRFromClosedForm
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have h1μ_ne : 1 - μ ^ 2 ≠ 0 := (sub_pos.mpr hμ).ne'
  have h1 : (∫ x₂ in (0 : ℝ)..xth, fasTwoPortJointPDF σ μ xth x₂) =
      (2 * xth / σ ^ 2 * Real.exp (-xth ^ 2 / σ ^ 2)) *
        ∫ x₂ in (0 : ℝ)..xth, fasPortConditionalPDF σ μ xth x₂ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x₂ _ ↦
      fasTwoPortJointPDF_eq_rayleigh_mul_conditional hσ_ne hμ.ne xth x₂
  have h2 : (∫ x₁ in (0 : ℝ)..xth, fasTwoPortJointPDF σ μ x₁ xth) =
      (2 * xth / (σ ^ 2 * (1 - μ ^ 2)) * Real.exp (-xth ^ 2 / (σ ^ 2 * (1 - μ ^ 2)))) *
        ∫ x₁ in (0 : ℝ)..xth,
          2 * x₁ / σ ^ 2 * Real.exp (-x₁ ^ 2 / (σ ^ 2 * (1 - μ ^ 2))) *
            Real.besselI 0 (2 * μ * xth * x₁ / (σ ^ 2 * (1 - μ ^ 2))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x₁ _ ↦ ?_
    unfold fasTwoPortJointPDF
    have hexp : Real.exp (-(x₁ ^ 2 + xth ^ 2) / (σ ^ 2 * (1 - μ ^ 2))) =
        Real.exp (-xth ^ 2 / (σ ^ 2 * (1 - μ ^ 2))) *
          Real.exp (-x₁ ^ 2 / (σ ^ 2 * (1 - μ ^ 2))) := by rw [← Real.exp_add]; congr 1; ring
    rw [hexp, show 2 * μ * x₁ * xth = 2 * μ * xth * x₁ by ring]
    field_simp [hσ_ne, h1μ_ne]; ring
  rw [← integral_fasPortConditionalPDF_eq_one_sub_marcumQ1 hσ hμ hxth, h1, h2,
    sqrt_two_mul_pi_eq_two_mul_sqrt_pi_div_two]
  field_simp [hσ_ne, h1μ_ne]

/-- By exchange symmetry of `fasTwoPortJointPDF`, the two-port LCR simplifies to twice a single
marginal integral. -/
theorem twoPortLCRFromClosedForm_eq_two_mul_integral {σ fD μ xth : ℝ}
    (hσ : 0 < σ) (hμ : μ ^ 2 < 1) (hxth : 0 ≤ xth) :
    twoPortLCRFromClosedForm σ fD μ xth =
      √(2 * π) * σ * fD * ∫ x₂ in (0 : ℝ)..xth, fasTwoPortJointPDF σ μ xth x₂ := by
  rw [twoPortLCRFromClosedForm_eq_sum_integrals hσ hμ hxth,
    integral_fasTwoPortJointPDF_left_eq_right, sqrt_two_mul_pi_eq_two_mul_sqrt_pi_div_two]
  ring

/-- Pulling the $x_2$-independent factor out of the marginal integral gives the modified Bessel
integral representation of the two-port LCR. -/
theorem twoPortLCRFromClosedForm_eq_besselI_integral {σ fD μ xth : ℝ}
    (hσ : 0 < σ) (hμ : μ ^ 2 < 1) (hxth : 0 ≤ xth) :
    twoPortLCRFromClosedForm σ fD μ xth =
      4 * √(2 * π) * σ * fD * xth / (σ ^ 4 * (1 - μ ^ 2)) *
        Real.exp (-xth ^ 2 / (σ ^ 2 * (1 - μ ^ 2))) *
        ∫ x₂ in (0 : ℝ)..xth,
          x₂ * Real.exp (-x₂ ^ 2 / (σ ^ 2 * (1 - μ ^ 2))) *
            Real.besselI 0 (2 * μ * xth * x₂ / (σ ^ 2 * (1 - μ ^ 2))) := by
  rw [twoPortLCRFromClosedForm_eq_two_mul_integral hσ hμ hxth]
  have hpull :
      (∫ x₂ in (0 : ℝ)..xth, fasTwoPortJointPDF σ μ xth x₂) =
        (4 * xth / (σ ^ 4 * (1 - μ ^ 2)) *
          Real.exp (-xth ^ 2 / (σ ^ 2 * (1 - μ ^ 2)))) *
        ∫ x₂ in (0 : ℝ)..xth,
          x₂ * Real.exp (-x₂ ^ 2 / (σ ^ 2 * (1 - μ ^ 2))) *
            Real.besselI 0 (2 * μ * xth * x₂ / (σ ^ 2 * (1 - μ ^ 2))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x₂ _ ↦ ?_
    unfold fasTwoPortJointPDF
    have hexp : Real.exp (-(xth ^ 2 + x₂ ^ 2) / (σ ^ 2 * (1 - μ ^ 2))) =
        Real.exp (-xth ^ 2 / (σ ^ 2 * (1 - μ ^ 2))) *
          Real.exp (-x₂ ^ 2 / (σ ^ 2 * (1 - μ ^ 2))) := by rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [hpull]; ring

/-! ### Series expansion and lower incomplete gamma reduction -/

/-- Gaussian odd-monomial integral reduction to `TauCeti.lowerIncompleteGamma`: for $A > 0$,
$x_{\mathrm{th}} \ge 0$, and $k \in \mathbb{N}$,
$$\int_0^{x_{\mathrm{th}}} \exp(-x_2^2 / A) x_2^{2k + 1}\, dx_2 =
  \frac{1}{2} A^{k + 1} \gamma\left(k + 1, \frac{x_{\mathrm{th}}^2}{A}\right).$$ -/
theorem integral_exp_neg_sq_div_mul_pow_odd {A xth : ℝ} (hA : 0 < A) (hxth : 0 ≤ xth)
    (k : ℕ) :
    (∫ x₂ in (0 : ℝ)..xth, Real.exp (-x₂ ^ 2 / A) * x₂ ^ (2 * k + 1)) =
      (1 / 2 : ℝ) * A ^ (k + 1) *
        TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) (xth ^ 2 / A) := by
  let F : ℝ → ℝ := fun x ↦
    (1 / 2 : ℝ) * A ^ (k + 1) * TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) (x ^ 2 / A)
  let f : ℝ → ℝ := fun x ↦ Real.exp (-x ^ 2 / A) * x ^ (2 * k + 1)
  have hF_cont : Continuous F :=
    continuous_const.mul
      ((TauCeti.continuous_lowerIncompleteGamma ((k : ℝ) + 1)).comp (by fun_prop))
  have hf_cont : Continuous f := by fun_prop
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) xth, HasDerivAt F (f x) x := by
    intro x hx
    have hsq_pos : 0 < x ^ 2 / A := div_pos (sq_pos_of_pos hx.1) hA
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hinner : HasDerivAt (fun y : ℝ ↦ y ^ 2 / A) (2 * x / A) x := by
      convert (hasDerivAt_pow 2 x).div_const A using 1; ring
    have houter := TauCeti.hasDerivAt_lowerIncompleteGamma hk_pos hsq_pos
    refine ((houter.comp x hinner).const_mul ((1 / 2 : ℝ) * A ^ (k + 1))).congr_deriv ?_
    dsimp [f]
    rw [add_sub_cancel_right, Real.rpow_natCast, div_pow, ← pow_mul,
      show -x ^ 2 / A = -(x ^ 2 / A) by ring, pow_succ' x (2 * k)]
    field_simp [hA.ne']; ring
  have hF0 : F 0 = 0 := by
    dsimp [F]
    rw [zero_pow two_ne_zero, zero_div,
      TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right _ le_rfl, mul_zero]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxth hF_cont.continuousOn hderiv
    (hf_cont.intervalIntegrable 0 xth), hF0, sub_zero]

/-- Pointwise power-series expansion of the modified Bessel integrand. -/
theorem hasSum_besselI_zero_integrand (A μ xth x₂ : ℝ) :
    HasSum
      (fun k : ℕ ↦
        (1 / (k.factorial : ℝ) ^ 2) * (μ * xth / A) ^ (2 * k) *
          (Real.exp (-x₂ ^ 2 / A) * x₂ ^ (2 * k + 1)))
      (x₂ * Real.exp (-x₂ ^ 2 / A) * Real.besselI 0 (2 * μ * xth * x₂ / A)) := by
  have h := (Real.hasSum_besselI_natCast 0 (2 * μ * xth * x₂ / A)).mul_left
    (x₂ * Real.exp (-x₂ ^ 2 / A))
  simp only [Nat.cast_zero, add_zero] at h
  refine h.congr_fun fun k ↦ ?_
  rw [show 2 * μ * xth * x₂ / A / 2 = (μ * xth / A) * x₂ by ring, mul_pow, pow_succ' x₂ (2 * k)]
  ring

/-- Expanding $I_0$ in its power series inside the integral over $[0, x_{\mathrm{th}}]$. -/
theorem besselI_integral_eq_integral_tsum (σ μ xth : ℝ) :
    (∫ x₂ in (0 : ℝ)..xth,
      x₂ * Real.exp (-x₂ ^ 2 / (σ ^ 2 * (1 - μ ^ 2))) *
        Real.besselI 0 (2 * μ * xth * x₂ / (σ ^ 2 * (1 - μ ^ 2)))) =
    ∫ x₂ in (0 : ℝ)..xth,
      ∑' k : ℕ,
        (1 / (k.factorial : ℝ) ^ 2) * (μ * xth / (σ ^ 2 * (1 - μ ^ 2))) ^ (2 * k) *
          (Real.exp (-x₂ ^ 2 / (σ ^ 2 * (1 - μ ^ 2))) * x₂ ^ (2 * k + 1)) :=
  intervalIntegral.integral_congr fun x₂ _ ↦
    (hasSum_besselI_zero_integrand (σ ^ 2 * (1 - μ ^ 2)) μ xth x₂).tsum_eq.symm

/-- Termwise integration of the $I_0$ power series over $[0, x_{\mathrm{th}}]$ via dominated
convergence. -/
theorem hasSum_integral_besselI_zero_series {A : ℝ} (hA : 0 < A) (μ : ℝ)
    {xth : ℝ} (hxth : 0 ≤ xth) :
    HasSum
      (fun k : ℕ ↦
        (1 / (k.factorial : ℝ) ^ 2) * (μ * xth / A) ^ (2 * k) *
          ∫ x₂ in (0 : ℝ)..xth, Real.exp (-x₂ ^ 2 / A) * x₂ ^ (2 * k + 1))
      (∫ x₂ in (0 : ℝ)..xth,
        x₂ * Real.exp (-x₂ ^ 2 / A) * Real.besselI 0 (2 * μ * xth * x₂ / A)) := by
  simp_rw [← intervalIntegral.integral_const_mul]
  have hbound_hasSum :
      HasSum (fun k : ℕ ↦ (1 / (k.factorial : ℝ) ^ 2) * (μ * xth / A) ^ (2 * k) * xth ^ (2 * k + 1))
        (xth * Real.besselI 0 (2 * μ * xth * xth / A)) := by
    have h := (Real.hasSum_besselI_natCast 0 (2 * μ * xth * xth / A)).mul_left xth
    simp only [Nat.cast_zero, add_zero] at h
    refine h.congr_fun fun k ↦ ?_
    rw [show 2 * μ * xth * xth / A / 2 = (μ * xth / A) * xth by ring, mul_pow,
      pow_succ' xth (2 * k)]
    ring
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k _ ↦ (1 / (k.factorial : ℝ) ^ 2) * (μ * xth / A) ^ (2 * k) * xth ^ (2 * k + 1))
    (fun k ↦ by fun_prop) (fun k ↦ MeasureTheory.ae_of_all _ fun x₂ hx₂ ↦ ?_)
    (MeasureTheory.ae_of_all _ fun _ _ ↦ hbound_hasSum.summable)
    intervalIntegrable_const
    (MeasureTheory.ae_of_all _ fun x₂ _ ↦ hasSum_besselI_zero_integrand A μ xth x₂)
  rw [uIoc_of_le hxth] at hx₂
  have hx₂_nonneg : 0 ≤ x₂ := hx₂.1.le
  have h_even_nonneg : 0 ≤ (μ * xth / A) ^ (2 * k) := by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
  have hexp_le : Real.exp (-x₂ ^ 2 / A) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x₂)) hA.le)
  have hpow_le : x₂ ^ (2 * k + 1) ≤ xth ^ (2 * k + 1) :=
    pow_le_pow_left₀ hx₂_nonneg hx₂.2 (2 * k + 1)
  have hterm_nonneg :
      0 ≤ 1 / (k.factorial : ℝ) ^ 2 * (μ * xth / A) ^ (2 * k) *
        (Real.exp (-x₂ ^ 2 / A) * x₂ ^ (2 * k + 1)) := by positivity
  rw [Real.norm_of_nonneg hterm_nonneg]
  gcongr
  calc Real.exp (-x₂ ^ 2 / A) * x₂ ^ (2 * k + 1)
      ≤ 1 * xth ^ (2 * k + 1) := mul_le_mul hexp_le hpow_le (by positivity) zero_le_one
    _ = xth ^ (2 * k + 1) := one_mul _

/-- Interchanging the order of integration and infinite summation in the two-port modified Bessel
integral. -/
theorem besselI_integral_eq_tsum_integral {σ μ xth : ℝ}
    (hσ : 0 < σ) (hμ : μ ^ 2 < 1) (hxth : 0 ≤ xth) :
    (∫ x₂ in (0 : ℝ)..xth,
      x₂ * Real.exp (-x₂ ^ 2 / (σ ^ 2 * (1 - μ ^ 2))) *
        Real.besselI 0 (2 * μ * xth * x₂ / (σ ^ 2 * (1 - μ ^ 2)))) =
    ∑' k : ℕ,
      (1 / (k.factorial : ℝ) ^ 2) * (μ * xth / (σ ^ 2 * (1 - μ ^ 2))) ^ (2 * k) *
        ∫ x₂ in (0 : ℝ)..xth,
          Real.exp (-x₂ ^ 2 / (σ ^ 2 * (1 - μ ^ 2))) * x₂ ^ (2 * k + 1) := by
  have hA : 0 < σ ^ 2 * (1 - μ ^ 2) := mul_pos (sq_pos_of_pos hσ) (sub_pos.mpr hμ)
  exact (hasSum_integral_besselI_zero_series hA μ hxth).tsum_eq.symm

/-- The $k$-th series term of the two-port FAS level crossing rate expansion:
$$\frac{(\mu x_{\mathrm{th}})^{2k}}{(k!)^2 \left(\sigma^2 (1 - \mu^2)\right)^{k-1}}
  \gamma\left(k + 1, \frac{x_{\mathrm{th}}^2}{\sigma^2 (1 - \mu^2)}\right).$$ -/
def twoPortFASLCRTerm (σ μ xth : ℝ) (k : ℕ) : ℝ :=
  (μ * xth) ^ (2 * k) /
    ((k.factorial : ℝ) ^ 2 * (σ ^ 2 * (1 - μ ^ 2)) ^ ((k : ℤ) - 1)) *
    TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) (xth ^ 2 / (σ ^ 2 * (1 - μ ^ 2)))

/-- Unfolds `twoPortFASLCRTerm`. -/
theorem twoPortFASLCRTerm_def (σ μ xth : ℝ) (k : ℕ) :
    twoPortFASLCRTerm σ μ xth k =
      (μ * xth) ^ (2 * k) /
        ((k.factorial : ℝ) ^ 2 * (σ ^ 2 * (1 - μ ^ 2)) ^ ((k : ℤ) - 1)) *
        TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) (xth ^ 2 / (σ ^ 2 * (1 - μ ^ 2))) := by rfl

/-- For $\sigma > 0$ and $\mu^2 < 1$, every term `twoPortFASLCRTerm σ μ xth k` is nonnegative. -/
theorem twoPortFASLCRTerm_nonneg {σ μ : ℝ} (hσ : 0 < σ) (hμ : μ ^ 2 < 1) (xth : ℝ) (k : ℕ) :
    0 ≤ twoPortFASLCRTerm σ μ xth k := by
  unfold twoPortFASLCRTerm
  have hA : 0 < σ ^ 2 * (1 - μ ^ 2) := mul_pos (sq_pos_of_pos hσ) (sub_pos.mpr hμ)
  have hnum : 0 ≤ (μ * xth) ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
  have hgamma := TauCeti.lowerIncompleteGamma_nonneg ((k : ℝ) + 1) (xth ^ 2 / (σ ^ 2 * (1 - μ ^ 2)))
  positivity

/-- Algebraic identity connecting the $k$-th integrated Gaussian monomial term to
`twoPortFASLCRTerm`. -/
theorem integral_term_eq_half_twoPortFASLCRTerm {σ μ xth : ℝ}
    (hσ : 0 < σ) (hμ : μ ^ 2 < 1) (hxth : 0 ≤ xth) (k : ℕ) :
    (1 / (k.factorial : ℝ) ^ 2) * (μ * xth / (σ ^ 2 * (1 - μ ^ 2))) ^ (2 * k) *
      (∫ x₂ in (0 : ℝ)..xth,
        Real.exp (-x₂ ^ 2 / (σ ^ 2 * (1 - μ ^ 2))) * x₂ ^ (2 * k + 1)) =
    (1 / 2 : ℝ) * twoPortFASLCRTerm σ μ xth k := by
  set A : ℝ := σ ^ 2 * (1 - μ ^ 2)
  have hA : 0 < A := mul_pos (sq_pos_of_pos hσ) (sub_pos.mpr hμ)
  rw [integral_exp_neg_sq_div_mul_pow_odd hA hxth k, twoPortFASLCRTerm_def]
  have hzpow : A ^ (k + 1) / A ^ (2 * k) = 1 / A ^ ((k : ℤ) - 1) := by
    rw [← zpow_natCast A (k + 1), ← zpow_natCast A (2 * k), ← zpow_sub₀ hA.ne',
      one_div, ← zpow_neg]
    congr 1; push_cast; ring
  rw [div_pow (μ * xth) A (2 * k)]
  calc 1 / (k.factorial : ℝ) ^ 2 * ((μ * xth) ^ (2 * k) / A ^ (2 * k)) *
        (1 / 2 * A ^ (k + 1) * TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) (xth ^ 2 / A))
      = 1 / 2 * ((μ * xth) ^ (2 * k) / (k.factorial : ℝ) ^ 2 * (A ^ (k + 1) / A ^ (2 * k)) *
          TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) (xth ^ 2 / A)) := by ring
    _ = 1 / 2 * ((μ * xth) ^ (2 * k) / ((k.factorial : ℝ) ^ 2 * A ^ ((k : ℤ) - 1)) *
          TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) (xth ^ 2 / A)) := by rw [hzpow]; ring

/-- `HasSum` form of the lower-incomplete-gamma expansion of the two-port modified Bessel integral.
-/
theorem hasSum_twoPortFASLCRTerm {σ μ xth : ℝ}
    (hσ : 0 < σ) (hμ : μ ^ 2 < 1) (hxth : 0 ≤ xth) :
    HasSum (twoPortFASLCRTerm σ μ xth)
      (2 * ∫ x₂ in (0 : ℝ)..xth,
        x₂ * Real.exp (-x₂ ^ 2 / (σ ^ 2 * (1 - μ ^ 2))) *
          Real.besselI 0 (2 * μ * xth * x₂ / (σ ^ 2 * (1 - μ ^ 2)))) := by
  have hA : 0 < σ ^ 2 * (1 - μ ^ 2) := mul_pos (sq_pos_of_pos hσ) (sub_pos.mpr hμ)
  refine ((hasSum_integral_besselI_zero_series hA μ hxth).mul_left 2).congr_fun fun k ↦ ?_
  rw [integral_term_eq_half_twoPortFASLCRTerm hσ hμ hxth k]; ring

/-- Summability of the two-port LCR series `twoPortFASLCRTerm σ μ xth` for $\sigma > 0$,
$\mu^2 < 1$, and $x_{\mathrm{th}} \ge 0$. -/
theorem summable_twoPortFASLCRTerm {σ μ xth : ℝ}
    (hσ : 0 < σ) (hμ : μ ^ 2 < 1) (hxth : 0 ≤ xth) :
    Summable (twoPortFASLCRTerm σ μ xth) :=
  (hasSum_twoPortFASLCRTerm hσ hμ hxth).summable

/-- Reduction of the two-port modified Bessel integral to half the sum of `twoPortFASLCRTerm`. -/
theorem besselI_integral_eq_half_tsum_lowerIncompleteGamma {σ μ xth : ℝ}
    (hσ : 0 < σ) (hμ : μ ^ 2 < 1) (hxth : 0 ≤ xth) :
    (∫ x₂ in (0 : ℝ)..xth,
      x₂ * Real.exp (-x₂ ^ 2 / (σ ^ 2 * (1 - μ ^ 2))) *
        Real.besselI 0 (2 * μ * xth * x₂ / (σ ^ 2 * (1 - μ ^ 2)))) =
    (1 / 2 : ℝ) * ∑' k : ℕ, twoPortFASLCRTerm σ μ xth k := by
  linarith [(hasSum_twoPortFASLCRTerm hσ hμ hxth).tsum_eq]

/-! ### Two-port FAS level crossing rate series -/

/-- Closed-form lower-incomplete-gamma series for the two-port fluid antenna system LCR:
$$L(x_{\mathrm{th}}) = \frac{2\sqrt{2\pi}\, f_D x_{\mathrm{th}}}{\sigma^3 (1 - \mu^2)}
  \exp\left(-\frac{x_{\mathrm{th}}^2}{\sigma^2 (1 - \mu^2)}\right)
  \sum_{k = 0}^\infty \frac{(\mu x_{\mathrm{th}})^{2k}}
    {(k!)^2 (\sigma^2 (1 - \mu^2))^{k - 1}}
  \gamma\left(k + 1, \frac{x_{\mathrm{th}}^2}{\sigma^2 (1 - \mu^2)}\right).$$ -/
def twoPortFASLCRSeries (σ fD μ xth : ℝ) : ℝ :=
  2 * √(2 * π) * fD * xth / (σ ^ 3 * (1 - μ ^ 2)) *
    Real.exp (-xth ^ 2 / (σ ^ 2 * (1 - μ ^ 2))) *
    ∑' k : ℕ, twoPortFASLCRTerm σ μ xth k

/-- Unfolds `twoPortFASLCRSeries`. -/
theorem twoPortFASLCRSeries_def (σ fD μ xth : ℝ) :
    twoPortFASLCRSeries σ fD μ xth =
      2 * √(2 * π) * fD * xth / (σ ^ 3 * (1 - μ ^ 2)) *
        Real.exp (-xth ^ 2 / (σ ^ 2 * (1 - μ ^ 2))) *
        ∑' k : ℕ, twoPortFASLCRTerm σ μ xth k := by rfl

/-- For a two-port FAS with $\sigma > 0$, $\mu^2 < 1$, and $x_{\mathrm{th}} \ge 0$, the closed-form
LCR expression equals the lower-incomplete-gamma infinite series `twoPortFASLCRSeries`. -/
theorem twoPortLCRFromClosedForm_eq_twoPortFASLCRSeries {σ fD μ xth : ℝ}
    (hσ : 0 < σ) (hμ : μ ^ 2 < 1) (hxth : 0 ≤ xth) :
    twoPortLCRFromClosedForm σ fD μ xth = twoPortFASLCRSeries σ fD μ xth := by
  rw [twoPortLCRFromClosedForm_eq_besselI_integral hσ hμ hxth,
    besselI_integral_eq_half_tsum_lowerIncompleteGamma hσ hμ hxth,
    twoPortFASLCRSeries_def]
  have h1μ_ne : 1 - μ ^ 2 ≠ 0 := (sub_pos.mpr hμ).ne'
  field_simp [hσ.ne', h1μ_ne]; ring

/-- Direct specialization of `fasLevelCrossingRateClosedForm` at $N = 2$ to the
lower-incomplete-gamma series `twoPortFASLCRSeries`. -/
theorem fasLevelCrossingRateClosedForm_two_eq_twoPortFASLCRSeries {σ fD : ℝ} (hσ : 0 < σ)
    {μ : Fin 2 → ℝ} (hμ₁ : μ 1 ^ 2 < 1) {xth : ℝ} (hxth : 0 ≤ xth) :
    fasLevelCrossingRateClosedForm (N := 2) σ fD μ xth =
      twoPortFASLCRSeries σ fD (μ 1) xth := by
  rw [fasLevelCrossingRateClosedForm_two,
    twoPortLCRFromClosedForm_eq_twoPortFASLCRSeries hσ hμ₁ hxth]

/-- End-to-end two-port level crossing rate identity from Rice's integral formula to the
lower-incomplete-gamma series `twoPortFASLCRSeries`. -/
theorem fasLevelCrossingRate_two_eq_twoPortFASLCRSeries {σ fD : ℝ} (hσ : 0 < σ) (hfD : 0 ≤ fD)
    {μ : Fin 2 → ℝ} (hμ₀ : μ 0 = 0) (hμ₁ : μ 1 ^ 2 < 1) {xth : ℝ} (hxth : 0 ≤ xth) :
    riceLevelCrossingRate
        (fasJointDerivativeEnvelopePDF (fun _ ↦ envelopeDerivativePDF σ fD)
          (fasJointEnvelopePDF (N := 2) σ μ)) xth =
      twoPortFASLCRSeries σ fD (μ 1) xth := by
  have hμ : ∀ k : Fin 2, μ k ^ 2 < 1 := by
    intro k
    fin_cases k
    · simp [hμ₀]
    · exact hμ₁
  rw [fasLevelCrossingRate_eq_closedForm hσ hfD hμ₀ hμ hxth,
    fasLevelCrossingRateClosedForm_two_eq_twoPortFASLCRSeries hσ hμ₁ hxth]

/-- Instantiation of the two-port series formula on `spatialCorrelationVec 2 W` for any normalized
antenna width $W \in (0, 0.38]$. -/
theorem fasLevelCrossingRate_two_spatialCorrelationVec_eq_series {σ fD W xth : ℝ}
    (hσ : 0 < σ) (hfD : 0 ≤ fD) (hW : W ∈ Ioc (0 : ℝ) (38 / 100)) (hxth : 0 ≤ xth) :
    riceLevelCrossingRate
        (fasJointDerivativeEnvelopePDF (fun _ ↦ envelopeDerivativePDF σ fD)
          (fasJointEnvelopePDF (N := 2) σ (spatialCorrelationVec 2 W))) xth =
      twoPortFASLCRSeries σ fD (spatialCorrelation 2 W 1) xth := by
  have h1 : spatialCorrelationVec 2 W (1 : Fin 2) = spatialCorrelation 2 W 1 := by
    simp [spatialCorrelationVec_def]
  have hμ₁ : spatialCorrelationVec 2 W (1 : Fin 2) ^ 2 < 1 :=
    spatialCorrelationVec_sq_lt_one_of_mem_Ioc_038 (N := 2) le_rfl hW 1
  rw [fasLevelCrossingRate_two_eq_twoPortFASLCRSeries hσ hfD (spatialCorrelationVec_zero W)
    hμ₁ hxth, h1]

/-- At zero spatial correlation ($\mu = 0$), `twoPortFASLCRSeries` collapses to its $k = 0$ term and
coincides with the $2$-branch i.i.d. selection-combining LCR `iidSelectionCombiningLCR 2 σ fD xth`.
-/
theorem twoPortFASLCRSeries_zero_corr {σ fD xth : ℝ} (hσ : 0 < σ) (hxth : 0 ≤ xth) :
    twoPortFASLCRSeries σ fD 0 xth = iidSelectionCombiningLCR 2 σ fD xth := by
  have h := fasLevelCrossingRateClosedForm_two_eq_twoPortFASLCRSeries (fD := fD)
    (μ := fun _ : Fin 2 ↦ 0) hσ (by norm_num) hxth
  rw [fasLevelCrossingRateClosedForm_zero_corr hσ fD hxth] at h
  exact h.symm

end Papers.arxiv_2205_01711
