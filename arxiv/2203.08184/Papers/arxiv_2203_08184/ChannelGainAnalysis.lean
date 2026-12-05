module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingchao Li, Mohammed El-Hajjar, Ibrahim
   Hemadeh, Arman Shojaeifard, Alain A. M. Mourad, Bruno Clerckx, Lajos Hanzo, "Reconfigurable
   Intelligent Surfaces Relying on Non-Diagonal Phase Shift Matrices", arXiv:2203.08184 (v1),
   https://arxiv.org/abs/2203.08184. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_08184.Defs
public import Papers.arxiv_2203_08184.SISOBeamforming
public import PaperLib.Probability.Distributions.Rice
public import PaperLib.Probability.Distributions.Rayleigh
public import PaperLib.Probability.Distributions.OrderStatistic.Density
public import PaperLib.Probability.Distributions.OrderStatistic.PositiveCovariance
public import PaperLib.Probability.Distributions.OrderStatistic.QuantileApproximation

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Channel Gain Analysis of Non-Diagonal RIS (`arXiv:2203.08184v1`)

This module formalizes Sections IV-A and IV-B, Theorem 1, Appendix A, and Appendix B of Qingchao
Li, Mohammed El-Hajjar, Ibrahim Hemadeh, Arman Shojaeifard, Alain A. M. Mourad, Bruno Clerckx,
and Lajos Hanzo, *Reconfigurable Intelligent Surfaces Relying on Non-Diagonal Phase Shift
Matrices* (`arXiv:2203.08184v1`).

## Main declarations

* Normalized Rician amplitude law & moments (`Section IV-A`, `channel_gain_6`–`channel_gain_13`):
  `ricianAmplitudeMeasure`, `ricianAmplitudePDFReal`,
  `map_norm_div_sqrt_sisoRicianChannelMeasure`, `ricePDFReal_ricianAmplitude`,
  `cdf_ricianAmplitudeMeasure`, `integral_id_ricianAmplitudeMeasure`,
  `integral_sq_ricianAmplitudeMeasure`.
* Average channel gains, order-statistic dominance & cross-moment bound (`Section IV-A`):
  `ricianAmplitudePairMeasure`, `avgDiagChannelGain`, `avgNonDiagChannelGain`,
  `normalizedChannelGain`, `factoredNonDiagChannelGain`, `avgDiagChannelGain_eq`,
  `avgDiagChannelGain_le_avgNonDiagChannelGain`, `orderStatisticPDFReal_ricianAmplitude`,
  `integral_orderStatistic_ricianAmplitude`, `integral_sq_orderStatistic_ricianAmplitude`,
  `avgNonDiagChannelGain_eq_crossMoment`, `factoredNonDiagChannelGain_le_avgNonDiagChannelGain`.
* High-Rician LoS limits (`Section IV-B Case I`, `Appendix A`):
  `tendsto_avgDiagChannelGain_atTop_left`, `tendsto_avgNonDiagChannelGain_atTop_left`,
  `tendsto_avgNonDiagChannelGain_sub_avgDiagChannelGain_atTop_left`,
  `tendsto_avgDiagChannelGain_atTop_right`, `tendsto_avgNonDiagChannelGain_atTop_right`,
  `tendsto_avgNonDiagChannelGain_sub_avgDiagChannelGain_atTop_right`,
  `tendsto_avgDiagChannelGain_atTop_prod_atTop`, `tendsto_avgNonDiagChannelGain_atTop_prod_atTop`.
* Rayleigh fading, Rényi spacings, Theorem 1 (`Appendix B`) & $N = 2$ counterexample:
  formalized in `Papers.arxiv_2203_08184.ChannelGainRegimes`.

## Formalization Notes

* In `TAMS.tex:637–638` (`Rician_scaling_law_sort_1`) and `TAMS.tex:713–714, 754–763`
  (`scaling_law_proposed_1`, `scaling_law_proposed_10`, `scaling_law_proposed_11`), the paper
  factors $\mathbb{E}[a_{(i)} b_{(i)} a_{(j)} b_{(j)}] = \mathbb{E}[a_{(i)}]\mathbb{E}[b_{(i)}]
  \mathbb{E}[a_{(j)}]\mathbb{E}[b_{(j)}]$ for $i < j$ as though distinct order statistics of the
  same i.i.d. sample were independent. Because order statistics are positively associated,
  the factored formula is a global lower bound on the true average channel gain
  (`factoredNonDiagChannelGain_le_avgNonDiagChannelGain`), with a strict $N = 2$ Rayleigh
  counterexample proved in `Papers.arxiv_2203_08184.ChannelGainRegimes`.
-/

public section

namespace Papers.arxiv_2203_08184

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal ComplexOrder

/-! ### Section IV-A: Normalized Rician Fading Amplitude Law and Moments -/

/-- Normalized Rician fading amplitude distribution
$\mathrm{Rice}\!\left(\sqrt{\frac{\kappa}{1+\kappa}}, \sqrt{\frac{1}{2(1+\kappa)}}\right)$
of $a_i = |[\mathbf{g}]_i| / \sqrt{\varrho_t}$ (and $b_i = |[\mathbf{h}^{\mathrm{H}}]_i| /
\sqrt{\varrho_r}$). -/
noncomputable def ricianAmplitudeMeasure (κ : ℝ) : Measure ℝ :=
  ProbabilityTheory.riceMeasure (Real.sqrt (κ / (1 + κ))) (Real.sqrt (1 / (2 * (1 + κ))))

theorem ricianAmplitudeMeasure_def (κ : ℝ) :
    ricianAmplitudeMeasure κ =
      ProbabilityTheory.riceMeasure (Real.sqrt (κ / (1 + κ))) (Real.sqrt (1 / (2 * (1 + κ)))) := by
  rfl

/-- Real-valued probability density function of `ricianAmplitudeMeasure κ`. -/
noncomputable def ricianAmplitudePDFReal (κ x : ℝ) : ℝ :=
  ProbabilityTheory.ricePDFReal (Real.sqrt (κ / (1 + κ))) (Real.sqrt (1 / (2 * (1 + κ)))) x

theorem ricianAmplitudePDFReal_def (κ x : ℝ) :
    ricianAmplitudePDFReal κ x =
      ProbabilityTheory.ricePDFReal (Real.sqrt (κ / (1 + κ))) (Real.sqrt (1 / (2 * (1 +
        κ)))) x := by
  rfl

private lemma rician_scale_pos {κ : ℝ} (hκ : 0 ≤ κ) : 0 < Real.sqrt (1 / (2 * (1 + κ))) :=
  Real.sqrt_pos.mpr (by positivity)

private lemma rician_noncentrality_div_scale {κ : ℝ} (hκ : 0 ≤ κ) :
    Real.sqrt (κ / (1 + κ)) / Real.sqrt (1 / (2 * (1 + κ))) = Real.sqrt (2 * κ) := by
  have h1 : 0 < 1 + κ := by linarith
  rw [← Real.sqrt_div (div_nonneg hκ h1.le)]; congr 1; field_simp [h1.ne']

private lemma rician_div_scale {κ : ℝ} (hκ : 0 ≤ κ) (x : ℝ) :
    x / Real.sqrt (1 / (2 * (1 + κ))) = Real.sqrt (2 * (1 + κ)) * x := by
  have h1 : 0 < 2 * (1 + κ) := by linarith
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, div_inv_eq_mul, mul_comm]

private lemma rician_neg_noncentrality_sq_div {κ : ℝ} (hκ : 0 ≤ κ) :
    -(Real.sqrt (κ / (1 + κ))) ^ 2 / (2 * (Real.sqrt (1 / (2 * (1 + κ)))) ^ 2) = -κ := by
  have h1 : 0 < 1 + κ := by linarith
  rw [Real.sq_sqrt (div_nonneg hκ h1.le), Real.sq_sqrt (by positivity)]; field_simp [h1.ne']

/-- For $\kappa \ge 0$, `ricianAmplitudeMeasure κ` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_ricianAmplitudeMeasure {κ : ℝ} (hκ : 0 ≤ κ) :
    IsProbabilityMeasure (ricianAmplitudeMeasure κ) := by
  rw [ricianAmplitudeMeasure_def]
  exact isProbabilityMeasure_riceMeasure (Real.sqrt_nonneg _) (rician_scale_pos hκ)

/-- For $\kappa \ge 0$, the identity function belongs to
$L^2(\mathrm{ricianAmplitudeMeasure}\;\kappa)$. -/
theorem memLp_id_two_ricianAmplitudeMeasure {κ : ℝ} (hκ : 0 ≤ κ) :
    MemLp id 2 (ricianAmplitudeMeasure κ) := by
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκ
  rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id, ricianAmplitudeMeasure_def]
  exact integrable_pow_riceMeasure _ _ 2

/-- At $\kappa = 0$, `ricianAmplitudeMeasure 0` reduces to the Rayleigh distribution with scale
parameter $\sigma = \sqrt{2}/2$. -/
theorem ricianAmplitudeMeasure_zero :
    ricianAmplitudeMeasure 0 = ProbabilityTheory.rayleighMeasure (Real.sqrt 2 / 2) := by
  rw [ricianAmplitudeMeasure_def]
  have h0 : Real.sqrt ((0 : ℝ) / (1 + 0)) = 0 := by simp
  have hs : Real.sqrt (1 / (2 * (1 + (0 : ℝ)))) = Real.sqrt 2 / 2 := by
    rw [show (1 : ℝ) / (2 * (1 + 0)) = 2 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h0, hs, riceMeasure_zero_noncentrality]

/-- If $\mathbf{g} \sim \mathrm{sisoRicianChannelMeasure}\;N\;\kappa\;\varrho\;\mathrm{los}$ with
$\kappa \ge 0$, $\varrho > 0$, and $|[\mathrm{los}]_i| = \sqrt{\varrho}$, then the normalized
amplitude $|[\mathbf{g}]_i| / \sqrt{\varrho}$ follows `ricianAmplitudeMeasure κ`. -/
theorem map_norm_div_sqrt_sisoRicianChannelMeasure (N : ℕ) {κ ϱ : ℝ}
    (hκ : 0 ≤ κ) (hϱ : 0 < ϱ) (los : Fin N → ℂ) (i : Fin N) (hlos : ‖los i‖ = Real.sqrt ϱ) :
    (sisoRicianChannelMeasure N κ ϱ los).map (fun g ↦ ‖g i‖ / Real.sqrt ϱ) =
      ricianAmplitudeMeasure κ := by
  have h1 : 0 < 1 + κ := by linarith
  have hcomp : (fun g : Fin N → ℂ ↦ ‖g i‖ / Real.sqrt ϱ) =
      (fun r : ℝ ↦ (Real.sqrt ϱ)⁻¹ * r) ∘ (fun g : Fin N → ℂ ↦ ‖g i‖) := by
    ext g; simp [div_eq_inv_mul]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), sisoRicianChannelMeasure_def]
  have hPSD : (((ϱ / (1 + κ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (div_nonneg hϱ.le h1.le))
  have hdiag : 0 < ((((ϱ / (1 + κ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) i i).re := by
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_re]
    exact div_pos hϱ h1
  rw [map_norm_eval_properComplexGaussianMeasure_eq_riceMeasure _ hPSD i hdiag]
  have hnorm_m :
      ‖(Real.sqrt (κ / (1 + κ)) : ℂ) * los i‖ = Real.sqrt ϱ * Real.sqrt (κ / (1 + κ)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hlos, mul_comm]
  have hscale :
      Real.sqrt (((((ϱ / (1 + κ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) i i).re / 2) =
        Real.sqrt ϱ * Real.sqrt (1 / (2 * (1 + κ))) := by
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_re]
    rw [show ϱ / (1 + κ) / 2 = ϱ * (1 / (2 * (1 + κ))) by field_simp [h1.ne']]
    rw [Real.sqrt_mul hϱ.le]
  rw [hnorm_m, hscale, riceMeasure_map_const_mul (inv_pos.mpr (Real.sqrt_pos.mpr hϱ)),
    ricianAmplitudeMeasure_def]
  have hsr : Real.sqrt ϱ ≠ 0 := (Real.sqrt_pos.mpr hϱ).ne'
  rw [inv_mul_cancel_left₀ hsr, inv_mul_cancel_left₀ hsr]

/-- Exact PDF formula (`channel_gain_6` / `channel_gain_9`) of `ricianAmplitudeMeasure κ` for
$\kappa \ge 0$ and $x > 0$:
$$f(x) = 2(1+\kappa)x\,e^{-(1+\kappa)x^2 -
  \kappa}\,I_0\!\left(2\sqrt{\kappa(1+\kappa)}\,x\right).$$ -/
theorem ricePDFReal_ricianAmplitude {κ x : ℝ} (hκ : 0 ≤ κ) (hx : 0 < x) :
    ricianAmplitudePDFReal κ x =
      2 * (1 + κ) * x * Real.exp (-(1 + κ) * x ^ 2 - κ) *
        Real.besselI 0 (2 * Real.sqrt (κ * (1 + κ)) * x) := by
  have h1 : 0 < 1 + κ := by linarith
  rw [ricianAmplitudePDFReal_def, ricePDFReal_of_pos (Real.sqrt_nonneg _) (rician_scale_pos hκ) hx]
  have hσ2 : Real.sqrt (1 / (2 * (1 + κ))) ^ 2 = 1 / (2 * (1 + κ)) := Real.sq_sqrt (by positivity)
  have hν2 : Real.sqrt (κ / (1 + κ)) ^ 2 = κ / (1 + κ) := Real.sq_sqrt (div_nonneg hκ h1.le)
  have ht1 : x / Real.sqrt (1 / (2 * (1 + κ))) ^ 2 = 2 * (1 + κ) * x := by
    rw [hσ2]; field_simp [h1.ne']
  have ht2 :
      -(x ^ 2 + Real.sqrt (κ / (1 + κ)) ^ 2) / (2 * Real.sqrt (1 / (2 * (1 + κ))) ^ 2) =
        -(1 + κ) * x ^ 2 - κ := by rw [hν2, hσ2]; field_simp [h1.ne']; ring
  have ht3 :
      x * Real.sqrt (κ / (1 + κ)) / Real.sqrt (1 / (2 * (1 + κ))) ^ 2 =
        2 * Real.sqrt (κ * (1 + κ)) * x := by
    rw [hσ2]
    have hsp : Real.sqrt (κ / (1 + κ)) * (1 + κ) = Real.sqrt (κ * (1 + κ)) := by
      have hsq : (Real.sqrt (κ / (1 + κ)) * (1 + κ)) ^ 2 = Real.sqrt (κ * (1 + κ)) ^ 2 := by
        rw [mul_pow, hν2, Real.sq_sqrt (by positivity)]; field_simp [h1.ne']
      exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
    calc _ = 2 * (Real.sqrt (κ / (1 + κ)) * (1 + κ)) * x := by field_simp
      _ = _ := by rw [hsp]
  rw [ht1, ht2, ht3]

/-- `ricianAmplitudeMeasure κ` has Lebesgue density
`ENNReal.ofReal (ricianAmplitudePDFReal κ x)`. -/
theorem ricianAmplitudeMeasure_eq_withDensity (κ : ℝ) :
    ricianAmplitudeMeasure κ =
      volume.withDensity fun x ↦ ENNReal.ofReal (ricianAmplitudePDFReal κ x) := by
  rw [ricianAmplitudeMeasure_def, riceMeasure_def]
  congr 1; ext x; rw [ricePDF_eq_ofReal, ricianAmplitudePDFReal_def]

/-- Exact CDF formula (`channel_gain_7` / `channel_gain_10`) of `ricianAmplitudeMeasure κ` for
$\kappa \ge 0$:
$$F(x) = 1 - Q_1\!\left(\sqrt{2\kappa}, \sqrt{2(1+\kappa)}\,x\right).$$ -/
theorem cdf_ricianAmplitudeMeasure {κ : ℝ} (hκ : 0 ≤ κ) (x : ℝ) :
    cdf (ricianAmplitudeMeasure κ) x =
      1 - ProbabilityTheory.marcumQ1 (Real.sqrt (2 * κ)) (Real.sqrt (2 * (1 + κ)) * x) := by
  rw [ricianAmplitudeMeasure_def, cdf_riceMeasure (Real.sqrt_nonneg _) (rician_scale_pos hκ),
    rician_noncentrality_div_scale hκ, rician_div_scale hκ]

/-- First moment (`channel_gain_11` / `channel_gain_12`) of `ricianAmplitudeMeasure κ` for
$\kappa \ge 0$:
$$\mathbb{E}[a_i] = \sqrt{\frac{\pi}{4(1+\kappa)}}\,L_{1/2}(-\kappa).$$ -/
theorem integral_id_ricianAmplitudeMeasure {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ x, x ∂ricianAmplitudeMeasure κ =
      Real.sqrt (Real.pi / (4 * (1 + κ))) * Real.laguerreHalf (-κ) := by
  have h1 : 0 < 1 + κ := by linarith
  rw [ricianAmplitudeMeasure_def,
    integral_id_riceMeasure (Real.sqrt_nonneg _) (rician_scale_pos hκ),
    rician_neg_noncentrality_sq_div hκ]
  congr 1; rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [h1.ne']; ring

/-- Second moment (`channel_gain_13`) of `ricianAmplitudeMeasure κ` for $\kappa \ge 0$:
$$\mathbb{E}[a_i^2] = 1.$$ -/
theorem integral_sq_ricianAmplitudeMeasure {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ x, x ^ 2 ∂ricianAmplitudeMeasure κ = 1 := by
  rw [ricianAmplitudeMeasure_def]; exact integral_sq_riceMeasure_unitSecondMoment hκ

/-- At $\kappa = 0$, the first moment of `ricianAmplitudeMeasure 0` equals $\sqrt{\pi}/2$
(`scaling_law_conven_0`). -/
theorem integral_id_ricianAmplitudeMeasure_zero :
    ∫ x, x ∂ricianAmplitudeMeasure 0 = Real.sqrt Real.pi / 2 := by
  rw [integral_id_ricianAmplitudeMeasure le_rfl]
  simp only [add_zero, mul_one, neg_zero, Real.laguerreHalf_zero]
  rw [Real.sqrt_div Real.pi_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-! ### Section IV-A: Average Channel Gains and Order-Statistic Dominance -/

/-- Joint probability measure of the $N$-element normalized Rician amplitude vectors
$(\mathbf{a}, \mathbf{b}) \in \mathbb{R}^N \times \mathbb{R}^N$ with independent coordinates
$a_i \sim \mathrm{ricianAmplitudeMeasure}\;\kappa_{\mathbf{g}}$ and
$b_i \sim \mathrm{ricianAmplitudeMeasure}\;\kappa_{\mathbf{h}}$. -/
noncomputable def ricianAmplitudePairMeasure (N : ℕ) (κ_g κ_h : ℝ) :
    Measure ((Fin N → ℝ) × (Fin N → ℝ)) :=
  (Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ_g).prod
    (Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ_h)

theorem ricianAmplitudePairMeasure_def (N : ℕ) (κ_g κ_h : ℝ) :
    ricianAmplitudePairMeasure N κ_g κ_h =
      (Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ_g).prod
        (Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ_h) := by
  rfl

/-- Average SISO channel gain of the conventional diagonal RIS architecture
(`Rician_scaling_law_conven_1`):
$$\mathfrak{g}_{\mathrm{diag}} = \varrho_t\varrho_r\,\mathbb{E}\!\left[\left(\sum_{i=1}^N
a_i b_i\right)^2\right].$$ -/
noncomputable def avgDiagChannelGain (N : ℕ) (ϱ_t ϱ_r κ_g κ_h : ℝ) : ℝ :=
  ϱ_t * ϱ_r * ∫ p, (∑ i : Fin N, p.1 i * p.2 i) ^ 2 ∂ricianAmplitudePairMeasure N κ_g κ_h

theorem avgDiagChannelGain_def (N : ℕ) (ϱ_t ϱ_r κ_g κ_h : ℝ) :
    avgDiagChannelGain N ϱ_t ϱ_r κ_g κ_h =
      ϱ_t * ϱ_r * ∫ p, (∑ i : Fin N, p.1 i * p.2 i) ^ 2 ∂ricianAmplitudePairMeasure N κ_g κ_h := by
  rfl

/-- Average SISO channel gain of the proposed non-diagonal RIS architecture
(`Rician_scaling_law_sort_1`):
$$\mathfrak{g}_{\mathrm{nond}} = \varrho_t\varrho_r\,\mathbb{E}\!\left[\left(\sum_{i=1}^N
a_{(i)} b_{(i)}\right)^2\right].$$ -/
noncomputable def avgNonDiagChannelGain (N : ℕ) (ϱ_t ϱ_r κ_g κ_h : ℝ) : ℝ :=
  ϱ_t * ϱ_r *
    ∫ p, (∑ i : Fin N, TauCeti.orderStatistic i p.1 * TauCeti.orderStatistic i p.2) ^ 2
      ∂ricianAmplitudePairMeasure N κ_g κ_h

theorem avgNonDiagChannelGain_def (N : ℕ) (ϱ_t ϱ_r κ_g κ_h : ℝ) :
    avgNonDiagChannelGain N ϱ_t ϱ_r κ_g κ_h =
      ϱ_t * ϱ_r *
        ∫ p, (∑ i : Fin N, TauCeti.orderStatistic i p.1 * TauCeti.orderStatistic i p.2) ^ 2
          ∂ricianAmplitudePairMeasure N κ_g κ_h := by
  rfl

/-- Normalized channel gain $\widehat{\mathfrak{g}} = \frac{\mathfrak{g}}{\varrho_t\varrho_r N^2}$
relative to the deterministic LoS upper bound (`TAMS.tex:768`). -/
noncomputable def normalizedChannelGain (N : ℕ) (ϱ_t ϱ_r gain : ℝ) : ℝ :=
  gain / (ϱ_t * ϱ_r * (N : ℝ) ^ 2)

theorem normalizedChannelGain_def (N : ℕ) (ϱ_t ϱ_r gain : ℝ) :
    normalizedChannelGain N ϱ_t ϱ_r gain = gain / (ϱ_t * ϱ_r * (N : ℝ) ^ 2) := by
  rfl

/-- The factored cross-moment expression on the right-hand side of `Rician_scaling_law_sort_1`
and `scaling_law_proposed_1`:
$$\varrho_t\varrho_r\left(\sum_{i=1}^N \mathbb{E}[a_{(i)}^2]\mathbb{E}[b_{(i)}^2] +
2\sum_{i=1}^{N-1}\sum_{j=i+1}^N \mathbb{E}[a_{(i)}]\mathbb{E}[b_{(i)}]
\mathbb{E}[a_{(j)}]\mathbb{E}[b_{(j)}]\right).$$ -/
noncomputable def factoredNonDiagChannelGain (N : ℕ) (ϱ_t ϱ_r κ_g κ_h : ℝ) : ℝ :=
  let μ_g := Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ_g
  let μ_h := Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ_h
  ϱ_t * ϱ_r *
    ((∑ i : Fin N,
        (∫ a, TauCeti.orderStatistic i a ^ 2 ∂μ_g) *
          (∫ b, TauCeti.orderStatistic i b ^ 2 ∂μ_h)) +
      2 * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
        (∫ a, TauCeti.orderStatistic i a ∂μ_g) *
          (∫ b, TauCeti.orderStatistic i b ∂μ_h) *
          (∫ a, TauCeti.orderStatistic j a ∂μ_g) *
          (∫ b, TauCeti.orderStatistic j b ∂μ_h))

theorem factoredNonDiagChannelGain_def (N : ℕ) (ϱ_t ϱ_r κ_g κ_h : ℝ) :
    factoredNonDiagChannelGain N ϱ_t ϱ_r κ_g κ_h =
      let μ_g := Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ_g
      let μ_h := Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ_h
      ϱ_t * ϱ_r *
        ((∑ i : Fin N,
            (∫ a, TauCeti.orderStatistic i a ^ 2 ∂μ_g) *
              (∫ b, TauCeti.orderStatistic i b ^ 2 ∂μ_h)) +
          2 * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
            (∫ a, TauCeti.orderStatistic i a ∂μ_g) *
              (∫ b, TauCeti.orderStatistic i b ∂μ_h) *
              (∫ a, TauCeti.orderStatistic j a ∂μ_g) *
              (∫ b, TauCeti.orderStatistic j b ∂μ_h)) := by
  rfl

private lemma integrable_sum_fin {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_fin {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_fin s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_sum_fin {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sq_sum_fin_eq_diag_add_two_sum_lt {N : ℕ} (f : Fin N → ℝ) :
    (∑ i : Fin N, f i) ^ 2 =
      (∑ i : Fin N, f i ^ 2) +
        2 * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), f i * f j := by
  rw [sq, Finset.sum_mul]
  have hsplit :
      ∑ i : Fin N, f i * ∑ j : Fin N, f j =
        (∑ i : Fin N, f i ^ 2) +
          (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), f i * f j) +
          (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i), f i * f j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have huniv :
        (Finset.univ : Finset (Fin N)) =
          insert i (Finset.univ.filter (fun j : Fin N ↦ i < j) ∪
            Finset.univ.filter (fun j : Fin N ↦ j < i)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact Or.inr (Or.inl hij)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hji)
    have hdisj2 : Disjoint (Finset.univ.filter (fun j : Fin N ↦ i < j))
        (Finset.univ.filter (fun j : Fin N ↦ j < i)) := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2; exact lt_asymm h1 h2
    conv_lhs => rw [huniv]
    rw [Finset.sum_insert (by simp), Finset.sum_union hdisj2, sq]; ring
  have hswap :
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i), f i * f j) =
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), f i * f j := by
    simp only [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : i < j <;> simp [h, mul_comm]
  rw [hsplit, hswap]; ring

private lemma card_lt_fin (n : ℕ) (i : Fin n) :
    (Finset.univ.filter (fun j : Fin n ↦ i < j)).card = n - 1 - (i : ℕ) := by
  have hbij :
      Finset.univ.filter (fun j : Fin n ↦ i < j) =
        (Finset.Ioo (i : ℕ) n).attach.image
          (fun x ↦ (⟨x.1, (Finset.mem_Ioo.mp x.2).2⟩ : Fin n)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Finset.mem_Ioo, Subtype.exists]
    exact ⟨fun hij ↦ ⟨(j : ℕ), ⟨hij, j.isLt⟩, Fin.ext rfl⟩,
      by rintro ⟨m, ⟨him, hm⟩, rfl⟩; exact him⟩
  rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ by
      cases a; cases b; simp only [Fin.mk.injEq] at h; subst h; rfl),
    Finset.card_attach, Nat.card_Ioo]
  omega

private lemma card_lt_sum_fin (N : ℕ) :
    2 * ∑ i : Fin N, ((Finset.univ.filter (fun j : Fin N ↦ i < j)).card : ℝ) =
      (N : ℝ) * ((N : ℝ) - 1) := by
  have h2 : 2 * ∑ i : Fin N, (Finset.univ.filter (fun j : Fin N ↦ i < j)).card = N * (N - 1) := by
    simp_rw [card_lt_fin]
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.succ_sub_succ_eq_sub, tsub_zero]
      cases n with
      | zero => simp
      | succ m =>
        have hstep :
            ∑ i : Fin (m + 1), (m + 1 - (i : ℕ)) =
              (∑ i : Fin (m + 1), (m - (i : ℕ))) + (m + 1) := by
          have hconst : (m + 1 : ℕ) = ∑ _i : Fin (m + 1), 1 := by simp
          conv_lhs => arg 2; ext i; rw [show m + 1 - (i : ℕ) = (m - (i : ℕ)) + 1 by omega]
          rw [Finset.sum_add_distrib, ← hconst]
        simp only [Nat.add_sub_cancel] at ih
        rw [hstep]
        have hring : ((m + 1) * m + 2 * (m + 1) : ℕ) = (m + 1 + 1) * (m + 1) := by ring
        omega
  have hcast :
      (∑ i : Fin N, ((Finset.univ.filter (fun j : Fin N ↦ i < j)).card : ℝ)) =
        ((∑ i : Fin N, (Finset.univ.filter (fun j : Fin N ↦ i < j)).card : ℕ) : ℝ) := by simp
  rw [hcast]
  have hnat : (2 : ℝ) * ((∑ i : Fin N, (Finset.univ.filter (fun j : Fin N ↦ i < j)).card : ℕ) : ℝ) =
      ((N * (N - 1) : ℕ) : ℝ) := by exact_mod_cast h2
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [hnat, Nat.cast_mul, Nat.cast_sub hN, Nat.cast_one]

private lemma integral_eval_pi_rician {N : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (i : Fin N)
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ∫ a, φ (a i) ∂(Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ) =
      ∫ x, φ x ∂ricianAmplitudeMeasure κ := by
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκ
  have hmp := measurePreserving_eval (fun _ : Fin N ↦ ricianAmplitudeMeasure κ) i
  exact (integral_map hmp.measurable.aemeasurable hφ.aestronglyMeasurable).symm.trans
    (by rw [hmp.map_eq])

private lemma memLp_eval_pi_rician {N : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (i : Fin N) :
    MemLp (fun a : Fin N → ℝ ↦ a i) 2 (Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ) := by
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκ
  rw [memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable]
  have hmp := measurePreserving_eval (fun _ : Fin N ↦ ricianAmplitudeMeasure κ) i
  have hint_map : Integrable (fun x : ℝ ↦ x ^ 2)
      ((Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ).map (Function.eval i)) := by
    rw [hmp.map_eq]; exact (memLp_id_two_ricianAmplitudeMeasure hκ).integrable_sq
  exact hint_map.comp_aemeasurable hmp.measurable.aemeasurable

private lemma memLp_orderStatistic_pi_rician {N : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (i : Fin N) :
    MemLp (TauCeti.orderStatistic i) 2 (Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ) := by
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκ
  exact memLp_orderStatistic_pi (memLp_id_two_ricianAmplitudeMeasure hκ) i

private lemma integral_coord_mul_coord_pi_rician {N : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    {i j : Fin N} (hij : i ≠ j) :
    ∫ a, a i * a j ∂(Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ) =
      (∫ x, x ∂ricianAmplitudeMeasure κ) * (∫ x, x ∂ricianAmplitudeMeasure κ) := by
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκ
  let μ := Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ
  have hind : IndepFun (fun a : Fin N → ℝ ↦ a i) (fun a : Fin N → ℝ ↦ a j) μ :=
    (iIndepFun_pi
      (fun _ : Fin N ↦ (aemeasurable_id : AEMeasurable id (ricianAmplitudeMeasure κ)))).indepFun hij
  have hi := (memLp_eval_pi_rician hκ i).integrable one_le_two
  have hj := (memLp_eval_pi_rician hκ j).integrable one_le_two
  have hi_eq := integral_eval_pi_rician (φ := id) hκ i measurable_id
  have hj_eq := integral_eval_pi_rician (φ := id) hκ j measurable_id
  simp only [id_eq] at hi_eq hj_eq
  rw [hind.integral_fun_mul_eq_mul_integral hi.aestronglyMeasurable hj.aestronglyMeasurable,
    hi_eq, hj_eq]

private lemma integrable_sq_sum_prod_of_memLp {N : ℕ} {μ_g μ_h : Measure (Fin N → ℝ)}
    {X Y : Fin N → (Fin N → ℝ) → ℝ}
    (hX : ∀ i, MemLp (X i) 2 μ_g) (hY : ∀ i, MemLp (Y i) 2 μ_h) :
    Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ (∑ i : Fin N, X i p.1 * Y i p.2) ^ 2)
      (μ_g.prod μ_h) := by
  refine (memLp_sum_fin (Finset.univ : Finset (Fin N)) fun i _ ↦ ?_).integrable_sq
  have hmeas : AEStronglyMeasurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ X i p.1 * Y i p.2)
      (μ_g.prod μ_h) :=
    ((hX i).aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul
      ((hY i).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  rw [memLp_two_iff_integrable_sq hmeas]
  simpa only [mul_pow] using ((hX i).integrable_sq).mul_prod ((hY i).integrable_sq)

private lemma integral_sq_sum_prod_of_memLp {N : ℕ} {μ_g μ_h : Measure (Fin N → ℝ)}
    [IsProbabilityMeasure μ_g] [IsProbabilityMeasure μ_h]
    {X Y : Fin N → (Fin N → ℝ) → ℝ}
    (hX : ∀ i, MemLp (X i) 2 μ_g) (hY : ∀ i, MemLp (Y i) 2 μ_h) :
    ∫ p, (∑ i : Fin N, X i p.1 * Y i p.2) ^ 2 ∂(μ_g.prod μ_h) =
      (∑ i : Fin N, (∫ a, X i a ^ 2 ∂μ_g) * (∫ b, Y i b ^ 2 ∂μ_h)) +
        2 * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
          (∫ a, X i a * X j a ∂μ_g) * (∫ b, Y i b * Y j b ∂μ_h) := by
  have hfn :
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ (∑ i : Fin N, X i p.1 * Y i p.2) ^ 2) =
        fun p ↦ (∑ i : Fin N, X i p.1 ^ 2 * Y i p.2 ^ 2) +
          2 * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
            (X i p.1 * X j p.1) * (Y i p.2 * Y j p.2) := by
    ext p; rw [sq_sum_fin_eq_diag_add_two_sum_lt]; congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ by ring
    · congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_diag (i : Fin N) :
      Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ X i p.1 ^ 2 * Y i p.2 ^ 2) (μ_g.prod μ_h) :=
    ((hX i).integrable_sq).mul_prod ((hY i).integrable_sq)
  have hint_off (i j : Fin N) :
      Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ (X i p.1 * X j p.1) * (Y i p.2 * Y j p.2))
        (μ_g.prod μ_h) :=
    ((hX i).integrable_mul (hX j)).mul_prod ((hY i).integrable_mul (hY j))
  rw [hfn, integral_add (integrable_sum_fin _ fun i _ ↦ hint_diag i)
      ((integrable_sum_fin (Finset.univ : Finset (Fin N)) fun i _ ↦
        integrable_sum_fin _ fun j _ ↦ hint_off i j).const_mul 2),
    integral_sum_fin _ (fun i _ ↦ hint_diag i), integral_const_mul,
    integral_sum_fin (Finset.univ : Finset (Fin N))
      (fun i _ ↦ integrable_sum_fin _ fun j _ ↦ hint_off i j)]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact integral_prod_mul (fun a : Fin N → ℝ ↦ X i a ^ 2) (fun b : Fin N → ℝ ↦ Y i b ^ 2)
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_sum_fin _ (fun j _ ↦ hint_off i j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact integral_prod_mul (fun a : Fin N → ℝ ↦ X i a * X j a) (fun b : Fin N → ℝ ↦ Y i b * Y j b)

/-- Exact expansion (`Rician_scaling_law_conven_1`) of `avgDiagChannelGain` into first and second
marginal moments. -/
theorem avgDiagChannelGain_eq_sum (N : ℕ) (ϱ_t ϱ_r : ℝ) {κ_g κ_h : ℝ}
    (hκg : 0 ≤ κ_g) (hκh : 0 ≤ κ_h) :
    avgDiagChannelGain N ϱ_t ϱ_r κ_g κ_h =
      ϱ_t * ϱ_r *
        ((∑ _i : Fin N,
            (∫ x, x ^ 2 ∂ricianAmplitudeMeasure κ_g) *
              (∫ x, x ^ 2 ∂ricianAmplitudeMeasure κ_h)) +
          2 * ∑ i : Fin N, ∑ _j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
            (∫ x, x ∂ricianAmplitudeMeasure κ_g) * (∫ x, x ∂ricianAmplitudeMeasure κ_h) *
              (∫ x, x ∂ricianAmplitudeMeasure κ_g) * (∫ x, x ∂ricianAmplitudeMeasure κ_h)) := by
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκg
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκh
  rw [avgDiagChannelGain_def, ricianAmplitudePairMeasure_def,
    integral_sq_sum_prod_of_memLp (memLp_eval_pi_rician hκg) (memLp_eval_pi_rician hκh)]
  congr 1; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_eval_pi_rician (φ := fun x : ℝ ↦ x ^ 2) hκg i (by fun_prop),
      integral_eval_pi_rician (φ := fun x : ℝ ↦ x ^ 2) hκh i (by fun_prop)]
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_filter.mp hj).2.ne
    rw [integral_coord_mul_coord_pi_rician hκg hij, integral_coord_mul_coord_pi_rician hκh hij]
    ring

/-- Closed-form average channel gain (`Rician_scaling_law_conven_2`) of the conventional diagonal
RIS architecture in Rician fading channels for $\kappa_{\mathbf{g}}, \kappa_{\mathbf{h}} \ge 0$:
$$\mathfrak{g}_{\mathrm{diag}} = \varrho_t\varrho_r\!\left(N + \frac{\pi^2}{16}N(N-1)
\frac{L_{1/2}^2(-\kappa_{\mathbf{g}}) L_{1/2}^2(-\kappa_{\mathbf{h}})}
{(\kappa_{\mathbf{g}} + 1)(\kappa_{\mathbf{h}} + 1)}\right).$$ -/
theorem avgDiagChannelGain_eq (N : ℕ) (ϱ_t ϱ_r : ℝ) {κ_g κ_h : ℝ}
    (hκg : 0 ≤ κ_g) (hκh : 0 ≤ κ_h) :
    avgDiagChannelGain N ϱ_t ϱ_r κ_g κ_h =
      ϱ_t * ϱ_r *
        ((N : ℝ) +
          Real.pi ^ 2 / 16 * (N : ℝ) * ((N : ℝ) - 1) *
            (Real.laguerreHalf (-κ_g) ^ 2 * Real.laguerreHalf (-κ_h) ^ 2 /
              ((κ_g + 1) * (κ_h + 1)))) := by
  have h1g : 0 < 1 + κ_g := by linarith
  have h1h : 0 < 1 + κ_h := by linarith
  rw [avgDiagChannelGain_eq_sum N ϱ_t ϱ_r hκg hκh,
    integral_sq_ricianAmplitudeMeasure hκg, integral_sq_ricianAmplitudeMeasure hκh,
    integral_id_ricianAmplitudeMeasure hκg, integral_id_ricianAmplitudeMeasure hκh]
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul]
  have hprod :
      Real.sqrt (Real.pi / (4 * (1 + κ_g))) * Real.laguerreHalf (-κ_g) *
        (Real.sqrt (Real.pi / (4 * (1 + κ_h))) * Real.laguerreHalf (-κ_h)) *
        (Real.sqrt (Real.pi / (4 * (1 + κ_g))) * Real.laguerreHalf (-κ_g)) *
        (Real.sqrt (Real.pi / (4 * (1 + κ_h))) * Real.laguerreHalf (-κ_h)) =
        Real.pi ^ 2 / 16 *
          (Real.laguerreHalf (-κ_g) ^ 2 * Real.laguerreHalf (-κ_h) ^ 2 /
            ((κ_g + 1) * (κ_h + 1))) := by
    calc _ = Real.sqrt (Real.pi / (4 * (1 + κ_g))) ^ 2 *
            Real.sqrt (Real.pi / (4 * (1 + κ_h))) ^ 2 *
            (Real.laguerreHalf (-κ_g) ^ 2 * Real.laguerreHalf (-κ_h) ^ 2) := by ring
      _ = (Real.pi / (4 * (1 + κ_g))) * (Real.pi / (4 * (1 + κ_h))) *
            (Real.laguerreHalf (-κ_g) ^ 2 * Real.laguerreHalf (-κ_h) ^ 2) := by
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      _ = _ := by field_simp [h1g.ne', h1h.ne']; ring
  rw [hprod, ← mul_assoc, card_lt_sum_fin N]; ring

private lemma ae_nonneg_pi_rician {N : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) :
    ∀ᵐ a ∂(Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ), ∀ i : Fin N, 0 ≤ a i := by
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκ
  rw [ae_all_iff]; intro i
  have hae : ∀ᵐ x ∂ricianAmplitudeMeasure κ, 0 < x := by
    rw [ricianAmplitudeMeasure_def]; exact ae_pos_riceMeasure _ _
  exact ((measurePreserving_eval (fun _ : Fin N ↦ ricianAmplitudeMeasure κ)
    i).quasiMeasurePreserving.ae hae).mono fun _ ha ↦ ha.le

/-- Dominance of the proposed non-diagonal RIS over the conventional diagonal RIS in average
channel gain (`TAMS.tex:766–768`) for all $N \ge 0$, $\varrho_t, \varrho_r \ge 0$, and
$\kappa_{\mathbf{g}}, \kappa_{\mathbf{h}} \ge 0$:
$$\mathfrak{g}_{\mathrm{diag}} \le \mathfrak{g}_{\mathrm{nond}}.$$ -/
theorem avgDiagChannelGain_le_avgNonDiagChannelGain (N : ℕ) {ϱ_t ϱ_r κ_g κ_h : ℝ}
    (hϱt : 0 ≤ ϱ_t) (hϱr : 0 ≤ ϱ_r) (hκg : 0 ≤ κ_g) (hκh : 0 ≤ κ_h) :
    avgDiagChannelGain N ϱ_t ϱ_r κ_g κ_h ≤ avgNonDiagChannelGain N ϱ_t ϱ_r κ_g κ_h := by
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκg
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκh
  let μ_g := Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ_g
  let μ_h := Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ_h
  rw [avgDiagChannelGain_def, avgNonDiagChannelGain_def, ricianAmplitudePairMeasure_def]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hϱt hϱr)
  refine integral_mono_ae
    (integrable_sq_sum_prod_of_memLp (memLp_eval_pi_rician hκg) (memLp_eval_pi_rician hκh))
    (integrable_sq_sum_prod_of_memLp
      (memLp_orderStatistic_pi_rician hκg) (memLp_orderStatistic_pi_rician hκh)) ?_
  have hae1 := QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst (μ := μ_g) (ν := μ_h))
    (ae_nonneg_pi_rician (N := N) hκg)
  have hae2 := QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd (μ := μ_g) (ν := μ_h))
    (ae_nonneg_pi_rician (N := N) hκh)
  filter_upwards [hae1, hae2] with p hp1 hp2
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp1 i) (hp2 i))
    (sum_mul_le_sum_orderStatistic_mul N p.1 p.2) 2

/-- Order-statistic PDF (`Rician_scaling_law_sort_2` / `Rician_scaling_law_sort_3`) of $a_{(i)}$
under `ricianAmplitudeMeasure κ` for $\kappa \ge 0$ and $x > 0$. -/
theorem orderStatisticPDFReal_ricianAmplitude (N : ℕ) (i : Fin N) {κ x : ℝ}
    (hκ : 0 ≤ κ) (hx : 0 < x) :
    orderStatisticPDFReal N i (cdf (ricianAmplitudeMeasure κ)) (ricianAmplitudePDFReal κ) x =
      orderStatisticCoeff N i *
        (1 - ProbabilityTheory.marcumQ1 (Real.sqrt (2 * κ))
            (Real.sqrt (2 * (1 + κ)) * x)) ^ (i : ℕ) *
        (ProbabilityTheory.marcumQ1 (Real.sqrt (2 * κ))
            (Real.sqrt (2 * (1 + κ)) * x)) ^ (N - 1 - (i : ℕ)) *
        (2 * (1 + κ) * x * Real.exp (-(1 + κ) * x ^ 2 - κ) *
          Real.besselI 0 (2 * Real.sqrt (κ * (1 + κ)) * x)) := by
  rw [orderStatisticPDFReal_def, cdf_ricianAmplitudeMeasure hκ x,
    ricePDFReal_ricianAmplitude hκ hx, sub_sub_cancel]

private lemma integral_Ioi_comp_mul_left_pos {c : ℝ} (hc : 0 < c) (g : ℝ → ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), g (c * x) = c⁻¹ * ∫ u in Set.Ioi (0 : ℝ), g u := by
  have himg : (fun x : ℝ ↦ c * x) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact mul_pos hc hx,
      fun hu ↦ ⟨u / c, div_pos hu hc, mul_div_cancel₀ u hc.ne'⟩⟩
  have hderiv :
      ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ ↦ c * t) c (Set.Ioi 0) x :=
    fun x _ ↦ by simpa using ((hasDerivAt_id x).const_mul c).hasDerivWithinAt
  have hinj : Set.InjOn (fun x : ℝ ↦ c * x) (Set.Ioi 0) :=
    fun _ _ _ _ hxy ↦ mul_left_cancel₀ hc.ne' hxy
  have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g
  rw [himg, abs_of_pos hc] at h
  simp only [smul_eq_mul, MeasureTheory.integral_const_mul] at h
  calc _ = c⁻¹ * (c * ∫ x in Set.Ioi (0 : ℝ), g (c * x)) := by rw [inv_mul_cancel_left₀ hc.ne']
    _ = _ := by rw [← h]

private lemma integral_pow_orderStatistic_ricianAmplitude (N : ℕ) (i : Fin N) (m : ℕ)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ a, TauCeti.orderStatistic i a ^ m ∂(Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ) =
      (orderStatisticCoeff N i * Real.exp (-κ) / Real.sqrt (2 * (1 + κ)) ^ m) *
        ∫ u in Set.Ioi (0 : ℝ),
          u ^ (m + 1) * Real.exp (-u ^ 2 / 2) * Real.besselI 0 (Real.sqrt (2 * κ) * u) *
            (1 - ProbabilityTheory.marcumQ1 (Real.sqrt (2 * κ)) u) ^ (i : ℕ) *
            ProbabilityTheory.marcumQ1 (Real.sqrt (2 * κ)) u ^ (N - 1 - (i : ℕ)) := by
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκ
  have h1 : 0 < 1 + κ := by linarith
  let c : ℝ := Real.sqrt (2 * (1 + κ))
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc2 : c ^ 2 = 2 * (1 + κ) := Real.sq_sqrt (by positivity)
  have hord :=
    integral_orderStatistic_pi_withDensity_eq (E := ℝ) i
      (measurable_ricePDFReal _ _).aemeasurable (fun x ↦ ricePDFReal_nonneg _ _ x)
      (ricianAmplitudeMeasure_eq_withDensity κ) (g := fun x : ℝ ↦ x ^ m) (by fun_prop)
  simp only [smul_eq_mul] at hord
  have hpdf :
      ricePDFReal (Real.sqrt (κ / (1 + κ))) (Real.sqrt (1 / (2 * (1 + κ)))) =
        ricianAmplitudePDFReal κ := rfl
  rw [hpdf] at hord; rw [hord]
  have hzero :
      ∀ x ∈ (Set.Ioi (0 : ℝ))ᶜ,
        orderStatisticPDFReal N i (cdf (ricianAmplitudeMeasure κ))
          (ricianAmplitudePDFReal κ) x * x ^ m = 0 := by
    intro x hx; rw [Set.mem_compl_iff, Set.mem_Ioi, not_lt] at hx
    rw [orderStatisticPDFReal_def, ricianAmplitudePDFReal_def, ricePDFReal_of_nonpos hx]; simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hcongr :
      Set.EqOn
        (fun x : ℝ ↦
          orderStatisticPDFReal N i (cdf (ricianAmplitudeMeasure κ))
            (ricianAmplitudePDFReal κ) x * x ^ m)
        (fun x : ℝ ↦
          (orderStatisticCoeff N i * Real.exp (-κ) * c / c ^ m) *
            ((c * x) ^ (m + 1) * Real.exp (-(c * x) ^ 2 / 2) *
              Real.besselI 0 (Real.sqrt (2 * κ) * (c * x)) *
              (1 - ProbabilityTheory.marcumQ1 (Real.sqrt (2 * κ)) (c * x)) ^ (i : ℕ) *
              ProbabilityTheory.marcumQ1 (Real.sqrt (2 * κ)) (c * x) ^ (N - 1 - (i : ℕ))))
        (Set.Ioi (0 : ℝ)) := by
    intro x hx; rw [Set.mem_Ioi] at hx; dsimp only
    rw [orderStatisticPDFReal_ricianAmplitude N i hκ hx]
    have harg1 : -(1 + κ) * x ^ 2 - κ = -κ + -(c * x) ^ 2 / 2 := by rw [mul_pow, hc2]; ring
    have harg2 : 2 * Real.sqrt (κ * (1 + κ)) * x = Real.sqrt (2 * κ) * (c * x) := by
      have hsq : (2 * Real.sqrt (κ * (1 + κ))) ^ 2 = (Real.sqrt (2 * κ) * c) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hc2]; ring
      rw [(sq_eq_sq₀ (by positivity) (by positivity)).mp hsq]; ring
    have hcoeff : 2 * (1 + κ) * x * x ^ m = c * ((c * x) ^ (m + 1) / c ^ m) := by
      field_simp [hc.ne']
      calc 2 * (1 + κ) * x * x ^ m * c ^ m = c ^ 2 * x ^ (m + 1) * c ^ m := by rw [hc2]; ring
        _ = c * (x * c) ^ (m + 1) := by rw [mul_pow]; ring
    rw [harg1, harg2, Real.exp_add]
    calc _ = (orderStatisticCoeff N i * Real.exp (-κ)) *
            ((2 * (1 + κ) * x * x ^ m) * Real.exp (-(c * x) ^ 2 / 2) *
              Real.besselI 0 (Real.sqrt (2 * κ) * (c * x)) *
              (1 - ProbabilityTheory.marcumQ1 (Real.sqrt (2 * κ)) (c * x)) ^ (i : ℕ) *
              ProbabilityTheory.marcumQ1 (Real.sqrt (2 * κ)) (c * x) ^ (N - 1 - (i : ℕ))) := by ring
      _ = _ := by rw [hcoeff]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_Ioi_comp_mul_left_pos hc
      (fun u : ℝ ↦
        u ^ (m + 1) * Real.exp (-u ^ 2 / 2) * Real.besselI 0 (Real.sqrt (2 * κ) * u) *
          (1 - ProbabilityTheory.marcumQ1 (Real.sqrt (2 * κ)) u) ^ (i : ℕ) *
          ProbabilityTheory.marcumQ1 (Real.sqrt (2 * κ)) u ^ (N - 1 - (i : ℕ)))]
  have hdiv : orderStatisticCoeff N i * Real.exp (-κ) * c / c ^ m * c⁻¹ =
      orderStatisticCoeff N i * Real.exp (-κ) / c ^ m := by
    field_simp [hc.ne']
  calc _ = (orderStatisticCoeff N i * Real.exp (-κ) * c / c ^ m * c⁻¹) *
          ∫ u in Set.Ioi (0 : ℝ),
            u ^ (m + 1) * Real.exp (-u ^ 2 / 2) * Real.besselI 0 (Real.sqrt (2 * κ) * u) *
              (1 - ProbabilityTheory.marcumQ1 (Real.sqrt (2 * κ)) u) ^ (i : ℕ) *
              ProbabilityTheory.marcumQ1 (Real.sqrt (2 * κ)) u ^ (N - 1 - (i : ℕ)) := by ring
    _ = _ := by rw [hdiv]

/-- Exact first-moment integral formula (`Rician_scaling_law_sort_5` / `Rician_scaling_law_sort_7`)
for the $i$-th order statistic of `ricianAmplitudeMeasure κ` ($\kappa \ge 0$). -/
theorem integral_orderStatistic_ricianAmplitude (N : ℕ) (i : Fin N) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ a, TauCeti.orderStatistic i a ∂(Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ) =
      (orderStatisticCoeff N i * Real.exp (-κ) / Real.sqrt (2 * (1 + κ))) *
        ∫ u in Set.Ioi (0 : ℝ),
          u ^ 2 * Real.exp (-u ^ 2 / 2) * Real.besselI 0 (Real.sqrt (2 * κ) * u) *
            (1 - ProbabilityTheory.marcumQ1 (Real.sqrt (2 * κ)) u) ^ (i : ℕ) *
            ProbabilityTheory.marcumQ1 (Real.sqrt (2 * κ)) u ^ (N - 1 - (i : ℕ)) := by
  simpa only [pow_one] using integral_pow_orderStatistic_ricianAmplitude N i 1 hκ

/-- Exact second-moment integral formula (`Rician_scaling_law_sort_6` / `Rician_scaling_law_sort_8`)
for the $i$-th order statistic of `ricianAmplitudeMeasure κ` ($\kappa \ge 0$). -/
theorem integral_sq_orderStatistic_ricianAmplitude (N : ℕ) (i : Fin N) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ a, TauCeti.orderStatistic i a ^ 2 ∂(Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ) =
      (orderStatisticCoeff N i * Real.exp (-κ) / (2 * (1 + κ))) *
        ∫ u in Set.Ioi (0 : ℝ),
          u ^ 3 * Real.exp (-u ^ 2 / 2) * Real.besselI 0 (Real.sqrt (2 * κ) * u) *
            (1 - ProbabilityTheory.marcumQ1 (Real.sqrt (2 * κ)) u) ^ (i : ℕ) *
            ProbabilityTheory.marcumQ1 (Real.sqrt (2 * κ)) u ^ (N - 1 - (i : ℕ)) := by
  have h := integral_pow_orderStatistic_ricianAmplitude N i 2 hκ
  rwa [Real.sq_sqrt (by positivity)] at h

/-- Exact cross-moment expansion of `avgNonDiagChannelGain` preserving the joint expectations
$\mathbb{E}[a_{(i)} a_{(j)}]$ and $\mathbb{E}[b_{(i)} b_{(j)}]$ for $i < j$. -/
theorem avgNonDiagChannelGain_eq_crossMoment (N : ℕ) (ϱ_t ϱ_r : ℝ) {κ_g κ_h : ℝ}
    (hκg : 0 ≤ κ_g) (hκh : 0 ≤ κ_h) :
    avgNonDiagChannelGain N ϱ_t ϱ_r κ_g κ_h =
      let μ_g := Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ_g
      let μ_h := Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ_h
      ϱ_t * ϱ_r *
        ((∑ i : Fin N,
            (∫ a, TauCeti.orderStatistic i a ^ 2 ∂μ_g) *
              (∫ b, TauCeti.orderStatistic i b ^ 2 ∂μ_h)) +
          2 * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
            (∫ a, TauCeti.orderStatistic i a * TauCeti.orderStatistic j a ∂μ_g) *
              (∫ b, TauCeti.orderStatistic i b * TauCeti.orderStatistic j b ∂μ_h)) := by
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκg
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκh
  rw [avgNonDiagChannelGain_def, ricianAmplitudePairMeasure_def,
    integral_sq_sum_prod_of_memLp
      (memLp_orderStatistic_pi_rician hκg) (memLp_orderStatistic_pi_rician hκh)]

private lemma integral_orderStatistic_nonneg {N : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (i : Fin N) :
    0 ≤ ∫ a, TauCeti.orderStatistic i a ∂(Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ) := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_nonneg_pi_rician hκ] with a ha
  rw [TauCeti.orderStatistic_def]; exact ha _

/-- Because order statistics are positively correlated ($\mathbb{E}[a_{(i)}]\mathbb{E}[a_{(j)}] \le
\mathbb{E}[a_{(i)} a_{(j)}]$), the factored cross-moment expression `factoredNonDiagChannelGain`
is a global lower bound on `avgNonDiagChannelGain` for $\varrho_t, \varrho_r, \kappa_{\mathbf{g}},
\kappa_{\mathbf{h}} \ge 0$. -/
theorem factoredNonDiagChannelGain_le_avgNonDiagChannelGain (N : ℕ) {ϱ_t ϱ_r κ_g κ_h : ℝ}
    (hϱt : 0 ≤ ϱ_t) (hϱr : 0 ≤ ϱ_r) (hκg : 0 ≤ κ_g) (hκh : 0 ≤ κ_h) :
    factoredNonDiagChannelGain N ϱ_t ϱ_r κ_g κ_h ≤ avgNonDiagChannelGain N ϱ_t ϱ_r κ_g κ_h := by
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκg
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκh
  let μ_g := Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ_g
  let μ_h := Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ_h
  rw [factoredNonDiagChannelGain_def, avgNonDiagChannelGain_eq_crossMoment N ϱ_t ϱ_r hκg hκh]
  dsimp only
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hϱt hϱr)
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hcov_g := integral_orderStatistic_mul_ge (n :=
    N) (memLp_id_two_ricianAmplitudeMeasure hκg) i j
  have hcov_h := integral_orderStatistic_mul_ge (n :=
    N) (memLp_id_two_ricianAmplitudeMeasure hκh) i j
  have hnn_g := mul_nonneg (integral_orderStatistic_nonneg hκg i)
    (integral_orderStatistic_nonneg hκg j)
  have hnn_h := mul_nonneg (integral_orderStatistic_nonneg hκh i)
    (integral_orderStatistic_nonneg hκh j)
  calc _ = ((∫ a, TauCeti.orderStatistic i a ∂μ_g) * (∫ a, TauCeti.orderStatistic j a ∂μ_g)) *
        ((∫ b, TauCeti.orderStatistic i b ∂μ_h) * (∫ b, TauCeti.orderStatistic j b ∂μ_h)) := by ring
    _ ≤ _ := mul_le_mul hcov_g hcov_h hnn_h (hnn_g.trans hcov_g)

end Papers.arxiv_2203_08184
