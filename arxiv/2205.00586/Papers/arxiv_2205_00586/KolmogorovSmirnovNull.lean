module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. H. Nzokem, V. T. Montshiwa, "Fitting
   Generalized Tempered Stable distribution: Fractional Fourier Transform (FRFT) Approach",
   arXiv:2205.00586 (v2), https://arxiv.org/abs/2205.00586. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00586.KolmogorovSmirnov
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density

/-!
# Fourier Density Link, Distributional CDF Transform, Principal Value Gil-Pelaez, and KS Null Law

Formalization under standard Lean axioms of the Fourier transform of the Generalized Tempered
Stable (GTS) probability density $\mathscr{F}[f]$, its link to the shifted cumulative distribution
Fourier transform, the tempered-distribution Fourier transform $\mathscr{F}[F]$ with Dirac mass
$\pi \mathscr{F}[f](0) \delta_0$, the complex Cauchy principal value Gil-Pelaez CDF inversion
formula (together with non-integrability of the complex integrand at the origin $y = 0$), and the
two-sided Kolmogorov--Smirnov null distribution $D_m \mid H_0$, $p$-value, and exact
distribution-freeness (Kolmogorov--Massey theorem) from Section 5 of A. H. Nzokem and
V. T. Montshiwa, *Fitting Generalized Tempered Stable distribution: Fractional Fourier Transform
(FRFT) Approach* (`arXiv:2205.00586v2`).

## Main declarations

- **Fourier transform of the density, shifted-CDF link, and distributional CDF Fourier transform**:
  `densityFourier`, `densityFourier_def`, `densityFourier_zero_eq_integral`,
  `densityFourier_of_eq_withDensity`, `densityFourier_zero_of_eq_withDensity`,
  `densityFourier_gtsDensity_eq_charFun`, `densityFourier_gtsDensity_zero`,
  `GTSParams.densityFourier_eq_charFun`, `GTSParams.densityFourier_zero`,
  `fourier_gtsCdf_sub_indicator_eq_densityFourier`,
  `GTSParams.fourier_cdf_sub_indicator_eq_densityFourier`, `angularSchwartzFourier`,
  `angularSchwartzFourier_def`, `tendsto_fourier_cdf_temperedDistribution`,
  `tendsto_fourier_gtsCdf_temperedDistribution`,
  `GTSParams.tendsto_fourier_cdf_temperedDistribution`.
- **Complex Cauchy principal value Gil-Pelaez inversion and origin non-integrability**:
  `complexGilPelaezIntegrand`, `complexGilPelaezIntegrand_def`, `complexGilPelaezIntegrand_zero`,
  `re_complexGilPelaezIntegrand`, `pvComplexGilPelaez`, `pvComplexGilPelaez_def`,
  `pvComplexGilPelaez_charFun_eq_real`, `pvComplexGilPelaez_charFun_eq`,
  `im_pvComplexGilPelaez_charFun`, `tendsto_pvComplexGilPelaez_cdf`,
  `tendsto_pvComplexGilPelaez_gtsCdf`, `GTSParams.tendsto_pvComplexGilPelaez_cdf`,
  `not_integrableOn_complexGilPelaezIntegrand_Ioo`, `not_integrable_complexGilPelaezIntegrand`,
  `not_integrable_complexGilPelaezIntegrand_gtsDensity`.
- **Kolmogorov--Smirnov null law, $p$-value, and exact distribution-freeness**:
  `measurable_ksStatistic_cdf`, `ksNullLaw`, `ksNullLaw_def`, `isProbabilityMeasure_ksNullLaw`,
  `universalKsNullLaw`, `universalKsNullLaw_def`, `ksPValue`, `ksPValue_def`, `gtsKsNullLaw`,
  `gtsKsNullLaw_def`, `gtsKsPValue`, `gtsKsPValue_def`, `GTSParams.ksNullLaw`,
  `GTSParams.ksNullLaw_def`, `GTSParams.ksPValue`, `GTSParams.ksPValue_def`, `ksPValue_nonneg`,
  `ksPValue_le_one`, `antitone_ksPValue`, `ksPValue_of_one_le`, `ksPValue_of_neg`,
  `ksStatistic_cdf_quantile_eq`, `ksNullLaw_eq_universalKsNullLaw`, `ksPValue_eq_universal`,
  `hasLaw_ksStatistic_iid`, `hasLaw_ksStatistic_iid_eq_universalKsNullLaw`,
  `probReal_ksStatistic_gt_eq_universalKsPValue`, `gtsKsNullLaw_eq_universalKsNullLaw`,
  `gtsKsPValue_eq_universal`, `GTSParams.ksNullLaw_eq_universal`,
  `GTSParams.ksPValue_eq_universal`, `GTSParams.probReal_ksStatistic_gt_eq_universalKsPValue`.
- **Joint intended-domain non-vacuity witness**: `witness_gts_ks_null_and_pv`.

## Source correspondence

- `arXiv:2205.00586v2`, Section 5:
  - Eq. 5.3: `densityFourier`, `densityFourier_of_eq_withDensity`,
    `densityFourier_gtsDensity_eq_charFun`, `fourier_gtsCdf_sub_indicator_eq_densityFourier`,
    `angularSchwartzFourier`, `tendsto_fourier_cdf_temperedDistribution`,
    `tendsto_fourier_gtsCdf_temperedDistribution`,
    `GTSParams.tendsto_fourier_cdf_temperedDistribution`.
  - Eq. 5.4: `complexGilPelaezIntegrand`, `pvComplexGilPelaez`,
    `pvComplexGilPelaez_charFun_eq`, `im_pvComplexGilPelaez_charFun`,
    `tendsto_pvComplexGilPelaez_cdf`, `tendsto_pvComplexGilPelaez_gtsCdf`,
    `not_integrableOn_complexGilPelaezIntegrand_Ioo`, `not_integrable_complexGilPelaezIntegrand`.
  - Eq. 5.5 and distribution-freeness under $H_0$ (p. 17, citing Massey 1951):
    `ksNullLaw`, `universalKsNullLaw`, `ksPValue`, `gtsKsNullLaw`, `gtsKsPValue`,
    `ksStatistic_cdf_quantile_eq`, `ksNullLaw_eq_universalKsNullLaw`, `ksPValue_eq_universal`,
    `hasLaw_ksStatistic_iid_eq_universalKsNullLaw`,
    `probReal_ksStatistic_gt_eq_universalKsPValue`, `gtsKsNullLaw_eq_universalKsNullLaw`,
    `gtsKsPValue_eq_universal`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory SchwartzMap Set Topology
open scoped Distribution ENNReal FourierTransform NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2205_00586

/-! ### Fourier Transform of the GTS Density and Shifted-CDF Link -/

section DensityFourier

/-- Fourier transform $\mathscr{F}[f](y) = \int_{-\infty}^{+\infty} f(t) e^{-i y t}\,\mathrm{d}t$
of a real-valued function $f : \mathbb{R} \to \mathbb{R}$. -/
def densityFourier (f : ℝ → ℝ) (y : ℝ) : ℂ :=
  ∫ t : ℝ, (f t : ℂ) * Complex.exp (-Complex.I * y * t)

/-- Definitional unfolding of `densityFourier`. -/
theorem densityFourier_def (f : ℝ → ℝ) (y : ℝ) :
    densityFourier f y = ∫ t : ℝ, (f t : ℂ) * Complex.exp (-Complex.I * y * t) := by rfl

/-- Evaluation of `densityFourier` at `y = 0` as the coerced Lebesgue integral of `f`. -/
theorem densityFourier_zero_eq_integral (f : ℝ → ℝ) :
    densityFourier f 0 = ((∫ t : ℝ, f t : ℝ) : ℂ) := by
  rw [densityFourier_def]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  exact integral_ofReal

/-- **Identification of `densityFourier` with the reflected characteristic function**: whenever a
measure `ν` on `ℝ` has nonnegative measurable Lebesgue density `f`, `densityFourier f y` equals
`charFun ν (-y)`. -/
theorem densityFourier_of_eq_withDensity {ν : Measure ℝ} {f : ℝ → ℝ}
    (hν : ν = volume.withDensity (fun t ↦ ENNReal.ofReal (f t))) (hf : Measurable f)
    (hnn : ∀ t : ℝ, 0 ≤ f t) (y : ℝ) : densityFourier f y = charFun ν (-y) := by
  rw [charFun_apply_real, hν,
    TauCeti.Probability.integral_withDensity_ofReal hf.aemeasurable (ae_of_all _ hnn),
    densityFourier_def]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only; rw [Complex.real_smul]; congr 1; congr 1; push_cast; ring

/-- Unit normalization `densityFourier f 0 = 1` for the Lebesgue density `f` of a Borel
probability measure `ν`. -/
theorem densityFourier_zero_of_eq_withDensity {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} (hν : ν = volume.withDensity (fun t ↦ ENNReal.ofReal (f t))) (hf : Measurable f)
    (hnn : ∀ t : ℝ, 0 ≤ f t) : densityFourier f 0 = 1 := by
  rw [densityFourier_of_eq_withDensity hν hf hnn 0, neg_zero, charFun_zero, probReal_univ,
    Complex.ofReal_one]

/-- **Fourier transform of `gtsDensity`**: whenever `(0 < β₊ ∧ 0 < α₊) ∨ (0 < β₋ ∧ 0 < α₋)` in
the finite-variation regime, `densityFourier (gtsDensity ...) y = charFun (gtsMeasure ...) (-y)`.
-/
theorem densityFourier_gtsDensity_eq_charFun (μ : ℝ) {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (hact : (0 < βPos ∧ 0 < αPos) ∨ (0 < βNeg ∧ 0 < αNeg)) (y : ℝ) :
    densityFourier (gtsDensity μ βPos βNeg αPos αNeg lamPos lamNeg) y =
      charFun (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) (-y) := by
  obtain ⟨_, hwith, hcont, _, hbound⟩ :=
    hasPDF_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hact
  exact densityFourier_of_eq_withDensity hwith hcont.measurable (fun t ↦ (hbound t).1) y

/-- Unit normalization `densityFourier (gtsDensity ...) 0 = 1` whenever at least one side has
infinite jump activity in the finite-variation regime. -/
theorem densityFourier_gtsDensity_zero (μ : ℝ) {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (hact : (0 < βPos ∧ 0 < αPos) ∨ (0 < βNeg ∧ 0 < αNeg)) :
    densityFourier (gtsDensity μ βPos βNeg αPos αNeg lamPos lamNeg) 0 = 1 := by
  have : IsProbabilityMeasure (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) :=
    isProbabilityMeasure_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  rw [densityFourier_gtsDensity_eq_charFun μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hact 0,
    neg_zero, charFun_zero, probReal_univ, Complex.ofReal_one]

/-- Identification `densityFourier p.density y = charFun p.measure (-y)` for `p : GTSParams`. -/
theorem GTSParams.densityFourier_eq_charFun (p : GTSParams)
    (hact : (0 < p.βPos ∧ 0 < p.αPos) ∨ (0 < p.βNeg ∧ 0 < p.αNeg)) (y : ℝ) :
    densityFourier p.density y = charFun p.measure (-y) := by
  rw [GTSParams.density_def, GTSParams.measure_def]
  exact densityFourier_gtsDensity_eq_charFun p.μ p.βPos_lt_one p.βNeg_lt_one p.αPos_nonneg
    p.αNeg_nonneg p.lamPos_pos p.lamNeg_pos hact y

/-- Unit normalization `densityFourier p.density 0 = 1` for `p : GTSParams`. -/
theorem GTSParams.densityFourier_zero (p : GTSParams)
    (hact : (0 < p.βPos ∧ 0 < p.αPos) ∨ (0 < p.βNeg ∧ 0 < p.αNeg)) :
    densityFourier p.density 0 = 1 := by
  rw [GTSParams.density_def]
  exact densityFourier_gtsDensity_zero p.μ p.βPos_lt_one p.βNeg_lt_one p.αPos_nonneg p.αNeg_nonneg
    p.lamPos_pos p.lamNeg_pos hact

/-- **Fourier transform of the shifted GTS CDF in terms of $\mathscr{F}[f]$**: whenever
`(0 < β₊ ∧ 0 < α₊) ∨ (0 < β₋ ∧ 0 < α₋)` in the finite-variation regime and `y ≠ 0`,
`∫ s, exp(-i y s) (F(s) - 1_{[0, ∞)}(s)) ds = (ℱ[f](y) - ℱ[f](0)) / (i y)`. -/
theorem fourier_gtsCdf_sub_indicator_eq_densityFourier (μ : ℝ)
    {βPos βNeg αPos αNeg lamPos lamNeg : ℝ} (hβPos : βPos < 1) (hβNeg : βNeg < 1)
    (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg) (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (hact : (0 < βPos ∧ 0 < αPos) ∨ (0 < βNeg ∧ 0 < αNeg)) {y : ℝ} (hy : y ≠ 0) :
    ∫ s : ℝ, Complex.exp (-Complex.I * y * s) *
      ((gtsCdf μ βPos βNeg αPos αNeg lamPos lamNeg s -
        (Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) s : ℝ) : ℂ) =
      (densityFourier (gtsDensity μ βPos βNeg αPos αNeg lamPos lamNeg) y -
        densityFourier (gtsDensity μ βPos βNeg αPos αNeg lamPos lamNeg) 0) / (Complex.I * y) := by
  rw [fourier_gtsCdf_sub_indicator_eq μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hy,
    densityFourier_gtsDensity_eq_charFun μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hact y,
    densityFourier_gtsDensity_zero μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hact]

/-- Shifted-CDF Fourier identity in terms of `densityFourier p.density` for `p : GTSParams`. -/
theorem GTSParams.fourier_cdf_sub_indicator_eq_densityFourier (p : GTSParams)
    (hact : (0 < p.βPos ∧ 0 < p.αPos) ∨ (0 < p.βNeg ∧ 0 < p.αNeg)) {y : ℝ} (hy : y ≠ 0) :
    ∫ s : ℝ, Complex.exp (-Complex.I * y * s) *
      ((p.cdf s - (Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) s : ℝ) : ℂ) =
      (densityFourier p.density y - densityFourier p.density 0) / (Complex.I * y) := by
  rw [GTSParams.density_def, show p.cdf = _ from funext p.cdf_eq_gtsCdf]
  exact fourier_gtsCdf_sub_indicator_eq_densityFourier p.μ p.βPos_lt_one p.βNeg_lt_one
    p.αPos_nonneg p.αNeg_nonneg p.lamPos_pos p.lamNeg_pos hact hy

end DensityFourier

/-! ### Tempered-Distribution Fourier Transform of a Cumulative Distribution Function -/

section DistributionalCdfFourier

/-- Angular Fourier transform $\int_{-\infty}^{+\infty} \varphi(y) e^{-i y s}\,\mathrm{d}y$ of a
Schwartz test function $\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
def angularSchwartzFourier (φ : 𝓢(ℝ, ℂ)) (s : ℝ) : ℂ :=
  ∫ y : ℝ, φ y * Complex.exp (-Complex.I * y * s)

/-- Definitional unfolding of `angularSchwartzFourier`. -/
theorem angularSchwartzFourier_def (φ : 𝓢(ℝ, ℂ)) (s : ℝ) :
    angularSchwartzFourier φ s = ∫ y : ℝ, φ y * Complex.exp (-Complex.I * y * s) := by rfl

private lemma norm_cexp_neg_I_mul_mul (y s : ℝ) :
    ‖Complex.exp (-Complex.I * (y : ℂ) * (s : ℂ))‖ = 1 := by
  rw [show -Complex.I * (y : ℂ) * (s : ℂ) = ((-(y * s) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-(y * s))

private lemma integrable_mul_cexp_neg_I {f : ℝ → ℂ} (hf : Integrable f volume) (s : ℝ) :
    Integrable (fun y : ℝ ↦ f y * Complex.exp (-Complex.I * y * s)) volume :=
  hf.norm.mono' (hf.aestronglyMeasurable.mul (by fun_prop))
    (ae_of_all _ fun y ↦ by rw [norm_mul, norm_cexp_neg_I_mul_mul, mul_one])

private lemma angularSchwartzFourier_eq_fourier (φ : 𝓢(ℝ, ℂ)) (s : ℝ) :
    angularSchwartzFourier φ s = (𝓕 φ) (s / (2 * Real.pi)) := by
  rw [angularSchwartzFourier_def, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have hexp : ((-2 * Real.pi * y * (s / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I =
      -Complex.I * (y : ℂ) * (s : ℂ) := by
    have h1 : -2 * Real.pi * y * (s / (2 * Real.pi)) = -(y * s) := by field_simp [hpi]
    rw [h1]; push_cast; ring
  rw [smul_eq_mul, hexp, mul_comm]

private lemma integrable_angularSchwartzFourier (φ : 𝓢(ℝ, ℂ)) :
    Integrable (angularSchwartzFourier φ) volume := by
  have hfun : angularSchwartzFourier φ = fun s : ℝ ↦ (𝓕 φ) (s / (2 * Real.pi)) :=
    funext (angularSchwartzFourier_eq_fourier φ)
  rw [hfun]
  exact (𝓕 φ).integrable.comp_div (by positivity)

private lemma integral_angularSchwartzFourier (φ : 𝓢(ℝ, ℂ)) :
    ∫ s : ℝ, angularSchwartzFourier φ s = 2 * (Real.pi : ℂ) * φ 0 := by
  simp_rw [angularSchwartzFourier_eq_fourier φ]
  rw [Measure.integral_comp_div ((𝓕 φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (2 * Real.pi),
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  have hinv : 𝓕⁻ (𝓕 (φ : ℝ → ℂ)) 0 = φ 0 :=
    congr_fun (Continuous.fourierInv_fourier_eq φ.continuous φ.integrable
      (by rw [← SchwartzMap.fourier_coe]; exact (𝓕 φ).integrable)) 0
  have h0 : 𝓕⁻ (𝓕 (φ : ℝ → ℂ)) 0 = ∫ u : ℝ, (𝓕 φ) u := by
    rw [Real.fourierInv_eq']
    simp [SchwartzMap.fourier_coe]
  rw [← h0, hinv]

private lemma tendsto_integral_abs_ge_of_integrable {g : ℝ → ℂ} (hg : Integrable g volume) :
    Tendsto (fun ε : ℝ ↦ ∫ y in {y : ℝ | ε ≤ |y|}, g y)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ y : ℝ, g y)) := by
  have hs : ∀ ε : ℝ, MeasurableSet {y : ℝ | ε ≤ |y|} :=
    fun _ ↦ (isClosed_le continuous_const continuous_abs).measurableSet
  simp_rw [← integral_indicator (hs _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖g y‖)
    (Eventually.of_forall fun ε ↦ hg.aestronglyMeasurable.indicator (hs ε))
    (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ norm_indicator_le_norm_self _ _)
    hg.norm ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (abs_pos.mpr hy)] with ε hε
  exact (Set.indicator_of_mem hε.2.le g).symm

private lemma integral_pv_even_eq_zero (φ : 𝓢(ℝ, ℂ)) (ε : ℝ) :
    ∫ y in {y : ℝ | ε ≤ |y|}, ((φ y + φ (-y)) / 2) / (Complex.I * y) = 0 := by
  have hs : MeasurableSet {y : ℝ | ε ≤ |y|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  let G : ℝ → ℂ := ({y : ℝ | ε ≤ |y|}).indicator
    fun y : ℝ ↦ ((φ y + φ (-y)) / 2) / (Complex.I * y)
  rw [← integral_indicator hs]
  have hodd : ∀ y : ℝ, G (-y) = -G y := fun y ↦ by
    by_cases hy : ε ≤ |y|
    · have hny : -y ∈ {u : ℝ | ε ≤ |u|} := by simpa [abs_neg] using hy
      have hy' : y ∈ {u : ℝ | ε ≤ |u|} := hy
      simp only [G, Set.indicator_of_mem hny, Set.indicator_of_mem hy', neg_neg,
        Complex.ofReal_neg, mul_neg, div_neg]
      ring
    · have hny : -y ∉ {u : ℝ | ε ≤ |u|} := by simpa [abs_neg] using hy
      have hy' : y ∉ {u : ℝ | ε ≤ |u|} := hy
      simp [G, Set.indicator_of_notMem hny, Set.indicator_of_notMem hy']
  have hneg : ∫ y : ℝ, G (-y) = ∫ y : ℝ, G y := integral_neg_eq_self G volume
  simp_rw [hodd, integral_neg] at hneg
  change ∫ y : ℝ, G y = 0
  have h2 : (2 : ℂ) * (∫ y : ℝ, G y) = 0 := by
    calc (2 : ℂ) * (∫ y : ℝ, G y) = (∫ y : ℝ, G y) - -(∫ y : ℝ, G y) := by ring
      _ = (∫ y : ℝ, G y) - (∫ y : ℝ, G y) := by rw [hneg]
      _ = 0 := sub_self _
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma integral_comp_neg_cexp_schwartz (φ : 𝓢(ℝ, ℂ)) (s : ℝ) :
    ∫ y : ℝ, φ (-y) * Complex.exp (-Complex.I * y * s) = angularSchwartzFourier φ (-s) := by
  rw [← integral_neg_eq_self (fun y : ℝ ↦ φ (-y) * Complex.exp (-Complex.I * y * s)) volume,
    angularSchwartzFourier_def]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [neg_neg, Complex.ofReal_neg]; congr 2; ring

private lemma integral_Ici_even_angularSchwartzFourier (φ : 𝓢(ℝ, ℂ)) :
    ∫ s in Set.Ici (0 : ℝ), (angularSchwartzFourier φ s + angularSchwartzFourier φ (-s)) / 2 =
      (Real.pi : ℂ) * φ 0 := by
  let H : ℝ → ℂ := fun s ↦ (angularSchwartzFourier φ s + angularSchwartzFourier φ (-s)) / 2
  have hF_int := integrable_angularSchwartzFourier φ
  have hH_int : Integrable H volume := (hF_int.add hF_int.comp_neg).div_const 2
  have hH_all : ∫ s : ℝ, H s = 2 * (Real.pi : ℂ) * φ 0 := by
    simp only [H, div_eq_mul_inv, mul_comm _ (2 : ℂ)⁻¹]
    rw [integral_const_mul, integral_add hF_int hF_int.comp_neg,
      integral_neg_eq_self (angularSchwartzFourier φ) volume, integral_angularSchwartzFourier]
    ring
  have hcompl := integral_add_compl (s := Set.Ici (0 : ℝ)) measurableSet_Ici hH_int
  rw [Set.compl_Ici] at hcompl
  have hsym : ∫ s in Set.Iio (0 : ℝ), H s = ∫ s in Set.Ici (0 : ℝ), H s := by
    rw [← integral_indicator measurableSet_Iio,
      ← integral_neg_eq_self (Set.indicator (Set.Iio (0 : ℝ)) H) volume]
    have hpt : (fun s : ℝ ↦ (Set.Iio (0 : ℝ)).indicator H (-s)) =
        (Set.Ioi (0 : ℝ)).indicator H := by
      ext s
      have hH_even : H (-s) = H s := by simp only [H, neg_neg]; ring
      by_cases hs : 0 < s
      · have hns : -s ∈ Set.Iio (0 : ℝ) := neg_lt_zero.mpr hs
        rw [Set.indicator_of_mem hns, Set.indicator_of_mem hs, hH_even]
      · have hns : -s ∉ Set.Iio (0 : ℝ) := fun h ↦ hs (neg_lt_zero.mp h)
        rw [Set.indicator_of_notMem hns, Set.indicator_of_notMem hs]
    rw [hpt, integral_indicator measurableSet_Ioi, setIntegral_congr_set Ioi_ae_eq_Ici]
  rw [hsym, hH_all] at hcompl
  change ∫ s in Set.Ici (0 : ℝ), H s = (Real.pi : ℂ) * φ 0
  have h2 : (2 : ℂ) * ∫ s in Set.Ici (0 : ℝ), H s = 2 * (Real.pi : ℂ) * φ 0 := by
    calc (2 : ℂ) * ∫ s in Set.Ici (0 : ℝ), H s
        = (∫ s in Set.Ici (0 : ℝ), H s) + (∫ s in Set.Ici (0 : ℝ), H s) := two_mul _
      _ = 2 * (Real.pi : ℂ) * φ 0 := hcompl
  exact mul_left_cancel₀ two_ne_zero (by simpa [mul_assoc] using h2)

private lemma integrable_odd_schwartz_quotient (φ : 𝓢(ℝ, ℂ)) :
    Integrable (fun y : ℝ ↦ ((φ y - φ (-y)) / 2) / (Complex.I * y)) volume := by
  let φOdd : ℝ → ℂ := fun y ↦ (φ y - φ (-y)) / 2
  let q : ℝ → ℂ := fun y ↦ φOdd y / (Complex.I * y)
  have hφOdd_diff : Differentiable ℝ φOdd :=
    (φ.differentiable.sub (φ.differentiable.comp differentiable_neg)).div_const 2
  have hφOdd_int : Integrable φOdd volume :=
    (φ.integrable.sub φ.integrable.comp_neg).div_const 2
  have hφOdd0 : φOdd 0 = 0 := by simp [φOdd]
  have hslope : Tendsto q (𝓝[≠] (0 : ℝ)) (𝓝 (deriv φOdd 0 / Complex.I)) := by
    have h0 := (hφOdd_diff.differentiableAt (x := 0)).hasDerivAt.tendsto_slope_zero
    have h1 := h0.div_const Complex.I
    refine h1.congr fun y ↦ ?_
    simp only [zero_add, hφOdd0, sub_zero, Complex.real_smul, Complex.ofReal_inv, q,
      div_eq_mul_inv, mul_inv]
    ring
  let qExt : ℝ → ℂ := fun y ↦ if y = 0 then deriv φOdd 0 / Complex.I else q y
  have hqExt_cont : Continuous qExt := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    by_cases hx : x = 0
    · rw [hx, continuousAt_iff_punctured_nhds]
      refine (by simpa [qExt] using hslope : Tendsto q _ (𝓝 (qExt 0))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
      simp [qExt, hy]
    · have hq_cont : ContinuousAt q x := by
        refine hφOdd_diff.continuous.continuousAt.div (by fun_prop) ?_
        exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hx)
      refine hq_cont.congr ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y (hy : y ≠ 0)
      simp [qExt, hy]
  have hIcc : IntegrableOn qExt (Set.Icc (-1 : ℝ) 1) volume := hqExt_cont.integrableOn_Icc
  have hcompl : IntegrableOn qExt (Set.Icc (-1 : ℝ) 1)ᶜ volume := by
    refine (hφOdd_int.norm.integrableOn (s := (Set.Icc (-1 : ℝ) 1)ᶜ)).mono'
      hqExt_cont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with y hy
    have habs : 1 < |y| := by
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hy
      rcases hy with h | h
      · linarith [neg_abs_le y]
      · linarith [le_abs_self y]
    have hy0 : y ≠ 0 := abs_pos.mp (zero_lt_one.trans habs)
    simp only [qExt, hy0, ↓reduceIte, q, norm_div, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact div_le_self (norm_nonneg _) habs.le
  have hqExt_int : Integrable qExt volume :=
    integrableOn_univ.mp
      (by rw [← Set.union_compl_self (Set.Icc (-1 : ℝ) 1)]; exact hIcc.union hcompl)
  refine hqExt_int.congr ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y (hy : y ≠ 0)
  simp [qExt, q, φOdd, hy]

private lemma integral_Ioc_cexp_neg_I {R y : ℝ} (hR : 0 ≤ R) (hy : y ≠ 0) :
    ∫ s in Set.Ioc 0 R, Complex.exp (-Complex.I * y * s) =
      (1 - Complex.exp (-Complex.I * y * R)) / (Complex.I * y) := by
  have hderiv : ∀ s ∈ Set.uIcc 0 R,
      HasDerivAt (fun w : ℝ ↦ Complex.exp (-Complex.I * y * w) / (-Complex.I * y))
        (Complex.exp (-Complex.I * y * s)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun w : ℝ ↦ -Complex.I * (y : ℂ) * (w : ℂ)) (-Complex.I * y) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-Complex.I * (y : ℂ))
    convert h1.cexp.div_const (-Complex.I * (y : ℂ)) using 1
    field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hy]
  rw [← intervalIntegral.integral_of_le hR,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun w : ℝ ↦ Complex.exp (-Complex.I * y * w)).intervalIntegrable
        0 R)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]; ring

private lemma integral_odd_schwartz_quotient_eq (φ : 𝓢(ℝ, ℂ)) :
    ∫ y : ℝ, ((φ y - φ (-y)) / 2) / (Complex.I * y) =
      ∫ s in Set.Ici (0 : ℝ), (angularSchwartzFourier φ s - angularSchwartzFourier φ (-s)) / 2 := by
  let φOdd : ℝ → ℂ := fun y ↦ (φ y - φ (-y)) / 2
  let q : ℝ → ℂ := fun y ↦ φOdd y / (Complex.I * y)
  let Hodd : ℝ → ℂ := fun s ↦ (angularSchwartzFourier φ s - angularSchwartzFourier φ (-s)) / 2
  have hφOdd_int : Integrable φOdd volume :=
    (φ.integrable.sub φ.integrable.comp_neg).div_const 2
  have hq_int : Integrable q volume := integrable_odd_schwartz_quotient φ
  have hF_int := integrable_angularSchwartzFourier φ
  have hHodd_int : Integrable Hodd volume := (hF_int.sub hF_int.comp_neg).div_const 2
  have hHodd_eq : ∀ s : ℝ, ∫ y : ℝ, φOdd y * Complex.exp (-Complex.I * y * s) = Hodd s := by
    intro s
    have heq : (fun y : ℝ ↦ φOdd y * Complex.exp (-Complex.I * y * s)) =
        fun y : ℝ ↦ (φ y * Complex.exp (-Complex.I * y * s) -
          φ (-y) * Complex.exp (-Complex.I * y * s)) / 2 := by
      ext y; dsimp only [φOdd]; ring
    rw [heq, integral_div, integral_sub (integrable_mul_cexp_neg_I φ.integrable s)
      (integrable_mul_cexp_neg_I φ.integrable.comp_neg s),
      ← angularSchwartzFourier_def, integral_comp_neg_cexp_schwartz]
  have hstep : ∀ {R : ℝ}, 0 < R →
      ∫ s in (0 : ℝ)..R, Hodd s =
        (∫ y : ℝ, q y) - ∫ y : ℝ, 𝐞 (-(y * (R / (2 * Real.pi)))) • q y := by
    intro R hR
    let μs := volume.restrict (Set.Ioc 0 R)
    let K : ℝ × ℝ → ℂ := fun p ↦ φOdd p.2 * Complex.exp (-Complex.I * p.2 * p.1)
    have hK_cont : Continuous K :=
      ((φ.continuous.sub (φ.continuous.comp continuous_neg)).div_const 2 |>.comp
        continuous_snd).mul (by fun_prop)
    have hK_int : Integrable K (μs.prod volume) := by
      rw [integrable_prod_iff hK_cont.aestronglyMeasurable]
      refine ⟨ae_of_all _ fun s ↦ integrable_mul_cexp_neg_I hφOdd_int s, ?_⟩
      have hnorm : (fun s : ℝ ↦ ∫ y : ℝ, ‖K (s, y)‖) = fun _ : ℝ ↦ ∫ y : ℝ, ‖φOdd y‖ := by
        ext s; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only [K]; rw [norm_mul, norm_cexp_neg_I_mul_mul, mul_one]
      rw [hnorm]
      exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hfub : ∫ s in Set.Ioc 0 R, Hodd s =
        ∫ y : ℝ, ∫ s in Set.Ioc 0 R, φOdd y * Complex.exp (-Complex.I * y * s) := by
      simp_rw [← hHodd_eq]
      exact (integral_prod K hK_int).symm.trans (integral_prod_symm K hK_int)
    rw [intervalIntegral.integral_of_le hR.le, hfub]
    have hchar : ∀ y : ℝ, (𝐞 (-(y * (R / (2 * Real.pi)))) : ℂ) =
        Complex.exp (-Complex.I * y * R) := fun y ↦ by
      rw [Real.fourierChar_apply]
      congr 1
      have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
      have h1 : 2 * Real.pi * -(y * (R / (2 * Real.pi))) = -(y * R) := by field_simp [hpi]
      rw [h1]; push_cast; ring
    have hae :
        (fun y : ℝ ↦ ∫ s in Set.Ioc 0 R, φOdd y * Complex.exp (-Complex.I * y * s)) =ᵐ[volume]
          fun y : ℝ ↦ q y - q y * Complex.exp (-Complex.I * y * R) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y (hy : y ≠ 0)
      rw [integral_const_mul, integral_Ioc_cexp_neg_I hR.le hy]
      dsimp only [q]; ring
    rw [integral_congr_ae hae, integral_sub hq_int (integrable_mul_cexp_neg_I hq_int R)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    change q y * Complex.exp (-Complex.I * y * R) = (𝐞 (-(y * (R / (2 * Real.pi)))) : ℂ) * q y
    rw [hchar y, mul_comm]
  have hlim_lhs : Tendsto (fun R : ℝ ↦ ∫ s in (0 : ℝ)..R, Hodd s)
      atTop (𝓝 (∫ s in Set.Ici (0 : ℝ), Hodd s)) := by
    rw [← setIntegral_congr_set Ioi_ae_eq_Ici]
    exact intervalIntegral_tendsto_integral_Ioi 0 hHodd_int.integrableOn tendsto_id
  have hrl : Tendsto (fun R : ℝ ↦ ∫ y : ℝ, 𝐞 (-(y * (R / (2 * Real.pi)))) • q y)
      atTop (𝓝 0) := by
    have hco : Tendsto (fun w : ℝ ↦ ∫ y : ℝ, 𝐞 (-(y * w)) • q y) atTop (𝓝 0) :=
      (Real.tendsto_integral_exp_smul_cocompact q).mono_left
        (cocompact_eq_atBot_atTop (α := ℝ) ▸ le_sup_right)
    exact hco.comp (tendsto_id.atTop_div_const (by positivity : (0 : ℝ) < 2 * Real.pi))
  have hlim_rhs : Tendsto (fun R : ℝ ↦ ∫ s in (0 : ℝ)..R, Hodd s)
      atTop (𝓝 (∫ y : ℝ, q y)) := by
    have hsub : Tendsto
        (fun R : ℝ ↦ (∫ y : ℝ, q y) - ∫ y : ℝ, 𝐞 (-(y * (R / (2 * Real.pi)))) • q y)
        atTop (𝓝 (∫ y : ℝ, q y)) := by
      simpa using tendsto_const_nhds.sub hrl
    refine hsub.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
    exact (hstep hR).symm
  exact tendsto_nhds_unique hlim_rhs hlim_lhs

private lemma tendsto_pv_inv_iy_add_pi_delta (φ : 𝓢(ℝ, ℂ)) :
    Tendsto
      (fun ε : ℝ ↦
        (∫ y in {y : ℝ | ε ≤ |y|}, φ y / (Complex.I * y)) +
          (Real.pi : ℂ) * TemperedDistribution.delta (0 : ℝ) φ)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ s in Set.Ici (0 : ℝ), angularSchwartzFourier φ s)) := by
  let q : ℝ → ℂ := fun y ↦ ((φ y - φ (-y)) / 2) / (Complex.I * y)
  have hq_int : Integrable q volume := integrable_odd_schwartz_quotient φ
  have hq_lim := (tendsto_integral_abs_ge_of_integrable hq_int).add_const
    ((Real.pi : ℂ) * TemperedDistribution.delta (0 : ℝ) φ)
  have hF_int := integrable_angularSchwartzFourier φ
  let Hodd : ℝ → ℂ := fun s ↦ (angularSchwartzFourier φ s - angularSchwartzFourier φ (-s)) / 2
  let Heven : ℝ → ℂ := fun s ↦ (angularSchwartzFourier φ s + angularSchwartzFourier φ (-s)) / 2
  have hHodd_int : Integrable Hodd volume := (hF_int.sub hF_int.comp_neg).div_const 2
  have hHeven_int : Integrable Heven volume := (hF_int.add hF_int.comp_neg).div_const 2
  have hrhs : (∫ y : ℝ, q y) + (Real.pi : ℂ) * TemperedDistribution.delta (0 : ℝ) φ =
      ∫ s in Set.Ici (0 : ℝ), angularSchwartzFourier φ s := by
    rw [TemperedDistribution.delta_apply, integral_odd_schwartz_quotient_eq φ,
      ← integral_Ici_even_angularSchwartzFourier φ]
    change (∫ s in Set.Ici (0 : ℝ), Hodd s) + (∫ s in Set.Ici (0 : ℝ), Heven s) =
      ∫ s in Set.Ici (0 : ℝ), angularSchwartzFourier φ s
    rw [← integral_add hHodd_int.integrableOn hHeven_int.integrableOn]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only [Hodd, Heven]; ring
  rw [← hrhs]
  refine hq_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hs : MeasurableSet {y : ℝ | ε ≤ |y|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  let qEven : ℝ → ℂ := fun y ↦ ((φ y + φ (-y)) / 2) / (Complex.I * y)
  have hφEven_int : Integrable (fun y : ℝ ↦ (φ y + φ (-y)) / 2) volume :=
    (φ.integrable.add φ.integrable.comp_neg).div_const 2
  have hqEven_int : IntegrableOn qEven {y : ℝ | ε ≤ |y|} volume := by
    refine ((hφEven_int.norm.const_mul ε⁻¹).integrableOn (s := {y : ℝ | ε ≤ |y|})).mono'
      ((((φ.continuous.add (φ.continuous.comp continuous_neg)).div_const 2).measurable.div
        (by fun_prop : Measurable fun y : ℝ ↦ Complex.I * (y : ℂ))).aestronglyMeasurable.restrict)
      ?_
    filter_upwards [ae_restrict_mem hs] with y (hy : ε ≤ |y|)
    dsimp only [qEven]
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      div_eq_mul_inv, mul_comm _ (|y|)⁻¹]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hε hy) (norm_nonneg _)
  have hsum : ∫ y in {y : ℝ | ε ≤ |y|}, φ y / (Complex.I * y) =
      (∫ y in {y : ℝ | ε ≤ |y|}, qEven y) + ∫ y in {y : ℝ | ε ≤ |y|}, q y := by
    rw [← integral_add hqEven_int hq_int.integrableOn]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [qEven, q]; simp only [div_eq_mul_inv]; ring
  rw [hsum, integral_pv_even_eq_zero φ ε, zero_add]

/-- **Tempered-distribution Fourier transform of a cumulative distribution function**: for any
Borel probability measure `ν` on `ℝ` with finite first moment `Integrable id ν` and any Schwartz
test function `φ ∈ 𝓢(ℝ, ℂ)`, the regularized principal value pairing of `(charFun ν (-y)) / (i y)`
plus `π δ₀(φ)` converges as `ε → 0⁺` to `∫ s, cdf ν s * angularSchwartzFourier φ s ds`. -/
theorem tendsto_fourier_cdf_temperedDistribution (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hint : Integrable id ν) (φ : 𝓢(ℝ, ℂ)) :
    Tendsto
      (fun ε : ℝ ↦
        (∫ y in {y : ℝ | ε ≤ |y|}, (charFun ν (-y) / (Complex.I * y)) * φ y) +
          (Real.pi : ℂ) * TemperedDistribution.delta (0 : ℝ) φ)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ s : ℝ, (ProbabilityTheory.cdf ν s : ℂ) * angularSchwartzFourier φ s)) := by
  let g : ℝ → ℝ := fun s ↦
    ProbabilityTheory.cdf ν s - (Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) s
  have hg_int : Integrable g volume := integrable_cdf_sub_indicator ν hint
  have hg_meas : Measurable g :=
    (monotone_cdf ν).measurable.sub (measurable_const.indicator measurableSet_Ici)
  let P : ℝ × ℝ → ℂ := fun p ↦ (g p.1 : ℂ) * (φ p.2 * Complex.exp (-Complex.I * p.2 * p.1))
  have hP_meas : Measurable P :=
    (Complex.continuous_ofReal.measurable.comp (hg_meas.comp measurable_fst)).mul
      ((φ.continuous.measurable.comp measurable_snd).mul
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦
          Complex.exp (-Complex.I * (p.2 : ℂ) * (p.1 : ℂ))).measurable)
  have hP_int : Integrable P (volume.prod volume) := by
    rw [integrable_prod_iff hP_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun s ↦ (integrable_mul_cexp_neg_I φ.integrable s).const_mul (g s : ℂ),
      ?_⟩
    have hnorm : (fun s : ℝ ↦ ∫ y : ℝ, ‖P (s, y)‖) =
        fun s : ℝ ↦ ‖g s‖ * ∫ y : ℝ, ‖φ y‖ := by
      ext s; dsimp only [P]
      have hpt : (fun y : ℝ ↦ ‖(g s : ℂ) * (φ y * Complex.exp (-Complex.I * y * s))‖) =
          fun y : ℝ ↦ ‖g s‖ * ‖φ y‖ := by
        ext y; rw [norm_mul, Complex.norm_real, norm_mul, norm_cexp_neg_I_mul_mul, mul_one]
      rw [hpt, integral_const_mul]
    rw [hnorm]; exact hg_int.norm.mul_const _
  let r : ℝ → ℂ := fun y ↦ ((charFun ν (-y) - 1) / (Complex.I * y)) * φ y
  have hr_ae : (fun y : ℝ ↦ ∫ s : ℝ, P (s, y)) =ᵐ[volume] r := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y (hy : y ≠ 0)
    have hpull : (fun s : ℝ ↦ P (s, y)) =
        fun s : ℝ ↦ φ y * (Complex.exp (-Complex.I * y * s) * (g s : ℂ)) := by
      ext s; dsimp only [P]; ring
    rw [hpull, integral_const_mul, fourier_cdf_sub_indicator_eq ν hint hy]
    dsimp only [r]; ring
  have hr_int : Integrable r volume := hP_int.integral_prod_right.congr hr_ae
  have hr_eq : ∫ y : ℝ, r y = ∫ s : ℝ, (g s : ℂ) * angularSchwartzFourier φ s := by
    rw [← integral_congr_ae hr_ae, ← integral_prod_symm P hP_int, integral_prod P hP_int]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only [P]; rw [integral_const_mul, angularSchwartzFourier_def]
  have h1 := tendsto_integral_abs_ge_of_integrable hr_int
  rw [hr_eq] at h1
  have h2 := tendsto_pv_inv_iy_add_pi_delta φ
  have hF_int := integrable_angularSchwartzFourier φ
  have hgF_int : Integrable (fun s : ℝ ↦ (g s : ℂ) * angularSchwartzFourier φ s) volume := by
    refine hF_int.norm.mono'
      ((Complex.continuous_ofReal.measurable.comp hg_meas).aestronglyMeasurable.mul
        hF_int.aestronglyMeasurable) (ae_of_all _ fun s ↦ ?_)
    have habs : |g s| ≤ 1 := by
      dsimp only [g]
      by_cases hs : (0 : ℝ) ≤ s
      · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hs), abs_sub_le_iff]
        exact ⟨by linarith [cdf_le_one ν s], by linarith [cdf_nonneg ν s]⟩
      · rw [Set.indicator_of_notMem (Set.mem_Ici.not.mpr hs), sub_zero,
          abs_of_nonneg (cdf_nonneg ν s)]
        exact cdf_le_one ν s
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right habs (norm_nonneg _)).trans_eq (one_mul _)
  have hindF_int : Integrable
      (fun s : ℝ ↦ (((Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) s : ℝ) : ℂ) *
        angularSchwartzFourier φ s) volume := by
    have heq : (fun s : ℝ ↦ (((Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) s : ℝ) : ℂ) *
        angularSchwartzFourier φ s) = (Set.Ici (0 : ℝ)).indicator (angularSchwartzFourier φ) := by
      ext s; by_cases hs : (0 : ℝ) ≤ s <;> simp [Set.mem_Ici, hs]
    rw [heq]; exact hF_int.indicator measurableSet_Ici
  have hlim_sum : (∫ s : ℝ, (g s : ℂ) * angularSchwartzFourier φ s) +
      (∫ s in Set.Ici (0 : ℝ), angularSchwartzFourier φ s) =
      ∫ s : ℝ, (ProbabilityTheory.cdf ν s : ℂ) * angularSchwartzFourier φ s := by
    have hind_eq : (∫ s in Set.Ici (0 : ℝ), angularSchwartzFourier φ s) =
        ∫ s : ℝ, (((Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) s : ℝ) : ℂ) *
          angularSchwartzFourier φ s := by
      rw [← integral_indicator measurableSet_Ici]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      by_cases hs : (0 : ℝ) ≤ s <;> simp [Set.mem_Ici, hs]
    rw [hind_eq, ← integral_add hgF_int hindF_int]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only [g]; rw [Complex.ofReal_sub]; ring
  have hadd := h1.add h2
  rw [hlim_sum] at hadd
  refine hadd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hs : MeasurableSet {y : ℝ | ε ≤ |y|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  have hφ_on : IntegrableOn (fun y : ℝ ↦ φ y / (Complex.I * y)) {y : ℝ | ε ≤ |y|} volume := by
    refine ((φ.integrable.norm.const_mul ε⁻¹).integrableOn (s := {y : ℝ | ε ≤ |y|})).mono'
      ((φ.continuous.measurable.div
        (by fun_prop : Measurable fun y : ℝ ↦ Complex.I * (y : ℂ))).aestronglyMeasurable.restrict)
      ?_
    filter_upwards [ae_restrict_mem hs] with y (hy : ε ≤ |y|)
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      div_eq_mul_inv, mul_comm _ (|y|)⁻¹]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hε hy) (norm_nonneg _)
  rw [← add_assoc, ← integral_add hr_int.integrableOn hφ_on]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [r]; simp only [div_eq_mul_inv]; ring

/-- **Tempered-distribution Fourier transform of `gtsCdf` in terms of $\mathscr{F}[f]$**: whenever
`(0 < β₊ ∧ 0 < α₊) ∨ (0 < β₋ ∧ 0 < α₋)` in the finite-variation regime and `φ ∈ 𝓢(ℝ, ℂ)`, the
regularized principal value pairing of `ℱ[gtsDensity](y) / (i y)` plus `π ℱ[gtsDensity](0) δ₀(φ)`
converges as `ε → 0⁺` to `∫ s, gtsCdf ... s * angularSchwartzFourier φ s ds`. -/
theorem tendsto_fourier_gtsCdf_temperedDistribution (μ : ℝ)
    {βPos βNeg αPos αNeg lamPos lamNeg : ℝ} (hβPos : βPos < 1) (hβNeg : βNeg < 1)
    (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg) (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (hact : (0 < βPos ∧ 0 < αPos) ∨ (0 < βNeg ∧ 0 < αNeg)) (φ : 𝓢(ℝ, ℂ)) :
    Tendsto
      (fun ε : ℝ ↦
        (∫ y in {y : ℝ | ε ≤ |y|},
            (densityFourier (gtsDensity μ βPos βNeg αPos αNeg lamPos lamNeg) y /
              (Complex.I * y)) * φ y) +
          (Real.pi : ℂ) *
            densityFourier (gtsDensity μ βPos βNeg αPos αNeg lamPos lamNeg) 0 *
            TemperedDistribution.delta (0 : ℝ) φ)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ s : ℝ,
        (gtsCdf μ βPos βNeg αPos αNeg lamPos lamNeg s : ℂ) * angularSchwartzFourier φ s)) := by
  let ν := gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  simp_rw [densityFourier_gtsDensity_eq_charFun μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hact,
    neg_zero, charFun_zero, probReal_univ, Complex.ofReal_one, mul_one, gtsCdf_def]
  exact tendsto_fourier_cdf_temperedDistribution ν
    (integrable_id_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg) φ

/-- Tempered-distribution Fourier transform of `p.cdf` in terms of `densityFourier p.density` for
`p : GTSParams` with at least one infinite-activity side. -/
theorem GTSParams.tendsto_fourier_cdf_temperedDistribution (p : GTSParams)
    (hact : (0 < p.βPos ∧ 0 < p.αPos) ∨ (0 < p.βNeg ∧ 0 < p.αNeg)) (φ : 𝓢(ℝ, ℂ)) :
    Tendsto
      (fun ε : ℝ ↦
        (∫ y in {y : ℝ | ε ≤ |y|}, (densityFourier p.density y / (Complex.I * y)) * φ y) +
          (Real.pi : ℂ) * densityFourier p.density 0 *
            TemperedDistribution.delta (0 : ℝ) φ)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ s : ℝ, (p.cdf s : ℂ) * angularSchwartzFourier φ s)) := by
  rw [GTSParams.density_def, show p.cdf = _ from funext p.cdf_eq_gtsCdf]
  exact tendsto_fourier_gtsCdf_temperedDistribution p.μ p.βPos_lt_one p.βNeg_lt_one p.αPos_nonneg
    p.αNeg_nonneg p.lamPos_pos p.lamNeg_pos hact φ

end DistributionalCdfFourier

/-! ### Complex Cauchy Principal Value Gil-Pelaez Inversion and $y = 0$ Non-Integrability -/

section PrincipalValueGilPelaez

/-- Complex Gil-Pelaez Fourier inversion integrand
$y \mapsto \frac{\widehat{F}(y)}{i y} e^{i x y}$. -/
def complexGilPelaezIntegrand (Fhat : ℝ → ℂ) (x y : ℝ) : ℂ :=
  Fhat y / (Complex.I * y) * Complex.exp (Complex.I * x * y)

/-- Definitional unfolding of `complexGilPelaezIntegrand`. -/
theorem complexGilPelaezIntegrand_def (Fhat : ℝ → ℂ) (x y : ℝ) :
    complexGilPelaezIntegrand Fhat x y =
      Fhat y / (Complex.I * y) * Complex.exp (Complex.I * x * y) := by rfl

/-- Totalized value of `complexGilPelaezIntegrand` at the origin `y = 0`. -/
@[simp]
theorem complexGilPelaezIntegrand_zero (Fhat : ℝ → ℂ) (x : ℝ) :
    complexGilPelaezIntegrand Fhat x 0 = 0 := by simp [complexGilPelaezIntegrand_def]

/-- Real part of `complexGilPelaezIntegrand (fun y ↦ φ (-y))` equals `gilPelaezIntegrand φ`. -/
theorem re_complexGilPelaezIntegrand (φ : ℝ → ℂ) (x y : ℝ) :
    (complexGilPelaezIntegrand (fun y ↦ φ (-y)) x y).re = gilPelaezIntegrand φ x y := by
  rw [complexGilPelaezIntegrand_def, gilPelaezIntegrand_def]

/-- Symmetric punctured Cauchy principal value approximation
$(2\pi)^{-1}\bigl(\int_{-R}^{-\varepsilon} + \int_{\varepsilon}^{R}\bigr)
\frac{\widehat{F}(y)}{i y} e^{i x y}\,\mathrm{d}y + \frac{1}{2}$ to the singular Fourier CDF
inversion integral. -/
def pvComplexGilPelaez (Fhat : ℝ → ℂ) (x ε R : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ((∫ y in (-R)..(-ε), complexGilPelaezIntegrand Fhat x y) +
      (∫ y in ε..R, complexGilPelaezIntegrand Fhat x y)) + 1 / 2

/-- Definitional unfolding of `pvComplexGilPelaez`. -/
theorem pvComplexGilPelaez_def (Fhat : ℝ → ℂ) (x ε R : ℝ) :
    pvComplexGilPelaez Fhat x ε R =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ((∫ y in (-R)..(-ε), complexGilPelaezIntegrand Fhat x y) +
          (∫ y in ε..R, complexGilPelaezIntegrand Fhat x y)) + 1 / 2 := by rfl

private lemma complexGilPelaezIntegrand_charFun_neg (ν : Measure ℝ) (x y : ℝ) :
    complexGilPelaezIntegrand (fun u ↦ charFun ν (-u)) x (-y) =
      star (complexGilPelaezIntegrand (fun u ↦ charFun ν (-u)) x y) := by
  rw [complexGilPelaezIntegrand_def, complexGilPelaezIntegrand_def]
  change charFun ν (- -y) / (Complex.I * ((-y : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (x : ℂ) * ((-y : ℝ) : ℂ)) =
    starRingEnd ℂ (charFun ν (-y) / (Complex.I * (y : ℂ)) *
      Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)))
  rw [neg_neg, map_mul, map_div₀, ← charFun_neg]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg, ← Complex.exp_conj,
    neg_neg]
  rw [show Complex.I * (x : ℂ) * -(y : ℂ) = -Complex.I * (x : ℂ) * (y : ℂ) by ring,
    show Complex.I * -(y : ℂ) = -Complex.I * (y : ℂ) by ring]

private lemma continuousOn_complexGilPelaezIntegrand_uIcc (ν : Measure ℝ) [IsFiniteMeasure ν]
    (x : ℝ) {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    ContinuousOn (complexGilPelaezIntegrand (fun u ↦ charFun ν (-u)) x) (Set.uIcc ε R) := by
  rw [Set.uIcc_of_le hεR]
  have h1 : Continuous (fun y : ℝ ↦ charFun ν (-y)) := (continuous_charFun (μ := ν)).comp
    continuous_neg
  have h2 : Continuous (fun y : ℝ ↦ Complex.I * (y : ℂ)) := by fun_prop
  have h3 : Continuous (fun y : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (y : ℂ))) := by fun_prop
  refine (h1.continuousOn.div h2.continuousOn fun y hy ↦ ?_).mul h3.continuousOn
  exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hε.trans_le hy.1).ne')

/-- **Hermitian cancellation on `[ε, R]`**: for any Borel probability measure `ν` on `ℝ`, `x : ℝ`,
and `0 < ε ≤ R`, the imaginary parts on `[-R, -ε]` and `[ε, R]` cancel identically, reducing
`pvComplexGilPelaez` to `π⁻¹ ∫_{ε..R} gilPelaezIntegrand (charFun ν) x y dy + 1 / 2`. -/
theorem pvComplexGilPelaez_charFun_eq_real (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ)
    {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    pvComplexGilPelaez (fun y ↦ charFun ν (-y)) x ε R =
      ((Real.pi⁻¹ * (∫ y in ε..R, gilPelaezIntegrand (charFun ν) x y) + 1 / 2 : ℝ) : ℂ) := by
  let g : ℝ → ℂ := complexGilPelaezIntegrand (fun y ↦ charFun ν (-y)) x
  have hg_cont := continuousOn_complexGilPelaezIntegrand_uIcc ν x hε hεR
  have hg_int : IntervalIntegrable g volume ε R := hg_cont.intervalIntegrable
  have hg_star : IntervalIntegrable (fun y ↦ star (g y)) volume ε R :=
    (continuous_star.comp_continuousOn hg_cont).intervalIntegrable
  have hneg : (∫ y in (-R)..(-ε), g y) = ∫ y in ε..R, star (g y) := by
    rw [← intervalIntegral.integral_comp_neg (f := g) (a := ε) (b := R)]
    exact intervalIntegral.integral_congr fun y _ ↦ complexGilPelaezIntegrand_charFun_neg ν x y
  have hsum : (∫ y in (-R)..(-ε), g y) + (∫ y in ε..R, g y) =
      ((2 * ∫ y in ε..R, gilPelaezIntegrand (charFun ν) x y : ℝ) : ℂ) := by
    rw [hneg, ← intervalIntegral.integral_add hg_star hg_int]
    have hpt : ∀ y : ℝ, star (g y) + g y = ((2 * (g y).re : ℝ) : ℂ) := fun _ ↦ by
      apply Complex.ext <;> simp [two_mul]
    simp_rw [hpt]; rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
    simp only [g, re_complexGilPelaezIntegrand]
  rw [pvComplexGilPelaez_def, hsum]; push_cast; field_simp [Real.pi_ne_zero]

private lemma intervalIntegrable_gilPelaezIntegrand_of_integrable_id (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hint : Integrable id ν) (x a b : ℝ) :
    IntervalIntegrable (gilPelaezIntegrand (charFun ν) x) volume a b := by
  have hmeas : AEStronglyMeasurable (gilPelaezIntegrand (charFun ν) x) volume := by
    rw [show gilPelaezIntegrand (charFun ν) x =
      fun y ↦ (charFun ν (-y) / (Complex.I * y) * Complex.exp (Complex.I * x * y)).re from
        funext (gilPelaezIntegrand_def _ _)]
    exact (Complex.continuous_re.measurable.comp
      ((((continuous_charFun (μ := ν)).comp continuous_neg).measurable.div (by fun_prop)).mul
        (by fun_prop))).aestronglyMeasurable
  let C : ℝ := ∫ t : ℝ, (|x| + |t|) ∂ν
  have hdom_t : Integrable (fun t : ℝ ↦ |x| + |t|) ν := (integrable_const |x|).add hint.norm
  have hbound : ∀ y : ℝ, ‖gilPelaezIntegrand (charFun ν) x y‖ ≤ C := fun y ↦ by
    by_cases hy : y = 0
    · rw [hy, gilPelaezIntegrand_zero, norm_zero]; exact integral_nonneg fun _ ↦ by positivity
    · rw [gilPelaezIntegrand_eq_integral_sinc ν x hy]
      have hpt : ∀ t : ℝ, ‖(x - t) * Real.sinc (y * (x - t))‖ ≤ |x| + |t| := fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one _) (abs_nonneg _)).trans
          ((mul_one _).trans_le (by simpa using abs_sub_le x 0 t))
      have hint_t : Integrable (fun t : ℝ ↦ (x - t) * Real.sinc (y * (x - t))) ν :=
        hdom_t.mono' (by fun_prop : Continuous fun t : ℝ ↦
          (x - t) * Real.sinc (y * (x - t))).aestronglyMeasurable (ae_of_all _ hpt)
      exact (norm_integral_le_integral_norm _).trans (integral_mono hint_t.norm hdom_t hpt)
  rw [intervalIntegrable_iff]
  exact (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := C)).mono' hmeas.restrict
    (ae_of_all _ hbound)

/-- **Hermitian symmetric-difference identity for `pvComplexGilPelaez`**: for any Borel probability
measure `ν` with `Integrable id ν`, `x : ℝ`, and `0 < ε ≤ R`, `pvComplexGilPelaez` equals
`(2π)⁻¹ (∫_{-R..R} g - ∫_{-ε..ε} g) + 1/2` coerced to `ℂ`. -/
theorem pvComplexGilPelaez_charFun_eq (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hint : Integrable id ν) (x : ℝ) {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    pvComplexGilPelaez (fun y ↦ charFun ν (-y)) x ε R =
      (((2 * Real.pi)⁻¹ * ((∫ y in (-R)..R, gilPelaezIntegrand (charFun ν) x y) -
        (∫ y in (-ε)..ε, gilPelaezIntegrand (charFun ν) x y)) + 1 / 2 : ℝ) : ℂ) := by
  let gr : ℝ → ℝ := gilPelaezIntegrand (charFun ν) x
  have hint_all := intervalIntegrable_gilPelaezIntegrand_of_integrable_id ν hint x
  have hsym : ∀ A : ℝ, ∫ y in (-A)..A, gr y = 2 * ∫ y in (0 : ℝ)..A, gr y := fun A ↦ by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_all (-A) 0) (hint_all 0 A)]
    have hcomp := intervalIntegral.integral_comp_neg (f := gr) (a := (0 : ℝ)) (b := A)
    simp only [gr, gilPelaezIntegrand_neg ν x, neg_zero] at hcomp
    rw [← hcomp]; ring
  have hdiff : (∫ y in (-R)..R, gr y) - (∫ y in (-ε)..ε, gr y) = 2 * ∫ y in ε..R, gr y := by
    rw [hsym R, hsym ε,
      ← intervalIntegral.integral_add_adjacent_intervals (hint_all 0 ε) (hint_all ε R)]; ring
  rw [pvComplexGilPelaez_charFun_eq_real ν x hε hεR, hdiff]
  congr 1; dsimp only [gr]; field_simp [Real.pi_ne_zero]

/-- Vanishing imaginary part of `pvComplexGilPelaez (fun y ↦ charFun ν (-y)) x ε R` for any Borel
probability measure `ν` and `0 < ε ≤ R`. -/
theorem im_pvComplexGilPelaez_charFun (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ)
    {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    (pvComplexGilPelaez (fun y ↦ charFun ν (-y)) x ε R).im = 0 := by
  rw [pvComplexGilPelaez_charFun_eq_real ν x hε hεR, Complex.ofReal_im]

/-- **Cauchy principal value Gil-Pelaez convergence**: for any Borel probability measure `ν` on
`ℝ` with `Integrable id ν` and any `x : ℝ`, as `(ε, R) → (0⁺, +∞)` along `(𝓝[>] 0) ×ˢ atTop`,
`pvComplexGilPelaez (fun y ↦ charFun ν (-y)) x ε R` converges in `ℂ` to
`ν((-∞, x)) + (1 / 2) ν({x})`. -/
theorem tendsto_pvComplexGilPelaez_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hint : Integrable id ν) (x : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ pvComplexGilPelaez (fun y ↦ charFun ν (-y)) x p.1 p.2)
      ((𝓝[>] (0 : ℝ)) ×ˢ atTop)
      (𝓝 (((ν (Set.Iio x)).toReal + (1 / 2) * (ν {x}).toReal : ℝ) : ℂ)) := by
  let gr : ℝ → ℝ := gilPelaezIntegrand (charFun ν) x
  have hint_all := intervalIntegrable_gilPelaezIntegrand_of_integrable_id ν hint x
  have hprim_cont : Continuous (fun ε : ℝ ↦ ∫ y in (-ε)..ε, gr y) := by
    have h0 := intervalIntegral.continuous_primitive hint_all 0
    have hsplit : (fun ε : ℝ ↦ ∫ y in (-ε)..ε, gr y) =
        fun ε : ℝ ↦ (∫ y in (0 : ℝ)..ε, gr y) - (∫ y in (0 : ℝ)..(-ε), gr y) := by
      ext ε
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint_all (-ε) 0) (hint_all 0 ε),
        intervalIntegral.integral_symm 0 (-ε)]; ring
    rw [hsplit]; exact h0.sub (h0.comp continuous_neg)
  have hε_lim : Tendsto (fun p : ℝ × ℝ ↦ ∫ y in (-p.1)..p.1, gr y)
      ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 0) := by
    simpa [Function.comp_def] using ((hprim_cont.tendsto 0).mono_left nhdsWithin_le_nhds).comp
      (tendsto_fst (f := 𝓝[>] (0 : ℝ)) (g := atTop))
  have hR_lim := (tendsto_gilPelaez_cdf ν hint x).comp
    (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := atTop))
  have hreal_lim : Tendsto (fun p : ℝ × ℝ ↦
      ((2 * Real.pi)⁻¹ * ((∫ y in (-p.2)..p.2, gr y) - (∫ y in (-p.1)..p.1, gr y)) + 1 / 2))
      ((𝓝[>] (0 : ℝ)) ×ˢ atTop)
      (𝓝 ((ν (Set.Iio x)).toReal + (1 / 2) * (ν {x}).toReal)) := by
    have hsub : (fun p : ℝ × ℝ ↦
        (2 * Real.pi)⁻¹ * ((∫ y in (-p.2)..p.2, gr y) - (∫ y in (-p.1)..p.1, gr y)) + 1 / 2) =
        fun p : ℝ × ℝ ↦ ((2 * Real.pi)⁻¹ * (∫ y in (-p.2)..p.2, gr y) + 1 / 2) -
          (2 * Real.pi)⁻¹ * (∫ y in (-p.1)..p.1, gr y) := by ext p; ring
    rw [hsub]; simpa using hR_lim.sub (hε_lim.const_mul (2 * Real.pi)⁻¹)
  refine ((Complex.continuous_ofReal.tendsto _).comp hreal_lim).congr' ?_
  filter_upwards [Filter.prod_mem_prod (Ioo_mem_nhdsGT zero_lt_one)
    (Ici_mem_atTop (1 : ℝ))] with p hp
  exact (pvComplexGilPelaez_charFun_eq ν hint x hp.1.1 (hp.1.2.le.trans hp.2)).symm

/-- **Cauchy principal value Gil-Pelaez inversion for `gtsCdf` in terms of $\mathscr{F}[f]$**:
whenever `(0 < β₊ ∧ 0 < α₊) ∨ (0 < β₋ ∧ 0 < α₋)` in the finite-variation regime,
`pvComplexGilPelaez (densityFourier (gtsDensity ...)) x ε R` converges along `(𝓝[>] 0) ×ˢ atTop`
to `(gtsCdf ... x : ℂ)`. -/
theorem tendsto_pvComplexGilPelaez_gtsCdf (μ : ℝ) {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (hact : (0 < βPos ∧ 0 < αPos) ∨ (0 < βNeg ∧ 0 < αNeg)) (x : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦
        pvComplexGilPelaez (densityFourier (gtsDensity μ βPos βNeg αPos αNeg lamPos lamNeg))
          x p.1 p.2)
      ((𝓝[>] (0 : ℝ)) ×ˢ atTop)
      (𝓝 (gtsCdf μ βPos βNeg αPos αNeg lamPos lamNeg x : ℂ)) := by
  let ν := gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  have : NullSingletonClass ν :=
    noAtoms_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hact
  have hF : densityFourier (gtsDensity μ βPos βNeg αPos αNeg lamPos lamNeg) =
      fun y ↦ charFun ν (-y) :=
    funext (densityFourier_gtsDensity_eq_charFun μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hact)
  have hcdf : (ν (Set.Iio x)).toReal + (1 / 2) * (ν {x}).toReal =
      gtsCdf μ βPos βNeg αPos αNeg lamPos lamNeg x := by
    rw [measure_singleton x, ENNReal.toReal_zero, mul_zero, add_zero, gtsCdf_def, cdf_eq_real,
      measureReal_def, measure_congr Iio_ae_eq_Iic]
  rw [hF, ← hcdf]
  exact tendsto_pvComplexGilPelaez_cdf ν
    (integrable_id_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg) x

/-- Cauchy principal value Gil-Pelaez inversion in terms of `densityFourier p.density` for
`p : GTSParams` with at least one infinite-activity side. -/
theorem GTSParams.tendsto_pvComplexGilPelaez_cdf (p : GTSParams)
    (hact : (0 < p.βPos ∧ 0 < p.αPos) ∨ (0 < p.βNeg ∧ 0 < p.αNeg)) (x : ℝ) :
    Tendsto (fun q : ℝ × ℝ ↦ pvComplexGilPelaez (densityFourier p.density) x q.1 q.2)
      ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 (p.cdf x : ℂ)) := by
  rw [GTSParams.density_def, p.cdf_eq_gtsCdf]
  exact tendsto_pvComplexGilPelaez_gtsCdf p.μ p.βPos_lt_one p.βNeg_lt_one p.αPos_nonneg
    p.αNeg_nonneg p.lamPos_pos p.lamNeg_pos hact x

/-- **Non-integrability of the complex Gil-Pelaez integrand on `(-δ, δ)`**: for every Borel
probability measure `ν` on `ℝ`, `x : ℝ`, and `δ > 0`, `complexGilPelaezIntegrand` is not Lebesgue
integrable on `(-δ, δ)` due to the $1 / (i y)$ pole at the origin. -/
theorem not_integrableOn_complexGilPelaezIntegrand_Ioo (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ¬ IntegrableOn (complexGilPelaezIntegrand (fun y ↦ charFun ν (-y)) x) (Set.Ioo (-δ) δ)
        volume := by
  intro hint
  let h : ℝ → ℂ := fun y ↦ charFun ν (-y) * Complex.exp (Complex.I * (x : ℂ) * (y : ℂ))
  have hh_cont : Continuous (fun y : ℝ ↦ ‖h y‖) :=
    (((continuous_charFun (μ := ν)).comp continuous_neg).mul (by fun_prop)).norm
  have hh0 : ‖h 0‖ = 1 := by simp [h, probReal_univ]
  obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
    Metric.continuousAt_iff.mp hh_cont.continuousAt (1 / 2) (by norm_num)
  let r : ℝ := min δ r₁
  have hr_pos : 0 < r := lt_min hδ hr₁_pos
  have hsub : Set.Ioo 0 r ⊆ Set.Ioo (-δ) δ :=
    fun y hy ↦ ⟨(neg_lt_zero.mpr hδ).trans hy.1, hy.2.trans_le (min_le_left _ _)⟩
  have hint_r : IntegrableOn
      (fun y : ℝ ↦ ‖complexGilPelaezIntegrand (fun u ↦ charFun ν (-u)) x y‖)
      (Set.Ioo 0 r) volume := (hint.mono_set hsub).norm
  have hlow : IntegrableOn (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ (-1 : ℝ)) (Set.Ioo 0 r) volume := by
    refine hint_r.mono' ((continuousOn_const.mul
      (ContinuousOn.rpow_const (s := Set.Ioo 0 r) continuousOn_id
        fun y hy ↦ Or.inl hy.1.ne')).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hdist_h := hr₁ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]; exact hy.2.trans_le (min_le_right _ _))
    rw [Real.dist_eq, hh0] at hdist_h
    have hnorm_ge : (1 / 2 : ℝ) ≤ ‖h y‖ := by linarith [(abs_lt.mp hdist_h).1]
    have hnorm_eq : ‖charFun ν (-y) / (Complex.I * (y : ℂ)) *
        Complex.exp (Complex.I * (x : ℂ) * (y : ℂ))‖ = ‖h y‖ * y⁻¹ := by
      dsimp only [h]
      rw [div_mul_eq_mul_div, norm_div, norm_mul (Complex.I : ℂ), Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hy.1.le, div_eq_mul_inv]
    rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hy.1.le _)),
      Real.rpow_neg_one, complexGilPelaezIntegrand_def, hnorm_eq]
    exact mul_le_mul_of_nonneg_right hnorm_ge (inv_nonneg.mpr hy.1.le)
  have hrpow : IntegrableOn (fun y : ℝ ↦ y ^ (-1 : ℝ)) (Set.Ioo 0 r) volume := by
    have h2 : Integrable (fun y : ℝ ↦ (2 : ℝ) * ((1 / 2 : ℝ) * y ^ (-1 : ℝ)))
        (volume.restrict (Set.Ioo 0 r)) := hlow.const_mul 2
    simpa [IntegrableOn] using h2
  linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff hr_pos).mp hrpow]

/-- **Global non-integrability of `complexGilPelaezIntegrand` on `ℝ`** for any Borel probability
measure `ν` on `ℝ` and `x : ℝ`. -/
theorem not_integrable_complexGilPelaezIntegrand (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (x : ℝ) :
    ¬ Integrable (complexGilPelaezIntegrand (fun y ↦ charFun ν (-y)) x) volume :=
  fun h ↦ not_integrableOn_complexGilPelaezIntegrand_Ioo ν x zero_lt_one h.integrableOn

/-- Non-integrability on `ℝ` of `y ↦ ℱ[gtsDensity](y) / (i y) * exp(i x y)` whenever at least one
side of `gtsMeasure` has infinite jump activity in the finite-variation regime. -/
theorem not_integrable_complexGilPelaezIntegrand_gtsDensity (μ : ℝ)
    {βPos βNeg αPos αNeg lamPos lamNeg : ℝ} (hβPos : βPos < 1) (hβNeg : βNeg < 1)
    (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg) (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (hact : (0 < βPos ∧ 0 < αPos) ∨ (0 < βNeg ∧ 0 < αNeg)) (x : ℝ) :
    ¬ Integrable (complexGilPelaezIntegrand
        (densityFourier (gtsDensity μ βPos βNeg αPos αNeg lamPos lamNeg)) x) volume := by
  have : IsProbabilityMeasure (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) :=
    isProbabilityMeasure_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  rw [funext (densityFourier_gtsDensity_eq_charFun μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hact)]
  exact not_integrable_complexGilPelaezIntegrand _ x

end PrincipalValueGilPelaez

/-! ### Kolmogorov--Smirnov Null Law, $p$-Value, and Exact Distribution-Freeness -/

section KolmogorovSmirnovNull

private def uniformIooMeasure : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

private theorem uniformIooMeasure_def :
    uniformIooMeasure = volume.restrict (Set.Ioo (0 : ℝ) 1) := by rfl

private instance instIsProbabilityMeasureUniformIooMeasure :
    IsProbabilityMeasure uniformIooMeasure where
  measure_univ := by
    rw [uniformIooMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num

private instance instNullSingletonClassUniformIooMeasure :
    NullSingletonClass uniformIooMeasure where
  measure_singleton x := by
    rw [uniformIooMeasure_def, Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton x)

private lemma uniformIooMeasure_eq_uniformMeasure :
    uniformIooMeasure = TauCeti.Probability.uniformMeasure 0 1 := by
  rw [uniformIooMeasure_def, TauCeti.Probability.uniformMeasure_eq_smul, sub_zero,
    ENNReal.ofReal_one, inv_one, one_smul]
  exact Measure.restrict_congr_set Ioo_ae_eq_Ioc

/-- Borel measurability of `y ↦ ksStatistic (ProbabilityTheory.cdf ν) y` on `Fin m → ℝ`. -/
theorem measurable_ksStatistic_cdf (ν : Measure ℝ) (m : ℕ) [NeZero m] :
    Measurable (ksStatistic (ProbabilityTheory.cdf ν) : (Fin m → ℝ) → ℝ) := by
  have hfun : (ksStatistic (ProbabilityTheory.cdf ν) : (Fin m → ℝ) → ℝ) =
      fun y : Fin m → ℝ ↦
        kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ) ν := by
    ext y; rw [ksStatistic_cdf_eq_kolmogorovSmirnovDist, kolmogorovSmirnovDist_comm]
  rw [hfun]; exact measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype ν

/-- Probability law of the two-sided Kolmogorov--Smirnov statistic $D_m$ under
$H_0 : Y_1, \dots, Y_m \stackrel{\mathrm{i.i.d.}}{\sim} \nu$. -/
def ksNullLaw (ν : Measure ℝ) (m : ℕ) [NeZero m] : Measure ℝ :=
  (Measure.pi fun _ : Fin m ↦ ν).map (ksStatistic (ProbabilityTheory.cdf ν))

/-- Definitional unfolding of `ksNullLaw`. -/
theorem ksNullLaw_def (ν : Measure ℝ) (m : ℕ) [NeZero m] :
    ksNullLaw ν m =
      (Measure.pi fun _ : Fin m ↦ ν).map (ksStatistic (ProbabilityTheory.cdf ν)) := by rfl

/-- `ksNullLaw ν m` is a Borel probability measure whenever `ν` is a Borel probability measure. -/
theorem isProbabilityMeasure_ksNullLaw (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (m : ℕ) [NeZero m] : IsProbabilityMeasure (ksNullLaw ν m) where
  measure_univ := by
    rw [ksNullLaw_def, Measure.map_apply (measurable_ksStatistic_cdf ν m) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

instance instIsProbabilityMeasureKsNullLaw (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (m : ℕ) [NeZero m] : IsProbabilityMeasure (ksNullLaw ν m) :=
  isProbabilityMeasure_ksNullLaw ν m

/-- Universal distribution-free Kolmogorov--Smirnov null law induced by an i.i.d. `Uniform(0, 1)`
sample of size `m`. -/
def universalKsNullLaw (m : ℕ) [NeZero m] : Measure ℝ :=
  ksNullLaw (TauCeti.Probability.uniformMeasure 0 1) m

/-- Definitional unfolding of `universalKsNullLaw`. -/
theorem universalKsNullLaw_def (m : ℕ) [NeZero m] :
    universalKsNullLaw m = ksNullLaw (TauCeti.Probability.uniformMeasure 0 1) m := by rfl

instance instIsProbabilityMeasureUniversalKsNullLaw (m : ℕ) [NeZero m] :
    IsProbabilityMeasure (universalKsNullLaw m) :=
  isProbabilityMeasure_ksNullLaw (TauCeti.Probability.uniformMeasure 0 1) m

/-- Exact Kolmogorov--Smirnov $p$-value $P_{\mathrm{value}} = \mathbb{P}(D_m > d \mid H_0)$. -/
def ksPValue (ν : Measure ℝ) (m : ℕ) [NeZero m] (d : ℝ) : ℝ :=
  (ksNullLaw ν m).real (Set.Ioi d)

/-- Definitional unfolding of `ksPValue`. -/
theorem ksPValue_def (ν : Measure ℝ) (m : ℕ) [NeZero m] (d : ℝ) :
    ksPValue ν m d = (ksNullLaw ν m).real (Set.Ioi d) := by rfl

/-- Kolmogorov--Smirnov null law under `gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg`. -/
def gtsKsNullLaw (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ) (m : ℕ) [NeZero m] : Measure ℝ :=
  ksNullLaw (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) m

/-- Definitional unfolding of `gtsKsNullLaw`. -/
theorem gtsKsNullLaw_def (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ) (m : ℕ) [NeZero m] :
    gtsKsNullLaw μ βPos βNeg αPos αNeg lamPos lamNeg m =
      ksNullLaw (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) m := by rfl

/-- Kolmogorov--Smirnov $p$-value under `gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg`. -/
def gtsKsPValue (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ) (m : ℕ) [NeZero m] (d : ℝ) : ℝ :=
  ksPValue (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) m d

/-- Definitional unfolding of `gtsKsPValue`. -/
theorem gtsKsPValue_def (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ) (m : ℕ) [NeZero m] (d : ℝ) :
    gtsKsPValue μ βPos βNeg αPos αNeg lamPos lamNeg m d =
      ksPValue (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) m d := by rfl

/-- Kolmogorov--Smirnov null law associated with a parameter vector `p : GTSParams`. -/
def GTSParams.ksNullLaw (p : GTSParams) (m : ℕ) [NeZero m] : Measure ℝ :=
  gtsKsNullLaw p.μ p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg m

/-- Definitional unfolding of `GTSParams.ksNullLaw`. -/
theorem GTSParams.ksNullLaw_def (p : GTSParams) (m : ℕ) [NeZero m] :
    p.ksNullLaw m = gtsKsNullLaw p.μ p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg m := by rfl

/-- Kolmogorov--Smirnov $p$-value associated with a parameter vector `p : GTSParams`. -/
def GTSParams.ksPValue (p : GTSParams) (m : ℕ) [NeZero m] (d : ℝ) : ℝ :=
  gtsKsPValue p.μ p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg m d

/-- Definitional unfolding of `GTSParams.ksPValue`. -/
theorem GTSParams.ksPValue_def (p : GTSParams) (m : ℕ) [NeZero m] (d : ℝ) :
    p.ksPValue m d = gtsKsPValue p.μ p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg m d := by rfl

/-- Nonnegativity of `ksPValue`. -/
theorem ksPValue_nonneg (ν : Measure ℝ) (m : ℕ) [NeZero m] (d : ℝ) :
    0 ≤ ksPValue ν m d := measureReal_nonneg

/-- Upper bound `ksPValue ν m d ≤ 1` for any Borel probability measure `ν`. -/
theorem ksPValue_le_one (ν : Measure ℝ) [IsProbabilityMeasure ν] (m : ℕ) [NeZero m] (d : ℝ) :
    ksPValue ν m d ≤ 1 := by
  rw [ksPValue_def]; exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Monotone decreasing (`Antitone`) dependence of `ksPValue ν m d` on the threshold `d`. -/
theorem antitone_ksPValue (ν : Measure ℝ) [IsProbabilityMeasure ν] (m : ℕ) [NeZero m] :
    Antitone (ksPValue ν m) := fun _ _ hab ↦ measureReal_mono (Set.Ioi_subset_Ioi hab)

/-- Vanishing of `ksPValue ν m d` for thresholds `1 ≤ d`. -/
theorem ksPValue_of_one_le (ν : Measure ℝ) (m : ℕ) [NeZero m] {d : ℝ} (hd : 1 ≤ d) :
    ksPValue ν m d = 0 := by
  rw [ksPValue_def, measureReal_def, ksNullLaw_def,
    Measure.map_apply (measurable_ksStatistic_cdf ν m) measurableSet_Ioi]
  have hpre : (ksStatistic (m := m) (ProbabilityTheory.cdf ν)) ⁻¹' Set.Ioi d = ∅ := by
    ext y; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_lt]
    exact (ksStatistic_le_one (fun x ↦ ⟨cdf_nonneg ν x, cdf_le_one ν x⟩) y).trans hd
  simp [hpre]

/-- Unit value `ksPValue ν m d = 1` for negative thresholds `d < 0`. -/
theorem ksPValue_of_neg (ν : Measure ℝ) [IsProbabilityMeasure ν] (m : ℕ) [NeZero m]
    {d : ℝ} (hd : d < 0) : ksPValue ν m d = 1 := by
  rw [ksPValue_def, measureReal_def, ksNullLaw_def,
    Measure.map_apply (measurable_ksStatistic_cdf ν m) measurableSet_Ioi]
  have hpre : (ksStatistic (m := m) (ProbabilityTheory.cdf ν)) ⁻¹' Set.Ioi d = Set.univ := by
    ext y; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
    exact hd.trans_le (ksStatistic_nonneg _ y)
  simp [hpre]

private lemma cdf_uniformIooMeasure_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    ProbabilityTheory.cdf uniformIooMeasure t = 0 := by
  rw [cdf_eq_real, measureReal_def, uniformIooMeasure_def, Measure.restrict_apply measurableSet_Iic]
  have hemp : Set.Iic t ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
    ext s; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_empty_iff_false,
      iff_false]; intro h; linarith
  simp [hemp]

private lemma cdf_uniformIooMeasure_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    ProbabilityTheory.cdf uniformIooMeasure t = 1 := by
  have hsub : Set.Iic t ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 :=
    Set.inter_eq_right.mpr fun _ hs ↦ hs.2.le.trans ht
  rw [cdf_eq_real, measureReal_def, uniformIooMeasure_def, Measure.restrict_apply measurableSet_Iic,
    hsub, Real.volume_Ioo]
  norm_num

private lemma cdf_uniformIooMeasure_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.cdf uniformIooMeasure t = t := by
  rw [cdf_eq_real, measureReal_def, uniformIooMeasure_def, Measure.restrict_apply measurableSet_Iic]
  have hs1 : Set.Ioo 0 t ⊆ Set.Iic t ∩ Set.Ioo (0 : ℝ) 1 :=
    fun s hs ↦ ⟨hs.2.le, hs.1, hs.2.trans_le ht.2⟩
  have hs2 : Set.Iic t ∩ Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioc 0 t := fun s hs ↦ ⟨hs.2.1, hs.1⟩
  have h1 : ENNReal.ofReal t ≤ volume (Set.Iic t ∩ Set.Ioo (0 : ℝ) 1) := by
    simpa [Real.volume_Ioo] using measure_mono (μ := volume) hs1
  have h2 : volume (Set.Iic t ∩ Set.Ioo (0 : ℝ) 1) ≤ ENNReal.ofReal t := by
    simpa [Real.volume_Ioc] using measure_mono (μ := volume) hs2
  rw [le_antisymm h2 h1, ENNReal.toReal_ofReal ht.1]

private lemma empiricalCdfOfFintype_quantile (ν : Measure ℝ) {m : ℕ} [NeZero m]
    {u : Fin m → ℝ} (hu : ∀ i : Fin m, u i ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    empiricalCdfOfFintype (fun i ↦ ν.quantile (u i)) x =
      empiricalCdfOfFintype u (ProbabilityTheory.cdf ν x) := by
  simp_rw [empiricalCdfOfFintype_apply]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hiff := Measure.quantile_le_iff ν (hu i).1 (hu i).2 (x := x)
  by_cases hle : u i ≤ ProbabilityTheory.cdf ν x
  · rw [Set.indicator_of_mem (Set.mem_Iic.mpr (hiff.mpr hle)),
      Set.indicator_of_mem (Set.mem_Iic.mpr hle)]; rfl
  · rw [Set.indicator_of_notMem (Set.mem_Iic.not.mpr fun h ↦ hle (hiff.mp h)),
      Set.indicator_of_notMem (Set.mem_Iic.not.mpr hle)]

/-- **Pointwise quantile-coupling identity for the Kolmogorov--Smirnov statistic**: for any
atomless Borel probability measure `ν` on `ℝ` and any `u : Fin m → ℝ` in `(0, 1)^m`, applying
`ν.quantile` coordinatewise preserves the two-sided Kolmogorov--Smirnov statistic identically. -/
theorem ksStatistic_cdf_quantile_eq (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {m : ℕ} [NeZero m] {u : Fin m → ℝ}
    (hu : ∀ i : Fin m, u i ∈ Set.Ioo (0 : ℝ) 1) :
    ksStatistic (ProbabilityTheory.cdf ν) (fun i ↦ ν.quantile (u i)) =
      ksStatistic (ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 1)) u := by
  rw [← uniformIooMeasure_eq_uniformMeasure]
  have hbdd_u : BddAbove (Set.range fun t : ℝ ↦
      |ProbabilityTheory.cdf uniformIooMeasure t - empiricalCdfOfFintype u t|) := by
    refine ⟨1, ?_⟩; rintro _ ⟨t, rfl⟩
    exact abs_sub_le_iff.mpr
      ⟨by linarith [cdf_le_one uniformIooMeasure t, empiricalCdfOfFintype_nonneg u t],
       by linarith [cdf_nonneg uniformIooMeasure t, empiricalCdfOfFintype_le_one u t]⟩
  have hbdd_ν : BddAbove (Set.range fun x : ℝ ↦
      |ProbabilityTheory.cdf ν x - empiricalCdfOfFintype (fun i ↦ ν.quantile (u i)) x|) := by
    refine ⟨1, ?_⟩; rintro _ ⟨x, rfl⟩
    exact abs_sub_le_iff.mpr
      ⟨by linarith [cdf_le_one ν x, empiricalCdfOfFintype_nonneg (fun i ↦ ν.quantile (u i)) x],
       by linarith [cdf_nonneg ν x, empiricalCdfOfFintype_le_one (fun i ↦ ν.quantile (u i)) x]⟩
  rw [ksStatistic_def, ksStatistic_def]
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨x, rfl⟩; dsimp only
    rw [empiricalCdfOfFintype_quantile ν hu x]
    nth_rw 1 [← cdf_uniformIooMeasure_of_mem_Icc ⟨cdf_nonneg ν x, cdf_le_one ν x⟩]
    exact le_csSup hbdd_u ⟨ProbabilityTheory.cdf ν x, rfl⟩
  · refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨t, rfl⟩; dsimp only
    rcases le_or_gt t 0 with ht0 | ht0
    · have hemp : empiricalCdfOfFintype u t = 0 := by
        simp only [empiricalCdfOfFintype_apply]
        rw [Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem
          (Set.mem_Iic.not.mpr (not_le.mpr (ht0.trans_lt (hu i).1))) _, mul_zero]
      rw [cdf_uniformIooMeasure_of_nonpos ht0, hemp, sub_self, abs_zero, ← ksStatistic_def]
      exact ksStatistic_nonneg _ _
    · rcases le_or_gt 1 t with ht1 | ht1
      · have hemp : empiricalCdfOfFintype u t = 1 := by
          simp only [empiricalCdfOfFintype_apply]
          rw [Finset.sum_congr rfl fun i _ ↦ by
              rw [Set.indicator_of_mem (Set.mem_Iic.mpr ((hu i).2.le.trans ht1)), Pi.one_apply],
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
        rw [cdf_uniformIooMeasure_of_one_le ht1, hemp, sub_self, abs_zero, ← ksStatistic_def]
        exact ksStatistic_nonneg _ _
      · let x := ν.quantile t
        have hcdf_x : ProbabilityTheory.cdf ν x = t := Measure.cdf_quantile_of_noAtoms ν ht0 ht1
        rw [cdf_uniformIooMeasure_of_mem_Icc ⟨ht0.le, ht1.le⟩, ← hcdf_x,
          ← empiricalCdfOfFintype_quantile ν hu x]
        exact le_csSup hbdd_ν ⟨x, rfl⟩

/-- **Kolmogorov--Massey exact distribution-freeness under $H_0$**: for every atomless Borel
probability measure `ν` on `ℝ` and every sample size `m ≥ 1`, `ksNullLaw ν m` equals
`universalKsNullLaw m`, independent of `ν`. -/
theorem ksNullLaw_eq_universalKsNullLaw (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (m : ℕ) [NeZero m] :
    ksNullLaw ν m = universalKsNullLaw m := by
  let U : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ uniformIooMeasure
  have hmap1 : uniformIooMeasure.map ν.quantile = ν := Measure.map_quantile_volume_Ioo ν
  have hsigma : ∀ _ : Fin m, SigmaFinite (uniformIooMeasure.map ν.quantile) :=
    fun _ ↦ hmap1.symm ▸ inferInstance
  have hpi_map : U.map (fun u i ↦ ν.quantile (u i)) = Measure.pi (fun _ : Fin m ↦ ν) := by
    simpa [U, hmap1] using Measure.pi_map_pi (μ := fun _ : Fin m ↦ uniformIooMeasure)
      (f := fun _ : Fin m ↦ ν.quantile) (fun _ ↦ (Measure.measurable_quantile ν).aemeasurable)
  have hmeas_q : Measurable (fun u : Fin m → ℝ ↦ fun i : Fin m ↦ ν.quantile (u i)) :=
    Measurable.of_eval fun i ↦ (Measure.measurable_quantile ν).comp (measurable_pi_apply i)
  have hae_Ioo : ∀ᵐ u ∂U, ∀ i : Fin m, u i ∈ Set.Ioo (0 : ℝ) 1 :=
    eventually_all.mpr fun _ ↦ Measure.tendsto_eval_ae_ae.eventually
      (by rw [uniformIooMeasure_def]; exact ae_restrict_mem measurableSet_Ioo)
  have hU_eq : (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1) = U := by
    simp_rw [← uniformIooMeasure_eq_uniformMeasure]; rfl
  rw [ksNullLaw_def, universalKsNullLaw_def, ksNullLaw_def, hU_eq, ← hpi_map,
    Measure.map_map (measurable_ksStatistic_cdf ν m) hmeas_q]
  exact Measure.map_congr (hae_Ioo.mono fun _ hu ↦ ksStatistic_cdf_quantile_eq ν hu)

/-- **Universal distribution-freeness of the Kolmogorov--Smirnov $p$-value**: for every atomless
Borel probability measure `ν` on `ℝ`,
`ksPValue ν m d = ksPValue (TauCeti.Probability.uniformMeasure 0 1) m d`. -/
theorem ksPValue_eq_universal (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (m : ℕ) [NeZero m] (d : ℝ) :
    ksPValue ν m d = ksPValue (TauCeti.Probability.uniformMeasure 0 1) m d := by
  rw [ksPValue_def, ksNullLaw_eq_universalKsNullLaw ν m, universalKsNullLaw_def, ksPValue_def]

/-- Random-variable `HasLaw` form of exact Kolmogorov--Smirnov distribution-freeness: for any i.i.d.
sample `Y : Fin m → Ω → ℝ` with atomless marginal law `ν`, the KS statistic has law
`universalKsNullLaw m`. -/
theorem hasLaw_ksStatistic_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν] {m : ℕ} [NeZero m]
    {Y : Fin m → Ω → ℝ} (hindep : iIndepFun Y P) (hY : ∀ i : Fin m, HasLaw (Y i) ν P) :
    HasLaw (fun ω ↦ ksStatistic (ProbabilityTheory.cdf ν) (fun i ↦ Y i ω))
      (universalKsNullLaw m) P := by
  have h_tup : HasLaw (fun ω (i : Fin m) ↦ Y i ω) (Measure.pi fun _ : Fin m ↦ ν) P :=
    ⟨AEMeasurable.of_eval fun i ↦ (hY i).aemeasurable, by
      rw [hindep.map_fun_eq_pi_map fun i ↦ (hY i).aemeasurable]; simp_rw [(hY _).map_eq]⟩
  rw [← ksNullLaw_eq_universalKsNullLaw ν m]
  exact (hasLaw_map (measurable_ksStatistic_cdf ν m).aemeasurable).fun_comp h_tup

/-- Pushforward-law identity `P.map (fun ω ↦ ksStatistic (cdf ν) (Y · ω)) = universalKsNullLaw m`
for any i.i.d. sample `Y : Fin m → Ω → ℝ` from an atomless Borel probability measure `ν`. -/
theorem hasLaw_ksStatistic_iid_eq_universalKsNullLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {m : ℕ} [NeZero m] {Y : Fin m → Ω → ℝ} (hindep : iIndepFun Y P)
    (hY : ∀ i : Fin m, HasLaw (Y i) ν P) :
    P.map (fun ω ↦ ksStatistic (ProbabilityTheory.cdf ν) (fun i ↦ Y i ω)) =
      universalKsNullLaw m :=
  (hasLaw_ksStatistic_iid hindep hY).map_eq

/-- Tail probability identity
`P.real {ω | d < D_m(ω)} = ksPValue (TauCeti.Probability.uniformMeasure 0 1) m d` for any i.i.d.
sample `Y : Fin m → Ω → ℝ` drawn from an atomless Borel probability measure `ν`. -/
theorem probReal_ksStatistic_gt_eq_universalKsPValue {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {m : ℕ} [NeZero m] {Y : Fin m → Ω → ℝ} (hindep : iIndepFun Y P)
    (hY : ∀ i : Fin m, HasLaw (Y i) ν P) (d : ℝ) :
    P.real {ω | d < ksStatistic (ProbabilityTheory.cdf ν) (fun i ↦ Y i ω)} =
      ksPValue (TauCeti.Probability.uniformMeasure 0 1) m d := by
  rw [(hasLaw_ksStatistic_iid hindep hY).measureReal_eq (p := fun t : ℝ ↦ d < t) measurableSet_Ioi,
    universalKsNullLaw_def]
  rfl

/-- **Exact distribution-freeness of the GTS Kolmogorov--Smirnov null law**: whenever
`(0 < β₊ ∧ 0 < α₊) ∨ (0 < β₋ ∧ 0 < α₋)` in the finite-variation regime, `gtsKsNullLaw` equals
`universalKsNullLaw m`, independent of `(μ, β₊, β₋, α₊, α₋, λ₊, λ₋)`. -/
theorem gtsKsNullLaw_eq_universalKsNullLaw (μ : ℝ) {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (hact : (0 < βPos ∧ 0 < αPos) ∨ (0 < βNeg ∧ 0 < αNeg)) (m : ℕ) [NeZero m] :
    gtsKsNullLaw μ βPos βNeg αPos αNeg lamPos lamNeg m = universalKsNullLaw m := by
  have : IsProbabilityMeasure (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) :=
    isProbabilityMeasure_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  have : NullSingletonClass (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) :=
    noAtoms_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hact
  exact ksNullLaw_eq_universalKsNullLaw _ m

/-- **Exact distribution-freeness of the GTS Kolmogorov--Smirnov $p$-value**: whenever
`(0 < β₊ ∧ 0 < α₊) ∨ (0 < β₋ ∧ 0 < α₋)` in the finite-variation regime, `gtsKsPValue` equals
`ksPValue (TauCeti.Probability.uniformMeasure 0 1) m d`. -/
theorem gtsKsPValue_eq_universal (μ : ℝ) {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (hact : (0 < βPos ∧ 0 < αPos) ∨ (0 < βNeg ∧ 0 < αNeg)) (m : ℕ) [NeZero m] (d : ℝ) :
    gtsKsPValue μ βPos βNeg αPos αNeg lamPos lamNeg m d =
      ksPValue (TauCeti.Probability.uniformMeasure 0 1) m d := by
  rw [gtsKsPValue_def, ksPValue_def, ← gtsKsNullLaw_def,
    gtsKsNullLaw_eq_universalKsNullLaw μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hact m,
    universalKsNullLaw_def, ksPValue_def]

/-- Parameter-bundle GTS null-law universality `p.ksNullLaw m = universalKsNullLaw m`. -/
theorem GTSParams.ksNullLaw_eq_universal (p : GTSParams)
    (hact : (0 < p.βPos ∧ 0 < p.αPos) ∨ (0 < p.βNeg ∧ 0 < p.αNeg)) (m : ℕ) [NeZero m] :
    p.ksNullLaw m = universalKsNullLaw m :=
  gtsKsNullLaw_eq_universalKsNullLaw p.μ p.βPos_lt_one p.βNeg_lt_one p.αPos_nonneg p.αNeg_nonneg
    p.lamPos_pos p.lamNeg_pos hact m

/-- Parameter-bundle GTS $p$-value universality
`p.ksPValue m d = ksPValue (TauCeti.Probability.uniformMeasure 0 1) m d`. -/
theorem GTSParams.ksPValue_eq_universal (p : GTSParams)
    (hact : (0 < p.βPos ∧ 0 < p.αPos) ∨ (0 < p.βNeg ∧ 0 < p.αNeg)) (m : ℕ) [NeZero m]
    (d : ℝ) :
    p.ksPValue m d =
      Papers.arxiv_2205_00586.ksPValue (TauCeti.Probability.uniformMeasure 0 1) m d :=
  gtsKsPValue_eq_universal p.μ p.βPos_lt_one p.βNeg_lt_one p.αPos_nonneg p.αNeg_nonneg
    p.lamPos_pos p.lamNeg_pos hact m d

/-- Random-variable $p$-value universality for an i.i.d. sample `Y : Fin m → Ω → ℝ` from
`p.measure`:
`P.real {ω | d < p.ksStatistic (Y · ω)} = ksPValue (TauCeti.Probability.uniformMeasure 0 1) m d`. -/
theorem GTSParams.probReal_ksStatistic_gt_eq_universalKsPValue (p : GTSParams)
    (hact : (0 < p.βPos ∧ 0 < p.αPos) ∨ (0 < p.βNeg ∧ 0 < p.αNeg))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ} [NeZero m]
    {Y : Fin m → Ω → ℝ} (hindep : iIndepFun Y P) (hY : ∀ i : Fin m, HasLaw (Y i) p.measure P)
    (d : ℝ) :
    P.real {ω | d < p.ksStatistic (fun i ↦ Y i ω)} =
      Papers.arxiv_2205_00586.ksPValue (TauCeti.Probability.uniformMeasure 0 1) m d := by
  have : NullSingletonClass p.measure := p.noAtoms hact
  simp_rw [GTSParams.ksStatistic_def, gtsKsStatistic_def,
    show gtsCdf p.μ p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg = ProbabilityTheory.cdf p.measure
      from funext fun x ↦ by rw [gtsCdf_def, GTSParams.measure_def]]
  exact Papers.arxiv_2205_00586.probReal_ksStatistic_gt_eq_universalKsPValue hindep hY d

end KolmogorovSmirnovNull

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

private lemma gts_ks_null_and_pv_of_act (p : GTSParams)
    (hact : (0 < p.βPos ∧ 0 < p.αPos) ∨ (0 < p.βNeg ∧ 0 < p.αNeg)) :
    (∀ y : ℝ, densityFourier p.density y = charFun p.measure (-y)) ∧
      densityFourier p.density 0 = 1 ∧
      (∀ φ : 𝓢(ℝ, ℂ), Tendsto
        (fun ε : ℝ ↦
          (∫ y in {y : ℝ | ε ≤ |y|}, (densityFourier p.density y / (Complex.I * y)) * φ y) +
            (Real.pi : ℂ) * densityFourier p.density 0 *
              TemperedDistribution.delta (0 : ℝ) φ)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ s : ℝ, (p.cdf s : ℂ) * angularSchwartzFourier φ s))) ∧
      (∀ x : ℝ, Tendsto
        (fun q : ℝ × ℝ ↦ pvComplexGilPelaez (densityFourier p.density) x q.1 q.2)
        ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 (p.cdf x : ℂ))) ∧
      (∀ x : ℝ, ¬ Integrable (complexGilPelaezIntegrand (densityFourier p.density) x) volume) ∧
      (∀ (m : ℕ) [NeZero m], p.ksNullLaw m = universalKsNullLaw m) ∧
      (∀ (m : ℕ) [NeZero m] (d : ℝ),
        p.ksPValue m d = ksPValue (TauCeti.Probability.uniformMeasure 0 1) m d) :=
  ⟨p.densityFourier_eq_charFun hact, p.densityFourier_zero hact,
    p.tendsto_fourier_cdf_temperedDistribution hact,
    p.tendsto_pvComplexGilPelaez_cdf hact,
    fun x ↦ by
      rw [GTSParams.density_def]
      exact not_integrable_complexGilPelaezIntegrand_gtsDensity p.μ p.βPos_lt_one p.βNeg_lt_one
        p.αPos_nonneg p.αNeg_nonneg p.lamPos_pos p.lamNeg_pos hact x,
    fun m _ ↦ p.ksNullLaw_eq_universal hact m, fun m _ d ↦ p.ksPValue_eq_universal hact m d⟩

/-- **Joint intended-domain witness** across `GTSParams.symmetricHalf` and all three empirical
maximum-likelihood GTS fits (`GTSParams.sp500Fit`, `GTSParams.spyFit`, `GTSParams.btcFit`),
simultaneously verifying the density Fourier link, tempered-distribution CDF Fourier identity,
Cauchy principal value Gil-Pelaez CDF inversion, origin non-integrability of the complex
integrand, and exact universality of the Kolmogorov--Smirnov null distribution and $p$-value
(including at sample size $m = 3048$). -/
theorem witness_gts_ks_null_and_pv :
    let Spec (p : GTSParams) : Prop :=
      (∀ y : ℝ, densityFourier p.density y = charFun p.measure (-y)) ∧
        densityFourier p.density 0 = 1 ∧
        (∀ φ : 𝓢(ℝ, ℂ), Tendsto
          (fun ε : ℝ ↦
            (∫ y in {y : ℝ | ε ≤ |y|}, (densityFourier p.density y / (Complex.I * y)) * φ y) +
              (Real.pi : ℂ) * densityFourier p.density 0 *
                TemperedDistribution.delta (0 : ℝ) φ)
          (𝓝[>] (0 : ℝ))
          (𝓝 (∫ s : ℝ, (p.cdf s : ℂ) * angularSchwartzFourier φ s))) ∧
        (∀ x : ℝ, Tendsto
          (fun q : ℝ × ℝ ↦ pvComplexGilPelaez (densityFourier p.density) x q.1 q.2)
          ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 (p.cdf x : ℂ))) ∧
        (∀ x : ℝ, ¬ Integrable (complexGilPelaezIntegrand (densityFourier p.density) x) volume) ∧
        (∀ (m : ℕ) [NeZero m], p.ksNullLaw m = universalKsNullLaw m) ∧
        (∀ (m : ℕ) [NeZero m] (d : ℝ),
          p.ksPValue m d = ksPValue (TauCeti.Probability.uniformMeasure 0 1) m d)
    Spec GTSParams.symmetricHalf ∧ Spec GTSParams.sp500Fit ∧ Spec GTSParams.spyFit ∧
      Spec GTSParams.btcFit ∧
      GTSParams.sp500Fit.ksNullLaw 3048 = universalKsNullLaw 3048 ∧
      GTSParams.spyFit.ksNullLaw 3048 = universalKsNullLaw 3048 ∧
      GTSParams.btcFit.ksNullLaw 3048 = universalKsNullLaw 3048 := by
  have hsym : (0 < GTSParams.symmetricHalf.βPos ∧ 0 < GTSParams.symmetricHalf.αPos) ∨
      (0 < GTSParams.symmetricHalf.βNeg ∧ 0 < GTSParams.symmetricHalf.αNeg) :=
    Or.inl ⟨(by norm_num : (0 : ℝ) < 1 / 2), zero_lt_one⟩
  have hsp : (0 < GTSParams.sp500Fit.βPos ∧ 0 < GTSParams.sp500Fit.αPos) ∨
      (0 < GTSParams.sp500Fit.βNeg ∧ 0 < GTSParams.sp500Fit.αNeg) :=
    Or.inl ⟨(by norm_num : (0 : ℝ) < 0.5174702), (by norm_num : (0 : ℝ) < 0.6735391)⟩
  have hspy : (0 < GTSParams.spyFit.βPos ∧ 0 < GTSParams.spyFit.αPos) ∨
      (0 < GTSParams.spyFit.βNeg ∧ 0 < GTSParams.spyFit.αNeg) :=
    Or.inl ⟨(by norm_num : (0 : ℝ) < 0.5235145), (by norm_num : (0 : ℝ) < 0.6365290)⟩
  have hbtc : (0 < GTSParams.btcFit.βPos ∧ 0 < GTSParams.btcFit.αPos) ∨
      (0 < GTSParams.btcFit.βNeg ∧ 0 < GTSParams.btcFit.αNeg) :=
    Or.inr ⟨(by norm_num : (0 : ℝ) < 0.3863913), (by norm_num : (0 : ℝ) < 0.2771887)⟩
  exact ⟨gts_ks_null_and_pv_of_act _ hsym, gts_ks_null_and_pv_of_act _ hsp,
    gts_ks_null_and_pv_of_act _ hspy, gts_ks_null_and_pv_of_act _ hbtc,
    GTSParams.sp500Fit.ksNullLaw_eq_universal hsp 3048,
    GTSParams.spyFit.ksNullLaw_eq_universal hspy 3048,
    GTSParams.btcFit.ksNullLaw_eq_universal hbtc 3048⟩

end Witnesses

end Papers.arxiv_2205_00586
