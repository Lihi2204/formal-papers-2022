module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanyan Wang, Wanchun Liu, Xiangyun Zhou,
   "Splitting Receiver with Joint Envelope and Coherent Detection", arXiv:2203.00909 (v1),
   https://arxiv.org/abs/2203.00909. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00909.ReceiverBenchmarks
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import PaperLib.Probability.HarmonizableStable.LePageConst

import PaperLib.InformationTheory.GaussianChannel
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Canonical Probability Space, Phase Invariance, and Exact CD/ED Channel Reductions

This module constructs the canonical probability space for the baseband ED-CD splitting receiver of
Yanyan Wang, Wanchun Liu, and Xiangyun Zhou, *"Splitting Receiver with Joint Envelope and Coherent
Detection"* (`arXiv:2203.00909v1`), proves measure-theoretic properties of the circularly symmetric
complex Gaussian noise laws, and establishes the exact channel-law mutual information identities
under standard Lean axioms:

1. **Circularly Symmetric Complex Gaussian Law on $\mathbb{C}$**:
   - `cnMeasure`: zero-mean circularly symmetric complex Gaussian measure $\mathcal{CN}(0, v)$
     built on `ProbabilityTheory.complexGaussianMeasure`.
   - `cnMeasure_eq_withDensity`, `integrable_complexGaussianPDF`,
     `integral_complexGaussianPDF_eq_one`, and `cnMeasure_map_mul_phaseFactor`: density
     representation against `complexGaussianPDF`, integrability and normalization, and exact
     invariance under phase rotation $z \mapsto e^{j\phi} z$.
2. **Canonical Probability Space and Output Random Variables (Section II, Eqs. (1)–(4))**:
   - `ChannelSpace`, `channelProbSpace`, coordinate random variables `txInput`, `antNoise`,
     `covNoise`, `recNoise`, joint output random variables `rawOutputRV` and `equivOutputRV`, and
     mutual information functionals `rawSplittingMutualInfoBits` and `splittingMutualInfoBits`
     defined via `InformationTheory.mutualInfoRV`.
3. **Phase De-rotation Invariance (Section II)**:
   - `rawSplittingMutualInfoBits_eq_splittingMutualInfoBits`: mutual information is invariant under
     replacing the raw channel outputs `(rawCDSignal, rawEDSignal)` by the phase-de-rotated
     equivalent outputs `(equivCDSignal, equivEDSignal)`.
4. **Exact Boundary Reductions (Appendix B, Eqs. (B.1)–(B.2))**:
   - `splittingMutualInfoBits_one_eq_cdMutualInfo`: at $\rho = 1$, the canonical splitting-receiver
     mutual information equals the closed-form coherent detection benchmark `cdMutualInfo`.
   - `splittingMutualInfoBits_zero_eq_edMutualInfoRV`: at $\rho = 0$, the canonical
     splitting-receiver mutual information reduces to the mutual information between the input and
     the envelope detector branch alone.

## Main declarations

- `Papers.arxiv_2203_00909.cnMeasure`,
  `Papers.arxiv_2203_00909.cnMeasure_eq_withDensity`,
  `Papers.arxiv_2203_00909.integrable_complexGaussianPDF`,
  `Papers.arxiv_2203_00909.integral_complexGaussianPDF_eq_one`,
  `Papers.arxiv_2203_00909.cnMeasure_map_mul_phaseFactor`
- `Papers.arxiv_2203_00909.ChannelSpace`,
  `Papers.arxiv_2203_00909.channelProbSpace`,
  `Papers.arxiv_2203_00909.txInput`, `Papers.arxiv_2203_00909.antNoise`,
  `Papers.arxiv_2203_00909.covNoise`, `Papers.arxiv_2203_00909.recNoise`,
  `Papers.arxiv_2203_00909.rawOutputRV`, `Papers.arxiv_2203_00909.equivOutputRV`,
  `Papers.arxiv_2203_00909.splittingMutualInfoBits`,
  `Papers.arxiv_2203_00909.rawSplittingMutualInfoBits`
- `Papers.arxiv_2203_00909.rawSplittingMutualInfoBits_eq_splittingMutualInfoBits`
- `Papers.arxiv_2203_00909.splittingMutualInfoBits_one_eq_cdMutualInfo`
- `Papers.arxiv_2203_00909.splittingMutualInfoBits_zero_eq_edMutualInfoRV`
-/

public section

open Complex Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ComplexOrder ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2203_00909

/-! ### 1. Circularly Symmetric Complex Gaussian Measure on `ℂ` -/

/-- Zero-mean circularly symmetric complex Gaussian probability measure $\mathcal{CN}(0, v)$ on
$\mathbb{C}$ with total variance $v \ge 0$ (so each real coordinate has variance $v / 2$). -/
noncomputable def cnMeasure (v : ℝ) : Measure ℂ :=
  ProbabilityTheory.complexGaussianMeasure (Real.sqrt (v / 2)).toNNReal

/-- Definitional unfolding of `cnMeasure`. -/
theorem cnMeasure_def (v : ℝ) :
    cnMeasure v = ProbabilityTheory.complexGaussianMeasure (Real.sqrt (v / 2)).toNNReal := by
  rfl

/-- `cnMeasure v` is a probability measure on $\mathbb{C}$ for every $v \in \mathbb{R}$. -/
instance instIsProbabilityMeasure_cnMeasure (v : ℝ) : IsProbabilityMeasure (cnMeasure v) := by
  rw [cnMeasure_def]
  infer_instance

private lemma sqrt_half_toNNReal_sq {v : ℝ} (hv : 0 ≤ v) :
    (Real.sqrt (v / 2)).toNNReal ^ 2 = (v / 2).toNNReal := by
  apply NNReal.eq
  push_cast
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.coe_toNNReal _ (by linarith),
    Real.sq_sqrt (by linarith)]

private lemma equivRealProd_symm_eq_add_mul_I :
    (Complex.measurableEquivRealProd.symm : ℝ × ℝ → ℂ) =
      fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
  funext p
  change Complex.equivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  exact Complex.equivRealProd_symm_apply p

private lemma posSemidef_unitMatrix_ofReal {v : ℝ} (hv : 0 ≤ v) :
    (Matrix.of fun _ _ : Unit ↦ (v : ℂ)).PosSemidef := by
  have hdiag : (Matrix.of fun _ _ : Unit ↦ (v : ℂ)) =
      Matrix.diagonal (fun _ : Unit ↦ (v : ℂ)) := by
    ext ⟨⟩ ⟨⟩
    simp
  rw [hdiag]
  exact Matrix.PosSemidef.diagonal fun _ ↦ Complex.nonneg_iff.mpr ⟨hv, rfl⟩

private lemma cnMeasure_eq_complexGaussian1D {v : ℝ} (hv : 0 ≤ v) :
    cnMeasure v = InformationTheory.complexGaussian1D 0 v := by
  have hC : (Matrix.of fun _ _ : Unit ↦ (v : ℂ)).PosSemidef := posSemidef_unitMatrix_ofReal hv
  have hreim :=
    TauCeti.Probability.map_re_im_sub_eval_properComplexGaussianMeasure
      (fun _ : Unit ↦ (0 : ℂ)) hC ()
  simp only [Complex.zero_re, Complex.zero_im, sub_zero,
    Matrix.of_apply, Complex.ofReal_re] at hreim
  have hmeas_eval : Measurable (fun z : Unit → ℂ ↦ z ()) := measurable_pi_apply ()
  have hmeas_reim : Measurable (fun z : Unit → ℂ ↦ ((z ()).re, (z ()).im)) :=
    (Complex.measurable_re.comp hmeas_eval).prodMk (Complex.measurable_im.comp hmeas_eval)
  have hmeas_symm : Measurable (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
    fun_prop
  have hcomp :
      (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∘
          (fun z : Unit → ℂ ↦ ((z ()).re, (z ()).im)) =
        fun z : Unit → ℂ ↦ z () := by
    funext z
    simp [Complex.re_add_im]
  rw [cnMeasure_def, ProbabilityTheory.complexGaussianMeasure_def, sqrt_half_toNNReal_sq hv,
    ← hreim, Measure.map_map hmeas_symm hmeas_reim, hcomp, InformationTheory.complexGaussian1D_def]

/-- For $v > 0$, `cnMeasure v` has Lebesgue density `complexGaussianPDF 0 v` on $\mathbb{C}$. -/
theorem cnMeasure_eq_withDensity {v : ℝ} (hv : 0 < v) :
    cnMeasure v = volume.withDensity (fun z ↦ ENNReal.ofReal (complexGaussianPDF 0 v z)) := by
  have hv2 : 0 < v / 2 := half_pos hv
  have hσne : (v / 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv2).ne'
  rw [cnMeasure_def, ProbabilityTheory.complexGaussianMeasure_def, sqrt_half_toNNReal_sq hv.le,
    gaussianReal_of_var_ne_zero 0 hσne]
  have hmeas_pdf : Measurable (gaussianPDF 0 (v / 2).toNNReal) := measurable_gaussianPDF _ _
  rw [MeasureTheory.prod_withDensity hmeas_pdf hmeas_pdf, ← equivRealProd_symm_eq_add_mul_I,
    MeasurableEquiv.map_withDensity Complex.measurableEquivRealProd.symm]
  have hvol :
      ((volume : Measure ℝ).prod (volume : Measure ℝ)).map
          Complex.measurableEquivRealProd.symm =
        (volume : Measure ℂ) :=
    Complex.volume_preserving_equiv_real_prod.symm.map_eq
  rw [hvol]
  congr 1
  funext z
  have hz : Complex.measurableEquivRealProd z = (z.re, z.im) := rfl
  simp only [MeasurableEquiv.symm_symm, hz, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simpa using (complexGaussianPDF_eq_mul_gaussianPDFReal 0 hv z).symm

private lemma measurable_complexGaussianPDF (μ : ℂ) (v : ℝ) :
    Measurable (complexGaussianPDF μ v) := by
  have hfun :
      complexGaussianPDF μ v =
        fun z ↦ (Real.pi * v)⁻¹ * Real.exp (-Complex.normSq (z - μ) / v) :=
    funext (complexGaussianPDF_def μ v)
  rw [hfun]
  have hns : Continuous fun z : ℂ ↦ Complex.normSq (z - μ) :=
    Complex.continuous_normSq.comp (continuous_id.sub continuous_const)
  exact (continuous_const.mul (Real.continuous_exp.comp (hns.neg.div_const v))).measurable

private lemma lintegral_complexGaussianPDF_zero_eq_one {v : ℝ} (hv : 0 < v) :
    ∫⁻ z : ℂ, ENNReal.ofReal (complexGaussianPDF 0 v z) = 1 := by
  have h1 : (cnMeasure v) Set.univ = 1 := measure_univ
  rw [cnMeasure_eq_withDensity hv, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h1
  exact h1

/-- For every $\mu \in \mathbb{C}$ and $v > 0$, `complexGaussianPDF μ v` is Lebesgue integrable on
$\mathbb{C}$. -/
theorem integrable_complexGaussianPDF (μ : ℂ) {v : ℝ} (hv : 0 < v) :
    Integrable (complexGaussianPDF μ v) volume := by
  have hzero : Integrable (complexGaussianPDF 0 v) volume := by
    refine ⟨(measurable_complexGaussianPDF 0 v).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun z ↦ complexGaussianPDF_nonneg 0 hv.le z)]
    rw [lintegral_complexGaussianPDF_zero_eq_one hv]
    exact ENNReal.one_lt_top
  have hshift : complexGaussianPDF μ v = fun z : ℂ ↦ complexGaussianPDF 0 v (z - μ) := by
    funext z
    simp [complexGaussianPDF_def]
  rw [hshift]
  exact hzero.comp_sub_right μ

/-- For every $\mu \in \mathbb{C}$ and $v > 0$, the integral of `complexGaussianPDF μ v` over
$\mathbb{C}$ equals $1$. -/
theorem integral_complexGaussianPDF_eq_one (μ : ℂ) {v : ℝ} (hv : 0 < v) :
    ∫ z : ℂ, complexGaussianPDF μ v z = 1 := by
  have hshift : complexGaussianPDF μ v = fun z : ℂ ↦ complexGaussianPDF 0 v (z - μ) := by
    funext z
    simp [complexGaussianPDF_def]
  rw [hshift, MeasureTheory.integral_sub_right_eq_self (complexGaussianPDF 0 v) μ,
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun z ↦ complexGaussianPDF_nonneg 0 hv.le z)
      (measurable_complexGaussianPDF 0 v).aestronglyMeasurable,
    lintegral_complexGaussianPDF_zero_eq_one hv, ENNReal.toReal_one]

/-- Circular symmetry of `cnMeasure`: multiplying by $e^{j\phi}$ preserves $\mathcal{CN}(0, v)$
for every $\phi \in \mathbb{R}$ and $v > 0$. -/
theorem cnMeasure_map_mul_phaseFactor (φ : ℝ) {v : ℝ} (hv : 0 < v) :
    (cnMeasure v).map (fun z ↦ phaseFactor φ * z) = cnMeasure v := by
  rw [cnMeasure_eq_complexGaussian1D hv.le,
    InformationTheory.map_const_mul_complexGaussian1D (phaseFactor φ) 0 hv.le,
    mul_zero, norm_phaseFactor, one_pow, mul_one]

/-! ### 2. Canonical Probability Space and Splitting Receiver Random Variables (Section II) -/

/-- Underlying sample space $\mathbb{C} \times \mathbb{C} \times \mathbb{C} \times \mathbb{R}$ for
the four mutually independent random variables $(\tilde{X}, \tilde{W}, \tilde{Z}, N)$. -/
abbrev ChannelSpace : Type := ℂ × ℂ × ℂ × ℝ

/-- Canonical product probability measure for $(\tilde{X}, \tilde{W}, \tilde{Z}, N) \sim
\mathcal{CN}(0, 1) \otimes \mathcal{CN}(0, \sigma_{\mathrm{A}}^2) \otimes
\mathcal{CN}(0, \sigma_{\mathrm{cov}}^2) \otimes \mathcal{N}(0, \sigma_{\mathrm{rec}}^2)$. -/
noncomputable def channelProbSpace (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) :
    Measure (ℂ × ℂ × ℂ × ℝ) :=
  (cnMeasure 1).prod
    ((cnMeasure σ_A_sq).prod
      ((cnMeasure σ_cov_sq).prod (gaussianReal 0 σ_rec_sq.toNNReal)))

/-- Definitional unfolding of `channelProbSpace`. -/
theorem channelProbSpace_def (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) :
    channelProbSpace σ_A_sq σ_cov_sq σ_rec_sq =
      (cnMeasure 1).prod
        ((cnMeasure σ_A_sq).prod
          ((cnMeasure σ_cov_sq).prod (gaussianReal 0 σ_rec_sq.toNNReal))) := by
  rfl

/-- `channelProbSpace` is a probability measure on $\mathbb{C} \times \mathbb{C} \times \mathbb{C}
\times \mathbb{R}$. -/
instance instIsProbabilityMeasure_channelProbSpace (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) :
    IsProbabilityMeasure (channelProbSpace σ_A_sq σ_cov_sq σ_rec_sq) := by
  rw [channelProbSpace_def]
  infer_instance

/-- Transmitted complex symbol $\tilde{X}(\omega) = \omega_1$. -/
def txInput (ω : ℂ × ℂ × ℂ × ℝ) : ℂ := ω.1

/-- Definitional unfolding of `txInput`. -/
theorem txInput_def (ω : ℂ × ℂ × ℂ × ℝ) : txInput ω = ω.1 := by rfl

/-- Antenna noise $\tilde{W}(\omega) = \omega_2$. -/
def antNoise (ω : ℂ × ℂ × ℂ × ℝ) : ℂ := ω.2.1

/-- Definitional unfolding of `antNoise`. -/
theorem antNoise_def (ω : ℂ × ℂ × ℂ × ℝ) : antNoise ω = ω.2.1 := by rfl

/-- RF-to-baseband conversion noise $\tilde{Z}(\omega) = \omega_3$. -/
def covNoise (ω : ℂ × ℂ × ℂ × ℝ) : ℂ := ω.2.2.1

/-- Definitional unfolding of `covNoise`. -/
theorem covNoise_def (ω : ℂ × ℂ × ℂ × ℝ) : covNoise ω = ω.2.2.1 := by rfl

/-- Envelope-detector rectifier noise $N(\omega) = \omega_4$. -/
def recNoise (ω : ℂ × ℂ × ℂ × ℝ) : ℝ := ω.2.2.2

/-- Definitional unfolding of `recNoise`. -/
theorem recNoise_def (ω : ℂ × ℂ × ℂ × ℝ) : recNoise ω = ω.2.2.2 := by rfl

/-- `txInput` is measurable. -/
theorem measurable_txInput : Measurable txInput := by
  change Measurable fun ω : ℂ × ℂ × ℂ × ℝ ↦ ω.1
  fun_prop

/-- `antNoise` is measurable. -/
theorem measurable_antNoise : Measurable antNoise := by
  change Measurable fun ω : ℂ × ℂ × ℂ × ℝ ↦ ω.2.1
  fun_prop

/-- `covNoise` is measurable. -/
theorem measurable_covNoise : Measurable covNoise := by
  change Measurable fun ω : ℂ × ℂ × ℂ × ℝ ↦ ω.2.2.1
  fun_prop

/-- `recNoise` is measurable. -/
theorem measurable_recNoise : Measurable recNoise := by
  change Measurable fun ω : ℂ × ℂ × ℂ × ℝ ↦ ω.2.2.2
  fun_prop

/-- Joint raw splitting receiver output $(\tilde{Y}'_1, Y_2)$ before phase de-rotation
(Section II, Equations (1)–(2)). -/
noncomputable def rawOutputRV (ρ P : ℝ) (h : ℂ) (ω : ℂ × ℂ × ℂ × ℝ) : ℂ × ℝ :=
  (rawCDSignal ρ P h (txInput ω) (antNoise ω) (covNoise ω),
    rawEDSignal ρ P h (txInput ω) (antNoise ω) (recNoise ω))

/-- Definitional unfolding of `rawOutputRV`. -/
theorem rawOutputRV_def (ρ P : ℝ) (h : ℂ) (ω : ℂ × ℂ × ℂ × ℝ) :
    rawOutputRV ρ P h ω =
      (rawCDSignal ρ P h (txInput ω) (antNoise ω) (covNoise ω),
        rawEDSignal ρ P h (txInput ω) (antNoise ω) (recNoise ω)) := by
  rfl

/-- Joint equivalent splitting receiver output $(\tilde{Y}_1, Y_2)$ after phase de-rotation
(Section II, Equations (3)–(4)). -/
noncomputable def equivOutputRV (ρ P : ℝ) (h : ℂ) (ω : ℂ × ℂ × ℂ × ℝ) : ℂ × ℝ :=
  (equivCDSignal ρ P h (txInput ω) (antNoise ω) (covNoise ω),
    equivEDSignal ρ P h (txInput ω) (antNoise ω) (recNoise ω))

/-- Definitional unfolding of `equivOutputRV`. -/
theorem equivOutputRV_def (ρ P : ℝ) (h : ℂ) (ω : ℂ × ℂ × ℂ × ℝ) :
    equivOutputRV ρ P h ω =
      (equivCDSignal ρ P h (txInput ω) (antNoise ω) (covNoise ω),
        equivEDSignal ρ P h (txInput ω) (antNoise ω) (recNoise ω)) := by
  rfl

/-- `rawOutputRV ρ P h` is measurable. -/
theorem measurable_rawOutputRV (ρ P : ℝ) (h : ℂ) : Measurable (rawOutputRV ρ P h) := by
  have h1 : Measurable fun ω : ℂ × ℂ × ℂ × ℝ ↦
      rawCDSignal ρ P h (txInput ω) (antNoise ω) (covNoise ω) := by
    simp only [rawCDSignal_def]
    exact (measurable_const.mul
      ((measurable_const.mul measurable_txInput).add measurable_antNoise)).add measurable_covNoise
  have h2 : Measurable fun ω : ℂ × ℂ × ℂ × ℝ ↦
      rawEDSignal ρ P h (txInput ω) (antNoise ω) (recNoise ω) := by
    simp only [rawEDSignal_def]
    exact (measurable_const.mul
      (((measurable_const.mul measurable_txInput).add measurable_antNoise).norm)).add
      measurable_recNoise
  exact h1.prodMk h2

/-- `equivOutputRV ρ P h` is measurable. -/
theorem measurable_equivOutputRV (ρ P : ℝ) (h : ℂ) : Measurable (equivOutputRV ρ P h) := by
  have h1 : Measurable fun ω : ℂ × ℂ × ℂ × ℝ ↦
      equivCDSignal ρ P h (txInput ω) (antNoise ω) (covNoise ω) := by
    simp only [equivCDSignal_def]
    exact (measurable_const.mul
      ((measurable_const.mul measurable_txInput).add measurable_antNoise)).add measurable_covNoise
  have h2 : Measurable fun ω : ℂ × ℂ × ℂ × ℝ ↦
      equivEDSignal ρ P h (txInput ω) (antNoise ω) (recNoise ω) := by
    simp only [equivEDSignal_def]
    exact (measurable_const.mul
      (((measurable_const.mul measurable_txInput).add measurable_antNoise).norm)).add
      measurable_recNoise
  exact h1.prodMk h2

/-- Canonical mutual information $\mathcal{I}(\tilde{X}; \tilde{Y}_1, Y_2)$ in bits for the
phase-de-rotated splitting receiver model on `channelProbSpace`. -/
noncomputable def splittingMutualInfoBits (ρ P : ℝ) (h : ℂ)
    (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) : ℝ :=
  (InformationTheory.mutualInfoRV txInput (equivOutputRV ρ P h)
    (channelProbSpace σ_A_sq σ_cov_sq σ_rec_sq)).toReal / Real.log 2

/-- Definitional unfolding of `splittingMutualInfoBits`. -/
theorem splittingMutualInfoBits_def (ρ P : ℝ) (h : ℂ)
    (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) :
    splittingMutualInfoBits ρ P h σ_A_sq σ_cov_sq σ_rec_sq =
      (InformationTheory.mutualInfoRV txInput (equivOutputRV ρ P h)
        (channelProbSpace σ_A_sq σ_cov_sq σ_rec_sq)).toReal / Real.log 2 := by
  rfl

/-- Canonical mutual information $\mathcal{I}(\tilde{X}; \tilde{Y}'_1, Y_2)$ in bits for the raw
splitting receiver model before phase de-rotation. -/
noncomputable def rawSplittingMutualInfoBits (ρ P : ℝ) (h : ℂ)
    (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) : ℝ :=
  (InformationTheory.mutualInfoRV txInput (rawOutputRV ρ P h)
    (channelProbSpace σ_A_sq σ_cov_sq σ_rec_sq)).toReal / Real.log 2

/-- Definitional unfolding of `rawSplittingMutualInfoBits`. -/
theorem rawSplittingMutualInfoBits_def (ρ P : ℝ) (h : ℂ)
    (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) :
    rawSplittingMutualInfoBits ρ P h σ_A_sq σ_cov_sq σ_rec_sq =
      (InformationTheory.mutualInfoRV txInput (rawOutputRV ρ P h)
        (channelProbSpace σ_A_sq σ_cov_sq σ_rec_sq)).toReal / Real.log 2 := by
  rfl

/-! ### 3. Phase De-rotation Invariance of Mutual Information (Section II) -/

private lemma mutualInfoRV_comp_right_eq_of_leftInverse
    {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {g : β → γ} {gInv : γ → β}
    (hg : Measurable g) (hgInv : Measurable gInv) (hinv : ∀ y, gInv (g y) = y) :
    InformationTheory.mutualInfoRV X (g ∘ Y) P = InformationTheory.mutualInfoRV X Y P := by
  apply le_antisymm
  · simpa using InformationTheory.mutualInfoRV_comp_le hX hY measurable_id hg
  · have hle :=
      InformationTheory.mutualInfoRV_comp_le hX (hg.comp_aemeasurable hY) measurable_id hgInv
    have hcomp : gInv ∘ (g ∘ Y) = Y := by
      funext ω
      exact hinv (Y ω)
    simpa [hcomp] using hle

/-- **Section II Phase De-rotation Invariance**: for $\tilde{h} = \|\tilde{h}\| e^{j\phi}$ and
positive complex noise variances $\sigma_{\mathrm{A}}^2, \sigma_{\mathrm{cov}}^2 > 0$, the raw
splitting receiver outputs `(rawCDSignal, rawEDSignal)` and the phase-de-rotated outputs
`(equivCDSignal, equivEDSignal)` have identical mutual information with the transmitted symbol
$\tilde{X}$. -/
theorem rawSplittingMutualInfoBits_eq_splittingMutualInfoBits (ρ P φ : ℝ) (h : ℂ)
    (hh : h = (‖h‖ : ℂ) * phaseFactor φ)
    {σ_A_sq σ_cov_sq σ_rec_sq : ℝ} (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) :
    rawSplittingMutualInfoBits ρ P h σ_A_sq σ_cov_sq σ_rec_sq =
      splittingMutualInfoBits ρ P h σ_A_sq σ_cov_sq σ_rec_sq := by
  let P₀ : Measure (ℂ × ℂ × ℂ × ℝ) := channelProbSpace σ_A_sq σ_cov_sq σ_rec_sq
  let g : ℂ × ℝ → ℂ × ℝ := fun p ↦ (phaseFactor (-φ) * p.1, p.2)
  let gInv : ℂ × ℝ → ℂ × ℝ := fun p ↦ (phaseFactor φ * p.1, p.2)
  have hg : Measurable g := (measurable_const.mul measurable_fst).prodMk measurable_snd
  have hgInv : Measurable gInv := (measurable_const.mul measurable_fst).prodMk measurable_snd
  have hginv : ∀ p : ℂ × ℝ, gInv (g p) = p := by
    intro ⟨y₁, y₂⟩
    simp [g, gInv, ← mul_assoc]
  have hmi_g :
      InformationTheory.mutualInfoRV txInput (g ∘ rawOutputRV ρ P h) P₀ =
        InformationTheory.mutualInfoRV txInput (rawOutputRV ρ P h) P₀ :=
    mutualInfoRV_comp_right_eq_of_leftInverse
      measurable_txInput.aemeasurable (measurable_rawOutputRV ρ P h).aemeasurable
      hg hgInv hginv
  let rot : (ℂ × ℂ × ℂ × ℝ) → (ℂ × ℂ × ℂ × ℝ) :=
    Prod.map id (Prod.map (fun z ↦ phaseFactor (-φ) * z)
      (Prod.map (fun z ↦ phaseFactor (-φ) * z) id))
  have hmp_rot : MeasurePreserving rot P₀ P₀ := by
    have h1 : MeasurePreserving (id : ℂ → ℂ) (cnMeasure 1) (cnMeasure 1) :=
      MeasurePreserving.id _
    have h2 : MeasurePreserving (fun z ↦ phaseFactor (-φ) * z)
        (cnMeasure σ_A_sq) (cnMeasure σ_A_sq) :=
      ⟨by fun_prop, cnMeasure_map_mul_phaseFactor (-φ) hA⟩
    have h3 : MeasurePreserving (fun z ↦ phaseFactor (-φ) * z)
        (cnMeasure σ_cov_sq) (cnMeasure σ_cov_sq) :=
      ⟨by fun_prop, cnMeasure_map_mul_phaseFactor (-φ) hcov⟩
    have h4 : MeasurePreserving (id : ℝ → ℝ)
        (gaussianReal 0 σ_rec_sq.toNNReal) (gaussianReal 0 σ_rec_sq.toNNReal) :=
      MeasurePreserving.id _
    exact h1.prod (h2.prod (h3.prod h4))
  have hfun_eq :
      (fun ω ↦ (txInput ω, (g ∘ rawOutputRV ρ P h) ω)) =
        (fun ω ↦ (txInput ω, equivOutputRV ρ P h ω)) ∘ rot := by
    funext ⟨x, w, z, n⟩
    simp only [Function.comp_apply, g, rot, Prod.map_apply, id_eq, rawOutputRV_def,
      equivOutputRV_def, txInput_def, antNoise_def, covNoise_def, recNoise_def]
    exact Prod.ext rfl (Prod.ext
      (phaseDerotate_rawCDSignal_eq_equivCDSignal ρ P φ h x w z hh)
      (rawEDSignal_eq_equivEDSignal ρ P φ h x w n hh))
  have hmi_eq :
      InformationTheory.mutualInfoRV txInput (g ∘ rawOutputRV ρ P h) P₀ =
        InformationTheory.mutualInfoRV txInput (equivOutputRV ρ P h) P₀ := by
    rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfoRV_def, hfun_eq,
      ← Measure.map_map
        (measurable_txInput.prodMk (measurable_equivOutputRV ρ P h)) hmp_rot.measurable,
      hmp_rot.map_eq]
  rw [rawSplittingMutualInfoBits_def, splittingMutualInfoBits_def, ← hmi_g, hmi_eq]

/-! ### 4. Exact Boundary Reductions at `ρ = 1` (CD) and `ρ = 0` (ED) (Appendix B) -/

private lemma mutualInfoRV_prod_drop_indep_left
    {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace γ] [Nonempty γ]
    {X : Ω → α} {U : Ω → γ} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hU : Measurable U) (hY : Measurable Y)
    (hind : U ⟂ᵢ[P] fun ω ↦ (X ω, Y ω)) :
    InformationTheory.mutualInfoRV X (fun ω ↦ (U ω, Y ω)) P =
      InformationTheory.mutualInfoRV X Y P := by
  rw [InformationTheory.mutualInfoRV_prod_right_eq_add
    hX.aemeasurable hU.aemeasurable hY.aemeasurable,
    InformationTheory.condMutualInfoRV_comm
      hX.aemeasurable hU.aemeasurable hY.aemeasurable,
    InformationTheory.condMutualInfoRV_eq_zero_of_indepFun
      hU.aemeasurable hX.aemeasurable hY.aemeasurable hind,
    add_zero]

private lemma mutualInfoRV_prod_drop_indep_right
    {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace γ] [Nonempty γ]
    {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (hU : Measurable U)
    (hind : U ⟂ᵢ[P] fun ω ↦ (X ω, Y ω)) :
    InformationTheory.mutualInfoRV X (fun ω ↦ (Y ω, U ω)) P =
      InformationTheory.mutualInfoRV X Y P := by
  have hswap :
      InformationTheory.mutualInfoRV X (fun ω ↦ (Y ω, U ω)) P =
        InformationTheory.mutualInfoRV X (fun ω ↦ (U ω, Y ω)) P := by
    simpa [Function.comp_def] using
      (mutualInfoRV_comp_right_eq_of_leftInverse
        hX.aemeasurable (hY.prodMk hU).aemeasurable
        measurable_swap measurable_swap (fun p ↦ Prod.swap_swap p)).symm
  rw [hswap]
  exact mutualInfoRV_prod_drop_indep_left hX hU hY hind

private lemma measurePreserving_prodAssoc_symm
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun x : α × β × γ ↦ ((x.1, x.2.1), x.2.2))
      (μ.prod (ν.prod ρ)) ((μ.prod ν).prod ρ) := by
  have hf : Measurable fun x : α × β × γ ↦ ((x.1, x.2.1), x.2.2) := by
    exact (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  refine ⟨hf, ?_⟩
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hf (hs.prod ht), Measure.prod_apply (hf (hs.prod ht))]
  have hpre :
      ∀ a : α,
        Prod.mk a ⁻¹' ((fun x : α × β × γ ↦ ((x.1, x.2.1), x.2.2)) ⁻¹' (s ×ˢ t)) =
          (Prod.mk a ⁻¹' s) ×ˢ t := by
    intro a
    ext ⟨b, c⟩
    simp
  simp_rw [hpre, Measure.prod_prod]
  rw [lintegral_mul_const _ (measurable_measure_prodMk_left hs), Measure.prod_apply hs]

private lemma indepFun_of_measurePreserving_prod
    {Ω α β γ δ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {e : Ω → α × β} (he : MeasurePreserving e P (μ.prod ν))
    {f : α → γ} {g : β → δ} (hf : Measurable f) (hg : Measurable g) :
    (fun ω ↦ f (e ω).1) ⟂ᵢ[P] (fun ω ↦ g (e ω).2) := by
  have hf' : Measurable fun ω ↦ f (e ω).1 := hf.comp (measurable_fst.comp he.measurable)
  have hg' : Measurable fun ω ↦ g (e ω).2 := hg.comp (measurable_snd.comp he.measurable)
  rw [indepFun_iff_map_prod_eq_prod_map_map hf'.aemeasurable hg'.aemeasurable]
  have h1 :
      P.map (fun ω ↦ (f (e ω).1, g (e ω).2)) = (μ.prod ν).map (Prod.map f g) := by
    have hcomp : (fun ω ↦ (f (e ω).1, g (e ω).2)) = Prod.map f g ∘ e := rfl
    rw [hcomp, ← Measure.map_map (hf.prodMap hg) he.measurable, he.map_eq]
  have h2 : P.map (fun ω ↦ f (e ω).1) = μ.map f := by
    have hcomp : (fun ω ↦ f (e ω).1) = f ∘ Prod.fst ∘ e := rfl
    rw [hcomp, ← Measure.map_map hf (measurable_fst.comp he.measurable),
      ← Measure.map_map measurable_fst he.measurable, he.map_eq, Measure.map_fst_prod,
      measure_univ, one_smul]
  have h3 : P.map (fun ω ↦ g (e ω).2) = ν.map g := by
    have hcomp : (fun ω ↦ g (e ω).2) = g ∘ Prod.snd ∘ e := rfl
    rw [hcomp, ← Measure.map_map hg (measurable_snd.comp he.measurable),
      ← Measure.map_map measurable_snd he.measurable, he.map_eq, Measure.map_snd_prod,
      measure_univ, one_smul]
  rw [h1, h2, h3, Measure.map_prod_map μ ν hf hg]

private lemma indepFun_recNoise_of_comp {α : Type*} [MeasurableSpace α]
    (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) {f : (ℂ × ℂ) × ℂ → α} (hf : Measurable f) :
    recNoise ⟂ᵢ[channelProbSpace σ_A_sq σ_cov_sq σ_rec_sq]
      (fun ω : ℂ × ℂ × ℂ × ℝ ↦ f ((ω.1, ω.2.1), ω.2.2.1)) := by
  let μ₁ := cnMeasure 1
  let μ₂ := cnMeasure σ_A_sq
  let μ₃ := cnMeasure σ_cov_sq
  let μ₄ := gaussianReal 0 σ_rec_sq.toNNReal
  have hmp1 := measurePreserving_prodAssoc_symm μ₁ μ₂ (μ₃.prod μ₄)
  have hmp2 := measurePreserving_prodAssoc_symm (μ₁.prod μ₂) μ₃ μ₄
  have hmp3 : MeasurePreserving Prod.swap (((μ₁.prod μ₂).prod μ₃).prod μ₄)
      (μ₄.prod ((μ₁.prod μ₂).prod μ₃)) := Measure.measurePreserving_swap
  have hmp : MeasurePreserving
      (fun ω : ℂ × ℂ × ℂ × ℝ ↦ (ω.2.2.2, ((ω.1, ω.2.1), ω.2.2.1)))
      (channelProbSpace σ_A_sq σ_cov_sq σ_rec_sq)
      (μ₄.prod ((μ₁.prod μ₂).prod μ₃)) := by
    rw [channelProbSpace_def]
    exact (hmp3.comp hmp2).comp hmp1
  exact indepFun_of_measurePreserving_prod hmp measurable_id hf

private lemma indepFun_covNoise_of_comp {α : Type*} [MeasurableSpace α]
    (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) {f : (ℂ × ℂ) × ℝ → α} (hf : Measurable f) :
    covNoise ⟂ᵢ[channelProbSpace σ_A_sq σ_cov_sq σ_rec_sq]
      (fun ω : ℂ × ℂ × ℂ × ℝ ↦ f ((ω.1, ω.2.1), ω.2.2.2)) := by
  let μ₁ := cnMeasure 1
  let μ₂ := cnMeasure σ_A_sq
  let μ₃ := cnMeasure σ_cov_sq
  let μ₄ := gaussianReal 0 σ_rec_sq.toNNReal
  have hswap34 : MeasurePreserving
      (Prod.map id (Prod.map id Prod.swap) : ℂ × ℂ × ℂ × ℝ → ℂ × ℂ × ℝ × ℂ)
      (channelProbSpace σ_A_sq σ_cov_sq σ_rec_sq)
      (μ₁.prod (μ₂.prod (μ₄.prod μ₃))) := by
    rw [channelProbSpace_def]
    exact (MeasurePreserving.id μ₁).prod
      ((MeasurePreserving.id μ₂).prod Measure.measurePreserving_swap)
  have hmp1 := measurePreserving_prodAssoc_symm μ₁ μ₂ (μ₄.prod μ₃)
  have hmp2 := measurePreserving_prodAssoc_symm (μ₁.prod μ₂) μ₄ μ₃
  have hmp3 : MeasurePreserving Prod.swap (((μ₁.prod μ₂).prod μ₄).prod μ₃)
      (μ₃.prod ((μ₁.prod μ₂).prod μ₄)) := Measure.measurePreserving_swap
  have hmp : MeasurePreserving
      (fun ω : ℂ × ℂ × ℂ × ℝ ↦ (ω.2.2.1, ((ω.1, ω.2.1), ω.2.2.2)))
      (channelProbSpace σ_A_sq σ_cov_sq σ_rec_sq)
      (μ₃.prod ((μ₁.prod μ₂).prod μ₄)) :=
    ((hmp3.comp hmp2).comp hmp1).comp hswap34
  exact indepFun_of_measurePreserving_prod hmp measurable_id hf

private lemma map_const_add_complexGaussian1D (c : ℂ) {σSq : ℝ} (hσ : 0 ≤ σSq) :
    (InformationTheory.complexGaussian1D 0 σSq).map (fun u ↦ c + u) =
      InformationTheory.complexGaussian1D c σSq := by
  let C : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (σSq : ℂ)
  have hC : C.PosSemidef := posSemidef_unitMatrix_ofReal hσ
  have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure
    (fun _ : Unit ↦ (0 : ℂ)) hC (1 : Matrix Unit Unit ℂ) (fun _ : Unit ↦ c)
  have hmap :
      (fun u : ℂ ↦ c + u) ∘ (fun z : Unit → ℂ ↦ z ()) =
        (fun z : Unit → ℂ ↦ z ()) ∘
          (fun z : Unit → ℂ ↦ (1 : Matrix Unit Unit ℂ) *ᵥ z + fun _ ↦ c) := by
    funext z
    simp [add_comm]
  have hmean :
      (1 : Matrix Unit Unit ℂ) *ᵥ (fun _ : Unit ↦ (0 : ℂ)) + (fun _ : Unit ↦ c) =
        fun _ : Unit ↦ c := by
    ext ⟨⟩
    simp
  have hcov : (1 : Matrix Unit Unit ℂ) * C * (1 : Matrix Unit Unit ℂ)ᴴ = C := by
    simp
  have hm : Measurable (fun z : Unit → ℂ ↦ z ()) := measurable_pi_apply ()
  have hadd : Measurable (fun u : ℂ ↦ c + u) := by fun_prop
  rw [InformationTheory.complexGaussian1D_def,
    Measure.map_map hadd hm, hmap,
    ← Measure.map_map hm (by fun_prop), haff, hmean, hcov,
    ← InformationTheory.complexGaussian1D_def]

private lemma map_prod_add_mul_complexGaussian1D (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (g : ℂ) {σSq : ℝ} (hσ : 0 ≤ σSq) :
    (μ.prod (InformationTheory.complexGaussian1D 0 σSq)).map
        (fun p : ℂ × ℂ ↦ (p.1, g * p.1 + p.2)) =
      μ ⊗ₘ InformationTheory.complexAWGNKernel g σSq := by
  have hf : Measurable fun p : ℂ × ℂ ↦ (p.1, g * p.1 + p.2) := by fun_prop
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hf hs, Measure.prod_apply (hf hs), Measure.compProd_apply hs]
  refine lintegral_congr fun x ↦ ?_
  have hpre :
      Prod.mk x ⁻¹' ((fun p : ℂ × ℂ ↦ (p.1, g * p.1 + p.2)) ⁻¹' s) =
        (fun u : ℂ ↦ g * x + u) ⁻¹' (Prod.mk x ⁻¹' s) := rfl
  have hadd : Measurable (fun u : ℂ ↦ g * x + u) := by fun_prop
  rw [hpre, ← Measure.map_apply hadd (hs.preimage measurable_prodMk_left),
    map_const_add_complexGaussian1D (g * x) hσ, InformationTheory.complexAWGNKernel_apply]

private lemma map_add_complexGaussian1D {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) :
    ((InformationTheory.complexGaussian1D 0 v₁).prod
        (InformationTheory.complexGaussian1D 0 v₂)).map (fun p : ℂ × ℂ ↦ p.1 + p.2) =
      InformationTheory.complexGaussian1D 0 (v₁ + v₂) := by
  have hcomp :=
    congrArg (Measure.map Prod.snd)
      (map_prod_add_mul_complexGaussian1D (InformationTheory.complexGaussian1D 0 v₁) 1 hv₂)
  have hf : Measurable fun p : ℂ × ℂ ↦ (p.1, (1 : ℂ) * p.1 + p.2) := by fun_prop
  rw [Measure.map_map measurable_snd hf] at hcomp
  have hlhs :
      Prod.snd ∘ (fun p : ℂ × ℂ ↦ (p.1, (1 : ℂ) * p.1 + p.2)) = fun p : ℂ × ℂ ↦ p.1 + p.2 := by
    funext ⟨a, b⟩
    simp
  rw [hlhs] at hcomp
  change _ = (InformationTheory.complexGaussian1D 0 v₁ ⊗ₘ
    InformationTheory.complexAWGNKernel 1 v₂).snd at hcomp
  rw [Measure.snd_compProd,
    InformationTheory.comp_complexAWGNKernel_complexGaussian1D_zero 1 hv₁ hv₂] at hcomp
  simpa using hcomp

/-- **Appendix B, Equation (B.1)** (line 417): at $\rho = 1$ (traditional coherent detection
receiver), the canonical splitting-receiver mutual information on `channelProbSpace` equals the
closed-form coherent detection benchmark
$\log_2\bigl(1 + P \|\tilde{h}\|^2 / (\sigma_{\mathrm{A}}^2 + \sigma_{\mathrm{cov}}^2)\bigr)$. -/
theorem splittingMutualInfoBits_one_eq_cdMutualInfo {P : ℝ} {h : ℂ}
    {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hP : 0 ≤ P) (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) :
    splittingMutualInfoBits 1 P h σ_A_sq σ_cov_sq σ_rec_sq =
      cdMutualInfo P (‖h‖ ^ 2) σ_A_sq σ_cov_sq := by
  let P₀ := channelProbSpace σ_A_sq σ_cov_sq σ_rec_sq
  let g : ℂ := (Real.sqrt P : ℂ) * (‖h‖ : ℂ)
  let Y₁ : (ℂ × ℂ × ℂ × ℝ) → ℂ := fun ω ↦ g * txInput ω + antNoise ω + covNoise ω
  have hY₁_meas : Measurable Y₁ :=
    ((measurable_const.mul measurable_txInput).add measurable_antNoise).add measurable_covNoise
  have hout : equivOutputRV 1 P h = fun ω ↦ (Y₁ ω, recNoise ω) := by
    funext ω
    simp [equivOutputRV_def, equivCDSignal_one, equivEDSignal_one, Y₁, g]
  have hind : recNoise ⟂ᵢ[P₀] fun ω ↦ (txInput ω, Y₁ ω) :=
    indepFun_recNoise_of_comp σ_A_sq σ_cov_sq σ_rec_sq
      (f := fun t : (ℂ × ℂ) × ℂ ↦ (t.1.1, g * t.1.1 + t.1.2 + t.2))
      (by fun_prop)
  have hdrop :
      InformationTheory.mutualInfoRV txInput (equivOutputRV 1 P h) P₀ =
        InformationTheory.mutualInfoRV txInput Y₁ P₀ := by
    rw [hout]
    exact mutualInfoRV_prod_drop_indep_right measurable_txInput hY₁_meas measurable_recNoise hind
  have hlaw :
      P₀.map (fun ω ↦ (txInput ω, Y₁ ω)) =
        InformationTheory.complexGaussian1D 0 1 ⊗ₘ
          InformationTheory.complexAWGNKernel g (σ_A_sq + σ_cov_sq) := by
    let fNoise : ℂ × ℂ × ℝ → ℂ := fun t ↦ t.1 + t.2.1
    have hfNoise : Measurable fNoise := by fun_prop
    have hadd_meas : Measurable (fun p : ℂ × ℂ ↦ p.1 + p.2) := by fun_prop
    have haff_meas : Measurable (fun p : ℂ × ℂ ↦ (p.1, g * p.1 + p.2)) := by fun_prop
    have hnoise_law :
        ((cnMeasure σ_A_sq).prod
            ((cnMeasure σ_cov_sq).prod (gaussianReal 0 σ_rec_sq.toNNReal))).map fNoise =
          InformationTheory.complexGaussian1D 0 (σ_A_sq + σ_cov_sq) := by
      have hfNoise_eq :
          fNoise = (fun p : ℂ × ℂ ↦ p.1 + p.2) ∘ Prod.map id Prod.fst := rfl
      have hproj :
          ((cnMeasure σ_cov_sq).prod (gaussianReal 0 σ_rec_sq.toNNReal)).map Prod.fst =
            cnMeasure σ_cov_sq := by
        rw [Measure.map_fst_prod, measure_univ, one_smul]
      rw [hfNoise_eq,
        ← Measure.map_map hadd_meas (measurable_id.prodMap measurable_fst),
        ← Measure.map_prod_map (cnMeasure σ_A_sq)
          ((cnMeasure σ_cov_sq).prod (gaussianReal 0 σ_rec_sq.toNNReal))
          measurable_id measurable_fst,
        Measure.map_id, hproj,
        cnMeasure_eq_complexGaussian1D hA.le, cnMeasure_eq_complexGaussian1D hcov.le,
        map_add_complexGaussian1D hA.le hcov.le]
    have hfun_eq :
        (fun ω : ℂ × ℂ × ℂ × ℝ ↦ (txInput ω, Y₁ ω)) =
          (fun p : ℂ × ℂ ↦ (p.1, g * p.1 + p.2)) ∘ Prod.map id fNoise := by
      funext ⟨x, w, z, n⟩
      simp only [Function.comp_apply, Prod.map_apply, id_eq, fNoise, Y₁,
        txInput_def, antNoise_def, covNoise_def]
      exact Prod.ext rfl (add_assoc (g * x) w z)
    have hstep :
        P₀.map (Prod.map id fNoise) =
          (InformationTheory.complexGaussian1D 0 1).prod
            (InformationTheory.complexGaussian1D 0 (σ_A_sq + σ_cov_sq)) := by
      change (channelProbSpace σ_A_sq σ_cov_sq σ_rec_sq).map (Prod.map id fNoise) = _
      rw [channelProbSpace_def,
        ← Measure.map_prod_map (cnMeasure 1)
          ((cnMeasure σ_A_sq).prod ((cnMeasure σ_cov_sq).prod (gaussianReal 0 σ_rec_sq.toNNReal)))
          measurable_id hfNoise,
        Measure.map_id, hnoise_law, cnMeasure_eq_complexGaussian1D zero_le_one]
    rw [hfun_eq, ← Measure.map_map haff_meas (measurable_id.prodMap hfNoise), hstep,
      map_prod_add_mul_complexGaussian1D
        (InformationTheory.complexGaussian1D 0 1) g (add_pos hA hcov).le]
  rw [splittingMutualInfoBits_def, hdrop, InformationTheory.mutualInfoRV_def, hlaw,
    ← InformationTheory.channelMutualInfo_def,
    InformationTheory.toReal_channelMutualInfo_complexGaussian1D_complexAWGNKernel_div_log_two
      g zero_le_one (add_pos hA hcov),
    InformationTheory.complexAWGNCapacityBits_def, cdMutualInfo_def]
  have hgnorm : ‖g‖ ^ 2 = P * ‖h‖ ^ 2 := by
    simp only [g, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg P),
      Real.norm_of_nonneg (norm_nonneg h), mul_pow, Real.sq_sqrt hP]
  rw [one_mul, hgnorm]

/-- **Appendix B, Equation (B.2) Reduction**: at $\rho = 0$ (traditional envelope detection
receiver), the CD branch carries independent conversion noise $\tilde{Z}$ alone, so the canonical
splitting-receiver mutual information reduces to the mutual information between the input
$\tilde{X}$ and the envelope detector output $Y_2$. -/
theorem splittingMutualInfoBits_zero_eq_edMutualInfoRV (P : ℝ) (h : ℂ)
    (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) :
    splittingMutualInfoBits 0 P h σ_A_sq σ_cov_sq σ_rec_sq =
      (InformationTheory.mutualInfoRV txInput
        (fun ω ↦ equivEDSignal 0 P h (txInput ω) (antNoise ω) (recNoise ω))
        (channelProbSpace σ_A_sq σ_cov_sq σ_rec_sq)).toReal / Real.log 2 := by
  let P₀ := channelProbSpace σ_A_sq σ_cov_sq σ_rec_sq
  let Y₂ : (ℂ × ℂ × ℂ × ℝ) → ℝ :=
    fun ω ↦ equivEDSignal 0 P h (txInput ω) (antNoise ω) (recNoise ω)
  have hY₂_meas : Measurable Y₂ := by
    simp only [Y₂, equivEDSignal_zero]
    exact (((measurable_const.mul measurable_txInput).add measurable_antNoise).norm).add
      measurable_recNoise
  have hout : equivOutputRV 0 P h = fun ω ↦ (covNoise ω, Y₂ ω) := by
    funext ω
    simp [equivOutputRV_def, equivCDSignal_zero, Y₂]
  have hind : covNoise ⟂ᵢ[P₀] fun ω ↦ (txInput ω, Y₂ ω) :=
    indepFun_covNoise_of_comp σ_A_sq σ_cov_sq σ_rec_sq
      (f := fun t : (ℂ × ℂ) × ℝ ↦ (t.1.1, equivEDSignal 0 P h t.1.1 t.1.2 t.2))
      (by
        simp only [equivEDSignal_zero]
        exact (measurable_fst.comp measurable_fst).prodMk
          ((((measurable_const.mul (measurable_fst.comp measurable_fst)).add
            (measurable_snd.comp measurable_fst)).norm).add measurable_snd))
  rw [splittingMutualInfoBits_def, hout,
    mutualInfoRV_prod_drop_indep_left measurable_txInput measurable_covNoise hY₂_meas hind]

end Papers.arxiv_2203_00909
