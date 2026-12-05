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

public import Papers.arxiv_2211_03677.MLEstimator
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Density
public import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Generalized Likelihood Ratio Test, Bartlett's Test, and Complexity

This module formalizes Section III-B (`\label{eq_test}`, Lemma 1 `\label{lem_llf}`,
Theorem 1 `\label{th_glrt}`, Corollary 1 `\label{eq_bt}`, Table I `\label{tab_complexity}`, and
`\label{eq_P_act}`) of Shaohan Wu, *"Impedance Variation Detection at MISO Receivers"*
(`arXiv:2211.03677v1`). Section IV post-detection symbol SNR and simulation models live in
`Papers.arxiv_2211_03677.SimulationSNR`.

## Main declarations

- `Papers.arxiv_2211_03677.lrtStatistic`,
  `Papers.arxiv_2211_03677.lrtDecideH1`,
  `Papers.arxiv_2211_03677.lrtDecideH0`: general likelihood ratio test statistic and threshold
  decision predicates (Equation (20)).
- `Papers.arxiv_2211_03677.twoGroupLLF_eq_add_singleGroupLLF`,
  `Papers.arxiv_2211_03677.hasLaw_twoGroup_vec_obs`,
  `Papers.arxiv_2211_03677.hasPDF_twoGroup_vec_obs`,
  `Papers.arxiv_2211_03677.pdf_twoGroup_vec_obs_ae_eq_twoGroupJointPdf`,
  `Papers.arxiv_2211_03677.lemma_llf_log_twoGroupJointPdf`: Lemma 1 two-group joint Gaussian
  density (Lebesgue Radon–Nikodym characterization and log-likelihood formula in terms of
  $\mathbf{s} = [\mathbf{s}_1, \mathbf{s}_2]$).
- `Papers.arxiv_2211_03677.twoGroupLLF_null_eq`,
  `Papers.arxiv_2211_03677.twoGroupLLF_null_eq_singleGroupLLF_avg`,
  `Papers.arxiv_2211_03677.exists_glrt_maximizers`,
  `Papers.arxiv_2211_03677.sSup_twoGroupLLF_H0_eq`,
  `Papers.arxiv_2211_03677.sSup_twoGroupLLF_H1_eq`,
  `Papers.arxiv_2211_03677.theorem_glrt_detector`,
  `Papers.arxiv_2211_03677.glrtStatistic_eq_sSup_sub_sSup`,
  `Papers.arxiv_2211_03677.glrtStatistic_nonneg`: Theorem 1 GLRT detector, unconditional
  existence and variational `sSup` characterizations over $H_1$ and $H_0$, and non-negativity.
- `Papers.arxiv_2211_03677.bartlettStatistic_symm`,
  `Papers.arxiv_2211_03677.bartlettStatistic_nonneg`,
  `Papers.arxiv_2211_03677.bartlettStatistic_eq_zero_iff`,
  `Papers.arxiv_2211_03677.sampleMean_avgSufficientStat`,
  `Papers.arxiv_2211_03677.twoGroupLLF_iid_null_at_mle`,
  `Papers.arxiv_2211_03677.twoGroupLLF_iid_alt_at_mle`,
  `Papers.arxiv_2211_03677.corollary_glrt_iid_eq_mul_bartlett`,
  `Papers.arxiv_2211_03677.glrt_iid_threshold_iff_bartlett_threshold`,
  `Papers.arxiv_2211_03677.corollary_glrt_iid_scale_factor_counterexample`,
  `Papers.arxiv_2211_03677.corollary_glrt_iid_boundary_truncation_counterexample`: Corollary 1
  Bartlett's test under i.i.d. fading ($\lambda_k = 1$) in the non-truncated MLE regime
  $s_i \ge \sigma_n^2 > 0$ with exact $N L$ factor, plus counterexamples.
- `Papers.arxiv_2211_03677.actuationProb`,
  `Papers.arxiv_2211_03677.actuationProb_eq_cond_add`,
  `Papers.arxiv_2211_03677.avgCircuitryOpsPerPacket`,
  `Papers.arxiv_2211_03677.avgCircuitryOpsPerPacket_lt_of_pFA_lt`,
  `Papers.arxiv_2211_03677.avgCircuitryOpsPerPacket_lt_mleEstimator`: total-probability derivation
  of actuation probability (Equation (27)) and Table I complexity comparisons.

## Source correspondence

- `\label{eq_test}` (`MISOdet_v10_11_7_2022.tex:434-436`): `lrtStatistic`, `lrtDecideH1`,
  `lrtDecideH0`
- Lemma 1, `\label{eq_llf}` (`MISOdet_v10_11_7_2022.tex:439-446`):
  `twoGroupLLF_eq_add_singleGroupLLF`, `hasLaw_twoGroup_vec_obs`, `hasPDF_twoGroup_vec_obs`,
  `pdf_twoGroup_vec_obs_ae_eq_twoGroupJointPdf`, `lemma_llf_log_twoGroupJointPdf`
- Theorem 1, `\label{eq_glrt}` (`MISOdet_v10_11_7_2022.tex:453-465`):
  `twoGroupLLF_null_eq`, `twoGroupLLF_null_eq_singleGroupLLF_avg`, `exists_glrt_maximizers`,
  `sSup_twoGroupLLF_H0_eq`, `sSup_twoGroupLLF_H1_eq`, `theorem_glrt_detector`,
  `glrtStatistic_eq_sSup_sub_sSup`, `glrtStatistic_nonneg`
- Corollary 1, `\label{eq_bt}` (`MISOdet_v10_11_7_2022.tex:469-492`): `bartlettStatistic_symm`,
  `bartlettStatistic_nonneg`, `bartlettStatistic_eq_zero_iff`, `sampleMean_avgSufficientStat`,
  `twoGroupLLF_iid_null_at_mle`, `twoGroupLLF_iid_alt_at_mle`,
  `corollary_glrt_iid_eq_mul_bartlett`, `glrt_iid_threshold_iff_bartlett_threshold`,
  `corollary_glrt_iid_scale_factor_counterexample`,
  `corollary_glrt_iid_boundary_truncation_counterexample`
- Table I, `\label{eq_P_act}` (`MISOdet_v10_11_7_2022.tex:498-525`):
  `actuationProb`, `actuationProb_eq_cond_add`, `glrtAvgAdditionsPerPacket`,
  `glrtAvgMultiplicationsPerPacket`, `glrtAvgDivisionsPerPacket`,
  `bartlettAvgAdditionsPerPacket`, `bartlettAvgMultiplicationsPerPacket`,
  `bartlettAvgDivisionsPerPacket`, `avgCircuitryOpsPerPacket`,
  `mleEstimatorCircuitryOpsPerPacket`, `bartlettAvgAdditionsPerPacket_lt_glrt`,
  `bartlettAvgMultiplicationsPerPacket_lt_glrt`, `bartlettAvgDivisionsPerPacket_lt_glrt`,
  `bartlettAvgAdditionsPerPacket_lt_mle`, `bartlettAvgMultiplicationsPerPacket_lt_mle`,
  `bartlettAvgDivisionsPerPacket_lt_mle`, `avgCircuitryOpsPerPacket_lt_of_pFA_lt`,
  `avgCircuitryOpsPerPacket_lt_mleEstimator`

## Formalization Notes

In Corollary 1 (`MISOdet_v10_11_7_2022.tex:469-492`, `arXiv:2211.03677v1`), subtracting (25) from
(26) in (22) yields $t_{\mathrm{GLRT}} = N L \cdot t_{\mathrm{BT}}$ rather than
$t_{\mathrm{GLRT}} = t_{\mathrm{BT}}$, and evaluating the non-negative i.i.d. MLEs (19) without
boundary truncation requires $s_1 \ge \sigma_n^2$ and $s_2 \ge \sigma_n^2$. See
`README.md#formalization-notes`.
-/

public section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder ENNReal
open Matrix MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2211_03677

/-! ### Section III-B: Likelihood Ratio Test and Two-Group Joint Density / LLF -/

section TwoGroupLLF

variable {N L : ℕ}

/-- General likelihood ratio test statistic:
$t(\mathbf{s}) = \mathcal{L}(\mathbf{s} \mid H_1) - \mathcal{L}(\mathbf{s} \mid H_0)$. -/
def lrtStatistic (llfH1 llfH0 : ℝ) : ℝ :=
  llfH1 - llfH0

theorem lrtStatistic_def (llfH1 llfH0 : ℝ) :
    lrtStatistic llfH1 llfH0 = llfH1 - llfH0 := by rfl

/-- Decision predicate for $H_1$ in the likelihood ratio test: $t(\mathbf{s}) > \gamma$. -/
def lrtDecideH1 (llfH1 llfH0 γ : ℝ) : Prop :=
  γ < lrtStatistic llfH1 llfH0

@[simp]
theorem lrtDecideH1_iff (llfH1 llfH0 γ : ℝ) :
    lrtDecideH1 llfH1 llfH0 γ ↔ γ < llfH1 - llfH0 := by rfl

/-- Decision predicate for $H_0$ in the likelihood ratio test: $t(\mathbf{s}) < \gamma$. -/
def lrtDecideH0 (llfH1 llfH0 γ : ℝ) : Prop :=
  lrtStatistic llfH1 llfH0 < γ

@[simp]
theorem lrtDecideH0_iff (llfH1 llfH0 γ : ℝ) :
    lrtDecideH0 llfH1 llfH0 γ ↔ llfH1 - llfH0 < γ := by rfl

/-- The two-group log-likelihood function decomposes as the sum of the single-group
log-likelihood functions of the two packet groups. -/
theorem twoGroupLLF_eq_add_singleGroupLLF (c₁ c₂ : ℝ) (N : ℕ) (lam : Fin L → ℝ)
    (s : TwoGroupSufficientStat L) (σ_n_sq : ℝ) (θ : TwoGroupVarianceParam) :
    twoGroupLLF (c₁ + c₂) N lam s σ_n_sq θ =
      singleGroupLLF c₁ N lam s.s₁ σ_n_sq θ.θ₁ +
        singleGroupLLF c₂ N lam s.s₂ σ_n_sq θ.θ₂ := by
  rw [twoGroupLLF_def, singleGroupLLF_def, singleGroupLLF_def]
  ring

/-- Distributional product law of two independent packet-group observations
$\mathbf{Y}_1, \mathbf{Y}_2$. -/
theorem hasLaw_twoGroup_vec_obs {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsFiniteMeasure Pr] {Y₁ Y₂ : Ω → Matrix (Fin N) (Fin L) ℂ}
    {C : Matrix (Fin L) (Fin L) ℂ} {σ_n_sq : ℝ} {θ : TwoGroupVarianceParam}
    (hindep : IndepFun (fun ω ↦ Matrix.vec (Y₁ ω)) (fun ω ↦ Matrix.vec (Y₂ ω)) Pr)
    (hY₁ : HasLaw (fun ω ↦ Matrix.vec (Y₁ ω))
      (properComplexGaussianMeasure 0 (vecObsCovMatrix N θ.θ₁ σ_n_sq C)) Pr)
    (hY₂ : HasLaw (fun ω ↦ Matrix.vec (Y₂ ω))
      (properComplexGaussianMeasure 0 (vecObsCovMatrix N θ.θ₂ σ_n_sq C)) Pr) :
    HasLaw (fun ω ↦ (Matrix.vec (Y₁ ω), Matrix.vec (Y₂ ω)))
      ((properComplexGaussianMeasure 0 (vecObsCovMatrix N θ.θ₁ σ_n_sq C)).prod
        (properComplexGaussianMeasure 0 (vecObsCovMatrix N θ.θ₂ σ_n_sq C))) Pr :=
  (indepFun_iff_hasLaw_prodMk_prod hY₁ hY₂).mp hindep

private lemma obsPdfVec_of_eq_properComplexGaussianPDFReal
    {C : Matrix (Fin L) (Fin L) ℂ} (hC : C.PosSemidef)
    {σ_h_sq σ_n_sq : ℝ} (hσh : 0 ≤ σ_h_sq) (hσn : 0 < σ_n_sq) (z : Fin L × Fin N → ℂ) :
    obsPdfVec (Matrix.of fun m k ↦ z (k, m)) C σ_h_sq σ_n_sq =
      properComplexGaussianPDFReal 0 (vecObsCovMatrix N σ_h_sq σ_n_sq C) z := by
  have hvec : Matrix.vec (Matrix.of fun m k ↦ z (k, m)) = z := by
    ext ⟨k, m⟩
    rfl
  rw [obsPdfVec_eq_properComplexGaussianPDFReal hC _ hσh hσn, hvec]

private lemma map_twoGroup_vec_obs_eq_withDensity
    {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsFiniteMeasure Pr]
    {Y₁ Y₂ : Ω → Matrix (Fin N) (Fin L) ℂ} {C : Matrix (Fin L) (Fin L) ℂ}
    {σ_n_sq : ℝ} {θ : TwoGroupVarianceParam}
    (hindep : IndepFun (fun ω ↦ Matrix.vec (Y₁ ω)) (fun ω ↦ Matrix.vec (Y₂ ω)) Pr)
    (hY₁ : HasLaw (fun ω ↦ Matrix.vec (Y₁ ω))
      (properComplexGaussianMeasure 0 (vecObsCovMatrix N θ.θ₁ σ_n_sq C)) Pr)
    (hY₂ : HasLaw (fun ω ↦ Matrix.vec (Y₂ ω))
      (properComplexGaussianMeasure 0 (vecObsCovMatrix N θ.θ₂ σ_n_sq C)) Pr)
    (hC : C.PosSemidef) (hθ₁ : 0 ≤ θ.θ₁) (hθ₂ : 0 ≤ θ.θ₂) (hσn : 0 < σ_n_sq) :
    let f : (Fin L × Fin N → ℂ) × (Fin L × Fin N → ℂ) → ℝ≥0∞ := fun y ↦
      ENNReal.ofReal (twoGroupJointPdf C σ_n_sq
        (Matrix.of fun m k ↦ y.1 (k, m)) (Matrix.of fun m k ↦ y.2 (k, m)) θ)
    Pr.map (fun ω ↦ (Matrix.vec (Y₁ ω), Matrix.vec (Y₂ ω))) = volume.withDensity f ∧
      Measurable f := by
  intro f
  let f₁ : (Fin L × Fin N → ℂ) → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (obsPdfVec (Matrix.of fun m k ↦ z (k, m)) C θ.θ₁ σ_n_sq)
  let f₂ : (Fin L × Fin N → ℂ) → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (obsPdfVec (Matrix.of fun m k ↦ z (k, m)) C θ.θ₂ σ_n_sq)
  have hf₁_eq : f₁ = properComplexGaussianPDF 0 (vecObsCovMatrix N θ.θ₁ σ_n_sq C) := by
    ext z
    dsimp [f₁]
    rw [obsPdfVec_of_eq_properComplexGaussianPDFReal hC hθ₁ hσn z,
      properComplexGaussianPDF_eq_ofReal]
  have hf₂_eq : f₂ = properComplexGaussianPDF 0 (vecObsCovMatrix N θ.θ₂ σ_n_sq C) := by
    ext z
    dsimp [f₂]
    rw [obsPdfVec_of_eq_properComplexGaussianPDFReal hC hθ₂ hσn z,
      properComplexGaussianPDF_eq_ofReal]
  have hf₁ : Measurable f₁ := hf₁_eq ▸ measurable_properComplexGaussianPDF _ _
  have hf₂ : Measurable f₂ := hf₂_eq ▸ measurable_properComplexGaussianPDF _ _
  have hf_eq : f = fun y ↦ f₁ y.1 * f₂ y.2 := by
    ext y
    dsimp [f, f₁, f₂]
    rw [twoGroupJointPdf_def]
    have hnonneg₁ :
        0 ≤ obsPdfVec (Matrix.of fun m k ↦ y.1 (k, m)) C θ.θ₁ σ_n_sq := by
      rw [obsPdfVec_of_eq_properComplexGaussianPDFReal hC hθ₁ hσn y.1]
      exact properComplexGaussianPDFReal_nonneg _ _ _
    exact ENNReal.ofReal_mul hnonneg₁
  have hmeas : Measurable f := by
    rw [hf_eq]
    exact (hf₁.comp measurable_fst).mul (hf₂.comp measurable_snd)
  have h_law := hasLaw_twoGroup_vec_obs hindep hY₁ hY₂
  have hmap : Pr.map (fun ω ↦ (Matrix.vec (Y₁ ω), Matrix.vec (Y₂ ω))) = volume.withDensity f := by
    rw [h_law.map_eq,
      properComplexGaussianMeasure_vecObsCovMatrix_eq_withDensity hC hθ₁ hσn,
      properComplexGaussianMeasure_vecObsCovMatrix_eq_withDensity hC hθ₂ hσn]
    change (volume.withDensity f₁).prod (volume.withDensity f₂) = volume.withDensity f
    rw [MeasureTheory.prod_withDensity hf₁ hf₂, ← Measure.volume_eq_prod _ _, hf_eq]
  exact ⟨hmap, hmeas⟩

/-- Existence of a joint Lebesgue probability density function for two independent packet-group
observations $(\mathrm{vec}(\mathbf{Y}_1), \mathrm{vec}(\mathbf{Y}_2))$. -/
theorem hasPDF_twoGroup_vec_obs {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsFiniteMeasure Pr] {Y₁ Y₂ : Ω → Matrix (Fin N) (Fin L) ℂ}
    {C : Matrix (Fin L) (Fin L) ℂ} {σ_n_sq : ℝ} {θ : TwoGroupVarianceParam}
    (hindep : IndepFun (fun ω ↦ Matrix.vec (Y₁ ω)) (fun ω ↦ Matrix.vec (Y₂ ω)) Pr)
    (hY₁ : HasLaw (fun ω ↦ Matrix.vec (Y₁ ω))
      (properComplexGaussianMeasure 0 (vecObsCovMatrix N θ.θ₁ σ_n_sq C)) Pr)
    (hY₂ : HasLaw (fun ω ↦ Matrix.vec (Y₂ ω))
      (properComplexGaussianMeasure 0 (vecObsCovMatrix N θ.θ₂ σ_n_sq C)) Pr)
    (hC : C.PosSemidef) (hθ₁ : 0 ≤ θ.θ₁) (hθ₂ : 0 ≤ θ.θ₂) (hσn : 0 < σ_n_sq) :
    HasPDF (fun ω ↦ (Matrix.vec (Y₁ ω), Matrix.vec (Y₂ ω))) Pr := by
  have h_law := hasLaw_twoGroup_vec_obs hindep hY₁ hY₂
  obtain ⟨hmap, hmeas⟩ :=
    map_twoGroup_vec_obs_eq_withDensity hindep hY₁ hY₂ hC hθ₁ hθ₂ hσn
  exact hasPDF_of_map_eq_withDensity h_law.aemeasurable _ hmeas.aemeasurable hmap

/-- Almost-everywhere equality between the Radon–Nikodym Lebesgue density of two independent
packet-group observations $(\mathrm{vec}(\mathbf{Y}_1), \mathrm{vec}(\mathbf{Y}_2))$ and
`ENNReal.ofReal (twoGroupJointPdf C σ_n_sq · · θ)`. -/
theorem pdf_twoGroup_vec_obs_ae_eq_twoGroupJointPdf
    {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsFiniteMeasure Pr]
    {Y₁ Y₂ : Ω → Matrix (Fin N) (Fin L) ℂ} {C : Matrix (Fin L) (Fin L) ℂ}
    {σ_n_sq : ℝ} {θ : TwoGroupVarianceParam}
    (hindep : IndepFun (fun ω ↦ Matrix.vec (Y₁ ω)) (fun ω ↦ Matrix.vec (Y₂ ω)) Pr)
    (hY₁ : HasLaw (fun ω ↦ Matrix.vec (Y₁ ω))
      (properComplexGaussianMeasure 0 (vecObsCovMatrix N θ.θ₁ σ_n_sq C)) Pr)
    (hY₂ : HasLaw (fun ω ↦ Matrix.vec (Y₂ ω))
      (properComplexGaussianMeasure 0 (vecObsCovMatrix N θ.θ₂ σ_n_sq C)) Pr)
    (hC : C.PosSemidef) (hθ₁ : 0 ≤ θ.θ₁) (hθ₂ : 0 ≤ θ.θ₂) (hσn : 0 < σ_n_sq) :
    pdf (fun ω ↦ (Matrix.vec (Y₁ ω), Matrix.vec (Y₂ ω))) Pr =ᵐ[volume]
      fun y : (Fin L × Fin N → ℂ) × (Fin L × Fin N → ℂ) ↦
        ENNReal.ofReal (twoGroupJointPdf C σ_n_sq
          (Matrix.of fun m k ↦ y.1 (k, m)) (Matrix.of fun m k ↦ y.2 (k, m)) θ) := by
  have : HasPDF (fun ω ↦ (Matrix.vec (Y₁ ω), Matrix.vec (Y₂ ω))) Pr :=
    hasPDF_twoGroup_vec_obs hindep hY₁ hY₂ hC hθ₁ hθ₂ hσn
  obtain ⟨hmap, hmeas⟩ :=
    map_twoGroup_vec_obs_eq_withDensity hindep hY₁ hY₂ hC hθ₁ hθ₂ hσn
  exact (pdf.eq_of_map_eq_withDensity _ hmeas.aemeasurable).mp hmap

/-- Given two conditionally independent packet-group observations $\mathbf{Y}_1$ and $\mathbf{Y}_2$,
the log-likelihood function
$\mathcal{L}(\boldsymbol{\theta}) \triangleq \ln p(\mathbf{Y}_1, \mathbf{Y}_2; \boldsymbol{\theta})$
equals `twoGroupLLF (2 * singleGroupLLFConst N L) N lam (TwoGroupSufficientStat.ofObs Q Y₁ Y₂)`
with normalization constant $c = 2(-N L \ln \pi)$. -/
theorem lemma_llf_log_twoGroupJointPdf
    {C Q : Matrix (Fin L) (Fin L) ℂ} {lam : Fin L → ℝ}
    {σ_n_sq : ℝ} (Y₁ Y₂ : Matrix (Fin N) (Fin L) ℂ) (θ : TwoGroupVarianceParam)
    (hdecomp : IsUnitaryEigenDecomp C Q lam) (hN : N ≠ 0)
    (hβ₁ : ∀ k : Fin L, 0 < lam k * θ.θ₁ + σ_n_sq)
    (hβ₂ : ∀ k : Fin L, 0 < lam k * θ.θ₂ + σ_n_sq) :
    Real.log (twoGroupJointPdf C σ_n_sq Y₁ Y₂ θ) =
      twoGroupLLF (2 * singleGroupLLFConst N L) N lam
        (TwoGroupSufficientStat.ofObs Q Y₁ Y₂) σ_n_sq θ := by
  rw [twoGroupJointPdf_def]
  have hpos₁ : 0 < obsPdfVec Y₁ C θ.θ₁ σ_n_sq :=
    obsPdfVec_pos hdecomp Y₁ θ.θ₁ σ_n_sq hN fun k ↦ by
      rw [eigenCovScale_apply]
      exact hβ₁ k
  have hpos₂ : 0 < obsPdfVec Y₂ C θ.θ₂ σ_n_sq :=
    obsPdfVec_pos hdecomp Y₂ θ.θ₂ σ_n_sq hN fun k ↦ by
      rw [eigenCovScale_apply]
      exact hβ₂ k
  rw [Real.log_mul (ne_of_gt hpos₁) (ne_of_gt hpos₂),
    log_obsPdfVec_eq_singleGroupLLF hdecomp Y₁ σ_n_sq θ.θ₁ hN hβ₁,
    log_obsPdfVec_eq_singleGroupLLF hdecomp Y₂ σ_n_sq θ.θ₂ hN hβ₂,
    two_mul, twoGroupLLF_eq_add_singleGroupLLF,
    TwoGroupSufficientStat.ofObs_s₁, TwoGroupSufficientStat.ofObs_s₂]

end TwoGroupLLF

/-! ### Section III-B: Generalized Likelihood Ratio Test Detector (Theorem 1) -/

section GLRTTheorem

variable {L : ℕ}

/-- Evaluation of the two-group log-likelihood function on the null-hypothesis locus
$H_0 : \theta_1 = \theta_2 = \tilde{\theta}_1$. -/
theorem twoGroupLLF_null_eq (c : ℝ) (N : ℕ) (lam : Fin L → ℝ)
    (s : TwoGroupSufficientStat L) (σ_n_sq θ_tilde : ℝ) :
    twoGroupLLF c N lam s σ_n_sq ⟨θ_tilde, θ_tilde⟩ =
      c - (N : ℝ) * ∑ k : Fin L,
        (2 * Real.log (lam k * θ_tilde + σ_n_sq) +
          (s.s₁ k + s.s₂ k) / (lam k * θ_tilde + σ_n_sq)) := by
  rw [twoGroupLLF_def, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- The two-group log-likelihood function under $H_0 : \theta_1 = \theta_2 = \tilde{\theta}_1$
equals a single-group log-likelihood function with $2 N$ effective spatial observations and
pooled sufficient statistic `avgSufficientStat s`. -/
theorem twoGroupLLF_null_eq_singleGroupLLF_avg (c : ℝ) (N : ℕ) (lam : Fin L → ℝ)
    (s : TwoGroupSufficientStat L) (σ_n_sq θ_tilde : ℝ) :
    twoGroupLLF c N lam s σ_n_sq ⟨θ_tilde, θ_tilde⟩ =
      singleGroupLLF c (2 * N) lam (avgSufficientStat s) σ_n_sq θ_tilde := by
  rw [twoGroupLLF_null_eq, singleGroupLLF_def]
  simp_rw [avgSufficientStat_apply]
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℝ) (N : ℝ), mul_assoc]
  have hsum :
      (∑ k : Fin L,
          (2 * Real.log (lam k * θ_tilde + σ_n_sq) +
            (s.s₁ k + s.s₂ k) / (lam k * θ_tilde + σ_n_sq))) =
        ∑ k : Fin L,
          (2 : ℝ) * (Real.log (lam k * θ_tilde + σ_n_sq) +
            (s.s₁ k + s.s₂ k) / 2 / (lam k * θ_tilde + σ_n_sq)) :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum, ← Finset.mul_sum]

/-- Existence of alternative-hypothesis and null-hypothesis non-negative MLEs
$(\hat{\theta}_1, \hat{\theta}_2, \tilde{\theta}_1)$ whenever $\lambda_k \ge 0$,
$s_{1,k}, s_{2,k} \ge 0$, and $\sigma_n^2 > 0$. -/
theorem exists_glrt_maximizers (c : ℝ) (N : ℕ) (lam : Fin L → ℝ)
    (s : TwoGroupSufficientStat L) {σ_n_sq : ℝ}
    (hlam : ∀ k : Fin L, 0 ≤ lam k)
    (hs₁ : ∀ k : Fin L, 0 ≤ s.s₁ k) (hs₂ : ∀ k : Fin L, 0 ≤ s.s₂ k)
    (hσ : 0 < σ_n_sq) :
    ∃ θ_hat₁ θ_hat₂ θ_tilde₁ : ℝ,
      IsSingleGroupMLE c N lam s.s₁ σ_n_sq θ_hat₁ ∧
      IsSingleGroupMLE c N lam s.s₂ σ_n_sq θ_hat₂ ∧
      IsSingleGroupMLE c (2 * N) lam (avgSufficientStat s) σ_n_sq θ_tilde₁ := by
  obtain ⟨θ_hat₁, h₁⟩ := exists_isSingleGroupMLE c N lam s.s₁ hlam hs₁ hσ
  obtain ⟨θ_hat₂, h₂⟩ := exists_isSingleGroupMLE c N lam s.s₂ hlam hs₂ hσ
  have hs_avg : ∀ k : Fin L, 0 ≤ avgSufficientStat s k := fun k ↦ by
    rw [avgSufficientStat_apply]
    exact div_nonneg (add_nonneg (hs₁ k) (hs₂ k)) (by norm_num)
  obtain ⟨θ_tilde₁, h₀⟩ :=
    exists_isSingleGroupMLE c (2 * N) lam (avgSufficientStat s) hlam hs_avg hσ
  exact ⟨θ_hat₁, θ_hat₂, θ_tilde₁, h₁, h₂, h₀⟩

/-- Plugging the alternative-hypothesis MLEs $\hat{\boldsymbol{\theta}} = [\hat{\theta}_1,
\hat{\theta}_2]^T$ and the null-hypothesis MLE $\tilde{\boldsymbol{\theta}} = [\tilde{\theta}_1,
\tilde{\theta}_1]^T$ into the two-group LLF yields `glrtStatistic`, and when
$\hat{\theta}_1, \hat{\theta}_2, \tilde{\theta}_1$ are the respective non-negative MLEs, they
maximize $\mathcal{L}(\boldsymbol{\theta})$ over $[0, \infty)^2$ and over $H_0$. -/
theorem theorem_glrt_detector (c : ℝ) (N : ℕ) (lam : Fin L → ℝ)
    (s : TwoGroupSufficientStat L) (σ_n_sq θ_hat₁ θ_hat₂ θ_tilde₁ : ℝ) :
    (twoGroupLLF c N lam s σ_n_sq ⟨θ_hat₁, θ_hat₂⟩ -
        twoGroupLLF c N lam s σ_n_sq ⟨θ_tilde₁, θ_tilde₁⟩ =
      glrtStatistic N lam s σ_n_sq θ_hat₁ θ_hat₂ θ_tilde₁) ∧
    (IsSingleGroupMLE 0 N lam s.s₁ σ_n_sq θ_hat₁ →
      IsSingleGroupMLE 0 N lam s.s₂ σ_n_sq θ_hat₂ →
      ∀ θ : TwoGroupVarianceParam, 0 ≤ θ.θ₁ → 0 ≤ θ.θ₂ →
        twoGroupLLF c N lam s σ_n_sq θ ≤
          twoGroupLLF c N lam s σ_n_sq ⟨θ_hat₁, θ_hat₂⟩) ∧
    (IsSingleGroupMLE 0 (2 * N) lam (avgSufficientStat s) σ_n_sq θ_tilde₁ →
      ∀ θ : TwoGroupVarianceParam, NullHypothesis θ → 0 ≤ θ.θ₁ →
        twoGroupLLF c N lam s σ_n_sq θ ≤
          twoGroupLLF c N lam s σ_n_sq ⟨θ_tilde₁, θ_tilde₁⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [twoGroupLLF_null_eq, twoGroupLLF_def, glrtStatistic_def]
    ring
  · intro hmle₁ hmle₂ θ hθ₁ hθ₂
    have hdecomp_eq : ∀ p : TwoGroupVarianceParam,
        twoGroupLLF c N lam s σ_n_sq p =
          singleGroupLLF c N lam s.s₁ σ_n_sq p.θ₁ +
            singleGroupLLF 0 N lam s.s₂ σ_n_sq p.θ₂ := by
      intro p
      simpa using twoGroupLLF_eq_add_singleGroupLLF c 0 N lam s σ_n_sq p
    rw [hdecomp_eq θ, hdecomp_eq ⟨θ_hat₁, θ_hat₂⟩]
    have hmle₁' : IsSingleGroupMLE c N lam s.s₁ σ_n_sq θ_hat₁ :=
      (isSingleGroupMLE_iff_of_const c 0 N lam s.s₁ σ_n_sq θ_hat₁).mpr hmle₁
    exact add_le_add (((isSingleGroupMLE_iff _ _ _ _ _ _).mp hmle₁').2 θ.θ₁ hθ₁)
      (((isSingleGroupMLE_iff _ _ _ _ _ _).mp hmle₂).2 θ.θ₂ hθ₂)
  · intro hmle₀ θ hnull hθ₁
    have hθ_eq : θ = ⟨θ.θ₁, θ.θ₁⟩ := by
      cases θ
      simp only [nullHypothesis_iff] at hnull
      subst hnull
      rfl
    rw [hθ_eq, twoGroupLLF_null_eq_singleGroupLLF_avg,
      twoGroupLLF_null_eq_singleGroupLLF_avg]
    have hmle₀' : IsSingleGroupMLE c (2 * N) lam (avgSufficientStat s) σ_n_sq θ_tilde₁ :=
      (isSingleGroupMLE_iff_of_const c 0 (2 * N) lam (avgSufficientStat s)
        σ_n_sq θ_tilde₁).mpr hmle₀
    exact ((isSingleGroupMLE_iff _ _ _ _ _ _).mp hmle₀').2 θ.θ₁ hθ₁

/-- Variational supremum characterization under $H_0$: the `sSup` of the two-group LLF over
$\{ \boldsymbol{\theta} \mid \theta_1 = \theta_2 \ge 0 \}$ equals its value at the null MLE. -/
theorem sSup_twoGroupLLF_H0_eq (c : ℝ) (N : ℕ) (lam : Fin L → ℝ)
    (s : TwoGroupSufficientStat L) {σ_n_sq θ_tilde₁ : ℝ}
    (hmle₀ : IsSingleGroupMLE 0 (2 * N) lam (avgSufficientStat s) σ_n_sq θ_tilde₁) :
    sSup (twoGroupLLF c N lam s σ_n_sq ''
        {θ : TwoGroupVarianceParam | NullHypothesis θ ∧ 0 ≤ θ.θ₁}) =
      twoGroupLLF c N lam s σ_n_sq ⟨θ_tilde₁, θ_tilde₁⟩ := by
  let S₀ : Set TwoGroupVarianceParam := {θ | NullHypothesis θ ∧ 0 ≤ θ.θ₁}
  have hmle₀_nonneg : 0 ≤ θ_tilde₁ := ((isSingleGroupMLE_iff _ _ _ _ _ _).mp hmle₀).1
  have hmem : twoGroupLLF c N lam s σ_n_sq ⟨θ_tilde₁, θ_tilde₁⟩ ∈
      twoGroupLLF c N lam s σ_n_sq '' S₀ :=
    ⟨⟨θ_tilde₁, θ_tilde₁⟩, ⟨(nullHypothesis_iff _).mpr rfl, hmle₀_nonneg⟩, rfl⟩
  have hbdd : ∀ y ∈ twoGroupLLF c N lam s σ_n_sq '' S₀,
      y ≤ twoGroupLLF c N lam s σ_n_sq ⟨θ_tilde₁, θ_tilde₁⟩ := by
    rintro y ⟨θ, ⟨hnull, hθ₁⟩, rfl⟩
    exact (theorem_glrt_detector c N lam s σ_n_sq 0 0 θ_tilde₁).2.2 hmle₀ θ hnull hθ₁
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hbdd) (le_csSup ⟨_, hbdd⟩ hmem)

/-- Variational supremum characterization under $H_1$: because $H_1 : \theta_1 \neq \theta_2$
is dense in $[0, \infty)^2$ and the two-group LLF is continuous on $[0, \infty)^2$, the `sSup`
over $\{ \boldsymbol{\theta} \in [0, \infty)^2 \mid \theta_1 \neq \theta_2 \}$ equals its value
at the unconstrained maximizer $\langle \hat{\theta}_1, \hat{\theta}_2 \rangle$. -/
theorem sSup_twoGroupLLF_H1_eq (c : ℝ) (N : ℕ) (lam : Fin L → ℝ)
    (s : TwoGroupSufficientStat L) {σ_n_sq θ_hat₁ θ_hat₂ : ℝ}
    (hlam : ∀ k : Fin L, 0 ≤ lam k) (hσ : 0 < σ_n_sq)
    (hmle₁ : IsSingleGroupMLE 0 N lam s.s₁ σ_n_sq θ_hat₁)
    (hmle₂ : IsSingleGroupMLE 0 N lam s.s₂ σ_n_sq θ_hat₂) :
    sSup (twoGroupLLF c N lam s σ_n_sq ''
        {θ : TwoGroupVarianceParam | 0 ≤ θ.θ₁ ∧ 0 ≤ θ.θ₂ ∧ AlternativeHypothesis θ}) =
      twoGroupLLF c N lam s σ_n_sq ⟨θ_hat₁, θ_hat₂⟩ := by
  let S₁ : Set TwoGroupVarianceParam :=
    {θ | 0 ≤ θ.θ₁ ∧ 0 ≤ θ.θ₂ ∧ AlternativeHypothesis θ}
  have hne : (twoGroupLLF c N lam s σ_n_sq '' S₁).Nonempty :=
    ⟨twoGroupLLF c N lam s σ_n_sq ⟨0, 1⟩,
      ⟨⟨0, 1⟩, ⟨le_rfl, zero_le_one, (alternativeHypothesis_iff _).mpr zero_ne_one⟩, rfl⟩⟩
  have hbdd : ∀ y ∈ twoGroupLLF c N lam s σ_n_sq '' S₁,
      y ≤ twoGroupLLF c N lam s σ_n_sq ⟨θ_hat₁, θ_hat₂⟩ := by
    rintro y ⟨θ, hθ, rfl⟩
    exact (theorem_glrt_detector c N lam s σ_n_sq θ_hat₁ θ_hat₂ 0).2.1 hmle₁ hmle₂ θ hθ.1 hθ.2.1
  have hmle₁_nonneg : 0 ≤ θ_hat₁ := ((isSingleGroupMLE_iff _ _ _ _ _ _).mp hmle₁).1
  have hmle₂_nonneg : 0 ≤ θ_hat₂ := ((isSingleGroupMLE_iff _ _ _ _ _ _).mp hmle₂).1
  refine le_antisymm (csSup_le hne hbdd) ?_
  by_cases hdiff : θ_hat₁ ≠ θ_hat₂
  · exact le_csSup ⟨_, hbdd⟩
      ⟨⟨θ_hat₁, θ_hat₂⟩, ⟨hmle₁_nonneg, hmle₂_nonneg, (alternativeHypothesis_iff _).mpr hdiff⟩, rfl⟩
  · push Not at hdiff
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hcont : ContinuousWithinAt (singleGroupLLF 0 N lam s.s₂ σ_n_sq) (Set.Ici 0) θ_hat₂ :=
      singleGroupLLF_continuousOn 0 N lam s.s₂ hlam hσ θ_hat₂ hmle₂_nonneg
    obtain ⟨δ, hδ, hdist⟩ := Metric.continuousWithinAt_iff.mp hcont ε hε
    let x : ℝ := θ_hat₂ + min (δ / 2) 1
    have hstep_pos : 0 < min (δ / 2) 1 := lt_min (half_pos hδ) zero_lt_one
    have hx_nonneg : 0 ≤ x :=
      le_of_lt (lt_of_le_of_lt hmle₂_nonneg (lt_add_of_pos_right _ hstep_pos))
    have hx_dist : dist x θ_hat₂ < δ := by
      rw [Real.dist_eq]
      dsimp only [x]
      rw [add_sub_cancel_left, abs_of_pos hstep_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hfx_dist : dist (singleGroupLLF 0 N lam s.s₂ σ_n_sq x)
        (singleGroupLLF 0 N lam s.s₂ σ_n_sq θ_hat₂) < ε :=
      hdist hx_nonneg hx_dist
    have hfx_lb : singleGroupLLF 0 N lam s.s₂ σ_n_sq θ_hat₂ - ε <
        singleGroupLLF 0 N lam s.s₂ σ_n_sq x := by
      rw [Real.dist_eq, abs_lt] at hfx_dist
      linarith [hfx_dist.1]
    have hx_mem : (⟨θ_hat₁, x⟩ : TwoGroupVarianceParam) ∈ S₁ := by
      refine ⟨hmle₁_nonneg, hx_nonneg, ?_⟩
      rw [alternativeHypothesis_iff]
      dsimp only [x]
      linarith
    have hsup_ge : twoGroupLLF c N lam s σ_n_sq ⟨θ_hat₁, x⟩ ≤
        sSup (twoGroupLLF c N lam s σ_n_sq '' S₁) :=
      le_csSup ⟨_, hbdd⟩ ⟨⟨θ_hat₁, x⟩, hx_mem, rfl⟩
    have hdecomp₁ :
        twoGroupLLF c N lam s σ_n_sq ⟨θ_hat₁, θ_hat₂⟩ =
          singleGroupLLF c N lam s.s₁ σ_n_sq θ_hat₁ +
            singleGroupLLF 0 N lam s.s₂ σ_n_sq θ_hat₂ := by
      simpa using twoGroupLLF_eq_add_singleGroupLLF c 0 N lam s σ_n_sq ⟨θ_hat₁, θ_hat₂⟩
    have hdecomp₂ :
        twoGroupLLF c N lam s σ_n_sq ⟨θ_hat₁, x⟩ =
          singleGroupLLF c N lam s.s₁ σ_n_sq θ_hat₁ +
            singleGroupLLF 0 N lam s.s₂ σ_n_sq x := by
      simpa using twoGroupLLF_eq_add_singleGroupLLF c 0 N lam s σ_n_sq ⟨θ_hat₁, x⟩
    linarith

/-- Variational Equation (22): `glrtStatistic` equals the difference of the suprema of
$\mathcal{L}(\boldsymbol{\theta})$ over $H_1$ and over $H_0$. -/
theorem glrtStatistic_eq_sSup_sub_sSup (c : ℝ) (N : ℕ) (lam : Fin L → ℝ)
    (s : TwoGroupSufficientStat L) {σ_n_sq θ_hat₁ θ_hat₂ θ_tilde₁ : ℝ}
    (hlam : ∀ k : Fin L, 0 ≤ lam k) (hσ : 0 < σ_n_sq)
    (hmle₁ : IsSingleGroupMLE 0 N lam s.s₁ σ_n_sq θ_hat₁)
    (hmle₂ : IsSingleGroupMLE 0 N lam s.s₂ σ_n_sq θ_hat₂)
    (hmle₀ : IsSingleGroupMLE 0 (2 * N) lam (avgSufficientStat s) σ_n_sq θ_tilde₁) :
    glrtStatistic N lam s σ_n_sq θ_hat₁ θ_hat₂ θ_tilde₁ =
      sSup (twoGroupLLF c N lam s σ_n_sq ''
        {θ : TwoGroupVarianceParam | 0 ≤ θ.θ₁ ∧ 0 ≤ θ.θ₂ ∧ AlternativeHypothesis θ}) -
      sSup (twoGroupLLF c N lam s σ_n_sq ''
        {θ : TwoGroupVarianceParam | NullHypothesis θ ∧ 0 ≤ θ.θ₁}) := by
  rw [sSup_twoGroupLLF_H1_eq c N lam s hlam hσ hmle₁ hmle₂,
    sSup_twoGroupLLF_H0_eq c N lam s hmle₀,
    (theorem_glrt_detector c N lam s σ_n_sq θ_hat₁ θ_hat₂ θ_tilde₁).1]

/-- Because the null parameter space $H_0 : \theta_1 = \theta_2 \ge 0$ is a subset of
$[0, \infty)^2$, `glrtStatistic` is non-negative at any alternative MLEs and null candidate
$\tilde{\theta}_1 \ge 0$. -/
theorem glrtStatistic_nonneg (N : ℕ) (lam : Fin L → ℝ)
    (s : TwoGroupSufficientStat L) (σ_n_sq θ_hat₁ θ_hat₂ θ_tilde₁ : ℝ)
    (hmle₁ : IsSingleGroupMLE 0 N lam s.s₁ σ_n_sq θ_hat₁)
    (hmle₂ : IsSingleGroupMLE 0 N lam s.s₂ σ_n_sq θ_hat₂)
    (hθ_tilde : 0 ≤ θ_tilde₁) :
    0 ≤ glrtStatistic N lam s σ_n_sq θ_hat₁ θ_hat₂ θ_tilde₁ := by
  have hth := theorem_glrt_detector 0 N lam s σ_n_sq θ_hat₁ θ_hat₂ θ_tilde₁
  rw [← hth.1, sub_nonneg]
  exact hth.2.1 hmle₁ hmle₂ ⟨θ_tilde₁, θ_tilde₁⟩ hθ_tilde hθ_tilde

end GLRTTheorem

/-! ### Section III-B: GLRT Detector and Bartlett's Test in i.i.d. Fading (Corollary 1) -/

section BartlettTest

variable {L : ℕ}

/-- Symmetry of Bartlett's test statistic with respect to the two packet groups. -/
theorem bartlettStatistic_symm (s₁ s₂ : ℝ) :
    bartlettStatistic s₁ s₂ = bartlettStatistic s₂ s₁ := by
  rw [bartlettStatistic_def, bartlettStatistic_def]
  congr 1
  ring

/-- Non-negativity of Bartlett's test statistic for $s_1, s_2 > 0$. -/
theorem bartlettStatistic_nonneg {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    0 ≤ bartlettStatistic s₁ s₂ := by
  rw [bartlettStatistic_def]
  refine Real.log_nonneg ?_
  rw [one_le_div (by positivity)]
  have hsq : 0 ≤ (s₁ - s₂) ^ 2 := sq_nonneg (s₁ - s₂)
  linarith

/-- Bartlett's test statistic vanishes for $s_1, s_2 > 0$ if and only if $s_1 = s_2$. -/
theorem bartlettStatistic_eq_zero_iff {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    bartlettStatistic s₁ s₂ = 0 ↔ s₁ = s₂ := by
  rw [bartlettStatistic_def]
  have hden : 0 < 4 * s₁ * s₂ := by positivity
  have hnum : 0 < (s₁ + s₂) ^ 2 := by positivity
  have hquot_pos : 0 < (s₁ + s₂) ^ 2 / (4 * s₁ * s₂) := div_pos hnum hden
  constructor
  · intro hlog
    have hquot : (s₁ + s₂) ^ 2 / (4 * s₁ * s₂) = 1 := by
      rw [← Real.exp_log hquot_pos, hlog, Real.exp_zero]
    have hmul : (s₁ + s₂) ^ 2 = 4 * s₁ * s₂ := (div_eq_one_iff_eq (ne_of_gt hden)).mp hquot
    have hsq : (s₁ - s₂) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro heq
    subst heq
    have hquot : (s₁ + s₁) ^ 2 / (4 * s₁ * s₁) = 1 := by
      rw [div_eq_one_iff_eq (ne_of_gt hden)]
      ring
    rw [hquot, Real.log_one]

/-- The sample mean of `avgSufficientStat s` is the average of the two group sample means. -/
theorem sampleMean_avgSufficientStat (s : TwoGroupSufficientStat L) :
    sampleMean (avgSufficientStat s) = (sampleMean s.s₁ + sampleMean s.s₂) / 2 := by
  simp_rw [sampleMean_def, avgSufficientStat_apply]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
  ring

/-- Equation (25): under i.i.d. fading ($\lambda_k = 1$) with $\frac{s_1 + s_2}{2} \ge \sigma_n^2
> 0$, the maximum null-hypothesis LLF equals $-2 N L [\ln((s_1 + s_2)/2) + 1]$. -/
theorem twoGroupLLF_iid_null_at_mle (N : ℕ) (s : TwoGroupSufficientStat L)
    {σ_n_sq : ℝ} (hL : 0 < L) (hσ : 0 < σ_n_sq)
    (hs_avg : σ_n_sq ≤ (sampleMean s.s₁ + sampleMean s.s₂) / 2) :
    let θ_tilde₁ := mleIid (avgSufficientStat s) σ_n_sq
    twoGroupLLF 0 N (fun _ ↦ (1 : ℝ)) s σ_n_sq ⟨θ_tilde₁, θ_tilde₁⟩ =
      -2 * (N : ℝ) * (L : ℝ) *
        (Real.log ((sampleMean s.s₁ + sampleMean s.s₂) / 2) + 1) := by
  intro θ_tilde₁
  rw [twoGroupLLF_null_eq_singleGroupLLF_avg,
    singleGroupLLF_iid_eq 0 (2 * N) (avgSufficientStat s) σ_n_sq θ_tilde₁ (Nat.ne_of_gt hL),
    sampleMean_avgSufficientStat]
  have hθ_eq : θ_tilde₁ + σ_n_sq = (sampleMean s.s₁ + sampleMean s.s₂) / 2 := by
    dsimp [θ_tilde₁]
    rw [mleIid_def, sampleMean_avgSufficientStat, max_eq_left (sub_nonneg.mpr hs_avg)]
    ring
  have hpos : (sampleMean s.s₁ + sampleMean s.s₂) / 2 ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le hσ hs_avg)
  rw [hθ_eq, div_self hpos, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Equation (26): under i.i.d. fading ($\lambda_k = 1$) with $s_1, s_2 \ge \sigma_n^2 > 0$,
the maximum alternative-hypothesis LLF equals $-N L [\ln(s_1) + 1 + \ln(s_2) + 1]$. -/
theorem twoGroupLLF_iid_alt_at_mle (N : ℕ) (s : TwoGroupSufficientStat L)
    {σ_n_sq : ℝ} (hL : 0 < L) (hσ : 0 < σ_n_sq)
    (hs₁ : σ_n_sq ≤ sampleMean s.s₁) (hs₂ : σ_n_sq ≤ sampleMean s.s₂) :
    let θ_hat₁ := mleIid s.s₁ σ_n_sq
    let θ_hat₂ := mleIid s.s₂ σ_n_sq
    twoGroupLLF 0 N (fun _ ↦ (1 : ℝ)) s σ_n_sq ⟨θ_hat₁, θ_hat₂⟩ =
      -(N : ℝ) * (L : ℝ) *
        (Real.log (sampleMean s.s₁) + 1 + Real.log (sampleMean s.s₂) + 1) := by
  intro θ_hat₁ θ_hat₂
  have h0 : (0 : ℝ) = 0 + 0 := by ring
  rw [h0, twoGroupLLF_eq_add_singleGroupLLF 0 0 N (fun _ ↦ (1 : ℝ)) s σ_n_sq ⟨θ_hat₁, θ_hat₂⟩]
  dsimp only
  rw [singleGroupLLF_iid_eq 0 N s.s₁ σ_n_sq θ_hat₁ (Nat.ne_of_gt hL),
    singleGroupLLF_iid_eq 0 N s.s₂ σ_n_sq θ_hat₂ (Nat.ne_of_gt hL)]
  have hθ₁ : θ_hat₁ + σ_n_sq = sampleMean s.s₁ := by
    dsimp [θ_hat₁]
    rw [mleIid_def, max_eq_left (sub_nonneg.mpr hs₁)]
    ring
  have hθ₂ : θ_hat₂ + σ_n_sq = sampleMean s.s₂ := by
    dsimp [θ_hat₂]
    rw [mleIid_def, max_eq_left (sub_nonneg.mpr hs₂)]
    ring
  have hs₁_ne : sampleMean s.s₁ ≠ 0 := ne_of_gt (lt_of_lt_of_le hσ hs₁)
  have hs₂_ne : sampleMean s.s₂ ≠ 0 := ne_of_gt (lt_of_lt_of_le hσ hs₂)
  rw [hθ₁, hθ₂, div_self hs₁_ne, div_self hs₂_ne]
  ring

/-- Repaired Corollary 1: under i.i.d. fading ($\lambda_k = 1$) in the non-truncated MLE regime
$s_1, s_2 \ge \sigma_n^2 > 0$, $t_{\mathrm{GLRT}} = N L \cdot t_{\mathrm{BT}}(s_1, s_2)$. -/
theorem corollary_glrt_iid_eq_mul_bartlett (N : ℕ) (s : TwoGroupSufficientStat L)
    {σ_n_sq : ℝ} (hL : 0 < L) (hσ : 0 < σ_n_sq)
    (hs₁ : σ_n_sq ≤ sampleMean s.s₁) (hs₂ : σ_n_sq ≤ sampleMean s.s₂) :
    let θ_hat₁ := mleIid s.s₁ σ_n_sq
    let θ_hat₂ := mleIid s.s₂ σ_n_sq
    let θ_tilde₁ := mleIid (avgSufficientStat s) σ_n_sq
    glrtStatistic N (fun _ ↦ (1 : ℝ)) s σ_n_sq θ_hat₁ θ_hat₂ θ_tilde₁ =
      (N : ℝ) * (L : ℝ) * bartlettStatisticFromStat s := by
  intro θ_hat₁ θ_hat₂ θ_tilde₁
  have hs_avg : σ_n_sq ≤ (sampleMean s.s₁ + sampleMean s.s₂) / 2 := by linarith
  have hs₁_pos : 0 < sampleMean s.s₁ := lt_of_lt_of_le hσ hs₁
  have hs₂_pos : 0 < sampleMean s.s₂ := lt_of_lt_of_le hσ hs₂
  have hsum_pos : 0 < sampleMean s.s₁ + sampleMean s.s₂ := add_pos hs₁_pos hs₂_pos
  have hth := (theorem_glrt_detector 0 N (fun _ ↦ (1 : ℝ)) s σ_n_sq θ_hat₁ θ_hat₂ θ_tilde₁).1
  rw [← hth, twoGroupLLF_iid_alt_at_mle N s hL hσ hs₁ hs₂,
    twoGroupLLF_iid_null_at_mle N s hL hσ hs_avg,
    bartlettStatisticFromStat_def, bartlettStatistic_def]
  have hlog :
      Real.log ((sampleMean s.s₁ + sampleMean s.s₂) ^ 2 /
          (4 * sampleMean s.s₁ * sampleMean s.s₂)) =
        2 * Real.log ((sampleMean s.s₁ + sampleMean s.s₂) / 2) -
          (Real.log (sampleMean s.s₁) + Real.log (sampleMean s.s₂)) := by
    have hquot :
        (sampleMean s.s₁ + sampleMean s.s₂) ^ 2 /
            (4 * sampleMean s.s₁ * sampleMean s.s₂) =
          ((sampleMean s.s₁ + sampleMean s.s₂) / 2) ^ 2 /
            (sampleMean s.s₁ * sampleMean s.s₂) := by
      ring
    rw [hquot, Real.log_div (ne_of_gt (sq_pos_of_pos (half_pos hsum_pos)))
      (ne_of_gt (mul_pos hs₁_pos hs₂_pos)), Real.log_pow,
      Real.log_mul (ne_of_gt hs₁_pos) (ne_of_gt hs₂_pos)]
    norm_num
  rw [hlog]
  ring

/-- Threshold equivalence between the GLRT detector and Bartlett's test under i.i.d. fading
($N, L > 0$, $s_1, s_2 \ge \sigma_n^2 > 0$). -/
theorem glrt_iid_threshold_iff_bartlett_threshold {N : ℕ} (s : TwoGroupSufficientStat L)
    {σ_n_sq γ : ℝ} (hN : 0 < N) (hL : 0 < L) (hσ : 0 < σ_n_sq)
    (hs₁ : σ_n_sq ≤ sampleMean s.s₁) (hs₂ : σ_n_sq ≤ sampleMean s.s₂) :
    let θ_hat₁ := mleIid s.s₁ σ_n_sq
    let θ_hat₂ := mleIid s.s₂ σ_n_sq
    let θ_tilde₁ := mleIid (avgSufficientStat s) σ_n_sq
    γ < glrtStatistic N (fun _ ↦ (1 : ℝ)) s σ_n_sq θ_hat₁ θ_hat₂ θ_tilde₁ ↔
      γ / ((N : ℝ) * (L : ℝ)) < bartlettStatisticFromStat s := by
  intro θ_hat₁ θ_hat₂ θ_tilde₁
  have hNL_pos : 0 < (N : ℝ) * (L : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hL)
  rw [corollary_glrt_iid_eq_mul_bartlett N s hL hσ hs₁ hs₂, div_lt_iff₀ hNL_pos, mul_comm]

private lemma idTwo_decorrelatedSampleCov_const {a : ℝ} (ha : 0 ≤ a) :
    let Q : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Y : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun (_ : Fin 2) (_ : Fin 2) ↦ ((Real.sqrt a : ℝ) : ℂ)
    decorrelatedSampleCov Q Y = fun _ ↦ a := by
  intro Q Y
  ext k
  rw [decorrelatedSampleCov_apply, decorrelatedSampleCovComplex_def]
  simp only [Q, Y, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.diag_apply,
    Matrix.smul_apply, Matrix.mul_apply, transpose_apply, Matrix.map_apply, of_apply,
    Complex.star_def, Complex.conj_ofReal, Fin.sum_univ_two, smul_eq_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, Complex.ofReal_re]
  rw [Real.mul_self_sqrt ha]
  ring

private lemma idTwo_isUnitaryEigenDecomp :
    IsUnitaryEigenDecomp (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 (fun _ : Fin 2 ↦ (1 : ℝ)) := by
  refine ⟨?_, by simp, by simp⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- Counterexample to the literal unscaled equality $t_{\mathrm{GLRT}} = t_{\mathrm{BT}}$ under
i.i.d. fading with $N = 2 > 1$, $L = 2$, $\mathbf{C} = \mathbf{I}_2$ ($\mathbf{C} \succ 0$,
$C_{i,i} = 1$), and $s_1 = 2 \ge 1$, $s_2 = 4 \ge 1$: $t_{\mathrm{GLRT}} = 4 \ln(9/8) \ne \ln(9/8)
= t_{\mathrm{BT}}$. -/
theorem corollary_glrt_iid_scale_factor_counterexample :
    let C : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℂ := 1
    let lam : Fin 2 → ℝ := fun _ ↦ 1
    let Y₁ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun (_ : Fin 2) (_ : Fin 2) ↦ ((Real.sqrt 2 : ℝ) : ℂ)
    let Y₂ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun (_ : Fin 2) (_ : Fin 2) ↦ ((Real.sqrt 4 : ℝ) : ℂ)
    let s := TwoGroupSufficientStat.ofObs Q Y₁ Y₂
    let θ_hat₁ := mleIid s.s₁ 1
    let θ_hat₂ := mleIid s.s₂ 1
    let θ_tilde₁ := mleIid (avgSufficientStat s) 1
    C.PosDef ∧
      (∀ i : Fin 2, C i i = 1) ∧
      IsUnitaryEigenDecomp C Q lam ∧
      sampleMean s.s₁ = 2 ∧
      sampleMean s.s₂ = 4 ∧
      glrtStatistic 2 lam s 1 θ_hat₁ θ_hat₂ θ_tilde₁ = 4 * Real.log (9 / 8) ∧
      bartlettStatisticFromStat s = Real.log (9 / 8) ∧
      glrtStatistic 2 lam s 1 θ_hat₁ θ_hat₂ θ_tilde₁ ≠ bartlettStatisticFromStat s := by
  intro C Q lam Y₁ Y₂ s θ_hat₁ θ_hat₂ θ_tilde₁
  have hs₁_eq : s.s₁ = fun _ ↦ 2 := by
    simpa [s, TwoGroupSufficientStat.ofObs_s₁, Q, Y₁] using
      idTwo_decorrelatedSampleCov_const (by norm_num : (0 : ℝ) ≤ 2)
  have hs₂_eq : s.s₂ = fun _ ↦ 4 := by
    simpa [s, TwoGroupSufficientStat.ofObs_s₂, Q, Y₂] using
      idTwo_decorrelatedSampleCov_const (by norm_num : (0 : ℝ) ≤ 4)
  have hmean₁ : sampleMean s.s₁ = 2 := by simp [sampleMean_def, hs₁_eq]
  have hmean₂ : sampleMean s.s₂ = 4 := by simp [sampleMean_def, hs₂_eq]
  have hbt : bartlettStatisticFromStat s = Real.log (9 / 8) := by
    rw [bartlettStatisticFromStat_def, bartlettStatistic_def, hmean₁, hmean₂]
    norm_num
  have hglrt : glrtStatistic 2 lam s 1 θ_hat₁ θ_hat₂ θ_tilde₁ = 4 * Real.log (9 / 8) := by
    have hcor : glrtStatistic 2 lam s 1 θ_hat₁ θ_hat₂ θ_tilde₁ =
        (2 : ℝ) * (2 : ℝ) * bartlettStatisticFromStat s :=
      corollary_glrt_iid_eq_mul_bartlett 2 s (by decide : 0 < 2)
        (by norm_num : (0 : ℝ) < 1) (by linarith) (by linarith)
    rw [hcor, hbt]
    ring
  refine ⟨Matrix.PosDef.one, fun i ↦ by simp [C], idTwo_isUnitaryEigenDecomp,
    hmean₁, hmean₂, hglrt, hbt, ?_⟩
  rw [hglrt, hbt]
  have hlog_pos : 0 < Real.log (9 / 8) := Real.log_pos (by norm_num)
  linarith

/-- Counterexample to $t_{\mathrm{GLRT}} = N L \cdot t_{\mathrm{BT}}$ in the boundary-truncation
regime $0 < s_1 = 1/2 < \sigma_n^2 = 1$: with $N = 2 > 1$, $L = 2$, $\mathbf{C} = \mathbf{I}_2$
($\mathbf{C} \succ 0$, $C_{i,i} = 1$), $\hat{\theta}_1 = \hat{\theta}_2 = \tilde{\theta}_1 = 0$
and $t_{\mathrm{GLRT}} = 0 \ne 4 \ln(9/8) = N L \cdot t_{\mathrm{BT}}$. -/
theorem corollary_glrt_iid_boundary_truncation_counterexample :
    let C : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℂ := 1
    let lam : Fin 2 → ℝ := fun _ ↦ 1
    let Y₁ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun (_ : Fin 2) (_ : Fin 2) ↦ ((Real.sqrt (1 / 2) : ℝ) : ℂ)
    let Y₂ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun (_ : Fin 2) (_ : Fin 2) ↦ ((Real.sqrt 1 : ℝ) : ℂ)
    let s := TwoGroupSufficientStat.ofObs Q Y₁ Y₂
    let θ_hat₁ := mleIid s.s₁ 1
    let θ_hat₂ := mleIid s.s₂ 1
    let θ_tilde₁ := mleIid (avgSufficientStat s) 1
    C.PosDef ∧
      (∀ i : Fin 2, C i i = 1) ∧
      IsUnitaryEigenDecomp C Q lam ∧
      0 < sampleMean s.s₁ ∧
      0 < sampleMean s.s₂ ∧
      θ_hat₁ = 0 ∧
      θ_hat₂ = 0 ∧
      θ_tilde₁ = 0 ∧
      glrtStatistic 2 lam s 1 θ_hat₁ θ_hat₂ θ_tilde₁ = 0 ∧
      bartlettStatisticFromStat s = Real.log (9 / 8) ∧
      glrtStatistic 2 lam s 1 θ_hat₁ θ_hat₂ θ_tilde₁ ≠
        (2 : ℝ) * (2 : ℝ) * bartlettStatisticFromStat s := by
  intro C Q lam Y₁ Y₂ s θ_hat₁ θ_hat₂ θ_tilde₁
  have hs₁_eq : s.s₁ = fun _ ↦ 1 / 2 := by
    simpa [s, TwoGroupSufficientStat.ofObs_s₁, Q, Y₁] using
      idTwo_decorrelatedSampleCov_const (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hs₂_eq : s.s₂ = fun _ ↦ 1 := by
    simpa [s, TwoGroupSufficientStat.ofObs_s₂, Q, Y₂] using
      idTwo_decorrelatedSampleCov_const (by norm_num : (0 : ℝ) ≤ 1)
  have hmean₁ : sampleMean s.s₁ = 1 / 2 := by simp [sampleMean_def, hs₁_eq]
  have hmean₂ : sampleMean s.s₂ = 1 := by simp [sampleMean_def, hs₂_eq]
  have hθ₁ : θ_hat₁ = 0 := by
    dsimp [θ_hat₁]
    rw [mleIid_def, hmean₁]
    norm_num
  have hθ₂ : θ_hat₂ = 0 := by
    dsimp [θ_hat₂]
    rw [mleIid_def, hmean₂]
    norm_num
  have hθ_tilde : θ_tilde₁ = 0 := by
    dsimp [θ_tilde₁]
    rw [mleIid_def, sampleMean_avgSufficientStat, hmean₁, hmean₂]
    norm_num
  have hglrt : glrtStatistic 2 lam s 1 θ_hat₁ θ_hat₂ θ_tilde₁ = 0 := by
    rw [hθ₁, hθ₂, hθ_tilde, glrtStatistic_def]
    simp [Fin.sum_univ_two]
    ring
  have hbt : bartlettStatisticFromStat s = Real.log (9 / 8) := by
    rw [bartlettStatisticFromStat_def, bartlettStatistic_def, hmean₁, hmean₂]
    norm_num
  refine ⟨Matrix.PosDef.one, fun i ↦ by simp [C], idTwo_isUnitaryEigenDecomp,
    by linarith, by linarith, hθ₁, hθ₂, hθ_tilde, hglrt, hbt, ?_⟩
  rw [hglrt, hbt]
  have hlog_pos : 0 < Real.log (9 / 8) := Real.log_pos (by norm_num)
  linarith

end BartlettTest

/-! ### Section III-B: Actuation Probability and Table I Algorithm Complexity -/

section ComplexityAndActuation

/-- Probability of deciding $H_1$ (actuating impedance-matching circuitry):
$P_{\mathrm{act}} = P(t > \gamma \mid H_0)\, P(H_0) + P(t > \gamma \mid H_1)\, P(H_1)$. -/
def actuationProb (pFA pD pH0 pH1 : ℝ) : ℝ :=
  pFA * pH0 + pD * pH1

theorem actuationProb_def (pFA pD pH0 pH1 : ℝ) :
    actuationProb pFA pD pH0 pH1 = pFA * pH0 + pD * pH1 := by rfl

/-- Total-probability derivation of Equation (27) on any probability measure `Pr`:
the probability `(Pr {ω | γ < t ω}).toReal` equals `actuationProb` applied to the conditional
probabilities given $H_0$ and $H_1 = H_0^c$. -/
theorem actuationProb_eq_cond_add {Ω : Type*} [MeasurableSpace Ω]
    (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    {H0 : Set Ω} (hH0 : MeasurableSet H0)
    (t : Ω → ℝ) (γ : ℝ) :
    (Pr {ω | γ < t ω}).toReal =
      actuationProb
        (Pr[{ω | γ < t ω} | H0]).toReal
        (Pr[{ω | γ < t ω} | H0ᶜ]).toReal
        (Pr H0).toReal
        (Pr H0ᶜ).toReal := by
  have htot := congrArg ENNReal.toReal
    (ProbabilityTheory.cond_add_cond_compl_eq (t := {ω | γ < t ω}) hH0 Pr)
  have hadd :
      (Pr[{ω | γ < t ω} | H0] * Pr H0 + Pr[{ω | γ < t ω} | H0ᶜ] * Pr H0ᶜ).toReal =
        (Pr[{ω | γ < t ω} | H0] * Pr H0).toReal +
          (Pr[{ω | γ < t ω} | H0ᶜ] * Pr H0ᶜ).toReal :=
    ENNReal.toReal_add
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
  rw [← htot, hadd, ENNReal.toReal_mul, ENNReal.toReal_mul, actuationProb_def]

/-- Average real additions per packet for the GLRT detector (Table I): $4.5 N_{\mathrm{itr}}$. -/
noncomputable def glrtAvgAdditionsPerPacket (nItr : ℝ) : ℝ :=
  (9 / 2 : ℝ) * nItr

theorem glrtAvgAdditionsPerPacket_def (nItr : ℝ) :
    glrtAvgAdditionsPerPacket nItr = (9 / 2 : ℝ) * nItr := by rfl

/-- Average real multiplications per packet for the GLRT detector (Table I):
$3 N_{\mathrm{itr}}$. -/
def glrtAvgMultiplicationsPerPacket (nItr : ℝ) : ℝ :=
  3 * nItr

theorem glrtAvgMultiplicationsPerPacket_def (nItr : ℝ) :
    glrtAvgMultiplicationsPerPacket nItr = 3 * nItr := by rfl

/-- Average real divisions per packet for the GLRT detector (Table I): $3 N_{\mathrm{itr}}$. -/
def glrtAvgDivisionsPerPacket (nItr : ℝ) : ℝ :=
  3 * nItr

theorem glrtAvgDivisionsPerPacket_def (nItr : ℝ) :
    glrtAvgDivisionsPerPacket nItr = 3 * nItr := by rfl

/-- Average real additions per packet for Bartlett's test (Table I): $1$. -/
def bartlettAvgAdditionsPerPacket : ℝ := 1

theorem bartlettAvgAdditionsPerPacket_def :
    bartlettAvgAdditionsPerPacket = 1 := by rfl

/-- Average real multiplications per packet for Bartlett's test (Table I): $1 / L$. -/
noncomputable def bartlettAvgMultiplicationsPerPacket (L : ℕ) : ℝ :=
  1 / (L : ℝ)

theorem bartlettAvgMultiplicationsPerPacket_def (L : ℕ) :
    bartlettAvgMultiplicationsPerPacket L = 1 / (L : ℝ) := by rfl

/-- Average real divisions per packet for Bartlett's test (Table I): $1 / L$. -/
noncomputable def bartlettAvgDivisionsPerPacket (L : ℕ) : ℝ :=
  1 / (L : ℝ)

theorem bartlettAvgDivisionsPerPacket_def (L : ℕ) :
    bartlettAvgDivisionsPerPacket L = 1 / (L : ℝ) := by rfl

/-- Average real additions per packet for the benchmark ML impedance estimator (Table I): $5$. -/
def mleEstimatorAvgAdditionsPerPacket : ℝ := 5

theorem mleEstimatorAvgAdditionsPerPacket_def :
    mleEstimatorAvgAdditionsPerPacket = 5 := by rfl

/-- Average real multiplications per packet for the benchmark ML impedance estimator (Table I):
$6$. -/
def mleEstimatorAvgMultiplicationsPerPacket : ℝ := 6

theorem mleEstimatorAvgMultiplicationsPerPacket_def :
    mleEstimatorAvgMultiplicationsPerPacket = 6 := by rfl

/-- Average real divisions per packet for the benchmark ML impedance estimator (Table I): $2$. -/
def mleEstimatorAvgDivisionsPerPacket : ℝ := 2

theorem mleEstimatorAvgDivisionsPerPacket_def :
    mleEstimatorAvgDivisionsPerPacket = 2 := by rfl

/-- Average circuitry operations per packet for both two-group change-detection schemes over $2 L$
packets (Table I): $P_{\mathrm{act}} / (2 L)$. -/
noncomputable def avgCircuitryOpsPerPacket (L : ℕ) (pAct : ℝ) : ℝ :=
  pAct / (2 * (L : ℝ))

theorem avgCircuitryOpsPerPacket_def (L : ℕ) (pAct : ℝ) :
    avgCircuitryOpsPerPacket L pAct = pAct / (2 * (L : ℝ)) := by rfl

/-- Average circuitry operations per packet for the packet-by-packet ML impedance estimator
(Table I): $1$. -/
def mleEstimatorCircuitryOpsPerPacket : ℝ := 1

theorem mleEstimatorCircuitryOpsPerPacket_def :
    mleEstimatorCircuitryOpsPerPacket = 1 := by rfl

/-- Bartlett's test uses fewer real additions per packet than the GLRT detector when
$N_{\mathrm{itr}} \ge 1$ (Table I). -/
theorem bartlettAvgAdditionsPerPacket_lt_glrt {nItr : ℝ} (hn : 1 ≤ nItr) :
    bartlettAvgAdditionsPerPacket < glrtAvgAdditionsPerPacket nItr := by
  rw [bartlettAvgAdditionsPerPacket_def, glrtAvgAdditionsPerPacket_def]
  linarith

/-- Bartlett's test uses fewer real multiplications per packet than the GLRT detector when
$L \ge 1$ and $N_{\mathrm{itr}} \ge 1$ (Table I). -/
theorem bartlettAvgMultiplicationsPerPacket_lt_glrt {L : ℕ} {nItr : ℝ}
    (hL : 1 ≤ L) (hn : 1 ≤ nItr) :
    bartlettAvgMultiplicationsPerPacket L < glrtAvgMultiplicationsPerPacket nItr := by
  rw [bartlettAvgMultiplicationsPerPacket_def, glrtAvgMultiplicationsPerPacket_def]
  have hL' : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL
  have h1 : 1 / (L : ℝ) ≤ 1 := div_le_one_of_le₀ hL' (by linarith)
  linarith

/-- Bartlett's test uses fewer real divisions per packet than the GLRT detector when
$L \ge 1$ and $N_{\mathrm{itr}} \ge 1$ (Table I). -/
theorem bartlettAvgDivisionsPerPacket_lt_glrt {L : ℕ} {nItr : ℝ}
    (hL : 1 ≤ L) (hn : 1 ≤ nItr) :
    bartlettAvgDivisionsPerPacket L < glrtAvgDivisionsPerPacket nItr := by
  rw [bartlettAvgDivisionsPerPacket_def, glrtAvgDivisionsPerPacket_def]
  have hL' : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL
  have h1 : 1 / (L : ℝ) ≤ 1 := div_le_one_of_le₀ hL' (by linarith)
  linarith

/-- Bartlett's test uses fewer real additions per packet than the benchmark ML impedance estimator
(Table I). -/
theorem bartlettAvgAdditionsPerPacket_lt_mle :
    bartlettAvgAdditionsPerPacket < mleEstimatorAvgAdditionsPerPacket := by
  rw [bartlettAvgAdditionsPerPacket_def, mleEstimatorAvgAdditionsPerPacket_def]
  norm_num

/-- Bartlett's test uses fewer real multiplications per packet than the benchmark ML impedance
estimator when $L \ge 1$ (Table I). -/
theorem bartlettAvgMultiplicationsPerPacket_lt_mle {L : ℕ} (hL : 1 ≤ L) :
    bartlettAvgMultiplicationsPerPacket L < mleEstimatorAvgMultiplicationsPerPacket := by
  rw [bartlettAvgMultiplicationsPerPacket_def, mleEstimatorAvgMultiplicationsPerPacket_def]
  have hL' : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL
  have h1 : 1 / (L : ℝ) ≤ 1 := div_le_one_of_le₀ hL' (by linarith)
  linarith

/-- Bartlett's test uses fewer real divisions per packet than the benchmark ML impedance estimator
when $L \ge 1$ (Table I). -/
theorem bartlettAvgDivisionsPerPacket_lt_mle {L : ℕ} (hL : 1 ≤ L) :
    bartlettAvgDivisionsPerPacket L < mleEstimatorAvgDivisionsPerPacket := by
  rw [bartlettAvgDivisionsPerPacket_def, mleEstimatorAvgDivisionsPerPacket_def]
  have hL' : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL
  have h1 : 1 / (L : ℝ) ≤ 1 := div_le_one_of_le₀ hL' (by linarith)
  linarith

/-- At fixed $P_D$ with $P(H_0) > 0$ and $L > 0$, strictly lower $P_{\mathrm{FA}}$ yields
strictly lower actuation probability and strictly fewer circuitry operations per packet. -/
theorem avgCircuitryOpsPerPacket_lt_of_pFA_lt {L : ℕ} {pFA₁ pFA₂ pD pH0 pH1 : ℝ}
    (hL : 0 < L) (hpH0 : 0 < pH0) (hFA : pFA₁ < pFA₂) :
    actuationProb pFA₁ pD pH0 pH1 < actuationProb pFA₂ pD pH0 pH1 ∧
      avgCircuitryOpsPerPacket L (actuationProb pFA₁ pD pH0 pH1) <
        avgCircuitryOpsPerPacket L (actuationProb pFA₂ pD pH0 pH1) := by
  have hact : actuationProb pFA₁ pD pH0 pH1 < actuationProb pFA₂ pD pH0 pH1 := by
    rw [actuationProb_def, actuationProb_def]
    linarith [mul_lt_mul_of_pos_right hFA hpH0]
  refine ⟨hact, ?_⟩
  rw [avgCircuitryOpsPerPacket_def, avgCircuitryOpsPerPacket_def]
  have h2L : 0 < 2 * (L : ℝ) := by
    have : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
    positivity
  exact div_lt_div_of_pos_right hact h2L

/-- Whenever $P_{\mathrm{act}} \le 1$ and $L \ge 1$, the two-group change-detection schemes require
strictly fewer circuitry operations per packet ($P_{\mathrm{act}} / (2 L) \le \frac{1}{2} < 1$)
than packet-by-packet ML impedance estimation. -/
theorem avgCircuitryOpsPerPacket_lt_mleEstimator {L : ℕ} {pAct : ℝ}
    (hL : 1 ≤ L) (hpAct : pAct ≤ 1) :
    avgCircuitryOpsPerPacket L pAct < mleEstimatorCircuitryOpsPerPacket := by
  rw [avgCircuitryOpsPerPacket_def, mleEstimatorCircuitryOpsPerPacket_def]
  have hL_real : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL
  have h2L : 0 < 2 * (L : ℝ) := by linarith
  rw [div_lt_iff₀ h2L]
  linarith

end ComplexityAndActuation

end Papers.arxiv_2211_03677
