module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Saki, Usef Faghihi, "A Fundamental
   Probabilistic Fuzzy Logic Framework Suitable for Causal Reasoning", arXiv:2205.15016 (v1),
   https://arxiv.org/abs/2205.15016. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15016.Foundations
public import Papers.arxiv_2205_15016.DiscretePFL
public import Papers.arxiv_2205_15016.MeasurePFL
public import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Density
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous Generalized PDFs, Conditional Laws, and Rainfall Example (Section 10)

This module continues `Papers.«arxiv-2205.15016».MeasurePFL` and formalizes the continuous
distribution theorems, conditional generalized PDFs, Corollaries 10.4–10.5, and the rainfall and
collected-water example from Section 10 of Amir Saki and Usef Faghihi, *"A Fundamental
Probabilistic Fuzzy Logic Framework Suitable for Causal Reasoning"* (`arXiv:2205.15016v1`).
Section 11 (comparison with Zadeh's PFL) and concrete continuous realizations continue in
`Papers.«arxiv-2205.15016».ZadehComparison`.

1. **Continuous Distributions & Generalized PDFs**:
   Generalized density `genPdfXi` with respect to `volume + Measure.dirac xA`, absolute continuity
   and Radon–Nikodym `withDensity` presentations (`map_xi_eq_volume_withDensity_add_dirac`,
   `map_xi_eq_withDensity_genPdfXi`), cumulative distribution function via `heaviside`, derivative
   away from `xA` (`hasDerivAt_cdf_map_xi_of_ne_base`), and continuous expectation.
2. **Conditional Generalized PDFs**:
   Conditioned piecewise laws, expectations, and generalized densities given an event $E$
   (`map_xi_cond_eq_withDensity_genPdfXi`), specialization under conditional independence of
   $\xi_{t,A}$ and $X$ given $E$ (`map_xi_cond_genPdf_of_indep`), and Bayes-rule conditioning on
   $\xi_{X,B} = x_B$ (`condDensityGivenNotB`, `map_X_cond_xi_base_eq_withDensity`,
   `map_xi_cond_xi_base_eq_withDensity`).
3. **Rainfall and Collected Water Conditional Independence Reductions**:
   Measure-level generalized density and CDF derivative (`example10_6_genPdf_wet`), expectation
   (`example10_6_expectation_wet`), conditional generalized density and CDF derivative given $X$
   via Corollary 10.4 (`example10_6_cond_genPdf_wet_given_X`), discrete conditioning reductions,
   and continuous regular-conditional-law limit (`example10_6_cont_cond_limit`).

## Main declarations

* `Papers.«arxiv-2205.15016».genPdfXi`,
  `Papers.«arxiv-2205.15016».map_xi_eq_volume_withDensity_add_dirac`,
  `Papers.«arxiv-2205.15016».map_xi_eq_withDensity_genPdfXi`,
  `Papers.«arxiv-2205.15016».cdf_map_xi_eq_integral_add_heaviside`,
  `Papers.«arxiv-2205.15016».hasDerivAt_cdf_map_xi_of_ne_base`,
  `Papers.«arxiv-2205.15016».integral_xi_eq_add_integral_mul_density`,
  `Papers.«arxiv-2205.15016».theoremCont_of_continuous`,
  `Papers.«arxiv-2205.15016».contExpMeasure_genPdfXi`,
  `Papers.«arxiv-2205.15016».hasDerivAt_cdf_map_contXi_of_ne_base`:
  Continuous distribution generalized PDF, CDF, derivative, expectation, and canonical
  `contExpMeasure` realization.
* `Papers.«arxiv-2205.15016».map_xi_cond_eq_withDensity_genPdfXi`,
  `Papers.«arxiv-2205.15016».cdf_map_xi_cond_eq_integral_add_heaviside`,
  `Papers.«arxiv-2205.15016».hasDerivAt_cdf_map_xi_cond_of_ne_base`,
  `Papers.«arxiv-2205.15016».map_xi_cond_genPdf_of_indep`,
  `Papers.«arxiv-2205.15016».condDensityGivenNotB`,
  `Papers.«arxiv-2205.15016».map_X_cond_xi_base_eq_withDensity`,
  `Papers.«arxiv-2205.15016».map_xi_cond_xi_base_eq_withDensity`,
  `Papers.«arxiv-2205.15016».map_xi_cond_xi_base_of_cond_law`:
  Conditional generalized PDFs, CDFs, derivatives, and corollaries.
* `Papers.«arxiv-2205.15016».example10_6_genPdf_wet`,
  `Papers.«arxiv-2205.15016».example10_6_expectation_wet`,
  `Papers.«arxiv-2205.15016».example10_6_cond_genPdf_wet_given_X`,
  `Papers.«arxiv-2205.15016».example10_6_cond_law_Y_given_xiHigh`,
  `Papers.«arxiv-2205.15016».example10_6_cond_law_Y_given_xiHigh_of_indep`,
  `Papers.«arxiv-2205.15016».example10_6_cond_pdf_Y_given_xiHigh`,
  `Papers.«arxiv-2205.15016».example10_6_cond_pdf_Y_given_xiHigh_of_indep`,
  `Papers.«arxiv-2205.15016».example10_6_cont_cond_limit`:
  Rainfall and collected-water reductions.

## Source correspondence

From `arXiv:2205.15016`
(`A_FUNDAMENTAL_PROBABILISTIC_FUZZY_LOGIC_FRAMEWORK_SUITABLE_FOR_CAUSAL_REASONING.tex`,
`arXiv:2205.15016v1`, lines 1217–1305):

* Theorem `\label{theoremcont}` (lines 1219–1242): `genPdfXi`,
  `map_xi_eq_volume_withDensity_add_dirac`, `map_xi_absolutelyContinuous_volume_add_smul_dirac`,
  `map_xi_eq_withDensity_genPdfXi`, `cdf_map_xi_eq_integral_add_heaviside`,
  `hasDerivAt_cdf_map_xi_of_ne_base`.
* Conditional identities and Theorem `\label{cond}` (lines 1244–1260):
  `condProb_xi_preimage_piecewise`, `condExp_xi_eq_add_integral`,
  `map_xi_cond_eq_withDensity_genPdfXi`.
* Corollaries following Theorem `\label{cond}` (lines 1263–1280):
  `map_xi_cond_genPdf_of_indep`, `condDensityGivenNotB`,
  `map_X_cond_xi_base_eq_withDensity`, `map_xi_cond_xi_base_eq_withDensity` (joint realizations in
  `ZadehComparison`).
* Rainfall and collected-water example (lines 1284–1305): `example10_6_*`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2205_15016

section ContinuousHelpers

private lemma measure_eq_of_real_eq {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ∀ s, MeasurableSet s → μ.real s = ν.real s) :
    μ = ν := by
  ext s hs; rw [← ENNReal.ofReal_toReal (measure_ne_top μ s),
    ← ENNReal.ofReal_toReal (measure_ne_top ν s)]; congr 1; exact h s hs

private lemma measureReal_add_apply {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (s : Set α) : (μ + ν).real s = μ.real s + ν.real s := by
  rw [measureReal_def, add_apply, ENNReal.toReal_add (measure_ne_top μ s) (measure_ne_top ν s),
    ← measureReal_def, ← measureReal_def]

private lemma measureReal_smul_ofReal_apply {α : Type*} [MeasurableSpace α] {c : ℝ}
    (hc : 0 ≤ c) (μ : Measure α) (s : Set α) : (ENNReal.ofReal c • μ).real s = c * μ.real s := by
  rw [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc,
    ← measureReal_def]

private lemma integral_indicator_fun_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) :
    ∫ x, s.indicator (fun _ : α ↦ (1 : ℝ)) x ∂μ = μ.real s := by
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]

private lemma integrable_mul_of_bdd_zero_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p g : α → ℝ} (hp : Measurable p) (hp₀ : ∀ x, 0 ≤ p x) (hp₁ : ∀ x, p x ≤ 1)
    (hg : Integrable g μ) : Integrable (fun x ↦ p x * g x) μ := by
  refine hg.mono (hp.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_; filter_upwards with x
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp₀ x)]
  exact mul_le_of_le_one_left (abs_nonneg _) (hp₁ x)

private lemma isFiniteMeasure_withDensity_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) (hf₀ : ∀ x, 0 ≤ f x) :
    IsFiniteMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) :=
  isFiniteMeasure_withDensity (by
    rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hf₀)]; exact ENNReal.ofReal_ne_top)

private lemma isFiniteMeasure_smul_ofReal_dirac (c a : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal c • Measure.dirac a) :=
  ⟨by rw [smul_apply, measure_univ, smul_eq_mul, mul_one]; exact ENNReal.ofReal_lt_top⟩

private lemma setIntegral_withDensity_ofReal {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) {E : Set ℝ} (hE : MeasurableSet E) :
    ∫ x in E, g x ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) = ∫ x in E, f x * g x ∂μ := by
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hf.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) g hE]
  exact setIntegral_congr_ae hE (ae_of_all _ fun x _ ↦ by
    rw [ENNReal.toReal_ofReal (hf₀ x), smul_eq_mul])

private lemma integrable_pA_of_bdd {μX : Measure ℝ} [IsFiniteMeasure μX]
    {pA : ℝ → ℝ} (hpA : Measurable pA) (hpA₀ : ∀ x, 0 ≤ pA x) (hpA₁ : ∀ x, pA x ≤ 1) :
    Integrable pA μX :=
  Integrable.of_bound hpA.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
    rw [Real.norm_of_nonneg (hpA₀ x)]; exact hpA₁ x)

private lemma cond_isProbabilityMeasure_of_real_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Set Ω} (hE_pos : 0 < P.real E) :
    IsProbabilityMeasure (P[|E]) :=
  cond_isProbabilityMeasure (by
    rw [measureReal_def, ENNReal.toReal_pos_iff] at hE_pos; exact hE_pos.1.ne')

private lemma cond_real_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (s t : Set Ω) : (P[|s]).real t ≤ 1 := by
  rcases eq_or_ne (P s) 0 with h0 | hne
  · simp [ProbabilityTheory.cond, h0]
  · have : IsProbabilityMeasure (P[|s]) := cond_isProbabilityMeasure hne
    exact measureReal_le_one

private lemma tendsto_slope_shift {F : ℝ → ℝ} {d x c : ℝ} (hF : HasDerivAt F d x) (hc : c ≠ 0) :
    Tendsto (fun ε : ℝ ↦ (c * ε)⁻¹ * (F (x + c * ε) - F x)) (𝓝[>] 0) (𝓝 d) := by
  have h0 : Tendsto (fun ε : ℝ ↦ x + c * ε) (𝓝 0) (𝓝 (x + c * 0)) :=
    (continuousAt_const (y := x)).add (continuousAt_const.mul continuousAt_id)
  rw [mul_zero, add_zero] at h0
  refine ((hasDerivAt_iff_tendsto_slope.mp hF).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (h0.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          simp [mul_ne_zero hc hε.ne']))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε _
  simp [slope, vsub_eq_sub, smul_eq_mul, add_sub_cancel_left]

private lemma tendsto_ball_integral_div {g : ℝ → ℝ} (hg : Integrable g volume) {x : ℝ}
    (hg_cont : ContinuousAt g x) :
    Tendsto (fun ε : ℝ ↦ (2 * ε)⁻¹ * ∫ u in Set.Icc (x - ε) (x + ε), g u)
      (𝓝[>] 0) (𝓝 (g x)) := by
  let F : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, g u
  have hF : HasDerivAt F (g x) x := intervalIntegral.integral_hasDerivAt_right
    hg.intervalIntegrable hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont
  have hright : Tendsto (fun ε : ℝ ↦ ε⁻¹ * (F (x + ε) - F x)) (𝓝[>] 0) (𝓝 (g x)) := by
    simpa using tendsto_slope_shift hF one_ne_zero
  have hleft : Tendsto (fun ε : ℝ ↦ ε⁻¹ * (F x - F (x - ε))) (𝓝[>] 0) (𝓝 (g x)) := by
    refine (tendsto_slope_shift hF (neg_ne_zero.mpr one_ne_zero)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hsub : x + -1 * ε = x - ε := by ring
    rw [hsub]; field_simp [hε.ne']; ring
  have hsum := (hright.add hleft).const_mul (2 : ℝ)⁻¹
  rw [(by ring : (2 : ℝ)⁻¹ * (g x + g x) = g x)] at hsum; refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hIcc : ∫ u in Set.Icc (x - ε) (x + ε), g u = ∫ u in (x - ε)..(x + ε), g u := by
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (a := x - ε) (b := 0) (c := x + ε) hg.intervalIntegrable hg.intervalIntegrable
  have hdiff : F (x + ε) - F (x - ε) = ∫ u in (x - ε)..(x + ε), g u := by
    dsimp [F]; rw [← hadj, intervalIntegral.integral_symm 0 (x - ε)]; ring
  rw [hIcc, ← hdiff]; field_simp [hε.ne']; ring

end ContinuousHelpers

/-! ### Continuous Distributions, Generalized PDFs & Conditional Laws -/

section ContinuousAndConditional

/-- Generalized PDF `f_{\xi_{X,A}}` with respect to `volume + Measure.dirac xA`. -/
def genPdfXi (fX pA : ℝ → ℝ) (xA α : ℝ) (t : ℝ) : ℝ := if t = xA then α else pA t * fX t
/-- Definitional unfolding of `genPdfXi`. -/
lemma genPdfXi_def (fX pA : ℝ → ℝ) (xA α : ℝ) (t : ℝ) :
    genPdfXi fX pA xA α t = if t = xA then α else pA t * fX t := rfl
/-- Pointwise evaluation of `genPdfXi`. -/
@[simp, grind =] lemma genPdfXi_apply (fX pA : ℝ → ℝ) (xA α : ℝ) (t : ℝ) :
    genPdfXi fX pA xA α t = if t = xA then α else pA t * fX t := rfl
/-- Away from `xA`, `genPdfXi fX pA xA α t = pA t * fX t`. -/
lemma genPdfXi_of_ne_base (fX pA : ℝ → ℝ) {xA t : ℝ} (α : ℝ) (ht : t ≠ xA) :
    genPdfXi fX pA xA α t = pA t * fX t := by simp [ht]
/-- `genPdfXi fX pA xA α` is Borel measurable whenever `fX` and `pA` are measurable. -/
lemma measurable_genPdfXi {fX pA : ℝ → ℝ} (hfX : Measurable fX) (hpA : Measurable pA) (xA α : ℝ) :
    Measurable (genPdfXi fX pA xA α) :=
  measurable_const.ite (measurableSet_singleton xA) (hpA.mul hfX)

/-- `genPdfXi fX pA xA α` is nonnegative when `0 ≤ α` and `0 ≤ pA t * fX t`. -/
lemma genPdfXi_nonneg {fX pA : ℝ → ℝ} (hfX₀ : ∀ t, 0 ≤ fX t) (hpA₀ : ∀ t, 0 ≤ pA t)
    {xA α : ℝ} (hα₀ : 0 ≤ α) (t : ℝ) : 0 ≤ genPdfXi fX pA xA α t := by
  rw [genPdfXi_apply]; split_ifs
  · exact hα₀
  · exact mul_nonneg (hpA₀ t) (hfX₀ t)

/-- `genPdfXi fX pA xA α` agrees `volume`-almost everywhere with `fun t ↦ pA t * fX t`. -/
lemma genPdfXi_ae_eq_volume (fX pA : ℝ → ℝ) (xA α : ℝ) :
    genPdfXi fX pA xA α =ᵐ[volume] fun t ↦ pA t * fX t := by
  refine measure_mono_null (t := {xA}) ?_ (Real.volume_singleton)
  intro t ht; simp only [genPdfXi_apply] at ht ⊢; by_contra hne; exact ht (ite_eq_right hne)

/-- `genPdfXi fX pA xA α` is integrable with respect to `volume + Measure.dirac xA`. -/
lemma integrable_genPdfXi (fX pA : ℝ → ℝ) (xA α : ℝ)
    (hint : Integrable (fun t ↦ pA t * fX t) volume) :
    Integrable (genPdfXi fX pA xA α) (volume + Measure.dirac xA) :=
  (hint.congr (genPdfXi_ae_eq_volume fX pA xA α).symm).add_measure (integrable_dirac (by simp))

section ContinuousDensityLaws

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ} {fX : ℝ → ℝ} {xA : ℝ} {pA : ℝ → ℝ} {ξ : Ω → ℝ}
  (hfX : Measurable fX) (hfX₀ : ∀ x, 0 ≤ fX x)
  (hμX : Measure.map X P = volume.withDensity (fun x ↦ ENNReal.ofReal (fX x)))
  (hpA : Measurable pA) (hpA₀ : ∀ x, 0 ≤ pA x) (hpA₁ : ∀ x, pA x ≤ 1)
include hfX hfX₀ hμX hpA hpA₀ hpA₁

/-- Base atom weight `1 - ∫ x, pA x ∂(Measure.map X P)` equals `1 - ∫ x, pA x * fX x`. -/
lemma alpha_eq_one_sub_integral_mul :
    1 - ∫ x, pA x ∂(Measure.map X P) = 1 - ∫ x, pA x * fX x ∧
      0 ≤ 1 - ∫ x, pA x * fX x ∧ 1 - ∫ x, pA x * fX x ≤ 1 := by
  have heq : ∫ x, pA x ∂(Measure.map X P) = ∫ x, pA x * fX x := by
    rw [hμX, TauCeti.Probability.integral_withDensity_ofReal hfX.aemeasurable (ae_of_all _ hfX₀)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
  have hb := alpha_mem_Icc_of_experimentStar (P := P) (X := X) hpA hpA₀ hpA₁
  rw [heq] at hb; exact ⟨by rw [heq], hb.1, hb.2⟩

private lemma cont_exp_aux :
    Integrable (fun t ↦ pA t * fX t) volume ∧
      (1 - ∫ x, pA x ∂(Measure.map X P) = 1 - ∫ x, pA x * fX x ∧
        0 ≤ 1 - ∫ x, pA x * fX x ∧ 1 - ∫ x, pA x * fX x ≤ 1) ∧
      IsFiniteMeasure (volume.withDensity (fun t ↦ ENNReal.ofReal (pA t * fX t))) ∧
      IsFiniteMeasure (ENNReal.ofReal (1 - ∫ x, pA x * fX x) • Measure.dirac xA) := by
  have hpf_int := integrable_mul_of_bdd_zero_one hpA hpA₀ hpA₁
    (TauCeti.Probability.integrable_of_eq_withDensity hμX hfX.aemeasurable (ae_of_all _ hfX₀))
  exact ⟨hpf_int, alpha_eq_one_sub_integral_mul hfX hfX₀ hμX hpA hpA₀ hpA₁,
    isFiniteMeasure_withDensity_ofReal hpf_int fun t ↦ mul_nonneg (hpA₀ t) (hfX₀ t),
    isFiniteMeasure_smul_ofReal_dirac _ xA⟩

variable (hξ : Measurable ξ)
  (hξ_law : ∀ {E : Set ℝ}, MeasurableSet E →
    P.real (ξ ⁻¹' E) = ∫ x, experimentFiberProb pA xA E x ∂(Measure.map X P))
include hξ hξ_law

/-- Continuous Dirac-mixture decomposition of `Measure.map ξ P`. -/
theorem map_xi_eq_volume_withDensity_add_dirac :
    Measure.map ξ P = volume.withDensity (fun t ↦ ENNReal.ofReal (pA t * fX t)) +
      ENNReal.ofReal (1 - ∫ x, pA x * fX x) • Measure.dirac xA := by
  obtain ⟨_, hα, _, _⟩ := cont_exp_aux (xA := xA) hfX hfX₀ hμX hpA hpA₀ hpA₁
  have hp_int : Integrable pA (Measure.map X P) := integrable_pA_of_bdd hpA hpA₀ hpA₁
  rw [map_xi_eq_withDensity_add_dirac hpA hpA₀ hpA₁ hξ hξ_law, hα.1]; congr 1
  have : IsFiniteMeasure ((Measure.map X P).withDensity (fun x ↦ ENNReal.ofReal (pA x))) :=
    isFiniteMeasure_withDensity_ofReal hp_int hpA₀
  refine measure_eq_of_real_eq fun E hE ↦ ?_
  rw [TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ hpA₀) hE hpA.aemeasurable,
    TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ fun t ↦ mul_nonneg (hpA₀ t) (hfX₀ t)) hE (hpA.mul hfX).aemeasurable,
    hμX, setIntegral_withDensity_ofReal hfX hfX₀ hE]
  exact setIntegral_congr_ae hE (ae_of_all _ fun x _ ↦ mul_comm _ _)

/-- `Measure.map ξ P` is absolutely continuous with respect to `volume + ofReal α • δ_{xA}`. -/
theorem map_xi_absolutelyContinuous_volume_add_smul_dirac :
    Measure.map ξ P ≪ volume + ENNReal.ofReal (1 - ∫ x, pA x * fX x) • Measure.dirac xA := by
  rw [map_xi_eq_volume_withDensity_add_dirac hfX hfX₀ hμX hpA hpA₀ hpA₁ hξ hξ_law]
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_; rw [add_apply, add_eq_zero] at hs ⊢
  exact ⟨withDensity_absolutelyContinuous _ _ hs.1, by simp [hs.2]⟩

/-- `Measure.map ξ P` is absolutely continuous with respect to `volume + Measure.dirac xA`. -/
theorem map_xi_absolutelyContinuous_volume_add_dirac :
    Measure.map ξ P ≪ volume + Measure.dirac xA := by
  rw [map_xi_eq_volume_withDensity_add_dirac hfX hfX₀ hμX hpA hpA₀ hpA₁ hξ hξ_law]
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_; rw [add_apply, add_eq_zero] at hs ⊢
  exact ⟨withDensity_absolutelyContinuous _ _ hs.1, by simp [smul_apply, hs.2]⟩

/-- Radon–Nikodym `withDensity` presentation of `Measure.map ξ P` via `genPdfXi fX pA xA α`. -/
theorem map_xi_eq_withDensity_genPdfXi :
    Measure.map ξ P = (volume + Measure.dirac xA).withDensity
      (fun t ↦ ENNReal.ofReal (genPdfXi fX pA xA (1 - ∫ x, pA x * fX x) t)) := by
  classical
  rw [map_xi_eq_volume_withDensity_add_dirac hfX hfX₀ hμX hpA hpA₀ hpA₁ hξ hξ_law,
    withDensity_add_measure]; congr 1
  · refine withDensity_congr_ae ?_
    filter_upwards [genPdfXi_ae_eq_volume fX pA xA _] with t ht; rw [ht]
  · ext E hE; rw [withDensity_apply _ hE, setLIntegral_dirac _ E, smul_apply,
      Measure.dirac_apply' xA hE]; by_cases hxA : xA ∈ E <;> simp [hxA]

/-- Integral representation of `P.real (ξ ⁻¹' E)` against `volume + Measure.dirac xA`. -/
theorem probReal_xi_preimage_eq_setIntegral_genPdfXi {E : Set ℝ} (hE : MeasurableSet E) :
    P.real (ξ ⁻¹' E) =
      ∫ t in E, genPdfXi fX pA xA (1 - ∫ x, pA x * fX x) t ∂(volume + Measure.dirac xA) := by
  obtain ⟨_, hα, _, _⟩ := cont_exp_aux (xA := xA) hfX hfX₀ hμX hpA hpA₀ hpA₁
  rw [← map_measureReal_apply hξ hE,
    map_xi_eq_withDensity_genPdfXi hfX hfX₀ hμX hpA hpA₀ hpA₁ hξ hξ_law,
    TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ (genPdfXi_nonneg hfX₀ hpA₀ hα.2.1)) hE
      (measurable_genPdfXi hfX hpA xA _).aemeasurable]

/-- Cumulative distribution function of `Measure.map ξ P` in terms of `heaviside`. -/
theorem cdf_map_xi_eq_integral_add_heaviside (t : ℝ) :
    cdf (Measure.map ξ P) t =
      (∫ x in Set.Iic t, pA x * fX x) + (1 - ∫ x, pA x * fX x) * heaviside xA t := by
  obtain ⟨_, hα, _, _⟩ := cont_exp_aux (xA := xA) hfX hfX₀ hμX hpA hpA₀ hpA₁
  rw [cdf_eq_real, map_xi_eq_volume_withDensity_add_dirac hfX hfX₀ hμX hpA hpA₀ hpA₁ hξ hξ_law,
    measureReal_add_apply, TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ fun x ↦ mul_nonneg (hpA₀ x) (hfX₀ x)) measurableSet_Iic
      (hpA.mul hfX).aemeasurable,
    measureReal_smul_ofReal_apply hα.2.1, dirac_real_Iic_eq_heaviside]

omit [IsProbabilityMeasure P] hfX hfX₀ hμX hpA hpA₀ hpA₁ hξ hξ_law in
private lemma setIntegral_Iic_eq_const_add_intervalIntegral {h : ℝ → ℝ}
    (hh : Integrable h volume) (s : ℝ) :
    ∫ x in Set.Iic s, h x = (∫ x in Set.Iic 0, h x) + ∫ x in (0 : ℝ)..s, h x := by
  by_cases hs : 0 ≤ s
  · rw [← Set.Iic_union_Ioc_eq_Iic hs, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl)
      measurableSet_Ioc hh.integrableOn hh.integrableOn, intervalIntegral.integral_of_le hs]
  · have hs' : s ≤ 0 := le_of_not_ge hs
    have heq : ∫ x in Set.Iic 0, h x = (∫ x in Set.Iic s, h x) + ∫ x in s..0, h x := by
      rw [← Set.Iic_union_Ioc_eq_Iic hs', setIntegral_union (Set.Iic_disjoint_Ioc le_rfl)
        measurableSet_Ioc hh.integrableOn hh.integrableOn, intervalIntegral.integral_of_le hs']
    rw [intervalIntegral.integral_symm]; linarith

/-- Derivative of `cdf (Measure.map ξ P)` at `t ≠ xA` where `pA` and `fX` are continuous. -/
theorem hasDerivAt_cdf_map_xi_of_ne_base {t : ℝ} (ht : t ≠ xA) (hpA_cont : ContinuousAt pA t)
    (hfX_cont : ContinuousAt fX t) : HasDerivAt (cdf (Measure.map ξ P)) (pA t * fX t) t := by
  obtain ⟨hpf_int, _, _, _⟩ := cont_exp_aux (xA := xA) hfX hfX₀ hμX hpA hpA₀ hpA₁
  rw [(by ext s; rw [cdf_map_xi_eq_integral_add_heaviside hfX hfX₀ hμX hpA hpA₀ hpA₁ hξ hξ_law s,
      setIntegral_Iic_eq_const_add_intervalIntegral hpf_int s] :
    (cdf (Measure.map ξ P) : ℝ → ℝ) = fun s ↦ ((∫ x in Set.Iic 0, pA x * fX x) +
      ∫ x in (0 : ℝ)..s, pA x * fX x) + (1 - ∫ x, pA x * fX x) * heaviside xA s)]
  have hd1 : HasDerivAt (fun s ↦ (∫ x in Set.Iic 0, pA x * fX x) +
      ∫ x in (0 : ℝ)..s, pA x * fX x) (pA t * fX t) t :=
    (intervalIntegral.integral_hasDerivAt_right hpf_int.intervalIntegrable
      hpf_int.aestronglyMeasurable.stronglyMeasurableAtFilter
      (hpA_cont.mul hfX_cont)).const_add _
  have hd2 : HasDerivAt (fun s ↦ (1 - ∫ x, pA x * fX x) * heaviside xA s) 0 t := by
    have h0 := (hasDerivAt_heaviside ht).const_mul (1 - ∫ x, pA x * fX x); rwa [mul_zero] at h0
  have hd := hd1.add hd2; rwa [add_zero] at hd

/-- Continuous expectation formula for $\xi_{X,A}$ when $X$ has Lebesgue density `fX`. -/
theorem integral_xi_eq_add_integral_mul_density
    (hxfX_int : Integrable (fun x : ℝ ↦ x * fX x) volume) :
    ∫ ω, ξ ω ∂P = xA + ∫ x, (x - xA) * pA x * fX x := by
  have hX_int : Integrable (fun x : ℝ ↦ x) (Measure.map X P) := by
    rw [hμX, TauCeti.Probability.integrable_withDensity_ofReal_iff hfX.aemeasurable
      (ae_of_all _ hfX₀)]; simpa [smul_eq_mul, mul_comm] using hxfX_int
  rw [integral_xi_eq_add_integral hpA hpA₀ hpA₁ hξ hξ_law hX_int, hμX,
    TauCeti.Probability.integral_withDensity_ofReal hfX.aemeasurable (ae_of_all _ hfX₀)]
  congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [smul_eq_mul]; ring)

/-- Theorem `\label{theoremcont}` under the paper's global continuity hypotheses
(`Continuous fX` and `Continuous pA`): generalized PDF, cumulative distribution function via
`heaviside`, and off-base derivative `pA t * fX t`. -/
theorem theoremCont_of_continuous (hfX_cont : Continuous fX) (hpA_cont : Continuous pA) :
    (Measure.map ξ P = (volume + Measure.dirac xA).withDensity
      (fun t ↦ ENNReal.ofReal (genPdfXi fX pA xA (1 - ∫ x, pA x * fX x) t))) ∧
    (∀ t : ℝ, cdf (Measure.map ξ P) t =
      (∫ x in Set.Iic t, pA x * fX x) + (1 - ∫ x, pA x * fX x) * heaviside xA t) ∧
    (∀ {t : ℝ}, t ≠ xA → HasDerivAt (cdf (Measure.map ξ P)) (pA t * fX t) t) :=
  ⟨map_xi_eq_withDensity_genPdfXi hfX hfX₀ hμX hpA hpA₀ hpA₁ hξ hξ_law,
    cdf_map_xi_eq_integral_add_heaviside hfX hfX₀ hμX hpA hpA₀ hpA₁ hξ hξ_law,
    fun ht ↦ hasDerivAt_cdf_map_xi_of_ne_base hfX hfX₀ hμX hpA hpA₀ hpA₁ hξ hξ_law ht
      hpA_cont.continuousAt hfX_cont.continuousAt⟩

omit [IsProbabilityMeasure P] hfX hfX₀ hμX hpA hpA₀ hpA₁ hξ hξ_law in
/-- Canonical `contExpMeasure μX pA` realization of Theorem `\label{theoremcont}`: when
`μX = volume.withDensity (fun x ↦ ENNReal.ofReal (fX x))` is a probability measure,
`Measure.map (contXi xA) (contExpMeasure μX pA)` has generalized density `genPdfXi`. -/
theorem contExpMeasure_genPdfXi (μX : Measure ℝ) [IsProbabilityMeasure μX]
    (hfX : Measurable fX) (hfX₀ : ∀ x, 0 ≤ fX x)
    (hμX : μX = volume.withDensity (fun x ↦ ENNReal.ofReal (fX x)))
    (hpA : Measurable pA) (hpA₀ : ∀ x, 0 ≤ pA x) (hpA₁ : ∀ x, pA x ≤ 1) :
    Measure.map (contXi xA) (contExpMeasure μX pA) = (volume + Measure.dirac xA).withDensity
      (fun t ↦ ENNReal.ofReal (genPdfXi fX pA xA (1 - ∫ x, pA x * fX x) t)) := by
  have : IsProbabilityMeasure (contExpMeasure μX pA) :=
    isProbabilityMeasure_contExpMeasure μX hpA hpA₀ hpA₁
  have hmap := map_contX_contExpMeasure μX hpA hpA₀ hpA₁
  exact map_xi_eq_withDensity_genPdfXi hfX hfX₀ (hmap.trans hμX) hpA hpA₀ hpA₁
    (measurable_contXi xA) (fun hE ↦ by
      rw [hmap]; exact contExpMeasure_contXi_kernel_law μX hpA hpA₀ hpA₁ xA hE)

omit [IsProbabilityMeasure P] hfX hfX₀ hμX hpA hpA₀ hpA₁ hξ hξ_law in
/-- Off-base derivative of the CDF of `Measure.map (contXi xA) (contExpMeasure μX pA)` at
`t ≠ xA` where `pA` and `fX` are continuous. -/
theorem hasDerivAt_cdf_map_contXi_of_ne_base (μX : Measure ℝ) [IsProbabilityMeasure μX]
    (hfX : Measurable fX) (hfX₀ : ∀ x, 0 ≤ fX x)
    (hμX : μX = volume.withDensity (fun x ↦ ENNReal.ofReal (fX x)))
    (hpA : Measurable pA) (hpA₀ : ∀ x, 0 ≤ pA x) (hpA₁ : ∀ x, pA x ≤ 1)
    {t : ℝ} (ht : t ≠ xA) (hpA_cont : ContinuousAt pA t) (hfX_cont : ContinuousAt fX t) :
    HasDerivAt (cdf (Measure.map (contXi xA) (contExpMeasure μX pA))) (pA t * fX t) t := by
  have : IsProbabilityMeasure (contExpMeasure μX pA) :=
    isProbabilityMeasure_contExpMeasure μX hpA hpA₀ hpA₁
  have hmap := map_contX_contExpMeasure μX hpA hpA₀ hpA₁
  exact hasDerivAt_cdf_map_xi_of_ne_base hfX hfX₀ (hmap.trans hμX) hpA hpA₀ hpA₁
    (measurable_contXi xA) (fun hE ↦ by
      rw [hmap]; exact contExpMeasure_contXi_kernel_law μX hpA hpA₀ hpA₁ xA hE)
    ht hpA_cont hfX_cont

end ContinuousDensityLaws

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ} {fX : ℝ → ℝ} {xA : ℝ} {pA : ℝ → ℝ} {ξ : Ω → ℝ}

/-- Conditional piecewise law of $\xi_{X,A}$ given an event $E$ with `0 < P.real E`. -/
theorem condProb_xi_preimage_piecewise {E : Set Ω} (hE_pos : 0 < P.real E)
    {pA_E : ℝ → ℝ} (hpA : Measurable pA_E) (hpA₀ : ∀ x, 0 ≤ pA_E x) (hpA₁ : ∀ x, pA_E x ≤ 1)
    (hξ_law : ∀ {E' : Set ℝ}, MeasurableSet E' →
      (P[|E]).real (ξ ⁻¹' E') = ∫ x, experimentFiberProb pA_E xA E' x ∂(Measure.map X (P[|E])))
    {E' : Set ℝ} (hE' : MeasurableSet E') :
    (P[|E]).real (ξ ⁻¹' E') = @ite ℝ (xA ∈ E') (Classical.propDecidable _)
      (1 - ∫ x in E'ᶜ, pA_E x ∂(Measure.map X (P[|E])))
      (∫ x in E', pA_E x ∂(Measure.map X (P[|E]))) := by
  have : IsProbabilityMeasure (P[|E]) := cond_isProbabilityMeasure_of_real_pos hE_pos
  exact probReal_xi_preimage_piecewise hpA hpA₀ hpA₁ hξ_law hE'

/-- Conditional expectation of $\xi_{X,A}$ given an event $E$ with `0 < P.real E`. -/
theorem condExp_xi_eq_add_integral {E : Set Ω} (hE_pos : 0 < P.real E)
    {pA_E : ℝ → ℝ} (hpA : Measurable pA_E) (hpA₀ : ∀ x, 0 ≤ pA_E x) (hpA₁ : ∀ x, pA_E x ≤ 1)
    (hξ : Measurable ξ)
    (hξ_law : ∀ {E' : Set ℝ}, MeasurableSet E' →
      (P[|E]).real (ξ ⁻¹' E') = ∫ x, experimentFiberProb pA_E xA E' x ∂(Measure.map X (P[|E])))
    (hX_int : Integrable (fun x : ℝ ↦ x) (Measure.map X (P[|E]))) :
    ∫ ω, ξ ω ∂(P[|E]) = xA + ∫ x, (x - xA) * pA_E x ∂(Measure.map X (P[|E])) := by
  have : IsProbabilityMeasure (P[|E]) := cond_isProbabilityMeasure_of_real_pos hE_pos
  exact integral_xi_eq_add_integral hpA hpA₀ hpA₁ hξ hξ_law hX_int

/-- Conditional generalized PDF presentation of `Measure.map ξ (P[|E])`. -/
theorem map_xi_cond_eq_withDensity_genPdfXi {E : Set Ω} (hE_pos : 0 < P.real E)
    {fX_E : ℝ → ℝ} (hfX_E : Measurable fX_E) (hfX_E₀ : ∀ x, 0 ≤ fX_E x)
    (hμX_E : Measure.map X (P[|E]) = volume.withDensity (fun x ↦ ENNReal.ofReal (fX_E x)))
    {pA_E : ℝ → ℝ} (hpA : Measurable pA_E) (hpA₀ : ∀ x, 0 ≤ pA_E x)
    (hpA₁ : ∀ x, pA_E x ≤ 1) (hξ : Measurable ξ)
    (hξ_law : ∀ {E' : Set ℝ}, MeasurableSet E' →
      (P[|E]).real (ξ ⁻¹' E') = ∫ x, experimentFiberProb pA_E xA E' x ∂(Measure.map X (P[|E]))) :
    Measure.map ξ (P[|E]) = (volume + Measure.dirac xA).withDensity
      (fun t ↦ ENNReal.ofReal (genPdfXi fX_E pA_E xA (1 - ∫ x, pA_E x * fX_E x) t)) := by
  have : IsProbabilityMeasure (P[|E]) := cond_isProbabilityMeasure_of_real_pos hE_pos
  exact map_xi_eq_withDensity_genPdfXi hfX_E hfX_E₀ hμX_E hpA hpA₀ hpA₁ hξ hξ_law

/-- Conditional cumulative distribution function of `Measure.map ξ (P[|E])` in terms of
`heaviside`. -/
theorem cdf_map_xi_cond_eq_integral_add_heaviside {E : Set Ω} (hE_pos : 0 < P.real E)
    {fX_E : ℝ → ℝ} (hfX_E : Measurable fX_E) (hfX_E₀ : ∀ x, 0 ≤ fX_E x)
    (hμX_E : Measure.map X (P[|E]) = volume.withDensity (fun x ↦ ENNReal.ofReal (fX_E x)))
    {pA_E : ℝ → ℝ} (hpA : Measurable pA_E) (hpA₀ : ∀ x, 0 ≤ pA_E x)
    (hpA₁ : ∀ x, pA_E x ≤ 1) (hξ : Measurable ξ)
    (hξ_law : ∀ {E' : Set ℝ}, MeasurableSet E' →
      (P[|E]).real (ξ ⁻¹' E') = ∫ x, experimentFiberProb pA_E xA E' x ∂(Measure.map X (P[|E])))
    (t : ℝ) :
    cdf (Measure.map ξ (P[|E])) t =
      (∫ x in Set.Iic t, pA_E x * fX_E x) + (1 - ∫ x, pA_E x * fX_E x) * heaviside xA t := by
  have : IsProbabilityMeasure (P[|E]) := cond_isProbabilityMeasure_of_real_pos hE_pos
  exact cdf_map_xi_eq_integral_add_heaviside hfX_E hfX_E₀ hμX_E hpA hpA₀ hpA₁ hξ hξ_law t

/-- Derivative of `cdf (Measure.map ξ (P[|E]))` at `t ≠ xA` where `pA_E` and `fX_E` are
continuous. -/
theorem hasDerivAt_cdf_map_xi_cond_of_ne_base {E : Set Ω} (hE_pos : 0 < P.real E)
    {fX_E : ℝ → ℝ} (hfX_E : Measurable fX_E) (hfX_E₀ : ∀ x, 0 ≤ fX_E x)
    (hμX_E : Measure.map X (P[|E]) = volume.withDensity (fun x ↦ ENNReal.ofReal (fX_E x)))
    {pA_E : ℝ → ℝ} (hpA : Measurable pA_E) (hpA₀ : ∀ x, 0 ≤ pA_E x)
    (hpA₁ : ∀ x, pA_E x ≤ 1) (hξ : Measurable ξ)
    (hξ_law : ∀ {E' : Set ℝ}, MeasurableSet E' →
      (P[|E]).real (ξ ⁻¹' E') = ∫ x, experimentFiberProb pA_E xA E' x ∂(Measure.map X (P[|E])))
    {t : ℝ} (ht : t ≠ xA) (hpA_cont : ContinuousAt pA_E t) (hfX_cont : ContinuousAt fX_E t) :
    HasDerivAt (cdf (Measure.map ξ (P[|E]))) (pA_E t * fX_E t) t := by
  have : IsProbabilityMeasure (P[|E]) := cond_isProbabilityMeasure_of_real_pos hE_pos
  exact hasDerivAt_cdf_map_xi_of_ne_base hfX_E hfX_E₀ hμX_E hpA hpA₀ hpA₁ hξ hξ_law ht
    hpA_cont hfX_cont

/-- Specialization of the conditional generalized PDF under conditional independence
(Corollary 10.4): when `xiElem t xA (E_sel t)` and `X` are conditionally independent under
`P[|E]` for every `t` and the regular conditional probabilities `κ_sel t` and conditional density
`fX_E` are continuous `volume`-almost everywhere, `Measure.map ξ (P[|E])` has generalized PDF
`genPdfXi fX_E (fun t ↦ (P[|E]).real (E_sel t)) xA αE`. -/
theorem map_xi_cond_genPdf_of_indep (hX : Measurable X) {E : Set Ω} (hE_pos : 0 < P.real E)
    {fX_E : ℝ → ℝ} (hfX_E : Measurable fX_E) (hfX_E₀ : ∀ x, 0 ≤ fX_E x)
    (hfX_E_cont : ∀ᵐ t ∂volume, ContinuousAt fX_E t)
    (hμX_E : Measure.map X (P[|E]) = volume.withDensity (fun x ↦ ENNReal.ofReal (fX_E x)))
    {E_sel : ℝ → Set Ω} {κ_sel : ℝ → ℝ → ℝ} (hκ_meas : Measurable (Function.uncurry κ_sel))
    (hκ₀ : ∀ t x, 0 ≤ κ_sel t x) (hκ₁ : ∀ t x, κ_sel t x ≤ 1)
    (hκ_cont : ∀ᵐ t ∂volume, ContinuousAt (κ_sel t) t)
    (hκ_rcp : ∀ t ≠ xA, ∀ {B : Set ℝ}, MeasurableSet B →
      (P[|E]).real (E_sel t ∩ X ⁻¹' B) = ∫ x in B, κ_sel t x ∂(Measure.map X (P[|E])))
    (hindep : ∀ t, IndepFun (xiElem t xA (E_sel t)) X (P[|E])) (hξ : Measurable ξ)
    (hξ_law : ∀ {E' : Set ℝ}, MeasurableSet E' →
      (P[|E]).real (ξ ⁻¹' E') =
        ∫ x, experimentFiberProb (fun t ↦ κ_sel t t) xA E' x ∂(Measure.map X (P[|E]))) :
    Measure.map ξ (P[|E]) = (volume + Measure.dirac xA).withDensity
      (fun t ↦ ENNReal.ofReal (genPdfXi fX_E (fun s ↦ (P[|E]).real (E_sel s)) xA
        (1 - ∫ x, (P[|E]).real (E_sel x) * fX_E x) t)) := by
  have : IsProbabilityMeasure (P[|E]) := cond_isProbabilityMeasure_of_real_pos hE_pos
  have hfX_int : Integrable fX_E volume :=
    TauCeti.Probability.integrable_of_eq_withDensity hμX_E hfX_E.aemeasurable (ae_of_all _ hfX_E₀)
  have hdiag_meas : Measurable (fun t ↦ κ_sel t t) :=
    hκ_meas.comp (measurable_id.prodMk measurable_id)
  have hae_ne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ xA := by
    rw [ae_iff]; simp only [not_ne_iff, Set.ofPred_eq_eq_singleton]
    exact Real.volume_singleton (a := xA)
  have hae_prod : (fun t ↦ κ_sel t t * fX_E t) =ᵐ[volume]
      fun t ↦ (P[|E]).real (E_sel t) * fX_E t := by
    filter_upwards [hfX_E_cont, hκ_cont, hae_ne] with t hft hκt ht
    have hκt_meas : Measurable (κ_sel t) := hκ_meas.of_uncurry_left
    have hball_eq : ∀ ε : ℝ, ∫ x in Set.Icc (t - ε) (t + ε), κ_sel t x * fX_E x =
        ∫ x in Set.Icc (t - ε) (t + ε), (P[|E]).real (E_sel t) * fX_E x := fun ε ↦ by
      have hB : MeasurableSet (Set.Icc (t - ε) (t + ε)) := measurableSet_Icc
      have hL : (P[|E]).real (E_sel t ∩ X ⁻¹' Set.Icc (t - ε) (t + ε)) =
          ∫ x in Set.Icc (t - ε) (t + ε), κ_sel t x * fX_E x := by
        rw [hκ_rcp t ht hB, hμX_E, setIntegral_withDensity_ofReal hfX_E hfX_E₀ hB]
        exact setIntegral_congr_ae hB (ae_of_all _ fun x _ ↦ mul_comm _ _)
      have hR : (P[|E]).real (E_sel t ∩ X ⁻¹' Set.Icc (t - ε) (t + ε)) =
          ∫ x in Set.Icc (t - ε) (t + ε), (P[|E]).real (E_sel t) * fX_E x := by
        have hind := indepFun_iff_measure_inter_preimage_eq_mul.mp (hindep t) {t}
          (Set.Icc (t - ε) (t + ε)) (measurableSet_singleton t) hB
        rw [xiElem_preimage_eq_of_ne_base ht (E_sel t)] at hind
        have hreal := congrArg ENNReal.toReal hind
        rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def,
          ← map_measureReal_apply hX hB, hμX_E,
          TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ hfX_E₀) hB
            hfX_E.aemeasurable, ← integral_const_mul] at hreal
        exact hreal
      exact hL.symm.trans hR
    have hlim1 := tendsto_ball_integral_div
      (integrable_mul_of_bdd_zero_one hκt_meas (hκ₀ t) (hκ₁ t) hfX_int) (hκt.mul hft)
    have hlim2 := tendsto_ball_integral_div (hfX_int.const_mul ((P[|E]).real (E_sel t)))
      (continuousAt_const.mul hft)
    exact tendsto_nhds_unique hlim1 (hlim2.congr fun ε ↦ by rw [← hball_eq ε])
  have hα_eq : 1 - ∫ x, κ_sel x x * fX_E x = 1 - ∫ x, (P[|E]).real (E_sel x) * fX_E x := by
    rw [integral_congr_ae hae_prod]
  rw [map_xi_cond_eq_withDensity_genPdfXi hE_pos hfX_E hfX_E₀ hμX_E hdiag_meas
    (fun t ↦ hκ₀ t t) (fun t ↦ hκ₁ t t) hξ hξ_law, withDensity_add_measure,
    withDensity_add_measure]
  congr 1
  · refine withDensity_congr_ae ?_
    filter_upwards [genPdfXi_ae_eq_volume fX_E (fun s ↦ κ_sel s s) xA _,
      genPdfXi_ae_eq_volume fX_E (fun s ↦ (P[|E]).real (E_sel s)) xA _, hae_prod]
      with t ht1 ht2 hp
    rw [ht1, ht2, hp]
  · classical
    ext S hS
    rw [withDensity_apply _ hS, withDensity_apply _ hS, setLIntegral_dirac _ S,
      setLIntegral_dirac _ S]
    by_cases hxA : xA ∈ S <;> simp [hxA, hα_eq]

/-- Bayes' rule conditional density of `X` given `¬(X is B)` (equivalently `ξ_{X,B} = x_B`). -/
def condDensityGivenNotB (fX pB : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 - pB t) * fX t / (1 - ∫ u, pB u * fX u)
/-- Definitional unfolding of `condDensityGivenNotB`. -/
lemma condDensityGivenNotB_def (fX pB : ℝ → ℝ) (t : ℝ) :
    condDensityGivenNotB fX pB t = (1 - pB t) * fX t / (1 - ∫ u, pB u * fX u) := rfl
/-- Pointwise evaluation of `condDensityGivenNotB`. -/
@[simp, grind =] lemma condDensityGivenNotB_apply (fX pB : ℝ → ℝ) (t : ℝ) :
    condDensityGivenNotB fX pB t = (1 - pB t) * fX t / (1 - ∫ u, pB u * fX u) := rfl
/-- `condDensityGivenNotB fX pB` is Borel measurable when `fX` and `pB` are measurable. -/
lemma measurable_condDensityGivenNotB {fX pB : ℝ → ℝ} (hfX : Measurable fX) (hpB : Measurable pB) :
    Measurable (condDensityGivenNotB fX pB) := ((measurable_const.sub hpB).mul hfX).div_const _

/-- `condDensityGivenNotB fX pB` is nonnegative when `0 ≤ fX t`, `pB t ≤ 1`, and
`∫ u, pB u * fX u < 1`. -/
lemma condDensityGivenNotB_nonneg {fX pB : ℝ → ℝ} (hfX₀ : ∀ t, 0 ≤ fX t) (hpB₁ : ∀ t, pB t ≤ 1)
    (hdenom : ∫ u, pB u * fX u < 1) (t : ℝ) : 0 ≤ condDensityGivenNotB fX pB t :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr (hpB₁ t)) (hfX₀ t)) (sub_pos.mpr hdenom).le

private lemma integrable_condDensityGivenNotB {fX pB : ℝ → ℝ} (hfX_int : Integrable fX volume)
    (hpB : Measurable pB) (hpB₀ : ∀ x, 0 ≤ pB x) (hpB₁ : ∀ x, pB x ≤ 1) :
    Integrable (condDensityGivenNotB fX pB) volume := by
  rw [(by ext t; rw [condDensityGivenNotB_def, div_eq_mul_inv] :
    condDensityGivenNotB fX pB = fun t ↦ ((1 - pB t) * fX t) * (1 - ∫ u, pB u * fX u)⁻¹)]
  exact (integrable_mul_of_bdd_zero_one (measurable_const.sub hpB)
    (fun u ↦ sub_nonneg.mpr (hpB₁ u))
    (fun u ↦ by change 1 - pB u ≤ 1; linarith [hpB₀ u]) hfX_int).mul_const _

private lemma cond_xi_base_prob_aux {pB : ℝ → ℝ} (hX : Measurable X)
    (hfX : Measurable fX) (hfX₀ : ∀ x, 0 ≤ fX x)
    (hμX : Measure.map X P = volume.withDensity (fun x ↦ ENNReal.ofReal (fX x)))
    (hpB : Measurable pB) (hpB₀ : ∀ x, 0 ≤ pB x) (hpB₁ : ∀ x, pB x ≤ 1)
    {E : Set Ω}
    (hjoint : ∀ {S' : Set ℝ}, MeasurableSet S' →
      P.real (E ∩ X ⁻¹' S') = ∫ u in S', (1 - pB u) * fX u) :
    Integrable fX volume ∧ ∫ u, fX u = 1 ∧ P.real E = 1 - ∫ u, pB u * fX u := by
  have hfX_int : Integrable fX volume :=
    TauCeti.Probability.integrable_of_eq_withDensity hμX hfX.aemeasurable (ae_of_all _ hfX₀)
  have hfX_one : ∫ u, fX u = 1 := by
    have h1 : (Measure.map X P).real Set.univ = 1 := by
      rw [map_measureReal_apply hX MeasurableSet.univ, Set.preimage_univ, probReal_univ]
    rwa [hμX, TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ hfX₀)
      MeasurableSet.univ hfX.aemeasurable, setIntegral_univ] at h1
  have hE_prob : P.real E = 1 - ∫ u, pB u * fX u := by
    have hu := hjoint MeasurableSet.univ
    rw [Set.preimage_univ, Set.inter_univ, setIntegral_univ] at hu
    have hsub : (fun u ↦ (1 - pB u) * fX u) = fun u ↦ fX u - pB u * fX u := by ext u; ring
    rw [hu, hsub, integral_sub hfX_int (integrable_mul_of_bdd_zero_one hpB hpB₀ hpB₁ hfX_int),
      hfX_one]
  exact ⟨hfX_int, hfX_one, hE_prob⟩

/-- Bayes' rule identification of the conditional law of `X` given `E = ξB ⁻¹' {xB}`. -/
theorem map_X_cond_xi_base_eq_withDensity (hX : Measurable X) (hfX : Measurable fX)
    (hfX₀ : ∀ x, 0 ≤ fX x)
    (hμX : Measure.map X P = volume.withDensity (fun x ↦ ENNReal.ofReal (fX x)))
    {xB : ℝ} {pB : ℝ → ℝ} (hpB : Measurable pB) (hpB₀ : ∀ x, 0 ≤ pB x) (hpB₁ : ∀ x, pB x ≤ 1)
    {ξB : Ω → ℝ} (hE_pos : 0 < P.real (ξB ⁻¹' {xB}))
    (hjoint : ∀ {S' : Set ℝ}, MeasurableSet S' →
      P.real (ξB ⁻¹' {xB} ∩ X ⁻¹' S') = ∫ u in S', (1 - pB u) * fX u) :
    Measure.map X (P[|ξB ⁻¹' {xB}]) =
      volume.withDensity (fun t ↦ ENNReal.ofReal (condDensityGivenNotB fX pB t)) := by
  have : IsProbabilityMeasure (P[|ξB ⁻¹' {xB}]) := cond_isProbabilityMeasure_of_real_pos hE_pos
  obtain ⟨hfX_int, _, hE_prob⟩ :=
    cond_xi_base_prob_aux hX hfX hfX₀ hμX hpB hpB₀ hpB₁ hjoint
  have hcond_int := integrable_condDensityGivenNotB hfX_int hpB hpB₀ hpB₁
  have : IsFiniteMeasure
      (volume.withDensity (fun t ↦ ENNReal.ofReal (condDensityGivenNotB fX pB t))) :=
    isFiniteMeasure_withDensity_ofReal hcond_int
      (condDensityGivenNotB_nonneg hfX₀ hpB₁ (by linarith))
  refine measure_eq_of_real_eq fun S' hS' ↦ ?_
  rw [map_measureReal_apply hX hS', TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ (condDensityGivenNotB_nonneg hfX₀ hpB₁ (by linarith))) hS'
      (measurable_condDensityGivenNotB hfX hpB).aemeasurable, measureReal_def,
    cond_apply' (hX hS'), ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, hjoint hS', hE_prob, inv_mul_eq_div]
  simp_rw [condDensityGivenNotB_def]
  exact (integral_div (1 - ∫ u, pB u * fX u) (fun u ↦ (1 - pB u) * fX u)).symm

/-- Conditional generalized PDF of `ξA` given `E = xiRV X xB E_B ⁻¹' {xB}` (Corollary 10.5):
conditioning on `xiRV X xB E_B = xB` updates the density of `X` via `condDensityGivenNotB` and
the fiber selection probability to `fun t ↦ (P[|(E_B t)ᶜ]).real (E_A t)`
($\mathbb{P}(t \text{ is } A \mid \neg(t \text{ is } B))$). -/
theorem map_xi_cond_xi_base_eq_withDensity (hX : Measurable X) (hfX : Measurable fX)
    (hfX₀ : ∀ x, 0 ≤ fX x)
    (hμX : Measure.map X P = volume.withDensity (fun x ↦ ENNReal.ofReal (fX x)))
    {xB : ℝ} {E_A E_B : ℝ → Set Ω}
    (hpB : Measurable (fun t ↦ P.real (E_B t)))
    (hpA : Measurable (fun t ↦ (P[|(E_B t)ᶜ]).real (E_A t)))
    {ξA : Ω → ℝ} (hξA : Measurable ξA)
    (hE_pos : 0 < P.real (xiRV X xB E_B ⁻¹' {xB}))
    (hjoint : ∀ {S' : Set ℝ}, MeasurableSet S' →
      P.real (xiRV X xB E_B ⁻¹' {xB} ∩ X ⁻¹' S') =
        ∫ u in S', (1 - P.real (E_B u)) * fX u)
    (hξA_law : ∀ {E' : Set ℝ}, MeasurableSet E' →
      (P[|xiRV X xB E_B ⁻¹' {xB}]).real (ξA ⁻¹' E') =
        ∫ x, experimentFiberProb (fun t ↦ (P[|(E_B t)ᶜ]).real (E_A t)) xA E' x
          ∂(Measure.map X (P[|xiRV X xB E_B ⁻¹' {xB}]))) :
    Measure.map ξA (P[|xiRV X xB E_B ⁻¹' {xB}]) = (volume + Measure.dirac xA).withDensity
      (fun t ↦ ENNReal.ofReal
        (genPdfXi (condDensityGivenNotB fX (fun u ↦ P.real (E_B u)))
          (fun u ↦ (P[|(E_B u)ᶜ]).real (E_A u)) xA
          (1 - ∫ x, (P[|(E_B x)ᶜ]).real (E_A x) *
            condDensityGivenNotB fX (fun u ↦ P.real (E_B u)) x) t)) := by
  have hpB₀ : ∀ u, 0 ≤ P.real (E_B u) := fun _ ↦ measureReal_nonneg
  have hpB₁ : ∀ u, P.real (E_B u) ≤ 1 := fun _ ↦ measureReal_le_one
  have hpA₀ : ∀ u, 0 ≤ (P[|(E_B u)ᶜ]).real (E_A u) := fun _ ↦ measureReal_nonneg
  have hpA₁ : ∀ u, (P[|(E_B u)ᶜ]).real (E_A u) ≤ 1 := fun u ↦ cond_real_le_one P (E_B u)ᶜ (E_A u)
  obtain ⟨_, _, hE_prob⟩ := cond_xi_base_prob_aux hX hfX hfX₀ hμX hpB hpB₀ hpB₁ hjoint
  exact map_xi_cond_eq_withDensity_genPdfXi hE_pos (measurable_condDensityGivenNotB hfX hpB)
    (condDensityGivenNotB_nonneg hfX₀ hpB₁ (by linarith))
    (map_X_cond_xi_base_eq_withDensity hX hfX hfX₀ hμX hpB hpB₀ hpB₁ hE_pos hjoint)
    hpA hpA₀ hpA₁ hξA hξA_law

/-- Corollary 10.5 derived from Theorem `\ref{cond}`'s regular conditional probability `κ_sel`:
if under `E = xiRV X xB E_B ⁻¹' {xB}`, `κ_sel t` is a regular conditional probability for `E_A t`
given `X` matching `fun x ↦ (P[|(E_B x)ᶜ]).real (E_A t)` and `ξA` obeys the Experiment ($\star$)
conditional law with `fun t ↦ κ_sel t t`, then `Measure.map ξA (P[|E])` has the Corollary 10.5
generalized PDF. -/
theorem map_xi_cond_xi_base_of_cond_law (hX : Measurable X) (hfX : Measurable fX)
    (hfX₀ : ∀ x, 0 ≤ fX x) (hfX_cont : ∀ᵐ t ∂volume, ContinuousAt fX t)
    (hμX : Measure.map X P = volume.withDensity (fun x ↦ ENNReal.ofReal (fX x)))
    {xB : ℝ} {E_A E_B : ℝ → Set Ω}
    (hpB : Measurable (fun t ↦ P.real (E_B t)))
    (hpB_cont : ∀ᵐ t ∂volume, ContinuousAt (fun u ↦ P.real (E_B u)) t)
    (hpA : Measurable (fun t ↦ (P[|(E_B t)ᶜ]).real (E_A t)))
    (hpA_fiber : ∀ t, Measurable (fun x ↦ (P[|(E_B x)ᶜ]).real (E_A t)))
    {κ_sel : ℝ → ℝ → ℝ} (hκ_meas : Measurable (Function.uncurry κ_sel))
    (hκ₀ : ∀ t x, 0 ≤ κ_sel t x) (hκ₁ : ∀ t x, κ_sel t x ≤ 1)
    (hκ_cont : ∀ᵐ t ∂volume, ContinuousAt (κ_sel t) t)
    (hcond_cont : ∀ᵐ t ∂volume, ContinuousAt (fun x ↦ (P[|(E_B x)ᶜ]).real (E_A t)) t)
    {ξA : Ω → ℝ} (hξA : Measurable ξA)
    (hE_pos : 0 < P.real (xiRV X xB E_B ⁻¹' {xB}))
    (hjoint : ∀ {S' : Set ℝ}, MeasurableSet S' →
      P.real (xiRV X xB E_B ⁻¹' {xB} ∩ X ⁻¹' S') =
        ∫ u in S', (1 - P.real (E_B u)) * fX u)
    (hκ_rcp : ∀ t ≠ xA, ∀ {B' : Set ℝ}, MeasurableSet B' →
      (P[|xiRV X xB E_B ⁻¹' {xB}]).real (E_A t ∩ X ⁻¹' B') =
        ∫ x in B', κ_sel t x ∂(Measure.map X (P[|xiRV X xB E_B ⁻¹' {xB}])))
    (hcond_indep : ∀ t ≠ xA, ∀ {B' : Set ℝ}, MeasurableSet B' →
      (P[|xiRV X xB E_B ⁻¹' {xB}]).real (E_A t ∩ X ⁻¹' B') =
        ∫ x in B', (P[|(E_B x)ᶜ]).real (E_A t)
          ∂(Measure.map X (P[|xiRV X xB E_B ⁻¹' {xB}])))
    (hξA_law : ∀ {E' : Set ℝ}, MeasurableSet E' →
      (P[|xiRV X xB E_B ⁻¹' {xB}]).real (ξA ⁻¹' E') =
        ∫ x, experimentFiberProb (fun t ↦ κ_sel t t) xA E' x
          ∂(Measure.map X (P[|xiRV X xB E_B ⁻¹' {xB}]))) :
    Measure.map ξA (P[|xiRV X xB E_B ⁻¹' {xB}]) = (volume + Measure.dirac xA).withDensity
      (fun t ↦ ENNReal.ofReal
        (genPdfXi (condDensityGivenNotB fX (fun u ↦ P.real (E_B u)))
          (fun u ↦ (P[|(E_B u)ᶜ]).real (E_A u)) xA
          (1 - ∫ x, (P[|(E_B x)ᶜ]).real (E_A x) *
            condDensityGivenNotB fX (fun u ↦ P.real (E_B u)) x) t)) := by
  let E := xiRV X xB E_B ⁻¹' {xB}
  have : IsProbabilityMeasure (P[|E]) := cond_isProbabilityMeasure_of_real_pos hE_pos
  have hpB₀ : ∀ u, 0 ≤ P.real (E_B u) := fun _ ↦ measureReal_nonneg
  have hpB₁ : ∀ u, P.real (E_B u) ≤ 1 := fun _ ↦ measureReal_le_one
  have hpA₀ : ∀ u, 0 ≤ (P[|(E_B u)ᶜ]).real (E_A u) := fun _ ↦ measureReal_nonneg
  have hpA₁ : ∀ u, (P[|(E_B u)ᶜ]).real (E_A u) ≤ 1 := fun u ↦ cond_real_le_one P (E_B u)ᶜ (E_A u)
  obtain ⟨_, _, hE_prob⟩ := cond_xi_base_prob_aux hX hfX hfX₀ hμX hpB hpB₀ hpB₁ hjoint
  let fX_E := condDensityGivenNotB fX (fun u ↦ P.real (E_B u))
  have hfX_E_meas : Measurable fX_E := measurable_condDensityGivenNotB hfX hpB
  have hfX_E₀ : ∀ u, 0 ≤ fX_E u := condDensityGivenNotB_nonneg hfX₀ hpB₁ (by linarith)
  have hmap_X : Measure.map X (P[|E]) =
      volume.withDensity (fun t ↦ ENNReal.ofReal (fX_E t)) :=
    map_X_cond_xi_base_eq_withDensity hX hfX hfX₀ hμX hpB hpB₀ hpB₁ hE_pos hjoint
  have hfX_E_int : Integrable fX_E volume :=
    TauCeti.Probability.integrable_of_eq_withDensity hmap_X hfX_E_meas.aemeasurable
      (ae_of_all _ hfX_E₀)
  have hfX_E_cont : ∀ᵐ t ∂volume, ContinuousAt fX_E t := by
    filter_upwards [hfX_cont, hpB_cont] with t hft hpt
    exact ((continuousAt_const.sub hpt).mul hft).div_const _
  have hae_ne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ xA := by
    rw [ae_iff]; simp only [not_ne_iff, Set.ofPred_eq_eq_singleton]
    exact Real.volume_singleton (a := xA)
  have hae_prod : (fun t ↦ κ_sel t t * fX_E t) =ᵐ[volume]
      fun t ↦ (P[|(E_B t)ᶜ]).real (E_A t) * fX_E t := by
    filter_upwards [hfX_E_cont, hκ_cont, hcond_cont, hae_ne] with t hft hκt hct ht
    have hκt_meas : Measurable (κ_sel t) := hκ_meas.of_uncurry_left
    have hball_eq : ∀ ε : ℝ, ∫ x in Set.Icc (t - ε) (t + ε), κ_sel t x * fX_E x =
        ∫ x in Set.Icc (t - ε) (t + ε), (P[|(E_B x)ᶜ]).real (E_A t) * fX_E x := fun ε ↦ by
      have hB' : MeasurableSet (Set.Icc (t - ε) (t + ε)) := measurableSet_Icc
      have hL : (P[|E]).real (E_A t ∩ X ⁻¹' Set.Icc (t - ε) (t + ε)) =
          ∫ x in Set.Icc (t - ε) (t + ε), κ_sel t x * fX_E x := by
        rw [hκ_rcp t ht hB', hmap_X, setIntegral_withDensity_ofReal hfX_E_meas hfX_E₀ hB']
        exact setIntegral_congr_ae hB' (ae_of_all _ fun x _ ↦ mul_comm _ _)
      have hR : (P[|E]).real (E_A t ∩ X ⁻¹' Set.Icc (t - ε) (t + ε)) =
          ∫ x in Set.Icc (t - ε) (t + ε), (P[|(E_B x)ᶜ]).real (E_A t) * fX_E x := by
        rw [hcond_indep t ht hB', hmap_X, setIntegral_withDensity_ofReal hfX_E_meas hfX_E₀ hB']
        exact setIntegral_congr_ae hB' (ae_of_all _ fun x _ ↦ mul_comm _ _)
      exact hL.symm.trans hR
    have hlim1 := tendsto_ball_integral_div
      (integrable_mul_of_bdd_zero_one hκt_meas (hκ₀ t) (hκ₁ t) hfX_E_int) (hκt.mul hft)
    have hlim2 := tendsto_ball_integral_div
      (integrable_mul_of_bdd_zero_one (hpA_fiber t) (fun _ ↦ measureReal_nonneg)
        (fun x ↦ cond_real_le_one P (E_B x)ᶜ (E_A t)) hfX_E_int)
      (hct.mul hft)
    exact tendsto_nhds_unique hlim1 (hlim2.congr fun ε ↦ by rw [← hball_eq ε])
  have hξA_law' : ∀ {E' : Set ℝ}, MeasurableSet E' →
      (P[|E]).real (ξA ⁻¹' E') =
        ∫ x, experimentFiberProb (fun t ↦ (P[|(E_B t)ᶜ]).real (E_A t)) xA E' x
          ∂(Measure.map X (P[|E])) := by
    intro E' hE'
    rw [hξA_law hE', hmap_X,
      TauCeti.Probability.integral_withDensity_ofReal hfX_E_meas.aemeasurable
        (ae_of_all _ hfX_E₀),
      TauCeti.Probability.integral_withDensity_ofReal hfX_E_meas.aemeasurable
        (ae_of_all _ hfX_E₀)]
    refine integral_congr_ae ?_
    filter_upwards [hae_prod] with x hx
    rw [smul_eq_mul, smul_eq_mul]
    rw [mul_comm _ (fX_E x), mul_comm _ (fX_E x)] at hx
    by_cases hxE : x ∈ E' <;> by_cases hxA : xA ∈ E' <;>
      simp only [experimentFiberProb_apply, hxE, hxA, ↓reduceIte]
    · ring
    · simp only [add_zero, hx]
    · simp only [zero_add, mul_sub, mul_one, hx]
  exact map_xi_cond_xi_base_eq_withDensity hX hfX hfX₀ hμX hpB hpA hξA hE_pos hjoint hξA_law'

end ContinuousAndConditional

/-! ### Rainfall and Collected Water Conditional Independence Reductions -/

section RainfallExample

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Generalized PDF law and off-base CDF derivative of `ξWet` (`y_wet = 0`) in Example 10.6:
`Measure.map ξWet P` has `volume + Measure.dirac 0` density
`genPdfXi fY (fun u ↦ P.real (E_wet u)) 0 αWet`, and for `y₀ ≠ 0` its CDF has derivative
`P.real (E_wet y₀) * fY y₀`. -/
theorem example10_6_genPdf_wet {Y : Ω → ℝ} {fY : ℝ → ℝ} (hfY : Measurable fY)
    (hfY₀ : ∀ y, 0 ≤ fY y)
    (hμY : Measure.map Y P = volume.withDensity (fun y ↦ ENNReal.ofReal (fY y)))
    {E_wet : ℝ → Set Ω} (hpWet : Measurable (fun y ↦ P.real (E_wet y)))
    {ξWet : Ω → ℝ} (hξWet : Measurable ξWet)
    (hξWet_law : ∀ {E : Set ℝ}, MeasurableSet E →
      P.real (ξWet ⁻¹' E) =
        ∫ y, experimentFiberProb (fun u ↦ P.real (E_wet u)) 0 E y ∂(Measure.map Y P)) :
    Measure.map ξWet P = (volume + Measure.dirac (0 : ℝ)).withDensity
        (fun y ↦ ENNReal.ofReal (genPdfXi fY (fun u ↦ P.real (E_wet u)) 0
          (1 - ∫ u, P.real (E_wet u) * fY u) y)) ∧
      ∀ {y₀ : ℝ}, y₀ ≠ 0 → ContinuousAt (fun u ↦ P.real (E_wet u)) y₀ → ContinuousAt fY y₀ →
        HasDerivAt (cdf (Measure.map ξWet P)) (P.real (E_wet y₀) * fY y₀) y₀ :=
  ⟨map_xi_eq_withDensity_genPdfXi hfY hfY₀ hμY hpWet (fun _ ↦ measureReal_nonneg)
      (fun _ ↦ measureReal_le_one) hξWet hξWet_law,
    fun hy₀ hp_cont hf_cont ↦
      hasDerivAt_cdf_map_xi_of_ne_base hfY hfY₀ hμY hpWet (fun _ ↦ measureReal_nonneg)
        (fun _ ↦ measureReal_le_one) hξWet hξWet_law hy₀ hp_cont hf_cont⟩

/-- With base point `y_wet = 0`, `∫ ω, ξWet ω ∂P = ∫ y, y * P.real (E_wet y) * fY y`. -/
theorem example10_6_expectation_wet {Y : Ω → ℝ} {fY : ℝ → ℝ} (hfY : Measurable fY)
    (hfY₀ : ∀ y, 0 ≤ fY y)
    (hμY : Measure.map Y P = volume.withDensity (fun y ↦ ENNReal.ofReal (fY y)))
    {E_wet : ℝ → Set Ω} (hpWet : Measurable (fun y ↦ P.real (E_wet y)))
    {ξWet : Ω → ℝ} (hξWet : Measurable ξWet)
    (hξWet_law : ∀ {E : Set ℝ}, MeasurableSet E →
      P.real (ξWet ⁻¹' E) =
        ∫ y, experimentFiberProb (fun u ↦ P.real (E_wet u)) 0 E y ∂(Measure.map Y P))
    (hyfY_int : Integrable (fun y : ℝ ↦ y * fY y) volume) :
    ∫ ω, ξWet ω ∂P = ∫ y, y * P.real (E_wet y) * fY y := by
  rw [integral_xi_eq_add_integral_mul_density hfY hfY₀ hμY hpWet (fun _ ↦ measureReal_nonneg)
    (fun _ ↦ measureReal_le_one) hξWet hξWet_law hyfY_int]; simp

/-- Conditional generalized PDF and CDF derivative of `ξWet` given an `X`-event `E` in
Example 10.6 (via Corollary 10.4): when `E_wet y` is independent of `E` under `P` and
`xiElem y 0 (E_wet y)` is independent of `Y` under `P[|E]`, `(P[|E]).real (E_wet y) =
P.real (E_wet y)`, `Measure.map ξWet (P[|E])` has generalized PDF
`genPdfXi fY_E (fun u ↦ P.real (E_wet u)) 0 αWet_E`, and its CDF has derivative
`P.real (E_wet y₀) * fY_E y₀` at every continuity point `y₀ ≠ 0`. -/
theorem example10_6_cond_genPdf_wet_given_X {Y : Ω → ℝ} (hY : Measurable Y)
    {E : Set Ω} (hE_meas : MeasurableSet E) (hE_pos : 0 < P.real E)
    {fY_E : ℝ → ℝ} (hfY_E : Measurable fY_E) (hfY_E₀ : ∀ y, 0 ≤ fY_E y)
    (hfY_E_cont : ∀ᵐ y ∂volume, ContinuousAt fY_E y)
    (hμY_E : Measure.map Y (P[|E]) = volume.withDensity (fun y ↦ ENNReal.ofReal (fY_E y)))
    {E_wet : ℝ → Set Ω} (hpWet : Measurable (fun y ↦ P.real (E_wet y)))
    (hind_E : ∀ y, IndepSet (E_wet y) E P)
    {κ_wet : ℝ → ℝ → ℝ} (hκ_meas : Measurable (Function.uncurry κ_wet))
    (hκ₀ : ∀ y u, 0 ≤ κ_wet y u) (hκ₁ : ∀ y u, κ_wet y u ≤ 1)
    (hκ_cont : ∀ᵐ y ∂volume, ContinuousAt (κ_wet y) y)
    (hκ_rcp : ∀ y ≠ 0, ∀ {B : Set ℝ}, MeasurableSet B →
      (P[|E]).real (E_wet y ∩ Y ⁻¹' B) = ∫ u in B, κ_wet y u ∂(Measure.map Y (P[|E])))
    (hindep : ∀ y, IndepFun (xiElem y 0 (E_wet y)) Y (P[|E]))
    {ξWet : Ω → ℝ} (hξWet : Measurable ξWet)
    (hξWet_law : ∀ {E' : Set ℝ}, MeasurableSet E' →
      (P[|E]).real (ξWet ⁻¹' E') =
        ∫ y, experimentFiberProb (fun u ↦ κ_wet u u) 0 E' y ∂(Measure.map Y (P[|E]))) :
    (∀ y₀, (P[|E]).real (E_wet y₀) = P.real (E_wet y₀)) ∧
      Measure.map ξWet (P[|E]) = (volume + Measure.dirac (0 : ℝ)).withDensity
        (fun y ↦ ENNReal.ofReal (genPdfXi fY_E (fun u ↦ P.real (E_wet u)) 0
          (1 - ∫ u, P.real (E_wet u) * fY_E u) y)) ∧
      ∀ {y₀ : ℝ}, y₀ ≠ 0 → ContinuousAt (fun u ↦ P.real (E_wet u)) y₀ → ContinuousAt fY_E y₀ →
        HasDerivAt (cdf (Measure.map ξWet (P[|E]))) (P.real (E_wet y₀) * fY_E y₀) y₀ := by
  have hcond_eq : ∀ y₀, (P[|E]).real (E_wet y₀) = P.real (E_wet y₀) := fun y₀ ↦ by
    have hm := congrArg ENNReal.toReal (hind_E y₀).measure_inter_eq_mul
    rw [Set.inter_comm, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      ← measureReal_def] at hm
    rw [measureReal_def, cond_apply hE_meas, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← measureReal_def, hm, mul_comm (P.real (E_wet y₀)) (P.real E),
      inv_mul_cancel_left₀ hE_pos.ne']
  have hmap : Measure.map ξWet (P[|E]) = (volume + Measure.dirac (0 : ℝ)).withDensity
      (fun y ↦ ENNReal.ofReal (genPdfXi fY_E (fun u ↦ P.real (E_wet u)) 0
        (1 - ∫ u, P.real (E_wet u) * fY_E u) y)) := by
    have h1 := map_xi_cond_genPdf_of_indep hY hE_pos hfY_E hfY_E₀ hfY_E_cont hμY_E hκ_meas
      hκ₀ hκ₁ hκ_cont hκ_rcp hindep hξWet hξWet_law
    simp_rw [hcond_eq] at h1
    exact h1
  refine ⟨hcond_eq, hmap, fun {y₀} hy₀ hp_cont hf_cont ↦ ?_⟩
  have : IsProbabilityMeasure (P[|E]) := cond_isProbabilityMeasure_of_real_pos hE_pos
  have hpf_int : Integrable (fun u ↦ P.real (E_wet u) * fY_E u) volume :=
    integrable_mul_of_bdd_zero_one hpWet (fun _ ↦ measureReal_nonneg)
      (fun _ ↦ measureReal_le_one)
      (TauCeti.Probability.integrable_of_eq_withDensity hμY_E hfY_E.aemeasurable
        (ae_of_all _ hfY_E₀))
  have hα : 0 ≤ 1 - ∫ u, P.real (E_wet u) * fY_E u := by
    have h1 : ∫ u, P.real (E_wet u) * fY_E u ≤ ∫ u, fY_E u :=
      integral_mono hpf_int
        (TauCeti.Probability.integrable_of_eq_withDensity hμY_E hfY_E.aemeasurable
          (ae_of_all _ hfY_E₀))
        fun u ↦ mul_le_of_le_one_left (hfY_E₀ u) measureReal_le_one
    have hf1 : ∫ u, fY_E u = 1 := by
      have hu : (Measure.map Y (P[|E])).real Set.univ = 1 := by
        rw [map_measureReal_apply hY MeasurableSet.univ, Set.preimage_univ, probReal_univ]
      rwa [hμY_E, TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ hfY_E₀)
        MeasurableSet.univ hfY_E.aemeasurable, setIntegral_univ] at hu
    linarith
  have hcdf : (cdf (Measure.map ξWet (P[|E])) : ℝ → ℝ) = fun s ↦
      ((∫ u in Set.Iic 0, P.real (E_wet u) * fY_E u) +
        ∫ u in (0 : ℝ)..s, P.real (E_wet u) * fY_E u) +
        (1 - ∫ u, P.real (E_wet u) * fY_E u) * heaviside 0 s := by
    ext s
    have hdecomp : Measure.map ξWet (P[|E]) =
        volume.withDensity (fun y ↦ ENNReal.ofReal (P.real (E_wet y) * fY_E y)) +
          ENNReal.ofReal (1 - ∫ u, P.real (E_wet u) * fY_E u) • Measure.dirac (0 : ℝ) := by
      classical
      rw [hmap, withDensity_add_measure]; congr 1
      · refine withDensity_congr_ae ?_
        filter_upwards [genPdfXi_ae_eq_volume fY_E (fun u ↦ P.real (E_wet u)) 0 _] with t ht
        rw [ht]
      · ext S hS; rw [withDensity_apply _ hS, setLIntegral_dirac _ S, smul_apply,
          Measure.dirac_apply' 0 hS]; by_cases h0 : (0 : ℝ) ∈ S <;> simp [h0]
    have : IsFiniteMeasure
        (volume.withDensity (fun y ↦ ENNReal.ofReal (P.real (E_wet y) * fY_E y))) :=
      isFiniteMeasure_withDensity_ofReal hpf_int
        fun y ↦ mul_nonneg measureReal_nonneg (hfY_E₀ y)
    have : IsFiniteMeasure
        (ENNReal.ofReal (1 - ∫ u, P.real (E_wet u) * fY_E u) • Measure.dirac (0 : ℝ)) :=
      isFiniteMeasure_smul_ofReal_dirac _ 0
    rw [cdf_eq_real, hdecomp, measureReal_add_apply,
      TauCeti.Probability.measureReal_withDensity_ofReal
        (ae_of_all _ fun y ↦ mul_nonneg measureReal_nonneg (hfY_E₀ y))
        measurableSet_Iic (hpWet.mul hfY_E).aemeasurable,
      measureReal_smul_ofReal_apply hα, dirac_real_Iic_eq_heaviside,
      setIntegral_Iic_eq_const_add_intervalIntegral hpf_int s]
  rw [hcdf]
  have hd1 : HasDerivAt (fun s ↦ (∫ u in Set.Iic 0, P.real (E_wet u) * fY_E u) +
      ∫ u in (0 : ℝ)..s, P.real (E_wet u) * fY_E u) (P.real (E_wet y₀) * fY_E y₀) y₀ :=
    (intervalIntegral.integral_hasDerivAt_right hpf_int.intervalIntegrable
      hpf_int.aestronglyMeasurable.stronglyMeasurableAtFilter
      (hp_cont.mul hf_cont)).const_add _
  have hd2 : HasDerivAt (fun s ↦ (1 - ∫ u, P.real (E_wet u) * fY_E u) * heaviside 0 s) 0 y₀ := by
    have h0 := (hasDerivAt_heaviside hy₀).const_mul (1 - ∫ u, P.real (E_wet u) * fY_E u)
    rwa [mul_zero] at h0
  have hd := hd1.add hd2; rwa [add_zero] at hd

omit [IsProbabilityMeasure P] in
/-- For `x ≠ 0` (`x_high = 0`), conditioning on `ξ_{X,high} = x` equals conditioning on
`E_high x ∩ X ⁻¹' {x}`. -/
theorem example10_6_cond_law_Y_given_xiHigh (X Y : Ω → ℝ) (E_high : ℝ → Set Ω)
    {x : ℝ} (hx : x ≠ 0) :
    Measure.map Y (P[|xiRV X 0 E_high ⁻¹' {x}]) = Measure.map Y (P[|E_high x ∩ X ⁻¹' {x}]) := by
  rw [xiRV_preimage_eq_of_ne_base X hx E_high]

/-- When `E_high x` is independent of `(X, Y)`, conditioning `Y` on `ξ_{X,high} = x` reduces to
conditioning `Y` on `X = x`. -/
theorem example10_6_cond_law_Y_given_xiHigh_of_indep (X Y : Ω → ℝ) (E_high : ℝ → Set Ω)
    {x : ℝ} (hx : x ≠ 0) (hEx_ne : P (E_high x) ≠ 0)
    (hind_fib : P (E_high x ∩ X ⁻¹' {x}) = P (E_high x) * P (X ⁻¹' {x}))
    (hind_joint : ∀ {s : Set Ω}, MeasurableSet s →
      P (E_high x ∩ (X ⁻¹' {x} ∩ s)) = P (E_high x) * P (X ⁻¹' {x} ∩ s)) :
    Measure.map Y (P[|xiRV X 0 E_high ⁻¹' {x}]) = Measure.map Y (P[|X ⁻¹' {x}]) := by
  rw [example10_6_cond_law_Y_given_xiHigh X Y E_high hx]; congr 1; ext s hs
  rw [cond_apply' hs, cond_apply' hs, hind_fib,
    ENNReal.mul_inv (Or.inl hEx_ne) (Or.inl (measure_ne_top P _)), Set.inter_assoc,
    hind_joint hs]
  by_cases hX : P (X ⁻¹' {x}) = 0
  · simp [hX, measure_mono_null Set.inter_subset_left hX]
  · rw [mul_mul_mul_comm, ENNReal.inv_mul_cancel hEx_ne (measure_ne_top P _), one_mul]

omit [IsProbabilityMeasure P] in
/-- For `x ≠ 0` (`x_high = 0`), the conditional Lebesgue density of `Y` given `ξ_{X,high} = x`
equals the conditional Lebesgue density of `Y` given `E_high x ∩ X ⁻¹' {x}`. -/
theorem example10_6_cond_pdf_Y_given_xiHigh (X Y : Ω → ℝ) (E_high : ℝ → Set Ω)
    {x : ℝ} (hx : x ≠ 0) :
    pdf Y (P[|xiRV X 0 E_high ⁻¹' {x}]) volume = pdf Y (P[|E_high x ∩ X ⁻¹' {x}]) volume := by
  rw [pdf_def, pdf_def, example10_6_cond_law_Y_given_xiHigh X Y E_high hx]

/-- When `E_high x` is independent of `(X, Y)`, the conditional Lebesgue density of `Y` given
`ξ_{X,high} = x` reduces to the conditional Lebesgue density of `Y` given `X = x`. -/
theorem example10_6_cond_pdf_Y_given_xiHigh_of_indep (X Y : Ω → ℝ) (E_high : ℝ → Set Ω)
    {x : ℝ} (hx : x ≠ 0) (hEx_ne : P (E_high x) ≠ 0)
    (hind_fib : P (E_high x ∩ X ⁻¹' {x}) = P (E_high x) * P (X ⁻¹' {x}))
    (hind_joint : ∀ {s : Set Ω}, MeasurableSet s →
      P (E_high x ∩ (X ⁻¹' {x} ∩ s)) = P (E_high x) * P (X ⁻¹' {x} ∩ s)) :
    pdf Y (P[|xiRV X 0 E_high ⁻¹' {x}]) volume = pdf Y (P[|X ⁻¹' {x}]) volume := by
  rw [pdf_def, pdf_def,
    example10_6_cond_law_Y_given_xiHigh_of_indep X Y E_high hx hEx_ne hind_fib hind_joint]

private lemma compProd_rect_sel_real {fX pHigh : ℝ → ℝ} (hfX : Measurable fX)
    (hfX₀ : ∀ u, 0 ≤ fX u)
    (hμX_prob : IsProbabilityMeasure (volume.withDensity (fun u ↦ ENNReal.ofReal (fX u))))
    (hpHigh : Measurable pHigh) (hpHigh₀ : ∀ u, 0 ≤ pHigh u) (hpHigh₁ : ∀ u, pHigh u ≤ 1)
    (κYX : Kernel ℝ ℝ) [IsMarkovKernel κYX] {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    ((volume.withDensity (fun u ↦ ENNReal.ofReal (fX u)) ⊗ₘ κYX) ⊗ₘ
      contExpKernel (fun p : ℝ × ℝ ↦ pHigh p.1)).real
        {ω : (ℝ × ℝ) × Bool | (ω.1.1 ∈ A ∧ ω.1.2 ∈ B) ∧ ω.2 = true} =
      ∫ u in A, (pHigh u * (κYX u).real B) * fX u := by
  let μX := volume.withDensity (fun u ↦ ENNReal.ofReal (fX u))
  let κSel := contExpKernel (fun p : ℝ × ℝ ↦ pHigh p.1); let P := (μX ⊗ₘ κYX) ⊗ₘ κSel
  let S : Set ((ℝ × ℝ) × Bool) := {ω | (ω.1.1 ∈ A ∧ ω.1.2 ∈ B) ∧ ω.2 = true}
  have hpHigh_fst : Measurable (fun p : ℝ × ℝ ↦ pHigh p.1) := hpHigh.comp measurable_fst
  have : IsMarkovKernel κSel :=
    isMarkovKernel_contExpKernel hpHigh_fst (fun p ↦ hpHigh₀ p.1) (fun p ↦ hpHigh₁ p.1)
  have hS : MeasurableSet S := (((measurable_fst.comp measurable_fst) hA).inter
    ((measurable_snd.comp measurable_fst) hB)).inter (measurable_snd (measurableSet_singleton true))
  change P.real S = _; rw [← integral_indicator_fun_one hS]
  change ∫ ω, S.indicator (fun _ : (ℝ × ℝ) × Bool ↦ (1 : ℝ)) ω ∂((μX ⊗ₘ κYX) ⊗ₘ κSel) = _
  rw [Measure.integral_compProd ((integrable_const (1 : ℝ)).indicator hS)]
  have hinner : (fun p : ℝ × ℝ ↦
      ∫ b : Bool, S.indicator (fun _ : (ℝ × ℝ) × Bool ↦ (1 : ℝ)) (p, b) ∂(κSel p)) =
      (A ×ˢ B).indicator (fun p : ℝ × ℝ ↦ pHigh p.1) := by
    ext ⟨u, y⟩; by_cases huy : u ∈ A ∧ y ∈ B
    · have hfib : (fun b : Bool ↦
          S.indicator (fun _ : (ℝ × ℝ) × Bool ↦ (1 : ℝ)) ((u, y), b)) =
          ({true} : Set Bool).indicator (fun _ : Bool ↦ (1 : ℝ)) := by
        ext b; by_cases hb : b = true <;> simp [S, huy.1, huy.2, hb]
      rw [hfib, integral_indicator_fun_one (measurableSet_singleton true),
        contExpKernel_real_singleton_true hpHigh_fst (u, y) (hpHigh₀ u), Set.indicator_of_mem huy]
    · have hfib : (fun b : Bool ↦
          S.indicator (fun _ : (ℝ × ℝ) × Bool ↦ (1 : ℝ)) ((u, y), b)) = fun _ : Bool ↦ (0 : ℝ) := by
        ext b; have hnot : ((u, y), b) ∉ S := fun h ↦ huy h.1; simp [hnot]
      rw [hfib, integral_zero, Set.indicator_of_notMem huy]
  rw [hinner, integral_indicator (hA.prod hB),
    Measure.setIntegral_compProd hA hB ((integrable_const (1 : ℝ)).mono
      hpHigh_fst.aestronglyMeasurable (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (hpHigh₀ p.1), norm_one]; exact hpHigh₁ p.1)).integrableOn]
  simp_rw [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul]
  rw [setIntegral_withDensity_ofReal hfX hfX₀ hA]
  exact setIntegral_congr_ae hA (ae_of_all _ fun u _ ↦ by ring)

/-- Continuous regular-conditional-law limit in the rainfall and collected-water model:
conditioning `Y` on `X ∈ [x - ε, x + ε]` and selection converges to `(κYX x).real B` as `ε → 0⁺`. -/
theorem example10_6_cont_cond_limit {fX pHigh : ℝ → ℝ}
    (hfX : Measurable fX) (hfX₀ : ∀ u, 0 ≤ fX u)
    (hμX_prob : IsProbabilityMeasure (volume.withDensity (fun u ↦ ENNReal.ofReal (fX u))))
    (hpHigh : Measurable pHigh) (hpHigh₀ : ∀ u, 0 ≤ pHigh u) (hpHigh₁ : ∀ u, pHigh u ≤ 1)
    (κYX : Kernel ℝ ℝ) [IsMarkovKernel κYX]
    {x : ℝ} (hfX_cont : ContinuousAt fX x) (hpHigh_cont : ContinuousAt pHigh x)
    (hfX_pos : 0 < fX x) (hpHigh_pos : 0 < pHigh x)
    {B : Set ℝ} (hB : MeasurableSet B) (hκB_cont : ContinuousAt (fun u ↦ (κYX u).real B) x) :
    Tendsto (fun ε : ℝ ↦
        let μX := volume.withDensity (fun u ↦ ENNReal.ofReal (fX u))
        let P := (μX ⊗ₘ κYX) ⊗ₘ contExpKernel (fun p : ℝ × ℝ ↦ pHigh p.1)
        (P[|{ω : (ℝ × ℝ) × Bool | ω.1.1 ∈ Set.Icc (x - ε) (x + ε) ∧ ω.2 = true}]).real
          {ω : (ℝ × ℝ) × Bool | ω.1.2 ∈ B})
      (𝓝[>] 0) (𝓝 ((κYX x).real B)) := by
  let μX := volume.withDensity (fun u ↦ ENNReal.ofReal (fX u))
  let κSel := contExpKernel (fun p : ℝ × ℝ ↦ pHigh p.1); let P := (μX ⊗ₘ κYX) ⊗ₘ κSel
  have : IsMarkovKernel κSel := isMarkovKernel_contExpKernel (hpHigh.comp measurable_fst)
    (fun p ↦ hpHigh₀ p.1) (fun p ↦ hpHigh₁ p.1)
  have hfX_int := TauCeti.Probability.integrable_of_eq_withDensity
    (rfl : μX = volume.withDensity (fun u ↦ ENNReal.ofReal (fX u))) hfX.aemeasurable
    (ae_of_all _ hfX₀)
  have hden_lim := tendsto_ball_integral_div
    (integrable_mul_of_bdd_zero_one hpHigh hpHigh₀ hpHigh₁ hfX_int) (hpHigh_cont.mul hfX_cont)
  have hnum_meas : Measurable (fun u ↦ pHigh u * (κYX u).real B) :=
    hpHigh.mul (κYX.measurable_coe hB).ennreal_toReal
  have hnum_lim := tendsto_ball_integral_div
    (integrable_mul_of_bdd_zero_one hnum_meas
      (fun u ↦ mul_nonneg (hpHigh₀ u) measureReal_nonneg)
      (fun u ↦ by
        have h1 : (κYX u).real B ≤ 1 :=
          (measureReal_mono (Set.subset_univ B)).trans_eq probReal_univ
        exact (mul_le_mul_of_nonneg_left h1 (hpHigh₀ u)).trans (by simpa using hpHigh₁ u))
      hfX_int)
    ((hpHigh_cont.mul hκB_cont).mul hfX_cont)
  have hprod_pos : 0 < pHigh x * fX x := mul_pos hpHigh_pos hfX_pos
  have hquot := hnum_lim.div hden_lim hprod_pos.ne'
  rw [(by field_simp [hpHigh_pos.ne', hfX_pos.ne'] :
    ((pHigh x * (κYX x).real B) * fX x) / (pHigh x * fX x) = (κYX x).real B)] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hden_lim.eventually (Ioi_mem_nhds hprod_pos)] with ε hε hden
  have hε_pos : 0 < ε := hε
  let Aε := Set.Icc (x - ε) (x + ε); have hAε : MeasurableSet Aε := measurableSet_Icc
  let E_cond : Set ((ℝ × ℝ) × Bool) := {ω | ω.1.1 ∈ Aε ∧ ω.2 = true}
  let E_target : Set ((ℝ × ℝ) × Bool) := {ω | ω.1.2 ∈ B}
  have hE_cond_meas : MeasurableSet E_cond :=
    ((measurable_fst.comp measurable_fst) hAε).inter (measurable_snd (measurableSet_singleton true))
  have hP_cond : P.real E_cond = ∫ u in Aε, pHigh u * fX u := by
    have h1 := compProd_rect_sel_real hfX hfX₀ hμX_prob hpHigh hpHigh₀ hpHigh₁ κYX
      hAε MeasurableSet.univ
    rw [(by ext ω; simp [E_cond] :
      ({ω : (ℝ × ℝ) × Bool | (ω.1.1 ∈ Aε ∧ ω.1.2 ∈ Set.univ) ∧ ω.2 = true} :
        Set ((ℝ × ℝ) × Bool)) = E_cond)] at h1; simpa [probReal_univ] using h1
  have hP_inter : P.real (E_cond ∩ E_target) = ∫ u in Aε, (pHigh u * (κYX u).real B) * fX u := by
    have h1 := compProd_rect_sel_real hfX hfX₀ hμX_prob hpHigh hpHigh₀ hpHigh₁ κYX hAε hB
    rw [(by ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, E_cond, E_target]; tauto :
      ({ω : (ℝ × ℝ) × Bool | (ω.1.1 ∈ Aε ∧ ω.1.2 ∈ B) ∧ ω.2 = true} :
        Set ((ℝ × ℝ) × Bool)) = E_cond ∩ E_target)] at h1; exact h1
  dsimp only; rw [measureReal_def, cond_apply hE_cond_meas, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, hP_cond, hP_inter]
  have h2ε : (2 * ε) ≠ 0 := by linarith
  have hden_ne : (∫ u in Aε, pHigh u * fX u) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hden; exact lt_irrefl 0 hden
  dsimp only [Pi.div_apply, Aε] at hden_ne ⊢; field_simp [h2ε, hden_ne]

end RainfallExample

end Papers.arxiv_2205_15016
