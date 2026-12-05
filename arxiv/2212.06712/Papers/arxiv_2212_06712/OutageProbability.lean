module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadi Hashemi, Beatriz Soret, M. Carmen
   Aguayo-Torres, "Analysis of the Outage Probability of Ground-Based Relaying for Satellite
   Systems", arXiv:2212.06712 (v1), https://arxiv.org/abs/2212.06712. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06712.ChannelModels
public import Papers.arxiv_2212_06712.FTRChannel
public import Papers.arxiv_2212_06712.RelayOutage
public import Papers.arxiv_2212_06712.RelaySNR
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Density

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# End-to-End and Ground-Link Outage Analysis (`arXiv:2212.06712v1`, Section IV & Section IV-C)

This module formalizes the end-to-end decode-and-forward (DF) outage formula (Eq. (19)), the
millimeter-wave Fluctuating Two-Ray (FTR) ground-link SNR PDF (Eq. (24)) and outage formula
(Eq. (25)), exact physical-channel FTR outage bounds, and end-to-end DF outage comparisons and
SNR/threshold monotonicity (Figs. 2–5) from Hashemi, Soret, and Aguayo-Torres, *Analysis of the
Outage Probability of Ground-Based Relaying for Satellite Systems* (`arXiv:2212.06712v1`).

## Main declarations

* `totalOutageProb`, `measureReal_union_prod_eq_totalOutageProb`: decode-and-forward (DF)
  end-to-end outage probability `P_{Out}(η_{th}) = P_{Out-SR} + (1 - P_{Out-SR}) P_{Out-FTR}`
  (Eq. (19)) and its probabilistic derivation on independent two-hop product spaces.
* `ftrRelayToDestSNR`, `ftrPhysicalOutage`, `ftrSNRPDFApprox`, `ftrSNRPDFPaper`,
  `ftrApproxSNRMeasure`, `ftrOutageApprox`, `ftrOutagePaper`, `ftrOutageApprox_eq_measureReal`,
  `ftrOutageApprox_lt_one`, `ftrPhysicalOutage_lt_one`: millimeter-wave FTR ground-link SNR PDF
  (Eq. (24)) and outage probability (Eq. (25)) alongside the physical baseband FTR channel.
* `perfectTotalOutage_lt_imperfect_approx`, `perfectTotalOutage_lt_imperfect_physical`,
  `perfectCSIRelayOutage_anti_snr`, `imperfectCSIRelayOutage_anti_snr`, `ftrOutageApprox_anti_snr`,
  `perfectTotalOutage_anti_snr_approx`, `imperfectTotalOutage_anti_snr_approx`: end-to-end DF
  outage dominance and SNR monotonicity (Figs. 2–5).
-/

@[expose] public section

noncomputable section

open Complex Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Real Topology

namespace Papers.arxiv_2212_06712

/-! ### Private Finset Interval-Integral Helpers -/

private lemma intervalIntegral_sum_finset' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ u in a..b, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x t hx ih =>
    have hsub : ∀ i ∈ t, IntervalIntegrable (f i) volume a b :=
      fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    have ht : IntervalIntegrable (fun u ↦ ∑ i ∈ t, f i u) volume a b := by
      have hfun : (fun u ↦ ∑ i ∈ t, f i u) = ∑ i ∈ t, f i := by ext u; simp
      rw [hfun]
      exact IntervalIntegrable.sum t hsub
    simp only [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add (h x (Finset.mem_insert_self x t)) ht, ih hsub]

private lemma intervalIntegrable_sum_finset' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun u ↦ ∑ i ∈ s, f i u) volume a b := by
  have hfun : (fun u ↦ ∑ i ∈ s, f i u) = ∑ i ∈ s, f i := by ext u; simp
  rw [hfun]
  exact IntervalIntegrable.sum s h

/-! ### Section IV: Total Outage Probability (Eq. (19)) -/

/-- Total decode-and-forward (DF) two-hop outage probability
`P_{Out}(η_{th}) = P_{Out-SR}(η_{th}) + (1 - P_{Out-SR}(η_{th})) P_{Out-FTR}(η_{th})`
(Eq. (19) of `arXiv:2212.06712v1`). -/
def totalOutageProb (p_sr p_ftr : ℝ) : ℝ :=
  p_sr + (1 - p_sr) * p_ftr

/-- Product complement identity `P_{Out} = 1 - (1 - P_{Out-SR})(1 - P_{Out-FTR})`. -/
theorem totalOutageProb_eq_one_sub (p_sr p_ftr : ℝ) :
    totalOutageProb p_sr p_ftr = 1 - (1 - p_sr) * (1 - p_ftr) := by
  unfold totalOutageProb
  ring

/-- Nonnegativity of `totalOutageProb p_sr p_ftr` for `p_sr ∈ [0, 1]` and `0 ≤ p_ftr`. -/
theorem totalOutageProb_nonneg {p_sr p_ftr : ℝ} (h1 : 0 ≤ p_sr) (h2 : p_sr ≤ 1)
    (h3 : 0 ≤ p_ftr) : 0 ≤ totalOutageProb p_sr p_ftr := by
  unfold totalOutageProb
  nlinarith

/-- Upper bound `totalOutageProb p_sr p_ftr ≤ 1` for `p_sr ≤ 1` and `p_ftr ≤ 1`. -/
theorem totalOutageProb_le_one {p_sr p_ftr : ℝ} (h1 : p_sr ≤ 1) (h2 : p_ftr ≤ 1) :
    totalOutageProb p_sr p_ftr ≤ 1 := by
  rw [totalOutageProb_eq_one_sub]
  nlinarith

/-- Monotonicity of `totalOutageProb` in the first-hop outage probability whenever
`p_ftr ≤ 1`. -/
theorem totalOutageProb_mono_left {p_sr₁ p_sr₂ p_ftr : ℝ}
    (hsr : p_sr₁ ≤ p_sr₂) (hftr : p_ftr ≤ 1) :
    totalOutageProb p_sr₁ p_ftr ≤ totalOutageProb p_sr₂ p_ftr := by
  rw [totalOutageProb_eq_one_sub, totalOutageProb_eq_one_sub]
  nlinarith

/-- Joint monotonicity of `totalOutageProb` in both hop outage probabilities whenever
`p_sr₂ ≤ 1` and `p_ftr₁ ≤ 1`. -/
theorem totalOutageProb_mono {p_sr₁ p_sr₂ p_ftr₁ p_ftr₂ : ℝ}
    (hsr : p_sr₁ ≤ p_sr₂) (hftr : p_ftr₁ ≤ p_ftr₂)
    (hsr2 : p_sr₂ ≤ 1) (hftr1 : p_ftr₁ ≤ 1) :
    totalOutageProb p_sr₁ p_ftr₁ ≤ totalOutageProb p_sr₂ p_ftr₂ := by
  rw [totalOutageProb_eq_one_sub, totalOutageProb_eq_one_sub]
  have h1 : 0 ≤ 1 - p_sr₂ := by linarith
  have h2 : 0 ≤ 1 - p_ftr₁ := by linarith
  nlinarith

/-- Strict monotonicity of `totalOutageProb` in the first-hop outage probability whenever
`p_sr₁ < p_sr₂` and `p_ftr < 1`. -/
theorem totalOutageProb_lt_of_lt_left {p_sr₁ p_sr₂ p_ftr : ℝ}
    (hsr : p_sr₁ < p_sr₂) (hftr : p_ftr < 1) :
    totalOutageProb p_sr₁ p_ftr < totalOutageProb p_sr₂ p_ftr := by
  rw [totalOutageProb_eq_one_sub, totalOutageProb_eq_one_sub]
  nlinarith

/-- Probabilistic derivation of Eq. (19): on any independent product probability space `μ₁ ×ₘ μ₂`
for the satellite-to-relay and relay-to-destination hops, the end-to-end DF outage event
`(s₁ ×ˢ univ) ∪ (univ ×ˢ s₂)` has probability `totalOutageProb (μ₁.real s₁) (μ₂.real s₂)`. -/
theorem measureReal_union_prod_eq_totalOutageProb
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {s₁ : Set Ω₁} {s₂ : Set Ω₂} (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂) :
    (μ₁.prod μ₂).real (s₁ ×ˢ Set.univ ∪ Set.univ ×ˢ s₂) =
      totalOutageProb (μ₁.real s₁) (μ₂.real s₂) := by
  have hunion_eq : s₁ ×ˢ Set.univ ∪ Set.univ ×ˢ s₂ = (s₁ᶜ ×ˢ s₂ᶜ)ᶜ := by
    ext ⟨ω₁, ω₂⟩
    simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and,
      Set.mem_compl_iff, not_and, not_not]
    tauto
  rw [hunion_eq, probReal_compl_eq_one_sub (hs₁.compl.prod hs₂.compl),
    measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def,
    probReal_compl_eq_one_sub hs₁, probReal_compl_eq_one_sub hs₂,
    totalOutageProb_eq_one_sub]

/-! ### Section IV-C: FTR Ground-Link SNR and Outage Probability (Eqs. (24)–(25)) -/

/-- Instantaneous received SNR `\Lambda_d = \bar{\rho} |h_{FTR}|²` of the millimeter-wave
relay-to-destination ground link on the canonical 5-coordinate FTR sample space `FTRSample`. -/
def ftrRelayToDestSNR (p : FTRChannelParams) (ρBar : ℝ) (ω : FTRSample) : ℝ :=
  ρBar * ‖ftrBasebandChannel p ω‖ ^ 2

/-- True physical ground-link outage probability `Pr(\Lambda_d ≤ η_{th})` under the exact
baseband FTR channel measure `ftrSampleMeasure p`. -/
def ftrPhysicalOutage (p : FTRChannelParams) (ρBar η : ℝ) : ℝ :=
  (ftrSampleMeasure p).real {ω : FTRSample | ftrRelayToDestSNR p ρBar ω ≤ η}

/-- Scaled mixture coefficient `\alpha'_{FTR}(i, j, b) = \alpha_{FTR}(i, j, b) / \bar{\rho}^{b+1}`
in Eq. (24) of `arXiv:2212.06712v1`. -/
def ftrSNRAlphaWithNode (m M : ℕ) (K δ ρBar : ℝ) (i j b : ℕ) : ℝ :=
  ftrAlphaWithNode m M K δ i j b / ρBar ^ (b + 1)

/-- Scaled rate parameter `\beta'_{FTR}(i, j) = \beta_{FTR}(i, j) / \bar{\rho}` in Eq. (24) of
`arXiv:2212.06712v1`. -/
def ftrSNRBetaWithNode (m : ℕ) (K δ ρBar : ℝ) (j : ℕ) : ℝ :=
  ftrBetaWithNode m K δ j / ρBar

/-- Scaled FTR ground-link SNR PDF `f_{\Lambda_d}(x) = (1/\bar{\rho}) f_{|H_{FTR}|²}(x/\bar{\rho})`
parameterized by quadrature node family `δ` (Eq. (24) of `arXiv:2212.06712v1`). -/
def ftrSNRPDFWithNodes (m M : ℕ) (K : ℝ) (δ : ℕ → ℝ) (ρBar x : ℝ) : ℝ :=
  if 0 ≤ x then
    ∑ i ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 2, ∑ b ∈ Finset.range m,
      ftrSNRAlphaWithNode m M K (δ i) ρBar i j b * x ^ b *
        Real.exp (-ftrSNRBetaWithNode m K (δ i) ρBar j * x)
  else 0

/-- Ground-link SNR PDF `f_{\Lambda_d}(x)` using the Romero–Jerez nodes `ftrNodeApprox`. -/
def ftrSNRPDFApprox (p : FTRChannelParams) (ρBar x : ℝ) : ℝ :=
  ftrSNRPDFWithNodes p.m (ftrM p.K p.Δ) p.K (ftrNodeApprox p.Δ (ftrM p.K p.Δ)) ρBar x

/-- Literal ground-link SNR PDF `f_{\Lambda_d}(x)` from Eq. (24) using `ftrNodePaper`. -/
def ftrSNRPDFPaper (p : FTRChannelParams) (ρBar x : ℝ) : ℝ :=
  ftrSNRPDFWithNodes p.m (ftrM p.K p.Δ) p.K (ftrNodePaper p.Δ (ftrM p.K p.Δ)) ρBar x

/-- Exact scaling identity `f_{\Lambda_d}(x) = (1/\bar{\rho}) f_{|H_{FTR}|²}(x/\bar{\rho})`
for Eq. (24) when `0 < \bar{\rho}`. -/
theorem ftrSNRPDFWithNodes_eq_scale (m M : ℕ) (K : ℝ) (δ : ℕ → ℝ)
    {ρBar : ℝ} (hρ : 0 < ρBar) (x : ℝ) :
    ftrSNRPDFWithNodes m M K δ ρBar x =
      (1 / ρBar) * ftrSqPDFWithNodes m M K δ (x / ρBar) := by
  rw [ftrSNRPDFWithNodes, ftrSqPDFWithNodes_def]
  have hcond : (0 ≤ x) ↔ (0 ≤ x / ρBar) := ⟨fun hx ↦ div_nonneg hx hρ.le,
    fun hx ↦ (div_nonneg_iff.mp hx).elim (fun h ↦ h.1) (fun h ↦ by linarith)⟩
  by_cases hx : 0 ≤ x
  · have hx' : 0 ≤ x / ρBar := hcond.mp hx
    rw [ite_eq_left hx, ite_eq_left hx', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [ftrSNRAlphaWithNode, ftrSNRBetaWithNode, div_pow, pow_succ]
    have hpow : ρBar ^ b * ρBar ≠ 0 := (mul_pos (pow_pos hρ b) hρ).ne'
    have hexp : -(ftrBetaWithNode m K (δ i) j / ρBar) * x =
        -ftrBetaWithNode m K (δ i) j * (x / ρBar) := by ring
    rw [hexp]
    field_simp
  · have hx' : ¬ 0 ≤ x / ρBar := fun h ↦ hx (hcond.mpr h)
    rw [ite_eq_right hx, ite_eq_right hx', mul_zero]

/-- Vanishing of `ftrSNRPDFApprox p ρBar x` for `x < 0`. -/
@[simp]
theorem ftrSNRPDFApprox_of_neg (p : FTRChannelParams) (ρBar : ℝ) {x : ℝ} (hx : x < 0) :
    ftrSNRPDFApprox p ρBar x = 0 :=
  ite_eq_right (not_le.mpr hx)

/-- Nonnegativity of `ftrSNRPDFApprox p ρBar x` whenever `ftrM p.K p.Δ ≤ 4` and `0 < ρBar`. -/
theorem ftrSNRPDFApprox_nonneg (p : FTRChannelParams) (hM4 : ftrM p.K p.Δ ≤ 4)
    {ρBar : ℝ} (hρ : 0 < ρBar) (x : ℝ) :
    0 ≤ ftrSNRPDFApprox p ρBar x := by
  rw [ftrSNRPDFApprox, ftrSNRPDFWithNodes_eq_scale _ _ _ _ hρ]
  exact mul_nonneg (one_div_nonneg.mpr hρ.le) (ftrSqPDFApprox_nonneg_of_le_four p hM4 _)

/-- Measurability of `ftrSNRPDFApprox p ρBar`. -/
@[fun_prop]
theorem measurable_ftrSNRPDFApprox (p : FTRChannelParams) (ρBar : ℝ) :
    Measurable (ftrSNRPDFApprox p ρBar) := by
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    Finset.measurable_sum _ fun b _ ↦ ?_
  exact (measurable_const.mul (measurable_id.pow_const b)).mul
    (Real.measurable_exp.comp (measurable_const.mul measurable_id))

/-- Borel probability measure on `ℝ` with density `ftrSNRPDFApprox p ρBar`. -/
def ftrApproxSNRMeasure (p : FTRChannelParams) (ρBar : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (ftrSNRPDFApprox p ρBar x)

/-- Pushforward of `ftrApproxSqMeasure p` under `x ↦ ρBar * x` equals
`ftrApproxSNRMeasure p ρBar`, and `ftrApproxSNRMeasure p ρBar` is a Borel probability measure
whenever `ftrM p.K p.Δ ≤ 4` and `0 < ρBar`. -/
theorem ftrApproxSNRMeasure_eq_map (p : FTRChannelParams) (hM4 : ftrM p.K p.Δ ≤ 4)
    {ρBar : ℝ} (hρ : 0 < ρBar) :
    IsProbabilityMeasure (ftrApproxSNRMeasure p ρBar) ∧
      (ftrApproxSqMeasure p).map (fun x : ℝ ↦ ρBar * x) = ftrApproxSNRMeasure p ρBar := by
  have hprob_sq : IsProbabilityMeasure (ftrApproxSqMeasure p) :=
    isProbabilityMeasure_ftrApproxSqMeasure p hM4
  have hint_sq : Integrable (ftrSqPDFApprox p) volume :=
    TauCeti.Probability.integrable_of_eq_withDensity
      (ν := ftrApproxSqMeasure p) rfl
      (measurable_ftrSqPDFWithNodes _ _ _ _).aemeasurable
      (Filter.Eventually.of_forall (ftrSqPDFApprox_nonneg_of_le_four p hM4))
  let μ := ftrApproxSqMeasure p
  let ν := ftrApproxSNRMeasure p ρBar
  have hzero_μ : μ (Set.Iic 0) = 0 := by
    rw [show μ = volume.withDensity fun x ↦ ENNReal.ofReal (ftrSqPDFApprox p x) from rfl,
      withDensity_apply _ measurableSet_Iic]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ)),
      ae_restrict_mem measurableSet_Iic] with x hne hle
    simp [ftrSqPDFApprox_of_neg p (lt_of_le_of_ne hle hne)]
  have hzero_ν : ∀ y ≤ 0, ν (Set.Iic y) = 0 := by
    intro y hy
    rw [show ν = volume.withDensity fun x ↦ ENNReal.ofReal (ftrSNRPDFApprox p ρBar x) from rfl,
      withDensity_apply _ measurableSet_Iic]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ)),
      ae_restrict_mem measurableSet_Iic] with t hne hle
    simp [ftrSNRPDFApprox_of_neg p ρBar (lt_of_le_of_ne (hle.trans hy) hne)]
  have hint_ν : Integrable (ftrSNRPDFApprox p ρBar) volume := by
    have hrew : ftrSNRPDFApprox p ρBar = fun t : ℝ ↦ (1 / ρBar) * ftrSqPDFApprox p (t / ρBar) :=
      funext (ftrSNRPDFWithNodes_eq_scale _ _ _ _ hρ)
    rw [hrew]
    exact (hint_sq.comp_div hρ.ne').const_mul _
  have heq_Iic : ∀ y : ℝ, (μ.map (fun x : ℝ ↦ ρBar * x)) (Set.Iic y) = ν (Set.Iic y) := by
    intro y
    rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
    rcases le_or_gt y 0 with hy | hy
    · have hpre : (fun x : ℝ ↦ ρBar * x) ⁻¹' Set.Iic y ⊆ Set.Iic 0 := by
        intro x hx
        rw [Set.mem_preimage, Set.mem_Iic] at hx
        by_contra hlt
        linarith [mul_pos hρ (not_le.mp hlt)]
      rw [measure_mono_null hpre hzero_μ, hzero_ν y hy]
    · have hpre : (fun x : ℝ ↦ ρBar * x) ⁻¹' Set.Iic y = Set.Iic (y / ρBar) := by
        ext x
        simp [mul_comm ρBar x, le_div_iff₀ hρ]
      rw [hpre,
        show μ = volume.withDensity fun x ↦ ENNReal.ofReal (ftrSqPDFApprox p x) from rfl,
        show ν = volume.withDensity fun x ↦ ENNReal.ofReal (ftrSNRPDFApprox p ρBar x) from rfl,
        withDensity_apply _ measurableSet_Iic,
        withDensity_apply _ measurableSet_Iic,
        ← ofReal_integral_eq_lintegral_ofReal hint_sq.integrableOn
          (ae_restrict_of_forall_mem measurableSet_Iic fun x _ ↦
            ftrSqPDFApprox_nonneg_of_le_four p hM4 x),
        ← ofReal_integral_eq_lintegral_ofReal hint_ν.integrableOn
          (ae_restrict_of_forall_mem measurableSet_Iic fun t _ ↦
            ftrSNRPDFApprox_nonneg p hM4 hρ t)]
      congr 1
      have hdiv_pos : 0 < y / ρBar := div_pos hy hρ
      rw [← Set.Iic_union_Ioc_eq_Iic hdiv_pos.le, ← Set.Iic_union_Ioc_eq_Iic hy.le,
        setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hint_sq.integrableOn hint_sq.integrableOn,
        setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hint_ν.integrableOn hint_ν.integrableOn]
      have hz1 : ∫ x in Set.Iic (0 : ℝ), ftrSqPDFApprox p x = 0 := by
        have hae : ftrSqPDFApprox p =ᵐ[volume.restrict (Set.Iic 0)] fun _ ↦ (0 : ℝ) := by
          filter_upwards [ae_restrict_mem measurableSet_Iic,
            ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with x hx hne
          simp [ftrSqPDFApprox_of_neg p (lt_of_le_of_ne hx hne)]
        rw [integral_congr_ae hae, integral_zero]
      have hz2 : ∫ t in Set.Iic (0 : ℝ), ftrSNRPDFApprox p ρBar t = 0 := by
        have hae : ftrSNRPDFApprox p ρBar =ᵐ[volume.restrict (Set.Iic 0)] fun _ ↦ (0 : ℝ) := by
          filter_upwards [ae_restrict_mem measurableSet_Iic,
            ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with t ht hne
          simp [ftrSNRPDFApprox_of_neg p ρBar (lt_of_le_of_ne ht hne)]
        rw [integral_congr_ae hae, integral_zero]
      rw [hz1, hz2, zero_add, zero_add, ← intervalIntegral.integral_of_le hdiv_pos.le,
        ← intervalIntegral.integral_of_le hy.le]
      have hrew : ∀ u : ℝ, (∫ t in (0 : ℝ)..u, ftrSNRPDFApprox p ρBar t) =
          ∫ t in (0 : ℝ)..u, (1 / ρBar) * ftrSqPDFApprox p (t / ρBar) := fun u ↦
        intervalIntegral.integral_congr fun t _ ↦ ftrSNRPDFWithNodes_eq_scale _ _ _ _ hρ t
      rw [hrew y, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_div (ftrSqPDFApprox p) hρ.ne', zero_div, one_div,
        smul_eq_mul, inv_mul_cancel_left₀ hρ.ne']
  have huniv : ν Set.univ = 1 := by
    have htend : Filter.Tendsto (fun n : ℕ ↦ ν (Set.Iic (n : ℝ)))
        Filter.atTop (nhds (ν (⋃ n : ℕ, Set.Iic (n : ℝ)))) :=
      tendsto_measure_iUnion_atTop fun n m hnm ↦ Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hnm)
    have hunion : (⋃ n : ℕ, Set.Iic (n : ℝ)) = Set.univ :=
      Set.iUnion_eq_univ_iff.mpr fun y ↦ exists_nat_ge y
    have hlim2 : Filter.Tendsto (fun n : ℕ ↦ (μ.map (fun x : ℝ ↦ ρBar * x)) (Set.Iic (n : ℝ)))
        Filter.atTop (nhds 1) := by
      have h' : Filter.Tendsto (fun n : ℕ ↦ (μ.map (fun x : ℝ ↦ ρBar * x)) (Set.Iic (n : ℝ)))
          Filter.atTop (nhds ((μ.map (fun x : ℝ ↦ ρBar * x)) (⋃ n : ℕ, Set.Iic (n : ℝ)))) :=
        tendsto_measure_iUnion_atTop fun n m hnm ↦ Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hnm)
      rw [hunion, Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
        measure_univ] at h'
      exact h'
    rw [hunion] at htend
    simp_rw [heq_Iic] at hlim2
    exact tendsto_nhds_unique htend hlim2
  have _ : IsProbabilityMeasure ν := ⟨huniv⟩
  exact ⟨inferInstance, Measure.ext_of_Iic _ _ heq_Iic⟩

/-- `ftrApproxSNRMeasure p ρBar` is a Borel probability measure whenever `ftrM p.K p.Δ ≤ 4`
and `0 < ρBar`. -/
theorem isProbabilityMeasure_ftrApproxSNRMeasure (p : FTRChannelParams)
    (hM4 : ftrM p.K p.Δ ≤ 4) {ρBar : ℝ} (hρ : 0 < ρBar) :
    IsProbabilityMeasure (ftrApproxSNRMeasure p ρBar) :=
  (ftrApproxSNRMeasure_eq_map p hM4 hρ).1

/-- Closed-form Newton–Cotes FTR ground-link outage formula (Eq. (25) of `arXiv:2212.06712v1`)
parameterized by quadrature node family `δ`. -/
def ftrOutageWithNodes (m M : ℕ) (K : ℝ) (δ : ℕ → ℝ) (ρBar η : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 2, ∑ b ∈ Finset.range m,
    (ftrSNRAlphaWithNode m M K (δ i) ρBar i j b /
      (ftrSNRBetaWithNode m K (δ i) ρBar j) ^ (b + 1)) *
      TauCeti.lowerIncompleteGamma ((b + 1 : ℕ) : ℝ)
        (ftrSNRBetaWithNode m K (δ i) ρBar j * η)

/-- Closed-form FTR ground-link outage probability using the Romero–Jerez nodes
`ftrNodeApprox`. -/
def ftrOutageApprox (p : FTRChannelParams) (ρBar η : ℝ) : ℝ :=
  ftrOutageWithNodes p.m (ftrM p.K p.Δ) p.K (ftrNodeApprox p.Δ (ftrM p.K p.Δ)) ρBar η

/-- Literal closed-form FTR ground-link outage expression from Eq. (25) using
`ftrNodePaper`. -/
def ftrOutagePaper (p : FTRChannelParams) (ρBar η : ℝ) : ℝ :=
  ftrOutageWithNodes p.m (ftrM p.K p.Δ) p.K (ftrNodePaper p.Δ (ftrM p.K p.Δ)) ρBar η

/-- Exact integral derivation of Eq. (25): for `0 ≤ η`, `0 < ρBar`, `m ≥ 1`, `K ≥ 0`, and
`|δ i| ≤ 1`, integrating `ftrSNRPDFWithNodes` on `[0, η]` yields `ftrOutageWithNodes`. -/
theorem ftrOutageWithNodes_eq_integral {m M : ℕ} (hm : 1 ≤ m) {K : ℝ} (hK : 0 ≤ K)
    {δ : ℕ → ℝ} (hδ : ∀ i ∈ Finset.Icc 1 M, |δ i| ≤ 1)
    {ρBar : ℝ} (hρ : 0 < ρBar) {η : ℝ} (hη : 0 ≤ η) :
    (∫ x in (0 : ℝ)..η, ftrSNRPDFWithNodes m M K δ ρBar x) =
      ftrOutageWithNodes m M K δ ρBar η := by
  have hbeta_pos : ∀ i ∈ Finset.Icc 1 M, ∀ j : ℕ,
      0 < ftrSNRBetaWithNode m K (δ i) ρBar j := by
    intro i hi j
    have h1d : 0 ≤ 1 + (-1 : ℝ) ^ j * δ i := by
      rcases neg_one_pow_eq_or ℝ j with hj | hj <;> rw [hj] <;> linarith [abs_le.mp (hδ i hi)]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hden_pos : 0 < K * (1 + (-1 : ℝ) ^ j * δ i) + (m : ℝ) := by nlinarith
    rw [ftrSNRBetaWithNode, ftrBetaWithNode_def]
    exact div_pos (div_pos (mul_pos (by linarith) hm_pos) hden_pos) hρ
  have hcongr : (∫ x in (0 : ℝ)..η, ftrSNRPDFWithNodes m M K δ ρBar x) =
      ∫ x in (0 : ℝ)..η,
        ∑ i ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 2, ∑ b ∈ Finset.range m,
          ftrSNRAlphaWithNode m M K (δ i) ρBar i j b *
            (x ^ b * Real.exp (-ftrSNRBetaWithNode m K (δ i) ρBar j * x)) := by
    rw [intervalIntegral.integral_of_le hη, intervalIntegral.integral_of_le hη]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [ftrSNRPDFWithNodes, ite_eq_left hx.1.le]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hint : ∀ i j b : ℕ, IntervalIntegrable (fun x : ℝ ↦
      ftrSNRAlphaWithNode m M K (δ i) ρBar i j b *
        (x ^ b * Real.exp (-ftrSNRBetaWithNode m K (δ i) ρBar j * x))) volume 0 η :=
    fun _ _ _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 η
  rw [hcongr, intervalIntegral_sum_finset' (Finset.Icc 1 M) _ 0 η fun i _ ↦
    intervalIntegrable_sum_finset' (Finset.Icc 1 2) _ 0 η fun j _ ↦
    intervalIntegrable_sum_finset' (Finset.range m) _ 0 η fun b _ ↦ hint i j b]
  unfold ftrOutageWithNodes
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [intervalIntegral_sum_finset' (Finset.Icc 1 2) _ 0 η fun j _ ↦
    intervalIntegrable_sum_finset' (Finset.range m) _ 0 η fun b _ ↦ hint i j b]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral_sum_finset' (Finset.range m) _ 0 η fun b _ ↦ hint i j b]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [intervalIntegral.integral_const_mul,
    integral_pow_mul_exp_neg_zero_to b (hbeta_pos i hi j) hη]
  ring

/-- Exact equality between `(ftrApproxSNRMeasure p ρBar).real (Set.Iic η)` and
`ftrOutageApprox p ρBar η` whenever `ftrM p.K p.Δ ≤ 4` and `0 < ρBar`. -/
theorem ftrOutageApprox_eq_measureReal (p : FTRChannelParams)
    (hM4 : ftrM p.K p.Δ ≤ 4) {ρBar : ℝ} (hρ : 0 < ρBar) (η : ℝ) :
    (ftrApproxSNRMeasure p ρBar).real (Set.Iic η) = ftrOutageApprox p ρBar η := by
  have _ : IsProbabilityMeasure (ftrApproxSNRMeasure p ρBar) :=
    isProbabilityMeasure_ftrApproxSNRMeasure p hM4 hρ
  rcases le_or_gt η 0 with hη | hη
  · have hzero_m : ftrApproxSNRMeasure p ρBar (Set.Iic η) = 0 := by
      rw [ftrApproxSNRMeasure, withDensity_apply _ measurableSet_Iic]
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ)),
        ae_restrict_mem measurableSet_Iic] with x hne hle
      simp [ftrSNRPDFApprox_of_neg p ρBar (lt_of_le_of_ne (hle.trans hη) hne)]
    have hzero_o : ftrOutageApprox p ρBar η = 0 := by
      unfold ftrOutageApprox ftrOutageWithNodes
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
        Finset.sum_eq_zero fun b _ ↦ ?_
      have hδ : |ftrNodeApprox p.Δ (ftrM p.K p.Δ) i| ≤ 1 := by
        rw [ftrNodeApprox_def, abs_mul, abs_of_nonneg p.delta_nonneg]
        exact (mul_le_of_le_one_right p.delta_nonneg (Real.abs_cos_le_one _)).trans p.delta_le_one
      have h1d : 0 ≤ 1 + (-1 : ℝ) ^ j * ftrNodeApprox p.Δ (ftrM p.K p.Δ) i := by
        rcases neg_one_pow_eq_or ℝ j with hj | hj <;> rw [hj] <;> linarith [abs_le.mp hδ]
      have hden_pos :
          0 < p.K * (1 + (-1 : ℝ) ^ j * ftrNodeApprox p.Δ (ftrM p.K p.Δ) i) + p.m := by
        nlinarith [p.K_pos, p.m_pos]
      have hbeta_pos :
          0 < ftrSNRBetaWithNode p.m p.K (ftrNodeApprox p.Δ (ftrM p.K p.Δ) i) ρBar j := by
        rw [ftrSNRBetaWithNode, ftrBetaWithNode_def]
        exact div_pos (div_pos (mul_pos (by linarith [p.K_pos]) p.m_pos) hden_pos) hρ
      rw [TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right _
        (mul_nonpos_of_nonneg_of_nonpos hbeta_pos.le hη), mul_zero]
    rw [measureReal_def, hzero_m, ENNReal.toReal_zero, hzero_o]
  · have _ : IsProbabilityMeasure (ftrApproxSqMeasure p) :=
      isProbabilityMeasure_ftrApproxSqMeasure p hM4
    have hint_sq : Integrable (ftrSqPDFApprox p) volume :=
      TauCeti.Probability.integrable_of_eq_withDensity
        (ν := ftrApproxSqMeasure p) rfl
        (measurable_ftrSqPDFWithNodes _ _ _ _).aemeasurable
        (Filter.Eventually.of_forall (ftrSqPDFApprox_nonneg_of_le_four p hM4))
    have hint_all : Integrable (ftrSNRPDFApprox p ρBar) volume := by
      have hrew : ftrSNRPDFApprox p ρBar =
          fun t : ℝ ↦ (1 / ρBar) * ftrSqPDFApprox p (t / ρBar) :=
        funext (ftrSNRPDFWithNodes_eq_scale _ _ _ _ hρ)
      rw [hrew]
      exact (hint_sq.comp_div hρ.ne').const_mul _
    rw [ftrApproxSNRMeasure, measureReal_def, withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hint_all.integrableOn
        (Filter.Eventually.of_forall (ftrSNRPDFApprox_nonneg p hM4 hρ)),
      ENNReal.toReal_ofReal (integral_nonneg (ftrSNRPDFApprox_nonneg p hM4 hρ)),
      ← Set.Iic_union_Ioc_eq_Iic hη.le,
      setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hint_all.integrableOn hint_all.integrableOn]
    have hzero : ∫ x in Set.Iic (0 : ℝ), ftrSNRPDFApprox p ρBar x = 0 := by
      have hae : ftrSNRPDFApprox p ρBar =ᵐ[volume.restrict (Set.Iic 0)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Iic,
          ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with x hx hne
        simp [ftrSNRPDFApprox_of_neg p ρBar (lt_of_le_of_ne hx hne)]
      rw [integral_congr_ae hae, integral_zero]
    rw [hzero, zero_add, ← intervalIntegral.integral_of_le hη.le]
    exact ftrOutageWithNodes_eq_integral p.hm p.K_pos.le
      (fun i _ ↦ by
        rw [ftrNodeApprox_def, abs_mul, abs_of_nonneg p.delta_nonneg]
        exact (mul_le_of_le_one_right p.delta_nonneg (Real.abs_cos_le_one _)).trans p.delta_le_one)
      hρ hη.le

/-- Strict upper bound `ftrOutageApprox p ρBar η < 1` whenever `ftrM p.K p.Δ ≤ 4` and
`0 < ρBar`. -/
theorem ftrOutageApprox_lt_one (p : FTRChannelParams) (hM4 : ftrM p.K p.Δ ≤ 4)
    {ρBar : ℝ} (hρ : 0 < ρBar) (η : ℝ) :
    ftrOutageApprox p ρBar η < 1 := by
  let M : ℕ := ftrM p.K p.Δ
  have hM1 : 1 ≤ M := one_le_ftrM p.K p.Δ
  have hK1_pos : 0 < p.K + 1 := by linarith [p.K_pos]
  have hδ : ∀ i ∈ Finset.Icc 1 M, |ftrNodeApprox p.Δ M i| ≤ 1 := fun i _ ↦ by
    rw [ftrNodeApprox_def, abs_mul, abs_of_nonneg p.delta_nonneg]
    exact (mul_le_of_le_one_right p.delta_nonneg (Real.abs_cos_le_one _)).trans p.delta_le_one
  have heq_w : ∀ i ∈ Finset.Icc 1 M, ∀ j ∈ Finset.Icc 1 2,
      (∑ b ∈ Finset.range p.m,
        (ftrSNRAlphaWithNode p.m M p.K (ftrNodeApprox p.Δ M i) ρBar i j b /
          (ftrSNRBetaWithNode p.m p.K (ftrNodeApprox p.Δ M i) ρBar j) ^ (b + 1)) *
          Real.Gamma ((b + 1 : ℕ) : ℝ)) = ftrWeight M i := by
    intro i hi j _
    have hi' := Finset.mem_Icc.mp hi
    have h1d : 0 ≤ 1 + (-1 : ℝ) ^ j * ftrNodeApprox p.Δ M i := by
      rcases neg_one_pow_eq_or ℝ j with hj | hj <;> rw [hj] <;> linarith [abs_le.mp (hδ i hi)]
    have hden_pos : 0 < p.K * (1 + (-1 : ℝ) ^ j * ftrNodeApprox p.Δ M i) + (p.m : ℝ) := by
      nlinarith [p.K_pos, p.m_pos]
    have hterm_b : ∀ b ∈ Finset.range p.m,
        (ftrSNRAlphaWithNode p.m M p.K (ftrNodeApprox p.Δ M i) ρBar i j b /
          (ftrSNRBetaWithNode p.m p.K (ftrNodeApprox p.Δ M i) ρBar j) ^ (b + 1)) *
          Real.Gamma ((b + 1 : ℕ) : ℝ) =
        ftrWeight M i * ((Nat.choose (p.m - 1) b : ℝ) *
          (p.K * (1 + (-1 : ℝ) ^ j * ftrNodeApprox p.Δ M i)) ^ b *
          (p.m : ℝ) ^ (p.m - 1 - b) /
          (p.K * (1 + (-1 : ℝ) ^ j * ftrNodeApprox p.Δ M i) + (p.m : ℝ)) ^ (p.m - 1)) := by
      intro b hb
      have hb_lt : b < p.m := Finset.mem_range.mp hb
      unfold ftrSNRAlphaWithNode ftrSNRBetaWithNode
      rw [ftrAlphaWithNode_def, ftrBetaWithNode_def, ftrWeight_def]
      have hgam_ne : Real.Gamma ((b + 1 : ℕ) : ℝ) ≠ 0 :=
        (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos b))).ne'
      have h2M1 : 2 * (M : ℝ) - 1 ≠ 0 := by
        have : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM1
        linarith
      have hgam1 : Real.Gamma ((2 * M - i + 1 : ℕ) : ℝ) ≠ 0 :=
        (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _))).ne'
      have hgam2 : Real.Gamma (i : ℝ) ≠ 0 :=
        (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hi'.1)).ne'
      have hmpow : (p.m : ℝ) ^ p.m = (p.m : ℝ) ^ (p.m - 1 - b) * (p.m : ℝ) ^ (b + 1) := by
        rw [← pow_add, show p.m - 1 - b + (b + 1) = p.m by omega]
      have hdenpow :
          (p.K * (1 + (-1 : ℝ) ^ j * ftrNodeApprox p.Δ M i) + (p.m : ℝ)) ^ (p.m + b) =
          (p.K * (1 + (-1 : ℝ) ^ j * ftrNodeApprox p.Δ M i) + (p.m : ℝ)) ^ (p.m - 1) *
            (p.K * (1 + (-1 : ℝ) ^ j * ftrNodeApprox p.Δ M i) + (p.m : ℝ)) ^ (b + 1) := by
        rw [← pow_add, show p.m - 1 + (b + 1) = p.m + b by omega]
      have hnumpow : ((p.K + 1) * (p.m : ℝ)) ^ (b + 1) =
          (p.K + 1) ^ (b + 1) * (p.m : ℝ) ^ (b + 1) := mul_pow _ _ _
      rw [div_pow, div_pow, hnumpow, hmpow, hdenpow]
      field_simp [hρ.ne', p.m_pos.ne', hK1_pos.ne', hden_pos.ne']
    rw [Finset.sum_congr rfl hterm_b, ← Finset.mul_sum, ← Finset.sum_div]
    have hbin := add_pow (p.K * (1 + (-1 : ℝ) ^ j * ftrNodeApprox p.Δ M i)) (p.m : ℝ) (p.m - 1)
    have hsum : ∑ b ∈ Finset.range p.m,
        (Nat.choose (p.m - 1) b : ℝ) *
          (p.K * (1 + (-1 : ℝ) ^ j * ftrNodeApprox p.Δ M i)) ^ b *
          (p.m : ℝ) ^ (p.m - 1 - b) =
        (p.K * (1 + (-1 : ℝ) ^ j * ftrNodeApprox p.Δ M i) + (p.m : ℝ)) ^ (p.m - 1) := by
      nth_rw 1 [← Nat.sub_add_cancel p.hm]
      rw [hbin]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    rw [hsum, div_self (pow_pos hden_pos _).ne', mul_one]
  have hterm_lt : ∀ i ∈ Finset.Icc 1 M, ∀ j ∈ Finset.Icc 1 2,
      (∑ b ∈ Finset.range p.m,
        (ftrSNRAlphaWithNode p.m M p.K (ftrNodeApprox p.Δ M i) ρBar i j b /
          (ftrSNRBetaWithNode p.m p.K (ftrNodeApprox p.Δ M i) ρBar j) ^ (b + 1)) *
          TauCeti.lowerIncompleteGamma ((b + 1 : ℕ) : ℝ)
            (ftrSNRBetaWithNode p.m p.K (ftrNodeApprox p.Δ M i) ρBar j * η)) ≤
        ftrWeight M i := by
    intro i hi j hj
    have hi' := Finset.mem_Icc.mp hi
    have hw := ftrWeight_nonneg_of_le_four hM1 hM4 hi'.1 (by omega)
    have h1d : 0 ≤ 1 + (-1 : ℝ) ^ j * ftrNodeApprox p.Δ M i := by
      rcases neg_one_pow_eq_or ℝ j with hj' | hj' <;> rw [hj'] <;> linarith [abs_le.mp (hδ i hi)]
    have hc_nn : 0 ≤ p.K * (1 + (-1 : ℝ) ^ j * ftrNodeApprox p.Δ M i) :=
      mul_nonneg p.K_pos.le h1d
    have hden_pos : 0 < p.K * (1 + (-1 : ℝ) ^ j * ftrNodeApprox p.Δ M i) + (p.m : ℝ) := by
      linarith [p.m_pos]
    have hbeta_pos : 0 < ftrSNRBetaWithNode p.m p.K (ftrNodeApprox p.Δ M i) ρBar j := by
      rw [ftrSNRBetaWithNode, ftrBetaWithNode_def]
      exact div_pos (div_pos (mul_pos hK1_pos p.m_pos) hden_pos) hρ
    have hle_sum : (∑ b ∈ Finset.range p.m,
        (ftrSNRAlphaWithNode p.m M p.K (ftrNodeApprox p.Δ M i) ρBar i j b /
          (ftrSNRBetaWithNode p.m p.K (ftrNodeApprox p.Δ M i) ρBar j) ^ (b + 1)) *
          TauCeti.lowerIncompleteGamma ((b + 1 : ℕ) : ℝ)
            (ftrSNRBetaWithNode p.m p.K (ftrNodeApprox p.Δ M i) ρBar j * η)) ≤
        ∑ b ∈ Finset.range p.m,
          (ftrSNRAlphaWithNode p.m M p.K (ftrNodeApprox p.Δ M i) ρBar i j b /
            (ftrSNRBetaWithNode p.m p.K (ftrNodeApprox p.Δ M i) ρBar j) ^ (b + 1)) *
            Real.Gamma ((b + 1 : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun b _ ↦ ?_
      have hα_nn : 0 ≤ ftrSNRAlphaWithNode p.m M p.K (ftrNodeApprox p.Δ M i) ρBar i j b := by
        rw [ftrSNRAlphaWithNode]
        refine div_nonneg ?_ (pow_pos hρ _).le
        rw [ftrAlphaWithNode_def]
        have h2M1 : 2 * (M : ℝ) - 1 ≠ 0 := by
          have : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM1
          linarith
        have hgam1 : Real.Gamma ((2 * M - i + 1 : ℕ) : ℝ) ≠ 0 :=
          (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _))).ne'
        have hgam2 : Real.Gamma (i : ℝ) ≠ 0 :=
          (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hi'.1)).ne'
        have hgam_b : Real.Gamma ((b + 1 : ℕ) : ℝ) ≠ 0 :=
          (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos b))).ne'
        have hrew : ((p.m : ℝ) ^ p.m * (p.K + 1) ^ (b + 1) * (-1 : ℝ) ^ i *
            (p.K * (1 + (-1 : ℝ) ^ j * ftrNodeApprox p.Δ M i)) ^ b *
            (Nat.choose (p.m - 1) b : ℝ) * ftrQuadratureIntegral M i) /
            ((p.K * (1 + (-1 : ℝ) ^ j * ftrNodeApprox p.Δ M i) + p.m) ^ (p.m + b) *
              (2 * (M : ℝ) - 1) * Real.Gamma ((2 * M - i + 1 : ℕ) : ℝ) *
              Real.Gamma (i : ℝ) * Real.Gamma ((b + 1 : ℕ) : ℝ)) =
            ftrWeight M i * (((p.m : ℝ) ^ p.m * (p.K + 1) ^ (b + 1) *
              (p.K * (1 + (-1 : ℝ) ^ j * ftrNodeApprox p.Δ M i)) ^ b *
              (Nat.choose (p.m - 1) b : ℝ)) /
              ((p.K * (1 + (-1 : ℝ) ^ j * ftrNodeApprox p.Δ M i) + p.m) ^ (p.m + b) *
                Real.Gamma ((b + 1 : ℕ) : ℝ))) := by
          rw [ftrWeight_def]
          field_simp
        rw [hrew]
        exact mul_nonneg hw (div_nonneg (by positivity [p.m_pos, hK1_pos, hc_nn])
          (mul_pos (pow_pos hden_pos _)
            (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos b)))).le)
      exact mul_le_mul_of_nonneg_left
        (TauCeti.lowerIncompleteGamma_le_Gamma (Nat.cast_pos.mpr (Nat.succ_pos b)) _)
        (div_nonneg hα_nn (pow_pos hbeta_pos _).le)
    exact hle_sum.trans_eq (heq_w i hi j hj)
  have hsum_w : (∑ i ∈ Finset.Icc 1 M, ∑ _j ∈ Finset.Icc 1 2, ftrWeight M i) = 1 := by
    have hinner_j : ∀ i : ℕ, (∑ _j ∈ Finset.Icc 1 2, ftrWeight M i) = 2 * ftrWeight M i := by
      intro i
      simp [two_mul]
    simp_rw [hinner_j]
    have hsplit : ∑ i ∈ Finset.Icc 1 (2 * M), ftrWeight M i =
        (∑ i ∈ Finset.Icc 1 M, ftrWeight M i) +
          ∑ i ∈ Finset.Icc (M + 1) (2 * M), ftrWeight M i := by
      have hunion : Finset.Icc 1 (2 * M) = Finset.Icc 1 M ∪ Finset.Icc (M + 1) (2 * M) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) (2 * M)) := by
        rw [Finset.disjoint_left]; intro i h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
      rw [hunion, Finset.sum_union hdisj]
    have hsymm : ∑ i ∈ Finset.Icc (M + 1) (2 * M), ftrWeight M i =
        ∑ i ∈ Finset.Icc 1 M, ftrWeight M i := by
      refine Finset.sum_bij (fun i _ ↦ 2 * M + 1 - i)
        (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
        (fun i₁ h1 i₂ h2 _ ↦ by rw [Finset.mem_Icc] at h1 h2; omega)
        (fun j hj ↦ by
          have hj' := Finset.mem_Icc.mp hj
          exact ⟨2 * M + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun i hi ↦ by
          have hi' := Finset.mem_Icc.mp hi
          have hhi : i ∈ Finset.Icc 1 (2 * M) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          rw [ftrWeight_def, ftrWeight_def]
          have hqi : ftrQuadratureIntegral M (2 * M + 1 - i) = -ftrQuadratureIntegral M i := by
            rw [ftrQuadratureIntegral_def, ftrQuadratureIntegral_def]
            have hsub := @intervalIntegral.integral_comp_sub_left ℝ _ _ 0 (2 * (M : ℝ) - 1)
              (fun u : ℝ ↦
                ∏ k ∈ (Finset.Icc 1 (2 * M)).erase (2 * M + 1 - i), (u - (k : ℝ) + 1))
              (2 * (M : ℝ) - 1)
            simp only [sub_zero, sub_self] at hsub
            rw [← hsub]
            have hprod : ∀ v : ℝ,
                (∏ k ∈ (Finset.Icc 1 (2 * M)).erase (2 * M + 1 - i),
                  ((2 * (M : ℝ) - 1 - v) - (k : ℝ) + 1)) =
                -(∏ k ∈ (Finset.Icc 1 (2 * M)).erase i, (v - (k : ℝ) + 1)) := by
              intro v
              have hbij : (∏ k ∈ (Finset.Icc 1 (2 * M)).erase (2 * M + 1 - i),
                  ((2 * (M : ℝ) - 1 - v) - (k : ℝ) + 1)) =
                  ∏ k' ∈ (Finset.Icc 1 (2 * M)).erase i, (-(v - (k' : ℝ) + 1)) := by
                refine Finset.prod_bij (fun k _ ↦ 2 * M + 1 - k)
                  (fun k hk ↦ by rw [Finset.mem_erase, Finset.mem_Icc] at hk ⊢; omega)
                  (fun k₁ h1 k₂ h2 _ ↦ by rw [Finset.mem_erase, Finset.mem_Icc] at h1 h2; omega)
                  (fun k' hk' ↦ by
                    rw [Finset.mem_erase, Finset.mem_Icc] at hk'
                    exact ⟨2 * M + 1 - k',
                      Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
                      by omega⟩)
                  (fun k hk ↦ by
                    rw [Finset.mem_erase, Finset.mem_Icc] at hk
                    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul,
                      Nat.cast_ofNat, Nat.cast_one]
                    ring)
              have hIcc : Finset.Icc 1 (2 * M) = Finset.Ico 1 (2 * M + 1) := by ext k; simp
              rw [hbij, Finset.prod_neg, Finset.card_erase_of_mem hhi, hIcc, Nat.card_Ico,
                Nat.add_sub_cancel]
              have hodd : (-1 : ℝ) ^ (2 * M - 1) = -1 := by
                have h1 : (-1 : ℝ) ^ (2 * M - 1) * (-1 : ℝ) = (-1 : ℝ) ^ (2 * M) := by
                  calc
                    (-1 : ℝ) ^ (2 * M - 1) * (-1 : ℝ)
                      = (-1 : ℝ) ^ (2 * M - 1) * (-1 : ℝ) ^ 1 := by rw [pow_one]
                    _ = (-1 : ℝ) ^ (2 * M - 1 + 1) := (pow_add _ _ _).symm
                    _ = (-1 : ℝ) ^ (2 * M) := by rw [Nat.sub_add_cancel (by omega)]
                have h2 : (-1 : ℝ) ^ (2 * M) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
                linarith
              rw [hodd, neg_one_mul]
            simp_rw [hprod, intervalIntegral.integral_neg]
          have hsign : (-1 : ℝ) ^ (2 * M + 1 - i) = -((-1 : ℝ) ^ i) := by
            have h1 : (-1 : ℝ) ^ (2 * M + 1 - i) * (-1 : ℝ) ^ i = (-1 : ℝ) ^ (2 * M + 1) := by
              rw [← pow_add, Nat.sub_add_cancel (by omega)]
            have h2 : (-1 : ℝ) ^ (2 * M + 1) = -1 := by
              rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
            have h3 : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by
              rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
            calc
              (-1 : ℝ) ^ (2 * M + 1 - i) =
                  (-1 : ℝ) ^ (2 * M + 1 - i) * ((-1 : ℝ) ^ i * (-1 : ℝ) ^ i) := by rw [h3, mul_one]
              _ = ((-1 : ℝ) ^ (2 * M + 1 - i) * (-1 : ℝ) ^ i) * (-1 : ℝ) ^ i := by ring
              _ = -((-1 : ℝ) ^ i) := by rw [h1, h2, neg_one_mul]
          rw [hqi, hsign, show 2 * M - (2 * M + 1 - i) + 1 = i by omega,
            show 2 * M + 1 - i = 2 * M - i + 1 by omega]
          ring)
    rw [← Finset.mul_sum, two_mul]
    conv_lhs => rhs; rw [← hsymm]
    rw [← hsplit, sum_ftrWeight_eq_one hM1]
  have hpos_ex : ∃ i₀ ∈ Finset.Icc 1 M, 0 < ftrWeight M i₀ := by
    have hsum_pos : 0 < ∑ i ∈ Finset.Icc 1 M, ftrWeight M i := by
      have h2 : 2 * ∑ i ∈ Finset.Icc 1 M, ftrWeight M i = 1 := by
        simpa [Finset.mul_sum, two_mul] using hsum_w
      linarith
    by_contra hnone
    push Not at hnone
    have hle0 : ∑ i ∈ Finset.Icc 1 M, ftrWeight M i ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦ hnone i hi
    linarith
  obtain ⟨i₀, hi₀, hw0_pos⟩ := hpos_ex
  have hi₀' := Finset.mem_Icc.mp hi₀
  have h1d₀ : 0 ≤ 1 + (-1 : ℝ) ^ 1 * ftrNodeApprox p.Δ M i₀ := by
    rcases neg_one_pow_eq_or ℝ 1 with hj | hj <;> rw [hj] <;> linarith [abs_le.mp (hδ i₀ hi₀)]
  have hc_nn₀ : 0 ≤ p.K * (1 + (-1 : ℝ) ^ 1 * ftrNodeApprox p.Δ M i₀) :=
    mul_nonneg p.K_pos.le h1d₀
  have hden_pos₀ : 0 < p.K * (1 + (-1 : ℝ) ^ 1 * ftrNodeApprox p.Δ M i₀) + (p.m : ℝ) := by
    linarith [p.m_pos]
  have hbeta_pos₀ : 0 < ftrSNRBetaWithNode p.m p.K (ftrNodeApprox p.Δ M i₀) ρBar 1 := by
    rw [ftrSNRBetaWithNode, ftrBetaWithNode_def]
    exact div_pos (div_pos (mul_pos hK1_pos p.m_pos) hden_pos₀) hρ
  have hstrict_i0 : (∑ j ∈ Finset.Icc 1 2, ∑ b ∈ Finset.range p.m,
      (ftrSNRAlphaWithNode p.m M p.K (ftrNodeApprox p.Δ M i₀) ρBar i₀ j b /
        (ftrSNRBetaWithNode p.m p.K (ftrNodeApprox p.Δ M i₀) ρBar j) ^ (b + 1)) *
        TauCeti.lowerIncompleteGamma ((b + 1 : ℕ) : ℝ)
          (ftrSNRBetaWithNode p.m p.K (ftrNodeApprox p.Δ M i₀) ρBar j * η)) <
      ∑ _j ∈ Finset.Icc 1 2, ftrWeight M i₀ := by
    refine Finset.sum_lt_sum (fun j hj ↦ hterm_lt i₀ hi₀ j hj)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
    refine (Finset.sum_lt_sum (fun b _ ↦ ?_) ⟨0, Finset.mem_range.mpr p.hm, ?_⟩).trans_eq
      (heq_w i₀ hi₀ 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
    · have hw := ftrWeight_nonneg_of_le_four hM1 hM4 hi₀'.1 (by omega)
      have hα_nn :
          0 ≤ ftrSNRAlphaWithNode p.m M p.K (ftrNodeApprox p.Δ M i₀) ρBar i₀ 1 b := by
        rw [ftrSNRAlphaWithNode]
        refine div_nonneg ?_ (pow_pos hρ _).le
        rw [ftrAlphaWithNode_def]
        have h2M1 : 2 * (M : ℝ) - 1 ≠ 0 := by
          have : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM1
          linarith
        have hgam1 : Real.Gamma ((2 * M - i₀ + 1 : ℕ) : ℝ) ≠ 0 :=
          (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _))).ne'
        have hgam2 : Real.Gamma (i₀ : ℝ) ≠ 0 :=
          (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hi₀'.1)).ne'
        have hgam_b : Real.Gamma ((b + 1 : ℕ) : ℝ) ≠ 0 :=
          (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos b))).ne'
        have hrew : ((p.m : ℝ) ^ p.m * (p.K + 1) ^ (b + 1) * (-1 : ℝ) ^ i₀ *
            (p.K * (1 + (-1 : ℝ) ^ 1 * ftrNodeApprox p.Δ M i₀)) ^ b *
            (Nat.choose (p.m - 1) b : ℝ) * ftrQuadratureIntegral M i₀) /
            ((p.K * (1 + (-1 : ℝ) ^ 1 * ftrNodeApprox p.Δ M i₀) + p.m) ^ (p.m + b) *
              (2 * (M : ℝ) - 1) * Real.Gamma ((2 * M - i₀ + 1 : ℕ) : ℝ) *
              Real.Gamma (i₀ : ℝ) * Real.Gamma ((b + 1 : ℕ) : ℝ)) =
            ftrWeight M i₀ * (((p.m : ℝ) ^ p.m * (p.K + 1) ^ (b + 1) *
              (p.K * (1 + (-1 : ℝ) ^ 1 * ftrNodeApprox p.Δ M i₀)) ^ b *
              (Nat.choose (p.m - 1) b : ℝ)) /
              ((p.K * (1 + (-1 : ℝ) ^ 1 * ftrNodeApprox p.Δ M i₀) + p.m) ^ (p.m + b) *
                Real.Gamma ((b + 1 : ℕ) : ℝ))) := by
          rw [ftrWeight_def]
          field_simp
        rw [hrew]
        exact mul_nonneg hw (div_nonneg (by positivity [p.m_pos, hK1_pos, hc_nn₀])
          (mul_pos (pow_pos hden_pos₀ _)
            (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos b)))).le)
      exact mul_le_mul_of_nonneg_left
        (TauCeti.lowerIncompleteGamma_le_Gamma (Nat.cast_pos.mpr (Nat.succ_pos b)) _)
        (div_nonneg hα_nn (pow_pos hbeta_pos₀ _).le)
    · have hcoeff_pos : 0 <
          ftrSNRAlphaWithNode p.m M p.K (ftrNodeApprox p.Δ M i₀) ρBar i₀ 1 0 /
            (ftrSNRBetaWithNode p.m p.K (ftrNodeApprox p.Δ M i₀) ρBar 1) ^ (0 + 1) := by
        rw [ftrSNRAlphaWithNode, ftrSNRBetaWithNode, ftrAlphaWithNode_def, ftrBetaWithNode_def]
        have h2M1 : 2 * (M : ℝ) - 1 ≠ 0 := by
          have : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM1
          linarith
        have hgam1 : Real.Gamma ((2 * M - i₀ + 1 : ℕ) : ℝ) ≠ 0 :=
          (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _))).ne'
        have hgam2 : Real.Gamma (i₀ : ℝ) ≠ 0 :=
          (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hi₀'.1)).ne'
        have hmpow : (p.m : ℝ) ^ p.m = (p.m : ℝ) ^ (p.m - 1) * (p.m : ℝ) := by
          nth_rw 3 [← pow_one (p.m : ℝ)]
          rw [← pow_add, Nat.sub_add_cancel p.hm]
        have hdenpow :
            (p.K * (1 + (-1 : ℝ) ^ 1 * ftrNodeApprox p.Δ M i₀) + (p.m : ℝ)) ^ (p.m + 0) =
            (p.K * (1 + (-1 : ℝ) ^ 1 * ftrNodeApprox p.Δ M i₀) + (p.m : ℝ)) ^ (p.m - 1) *
              (p.K * (1 + (-1 : ℝ) ^ 1 * ftrNodeApprox p.Δ M i₀) + (p.m : ℝ)) := by
          rw [add_zero]
          nth_rw 3 [← pow_one (p.K * (1 + (-1 : ℝ) ^ 1 * ftrNodeApprox p.Δ M i₀) + (p.m : ℝ))]
          rw [← pow_add, Nat.sub_add_cancel p.hm]
        simp only [pow_one] at hdenpow hden_pos₀
        have hrew : (((p.m : ℝ) ^ p.m * (p.K + 1) ^ (0 + 1) * (-1 : ℝ) ^ i₀ *
            (p.K * (1 + (-1 : ℝ) ^ 1 * ftrNodeApprox p.Δ M i₀)) ^ 0 *
            (Nat.choose (p.m - 1) 0 : ℝ) * ftrQuadratureIntegral M i₀) /
            ((p.K * (1 + (-1 : ℝ) ^ 1 * ftrNodeApprox p.Δ M i₀) + p.m) ^ (p.m + 0) *
              (2 * (M : ℝ) - 1) * Real.Gamma ((2 * M - i₀ + 1 : ℕ) : ℝ) *
              Real.Gamma (i₀ : ℝ) * Real.Gamma ((0 + 1 : ℕ) : ℝ))) / ρBar ^ (0 + 1) /
            (((p.K + 1) * (p.m : ℝ)) /
              (p.K * (1 + (-1 : ℝ) ^ 1 * ftrNodeApprox p.Δ M i₀) + (p.m : ℝ)) /
              ρBar) ^ (0 + 1) =
            ftrWeight M i₀ *
              ((p.m : ℝ) /
                (p.K * (1 + (-1 : ℝ) ^ 1 * ftrNodeApprox p.Δ M i₀) + (p.m : ℝ))) ^ (p.m - 1) := by
          rw [ftrWeight_def]
          simp only [zero_add, pow_one, pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one,
            Real.Gamma_one]
          rw [hmpow, hdenpow, div_pow]
          rw [neg_one_mul] at hden_pos₀
          field_simp [hρ.ne', p.m_pos.ne', hK1_pos.ne', hden_pos₀.ne']
        rw [hrew]
        simpa using mul_pos hw0_pos (pow_pos (div_pos p.m_pos hden_pos₀) _)
      have hlt_gam : TauCeti.lowerIncompleteGamma ((0 + 1 : ℕ) : ℝ)
          (ftrSNRBetaWithNode p.m p.K (ftrNodeApprox p.Δ M i₀) ρBar 1 * η) <
          Real.Gamma ((0 + 1 : ℕ) : ℝ) := by
        have hreg := TauCeti.regularizedGamma_lt_one ((0 + 1 : ℕ) : ℝ)
          (ftrSNRBetaWithNode p.m p.K (ftrNodeApprox p.Δ M i₀) ρBar 1 * η)
        have hgpos : 0 < Real.Gamma ((0 + 1 : ℕ) : ℝ) :=
          Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos 0))
        rw [TauCeti.regularizedGamma_eq_div, div_lt_one hgpos] at hreg
        exact hreg
      exact mul_lt_mul_of_pos_left hlt_gam hcoeff_pos
  have hlt_sum : ftrOutageApprox p ρBar η <
      ∑ i ∈ Finset.Icc 1 M, ∑ _j ∈ Finset.Icc 1 2, ftrWeight M i := by
    unfold ftrOutageApprox ftrOutageWithNodes
    exact Finset.sum_lt_sum
      (fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hterm_lt i hi j hj)
      ⟨i₀, hi₀, hstrict_i0⟩
  exact hlt_sum.trans_eq hsum_w

/-- Unconditional strict upper bound `ftrPhysicalOutage p ρBar η < 1` for the physical
baseband FTR channel (`Eq. (6)`) for every `p : FTRChannelParams`, `0 < ρBar`, and `η : ℝ`. -/
theorem ftrPhysicalOutage_lt_one (p : FTRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar) (η : ℝ) :
    ftrPhysicalOutage p ρBar η < 1 := by
  have _ : IsProbabilityMeasure (ftrSampleMeasure p) := isProbabilityMeasure_ftrSampleMeasure p
  let r : ℝ := Real.sqrt (max (η / ρBar) 0) + 1
  have hr_pos : 0 < r := by positivity
  have hr_sq : η < ρBar * r ^ 2 := by
    have h1 : η / ρBar < r ^ 2 := by
      have hmax : Real.sqrt (max (η / ρBar) 0) < r := lt_add_one _
      have hsq1 : max (η / ρBar) 0 = Real.sqrt (max (η / ρBar) 0) ^ 2 :=
        (Real.sq_sqrt (le_max_right _ _)).symm
      have hsq2 : Real.sqrt (max (η / ρBar) 0) ^ 2 < r ^ 2 :=
        pow_lt_pow_left₀ hmax (Real.sqrt_nonneg _) two_ne_zero
      linarith [le_max_left (η / ρBar) 0]
    exact (div_lt_iff₀' hρ).mp h1
  let B : (i : Fin 5) → Set ℝ
    | ⟨0, _⟩ => Set.Icc (0 : ℝ) 2
    | ⟨1, _⟩ => Set.Ioc (0 : ℝ) (2 * π)
    | ⟨2, _⟩ => Set.Ioc (0 : ℝ) (2 * π)
    | ⟨3, _⟩ => Set.Ioi ((r + 2 * (p.V₁ + p.V₂)) / p.σ)
    | ⟨4, _⟩ => Set.univ
  have hB_meas : ∀ i : Fin 5, MeasurableSet (B i) := by
    intro i
    fin_cases i
    · exact measurableSet_Icc
    · exact measurableSet_Ioc
    · exact measurableSet_Ioc
    · exact measurableSet_Ioi
    · exact MeasurableSet.univ
  have hB_sub : Set.univ.pi B ⊆ {ω : FTRSample | η < ftrRelayToDestSNR p ρBar ω} := by
    intro ω hω
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left] at hω
    have h0 : ω 0 ∈ Set.Icc (0 : ℝ) 2 := hω 0
    have h3 : ω 3 ∈ Set.Ioi ((r + 2 * (p.V₁ + p.V₂)) / p.σ) := hω 3
    have hcos1 : |Real.cos (ω 1)| ≤ 1 := Real.abs_cos_le_one _
    have hcos2 : |Real.cos (ω 2)| ≤ 1 := Real.abs_cos_le_one _
    have hV1 : 0 ≤ p.V₁ := p.hV.1
    have hV2 : 0 ≤ p.V₂ := p.hV.2
    have hspec : |ω 0 * (p.V₁ * Real.cos (ω 1) + p.V₂ * Real.cos (ω 2))| ≤
        2 * (p.V₁ + p.V₂) := by
      rw [abs_mul, abs_of_nonneg h0.1]
      calc
        ω 0 * |p.V₁ * Real.cos (ω 1) + p.V₂ * Real.cos (ω 2)|
          ≤ 2 * (|p.V₁ * Real.cos (ω 1)| + |p.V₂ * Real.cos (ω 2)|) :=
              mul_le_mul h0.2 (abs_add_le _ _) (abs_nonneg _) zero_le_two
        _ = 2 * (p.V₁ * |Real.cos (ω 1)| + p.V₂ * |Real.cos (ω 2)|) := by
              rw [abs_mul, abs_mul, abs_of_nonneg hV1, abs_of_nonneg hV2]
        _ ≤ 2 * (p.V₁ * 1 + p.V₂ * 1) := by gcongr
        _ = 2 * (p.V₁ + p.V₂) := by ring
    have hdiff : r + 2 * (p.V₁ + p.V₂) < p.σ * ω 3 := by
      have hlt : (r + 2 * (p.V₁ + p.V₂)) / p.σ < ω 3 := h3
      rw [div_lt_iff₀' p.hσ] at hlt
      exact hlt
    have hreal_gt :
        r < ω 0 * (p.V₁ * Real.cos (ω 1) + p.V₂ * Real.cos (ω 2)) + p.σ * ω 3 := by
      linarith [(abs_le.mp hspec).1]
    have hnorm_sq : r ^ 2 < ‖ftrBasebandChannel p ω‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (ftrBasebandChannel p ω).re =
          ω 0 * (p.V₁ * Real.cos (ω 1) + p.V₂ * Real.cos (ω 2)) + p.σ * ω 3 := by
        rw [ftrBasebandChannel_apply]
        simp only [Complex.add_re, Complex.mul_re, ← Complex.ofReal_mul,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, zero_mul, sub_zero, add_zero]
        rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I_re,
          mul_comm Complex.I _, Complex.exp_ofReal_mul_I_re]
        ring
      have hsq_re : r ^ 2 < (ftrBasebandChannel p ω).re * (ftrBasebandChannel p ω).re := by
        rw [hre, ← sq]
        exact pow_lt_pow_left₀ hreal_gt hr_pos.le two_ne_zero
      have him_nn : 0 ≤ (ftrBasebandChannel p ω).im * (ftrBasebandChannel p ω).im :=
        mul_self_nonneg _
      linarith
    dsimp only [Set.mem_ofPred_eq, ftrRelayToDestSNR]
    exact hr_sq.trans (mul_lt_mul_of_pos_left hnorm_sq hρ)
  have hB_pos : ∀ i : Fin 5, (0 : ℝ≥0∞) < ftrCoordMeasure p i (B i) := by
    intro i
    fin_cases i
    · dsimp only [B]
      rw [ftrCoordMeasure_def]
      have hm_pos : (0 : ℝ) < p.m := p.m_pos
      have _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm_pos zero_lt_one
      by_contra hzero
      rw [not_lt, nonpos_iff_eq_zero] at hzero
      have hae_gt : ∀ᵐ x ∂(TauCeti.Probability.nakagamiMeasure p.m 1), (2 : ℝ) < x := by
        have hsupp : ∀ᵐ x ∂(TauCeti.Probability.nakagamiMeasure p.m 1), 0 ≤ x := by
          rw [TauCeti.Probability.nakagamiMeasure_of_pos hm_pos zero_lt_one,
            ae_map_iff (by fun_prop) measurableSet_Ici]
          filter_upwards with y
          exact Real.sqrt_nonneg y
        have hcompl : ∀ᵐ x ∂(TauCeti.Probability.nakagamiMeasure p.m 1), x ∉ Set.Icc (0 : ℝ) 2 := by
          have hzero' : (TauCeti.Probability.nakagamiMeasure p.m 1) {a : ℝ | 0 ≤ a ∧ a ≤ 2} = 0 :=
            hzero
          rw [ae_iff]
          simpa using hzero'
        filter_upwards [hsupp, hcompl] with x hx0 hxn
        simp only [Set.mem_Icc, not_and, not_le] at hxn
        exact hxn hx0
      have hint_sq :
          Integrable (fun x : ℝ ↦ x ^ 2) (TauCeti.Probability.nakagamiMeasure p.m 1) := by
        rw [TauCeti.Probability.nakagamiMeasure_of_pos hm_pos zero_lt_one, div_one,
          integrable_map_measure (by fun_prop) (by fun_prop)]
        have hgam : Integrable (fun y : ℝ ↦ y ^ (1 : ℝ))
            (ProbabilityTheory.gammaMeasure p.m p.m) := by
          rw [TauCeti.Probability.integrable_rpow_gammaMeasure_iff hm_pos hm_pos]
          linarith
        refine hgam.congr ?_
        filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure p.m p.m] with y hy
        simp [Real.sq_sqrt hy.le]
      have hge4 : 4 ≤ ∫ x : ℝ, x ^ 2 ∂(TauCeti.Probability.nakagamiMeasure p.m 1) := by
        have h1 : (∫ _x : ℝ, (4 : ℝ) ∂(TauCeti.Probability.nakagamiMeasure p.m 1)) = 4 := by simp
        rw [← h1]
        refine integral_mono_ae (integrable_const 4) hint_sq ?_
        filter_upwards [hae_gt] with x hx
        nlinarith
      have heq1 : ∫ x : ℝ, x ^ 2 ∂(TauCeti.Probability.nakagamiMeasure p.m 1) = 1 := by
        rw [TauCeti.Probability.nakagamiMeasure_of_pos hm_pos zero_lt_one, div_one,
          integral_map (by fun_prop) (by fun_prop)]
        have hid : (∫ y : ℝ, (Real.sqrt y) ^ 2 ∂(ProbabilityTheory.gammaMeasure p.m p.m)) =
            ∫ y : ℝ, y ∂(ProbabilityTheory.gammaMeasure p.m p.m) := by
          refine integral_congr_ae ?_
          filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure p.m p.m] with y hy
          exact Real.sq_sqrt hy.le
        rw [hid, TauCeti.Probability.integral_id_gammaMeasure hm_pos hm_pos, div_self hm_pos.ne']
      linarith
    · dsimp only [B]
      rw [ftrCoordMeasure_def]
      have h2pi : (0 : ℝ) < 2 * π := by positivity
      rw [TauCeti.Probability.uniformMeasure_eq_smul, smul_apply,
        Measure.restrict_apply measurableSet_Ioc, Set.inter_self,
        Real.volume_Ioc, sub_zero, smul_eq_mul, ENNReal.inv_mul_cancel
          (ENNReal.ofReal_pos.mpr h2pi).ne' ENNReal.ofReal_ne_top]
      exact zero_lt_one
    · dsimp only [B]
      rw [ftrCoordMeasure_def]
      have h2pi : (0 : ℝ) < 2 * π := by positivity
      rw [TauCeti.Probability.uniformMeasure_eq_smul, smul_apply,
        Measure.restrict_apply measurableSet_Ioc, Set.inter_self,
        Real.volume_Ioc, sub_zero, smul_eq_mul, ENNReal.inv_mul_cancel
          (ENNReal.ofReal_pos.mpr h2pi).ne' ENNReal.ofReal_ne_top]
      exact zero_lt_one
    · dsimp only [B]
      rw [ftrCoordMeasure_def]
      set M0 : ℝ := (r + 2 * (p.V₁ + p.V₂)) / p.σ
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Ioi]
      have hlt_sub : ∫⁻ _ in Set.Ioo M0 (M0 + 1),
          ProbabilityTheory.gaussianPDF 0 1 (M0 + 1) ≤
          ∫⁻ x in Set.Ioi M0, ProbabilityTheory.gaussianPDF 0 1 x := by
        have h1 : ∫⁻ _ in Set.Ioo M0 (M0 + 1),
            ProbabilityTheory.gaussianPDF 0 1 (M0 + 1) ≤
            ∫⁻ x in Set.Ioo M0 (M0 + 1), ProbabilityTheory.gaussianPDF 0 1 x := by
          refine setLIntegral_mono_ae (g := ProbabilityTheory.gaussianPDF 0 1) (by fun_prop)
            (Filter.Eventually.of_forall fun x hx ↦ ?_)
          have hM0_pos : 0 < M0 := by positivity [p.hV.1, p.hV.2, p.hσ]
          simp only [ProbabilityTheory.gaussianPDF, ProbabilityTheory.gaussianPDFReal,
            sub_zero, NNReal.coe_one, mul_one]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr ?_) (by positivity))
          have hsq : x ^ 2 ≤ (M0 + 1) ^ 2 :=
            pow_le_pow_left₀ (by linarith [hx.1]) hx.2.le 2
          linarith
        exact h1.trans (lintegral_mono_set Set.Ioo_subset_Ioi_self)
      have hpos_sub : (0 : ℝ≥0∞) < ∫⁻ _ in Set.Ioo M0 (M0 + 1),
          ProbabilityTheory.gaussianPDF 0 1 (M0 + 1) := by
        rw [setLIntegral_const, Real.volume_Ioo, show M0 + 1 - M0 = 1 by ring,
          ENNReal.ofReal_one, mul_one]
        exact ProbabilityTheory.gaussianPDF_pos 0 one_ne_zero (M0 + 1)
      exact hpos_sub.trans_le hlt_sub
    · dsimp only [B]
      rw [ftrCoordMeasure_def]
      have _ : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1) := inferInstance
      rw [measure_univ]
      exact zero_lt_one
  have hpi_pos : (0 : ℝ≥0∞) < ftrSampleMeasure p (Set.univ.pi B) := by
    rw [ftrSampleMeasure_def, Measure.pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hB_pos i).ne')
  have hgt_pos :
      (0 : ℝ≥0∞) < ftrSampleMeasure p {ω : FTRSample | η < ftrRelayToDestSNR p ρBar ω} :=
    hpi_pos.trans_le (measure_mono hB_sub)
  have hcompl_eq : {ω : FTRSample | ftrRelayToDestSNR p ρBar ω ≤ η} =
      {ω : FTRSample | η < ftrRelayToDestSNR p ρBar ω}ᶜ := by
    ext ω
    simp [not_lt]
  have hmeas_gt : MeasurableSet {ω : FTRSample | η < ftrRelayToDestSNR p ρBar ω} := by
    have hmeas_ch : Measurable (ftrBasebandChannel p) := by
      rw [ftrBasebandChannel_def]
      fun_prop
    exact measurableSet_Ioi.preimage (measurable_const.mul (hmeas_ch.norm.pow_const 2))
  rw [ftrPhysicalOutage, hcompl_eq, probReal_compl_eq_one_sub hmeas_gt]
  have hgt_real :
      0 < (ftrSampleMeasure p).real {ω : FTRSample | η < ftrRelayToDestSNR p ρBar ω} :=
    ENNReal.toReal_pos hgt_pos.ne' (measure_ne_top _ _)
  linarith

/-! ### End-to-End DF Outage Comparison and SNR Monotonicity (Figs. 2–5) -/

/-- Strict end-to-end DF outage superiority of perfect CSI over imperfect CSI under the
closed-form FTR outage model Eq. (25) whenever `ftrM p_ftr.K p_ftr.Δ ≤ 4`, `0 < ρBar_r`,
`0 < ρBar_d`, and `0 < η`. -/
theorem perfectTotalOutage_lt_imperfect_approx
    (p_sr : SRChannelParams) (p_ftr : FTRChannelParams)
    (hM4 : ftrM p_ftr.K p_ftr.Δ ≤ 4)
    {ρBar_r ρBar_d η : ℝ} (hρr : 0 < ρBar_r) (hρd : 0 < ρBar_d) (hη : 0 < η) :
    totalOutageProb (perfectCSIRelayOutage p_sr ρBar_r η)
        (ftrOutageApprox p_ftr ρBar_d η) <
      totalOutageProb (imperfectCSIRelayOutage p_sr ρBar_r η)
        (ftrOutageApprox p_ftr ρBar_d η) :=
  totalOutageProb_lt_of_lt_left
    (perfectCSIRelayOutage_lt_imperfect p_sr hρr hη)
    (ftrOutageApprox_lt_one p_ftr hM4 hρd η)

/-- Unconditional strict end-to-end DF outage superiority of perfect CSI over imperfect CSI
against the exact physical baseband FTR ground channel for every `p_sr`, `p_ftr`, `0 < ρBar_r`,
`0 < ρBar_d`, and `0 < η`. -/
theorem perfectTotalOutage_lt_imperfect_physical
    (p_sr : SRChannelParams) (p_ftr : FTRChannelParams)
    {ρBar_r ρBar_d η : ℝ} (hρr : 0 < ρBar_r) (hρd : 0 < ρBar_d) (hη : 0 < η) :
    totalOutageProb (perfectCSIRelayOutage p_sr ρBar_r η)
        (ftrPhysicalOutage p_ftr ρBar_d η) <
      totalOutageProb (imperfectCSIRelayOutage p_sr ρBar_r η)
        (ftrPhysicalOutage p_ftr ρBar_d η) :=
  totalOutageProb_lt_of_lt_left
    (perfectCSIRelayOutage_lt_imperfect p_sr hρr hη)
    (ftrPhysicalOutage_lt_one p_ftr hρd η)

/-- Exact product-measure event probability for end-to-end DF outage under perfect CSI and the
FTR ground-link model when `ftrM p_ftr.K p_ftr.Δ ≤ 4`. -/
theorem perfectTotalOutage_eq_prob_approx
    (p_sr : SRChannelParams) (p_ftr : FTRChannelParams)
    (hM4 : ftrM p_ftr.K p_ftr.Δ ≤ 4)
    {ρBar_r ρBar_d : ℝ} (hρr : 0 < ρBar_r) (hρd : 0 < ρBar_d) (η : ℝ) :
    ((twoLinkSRMeasure p_sr).prod (ftrApproxSNRMeasure p_ftr ρBar_d)).real
        ({ω : TwoLinkSRSample | perfectCSIRelaySNR p_sr ρBar_r ω ≤ η} ×ˢ Set.univ ∪
          Set.univ ×ˢ Set.Iic η) =
      totalOutageProb (perfectCSIRelayOutage p_sr ρBar_r η)
        (ftrOutageApprox p_ftr ρBar_d η) := by
  have _ : IsProbabilityMeasure (twoLinkSRMeasure p_sr) :=
    isProbabilityMeasure_twoLinkSRMeasure p_sr
  have _ : IsProbabilityMeasure (ftrApproxSNRMeasure p_ftr ρBar_d) :=
    isProbabilityMeasure_ftrApproxSNRMeasure p_ftr hM4 hρd
  have hmeas_sr : MeasurableSet {ω : TwoLinkSRSample | perfectCSIRelaySNR p_sr ρBar_r ω ≤ η} := by
    have hch : Measurable (srBasebandChannel p_sr) := by
      rw [srBasebandChannel_def]
      fun_prop
    have h1link : Measurable (singleLinkSNR p_sr ρBar_r) :=
      measurable_const.mul (hch.norm.pow_const 2)
    have hperf : Measurable (perfectCSIRelaySNR p_sr ρBar_r) := by
      rw [show perfectCSIRelaySNR p_sr ρBar_r =
        fun ω : TwoLinkSRSample ↦ singleLinkSNR p_sr ρBar_r ω.1 + singleLinkSNR p_sr ρBar_r ω.2
        from funext (perfectCSIRelaySNR_eq_sum p_sr ρBar_r)]
      exact (h1link.comp measurable_fst).add (h1link.comp measurable_snd)
    exact measurableSet_Iic.preimage hperf
  rw [measureReal_union_prod_eq_totalOutageProb (twoLinkSRMeasure p_sr)
    (ftrApproxSNRMeasure p_ftr ρBar_d) hmeas_sr measurableSet_Iic,
    perfectCSIRelayOutage_eq_prob p_sr hρr η,
    ftrOutageApprox_eq_measureReal p_ftr hM4 hρd η]

/-- Exact product-measure event probability for end-to-end DF outage under imperfect CSI and the
FTR ground-link model when `ftrM p_ftr.K p_ftr.Δ ≤ 4`. -/
theorem imperfectTotalOutage_eq_prob_approx
    (p_sr : SRChannelParams) (p_ftr : FTRChannelParams)
    (hM4 : ftrM p_ftr.K p_ftr.Δ ≤ 4)
    {ρBar_r ρBar_d : ℝ} (hρr : 0 < ρBar_r) (hρd : 0 < ρBar_d) (η : ℝ) :
    ((twoLinkSRMeasure p_sr).prod (ftrApproxSNRMeasure p_ftr ρBar_d)).real
        ({ω : TwoLinkSRSample | imperfectCSIRelaySNR p_sr ρBar_r ω ≤ η} ×ˢ Set.univ ∪
          Set.univ ×ˢ Set.Iic η) =
      totalOutageProb (imperfectCSIRelayOutage p_sr ρBar_r η)
        (ftrOutageApprox p_ftr ρBar_d η) := by
  have _ : IsProbabilityMeasure (twoLinkSRMeasure p_sr) :=
    isProbabilityMeasure_twoLinkSRMeasure p_sr
  have _ : IsProbabilityMeasure (ftrApproxSNRMeasure p_ftr ρBar_d) :=
    isProbabilityMeasure_ftrApproxSNRMeasure p_ftr hM4 hρd
  have hmeas_sr :
      MeasurableSet {ω : TwoLinkSRSample | imperfectCSIRelaySNR p_sr ρBar_r ω ≤ η} := by
    have hch : Measurable (srBasebandChannel p_sr) := by
      rw [srBasebandChannel_def]
      fun_prop
    have himp : Measurable (imperfectCSIRelaySNR p_sr ρBar_r) :=
      measurable_const.mul (((hch.norm.comp measurable_fst).add
        (hch.norm.comp measurable_snd)).pow_const 2)
    exact measurableSet_Iic.preimage himp
  rw [measureReal_union_prod_eq_totalOutageProb (twoLinkSRMeasure p_sr)
    (ftrApproxSNRMeasure p_ftr ρBar_d) hmeas_sr measurableSet_Iic,
    imperfectCSIRelayOutage_eq_prob p_sr hρr η,
    ftrOutageApprox_eq_measureReal p_ftr hM4 hρd η]

/-- Monotonicity of `perfectCSIRelayOutage` with respect to average SNR `ρBar` (antitone: higher
average SNR reduces outage probability, Figs. 4–5). -/
theorem perfectCSIRelayOutage_anti_snr (p : SRChannelParams)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ ρ₂) (η : ℝ) :
    perfectCSIRelayOutage p ρ₂ η ≤ perfectCSIRelayOutage p ρ₁ η := by
  have hρ₂ : 0 < ρ₂ := lt_of_lt_of_le hρ₁ hρ
  rw [← perfectCSIRelayOutage_eq_prob p hρ₁ η, ← perfectCSIRelayOutage_eq_prob p hρ₂ η]
  refine measureReal_mono fun ω hω ↦ ?_
  dsimp only [Set.mem_ofPred_eq] at hω ⊢
  rw [perfectCSIRelaySNR_eq_sum, singleLinkSNR_apply, singleLinkSNR_apply] at hω ⊢
  have hnn : 0 ≤ ‖srBasebandChannel p ω.1‖ ^ 2 + ‖srBasebandChannel p ω.2‖ ^ 2 := by positivity
  calc
    ρ₁ * ‖srBasebandChannel p ω.1‖ ^ 2 + ρ₁ * ‖srBasebandChannel p ω.2‖ ^ 2
      = ρ₁ * (‖srBasebandChannel p ω.1‖ ^ 2 + ‖srBasebandChannel p ω.2‖ ^ 2) := by ring
    _ ≤ ρ₂ * (‖srBasebandChannel p ω.1‖ ^ 2 + ‖srBasebandChannel p ω.2‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hρ hnn
    _ = ρ₂ * ‖srBasebandChannel p ω.1‖ ^ 2 + ρ₂ * ‖srBasebandChannel p ω.2‖ ^ 2 := by ring
    _ ≤ η := hω

/-- Monotonicity of `imperfectCSIRelayOutage` with respect to average SNR `ρBar` (antitone: higher
average SNR reduces outage probability, Figs. 4–5). -/
theorem imperfectCSIRelayOutage_anti_snr (p : SRChannelParams)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ ρ₂) (η : ℝ) :
    imperfectCSIRelayOutage p ρ₂ η ≤ imperfectCSIRelayOutage p ρ₁ η := by
  have hρ₂ : 0 < ρ₂ := lt_of_lt_of_le hρ₁ hρ
  rw [← imperfectCSIRelayOutage_eq_prob p hρ₁ η, ← imperfectCSIRelayOutage_eq_prob p hρ₂ η]
  refine measureReal_mono fun ω hω ↦ ?_
  dsimp only [Set.mem_ofPred_eq] at hω ⊢
  rw [imperfectCSIRelaySNR_apply] at hω ⊢
  calc
    (ρ₁ / 2) * totalChannelAmplitude p ω ^ 2
      ≤ (ρ₂ / 2) * totalChannelAmplitude p ω ^ 2 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hρ zero_le_two) (sq_nonneg _)
    _ ≤ η := hω

/-- Monotonicity of `ftrOutageApprox` with respect to average SNR `ρBar` (antitone: higher
average SNR reduces ground-link outage probability, Fig. 5) when `ftrM p.K p.Δ ≤ 4`. -/
theorem ftrOutageApprox_anti_snr (p : FTRChannelParams) (hM4 : ftrM p.K p.Δ ≤ 4)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ ρ₂) {η : ℝ} (hη : 0 ≤ η) :
    ftrOutageApprox p ρ₂ η ≤ ftrOutageApprox p ρ₁ η := by
  have hρ₂ : 0 < ρ₂ := lt_of_lt_of_le hρ₁ hρ
  have _ : IsProbabilityMeasure (ftrApproxSqMeasure p) :=
    isProbabilityMeasure_ftrApproxSqMeasure p hM4
  rw [← ftrOutageApprox_eq_measureReal p hM4 hρ₁ η,
    ← ftrOutageApprox_eq_measureReal p hM4 hρ₂ η,
    ← (ftrApproxSNRMeasure_eq_map p hM4 hρ₁).2,
    ← (ftrApproxSNRMeasure_eq_map p hM4 hρ₂).2,
    measureReal_def, measureReal_def,
    Measure.map_apply (by fun_prop) measurableSet_Iic,
    Measure.map_apply (by fun_prop) measurableSet_Iic,
    ← measureReal_def, ← measureReal_def]
  refine measureReal_mono fun x hx ↦ ?_
  have hx_eq : (fun y : ℝ ↦ ρ₂ * y) ⁻¹' Set.Iic η = Set.Iic (η / ρ₂) := by
    ext y; simp [mul_comm ρ₂ y, le_div_iff₀ hρ₂]
  have hx_eq1 : (fun y : ℝ ↦ ρ₁ * y) ⁻¹' Set.Iic η = Set.Iic (η / ρ₁) := by
    ext y; simp [mul_comm ρ₁ y, le_div_iff₀ hρ₁]
  rw [hx_eq, Set.mem_Iic] at hx
  rw [hx_eq1, Set.mem_Iic]
  exact hx.trans (div_le_div_of_nonneg_left hη hρ₁ hρ)

/-- Monotonicity of `ftrPhysicalOutage` with respect to average SNR `ρBar` (antitone: higher
average SNR reduces physical ground-link outage probability, Fig. 5). -/
theorem ftrPhysicalOutage_anti_snr (p : FTRChannelParams)
    {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (η : ℝ) :
    ftrPhysicalOutage p ρ₂ η ≤ ftrPhysicalOutage p ρ₁ η := by
  have _ : IsProbabilityMeasure (ftrSampleMeasure p) := isProbabilityMeasure_ftrSampleMeasure p
  refine measureReal_mono fun ω hω ↦ ?_
  dsimp only [Set.mem_ofPred_eq, ftrRelayToDestSNR] at hω ⊢
  exact (mul_le_mul_of_nonneg_right hρ (sq_nonneg _)).trans hω

/-- Monotonicity of end-to-end DF outage probability under perfect CSI and closed-form FTR
ground-link model with respect to average link SNRs `(ρBar_r, ρBar_d)` (Fig. 5). -/
theorem perfectTotalOutage_anti_snr_approx
    (p_sr : SRChannelParams) (p_ftr : FTRChannelParams)
    (hM4 : ftrM p_ftr.K p_ftr.Δ ≤ 4)
    {ρr₁ ρr₂ ρd₁ ρd₂ η : ℝ} (hρr : 0 < ρr₁) (hrr : ρr₁ ≤ ρr₂)
    (hρd : 0 < ρd₁) (hrd : ρd₁ ≤ ρd₂) (hη : 0 ≤ η) :
    totalOutageProb (perfectCSIRelayOutage p_sr ρr₂ η) (ftrOutageApprox p_ftr ρd₂ η) ≤
      totalOutageProb (perfectCSIRelayOutage p_sr ρr₁ η) (ftrOutageApprox p_ftr ρd₁ η) := by
  have hρd₂ : 0 < ρd₂ := lt_of_lt_of_le hρd hrd
  exact totalOutageProb_mono
    (perfectCSIRelayOutage_anti_snr p_sr hρr hrr η)
    (ftrOutageApprox_anti_snr p_ftr hM4 hρd hrd hη)
    (perfectCSIRelayOutage_bounds p_sr hρr η).2
    (ftrOutageApprox_lt_one p_ftr hM4 hρd₂ η).le

/-- Monotonicity of end-to-end DF outage probability under imperfect CSI and closed-form FTR
ground-link model with respect to average link SNRs `(ρBar_r, ρBar_d)` (Fig. 5). -/
theorem imperfectTotalOutage_anti_snr_approx
    (p_sr : SRChannelParams) (p_ftr : FTRChannelParams)
    (hM4 : ftrM p_ftr.K p_ftr.Δ ≤ 4)
    {ρr₁ ρr₂ ρd₁ ρd₂ η : ℝ} (hρr : 0 < ρr₁) (hrr : ρr₁ ≤ ρr₂)
    (hρd : 0 < ρd₁) (hrd : ρd₁ ≤ ρd₂) (hη : 0 ≤ η) :
    totalOutageProb (imperfectCSIRelayOutage p_sr ρr₂ η) (ftrOutageApprox p_ftr ρd₂ η) ≤
      totalOutageProb (imperfectCSIRelayOutage p_sr ρr₁ η) (ftrOutageApprox p_ftr ρd₁ η) := by
  have hρd₂ : 0 < ρd₂ := lt_of_lt_of_le hρd hrd
  exact totalOutageProb_mono
    (imperfectCSIRelayOutage_anti_snr p_sr hρr hrr η)
    (ftrOutageApprox_anti_snr p_ftr hM4 hρd hrd hη)
    (imperfectCSIRelayOutage_bounds p_sr hρr η).2
    (ftrOutageApprox_lt_one p_ftr hM4 hρd₂ η).le

/-- Monotonicity of `ftrOutageApprox` with respect to the decoding threshold `η` (Fig. 3) when
`ftrM p.K p.Δ ≤ 4`. -/
theorem ftrOutageApprox_mono (p : FTRChannelParams) (hM4 : ftrM p.K p.Δ ≤ 4)
    {ρBar : ℝ} (hρ : 0 < ρBar) :
    Monotone (ftrOutageApprox p ρBar) := by
  have _ : IsProbabilityMeasure (ftrApproxSNRMeasure p ρBar) :=
    isProbabilityMeasure_ftrApproxSNRMeasure p hM4 hρ
  intro η₁ η₂ hη
  rw [← ftrOutageApprox_eq_measureReal p hM4 hρ η₁,
    ← ftrOutageApprox_eq_measureReal p hM4 hρ η₂]
  exact measureReal_mono (Set.Iic_subset_Iic.mpr hη)

/-- Monotonicity of `ftrPhysicalOutage` with respect to the decoding threshold `η` (Fig. 3). -/
theorem ftrPhysicalOutage_mono (p : FTRChannelParams) (ρBar : ℝ) :
    Monotone (ftrPhysicalOutage p ρBar) := by
  have _ : IsProbabilityMeasure (ftrSampleMeasure p) := isProbabilityMeasure_ftrSampleMeasure p
  intro η₁ η₂ hη
  refine measureReal_mono fun ω hω ↦ ?_
  exact le_trans hω hη

/-- Monotonicity of end-to-end DF outage probability under perfect CSI and closed-form FTR
ground-link model with respect to the decoding threshold `η` (Fig. 3). -/
theorem perfectTotalOutage_mono_threshold_approx
    (p_sr : SRChannelParams) (p_ftr : FTRChannelParams)
    (hM4 : ftrM p_ftr.K p_ftr.Δ ≤ 4)
    {ρBar_r ρBar_d : ℝ} (hρr : 0 < ρBar_r) (hρd : 0 < ρBar_d) :
    Monotone (fun η : ℝ ↦
      totalOutageProb (perfectCSIRelayOutage p_sr ρBar_r η) (ftrOutageApprox p_ftr ρBar_d η)) := by
  intro η₁ η₂ hη
  exact totalOutageProb_mono
    (perfectCSIRelayOutage_mono p_sr hρr hη)
    (ftrOutageApprox_mono p_ftr hM4 hρd hη)
    (perfectCSIRelayOutage_bounds p_sr hρr η₂).2
    (ftrOutageApprox_lt_one p_ftr hM4 hρd η₁).le

/-- Monotonicity of end-to-end DF outage probability under imperfect CSI and closed-form FTR
ground-link model with respect to the decoding threshold `η` (Fig. 3). -/
theorem imperfectTotalOutage_mono_threshold_approx
    (p_sr : SRChannelParams) (p_ftr : FTRChannelParams)
    (hM4 : ftrM p_ftr.K p_ftr.Δ ≤ 4)
    {ρBar_r ρBar_d : ℝ} (hρr : 0 < ρBar_r) (hρd : 0 < ρBar_d) :
    Monotone (fun η : ℝ ↦
      totalOutageProb (imperfectCSIRelayOutage p_sr ρBar_r η)
        (ftrOutageApprox p_ftr ρBar_d η)) := by
  intro η₁ η₂ hη
  exact totalOutageProb_mono
    (imperfectCSIRelayOutage_mono p_sr hρr hη)
    (ftrOutageApprox_mono p_ftr hM4 hρd hη)
    (imperfectCSIRelayOutage_bounds p_sr hρr η₂).2
    (ftrOutageApprox_lt_one p_ftr hM4 hρd η₁).le

/-- Monotonicity of end-to-end DF outage probability under perfect CSI and the physical FTR
ground-link model with respect to average link SNRs `(ρBar_r, ρBar_d)` (Fig. 5). -/
theorem perfectTotalOutage_anti_snr_physical
    (p_sr : SRChannelParams) (p_ftr : FTRChannelParams)
    {ρr₁ ρr₂ ρd₁ ρd₂ η : ℝ} (hρr : 0 < ρr₁) (hrr : ρr₁ ≤ ρr₂)
    (hρd : 0 < ρd₁) (hrd : ρd₁ ≤ ρd₂) :
    totalOutageProb (perfectCSIRelayOutage p_sr ρr₂ η) (ftrPhysicalOutage p_ftr ρd₂ η) ≤
      totalOutageProb (perfectCSIRelayOutage p_sr ρr₁ η) (ftrPhysicalOutage p_ftr ρd₁ η) := by
  have hρd₂ : 0 < ρd₂ := lt_of_lt_of_le hρd hrd
  exact totalOutageProb_mono
    (perfectCSIRelayOutage_anti_snr p_sr hρr hrr η)
    (ftrPhysicalOutage_anti_snr p_ftr hrd η)
    (perfectCSIRelayOutage_bounds p_sr hρr η).2
    (ftrPhysicalOutage_lt_one p_ftr hρd₂ η).le

/-- Monotonicity of end-to-end DF outage probability under imperfect CSI and the physical FTR
ground-link model with respect to average link SNRs `(ρBar_r, ρBar_d)` (Fig. 5). -/
theorem imperfectTotalOutage_anti_snr_physical
    (p_sr : SRChannelParams) (p_ftr : FTRChannelParams)
    {ρr₁ ρr₂ ρd₁ ρd₂ η : ℝ} (hρr : 0 < ρr₁) (hrr : ρr₁ ≤ ρr₂)
    (hρd : 0 < ρd₁) (hrd : ρd₁ ≤ ρd₂) :
    totalOutageProb (imperfectCSIRelayOutage p_sr ρr₂ η) (ftrPhysicalOutage p_ftr ρd₂ η) ≤
      totalOutageProb (imperfectCSIRelayOutage p_sr ρr₁ η) (ftrPhysicalOutage p_ftr ρd₁ η) := by
  have hρd₂ : 0 < ρd₂ := lt_of_lt_of_le hρd hrd
  exact totalOutageProb_mono
    (imperfectCSIRelayOutage_anti_snr p_sr hρr hrr η)
    (ftrPhysicalOutage_anti_snr p_ftr hrd η)
    (imperfectCSIRelayOutage_bounds p_sr hρr η).2
    (ftrPhysicalOutage_lt_one p_ftr hρd₂ η).le

/-! ### Source Discrepancy Counterexamples (`arXiv:2212.06712v1`, Section II, Eqs. (7)–(8)) -/

/-- Counterexample for `arXiv:2212.06712v1`, Section II, Eq. (7) (line 112): for the valid
FTR parameter set `(m = 1, V₁ = 1, V₂ = 1/2, σ = √(5/8))` (giving `K = 1`, `Δ = 4/5`,
`M = ⌈K Δ⌉ + 1 = 2 ≤ 4`), the literal node formula `ftrNodePaper` evaluates at `i = 2` to
`-4 / 15` whereas the Romero–Jerez quadrature node `ftrNodeApprox` evaluates to `2 / 5`. -/
theorem erratum_eq7_node_mismatch :
    ∃ p : FTRChannelParams,
      ftrM p.K p.Δ = 2 ∧
      ftrNodePaper p.Δ (ftrM p.K p.Δ) 2 = -4 / 15 ∧
      ftrNodeApprox p.Δ (ftrM p.K p.Δ) 2 = 2 / 5 ∧
      ftrNodePaper p.Δ (ftrM p.K p.Δ) 2 ≠ ftrNodeApprox p.Δ (ftrM p.K p.Δ) 2 := by
  let p : FTRChannelParams :=
    { m := 1
      V₁ := 1
      V₂ := 1 / 2
      σ := Real.sqrt (5 / 8)
      hm := le_rfl
      hV := ⟨zero_le_one, by norm_num⟩
      hV_pos := by norm_num
      hσ := Real.sqrt_pos.mpr (by norm_num) }
  have hK : p.K = 1 := by
    rw [FTRChannelParams.K_def]
    dsimp only [p]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hΔ : p.Δ = 4 / 5 := by
    rw [FTRChannelParams.Δ_def]
    dsimp only [p]
    norm_num
  have hM : ftrM p.K p.Δ = 2 := by
    rw [ftrM_def, hK, hΔ]
    have hceil : Nat.ceil ((1 : ℝ) * (4 / 5)) = 1 := by
      rw [Nat.ceil_eq_iff (by norm_num)]
      norm_num
    rw [hceil]
  refine ⟨p, hM, ?_, ?_, ?_⟩
  · rw [ftrNodePaper_def, hM, hΔ]
    simp only [Nat.cast_ofNat]
    have hcos : Real.cos (((2 : ℝ) - 1) * π) = -1 := by
      rw [show ((2 : ℝ) - 1) * π = π by ring, Real.cos_pi]
    rw [hcos]
    norm_num
  · rw [ftrNodeApprox_def, hM, hΔ]
    simp only [Nat.cast_ofNat]
    have hcos : Real.cos (((2 : ℝ) - 1) * π / (2 * (2 : ℝ) - 1)) = 1 / 2 := by
      rw [show ((2 : ℝ) - 1) * π / (2 * (2 : ℝ) - 1) = π / 3 by ring, Real.cos_pi_div_three]
    rw [hcos]
    norm_num
  · rw [ftrNodePaper_def, ftrNodeApprox_def, hM, hΔ]
    simp only [Nat.cast_ofNat]
    have hcos1 : Real.cos (((2 : ℝ) - 1) * π) = -1 := by
      rw [show ((2 : ℝ) - 1) * π = π by ring, Real.cos_pi]
    have hcos2 : Real.cos (((2 : ℝ) - 1) * π / (2 * (2 : ℝ) - 1)) = 1 / 2 := by
      rw [show ((2 : ℝ) - 1) * π / (2 * (2 : ℝ) - 1) = π / 3 by ring, Real.cos_pi_div_three]
    rw [hcos1, hcos2]
    norm_num

/-- Counterexample for `arXiv:2212.06712v1`, Section II, Eq. (8) (line 124): for `h = (2, 0) ∈ ℂ²`,
dividing `h^*` by `√‖h‖₂` yields a vector of squared Euclidean norm `2 ≠ 1`, whereas the
normalized MRT precoder `perfectCSIPrecoder h` has unit squared norm `1`. -/
theorem erratum_eq8_mrt_norm :
    let h : ℂ × ℂ := (2, 0)
    let wLiteral : ℂ × ℂ :=
      (star h.1 / (Real.sqrt (Real.sqrt (‖h.1‖ ^ 2 + ‖h.2‖ ^ 2)) : ℂ),
       star h.2 / (Real.sqrt (Real.sqrt (‖h.1‖ ^ 2 + ‖h.2‖ ^ 2)) : ℂ))
    ‖wLiteral.1‖ ^ 2 + ‖wLiteral.2‖ ^ 2 = 2 ∧
      ‖(perfectCSIPrecoder h).1‖ ^ 2 + ‖(perfectCSIPrecoder h).2‖ ^ 2 = 1 := by
  refine ⟨?_, perfectCSIPrecoder_normSq (by simp)⟩
  dsimp only
  simp only [star_zero, zero_div, norm_zero, RCLike.star_def, map_ofNat, Complex.norm_ofNat,
    norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : (2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 := by norm_num
  rw [h1, Real.sqrt_sq zero_le_two, div_pow, Real.sq_sqrt zero_le_two]
  norm_num

end Papers.arxiv_2212_06712
