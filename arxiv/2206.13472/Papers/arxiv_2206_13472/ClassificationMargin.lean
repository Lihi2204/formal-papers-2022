module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Rigollet, Austin J. Stromme, "On
   the sample complexity of entropic optimal transport", arXiv:2206.13472 (v1),
   https://arxiv.org/abs/2206.13472. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Plug-In Classification Under the Mammen–Tsybakov Margin Condition

This module formalizes the plug-in classification ingredients used in transfer learning
via entropic optimal transport:
1. The Mammen–Tsybakov low-noise (margin) condition `IsMammenTsybakov` and its global
   extension `measureReal_margin_le_all` to arbitrary positive thresholds.
2. The Bayes plug-in classifier `bayesPlugIn`, its margin-to-regression-error inequality
   `abs_sub_half_le_of_bayesPlugIn_ne`, and the exact excess-risk margin representation
   `excessRisk_eq_integral_margin`.
3. Audibert–Tsybakov's pointwise-tail-to-excess-risk integration lemma
   `audibert_tsybakov_excess_risk`.

## Main declarations

- `ProbabilityTheory.EntropicOT.IsMammenTsybakov`: Mammen–Tsybakov margin condition on
  `{x | 0 < |hStar x - 1 / 2| ≤ ε}` for `ε ∈ (0, 1 / 2]`.
- `ProbabilityTheory.EntropicOT.measureReal_margin_le_all`: extends the margin bound to all
  `ε > 0` with constant `max C₀ (2 ^ α)`.
- `ProbabilityTheory.EntropicOT.bayesPlugIn`: threshold classifier `1 (1 / 2 < h x)`.
- `ProbabilityTheory.EntropicOT.abs_sub_half_le_of_bayesPlugIn_ne`: shows
  `|hStar x - 1 / 2| ≤ |h x - hStar x|` whenever `bayesPlugIn h x ≠ bayesPlugIn hStar x`.
- `ProbabilityTheory.EntropicOT.excessRisk_eq_integral_margin`: exact representation of the
  excess classification risk as
  `∫ x, 2 * |hStar x - 1 / 2| * (if ℓ x ≠ bayesPlugIn hStar x then 1 else 0) ∂μ`.
- `ProbabilityTheory.EntropicOT.audibert_tsybakov_excess_risk`: expected excess-risk rate
  `O(n ^ (-(1 + α) / 2))` from pointwise sub-Gaussian estimation bounds.

## Source correspondence

Covers `main.tex`, Section 3.2 ("Plug-in classification"):
- Definition 7 (`Mammen-Tsybakov noise condition`): `IsMammenTsybakov`.
- Excess-risk formula (`cE(ℓ)`): `excessRisk_eq_integral_margin`.
- Audibert–Tsybakov Lemma 3.1 (cited for Theorem 7 `\label{thm:classif}`):
  `audibert_tsybakov_excess_risk`.

-/

@[expose] public section

namespace Papers.arxiv_2206_13472

open MeasureTheory Set
open scoped ENNReal

section MarginCondition

/-- A regression function `hStar : E → ℝ` satisfies the Mammen–Tsybakov margin condition
with exponent `α > 0` and constant `C₀ > 0` under `μ` if for every `ε ∈ (0, 1 / 2]`,
the `μ`-measure of `{x | 0 < |hStar x - 1 / 2| ∧ |hStar x - 1 / 2| ≤ ε}` is at most
`C₀ * ε ^ α`. -/
def IsMammenTsybakov {E : Type*} [MeasurableSpace E] (μ : Measure E) (hStar : E → ℝ)
    (α C₀ : ℝ) : Prop :=
  0 < α ∧ 0 < C₀ ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2),
    (μ {x | 0 < |hStar x - 1 / 2| ∧ |hStar x - 1 / 2| ≤ ε}).toReal ≤ C₀ * ε ^ α

theorem IsMammenTsybakov.pos_alpha {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {hStar : E → ℝ} {α C₀ : ℝ} (h : IsMammenTsybakov μ hStar α C₀) : 0 < α :=
  h.1

theorem IsMammenTsybakov.pos_const {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {hStar : E → ℝ} {α C₀ : ℝ} (h : IsMammenTsybakov μ hStar α C₀) : 0 < C₀ :=
  h.2.1

theorem IsMammenTsybakov.measureReal_margin_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {hStar : E → ℝ} {α C₀ : ℝ} (h : IsMammenTsybakov μ hStar α C₀)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    (μ {x | 0 < |hStar x - 1 / 2| ∧ |hStar x - 1 / 2| ≤ ε}).toReal ≤ C₀ * ε ^ α :=
  h.2.2 ε ⟨hε0, hε⟩

/-- Under a probability measure `μ`, the Mammen–Tsybakov margin bound extends from `(0, 1 / 2]`
to all `ε > 0` with constant `max C₀ (2 ^ α)`. -/
theorem measureReal_margin_le_all {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {hStar : E → ℝ} {α C₀ : ℝ}
    (hMT : IsMammenTsybakov μ hStar α C₀) {ε : ℝ} (hε : 0 < ε) :
    (μ {x | 0 < |hStar x - 1 / 2| ∧ |hStar x - 1 / 2| ≤ ε}).toReal ≤
      max C₀ (2 ^ α) * ε ^ α := by
  by_cases hle : ε ≤ 1 / 2
  · exact (hMT.measureReal_margin_le hε hle).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hε.le α))
  · have hlt : 1 / 2 < ε := lt_of_not_ge hle
    have hμle : (μ {x | 0 < |hStar x - 1 / 2| ∧ |hStar x - 1 / 2| ≤ ε}).toReal ≤ 1 := by
      simpa using
        ENNReal.toReal_mono (measure_ne_top μ Set.univ) (measure_mono (Set.subset_univ _))
    have hpow : 1 ≤ 2 ^ α * ε ^ α := by
      rw [← Real.mul_rpow (by positivity) hε.le]
      exact Real.one_le_rpow (by linarith) hMT.pos_alpha.le
    exact hμle.trans (hpow.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hε.le α)))

end MarginCondition

section BayesPlugIn

/-- The binary plug-in classifier associated with a score function `h : E → ℝ`, returning `1`
where `1 / 2 < h x` and `0` otherwise. -/
noncomputable def bayesPlugIn {E : Type*} (h : E → ℝ) (x : E) : ℝ :=
  if (1 / 2 : ℝ) < h x then 1 else 0

theorem bayesPlugIn_def {E : Type*} (h : E → ℝ) (x : E) :
    bayesPlugIn h x = if (1 / 2 : ℝ) < h x then 1 else 0 :=
  rfl

@[simp, grind =]
theorem bayesPlugIn_eq_one_iff {E : Type*} {h : E → ℝ} {x : E} :
    bayesPlugIn h x = 1 ↔ (1 / 2 : ℝ) < h x := by
  rw [bayesPlugIn_def]
  split_ifs with hlt
  · exact iff_of_true rfl hlt
  · exact iff_of_false zero_ne_one hlt

@[simp, grind =]
theorem bayesPlugIn_eq_zero_iff {E : Type*} {h : E → ℝ} {x : E} :
    bayesPlugIn h x = 0 ↔ h x ≤ 1 / 2 := by
  rw [bayesPlugIn_def]
  split_ifs with hlt
  · exact iff_of_false one_ne_zero (not_le.mpr hlt)
  · exact iff_of_true rfl (not_lt.mp hlt)

theorem bayesPlugIn_zero_or_one {E : Type*} (h : E → ℝ) (x : E) :
    bayesPlugIn h x = 0 ∨ bayesPlugIn h x = 1 := by
  rw [bayesPlugIn_def]
  split_ifs <;> simp

@[fun_prop]
theorem measurable_bayesPlugIn {E : Type*} [MeasurableSpace E] {h : E → ℝ} (hh : Measurable h) :
    Measurable (bayesPlugIn h) := by
  change Measurable (fun x ↦ if (1 / 2 : ℝ) < h x then (1 : ℝ) else 0)
  exact Measurable.ite (measurableSet_lt measurable_const hh) measurable_const measurable_const

/-- Whenever the plug-in classifiers `bayesPlugIn h` and `bayesPlugIn hStar` disagree at `x`,
the pointwise error `|h x - hStar x|` is at least the margin `|hStar x - 1 / 2|`. -/
theorem abs_sub_half_le_of_bayesPlugIn_ne {E : Type*} {h hStar : E → ℝ} {x : E}
    (hne : bayesPlugIn h x ≠ bayesPlugIn hStar x) :
    |hStar x - 1 / 2| ≤ |h x - hStar x| := by
  rw [bayesPlugIn_def, bayesPlugIn_def] at hne
  by_cases h1 : (1 / 2 : ℝ) < h x <;> by_cases h2 : (1 / 2 : ℝ) < hStar x
  · simp only [h1, h2, ↓reduceIte, ne_eq, not_true_eq_false] at hne
  · have hle : hStar x ≤ 1 / 2 := le_of_not_gt h2
    rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_pos (sub_pos.mpr (lt_of_le_of_lt hle h1))]
    linarith
  · have hle : h x ≤ 1 / 2 := le_of_not_gt h1
    rw [abs_of_pos (sub_pos.mpr h2), abs_of_neg (sub_neg.mpr (lt_of_le_of_lt hle h2))]
    linarith
  · simp only [h1, h2, ↓reduceIte, ne_eq, not_true_eq_false] at hne

private lemma integrable_snd_of_ae_zero_or_one {E : Type*} [MeasurableSpace E]
    {ωLaw : Measure (E × ℝ)} [IsFiniteMeasure ωLaw]
    (hLabel : ∀ᵐ p ∂ωLaw, p.2 = 0 ∨ p.2 = 1) :
    Integrable (fun p : E × ℝ ↦ p.2) ωLaw := by
  refine Integrable.of_mem_Icc 0 1 measurable_snd.aemeasurable ?_
  filter_upwards [hLabel] with p hp
  rcases hp with hp | hp <;> simp [hp]

private lemma ae_nonneg_of_trunc_nonneg {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {g : E → ℝ} (hg : Measurable g)
    (hPos : ∀ n : ℕ, 0 ≤ ∫ x in {x | -(n : ℝ) ≤ g x ∧ g x < 0}, g x ∂μ) :
    ∀ᵐ x ∂μ, 0 ≤ g x := by
  let S : ℕ → Set E := fun n ↦ {x | -(n : ℝ) ≤ g x ∧ g x < 0}
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦
    (measurableSet_le measurable_const hg).inter (measurableSet_lt hg measurable_const)
  have hS_null : ∀ n, μ (S n) = 0 := by
    intro n
    have hIntOn : IntegrableOn g (S n) μ :=
      Integrable.of_mem_Icc (-(n : ℝ)) 0 hg.aemeasurable
        (by filter_upwards [ae_restrict_mem (hS_meas n)] with x hx; exact ⟨hx.1, hx.2.le⟩)
    have hNegNonneg : ∀ᵐ x ∂(μ.restrict (S n)), 0 ≤ -g x := by
      filter_upwards [ae_restrict_mem (hS_meas n)] with x hx; linarith [hx.2]
    have hEq0 : ∫ x in S n, (-g x) ∂μ = 0 :=
      le_antisymm (by rw [integral_neg]; linarith [hPos n]) (integral_nonneg_of_ae hNegNonneg)
    have hAeZero : (-g) =ᵐ[μ.restrict (S n)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hNegNonneg hIntOn.neg).mp hEq0
    simpa using (show ∀ᵐ x ∂(μ.restrict (S n)), False by
      filter_upwards [hAeZero, ae_restrict_mem (hS_meas n)] with x hx1 hx2
      have : -g x = 0 := hx1; linarith [hx2.2])
  have hUnion : {x | g x < 0} = ⋃ n : ℕ, S n := by
    ext x; simp only [Set.mem_ofPred_eq, mem_iUnion, S]
    refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ hn.2⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (-g x); exact ⟨n, by linarith, hx⟩
  rw [ae_iff]
  change μ {x | ¬ 0 ≤ g x} = 0
  simp only [not_le]
  rw [hUnion]
  exact measure_iUnion_null hS_null

private lemma ae_bounds_of_condExp {E : Type*} [MeasurableSpace E]
    {ωLaw : Measure (E × ℝ)} [IsProbabilityMeasure ωLaw]
    (hLabel : ∀ᵐ p ∂ωLaw, p.2 = 0 ∨ p.2 = 1)
    {hStar : E → ℝ} (hhStar : Measurable hStar)
    (hReg : ∀ s, MeasurableSet s →
      ∫ p in s ×ˢ Set.univ, p.2 ∂ωLaw = ∫ x in s, hStar x ∂ωLaw.fst) :
    ∀ᵐ x ∂ωLaw.fst, 0 ≤ hStar x ∧ hStar x ≤ 1 := by
  have hSndInt : Integrable (fun p : E × ℝ ↦ p.2) ωLaw :=
    integrable_snd_of_ae_zero_or_one hLabel
  have h_nonneg : ∀ᵐ x ∂ωLaw.fst, 0 ≤ hStar x := by
    refine ae_nonneg_of_trunc_nonneg hhStar fun n ↦ ?_
    have hs : MeasurableSet {x | -(n : ℝ) ≤ hStar x ∧ hStar x < 0} :=
      (measurableSet_le measurable_const hhStar).inter (measurableSet_lt hhStar measurable_const)
    rw [← hReg _ hs]
    refine setIntegral_nonneg_ae (hs.prod MeasurableSet.univ) ?_
    filter_upwards [hLabel] with p hp _
    rcases hp with hp | hp <;> simp [hp]
  have h_le_one : ∀ᵐ x ∂ωLaw.fst, hStar x ≤ 1 := by
    have h1_le : ∀ᵐ x ∂ωLaw.fst, 0 ≤ 1 - hStar x := by
      refine ae_nonneg_of_trunc_nonneg (measurable_const.sub hhStar) fun n ↦ ?_
      let T : Set E := {x | -(n : ℝ) ≤ 1 - hStar x ∧ 1 - hStar x < 0}
      have hT : MeasurableSet T :=
        (measurableSet_le measurable_const (measurable_const.sub hhStar)).inter
          (measurableSet_lt (measurable_const.sub hhStar) measurable_const)
      have hIntOn : IntegrableOn hStar T ωLaw.fst := by
        refine Integrable.of_mem_Icc 1 (1 + (n : ℝ)) hhStar.aemeasurable ?_
        filter_upwards [ae_restrict_mem hT] with x hx
        exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [integral_sub integrableOn_const hIntOn, ← hReg T hT]
      have hLe : ∫ p in T ×ˢ Set.univ, p.2 ∂ωLaw ≤
          ∫ _ in T ×ˢ Set.univ, (1 : ℝ) ∂ωLaw := by
        refine setIntegral_mono_ae (Integrable.integrableOn hSndInt) integrableOn_const ?_
        filter_upwards [hLabel] with p hp
        rcases hp with hp | hp <;> simp [hp]
      have hEq1 : ∫ _ in T, (1 : ℝ) ∂ωLaw.fst =
          ∫ _ in T ×ˢ Set.univ, (1 : ℝ) ∂ωLaw := by
        simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
        rw [prod_univ, ← Measure.fst_apply hT]
      linarith
    filter_upwards [h1_le] with x hx
    linarith
  exact h_nonneg.and h_le_one

private lemma error_eq_integral_linear {E : Type*} [MeasurableSpace E]
    {ωLaw : Measure (E × ℝ)}
    (hLabel : ∀ᵐ p ∂ωLaw, p.2 = 0 ∨ p.2 = 1)
    {c : E → ℝ} (hc : Measurable c) (hc01 : ∀ x, c x = 0 ∨ c x = 1) :
    ωLaw.real {p : E × ℝ | c p.1 ≠ p.2} =
      ∫ p : E × ℝ, c p.1 + (1 - 2 * c p.1) * p.2 ∂ωLaw := by
  have hc_set : MeasurableSet {p : E × ℝ | c p.1 ≠ p.2} :=
    (measurableSet_eq_fun (hc.comp measurable_fst) measurable_snd).compl
  have hInd : ωLaw.real {p : E × ℝ | c p.1 ≠ p.2} =
      ∫ p : E × ℝ,
        {p : E × ℝ | c p.1 ≠ p.2}.indicator (fun _ ↦ (1 : ℝ)) p ∂ωLaw := by
    rw [integral_indicator hc_set, setIntegral_const, smul_eq_mul, mul_one]
  rw [hInd]
  refine integral_congr_ae ?_
  filter_upwards [hLabel] with p hp
  rcases hc01 p.1 with h | h <;> rcases hp with hp | hp
  · simp [h, hp]
  · simp [h, hp]
  · simp [h, hp]
  · simp [h, hp]; norm_num

private lemma setIntegral_one_sub_two_snd {E : Type*} [MeasurableSpace E]
    {ωLaw : Measure (E × ℝ)} [IsProbabilityMeasure ωLaw]
    (hLabel : ∀ᵐ p ∂ωLaw, p.2 = 0 ∨ p.2 = 1)
    {hStar : E → ℝ}
    (hReg : ∀ s, MeasurableSet s →
      ∫ p in s ×ˢ Set.univ, p.2 ∂ωLaw = ∫ x in s, hStar x ∂ωLaw.fst)
    (hIntStar : Integrable hStar ωLaw.fst)
    {s : Set E} (hs : MeasurableSet s) :
    ∫ p in s ×ˢ Set.univ, (1 - 2 * p.2) ∂ωLaw =
      ∫ x in s, (1 - 2 * hStar x) ∂ωLaw.fst := by
  have hSndInt : Integrable (fun p : E × ℝ ↦ p.2) ωLaw :=
    integrable_snd_of_ae_zero_or_one hLabel
  rw [integral_sub integrableOn_const (Integrable.integrableOn (hSndInt.const_mul 2)),
    integral_sub integrableOn_const (Integrable.integrableOn (hIntStar.const_mul 2)),
    integral_const_mul, integral_const_mul, hReg s hs]
  simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  rw [prod_univ, ← Measure.fst_apply hs]

/-- Exact excess-risk representation in terms of the Bayes plug-in classifier and regression
margin: for any `{0, 1}`-valued measurable classifier `ℓ`, the difference in classification
error against `bayesPlugIn hStar` equals
`∫ x, 2 * |hStar x - 1 / 2| * (if ℓ x ≠ bayesPlugIn hStar x then 1 else 0) ∂μ`. -/
theorem excessRisk_eq_integral_margin
    {E : Type*} [MeasurableSpace E]
    {ωLaw : Measure (E × ℝ)} [IsProbabilityMeasure ωLaw]
    (hLabel : ∀ᵐ p ∂ωLaw, p.2 = 0 ∨ p.2 = 1)
    {μ : Measure E} (hμ : μ = ωLaw.fst)
    {hStar : E → ℝ} (hhStar : Measurable hStar)
    (hReg : ∀ s, MeasurableSet s →
      ∫ p in s ×ˢ Set.univ, p.2 ∂ωLaw = ∫ x in s, hStar x ∂μ)
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) (hℓ01 : ∀ x, ℓ x = 0 ∨ ℓ x = 1) :
    ωLaw.real {p | ℓ p.1 ≠ p.2} - ωLaw.real {p | bayesPlugIn hStar p.1 ≠ p.2} =
      ∫ x, 2 * |hStar x - 1 / 2| *
        (if ℓ x ≠ bayesPlugIn hStar x then (1 : ℝ) else 0) ∂μ := by
  subst hμ
  let ℓStar : E → ℝ := bayesPlugIn hStar
  have hℓStar : Measurable ℓStar := measurable_bayesPlugIn hhStar
  have hℓStar01 : ∀ x, ℓStar x = 0 ∨ ℓStar x = 1 := bayesPlugIn_zero_or_one hStar
  have hSndInt : Integrable (fun p : E × ℝ ↦ p.2) ωLaw :=
    integrable_snd_of_ae_zero_or_one hLabel
  have hIntStar : Integrable hStar ωLaw.fst :=
    Integrable.of_mem_Icc 0 1 hhStar.aemeasurable (ae_bounds_of_condExp hLabel hhStar hReg)
  have hLinInt : ∀ {c : E → ℝ}, Measurable c → (∀ x, c x = 0 ∨ c x = 1) →
      Integrable (fun p : E × ℝ ↦ c p.1 + (1 - 2 * c p.1) * p.2) ωLaw := by
    intro c hc hc01
    have hcm : Measurable (fun p : E × ℝ ↦ c p.1 + (1 - 2 * c p.1) * p.2) :=
      (hc.comp measurable_fst).add
        ((measurable_const.sub ((hc.comp measurable_fst).const_mul 2)).mul measurable_snd)
    refine Integrable.of_mem_Icc (-1) 1 hcm.aemeasurable ?_
    filter_upwards [hLabel] with p hp
    rcases hc01 p.1 with h | h <;> rcases hp with hp | hp
    · simp [h, hp]
    · simp [h, hp]
    · simp [h, hp]
    · simp [h, hp]; norm_num
  rw [error_eq_integral_linear hLabel hℓ hℓ01,
    error_eq_integral_linear hLabel hℓStar hℓStar01,
    ← integral_sub (hLinInt hℓ hℓ01) (hLinInt hℓStar hℓStar01)]
  have hSubEq : (fun p : E × ℝ ↦
      (ℓ p.1 + (1 - 2 * ℓ p.1) * p.2) - (ℓStar p.1 + (1 - 2 * ℓStar p.1) * p.2)) =
      fun p : E × ℝ ↦ (ℓ p.1 - ℓStar p.1) * (1 - 2 * p.2) := by
    ext p; ring
  rw [hSubEq]
  let A : Set E := {x | ℓ x = 1 ∧ ℓStar x = 0}
  let B : Set E := {x | ℓ x = 0 ∧ ℓStar x = 1}
  have hA : MeasurableSet A :=
    (measurableSet_eq_fun hℓ measurable_const).inter
      (measurableSet_eq_fun hℓStar measurable_const)
  have hB : MeasurableSet B :=
    (measurableSet_eq_fun hℓ measurable_const).inter
      (measurableSet_eq_fun hℓStar measurable_const)
  have hSplitProd : (fun p : E × ℝ ↦ (ℓ p.1 - ℓStar p.1) * (1 - 2 * p.2)) =
      fun p : E × ℝ ↦ (A ×ˢ Set.univ).indicator (fun p ↦ 1 - 2 * p.2) p -
        (B ×ˢ Set.univ).indicator (fun p ↦ 1 - 2 * p.2) p := by
    ext p
    rcases hℓ01 p.1 with h | h <;> rcases hℓStar01 p.1 with hs | hs <;> simp [A, B, h, hs]
  have hOneSubInt : Integrable (fun p : E × ℝ ↦ 1 - 2 * p.2) ωLaw :=
    (integrable_const 1).sub (hSndInt.const_mul 2)
  rw [hSplitProd, integral_sub (Integrable.indicator hOneSubInt (hA.prod MeasurableSet.univ))
    (Integrable.indicator hOneSubInt (hB.prod MeasurableSet.univ)),
    integral_indicator (hA.prod MeasurableSet.univ),
    integral_indicator (hB.prod MeasurableSet.univ),
    setIntegral_one_sub_two_snd hLabel hReg hIntStar hA,
    setIntegral_one_sub_two_snd hLabel hReg hIntStar hB]
  have hOneSubStarInt : Integrable (fun x ↦ 1 - 2 * hStar x) ωLaw.fst :=
    (integrable_const 1).sub (hIntStar.const_mul 2)
  rw [← integral_indicator hA, ← integral_indicator hB,
    ← integral_sub (Integrable.indicator hOneSubStarInt hA)
      (Integrable.indicator hOneSubStarInt hB)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rcases hℓ01 x with hℓ0 | hℓ1 <;> rcases hℓStar01 x with hs0 | hs1
  · have hA_not : x ∉ A := by simp [A, hℓ0]
    have hB_not : x ∉ B := by simp [B, hs0]
    have heq : ¬ ℓ x ≠ bayesPlugIn hStar x := not_not.mpr (hℓ0.trans hs0.symm)
    rw [indicator_of_notMem hA_not, indicator_of_notMem hB_not]
    simp only [heq, ↓reduceIte, mul_zero, sub_self]
  · have hgt : (1 / 2 : ℝ) < hStar x := bayesPlugIn_eq_one_iff.mp hs1
    have hA_not : x ∉ A := by simp [A, hℓ0]
    have hB_mem : x ∈ B := by simp [B, hℓ0, hs1]
    have hne : ℓ x ≠ bayesPlugIn hStar x := by
      intro h; exact absurd (hℓ0.symm.trans (h.trans hs1)) zero_ne_one
    rw [indicator_of_notMem hA_not, indicator_of_mem hB_mem, abs_of_pos (sub_pos.mpr hgt)]
    split_ifs
    rw [mul_one]; ring
  · have hle : hStar x ≤ 1 / 2 := bayesPlugIn_eq_zero_iff.mp hs0
    have hA_mem : x ∈ A := by simp [A, hℓ1, hs0]
    have hB_not : x ∉ B := by simp [B, hℓ1]
    have hne : ℓ x ≠ bayesPlugIn hStar x := by
      intro h; exact absurd (hℓ1.symm.trans (h.trans hs0)) one_ne_zero
    rw [indicator_of_mem hA_mem, indicator_of_notMem hB_not, abs_of_nonpos (sub_nonpos.mpr hle)]
    split_ifs
    rw [mul_one]; ring
  · have hA_not : x ∉ A := by simp [A, hs1]
    have hB_not : x ∉ B := by simp [B, hℓ1]
    have heq : ¬ ℓ x ≠ bayesPlugIn hStar x := not_not.mpr (hℓ1.trans hs1.symm)
    rw [indicator_of_notMem hA_not, indicator_of_notMem hB_not]
    simp only [heq, ↓reduceIte, mul_zero, sub_self]

end BayesPlugIn

section AudibertTsybakov

private lemma exists_dyadic_shell {δ r : ℝ} (hδ : 0 < δ) (hr : δ < r) :
    ∃ k : ℕ, (2 : ℝ) ^ k * δ < r ∧ r ≤ (2 : ℝ) ^ (k + 1) * δ := by
  have hEx : ∃ k : ℕ, r ≤ (2 : ℝ) ^ (k + 1) * δ := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (r / δ) (by norm_num : (1 : ℝ) < 2)
    refine ⟨k, ((div_lt_iff₀ hδ).mp (hk.trans ?_)).le⟩
    rw [pow_succ]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
  classical
  let k : ℕ := Nat.find hEx
  refine ⟨k, ?_, Nat.find_spec hEx⟩
  cases hk0 : k with
  | zero => simpa using hr
  | succ m => exact lt_of_not_ge (Nat.find_min hEx (by omega))

private lemma pow_two_mul_exp_neg_le {α a : ℝ} (hα : 0 < α) (ha : 0 < a) (k : ℕ) :
    ((2 : ℝ) ^ (k + 1)) ^ (1 + α) * Real.exp (-a * (4 : ℝ) ^ k) ≤
      2 ^ (1 + α) * ((Nat.ceil (1 + α)).factorial : ℝ) / a ^ (Nat.ceil (1 + α)) *
        (1 / 2 : ℝ) ^ k := by
  let m : ℕ := Nat.ceil (1 + α)
  have hm_ge : 1 + α ≤ (m : ℝ) := Nat.le_ceil (1 + α)
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hPow : ((2 : ℝ) ^ (k + 1)) ^ (1 + α) ≤ 2 ^ (1 + α) * (2 : ℝ) ^ (k * m) := by
    rw [pow_succ', Real.mul_rpow (by positivity) (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ((2 : ℝ) ^ k) ^ (1 + α)
        = (2 : ℝ) ^ ((k : ℝ) * (1 + α)) := by
          rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num)]
      _ ≤ (2 : ℝ) ^ ((k : ℝ) * (m : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_left hm_ge (Nat.cast_nonneg k))
      _ = (2 : ℝ) ^ (k * m) := by rw [← Nat.cast_mul, Real.rpow_natCast]
  have hExp : Real.exp (-a * (4 : ℝ) ^ k) ≤
      ((m.factorial : ℝ) / a ^ m) / (4 : ℝ) ^ (k * m) := by
    have hTay : (a * (4 : ℝ) ^ k) ^ m / (m.factorial : ℝ) ≤ Real.exp (a * (4 : ℝ) ^ k) :=
      Real.pow_div_factorial_le_exp (a * (4 : ℝ) ^ k) (by positivity) m
    have hRecip : (Real.exp (a * (4 : ℝ) ^ k))⁻¹ ≤
        ((a * (4 : ℝ) ^ k) ^ m / (m.factorial : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) hTay
    rw [neg_mul, Real.exp_neg]
    refine hRecip.trans_eq ?_
    rw [inv_div, mul_pow, ← pow_mul, mul_comm k m]
    ring
  have hHalf : ((2 : ℝ) ^ (k * m) / (4 : ℝ) ^ (k * m)) ≤ (1 / 2 : ℝ) ^ k := by
    have h4 : (4 : ℝ) ^ (k * m) = (2 : ℝ) ^ (k * m) * (2 : ℝ) ^ (k * m) := by
      rw [← mul_pow]; norm_num
    rw [h4, div_mul_cancel_left₀ (by positivity), ← inv_pow, one_div, mul_comm k m, pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      (pow_le_of_le_one (by positivity) (by norm_num) hm_pos.ne') k
  calc ((2 : ℝ) ^ (k + 1)) ^ (1 + α) * Real.exp (-a * (4 : ℝ) ^ k)
      ≤ (2 ^ (1 + α) * (2 : ℝ) ^ (k * m)) *
          (((m.factorial : ℝ) / a ^ m) / (4 : ℝ) ^ (k * m)) :=
        mul_le_mul hPow hExp (by positivity) (by positivity)
    _ = 2 ^ (1 + α) * (m.factorial : ℝ) / a ^ m *
          ((2 : ℝ) ^ (k * m) / (4 : ℝ) ^ (k * m)) := by ring
    _ ≤ 2 ^ (1 + α) * (m.factorial : ℝ) / a ^ m * (1 / 2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left hHalf (by positivity)

private lemma lintegral_plugIn_le
    {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {μ : Measure E} {P : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    {hStar : E → ℝ} {hEst : Ω → E → ℝ}
    (hhStar : Measurable hStar) (hhEst : Measurable (Function.uncurry hEst))
    {α C₀ K_prob c_rate : ℝ} (hα : 0 < α) (hK : 0 < K_prob) (hc : 0 < c_rate)
    (hMT : IsMammenTsybakov μ hStar α C₀)
    {n : ℕ} (hn : 0 < n)
    (hTail : ∀ x : E, ∀ t : ℝ, 0 < t →
      P.real {ω | c_rate * Real.sqrt (t / (n : ℝ)) < |hEst ω x - hStar x|} ≤
        K_prob * Real.exp (-t)) :
    ∫⁻ ω, (∫⁻ x, ENNReal.ofReal (2 * |hStar x - 1 / 2| *
      (if bayesPlugIn (hEst ω) x ≠ bayesPlugIn hStar x then (1 : ℝ) else 0)) ∂μ) ∂P ≤
      ENNReal.ofReal (2 * max C₀ (2 ^ α) *
        (1 + K_prob * 2 ^ (2 + α) * ((Nat.ceil (1 + α)).factorial : ℝ) *
          c_rate ^ (2 * Nat.ceil (1 + α))) * (n : ℝ) ^ (-(1 + α) / 2)) := by
  let C₁ : ℝ := max C₀ (2 ^ α)
  have hC₁ : 0 < C₁ := lt_of_lt_of_le hMT.pos_const (le_max_left _ _)
  let δ : ℝ := (n : ℝ) ^ (-(1 / 2 : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hδ : 0 < δ := Real.rpow_pos_of_pos hn_pos _
  let S_inner : Set E := {x | 0 < |hStar x - 1 / 2| ∧ |hStar x - 1 / 2| ≤ δ}
  let S_shell : ℕ → Set E := fun k ↦
    {x | (2 : ℝ) ^ k * δ < |hStar x - 1 / 2| ∧ |hStar x - 1 / 2| ≤ (2 : ℝ) ^ (k + 1) * δ}
  let E_err : Ω × E → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (2 * |hStar p.2 - 1 / 2| *
      (if bayesPlugIn (hEst p.1) p.2 ≠ bayesPlugIn hStar p.2 then (1 : ℝ) else 0))
  let B_shell : ℕ → Set (Ω × E) := fun k ↦
    {p | (2 : ℝ) ^ k * δ < |hEst p.1 p.2 - hStar p.2|}
  have hAbsStar : Measurable (fun x ↦ |hStar x - 1 / 2|) :=
    continuous_abs.measurable.comp (hhStar.sub measurable_const)
  have hS_inner_meas : MeasurableSet S_inner :=
    (measurableSet_lt measurable_const hAbsStar).inter (measurableSet_le hAbsStar measurable_const)
  have hS_shell_meas : ∀ k, MeasurableSet (S_shell k) := fun k ↦
    (measurableSet_lt measurable_const hAbsStar).inter (measurableSet_le hAbsStar measurable_const)
  have hB_meas : ∀ k, MeasurableSet (B_shell k) := fun k ↦
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (hhEst.sub (hhStar.comp measurable_snd)))
  let c_shell : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (2 * ((2 : ℝ) ^ (k + 1) * δ))
  let f_shell : ℕ → Ω × E → ℝ≥0∞ := fun k p ↦
    (S_shell k).indicator (fun _ ↦ c_shell k) p.2 *
      (B_shell k).indicator (fun _ ↦ (1 : ℝ≥0∞)) p
  have hf_meas : ∀ k, Measurable (f_shell k) := fun k ↦
    ((measurable_const.indicator (hS_shell_meas k)).comp measurable_snd).mul
      (measurable_const.indicator (hB_meas k))
  let inner_ind : E → ℝ≥0∞ := S_inner.indicator (fun _ ↦ ENNReal.ofReal (2 * δ))
  have hPt : ∀ ω x, E_err (ω, x) ≤ inner_ind x + ∑' k : ℕ, f_shell k (ω, x) := by
    intro ω x
    by_cases h0 : |hStar x - 1 / 2| = 0
    · simp only [E_err, h0, mul_zero, zero_mul, ENNReal.ofReal_zero, zero_le]
    · have hpos : 0 < |hStar x - 1 / 2| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
      by_cases hle : |hStar x - 1 / 2| ≤ δ
      · have hVal : 2 * |hStar x - 1 / 2| *
            (if bayesPlugIn (hEst ω) x ≠ bayesPlugIn hStar x then 1 else 0) ≤ 2 * δ := by
          split_ifs <;> linarith
        refine (ENNReal.ofReal_le_ofReal hVal).trans ?_
        have hx : x ∈ S_inner := ⟨hpos, hle⟩
        simp only [inner_ind, indicator_of_mem hx]; exact le_self_add
      · obtain ⟨k, hk1, hk2⟩ := exists_dyadic_shell hδ (lt_of_not_ge hle)
        by_cases hne : bayesPlugIn (hEst ω) x ≠ bayesPlugIn hStar x
        · have hB : (ω, x) ∈ B_shell k :=
            lt_of_lt_of_le hk1 (abs_sub_half_le_of_bayesPlugIn_ne hne)
          have hVal : 2 * |hStar x - 1 / 2| *
              (if bayesPlugIn (hEst ω) x ≠ bayesPlugIn hStar x then 1 else 0) ≤
              2 * ((2 : ℝ) ^ (k + 1) * δ) := by
            split_ifs; linarith
          have hx : x ∈ S_shell k := ⟨hk1, hk2⟩
          refine (ENNReal.ofReal_le_ofReal hVal).trans (le_trans (le_of_eq ?_)
            (le_trans (le_tsum (fun k ↦ f_shell k (ω, x)) k) le_add_self))
          simp only [f_shell, indicator_of_mem hx, indicator_of_mem hB, mul_one, c_shell]
        · simp only [E_err, hne, ↓reduceIte, mul_zero, ENNReal.ofReal_zero, zero_le]
  have hStep1 : ∫⁻ ω, (∫⁻ x, E_err (ω, x) ∂μ) ∂P ≤
      (∫⁻ ω, (∫⁻ x, inner_ind x ∂μ) ∂P) +
        ∑' k : ℕ, ∫⁻ ω, (∫⁻ x, f_shell k (ω, x) ∂μ) ∂P := by
    calc ∫⁻ ω, (∫⁻ x, E_err (ω, x) ∂μ) ∂P
        ≤ ∫⁻ ω, (∫⁻ x, inner_ind x + ∑' k : ℕ, f_shell k (ω, x) ∂μ) ∂P :=
          lintegral_mono fun ω ↦ lintegral_mono fun x ↦ hPt ω x
      _ = ∫⁻ ω, ((∫⁻ x, inner_ind x ∂μ) +
            ∑' k : ℕ, ∫⁻ x, f_shell k (ω, x) ∂μ) ∂P := by
          refine lintegral_congr fun ω ↦ ?_
          rw [lintegral_add_left (measurable_const.indicator hS_inner_meas)]
          congr 1
          refine lintegral_tsum fun k ↦
            ((hf_meas k).comp (measurable_const.prodMk measurable_id)).aemeasurable
      _ = (∫⁻ ω, (∫⁻ x, inner_ind x ∂μ) ∂P) +
            ∑' k : ℕ, ∫⁻ ω, (∫⁻ x, f_shell k (ω, x) ∂μ) ∂P := by
          rw [lintegral_add_left measurable_const]
          congr 1
          exact lintegral_tsum fun k ↦
            (Measurable.lintegral_prod_right (hf_meas k)).aemeasurable
  have hInner :
      (∫⁻ _, (∫⁻ x, inner_ind x ∂μ) ∂P) ≤
        ENNReal.ofReal (2 * C₁ * δ ^ (1 + α)) := by
    rw [lintegral_const, measure_univ, mul_one]
    dsimp only [inner_ind]
    rw [lintegral_indicator hS_inner_meas, setLIntegral_const,
      ← ofReal_measureReal, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left (measureReal_margin_le_all hMT hδ) (by positivity)).trans_eq
        (by rw [Real.rpow_add hδ, Real.rpow_one]; ring))
  let A_const : ℝ := 2 * C₁ * K_prob * 2 ^ (1 + α) * ((Nat.ceil (1 + α)).factorial : ℝ) *
    c_rate ^ (2 * Nat.ceil (1 + α)) * δ ^ (1 + α)
  have hShell : ∀ k : ℕ,
      (∫⁻ ω, (∫⁻ x, f_shell k (ω, x) ∂μ) ∂P) ≤
        ENNReal.ofReal A_const * (2⁻¹ : ℝ≥0∞) ^ k := by
    intro k
    rw [lintegral_lintegral_swap (hf_meas k).aemeasurable]
    have hP_bd : ∀ x, (∫⁻ ω, f_shell k (ω, x) ∂P) ≤
        (S_shell k).indicator (fun _ ↦ c_shell k) x *
          ENNReal.ofReal (K_prob * Real.exp (- (4 : ℝ) ^ k / c_rate ^ 2)) := by
      intro x
      have hBx : MeasurableSet {ω | (2 : ℝ) ^ k * δ < |hEst ω x - hStar x|} :=
        (hB_meas k).preimage (measurable_id.prodMk measurable_const)
      change ∫⁻ ω, (S_shell k).indicator (fun _ ↦ c_shell k) x *
          {ω | (2 : ℝ) ^ k * δ < |hEst ω x - hStar x|}.indicator (fun _ ↦ 1) ω ∂P ≤ _
      rw [lintegral_const_mul _ (measurable_const.indicator hBx)]
      gcongr
      rw [lintegral_indicator hBx, setLIntegral_const, one_mul, ← ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal ?_
      let t_k : ℝ := (4 : ℝ) ^ k / c_rate ^ 2
      have hEqRate : c_rate * Real.sqrt (t_k / (n : ℝ)) = (2 : ℝ) ^ k * δ := by
        have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [show t_k = (4 : ℝ) ^ k / c_rate ^ 2 from rfl, h4, div_div,
          Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity),
          Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le,
          show δ = (n : ℝ) ^ (-(1 / 2 : ℝ)) from rfl, Real.rpow_neg hn_pos.le,
          ← Real.sqrt_eq_rpow]
        field_simp
      have hT := hTail x t_k (by positivity)
      rw [hEqRate] at hT
      simpa [t_k, neg_div] using hT
    refine (lintegral_mono hP_bd).trans ?_
    rw [lintegral_mul_const _ (measurable_const.indicator (hS_shell_meas k)),
      lintegral_indicator (hS_shell_meas k), setLIntegral_const, ← ofReal_measureReal]
    change ENNReal.ofReal (2 * ((2 : ℝ) ^ (k + 1) * δ)) *
        ENNReal.ofReal (μ.real (S_shell k)) *
        ENNReal.ofReal (K_prob * Real.exp (- (4 : ℝ) ^ k / c_rate ^ 2)) ≤ _
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have hHalfEq : (2⁻¹ : ℝ≥0∞) ^ k = ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
      rw [ENNReal.ofReal_pow (by positivity), one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat]
    rw [hHalfEq, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hSub : S_shell k ⊆
        {x | 0 < |hStar x - 1 / 2| ∧ |hStar x - 1 / 2| ≤ (2 : ℝ) ^ (k + 1) * δ} :=
      fun x hx ↦ ⟨lt_trans (by positivity) hx.1, hx.2⟩
    have hμ_shell : μ.real (S_shell k) ≤ C₁ * ((2 : ℝ) ^ (k + 1) * δ) ^ α :=
      (measureReal_mono hSub).trans (measureReal_margin_le_all hMT (by positivity))
    have hExpBd := pow_two_mul_exp_neg_le hα (show 0 < 1 / c_rate ^ 2 by positivity) k
    have hNeg4 : -(4 : ℝ) ^ k / c_rate ^ 2 = -(1 / c_rate ^ 2) * (4 : ℝ) ^ k := by ring
    calc 2 * ((2 : ℝ) ^ (k + 1) * δ) * μ.real (S_shell k) *
          (K_prob * Real.exp (-(4 : ℝ) ^ k / c_rate ^ 2))
        ≤ 2 * ((2 : ℝ) ^ (k + 1) * δ) * (C₁ * ((2 : ℝ) ^ (k + 1) * δ) ^ α) *
            (K_prob * Real.exp (-(4 : ℝ) ^ k / c_rate ^ 2)) := by gcongr
      _ = 2 * C₁ * K_prob *
            (((2 : ℝ) ^ (k + 1)) ^ (1 + α) * Real.exp (-(1 / c_rate ^ 2) * (4 : ℝ) ^ k)) *
            δ ^ (1 + α) := by
          rw [hNeg4, Real.mul_rpow (by positivity) hδ.le,
            Real.rpow_add (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1)),
            Real.rpow_one, Real.rpow_add hδ, Real.rpow_one]
          ring
      _ ≤ 2 * C₁ * K_prob *
            (2 ^ (1 + α) * ((Nat.ceil (1 + α)).factorial : ℝ) /
              (1 / c_rate ^ 2) ^ (Nat.ceil (1 + α)) * (1 / 2 : ℝ) ^ k) * δ ^ (1 + α) := by
          gcongr
      _ = A_const * (1 / 2 : ℝ) ^ k := by
          simp only [A_const, one_div, inv_pow, div_inv_eq_mul, ← pow_mul]
          rw [mul_comm 2 (Nat.ceil (1 + α))]; ring
  have hSumShell : ∑' k : ℕ, ∫⁻ ω, (∫⁻ x, f_shell k (ω, x) ∂μ) ∂P ≤
      ENNReal.ofReal (2 * A_const) := by
    calc ∑' k : ℕ, ∫⁻ ω, (∫⁻ x, f_shell k (ω, x) ∂μ) ∂P
        ≤ ∑' k : ℕ, ENNReal.ofReal A_const * (2⁻¹ : ℝ≥0∞) ^ k := tsum_le_tsum hShell
      _ = ENNReal.ofReal A_const * ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (2 * A_const) := by
          rw [ENNReal.tsum_geometric_two, mul_comm, ← ENNReal.ofReal_ofNat,
            ← ENNReal.ofReal_mul (by norm_num)]
  have hDeltaPow : δ ^ (1 + α) = (n : ℝ) ^ (-(1 + α) / 2) := by
    rw [show δ = (n : ℝ) ^ (-(1 / 2 : ℝ)) from rfl, ← Real.rpow_mul hn_pos.le]; congr 1; ring
  refine hStep1.trans ((add_le_add hInner hSumShell).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have hTwoPow : (2 : ℝ) * (2 : ℝ) ^ (1 + α) = (2 : ℝ) ^ (2 + α) := by
    calc (2 : ℝ) * (2 : ℝ) ^ (1 + α)
        = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 + α) := by norm_num
      _ = (2 : ℝ) ^ (1 + (1 + α)) := (Real.rpow_add (by positivity) 1 (1 + α)).symm
      _ = (2 : ℝ) ^ (2 + α) := by congr 1; ring
  calc 2 * C₁ * δ ^ (1 + α) + 2 * A_const
      = 2 * C₁ * (1 + K_prob * (2 * 2 ^ (1 + α)) * ((Nat.ceil (1 + α)).factorial : ℝ) *
          c_rate ^ (2 * Nat.ceil (1 + α))) * δ ^ (1 + α) := by simp only [A_const]; ring
    _ = 2 * max C₀ (2 ^ α) *
          (1 + K_prob * 2 ^ (2 + α) * ((Nat.ceil (1 + α)).factorial : ℝ) *
            c_rate ^ (2 * Nat.ceil (1 + α))) * (n : ℝ) ^ (-(1 + α) / 2) := by
        rw [hTwoPow, hDeltaPow]

/-- Audibert–Tsybakov Lemma 3.1: pointwise exponential concentration of a regression estimator
`hEst` around `hStar` at rate `n ^ (-1 / 2)` together with the Mammen–Tsybakov margin condition
with exponent `α` yields expected plug-in excess risk `O(n ^ (-(1 + α) / 2))`. -/
theorem audibert_tsybakov_excess_risk
    {α C₀ K_prob c_rate : ℝ} (hα : 0 < α) (hC₀ : 0 < C₀)
    (hK : 0 < K_prob) (hc : 0 < c_rate) :
    ∃ C_res > 0, ∀ {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
      {μ : Measure E} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
      {hStar : E → ℝ}, Measurable hStar → IsMammenTsybakov μ hStar α C₀ →
      ∀ {hEst : Ω → E → ℝ}, Measurable (Function.uncurry hEst) →
      ∀ {n : ℕ}, 0 < n →
      (∀ x : E, ∀ t : ℝ, 0 < t →
        P.real {ω | c_rate * Real.sqrt (t / (n : ℝ)) < |hEst ω x - hStar x|} ≤
          K_prob * Real.exp (-t)) →
      ∫ ω, (∫ x, 2 * |hStar x - 1 / 2| *
        (if bayesPlugIn (hEst ω) x ≠ bayesPlugIn hStar x then (1 : ℝ) else 0) ∂μ) ∂P ≤
        C_res * (n : ℝ) ^ (-(1 + α) / 2) := by
  let C_res : ℝ := 2 * max C₀ (2 ^ α) *
    (1 + K_prob * 2 ^ (2 + α) * ((Nat.ceil (1 + α)).factorial : ℝ) *
      c_rate ^ (2 * Nat.ceil (1 + α)))
  refine ⟨C_res, by positivity, ?_⟩
  intro E Ω _ _ μ P _ _ hStar hhStar hMT hEst hhEst n hn hTail
  let f : Ω → E → ℝ := fun ω x ↦ 2 * |hStar x - 1 / 2| *
    (if bayesPlugIn (hEst ω) x ≠ bayesPlugIn hStar x then (1 : ℝ) else 0)
  have hf_prod : Measurable (fun p : Ω × E ↦ f p.1 p.2) := by
    have hEstPlug : Measurable (fun p : Ω × E ↦ bayesPlugIn (hEst p.1) p.2) := by
      change Measurable (fun p : Ω × E ↦
        if (1 / 2 : ℝ) < Function.uncurry hEst p then (1 : ℝ) else 0)
      exact Measurable.ite (measurableSet_lt measurable_const hhEst)
        measurable_const measurable_const
    have hNe : MeasurableSet
        {p : Ω × E | bayesPlugIn (hEst p.1) p.2 ≠ bayesPlugIn hStar p.2} :=
      (measurableSet_eq_fun hEstPlug ((measurable_bayesPlugIn hhStar).comp measurable_snd)).compl
    exact (measurable_const.mul
      (continuous_abs.measurable.comp ((hhStar.comp measurable_snd).sub measurable_const))).mul
      (Measurable.ite hNe measurable_const measurable_const)
  let G' : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ x, ENNReal.ofReal (f ω x) ∂μ
  have hG'_meas : Measurable G' :=
    Measurable.lintegral_prod_right (ENNReal.measurable_ofReal.comp hf_prod)
  have hLintLe : ∫⁻ ω, G' ω ∂P ≤ ENNReal.ofReal (C_res * (n : ℝ) ^ (-(1 + α) / 2)) :=
    lintegral_plugIn_le hhStar hhEst hα hK hc hMT hn hTail
  have hG'_lt : ∀ᵐ ω ∂P, G' ω < ⊤ :=
    ae_lt_top hG'_meas (lt_of_le_of_lt hLintLe ENNReal.ofReal_lt_top).ne
  have hInnerEq : (fun ω ↦ ∫ x, f ω x ∂μ) = fun ω ↦ (G' ω).toReal := by
    ext ω
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ by positivity)
      (hf_prod.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  rw [show (fun ω ↦ ∫ x, 2 * |hStar x - 1 / 2| *
      (if bayesPlugIn (hEst ω) x ≠ bayesPlugIn hStar x then (1 : ℝ) else 0) ∂μ) =
      fun ω ↦ ∫ x, f ω x ∂μ from rfl,
    hInnerEq, integral_toReal hG'_meas.aemeasurable hG'_lt]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hLintLe).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end AudibertTsybakov

end Papers.arxiv_2206_13472
