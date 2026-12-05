module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacques Demongeot, Quentin Griette, Yvon
   Maday, Pierre Magal, "A Kermack-McKendrick model with age of infection starting from a single
   or multiple cohorts of infected patients", arXiv:2205.15634,
   https://arxiv.org/abs/2205.15634, DOI: https://doi.org/10.1098/rspa.2022.0381. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Age-Structured Kermack–McKendrick Parameters, Functionals, and Characteristic PDE

This module establishes the foundational definitions and PDE-to-Volterra characteristic reduction
for the age-structured Kermack–McKendrick epidemic model:

* **Admissible transmission and infectiousness profiles & reproduction kernel**:
  `IsAdmissibleTransmission`, `IsAdmissibleInfectiousness`,
  and `reproductionKernel` $\Gamma(a) = e^{-\nu a} \beta(a)$, together with
  measurability, pointwise bounds, and $L^1([0, \infty))$ integrability for $\nu > 0$.
* **Population functionals, initial infectious load, and characteristic density**:
  `totalInfected`, `totalContagious`,
  `incidenceFlow`, `susceptibleFromFlow`,
  `initialInfectiousLoad`, and `characteristicDensity`,
  including continuity of `initialInfectiousLoad` on $[t_0, \infty)$ for general measurable bounded
  $\beta$ and $i_0 \in L^1([0, \infty))$ via compactly supported continuous $L^1$ approximation.
* **Characteristic PDE formulation and Volterra reduction**:
  `deriv_along_characteristic_eq_add_partials`,
  `IsCharacteristicPDESolution`, integration of $S(t)$ and $i(t, a)$ along
  characteristics, and reduction of the incidence flow $N(t)$ to the nonlinear Volterra equation
  `IsVolterraEpidemicSolution`.

## Main declarations

* `IsAdmissibleTransmission`, `IsAdmissibleInfectiousness`,
  `reproductionKernel`, `integrableOn_reproductionKernel_Ici`.
* `totalInfected`, `totalContagious`,
  `incidenceFlow`, `susceptibleFromFlow`,
  `initialInfectiousLoad`, `continuousOn_initialInfectiousLoad`,
  `characteristicDensity`,
  `integrableOn_characteristicDensity`.
* `deriv_along_characteristic_eq_add_partials`,
  `IsCharacteristicPDESolution`,
  `IsCharacteristicPDESolution.susceptible_eq`,
  `IsCharacteristicPDESolution.density_eq_characteristicDensity`,
  `incidenceFlow_characteristicDensity_eq`,
  `IsCharacteristicPDESolution.volterra_eq`,
  `IsVolterraEpidemicSolution`,
  `IsCharacteristicPDESolution.isVolterraEpidemicSolution`.

## Source correspondence

Formalizes the foundational PDE and characteristic Volterra reduction of Section 2
(`DGMM-Juin-02-2022.tex`, `arXiv:2205.15634v2`):
* `\label{Section2}`, and equation `(4.2)`:
  `IsAdmissibleTransmission`, `IsAdmissibleInfectiousness`, `reproductionKernel`.
* `\label{Section2}`, equations `(2.1)`–`(2.7)`:
  `totalInfected`, `totalContagious`, `incidenceFlow`, `susceptibleFromFlow`,
  `initialInfectiousLoad`, `characteristicDensity`, `IsCharacteristicPDESolution`,
  `IsVolterraEpidemicSolution`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_15634

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

/-! ### 1. Admissible Parameters and Reproduction Kernel -/

section Parameters

/-- Admissibility of a time-dependent transmission rate `τ : ℝ → ℝ` on `[t₀, ∞)`: continuity on
`[t₀, ∞)`, nonnegativity on `[t₀, ∞)`, and uniform upper boundedness on `[t₀, ∞)`. -/
def IsAdmissibleTransmission (t₀ : ℝ) (τ : ℝ → ℝ) : Prop :=
  ContinuousOn τ (Set.Ici t₀) ∧ (∀ t ≥ t₀, 0 ≤ τ t) ∧ ∃ M, ∀ t ≥ t₀, τ t ≤ M

/-- Definitional expansion of `IsAdmissibleTransmission`. -/
theorem isAdmissibleTransmission_def (t₀ : ℝ) (τ : ℝ → ℝ) :
    IsAdmissibleTransmission t₀ τ =
      (ContinuousOn τ (Set.Ici t₀) ∧ (∀ t ≥ t₀, 0 ≤ τ t) ∧ ∃ M, ∀ t ≥ t₀, τ t ≤ M) := rfl

@[simp, grind =]
theorem isAdmissibleTransmission_iff {t₀ : ℝ} {τ : ℝ → ℝ} :
    IsAdmissibleTransmission t₀ τ ↔
      ContinuousOn τ (Set.Ici t₀) ∧ (∀ t ≥ t₀, 0 ≤ τ t) ∧ ∃ M, ∀ t ≥ t₀, τ t ≤ M := Iff.rfl

/-- An admissible transmission rate is continuous on `[t₀, ∞)`. -/
theorem IsAdmissibleTransmission.continuousOn {t₀ : ℝ} {τ : ℝ → ℝ}
    (h : IsAdmissibleTransmission t₀ τ) : ContinuousOn τ (Set.Ici t₀) := h.1

/-- An admissible transmission rate is nonnegative on `[t₀, ∞)`. -/
theorem IsAdmissibleTransmission.nonneg {t₀ : ℝ} {τ : ℝ → ℝ}
    (h : IsAdmissibleTransmission t₀ τ) {t : ℝ} (ht : t ≥ t₀) : 0 ≤ τ t := h.2.1 t ht

/-- An admissible transmission rate admits a uniform upper bound on `[t₀, ∞)`. -/
theorem IsAdmissibleTransmission.exists_bound {t₀ : ℝ} {τ : ℝ → ℝ}
    (h : IsAdmissibleTransmission t₀ τ) : ∃ M, ∀ t ≥ t₀, τ t ≤ M := h.2.2

/-- Every nonnegative constant function is an admissible transmission rate on `[t₀, ∞)`. -/
theorem isAdmissibleTransmission_const (t₀ : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    IsAdmissibleTransmission t₀ (fun _ ↦ c) :=
  ⟨continuousOn_const, fun _ _ ↦ hc, c, fun _ _ ↦ le_rfl⟩

/-- Admissibility of an age-of-infection infectiousness profile `β : ℝ → ℝ`: Borel measurability of
its indicator on `[0, ∞)` and pointwise values in `[0, 1]` for all `a ≥ 0`. -/
def IsAdmissibleInfectiousness (β : ℝ → ℝ) : Prop :=
  Measurable (Set.indicator (Set.Ici 0) β) ∧ ∀ a ≥ 0, 0 ≤ β a ∧ β a ≤ 1

/-- Definitional expansion of `IsAdmissibleInfectiousness`. -/
theorem isAdmissibleInfectiousness_def (β : ℝ → ℝ) :
    IsAdmissibleInfectiousness β =
      (Measurable (Set.indicator (Set.Ici 0) β) ∧ ∀ a ≥ 0, 0 ≤ β a ∧ β a ≤ 1) := rfl

@[simp, grind =]
theorem isAdmissibleInfectiousness_iff {β : ℝ → ℝ} :
    IsAdmissibleInfectiousness β ↔
      Measurable (Set.indicator (Set.Ici 0) β) ∧ ∀ a ≥ 0, 0 ≤ β a ∧ β a ≤ 1 := Iff.rfl

/-- Indicator measurability on `[0, ∞)` for an admissible infectiousness profile. -/
theorem IsAdmissibleInfectiousness.measurable_indicator {β : ℝ → ℝ}
    (h : IsAdmissibleInfectiousness β) : Measurable (Set.indicator (Set.Ici 0) β) := h.1

/-- Nonnegativity on `[0, ∞)` of an admissible infectiousness profile. -/
theorem IsAdmissibleInfectiousness.nonneg {β : ℝ → ℝ}
    (h : IsAdmissibleInfectiousness β) {a : ℝ} (ha : a ≥ 0) : 0 ≤ β a := (h.2 a ha).1

/-- Upper bound by `1` on `[0, ∞)` of an admissible infectiousness profile. -/
theorem IsAdmissibleInfectiousness.le_one {β : ℝ → ℝ}
    (h : IsAdmissibleInfectiousness β) {a : ℝ} (ha : a ≥ 0) : β a ≤ 1 := (h.2 a ha).2

/-- Any profile `β` that is continuous on `[0, ∞)` and takes values in `[0, 1]` on `[0, ∞)` is an
admissible infectiousness profile. -/
theorem isAdmissibleInfectiousness_of_continuousOn {β : ℝ → ℝ}
    (hcont : ContinuousOn β (Set.Ici 0)) (hb : ∀ a ≥ 0, 0 ≤ β a ∧ β a ≤ 1) :
    IsAdmissibleInfectiousness β := by
  refine ⟨?_, hb⟩
  have hg_cont : Continuous (fun x : ℝ ↦ β (max 0 x)) :=
    hcont.comp_continuous (continuous_const.max continuous_id) fun x ↦ le_max_left 0 x
  have hind_eq : Set.indicator (Set.Ici 0) β =
      Set.indicator (Set.Ici 0) (fun x : ℝ ↦ β (max 0 x)) := by
    ext x; by_cases hx : x ∈ Set.Ici (0 : ℝ)
    · simp [hx, max_eq_right (mem_Ici.mp hx)]
    · simp [hx]
  exact hind_eq ▸ hg_cont.measurable.indicator measurableSet_Ici

/-- Every constant `c ∈ [0, 1]` defines an admissible infectiousness profile. -/
theorem isAdmissibleInfectiousness_const {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    IsAdmissibleInfectiousness (fun _ ↦ c) :=
  isAdmissibleInfectiousness_of_continuousOn continuousOn_const fun _ _ ↦ ⟨hc₀, hc₁⟩

/-- The survival-weighted infectiousness (reproduction) kernel `Γ(a) = exp(-ν * a) * β(a)`. -/
noncomputable def reproductionKernel (ν : ℝ) (β : ℝ → ℝ) (a : ℝ) : ℝ :=
  Real.exp (-ν * a) * β a

/-- Function-level definitional equation for `reproductionKernel`. -/
theorem reproductionKernel_def (ν : ℝ) (β : ℝ → ℝ) :
    reproductionKernel ν β = fun a ↦ Real.exp (-ν * a) * β a := rfl

@[simp, grind =]
theorem reproductionKernel_apply (ν : ℝ) (β : ℝ → ℝ) (a : ℝ) :
    reproductionKernel ν β a = Real.exp (-ν * a) * β a := rfl

/-- Measurability of the `[0, ∞)`-indicator of `reproductionKernel ν β` when `β` is admissible. -/
theorem measurable_indicator_reproductionKernel (ν : ℝ) {β : ℝ → ℝ}
    (hβ : IsAdmissibleInfectiousness β) :
    Measurable (Set.indicator (Set.Ici 0) (reproductionKernel ν β)) := by
  have heq : Set.indicator (Set.Ici 0) (reproductionKernel ν β) =
      fun a ↦ Real.exp (-ν * a) * Set.indicator (Set.Ici 0) β a := by
    ext a; by_cases ha : a ∈ Set.Ici (0 : ℝ) <;> simp [ha]
  exact heq ▸ (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
    hβ.measurable_indicator

/-- Nonnegativity of `reproductionKernel ν β a` for `a ≥ 0` when `β` is admissible. -/
theorem reproductionKernel_nonneg (ν : ℝ) {β : ℝ → ℝ}
    (hβ : IsAdmissibleInfectiousness β) {a : ℝ} (ha : a ≥ 0) :
    0 ≤ reproductionKernel ν β a :=
  mul_nonneg (Real.exp_nonneg _) (hβ.nonneg ha)

/-- Upper bound `reproductionKernel ν β a ≤ exp(-ν * a)` for `a ≥ 0` when `β` is admissible. -/
theorem reproductionKernel_le_exp (ν : ℝ) {β : ℝ → ℝ}
    (hβ : IsAdmissibleInfectiousness β) {a : ℝ} (ha : a ≥ 0) :
    reproductionKernel ν β a ≤ Real.exp (-ν * a) := by
  simpa using mul_le_mul_of_nonneg_left (hβ.le_one ha) (Real.exp_nonneg (-ν * a))

/-- Upper bound `reproductionKernel ν β a ≤ 1` for `ν ≥ 0` and `a ≥ 0` when `β` is admissible. -/
theorem reproductionKernel_le_one {ν : ℝ} {β : ℝ → ℝ} (hν : 0 ≤ ν)
    (hβ : IsAdmissibleInfectiousness β) {a : ℝ} (ha : a ≥ 0) :
    reproductionKernel ν β a ≤ 1 := by
  refine (reproductionKernel_le_exp ν hβ ha).trans ?_
  simpa using Real.exp_le_exp.mpr (by nlinarith : -ν * a ≤ 0)

/-- Integrability of `reproductionKernel ν β` on `[0, ∞)` when `ν > 0` and `β` is admissible. -/
theorem integrableOn_reproductionKernel_Ici {ν : ℝ} {β : ℝ → ℝ} (hν : 0 < ν)
    (hβ : IsAdmissibleInfectiousness β) :
    IntegrableOn (reproductionKernel ν β) (Set.Ici 0) := by
  have hexp : IntegrableOn (fun a : ℝ ↦ Real.exp (-ν * a)) (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (b := (0 : ℝ))).mpr
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hν) 0)
  have hmeas : AEStronglyMeasurable (reproductionKernel ν β) (volume.restrict (Set.Ici 0)) := by
    refine ((measurable_indicator_reproductionKernel ν hβ).aestronglyMeasurable
      (μ := volume.restrict (Set.Ici 0))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with a ha; simp [ha]
  refine hexp.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with a ha
  rw [Real.norm_of_nonneg (reproductionKernel_nonneg ν hβ ha)]
  exact reproductionKernel_le_exp ν hβ ha

end Parameters

/-! ### 2. Half-Line Measure, Primitive, and Calculus Helpers -/

section Helpers

/-- Right-translation invariance of half-line integrals:
`∫ a in [s, ∞), f a = ∫ a in [0, ∞), f (a + s)`. -/
theorem setIntegral_Ici_add_right (f : ℝ → ℝ) (s : ℝ) :
    (∫ a in Set.Ici s, f a) = ∫ a in Set.Ici 0, f (a + s) := by
  have hEmb : MeasurableEmbedding (fun a : ℝ ↦ a + s) :=
    (Homeomorph.addRight s).isClosedEmbedding.measurableEmbedding
  have hpre : (fun a : ℝ ↦ a + s) ⁻¹' Set.Ici s = Set.Ici 0 := by ext x; simp [Set.mem_Ici]
  calc
    (∫ a in Set.Ici s, f a) =
        ∫ a in Set.Ici s, f a ∂Measure.map (fun a : ℝ ↦ a + s) volume := by
      rw [map_add_right_eq_self]
    _ = ∫ a in (fun a : ℝ ↦ a + s) ⁻¹' Set.Ici s, f (a + s) := hEmb.setIntegral_map f (Set.Ici s)
    _ = ∫ a in Set.Ici 0, f (a + s) := by rw [hpre]

private lemma integrableOn_comp_sub_right_Ici {f : ℝ → ℝ} {s : ℝ}
    (hf : IntegrableOn f (Set.Ici 0)) : IntegrableOn (fun a ↦ f (a - s)) (Set.Ici s) := by
  have hEmb : MeasurableEmbedding (fun a : ℝ ↦ a - s) :=
    (Homeomorph.subRight s).isClosedEmbedding.measurableEmbedding
  have hpre : (fun a : ℝ ↦ a - s) ⁻¹' Set.Ici 0 = Set.Ici s := by ext x; simp [Set.mem_Ici]
  rw [← hpre]; rw [← map_add_right_eq_self volume (-s)] at hf
  exact hEmb.integrableOn_map_iff.mp (by simpa [sub_eq_add_neg] using hf)

/-- Decomposition of a half-line integral on `[0, ∞)` at `c ≥ 0` into `0..c` plus `[c, ∞)`. -/
theorem setIntegral_Ici_eq_intervalIntegral_add_Ici {f : ℝ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : IntegrableOn f (Set.Ici 0)) :
    (∫ x in Set.Ici 0, f x) = (∫ x in 0..c, f x) + ∫ x in Set.Ici c, f x := by
  have hsub := integral_Ici_sub_Ici hf hc
  rw [integral_Ico_eq_integral_Ioc, ← integral_of_le hc] at hsub; linarith

/-- Continuity on `[t₀, ∞)` follows from continuity on every compact subinterval `[t₀, T]`. -/
theorem continuousOn_Ici_of_forall_Icc {F : ℝ → ℝ} {t₀ : ℝ}
    (hIcc : ∀ T ≥ t₀, ContinuousOn F (Set.Icc t₀ T)) : ContinuousOn F (Set.Ici t₀) := by
  intro t ht
  have ht₀ : t₀ ≤ t := mem_Ici.mp ht
  have hc := hIcc (t + 1) (by linarith)
  rcases eq_or_lt_of_le ht₀ with rfl | ht_gt
  · exact (hc.continuousWithinAt ⟨le_rfl, by linarith⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE (by linarith))
  · exact ((hc.continuousWithinAt ⟨ht_gt.le, by linarith⟩).continuousAt
      (Icc_mem_nhds ht_gt (by linarith))).continuousWithinAt

/-- Fundamental theorem of calculus within `[t₀, ∞)` for a continuous integrand on `[t₀, ∞)`. -/
theorem hasDerivWithinAt_primitive_Ici {f : ℝ → ℝ} {t₀ t : ℝ}
    (hf : ContinuousOn f (Set.Ici t₀)) (ht : t ≥ t₀) :
    HasDerivWithinAt (fun u ↦ ∫ σ in t₀..u, f σ) (f t) (Set.Ici t₀) t := by
  have hsub_uIcc : uIcc t₀ t ⊆ Set.Ici t₀ := by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self
  have hint : IntervalIntegrable f volume t₀ t :=
    ((hf.mono hsub_uIcc).integrableOn_Icc).intervalIntegrable
  rcases eq_or_lt_of_le ht with rfl | ht_gt
  · have : intervalIntegral.FTCFilter t₀ (𝓝[Set.Ici t₀] t₀) (𝓝[Set.Ioi t₀] t₀) :=
      intervalIntegral.FTCFilter.nhdsRight t₀
    exact intervalIntegral.integral_hasDerivWithinAt_right hint
      ((hf.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi t₀)
      ((hf t₀ le_rfl).mono Ioi_subset_Ici_self)
  · have hFact : Fact (t ∈ Set.Icc t₀ (t + 1)) := ⟨⟨ht_gt.le, by linarith⟩⟩
    have hIcc : Set.Icc t₀ (t + 1) ⊆ Set.Ici t₀ := Icc_subset_Ici_self
    have hcont_t : ContinuousWithinAt f (Set.Icc t₀ (t + 1)) t := (hf t ht).mono hIcc
    have : intervalIntegral.FTCFilter t (𝓝[Set.Icc t₀ (t + 1)] t) (𝓝[Set.Icc t₀ (t + 1)] t) :=
      inferInstance
    have hd_Icc : HasDerivWithinAt (fun u ↦ ∫ σ in t₀..u, f σ) (f t) (Set.Icc t₀ (t + 1)) t :=
      intervalIntegral.integral_hasDerivWithinAt_right hint
        ((hf.mono hIcc).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) hcont_t
    exact (hd_Icc.hasDerivAt (Icc_mem_nhds ht_gt (by linarith))).hasDerivWithinAt

private lemma integrableOn_shifted_infectiousness_mul {β i₀ : ℝ → ℝ}
    (hβ : IsAdmissibleInfectiousness β) (hi₀ : IntegrableOn i₀ (Set.Ici 0)) {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun a ↦ β (a + s) * i₀ a) (Set.Ici 0) := by
  have hβs := hβ.measurable_indicator.comp (measurable_id.add_const s)
  have hmeas : AEStronglyMeasurable (fun a ↦ β (a + s) * i₀ a) (volume.restrict (Set.Ici 0)) := by
    refine (hβs.aestronglyMeasurable.mul hi₀.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with a ha
    have has : a + s ∈ Set.Ici (0 : ℝ) := by dsimp [Set.Ici] at ha ⊢; linarith
    simp [has]
  refine hi₀.norm.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with a ha
  have has : 0 ≤ a + s := by dsimp [Set.Ici] at ha; linarith
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (hβ.nonneg has)]
  exact mul_le_of_le_one_left (abs_nonneg _) (hβ.le_one has)

private lemma integrable_indicator_mul_of_integrable {β g : ℝ → ℝ}
    (hβ : IsAdmissibleInfectiousness β) (hg : Integrable g) (s : ℝ) :
    Integrable (fun a ↦ Set.indicator (Set.Ici 0) β (a + s) * g a) := by
  refine hg.norm.mono' ((hβ.measurable_indicator.comp
    (measurable_id.add_const s)).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (ae_of_all _ fun a ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  by_cases has : a + s ∈ Set.Ici (0 : ℝ)
  · simp only [has, indicator_of_mem, abs_of_nonneg (hβ.nonneg (mem_Ici.mp has))]
    exact mul_le_of_le_one_left (abs_nonneg _) (hβ.le_one (mem_Ici.mp has))
  · simp [has]

private lemma integrable_indicator_mul_sub_of_integrable {β g : ℝ → ℝ}
    (hβ : IsAdmissibleInfectiousness β) (hg : Integrable g) (s : ℝ) :
    Integrable (fun u ↦ Set.indicator (Set.Ici 0) β u * g (u - s)) := by
  have hgs : Integrable (fun u ↦ g (u - s)) := by
    simpa only [sub_eq_add_neg] using hg.comp_add_right (-s)
  refine hgs.norm.mono'
    (hβ.measurable_indicator.aestronglyMeasurable.mul hgs.aestronglyMeasurable)
    (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  by_cases hu : u ∈ Set.Ici (0 : ℝ)
  · simp only [hu, indicator_of_mem, abs_of_nonneg (hβ.nonneg (mem_Ici.mp hu))]
    exact mul_le_of_le_one_left (abs_nonneg _) (hβ.le_one (mem_Ici.mp hu))
  · simp [hu]

private lemma continuous_integral_indicator_mul_of_hasCompactSupport {β g : ℝ → ℝ}
    (hβ : IsAdmissibleInfectiousness β) (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    (hg_int : Integrable g) :
    Continuous (fun s : ℝ ↦ ∫ a, Set.indicator (Set.Ici 0) β (a + s) * g a) := by
  have hshift : ∀ s : ℝ, (∫ a, Set.indicator (Set.Ici 0) β (a + s) * g a) =
      ∫ u, Set.indicator (Set.Ici 0) β u * g (u - s) := fun s ↦ by
    simpa only [add_sub_cancel_right] using integral_add_right_eq_self
      (μ := volume) (fun u : ℝ ↦ Set.indicator (Set.Ici 0) β u * g (u - s)) s
  rw [Metric.continuous_iff]; intro s₀ ε hε
  obtain ⟨R, _, hR⟩ := hg_supp.isBounded.subset_closedBall_lt 0 (0 : ℝ)
  let K : Set ℝ := Set.Icc (s₀ - R - 1) (s₀ + R + 1)
  let M : ℝ := volume.real K + 1; have hM_pos : 0 < M := by positivity
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.mp
    (hg_supp.uniformContinuous_of_continuous hg_cont) (ε / (2 * M)) (by positivity)
  refine ⟨min δ₀ 1, lt_min hδ₀_pos zero_lt_one, fun s hs ↦ ?_⟩
  have hs_le_one : |s - s₀| ≤ 1 := by
    simpa [Real.dist_eq] using le_of_lt (lt_of_lt_of_le hs (min_le_right _ _))
  rw [abs_le] at hs_le_one
  rw [hshift s, hshift s₀, Real.dist_eq,
    ← integral_sub (integrable_indicator_mul_sub_of_integrable hβ hg_int s)
      (integrable_indicator_mul_sub_of_integrable hβ hg_int s₀)]
  have hvanish : ∀ u, u ∉ K →
      Set.indicator (Set.Ici 0) β u * g (u - s) -
        Set.indicator (Set.Ici 0) β u * g (u - s₀) = 0 := fun u hu ↦ by
    have hg0 : ∀ r : ℝ, s₀ - 1 ≤ r → r ≤ s₀ + 1 → g (u - r) = 0 := fun r hr₁ hr₂ ↦ by
      by_contra hne
      have hmem := hR (subset_tsupport g (Function.mem_support.mpr hne))
      rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hmem
      exact hu ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    simp [hg0 s (by linarith) (by linarith), hg0 s₀ (by linarith) (by linarith)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvanish]
  have hpt_le : ∀ u, ‖Set.indicator (Set.Ici 0) β u * g (u - s) -
      Set.indicator (Set.Ici 0) β u * g (u - s₀)‖ ≤ ε / (2 * M) := fun u ↦ by
    have hdist_u : dist (u - s) (u - s₀) < δ₀ := by
      rw [show dist (u - s) (u - s₀) = dist s s₀ by
        simp only [Real.dist_eq, show (u - s) - (u - s₀) = -(s - s₀) by ring, abs_neg]]
      exact lt_of_lt_of_le hs (min_le_left _ _)
    have hg_le : |g (u - s) - g (u - s₀)| ≤ ε / (2 * M) := by
      simpa [Real.dist_eq] using le_of_lt (hδ₀ hdist_u)
    rw [← mul_sub, Real.norm_eq_abs, abs_mul]
    by_cases hu : u ∈ Set.Ici (0 : ℝ)
    · simp only [hu, indicator_of_mem, abs_of_nonneg (hβ.nonneg (mem_Ici.mp hu))]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hβ.le_one (mem_Ici.mp hu))).trans hg_le
    · simp only [hu, not_false_eq_true, indicator_of_notMem, abs_zero, zero_mul]; positivity
  have hnorm_le := MeasureTheory.norm_setIntegral_le_of_norm_le_const_ae
    (μ := volume) (isCompact_Icc (a := s₀ - R - 1) (b := s₀ + R + 1)).measure_lt_top
    (ae_of_all _ hpt_le)
  rw [Real.norm_eq_abs] at hnorm_le
  refine lt_of_le_of_lt hnorm_le ?_
  calc ε / (2 * M) * volume.real K ≤ ε / (2 * M) * M := by gcongr; dsimp [M]; linarith
    _ = ε / 2 := by field_simp [hM_pos.ne']
    _ < ε := by linarith

end Helpers

/-! ### 3. Population Functionals, Initial Load, and Characteristic Density -/

section Functionals

/-- Total number of infected individuals at time `t`: `I(t) = ∫ a in [0, ∞), i t a`. -/
noncomputable def totalInfected (i : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := ∫ a in Set.Ici 0, i t a

/-- Function-level definitional equation for `totalInfected`. -/
theorem totalInfected_def (i : ℝ → ℝ → ℝ) :
    totalInfected i = fun t ↦ ∫ a in Set.Ici 0, i t a := rfl

@[simp, grind =]
theorem totalInfected_apply (i : ℝ → ℝ → ℝ) (t : ℝ) :
    totalInfected i t = ∫ a in Set.Ici 0, i t a := rfl

/-- Total number of contagious (infectious) individuals at time `t`:
`C(t) = ∫ a in [0, ∞), β a * i t a`. -/
noncomputable def totalContagious (β : ℝ → ℝ) (i : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ a in Set.Ici 0, β a * i t a

/-- Function-level definitional equation for `totalContagious`. -/
theorem totalContagious_def (β : ℝ → ℝ) (i : ℝ → ℝ → ℝ) :
    totalContagious β i = fun t ↦ ∫ a in Set.Ici 0, β a * i t a := rfl

@[simp, grind =]
theorem totalContagious_apply (β : ℝ → ℝ) (i : ℝ → ℝ → ℝ) (t : ℝ) :
    totalContagious β i t = ∫ a in Set.Ici 0, β a * i t a := rfl

/-- Flow of newly infected individuals at time `t`: `N(t) = τ(t) * S(t) * totalContagious β i t`. -/
noncomputable def incidenceFlow (τ S β : ℝ → ℝ) (i : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  τ t * S t * totalContagious β i t

/-- Function-level definitional equation for `incidenceFlow`. -/
theorem incidenceFlow_def (τ S β : ℝ → ℝ) (i : ℝ → ℝ → ℝ) :
    incidenceFlow τ S β i = fun t ↦ τ t * S t * totalContagious β i t := rfl

@[simp, grind =]
theorem incidenceFlow_apply (τ S β : ℝ → ℝ) (i : ℝ → ℝ → ℝ) (t : ℝ) :
    incidenceFlow τ S β i t = τ t * S t * totalContagious β i t := rfl

/-- Susceptible population trajectory reconstructed from the initial susceptible count `S₀` and
the incidence flow `N`: `S(t) = S₀ - ∫ σ in t₀..t, N σ`. -/
noncomputable def susceptibleFromFlow (t₀ S₀ : ℝ) (N : ℝ → ℝ) (t : ℝ) : ℝ :=
  S₀ - ∫ σ in t₀..t, N σ

/-- Function-level definitional equation for `susceptibleFromFlow`. -/
theorem susceptibleFromFlow_def (t₀ S₀ : ℝ) (N : ℝ → ℝ) :
    susceptibleFromFlow t₀ S₀ N = fun t ↦ S₀ - ∫ σ in t₀..t, N σ := rfl

@[simp, grind =]
theorem susceptibleFromFlow_apply (t₀ S₀ : ℝ) (N : ℝ → ℝ) (t : ℝ) :
    susceptibleFromFlow t₀ S₀ N t = S₀ - ∫ σ in t₀..t, N σ := rfl

/-- At the initial time `t₀`, `susceptibleFromFlow t₀ S₀ N t₀ = S₀`. -/
theorem susceptibleFromFlow_self (t₀ S₀ : ℝ) (N : ℝ → ℝ) :
    susceptibleFromFlow t₀ S₀ N t₀ = S₀ := by simp

/-- Continuity of `susceptibleFromFlow t₀ S₀ N` on `[t₀, ∞)` whenever `N` is continuous on
`[t₀, ∞)`. -/
theorem continuousOn_susceptibleFromFlow {t₀ S₀ : ℝ} {N : ℝ → ℝ}
    (hN : ContinuousOn N (Set.Ici t₀)) :
    ContinuousOn (susceptibleFromFlow t₀ S₀ N) (Set.Ici t₀) := by
  refine continuousOn_const.sub (continuousOn_Ici_of_forall_Icc fun T hT ↦ ?_)
  have hsub : uIcc t₀ T ⊆ Set.Ici t₀ := by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self
  have hc := intervalIntegral.continuousOn_primitive_interval
    (μ := volume) (hN.mono hsub).integrableOn_Icc
  rwa [uIcc_of_le hT] at hc

/-- Right/within-`[t₀, ∞)` derivative of `susceptibleFromFlow t₀ S₀ N`:
`HasDerivWithinAt (susceptibleFromFlow t₀ S₀ N) (-N t) (Set.Ici t₀) t` for `t ≥ t₀`. -/
theorem hasDerivWithinAt_susceptibleFromFlow {t₀ S₀ : ℝ} {N : ℝ → ℝ}
    (hN : ContinuousOn N (Set.Ici t₀)) {t : ℝ} (ht : t ≥ t₀) :
    HasDerivWithinAt (susceptibleFromFlow t₀ S₀ N) (-N t) (Set.Ici t₀) t :=
  (hasDerivWithinAt_primitive_Ici hN ht).const_sub S₀

/-- Infectious load produced at time `t` by the cohort initially present at time `t₀`:
`Λ(t) = exp(-ν * (t - t₀)) * ∫ a in [t - t₀, ∞), β a * i₀ (a - (t - t₀))`. -/
noncomputable def initialInfectiousLoad (t₀ ν : ℝ) (β i₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-ν * (t - t₀)) * ∫ a in Set.Ici (t - t₀), β a * i₀ (a - (t - t₀))

/-- Function-level definitional equation for `initialInfectiousLoad`. -/
theorem initialInfectiousLoad_def (t₀ ν : ℝ) (β i₀ : ℝ → ℝ) :
    initialInfectiousLoad t₀ ν β i₀ =
      fun t ↦ Real.exp (-ν * (t - t₀)) * ∫ a in Set.Ici (t - t₀), β a * i₀ (a - (t - t₀)) := rfl

@[simp, grind =]
theorem initialInfectiousLoad_apply (t₀ ν : ℝ) (β i₀ : ℝ → ℝ) (t : ℝ) :
    initialInfectiousLoad t₀ ν β i₀ t =
      Real.exp (-ν * (t - t₀)) * ∫ a in Set.Ici (t - t₀), β a * i₀ (a - (t - t₀)) := rfl

/-- Shifted-age representation of `initialInfectiousLoad` as an integral over `[0, ∞)`. -/
theorem initialInfectiousLoad_eq_integral_Ici_zero (t₀ ν : ℝ) (β i₀ : ℝ → ℝ) (t : ℝ) :
    initialInfectiousLoad t₀ ν β i₀ t =
      Real.exp (-ν * (t - t₀)) * ∫ a in Set.Ici 0, β (a + (t - t₀)) * i₀ a := by
  rw [initialInfectiousLoad_apply,
    setIntegral_Ici_add_right (fun a ↦ β a * i₀ (a - (t - t₀))) (t - t₀)]
  simp only [add_sub_cancel_right]

/-- Nonnegativity of `initialInfectiousLoad` for `t ≥ t₀` when `β` is admissible and `i₀ ≥ 0` on
`[0, ∞)`. -/
theorem initialInfectiousLoad_nonneg {t₀ ν : ℝ} {β i₀ : ℝ → ℝ}
    (hβ : IsAdmissibleInfectiousness β) (hi₀ : ∀ a ≥ 0, 0 ≤ i₀ a) {t : ℝ} (ht : t ≥ t₀) :
    0 ≤ initialInfectiousLoad t₀ ν β i₀ t := by
  rw [initialInfectiousLoad_eq_integral_Ici_zero]
  refine mul_nonneg (Real.exp_nonneg _) (setIntegral_nonneg measurableSet_Ici fun a ha ↦ ?_)
  exact mul_nonneg (hβ.nonneg (by linarith [mem_Ici.mp ha])) (hi₀ a (mem_Ici.mp ha))

/-- Upper bound `initialInfectiousLoad t₀ ν β i₀ t ≤ exp(-ν * (t - t₀)) * ∫ a in [0, ∞), |i₀ a|`
for `t ≥ t₀` when `β` is admissible and `i₀ ∈ L¹([0, ∞))`. -/
theorem initialInfectiousLoad_le {t₀ ν : ℝ} {β i₀ : ℝ → ℝ}
    (hβ : IsAdmissibleInfectiousness β) (hi₀ : IntegrableOn i₀ (Set.Ici 0))
    {t : ℝ} (ht : t ≥ t₀) :
    initialInfectiousLoad t₀ ν β i₀ t ≤
      Real.exp (-ν * (t - t₀)) * ∫ a in Set.Ici 0, |i₀ a| := by
  rw [initialInfectiousLoad_eq_integral_Ici_zero]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
  have hint := integrableOn_shifted_infectiousness_mul hβ hi₀ (sub_nonneg.mpr ht)
  have hnorm : |∫ a in Set.Ici 0, β (a + (t - t₀)) * i₀ a| ≤
      ∫ a in Set.Ici 0, ‖β (a + (t - t₀)) * i₀ a‖ := by
    simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
      (μ := volume.restrict (Set.Ici 0)) (fun a ↦ β (a + (t - t₀)) * i₀ a)
  refine (le_abs_self _).trans (hnorm.trans (setIntegral_mono_on hint.norm hi₀.abs
    measurableSet_Ici fun a ha ↦ ?_))
  have has : 0 ≤ a + (t - t₀) := by linarith [mem_Ici.mp ha]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hβ.nonneg has)]
  exact mul_le_of_le_one_left (abs_nonneg _) (hβ.le_one has)

/-- Continuity of `initialInfectiousLoad t₀ ν β i₀` on `[t₀, ∞)` for any admissible infectiousness
profile `β` (merely measurable and `[0, 1]`-valued on `[0, ∞)`) and `i₀ ∈ L¹([0, ∞))`. -/
theorem continuousOn_initialInfectiousLoad (t₀ ν : ℝ) {β i₀ : ℝ → ℝ}
    (hβ : IsAdmissibleInfectiousness β) (hi₀ : IntegrableOn i₀ (Set.Ici 0)) :
    ContinuousOn (initialInfectiousLoad t₀ ν β i₀) (Set.Ici t₀) := by
  let f : ℝ → ℝ := Set.indicator (Set.Ici 0) i₀
  have hf_int : Integrable f := (integrable_indicator_iff measurableSet_Ici).mpr hi₀
  let F : ℝ → ℝ := fun s ↦ ∫ a, Set.indicator (Set.Ici 0) β (a + s) * f a
  have hF_cont : Continuous F := by
    rw [Metric.continuous_iff]; intro s₀ ε hε
    obtain ⟨g, hg_supp, hg_approx, hg_cont, hg_int⟩ :=
      hf_int.exists_hasCompactSupport_integral_sub_le (show 0 < ε / 3 by positivity)
    let G : ℝ → ℝ := fun s ↦ ∫ a, Set.indicator (Set.Ici 0) β (a + s) * g a
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp
      (continuous_integral_indicator_mul_of_hasCompactSupport hβ hg_cont hg_supp hg_int)
      s₀ (ε / 3) (by positivity)
    have hFG_le : ∀ s : ℝ, |F s - G s| ≤ ε / 3 := fun s ↦ by
      have hint_f := integrable_indicator_mul_of_integrable hβ hf_int s
      have hint_g := integrable_indicator_mul_of_integrable hβ hg_int s
      dsimp only [F, G]; rw [← integral_sub hint_f hint_g]
      have hn : |∫ a, (Set.indicator (Set.Ici 0) β (a + s) * f a -
          Set.indicator (Set.Ici 0) β (a + s) * g a)| ≤
          ∫ a, ‖Set.indicator (Set.Ici 0) β (a + s) * f a -
            Set.indicator (Set.Ici 0) β (a + s) * g a‖ := by
        simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
          (μ := volume) (fun a ↦ Set.indicator (Set.Ici 0) β (a + s) * f a -
            Set.indicator (Set.Ici 0) β (a + s) * g a)
      refine (hn.trans ?_).trans hg_approx
      refine integral_mono (hint_f.sub hint_g).norm (hf_int.sub hg_int).norm fun a ↦ ?_
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      by_cases has : a + s ∈ Set.Ici (0 : ℝ)
      · simp only [has, indicator_of_mem, abs_of_nonneg (hβ.nonneg (mem_Ici.mp has))]
        exact mul_le_of_le_one_left (abs_nonneg _) (hβ.le_one (mem_Ici.mp has))
      · simp [has]
    refine ⟨δ, hδ_pos, fun s hs ↦ ?_⟩
    have hGs : |G s - G s₀| < ε / 3 := by simpa [Real.dist_eq] using hδ s hs
    have htri : |F s - F s₀| ≤ |F s - G s| + |G s - G s₀| + |G s₀ - F s₀| :=
      (abs_add_le (F s - G s + (G s - G s₀)) (G s₀ - F s₀)).trans
        (add_le_add_left (abs_add_le _ _) _) |>.trans_eq' (by ring_nf)
    rw [abs_sub_comm (G s₀) (F s₀)] at htri
    rw [Real.dist_eq]; linarith [hFG_le s, hFG_le s₀]
  have hexp_cont : ContinuousOn (fun t ↦ Real.exp (-ν * (t - t₀)) * F (t - t₀)) (Set.Ici t₀) :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
      (hF_cont.comp (continuous_id.sub continuous_const))).continuousOn
  refine hexp_cont.congr fun t ht ↦ ?_
  rw [initialInfectiousLoad_eq_integral_Ici_zero]; congr 1; dsimp only [F, f]
  rw [← MeasureTheory.integral_indicator measurableSet_Ici]; congr 1; ext a
  by_cases ha : a ∈ Set.Ici (0 : ℝ)
  · have has : a + (t - t₀) ∈ Set.Ici (0 : ℝ) := by dsimp [Set.Ici] at ha ht ⊢; linarith
    simp [ha, has]
  · simp [ha]

end Functionals

/-! ### 4. Characteristic Density and Age-Structured PDE Reduction -/

section CharacteristicPDE

/-- Age-structured infected density obtained by integrating along the characteristic lines
`t - a = const` from initial density `i₀` and boundary incidence flow `N`:
for `t - t₀ ≤ a`, `exp(-ν * (t - t₀)) * i₀ (a - (t - t₀))`;
for `a < t - t₀`, `exp(-ν * a) * N (t - a)`. -/
noncomputable def characteristicDensity (t₀ ν : ℝ) (i₀ N : ℝ → ℝ) (t a : ℝ) : ℝ :=
  if t - t₀ ≤ a then Real.exp (-ν * (t - t₀)) * i₀ (a - (t - t₀))
  else Real.exp (-ν * a) * N (t - a)

/-- Function-level definitional equation for `characteristicDensity`. -/
theorem characteristicDensity_def (t₀ ν : ℝ) (i₀ N : ℝ → ℝ) :
    characteristicDensity t₀ ν i₀ N = fun t a ↦
      if t - t₀ ≤ a then Real.exp (-ν * (t - t₀)) * i₀ (a - (t - t₀))
      else Real.exp (-ν * a) * N (t - a) := rfl

@[simp, grind =]
theorem characteristicDensity_apply (t₀ ν : ℝ) (i₀ N : ℝ → ℝ) (t a : ℝ) :
    characteristicDensity t₀ ν i₀ N t a =
      if t - t₀ ≤ a then Real.exp (-ν * (t - t₀)) * i₀ (a - (t - t₀))
      else Real.exp (-ν * a) * N (t - a) := rfl

/-- Evaluation of `characteristicDensity` in the initial-cohort regime `t - t₀ ≤ a`. -/
theorem characteristicDensity_of_le {t₀ ν : ℝ} {i₀ N : ℝ → ℝ} {t a : ℝ} (h : t - t₀ ≤ a) :
    characteristicDensity t₀ ν i₀ N t a = Real.exp (-ν * (t - t₀)) * i₀ (a - (t - t₀)) := by
  simp [characteristicDensity, h]

/-- Evaluation of `characteristicDensity` in the newly-infected regime `a < t - t₀`. -/
theorem characteristicDensity_of_lt {t₀ ν : ℝ} {i₀ N : ℝ → ℝ} {t a : ℝ} (h : a < t - t₀) :
    characteristicDensity t₀ ν i₀ N t a = Real.exp (-ν * a) * N (t - a) := by
  simp [characteristicDensity, not_le.mpr h]

/-- At the initial time `t₀`, `characteristicDensity t₀ ν i₀ N t₀ a = i₀ a` for every `a ≥ 0`. -/
theorem characteristicDensity_initial (t₀ ν : ℝ) (i₀ N : ℝ → ℝ) {a : ℝ} (ha : a ≥ 0) :
    characteristicDensity t₀ ν i₀ N t₀ a = i₀ a := by
  simp [ha]

/-- Integrability of `a ↦ characteristicDensity t₀ ν i₀ N t a` on `[0, ∞)` for `t ≥ t₀` whenever
`i₀ ∈ L¹([0, ∞))` and `N` is continuous on `[t₀, ∞)`. -/
theorem integrableOn_characteristicDensity {t₀ ν : ℝ} {i₀ N : ℝ → ℝ}
    (hi₀ : IntegrableOn i₀ (Set.Ici 0)) (hN : ContinuousOn N (Set.Ici t₀))
    {t : ℝ} (ht : t ≥ t₀) :
    IntegrableOn (characteristicDensity t₀ ν i₀ N t) (Set.Ici 0) := by
  rw [(Ico_union_Ici_eq_Ici (sub_nonneg.mpr ht)).symm]
  refine IntegrableOn.union ?_ ?_
  · have hcont_N : ContinuousOn (fun a ↦ Real.exp (-ν * a) * N (t - a)) (Set.Icc 0 (t - t₀)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hN.comp (continuousOn_const.sub continuousOn_id) fun a ha ↦ by
          dsimp [Set.Ici]; linarith [ha.2])
    exact (hcont_N.integrableOn_Icc.mono_set Ico_subset_Icc_self).congr_fun
      (fun a ha ↦ (characteristicDensity_of_lt ha.2).symm) measurableSet_Ico
  · have hint_tail : IntegrableOn
        (fun a ↦ Real.exp (-ν * (t - t₀)) * i₀ (a - (t - t₀))) (Set.Ici (t - t₀)) :=
      (integrableOn_comp_sub_right_Ici hi₀).const_mul _
    exact hint_tail.congr_fun
      (fun a ha ↦ (characteristicDensity_of_le (mem_Ici.mp ha)).symm) measurableSet_Ici

/-- Directional derivative along a characteristic line `(t + h, a + h)`: if the uncurried density
`Function.uncurry i` is Fréchet-differentiable at `(t, a)`, then `h ↦ i (t + h) (a + h)` has
derivative `∂_t i(t, a) + ∂_a i(t, a)` at `h = 0`. -/
theorem deriv_along_characteristic_eq_add_partials {i : ℝ → ℝ → ℝ} {t a : ℝ}
    (hi : DifferentiableAt ℝ (Function.uncurry i) (t, a)) :
    HasDerivAt (fun h : ℝ ↦ i (t + h) (a + h))
      (deriv (fun s ↦ i s a) t + deriv (fun b ↦ i t b) a) 0 := by
  let L := fderiv ℝ (Function.uncurry i) (t, a)
  have hF : HasFDerivAt (Function.uncurry i) L (t, a) := hi.hasFDerivAt
  have hF0 : HasFDerivAt (Function.uncurry i) L (t + 0, a + 0) := by simpa only [add_zero] using hF
  have hcomp : HasDerivAt (fun h : ℝ ↦ i (t + h) (a + h)) (L (1, 1)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun h : ℝ ↦ (t + h, a + h)) 0 hF0
      (((hasDerivAt_id (0 : ℝ)).const_add t).prodMk ((hasDerivAt_id (0 : ℝ)).const_add a))
  have h1 : HasDerivAt (fun s ↦ i s a) (L (1, 0)) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (s, a)) t hF
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t a))
  have h2 : HasDerivAt (fun b ↦ i t b) (L (0, 1)) a :=
    HasFDerivAt.comp_hasDerivAt (f := fun b : ℝ ↦ (t, b)) a hF
      ((hasDerivAt_const a t).prodMk (hasDerivAt_id a))
  have hL_eq : L (1, 1) = deriv (fun s ↦ i s a) t + deriv (fun b ↦ i t b) a := by
    rw [h1.deriv, h2.deriv, ← L.map_add]; congr 1; ext <;> simp
  rwa [hL_eq] at hcomp

/-- Characteristic solution predicate for the age-structured Kermack–McKendrick PDE system
with initial time `t₀`, initial susceptibles `S₀`, removal rate `ν`, transmission rate `τ`,
infectiousness profile `β`, and initial age distribution `i₀`:
encodes `S(t₀) = S₀`, `i(t₀, a) = i₀(a)` (`a ≥ 0`), continuity of `S` and `incidenceFlow τ S β i`
on `[t₀, ∞)`, age integrability `i(t, ·) ∈ L¹([0, ∞))`, the susceptible ODE `S'(t) = -N(t)`, the
boundary renewal condition `i(t, 0) = N(t)`, and exponential decay `(d/dh) i(t + h, a + h) =
-ν i(t + h, a + h)` along forward characteristic rays `h ≥ 0` from `t ≥ t₀`, `a ≥ 0`. -/
def IsCharacteristicPDESolution (t₀ S₀ ν : ℝ) (τ β i₀ S : ℝ → ℝ) (i : ℝ → ℝ → ℝ) : Prop :=
  S t₀ = S₀ ∧
  (∀ a ≥ 0, i t₀ a = i₀ a) ∧
  ContinuousOn S (Set.Ici t₀) ∧
  ContinuousOn (incidenceFlow τ S β i) (Set.Ici t₀) ∧
  (∀ t ≥ t₀, IntegrableOn (i t) (Set.Ici 0)) ∧
  (∀ t ≥ t₀, HasDerivWithinAt S (-incidenceFlow τ S β i t) (Set.Ici t₀) t) ∧
  (∀ t ≥ t₀, i t 0 = incidenceFlow τ S β i t) ∧
  (∀ t ≥ t₀, ∀ a ≥ 0,
    ContinuousOn (fun h ↦ i (t + h) (a + h)) (Set.Ici 0) ∧
    ∀ h ≥ 0, HasDerivWithinAt (fun u ↦ i (t + u) (a + u)) (-ν * i (t + h) (a + h)) (Set.Ici 0) h)

/-- Definitional expansion of `IsCharacteristicPDESolution`. -/
theorem isCharacteristicPDESolution_def (t₀ S₀ ν : ℝ) (τ β i₀ S : ℝ → ℝ) (i : ℝ → ℝ → ℝ) :
    IsCharacteristicPDESolution t₀ S₀ ν τ β i₀ S i =
      (S t₀ = S₀ ∧ (∀ a ≥ 0, i t₀ a = i₀ a) ∧ ContinuousOn S (Set.Ici t₀) ∧
        ContinuousOn (incidenceFlow τ S β i) (Set.Ici t₀) ∧
        (∀ t ≥ t₀, IntegrableOn (i t) (Set.Ici 0)) ∧
        (∀ t ≥ t₀, HasDerivWithinAt S (-incidenceFlow τ S β i t) (Set.Ici t₀) t) ∧
        (∀ t ≥ t₀, i t 0 = incidenceFlow τ S β i t) ∧
        (∀ t ≥ t₀, ∀ a ≥ 0,
          ContinuousOn (fun h ↦ i (t + h) (a + h)) (Set.Ici 0) ∧
          ∀ h ≥ 0, HasDerivWithinAt (fun u ↦ i (t + u) (a + u))
            (-ν * i (t + h) (a + h)) (Set.Ici 0) h)) := rfl

@[simp, grind =]
theorem isCharacteristicPDESolution_iff {t₀ S₀ ν : ℝ} {τ β i₀ S : ℝ → ℝ} {i : ℝ → ℝ → ℝ} :
    IsCharacteristicPDESolution t₀ S₀ ν τ β i₀ S i ↔
      S t₀ = S₀ ∧ (∀ a ≥ 0, i t₀ a = i₀ a) ∧ ContinuousOn S (Set.Ici t₀) ∧
      ContinuousOn (incidenceFlow τ S β i) (Set.Ici t₀) ∧
      (∀ t ≥ t₀, IntegrableOn (i t) (Set.Ici 0)) ∧
      (∀ t ≥ t₀, HasDerivWithinAt S (-incidenceFlow τ S β i t) (Set.Ici t₀) t) ∧
      (∀ t ≥ t₀, i t 0 = incidenceFlow τ S β i t) ∧
      (∀ t ≥ t₀, ∀ a ≥ 0,
        ContinuousOn (fun h ↦ i (t + h) (a + h)) (Set.Ici 0) ∧
        ∀ h ≥ 0, HasDerivWithinAt (fun u ↦ i (t + u) (a + u))
          (-ν * i (t + h) (a + h)) (Set.Ici 0) h) := Iff.rfl

private lemma eq_exp_mul_of_hasDerivWithinAt_Ici {g : ℝ → ℝ} {c T : ℝ} (hT : 0 ≤ T)
    (hcont : ContinuousOn g (Set.Ici 0))
    (hderiv : ∀ h ≥ 0, HasDerivWithinAt g (-c * g h) (Set.Ici 0) h) :
    g T = Real.exp (-c * T) * g 0 := by
  let ψ : ℝ → ℝ := fun h ↦ Real.exp (c * h) * g h
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hcont).mono
      Icc_subset_Ici_self
  have hψ_deriv : ∀ h ∈ Set.Ico 0 T, HasDerivWithinAt ψ 0 (Set.Ici h) h := fun h hh ↦ by
    have hc_lin : HasDerivAt (fun u : ℝ ↦ c * u) c h := by
      simpa only [mul_one] using (hasDerivAt_id' h).const_mul c
    convert hc_lin.exp.hasDerivWithinAt.mul ((hderiv h hh.1).mono (Ici_subset_Ici.mpr hh.1))
      using 1
    ring
  have hconst := constant_of_has_deriv_right_zero hψ_cont hψ_deriv T ⟨hT, le_rfl⟩
  dsimp only [ψ] at hconst; rw [mul_zero, Real.exp_zero, one_mul] at hconst
  calc
    g T = Real.exp (-c * T) * (Real.exp (c * T) * g T) := by
      rw [← mul_assoc, ← Real.exp_add, show -c * T + c * T = 0 by ring, Real.exp_zero, one_mul]
    _ = Real.exp (-c * T) * g 0 := by rw [hconst]

/-- Integration of the susceptible ODE along `[t₀, t]` for any `IsCharacteristicPDESolution`:
`S t = susceptibleFromFlow t₀ S₀ (incidenceFlow τ S β i) t` for all `t ≥ t₀`. -/
theorem IsCharacteristicPDESolution.susceptible_eq {t₀ S₀ ν : ℝ} {τ β i₀ S : ℝ → ℝ}
    {i : ℝ → ℝ → ℝ} (hsol : IsCharacteristicPDESolution t₀ S₀ ν τ β i₀ S i)
    {t : ℝ} (ht : t ≥ t₀) :
    S t = susceptibleFromFlow t₀ S₀ (incidenceFlow τ S β i) t := by
  rcases hsol with ⟨hS₀, _, hS_cont, hN_cont, _, hS_deriv, _, _⟩
  exact eq_of_has_deriv_right_eq
    (fun s hs ↦ (hS_deriv s hs.1).mono (Ici_subset_Ici.mpr hs.1))
    (fun s hs ↦ (hasDerivWithinAt_susceptibleFromFlow hN_cont hs.1).mono (Ici_subset_Ici.mpr hs.1))
    (hS_cont.mono Icc_subset_Ici_self)
    ((continuousOn_susceptibleFromFlow hN_cont).mono Icc_subset_Ici_self)
    (by simp [hS₀]) t ⟨ht, le_rfl⟩

/-- Integration of the age-structured transport equation along characteristics for any
`IsCharacteristicPDESolution`: for all `t ≥ t₀` and `a ≥ 0`,
`i t a = characteristicDensity t₀ ν i₀ (incidenceFlow τ S β i) t a`. -/
theorem IsCharacteristicPDESolution.density_eq_characteristicDensity {t₀ S₀ ν : ℝ}
    {τ β i₀ S : ℝ → ℝ} {i : ℝ → ℝ → ℝ}
    (hsol : IsCharacteristicPDESolution t₀ S₀ ν τ β i₀ S i)
    {t : ℝ} (ht : t ≥ t₀) {a : ℝ} (ha : a ≥ 0) :
    i t a = characteristicDensity t₀ ν i₀ (incidenceFlow τ S β i) t a := by
  rcases hsol with ⟨_, hi₀_eq, _, _, _, _, hbc, hchar⟩
  by_cases hle : t - t₀ ≤ a
  · rw [characteristicDensity_of_le hle]
    obtain ⟨hc_cont, hc_deriv⟩ := hchar t₀ le_rfl (a - (t - t₀)) (sub_nonneg.mpr hle)
    have heval := eq_exp_mul_of_hasDerivWithinAt_Ici (c := ν) (sub_nonneg.mpr ht) hc_cont hc_deriv
    rwa [add_sub_cancel, sub_add_cancel, add_zero, add_zero, hi₀_eq _ (sub_nonneg.mpr hle)] at
      heval
  · push Not at hle; rw [characteristicDensity_of_lt hle]
    have ht_sub : t - a ≥ t₀ := by linarith
    obtain ⟨hc_cont, hc_deriv⟩ := hchar (t - a) ht_sub 0 le_rfl
    have heval := eq_exp_mul_of_hasDerivWithinAt_Ici (c := ν) ha hc_cont hc_deriv
    rwa [sub_add_cancel, zero_add, add_zero, zero_add, hbc (t - a) ht_sub] at heval

/-- Evaluating `incidenceFlow` on `characteristicDensity t₀ ν i₀ N` decomposes it into the initial
infectious load plus the Volterra convolution of `reproductionKernel ν β` with `N`. -/
theorem incidenceFlow_characteristicDensity_eq {t₀ ν : ℝ} {τ S β i₀ N : ℝ → ℝ}
    (hβ : IsAdmissibleInfectiousness β) (hi₀ : IntegrableOn i₀ (Set.Ici 0))
    (hN : ContinuousOn N (Set.Ici t₀)) {t : ℝ} (ht : t ≥ t₀) :
    incidenceFlow τ S β (characteristicDensity t₀ ν i₀ N) t =
      τ t * S t *
        (initialInfectiousLoad t₀ ν β i₀ t +
          ∫ a in 0..(t - t₀), reproductionKernel ν β a * N (t - a)) := by
  have hs : 0 ≤ t - t₀ := sub_nonneg.mpr ht
  have hint_char := integrableOn_characteristicDensity (ν := ν) hi₀ hN ht
  have hint_prod :
      IntegrableOn (fun a ↦ β a * characteristicDensity t₀ ν i₀ N t a) (Set.Ici 0) := by
    refine hint_char.norm.mono' ((hβ.measurable_indicator.aestronglyMeasurable.mul
      hint_char.aestronglyMeasurable).congr ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with a ha; simp [ha]
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with a ha
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (hβ.nonneg (mem_Ici.mp ha))]
      exact mul_le_of_le_one_left (abs_nonneg _) (hβ.le_one (mem_Ici.mp ha))
  rw [incidenceFlow_apply, totalContagious_apply,
    setIntegral_Ici_eq_intervalIntegral_add_Ici hs hint_prod]
  have hI₁ : (∫ a in 0..(t - t₀), β a * characteristicDensity t₀ ν i₀ N t a) =
      ∫ a in 0..(t - t₀), reproductionKernel ν β a * N (t - a) := by
    rw [integral_of_le hs, integral_of_le hs, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun a ha ↦ ?_
    rw [characteristicDensity_of_lt ha.2, reproductionKernel_apply]; ring
  have hI₂ : (∫ a in Set.Ici (t - t₀), β a * characteristicDensity t₀ ν i₀ N t a) =
      initialInfectiousLoad t₀ ν β i₀ t := by
    have hcongr : (∫ a in Set.Ici (t - t₀), β a * characteristicDensity t₀ ν i₀ N t a) =
        ∫ a in Set.Ici (t - t₀), Real.exp (-ν * (t - t₀)) * (β a * i₀ (a - (t - t₀))) :=
      setIntegral_congr_fun measurableSet_Ici fun a ha ↦ by
        rw [characteristicDensity_of_le (mem_Ici.mp ha)]; ring
    rw [hcongr, MeasureTheory.integral_const_mul, initialInfectiousLoad_apply]
  rw [hI₁, hI₂, add_comm]

/-- Reduction of the age-structured PDE to the nonlinear Volterra integral equation for the
incidence flow `N = incidenceFlow τ S β i`. -/
theorem IsCharacteristicPDESolution.volterra_eq {t₀ S₀ ν : ℝ} {τ β i₀ S : ℝ → ℝ}
    {i : ℝ → ℝ → ℝ} (hsol : IsCharacteristicPDESolution t₀ S₀ ν τ β i₀ S i)
    (hβ : IsAdmissibleInfectiousness β) (hi₀ : IntegrableOn i₀ (Set.Ici 0))
    {t : ℝ} (ht : t ≥ t₀) :
    incidenceFlow τ S β i t =
      τ t * susceptibleFromFlow t₀ S₀ (incidenceFlow τ S β i) t *
        (initialInfectiousLoad t₀ ν β i₀ t +
          ∫ a in 0..(t - t₀),
            reproductionKernel ν β a * incidenceFlow τ S β i (t - a)) := by
  have hchar_eq : incidenceFlow τ S β i t =
      incidenceFlow τ S β (characteristicDensity t₀ ν i₀ (incidenceFlow τ S β i)) t := by
    simp only [incidenceFlow_apply, totalContagious_apply]; congr 1
    exact setIntegral_congr_fun measurableSet_Ici fun a ha ↦ by
      rw [hsol.density_eq_characteristicDensity ht (mem_Ici.mp ha)]
  rw [hchar_eq, incidenceFlow_characteristicDensity_eq hβ hi₀ hsol.2.2.2.1 ht,
    hsol.susceptible_eq ht]

/-- Solution predicate for the nonlinear Volterra epidemic equation on `[t₀, ∞)` with initial
susceptibles `S₀`, removal rate `ν`, transmission rate `τ`, infectiousness profile `β`, and
initial infectious load `Λ`: `N` is continuous on `[t₀, ∞)` and satisfies
`N t = τ t * susceptibleFromFlow t₀ S₀ N t * (Λ t + ∫ a in 0..(t - t₀), Γ a * N (t - a))`
for every `t ≥ t₀`, where `Γ = reproductionKernel ν β`. -/
def IsVolterraEpidemicSolution (t₀ S₀ ν : ℝ) (τ β Λ N : ℝ → ℝ) : Prop :=
  ContinuousOn N (Set.Ici t₀) ∧
  ∀ t ≥ t₀,
    N t =
      τ t * susceptibleFromFlow t₀ S₀ N t *
        (Λ t + ∫ a in 0..(t - t₀), reproductionKernel ν β a * N (t - a))

/-- Definitional expansion of `IsVolterraEpidemicSolution`. -/
theorem isVolterraEpidemicSolution_def (t₀ S₀ ν : ℝ) (τ β Λ N : ℝ → ℝ) :
    IsVolterraEpidemicSolution t₀ S₀ ν τ β Λ N =
      (ContinuousOn N (Set.Ici t₀) ∧
        ∀ t ≥ t₀,
          N t =
            τ t * susceptibleFromFlow t₀ S₀ N t *
              (Λ t + ∫ a in 0..(t - t₀), reproductionKernel ν β a * N (t - a))) := rfl

@[simp, grind =]
theorem isVolterraEpidemicSolution_iff {t₀ S₀ ν : ℝ} {τ β Λ N : ℝ → ℝ} :
    IsVolterraEpidemicSolution t₀ S₀ ν τ β Λ N ↔
      ContinuousOn N (Set.Ici t₀) ∧
      ∀ t ≥ t₀,
        N t =
          τ t * susceptibleFromFlow t₀ S₀ N t *
            (Λ t + ∫ a in 0..(t - t₀), reproductionKernel ν β a * N (t - a)) := Iff.rfl

/-- Every `IsCharacteristicPDESolution` induces a solution `IsVolterraEpidemicSolution` for the
incidence flow `N = incidenceFlow τ S β i` with load `Λ = initialInfectiousLoad t₀ ν β i₀`. -/
theorem IsCharacteristicPDESolution.isVolterraEpidemicSolution {t₀ S₀ ν : ℝ}
    {τ β i₀ S : ℝ → ℝ} {i : ℝ → ℝ → ℝ}
    (hsol : IsCharacteristicPDESolution t₀ S₀ ν τ β i₀ S i)
    (hβ : IsAdmissibleInfectiousness β) (hi₀ : IntegrableOn i₀ (Set.Ici 0)) :
    IsVolterraEpidemicSolution t₀ S₀ ν τ β (initialInfectiousLoad t₀ ν β i₀)
      (incidenceFlow τ S β i) :=
  ⟨hsol.2.2.2.1, fun _ ht ↦ hsol.volterra_eq hβ hi₀ ht⟩

end CharacteristicPDE

end Papers.arxiv_2205_15634
