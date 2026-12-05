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

public import PaperLib.Analysis.IntegralEquation.VolterraDeconv

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Single-Cohort Linear Renewal, Inverse Volterra Equation, and Generation Series

Continuous-time linear renewal and inverse Volterra equations for the age-of-infection
Kermack–McKendrick epidemic model starting from a single cohort of newly infected individuals,
iterated half-line convolution generation series, and basic reproduction number identities.

## Main declarations

`dailyReproduction`, `dailyReproduction_nonneg`, `integrableOn_dailyReproduction_Ici`,
`basicReproductionNumber`, `basicReproductionNumber_nonneg`,
`basicReproductionNumber_dailyReproduction`,
`basicReproductionNumber_dailyReproduction_calibrated`, `IsLinearRenewalSolution`,
`IsInverseReproductionSolution`, `isLinearRenewalSolution_iff_isInverseReproductionSolution`,
`isLinearRenewalSolution_iff_shifted_halfLineConv`, `halfLineConv_halfLineConvIter_comm`,
`ae_halfLineConv_halfLineConvIter_eq`, `halfLineConv_halfLineConvIter_eq_of_continuousOn`,
`shiftedFlow_eq_sum_generations_add_rem`, `abs_halfLineConvIter_le_pow_div_factorial`,
`generationNeumannFlow`, `summable_generationNeumannTerm`,
`isLinearRenewalSolution_generationNeumannFlow`, `continuousOn_generationNeumannFlow`,
`eqOn_generationNeumannFlow_of_isLinearRenewalSolution`, `integrableOn_halfLineConvIter_Ici`,
`setIntegral_Ici_halfLineConvIter`, `integral_halfLineConvIter_eq_basicReproductionNumber_pow`,
`integrableOn_generationNeumannFlow_Ici`, `setIntegral_Ici_generationNeumannFlow`.

## Source correspondence

`DGMM-Juin-02-2022.tex` (`arXiv:2205.15634v2`):
* Section 1 continuous-time model: daily reproduction decomposition, basic reproduction number, and
  equations `\label{1.1}`, `\label{1.2}` (lines 215–254).
* Section 4.3: equations `\label{4.5}`, finite and infinite
  generation series expansions, the basic reproduction number box, and Proposition 4.4
  (lines 728–815).
* Section 5.1: inverse Volterra equation `\label{5.5}` (lines 845–853).
* Section 7.1: transmission parameter calibration formula for $\tau$ (lines 973–976).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2205_15634

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Daily and Basic Reproduction Numbers -/

/-- Age-dependent daily reproduction number $R_0(a) = \tau S_0 \beta(a) e^{-\nu a}$ at age of
infection $a$. -/
def dailyReproduction (τ S₀ ν : ℝ) (β : ℝ → ℝ) (a : ℝ) : ℝ := τ * S₀ * β a * Real.exp (-ν * a)

/-- Definitional unfolding of `dailyReproduction`. -/
theorem dailyReproduction_def (τ S₀ ν : ℝ) (β : ℝ → ℝ) :
    dailyReproduction τ S₀ ν β = fun a ↦ τ * S₀ * β a * Real.exp (-ν * a) := by rfl

@[simp, grind =] theorem dailyReproduction_apply (τ S₀ ν : ℝ) (β : ℝ → ℝ) (a : ℝ) :
    dailyReproduction τ S₀ ν β a = τ * S₀ * β a * Real.exp (-ν * a) := by rfl

/-- Nonnegativity of `dailyReproduction` for nonnegative $\tau$, $S_0$, and $\beta(a)$. -/
theorem dailyReproduction_nonneg {τ S₀ ν : ℝ} {β : ℝ → ℝ} {a : ℝ}
    (hτ : 0 ≤ τ) (hS₀ : 0 ≤ S₀) (hβ : 0 ≤ β a) :
    0 ≤ dailyReproduction τ S₀ ν β a := by
  rw [dailyReproduction_apply]; positivity

/-- Half-line integrability of `dailyReproduction` when $\nu > 0$ and $\beta$ is measurable and
bounded on $[0, \infty)$. -/
theorem integrableOn_dailyReproduction_Ici {τ S₀ ν M : ℝ} {β : ℝ → ℝ} (hν : 0 < ν)
    (hβm : Measurable ((Set.Ici (0 : ℝ)).indicator β)) (hβb : ∀ a ≥ 0, |β a| ≤ M) :
    IntegrableOn (dailyReproduction τ S₀ ν β) (Set.Ici 0) := by
  have hM : 0 ≤ M := (abs_nonneg (β 0)).trans (hβb 0 le_rfl)
  have hexp : IntegrableOn (fun a : ℝ ↦ Real.exp (-ν * a)) (Set.Ici 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hν) 0).congr_set_ae Ioi_ae_eq_Ici.symm
  have hdom : IntegrableOn (fun a : ℝ ↦ |τ * S₀| * M * Real.exp (-ν * a)) (Set.Ici 0) :=
    hexp.const_mul (|τ * S₀| * M)
  have hmeas_ind : Measurable
      (fun a : ℝ ↦ τ * S₀ * (Set.Ici (0 : ℝ)).indicator β a * Real.exp (-ν * a)) :=
    ((measurable_const.mul hβm).mul (measurable_const.mul measurable_id).exp)
  have haesm : AEStronglyMeasurable (dailyReproduction τ S₀ ν β)
      (volume.restrict (Set.Ici 0)) := by
    refine hmeas_ind.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with a ha
    simp [dailyReproduction_apply, Set.indicator_of_mem ha]
  refine hdom.mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with a ha
  rw [dailyReproduction_apply, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos (-ν * a))]
  gcongr
  exact hβb a ha

/-- Basic reproduction number $R_0 = \int_0^\infty R_0(a)\,da$, representing the average total
number of first-generation secondary cases produced by a single newly infected individual. -/
def basicReproductionNumber (R₀ : ℝ → ℝ) : ℝ :=
  ∫ a in Set.Ici 0, R₀ a

/-- Definitional unfolding of `basicReproductionNumber`. -/
theorem basicReproductionNumber_def :
    basicReproductionNumber = fun R₀ : ℝ → ℝ ↦ ∫ a in Set.Ici 0, R₀ a := by rfl

@[simp, grind =]
theorem basicReproductionNumber_apply (R₀ : ℝ → ℝ) :
    basicReproductionNumber R₀ = ∫ a in Set.Ici 0, R₀ a := by rfl

/-- Nonnegativity of `basicReproductionNumber` when $R_0(a) \ge 0$ on $[0, \infty)$. -/
theorem basicReproductionNumber_nonneg {R₀ : ℝ → ℝ} (hR₀ : ∀ a ≥ 0, 0 ≤ R₀ a) :
    0 ≤ basicReproductionNumber R₀ :=
  setIntegral_nonneg measurableSet_Ici hR₀

/-- Factorization of the basic reproduction number associated with `dailyReproduction`. -/
theorem basicReproductionNumber_dailyReproduction (τ S₀ ν : ℝ) (β : ℝ → ℝ) :
    basicReproductionNumber (dailyReproduction τ S₀ ν β) =
      τ * S₀ * ∫ a in Set.Ici 0, β a * Real.exp (-ν * a) := by
  simp only [basicReproductionNumber_apply, dailyReproduction_apply]
  have heq : (fun a : ℝ ↦ τ * S₀ * β a * Real.exp (-ν * a)) =
      fun a : ℝ ↦ (τ * S₀) * (β a * Real.exp (-ν * a)) := funext fun _ ↦ mul_assoc _ _ _
  rw [heq, integral_const_mul]

/-- Calibration identity for the transmission rate $\tau$: choosing
$\tau = r_0 / (S_0 \int_0^\infty \beta(a) e^{-\nu a}\,da)$ yields basic reproduction number
equal to $r_0$. -/
theorem basicReproductionNumber_dailyReproduction_calibrated {r₀ S₀ ν : ℝ} {β : ℝ → ℝ}
    (hS₀ : S₀ ≠ 0) (hI : ∫ a in Set.Ici 0, β a * Real.exp (-ν * a) ≠ 0) :
    basicReproductionNumber
      (dailyReproduction (r₀ / (S₀ * ∫ a in Set.Ici 0, β a * Real.exp (-ν * a))) S₀ ν β) = r₀ := by
  rw [basicReproductionNumber_dailyReproduction]
  set I := ∫ a in Set.Ici 0, β a * Real.exp (-ν * a)
  field_simp [hS₀, hI]

/-! ### 2. Single-Cohort Linear Renewal, Inverse Volterra, and Shifted Convolution Equations -/

/-- Forward linear single-cohort renewal equation on $[t_0, \infty)$:
$N(t) = R_0(t - t_0)\,I_0 + \int_0^{t - t_0} R_0(s)\,N(t - s)\,ds$ for all $t \ge t_0$. -/
def IsLinearRenewalSolution (t₀ I₀ : ℝ) (R₀ N : ℝ → ℝ) : Prop :=
  ∀ t ≥ t₀, N t = R₀ (t - t₀) * I₀ + ∫ s in 0..(t - t₀), R₀ s * N (t - s)

/-- Definitional unfolding of `IsLinearRenewalSolution`. -/
theorem isLinearRenewalSolution_def (t₀ I₀ : ℝ) (R₀ N : ℝ → ℝ) :
    IsLinearRenewalSolution t₀ I₀ R₀ N =
      (∀ t ≥ t₀, N t = R₀ (t - t₀) * I₀ + ∫ s in 0..(t - t₀), R₀ s * N (t - s)) := by rfl

@[simp, grind =]
theorem isLinearRenewalSolution_iff {t₀ I₀ : ℝ} {R₀ N : ℝ → ℝ} :
    IsLinearRenewalSolution t₀ I₀ R₀ N ↔
      ∀ t ≥ t₀, N t = R₀ (t - t₀) * I₀ + ∫ s in 0..(t - t₀), R₀ s * N (t - s) := by rfl

/-- Inverse Volterra integral equation recovering the daily reproduction kernel $R_0(a)$ on
$[0, \infty)$ from a known flow $N$ and initial cohort size $I_0$:
$R_0(a) = N(a + t_0) / I_0 - I_0^{-1} \int_0^a R_0(s)\,N(a - s + t_0)\,ds$ for all $a \ge 0$. -/
def IsInverseReproductionSolution (t₀ I₀ : ℝ) (N R₀ : ℝ → ℝ) : Prop :=
  ∀ a ≥ 0, R₀ a = N (a + t₀) / I₀ - (1 / I₀) * ∫ s in 0..a, R₀ s * N (a - s + t₀)

/-- Definitional unfolding of `IsInverseReproductionSolution`. -/
theorem isInverseReproductionSolution_def (t₀ I₀ : ℝ) (N R₀ : ℝ → ℝ) :
    IsInverseReproductionSolution t₀ I₀ N R₀ =
      (∀ a ≥ 0, R₀ a = N (a + t₀) / I₀ - (1 / I₀) * ∫ s in 0..a, R₀ s * N (a - s + t₀)) := by rfl

@[simp, grind =]
theorem isInverseReproductionSolution_iff {t₀ I₀ : ℝ} {N R₀ : ℝ → ℝ} :
    IsInverseReproductionSolution t₀ I₀ N R₀ ↔
      ∀ a ≥ 0, R₀ a = N (a + t₀) / I₀ - (1 / I₀) * ∫ s in 0..a, R₀ s * N (a - s + t₀) := by rfl

/-- For any nonzero initial cohort $I_0 \ne 0$, the forward single-cohort linear renewal equation
for $N$ and the inverse Volterra equation for $R_0$ are equivalent. -/
theorem isLinearRenewalSolution_iff_isInverseReproductionSolution {t₀ I₀ : ℝ} {R₀ N : ℝ → ℝ}
    (hI₀ : I₀ ≠ 0) :
    IsLinearRenewalSolution t₀ I₀ R₀ N ↔ IsInverseReproductionSolution t₀ I₀ N R₀ := by
  simp only [isLinearRenewalSolution_iff, isInverseReproductionSolution_iff]
  constructor
  · intro h a ha
    have ht := h (a + t₀) (by linarith)
    rw [add_sub_cancel_right] at ht
    have hint : (∫ s in 0..a, R₀ s * N (a + t₀ - s)) =
        ∫ s in 0..a, R₀ s * N (a - s + t₀) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      ring_nf
    rw [hint] at ht
    field_simp [hI₀]
    linarith
  · intro h t ht
    have ha := h (t - t₀) (sub_nonneg.mpr ht)
    have hadd : t - t₀ + t₀ = t := sub_add_cancel t t₀
    have hint : (∫ s in 0..(t - t₀), R₀ s * N (t - t₀ - s + t₀)) =
        ∫ s in 0..(t - t₀), R₀ s * N (t - s) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      ring_nf
    rw [hadd, hint] at ha
    have hmul := congrArg (· * I₀) ha
    field_simp [hI₀] at hmul
    linarith

/-- Equivalence between `IsLinearRenewalSolution` on $[t_0, \infty)$ and the time-shifted causal
half-line convolution equation $N(s + t_0) = I_0 R_0(s) + (R_0 * N(\cdot + t_0))(s)$ on
$[0, \infty)$. -/
theorem isLinearRenewalSolution_iff_shifted_halfLineConv {t₀ I₀ : ℝ} {R₀ N : ℝ → ℝ} :
    IsLinearRenewalSolution t₀ I₀ R₀ N ↔
      ∀ s ≥ 0, N (s + t₀) = I₀ * R₀ s + MeasureTheory.halfLineConv R₀ (fun u ↦ N (u + t₀)) s := by
  simp only [isLinearRenewalSolution_iff]
  constructor
  · intro h s hs
    have ht := h (s + t₀) (by linarith)
    rw [add_sub_cancel_right] at ht
    rw [MeasureTheory.halfLineConv_eq_intervalIntegral R₀ (fun u ↦ N (u + t₀)) hs, ht,
      mul_comm I₀ (R₀ s)]
    congr 1
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    ring_nf
  · intro h t ht
    have hs := h (t - t₀) (sub_nonneg.mpr ht)
    rw [sub_add_cancel,
      MeasureTheory.halfLineConv_eq_intervalIntegral R₀ (fun u ↦ N (u + t₀)) (sub_nonneg.mpr ht),
      mul_comm I₀ (R₀ (t - t₀))] at hs
    rw [hs]
    congr 1
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    ring_nf

/-! ### 3. Iterated Convolutions, Neumann Generation Series, and Generation Totals -/

private lemma measurable_indicator_Ici_of_continuousOn {F : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Ici 0)) : Measurable ((Set.Ici (0 : ℝ)).indicator F) :=
  measurable_of_isClosed fun C hC ↦ by
    classical
    have hpre : (Set.Ici (0 : ℝ)).indicator F ⁻¹' C =
        (F ⁻¹' C ∩ Set.Ici 0) ∪ (if (0 : ℝ) ∈ C then (Set.Ici 0)ᶜ else ∅) := by
      ext x
      by_cases hx : x ∈ Set.Ici (0 : ℝ)
      · simp only [Set.mem_preimage, Set.indicator_of_mem hx, Set.mem_union, Set.mem_inter_iff,
          hx, and_true]
        refine ⟨Or.inl, fun h ↦ h.elim id fun h' ↦ ?_⟩
        split_ifs at h'
        · exact False.elim (h' hx)
        · exact False.elim h'
      · simp only [Set.mem_preimage, Set.indicator_of_notMem hx, Set.mem_union,
          Set.mem_inter_iff, hx, and_false, false_or]
        split_ifs with h0
        · exact ⟨fun _ ↦ hx, fun _ ↦ h0⟩
        · exact ⟨fun h ↦ False.elim (h0 h), False.elim⟩
    rw [hpre]
    rcases (continuousOn_iff_isClosed.mp hF) C hC with ⟨D, hD, hDeq⟩
    rw [hDeq]
    refine (hD.inter isClosed_Ici).measurableSet.union ?_
    split_ifs
    · exact measurableSet_Ici.compl
    · exact MeasurableSet.empty

private lemma halfLineConvIter_indicator_Ici_eq (U : ℝ → ℝ) :
    ∀ (k : ℕ) (x : ℝ),
      MeasureTheory.halfLineConvIter ((Set.Ici (0 : ℝ)).indicator U) k x =
        MeasureTheory.halfLineConvIter U k x
  | 0, x => by
      rw [MeasureTheory.halfLineConvIter_zero, MeasureTheory.halfLineConvIter_zero,
        Set.indicator_indicator, Set.inter_self]
  | k + 1, x => by
      rw [MeasureTheory.halfLineConvIter_succ, MeasureTheory.halfLineConvIter_succ]
      exact MeasureTheory.halfLineConv_congr
        (fun y _ ↦ halfLineConvIter_indicator_Ici_eq U k y)
        (fun y hy ↦ Set.indicator_of_mem hy U) x

private lemma measurable_halfLineConvIter_of_indicator {U : ℝ → ℝ}
    (hUm : Measurable ((Set.Ici (0 : ℝ)).indicator U)) (k : ℕ) :
    Measurable (MeasureTheory.halfLineConvIter U k) := by
  have heq : MeasureTheory.halfLineConvIter U k =
      MeasureTheory.halfLineConvIter ((Set.Ici (0 : ℝ)).indicator U) k :=
    funext fun x ↦ (halfLineConvIter_indicator_Ici_eq U k x).symm
  rw [heq]
  exact MeasureTheory.measurable_halfLineConvIter hUm k

private lemma halfLineConvIter_nonneg {U : ℝ → ℝ} (hU : ∀ a ≥ 0, 0 ≤ U a) :
    ∀ (k : ℕ) (x : ℝ), 0 ≤ MeasureTheory.halfLineConvIter U k x
  | 0, x => by
      rw [MeasureTheory.halfLineConvIter_zero]
      by_cases hx : x ∈ Set.Ici (0 : ℝ)
      · rw [Set.indicator_of_mem hx]; exact hU x hx
      · rw [Set.indicator_of_notMem hx]
  | k + 1, x => by
      rw [MeasureTheory.halfLineConvIter_succ]
      exact MeasureTheory.halfLineConv_nonneg
        (fun y _ ↦ halfLineConvIter_nonneg hU k y) hU x

private lemma integrableOn_slice_of_bdd {f g : ℝ → ℝ} {t Mf Mg : ℝ}
    (hfm : Measurable ((Set.Ici (0 : ℝ)).indicator f))
    (hgm : Measurable ((Set.Ici (0 : ℝ)).indicator g))
    (hfb : ∀ a ∈ Set.Icc 0 t, |f a| ≤ Mf)
    (hgb : ∀ a ∈ Set.Icc 0 t, |g a| ≤ Mg) :
    IntegrableOn (fun y ↦ f y * g (t - y)) (Set.Icc 0 t) := by
  by_cases ht : 0 ≤ t
  · have hMf : 0 ≤ Mf := (abs_nonneg (f 0)).trans (hfb 0 ⟨le_rfl, ht⟩)
    have hMg : 0 ≤ Mg := (abs_nonneg (g 0)).trans (hgb 0 ⟨le_rfl, ht⟩)
    have hm : Measurable (fun y : ℝ ↦
        (Set.Ici (0 : ℝ)).indicator f y * (Set.Ici (0 : ℝ)).indicator g (t - y)) :=
      hfm.mul (hgm.comp (measurable_const.sub measurable_id))
    have haesm : AEStronglyMeasurable (fun y ↦ f y * g (t - y))
        (volume.restrict (Set.Icc 0 t)) := by
      refine hm.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [Set.indicator_of_mem hy.1, Set.indicator_of_mem (sub_nonneg.mpr hy.2)]
    refine (integrableOn_const (C := Mf * Mg) (hs := measure_Icc_lt_top.ne)).mono' haesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hfb y hy) (hgb (t - y) ⟨sub_nonneg.mpr hy.2, sub_le_self t hy.1⟩)
      (abs_nonneg _) hMf
  · have hvol : volume (Set.Icc (0 : ℝ) t) = 0 := by
      rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]; linarith
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr hvol]
    exact integrable_zero_measure

private lemma halfLineConv_assoc_of_bdd {f g h : ℝ → ℝ} {t Mf Mg Mh : ℝ}
    (hfm : Measurable ((Set.Ici (0 : ℝ)).indicator f))
    (hgm : Measurable ((Set.Ici (0 : ℝ)).indicator g))
    (hhm : Measurable ((Set.Ici (0 : ℝ)).indicator h))
    (hfb : ∀ a ∈ Set.Icc 0 t, |f a| ≤ Mf)
    (hgb : ∀ a ∈ Set.Icc 0 t, |g a| ≤ Mg)
    (hhb : ∀ a ∈ Set.Icc 0 t, |h a| ≤ Mh) :
    MeasureTheory.halfLineConv (MeasureTheory.halfLineConv f g) h t =
      MeasureTheory.halfLineConv f (MeasureTheory.halfLineConv g h) t := by
  by_cases ht : t ≤ 0
  · rw [MeasureTheory.halfLineConv_eq_zero_of_nonpos ht,
      MeasureTheory.halfLineConv_eq_zero_of_nonpos ht]
  · push Not at ht
    have hMf : 0 ≤ Mf := (abs_nonneg (f 0)).trans (hfb 0 ⟨le_rfl, ht.le⟩)
    have hMg : 0 ≤ Mg := (abs_nonneg (g 0)).trans (hgb 0 ⟨le_rfl, ht.le⟩)
    have hMh : 0 ≤ Mh := (abs_nonneg (h 0)).trans (hhb 0 ⟨le_rfl, ht.le⟩)
    let fI := (Set.Ici (0 : ℝ)).indicator f
    let gI := (Set.Ici (0 : ℝ)).indicator g
    let hI := (Set.Ici (0 : ℝ)).indicator h
    let St : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ t}
    have hSt : MeasurableSet St :=
      (measurableSet_le measurable_const measurable_snd).inter
        ((measurableSet_le measurable_snd measurable_fst).inter
          (measurableSet_le measurable_fst measurable_const))
    let K : ℝ → ℝ → ℝ := fun y z ↦
      St.indicator (fun q ↦ fI q.2 * gI (q.1 - q.2) * hI (t - q.1)) (y, z)
    have hKm : Measurable (Function.uncurry K) :=
      ((hfm.comp measurable_snd).mul
        (hgm.comp (measurable_fst.sub measurable_snd)) |>.mul
        (hhm.comp (measurable_const.sub measurable_fst))).indicator hSt
    let sq : Set (ℝ × ℝ) := Set.Icc 0 t ×ˢ Set.Icc 0 t
    have hsq_m : MeasurableSet sq := measurableSet_Icc.prod measurableSet_Icc
    have hsq_fin : (volume.prod volume) sq < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
    have hdom : Integrable (sq.indicator fun _ : ℝ × ℝ ↦ Mf * Mg * Mh) (volume.prod volume) :=
      (integrableOn_const (C := Mf * Mg * Mh) (hs := hsq_fin.ne)).integrable_indicator hsq_m
    have hK_int : Integrable (Function.uncurry K) (volume.prod volume) := by
      refine hdom.mono' hKm.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
      rcases p with ⟨y, z⟩
      simp only [Function.uncurry_apply_pair]
      by_cases hp : (y, z) ∈ St
      · have hpsq : (y, z) ∈ sq := ⟨⟨hp.1.trans hp.2.1, hp.2.2⟩, ⟨hp.1, hp.2.1.trans hp.2.2⟩⟩
        rw [Set.indicator_of_mem hpsq]
        dsimp only [K]
        rw [Set.indicator_of_mem hp, Real.norm_eq_abs, abs_mul, abs_mul]
        have hz : z ∈ Set.Icc 0 t := hpsq.2
        have hyz : y - z ∈ Set.Icc 0 t := ⟨sub_nonneg.mpr hp.2.1, by linarith [hp.1, hp.2.2]⟩
        have hty : t - y ∈ Set.Icc 0 t := ⟨sub_nonneg.mpr hp.2.2, by linarith [hp.1, hp.2.1]⟩
        have h1 : |fI z| ≤ Mf := by
          dsimp only [fI]
          rw [Set.indicator_of_mem (show z ∈ Set.Ici (0 : ℝ) from hz.1)]
          exact hfb z hz
        have h2 : |gI (y - z)| ≤ Mg := by
          dsimp only [gI]
          rw [Set.indicator_of_mem (show y - z ∈ Set.Ici (0 : ℝ) from hyz.1)]
          exact hgb (y - z) hyz
        have h3 : |hI (t - y)| ≤ Mh := by
          dsimp only [hI]
          rw [Set.indicator_of_mem (show t - y ∈ Set.Ici (0 : ℝ) from hty.1)]
          exact hhb (t - y) hty
        exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hMf) h3 (abs_nonneg _)
          (mul_nonneg hMf hMg)
      · dsimp only [K]
        rw [Set.indicator_of_notMem hp, norm_zero]
        by_cases hpsq : (y, z) ∈ sq
        · rw [Set.indicator_of_mem hpsq]; positivity
        · rw [Set.indicator_of_notMem hpsq]
    have hLHS : MeasureTheory.halfLineConv (MeasureTheory.halfLineConv f g) h t =
        ∫ y, ∫ z, K y z := by
      rw [MeasureTheory.halfLineConv_apply, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ Set.Icc (0 : ℝ) t
      · rw [Set.indicator_of_mem hy, MeasureTheory.halfLineConv_apply, ← integral_mul_const,
          ← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        by_cases hz : z ∈ Set.Icc (0 : ℝ) y
        · have hm : (y, z) ∈ St := ⟨hz.1, hz.2, hy.2⟩
          simp only [K, Set.indicator_of_mem hz, Set.indicator_of_mem hm]
          dsimp only [fI, gI, hI]
          rw [Set.indicator_of_mem (show z ∈ Set.Ici (0 : ℝ) from hz.1),
            Set.indicator_of_mem (show y - z ∈ Set.Ici (0 : ℝ) from sub_nonneg.mpr hz.2),
            Set.indicator_of_mem (show t - y ∈ Set.Ici (0 : ℝ) from sub_nonneg.mpr hy.2)]
        · have hnot : (y, z) ∉ St := fun hh ↦ hz ⟨hh.1, hh.2.1⟩
          simp [K, Set.indicator_of_notMem hz, Set.indicator_of_notMem hnot]
      · rw [Set.indicator_of_notMem hy]; symm
        exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z ↦ by
          have hnot : (y, z) ∉ St := fun hh ↦ hy ⟨hh.1.trans hh.2.1, hh.2.2⟩
          simp [K, Set.indicator_of_notMem hnot])
    have hRHS : (∫ z, ∫ y, K y z) =
        MeasureTheory.halfLineConv f (MeasureTheory.halfLineConv g h) t := by
      rw [MeasureTheory.halfLineConv_apply, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ Set.Icc (0 : ℝ) t
      · rw [Set.indicator_of_mem hz, MeasureTheory.halfLineConv_apply, ← integral_const_mul,
          ← integral_indicator measurableSet_Icc]
        dsimp only
        rw [← integral_add_left_eq_self (fun y ↦ K y z) z]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
        by_cases hu : u ∈ Set.Icc (0 : ℝ) (t - z)
        · have hm : (z + u, z) ∈ St := ⟨hz.1, le_add_of_nonneg_right hu.1, by linarith [hu.2]⟩
          simp only [K, Set.indicator_of_mem hu, Set.indicator_of_mem hm]
          dsimp only [fI, gI, hI]
          rw [add_sub_cancel_left, sub_add_eq_sub_sub,
            Set.indicator_of_mem (show z ∈ Set.Ici (0 : ℝ) from hz.1),
            Set.indicator_of_mem (show u ∈ Set.Ici (0 : ℝ) from hu.1),
            Set.indicator_of_mem (show t - z - u ∈ Set.Ici (0 : ℝ) from sub_nonneg.mpr hu.2),
            mul_assoc]
        · have hnot : (z + u, z) ∉ St := fun hh ↦ hu ⟨by linarith [hh.2.1], by linarith [hh.2.2]⟩
          simp [K, Set.indicator_of_notMem hu, Set.indicator_of_notMem hnot]
      · rw [Set.indicator_of_notMem hz]
        exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y ↦ by
          have hnot : (y, z) ∉ St := fun hh ↦ hz ⟨hh.1, hh.2.1.trans hh.2.2⟩
          simp [K, Set.indicator_of_notMem hnot])
    rw [hLHS, integral_integral_swap hK_int, hRHS]

/-- Commutativity of an iterated half-line convolution power $U^{*(k + 1)}$ with $U$ at every
point $t \in \mathbb{R}$. -/
theorem halfLineConv_halfLineConvIter_comm (U : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    MeasureTheory.halfLineConv (MeasureTheory.halfLineConvIter U k) U t =
      MeasureTheory.halfLineConv U (MeasureTheory.halfLineConvIter U k) t :=
  MeasureTheory.halfLineConv_comm (MeasureTheory.halfLineConvIter U k) U t

private lemma setIntegral_Icc_pow_div_factorial {t : ℝ} (ht : 0 ≤ t) (M B : ℝ) (k : ℕ) :
    (∫ y in Set.Icc 0 t, (M ^ (k + 1) * y ^ k / (k.factorial : ℝ)) * B) =
      B * (M ^ (k + 1) * t ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le ht]
  have hrew : (fun y : ℝ ↦ (M ^ (k + 1) * y ^ k / (k.factorial : ℝ)) * B) =
      fun y : ℝ ↦ (B * M ^ (k + 1) / (k.factorial : ℝ)) * y ^ k := funext fun _ ↦ by ring
  rw [hrew, intervalIntegral.integral_const_mul, integral_pow,
    zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ]
  push_cast
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hfac, hk1]

/-- Factorial upper bound on iterated half-line convolution powers: if $R_0$ is measurable on
$[0, \infty)$ and $|R_0(a)| \le M$ on $[0, T]$, then
$|R_0^{*(k + 1)}(t)| \le M^{k + 1} t^k / k!$ for every $k \in \mathbb{N}$ and $t \in [0, T]$. -/
theorem abs_halfLineConvIter_le_pow_div_factorial {T M : ℝ} {R₀ : ℝ → ℝ}
    (hR₀m : Measurable ((Set.Ici (0 : ℝ)).indicator R₀))
    (hR₀b : ∀ a ∈ Set.Icc 0 T, |R₀ a| ≤ M) :
    ∀ (k : ℕ) {t : ℝ}, t ∈ Set.Icc 0 T →
      |MeasureTheory.halfLineConvIter R₀ k t| ≤ M ^ (k + 1) * t ^ k / (k.factorial : ℝ)
  | 0, t, ht => by
      rw [MeasureTheory.halfLineConvIter_zero, Set.indicator_of_mem ht.1]
      simpa [Nat.factorial_zero] using hR₀b t ht
  | k + 1, t, ht => by
      have hM : 0 ≤ M := (abs_nonneg (R₀ t)).trans (hR₀b t ht)
      rw [MeasureTheory.halfLineConvIter_succ, MeasureTheory.halfLineConv_apply]
      have htri := MeasureTheory.abs_halfLineConv_le (MeasureTheory.halfLineConvIter R₀ k) R₀ t
      simp only [MeasureTheory.halfLineConv_apply] at htri
      have hdom_int : IntegrableOn
          (fun y : ℝ ↦ (M ^ (k + 1) * y ^ k / (k.factorial : ℝ)) * M) (Set.Icc 0 t) :=
        (by fun_prop : Continuous _).integrableOn_Icc
      have hmeas_lhs : AEStronglyMeasurable
          (fun y : ℝ ↦ |MeasureTheory.halfLineConvIter R₀ k y| * |R₀ (t - y)|)
          (volume.restrict (Set.Icc 0 t)) := by
        have hm : Measurable (fun y : ℝ ↦
            |MeasureTheory.halfLineConvIter R₀ k y| * |(Set.Ici (0 : ℝ)).indicator R₀ (t - y)|) :=
          ((measurable_halfLineConvIter_of_indicator hR₀m k).norm).mul
            ((hR₀m.comp (measurable_const.sub measurable_id)).norm)
        refine hm.aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        rw [Set.indicator_of_mem (show t - y ∈ Set.Ici (0 : ℝ) from sub_nonneg.mpr hy.2)]
      have hpt : ∀ y ∈ Set.Icc 0 t,
          |MeasureTheory.halfLineConvIter R₀ k y| * |R₀ (t - y)| ≤
            (M ^ (k + 1) * y ^ k / (k.factorial : ℝ)) * M := fun y hy ↦ by
        have hy₀ : 0 ≤ y := hy.1
        exact mul_le_mul (abs_halfLineConvIter_le_pow_div_factorial hR₀m hR₀b k
          ⟨hy.1, hy.2.trans ht.2⟩)
          (hR₀b (t - y) ⟨sub_nonneg.mpr hy.2, (sub_le_self t hy.1).trans ht.2⟩)
          (abs_nonneg _) (by positivity)
      have hlhs_int : IntegrableOn
          (fun y : ℝ ↦ |MeasureTheory.halfLineConvIter R₀ k y| * |R₀ (t - y)|) (Set.Icc 0 t) := by
        refine hdom_int.mono' hmeas_lhs ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
        exact hpt y hy
      have hrhs_eq : (∫ y in Set.Icc 0 t, (M ^ (k + 1) * y ^ k / (k.factorial : ℝ)) * M) =
          M ^ (k + 1 + 1) * t ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        rw [setIntegral_Icc_pow_div_factorial ht.1 M M k]; ring
      exact htri.trans ((setIntegral_mono_on hlhs_int hdom_int measurableSet_Icc hpt).trans_eq
        hrhs_eq)

private lemma abs_halfLineConvIter_le_top {t M : ℝ} {U : ℝ → ℝ}
    (hUm : Measurable ((Set.Ici (0 : ℝ)).indicator U)) (hM : 0 ≤ M)
    (hUb : ∀ a ∈ Set.Icc 0 t, |U a| ≤ M) (k : ℕ) {a : ℝ} (ha : a ∈ Set.Icc 0 t) :
    |MeasureTheory.halfLineConvIter U k a| ≤ M ^ (k + 1) * t ^ k / (k.factorial : ℝ) :=
  (abs_halfLineConvIter_le_pow_div_factorial hUm hUb k ha).trans <|
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ha.1 ha.2 _) (pow_nonneg hM _)) (Nat.cast_nonneg _)

/-- Semigroup law $U^{*(j + 1)} * U^{*(k + 1)} = U^{*(j + k + 2)}$ almost everywhere on
$[0, \infty)$ for any measurable locally integrable function $U$. -/
theorem ae_halfLineConv_halfLineConvIter_eq {U : ℝ → ℝ}
    (hUm : Measurable ((Set.Ici (0 : ℝ)).indicator U))
    (hUi : ∀ T ≥ 0, IntegrableOn U (Set.Icc 0 T)) (j : ℕ) :
    ∀ k : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ici 0)),
      MeasureTheory.halfLineConv (MeasureTheory.halfLineConvIter U j)
        (MeasureTheory.halfLineConvIter U k) t =
        MeasureTheory.halfLineConvIter U (j + k + 1) t
  | 0 => Filter.Eventually.of_forall fun t ↦ by
      rw [Nat.add_zero, MeasureTheory.halfLineConvIter_succ]
      exact MeasureTheory.halfLineConv_congr (fun _ _ ↦ rfl)
        (fun y hy ↦ by rw [MeasureTheory.halfLineConvIter_zero, Set.indicator_of_mem hy]) t
  | k + 1 => by
      let UI := (Set.Ici (0 : ℝ)).indicator U
      have hUI_i : ∀ T ≥ 0, IntegrableOn UI (Set.Icc 0 T) := fun T hT ↦
        (hUi T hT).congr_fun (fun y hy ↦ (Set.indicator_of_mem hy.1 U).symm) measurableSet_Icc
      have hiter_loc : ∀ m : ℕ, ∀ T ≥ 0,
          IntegrableOn (MeasureTheory.halfLineConvIter U m) (Set.Icc 0 T) := by
        intro m
        induction m with
        | zero =>
            intro T hT
            exact (hUi T hT).congr_fun
              (fun y hy ↦ by rw [MeasureTheory.halfLineConvIter_zero, Set.indicator_of_mem hy.1])
              measurableSet_Icc
        | succ m ihm =>
            intro T hT
            let fT := (Set.Icc 0 T).indicator (MeasureTheory.halfLineConvIter U m)
            let gT := (Set.Icc 0 T).indicator UI
            have hfTm : Measurable fT :=
              (measurable_halfLineConvIter_of_indicator hUm m).indicator measurableSet_Icc
            have hgTm : Measurable gT := hUm.indicator measurableSet_Icc
            have hfTi : IntegrableOn fT (Set.Ici 0) :=
              ((integrable_indicator_iff measurableSet_Icc).mpr (ihm T hT)).integrableOn
            have hgTi : IntegrableOn gT (Set.Ici 0) :=
              ((integrable_indicator_iff measurableSet_Icc).mpr (hUI_i T hT)).integrableOn
            exact ((MeasureTheory.integrableOn_halfLineConv_Ici_of_signed hfTm hgTm hfTi
              hgTi).mono_set Set.Icc_subset_Ici_self).congr_fun (fun x hx ↦ by
                rw [MeasureTheory.halfLineConvIter_succ,
                  MeasureTheory.halfLineConv_indicator_Icc hx.2]
                exact MeasureTheory.halfLineConv_congr (fun _ _ ↦ rfl)
                  (fun y hy ↦ Set.indicator_of_mem hy U) x) measurableSet_Icc
      have hassoc := MeasureTheory.ae_halfLineConv_assoc
        (measurable_halfLineConvIter_of_indicator hUm j)
        (measurable_halfLineConvIter_of_indicator hUm k) hUm
        (hiter_loc j) (hiter_loc k) hUI_i
      have hih := ae_halfLineConv_halfLineConvIter_eq hUm hUi j k
      filter_upwards [hassoc] with t ht
      have h1 : MeasureTheory.halfLineConv (MeasureTheory.halfLineConvIter U j)
          (MeasureTheory.halfLineConvIter U (k + 1)) t =
          MeasureTheory.halfLineConv (MeasureTheory.halfLineConvIter U j)
            (MeasureTheory.halfLineConv (MeasureTheory.halfLineConvIter U k) UI) t :=
        MeasureTheory.halfLineConv_congr (fun _ _ ↦ rfl) (fun y _ ↦ by
          rw [MeasureTheory.halfLineConvIter_succ]
          exact MeasureTheory.halfLineConv_congr (fun _ _ ↦ rfl)
            (fun z hz ↦ (Set.indicator_of_mem hz U).symm) y) t
      have h2 : MeasureTheory.halfLineConv
          (MeasureTheory.halfLineConv (MeasureTheory.halfLineConvIter U j)
            (MeasureTheory.halfLineConvIter U k)) UI t =
          MeasureTheory.halfLineConv (MeasureTheory.halfLineConvIter U (j + k + 1)) U t := by
        rw [MeasureTheory.halfLineConv_apply, MeasureTheory.halfLineConv_apply]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_restrict_of_ae_restrict_of_subset Set.Icc_subset_Ici_self hih] with y hy hy_eq
        dsimp only [UI]
        rw [hy_eq, Set.indicator_of_mem (show t - y ∈ Set.Ici (0 : ℝ) from sub_nonneg.mpr hy.2)]
      rw [h1, ← ht, h2, ← MeasureTheory.halfLineConvIter_succ,
        show j + (k + 1) + 1 = j + k + 1 + 1 by omega]

/-- Everywhere semigroup law $U^{*(j + 1)} * U^{*(k + 1)} = U^{*(j + k + 2)}$ on $\mathbb{R}$ when
$U$ is continuous on $[0, \infty)$. -/
theorem halfLineConv_halfLineConvIter_eq_of_continuousOn {U : ℝ → ℝ}
    (hUc : ContinuousOn U (Set.Ici 0)) (j : ℕ) :
    ∀ (k : ℕ) (t : ℝ),
      MeasureTheory.halfLineConv (MeasureTheory.halfLineConvIter U j)
        (MeasureTheory.halfLineConvIter U k) t =
        MeasureTheory.halfLineConvIter U (j + k + 1) t
  | 0, t => by
      rw [Nat.add_zero, MeasureTheory.halfLineConvIter_succ]
      exact MeasureTheory.halfLineConv_congr (fun _ _ ↦ rfl)
        (fun y hy ↦ by rw [MeasureTheory.halfLineConvIter_zero, Set.indicator_of_mem hy]) t
  | k + 1, t => by
      by_cases ht : t < 0
      · rw [MeasureTheory.halfLineConv_eq_zero_of_nonpos ht.le,
          MeasureTheory.halfLineConvIter_eq_zero_of_neg U (j + (k + 1) + 1) ht]
      · push Not at ht
        have hUm := measurable_indicator_Ici_of_continuousOn hUc
        rcases isCompact_Icc.exists_bound_of_continuousOn
          (hUc.mono (Set.Icc_subset_Ici_self : Set.Icc 0 t ⊆ Set.Ici 0)) with ⟨C, hC⟩
        let M := max C 0
        have hUb : ∀ a ∈ Set.Icc 0 t, |U a| ≤ M := fun a ha ↦
          (Real.norm_eq_abs (U a) ▸ hC a ha).trans (le_max_left C 0)
        have hjb : ∀ a ∈ Set.Icc 0 t,
            |MeasureTheory.halfLineConvIter U j a| ≤ M ^ (j + 1) * t ^ j / (j.factorial : ℝ) :=
          fun _ ha ↦ abs_halfLineConvIter_le_top hUm (le_max_right C 0) hUb j ha
        have hkb : ∀ a ∈ Set.Icc 0 t,
            |MeasureTheory.halfLineConvIter U k a| ≤ M ^ (k + 1) * t ^ k / (k.factorial : ℝ) :=
          fun _ ha ↦ abs_halfLineConvIter_le_top hUm (le_max_right C 0) hUb k ha
        have hj_ind : Measurable ((Set.Ici (0 : ℝ)).indicator
            (MeasureTheory.halfLineConvIter U j)) :=
          (measurable_halfLineConvIter_of_indicator hUm j).indicator measurableSet_Ici
        have hk_ind : Measurable ((Set.Ici (0 : ℝ)).indicator
            (MeasureTheory.halfLineConvIter U k)) :=
          (measurable_halfLineConvIter_of_indicator hUm k).indicator measurableSet_Ici
        have hassoc := halfLineConv_assoc_of_bdd hj_ind hk_ind hUm hjb hkb hUb
        have h1 : MeasureTheory.halfLineConv (MeasureTheory.halfLineConvIter U j)
            (MeasureTheory.halfLineConvIter U (k + 1)) t =
            MeasureTheory.halfLineConv (MeasureTheory.halfLineConvIter U j)
              (MeasureTheory.halfLineConv (MeasureTheory.halfLineConvIter U k) U) t :=
          MeasureTheory.halfLineConv_congr (fun _ _ ↦ rfl)
            (fun y _ ↦ MeasureTheory.halfLineConvIter_succ U k y) t
        rw [h1, ← hassoc, MeasureTheory.halfLineConv_congr
            (fun y _ ↦ halfLineConv_halfLineConvIter_eq_of_continuousOn hUc j k y)
            (fun _ _ ↦ rfl) t, ← MeasureTheory.halfLineConvIter_succ,
          show j + (k + 1) + 1 = j + k + 1 + 1 by omega]

/-- Finite-step generation expansion of a linear renewal solution: for locally bounded measurable
$R_0$ and shifted flow $s \mapsto N(s + t_0)$ on $[0, \infty)$, every $m \in \mathbb{N}$ and
$s \ge 0$ satisfies
$N(s + t_0) = \sum_{k = 0}^m I_0 R_0^{*(k + 1)}(s) + (R_0^{*(m + 1)} * N(\cdot + t_0))(s)$. -/
theorem shiftedFlow_eq_sum_generations_add_rem {t₀ I₀ : ℝ} {R₀ N : ℝ → ℝ}
    (hR₀m : Measurable ((Set.Ici (0 : ℝ)).indicator R₀))
    (hR₀b : ∀ T ≥ 0, ∃ M ≥ 0, ∀ a ∈ Set.Icc 0 T, |R₀ a| ≤ M)
    (hNm : Measurable ((Set.Ici (0 : ℝ)).indicator (fun s ↦ N (s + t₀))))
    (hNb : ∀ T ≥ t₀, ∃ B ≥ 0, ∀ t ∈ Set.Icc t₀ T, |N t| ≤ B)
    (hsol : IsLinearRenewalSolution t₀ I₀ R₀ N) :
    ∀ (m : ℕ) {s : ℝ}, 0 ≤ s →
      N (s + t₀) =
        (∑ k ∈ Finset.range (m + 1), I₀ * MeasureTheory.halfLineConvIter R₀ k s) +
          MeasureTheory.halfLineConv (MeasureTheory.halfLineConvIter R₀ m)
            (fun u ↦ N (u + t₀)) s
  | 0, s, hs => by
      rw [Finset.sum_range_one, MeasureTheory.halfLineConvIter_zero, Set.indicator_of_mem hs,
        (isLinearRenewalSolution_iff_shifted_halfLineConv.mp hsol) s hs]
      congr 1
      exact MeasureTheory.halfLineConv_congr
        (fun y hy ↦ by rw [MeasureTheory.halfLineConvIter_zero, Set.indicator_of_mem hy])
        (fun _ _ ↦ rfl) s
  | m + 1, s, hs => by
      have hshift := isLinearRenewalSolution_iff_shifted_halfLineConv.mp hsol
      rw [shiftedFlow_eq_sum_generations_add_rem hR₀m hR₀b hNm hNb hsol m hs]
      rcases hR₀b s hs with ⟨M, hM, hMb⟩
      rcases hNb (s + t₀) (by linarith) with ⟨B, hB, hBb⟩
      have hNshift_b : ∀ a ∈ Set.Icc 0 s, |N (a + t₀)| ≤ B := fun a ha ↦
        hBb (a + t₀) ⟨by linarith [ha.1], by linarith [ha.2]⟩
      have hiter_m : Measurable ((Set.Ici (0 : ℝ)).indicator
          (MeasureTheory.halfLineConvIter R₀ m)) :=
        (measurable_halfLineConvIter_of_indicator hR₀m m).indicator measurableSet_Ici
      have hiter_b : ∀ a ∈ Set.Icc 0 s,
          |MeasureTheory.halfLineConvIter R₀ m a| ≤ M ^ (m + 1) * s ^ m / (m.factorial : ℝ) :=
        fun _ ha ↦ abs_halfLineConvIter_le_top hR₀m hM hMb m ha
      have hconv_m : Measurable ((Set.Ici (0 : ℝ)).indicator
          (MeasureTheory.halfLineConv R₀ (fun u ↦ N (u + t₀)))) := by
        have hm_all : Measurable (MeasureTheory.halfLineConv
            ((Set.Ici (0 : ℝ)).indicator R₀)
            ((Set.Ici (0 : ℝ)).indicator (fun u ↦ N (u + t₀)))) :=
          MeasureTheory.measurable_halfLineConv hR₀m hNm
        have heq_conv : MeasureTheory.halfLineConv R₀ (fun u ↦ N (u + t₀)) =
            MeasureTheory.halfLineConv ((Set.Ici (0 : ℝ)).indicator R₀)
              ((Set.Ici (0 : ℝ)).indicator (fun u ↦ N (u + t₀))) :=
          funext fun x ↦ MeasureTheory.halfLineConv_congr
            (fun y hy ↦ (Set.indicator_of_mem hy R₀).symm)
            (fun y hy ↦ (Set.indicator_of_mem hy (fun u ↦ N (u + t₀))).symm) x
        rw [heq_conv]
        exact hm_all.indicator measurableSet_Ici
      have hconv_b : ∀ a ∈ Set.Icc 0 s,
          |MeasureTheory.halfLineConv R₀ (fun u ↦ N (u + t₀)) a| ≤ s * (M * B) := fun a ha ↦ by
        have htri := MeasureTheory.abs_halfLineConv_le R₀ (fun u ↦ N (u + t₀)) a
        simp only [MeasureTheory.halfLineConv_apply] at htri
        have hslice_int : IntegrableOn (fun y ↦ |R₀ y| * |N (a - y + t₀)|) (Set.Icc 0 a) :=
          IntegrableOn.congr_fun
            (integrableOn_slice_of_bdd hR₀m hNm
              (fun y hy ↦ hMb y ⟨hy.1, hy.2.trans ha.2⟩)
              (fun y hy ↦ hNshift_b y ⟨hy.1, hy.2.trans ha.2⟩)).norm
            (fun y _ ↦ by simp [Real.norm_eq_abs]) measurableSet_Icc
        have hmono := setIntegral_mono_on hslice_int
          (integrableOn_const (C := M * B) (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
          fun y hy ↦ mul_le_mul (hMb y ⟨hy.1, hy.2.trans ha.2⟩)
            (hNshift_b (a - y) ⟨sub_nonneg.mpr hy.2, (sub_le_self a hy.1).trans ha.2⟩)
            (abs_nonneg _) hM
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal ha.1] at hmono
        rw [MeasureTheory.halfLineConv_apply]
        exact htri.trans (hmono.trans (mul_le_mul_of_nonneg_right ha.2 (mul_nonneg hM hB)))
      have hrem_congr : MeasureTheory.halfLineConv (MeasureTheory.halfLineConvIter R₀ m)
          (fun u ↦ N (u + t₀)) s =
          MeasureTheory.halfLineConv (MeasureTheory.halfLineConvIter R₀ m)
            ((fun u ↦ I₀ * R₀ u) + MeasureTheory.halfLineConv R₀ (fun w ↦ N (w + t₀))) s :=
        MeasureTheory.halfLineConv_congr (fun _ _ ↦ rfl) (fun u hu ↦ hshift u hu) s
      have hi1 : IntegrableOn
          (fun y ↦ MeasureTheory.halfLineConvIter R₀ m y * (I₀ * R₀ (s - y))) (Set.Icc 0 s) := by
        have hIR₀m : Measurable ((Set.Ici (0 : ℝ)).indicator (fun u ↦ I₀ * R₀ u)) := by
          have heq : (Set.Ici (0 : ℝ)).indicator (fun u ↦ I₀ * R₀ u) =
              fun u ↦ I₀ * (Set.Ici (0 : ℝ)).indicator R₀ u := by
            ext u; by_cases hu : u ∈ Set.Ici (0 : ℝ) <;> simp [hu]
          rw [heq]; exact measurable_const.mul hR₀m
        exact integrableOn_slice_of_bdd hiter_m hIR₀m hiter_b
          (fun a ha ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hMb a ha) (abs_nonneg I₀))
      have hi2 : IntegrableOn
          (fun y ↦ MeasureTheory.halfLineConvIter R₀ m y *
            MeasureTheory.halfLineConv R₀ (fun w ↦ N (w + t₀)) (s - y)) (Set.Icc 0 s) :=
        integrableOn_slice_of_bdd hiter_m hconv_m hiter_b hconv_b
      have hiter_succ_fn : MeasureTheory.halfLineConv (MeasureTheory.halfLineConvIter R₀ m) R₀ =
          MeasureTheory.halfLineConvIter R₀ (m + 1) :=
        funext fun x ↦ (MeasureTheory.halfLineConvIter_succ R₀ m x).symm
      rw [hrem_congr, MeasureTheory.halfLineConv_add_right hi1 hi2,
        MeasureTheory.halfLineConv_mul_const,
        ← halfLineConv_assoc_of_bdd hiter_m hR₀m hNm hiter_b hMb hNshift_b,
        hiter_succ_fn, Finset.sum_range_succ _ (m + 1), add_assoc]

/-- Neumann generation-series flow solving the linear single-cohort renewal equation:
$N(t) = \sum_{k = 0}^\infty I_0 R_0^{*(k + 1)}(t - t_0)$. -/
def generationNeumannFlow (t₀ I₀ : ℝ) (R₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, I₀ * MeasureTheory.halfLineConvIter R₀ k (t - t₀)

/-- Definitional unfolding of `generationNeumannFlow`. -/
theorem generationNeumannFlow_def (t₀ I₀ : ℝ) (R₀ : ℝ → ℝ) :
    generationNeumannFlow t₀ I₀ R₀ =
      fun t ↦ ∑' k : ℕ, I₀ * MeasureTheory.halfLineConvIter R₀ k (t - t₀) := by rfl

@[simp, grind =]
theorem generationNeumannFlow_apply (t₀ I₀ : ℝ) (R₀ : ℝ → ℝ) (t : ℝ) :
    generationNeumannFlow t₀ I₀ R₀ t =
      ∑' k : ℕ, I₀ * MeasureTheory.halfLineConvIter R₀ k (t - t₀) := by rfl

/-- Pointwise absolute summability of the generation Neumann series at every $t \in \mathbb{R}$
for any locally bounded measurable kernel $R_0$ on $[0, \infty)$. -/
theorem summable_generationNeumannTerm {t₀ : ℝ} (I₀ : ℝ) {R₀ : ℝ → ℝ}
    (hR₀m : Measurable ((Set.Ici (0 : ℝ)).indicator R₀))
    (hR₀b : ∀ T ≥ 0, ∃ M ≥ 0, ∀ a ∈ Set.Icc 0 T, |R₀ a| ≤ M) (t : ℝ) :
    Summable fun k : ℕ ↦ I₀ * MeasureTheory.halfLineConvIter R₀ k (t - t₀) := by
  by_cases ht : t < t₀
  · have hneg : t - t₀ < 0 := sub_neg.mpr ht
    have hzero : (fun k : ℕ ↦ I₀ * MeasureTheory.halfLineConvIter R₀ k (t - t₀)) = 0 :=
      funext fun k ↦ by
        rw [MeasureTheory.halfLineConvIter_eq_zero_of_neg R₀ k hneg, mul_zero]; rfl
    rw [hzero]
    exact summable_zero
  · push Not at ht
    set s := t - t₀
    have hs : 0 ≤ s := sub_nonneg.mpr ht
    rcases hR₀b s hs with ⟨M, _hM, hMb⟩
    have hmaj : Summable fun k : ℕ ↦ (|I₀| * M) * ((M * s) ^ k / (k.factorial : ℝ)) :=
      (Real.summable_pow_div_factorial (M * s)).mul_left (|I₀| * M)
    refine Summable.of_norm_bounded hmaj fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hle := abs_halfLineConvIter_le_pow_div_factorial hR₀m hMb k ⟨hs, le_rfl⟩
    calc |I₀| * |MeasureTheory.halfLineConvIter R₀ k s|
        ≤ |I₀| * (M ^ (k + 1) * s ^ k / (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hle (abs_nonneg I₀)
      _ = (|I₀| * M) * ((M * s) ^ k / (k.factorial : ℝ)) := by
          rw [mul_pow]; ring

/-- For any locally bounded measurable kernel $R_0$ on $[0, \infty)$, `generationNeumannFlow`
solves `IsLinearRenewalSolution t₀ I₀ R₀` everywhere on $[t_0, \infty)$. -/
theorem isLinearRenewalSolution_generationNeumannFlow {t₀ I₀ : ℝ} {R₀ : ℝ → ℝ}
    (hR₀m : Measurable ((Set.Ici (0 : ℝ)).indicator R₀))
    (hR₀b : ∀ T ≥ 0, ∃ M ≥ 0, ∀ a ∈ Set.Icc 0 T, |R₀ a| ≤ M) :
    IsLinearRenewalSolution t₀ I₀ R₀ (generationNeumannFlow t₀ I₀ R₀) := by
  rw [isLinearRenewalSolution_iff_shifted_halfLineConv]
  intro s hs
  rcases hR₀b s hs with ⟨M, hM, hMb⟩
  let term : ℕ → ℝ → ℝ := fun k u ↦ I₀ * MeasureTheory.halfLineConvIter R₀ k u
  have hsum_u : ∀ u : ℝ, Summable (fun k : ℕ ↦ term k u) := fun u ↦ by
    simpa [term, add_sub_cancel_right] using
      summable_generationNeumannTerm (t₀ := t₀) I₀ hR₀m hR₀b (u + t₀)
  have hflow_shift : ∀ u : ℝ, generationNeumannFlow t₀ I₀ R₀ (u + t₀) = ∑' k : ℕ, term k u :=
    fun u ↦ by simp [generationNeumannFlow_apply, term, add_sub_cancel_right]
  rw [hflow_shift s, (hsum_u s).tsum_eq_zero_add]
  have hzero : term 0 s = I₀ * R₀ s := by
    dsimp only [term]
    rw [MeasureTheory.halfLineConvIter_zero,
      Set.indicator_of_mem (show s ∈ Set.Ici (0 : ℝ) from hs)]
  rw [hzero]
  congr 1
  have hconv_eq : MeasureTheory.halfLineConv R₀
      (fun u ↦ generationNeumannFlow t₀ I₀ R₀ (u + t₀)) s =
      ∫ y in Set.Icc 0 s, R₀ y * ∑' k : ℕ, term k (s - y) := by
    rw [MeasureTheory.halfLineConv_apply]
    exact setIntegral_congr_fun measurableSet_Icc fun y _ ↦ by rw [hflow_shift (s - y)]
  rw [hconv_eq]
  let bound : ℕ → ℝ → ℝ := fun k _ ↦
    (M ^ 2 * |I₀|) * ((M * s) ^ k / (k.factorial : ℝ))
  have hhasSum : HasSum (fun k : ℕ ↦ ∫ y in Set.Icc 0 s, R₀ y * term k (s - y))
      (∫ y in Set.Icc 0 s, R₀ y * ∑' k : ℕ, term k (s - y)) := by
    refine hasSum_integral_of_dominated_convergence bound
      (fun k ↦ ?_) (fun k ↦ ?_) ?_ ?_ ?_
    · have hm : Measurable (fun y : ℝ ↦
          (Set.Ici (0 : ℝ)).indicator R₀ y * term k (s - y)) :=
        hR₀m.mul (measurable_const.mul
          ((measurable_halfLineConvIter_of_indicator hR₀m k).comp
            (measurable_const.sub measurable_id)))
      refine hm.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [Set.indicator_of_mem hy.1]
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hsy : s - y ∈ Set.Icc 0 s := ⟨sub_nonneg.mpr hy.2, sub_le_self s hy.1⟩
      have h1 := hMb y hy
      have h2 := abs_halfLineConvIter_le_pow_div_factorial hR₀m hMb k hsy
      have hpow : (s - y) ^ k ≤ s ^ k := pow_le_pow_left₀ hsy.1 hsy.2 k
      calc |R₀ y| * (|I₀| * |MeasureTheory.halfLineConvIter R₀ k (s - y)|)
          ≤ M * (|I₀| * (M ^ (k + 1) * (s - y) ^ k / (k.factorial : ℝ))) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg I₀)) (by positivity) hM
        _ ≤ M * (|I₀| * (M ^ (k + 1) * s ^ k / (k.factorial : ℝ))) := by
            gcongr
        _ = bound k y := by dsimp only [bound]; rw [mul_pow]; ring
    · exact Filter.Eventually.of_forall fun _ ↦
        (Real.summable_pow_div_factorial (M * s)).mul_left (M ^ 2 * |I₀|)
    · exact integrableOn_const (C := ∑' k : ℕ, bound k 0) (hs := measure_Icc_lt_top.ne)
    · exact Filter.Eventually.of_forall fun y ↦ (hsum_u (s - y)).hasSum.mul_left (R₀ y)
  have hstep : (fun k : ℕ ↦ term (k + 1) s) =
      fun k : ℕ ↦ ∫ y in Set.Icc 0 s, R₀ y * term k (s - y) := funext fun k ↦ by
    dsimp only [term]
    rw [MeasureTheory.halfLineConvIter_succ,
      MeasureTheory.halfLineConv_comm (MeasureTheory.halfLineConvIter R₀ k) R₀ s,
      ← MeasureTheory.halfLineConv_mul_const I₀ R₀ (MeasureTheory.halfLineConvIter R₀ k) s,
      MeasureTheory.halfLineConv_apply]
  rw [hstep]
  exact hhasSum.tsum_eq

private lemma continuousOn_halfLineConv_Ici {f g : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Ici 0)) (hgc : ContinuousOn g (Set.Ici 0)) :
    ContinuousOn (MeasureTheory.halfLineConv f g) (Set.Ici 0) := by
  have hscale : ∀ x ≥ 0, MeasureTheory.halfLineConv f g x =
      ∫ u in Set.Ioc (0 : ℝ) 1, x * (f (x * u) * g (x - x * u)) := fun x hx ↦ by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rw [MeasureTheory.halfLineConv_eq_zero_of_nonpos le_rfl]; simp
    · rw [MeasureTheory.halfLineConv_eq_intervalIntegral f g hx]
      have hmul : (fun u : ℝ ↦ x * (f (x * u) * g (x - x * u))) =
          fun u : ℝ ↦ x * (fun y : ℝ ↦ f y * g (x - y)) (x * u) := rfl
      rw [hmul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun y ↦ f y * g (x - y)) hx_pos.ne',
        mul_zero, mul_one, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul]
  intro x₀ hx₀
  set T : ℝ := x₀ + 1
  have hT_pos : 0 < T := by change 0 < x₀ + 1; linarith [show 0 ≤ x₀ from hx₀]
  rcases isCompact_Icc.exists_bound_of_continuousOn
    (hfc.mono (Set.Icc_subset_Ici_self : Set.Icc 0 T ⊆ Set.Ici 0)) with ⟨Cf, hCf⟩
  rcases isCompact_Icc.exists_bound_of_continuousOn
    (hgc.mono (Set.Icc_subset_Ici_self : Set.Icc 0 T ⊆ Set.Ici 0)) with ⟨Cg, hCg⟩
  have hCf₀ : 0 ≤ Cf := (norm_nonneg (f 0)).trans (hCf 0 ⟨le_rfl, hT_pos.le⟩)
  have hdom_cont : ContinuousOn (fun x : ℝ ↦ ∫ u in Set.Ioc (0 : ℝ) 1,
      x * (f (x * u) * g (x - x * u))) (Set.Icc 0 T) := by
    refine continuousOn_of_dominated (bound := fun _ ↦ T * (Cf * Cg)) ?_ ?_
      (integrableOn_const (C := T * (Cf * Cg)) (hs := measure_Ioc_lt_top.ne)) ?_
    · intro x hx
      have hcu : ContinuousOn (fun u : ℝ ↦ x * (f (x * u) * g (x - x * u))) (Set.Icc 0 1) := by
        refine continuousOn_const.mul ((hfc.comp (continuousOn_const.mul continuousOn_id) ?_).mul
          (hgc.comp (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) ?_))
        · exact fun u hu ↦ mul_nonneg hx.1 hu.1
        · exact fun u hu ↦ by change 0 ≤ x - x * u; nlinarith [hx.1, hu.1, hu.2]
      exact (hcu.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · intro x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hxu : x * u ∈ Set.Icc 0 T :=
        ⟨mul_nonneg hx.1 hu.1.le, (mul_le_of_le_one_right hx.1 hu.2).trans hx.2⟩
      have hx1u : x - x * u ∈ Set.Icc 0 T :=
        ⟨by nlinarith [hx.1, hu.2], (by nlinarith [hx.1, hu.1.le] : x - x * u ≤ x).trans hx.2⟩
      rw [norm_mul, norm_mul, Real.norm_of_nonneg hx.1]
      exact mul_le_mul hx.2 (mul_le_mul (hCf _ hxu) (hCg _ hx1u) (norm_nonneg _) hCf₀)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hT_pos.le
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      refine continuousOn_id.mul ((hfc.comp (continuousOn_id.mul continuousOn_const) ?_).mul
        (hgc.comp (continuousOn_id.sub (continuousOn_id.mul continuousOn_const)) ?_))
      · exact fun x hx ↦ mul_nonneg hx.1 hu.1.le
      · exact fun x hx ↦ by change 0 ≤ x - x * u; nlinarith [hx.1, hu.1.le, hu.2]
  have hconv_Icc : ContinuousOn (MeasureTheory.halfLineConv f g) (Set.Icc 0 T) :=
    hdom_cont.congr fun x hx ↦ hscale x hx.1
  have hnhds : Set.Icc 0 T ∈ 𝓝[Set.Ici 0] x₀ :=
    mem_nhdsWithin.mpr ⟨Set.Iio T, isOpen_Iio, by change x₀ < x₀ + 1; linarith,
      fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
  exact (hconv_Icc x₀ ⟨hx₀, by change x₀ ≤ x₀ + 1; linarith⟩).mono_of_mem_nhdsWithin hnhds

private lemma continuousOn_halfLineConvIter_Ici {R₀ : ℝ → ℝ}
    (hR₀c : ContinuousOn R₀ (Set.Ici 0)) :
    ∀ k : ℕ, ContinuousOn (MeasureTheory.halfLineConvIter R₀ k) (Set.Ici 0)
  | 0 => hR₀c.congr fun x hx ↦ by
      rw [MeasureTheory.halfLineConvIter_zero, Set.indicator_of_mem hx]
  | k + 1 => by
      have h := continuousOn_halfLineConv_Ici (continuousOn_halfLineConvIter_Ici hR₀c k) hR₀c
      exact h.congr fun x _ ↦ MeasureTheory.halfLineConvIter_succ R₀ k x

/-- When $R_0$ is continuous on $[0, \infty)$, the Neumann generation-series flow
`generationNeumannFlow t₀ I₀ R₀` is continuous on $[t_0, \infty)$. -/
theorem continuousOn_generationNeumannFlow {t₀ I₀ : ℝ} {R₀ : ℝ → ℝ}
    (hR₀c : ContinuousOn R₀ (Set.Ici 0)) :
    ContinuousOn (generationNeumannFlow t₀ I₀ R₀) (Set.Ici t₀) := by
  have hR₀m := measurable_indicator_Ici_of_continuousOn hR₀c
  intro t₁ ht₁
  set T : ℝ := t₁ - t₀ + 1
  have hT : 0 ≤ T := by change 0 ≤ t₁ - t₀ + 1; linarith [show t₀ ≤ t₁ from ht₁]
  rcases isCompact_Icc.exists_bound_of_continuousOn
    (hR₀c.mono (Set.Icc_subset_Ici_self : Set.Icc 0 T ⊆ Set.Ici 0)) with ⟨C, hC⟩
  let M : ℝ := max C 0
  have hM : 0 ≤ M := le_max_right C 0
  have hMb : ∀ a ∈ Set.Icc 0 T, |R₀ a| ≤ M := fun a ha ↦
    (Real.norm_eq_abs (R₀ a) ▸ hC a ha).trans (le_max_left C 0)
  let u : ℕ → ℝ := fun k ↦ (|I₀| * M) * ((M * T) ^ k / (k.factorial : ℝ))
  have hu : Summable u := (Real.summable_pow_div_factorial (M * T)).mul_left (|I₀| * M)
  have hcont_Icc : ContinuousOn (generationNeumannFlow t₀ I₀ R₀) (Set.Icc t₀ (t₀ + T)) := by
    rw [generationNeumannFlow_def]
    refine continuousOn_tsum (fun k ↦ ?_) hu (fun k t ht ↦ ?_)
    · exact continuousOn_const.mul ((continuousOn_halfLineConvIter_Ici hR₀c k).comp
        (continuousOn_id.sub continuousOn_const) fun t ht ↦ sub_nonneg.mpr ht.1)
    · have hst : t - t₀ ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
      rw [Real.norm_eq_abs, abs_mul]
      calc |I₀| * |MeasureTheory.halfLineConvIter R₀ k (t - t₀)|
          ≤ |I₀| * (M ^ (k + 1) * T ^ k / (k.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (abs_halfLineConvIter_le_top hR₀m hM hMb k hst)
              (abs_nonneg I₀)
        _ = u k := by dsimp only [u]; rw [mul_pow]; ring
  have hnhds : Set.Icc t₀ (t₀ + T) ∈ 𝓝[Set.Ici t₀] t₁ :=
    mem_nhdsWithin.mpr ⟨Set.Iio (t₀ + T), isOpen_Iio,
      by change t₁ < t₀ + (t₁ - t₀ + 1); linarith,
      fun t ht ↦ ⟨ht.2, ht.1.le⟩⟩
  exact (hcont_Icc t₁ ⟨ht₁, by change t₁ ≤ t₀ + (t₁ - t₀ + 1); linarith⟩).mono_of_mem_nhdsWithin
    hnhds

/-- Uniqueness of the single-cohort linear renewal solution: any locally bounded measurable flow
$N$ on $[t_0, \infty)$ satisfying `IsLinearRenewalSolution t₀ I₀ R₀ N` coincides on
$[t_0, \infty)$ with `generationNeumannFlow t₀ I₀ R₀`. -/
theorem eqOn_generationNeumannFlow_of_isLinearRenewalSolution {t₀ I₀ : ℝ} {R₀ N : ℝ → ℝ}
    (hR₀m : Measurable ((Set.Ici (0 : ℝ)).indicator R₀))
    (hR₀b : ∀ T ≥ 0, ∃ M ≥ 0, ∀ a ∈ Set.Icc 0 T, |R₀ a| ≤ M)
    (hNm : Measurable ((Set.Ici (0 : ℝ)).indicator (fun s ↦ N (s + t₀))))
    (hNb : ∀ T ≥ t₀, ∃ B ≥ 0, ∀ t ∈ Set.Icc t₀ T, |N t| ≤ B)
    (hsol : IsLinearRenewalSolution t₀ I₀ R₀ N) :
    Set.EqOn N (generationNeumannFlow t₀ I₀ R₀) (Set.Ici t₀) := by
  intro t ht
  set s := t - t₀
  have hs : 0 ≤ s := sub_nonneg.mpr ht
  rcases hR₀b s hs with ⟨M, hM, hMb⟩
  rcases hNb t ht with ⟨B, _hB, hBb⟩
  have hNshift_b : ∀ u ∈ Set.Icc 0 s, |N (u + t₀)| ≤ B := fun u hu ↦
    hBb (u + t₀) ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hrem_le : ∀ m : ℕ,
      |MeasureTheory.halfLineConv (MeasureTheory.halfLineConvIter R₀ m) (fun u ↦ N (u + t₀)) s| ≤
        B * ((M * s) ^ (m + 1) / ((m + 1).factorial : ℝ)) := fun m ↦ by
    have htri := MeasureTheory.abs_halfLineConv_le
      (MeasureTheory.halfLineConvIter R₀ m) (fun u ↦ N (u + t₀)) s
    simp only [MeasureTheory.halfLineConv_apply] at htri
    have hiter_m : Measurable ((Set.Ici (0 : ℝ)).indicator
        (MeasureTheory.halfLineConvIter R₀ m)) :=
      (measurable_halfLineConvIter_of_indicator hR₀m m).indicator measurableSet_Ici
    have hslice_int : IntegrableOn
        (fun y ↦ |MeasureTheory.halfLineConvIter R₀ m y| * |N (s - y + t₀)|) (Set.Icc 0 s) :=
      IntegrableOn.congr_fun
        (integrableOn_slice_of_bdd hiter_m hNm
          (fun _ hy ↦ abs_halfLineConvIter_le_top hR₀m hM hMb m hy) hNshift_b).norm
        (fun y _ ↦ by simp [Real.norm_eq_abs]) measurableSet_Icc
    have hdom_cont : Continuous fun y : ℝ ↦
        (M ^ (m + 1) * y ^ m / (m.factorial : ℝ)) * B := by fun_prop
    have hmono := setIntegral_mono_on hslice_int hdom_cont.integrableOn_Icc measurableSet_Icc
      fun y hy ↦ by
        have hy₀ : 0 ≤ y := hy.1
        exact mul_le_mul (abs_halfLineConvIter_le_pow_div_factorial hR₀m hMb m hy)
          (hNshift_b (s - y) ⟨sub_nonneg.mpr hy.2, sub_le_self s hy.1⟩) (abs_nonneg _)
          (by positivity)
    have hrhs_eq : (∫ y in Set.Icc 0 s, (M ^ (m + 1) * y ^ m / (m.factorial : ℝ)) * B) =
        B * ((M * s) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
      rw [setIntegral_Icc_pow_div_factorial hs M B m, mul_pow]
    rw [MeasureTheory.halfLineConv_apply]
    exact htri.trans (hmono.trans_eq hrhs_eq)
  have hrem_tendsto : Tendsto (fun m : ℕ ↦
      MeasureTheory.halfLineConv (MeasureTheory.halfLineConvIter R₀ m) (fun u ↦ N (u + t₀)) s)
      atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun k : ℕ ↦ (M * s) ^ k / (k.factorial : ℝ)) atTop (𝓝 0) :=
      (Real.summable_pow_div_factorial (M * s)).tendsto_atTop_zero
    have hmaj0 : Tendsto (fun m : ℕ ↦ B * ((M * s) ^ (m + 1) / ((m + 1).factorial : ℝ)))
        atTop (𝓝 0) := by
      simpa [mul_zero] using (hpow0.comp (tendsto_add_atTop_nat 1)).const_mul B
    exact squeeze_zero_norm (fun m ↦ Real.norm_eq_abs _ ▸ hrem_le m) hmaj0
  have hsum_tendsto : Tendsto
      (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1), I₀ * MeasureTheory.halfLineConvIter R₀ k s)
      atTop (𝓝 (generationNeumannFlow t₀ I₀ R₀ t)) := by
    rw [generationNeumannFlow_apply]
    exact ((summable_generationNeumannTerm (t₀ := t₀) I₀ hR₀m hR₀b t).hasSum.tendsto_sum_nat).comp
      (tendsto_add_atTop_nat 1)
  have hN_tendsto : Tendsto
      (fun m : ℕ ↦ (∑ k ∈ Finset.range (m + 1), I₀ * MeasureTheory.halfLineConvIter R₀ k s) +
        MeasureTheory.halfLineConv (MeasureTheory.halfLineConvIter R₀ m) (fun u ↦ N (u + t₀)) s)
      atTop (𝓝 (generationNeumannFlow t₀ I₀ R₀ t)) := by
    simpa [add_zero] using hsum_tendsto.add hrem_tendsto
  have hconst_tendsto : Tendsto
      (fun m : ℕ ↦ (∑ k ∈ Finset.range (m + 1), I₀ * MeasureTheory.halfLineConvIter R₀ k s) +
        MeasureTheory.halfLineConv (MeasureTheory.halfLineConvIter R₀ m) (fun u ↦ N (u + t₀)) s)
      atTop (𝓝 (N t)) := by
    have heq_fn : (fun m : ℕ ↦
        (∑ k ∈ Finset.range (m + 1), I₀ * MeasureTheory.halfLineConvIter R₀ k s) +
          MeasureTheory.halfLineConv (MeasureTheory.halfLineConvIter R₀ m) (fun u ↦ N (u + t₀)) s) =
        fun _ : ℕ ↦ N t := funext fun m ↦ by
      have hgen := shiftedFlow_eq_sum_generations_add_rem hR₀m hR₀b hNm hNb hsol m hs
      rw [show s + t₀ = t from sub_add_cancel t t₀] at hgen
      exact hgen.symm
    rw [heq_fn]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hconst_tendsto hN_tendsto

/-- Half-line integrability of every iterated convolution power $R_0^{*(k + 1)}$ when $R_0$ is
measurable and integrable on $[0, \infty)$. -/
theorem integrableOn_halfLineConvIter_Ici {R₀ : ℝ → ℝ}
    (hR₀m : Measurable ((Set.Ici (0 : ℝ)).indicator R₀))
    (hR₀i : IntegrableOn R₀ (Set.Ici 0)) :
    ∀ k : ℕ, IntegrableOn (MeasureTheory.halfLineConvIter R₀ k) (Set.Ici 0)
  | 0 => hR₀i.congr_fun
      (fun a ha ↦ by rw [MeasureTheory.halfLineConvIter_zero, Set.indicator_of_mem ha])
      measurableSet_Ici
  | k + 1 => by
      let R₀I := (Set.Ici (0 : ℝ)).indicator R₀
      have hR₀I_i : IntegrableOn R₀I (Set.Ici 0) :=
        hR₀i.congr_fun (fun a ha ↦ (Set.indicator_of_mem ha R₀).symm) measurableSet_Ici
      have heq : MeasureTheory.halfLineConvIter R₀ (k + 1) =
          MeasureTheory.halfLineConv (MeasureTheory.halfLineConvIter R₀ k) R₀I :=
        funext fun t ↦ by
          rw [MeasureTheory.halfLineConvIter_succ]
          exact MeasureTheory.halfLineConv_congr (fun _ _ ↦ rfl)
            (fun a ha ↦ (Set.indicator_of_mem ha R₀).symm) t
      rw [heq]
      exact MeasureTheory.integrableOn_halfLineConv_Ici_of_signed
        (measurable_halfLineConvIter_of_indicator hR₀m k) hR₀m
        (integrableOn_halfLineConvIter_Ici hR₀m hR₀i k) hR₀I_i

/-- Exact half-line integral $\int_0^\infty R_0^{*(k + 1)}(t)\,dt = R_0^{k + 1}$ for every
$k \in \mathbb{N}$ and any signed measurable kernel $R_0 \in L^1([0, \infty))$. -/
theorem setIntegral_Ici_halfLineConvIter {R₀ : ℝ → ℝ}
    (hR₀m : Measurable ((Set.Ici (0 : ℝ)).indicator R₀))
    (hR₀i : IntegrableOn R₀ (Set.Ici 0)) :
    ∀ k : ℕ, ∫ t in Set.Ici 0, MeasureTheory.halfLineConvIter R₀ k t =
      (basicReproductionNumber R₀) ^ (k + 1)
  | 0 => by
      rw [zero_add, pow_one, basicReproductionNumber_apply]
      exact setIntegral_congr_fun measurableSet_Ici fun t ht ↦ by
        rw [MeasureTheory.halfLineConvIter_zero, Set.indicator_of_mem ht]
  | k + 1 => by
      let R₀I := (Set.Ici (0 : ℝ)).indicator R₀
      have hR₀I_i : IntegrableOn R₀I (Set.Ici 0) :=
        hR₀i.congr_fun (fun a ha ↦ (Set.indicator_of_mem ha R₀).symm) measurableSet_Ici
      have hR₀I_int : ∫ t in Set.Ici 0, R₀I t = basicReproductionNumber R₀ := by
        rw [basicReproductionNumber_apply]
        exact setIntegral_congr_fun measurableSet_Ici fun t ht ↦ Set.indicator_of_mem ht R₀
      have heq : ∀ t : ℝ, MeasureTheory.halfLineConvIter R₀ (k + 1) t =
          MeasureTheory.halfLineConv (MeasureTheory.halfLineConvIter R₀ k) R₀I t := fun t ↦ by
        rw [MeasureTheory.halfLineConvIter_succ]
        exact MeasureTheory.halfLineConv_congr (fun _ _ ↦ rfl)
          (fun a ha ↦ (Set.indicator_of_mem ha R₀).symm) t
      simp_rw [heq]
      rw [MeasureTheory.setIntegral_Ici_halfLineConv_of_signed
          (measurable_halfLineConvIter_of_indicator hR₀m k) hR₀m
          (integrableOn_halfLineConvIter_Ici hR₀m hR₀i k) hR₀I_i,
        setIntegral_Ici_halfLineConvIter hR₀m hR₀i k, hR₀I_int]
      ring

/-- Total number of $n$-th generation cases produced by a single newly infected patient: for any
measurable $R_0 \in L^1([0, \infty))$ and every $n \ge 1$, the $n$-fold convolution power
$R_0^{*(n)}$ is integrable on $[0, \infty)$ and satisfies
$\int_0^\infty R_0^{*(n)}(t)\,dt = R_0^n$. -/
theorem integral_halfLineConvIter_eq_basicReproductionNumber_pow {R₀ : ℝ → ℝ}
    (hR₀m : Measurable ((Set.Ici (0 : ℝ)).indicator R₀))
    (hR₀i : IntegrableOn R₀ (Set.Ici 0)) {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (MeasureTheory.halfLineConvIter R₀ (n - 1)) (Set.Ici 0) ∧
      ∫ t in Set.Ici 0, MeasureTheory.halfLineConvIter R₀ (n - 1) t =
        (basicReproductionNumber R₀) ^ n := by
  refine ⟨integrableOn_halfLineConvIter_Ici hR₀m hR₀i (n - 1), ?_⟩
  rw [setIntegral_Ici_halfLineConvIter hR₀m hR₀i (n - 1), Nat.sub_add_cancel hn]

private lemma subcritical_shifted_neumann_integrable_and_integral {I₀ : ℝ} {R₀ : ℝ → ℝ}
    (hR₀m : Measurable ((Set.Ici (0 : ℝ)).indicator R₀))
    (hR₀₀ : ∀ a ≥ 0, 0 ≤ R₀ a)
    (hR₀i : IntegrableOn R₀ (Set.Ici 0))
    (hR₀lt : basicReproductionNumber R₀ < 1)
    (hI₀ : 0 ≤ I₀) :
    IntegrableOn (fun s ↦ ∑' k : ℕ, I₀ * MeasureTheory.halfLineConvIter R₀ k s) (Set.Ici 0) ∧
      (∫ s in Set.Ici 0, ∑' k : ℕ, I₀ * MeasureTheory.halfLineConvIter R₀ k s) =
        I₀ * basicReproductionNumber R₀ / (1 - basicReproductionNumber R₀) := by
  let term : ℕ → ℝ → ℝ := fun k s ↦ I₀ * MeasureTheory.halfLineConvIter R₀ k s
  have hterm_m : ∀ k : ℕ, Measurable (term k) := fun k ↦
    measurable_const.mul (measurable_halfLineConvIter_of_indicator hR₀m k)
  have hterm_nn : ∀ (k : ℕ) (s : ℝ), 0 ≤ term k s := fun k s ↦
    mul_nonneg hI₀ (halfLineConvIter_nonneg hR₀₀ k s)
  have hterm_i : ∀ k : ℕ, IntegrableOn (term k) (Set.Ici 0) := fun k ↦
    (integrableOn_halfLineConvIter_Ici hR₀m hR₀i k).const_mul I₀
  set r : ℝ := basicReproductionNumber R₀
  have hr₀ : 0 ≤ r := basicReproductionNumber_nonneg hR₀₀
  have hterm_int : ∀ k : ℕ, ∫ s in Set.Ici 0, term k s = (I₀ * r) * r ^ k := fun k ↦ by
    dsimp only [term]
    rw [integral_const_mul, setIntegral_Ici_halfLineConvIter hR₀m hR₀i k, pow_succ']
    ring
  have hhasSum_int : HasSum (fun k : ℕ ↦ ∫ s in Set.Ici 0, term k s) (I₀ * r / (1 - r)) := by
    simp_rw [hterm_int]
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one hr₀ hR₀lt).mul_left (I₀ * r)
  have htsum_enorm : (∫⁻ s in Set.Ici 0, ∑' k : ℕ, ‖term k s‖ₑ) ≠ ⊤ := by
    rw [lintegral_tsum fun k ↦ (hterm_m k).eNorm.aemeasurable]
    have heq : ∀ k : ℕ, ∫⁻ s in Set.Ici 0, ‖term k s‖ₑ =
        ENNReal.ofReal (∫ s in Set.Ici 0, term k s) := fun k ↦ by
      rw [ofReal_integral_eq_lintegral_ofReal (hterm_i k)
        (Filter.Eventually.of_forall fun s ↦ hterm_nn k s)]
      exact lintegral_congr fun s ↦ Real.eNorm_eq_ofReal (hterm_nn k s)
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ setIntegral_nonneg measurableSet_Ici fun s _ ↦ hterm_nn k s) hhasSum_int.summable]
    exact ENNReal.ofReal_ne_top
  have hsum_ae : ∀ᵐ s ∂(volume.restrict (Set.Ici 0)), Summable (fun k : ℕ ↦ term k s) := by
    filter_upwards [ae_lt_top (Measurable.tsum fun k ↦ (hterm_m k).eNorm) htsum_enorm] with s hs
    exact Summable.of_norm <| ENNReal.tsum_coe_ne_top_iff_summable_coe.mp <| by
      simpa [eNorm_eq_nnNorm] using hs.ne
  let absSum : ℝ → ℝ := fun s ↦ ∑' k : ℕ, ‖term k s‖
  have habs_m : Measurable absSum := Measurable.tsum fun k ↦ (hterm_m k).norm
  have habs_i : IntegrableOn absSum (Set.Ici 0) := by
    refine ⟨habs_m.aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) (lt_top_iff_ne_top.mpr htsum_enorm)
    filter_upwards [hsum_ae] with s hs
    rw [Real.eNorm_eq_ofReal (tsum_nonneg fun _ ↦ norm_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs.norm]
    exact le_of_eq (tsum_congr fun k ↦ ofReal_norm (term k s))
  have hf_i : IntegrableOn (fun s ↦ ∑' k : ℕ, term k s) (Set.Ici 0) := by
    refine habs_i.congr_fun_ae ?_
    filter_upwards [hsum_ae] with s _hs
    exact tsum_congr fun k ↦ Real.norm_of_nonneg (hterm_nn k s)
  refine ⟨hf_i, ?_⟩
  have hdom := hasSum_integral_of_dominated_convergence (fun k s ↦ ‖term k s‖)
    (fun k ↦ (hterm_m k).aestronglyMeasurable)
    (fun k ↦ Filter.Eventually.of_forall fun _ ↦ le_rfl)
    (by filter_upwards [hsum_ae] with s hs; exact hs.norm)
    habs_i
    (by filter_upwards [hsum_ae] with s hs; exact hs.hasSum)
  exact tendsto_nhds_unique hdom.tendsto_sum_nat hhasSum_int.tendsto_sum_nat

/-- In the subcritical regime $R_0 < 1$ with nonnegative kernel $R_0 \in L^1([0, \infty))$ and
$I_0 \ge 0$, `generationNeumannFlow t₀ I₀ R₀` is integrable on $[t_0, \infty)$. -/
theorem integrableOn_generationNeumannFlow_Ici {t₀ I₀ : ℝ} {R₀ : ℝ → ℝ}
    (hR₀m : Measurable ((Set.Ici (0 : ℝ)).indicator R₀))
    (hR₀₀ : ∀ a ≥ 0, 0 ≤ R₀ a)
    (hR₀i : IntegrableOn R₀ (Set.Ici 0))
    (hR₀lt : basicReproductionNumber R₀ < 1)
    (hI₀ : 0 ≤ I₀) :
    IntegrableOn (generationNeumannFlow t₀ I₀ R₀) (Set.Ici t₀) := by
  have hshift := (subcritical_shifted_neumann_integrable_and_integral hR₀m hR₀₀ hR₀i hR₀lt hI₀).1
  rw [← integrable_indicator_iff measurableSet_Ici] at hshift ⊢
  refine (hshift.comp_sub_right t₀).congr (Filter.Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Set.Ici t₀
  · have hs : t - t₀ ∈ Set.Ici (0 : ℝ) := sub_nonneg.mpr ht
    simp [Set.indicator_of_mem ht, Set.indicator_of_mem hs, generationNeumannFlow_apply]
  · have hs : t - t₀ ∉ Set.Ici (0 : ℝ) := fun h ↦ ht (by rw [Set.mem_Ici] at h ⊢; linarith)
    simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem hs]

/-- Exact subcritical total outbreak size produced after $t_0$: when $R_0 \ge 0$ on $[0, \infty)$,
$R_0 \in L^1([0, \infty))$, $R_0 < 1$, and $I_0 \ge 0$,
$\int_{t_0}^\infty N(t)\,dt = I_0 R_0 / (1 - R_0)$ for $N = \mathrm{generationNeumannFlow}$. -/
theorem setIntegral_Ici_generationNeumannFlow {t₀ I₀ : ℝ} {R₀ : ℝ → ℝ}
    (hR₀m : Measurable ((Set.Ici (0 : ℝ)).indicator R₀))
    (hR₀₀ : ∀ a ≥ 0, 0 ≤ R₀ a)
    (hR₀i : IntegrableOn R₀ (Set.Ici 0))
    (hR₀lt : basicReproductionNumber R₀ < 1)
    (hI₀ : 0 ≤ I₀) :
    ∫ t in Set.Ici t₀, generationNeumannFlow t₀ I₀ R₀ t =
      I₀ * basicReproductionNumber R₀ / (1 - basicReproductionNumber R₀) := by
  rw [← (subcritical_shifted_neumann_integrable_and_integral hR₀m hR₀₀ hR₀i hR₀lt hI₀).2,
    ← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici,
    ← integral_sub_right_eq_self
      (fun s ↦ (Set.Ici (0 : ℝ)).indicator
        (fun u ↦ ∑' k : ℕ, I₀ * MeasureTheory.halfLineConvIter R₀ k u) s) t₀]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Set.Ici t₀
  · have hs : t - t₀ ∈ Set.Ici (0 : ℝ) := sub_nonneg.mpr ht
    simp [Set.indicator_of_mem ht, Set.indicator_of_mem hs, generationNeumannFlow_apply]
  · have hs : t - t₀ ∉ Set.Ici (0 : ℝ) := fun h ↦ ht (by rw [Set.mem_Ici] at h ⊢; linarith)
    simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem hs]

end Papers.arxiv_2205_15634
