module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asha Barua, Angelina Chavera, Ivan
   Djordjevic, Valerie Manzano, Sergio Soto Quintero, Mrinal Kanti Roychowdhury, Hilda Tejeda,
   "Quantization for the mixtures of overlap probability distributions", arXiv:2207.14152v2,
   https://arxiv.org/abs/2207.14152. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Moments.Variance
public import PaperLib.Probability.Kernel.Mixture
public import PaperLib.Probability.Quantization.Basic
public import Papers.arxiv_2207_14152.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import PaperLib.Probability.Quantization.VoronoiCVT
import Papers.arxiv_2207_14152.VoronoiConditions
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.Probability.Density

/-!
# Overlap Uniform Mixture Distribution and First Two Moments

This module formalizes Section 2 (Equation (1) and Note 2.2) of `arXiv:2207.14152v2`: the
overlap uniform mixture distribution $P = p\,U([0, 1]) + (1 - p)\,U([1/2, 3/2])$, its piecewise
probability density, its first two moments and variance, the optimal $1$-mean $\{(2 - p)/2\}$,
existence of optimal $n$-means on $(0, 3/2)$, and reflection symmetry about $3/4$ when $p = 1/2$.

## Main declarations

- `overlapUniformDensity`, `overlapUniformMeasure`, `overlapUniformMeasure_eq_binaryMixtureMeasure`:
  piecewise density and mixture representation using
  `ProbabilityTheory.binaryMixtureMeasure` and `TauCeti.Probability.uniformMeasure`.
- `overlapUniformMeasure_expectation`, `overlapUniformMeasure_secondMoment`,
  `overlapUniformMeasure_variance`: exact mean $(2 - p)/2$ and variance
  $(-3p^2 + 3p + 1)/12$.
- `optimal_one_mean_overlapUniform`, `eq_singleton_of_isOptimalNMeans_one`,
  `eq_singleton_of_isOptimalQuantizer_one`: unique optimal $1$-mean $\{(2 - p)/2\}$ and
  $V_1(P) = (-3p^2 + 3p + 1)/12$ (Note 2.2).
- `overlapUniformMeasure_map_reflect`: reflection symmetry of `overlapUniformMeasure (1 / 2)`
  about $3 / 4$.
- `support_overlapUniformMeasure_infinite`, `exists_isOptimalNMeans_overlapUniform`,
  `exists_isOptimalQuantizer_overlapUniform`, `optimal_quantizer_subset_Ioo`: infinite support,
  existence, and interior support $(0, 3/2)$ of optimal $n$-means for $0 < p < 1$.

## Source correspondence

- `08.02.2025.Overlap_mixed_distribution.tex` (`arXiv:2207.14152v2`):
  - Section 2 (Equation (1), lines 311–318): `overlapUniformDensity`, `overlapUniformMeasure`,
    `overlapUniformMeasure_eq_binaryMixtureMeasure`.
  - Lemma 2.1 (lines 332–339) & Note 2.2 (lines 354–356): `overlapUniformMeasure_expectation`,
    `overlapUniformMeasure_variance`, `optimal_one_mean_overlapUniform`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2207_14152

/-! ### Overlap Uniform Mixture Density and Measure -/

/-- The piecewise probability density of the overlap mixture
$P = p U([0, 1]) + (1 - p) U([1/2, 3/2])$. -/
@[expose] noncomputable def overlapUniformDensity (p x : ℝ) : ℝ :=
  if x ∈ Icc (0 : ℝ) (1 / 2) then p
  else if x ∈ Ioc (1 / 2 : ℝ) 1 then 1
  else if x ∈ Ioc (1 : ℝ) (3 / 2) then 1 - p
  else 0

/-- Definitional equation for `overlapUniformDensity`. -/
theorem overlapUniformDensity_def (p x : ℝ) :
    overlapUniformDensity p x =
      if x ∈ Icc (0 : ℝ) (1 / 2) then p
      else if x ∈ Ioc (1 / 2 : ℝ) 1 then 1
      else if x ∈ Ioc (1 : ℝ) (3 / 2) then 1 - p
      else 0 :=
  rfl

/-- Measurability of `overlapUniformDensity p`. -/
theorem measurable_overlapUniformDensity (p : ℝ) : Measurable (overlapUniformDensity p) := by
  unfold overlapUniformDensity
  exact Measurable.ite measurableSet_Icc measurable_const
    (Measurable.ite measurableSet_Ioc measurable_const
      (Measurable.ite measurableSet_Ioc measurable_const measurable_const))

/-- Nonnegativity of `overlapUniformDensity p` for $p \in [0, 1]$. -/
theorem overlapUniformDensity_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ℝ) :
    0 ≤ overlapUniformDensity p x := by
  unfold overlapUniformDensity
  split_ifs <;> linarith

/-- The overlap uniform mixture distribution $P = p U([0, 1]) + (1 - p) U([1/2, 3/2])$ defined
via its density `overlapUniformDensity p` with respect to Lebesgue measure. -/
@[expose] noncomputable def overlapUniformMeasure (p : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (overlapUniformDensity p x))

/-- Definitional equation for `overlapUniformMeasure`. -/
theorem overlapUniformMeasure_def (p : ℝ) :
    overlapUniformMeasure p =
      volume.withDensity (fun x ↦ ENNReal.ofReal (overlapUniformDensity p x)) :=
  rfl

/-- `overlapUniformMeasure p` equals `ProbabilityTheory.binaryMixtureMeasure p
(TauCeti.Probability.uniformMeasure 0 1) (TauCeti.Probability.uniformMeasure (1 / 2) (3 / 2))` for
$p \in [0, 1]$. -/
theorem overlapUniformMeasure_eq_binaryMixtureMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    overlapUniformMeasure p =
      ProbabilityTheory.binaryMixtureMeasure p
        (TauCeti.Probability.uniformMeasure 0 1)
        (TauCeti.Probability.uniformMeasure (1 / 2) (3 / 2)) := by
  ext s hs
  rw [overlapUniformMeasure, withDensity_apply _ hs, ProbabilityTheory.binaryMixtureMeasure_apply,
    TauCeti.Probability.uniformMeasure_apply, TauCeti.Probability.uniformMeasure_apply]
  have h10 : (ENNReal.ofReal ((1 : ℝ) - 0))⁻¹ = 1 := by norm_num
  have h32 : (ENNReal.ofReal ((3 / 2 : ℝ) - 1 / 2))⁻¹ = 1 := by norm_num
  rw [h10, h32, one_mul, one_mul]
  have hpart : ∀ x : ℝ,
      ENNReal.ofReal (overlapUniformDensity p x) =
        ENNReal.ofReal p * (Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ 1) x +
        (Ioc (1 / 2 : ℝ) 1).indicator (fun _ ↦ 1) x +
        ENNReal.ofReal (1 - p) * (Ioc (1 : ℝ) (3 / 2)).indicator (fun _ ↦ 1) x := by
    intro x
    unfold overlapUniformDensity
    by_cases hx1 : x ∈ Icc (0 : ℝ) (1 / 2)
    · have hx2 : x ∉ Ioc (1 / 2 : ℝ) 1 := fun h ↦ not_lt.mpr hx1.2 h.1
      have hx3 : x ∉ Ioc (1 : ℝ) (3 / 2) := fun h ↦ by linarith [hx1.2, h.1]
      simp only [hx1, ↓reduceIte, Set.indicator_of_mem hx1, Set.indicator_of_notMem hx2,
        Set.indicator_of_notMem hx3, mul_one, mul_zero, add_zero]
    · by_cases hx2 : x ∈ Ioc (1 / 2 : ℝ) 1
      · have hx3 : x ∉ Ioc (1 : ℝ) (3 / 2) := fun h ↦ not_lt.mpr hx2.2 h.1
        simp only [hx1, hx2, ↓reduceIte, Set.indicator_of_notMem hx1, Set.indicator_of_mem hx2,
          Set.indicator_of_notMem hx3, mul_zero, zero_add, add_zero, ENNReal.ofReal_one]
      · by_cases hx3 : x ∈ Ioc (1 : ℝ) (3 / 2)
        · simp only [hx1, hx2, hx3, ↓reduceIte, Set.indicator_of_notMem hx1,
            Set.indicator_of_notMem hx2, Set.indicator_of_mem hx3, mul_zero, zero_add, mul_one]
        · simp only [hx1, hx2, hx3, ↓reduceIte, Set.indicator_of_notMem hx1,
            Set.indicator_of_notMem hx2, Set.indicator_of_notMem hx3, mul_zero, add_zero,
            ENNReal.ofReal_zero]
  simp_rw [hpart]
  have hm1 : Measurable (fun x : ℝ ↦
      ENNReal.ofReal p * (Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) :=
    measurable_const.mul (measurable_const.indicator measurableSet_Icc)
  have hm2 : Measurable (fun x : ℝ ↦
      (Ioc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) :=
    measurable_const.indicator measurableSet_Ioc
  have hm12 : Measurable (fun x : ℝ ↦
      ENNReal.ofReal p * (Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x +
      (Ioc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) :=
    hm1.add hm2
  have hm3 : Measurable (fun x : ℝ ↦
      ENNReal.ofReal (1 - p) * (Ioc (1 : ℝ) (3 / 2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) :=
    measurable_const.mul (measurable_const.indicator measurableSet_Ioc)
  rw [lintegral_add_left hm12, lintegral_add_left hm1,
    lintegral_const_mul _ (measurable_const.indicator measurableSet_Icc),
    lintegral_const_mul _ (measurable_const.indicator measurableSet_Ioc),
    lintegral_indicator_const measurableSet_Icc,
    lintegral_indicator_const measurableSet_Ioc,
    lintegral_indicator_const measurableSet_Ioc,
    one_mul, one_mul, one_mul,
    Measure.restrict_apply measurableSet_Icc,
    Measure.restrict_apply measurableSet_Ioc,
    Measure.restrict_apply measurableSet_Ioc]
  simp_rw [Set.inter_comm _ s]
  have hIoc01 : volume (s ∩ Ioc (0 : ℝ) 1) =
      volume (s ∩ Icc (0 : ℝ) (1 / 2)) + volume (s ∩ Ioc (1 / 2 : ℝ) 1) := by
    have hae : (Ioc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume]
        (Icc (0 : ℝ) (1 / 2) ∪ Ioc (1 / 2 : ℝ) 1 : Set ℝ) := by
      have h1 : (Ioc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Icc (0 : ℝ) 1 := Ioc_ae_eq_Icc
      rw [← Icc_union_Ioc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)] at h1
      exact h1
    have hae_s : (s ∩ Ioc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume]
        (s ∩ Icc (0 : ℝ) (1 / 2) ∪ s ∩ Ioc (1 / 2 : ℝ) 1 : Set ℝ) := by
      rw [← inter_union_distrib_left]
      exact ae_eq_set_inter .rfl hae
    have hdisj : Disjoint (s ∩ Icc (0 : ℝ) (1 / 2)) (s ∩ Ioc (1 / 2 : ℝ) 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2.2 h2.2.1
    rw [measure_congr hae_s, measure_union hdisj (hs.inter measurableSet_Ioc)]
  have hIoc12 : volume (s ∩ Ioc (1 / 2 : ℝ) (3 / 2)) =
      volume (s ∩ Ioc (1 / 2 : ℝ) 1) + volume (s ∩ Ioc (1 : ℝ) (3 / 2)) := by
    have hunion : Ioc (1 / 2 : ℝ) (3 / 2) = Ioc (1 / 2) 1 ∪ Ioc 1 (3 / 2) :=
      (Ioc_union_Ioc_eq_Ioc (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (by norm_num : (1 : ℝ) ≤ 3 / 2)).symm
    have hdisj : Disjoint (s ∩ Ioc (1 / 2 : ℝ) 1) (s ∩ Ioc (1 : ℝ) (3 / 2)) :=
      Disjoint.mono inter_subset_right inter_subset_right (Ioc_disjoint_Ioc_of_le (le_refl 1))
    rw [hunion, inter_union_distrib_left, measure_union hdisj (hs.inter measurableSet_Ioc)]
  rw [hIoc01, hIoc12, mul_add, mul_add]
  have h1p : ENNReal.ofReal p + ENNReal.ofReal (1 - p) = 1 := by
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]
  calc
    ENNReal.ofReal p * volume (s ∩ Icc 0 (1 / 2)) + volume (s ∩ Ioc (1 / 2) 1) +
        ENNReal.ofReal (1 - p) * volume (s ∩ Ioc 1 (3 / 2))
      = ENNReal.ofReal p * volume (s ∩ Icc 0 (1 / 2)) +
          (ENNReal.ofReal p + ENNReal.ofReal (1 - p)) * volume (s ∩ Ioc (1 / 2) 1) +
          ENNReal.ofReal (1 - p) * volume (s ∩ Ioc 1 (3 / 2)) := by rw [h1p, one_mul]
    _ = ENNReal.ofReal p * volume (s ∩ Icc 0 (1 / 2)) +
          ENNReal.ofReal p * volume (s ∩ Ioc (1 / 2) 1) +
          (ENNReal.ofReal (1 - p) * volume (s ∩ Ioc (1 / 2) 1) +
            ENNReal.ofReal (1 - p) * volume (s ∩ Ioc 1 (3 / 2))) := by ring

/-- `overlapUniformMeasure p` is a probability measure for $p \in [0, 1]$. -/
theorem isProbabilityMeasure_overlapUniformMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (overlapUniformMeasure p) := by
  rw [overlapUniformMeasure_eq_binaryMixtureMeasure hp0 hp1,
    ProbabilityTheory.binaryMixtureMeasure_def]
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (zero_lt_one' ℝ)
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    (by norm_num : (1 / 2 : ℝ) < 3 / 2)
  refine TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul ?_ _ _
  rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

/-- Integrating any continuous function $g : \mathbb{R} \to \mathbb{R}$ against
`overlapUniformMeasure p` splits into the three interval integrals on $[0, 1/2]$, $[1/2, 1]$, and
$[1, 3/2]$. -/
theorem integral_overlapUniformMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x, g x ∂(overlapUniformMeasure p) =
      p * (∫ x in (0 : ℝ)..(1 / 2), g x) +
      (∫ x in (1 / 2 : ℝ)..1, g x) +
      (1 - p) * (∫ x in (1 : ℝ)..(3 / 2), g x) := by
  rw [overlapUniformMeasure,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_overlapUniformDensity p).aemeasurable
      (Filter.Eventually.of_forall (overlapUniformDensity_nonneg hp0 hp1))]
  simp_rw [smul_eq_mul]
  have hint_all : Integrable (fun x ↦ overlapUniformDensity p x * g x) volume := by
    obtain ⟨M, hM⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 3 / 2).exists_bound_of_continuousOn
      hg.continuousOn
    have hdom : Integrable ((Icc (0 : ℝ) (3 / 2)).indicator fun _ ↦ M) volume :=
      (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
    refine hdom.mono' ((measurable_overlapUniformDensity p).mul hg.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Icc (0 : ℝ) (3 / 2)
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
      have hd_le : |overlapUniformDensity p x| ≤ 1 := by
        rw [abs_of_nonneg (overlapUniformDensity_nonneg hp0 hp1 x)]
        unfold overlapUniformDensity
        split_ifs <;> linarith
      calc
        |overlapUniformDensity p x| * |g x| ≤ 1 * M :=
          mul_le_mul hd_le (by simpa [Real.norm_eq_abs] using hM x hx) (abs_nonneg _) zero_le_one
        _ = M := one_mul M
    · rw [Set.indicator_of_notMem hx]
      unfold overlapUniformDensity
      have hx1 : x ∉ Icc (0 : ℝ) (1 / 2) := fun h ↦ hx ⟨h.1, by linarith [h.2]⟩
      have hx2 : x ∉ Ioc (1 / 2 : ℝ) 1 := fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩
      have hx3 : x ∉ Ioc (1 : ℝ) (3 / 2) := fun h ↦ hx ⟨by linarith [h.1], h.2⟩
      simp only [hx1, hx2, hx3, ↓reduceIte, zero_mul, norm_zero]
      exact le_rfl
  have houtside : ∫ x in (Icc (0 : ℝ) (3 / 2))ᶜ, overlapUniformDensity p x * g x = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    unfold overlapUniformDensity
    have hx1 : x ∉ Icc (0 : ℝ) (1 / 2) := fun h ↦ hx ⟨h.1, by linarith [h.2]⟩
    have hx2 : x ∉ Ioc (1 / 2 : ℝ) 1 := fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩
    have hx3 : x ∉ Ioc (1 : ℝ) (3 / 2) := fun h ↦ hx ⟨by linarith [h.1], h.2⟩
    simp only [hx1, hx2, hx3, ↓reduceIte, zero_mul]
  have hsplit0 := integral_add_compl (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) (3 / 2)))
    hint_all
  rw [houtside, add_zero] at hsplit0
  rw [← hsplit0]
  have hunion1 : Icc (0 : ℝ) (3 / 2) = Icc 0 (1 / 2) ∪ Ioc (1 / 2) (3 / 2) :=
    (Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num)).symm
  have hunion2 : Ioc (1 / 2 : ℝ) (3 / 2) = Ioc (1 / 2) 1 ∪ Ioc 1 (3 / 2) :=
    (Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
  have hdisj1 : Disjoint (Icc (0 : ℝ) (1 / 2)) (Ioc (1 / 2 : ℝ) 1 ∪ Ioc 1 (3 / 2)) := by
    rw [← hunion2]
    exact Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
  rw [hunion1, hunion2,
    setIntegral_union hdisj1 (measurableSet_Ioc.union measurableSet_Ioc)
      hint_all.integrableOn hint_all.integrableOn,
    setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl 1)) measurableSet_Ioc
      hint_all.integrableOn hint_all.integrableOn]
  have hp1_eq : ∫ x in Icc (0 : ℝ) (1 / 2), overlapUniformDensity p x * g x =
      p * (∫ x in (0 : ℝ)..(1 / 2), g x) := by
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc]
    have hcongr : EqOn (fun x ↦ overlapUniformDensity p x * g x) (fun x ↦ p * g x)
        (Ioc (0 : ℝ) (1 / 2)) := by
      intro x hx
      have hx' : x ∈ Icc (0 : ℝ) (1 / 2) := ⟨hx.1.le, hx.2⟩
      simp only [overlapUniformDensity, hx', ↓reduceIte]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      integral_const_mul, ← intervalIntegral.integral_of_le (by norm_num)]
  have hp2_eq : ∫ x in Ioc (1 / 2 : ℝ) 1, overlapUniformDensity p x * g x =
      ∫ x in (1 / 2 : ℝ)..1, g x := by
    have hcongr : EqOn (fun x ↦ overlapUniformDensity p x * g x) g (Ioc (1 / 2 : ℝ) 1) := by
      intro x hx
      have hx1 : x ∉ Icc (0 : ℝ) (1 / 2) := fun h ↦ not_lt.mpr h.2 hx.1
      simp only [overlapUniformDensity, hx1, hx, ↓reduceIte, one_mul]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le (by norm_num)]
  have hp3_eq : ∫ x in Ioc (1 : ℝ) (3 / 2), overlapUniformDensity p x * g x =
      (1 - p) * (∫ x in (1 : ℝ)..(3 / 2), g x) := by
    have hcongr : EqOn (fun x ↦ overlapUniformDensity p x * g x) (fun x ↦ (1 - p) * g x)
        (Ioc (1 : ℝ) (3 / 2)) := by
      intro x hx
      have hx1 : x ∉ Icc (0 : ℝ) (1 / 2) := fun h ↦ by linarith [h.2, hx.1]
      have hx2 : x ∉ Ioc (1 / 2 : ℝ) 1 := fun h ↦ not_lt.mpr h.2 hx.1
      simp only [overlapUniformDensity, hx1, hx2, hx, ↓reduceIte]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      integral_const_mul, ← intervalIntegral.integral_of_le (by norm_num)]
  rw [hp1_eq, hp2_eq, hp3_eq, add_assoc]

/-- Expectation of `overlapUniformMeasure p` (Lemma 2.1, part 1):
$E(X) = \frac{2 - p}{2}$. -/
theorem overlapUniformMeasure_expectation {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ x, x ∂(overlapUniformMeasure p) = (2 - p) / 2 := by
  rw [integral_overlapUniformMeasure hp0 hp1 continuous_id']
  have h1 : ∫ x in (0 : ℝ)..(1 / 2), x = 1 / 8 := by
    have h := integral_pow (a := (0 : ℝ)) (b := 1 / 2) (n := 1)
    simp only [pow_one, Nat.cast_one] at h
    linarith
  have h2 : ∫ x in (1 / 2 : ℝ)..1, x = 3 / 8 := by
    have h := integral_pow (a := (1 / 2 : ℝ)) (b := 1) (n := 1)
    simp only [pow_one, Nat.cast_one] at h
    linarith
  have h3 : ∫ x in (1 : ℝ)..(3 / 2), x = 5 / 8 := by
    have h := integral_pow (a := (1 : ℝ)) (b := 3 / 2) (n := 1)
    simp only [pow_one, Nat.cast_one] at h
    linarith
  rw [h1, h2, h3]
  ring

/-- Second moment of `overlapUniformMeasure p`:
$E(X^2) = \frac{13 - 9p}{12}$. -/
theorem overlapUniformMeasure_secondMoment {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ x, x ^ 2 ∂(overlapUniformMeasure p) = (13 - 9 * p) / 12 := by
  rw [integral_overlapUniformMeasure hp0 hp1 (continuous_pow 2)]
  have h1 : ∫ x in (0 : ℝ)..(1 / 2), x ^ 2 = 1 / 24 := by
    rw [integral_pow]; norm_num
  have h2 : ∫ x in (1 / 2 : ℝ)..1, x ^ 2 = 7 / 24 := by
    rw [integral_pow]; norm_num
  have h3 : ∫ x in (1 : ℝ)..(3 / 2), x ^ 2 = 19 / 24 := by
    rw [integral_pow]; norm_num
  rw [h1, h2, h3]
  ring

/-- `overlapUniformMeasure p` vanishes outside $[0, 3/2]$. -/
theorem overlapUniformMeasure_compl_Icc_eq_zero (p : ℝ) :
    overlapUniformMeasure p (Icc (0 : ℝ) (3 / 2))ᶜ = 0 := by
  rw [overlapUniformMeasure, withDensity_apply _ measurableSet_Icc.compl]
  have hzero : ∀ x ∈ (Icc (0 : ℝ) (3 / 2))ᶜ,
      ENNReal.ofReal (overlapUniformDensity p x) = 0 := by
    intro x hx
    unfold overlapUniformDensity
    have hx1 : x ∉ Icc (0 : ℝ) (1 / 2) := fun h ↦ hx ⟨h.1, by linarith [h.2]⟩
    have hx2 : x ∉ Ioc (1 / 2 : ℝ) 1 := fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩
    have hx3 : x ∉ Ioc (1 : ℝ) (3 / 2) := fun h ↦ hx ⟨by linarith [h.1], h.2⟩
    simp only [hx1, hx2, hx3, ↓reduceIte, ENNReal.ofReal_zero]
  exact setLIntegral_eq_zero measurableSet_Icc.compl hzero

/-- `overlapUniformMeasure p` has finite second moment (`MemLp id 2`). -/
theorem memLp_id_two_overlapUniformMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    MemLp (id : ℝ → ℝ) 2 (overlapUniformMeasure p) := by
  have := isProbabilityMeasure_overlapUniformMeasure hp0 hp1
  have hae : ∀ᵐ x ∂(overlapUniformMeasure p), ‖(id : ℝ → ℝ) x‖ ≤ 3 / 2 := by
    have hmem : ∀ᵐ x ∂(overlapUniformMeasure p), x ∈ Icc (0 : ℝ) (3 / 2) := by
      rw [ae_iff]
      exact overlapUniformMeasure_compl_Icc_eq_zero p
    filter_upwards [hmem] with x hx
    rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  exact MemLp.of_bound aestronglyMeasurable_id (3 / 2) hae

/-- `overlapUniformMeasure p` is atomless. -/
theorem nullSingletonClass_overlapUniformMeasure (p : ℝ) :
    NullSingletonClass (overlapUniformMeasure p) := by
  refine ⟨fun x ↦ ?_⟩
  rw [overlapUniformMeasure, withDensity_apply _ (measurableSet_singleton x)]
  exact setLIntegral_measure_zero _ _ (measure_singleton x)

/-- For $0 < p < 1$, every open subinterval $(a, b) \subseteq [0, 3/2]$ with $a < b$ has strictly
positive `overlapUniformMeasure p`-measure. -/
theorem overlapUniformMeasure_Ioo_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb32 : b ≤ 3 / 2) :
    0 < overlapUniformMeasure p (Ioo a b) := by
  by_contra hzero
  rw [not_lt, nonpos_iff_eq_zero] at hzero
  let c : ℝ := min p (1 - p)
  have hc_pos : 0 < c := lt_min hp0 (sub_pos.mpr hp1)
  have hdens_ge : ∀ y ∈ Ioo a b,
      ENNReal.ofReal c ≤ ENNReal.ofReal (overlapUniformDensity p y) := by
    intro y hy
    refine ENNReal.ofReal_le_ofReal ?_
    have hy0 : 0 < y := lt_of_le_of_lt ha0 hy.1
    have hy32 : y < 3 / 2 := lt_of_lt_of_le hy.2 hb32
    unfold overlapUniformDensity
    by_cases hy1 : y ∈ Icc (0 : ℝ) (1 / 2)
    · simp only [hy1, ↓reduceIte]
      exact min_le_left _ _
    · by_cases hy2 : y ∈ Ioc (1 / 2 : ℝ) 1
      · simp only [hy1, hy2, ↓reduceIte]
        exact (min_le_left _ _).trans hp1.le
      · have hy3 : y ∈ Ioc (1 : ℝ) (3 / 2) := by
          refine ⟨?_, hy32.le⟩
          by_contra hle
          push Not at hle
          by_cases hy12 : y ≤ 1 / 2
          · exact hy1 ⟨hy0.le, hy12⟩
          · exact hy2 ⟨not_le.mp hy12, hle⟩
        simp only [hy1, hy2, hy3, ↓reduceIte]
        exact min_le_right _ _
  have hge : ENNReal.ofReal c * volume (Ioo a b) ≤ overlapUniformMeasure p (Ioo a b) := by
    rw [overlapUniformMeasure, withDensity_apply _ measurableSet_Ioo]
    calc
      ENNReal.ofReal c * volume (Ioo a b) = ∫⁻ _ in Ioo a b, ENNReal.ofReal c := by
        rw [setLIntegral_const]
      _ ≤ ∫⁻ y in Ioo a b, ENNReal.ofReal (overlapUniformDensity p y) :=
        setLIntegral_mono' measurableSet_Ioo hdens_ge
  rw [hzero, nonpos_iff_eq_zero, mul_eq_zero] at hge
  rcases hge with hc0 | hvol0
  · exact hc_pos.not_ge (ENNReal.ofReal_eq_zero.mp hc0)
  · rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol0
    linarith

/-- Variance of `overlapUniformMeasure p` (Lemma 2.1, part 2):
$V(X) = \frac{1}{12}(-3p^2 + 3p + 1)$. -/
theorem overlapUniformMeasure_variance {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ProbabilityTheory.variance id (overlapUniformMeasure p) =
      (-3 * p ^ 2 + 3 * p + 1) / 12 := by
  have := isProbabilityMeasure_overlapUniformMeasure hp0 hp1
  rw [variance_eq_sub (memLp_id_two_overlapUniformMeasure hp0 hp1)]
  simp only [Pi.pow_apply, id_eq]
  rw [overlapUniformMeasure_secondMoment hp0 hp1, overlapUniformMeasure_expectation hp0 hp1]
  ring

private theorem distortionError_singleton_overlapUniform {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : ℝ) :
    distortionError (overlapUniformMeasure p) {c} =
      (-3 * p ^ 2 + 3 * p + 1) / 12 + (c - (2 - p) / 2) ^ 2 := by
  have := isProbabilityMeasure_overlapUniformMeasure hp0 hp1
  have hmem := memLp_id_two_overlapUniformMeasure hp0 hp1
  rw [distortionError_eq_integral_minSqDist]
  have hsimp : (fun x : ℝ ↦ minSqDist ({c} : Finset ℝ) x) =
      fun x : ℝ ↦ (x ^ 2 - 2 * c * x) + c ^ 2 := by
    ext x
    rw [minSqDist_singleton, Real.norm_eq_abs, sq_abs]
    ring
  rw [hsimp]
  have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) (overlapUniformMeasure p) := hmem.integrable_sq
  have hint_id : Integrable (fun x : ℝ ↦ x) (overlapUniformMeasure p) := hmem.integrable one_le_two
  have hmul : Integrable (fun x : ℝ ↦ 2 * c * x) (overlapUniformMeasure p) :=
    hint_id.const_mul (2 * c)
  have hsub : Integrable (fun x : ℝ ↦ x ^ 2 - 2 * c * x) (overlapUniformMeasure p) :=
    hint_sq.sub hmul
  rw [integral_add hsub (integrable_const _), integral_sub hint_sq hmul,
    integral_const_mul, integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  rw [overlapUniformMeasure_secondMoment hp0 hp1, overlapUniformMeasure_expectation hp0 hp1]
  ring

/-- Note 2.2: The optimal set of $1$-means for `overlapUniformMeasure p` is $\{(2 - p)/2\}$ and
the $1$-st quantization error is $V_1(P) = \frac{1}{12}(-3p^2 + 3p + 1)$. -/
theorem optimal_one_mean_overlapUniform {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsOptimalNMeans 1 (overlapUniformMeasure p) {(2 - p) / 2} ∧
      quantizationError 1 (overlapUniformMeasure p) = (-3 * p ^ 2 + 3 * p + 1) / 12 := by
  have h_center : distortionError (overlapUniformMeasure p) {(2 - p) / 2} =
      (-3 * p ^ 2 + 3 * p + 1) / 12 := by
    rw [distortionError_singleton_overlapUniform hp0 hp1]
    ring
  have h_q1 : quantizationError 1 (overlapUniformMeasure p) =
      (-3 * p ^ 2 + 3 * p + 1) / 12 := by
    refine le_antisymm ?_ ?_
    · rw [← h_center]
      exact quantizationError_le_distortionError (Finset.singleton_nonempty _) (by simp)
    · refine ProbabilityTheory.le_quantizationError le_rfl fun α hα hle ↦ ?_
      have hcard1 : α.card = 1 := le_antisymm hle (Finset.one_le_card.mpr hα)
      obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hcard1
      rw [distortionError_singleton_overlapUniform hp0 hp1]
      nlinarith [sq_nonneg (c - (2 - p) / 2)]
  exact ⟨isOptimalNMeans_iff_distortionError_eq_quantizationError.mpr
    ⟨Finset.singleton_nonempty _, by simp, h_center.trans h_q1.symm⟩, h_q1⟩

/-- Uniqueness of the optimal $1$-mean $\{(2 - p)/2\}$ for `overlapUniformMeasure p`. -/
theorem eq_singleton_of_isOptimalNMeans_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {α : Finset ℝ} (hopt : IsOptimalNMeans 1 (overlapUniformMeasure p) α) :
    α = {(2 - p) / 2} := by
  have hcard1 : α.card = 1 := le_antisymm hopt.card_le (Finset.one_le_card.mpr hopt.nonempty)
  obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hcard1
  have h1 := hopt.distortionError_eq_quantizationError
  rw [(optimal_one_mean_overlapUniform hp0 hp1).2,
    distortionError_singleton_overlapUniform hp0 hp1] at h1
  have hsq : (c - (2 - p) / 2) ^ 2 = 0 := by linarith
  have hc : c = (2 - p) / 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  rw [hc]

/-- Uniqueness of the optimal $1$-mean $\{(2 - p)/2\}$ for `overlapUniformMeasure p`
(`IsOptimalQuantizer` compatibility form). -/
theorem eq_singleton_of_isOptimalQuantizer_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {α : Finset ℝ} (hopt : IsOptimalQuantizer (overlapUniformMeasure p) 1 α) :
    α = {(2 - p) / 2} :=
  eq_singleton_of_isOptimalNMeans_one hp0 hp1 hopt

/-- For every $p \in \mathbb{R}$, the support of `overlapUniformMeasure p` contains $(1/2, 1)$
and is therefore infinite. -/
theorem support_overlapUniformMeasure_infinite (p : ℝ) :
    (overlapUniformMeasure p).support.Infinite := by
  have hsub : Ioo (1 / 2 : ℝ) 1 ⊆ (overlapUniformMeasure p).support := by
    intro x hx
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU (isOpen_Ioo.mem_nhds hx))
    have hball_sub_Ioo : Metric.ball x r ⊆ Ioo (1 / 2 : ℝ) 1 :=
      fun _ hy ↦ (hrU hy).2
    have hball_pos : 0 < overlapUniformMeasure p (Metric.ball x r) := by
      rw [overlapUniformMeasure, withDensity_apply _ measurableSet_ball]
      have hcongr : EqOn (fun y ↦ ENNReal.ofReal (overlapUniformDensity p y))
          (fun _ ↦ 1) (Metric.ball x r) := by
        intro y hy
        have hy_oo : y ∈ Ioo (1 / 2 : ℝ) 1 := hball_sub_Ioo hy
        have hy1 : y ∉ Icc (0 : ℝ) (1 / 2) := fun h ↦ not_lt.mpr h.2 hy_oo.1
        have hy2 : y ∈ Ioc (1 / 2 : ℝ) 1 := ⟨hy_oo.1, hy_oo.2.le⟩
        simp only [overlapUniformDensity, hy1, hy2, ↓reduceIte, ENNReal.ofReal_one]
      rw [setLIntegral_congr_fun measurableSet_ball hcongr, setLIntegral_const, one_mul,
        Real.ball_eq_Ioo, Real.volume_Ioo, ENNReal.ofReal_pos]
      linarith
    exact lt_of_lt_of_le hball_pos (measure_mono fun _ hy ↦ (hrU hy).1)
  exact (Ioo_infinite (by norm_num : (1 / 2 : ℝ) < 1)).mono hsub

/-- Existence of an optimal set of $n$-means for `overlapUniformMeasure p` ($p \in [0, 1]$,
$n \ge 1$) contained in $[0, 3/2]$. -/
theorem exists_isOptimalNMeans_overlapUniform {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ α : Finset ℝ, IsOptimalNMeans n (overlapUniformMeasure p) α ∧
      ∀ a ∈ α, a ∈ Icc (0 : ℝ) (3 / 2) := by
  have := isProbabilityMeasure_overlapUniformMeasure hp0 hp1
  exact exists_isOptimalNMeans_of_support_Icc (overlapUniformMeasure_compl_Icc_eq_zero p)
    (support_overlapUniformMeasure_infinite p) hn

/-- Existence of an optimal set of $n$-means for `overlapUniformMeasure p` ($p \in [0, 1]$,
$n \ge 1$) contained in $[0, 3/2]$ (`IsOptimalQuantizer` compatibility form). -/
theorem exists_isOptimalQuantizer_overlapUniform {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ α : Finset ℝ, IsOptimalQuantizer (overlapUniformMeasure p) n α ∧
      ∀ a ∈ α, a ∈ Icc (0 : ℝ) (3 / 2) :=
  exists_isOptimalNMeans_overlapUniform hp0 hp1 hn

/-- For $0 < p < 1$, every point of an optimal set of $n$-means for `overlapUniformMeasure p` lies
strictly inside $(0, 3/2)$. -/
theorem optimal_quantizer_subset_Ioo {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {n : ℕ} {α : Finset ℝ} (hopt : IsOptimalNMeans n (overlapUniformMeasure p) α)
    {a : ℝ} (ha : a ∈ α) :
    0 < a ∧ a < 3 / 2 := by
  have := isProbabilityMeasure_overlapUniformMeasure hp0.le hp1.le
  have := nullSingletonClass_overlapUniformMeasure p
  have hP2 := memLp_id_two_overlapUniformMeasure hp0.le hp1.le
  have hsupp := support_overlapUniformMeasure_infinite p
  let V := Metric.voronoiCell (α : Set ℝ) a
  have hcent := optimal_quantizer_centroid_of_inner hP2 hsupp hopt ha
  have hPV_pos : 0 < overlapUniformMeasure p V := by
    dsimp only [V]
    rw [← voronoiRegion_eq_voronoiCell]
    exact hopt.measure_voronoiRegion_pos hP2.norm.integrable_sq (by simp [hsupp.encard_eq]) ha
  let μ := (overlapUniformMeasure p)[|V]
  have hμ_prob : IsProbabilityMeasure μ := cond_isProbabilityMeasure hPV_pos.ne'
  have hint : Integrable (fun x : ℝ ↦ x) μ := by
    have h1 : Integrable (fun x : ℝ ↦ x) ((overlapUniformMeasure p).restrict V) :=
      (hP2.integrable one_le_two).integrableOn (s := V)
    simpa [μ, ProbabilityTheory.cond] using h1.smul_measure (ENNReal.inv_ne_top.mpr hPV_pos.ne')
  have hV_meas : MeasurableSet V := (Metric.isClosed_voronoiCell (α : Set ℝ) a).measurableSet
  have hae : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) (3 / 2) := by
    rw [ae_iff, ProbabilityTheory.cond_apply hV_meas]
    have h0 : overlapUniformMeasure p (V ∩ {x | x ∉ Icc (0 : ℝ) (3 / 2)}) = 0 :=
      measure_mono_null inter_subset_right (overlapUniformMeasure_compl_Icc_eq_zero p)
    rw [h0, mul_zero]
  have hpos_lo : 0 < ∫ x, x ∂μ := by
    have hint_diff : Integrable (fun x : ℝ ↦ x) μ := hint
    have hnn : 0 ≤ᵐ[μ] fun x : ℝ ↦ x := hae.mono fun x hx ↦ hx.1
    have hsupp_pos : 0 < μ (Function.support fun x : ℝ ↦ x) := by
      by_contra h0
      rw [not_lt, nonpos_iff_eq_zero] at h0
      have hae0 : ∀ᵐ x ∂μ, x = 0 := by
        rw [ae_iff]
        simpa [Function.support] using h0
      have h0_null : μ {0} = 0 := by
        rw [ProbabilityTheory.cond_apply hV_meas]
        have hzero : overlapUniformMeasure p (V ∩ {0}) = 0 :=
          measure_mono_null inter_subset_right (measure_singleton 0)
        simp [hzero]
      have : ∀ᵐ x ∂μ, x ≠ 0 := by
        rw [ae_iff]
        simpa using h0_null
      have hbot : ∀ᵐ _ ∂μ, False := (hae0.and this).mono fun _ ⟨h1, h2⟩ ↦ h2 h1
      exact (Filter.Eventually.exists hbot).choose_spec
    exact (integral_pos_iff_support_of_nonneg_ae hnn hint_diff).mpr hsupp_pos
  have hpos_hi : ∫ x, x ∂μ < 3 / 2 := by
    have hsub : 0 < ∫ x : ℝ, (3 / 2 - x) ∂μ := by
      have hint_diff : Integrable (fun x : ℝ ↦ 3 / 2 - x) μ := (integrable_const _).sub hint
      have hnn : 0 ≤ᵐ[μ] fun x : ℝ ↦ 3 / 2 - x := hae.mono fun x hx ↦ sub_nonneg.mpr hx.2
      have hsupp_pos : 0 < μ (Function.support fun x : ℝ ↦ 3 / 2 - x) := by
        have h32_null : μ {3 / 2} = 0 := by
          rw [ProbabilityTheory.cond_apply hV_meas]
          have hzero : overlapUniformMeasure p (V ∩ {3 / 2}) = 0 :=
            measure_mono_null inter_subset_right (measure_singleton (3 / 2))
          simp [hzero]
        have h_ae_ne : ∀ᵐ x ∂μ, x ≠ 3 / 2 := by
          rw [ae_iff]
          simpa using h32_null
        have hsub_ae : ∀ᵐ x ∂μ, x ∈ Function.support (fun x : ℝ ↦ 3 / 2 - x) :=
          h_ae_ne.mono fun x hx ↦ sub_ne_zero.mpr (Ne.symm hx)
        by_contra h0
        rw [not_lt, nonpos_iff_eq_zero] at h0
        have hnot : ∀ᵐ x ∂μ, x ∉ Function.support (fun x : ℝ ↦ 3 / 2 - x) := by
          rw [ae_iff]
          simp only [not_not]
          exact h0
        obtain ⟨_, hx1, hx2⟩ := (hsub_ae.and hnot).exists
        exact hx2 hx1
      exact (integral_pos_iff_support_of_nonneg_ae hnn hint_diff).mpr hsupp_pos
    rw [integral_sub (integrable_const _) hint, integral_const] at hsub
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hsub
    linarith
  rw [hcent]
  exact ⟨hpos_lo, hpos_hi⟩

/-- Reflection symmetry of `overlapUniformMeasure (1 / 2)` about $3 / 4$: pushing forward by
$x \mapsto 3 / 2 - x$ leaves `overlapUniformMeasure (1 / 2)` invariant. -/
theorem overlapUniformMeasure_map_reflect :
    (overlapUniformMeasure (1 / 2)).map (fun x : ℝ ↦ 3 / 2 - x) =
      overlapUniformMeasure (1 / 2) := by
  ext s hs
  have hrefl_meas : Measurable (fun x : ℝ ↦ 3 / 2 - x) := measurable_const.sub measurable_id
  rw [Measure.map_apply hrefl_meas hs, overlapUniformMeasure,
    withDensity_apply _ (hrefl_meas hs), withDensity_apply _ hs]
  let φ : ℝ ≃ᵐ ℝ :=
    { toFun := fun x ↦ 3 / 2 - x
      invFun := fun x ↦ 3 / 2 - x
      left_inv := fun x ↦ by ring
      right_inv := fun x ↦ by ring
      measurable_toFun := hrefl_meas
      measurable_invFun := hrefl_meas }
  have hmp : MeasurePreserving φ volume volume :=
    (volume : Measure ℝ).measurePreserving_sub_left (3 / 2)
  have h1 : ∫⁻ x in (fun x : ℝ ↦ 3 / 2 - x) ⁻¹' s,
        ENNReal.ofReal (overlapUniformDensity (1 / 2) x) =
      ∫⁻ x in s, ENNReal.ofReal (overlapUniformDensity (1 / 2) (3 / 2 - x)) := by
    rw [← lintegral_indicator (hrefl_meas hs), ← lintegral_indicator hs]
    have hcomp := hmp.lintegral_comp_emb φ.measurableEmbedding
      (s.indicator fun x ↦ ENNReal.ofReal (overlapUniformDensity (1 / 2) (3 / 2 - x)))
    rw [← hcomp]
    congr 1
    ext x
    by_cases hx : 3 / 2 - x ∈ s
    · simp [φ, hx, sub_sub_cancel]
    · simp [φ, hx]
  rw [h1]
  refine setLIntegral_congr_fun_ae hs ?_
  have hae : ∀ᵐ x ∂volume, x ∉ ({0, 1 / 2, 1, 3 / 2} : Set ℝ) := by
    rw [ae_iff]
    have hset : {a : ℝ | ¬a ∉ ({0, 1 / 2, 1, 3 / 2} : Set ℝ)} = {0, 1 / 2, 1, 3 / 2} := by
      ext a
      simp only [not_not]
      exact Iff.rfl
    rw [hset]
    exact (Set.toFinite ({0, 1 / 2, 1, 3 / 2} : Set ℝ)).measure_zero volume
  filter_upwards [hae] with x hx
  intro _
  have hx0 : x ≠ 0 := fun h ↦ hx (by simp [h])
  have hx12 : x ≠ 1 / 2 := fun h ↦ hx (by simp [h])
  have hx1 : x ≠ 1 := fun h ↦ hx (by simp [h])
  have hx32 : x ≠ 3 / 2 := fun h ↦ hx (by simp [h])
  unfold overlapUniformDensity
  by_cases hA : x ∈ Icc (0 : ℝ) (1 / 2)
  · have hA' : x ∈ Ioo (0 : ℝ) (1 / 2) := ⟨lt_of_le_of_ne hA.1 hx0.symm, lt_of_le_of_ne hA.2 hx12⟩
    have h1' : 3 / 2 - x ∉ Icc (0 : ℝ) (1 / 2) := fun h ↦ by linarith [hA'.2, h.2]
    have h2' : 3 / 2 - x ∉ Ioc (1 / 2 : ℝ) 1 := fun h ↦ by linarith [hA'.2, h.2]
    have h3' : 3 / 2 - x ∈ Ioc (1 : ℝ) (3 / 2) := ⟨by linarith [hA'.2], by linarith [hA'.1]⟩
    simp only [hA, h1', h2', h3', ↓reduceIte]
    norm_num
  · by_cases hB : x ∈ Ioc (1 / 2 : ℝ) 1
    · have hB' : x ∈ Ioo (1 / 2 : ℝ) 1 := ⟨hB.1, lt_of_le_of_ne hB.2 hx1⟩
      have h1' : 3 / 2 - x ∉ Icc (0 : ℝ) (1 / 2) := fun h ↦ by linarith [hB'.2, h.2]
      have h2' : 3 / 2 - x ∈ Ioc (1 / 2 : ℝ) 1 := ⟨by linarith [hB'.2], by linarith [hB'.1]⟩
      simp only [hA, hB, h1', h2', ↓reduceIte]
    · by_cases hC : x ∈ Ioc (1 : ℝ) (3 / 2)
      · have hC' : x ∈ Ioo (1 : ℝ) (3 / 2) := ⟨hC.1, lt_of_le_of_ne hC.2 hx32⟩
        have h1' : 3 / 2 - x ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hC'.2], by linarith [hC'.1]⟩
        simp only [hA, hB, hC, h1', ↓reduceIte]
        norm_num
      · have hout : x < 0 ∨ 3 / 2 < x := by
          by_contra h
          push Not at h
          by_cases h1 : x ≤ 1 / 2
          · exact hA ⟨h.1, h1⟩
          · by_cases h2 : x ≤ 1
            · exact hB ⟨not_le.mp h1, h2⟩
            · exact hC ⟨not_le.mp h2, h.2⟩
        have h1' : 3 / 2 - x ∉ Icc (0 : ℝ) (1 / 2) := fun h ↦ by
          rcases hout with hlt | hgt <;> linarith [h.1, h.2]
        have h2' : 3 / 2 - x ∉ Ioc (1 / 2 : ℝ) 1 := fun h ↦ by
          rcases hout with hlt | hgt <;> linarith [h.1, h.2]
        have h3' : 3 / 2 - x ∉ Ioc (1 : ℝ) (3 / 2) := fun h ↦ by
          rcases hout with hlt | hgt <;> linarith [h.1, h.2]
        simp only [hA, hB, hC, h1', h2', h3', ↓reduceIte]

end Papers.arxiv_2207_14152
