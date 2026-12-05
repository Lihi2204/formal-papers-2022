module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkan Andreasson, Markus Kunze, "Static
   Solutions to the Spherically Symmetric Einstein–Vlasov System: A Particle Number–Casimir
   Approach", arXiv:2202.01835, https://arxiv.org/abs/2202.01835, DOI:
   https://doi.org/10.1137/22m1522887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2202_01835.VariationalProblem

import PaperLib.MeasureTheory.Integral.SphereSlice
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Spherical Phase-Space Coordinates, Macroscopic Moments, and Einstein Metric Calculus

This module develops the measure-theoretic and differential-geometric bridge between
six-dimensional Euclidean phase space `\mathbb{R}^3_x \times \mathbb{R}^3_v` and spherically
symmetric `(r, w, \beta)` coordinates (`\beta = \ell^2`), the radial energy-weight reduction on
`phaseFiberMeasure`, the macroscopic energy-momentum tensor components (`\rho`, `p`, `p_T`, `j`),
and the integrated Einstein--Schwarzschild metric-mass-pressure calculus from Håkan Andréasson and
Markus Kunze, *Static solutions to the spherically symmetric Einstein-Vlasov system: a
particle-number-Casimir approach* (arXiv:2202.01835).

## Main declarations

- **Phase-fiber radial reduction**: `lintegral_comp_particleWeight`,
  `map_particleWeight_phaseFiberMeasure`, `integrable_comp_particleWeight_iff`,
  `integral_comp_particleWeight`, `polytropicPsi_eq_radial_integral`.
- **3D phase-space coordinates**: `radialMomentum`, `angMomentumSq`,
  `map_radialMomentum_angMomentumSq`, `integral_radialMomentum_angMomentumSq`,
  `integral_norm_fin_three`, `map_phaseSpace_coords`, `integral_phaseSpace_coords`,
  `integral_phaseSpace_coords_ell`.
- **Macroscopic moments**: `energyDensity`, `radialPressure`, `tangentialPressure`,
  `currentDensity`, `energyDensity3D`, `radialPressure3D`, `tangentialPressure3D`,
  `currentDensity3D`, `energyDensity_eq_iff_functionalF_eq_zero`,
  `currentDensity_eq_zero_of_even_fst`,
  `radialPressure_add_two_tangentialPressure_le_energyDensity`.
- **Einstein metric calculus**: `massFunction`, `compactnessRatio`, `metricLambda`, `metricMu`,
  `einsteinField1_derivWithin_Ici`, `einsteinField1_deriv`, `einsteinField2_derivWithin_Ici`,
  `einsteinField2_deriv`, `hasDerivAt_exp_metricMu`, `metricMu_eq_schwarzschild_of_ge`,
  `exp_metricMu_eq_sqrt_of_ge`.

## Source correspondence

- Section 2 (, , , , ,
  , , , , , lines 226--301):
  phase-space coordinate transformations, macroscopic moments, and integrated Einstein equations.
- Section 3 (, lines 330--345) and Section 5 (, lines 1520--1577):
  radial `particleWeight` reduction and `polytropicPsi_eq_radial_integral`.
- Section 4 (, Remark 4.4(c), line 1217): nonnegativity and `p + 2 p_T \le \rho`.
- Section 5 (, , , ,
  , lines 1329--1375, 1669--1675) and Section 6 (, lines 1720--1764):
  `energyDensity_variationalChi`, `polytropicPsi_eq_radialPressure_chiStar`, `hasDerivAt_metricMu`,
  `hasDerivAt_exp_metricMu`, `metricMu_eq_schwarzschild_of_ge`, `exp_metricMu_eq_sqrt_of_ge`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2202_01835

private lemma measure_map_eq_of_lintegral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : Measurable f)
    (h : ∀ g : β → ℝ≥0∞, Measurable g → ∫⁻ x, g (f x) ∂μ = ∫⁻ y, g y ∂ν) : μ.map f = ν := by
  ext S hS
  rw [Measure.map_apply hf hS, ← lintegral_indicator_one (hf hS), ← lintegral_indicator_one hS,
    ← h (S.indicator 1) (measurable_one.indicator hS)]
  exact lintegral_congr fun x ↦ by by_cases hx : f x ∈ S <;> simp [hx]
private lemma integrable_comp_of_map_eq_smul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} {c : ℝ} (hf : Measurable f) (hc : 0 < c)
    (hmap : μ.map f = ENNReal.ofReal c • ν) {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    Integrable (fun x ↦ g (f x)) μ ↔ Integrable g ν := by
  have hg_map : AEStronglyMeasurable g (μ.map f) := hmap ▸ hg.smul_measure _
  change Integrable (g ∘ f) μ ↔ _; rw [← integrable_map_measure hg_map hf.aemeasurable, hmap,
    integrable_smul_measure (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top]
private lemma integral_comp_of_map_eq_smul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} {c : ℝ} (hf : Measurable f) (hc : 0 ≤ c)
    (hmap : μ.map f = ENNReal.ofReal c • ν) {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = c * ∫ y, g y ∂ν := by
  have hg_map : AEStronglyMeasurable g (μ.map f) := hmap ▸ hg.smul_measure _
  rw [← integral_map hf.aemeasurable hg_map, hmap, integral_smul_measure,
    ENNReal.toReal_ofReal hc, smul_eq_mul]

/-! ### Part 1: Phase-fiber radial reduction -/

section PhaseFiberRadialReduction
private lemma measurable_sqrt_one_add_sq : Measurable (fun ξ : ℝ ↦ Real.sqrt (1 + ξ ^ 2)) :=
  (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))).measurable
private lemma measurable_xiDensity (r : ℝ) :
    Measurable (fun ξ : ℝ ↦ ENNReal.ofReal (4 * r ^ 2 * ξ ^ 2)) :=
  (measurable_const.mul (measurable_id.pow_const 2)).ennreal_ofReal
private lemma setLIntegral_beta_eq_Ioi_sqrt {r : ℝ} (hr : 0 < r) (w : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ β in Set.Ioi (0 : ℝ), f (Real.sqrt (1 + w ^ 2 + β / r ^ 2)) =
      ∫⁻ u in Set.Ioi (Real.sqrt (1 + w ^ 2)), ENNReal.ofReal (2 * r ^ 2 * u) * f u := by
  let ψ : ℝ → ℝ := fun u ↦ r ^ 2 * (u ^ 2 - 1 - w ^ 2)
  let s : Set ℝ := Set.Ioi (Real.sqrt (1 + w ^ 2))
  have hs_pos : ∀ u ∈ s, 0 < u := fun u hu ↦
    (Real.sqrt_pos.2 (by positivity : 0 < 1 + w ^ 2)).trans hu
  have himg : ψ '' s = Set.Ioi (0 : ℝ) := by
    ext β; simp only [Set.mem_image, Set.mem_Ioi, s, ψ]; refine ⟨?_, fun hβ ↦ ?_⟩
    · rintro ⟨u, hu, rfl⟩
      exact mul_pos (sq_pos_of_pos hr) (by linarith [(Real.sqrt_lt' (hs_pos u hu)).1 hu])
    · refine ⟨Real.sqrt (1 + w ^ 2 + β / r ^ 2), Real.sqrt_lt_sqrt (by positivity)
        (lt_add_of_pos_right _ (div_pos hβ (sq_pos_of_pos hr))), ?_⟩
      rw [Real.sq_sqrt (by positivity)]; field_simp [hr.ne']; ring
  have hinj : InjOn ψ s := fun u₁ hu₁ u₂ hu₂ hEq ↦ by
    have := mul_left_cancel₀ (pow_ne_zero 2 hr.ne') hEq; nlinarith [hs_pos u₁ hu₁, hs_pos u₂ hu₂]
  have hderiv : ∀ u ∈ s, HasDerivWithinAt ψ (2 * r ^ 2 * u) s u := fun u _ ↦
    (((((hasDerivAt_pow 2 u).sub_const 1).sub_const (w ^ 2)).const_mul (r ^ 2)).congr_deriv
      (by ring)).hasDerivWithinAt
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu_pos : 0 < u := hs_pos u hu
  have hpsi : 1 + w ^ 2 + ψ u / r ^ 2 = u ^ 2 := by dsimp only [ψ]; field_simp [hr.ne']; ring
  rw [abs_of_pos (by positivity : 0 < 2 * r ^ 2 * u), hpsi, Real.sqrt_sq hu_pos.le]
private lemma lintegral_w_slice_sqrt (r : ℝ) (hr : 0 < r) (u : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ w : ℝ, (Set.Ioi (Real.sqrt (1 + w ^ 2))).indicator
        (fun x ↦ ENNReal.ofReal (2 * r ^ 2 * x) * f x) u) = (Set.Ioi (1 : ℝ)).indicator
        (fun u ↦ ENNReal.ofReal (4 * r ^ 2 * u * Real.sqrt (u ^ 2 - 1)) * f u) u := by
  rcases le_or_gt u 1 with hu | hu
  · rw [Set.indicator_of_notMem (not_lt.2 hu)]
    exact lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun w ↦ Set.indicator_of_notMem
      (not_lt.2 (hu.trans (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg w])))) _)
  · rw [Set.indicator_of_mem hu]; have hu_pos : 0 < u := zero_lt_one.trans hu
    have hu2 : 0 < u ^ 2 - 1 := sub_pos.2 (one_lt_pow₀ hu two_ne_zero)
    set a : ℝ := Real.sqrt (u ^ 2 - 1); have ha_pos : 0 < a := Real.sqrt_pos.2 hu2
    have hiff_mem : ∀ w : ℝ, u ∈ Set.Ioi (Real.sqrt (1 + w ^ 2)) ↔ w ∈ Set.Ioo (-a) a := fun w ↦ by
      rw [Set.mem_Ioi, Set.mem_Ioo, Real.sqrt_lt' hu_pos, ← abs_lt]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg w) (by linarith)
      · have hw2 := (Real.sqrt_lt' ha_pos).1 (Real.sqrt_sq_eq_abs w ▸ h)
        rw [Real.sq_sqrt hu2.le] at hw2; linarith
    have hind : (fun w : ℝ ↦ (Set.Ioi (Real.sqrt (1 + w ^ 2))).indicator
          (fun x ↦ ENNReal.ofReal (2 * r ^ 2 * x) * f x) u) =
        (Set.Ioo (-a) a).indicator (fun _ ↦ ENNReal.ofReal (2 * r ^ 2 * u) * f u) := by
      ext w; by_cases hw : w ∈ Set.Ioo (-a) a
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem ((hiff_mem w).2 hw)]
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (mt (hiff_mem w).1 hw)]
    rw [hind, lintegral_indicator measurableSet_Ioo, lintegral_const, Measure.restrict_apply_univ,
      Real.volume_Ioo, show a - -a = 2 * a by ring, mul_right_comm,
      ← ENNReal.ofReal_mul (by positivity),
      show (2 * r ^ 2 * u) * (2 * a) = 4 * r ^ 2 * u * a by ring]
private lemma lintegral_Ioi_one_eq_lintegral_Ioi_zero {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ≥0∞) :
    ∫⁻ u in Set.Ioi (1 : ℝ), ENNReal.ofReal (4 * r ^ 2 * u * Real.sqrt (u ^ 2 - 1)) * g u =
      ∫⁻ ξ in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (4 * r ^ 2 * ξ ^ 2) * g (Real.sqrt (1 + ξ ^ 2)) := by
  have himg : (fun ξ : ℝ ↦ Real.sqrt (1 + ξ ^ 2)) '' Set.Ioi (0 : ℝ) = Set.Ioi (1 : ℝ) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi]; refine ⟨?_, fun hu ↦ ?_⟩
    · rintro ⟨ξ, hξ, rfl⟩; exact (Real.lt_sqrt zero_le_one).2 (by nlinarith)
    · have hu2 : 0 < u ^ 2 - 1 := sub_pos.2 (one_lt_pow₀ hu two_ne_zero)
      refine ⟨Real.sqrt (u ^ 2 - 1), Real.sqrt_pos.2 hu2, ?_⟩
      rw [Real.sq_sqrt hu2.le, add_sub_cancel, Real.sqrt_sq (zero_lt_one.trans hu).le]
  have hinj : InjOn (fun ξ : ℝ ↦ Real.sqrt (1 + ξ ^ 2)) (Set.Ioi (0 : ℝ)) :=
    fun ξ₁ (hξ₁ : 0 < ξ₁) ξ₂ (hξ₂ : 0 < ξ₂) hEq ↦ by
      have hsq := congrArg (· ^ 2) hEq
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq; nlinarith
  have hderiv : ∀ ξ ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2)) (ξ / Real.sqrt (1 + ξ ^ 2))
        (Set.Ioi 0) ξ := fun ξ _ ↦ by
    have hpos : (0 : ℝ) < 1 + ξ ^ 2 := by positivity
    have hpoly : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * ξ) ξ := by
      simpa only [zero_add] using ((hasDerivAt_pow 2 ξ).congr_deriv (by ring)).const_add 1
    exact ((hpoly.sqrt hpos.ne').congr_deriv
      (by field_simp [(Real.sqrt_pos.2 hpos).ne'])).hasDerivWithinAt
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ξ (hξ : 0 < ξ) ↦ ?_
  have hrt_pos : 0 < Real.sqrt (1 + ξ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hsub : Real.sqrt (Real.sqrt (1 + ξ ^ 2) ^ 2 - 1) = ξ := by
    rw [Real.sq_sqrt (by positivity), add_sub_cancel_left, Real.sqrt_sq hξ.le]
  rw [abs_of_pos (div_pos hξ hrt_pos), hsub, ← mul_assoc,
    ← ENNReal.ofReal_mul (div_nonneg hξ.le hrt_pos.le)]; congr 2; field_simp [hrt_pos.ne']

/-- Lower Lebesgue integral reduction of radial functions of `particleWeight r` (`r > 0`) on
`phaseFiberMeasure` to `(0, \infty)`. -/
theorem lintegral_comp_particleWeight {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f (particleWeight r p) ∂phaseFiberMeasure = ENNReal.ofReal (4 * r ^ 2) *
        ∫⁻ ξ in Set.Ioi (0 : ℝ), ENNReal.ofReal (ξ ^ 2) * f (Real.sqrt (1 + ξ ^ 2)) := by
  rw [phaseFiberMeasure_def, lintegral_prod (fun p ↦ f (particleWeight r p))
    (hf.comp (continuous_particleWeight r).measurable).aemeasurable]
  have hinner : ∀ w : ℝ, (∫⁻ β in Set.Ici (0 : ℝ), f (particleWeight r (w, β))) =
      ∫⁻ u : ℝ, (Set.Ioi (Real.sqrt (1 + w ^ 2))).indicator
        (fun x ↦ ENNReal.ofReal (2 * r ^ 2 * x) * f x) u := fun w ↦ by
    rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]; simp_rw [particleWeight_def]
    rw [setLIntegral_beta_eq_Ioi_sqrt hr w f, lintegral_indicator measurableSet_Ioi]
  simp_rw [hinner]
  have hm_ind : Measurable (fun q : ℝ × ℝ ↦ (Set.Ioi (Real.sqrt (1 + q.1 ^ 2))).indicator
      (fun x ↦ ENNReal.ofReal (2 * r ^ 2 * x) * f x) q.2) := by
    have hset : MeasurableSet {q : ℝ × ℝ | Real.sqrt (1 + q.1 ^ 2) < q.2} :=
      isOpen_lt (Real.continuous_sqrt.comp (continuous_const.add (continuous_fst.pow 2)))
        continuous_snd |>.measurableSet
    have heq : (fun q : ℝ × ℝ ↦ (Set.Ioi (Real.sqrt (1 + q.1 ^ 2))).indicator
          (fun x ↦ ENNReal.ofReal (2 * r ^ 2 * x) * f x) q.2) =
        {q : ℝ × ℝ | Real.sqrt (1 + q.1 ^ 2) < q.2}.indicator
          (fun q ↦ ENNReal.ofReal (2 * r ^ 2 * q.2) * f q.2) := by
      ext ⟨w, u⟩; by_cases h : u ∈ Set.Ioi (Real.sqrt (1 + w ^ 2))
      · have hq : (w, u) ∈ {q : ℝ × ℝ | Real.sqrt (1 + q.1 ^ 2) < q.2} := h
        rw [Set.indicator_of_mem h, Set.indicator_of_mem hq]
      · have hq : (w, u) ∉ {q : ℝ × ℝ | Real.sqrt (1 + q.1 ^ 2) < q.2} := h
        rw [Set.indicator_of_notMem h, Set.indicator_of_notMem hq]
    rw [heq]; exact (((measurable_const.mul measurable_snd).ennreal_ofReal).mul
      (hf.comp measurable_snd)).indicator hset
  rw [lintegral_lintegral_swap hm_ind.aemeasurable,
    lintegral_congr fun u ↦ lintegral_w_slice_sqrt r hr u f]
  have hm_xi : Measurable (fun ξ : ℝ ↦ ENNReal.ofReal (ξ ^ 2) * f (Real.sqrt (1 + ξ ^ 2))) :=
    (measurable_id.pow_const 2).ennreal_ofReal.mul (hf.comp measurable_sqrt_one_add_sq)
  rw [lintegral_indicator measurableSet_Ioi, lintegral_Ioi_one_eq_lintegral_Ioi_zero hr f,
    ← lintegral_const_mul (ENNReal.ofReal (4 * r ^ 2)) hm_xi]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
/-- Pushforward of `phaseFiberMeasure` along `particleWeight r` (`r > 0`) on `(1, \infty)`. -/
theorem map_particleWeight_phaseFiberMeasure {r : ℝ} (hr : 0 < r) :
    phaseFiberMeasure.map (particleWeight r) = (volume.restrict (Set.Ioi (1 : ℝ))).withDensity
        (fun u ↦ ENNReal.ofReal (4 * r ^ 2 * u * Real.sqrt (u ^ 2 - 1))) := by
  refine measure_map_eq_of_lintegral (continuous_particleWeight r).measurable fun g hg ↦ ?_
  have hm_dens :
      Measurable (fun u : ℝ ↦ ENNReal.ofReal (4 * r ^ 2 * u * Real.sqrt (u ^ 2 - 1))) :=
    ((measurable_const.mul measurable_id).mul (Real.continuous_sqrt.comp
      ((continuous_pow 2).sub continuous_const)).measurable).ennreal_ofReal
  have hm_xi : Measurable (fun ξ : ℝ ↦ ENNReal.ofReal (ξ ^ 2) * g (Real.sqrt (1 + ξ ^ 2))) :=
    (measurable_id.pow_const 2).ennreal_ofReal.mul (hg.comp measurable_sqrt_one_add_sq)
  rw [lintegral_withDensity_eq_lintegral_mul _ hm_dens hg, lintegral_comp_particleWeight hr hg,
    ← lintegral_const_mul (ENNReal.ofReal (4 * r ^ 2)) hm_xi]
  dsimp only [Pi.mul_apply]; rw [lintegral_Ioi_one_eq_lintegral_Ioi_zero hr g]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
private lemma map_xi_measure_eq_map_particleWeight {r : ℝ} (hr : 0 < r) :
    ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun ξ ↦ ENNReal.ofReal (4 * r ^ 2 * ξ ^ 2))).map (fun ξ ↦ Real.sqrt (1 + ξ ^ 2)) =
      phaseFiberMeasure.map (particleWeight r) := by
  have hm_d1 : Measurable (fun u : ℝ ↦ ENNReal.ofReal (4 * r ^ 2 * u * Real.sqrt (u ^ 2 - 1))) :=
    ((measurable_const.mul measurable_id).mul (Real.continuous_sqrt.comp
      ((continuous_pow 2).sub continuous_const)).measurable).ennreal_ofReal
  rw [map_particleWeight_phaseFiberMeasure hr]
  refine measure_map_eq_of_lintegral measurable_sqrt_one_add_sq fun g hg ↦ ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_xiDensity r)
    (g := fun x ↦ g (Real.sqrt (1 + x ^ 2))) (hg.comp measurable_sqrt_one_add_sq),
    lintegral_withDensity_eq_lintegral_mul _ hm_d1 hg]
  dsimp only [Pi.mul_apply]; exact (lintegral_Ioi_one_eq_lintegral_Ioi_zero hr g).symm
private lemma aestronglyMeasurable_map_particleWeight {r : ℝ} (hr : 0 < r) {k : ℝ → ℝ}
    (hk : AEStronglyMeasurable k (volume.restrict (Set.Ioi 1))) :
    AEStronglyMeasurable k (phaseFiberMeasure.map (particleWeight r)) ∧
      AEStronglyMeasurable k (((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun ξ ↦ ENNReal.ofReal (4 * r ^ 2 * ξ ^ 2))).map (fun ξ ↦ Real.sqrt (1 + ξ ^ 2))) := by
  have hk_map : AEStronglyMeasurable k (phaseFiberMeasure.map (particleWeight r)) := by
    rw [map_particleWeight_phaseFiberMeasure hr]
    exact hk.mono_ac (withDensity_absolutelyContinuous _ _)
  exact ⟨hk_map, by rwa [map_xi_measure_eq_map_particleWeight hr]⟩

/-- Integrability equivalence for radial functions of `particleWeight r` (`r > 0`) measurable on
`(1, \infty)`. -/
theorem integrable_comp_particleWeight_iff {r : ℝ} (hr : 0 < r) {k : ℝ → ℝ}
    (hk : AEStronglyMeasurable k (volume.restrict (Set.Ioi 1))) :
    Integrable (fun p ↦ k (particleWeight r p)) phaseFiberMeasure ↔
      IntegrableOn (fun ξ ↦ ξ ^ 2 * k (Real.sqrt (1 + ξ ^ 2))) (Set.Ioi 0) volume := by
  obtain ⟨hk_map, hk_xi⟩ := aestronglyMeasurable_map_particleWeight hr hk
  change Integrable (k ∘ particleWeight r) phaseFiberMeasure ↔ _
  rw [← integrable_map_measure hk_map (continuous_particleWeight r).measurable.aemeasurable,
    ← map_xi_measure_eq_map_particleWeight hr,
    integrable_map_measure hk_xi measurable_sqrt_one_add_sq.aemeasurable, Function.comp_def,
    integrable_withDensity_iff_integrable_smul' (measurable_xiDensity r)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : Integrable (fun ξ : ℝ ↦ (ENNReal.ofReal (4 * r ^ 2 * ξ ^ 2)).toReal •
        k (Real.sqrt (1 + ξ ^ 2))) (volume.restrict (Set.Ioi 0)) ↔
      Integrable (fun ξ ↦ (4 * r ^ 2) * (ξ ^ 2 * k (Real.sqrt (1 + ξ ^ 2))))
        (volume.restrict (Set.Ioi 0)) := integrable_congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ _
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_assoc])
  rw [hcongr, IntegrableOn, integrable_const_mul_iff (by positivity : (4 * r ^ 2) ≠ 0).isUnit]
/-- Bochner integral reduction for radial functions of `particleWeight r` (`r > 0`) measurable on
`(1, \infty)`. -/
theorem integral_comp_particleWeight {r : ℝ} (hr : 0 < r) {k : ℝ → ℝ}
    (hk : AEStronglyMeasurable k (volume.restrict (Set.Ioi 1))) :
    ∫ p, k (particleWeight r p) ∂phaseFiberMeasure =
      4 * r ^ 2 * ∫ ξ in Set.Ioi (0 : ℝ), ξ ^ 2 * k (Real.sqrt (1 + ξ ^ 2)) := by
  obtain ⟨hk_map, hk_xi⟩ := aestronglyMeasurable_map_particleWeight hr hk
  rw [← integral_map (continuous_particleWeight r).measurable.aemeasurable hk_map,
    ← map_xi_measure_eq_map_particleWeight hr,
    integral_map measurable_sqrt_one_add_sq.aemeasurable hk_xi,
    integral_withDensity_eq_integral_toReal_smul (measurable_xiDensity r)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_assoc]
/-- One-dimensional `ξ`-integral representation of `\Psi(\varepsilon, r)` (`\sigma > -1`,
`r > 0`). -/
theorem polytropicPsi_eq_radial_integral {σ : ℝ} (hσ : -1 < σ) (α ε : ℝ) {r : ℝ} (hr : 0 < r) :
    polytropicPsi σ α ε r = (4 * r ^ 2 / (σ + 1)) *
        ∫ ξ in Set.Ioi (0 : ℝ), ξ ^ 2 * max (α - ε * Real.sqrt (1 + ξ ^ 2)) 0 ^ (σ + 1) := by
  have hcont : Continuous (fun u : ℝ ↦ polytropicPrimitive σ (α - ε * u)) := by
    have heq : (fun u : ℝ ↦ polytropicPrimitive σ (α - ε * u)) =
        fun u ↦ (1 / (σ + 1)) * polytropicPhi (σ + 1) (α - ε * u) :=
      funext fun u ↦ by rw [polytropicPrimitive_def, polytropicPhi_def]
    rw [heq]; exact continuous_const.mul ((continuous_polytropicPhi (by linarith)).comp
      (continuous_const.sub (continuous_const.mul continuous_id)))
  rw [polytropicPsi_def, integral_comp_particleWeight hr hcont.aestronglyMeasurable]
  have hpull : (∫ ξ in Set.Ioi (0 : ℝ),
        ξ ^ 2 * polytropicPrimitive σ (α - ε * Real.sqrt (1 + ξ ^ 2))) = (1 / (σ + 1)) *
        ∫ ξ in Set.Ioi (0 : ℝ), ξ ^ 2 * max (α - ε * Real.sqrt (1 + ξ ^ 2)) 0 ^ (σ + 1) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_
    rw [polytropicPrimitive_def]; ring
  rw [hpull]; ring
end PhaseFiberRadialReduction

/-! ### Part 2: 3D Euclidean phase space and `(r, w, \beta = \ell^2)` coordinates -/

section PhaseSpaceCoordinates
/-- Radial momentum coordinate `w = (x \cdot v) / \|x\|` on 3D Euclidean phase space, explicitly
guarded to equal `0` at `x = 0`. -/
noncomputable def radialMomentum (x v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if ‖x‖ = 0 then 0 else inner ℝ x v / ‖x‖
theorem radialMomentum_def (x v : EuclideanSpace ℝ (Fin 3)) :
    radialMomentum x v = if ‖x‖ = 0 then 0 else inner ℝ x v / ‖x‖ := (rfl)
theorem radialMomentum_eq_div (x v : EuclideanSpace ℝ (Fin 3)) :
    radialMomentum x v = inner ℝ x v / ‖x‖ := by
  rw [radialMomentum_def]; split_ifs with hx <;> simp [hx]
@[simp, grind =] theorem radialMomentum_zero_left (v : EuclideanSpace ℝ (Fin 3)) :
    radialMomentum 0 v = 0 := by simp [radialMomentum_def]
@[simp, grind =] theorem radialMomentum_zero_right (x : EuclideanSpace ℝ (Fin 3)) :
    radialMomentum x 0 = 0 := by simp [radialMomentum_eq_div]
@[simp, grind =] theorem radialMomentum_neg_right (x v : EuclideanSpace ℝ (Fin 3)) :
    radialMomentum x (-v) = -radialMomentum x v := by
  rw [radialMomentum_eq_div, radialMomentum_eq_div, inner_neg_right, neg_div]
@[simp, grind =] theorem radialMomentum_neg_left (x v : EuclideanSpace ℝ (Fin 3)) :
    radialMomentum (-x) v = -radialMomentum x v := by
  rw [radialMomentum_eq_div, radialMomentum_eq_div, inner_neg_left, norm_neg, neg_div]
theorem radialMomentum_smul_right (x : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : radialMomentum x (c • v) = c * radialMomentum x v := by
  rw [radialMomentum_eq_div, radialMomentum_eq_div, real_inner_smul_right, mul_div_assoc]
theorem radialMomentum_smul_left_of_pos {c : ℝ} (hc : 0 < c) (x v : EuclideanSpace ℝ (Fin 3)) :
    radialMomentum (c • x) v = radialMomentum x v := by
  rw [radialMomentum_eq_div, radialMomentum_eq_div, real_inner_smul_left, norm_smul,
    Real.norm_of_nonneg hc.le, mul_div_mul_left _ _ hc.ne']
/-- Squared angular momentum `\beta = \ell^2 = \|x\|^2 \|v\|^2 - (x \cdot v)^2` on 3D phase
space. -/
noncomputable def angMomentumSq (x v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖x‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ x v) ^ 2
theorem angMomentumSq_def (x v : EuclideanSpace ℝ (Fin 3)) :
    angMomentumSq x v = ‖x‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ x v) ^ 2 := (rfl)
@[simp, grind =] theorem angMomentumSq_zero_left (v : EuclideanSpace ℝ (Fin 3)) :
    angMomentumSq 0 v = 0 := by simp [angMomentumSq_def]
@[simp, grind =] theorem angMomentumSq_zero_right (x : EuclideanSpace ℝ (Fin 3)) :
    angMomentumSq x 0 = 0 := by simp [angMomentumSq_def]
@[simp, grind =] theorem angMomentumSq_neg_right (x v : EuclideanSpace ℝ (Fin 3)) :
    angMomentumSq x (-v) = angMomentumSq x v := by simp [angMomentumSq_def]
@[simp, grind =] theorem angMomentumSq_neg_left (x v : EuclideanSpace ℝ (Fin 3)) :
    angMomentumSq (-x) v = angMomentumSq x v := by simp [angMomentumSq_def]
@[simp, grind =] theorem angMomentumSq_self (x : EuclideanSpace ℝ (Fin 3)) :
    angMomentumSq x x = 0 := by rw [angMomentumSq_def, real_inner_self_eq_norm_sq]; ring
/-- By the Cauchy--Schwarz inequality, `angMomentumSq x v` is nonnegative everywhere. -/
theorem angMomentumSq_nonneg (x v : EuclideanSpace ℝ (Fin 3)) : 0 ≤ angMomentumSq x v := by
  have hsq : (inner ℝ x v) ^ 2 ≤ (‖x‖ * ‖v‖) ^ 2 := by
    rw [← sq_abs (inner ℝ x v)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x v) 2
  rw [angMomentumSq_def, ← mul_pow]; linarith
/-- Orthogonal decomposition `w^2 + \beta / \|x\|^2 = \|v\|^2` (`x \ne 0`). -/
theorem radialMomentum_sq_add_angMomentumSq_div {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (v : EuclideanSpace ℝ (Fin 3)) :
    radialMomentum x v ^ 2 + angMomentumSq x v / ‖x‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [radialMomentum_eq_div, angMomentumSq_def]; field_simp [norm_ne_zero_iff.2 hx]; ring
/-- At `x \ne 0`, the reduced fiber energy weight coincides with `\sqrt{1 + \|v\|^2}`. -/
theorem particleWeight_norm_eq {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (v : EuclideanSpace ℝ (Fin 3)) :
    particleWeight ‖x‖ (radialMomentum x v, angMomentumSq x v) = Real.sqrt (1 + ‖v‖ ^ 2) := by
  rw [particleWeight_def, add_assoc, radialMomentum_sq_add_angMomentumSq_div hx]
/-- Simultaneous `O(3)` orthogonal invariance of `radialMomentum`. -/
@[simp, grind =] theorem radialMomentum_linearIsometryEquiv
    (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (x v : EuclideanSpace ℝ (Fin 3)) : radialMomentum (U x) (U v) = radialMomentum x v := by
  rw [radialMomentum_eq_div, radialMomentum_eq_div, U.inner_map_map, U.norm_map]
/-- Simultaneous `O(3)` orthogonal invariance of `angMomentumSq`. -/
@[simp, grind =] theorem angMomentumSq_linearIsometryEquiv
    (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (x v : EuclideanSpace ℝ (Fin 3)) : angMomentumSq (U x) (U v) = angMomentumSq x v := by
  rw [angMomentumSq_def, angMomentumSq_def, U.inner_map_map, U.norm_map, U.norm_map]
/-- For fixed `x`, `radialMomentum x` is continuous on `\mathbb{R}^3`. -/
theorem continuous_radialMomentum_right (x : EuclideanSpace ℝ (Fin 3)) :
    Continuous (radialMomentum x) := by
  rw [funext (radialMomentum_eq_div x)]; exact (continuous_const.inner continuous_id).div_const ‖x‖
/-- Joint Borel measurability of `radialMomentum` on 6D phase space. -/
theorem measurable_radialMomentum :
    Measurable (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      radialMomentum z.1 z.2) := by
  have heq : (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      radialMomentum z.1 z.2) = fun z ↦ inner ℝ z.1 z.2 / ‖z.1‖ :=
    funext fun z ↦ radialMomentum_eq_div z.1 z.2
  rw [heq]; exact
    (continuous_fst.inner continuous_snd).measurable.div continuous_fst.norm.measurable
/-- Joint continuity of `angMomentumSq` on 6D phase space. -/
theorem continuous_angMomentumSq :
    Continuous (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      angMomentumSq z.1 z.2) := by
  have heq : (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      angMomentumSq z.1 z.2) = fun z ↦ ‖z.1‖ ^ 2 * ‖z.2‖ ^ 2 - (inner ℝ z.1 z.2) ^ 2 :=
    funext fun z ↦ angMomentumSq_def z.1 z.2
  rw [heq]; exact ((continuous_fst.norm.pow 2).mul (continuous_snd.norm.pow 2)).sub
    ((continuous_fst.inner continuous_snd).pow 2)
/-- Joint Borel measurability of `angMomentumSq` on 6D phase space. -/
theorem measurable_angMomentumSq :
    Measurable (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      angMomentumSq z.1 z.2) := continuous_angMomentumSq.measurable
private lemma measurable_fiberCoords (x : EuclideanSpace ℝ (Fin 3)) :
    Measurable (fun v : EuclideanSpace ℝ (Fin 3) ↦ (radialMomentum x v, angMomentumSq x v)) :=
  (continuous_radialMomentum_right x).measurable.prodMk
    (continuous_angMomentumSq.comp (continuous_const.prodMk continuous_id)).measurable
private lemma measurable_phaseSpaceCoords :
    Measurable (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      (‖z.1‖, (radialMomentum z.1 z.2, angMomentumSq z.1 z.2))) :=
  continuous_fst.norm.measurable.prodMk (measurable_radialMomentum.prodMk measurable_angMomentumSq)
private noncomputable def stdAxis3 : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single (Fin.last 2) 1
private lemma norm_stdAxis3 : ‖stdAxis3‖ = 1 := by simp [stdAxis3, PiLp.norm_single]
private lemma exists_linearIsometryEquiv_norm_smul_stdAxis3 (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3), U (‖x‖ • stdAxis3) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨LinearIsometryEquiv.refl ℝ _, by simp⟩
  · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx; set u₀ : EuclideanSpace ℝ (Fin 3) := ‖x‖⁻¹ • x
    have hu₀ : ‖u₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg x)), inv_mul_cancel₀ hnx]
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := ℝ ∙ stdAxis3
    let L_lin : S →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      ((innerSL ℝ stdAxis3).toLinearMap.comp S.subtype).smulRight u₀
    have hL_norm : ∀ s : S, ‖L_lin s‖ = ‖s‖ := fun s ↦ by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 s.2
      have hsub : (s : EuclideanSpace ℝ (Fin 3)) = c • stdAxis3 := hc.symm
      have hin : inner ℝ stdAxis3 (s : EuclideanSpace ℝ (Fin 3)) = c := by
        rw [hsub, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_stdAxis3, one_pow,
          mul_one]
      calc ‖L_lin s‖ = ‖inner ℝ stdAxis3 (s : EuclideanSpace ℝ (Fin 3)) • u₀‖ := rfl
        _ = ‖c‖ * ‖u₀‖ := by rw [hin, norm_smul]
        _ = ‖c‖ * ‖stdAxis3‖ := by rw [hu₀, norm_stdAxis3]
        _ = ‖(s : EuclideanSpace ℝ (Fin 3))‖ := by rw [← norm_smul, ← hsub]
        _ = ‖s‖ := rfl
    let L : S →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := ⟨L_lin, hL_norm⟩
    refine ⟨L.extend.toLinearIsometryEquiv rfl, ?_⟩
    have hU_axis : (L.extend.toLinearIsometryEquiv rfl) stdAxis3 = u₀ := by
      change L.extend (⟨stdAxis3, Submodule.mem_span_singleton_self stdAxis3⟩ : S) = u₀
      rw [LinearIsometry.extend_apply]; change inner ℝ stdAxis3 stdAxis3 • u₀ = u₀
      rw [real_inner_self_eq_norm_sq, norm_stdAxis3, one_pow, one_smul]
    rw [map_smul, hU_axis, smul_smul, mul_inv_cancel₀ hnx, one_smul]
private lemma coords_at_smul_stdAxis3 {r : ℝ} (hr : 0 < r) (u : EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    let v := (euclideanSpaceSuccEquiv 2).symm (WithLp.toLp 2 (u, w))
    radialMomentum (r • stdAxis3) v = w ∧ angMomentumSq (r • stdAxis3) v = r ^ 2 * ‖u‖ ^ 2 := by
  intro v; have hnorm_axis : ‖r • stdAxis3‖ = r := by
    rw [norm_smul, norm_stdAxis3, mul_one, Real.norm_of_nonneg hr.le]
  have hinner : inner ℝ (r • stdAxis3) v = r * w := by
    rw [real_inner_smul_left, stdAxis3, EuclideanSpace.inner_single_left, map_one, one_mul]
    exact congrArg (r * ·) (euclideanSpaceSuccEquiv_symm_apply_last 2 (WithLp.toLp 2 (u, w)))
  have hnorm_v : ‖v‖ ^ 2 = ‖u‖ ^ 2 + w ^ 2 := by
    dsimp only [v]; rw [(euclideanSpaceSuccEquiv 2).symm.norm_map, WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]
  exact ⟨by rw [radialMomentum_eq_div, hinner, hnorm_axis, mul_div_cancel_left₀ w hr.ne'],
    by rw [angMomentumSq_def, hnorm_axis, hnorm_v, hinner]; ring⟩
private lemma lintegral_fin_two_norm_sq {r : ℝ} (hr : 0 < r) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ u : EuclideanSpace ℝ (Fin 2), h (r ^ 2 * ‖u‖ ^ 2) =
      ENNReal.ofReal (Real.pi / r ^ 2) * ∫⁻ β in Set.Ioi (0 : ℝ), h β := by
  have hm : Measurable (fun u : EuclideanSpace ℝ (Fin 2) ↦ h (r ^ 2 * ‖u‖ ^ 2)) :=
    hh.comp (measurable_const.mul (continuous_norm.pow 2).measurable)
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
    (f := fun u : EuclideanSpace ℝ (Fin 2) ↦ h (r ^ 2 * ‖u‖ ^ 2)) hm, finrank_euclideanSpace_fin]
  have hray : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, (∫⁻ ρ in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (ρ ^ (2 - 1)) * h (r ^ 2 * ‖ρ • (η : EuclideanSpace ℝ (Fin 2))‖ ^ 2)) =
        ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal ρ * h (r ^ 2 * ρ ^ 2) := fun η ↦
    setLIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) ↦ by
      rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, norm_smul, norm_eq_of_mem_sphere η, mul_one,
        Real.norm_of_nonneg hρ.le]
  simp_rw [hray]; rw [lintegral_const, ← ofReal_measureReal (measure_ne_top _ _),
    toSphere_real_univ_fin_two]
  let ψ : ℝ → ℝ := fun ρ ↦ r ^ 2 * ρ ^ 2
  have himg : ψ '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext β; simp only [Set.mem_image, Set.mem_Ioi, ψ]
    exact ⟨fun ⟨ρ, hρ, hEq⟩ ↦ hEq ▸ mul_pos (sq_pos_of_pos hr) (sq_pos_of_pos hρ), fun hβ ↦
      ⟨Real.sqrt β / r, div_pos (Real.sqrt_pos.2 hβ) hr, by
        rw [div_pow, Real.sq_sqrt hβ.le, mul_div_cancel₀ _ (pow_ne_zero 2 hr.ne')]⟩⟩
  have hinj : InjOn ψ (Set.Ioi (0 : ℝ)) := fun ρ₁ (hρ₁ : 0 < ρ₁) ρ₂ (hρ₂ : 0 < ρ₂) hEq ↦ by
    have := mul_left_cancel₀ (pow_ne_zero 2 hr.ne') hEq; nlinarith
  have hderiv : ∀ ρ ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt ψ (2 * r ^ 2 * ρ) (Set.Ioi 0) ρ :=
    fun ρ _ ↦ (((hasDerivAt_pow 2 ρ).const_mul (r ^ 2)).congr_deriv (by ring)).hasDerivWithinAt
  have hm_rho : Measurable (fun ρ : ℝ ↦ ENNReal.ofReal ρ * h (r ^ 2 * ρ ^ 2)) :=
    (measurable_id.ennreal_ofReal).mul (hh.comp (measurable_const.mul (measurable_id.pow_const 2)))
  have hsub : ∫⁻ β in Set.Ioi (0 : ℝ), h β = ENNReal.ofReal (2 * r ^ 2) *
        ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal ρ * h (r ^ 2 * ρ ^ 2) := by
    nth_rw 1 [← himg]; rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj,
      ← lintegral_const_mul (ENNReal.ofReal (2 * r ^ 2)) hm_rho]
    refine setLIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) ↦ ?_
    rw [abs_of_pos (by positivity : 0 < 2 * r ^ 2 * ρ), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
  rw [hsub, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_comm _ (ENNReal.ofReal (2 * Real.pi))]; congr 2; field_simp [hr.ne']

/-- Velocity-fiber lower Lebesgue integral identity (`x \ne 0`). -/
theorem lintegral_radialMomentum_angMomentumSq {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v : EuclideanSpace ℝ (Fin 3), f (radialMomentum x v, angMomentumSq x v) =
      ENNReal.ofReal (Real.pi / ‖x‖ ^ 2) * ∫⁻ p, f p ∂phaseFiberMeasure := by
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_norm_smul_stdAxis3 x
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [← U.measurePreserving.lintegral_comp_emb U.toHomeomorph.measurableEmbedding]
  have hrot : ∀ v, f (radialMomentum x (U v), angMomentumSq x (U v)) =
      f (radialMomentum (‖x‖ • stdAxis3) v, angMomentumSq (‖x‖ • stdAxis3) v) := fun v ↦ by
    have h1 : radialMomentum x (U v) = radialMomentum (‖x‖ • stdAxis3) v := by
      nth_rw 1 [← hU]; exact radialMomentum_linearIsometryEquiv U _ v
    have h2 : angMomentumSq x (U v) = angMomentumSq (‖x‖ • stdAxis3) v := by
      nth_rw 1 [← hU]; exact angMomentumSq_linearIsometryEquiv U _ v
    rw [h1, h2]
  simp_rw [hrot]; rw [← (measurePreserving_euclideanSpaceSuccEquiv_symm 2).lintegral_comp_emb
    (euclideanSpaceSuccEquiv 2).symm.toHomeomorph.measurableEmbedding,
    ← (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin 2)) ℝ).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)).measurableEmbedding]
  have hsplit : ∀ q : EuclideanSpace ℝ (Fin 2) × ℝ,
      f (radialMomentum (‖x‖ • stdAxis3) ((euclideanSpaceSuccEquiv 2).symm (WithLp.toLp 2 q)),
        angMomentumSq (‖x‖ • stdAxis3) ((euclideanSpaceSuccEquiv 2).symm (WithLp.toLp 2 q))) =
        f (q.2, ‖x‖ ^ 2 * ‖q.1‖ ^ 2) := fun ⟨u, w⟩ ↦ by
    obtain ⟨hw, hβ⟩ := coords_at_smul_stdAxis3 hr u w; rw [hw, hβ]
  simp_rw [hsplit]
  have hm_prod :
      Measurable (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ f (q.2, ‖x‖ ^ 2 * ‖q.1‖ ^ 2)) :=
    hf.comp (measurable_snd.prodMk (measurable_const.mul (continuous_fst.norm.pow 2).measurable))
  rw [Measure.volume_eq_prod, lintegral_prod_symm
    (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ f (q.2, ‖x‖ ^ 2 * ‖q.1‖ ^ 2)) hm_prod.aemeasurable]
  have hslice : ∀ w : ℝ, (∫⁻ u : EuclideanSpace ℝ (Fin 2), f (w, ‖x‖ ^ 2 * ‖u‖ ^ 2)) =
      ENNReal.ofReal (Real.pi / ‖x‖ ^ 2) * ∫⁻ β in Set.Ici (0 : ℝ), f (w, β) := fun w ↦ by
    rw [lintegral_fin_two_norm_sq hr (h := fun β ↦ f (w, β))
      (hf.comp (measurable_const.prodMk measurable_id)), Measure.restrict_congr_set Ioi_ae_eq_Ici]
  simp_rw [hslice]; rw [lintegral_const_mul _ hf.lintegral_prod_right', phaseFiberMeasure_def,
    lintegral_prod f hf.aemeasurable]
/-- Pushforward of 3D velocity Lebesgue measure along
`v \mapsto (radialMomentum x v, angMomentumSq x v)` for `x \ne 0`. -/
theorem map_radialMomentum_angMomentumSq {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).map
        (fun v ↦ (radialMomentum x v, angMomentumSq x v)) =
      ENNReal.ofReal (Real.pi / ‖x‖ ^ 2) • phaseFiberMeasure :=
  measure_map_eq_of_lintegral (measurable_fiberCoords x) fun g hg ↦ by
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_radialMomentum_angMomentumSq hx hg]
/-- Velocity-fiber integrability equivalence (`x \ne 0`). -/
theorem integrable_radialMomentum_angMomentumSq_iff {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    {g : ℝ × ℝ → ℝ} (hg : AEStronglyMeasurable g phaseFiberMeasure) :
    Integrable (fun v ↦ g (radialMomentum x v, angMomentumSq x v)) volume ↔
      Integrable g phaseFiberMeasure :=
  integrable_comp_of_map_eq_smul (measurable_fiberCoords x)
    (div_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.2 hx)))
    (map_radialMomentum_angMomentumSq hx) hg
/-- Velocity-fiber Bochner integral transformation (`x \ne 0`). -/
theorem integral_radialMomentum_angMomentumSq {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    {g : ℝ × ℝ → ℝ} (hg : AEStronglyMeasurable g phaseFiberMeasure) :
    ∫ v : EuclideanSpace ℝ (Fin 3), g (radialMomentum x v, angMomentumSq x v) =
      (Real.pi / ‖x‖ ^ 2) * ∫ p, g p ∂phaseFiberMeasure :=
  integral_comp_of_map_eq_smul (measurable_fiberCoords x)
    (div_nonneg Real.pi_pos.le (sq_nonneg ‖x‖)) (map_radialMomentum_angMomentumSq hx) hg

/-- Spatial 3D radial lower Lebesgue integral identity (`dx = 4 \pi r^2\,dr`). -/
theorem lintegral_norm_fin_three {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 3), h ‖x‖ =
      ENNReal.ofReal (4 * Real.pi) * ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * h r := by
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
    (f := fun x : EuclideanSpace ℝ (Fin 3) ↦ h ‖x‖) (hh.comp continuous_norm.measurable),
    finrank_euclideanSpace_fin]
  have hray : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (3 - 1)) * h ‖r • (u : EuclideanSpace ℝ (Fin 3))‖) =
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * h r := fun u ↦
    setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ by
      rw [show (3 - 1 : ℕ) = 2 from rfl, norm_smul, norm_eq_of_mem_sphere u, mul_one,
        Real.norm_of_nonneg hr.le]
  simp_rw [hray]; rw [lintegral_const, ← ofReal_measureReal (measure_ne_top _ _),
    toSphere_real_univ_fin_three, mul_comm]
/-- Spatial 3D radial integrability equivalence on `EuclideanSpace ℝ (Fin 3)`. -/
theorem integrable_norm_fin_three_iff {h : ℝ → ℝ} :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ h ‖x‖) volume ↔
      IntegrableOn (fun r : ℝ ↦ r ^ 2 * h r) (Set.Ioi 0) volume := by
  simpa only [finrank_euclideanSpace_fin, Nat.add_sub_cancel, smul_eq_mul] using
    integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3))) (f := h)
/-- Spatial 3D radial Bochner integral identity
`\int_{\mathbb{R}^3} h(\|x\|)\,dx = 4 \pi \int_0^\infty r^2 h(r)\,dr`. -/
theorem integral_norm_fin_three (h : ℝ → ℝ) : ∫ x : EuclideanSpace ℝ (Fin 3), h ‖x‖ =
      4 * Real.pi * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * h r := by
  have hball := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere_real_apply_univ
  rw [finrank_euclideanSpace_fin, toSphere_real_univ_fin_three] at hball
  have heq := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3))) h
  rw [finrank_euclideanSpace_fin, ← smul_assoc, nsmul_eq_mul, ← hball] at heq
  simpa only [Nat.add_sub_cancel, smul_eq_mul] using heq

/-- Full 6D phase-space lower Lebesgue integral identity (`dx\,dv = 4 \pi^2\,dr\,d\beta\,dw`). -/
theorem lintegral_phaseSpace_coords {F : ℝ × (ℝ × ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        F (‖z.1‖, (radialMomentum z.1 z.2, angMomentumSq z.1 z.2)) =
      ENNReal.ofReal (4 * Real.pi ^ 2) *
        ∫⁻ q, F q ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod phaseFiberMeasure) := by
  rw [Measure.volume_eq_prod, lintegral_prod
    (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      F (‖z.1‖, (radialMomentum z.1 z.2, angMomentumSq z.1 z.2)))
    (hF.comp measurable_phaseSpaceCoords).aemeasurable]
  have hae_ne : ∀ᵐ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 := by
    rw [ae_iff]; simp only [ne_eq, Classical.not_not]
    exact measure_singleton (0 : EuclideanSpace ℝ (Fin 3))
  have hcongr : (∫⁻ x : EuclideanSpace ℝ (Fin 3),
        ∫⁻ v : EuclideanSpace ℝ (Fin 3), F (‖x‖, (radialMomentum x v, angMomentumSq x v))) =
      ∫⁻ x : EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal (Real.pi / ‖x‖ ^ 2) * ∫⁻ p, F (‖x‖, p) ∂phaseFiberMeasure :=
    lintegral_congr_ae (hae_ne.mono fun x hx ↦ lintegral_radialMomentum_angMomentumSq hx
      (f := fun p ↦ F (‖x‖, p)) (hF.comp (measurable_const.prodMk measurable_id)))
  have hm_radial : Measurable (fun r : ℝ ↦
      ENNReal.ofReal (Real.pi / r ^ 2) * ∫⁻ p, F (r, p) ∂phaseFiberMeasure) :=
    ((measurable_const.div (measurable_id.pow_const 2)).ennreal_ofReal).mul hF.lintegral_prod_right'
  rw [hcongr, lintegral_norm_fin_three (h := fun r ↦
    ENNReal.ofReal (Real.pi / r ^ 2) * ∫⁻ p, F (r, p) ∂phaseFiberMeasure) hm_radial,
    lintegral_prod F hF.aemeasurable]
  have hinner : (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) *
        (ENNReal.ofReal (Real.pi / r ^ 2) * ∫⁻ p, F (r, p) ∂phaseFiberMeasure)) =
      ENNReal.ofReal Real.pi * ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ p, F (r, p) ∂phaseFiberMeasure := by
    rw [← lintegral_const_mul (ENNReal.ofReal Real.pi) hF.lintegral_prod_right']
    refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg r), mul_div_cancel₀ _ (pow_ne_zero 2 hr.ne')]
  rw [hinner, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.pi),
    show 4 * Real.pi * Real.pi = 4 * Real.pi ^ 2 by ring]
/-- Pushforward of 6D Lebesgue phase-space measure along `(x, v) \mapsto (\|x\|, (w, \beta))`. -/
theorem map_phaseSpace_coords :
    (volume : Measure (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))).map
        (fun z ↦ (‖z.1‖, (radialMomentum z.1 z.2, angMomentumSq z.1 z.2))) =
      ENNReal.ofReal (4 * Real.pi ^ 2) •
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod phaseFiberMeasure) :=
  measure_map_eq_of_lintegral measurable_phaseSpaceCoords fun g hg ↦ by
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_phaseSpace_coords hg]
/-- Full 6D phase-space integrability equivalence for `(r, w, \beta)`-measurable kernels. -/
theorem integrable_phaseSpace_coords_iff {K : ℝ → ℝ → ℝ → ℝ}
    (hK_meas : AEStronglyMeasurable (fun q : ℝ × (ℝ × ℝ) ↦ K q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod phaseFiberMeasure)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        K ‖z.1‖ (radialMomentum z.1 z.2) (angMomentumSq z.1 z.2)) volume ↔
      Integrable (fun q : ℝ × (ℝ × ℝ) ↦ K q.1 q.2.1 q.2.2)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod phaseFiberMeasure) :=
  integrable_comp_of_map_eq_smul measurable_phaseSpaceCoords (by positivity)
    map_phaseSpace_coords (g := fun q : ℝ × (ℝ × ℝ) ↦ K q.1 q.2.1 q.2.2) hK_meas
/-- Full 6D phase-space Bochner integral transformation (`dx\,dv = 4 \pi^2\,dr\,d\beta\,dw`). -/
theorem integral_phaseSpace_coords {K : ℝ → ℝ → ℝ → ℝ}
    (hK : Integrable (fun q : ℝ × (ℝ × ℝ) ↦ K q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod phaseFiberMeasure)) :
    ∫ z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        K ‖z.1‖ (radialMomentum z.1 z.2) (angMomentumSq z.1 z.2) =
      4 * Real.pi ^ 2 * ∫ r in Set.Ioi (0 : ℝ), ∫ p, K r p.1 p.2 ∂phaseFiberMeasure := by
  rw [integral_comp_of_map_eq_smul measurable_phaseSpaceCoords (by positivity)
    map_phaseSpace_coords (g := fun q : ℝ × (ℝ × ℝ) ↦ K q.1 q.2.1 q.2.2) hK.1,
    integral_prod (fun q : ℝ × (ℝ × ℝ) ↦ K q.1 q.2.1 q.2.2) hK]
/-- Change of variables `\beta = \ell^2` (`d\beta = 2 \ell\,d\ell`) on `phaseFiberMeasure`. -/
theorem integral_phaseFiberMeasure_eq_ell {g : ℝ × ℝ → ℝ} (hg : Integrable g phaseFiberMeasure) :
    ∫ p, g p ∂phaseFiberMeasure = 2 * ∫ w : ℝ, ∫ ℓ in Set.Ioi (0 : ℝ), ℓ * g (w, ℓ ^ 2) := by
  rw [phaseFiberMeasure_def] at hg ⊢; rw [integral_prod g hg]
  have himg : (fun ℓ : ℝ ↦ ℓ ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext β; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨ℓ, hℓ, hEq⟩ ↦ hEq ▸ sq_pos_of_pos hℓ,
      fun hβ ↦ ⟨Real.sqrt β, Real.sqrt_pos.2 hβ, Real.sq_sqrt hβ.le⟩⟩
  have hinj : InjOn (fun ℓ : ℝ ↦ ℓ ^ 2) (Set.Ioi (0 : ℝ)) :=
    fun ℓ₁ (hℓ₁ : 0 < ℓ₁) ℓ₂ (hℓ₂ : 0 < ℓ₂) _ ↦ by nlinarith
  have hderiv : ∀ ℓ ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * ℓ) (Set.Ioi 0) ℓ :=
    fun ℓ _ ↦ ((hasDerivAt_pow 2 ℓ).congr_deriv (by ring)).hasDerivWithinAt
  have hslice : ∀ w : ℝ, (∫ β in Set.Ici (0 : ℝ), g (w, β)) =
      2 * ∫ ℓ in Set.Ioi (0 : ℝ), ℓ * g (w, ℓ ^ 2) := fun w ↦ by
    rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]; nth_rw 1 [← himg]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
      ← integral_const_mul (2 : ℝ) (fun ℓ : ℝ ↦ ℓ * g (w, ℓ ^ 2))]
    refine setIntegral_congr_fun measurableSet_Ioi fun ℓ (hℓ : 0 < ℓ) ↦ ?_
    rw [abs_of_pos (by positivity : 0 < 2 * ℓ), smul_eq_mul, mul_assoc]
  simp_rw [hslice]
  exact integral_const_mul (2 : ℝ) (fun w : ℝ ↦ ∫ ℓ in Set.Ioi (0 : ℝ), ℓ * g (w, ℓ ^ 2))
/-- Full 6D phase-space Bochner integral in `(r, w, \ell)` coordinates
(`dx\,dv = 8 \pi^2\,dr\,d\ell\,\ell\,dw`). -/
theorem integral_phaseSpace_coords_ell {K : ℝ → ℝ → ℝ → ℝ}
    (hK : Integrable (fun q : ℝ × (ℝ × ℝ) ↦ K q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod phaseFiberMeasure)) :
    ∫ z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        K ‖z.1‖ (radialMomentum z.1 z.2) (angMomentumSq z.1 z.2) = 8 * Real.pi ^ 2 *
        ∫ r in Set.Ioi (0 : ℝ), ∫ w : ℝ, ∫ ℓ in Set.Ioi (0 : ℝ), ℓ * K r w (ℓ ^ 2) := by
  rw [integral_phaseSpace_coords hK]
  have hcongr : (∫ r in Set.Ioi (0 : ℝ), ∫ p, K r p.1 p.2 ∂phaseFiberMeasure) =
      2 * ∫ r in Set.Ioi (0 : ℝ), ∫ w : ℝ, ∫ ℓ in Set.Ioi (0 : ℝ), ℓ * K r w (ℓ ^ 2) := by
    rw [← integral_const_mul (2 : ℝ)
      (fun r : ℝ ↦ ∫ w : ℝ, ∫ ℓ in Set.Ioi (0 : ℝ), ℓ * K r w (ℓ ^ 2))]
    exact integral_congr_ae (hK.prod_right_ae.mono fun _ hr ↦ integral_phaseFiberMeasure_eq_ell hr)
  rw [hcongr]; ring
end PhaseSpaceCoordinates

/-! ### Part 3: Macroscopic energy-momentum moments and dominant energy condition -/

section MacroscopicMoments
/-- Reduced spherical energy density `\rho(r)` at radius `r`. -/
noncomputable def energyDensity (r : ℝ) (χ : ℝ × ℝ → ℝ) : ℝ :=
  (Real.pi / r ^ 2) * ∫ p, particleWeight r p * χ p ∂phaseFiberMeasure
theorem energyDensity_def (r : ℝ) (χ : ℝ × ℝ → ℝ) :
    energyDensity r χ = (Real.pi / r ^ 2) * ∫ p, particleWeight r p * χ p ∂phaseFiberMeasure :=
  (rfl)
/-- Reduced spherical radial pressure `p(r)` at radius `r`. -/
noncomputable def radialPressure (r : ℝ) (χ : ℝ × ℝ → ℝ) : ℝ :=
  (Real.pi / r ^ 2) * ∫ p, (p.1 ^ 2 / particleWeight r p) * χ p ∂phaseFiberMeasure
theorem radialPressure_def (r : ℝ) (χ : ℝ × ℝ → ℝ) : radialPressure r χ =
      (Real.pi / r ^ 2) * ∫ p, (p.1 ^ 2 / particleWeight r p) * χ p ∂phaseFiberMeasure := (rfl)
/-- Reduced spherical tangential pressure `p_T(r)` at radius `r`. -/
noncomputable def tangentialPressure (r : ℝ) (χ : ℝ × ℝ → ℝ) : ℝ :=
  (Real.pi / (2 * r ^ 4)) * ∫ p, (p.2 / particleWeight r p) * χ p ∂phaseFiberMeasure
theorem tangentialPressure_def (r : ℝ) (χ : ℝ × ℝ → ℝ) : tangentialPressure r χ =
      (Real.pi / (2 * r ^ 4)) * ∫ p, (p.2 / particleWeight r p) * χ p ∂phaseFiberMeasure := (rfl)
/-- Reduced spherical matter current density `j(r)` at radius `r`. -/
noncomputable def currentDensity (r : ℝ) (χ : ℝ × ℝ → ℝ) : ℝ :=
  (Real.pi / r ^ 2) * ∫ p, p.1 * χ p ∂phaseFiberMeasure
theorem currentDensity_def (r : ℝ) (χ : ℝ × ℝ → ℝ) :
    currentDensity r χ = (Real.pi / r ^ 2) * ∫ p, p.1 * χ p ∂phaseFiberMeasure := (rfl)
@[simp, grind =] theorem energyDensity_zero_left (χ : ℝ × ℝ → ℝ) :
    energyDensity 0 χ = 0 := by simp [energyDensity_def]
@[simp, grind =] theorem energyDensity_zero_right (r : ℝ) :
    energyDensity r 0 = 0 := by simp [energyDensity_def]
@[simp, grind =] theorem radialPressure_zero_left (χ : ℝ × ℝ → ℝ) :
    radialPressure 0 χ = 0 := by simp [radialPressure_def]
@[simp, grind =] theorem radialPressure_zero_right (r : ℝ) :
    radialPressure r 0 = 0 := by simp [radialPressure_def]
@[simp, grind =] theorem tangentialPressure_zero_left (χ : ℝ × ℝ → ℝ) :
    tangentialPressure 0 χ = 0 := by simp [tangentialPressure_def]
@[simp, grind =] theorem tangentialPressure_zero_right (r : ℝ) :
    tangentialPressure r 0 = 0 := by simp [tangentialPressure_def]
@[simp, grind =] theorem currentDensity_zero_left (χ : ℝ × ℝ → ℝ) :
    currentDensity 0 χ = 0 := by simp [currentDensity_def]
@[simp, grind =] theorem currentDensity_zero_right (r : ℝ) :
    currentDensity r 0 = 0 := by simp [currentDensity_def]
/-- Cartesian 3D velocity-integral energy density `\int \sqrt{1 + \|v\|^2} f(x, v)\,dv`. -/
noncomputable def energyDensity3D
    (f3D : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ v : EuclideanSpace ℝ (Fin 3), Real.sqrt (1 + ‖v‖ ^ 2) * f3D (x, v)
theorem energyDensity3D_def (f3D : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : energyDensity3D f3D x =
      ∫ v : EuclideanSpace ℝ (Fin 3), Real.sqrt (1 + ‖v‖ ^ 2) * f3D (x, v) := (rfl)
/-- Cartesian 3D velocity-integral radial pressure. -/
noncomputable def radialPressure3D
    (f3D : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ := ∫ v : EuclideanSpace ℝ (Fin 3),
    (radialMomentum x v ^ 2 / Real.sqrt (1 + ‖v‖ ^ 2)) * f3D (x, v)
theorem radialPressure3D_def (f3D : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : radialPressure3D f3D x = ∫ v : EuclideanSpace ℝ (Fin 3),
      (radialMomentum x v ^ 2 / Real.sqrt (1 + ‖v‖ ^ 2)) * f3D (x, v) := (rfl)
/-- Cartesian 3D velocity-integral tangential pressure. -/
noncomputable def tangentialPressure3D
    (f3D : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ := ∫ v : EuclideanSpace ℝ (Fin 3),
    (angMomentumSq x v / (2 * ‖x‖ ^ 2 * Real.sqrt (1 + ‖v‖ ^ 2))) * f3D (x, v)
theorem tangentialPressure3D_def (f3D : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : tangentialPressure3D f3D x = ∫ v : EuclideanSpace ℝ (Fin 3),
      (angMomentumSq x v / (2 * ‖x‖ ^ 2 * Real.sqrt (1 + ‖v‖ ^ 2))) * f3D (x, v) := (rfl)
/-- Cartesian 3D velocity-integral current density `j_f(x) = \int w f(x, v)\,dv`. -/
noncomputable def currentDensity3D
    (f3D : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ v : EuclideanSpace ℝ (Fin 3), radialMomentum x v * f3D (x, v)
theorem currentDensity3D_def (f3D : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    currentDensity3D f3D x = ∫ v : EuclideanSpace ℝ (Fin 3), radialMomentum x v * f3D (x, v) :=
  (rfl)
private lemma integral_3D_eq_fiber {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    {W : EuclideanSpace ℝ (Fin 3) → ℝ} {w χ : ℝ × ℝ → ℝ}
    {f3D : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hw : AEStronglyMeasurable w phaseFiberMeasure)
    (hχ : AEStronglyMeasurable χ phaseFiberMeasure)
    (hW : ∀ v, W v = w (radialMomentum x v, angMomentumSq x v))
    (hf : ∀ v, f3D (x, v) = χ (radialMomentum x v, angMomentumSq x v)) :
    (∫ v, W v * f3D (x, v)) = (Real.pi / ‖x‖ ^ 2) * ∫ p, w p * χ p ∂phaseFiberMeasure := by
  have hc : (fun v ↦ W v * f3D (x, v)) =
      fun v ↦ (fun p ↦ w p * χ p) (radialMomentum x v, angMomentumSq x v) :=
    funext fun v ↦ by dsimp only; rw [hW v, hf v]
  rw [hc, integral_radialMomentum_angMomentumSq hx (g := fun p ↦ w p * χ p) (hw.mul hχ)]

/-- Agreement of 3D and reduced `(r, w, \beta)` energy densities at `x \ne 0`. -/
theorem energyDensity3D_eq_energyDensity {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    {f3D : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ} {χ : ℝ × ℝ → ℝ}
    (hχ_meas : AEStronglyMeasurable χ phaseFiberMeasure)
    (hf : ∀ v, f3D (x, v) = χ (radialMomentum x v, angMomentumSq x v)) :
    energyDensity3D f3D x = energyDensity ‖x‖ χ :=
  integral_3D_eq_fiber hx (continuous_particleWeight ‖x‖).aestronglyMeasurable hχ_meas
    (fun v ↦ (particleWeight_norm_eq hx v).symm) hf
/-- Agreement of 3D and reduced `(r, w, \beta)` radial pressures at `x \ne 0`. -/
theorem radialPressure3D_eq_radialPressure {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    {f3D : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ} {χ : ℝ × ℝ → ℝ}
    (hχ_meas : AEStronglyMeasurable χ phaseFiberMeasure)
    (hf : ∀ v, f3D (x, v) = χ (radialMomentum x v, angMomentumSq x v)) :
    radialPressure3D f3D x = radialPressure ‖x‖ χ :=
  integral_3D_eq_fiber hx (((measurable_fst.pow_const 2).div
      (continuous_particleWeight ‖x‖).measurable).aestronglyMeasurable)
    hχ_meas (fun v ↦ by dsimp only; rw [particleWeight_norm_eq hx]) hf
/-- Agreement of 3D and reduced `(r, w, \beta)` tangential pressures at `x \ne 0`. -/
theorem tangentialPressure3D_eq_tangentialPressure {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    {f3D : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ} {χ : ℝ × ℝ → ℝ}
    (hχ_meas : AEStronglyMeasurable χ phaseFiberMeasure)
    (hf : ∀ v, f3D (x, v) = χ (radialMomentum x v, angMomentumSq x v)) :
    tangentialPressure3D f3D x = tangentialPressure ‖x‖ χ := by
  rw [tangentialPressure3D_def, tangentialPressure_def,
    integral_3D_eq_fiber hx (w := fun p : ℝ × ℝ ↦ p.2 / (2 * ‖x‖ ^ 2 * particleWeight ‖x‖ p))
      ((measurable_snd.div (measurable_const.mul
        (continuous_particleWeight ‖x‖).measurable)).aestronglyMeasurable) hχ_meas
      (fun v ↦ by rw [particleWeight_norm_eq hx]) hf]
  have hpull : (∫ p : ℝ × ℝ, (p.2 / (2 * ‖x‖ ^ 2 * particleWeight ‖x‖ p)) * χ p ∂phaseFiberMeasure)
      = (1 / (2 * ‖x‖ ^ 2)) * ∫ p, (p.2 / particleWeight ‖x‖ p) * χ p ∂phaseFiberMeasure := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun _ ↦ ?_); ring
  rw [hpull]; ring
/-- Agreement of 3D and reduced `(r, w, \beta)` current densities at `x \ne 0`. -/
theorem currentDensity3D_eq_currentDensity {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    {f3D : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ} {χ : ℝ × ℝ → ℝ}
    (hχ_meas : AEStronglyMeasurable χ phaseFiberMeasure)
    (hf : ∀ v, f3D (x, v) = χ (radialMomentum x v, angMomentumSq x v)) :
    currentDensity3D f3D x = currentDensity ‖x‖ χ :=
  integral_3D_eq_fiber hx measurable_fst.aestronglyMeasurable hχ_meas (fun _ ↦ rfl) hf
private lemma aestronglyMeasurable_of_integrable_particleWeight_mul {r : ℝ} {χ : ℝ × ℝ → ℝ}
    (hint : Integrable (fun p ↦ particleWeight r p * χ p) phaseFiberMeasure) :
    AEStronglyMeasurable χ phaseFiberMeasure := by
  have hinv : Continuous (fun p : ℝ × ℝ ↦ (max (particleWeight r p) 1)⁻¹) :=
    ((continuous_particleWeight r).max continuous_const).inv₀ fun _ ↦ by positivity
  refine (hinv.aestronglyMeasurable.mul hint.1).congr ?_
  filter_upwards [ae_snd_nonneg_phaseFiberMeasure] with p hp2
  have hge := one_le_particleWeight (r := r) hp2
  change (max (particleWeight r p) 1)⁻¹ * (particleWeight r p * χ p) = χ p
  rw [max_eq_left hge, inv_mul_cancel_left₀ (zero_lt_one.trans_le hge).ne']
private lemma integrable_mul_of_ae_le_particleWeight {r c : ℝ} {w χ : ℝ × ℝ → ℝ}
    (hint : Integrable (fun p ↦ particleWeight r p * χ p) phaseFiberMeasure)
    (hw : AEStronglyMeasurable w phaseFiberMeasure)
    (hle : ∀ p, 0 ≤ p.2 → ‖w p‖ ≤ c * particleWeight r p) :
    Integrable (fun p ↦ w p * χ p) phaseFiberMeasure := by
  refine (hint.norm.const_mul c).mono'
    (hw.mul (aestronglyMeasurable_of_integrable_particleWeight_mul hint)) ?_
  filter_upwards [ae_snd_nonneg_phaseFiberMeasure] with p hp2
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (particleWeight_nonneg r p), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hle p hp2) (norm_nonneg _)

/-- Integrability of `energyDensity`'s integrand dominates the `radialPressure` integrand. -/
theorem integrable_radialPressure_integrand {r : ℝ} {χ : ℝ × ℝ → ℝ}
    (hint : Integrable (fun p ↦ particleWeight r p * χ p) phaseFiberMeasure) :
    Integrable (fun p ↦ (p.1 ^ 2 / particleWeight r p) * χ p) phaseFiberMeasure :=
  integrable_mul_of_ae_le_particleWeight (c := 1) hint (((measurable_fst.pow_const 2).div
      (continuous_particleWeight r).measurable).aestronglyMeasurable) fun p hp2 ↦ by
    have hω_pos : 0 < particleWeight r p := zero_lt_one.trans_le (one_le_particleWeight hp2)
    rw [one_mul, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hω_pos.le), div_le_iff₀ hω_pos,
      ← sq, particleWeight_def, Real.sq_sqrt (by positivity)]
    linarith [div_nonneg hp2 (sq_nonneg r)]
/-- Integrability of `energyDensity`'s integrand dominates the `tangentialPressure` integrand
for `r > 0`. -/
theorem integrable_tangentialPressure_integrand {r : ℝ} (hr : 0 < r) {χ : ℝ × ℝ → ℝ}
    (hint : Integrable (fun p ↦ particleWeight r p * χ p) phaseFiberMeasure) :
    Integrable (fun p ↦ (p.2 / particleWeight r p) * χ p) phaseFiberMeasure :=
  integrable_mul_of_ae_le_particleWeight (c := r ^ 2) hint
    ((measurable_snd.div (continuous_particleWeight r).measurable).aestronglyMeasurable)
    fun p hp2 ↦ by
      have hω_pos : 0 < particleWeight r p := zero_lt_one.trans_le (one_le_particleWeight hp2)
      rw [Real.norm_of_nonneg (div_nonneg hp2 hω_pos.le), div_le_iff₀ hω_pos, mul_assoc, ← sq,
        particleWeight_def, Real.sq_sqrt (by positivity)]
      have hdiv : r ^ 2 * (p.2 / r ^ 2) = p.2 := mul_div_cancel₀ _ (pow_ne_zero 2 hr.ne')
      nlinarith [sq_pos_of_pos hr, sq_nonneg p.1]
/-- Integrability of `energyDensity`'s integrand dominates `χ / particleWeight r`. -/
theorem integrable_div_particleWeight {r : ℝ} {χ : ℝ × ℝ → ℝ}
    (hint : Integrable (fun p ↦ particleWeight r p * χ p) phaseFiberMeasure) :
    Integrable (fun p ↦ χ p / particleWeight r p) phaseFiberMeasure := by
  have hm_inv : AEStronglyMeasurable (fun p ↦ (particleWeight r p)⁻¹) phaseFiberMeasure :=
    (measurable_inv.comp (continuous_particleWeight r).measurable).aestronglyMeasurable
  refine (integrable_mul_of_ae_le_particleWeight (c := 1) hint hm_inv fun p hp2 ↦ ?_).congr
    (ae_of_all _ fun p ↦ by dsimp only; rw [div_eq_mul_inv, mul_comm])
  have hge := one_le_particleWeight (r := r) hp2
  have hω_pos : 0 < particleWeight r p := zero_lt_one.trans_le hge
  rw [one_mul, norm_inv, Real.norm_of_nonneg hω_pos.le, inv_le_iff_one_le_mul₀ hω_pos]; nlinarith
/-- Integrability of `energyDensity`'s integrand dominates the `currentDensity` integrand. -/
theorem integrable_currentDensity_integrand {r : ℝ} {χ : ℝ × ℝ → ℝ}
    (hint : Integrable (fun p ↦ particleWeight r p * χ p) phaseFiberMeasure) :
    Integrable (fun p ↦ p.1 * χ p) phaseFiberMeasure :=
  integrable_mul_of_ae_le_particleWeight (c := 1) hint measurable_fst.aestronglyMeasurable
    fun p hp2 ↦ by
      rw [one_mul, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, particleWeight_def]
      exact Real.sqrt_le_sqrt (by linarith [div_nonneg hp2 (sq_nonneg r)])

/-- Nonnegativity of `energyDensity` for a.e. nonnegative profiles. -/
theorem energyDensity_nonneg (r : ℝ) {χ : ℝ × ℝ → ℝ} (hχ : 0 ≤ᵐ[phaseFiberMeasure] χ) :
    0 ≤ energyDensity r χ := by
  rw [energyDensity_def]; exact mul_nonneg (div_nonneg Real.pi_pos.le (sq_nonneg r))
    (integral_nonneg_of_ae (hχ.mono fun p hp ↦ mul_nonneg (particleWeight_nonneg r p) hp))
/-- Nonnegativity of `radialPressure` for a.e. nonnegative profiles. -/
theorem radialPressure_nonneg (r : ℝ) {χ : ℝ × ℝ → ℝ} (hχ : 0 ≤ᵐ[phaseFiberMeasure] χ) :
    0 ≤ radialPressure r χ := by
  rw [radialPressure_def]; exact mul_nonneg (div_nonneg Real.pi_pos.le (sq_nonneg r))
    (integral_nonneg_of_ae (hχ.mono fun p hp ↦
      mul_nonneg (div_nonneg (sq_nonneg _) (particleWeight_nonneg r p)) hp))
/-- Nonnegativity of `tangentialPressure` for a.e. nonnegative profiles. -/
theorem tangentialPressure_nonneg (r : ℝ) {χ : ℝ × ℝ → ℝ} (hχ : 0 ≤ᵐ[phaseFiberMeasure] χ) :
    0 ≤ tangentialPressure r χ := by
  rw [tangentialPressure_def]
  refine mul_nonneg (div_nonneg Real.pi_pos.le (by positivity)) (integral_nonneg_of_ae ?_)
  filter_upwards [ae_snd_nonneg_phaseFiberMeasure, hχ] with p hp2 hp
  exact mul_nonneg (div_nonneg hp2 (particleWeight_nonneg r p)) hp
/-- Exact relativistic energy-momentum trace identity (`r > 0`). -/
theorem energyDensity_sub_radialPressure_add_two_tangentialPressure {r : ℝ} (hr : 0 < r)
    {χ : ℝ × ℝ → ℝ} (hint : Integrable (fun p ↦ particleWeight r p * χ p) phaseFiberMeasure) :
    energyDensity r χ - (radialPressure r χ + 2 * tangentialPressure r χ) =
      (Real.pi / r ^ 2) * ∫ p, (χ p / particleWeight r p) ∂phaseFiberMeasure := by
  have hint_p := integrable_radialPressure_integrand hint
  have hint_q : Integrable (fun p : ℝ × ℝ ↦ (p.2 / (r ^ 2 * particleWeight r p)) * χ p)
      phaseFiberMeasure := ((integrable_tangentialPressure_integrand hr hint).const_mul
    (r ^ 2)⁻¹).congr (ae_of_all _ fun _ ↦ by dsimp only; ring)
  have hint_sum : Integrable (fun a : ℝ × ℝ ↦ (a.1 ^ 2 / particleWeight r a) * χ a +
      (a.2 / (r ^ 2 * particleWeight r a)) * χ a) phaseFiberMeasure := hint_p.add hint_q
  rw [energyDensity_def, radialPressure_def, tangentialPressure_def]
  have hscale : 2 * ((Real.pi / (2 * r ^ 4)) *
        ∫ p, (p.2 / particleWeight r p) * χ p ∂phaseFiberMeasure) = (Real.pi / r ^ 2) *
        ∫ p, (p.2 / (r ^ 2 * particleWeight r p)) * χ p ∂phaseFiberMeasure := by
    have hpull : (∫ p : ℝ × ℝ, (p.2 / (r ^ 2 * particleWeight r p)) * χ p ∂phaseFiberMeasure) =
        (r ^ 2)⁻¹ * ∫ p, (p.2 / particleWeight r p) * χ p ∂phaseFiberMeasure := by
      rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun _ ↦ ?_); ring
    rw [hpull]; field_simp [hr.ne']
  rw [hscale, ← mul_add, ← integral_add hint_p hint_q, ← mul_sub, ← integral_sub hint hint_sum]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [ae_snd_nonneg_phaseFiberMeasure] with p hp2
  have hω_pos : 0 < particleWeight r p := zero_lt_one.trans_le (one_le_particleWeight (r := r) hp2)
  have hsq : r ^ 2 * particleWeight r p ^ 2 = r ^ 2 + r ^ 2 * p.1 ^ 2 + p.2 := by
    rw [particleWeight_def, Real.sq_sqrt (by positivity)]; field_simp [hr.ne']
  change particleWeight r p * χ p -
      ((p.1 ^ 2 / particleWeight r p) * χ p + (p.2 / (r ^ 2 * particleWeight r p)) * χ p) =
    χ p / particleWeight r p; field_simp [hω_pos.ne', hr.ne']; linear_combination χ p * hsq
/-- Dominant-energy trace inequality `p(r) + 2 p_T(r) \le \rho(r)` (`r > 0`). -/
theorem radialPressure_add_two_tangentialPressure_le_energyDensity {r : ℝ} (hr : 0 < r)
    {χ : ℝ × ℝ → ℝ} (hχ : 0 ≤ᵐ[phaseFiberMeasure] χ)
    (hint : Integrable (fun p ↦ particleWeight r p * χ p) phaseFiberMeasure) :
    radialPressure r χ + 2 * tangentialPressure r χ ≤ energyDensity r χ := by
  have hdiff := energyDensity_sub_radialPressure_add_two_tangentialPressure hr hint
  have hnonneg : 0 ≤ (Real.pi / r ^ 2) * ∫ p, (χ p / particleWeight r p) ∂phaseFiberMeasure :=
    mul_nonneg (by positivity) (integral_nonneg_of_ae (hχ.mono fun p hp ↦
      div_nonneg hp (particleWeight_nonneg r p)))
  linarith
/-- Equivalence `\rho(r) = a \leftrightarrow F(\chi, r, a) = 0` (`r > 0`). -/
theorem energyDensity_eq_iff_functionalF_eq_zero (σ : ℝ) {r : ℝ} (hr : 0 < r) (a : ℝ)
    (χ : Lp ℝ (lpExp σ) phaseFiberMeasure) :
    energyDensity r χ = a ↔ functionalF σ r a χ = 0 := by
  rw [energyDensity_def, functionalF_def, sub_eq_zero]
  exact ⟨fun h ↦ by rw [← h]; field_simp [Real.pi_pos.ne', hr.ne'],
    fun h ↦ by rw [h]; field_simp [Real.pi_pos.ne', hr.ne']⟩
/-- `variationalChi \sigma \alpha r a` realizes exact energy density `a`
(`\sigma, r > 0`, `a \ge 0`). -/
theorem energyDensity_variationalChi {σ r a : ℝ} (hσ : 0 < σ) (α : ℝ) (hr : 0 < r) (ha : 0 ≤ a) :
    energyDensity r (variationalChi σ α r a) = a :=
  (energyDensity_eq_iff_functionalF_eq_zero σ hr a _).2 (functionalF_variationalChi hσ hr α ha)
/-- Identity `\Psi(\varepsilon, r) = \varepsilon (r^2 / \pi) p(r, \chi_\ast)`
(`\sigma, \alpha, \varepsilon, r > 0`). -/
theorem polytropicPsi_eq_radialPressure_chiStar {σ α ε r : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hε : 0 < ε) (hr : 0 < r) :
    polytropicPsi σ α ε r = ε * (r ^ 2 / Real.pi) * radialPressure r (chiStar σ α r ε) := by
  rw [polytropicPsi_eq_weighted_phi hσ hα hε hr, radialPressure_def]
  have hcongr : (∫ p, (p.1 ^ 2 / particleWeight r p) *
        polytropicPhi σ (α - ε * particleWeight r p) ∂phaseFiberMeasure) =
      ∫ p, (p.1 ^ 2 / particleWeight r p) * chiStar σ α r ε p ∂phaseFiberMeasure :=
    integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only; rw [chiStar_def])
  rw [hcongr]; field_simp [Real.pi_pos.ne', hr.ne']
/-- Vanishing of the matter current `j(r) = 0` for any `w`-even profile. -/
theorem currentDensity_eq_zero_of_even_fst {r : ℝ} {χ : ℝ × ℝ → ℝ}
    (heven : ∀ w β, χ (-w, β) = χ (w, β)) : currentDensity r χ = 0 := by
  rw [currentDensity_def]
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)
  have hmp : MeasurePreserving e phaseFiberMeasure phaseFiberMeasure := by
    rw [phaseFiberMeasure_def]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id _)
  have hint_eq : (∫ p, p.1 * χ p ∂phaseFiberMeasure) = -∫ p, p.1 * χ p ∂phaseFiberMeasure := by
    calc ∫ p, p.1 * χ p ∂phaseFiberMeasure = ∫ p, (e p).1 * χ (e p) ∂phaseFiberMeasure :=
          (hmp.integral_comp e.measurableEmbedding (fun p : ℝ × ℝ ↦ p.1 * χ p)).symm
      _ = ∫ p, -(p.1 * χ p) ∂phaseFiberMeasure := integral_congr_ae (ae_of_all _ fun ⟨w, β⟩ ↦ by
          change (-w) * χ (-w, β) = -(w * χ (w, β)); rw [heven w β, neg_mul])
      _ = -∫ p, p.1 * χ p ∂phaseFiberMeasure := integral_neg _
  have hzero : (∫ p, p.1 * χ p ∂phaseFiberMeasure) = 0 := by linarith
  rw [hzero, mul_zero]
end MacroscopicMoments

/-! ### Part 4: Einstein metric-mass-pressure calculus and Schwarzschild exterior -/

section EinsteinMetricCalculus
/-- Hawking--Misner--Sharp enclosed mass function `m(r) = 4 \pi \int_0^r s^2 \rho(s)\,ds`. -/
noncomputable def massFunction (ρ : ℝ → ℝ) (r : ℝ) : ℝ :=
  4 * Real.pi * ∫ s in (0 : ℝ)..r, s ^ 2 * ρ s
theorem massFunction_def (ρ : ℝ → ℝ) (r : ℝ) :
    massFunction ρ r = 4 * Real.pi * ∫ s in (0 : ℝ)..r, s ^ 2 * ρ s := (rfl)
@[simp, grind =] theorem massFunction_zero (ρ : ℝ → ℝ) : massFunction ρ 0 = 0 := by
  simp [massFunction_def]
@[simp, grind =] theorem massFunction_zero_fun (r : ℝ) : massFunction 0 r = 0 := by
  simp [massFunction_def]
/-- Compactness ratio `2 m(r) / r`, explicitly guarded to equal `0` at `r = 0`. -/
noncomputable def compactnessRatio (m : ℝ → ℝ) (r : ℝ) : ℝ := if r = 0 then 0 else 2 * m r / r
theorem compactnessRatio_def (m : ℝ → ℝ) (r : ℝ) :
    compactnessRatio m r = if r = 0 then 0 else 2 * m r / r := (rfl)
theorem compactnessRatio_eq_div (m : ℝ → ℝ) (r : ℝ) : compactnessRatio m r = 2 * m r / r := by
  rw [compactnessRatio_def]; split_ifs with hr <;> simp [hr]
@[simp, grind =] theorem compactnessRatio_zero (m : ℝ → ℝ) : compactnessRatio m 0 = 0 := by
  simp [compactnessRatio_def]
@[simp, grind =] theorem compactnessRatio_zero_fun (r : ℝ) : compactnessRatio 0 r = 0 := by
  simp [compactnessRatio_def]
/-- Integrated radial metric potential `\lambda(r) = -\frac{1}{2} \log(1 - 2 m(r) / r)`. -/
noncomputable def metricLambda (m : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(1 / 2) * Real.log (1 - compactnessRatio m r)
theorem metricLambda_def (m : ℝ → ℝ) (r : ℝ) :
    metricLambda m r = -(1 / 2) * Real.log (1 - compactnessRatio m r) := (rfl)
@[simp, grind =] theorem metricLambda_zero (m : ℝ → ℝ) : metricLambda m 0 = 0 := by
  simp [metricLambda_def]
@[simp, grind =] theorem metricLambda_zero_fun (r : ℝ) : metricLambda 0 r = 0 := by
  simp [metricLambda_def]
/-- Integrated lapse metric potential
`\mu(r) = -\int_r^\infty (1 - 2 m(s)/s)^{-1} (m(s)/s^2 + 4 \pi s p(s))\,ds`. -/
noncomputable def metricMu (m p : ℝ → ℝ) (r : ℝ) : ℝ := -∫ s in Set.Ioi r,
    (1 - compactnessRatio m s)⁻¹ * ((if s = 0 then 0 else m s / s ^ 2) + 4 * Real.pi * s * p s)
theorem metricMu_def (m p : ℝ → ℝ) (r : ℝ) : metricMu m p r = -∫ s in Set.Ioi r,
    (1 - compactnessRatio m s)⁻¹ *
      ((if s = 0 then 0 else m s / s ^ 2) + 4 * Real.pi * s * p s) := (rfl)
@[simp, grind =] theorem metricMu_zero_funs (r : ℝ) : metricMu 0 0 r = 0 := by simp [metricMu_def]
/-- Exponential identity `e^{-2 \lambda(r)} = 1 - 2 m(r) / r` whenever `2 m(r) / r < 1`. -/
theorem exp_neg_two_mul_metricLambda {m : ℝ → ℝ} {r : ℝ} (h : compactnessRatio m r < 1) :
    Real.exp (-2 * metricLambda m r) = 1 - compactnessRatio m r := by
  rw [metricLambda_def, show -2 * (-(1 / 2) * Real.log (1 - compactnessRatio m r)) =
    Real.log (1 - compactnessRatio m r) by ring, Real.exp_log (sub_pos.2 h)]
/-- Exponential identity `e^{2 \lambda(r)} = (1 - 2 m(r) / r)^{-1}` whenever `2 m(r) / r < 1`. -/
theorem exp_two_mul_metricLambda {m : ℝ → ℝ} {r : ℝ} (h : compactnessRatio m r < 1) :
    Real.exp (2 * metricLambda m r) = (1 - compactnessRatio m r)⁻¹ := by
  rw [← inv_inv (Real.exp (2 * metricLambda m r)), ← Real.exp_neg, ← neg_mul,
    exp_neg_two_mul_metricLambda h]
private lemma contDiffOn_and_hasDerivWithinAt_Ici {F g : ℝ → ℝ} (c : ℝ)
    (hg : ContinuousOn g (Set.Ici 0)) (hF : ∀ r ∈ Set.Ici 0, F r = c + ∫ s in (0 : ℝ)..r, g s) :
    ContDiffOn ℝ 1 F (Set.Ici 0) ∧ ∀ r ∈ Set.Ici 0, HasDerivWithinAt F (g r) (Set.Ici 0) r := by
  let G : ℝ → ℝ := fun s ↦ g (max s 0)
  have hG : Continuous G := hg.comp_continuous (continuous_id.max continuous_const)
    fun s ↦ le_max_right s 0
  have hd : ∀ r : ℝ, HasDerivAt (fun x ↦ c + ∫ s in (0 : ℝ)..x, G s) (G r) r := fun r ↦ by
    simpa only [zero_add] using
      (intervalIntegral.integral_hasStrictDerivAt_right (hG.intervalIntegrable 0 r)
        (hG.stronglyMeasurableAtFilter _ _) hG.continuousAt).hasDerivAt.const_add c
  have heq : ∀ r ∈ Set.Ici 0, F r = c + ∫ s in (0 : ℝ)..r, G s := fun r (hr : 0 ≤ r) ↦ by
    rw [hF r hr]; congr 1; exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le hr] at hs; dsimp only [G]; rw [max_eq_left hs.1]
  have hc1 : ContDiff ℝ 1 (fun x ↦ c + ∫ s in (0 : ℝ)..x, G s) :=
    contDiff_one_iff_deriv.2 ⟨fun r ↦ (hd r).differentiableAt,
      by rwa [funext fun r ↦ (hd r).deriv]⟩
  refine ⟨hc1.contDiffOn.congr heq, fun r hr ↦ ?_⟩
  have hdr := (hd r).hasDerivWithinAt (s := Set.Ici 0)
  dsimp only [G] at hdr; rw [max_eq_left hr] at hdr; exact hdr.congr heq (heq r hr)

/-- `C^1([0, \infty))` regularity of `massFunction \rho` for continuous `\rho` on `[0, \infty)`. -/
theorem contDiffOn_massFunction {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Set.Ici 0)) :
    ContDiffOn ℝ 1 (massFunction ρ) (Set.Ici 0) :=
  (contDiffOn_and_hasDerivWithinAt_Ici (g := fun s ↦ 4 * Real.pi * (s ^ 2 * ρ s)) 0
    (continuousOn_const.mul ((continuousOn_pow 2).mul hρ)) fun r _ ↦ by
      rw [massFunction_def, zero_add, ← intervalIntegral.integral_const_mul]).1
/-- One-sided derivative of `massFunction \rho` on `[0, \infty)`. -/
theorem hasDerivWithinAt_massFunction_Ici {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Set.Ici 0)) {r : ℝ}
    (hr : r ∈ Set.Ici 0) :
    HasDerivWithinAt (massFunction ρ) (4 * Real.pi * r ^ 2 * ρ r) (Set.Ici 0) r := by
  rw [mul_assoc]; exact (contDiffOn_and_hasDerivWithinAt_Ici (F := massFunction ρ)
    (g := fun s ↦ 4 * Real.pi * (s ^ 2 * ρ s)) 0
    (continuousOn_const.mul ((continuousOn_pow 2).mul hρ)) fun x _ ↦ by
      rw [massFunction_def, zero_add, ← intervalIntegral.integral_const_mul]).2 r hr
/-- Two-sided derivative `m'(r) = 4 \pi r^2 \rho(r)` for `r > 0`. -/
theorem hasDerivAt_massFunction {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Set.Ici 0)) {r : ℝ}
    (hr : 0 < r) : HasDerivAt (massFunction ρ) (4 * Real.pi * r ^ 2 * ρ r) r :=
  (hasDerivWithinAt_massFunction_Ici hρ hr.le).hasDerivAt (Ici_mem_nhds hr)
/-- Constant exterior mass `m(r) = m(R_\ast)` for `r \ge R_\ast` when `\rho = 0` on
`[R_\ast, \infty)`. -/
theorem massFunction_eq_of_ge {ρ : ℝ → ℝ} {Rstar : ℝ} (hR : 0 ≤ Rstar)
    (hρ : ContinuousOn ρ (Set.Ici 0)) (hρ_ext : ∀ s ≥ Rstar, ρ s = 0) {r : ℝ} (hr : Rstar ≤ r) :
    massFunction ρ r = massFunction ρ Rstar := by
  have hg : ContinuousOn (fun s : ℝ ↦ s ^ 2 * ρ s) (Set.Ici 0) := (continuousOn_pow 2).mul hρ
  have hi1 : IntervalIntegrable (fun s : ℝ ↦ s ^ 2 * ρ s) volume 0 Rstar :=
    (hg.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hR
  have hi2 : IntervalIntegrable (fun s : ℝ ↦ s ^ 2 * ρ s) volume Rstar r :=
    (hg.mono fun x (hx : x ∈ Set.Icc Rstar r) ↦ hR.trans hx.1).intervalIntegrable_of_Icc hr
  rw [massFunction_def, massFunction_def]; congr 1
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have htail : ∫ s in Rstar..r, s ^ 2 * ρ s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun s hs ↦ by
      rw [Set.uIcc_of_le hr] at hs; dsimp only; rw [hρ_ext s hs.1, mul_zero]]
    exact intervalIntegral.integral_zero
  rw [htail, add_zero]
/-- Regular-center limit `m(r) / r^2 \to 0` as `r \to 0^+`. -/
theorem tendsto_massFunction_div_sq_nhdsGE_zero {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Set.Ici 0)) :
    Tendsto (fun s : ℝ ↦ if s = 0 then 0 else massFunction ρ s / s ^ 2) (𝓝[≥] 0) (𝓝 0) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hρ.mono (Icc_subset_Ici_self : Set.Icc (0 : ℝ) 1 ⊆ Set.Ici 0)); set B : ℝ := max M 0
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |(if s = 0 then 0 else massFunction ρ s / s ^ 2)| ≤ 4 * Real.pi * B * s := by
    intro s ⟨hs0, hs1⟩; rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · simp
    · simp only [hs_pos.ne', ↓reduceIte]
      rw [abs_div, abs_of_pos (sq_pos_of_pos hs_pos), div_le_iff₀ (sq_pos_of_pos hs_pos),
        massFunction_def, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi)]
      have hint_bd : ‖∫ t in (0 : ℝ)..s, t ^ 2 * ρ t‖ ≤ (s ^ 2 * B) * |s - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
        rw [Set.uIoc_of_le hs_pos.le] at ht; rw [norm_mul, Real.norm_of_nonneg (sq_nonneg t)]
        exact mul_le_mul (pow_le_pow_left₀ ht.1.le ht.2 2)
          ((hM t ⟨ht.1.le, ht.2.trans hs1⟩).trans (le_max_left M 0)) (norm_nonneg _) (sq_nonneg s)
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos hs_pos] at hint_bd; nlinarith [Real.pi_pos]
  have hlim_rhs : Tendsto (fun s : ℝ ↦ 4 * Real.pi * B * s) (𝓝[≥] 0) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ ↦ 4 * Real.pi * B * s) := continuous_const.mul continuous_id
    simpa only [ContinuousWithinAt, mul_zero] using hc.continuousWithinAt (s := Set.Ici 0) (x := 0)
  refine squeeze_zero_norm' ?_ hlim_rhs; filter_upwards [Icc_mem_nhdsGE zero_lt_one] with s hs
  simpa only [Real.norm_eq_abs] using hbound s hs
private lemma continuousOn_massFunction_div_sq {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Set.Ici 0)) :
    ContinuousOn (fun s : ℝ ↦ if s = 0 then 0 else massFunction ρ s / s ^ 2) (Set.Ici 0) := by
  intro r (hr : 0 ≤ r); rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simpa only [ContinuousWithinAt, ↓reduceIte] using tendsto_massFunction_div_sq_nhdsGE_zero hρ
  · have hcont_at : ContinuousAt (fun s : ℝ ↦ massFunction ρ s / s ^ 2) r :=
      ((hasDerivAt_massFunction hρ hr_pos).continuousAt).div
        (continuous_pow 2).continuousAt (pow_ne_zero 2 hr_pos.ne')
    refine (hcont_at.congr ?_).continuousWithinAt
    filter_upwards [Ioi_mem_nhds hr_pos] with s (hs : 0 < s); simp only [hs.ne', ↓reduceIte]
/-- One-sided derivative of `compactnessRatio (massFunction \rho)` on `[0, \infty)`. -/
theorem hasDerivWithinAt_compactnessRatio_Ici {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Set.Ici 0))
    {r : ℝ} (hr : r ∈ Set.Ici 0) : HasDerivWithinAt (compactnessRatio (massFunction ρ))
      (8 * Real.pi * r * ρ r - 2 * (if r = 0 then 0 else massFunction ρ r / r ^ 2))
      (Set.Ici 0) r := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp only [mul_zero, zero_mul, ↓reduceIte, sub_zero, hasDerivWithinAt_iff_tendsto_slope]
    have hlim := (tendsto_massFunction_div_sq_nhdsGE_zero hρ).const_mul 2; rw [mul_zero] at hlim
    refine (hlim.mono_left (nhdsWithin_mono 0 (sdiff_subset : Set.Ici (0 : ℝ) \ {0} ⊆ _))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs_mem; have hs : s ≠ 0 := hs_mem.2
    simp only [slope_def_field, sub_zero, compactnessRatio_def, hs, ↓reduceIte]; field_simp [hs]
  · simp only [hr_pos.ne', ↓reduceIte]
    have hd_quot : HasDerivAt (fun s ↦ 2 * massFunction ρ s / s)
        (8 * Real.pi * r * ρ r - 2 * (massFunction ρ r / r ^ 2)) r :=
      (((hasDerivAt_massFunction hρ hr_pos).const_mul 2).div (hasDerivAt_id' r)
        hr_pos.ne').congr_deriv (by field_simp [hr_pos.ne']; ring)
    exact (hd_quot.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
      compactnessRatio_eq_div (massFunction ρ) s)).hasDerivWithinAt
/-- Regular-center limit `compactnessRatio (massFunction \rho) r \to 0` as `r \to 0^+`. -/
theorem tendsto_compactnessRatio_nhdsGE_zero {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Set.Ici 0)) :
    Tendsto (compactnessRatio (massFunction ρ)) (𝓝[≥] 0) (𝓝 0) := by
  simpa only [ContinuousWithinAt, compactnessRatio_zero] using
    (hasDerivWithinAt_compactnessRatio_Ici hρ le_rfl).continuousWithinAt
/-- `C^1([0, \infty))` regularity of `compactnessRatio (massFunction \rho)`. -/
theorem contDiffOn_compactnessRatio {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Set.Ici 0)) :
    ContDiffOn ℝ 1 (compactnessRatio (massFunction ρ)) (Set.Ici 0) := by
  let q' : ℝ → ℝ := fun s ↦
    8 * Real.pi * s * ρ s - 2 * (if s = 0 then 0 else massFunction ρ s / s ^ 2)
  have hq' : ContinuousOn q' (Set.Ici 0) := ((continuousOn_const.mul continuousOn_id).mul hρ).sub
    (continuousOn_const.mul (continuousOn_massFunction_div_sq hρ))
  refine (contDiffOn_and_hasDerivWithinAt_Ici 0 hq' fun r (hr : 0 ≤ r) ↦ ?_).1
  have hcont_q : ContinuousOn (compactnessRatio (massFunction ρ)) (Set.Icc 0 r) :=
    fun s hs ↦ (hasDerivWithinAt_compactnessRatio_Ici hρ hs.1).continuousWithinAt.mono
      Icc_subset_Ici_self
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hcont_q
    (fun s hs ↦ (hasDerivWithinAt_compactnessRatio_Ici hρ hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
    (hq'.mono Icc_subset_Ici_self |>.intervalIntegrable_of_Icc hr)
  rw [compactnessRatio_zero, sub_zero] at hftc; rw [zero_add, hftc]
/-- `C^1([0, \infty))` regularity of `metricLambda (massFunction \rho)` under `2 m(r) / r < 1`. -/
theorem contDiffOn_metricLambda {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Set.Ici 0))
    (hcomp : ∀ r ∈ Set.Ici 0, compactnessRatio (massFunction ρ) r < 1) :
    ContDiffOn ℝ 1 (metricLambda (massFunction ρ)) (Set.Ici 0) := by
  rw [funext (metricLambda_def _)]
  exact contDiffOn_const.mul ((contDiffOn_const.sub (contDiffOn_compactnessRatio hρ)).log
    fun r hr ↦ (sub_pos.2 (hcomp r hr)).ne')
/-- One-sided derivative of `metricLambda (massFunction \rho)` on `[0, \infty)`. -/
theorem hasDerivWithinAt_metricLambda_Ici {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Set.Ici 0))
    {r : ℝ} (hr : r ∈ Set.Ici 0) (hcomp : compactnessRatio (massFunction ρ) r < 1) :
    HasDerivWithinAt (metricLambda (massFunction ρ))
      ((4 * Real.pi * r * ρ r - (if r = 0 then 0 else massFunction ρ r / r ^ 2)) /
        (1 - compactnessRatio (massFunction ρ) r)) (Set.Ici 0) r := by
  have hsub : HasDerivWithinAt (fun s ↦ 1 - compactnessRatio (massFunction ρ) s)
      (-(8 * Real.pi * r * ρ r - 2 * (if r = 0 then 0 else massFunction ρ r / r ^ 2)))
      (Set.Ici 0) r := by
    simpa only [zero_sub] using (hasDerivWithinAt_compactnessRatio_Ici hρ hr).const_sub 1
  have hlog := (hsub.log (sub_pos.2 hcomp).ne').const_mul (-(1 / 2 : ℝ))
  rw [(funext (metricLambda_def _)).symm] at hlog
  exact hlog.congr_deriv (by field_simp [(sub_pos.2 hcomp).ne']; ring)
/-- Two-sided derivative of `metricLambda (massFunction \rho)` (`r > 0`, `2 m(r) / r < 1`). -/
theorem hasDerivAt_metricLambda {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Set.Ici 0)) {r : ℝ}
    (hr : 0 < r) (hcomp : compactnessRatio (massFunction ρ) r < 1) :
    HasDerivAt (metricLambda (massFunction ρ))
      ((4 * Real.pi * r * ρ r - massFunction ρ r / r ^ 2) /
        (1 - compactnessRatio (massFunction ρ) r)) r := by
  simpa only [hr.ne', ↓reduceIte] using
    (hasDerivWithinAt_metricLambda_Ici hρ hr.le hcomp).hasDerivAt (Ici_mem_nhds hr)
/-- First Einstein field equation `e^{-2 \lambda} (2 r \lambda' - 1) + 1 = 8 \pi r^2 \rho(r)` on
`[0, \infty)`. -/
theorem einsteinField1_derivWithin_Ici {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Set.Ici 0))
    {r : ℝ} (hr : r ∈ Set.Ici 0) (hcomp : compactnessRatio (massFunction ρ) r < 1) :
    Real.exp (-2 * metricLambda (massFunction ρ) r) *
        (2 * r * derivWithin (metricLambda (massFunction ρ)) (Set.Ici 0) r - 1) + 1 =
      8 * Real.pi * r ^ 2 * ρ r := by
  rw [exp_neg_two_mul_metricLambda hcomp,
    (hasDerivWithinAt_metricLambda_Ici hρ hr hcomp).derivWithin ((uniqueDiffOn_Ici 0) r hr)]
  have hden : 1 - compactnessRatio (massFunction ρ) r ≠ 0 := (sub_pos.2 hcomp).ne'
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · simp only [hr_pos.ne', ↓reduceIte]; rw [compactnessRatio_eq_div] at hden ⊢
    have hsub_ne : r - 2 * massFunction ρ r ≠ 0 := by
      have hlt : 2 * massFunction ρ r / r < 1 := by rwa [compactnessRatio_eq_div] at hcomp
      linarith [(div_lt_one hr_pos).1 hlt]
    field_simp [hden, hsub_ne, hr_pos.ne']; ring
/-- First Einstein field equation `e^{-2 \lambda} (2 r \lambda' - 1) + 1 = 8 \pi r^2 \rho(r)`
for `r > 0`. -/
theorem einsteinField1_deriv {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Set.Ici 0)) {r : ℝ}
    (hr : 0 < r) (hcomp : compactnessRatio (massFunction ρ) r < 1) :
    Real.exp (-2 * metricLambda (massFunction ρ) r) *
        (2 * r * deriv (metricLambda (massFunction ρ)) r - 1) + 1 =
      8 * Real.pi * r ^ 2 * ρ r := by
  have hd := hasDerivAt_metricLambda hρ hr hcomp
  rw [hd.deriv, ← hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) r hr.le)]
  exact einsteinField1_derivWithin_Ici hρ hr.le hcomp
private lemma tendsto_log_one_sub_div_atTop (c : ℝ) :
    Tendsto (fun s : ℝ ↦ Real.log (1 - c / s)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun s : ℝ ↦ (1 : ℝ) - c * s⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (by simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul c)
  simpa only [div_eq_mul_inv, sub_zero, Real.log_one] using h0.log (by norm_num)
/-- Asymptotic flatness `\lim_{r \to \infty} \lambda(r) = 0` when `m(r) = M` for `r \ge R_\ast`. -/
theorem tendsto_metricLambda_atTop {m : ℝ → ℝ} {Rstar M : ℝ} (hM : ∀ r ≥ Rstar, m r = M) :
    Tendsto (metricLambda m) atTop (𝓝 0) := by
  have hlim : Tendsto (fun r : ℝ ↦ -(1 / 2 : ℝ) * Real.log (1 - 2 * M / r)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_log_one_sub_div_atTop (2 * M)).const_mul (-(1 / 2 : ℝ))
  refine hlim.congr' ?_; filter_upwards [Ici_mem_atTop Rstar] with r hr
  rw [metricLambda_def, compactnessRatio_eq_div, hM r hr]
private noncomputable def muIntegrand (m p : ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 - compactnessRatio m s)⁻¹ * ((if s = 0 then 0 else m s / s ^ 2) + 4 * Real.pi * s * p s)
private lemma eqOn_muIntegrand_exterior {ρ p : ℝ → ℝ} {Rstar r : ℝ} (hR : 0 < Rstar)
    (hρ : ContinuousOn ρ (Set.Ici 0)) (hρ_ext : ∀ s ≥ Rstar, ρ s = 0)
    (hp_ext : ∀ s ≥ Rstar, p s = 0) (hr : Rstar ≤ r) :
    EqOn (muIntegrand (massFunction ρ) p)
      (fun s ↦ (1 - 2 * massFunction ρ Rstar / s)⁻¹ * (massFunction ρ Rstar / s ^ 2))
      (Set.Ioi r) := fun s (hs : r < s) ↦ by
  have hs_ge : Rstar ≤ s := hr.trans hs.le; have hs_pos : 0 < s := (hR.trans_le hr).trans hs
  dsimp only [muIntegrand]
  simp only [hs_pos.ne', ↓reduceIte, massFunction_eq_of_ge hR.le hρ hρ_ext hs_ge,
    compactnessRatio_eq_div, hp_ext s hs_ge, mul_zero, add_zero]
private lemma schwarzschild_tail_integral {M r : ℝ} (hr : 0 < r) (hMr : 2 * M / r < 1) :
    IntegrableOn (fun s : ℝ ↦ (1 - 2 * M / s)⁻¹ * (M / s ^ 2)) (Set.Ioi r) ∧
      (∫ s in Set.Ioi r, (1 - 2 * M / s)⁻¹ * (M / s ^ 2)) =
        -(1 / 2) * Real.log (1 - 2 * M / r) := by
  let H : ℝ → ℝ := fun s ↦ (1 / 2) * Real.log (1 - 2 * M / s)
  let g : ℝ → ℝ := fun s ↦ (1 - 2 * M / s)⁻¹ * (M / s ^ 2)
  have h2M_lt_r : 2 * M < r := (div_lt_one hr).1 hMr
  have hsub_pos : ∀ s ∈ Set.Ici r, 0 < 1 - 2 * M / s := fun s (hs : r ≤ s) ↦
    sub_pos.2 ((div_lt_one (hr.trans_le hs)).2 (h2M_lt_r.trans_le hs))
  have hderiv : ∀ s ∈ Set.Ici r, HasDerivAt H (g s) s := fun s hs ↦ by
    have hs_pos : 0 < s := hr.trans_le hs
    have hq : HasDerivAt (fun x : ℝ ↦ 1 - 2 * M / x) (2 * M / s ^ 2) s := by
      have hd := ((hasDerivAt_inv hs_pos.ne').const_mul (2 * M)).const_sub 1
      simpa only [div_eq_mul_inv, zero_sub, mul_neg, neg_neg, inv_pow] using hd
    exact ((hq.log (hsub_pos s hs).ne').const_mul (1 / 2 : ℝ)).congr_deriv
      (by dsimp only [g]; field_simp [(hsub_pos s hs).ne'])
  have hlim : Tendsto H atTop (𝓝 0) := by
    simpa only [H, mul_zero] using (tendsto_log_one_sub_div_atTop (2 * M)).const_mul (1 / 2 : ℝ)
  rcases le_or_gt 0 M with hM | hM
  · have hg_nonneg : ∀ s ∈ Set.Ioi r, 0 ≤ g s := fun s (hs : r < s) ↦
      mul_nonneg (inv_nonneg.2 (hsub_pos s hs.le).le) (div_nonneg hM (sq_nonneg s))
    refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hg_nonneg hlim, ?_⟩
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg_nonneg hlim]; dsimp only [H]; ring
  · have hg_nonpos : ∀ s ∈ Set.Ioi r, g s ≤ 0 := fun s (hs : r < s) ↦
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (hsub_pos s hs.le).le)
        (div_nonpos_of_nonpos_of_nonneg hM.le (sq_nonneg s))
    refine ⟨integrableOn_Ioi_deriv_of_nonpos' hderiv hg_nonpos hlim, ?_⟩
    rw [integral_Ioi_of_hasDerivAt_of_nonpos' hderiv hg_nonpos hlim]; dsimp only [H]; ring

/-- Explicit Schwarzschild exterior potential `\mu(r) = \frac{1}{2} \log(1 - 2 m(R_\ast) / r)`
for `r \ge R_\ast > 0`. -/
theorem metricMu_eq_schwarzschild_of_ge {ρ p : ℝ → ℝ} {Rstar : ℝ} (hR : 0 < Rstar)
    (hρ : ContinuousOn ρ (Set.Ici 0)) (hρ_ext : ∀ s ≥ Rstar, ρ s = 0)
    (hp_ext : ∀ s ≥ Rstar, p s = 0)
    (hcomp : compactnessRatio (massFunction ρ) Rstar < 1) {r : ℝ} (hr : Rstar ≤ r) :
    metricMu (massFunction ρ) p r = (1 / 2) * Real.log (1 - 2 * massFunction ρ Rstar / r) := by
  have hr_pos : 0 < r := hR.trans_le hr; have hMr : 2 * massFunction ρ Rstar / r < 1 := by
    rw [compactnessRatio_eq_div] at hcomp
    exact (div_lt_one hr_pos).2 (((div_lt_one hR).1 hcomp).trans_le hr)
  rw [metricMu_def]; change -(∫ s in Set.Ioi r, muIntegrand (massFunction ρ) p s) = _
  rw [setIntegral_congr_fun measurableSet_Ioi (eqOn_muIntegrand_exterior hR hρ hρ_ext hp_ext hr),
    (schwarzschild_tail_integral hr_pos hMr).2]; ring
/-- Exterior exponential lapse identity `e^{\mu(r)} = \sqrt{1 - 2 m(R_\ast) / r}`
for `r \ge R_\ast > 0`. -/
theorem exp_metricMu_eq_sqrt_of_ge {ρ p : ℝ → ℝ} {Rstar : ℝ} (hR : 0 < Rstar)
    (hρ : ContinuousOn ρ (Set.Ici 0)) (hρ_ext : ∀ s ≥ Rstar, ρ s = 0)
    (hp_ext : ∀ s ≥ Rstar, p s = 0)
    (hcomp : compactnessRatio (massFunction ρ) Rstar < 1) {r : ℝ} (hr : Rstar ≤ r) :
    Real.exp (metricMu (massFunction ρ) p r) =
      Real.sqrt (1 - 2 * massFunction ρ Rstar / r) := by
  have hr_pos : 0 < r := hR.trans_le hr; have hpos : 0 < 1 - 2 * massFunction ρ Rstar / r := by
    rw [compactnessRatio_eq_div] at hcomp
    exact sub_pos.2 ((div_lt_one hr_pos).2 (((div_lt_one hR).1 hcomp).trans_le hr))
  rw [metricMu_eq_schwarzschild_of_ge hR hρ hρ_ext hp_ext hcomp hr, Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos hpos, mul_comm]
/-- Asymptotic flatness `\lim_{r \to \infty} \mu(r) = 0` for compactly supported matter. -/
theorem tendsto_metricMu_atTop {ρ p : ℝ → ℝ} {Rstar : ℝ} (hR : 0 < Rstar)
    (hρ : ContinuousOn ρ (Set.Ici 0)) (hρ_ext : ∀ s ≥ Rstar, ρ s = 0)
    (hp_ext : ∀ s ≥ Rstar, p s = 0) (hcomp : compactnessRatio (massFunction ρ) Rstar < 1) :
    Tendsto (metricMu (massFunction ρ) p) atTop (𝓝 0) := by
  have hlim : Tendsto (fun r : ℝ ↦ (1 / 2 : ℝ) *
      Real.log (1 - 2 * massFunction ρ Rstar / r)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_log_one_sub_div_atTop (2 * massFunction ρ Rstar)).const_mul (1 / 2 : ℝ)
  refine hlim.congr' ?_; filter_upwards [Ici_mem_atTop Rstar] with r hr
  exact (metricMu_eq_schwarzschild_of_ge hR hρ hρ_ext hp_ext hcomp hr).symm
private lemma metricMu_c1_and_derivWithin {ρ p : ℝ → ℝ} {Rstar : ℝ} (hR : 0 < Rstar)
    (hρ : ContinuousOn ρ (Set.Ici 0)) (hp : ContinuousOn p (Set.Ici 0))
    (hρ_ext : ∀ s ≥ Rstar, ρ s = 0) (hp_ext : ∀ s ≥ Rstar, p s = 0)
    (hcomp : ∀ s ∈ Set.Ici 0, compactnessRatio (massFunction ρ) s < 1) :
    ContDiffOn ℝ 1 (metricMu (massFunction ρ) p) (Set.Ici 0) ∧ ∀ r ∈ Set.Ici 0,
      HasDerivWithinAt (metricMu (massFunction ρ) p) (muIntegrand (massFunction ρ) p r)
        (Set.Ici 0) r := by
  have hcont : ContinuousOn (muIntegrand (massFunction ρ) p) (Set.Ici 0) :=
    ((continuousOn_const.sub (contDiffOn_compactnessRatio hρ).continuousOn).inv₀ fun s hs ↦
      (sub_pos.2 (hcomp s hs)).ne').mul ((continuousOn_massFunction_div_sq hρ).add
        ((continuousOn_const.mul continuousOn_id).mul hp))
  have hMR : 2 * massFunction ρ Rstar / Rstar < 1 := by
    simpa only [compactnessRatio_eq_div] using hcomp Rstar hR.le
  have hint_tail : IntegrableOn (muIntegrand (massFunction ρ) p) (Set.Ioi Rstar) :=
    (schwarzschild_tail_integral hR hMR).1.congr_fun
      (eqOn_muIntegrand_exterior hR hρ hρ_ext hp_ext le_rfl).symm measurableSet_Ioi
  have hint_head : IntegrableOn (muIntegrand (massFunction ρ) p) (Set.Ioc 0 Rstar) :=
    (hcont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint0 : IntegrableOn (muIntegrand (massFunction ρ) p) (Set.Ioi 0) :=
    Ioc_union_Ioi_eq_Ioi hR.le ▸ hint_head.union hint_tail
  refine contDiffOn_and_hasDerivWithinAt_Ici
    (-(∫ s in Set.Ioi (0 : ℝ), muIntegrand (massFunction ρ) p s)) hcont fun r hr ↦ ?_
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi' hint0 (hint0.mono_set (Ioi_subset_Ioi hr))
  rw [metricMu_def]; change -(∫ s in Set.Ioi r, muIntegrand (massFunction ρ) p s) = _; linarith
/-- `C^1([0, \infty))` regularity of `metricMu (massFunction \rho) p`. -/
theorem contDiffOn_metricMu {ρ p : ℝ → ℝ} {Rstar : ℝ} (hR : 0 < Rstar)
    (hρ : ContinuousOn ρ (Set.Ici 0)) (hp : ContinuousOn p (Set.Ici 0))
    (hρ_ext : ∀ s ≥ Rstar, ρ s = 0) (hp_ext : ∀ s ≥ Rstar, p s = 0)
    (hcomp : ∀ s ∈ Set.Ici 0, compactnessRatio (massFunction ρ) s < 1) :
    ContDiffOn ℝ 1 (metricMu (massFunction ρ) p) (Set.Ici 0) :=
  (metricMu_c1_and_derivWithin hR hρ hp hρ_ext hp_ext hcomp).1
/-- One-sided derivative of `metricMu` on `[0, \infty)` (vanishing at `r = 0`). -/
theorem hasDerivWithinAt_metricMu_Ici {ρ p : ℝ → ℝ} {Rstar : ℝ} (hR : 0 < Rstar)
    (hρ : ContinuousOn ρ (Set.Ici 0)) (hp : ContinuousOn p (Set.Ici 0))
    (hρ_ext : ∀ s ≥ Rstar, ρ s = 0) (hp_ext : ∀ s ≥ Rstar, p s = 0)
    (hcomp : ∀ s ∈ Set.Ici 0, compactnessRatio (massFunction ρ) s < 1)
    {r : ℝ} (hr : r ∈ Set.Ici 0) :
    HasDerivWithinAt (metricMu (massFunction ρ) p)
      (Real.exp (2 * metricLambda (massFunction ρ) r) *
        ((if r = 0 then 0 else massFunction ρ r / r ^ 2) + 4 * Real.pi * r * p r))
      (Set.Ici 0) r := by
  rw [exp_two_mul_metricLambda (hcomp r hr)]
  exact (metricMu_c1_and_derivWithin hR hρ hp hρ_ext hp_ext hcomp).2 r hr
/-- Two-sided derivative `\mu'(r) = e^{2 \lambda(r)} (m(r) / r^2 + 4 \pi r p(r))` for `r > 0`. -/
theorem hasDerivAt_metricMu {ρ p : ℝ → ℝ} {Rstar : ℝ} (hR : 0 < Rstar)
    (hρ : ContinuousOn ρ (Set.Ici 0)) (hp : ContinuousOn p (Set.Ici 0))
    (hρ_ext : ∀ s ≥ Rstar, ρ s = 0) (hp_ext : ∀ s ≥ Rstar, p s = 0)
    (hcomp : ∀ s ∈ Set.Ici 0, compactnessRatio (massFunction ρ) s < 1) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (metricMu (massFunction ρ) p) (Real.exp (2 * metricLambda (massFunction ρ) r) *
      (massFunction ρ r / r ^ 2 + 4 * Real.pi * r * p r)) r := by
  simpa only [hr.ne', ↓reduceIte] using
    (hasDerivWithinAt_metricMu_Ici hR hρ hp hρ_ext hp_ext hcomp hr.le).hasDerivAt (Ici_mem_nhds hr)
/-- Exponential lapse ODE
`\frac{d}{dr} e^{\mu(r)} = e^{\mu(r) + 2 \lambda(r)} (m(r)/r^2 + 4 \pi r p(r))` (`r > 0`). -/
theorem hasDerivAt_exp_metricMu {ρ p : ℝ → ℝ} {Rstar : ℝ} (hR : 0 < Rstar)
    (hρ : ContinuousOn ρ (Set.Ici 0)) (hp : ContinuousOn p (Set.Ici 0))
    (hρ_ext : ∀ s ≥ Rstar, ρ s = 0) (hp_ext : ∀ s ≥ Rstar, p s = 0)
    (hcomp : ∀ s ∈ Set.Ici 0, compactnessRatio (massFunction ρ) s < 1) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s ↦ Real.exp (metricMu (massFunction ρ) p s))
      (Real.exp (metricMu (massFunction ρ) p r + 2 * metricLambda (massFunction ρ) r) *
        (massFunction ρ r / r ^ 2 + 4 * Real.pi * r * p r)) r := by
  refine ((hasDerivAt_metricMu hR hρ hp hρ_ext hp_ext hcomp hr).exp).congr_deriv ?_
  rw [Real.exp_add]; ring
/-- Second Einstein field equation `e^{-2 \lambda} (2 r \mu' + 1) - 1 = 8 \pi r^2 p(r)` on
`[0, \infty)`. -/
theorem einsteinField2_derivWithin_Ici {ρ p : ℝ → ℝ} {Rstar : ℝ} (hR : 0 < Rstar)
    (hρ : ContinuousOn ρ (Set.Ici 0)) (hp : ContinuousOn p (Set.Ici 0))
    (hρ_ext : ∀ s ≥ Rstar, ρ s = 0) (hp_ext : ∀ s ≥ Rstar, p s = 0)
    (hcomp : ∀ s ∈ Set.Ici 0, compactnessRatio (massFunction ρ) s < 1)
    {r : ℝ} (hr : r ∈ Set.Ici 0) :
    Real.exp (-2 * metricLambda (massFunction ρ) r) *
        (2 * r * derivWithin (metricMu (massFunction ρ) p) (Set.Ici 0) r + 1) - 1 =
      8 * Real.pi * r ^ 2 * p r := by
  have hd := (hasDerivWithinAt_metricMu_Ici hR hρ hp hρ_ext hp_ext hcomp hr).derivWithin
    ((uniqueDiffOn_Ici 0) r hr)
  rw [hd, exp_neg_two_mul_metricLambda (hcomp r hr), exp_two_mul_metricLambda (hcomp r hr)]
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · simp only [hr_pos.ne', ↓reduceIte]
    have hden : 1 - 2 * massFunction ρ r / r ≠ 0 := by
      simpa only [compactnessRatio_eq_div] using (sub_pos.2 (hcomp r hr)).ne'
    have hsub_ne : r - 2 * massFunction ρ r ≠ 0 := by
      have hlt : 2 * massFunction ρ r / r < 1 := by
        simpa only [compactnessRatio_eq_div] using hcomp r hr
      linarith [(div_lt_one hr_pos).1 hlt]
    rw [compactnessRatio_eq_div]; field_simp [hden, hsub_ne, hr_pos.ne']; ring
/-- Second Einstein field equation `e^{-2 \lambda} (2 r \mu' + 1) - 1 = 8 \pi r^2 p(r)` for
`r > 0`. -/
theorem einsteinField2_deriv {ρ p : ℝ → ℝ} {Rstar : ℝ} (hR : 0 < Rstar)
    (hρ : ContinuousOn ρ (Set.Ici 0)) (hp : ContinuousOn p (Set.Ici 0))
    (hρ_ext : ∀ s ≥ Rstar, ρ s = 0) (hp_ext : ∀ s ≥ Rstar, p s = 0)
    (hcomp : ∀ s ∈ Set.Ici 0, compactnessRatio (massFunction ρ) s < 1) {r : ℝ} (hr : 0 < r) :
    Real.exp (-2 * metricLambda (massFunction ρ) r) *
        (2 * r * deriv (metricMu (massFunction ρ) p) r + 1) - 1 =
      8 * Real.pi * r ^ 2 * p r := by
  have hd := hasDerivAt_metricMu hR hρ hp hρ_ext hp_ext hcomp hr
  rw [hd.deriv, ← hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) r hr.le)]
  exact einsteinField2_derivWithin_Ici hR hρ hp hρ_ext hp_ext hcomp hr.le
end EinsteinMetricCalculus

/-! ### Part 5: Non-vacuity and sharpness witnesses -/

section Witnesses
/-- Non-degeneracy witness for 3D spherical phase-space coordinates. -/
theorem exists_radialMomentum_pos_and_angMomentumSq_pos :
    ∃ x v : EuclideanSpace ℝ (Fin 3),
      x ≠ 0 ∧ 0 < radialMomentum x v ∧ 0 < angMomentumSq x v := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hne_idx : (0 : Fin 3) ≠ Fin.last 2 := by decide
  have horth : inner ℝ e₀ stdAxis3 = 0 := by
    dsimp only [e₀, stdAxis3]
    simp only [EuclideanSpace.inner_single_left, PiLp.single_apply, hne_idx, ↓reduceIte, mul_zero]
  have hin : inner ℝ stdAxis3 (e₀ + stdAxis3) = 1 := by
    rw [inner_add_right, real_inner_comm e₀ stdAxis3, horth, zero_add,
      real_inner_self_eq_norm_sq, norm_stdAxis3, one_pow]
  refine ⟨stdAxis3, e₀ + stdAxis3, ?_, ?_, ?_⟩
  · intro h0; have := norm_stdAxis3; rw [h0, norm_zero] at this; norm_num at this
  · rw [radialMomentum_eq_div, hin, norm_stdAxis3, div_one]; exact zero_lt_one
  · have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    have hnorm_v : ‖e₀ + stdAxis3‖ ^ 2 = 2 := by
      rw [norm_add_sq_real, horth, mul_zero, add_zero, he₀_norm, norm_stdAxis3]; norm_num
    rw [angMomentumSq_def, norm_stdAxis3, hnorm_v, hin]; norm_num
/-- Non-vacuity witness on `\Xi_1`: `variationalChi 1 1 1 1 \in \Xi_1` has energy density `1` and
satisfies the dominant-energy trace bound. -/
theorem exists_mem_xiSet_pos_energyDensity_and_dominant_energy :
    ∃ χ ∈ xiSet 1 1, energyDensity 1 χ = 1 ∧
        radialPressure 1 χ + 2 * tangentialPressure 1 χ ≤ energyDensity 1 χ := by
  have hmem := (mem_xiConstraintSet_iff.1
    (variationalChi_mem_xiConstraintSet one_pos one_pos 1 zero_le_one)).1
  refine ⟨variationalChi 1 1 1 1, hmem, energyDensity_variationalChi one_pos 1 one_pos zero_le_one,
    radialPressure_add_two_tangentialPressure_le_energyDensity one_pos (mem_xiSet_iff.1 hmem).1
      (integrable_particleWeight_mul_of_mem_xiSet one_pos one_pos hmem)⟩
/-- Non-vacuity witness for the Einstein--Schwarzschild metric system:
`\rho(s) = (16 \pi)^{-1} \max(1 - s, 0)` generates `m(1) = 1 / 48 > 0`, `2 m(r) / r < 1` on
`[0, \infty)`, `\mu(1) < 0`, and solves both Einstein field equations on `[0, \infty)`. -/
theorem exists_positive_mass_horizon_free_einstein_profile :
    ∃ ρ p : ℝ → ℝ, ContinuousOn ρ (Set.Ici 0) ∧ ContinuousOn p (Set.Ici 0) ∧
      (∀ s ≥ (1 : ℝ), ρ s = 0) ∧ (∀ s ≥ (1 : ℝ), p s = 0) ∧ 0 < massFunction ρ 1 ∧
      (∀ r ∈ Set.Ici 0, compactnessRatio (massFunction ρ) r < 1) ∧
      metricMu (massFunction ρ) p 1 < 0 ∧ ∀ r ∈ Set.Ici 0,
        Real.exp (-2 * metricLambda (massFunction ρ) r) *
          (2 * r * derivWithin (metricLambda (massFunction ρ)) (Set.Ici 0) r - 1) + 1 =
            8 * Real.pi * r ^ 2 * ρ r ∧
        Real.exp (-2 * metricLambda (massFunction ρ) r) *
          (2 * r * derivWithin (metricMu (massFunction ρ) p) (Set.Ici 0) r + 1) - 1 =
            8 * Real.pi * r ^ 2 * p r := by
  let ρ : ℝ → ℝ := fun s ↦ (1 / (16 * Real.pi)) * max (1 - s) 0; let p : ℝ → ℝ := fun _ ↦ 0
  have hρ_cont : Continuous ρ :=
    continuous_const.mul ((continuous_const.sub continuous_id).max continuous_const)
  have hρ_ext : ∀ s ≥ (1 : ℝ), ρ s = 0 := fun s hs ↦ by
    dsimp only [ρ]; rw [max_eq_right (by linarith), mul_zero]
  have hp_ext : ∀ s ≥ (1 : ℝ), p s = 0 := fun _ _ ↦ rfl
  have hm_formula : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      massFunction ρ r = (1 / 4) * (r ^ 3 / 3 - r ^ 4 / 4) := by
    intro r ⟨hr0, hr1⟩; let F : ℝ → ℝ := fun s ↦ s ^ 3 / 3 - s ^ 4 / 4
    have hF_deriv : ∀ s, HasDerivAt F (s ^ 2 - s ^ 3) s := fun s ↦
      (((hasDerivAt_pow 3 s).div_const 3).sub ((hasDerivAt_pow 4 s).div_const 4)).congr_deriv
        (by ring)
    have hint_eq : (∫ s in (0 : ℝ)..r, s ^ 2 * ρ s) =
        (1 / (16 * Real.pi)) * ∫ s in (0 : ℝ)..r, (s ^ 2 - s ^ 3) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hr0] at hs; dsimp only [ρ]
      rw [max_eq_left (by linarith [hs.2, hr1])]; ring
    rw [massFunction_def, hint_eq,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF_deriv s)
        (((continuous_pow 2).sub (continuous_pow 3)).intervalIntegrable 0 r)]
    dsimp only [F]; field_simp [Real.pi_pos.ne']; ring
  have hm1_pos : 0 < massFunction ρ 1 := by rw [hm_formula 1 ⟨zero_le_one, le_rfl⟩]; norm_num
  have hcomp : ∀ r ∈ Set.Ici 0, compactnessRatio (massFunction ρ) r < 1 := by
    intro r (hr0 : 0 ≤ r); rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · simp
    · rw [compactnessRatio_eq_div, div_lt_one hr_pos]; rcases le_or_gt r 1 with hr1 | hr1
      · rw [hm_formula r ⟨hr0, hr1⟩]; nlinarith [pow_nonneg hr0 3, sq_nonneg r]
      · rw [massFunction_eq_of_ge zero_le_one hρ_cont.continuousOn hρ_ext hr1.le,
          hm_formula 1 ⟨zero_le_one, le_rfl⟩]; linarith
  have hmu1_neg : metricMu (massFunction ρ) p 1 < 0 := by
    rw [metricMu_eq_schwarzschild_of_ge one_pos hρ_cont.continuousOn hρ_ext hp_ext
      (hcomp 1 zero_le_one) le_rfl, div_one]
    have hpos_arg : 0 < 1 - 2 * massFunction ρ 1 := by
      have := hcomp 1 zero_le_one; rw [compactnessRatio_eq_div, div_one] at this; linarith
    exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg hpos_arg (by linarith))
  refine ⟨ρ, p, hρ_cont.continuousOn, continuousOn_const, hρ_ext, hp_ext, hm1_pos, hcomp,
    hmu1_neg, fun r hr ↦ ⟨einsteinField1_derivWithin_Ici hρ_cont.continuousOn hr (hcomp r hr),
      einsteinField2_derivWithin_Ici one_pos hρ_cont.continuousOn continuousOn_const hρ_ext hp_ext
        hcomp hr⟩⟩
end Witnesses

end Papers.arxiv_2202_01835
