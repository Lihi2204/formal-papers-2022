module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Harpreet
   S. Dhillon, Leandros Tassiulas, "Fundamentals of Clustered Molecular Nanonetworks",
   arXiv:2208.14213 (v1), https://arxiv.org/abs/2208.14213. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_14213.DetectorDesign
public import Papers.arxiv_2208_14213.InterferenceModel

import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.PointProcess.Poisson.Construction

/-!
# Interference Characterization and Detector Characterization

This module formalizes Lemma 1, Appendix B, and the 3D Thomas cluster process (TCP) interference
expectation theorems of Azimi-Abarghouyi, Dhillon, and Tassiulas (`arXiv:2208.14213v1`, Section IV
and Appendix B) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and
re-exports the stochastic interference model from `Papers.arxiv_2208_14213.InterferenceModel`
and detector declarations (Eqs. (13), (17)–(18)) from `Papers.arxiv_2208_14213.DetectorDesign`.

## Main declarations

- `Papers.arxiv_2208_14213.expectedIntraClusterInterference`,
  `expectedInterClusterInterference`, `expectedTotalInterference`: closed-form expected
  intra-cluster, inter-cluster, and total interference (Lemma 1, Eqs. (14)–(16)).
- `Papers.arxiv_2208_14213.integral_intraClusterInterferenceRV`,
  `integral_interClusterInterferenceRV`, `integral_totalInterferenceRV`: general expectation
  identities via slot summation and Campbell disintegration via `integral_clusterShotNoise` on
  `markedClusterLaw` (Lemma 1 & Appendix B, Eqs. (37)–(38)).
- `Papers.arxiv_2208_14213.interClusterProcessLaw_eq_markedClusterLaw`,
  `interClusterInterferenceRV_eq_clusterShotNoise`: direct connection of the marked
  inter-cluster Poisson cluster law and shot-noise random variable to `markedClusterLaw` and
  `clusterShotNoise`.
- `Papers.arxiv_2208_14213.expectedInterClusterInterference_tcp_pos`,
  `expectedInterClusterInterference_tcp_strictMono_intensity`,
  `expectedInterClusterInterference_tcp_strictMono_meanLevel`: strict positivity and strict
  monotonicity in parent intensity `λ_p` and constellation mean `(1/M) ∑ x_j` (Section IV).
- `Papers.arxiv_2208_14213.approxMlDetector_optimality_for_tcp`,
  `table1_interference_nonvacuous`: end-to-end 3D TCP approximate ML detector optimality and
  Table 1 non-vacuity witness.

## Source correspondence

- `Bio_Nano_SG_Revised.tex` (`arXiv:2208.14213v1`, Section IV &
  Appendix B): Lemma 1 Eqs. (14)–(16), Appendix B Eqs. (37)–(38), Section VI Table 1.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_14213

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

/-! ### 1. Lemma 1, Appendix B (Eqs. (14)–(16), (37)–(38)), and 3D TCP specializations -/

/-- Expected intra-cluster interference `𝔼{ℐ_L^{intra}}` (Lemma 1, Eq. (15)). -/
def expectedIntraClusterInterference {M : ℕ} (const : ModulationConstellation M)
    (fd0 : ℝ → ℝ) (r₀ D μ T : ℝ) (L : ℕ) : ℝ :=
  ((∑ j : Fin M, const.levels j) / ((M : ℝ) * ∫ y in Ioi r₀, fd0 y)) *
    ∫ y in Ioi r₀, fd0 y * ∑ i ∈ Finset.Icc 1 (L - 1), slotObservationProb r₀ D μ T L i y

/-- Unfolding lemma for `expectedIntraClusterInterference`. -/
theorem expectedIntraClusterInterference_def {M : ℕ} (const : ModulationConstellation M)
    (fd0 : ℝ → ℝ) (r₀ D μ T : ℝ) (L : ℕ) :
    expectedIntraClusterInterference const fd0 r₀ D μ T L =
      ((∑ j : Fin M, const.levels j) / ((M : ℝ) * ∫ y in Ioi r₀, fd0 y)) *
        ∫ y in Ioi r₀, fd0 y *
          ∑ i ∈ Finset.Icc 1 (L - 1), slotObservationProb r₀ D μ T L i y := by rfl

/-- Expected inter-cluster interference `𝔼{ℐ_L^{inter}}` (Lemma 1, Eq. (16)). -/
def expectedInterClusterInterference {M : ℕ} (const : ModulationConstellation M)
    (fd : ℝ → ℝ → ℝ) (lamP r₀ D μ T : ℝ) (L : ℕ) : ℝ :=
  ((4 * π * lamP * ∑ j : Fin M, const.levels j) / (M : ℝ)) *
    ∫ x in Ioi (2 * r₀),
      (x ^ 2 *
          ∫ y in Ioi r₀, fd x y * ∑ i ∈ Finset.Icc 1 L, slotObservationProb r₀ D μ T L i y) /
        ∫ y in Ioi r₀, fd x y

/-- Unfolding lemma for `expectedInterClusterInterference`. -/
theorem expectedInterClusterInterference_def {M : ℕ} (const : ModulationConstellation M)
    (fd : ℝ → ℝ → ℝ) (lamP r₀ D μ T : ℝ) (L : ℕ) :
    expectedInterClusterInterference const fd lamP r₀ D μ T L =
      ((4 * π * lamP * ∑ j : Fin M, const.levels j) / (M : ℝ)) * ∫ x in Ioi (2 * r₀),
        (x ^ 2 *
            ∫ y in Ioi r₀, fd x y * ∑ i ∈ Finset.Icc 1 L, slotObservationProb r₀ D μ T L i y) /
          ∫ y in Ioi r₀, fd x y := by rfl

/-- Total expected interference `𝔼{ℐ_L} = 𝔼{ℐ_L^{intra}} + 𝔼{ℐ_L^{inter}}` (Lemma 1, Eq. (14)). -/
def expectedTotalInterference {M : ℕ} (const : ModulationConstellation M)
    (fd0 : ℝ → ℝ) (fd : ℝ → ℝ → ℝ) (lamP r₀ D μ T : ℝ) (L : ℕ) : ℝ :=
  expectedIntraClusterInterference const fd0 r₀ D μ T L +
    expectedInterClusterInterference const fd lamP r₀ D μ T L

/-- Unfolding lemma for `expectedTotalInterference`. -/
theorem expectedTotalInterference_def {M : ℕ} (const : ModulationConstellation M)
    (fd0 : ℝ → ℝ) (fd : ℝ → ℝ → ℝ) (lamP r₀ D μ T : ℝ) (L : ℕ) :
    expectedTotalInterference const fd0 fd lamP r₀ D μ T L =
      expectedIntraClusterInterference const fd0 r₀ D μ T L +
        expectedInterClusterInterference const fd lamP r₀ D μ T L := by rfl

/-- Single-cluster limit (`λ_p = 0`): inter-cluster interference vanishes identically. -/
@[simp]
theorem expectedInterClusterInterference_zero_intensity {M : ℕ}
    (const : ModulationConstellation M) (fd : ℝ → ℝ → ℝ) (r₀ D μ T : ℝ) (L : ℕ) :
    expectedInterClusterInterference const fd 0 r₀ D μ T L = 0 := by
  simp [expectedInterClusterInterference_def]

/-- Linearity of `expectedInterClusterInterference` in the parent PPP intensity `λ_p`. -/
theorem expectedInterClusterInterference_linear_intensity {M : ℕ}
    (const : ModulationConstellation M) (fd : ℝ → ℝ → ℝ) (lamP r₀ D μ T : ℝ) (L : ℕ) :
    expectedInterClusterInterference const fd lamP r₀ D μ T L =
      lamP * expectedInterClusterInterference const fd 1 r₀ D μ T L := by
  simp only [expectedInterClusterInterference_def]; ring

/-- Linearity of `expectedIntraClusterInterference` in `constellationMeanLevel`. -/
theorem expectedIntraClusterInterference_eq_constellationMeanLevel_mul {M : ℕ}
    (const : ModulationConstellation M) (fd0 : ℝ → ℝ) (r₀ D μ T : ℝ) (L : ℕ) :
    expectedIntraClusterInterference const fd0 r₀ D μ T L =
      constellationMeanLevel const *
        ((∫ y in Ioi r₀, fd0 y * ∑ i ∈ Finset.Icc 1 (L - 1), slotObservationProb r₀ D μ T L i y) /
          ∫ y in Ioi r₀, fd0 y) := by
  rw [expectedIntraClusterInterference_def, constellationMeanLevel_def]; ring

/-- Linearity of `expectedInterClusterInterference` in `constellationMeanLevel`. -/
theorem expectedInterClusterInterference_eq_constellationMeanLevel_mul {M : ℕ}
    (const : ModulationConstellation M) (fd : ℝ → ℝ → ℝ) (lamP r₀ D μ T : ℝ) (L : ℕ) :
    expectedInterClusterInterference const fd lamP r₀ D μ T L =
      constellationMeanLevel const * (4 * π * lamP * ∫ x in Ioi (2 * r₀),
        (x ^ 2 *
            ∫ y in Ioi r₀, fd x y * ∑ i ∈ Finset.Icc 1 L, slotObservationProb r₀ D μ T L i y) /
          ∫ y in Ioi r₀, fd x y) := by
  rw [expectedInterClusterInterference_def, constellationMeanLevel_def]; ring

/-- Linearity of `expectedTotalInterference` in `constellationMeanLevel`. -/
theorem expectedTotalInterference_eq_constellationMeanLevel_mul {M : ℕ}
    (const : ModulationConstellation M) (fd0 : ℝ → ℝ) (fd : ℝ → ℝ → ℝ)
    (lamP r₀ D μ T : ℝ) (L : ℕ) :
    expectedTotalInterference const fd0 fd lamP r₀ D μ T L = constellationMeanLevel const *
      (((∫ y in Ioi r₀, fd0 y *
            ∑ i ∈ Finset.Icc 1 (L - 1), slotObservationProb r₀ D μ T L i y) /
          ∫ y in Ioi r₀, fd0 y) +
        4 * π * lamP * ∫ x in Ioi (2 * r₀),
          (x ^ 2 *
              ∫ y in Ioi r₀, fd x y * ∑ i ∈ Finset.Icc 1 L, slotObservationProb r₀ D μ T L i y) /
            ∫ y in Ioi r₀, fd x y) := by
  rw [expectedTotalInterference_def, expectedIntraClusterInterference_eq_constellationMeanLevel_mul,
    expectedInterClusterInterference_eq_constellationMeanLevel_mul]; ring

/-- **Appendix B, Eq. (37)**: summing independent slot expectations over `i ∈ {1, ..., L - 1}`
for a reference cluster conditioned on `‖y‖ > r₀` yields `expectedIntraClusterInterference`. -/
theorem expectedIntraClusterInterference_eq_sum_slots {M : ℕ} (const : ModulationConstellation M)
    (fd0 : ℝ → ℝ) (r₀ D μ T : ℝ) (L : ℕ)
    (hint : ∀ i ∈ Finset.Icc 1 (L - 1),
      IntegrableOn (fun y ↦ fd0 y * slotObservationProb r₀ D μ T L i y) (Ioi r₀)) :
    (∑ i ∈ Finset.Icc 1 (L - 1),
      constellationMeanLevel const *
        ((∫ y in Ioi r₀, slotObservationProb r₀ D μ T L i y * fd0 y) /
          ∫ y in Ioi r₀, fd0 y)) =
      expectedIntraClusterInterference const fd0 r₀ D μ T L := by
  rw [expectedIntraClusterInterference_def, constellationMeanLevel_def, ← Finset.mul_sum,
    ← Finset.sum_div]
  have hcomm : (∑ i ∈ Finset.Icc 1 (L - 1),
      ∫ y in Ioi r₀, slotObservationProb r₀ D μ T L i y * fd0 y) =
      ∑ i ∈ Finset.Icc 1 (L - 1),
        ∫ y in Ioi r₀, fd0 y * slotObservationProb r₀ D μ T L i y :=
    Finset.sum_congr rfl fun i _ ↦ by congr 1 with y; ring
  rw [hcomm, ← integral_finsetSum (Finset.Icc 1 (L - 1)) hint,
    show (fun y ↦ ∑ i ∈ Finset.Icc 1 (L - 1), fd0 y * slotObservationProb r₀ D μ T L i y) =
      fun y ↦ fd0 y * ∑ i ∈ Finset.Icc 1 (L - 1), slotObservationProb r₀ D μ T L i y by
      ext y; rw [← Finset.mul_sum]]
  ring

private lemma clusterSlotMark_prod_integral_eq {M : ℕ} (const : ModulationConstellation M)
    {fd : ℝ → ℝ → ℝ} {r₀ D μ T : ℝ} {L : ℕ} {x : Point3}
    (hfd_meas : Measurable (Function.uncurry fd))
    (hnn : ∀ y ∈ Ioi r₀, 0 ≤ fd ‖x‖ y) (hint : IntegrableOn (fd ‖x‖) (Ioi r₀))
    (hZ : 0 < ∫ y in Ioi r₀, fd ‖x‖ y) (k : ℕ) :
    ∫ m : ℝ × Fin M, slotObservationProb r₀ D μ T L k m.1 * const.levels m.2
        ∂((conditionalDistanceKernel fd r₀ x).prod (uniformConstellationMeasure M)) =
      constellationMeanLevel const *
        ((∫ y in Ioi r₀, fd ‖x‖ y * slotObservationProb r₀ D μ T L k y) /
          ∫ y in Ioi r₀, fd ‖x‖ y) := by
  have hM : 0 < M := lt_of_lt_of_le (by omega) const.two_le
  have hf_meas : AEMeasurable (fd ‖x‖) (volume.restrict (Ioi r₀)) :=
    (hfd_meas.comp (measurable_const.prodMk measurable_id) :
      Measurable fun y ↦ fd ‖x‖ y).aemeasurable
  have : IsProbabilityMeasure (conditionalDistanceMeasure (fd ‖x‖) r₀) :=
    isProbabilityMeasure_conditionalDistanceMeasure hnn hint hZ
  have : IsProbabilityMeasure (uniformConstellationMeasure M) :=
    isProbabilityMeasure_uniformConstellationMeasure hM
  rw [conditionalDistanceKernel_apply_of_pos hfd_meas hnn hint hZ, integral_prod_mul,
    integral_conditionalDistanceMeasure hf_meas hnn hZ,
    integral_uniformConstellationMeasure hM, ← constellationMeanLevel_def, mul_comm]

private lemma pi_slot_integrable_and_integral {M : ℕ} (const : ModulationConstellation M)
    {f : ℝ → ℝ} {r₀ D μ T : ℝ} {L n : ℕ}
    (hf_meas : AEMeasurable f (volume.restrict (Ioi r₀)))
    (hf_nn : ∀ y ∈ Ioi r₀, 0 ≤ f y) (hf_int : IntegrableOn f (Ioi r₀))
    (hZ : 0 < ∫ y in Ioi r₀, f y) (i : Fin n)
    (hslot : IntegrableOn (fun y ↦ f y * slotObservationProb r₀ D μ T L (i.1 + 1) y) (Ioi r₀)) :
    Integrable (fun ω : Fin n → ℝ × Fin M ↦
        slotObservationProb r₀ D μ T L (i.1 + 1) (ω i).1 * const.levels (ω i).2)
        (Measure.pi fun _ : Fin n ↦
          (conditionalDistanceMeasure f r₀).prod (uniformConstellationMeasure M)) ∧
      ∫ ω : Fin n → ℝ × Fin M,
          slotObservationProb r₀ D μ T L (i.1 + 1) (ω i).1 * const.levels (ω i).2
          ∂(Measure.pi fun _ : Fin n ↦
            (conditionalDistanceMeasure f r₀).prod (uniformConstellationMeasure M)) =
        constellationMeanLevel const *
          ((∫ y in Ioi r₀, f y * slotObservationProb r₀ D μ T L (i.1 + 1) y) /
            ∫ y in Ioi r₀, f y) := by
  have hM : 0 < M := lt_of_lt_of_le (by omega) const.two_le
  have := isProbabilityMeasure_conditionalDistanceMeasure hf_nn hf_int hZ
  have := isProbabilityMeasure_uniformConstellationMeasure hM
  let ν : Measure (ℝ × Fin M) :=
    (conditionalDistanceMeasure f r₀).prod (uniformConstellationMeasure M)
  let term : ℝ × Fin M → ℝ :=
    fun p ↦ slotObservationProb r₀ D μ T L (i.1 + 1) p.1 * const.levels p.2
  have hmeas_term : Measurable term :=
    ((measurable_slotObservationProb r₀ D μ T L (i.1 + 1)).comp measurable_fst).mul
      (Measurable.of_discrete.comp measurable_snd)
  have hterm_int : Integrable term ν :=
    ((integrable_conditionalDistanceMeasure_iff hf_meas hf_nn hZ _).2 hslot).mul_prod
      Integrable.of_finite
  have hterm_val : ∫ p, term p ∂ν = constellationMeanLevel const *
      ((∫ y in Ioi r₀, f y * slotObservationProb r₀ D μ T L (i.1 + 1) y) /
        ∫ y in Ioi r₀, f y) := by
    change ∫ p, slotObservationProb r₀ D μ T L (i.1 + 1) p.1 * const.levels p.2 ∂ν = _
    rw [integral_prod_mul, integral_conditionalDistanceMeasure hf_meas hf_nn hZ,
      integral_uniformConstellationMeasure hM, ← constellationMeanLevel_def, mul_comm]
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ ν) i
  have hmap : ∫ ω : Fin n → ℝ × Fin M, term (ω i) ∂(Measure.pi fun _ : Fin n ↦ ν) =
      ∫ p, term p ∂Measure.map (Function.eval i) (Measure.pi fun _ : Fin n ↦ ν) :=
    (integral_map (measurable_pi_apply i).aemeasurable hmeas_term.aestronglyMeasurable).symm
  exact ⟨(hmp.integrable_comp hmeas_term.aestronglyMeasurable).2 hterm_int,
    by rw [hmap, hmp.map_eq, hterm_val]⟩

/-- Integrability of `intraClusterInterferenceRV` under `intraClusterMeasure`. -/
theorem integrable_intraClusterInterferenceRV {M : ℕ} (const : ModulationConstellation M)
    {fd0 : ℝ → ℝ} {r₀ D μ T : ℝ} (L : ℕ)
    (hf_meas : AEMeasurable fd0 (volume.restrict (Ioi r₀)))
    (hf_nn : ∀ y ∈ Ioi r₀, 0 ≤ fd0 y) (hf_int : IntegrableOn fd0 (Ioi r₀))
    (hZ : 0 < ∫ y in Ioi r₀, fd0 y)
    (hslot : ∀ i ∈ Finset.Icc 1 (L - 1),
      IntegrableOn (fun y ↦ fd0 y * slotObservationProb r₀ D μ T L i y) (Ioi r₀)) :
    Integrable (intraClusterInterferenceRV const r₀ D μ T L)
      (intraClusterMeasure const fd0 r₀ L) := by
  rw [show intraClusterInterferenceRV const r₀ D μ T L = fun ω ↦ ∑ i : Fin (L - 1),
      slotObservationProb r₀ D μ T L (i.1 + 1) (ω i).1 * const.levels (ω i).2 from
    funext fun ω ↦ (intraClusterInterferenceRV_def ..).trans (intraClusterInterference_def ..),
    intraClusterMeasure_def]
  simp_rw [slotSampleMeasure_def]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (pi_slot_integrable_and_integral const
    hf_meas hf_nn hf_int hZ i (hslot (i.1 + 1) (Finset.mem_Icc.2 ⟨Nat.succ_pos _, i.isLt⟩))).1

/-- **Lemma 1 (Eq. (15)) and Appendix B (Eq. (37))**: expectation of `intraClusterInterferenceRV`
under `intraClusterMeasure` equals `expectedIntraClusterInterference`. -/
theorem integral_intraClusterInterferenceRV {M : ℕ} (const : ModulationConstellation M)
    {fd0 : ℝ → ℝ} {r₀ D μ T : ℝ} (L : ℕ)
    (hf_meas : AEMeasurable fd0 (volume.restrict (Ioi r₀)))
    (hf_nn : ∀ y ∈ Ioi r₀, 0 ≤ fd0 y) (hf_int : IntegrableOn fd0 (Ioi r₀))
    (hZ : 0 < ∫ y in Ioi r₀, fd0 y)
    (hslot : ∀ i ∈ Finset.Icc 1 (L - 1),
      IntegrableOn (fun y ↦ fd0 y * slotObservationProb r₀ D μ T L i y) (Ioi r₀)) :
    ∫ ω, intraClusterInterferenceRV const r₀ D μ T L ω ∂intraClusterMeasure const fd0 r₀ L =
      expectedIntraClusterInterference const fd0 r₀ D μ T L := by
  have hterm (i : Fin (L - 1)) := pi_slot_integrable_and_integral const hf_meas hf_nn hf_int hZ i
    (hslot (i.1 + 1) (Finset.mem_Icc.2 ⟨Nat.succ_pos _, i.isLt⟩))
  rw [show intraClusterInterferenceRV const r₀ D μ T L = fun ω ↦ ∑ i : Fin (L - 1),
      slotObservationProb r₀ D μ T L (i.1 + 1) (ω i).1 * const.levels (ω i).2 from
    funext fun ω ↦ (intraClusterInterferenceRV_def ..).trans (intraClusterInterference_def ..),
    intraClusterMeasure_def]
  simp_rw [slotSampleMeasure_def]
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hterm i).1,
    Finset.sum_congr rfl fun i _ ↦ (hterm i).2,
    sum_fin_succ_eq_sum_Icc (L - 1) (fun k ↦ constellationMeanLevel const *
      ((∫ y in Ioi r₀, fd0 y * slotObservationProb r₀ D μ T L k y) / ∫ y in Ioi r₀, fd0 y)),
    ← Finset.mul_sum, ← Finset.sum_div, ← integral_finsetSum (Finset.Icc 1 (L - 1)) hslot,
    expectedIntraClusterInterference_eq_constellationMeanLevel_mul]
  congr 2; congr 1; ext y; rw [← Finset.mul_sum]

private lemma radial_clusterMean_integral_eq {M : ℕ} (const : ModulationConstellation M)
    (fd : ℝ → ℝ → ℝ) (lamP r₀ D μ T : ℝ) (L : ℕ) :
    4 * π * (lamP * ∫ x in Ioi (2 * r₀),
        x ^ 2 * clusterMeanInterferenceMark const fd r₀ D μ T L x) =
      expectedInterClusterInterference const fd lamP r₀ D μ T L := by
  have hfactor :
      (∫ x in Ioi (2 * r₀), x ^ 2 * clusterMeanInterferenceMark const fd r₀ D μ T L x) =
        constellationMeanLevel const * ∫ x in Ioi (2 * r₀), (x ^ 2 *
          ∫ y in Ioi r₀, fd x y * ∑ i ∈ Finset.Icc 1 L, slotObservationProb r₀ D μ T L i y) /
          ∫ y in Ioi r₀, fd x y := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      rw [clusterMeanInterferenceMark_def]; ring
  rw [hfactor, expectedInterClusterInterference_def, constellationMeanLevel_def]; ring

private lemma prm_bind_eq {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) :
    P.bind N = Λ := by
  ext s hs
  rw [Measure.bind_apply hs h.measurable.aemeasurable,
    ← lintegral_map (Measure.measurable_coe hs) h.measurable,
    h.hasLaw_poissonLaw.map_eq, ← Measure.join_apply hs, Measure.join_poissonLaw]

private lemma prm_lintegral_lintegral_eq {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ x, f x ∂N ω ∂P = ∫⁻ x, f x ∂Λ := by
  have hbind : P.bind N = Λ := prm_bind_eq h
  rw [← Measure.lintegral_bind h.measurable.aemeasurable (hbind ▸ hf.aemeasurable), hbind]

private lemma prm_integrable_integral {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ)
    {g : X → ℝ} (hint : Integrable g Λ) :
    Integrable (fun ω ↦ ∫ x, g x ∂N ω) P :=
  Measure.integrable_integral_bind h.measurable ((prm_bind_eq h).symm ▸ hint)

private lemma prm_integral_integral_eq {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ)
    {g : X → ℝ} (hint : Integrable g Λ) :
    ∫ ω, (∫ x, g x ∂N ω) ∂P = ∫ x, g x ∂Λ := by
  have hbind : P.bind N = Λ := prm_bind_eq h
  rw [← Measure.integral_bind h.measurable.aemeasurable (hbind ▸ hint), hbind]

/-- **Appendix B, Eq. (38), step `(b)` (Campbell's theorem for the parent PPP)**: for any Poisson
random measure `N` on `Point3` with parent intensity `excludedParentIntensity lamP r₀`, the
Campbell expectation of `clusterMeanInterferenceMark` equals `expectedInterClusterInterference`. -/
theorem expectedInterClusterInterference_eq_campbell
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure Point3}
    {M : ℕ} (const : ModulationConstellation M) (fd : ℝ → ℝ → ℝ)
    {lamP r₀ D μ T : ℝ} (hlamP : 0 ≤ lamP) (hr₀ : 0 ≤ r₀) (L : ℕ)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      (ENNReal.ofReal lamP • volume.restrict ({x : Point3 | 2 * r₀ < ‖x‖} : Set Point3)))
    (hint : Integrable (fun x : Point3 ↦ clusterMeanInterferenceMark const fd r₀ D μ T L ‖x‖)
      (ENNReal.ofReal lamP • volume.restrict ({x : Point3 | 2 * r₀ < ‖x‖} : Set Point3))) :
    ∫ ω, (∫ x : Point3, clusterMeanInterferenceMark const fd r₀ D μ T L ‖x‖ ∂N ω) ∂P =
      expectedInterClusterInterference const fd lamP r₀ D μ T L := by
  rw [← excludedParentIntensity_def lamP r₀] at hN hint
  rw [prm_integral_integral_eq hN hint, excludedParentIntensity_def, integral_smul_measure,
    ENNReal.toReal_ofReal hlamP, smul_eq_mul,
    integral_point3_shell_radial (by positivity : 0 ≤ 2 * r₀),
    ← mul_assoc, mul_comm lamP (4 * π), mul_assoc]
  exact radial_clusterMean_integral_eq const fd lamP r₀ D μ T L

/-- Direct equivalence between `interClusterProcessLaw const fd lamP r₀ L` and
`ProbabilityTheory.markedClusterLaw (excludedParentIntensity lamP r₀)
(slotMarkKernel const fd r₀) L`. -/
theorem interClusterProcessLaw_eq_markedClusterLaw {M : ℕ} (const : ModulationConstellation M)
    (fd : ℝ → ℝ → ℝ) (lamP r₀ : ℝ) (L : ℕ) :
    interClusterProcessLaw const fd lamP r₀ L =
      ProbabilityTheory.markedClusterLaw
        (excludedParentIntensity lamP r₀) (slotMarkKernel const fd r₀) L := by
  have hint : markedParentIntensity const fd lamP r₀ L =
      ProbabilityTheory.markedClusterIntensity
        (excludedParentIntensity lamP r₀) (slotMarkKernel const fd r₀) L := by
    rw [markedParentIntensity_def, ProbabilityTheory.markedClusterIntensity_def,
      clusterSlotMarkKernel_def, ProbabilityTheory.multiSlotMarkKernel_def]
  rw [interClusterProcessLaw_def, ProbabilityTheory.markedClusterLaw_def]
  congr 1

/-- Direct equivalence between `interClusterInterferenceRV const r₀ D μ T L` and
`ProbabilityTheory.clusterShotNoise` with slot payoff
`h i m = slotObservationProb r₀ D μ T L i m.1 * const.levels m.2`. -/
theorem interClusterInterferenceRV_eq_clusterShotNoise {M : ℕ} (const : ModulationConstellation M)
    (r₀ D μ T : ℝ) (L : ℕ) :
    interClusterInterferenceRV const r₀ D μ T L =
      ProbabilityTheory.clusterShotNoise
        (fun i (m : ℝ × Fin M) ↦ slotObservationProb r₀ D μ T L i m.1 * const.levels m.2) L := by
  ext N; rw [interClusterInterferenceRV_def, ProbabilityTheory.clusterShotNoise_apply]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  rw [clusterInterferenceContribution_def, ProbabilityTheory.clusterSlotSum_apply]

private lemma integrable_clusterMeanInterferenceMark {M : ℕ} (const : ModulationConstellation M)
    {fd : ℝ → ℝ → ℝ} (lamP : ℝ) {r₀ D μ T : ℝ} (L : ℕ)
    (hfd_slot : ∀ r : ℝ, 2 * r₀ < r → ∀ i ∈ Finset.Icc 1 L,
      IntegrableOn (fun y ↦ fd r y * slotObservationProb r₀ D μ T L i y) (Ioi r₀))
    (hrad : ∀ i ∈ Finset.Icc 1 L, IntegrableOn
      (fun r : ℝ ↦ (r ^ 2 * ∫ y in Ioi r₀, fd r y * slotObservationProb r₀ D μ T L i y) /
        ∫ y in Ioi r₀, fd r y) (Ioi (2 * r₀))) :
    Integrable (fun x : Point3 ↦ clusterMeanInterferenceMark const fd r₀ D μ T L ‖x‖)
      (excludedParentIntensity lamP r₀) := by
  classical
  have hrad_cm : IntegrableOn
      (fun r : ℝ ↦ r ^ 2 * clusterMeanInterferenceMark const fd r₀ D μ T L r) (Ioi (2 * r₀)) := by
    refine IntegrableOn.congr_fun ((integrable_finsetSum (Finset.Icc 1 L) hrad).const_mul
        (constellationMeanLevel const)) (fun r hr ↦ ?_) measurableSet_Ioi
    rw [clusterMeanInterferenceMark_def, ← Finset.sum_div, ← Finset.mul_sum,
      ← integral_finsetSum (Finset.Icc 1 L) (hfd_slot r hr),
      show (fun y ↦ ∑ i ∈ Finset.Icc 1 L, fd r y * slotObservationProb r₀ D μ T L i y) =
        fun y ↦ fd r y * ∑ i ∈ Finset.Icc 1 L, slotObservationProb r₀ D μ T L i y by
        ext y; rw [← Finset.mul_sum]]; ring
  let g : ℝ → ℝ :=
    (Ioi (2 * r₀)).indicator (fun r ↦ clusterMeanInterferenceMark const fd r₀ D μ T L r)
  have hg_rad : IntegrableOn (fun r : ℝ ↦ r ^ (Module.finrank ℝ Point3 - 1) • g r) (Ioi 0) := by
    rw [finrank_euclideanSpace_fin, integrableOn_congr_fun (g := (Ioi (2 * r₀)).indicator
        (fun r ↦ r ^ 2 * clusterMeanInterferenceMark const fd r₀ D μ T L r))
      (fun r _ ↦ by by_cases hr : 2 * r₀ < r <;> simp [g, hr]) measurableSet_Ioi]
    exact (hrad_cm.integrable_indicator measurableSet_Ioi).integrableOn
  have hg_pt := (integrable_fun_norm_addHaar (μ := (volume : Measure Point3)) (f := g)).2 hg_rad
  rw [show (fun x : Point3 ↦ g ‖x‖) = ({x : Point3 | 2 * r₀ < ‖x‖}).indicator
      (fun x ↦ clusterMeanInterferenceMark const fd r₀ D μ T L ‖x‖) from
    funext fun x ↦ by by_cases hx : 2 * r₀ < ‖x‖ <;> simp [g, hx],
    integrable_indicator_iff
      (measurableSet_lt measurable_const continuous_norm.measurable)] at hg_pt
  rw [excludedParentIntensity_def]; exact hg_pt.smul_measure ENNReal.ofReal_ne_top

private lemma clusterSlotMark_integral_eq {M : ℕ} (const : ModulationConstellation M)
    {fd : ℝ → ℝ → ℝ} {r₀ D μ T : ℝ} (L : ℕ) (hfd_meas : Measurable (Function.uncurry fd))
    {x : Point3} (hnn : ∀ y ∈ Ioi r₀, 0 ≤ fd ‖x‖ y) (hint : IntegrableOn (fd ‖x‖) (Ioi r₀))
    (hZ : 0 < ∫ y in Ioi r₀, fd ‖x‖ y)
    (hslot : ∀ i ∈ Finset.Icc 1 L,
      IntegrableOn (fun y ↦ fd ‖x‖ y * slotObservationProb r₀ D μ T L i y) (Ioi r₀)) :
    (∀ i : Fin L, Integrable (fun ω : Fin L → ℝ × Fin M ↦
        slotObservationProb r₀ D μ T L (i.1 + 1) (ω i).1 * const.levels (ω i).2)
        (clusterSlotMarkKernel const fd r₀ L x)) ∧
      ∫ y, clusterInterferenceContribution const r₀ D μ T L (x, y)
          ∂clusterSlotMarkKernel const fd r₀ L x =
        clusterMeanInterferenceMark const fd r₀ D μ T L ‖x‖ := by
  have hf_meas : AEMeasurable (fd ‖x‖) (volume.restrict (Ioi r₀)) :=
    (hfd_meas.comp (measurable_const.prodMk measurable_id) :
      Measurable fun y ↦ fd ‖x‖ y).aemeasurable
  have hkern : clusterSlotMarkKernel const fd r₀ L x = Measure.pi fun _ : Fin L ↦
      (conditionalDistanceMeasure (fd ‖x‖) r₀).prod (uniformConstellationMeasure M) := by
    rw [clusterSlotMarkKernel_apply]
    congr 1 with i; rw [conditionalDistanceKernel_apply_of_pos hfd_meas hnn hint hZ]
  have hterm (i : Fin L) := pi_slot_integrable_and_integral const hf_meas hnn hint hZ i
    (hslot (i.1 + 1) (Finset.mem_Icc.2 ⟨Nat.succ_pos _, i.isLt⟩))
  rw [hkern]; refine ⟨fun i ↦ (hterm i).1, ?_⟩
  rw [show (fun y ↦ clusterInterferenceContribution const r₀ D μ T L (x, y)) = fun y ↦ ∑ i : Fin L,
      slotObservationProb r₀ D μ T L (i.1 + 1) (y i).1 * const.levels (y i).2 from
    funext fun y ↦ clusterInterferenceContribution_def ..,
    integral_finsetSum Finset.univ fun i _ ↦ (hterm i).1,
    Finset.sum_congr rfl fun i _ ↦ (hterm i).2,
    sum_fin_succ_eq_sum_Icc L (fun k ↦ constellationMeanLevel const *
      ((∫ y in Ioi r₀, fd ‖x‖ y * slotObservationProb r₀ D μ T L k y) /
        ∫ y in Ioi r₀, fd ‖x‖ y)),
    ← Finset.mul_sum, ← Finset.sum_div, ← integral_finsetSum (Finset.Icc 1 L) hslot,
    clusterMeanInterferenceMark_def]
  congr 2; congr 1; ext y; rw [← Finset.mul_sum]

/-- Integrability of `clusterInterferenceContribution` under `markedParentIntensity`. -/
theorem integrable_clusterInterferenceContribution {M : ℕ} (const : ModulationConstellation M)
    {fd : ℝ → ℝ → ℝ} (lamP : ℝ) {r₀ D μ T : ℝ} (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T)
    (L : ℕ) (hfd_meas : Measurable (Function.uncurry fd))
    (hfd_nn : ∀ r : ℝ, 2 * r₀ < r → ∀ y ∈ Ioi r₀, 0 ≤ fd r y)
    (hfd_int : ∀ r : ℝ, 2 * r₀ < r → IntegrableOn (fd r) (Ioi r₀))
    (hfd_Z : ∀ r : ℝ, 2 * r₀ < r → 0 < ∫ y in Ioi r₀, fd r y)
    (hfd_slot : ∀ r : ℝ, 2 * r₀ < r → ∀ i ∈ Finset.Icc 1 L,
      IntegrableOn (fun y ↦ fd r y * slotObservationProb r₀ D μ T L i y) (Ioi r₀))
    (hrad : ∀ i ∈ Finset.Icc 1 L, IntegrableOn
      (fun r : ℝ ↦ (r ^ 2 * ∫ y in Ioi r₀, fd r y * slotObservationProb r₀ D μ T L i y) /
        ∫ y in Ioi r₀, fd r y) (Ioi (2 * r₀))) :
    Integrable (clusterInterferenceContribution const r₀ D μ T L)
      (markedParentIntensity const fd lamP r₀ L) := by
  rw [markedParentIntensity_def, Measure.integrable_compProd_iff
    (measurable_clusterInterferenceContribution const r₀ D μ T L).aestronglyMeasurable]
  have hx_gt := ae_gt_excludedParentIntensity lamP r₀
  refine ⟨?_, (integrable_clusterMeanInterferenceMark const lamP L hfd_slot hrad).congr ?_⟩
  · filter_upwards [hx_gt] with x hx
    rw [show (fun y ↦ clusterInterferenceContribution const r₀ D μ T L (x, y)) =
      fun y ↦ ∑ i : Fin L,
        slotObservationProb r₀ D μ T L (i.1 + 1) (y i).1 * const.levels (y i).2 from
      funext fun y ↦ clusterInterferenceContribution_def ..]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (clusterSlotMark_integral_eq const L hfd_meas
      (hfd_nn ‖x‖ hx) (hfd_int ‖x‖ hx) (hfd_Z ‖x‖ hx) (hfd_slot ‖x‖ hx)).1 i
  · filter_upwards [hx_gt] with x hx
    have hnorm_ae : (fun y ↦ ‖clusterInterferenceContribution const r₀ D μ T L (x, y)‖) =ᵐ[
        clusterSlotMarkKernel const fd r₀ L x]
        fun y ↦ clusterInterferenceContribution const r₀ D μ T L (x, y) := by
      filter_upwards [ae_gt_clusterSlotMarkKernel const fd r₀ L x] with y hy
      exact Real.norm_of_nonneg (clusterInterferenceContribution_nonneg_of_mem_validMarkSet
        const hr₀ hD hT (p := (x, y)) (by rw [validMarkSet_def]; exact ⟨hx, hy⟩))
    rw [integral_congr_ae hnorm_ae, (clusterSlotMark_integral_eq const L hfd_meas
      (hfd_nn ‖x‖ hx) (hfd_int ‖x‖ hx) (hfd_Z ‖x‖ hx) (hfd_slot ‖x‖ hx)).2]

/-- Integrability of `interClusterInterferenceRV` under `interClusterProcessLaw`. -/
theorem integrable_interClusterInterferenceRV {M : ℕ} (const : ModulationConstellation M)
    {fd : ℝ → ℝ → ℝ} (lamP : ℝ) {r₀ D μ T : ℝ} (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T)
    (L : ℕ) (hfd_meas : Measurable (Function.uncurry fd))
    (hfd_nn : ∀ r : ℝ, 2 * r₀ < r → ∀ y ∈ Ioi r₀, 0 ≤ fd r y)
    (hfd_int : ∀ r : ℝ, 2 * r₀ < r → IntegrableOn (fd r) (Ioi r₀))
    (hfd_Z : ∀ r : ℝ, 2 * r₀ < r → 0 < ∫ y in Ioi r₀, fd r y)
    (hfd_slot : ∀ r : ℝ, 2 * r₀ < r → ∀ i ∈ Finset.Icc 1 L,
      IntegrableOn (fun y ↦ fd r y * slotObservationProb r₀ D μ T L i y) (Ioi r₀))
    (hrad : ∀ i ∈ Finset.Icc 1 L, IntegrableOn
      (fun r : ℝ ↦ (r ^ 2 * ∫ y in Ioi r₀, fd r y * slotObservationProb r₀ D μ T L i y) /
        ∫ y in Ioi r₀, fd r y) (Ioi (2 * r₀))) :
    Integrable (interClusterInterferenceRV const r₀ D μ T L)
      (interClusterProcessLaw const fd lamP r₀ L) := by
  rw [show interClusterInterferenceRV const r₀ D μ T L = fun N ↦
      ∫ p, clusterInterferenceContribution const r₀ D μ T L p ∂N from
    funext fun N ↦ interClusterInterferenceRV_def ..]
  exact prm_integrable_integral (isPoissonRandomMeasure_interClusterProcessLaw const fd lamP r₀ L)
    (integrable_clusterInterferenceContribution const lamP hr₀ hD hT L
      hfd_meas hfd_nn hfd_int hfd_Z hfd_slot hrad)

/-- **Lemma 1 (Eq. (16)) and Appendix B (Eq. (38))**: expectation of `interClusterInterferenceRV`
under `interClusterProcessLaw` equals `expectedInterClusterInterference`, proved directly via
`ProbabilityTheory.integral_clusterShotNoise` on `markedClusterLaw`. -/
theorem integral_interClusterInterferenceRV {M : ℕ} (const : ModulationConstellation M)
    {fd : ℝ → ℝ → ℝ} {lamP r₀ D μ T : ℝ}
    (hlamP : 0 ≤ lamP) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) (L : ℕ)
    (hfd_meas : Measurable (Function.uncurry fd))
    (hfd_nn : ∀ r : ℝ, 2 * r₀ < r → ∀ y ∈ Ioi r₀, 0 ≤ fd r y)
    (hfd_int : ∀ r : ℝ, 2 * r₀ < r → IntegrableOn (fd r) (Ioi r₀))
    (hfd_Z : ∀ r : ℝ, 2 * r₀ < r → 0 < ∫ y in Ioi r₀, fd r y)
    (hfd_slot : ∀ r : ℝ, 2 * r₀ < r → ∀ i ∈ Finset.Icc 1 L,
      IntegrableOn (fun y ↦ fd r y * slotObservationProb r₀ D μ T L i y) (Ioi r₀))
    (hrad : ∀ i ∈ Finset.Icc 1 L, IntegrableOn
      (fun r : ℝ ↦ (r ^ 2 * ∫ y in Ioi r₀, fd r y * slotObservationProb r₀ D μ T L i y) /
        ∫ y in Ioi r₀, fd r y) (Ioi (2 * r₀))) :
    ∫ N, interClusterInterferenceRV const r₀ D μ T L N
        ∂interClusterProcessLaw const fd lamP r₀ L =
      expectedInterClusterInterference const fd lamP r₀ D μ T L := by
  let h : ℕ → (ℝ × Fin M) → ℝ := fun i m ↦
    if r₀ < m.1 then slotObservationProb r₀ D μ T L i m.1 * const.levels m.2 else 0
  have hh : ∀ i, Measurable (h i) := fun i ↦ Measurable.ite
    (measurableSet_lt measurable_const measurable_fst)
    (((measurable_slotObservationProb r₀ D μ T L i).comp measurable_fst).mul
      (Measurable.of_discrete.comp measurable_snd)) measurable_const
  have h0 : ∀ i (m : ℝ × Fin M), 0 ≤ h i m := fun i m ↦ by
    dsimp [h]; split_ifs with hm
    · exact mul_nonneg (slotObservationProb_pos hr₀ hD hT (hr₀.trans hm)).le (const.nonneg m.2)
    · exact le_rfl
  have hae_slot (x : Point3) (i : ℕ) :
      (fun m : ℝ × Fin M ↦ h i m) =ᵐ[slotMarkKernel const fd r₀ x]
        fun m ↦ slotObservationProb r₀ D μ T L i m.1 * const.levels m.2 := by
    have : IsProbabilityMeasure (conditionalDistanceKernel fd r₀ x) := inferInstance
    have : IsProbabilityMeasure (uniformConstellationMeasure M) :=
      isProbabilityMeasure_uniformConstellationMeasure (lt_of_lt_of_le (by omega) const.two_le)
    have hae_fst : ∀ᵐ m ∂slotMarkKernel const fd r₀ x, r₀ < m.1 := by
      rw [slotMarkKernel_def, Kernel.prod_apply, Kernel.const_apply]
      exact (measurePreserving_fst (μ := conditionalDistanceKernel fd r₀ x)
        (ν := uniformConstellationMeasure M)).quasiMeasurePreserving.ae
        (ae_gt_conditionalDistanceKernel fd r₀ x)
    filter_upwards [hae_fst] with m hm; simp [h, hm]
  have hint_fiber (x : Point3) (i : Fin L) :
      Integrable (h (i.1 + 1)) (slotMarkKernel const fd r₀ x) := by
    refine Integrable.of_bound (hh (i.1 + 1)).aestronglyMeasurable
      (Real.exp (-μ * (((L - (i.1 + 1) + 1 : ℕ) : ℝ) * T)) * ∑ j : Fin M, const.levels j)
      (ae_of_all _ fun m ↦ ?_)
    rw [Real.norm_of_nonneg (h0 (i.1 + 1) m)]; dsimp [h]; split_ifs with hm
    · exact mul_le_mul (slotObservationProb_le_exp_neg hr₀ hD hT (hr₀.trans hm))
        (Finset.single_le_sum (fun j _ ↦ const.nonneg j) (Finset.mem_univ m.2))
        (const.nonneg m.2) (Real.exp_pos _).le
    · exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun j _ ↦ const.nonneg j)
  have hmark_eq :
      (fun x : Point3 ↦ ∑ i : Fin L, ∫ m : ℝ × Fin M, h (i.1 + 1) m
          ∂(slotMarkKernel const fd r₀ x)) =ᵐ[excludedParentIntensity lamP r₀]
        fun x : Point3 ↦ clusterMeanInterferenceMark const fd r₀ D μ T L ‖x‖ := by
    filter_upwards [ae_gt_excludedParentIntensity lamP r₀] with x hx
    have hsum : (∑ i : Fin L, ∫ m : ℝ × Fin M, h (i.1 + 1) m ∂(slotMarkKernel const fd r₀ x)) =
        ∑ i : Fin L, constellationMeanLevel const *
          ((∫ y in Ioi r₀, fd ‖x‖ y * slotObservationProb r₀ D μ T L (i.1 + 1) y) /
            ∫ y in Ioi r₀, fd ‖x‖ y) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_congr_ae (hae_slot x (i.1 + 1)), slotMarkKernel_def, Kernel.prod_apply,
        Kernel.const_apply]
      exact clusterSlotMark_prod_integral_eq const hfd_meas (hfd_nn ‖x‖ hx)
        (hfd_int ‖x‖ hx) (hfd_Z ‖x‖ hx) (i.1 + 1)
    rw [hsum, sum_fin_succ_eq_sum_Icc L (fun k ↦ constellationMeanLevel const *
        ((∫ y in Ioi r₀, fd ‖x‖ y * slotObservationProb r₀ D μ T L k y) /
          ∫ y in Ioi r₀, fd ‖x‖ y)),
      ← Finset.mul_sum, ← Finset.sum_div, ← integral_finsetSum (Finset.Icc 1 L) (hfd_slot ‖x‖ hx),
      clusterMeanInterferenceMark_def]
    congr 2; congr 1; ext y; rw [← Finset.mul_sum]
  have hcamp := ProbabilityTheory.integral_clusterShotNoise (excludedParentIntensity lamP r₀)
    (slotMarkKernel const fd r₀) L hh h0 hint_fiber
    ((integrable_clusterMeanInterferenceMark const lamP L hfd_slot hrad).congr hmark_eq.symm)
  have hleft :
      (∫ N, interClusterInterferenceRV const r₀ D μ T L N
          ∂interClusterProcessLaw const fd lamP r₀ L) =
        ∫ N, ProbabilityTheory.clusterShotNoise h L N
          ∂ProbabilityTheory.markedClusterLaw
            (excludedParentIntensity lamP r₀) (slotMarkKernel const fd r₀) L := by
    rw [interClusterProcessLaw_eq_markedClusterLaw]
    have hnull : ∀ᵐ N ∂ProbabilityTheory.markedClusterLaw
        (excludedParentIntensity lamP r₀) (slotMarkKernel const fd r₀) L,
        N (validMarkSet r₀ L M)ᶜ = 0 := by
      refine (lintegral_eq_zero_iff
        (Measure.measurable_coe (measurableSet_validMarkSet r₀ L M).compl)).1 ?_
      rw [← interClusterProcessLaw_eq_markedClusterLaw,
        show (fun N : Measure (Point3 × (Fin L → ℝ × Fin M)) ↦ N (validMarkSet r₀ L M)ᶜ) =
          fun N ↦ ∫⁻ p, (validMarkSet r₀ L M)ᶜ.indicator 1 p ∂N from
          funext fun N ↦ (lintegral_indicator_one (measurableSet_validMarkSet r₀ L M).compl).symm]
      change ∫⁻ ω, ∫⁻ p, (validMarkSet r₀ L M)ᶜ.indicator 1 p ∂id ω
        ∂interClusterProcessLaw const fd lamP r₀ L = 0
      rw [prm_lintegral_lintegral_eq
          (isPoissonRandomMeasure_interClusterProcessLaw const fd lamP r₀ L)
          (measurable_one.indicator (measurableSet_validMarkSet r₀ L M).compl),
        lintegral_indicator_one (measurableSet_validMarkSet r₀ L M).compl,
        markedParentIntensity_compl_validMarkSet]
    refine integral_congr_ae ?_
    filter_upwards [hnull] with N hN
    rw [interClusterInterferenceRV_def, ProbabilityTheory.clusterShotNoise_apply]
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.2 (by simpa [Set.compl_def] using hN)] with p hp
    rw [validMarkSet_def] at hp
    rw [clusterInterferenceContribution_def, ProbabilityTheory.clusterSlotSum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [h, hp.2 i]
  rw [hleft, hcamp, integral_congr_ae hmark_eq, excludedParentIntensity_def,
    integral_smul_measure, ENNReal.toReal_ofReal hlamP, smul_eq_mul,
    integral_point3_shell_radial (by positivity : 0 ≤ 2 * r₀),
    ← mul_assoc, mul_comm lamP (4 * π), mul_assoc]
  exact radial_clusterMean_integral_eq const fd lamP r₀ D μ T L

/-- Integrability of `totalInterferenceRV` under `totalInterferenceMeasure`. -/
theorem integrable_totalInterferenceRV {M : ℕ} (const : ModulationConstellation M)
    {fd0 : ℝ → ℝ} {fd : ℝ → ℝ → ℝ} (lamP : ℝ) {r₀ D μ T : ℝ}
    (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) (L : ℕ)
    (hf0_meas : AEMeasurable fd0 (volume.restrict (Ioi r₀)))
    (hf0_nn : ∀ y ∈ Ioi r₀, 0 ≤ fd0 y) (hf0_int : IntegrableOn fd0 (Ioi r₀))
    (hZ0 : 0 < ∫ y in Ioi r₀, fd0 y)
    (hf0_slot : ∀ i ∈ Finset.Icc 1 (L - 1),
      IntegrableOn (fun y ↦ fd0 y * slotObservationProb r₀ D μ T L i y) (Ioi r₀))
    (hfd_meas : Measurable (Function.uncurry fd))
    (hfd_nn : ∀ r : ℝ, 2 * r₀ < r → ∀ y ∈ Ioi r₀, 0 ≤ fd r y)
    (hfd_int : ∀ r : ℝ, 2 * r₀ < r → IntegrableOn (fd r) (Ioi r₀))
    (hfd_Z : ∀ r : ℝ, 2 * r₀ < r → 0 < ∫ y in Ioi r₀, fd r y)
    (hfd_slot : ∀ r : ℝ, 2 * r₀ < r → ∀ i ∈ Finset.Icc 1 L,
      IntegrableOn (fun y ↦ fd r y * slotObservationProb r₀ D μ T L i y) (Ioi r₀))
    (hrad : ∀ i ∈ Finset.Icc 1 L, IntegrableOn
      (fun r : ℝ ↦ (r ^ 2 * ∫ y in Ioi r₀, fd r y * slotObservationProb r₀ D μ T L i y) /
        ∫ y in Ioi r₀, fd r y) (Ioi (2 * r₀))) :
    Integrable (totalInterferenceRV const r₀ D μ T L)
      (totalInterferenceMeasure const fd0 fd lamP r₀ L) := by
  have := isProbabilityMeasure_intraClusterMeasure const L hf0_nn hf0_int hZ0
  rw [show totalInterferenceRV const r₀ D μ T L = fun ω ↦ intraClusterInterferenceRV const r₀ D μ
      T L ω.1 + interClusterInterferenceRV const r₀ D μ T L ω.2 from
    funext fun ω ↦ totalInterferenceRV_def .., totalInterferenceMeasure_def]
  exact ((integrable_intraClusterInterferenceRV const L
      hf0_meas hf0_nn hf0_int hZ0 hf0_slot).comp_fst _).add
    ((integrable_interClusterInterferenceRV const lamP hr₀ hD hT L
      hfd_meas hfd_nn hfd_int hfd_Z hfd_slot hrad).comp_snd _)

/-- **Lemma 1 (Eq. (14))**: expectation of `totalInterferenceRV` under `totalInterferenceMeasure`
equals `expectedTotalInterference`. -/
theorem integral_totalInterferenceRV {M : ℕ} (const : ModulationConstellation M)
    {fd0 : ℝ → ℝ} {fd : ℝ → ℝ → ℝ} {lamP r₀ D μ T : ℝ}
    (hlamP : 0 ≤ lamP) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) (L : ℕ)
    (hf0_meas : AEMeasurable fd0 (volume.restrict (Ioi r₀)))
    (hf0_nn : ∀ y ∈ Ioi r₀, 0 ≤ fd0 y) (hf0_int : IntegrableOn fd0 (Ioi r₀))
    (hZ0 : 0 < ∫ y in Ioi r₀, fd0 y)
    (hf0_slot : ∀ i ∈ Finset.Icc 1 (L - 1),
      IntegrableOn (fun y ↦ fd0 y * slotObservationProb r₀ D μ T L i y) (Ioi r₀))
    (hfd_meas : Measurable (Function.uncurry fd))
    (hfd_nn : ∀ r : ℝ, 2 * r₀ < r → ∀ y ∈ Ioi r₀, 0 ≤ fd r y)
    (hfd_int : ∀ r : ℝ, 2 * r₀ < r → IntegrableOn (fd r) (Ioi r₀))
    (hfd_Z : ∀ r : ℝ, 2 * r₀ < r → 0 < ∫ y in Ioi r₀, fd r y)
    (hfd_slot : ∀ r : ℝ, 2 * r₀ < r → ∀ i ∈ Finset.Icc 1 L,
      IntegrableOn (fun y ↦ fd r y * slotObservationProb r₀ D μ T L i y) (Ioi r₀))
    (hrad : ∀ i ∈ Finset.Icc 1 L, IntegrableOn
      (fun r : ℝ ↦ (r ^ 2 * ∫ y in Ioi r₀, fd r y * slotObservationProb r₀ D μ T L i y) /
        ∫ y in Ioi r₀, fd r y) (Ioi (2 * r₀))) :
    ∫ ω, totalInterferenceRV const r₀ D μ T L ω
        ∂totalInterferenceMeasure const fd0 fd lamP r₀ L =
      expectedTotalInterference const fd0 fd lamP r₀ D μ T L := by
  have := isProbabilityMeasure_intraClusterMeasure const L hf0_nn hf0_int hZ0
  have hint1 := (integrable_intraClusterInterferenceRV const L
    hf0_meas hf0_nn hf0_int hZ0 hf0_slot).comp_fst (interClusterProcessLaw const fd lamP r₀ L)
  have hint2 := (integrable_interClusterInterferenceRV const lamP hr₀ hD hT L
    hfd_meas hfd_nn hfd_int hfd_Z hfd_slot hrad).comp_snd (intraClusterMeasure const fd0 r₀ L)
  rw [show totalInterferenceRV const r₀ D μ T L = fun ω ↦ intraClusterInterferenceRV const r₀ D μ
      T L ω.1 + interClusterInterferenceRV const r₀ D μ T L ω.2 from
    funext fun ω ↦ totalInterferenceRV_def .., totalInterferenceMeasure_def,
    integral_add hint1 hint2, integral_fun_fst (μ := intraClusterMeasure const fd0 r₀ L)
      (ν := interClusterProcessLaw const fd lamP r₀ L),
    integral_fun_snd (μ := intraClusterMeasure const fd0 r₀ L)
      (ν := interClusterProcessLaw const fd lamP r₀ L),
    probReal_univ, probReal_univ, one_smul, one_smul,
    integral_intraClusterInterferenceRV const L hf0_meas hf0_nn hf0_int hZ0 hf0_slot,
    integral_interClusterInterferenceRV const hlamP hr₀ hD hT L
      hfd_meas hfd_nn hfd_int hfd_Z hfd_slot hrad,
    expectedTotalInterference_def]

/-! ### 4. Unconditional 3D Thomas Cluster Process (TCP) specializations -/

private lemma tcpOrigin_nn {σ r₀ : ℝ} (hσ : 0 < σ) (hr₀ : 0 < r₀) :
    ∀ y ∈ Ioi r₀, 0 ≤ tcpOriginDistancePdf σ y :=
  fun _ hy ↦ tcpOriginDistancePdf_nonneg hσ (hr₀.le.trans (mem_Ioi.1 hy).le)

private lemma integrableOn_tcpOrigin_slot {σ r₀ D μ T : ℝ} {L i : ℕ}
    (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) :
    IntegrableOn (fun y ↦ tcpOriginDistancePdf σ y * slotObservationProb r₀ D μ T L i y)
      (Ioi r₀) := by
  simpa using integrableOn_Ioi_tcpOriginDistancePdf_mul_slotObservationProb_pow
    (μ := μ) (L := L) (i := i) (m := 1) hσ hr₀ hD hT

private lemma integrableOn_tcpCond_slot {σ r₀ D μ T : ℝ} {L i : ℕ} {r : ℝ}
    (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) (hr : 2 * r₀ < r) :
    IntegrableOn (fun y ↦ tcpConditionalDistancePdf σ r y * slotObservationProb r₀ D μ T L i y)
      (Ioi r₀) := by
  obtain ⟨_, _, _, _, hbound⟩ := exists_tcpConditionalDistancePdf_mul_slotObservationProb_pow_bound
    (μ := μ) (L := L) (i := i) (m := 1) hσ hr₀ hD hT le_rfl
  simpa using (hbound r hr).1

private lemma radial_integrableOn_tcp {σ r₀ D μ T : ℝ} {L i : ℕ}
    (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) :
    IntegrableOn (fun r : ℝ ↦ (r ^ 2 * ∫ y in Ioi r₀,
        tcpConditionalDistancePdf σ r y * slotObservationProb r₀ D μ T L i y) /
      ∫ y in Ioi r₀, tcpConditionalDistancePdf σ r y) (Ioi (2 * r₀)) := by
  simpa using integrableOn_Ioi_tcpConditionalDistancePdf_mul_slotObservationProb_pow_div
    (σ := σ) (r₀ := r₀) (D := D) (μ := μ) (T := T) (L := L) (i := i) (m := 1) (k := 2) (a := 1)
    hσ hr₀ hD hT le_rfl

private lemma tcpCond_nn {σ r₀ : ℝ} (hσ : 0 < σ) (hr₀ : 0 < r₀) :
    ∀ r : ℝ, 2 * r₀ < r → ∀ y ∈ Ioi r₀, 0 ≤ tcpConditionalDistancePdf σ r y :=
  fun _ hr _ hy ↦ tcpConditionalDistancePdf_nonneg hσ (by linarith)
    (hr₀.le.trans (mem_Ioi.1 hy).le)

private lemma tcpCond_int {σ r₀ : ℝ} (hσ : 0 < σ) (hr₀ : 0 < r₀) :
    ∀ r : ℝ, 2 * r₀ < r → IntegrableOn (tcpConditionalDistancePdf σ r) (Ioi r₀) :=
  fun _ hr ↦ integrableOn_tcpConditionalDistancePdf_Ioi hσ (by linarith) hr₀.le

private lemma tcpCond_Z {σ r₀ : ℝ} (hσ : 0 < σ) (hr₀ : 0 < r₀) :
    ∀ r : ℝ, 2 * r₀ < r → 0 < ∫ y in Ioi r₀, tcpConditionalDistancePdf σ r y :=
  fun _ hr ↦ integral_Ioi_tcpConditionalDistancePdf_pos hσ (by linarith) hr₀.le

/-- Unconditional probability-measure instance for `intraClusterMeasure` in the 3D TCP. -/
theorem isProbabilityMeasure_intraClusterMeasure_tcp {M : ℕ} (const : ModulationConstellation M)
    {σ r₀ : ℝ} (hσ : 0 < σ) (hr₀ : 0 < r₀) (L : ℕ) :
    IsProbabilityMeasure (intraClusterMeasure const (tcpOriginDistancePdf σ) r₀ L) :=
  isProbabilityMeasure_intraClusterMeasure const L
    (tcpOrigin_nn hσ hr₀) (integrableOn_tcpOriginDistancePdf_Ioi hσ hr₀.le)
    (integral_Ioi_tcpOriginDistancePdf_pos hσ hr₀.le)

/-- Unconditional probability-measure instance for `totalInterferenceMeasure` in the 3D TCP. -/
theorem isProbabilityMeasure_totalInterferenceMeasure_tcp {M : ℕ}
    (const : ModulationConstellation M) {σ r₀ : ℝ} (hσ : 0 < σ) (hr₀ : 0 < r₀)
    (lamP : ℝ) (L : ℕ) :
    IsProbabilityMeasure (totalInterferenceMeasure const (tcpOriginDistancePdf σ)
      (tcpConditionalDistancePdf σ) lamP r₀ L) :=
  isProbabilityMeasure_totalInterferenceMeasure const (tcpConditionalDistancePdf σ) lamP L
    (tcpOrigin_nn hσ hr₀) (integrableOn_tcpOriginDistancePdf_Ioi hσ hr₀.le)
    (integral_Ioi_tcpOriginDistancePdf_pos hσ hr₀.le)

/-- Unconditional integrability of `intraClusterInterferenceRV` in the 3D TCP. -/
theorem integrable_intraClusterInterferenceRV_tcp {M : ℕ} (const : ModulationConstellation M)
    {σ r₀ D μ T : ℝ} (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) (L : ℕ) :
    Integrable (intraClusterInterferenceRV const r₀ D μ T L)
      (intraClusterMeasure const (tcpOriginDistancePdf σ) r₀ L) :=
  integrable_intraClusterInterferenceRV const L (measurable_tcpOriginDistancePdf σ).aemeasurable
    (tcpOrigin_nn hσ hr₀) (integrableOn_tcpOriginDistancePdf_Ioi hσ hr₀.le)
    (integral_Ioi_tcpOriginDistancePdf_pos hσ hr₀.le)
    fun _ _ ↦ integrableOn_tcpOrigin_slot hσ hr₀ hD hT

/-- Unconditional Lemma 1 (Eq. (15)) and Appendix B (Eq. (37)) in the 3D TCP. -/
theorem integral_intraClusterInterferenceRV_tcp {M : ℕ} (const : ModulationConstellation M)
    {σ r₀ D μ T : ℝ} (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) (L : ℕ) :
    ∫ ω, intraClusterInterferenceRV const r₀ D μ T L ω
        ∂intraClusterMeasure const (tcpOriginDistancePdf σ) r₀ L =
      expectedIntraClusterInterference const (tcpOriginDistancePdf σ) r₀ D μ T L :=
  integral_intraClusterInterferenceRV const L (measurable_tcpOriginDistancePdf σ).aemeasurable
    (tcpOrigin_nn hσ hr₀) (integrableOn_tcpOriginDistancePdf_Ioi hσ hr₀.le)
    (integral_Ioi_tcpOriginDistancePdf_pos hσ hr₀.le)
    fun _ _ ↦ integrableOn_tcpOrigin_slot hσ hr₀ hD hT

/-- Joint measurability of `Function.uncurry (tcpConditionalDistancePdf σ)`. -/
theorem measurable_uncurry_tcpConditionalDistancePdf (σ : ℝ) :
    Measurable (Function.uncurry (tcpConditionalDistancePdf σ)) :=
  measurable_tcpConditionalDistancePdf σ

/-- Unconditional integrability of `clusterInterferenceContribution` in the 3D TCP. -/
theorem integrable_clusterInterferenceContribution_tcp {M : ℕ}
    (const : ModulationConstellation M) {σ r₀ D μ T : ℝ}
    (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) (lamP : ℝ) (L : ℕ) :
    Integrable (clusterInterferenceContribution const r₀ D μ T L)
      (markedParentIntensity const (tcpConditionalDistancePdf σ) lamP r₀ L) :=
  integrable_clusterInterferenceContribution const lamP hr₀ hD hT L
    (measurable_uncurry_tcpConditionalDistancePdf σ) (tcpCond_nn hσ hr₀) (tcpCond_int hσ hr₀)
    (tcpCond_Z hσ hr₀) (fun _ hr _ _ ↦ integrableOn_tcpCond_slot hσ hr₀ hD hT hr)
    fun _ _ ↦ radial_integrableOn_tcp hσ hr₀ hD hT

/-- Unconditional integrability of `interClusterInterferenceRV` in the 3D TCP. -/
theorem integrable_interClusterInterferenceRV_tcp {M : ℕ} (const : ModulationConstellation M)
    {σ r₀ D μ T : ℝ} (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T)
    (lamP : ℝ) (L : ℕ) :
    Integrable (interClusterInterferenceRV const r₀ D μ T L)
      (interClusterProcessLaw const (tcpConditionalDistancePdf σ) lamP r₀ L) := by
  rw [show interClusterInterferenceRV const r₀ D μ T L = fun N ↦
      ∫ p, clusterInterferenceContribution const r₀ D μ T L p ∂N from
    funext fun N ↦ interClusterInterferenceRV_def ..]
  exact prm_integrable_integral
    (isPoissonRandomMeasure_interClusterProcessLaw const (tcpConditionalDistancePdf σ) lamP r₀ L)
    (integrable_clusterInterferenceContribution_tcp const hσ hr₀ hD hT lamP L)

/-- Unconditional Lemma 1 (Eq. (16)) and Appendix B (Eq. (38)) in the 3D TCP. -/
theorem integral_interClusterInterferenceRV_tcp {M : ℕ} (const : ModulationConstellation M)
    {σ lamP r₀ D μ T : ℝ} (hσ : 0 < σ) (hlamP : 0 ≤ lamP) (hr₀ : 0 < r₀) (hD : 0 < D)
    (hT : 0 < T) (L : ℕ) :
    ∫ N, interClusterInterferenceRV const r₀ D μ T L N
        ∂interClusterProcessLaw const (tcpConditionalDistancePdf σ) lamP r₀ L =
      expectedInterClusterInterference const (tcpConditionalDistancePdf σ) lamP r₀ D μ T L :=
  integral_interClusterInterferenceRV const hlamP hr₀ hD hT L
    (measurable_uncurry_tcpConditionalDistancePdf σ) (tcpCond_nn hσ hr₀) (tcpCond_int hσ hr₀)
    (tcpCond_Z hσ hr₀) (fun _ hr _ _ ↦ integrableOn_tcpCond_slot hσ hr₀ hD hT hr)
    fun _ _ ↦ radial_integrableOn_tcp hσ hr₀ hD hT

/-- Unconditional integrability of `totalInterferenceRV` in the 3D TCP. -/
theorem integrable_totalInterferenceRV_tcp {M : ℕ} (const : ModulationConstellation M)
    {σ r₀ D μ T : ℝ} (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T)
    (lamP : ℝ) (L : ℕ) :
    Integrable (totalInterferenceRV const r₀ D μ T L)
      (totalInterferenceMeasure const (tcpOriginDistancePdf σ)
        (tcpConditionalDistancePdf σ) lamP r₀ L) := by
  have := isProbabilityMeasure_intraClusterMeasure const L
    (tcpOrigin_nn hσ hr₀) (integrableOn_tcpOriginDistancePdf_Ioi hσ hr₀.le)
    (integral_Ioi_tcpOriginDistancePdf_pos hσ hr₀.le)
  rw [show totalInterferenceRV const r₀ D μ T L = fun ω ↦ intraClusterInterferenceRV const r₀ D μ
      T L ω.1 + interClusterInterferenceRV const r₀ D μ T L ω.2 from
    funext fun ω ↦ totalInterferenceRV_def .., totalInterferenceMeasure_def]
  exact ((integrable_intraClusterInterferenceRV_tcp const hσ hr₀ hD hT L).comp_fst _).add
    ((integrable_interClusterInterferenceRV_tcp const hσ hr₀ hD hT lamP L).comp_snd _)

/-- Unconditional Lemma 1 (Eq. (14)) in the 3D TCP. -/
theorem integral_totalInterferenceRV_tcp {M : ℕ} (const : ModulationConstellation M)
    {σ lamP r₀ D μ T : ℝ} (hσ : 0 < σ) (hlamP : 0 ≤ lamP) (hr₀ : 0 < r₀) (hD : 0 < D)
    (hT : 0 < T) (L : ℕ) :
    ∫ ω, totalInterferenceRV const r₀ D μ T L ω
        ∂totalInterferenceMeasure const (tcpOriginDistancePdf σ)
          (tcpConditionalDistancePdf σ) lamP r₀ L =
      expectedTotalInterference const (tcpOriginDistancePdf σ)
        (tcpConditionalDistancePdf σ) lamP r₀ D μ T L :=
  integral_totalInterferenceRV const hlamP hr₀ hD hT L
    (measurable_tcpOriginDistancePdf σ).aemeasurable (tcpOrigin_nn hσ hr₀)
    (integrableOn_tcpOriginDistancePdf_Ioi hσ hr₀.le)
    (integral_Ioi_tcpOriginDistancePdf_pos hσ hr₀.le)
    (fun _ _ ↦ integrableOn_tcpOrigin_slot hσ hr₀ hD hT)
    (measurable_uncurry_tcpConditionalDistancePdf σ) (tcpCond_nn hσ hr₀) (tcpCond_int hσ hr₀)
    (tcpCond_Z hσ hr₀) (fun _ hr _ _ ↦ integrableOn_tcpCond_slot hσ hr₀ hD hT hr)
    fun _ _ ↦ radial_integrableOn_tcp hσ hr₀ hD hT

/-- Non-negativity of `expectedIntraClusterInterference` in the 3D TCP. -/
theorem expectedIntraClusterInterference_tcp_nonneg {M : ℕ} (const : ModulationConstellation M)
    {σ r₀ D μ T : ℝ} (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) (L : ℕ) :
    0 ≤ expectedIntraClusterInterference const (tcpOriginDistancePdf σ) r₀ D μ T L := by
  have := isFiniteMeasure_conditionalDistanceMeasure_of_pos
    (integral_Ioi_tcpOriginDistancePdf_pos hσ hr₀.le)
  rw [← integral_intraClusterInterferenceRV_tcp const hσ hr₀ hD hT L]
  exact integral_nonneg_of_ae
    (ae_nonneg_intraClusterInterferenceRV const (tcpOriginDistancePdf σ) hr₀ hD hT L)

/-- Non-negativity of `expectedInterClusterInterference` in the 3D TCP. -/
theorem expectedInterClusterInterference_tcp_nonneg {M : ℕ} (const : ModulationConstellation M)
    {σ lamP r₀ D μ T : ℝ} (hσ : 0 < σ) (hlamP : 0 ≤ lamP) (hr₀ : 0 < r₀) (hD : 0 < D)
    (hT : 0 < T) (L : ℕ) :
    0 ≤ expectedInterClusterInterference const (tcpConditionalDistancePdf σ) lamP r₀ D μ T L := by
  rw [← integral_interClusterInterferenceRV_tcp const hσ hlamP hr₀ hD hT L]
  exact integral_nonneg_of_ae
    (ae_nonneg_interClusterInterferenceRV const (tcpConditionalDistancePdf σ) lamP hr₀ hD hT L)

/-- Non-negativity of `expectedTotalInterference` in the 3D TCP. -/
theorem expectedTotalInterference_tcp_nonneg {M : ℕ} (const : ModulationConstellation M)
    {σ lamP r₀ D μ T : ℝ} (hσ : 0 < σ) (hlamP : 0 ≤ lamP) (hr₀ : 0 < r₀) (hD : 0 < D)
    (hT : 0 < T) (L : ℕ) :
    0 ≤ expectedTotalInterference const (tcpOriginDistancePdf σ)
      (tcpConditionalDistancePdf σ) lamP r₀ D μ T L := by
  rw [expectedTotalInterference_def]
  exact add_nonneg (expectedIntraClusterInterference_tcp_nonneg const hσ hr₀ hD hT L)
    (expectedInterClusterInterference_tcp_nonneg const hσ hlamP hr₀ hD hT L)

private lemma setIntegral_Ioi_pos_of_forall_pos {a : ℝ} {g : ℝ → ℝ}
    (hint : IntegrableOn g (Ioi a)) (hpos : ∀ x ∈ Ioi a, 0 < g x) : 0 < ∫ x in Ioi a, g x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ (hpos x hx).le) hint]
  exact lt_of_lt_of_le (by simp) (measure_mono fun x hx ↦ ⟨ne_of_gt (hpos x hx), hx⟩)

private lemma expectedInterClusterInterference_tcp_unit_pos {σ r₀ D μ T : ℝ}
    (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) {L : ℕ} (hL : 1 ≤ L) :
    0 < ∫ x in Ioi (2 * r₀),
      (x ^ 2 * ∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y *
          ∑ i ∈ Finset.Icc 1 L, slotObservationProb r₀ D μ T L i y) /
        ∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y := by
  have hint_rad : IntegrableOn (fun x : ℝ ↦
      (x ^ 2 * ∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y *
          ∑ i ∈ Finset.Icc 1 L, slotObservationProb r₀ D μ T L i y) /
        ∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y) (Ioi (2 * r₀)) := by
    refine IntegrableOn.congr_fun (integrable_finsetSum (Finset.Icc 1 L) fun i _ ↦
        radial_integrableOn_tcp (μ := μ) (L := L) (i := i) hσ hr₀ hD hT)
      (fun x hx ↦ ?_) measurableSet_Ioi
    rw [← Finset.sum_div, ← Finset.mul_sum, ← integral_finsetSum (Finset.Icc 1 L)
      (fun i _ ↦ integrableOn_tcpCond_slot (μ := μ) (L := L) (i := i) hσ hr₀ hD hT hx)]
    congr 2; congr 1 with y; rw [← Finset.mul_sum]
  refine setIntegral_Ioi_pos_of_forall_pos hint_rad fun x hx ↦ ?_
  have hx_pos : 0 < x := by linarith [mem_Ioi.1 hx]
  have hint_yx : IntegrableOn (fun y : ℝ ↦ tcpConditionalDistancePdf σ x y *
      ∑ i ∈ Finset.Icc 1 L, slotObservationProb r₀ D μ T L i y) (Ioi r₀) := by
    rw [show (fun y : ℝ ↦ tcpConditionalDistancePdf σ x y *
        ∑ i ∈ Finset.Icc 1 L, slotObservationProb r₀ D μ T L i y) =
      fun y ↦ ∑ i ∈ Finset.Icc 1 L,
        tcpConditionalDistancePdf σ x y * slotObservationProb r₀ D μ T L i y by
      ext y; rw [Finset.mul_sum]]
    exact integrable_finsetSum _ fun _ _ ↦ integrableOn_tcpCond_slot hσ hr₀ hD hT hx
  exact div_pos (mul_pos (pow_pos hx_pos 2)
    (setIntegral_Ioi_pos_of_forall_pos hint_yx fun y hy ↦
      mul_pos (tcpConditionalDistancePdf_pos hσ hx_pos (hr₀.trans (mem_Ioi.1 hy)))
        (Finset.sum_pos (fun _ _ ↦ slotObservationProb_pos hr₀ hD hT (hr₀.trans (mem_Ioi.1 hy)))
          ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hL⟩⟩)))
    (integral_Ioi_tcpConditionalDistancePdf_pos hσ hx_pos hr₀.le)

/-- **Section IV (line 335)**: strict positivity of `expectedInterClusterInterference` in the
3D TCP whenever `0 < lamP`, `0 < σ`, `0 < r₀`, `0 < D`, `0 < T`, and `1 ≤ L`. -/
theorem expectedInterClusterInterference_tcp_pos {M : ℕ} (const : ModulationConstellation M)
    {σ lamP r₀ D μ T : ℝ} (hσ : 0 < σ) (hlamP : 0 < lamP) (hr₀ : 0 < r₀) (hD : 0 < D)
    (hT : 0 < T) {L : ℕ} (hL : 1 ≤ L) :
    0 < expectedInterClusterInterference const (tcpConditionalDistancePdf σ) lamP r₀ D μ T L := by
  rw [expectedInterClusterInterference_eq_constellationMeanLevel_mul]
  exact mul_pos (constellationMeanLevel_pos const) (mul_pos (by positivity)
    (expectedInterClusterInterference_tcp_unit_pos hσ hr₀ hD hT hL))

/-- **Section IV (line 335)**: `expectedInterClusterInterference` in the 3D TCP increases strictly
linearly with the parent PPP intensity `λ_p`. -/
theorem expectedInterClusterInterference_tcp_strictMono_intensity {M : ℕ}
    (const : ModulationConstellation M) {σ r₀ D μ T : ℝ}
    (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) {L : ℕ} (hL : 1 ≤ L) :
    StrictMono fun lamP : ℝ ↦
      expectedInterClusterInterference const (tcpConditionalDistancePdf σ) lamP r₀ D μ T L := by
  intro lam₁ lam₂ hlt; dsimp only
  rw [expectedInterClusterInterference_linear_intensity,
    expectedInterClusterInterference_linear_intensity const _ lam₂]
  exact mul_lt_mul_of_pos_right hlt
    (expectedInterClusterInterference_tcp_pos const (μ := μ) hσ one_pos hr₀ hD hT hL)

/-- **Section IV (line 335)**: `expectedInterClusterInterference` in the 3D TCP increases strictly
linearly with the constellation mean level `(1 / M) ∑_{j=1}^M x_j` whenever `0 < lamP`. -/
theorem expectedInterClusterInterference_tcp_strictMono_meanLevel {M₁ M₂ : ℕ}
    (const₁ : ModulationConstellation M₁) (const₂ : ModulationConstellation M₂)
    {σ lamP r₀ D μ T : ℝ} (hσ : 0 < σ) (hlamP : 0 < lamP) (hr₀ : 0 < r₀) (hD : 0 < D)
    (hT : 0 < T) {L : ℕ} (hL : 1 ≤ L)
    (hmean : constellationMeanLevel const₁ < constellationMeanLevel const₂) :
    expectedInterClusterInterference const₁ (tcpConditionalDistancePdf σ) lamP r₀ D μ T L <
      expectedInterClusterInterference const₂ (tcpConditionalDistancePdf σ) lamP r₀ D μ T L := by
  rw [expectedInterClusterInterference_eq_constellationMeanLevel_mul,
    expectedInterClusterInterference_eq_constellationMeanLevel_mul const₂]
  exact mul_lt_mul_of_pos_right hmean (mul_pos (by positivity)
    (expectedInterClusterInterference_tcp_unit_pos hσ hr₀ hD hT hL))

/-- **End-to-end 3D TCP approximate ML detector optimality (Section IV, Eqs. (13), (17)–(18))**:
instantiating `pLL = slotObservationProb r₀ D μ T L L ‖y₀‖` and
`E_I = expectedTotalInterference const (tcpOriginDistancePdf σ)`
`(tcpConditionalDistancePdf σ) lamP r₀ D μ T L` for any `y₀ ≠ 0`, `σ > 0`, `lamP ≥ 0`, `r₀ > 0`,
`D > 0`, `T > 0`, and `lam0 > 0`, the multi-threshold detector globally maximizes both
`approxPoissonLikelihood` and `receivedMoleculeLaw` over all constellation symbols `j : Fin M`. -/
theorem approxMlDetector_optimality_for_tcp {M : ℕ} (const : ModulationConstellation M)
    {y₀ : Point3} (hy₀ : y₀ ≠ 0) {σ lamP r₀ D μ T lam0 : ℝ}
    (hσ : 0 < σ) (hlamP : 0 ≤ lamP) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) (hlam0 : 0 < lam0)
    (L y : ℕ) (j : Fin M) :
    let pLL := slotObservationProb r₀ D μ T L L ‖y₀‖
    let E_I := expectedTotalInterference const (tcpOriginDistancePdf σ)
      (tcpConditionalDistancePdf σ) lamP r₀ D μ T L
    approxPoissonLikelihood (pLL * const.levels j + E_I + lam0 * T) y ≤
      approxPoissonLikelihood
        (pLL * const.levels
          (thresholdDetectorIndex const.two_le (detectorThresholds const pLL E_I lam0 T) y) +
          E_I + lam0 * T) y ∧
      (receivedMoleculeLaw (Real.toNNReal (pLL * const.levels j + E_I + lam0 * T))).real {y} ≤
        (receivedMoleculeLaw (Real.toNNReal
          (pLL * const.levels
            (thresholdDetectorIndex const.two_le (detectorThresholds const pLL E_I lam0 T) y) +
            E_I + lam0 * T))).real {y} := by
  intro pLL E_I
  have hpLL : 0 < pLL := slotObservationProb_pos hr₀ hD hT (norm_pos_iff.2 hy₀)
  have hEI : 0 ≤ E_I := expectedTotalInterference_tcp_nonneg const hσ hlamP hr₀ hD hT L
  have hbg : 0 < E_I + lam0 * T := by linarith [mul_pos hlam0 hT]
  exact ⟨approxMlDetector_optimality const hpLL hbg y j,
    approxMlDetector_argmax const hpLL hbg y j⟩

/-! ### 5. Table 1 non-vacuity witness -/

/-- Non-vacuity witness on Table 1 (`lamP = 2e-6`, `r₀ = 5`, `D = 40`, `μ = 0.1`, `σ = 20`,
`T = 0.5`, `L = 5`, `table1Constellation = {0, 60}`): proves strict positivity of expected
intra-cluster, inter-cluster, and total interference, and equality with the product-space
expectation `∫ ω, totalInterferenceRV ... ω ∂totalInterferenceMeasure ...`. -/
theorem table1_interference_nonvacuous :
    0 < expectedIntraClusterInterference table1Constellation
        (tcpOriginDistancePdf 20) 5 40 0.1 0.5 5 ∧
      0 < expectedInterClusterInterference table1Constellation
          (tcpConditionalDistancePdf 20) 2e-6 5 40 0.1 0.5 5 ∧
      0 < expectedTotalInterference table1Constellation
          (tcpOriginDistancePdf 20) (tcpConditionalDistancePdf 20) 2e-6 5 40 0.1 0.5 5 ∧
      expectedTotalInterference table1Constellation
          (tcpOriginDistancePdf 20) (tcpConditionalDistancePdf 20) 2e-6 5 40 0.1 0.5 5 =
        ∫ ω, totalInterferenceRV table1Constellation 5 40 0.1 0.5 5 ω
          ∂totalInterferenceMeasure table1Constellation
            (tcpOriginDistancePdf 20) (tcpConditionalDistancePdf 20) 2e-6 5 5 := by
  have hmean := constellationMeanLevel_pos table1Constellation
  have hintra_pos :
      0 < expectedIntraClusterInterference table1Constellation
          (tcpOriginDistancePdf 20) 5 40 0.1 0.5 5 := by
    rw [expectedIntraClusterInterference_eq_constellationMeanLevel_mul]
    have hint_num : IntegrableOn (fun y : ℝ ↦ tcpOriginDistancePdf 20 y *
        ∑ i ∈ Finset.Icc 1 (5 - 1), slotObservationProb 5 40 0.1 0.5 5 i y) (Ioi (5 : ℝ)) := by
      rw [show (fun y : ℝ ↦ tcpOriginDistancePdf 20 y *
          ∑ i ∈ Finset.Icc 1 (5 - 1), slotObservationProb 5 40 0.1 0.5 5 i y) =
        fun y ↦ ∑ i ∈ Finset.Icc 1 (5 - 1),
          tcpOriginDistancePdf 20 y * slotObservationProb 5 40 0.1 0.5 5 i y by
        ext y; rw [Finset.mul_sum]]
      exact integrable_finsetSum _ fun _ _ ↦
        integrableOn_tcpOrigin_slot (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine mul_pos hmean (div_pos (setIntegral_Ioi_pos_of_forall_pos hint_num fun y hy ↦
      mul_pos (tcpOriginDistancePdf_pos (by norm_num) (by linarith [mem_Ioi.1 hy]))
        (Finset.sum_pos (fun _ _ ↦ slotObservationProb_pos (by norm_num) (by norm_num)
          (by norm_num) (by linarith [mem_Ioi.1 hy])) ⟨1, by simp⟩))
      (integral_Ioi_tcpOriginDistancePdf_pos (by norm_num) (by norm_num)))
  have hinter_pos :
      0 < expectedInterClusterInterference table1Constellation
          (tcpConditionalDistancePdf 20) 2e-6 5 40 0.1 0.5 5 :=
    expectedInterClusterInterference_tcp_pos table1Constellation
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega)
  have htot_pos :
      0 < expectedTotalInterference table1Constellation
          (tcpOriginDistancePdf 20) (tcpConditionalDistancePdf 20) 2e-6 5 40 0.1 0.5 5 := by
    rw [expectedTotalInterference_def]; exact add_pos hintra_pos hinter_pos
  have heq_rv :
      expectedTotalInterference table1Constellation
          (tcpOriginDistancePdf 20) (tcpConditionalDistancePdf 20) 2e-6 5 40 0.1 0.5 5 =
        ∫ ω, totalInterferenceRV table1Constellation 5 40 0.1 0.5 5 ω
          ∂totalInterferenceMeasure table1Constellation
            (tcpOriginDistancePdf 20) (tcpConditionalDistancePdf 20) 2e-6 5 5 :=
    (integral_totalInterferenceRV_tcp table1Constellation
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 5).symm
  exact ⟨hintra_pos, hinter_pos, htot_pos, heq_rv⟩

end Papers.arxiv_2208_14213
