module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Harpreet
   S. Dhillon, Leandros Tassiulas, "Fundamentals of Clustered Molecular Nanonetworks",
   arXiv:2208.14213 (v2), https://arxiv.org/abs/2208.14213. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2208_14213.ClusterModel
public import Papers.arxiv_2208_14213.TcpDistanceDistributions
public import TauCeti.MeasureTheory.Measure.ProductKernel
public import TauCeti.Probability.Density
public import TauCeti.Probability.Kernel.ProbabilityMeasure
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.WithDensity
import TauCeti.Probability.PointProcess.Poisson.Construction

/-!
# Stochastic Interference Model and Marked Poisson Cluster Process

This module formalizes the deterministic interference sums and the marked-Poisson-cluster
interference probability model of Azimi-Abarghouyi, Dhillon, and Tassiulas (`arXiv:2208.14213v2`,
Section IV, Eqs. (11)–(12)) and connects the 3D Thomas cluster process spatial law directly to the
1D conditional and origin distance measures (Sections III–IV, Appendix B):

- `Papers.arxiv_2208_14213.intraClusterInterference`, `interClusterInterference`,
  `constellationMeanLevel`, `clusterMeanInterferenceMark`: deterministic interference sums
  (Eqs. (11)–(12)), constellation mean level, and conditional per-cluster mark.
- `Papers.arxiv_2208_14213.conditionalDistanceMeasure`, `uniformConstellationMeasure`,
  `slotSampleMeasure`, `intraClusterMeasure`, `intraClusterInterferenceRV`: product probability
  space and random variable `ℐ_L^{intra}` for the reference cluster.
- `Papers.arxiv_2208_14213.conditionalDistanceKernel`, `slotMarkKernel`,
  `clusterSlotMarkKernel`, `markedParentIntensity`, `interClusterProcessLaw`, `validMarkSet`,
  `clusterInterferenceContribution`, `interClusterInterferenceRV`, `totalInterferenceMeasure`,
  `totalInterferenceRV`: marked parent PPP law, `ℐ_L^{inter}`, total interference `ℐ_L`, and the
  single-cluster zero-intensity limit (`lamP ≤ 0`).
- `Papers.arxiv_2208_14213.map_norm_add_tcpOffspringSpatialMeasure_eq`,
  `Papers.arxiv_2208_14213.cond_map_norm_add_tcpOffspringSpatialMeasure_eq`,
  `Papers.arxiv_2208_14213.conditionalDistanceKernel_tcp_eq_cond_map_norm_add`,
  `Papers.arxiv_2208_14213.map_norm_tcpOffspringSpatialMeasure_eq`,
  `Papers.arxiv_2208_14213.cond_map_norm_tcpOffspringSpatialMeasure_eq`: 3D-to-1D pushforward and
  conditional distance bridges from `tcpOffspringSpatialMeasure σ` to `conditionalDistanceMeasure`
  and `conditionalDistanceKernel`.

## Source correspondence

- `Bio_Nano_SG_Revised.tex` (`arXiv:2208.14213v2`, Sections III–IV
  & Appendix B): Eqs. (6)–(9), (11)–(12), (36), and Section II.A single-cluster limit (`λ_p = 0`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_14213

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

/-! ### 1. Deterministic interference expressions and constellation mean (Eqs. (11)–(12)) -/

/-- Intra-cluster inter-symbol interference `ℐ_L^{intra}` (Eq. (11)) from slots `1, ..., L - 1`
in the reference cluster at slot distances `d` and transmitted levels `X`. -/
def intraClusterInterference (r₀ D μ T : ℝ) (L : ℕ)
    (d : Fin (L - 1) → ℝ) (X : Fin (L - 1) → ℝ) : ℝ :=
  ∑ i : Fin (L - 1), slotObservationProb r₀ D μ T L (i.1 + 1) (d i) * X i

/-- Unfolding lemma for `intraClusterInterference`. -/
theorem intraClusterInterference_def (r₀ D μ T : ℝ) (L : ℕ) (d X : Fin (L - 1) → ℝ) :
    intraClusterInterference r₀ D μ T L d X =
      ∑ i : Fin (L - 1), slotObservationProb r₀ D μ T L (i.1 + 1) (d i) * X i := by rfl

/-- Inter-cluster interference `ℐ_L^{inter}` (Eq. (12)) from external clusters in `parents`,
with relative NM offsets `offsets` and transmitted symbols `X`. -/
def interClusterInterference (r₀ D μ T : ℝ) (L : ℕ) (parents : Finset Point3)
    (offsets : Point3 → Fin L → Point3) (X : Point3 → Fin L → ℝ) : ℝ :=
  ∑ x ∈ parents, ∑ i : Fin L,
    slotObservationProb r₀ D μ T L (i.1 + 1) ‖x + offsets x i‖ * X x i

/-- Unfolding lemma for `interClusterInterference`. -/
theorem interClusterInterference_def (r₀ D μ T : ℝ) (L : ℕ) (parents : Finset Point3)
    (offsets : Point3 → Fin L → Point3) (X : Point3 → Fin L → ℝ) :
    interClusterInterference r₀ D μ T L parents offsets X = ∑ x ∈ parents, ∑ i : Fin L,
      slotObservationProb r₀ D μ T L (i.1 + 1) ‖x + offsets x i‖ * X x i := by rfl

/-- Uniform constellation mean `(1 / M) ∑_{j=1}^M x_j`. -/
def constellationMeanLevel {M : ℕ} (const : ModulationConstellation M) : ℝ :=
  (∑ j : Fin M, const.levels j) / (M : ℝ)

/-- Unfolding lemma for `constellationMeanLevel`. -/
theorem constellationMeanLevel_def {M : ℕ} (const : ModulationConstellation M) :
    constellationMeanLevel const = (∑ j : Fin M, const.levels j) / (M : ℝ) := by rfl

/-- `constellationMeanLevel const` is strictly positive for every `ModulationConstellation M`. -/
theorem constellationMeanLevel_pos {M : ℕ} (const : ModulationConstellation M) :
    0 < constellationMeanLevel const := by
  rw [constellationMeanLevel_def]
  have hM0 : 0 < M := lt_of_lt_of_le (by omega) const.two_le
  have hlt := const.strictMono (Fin.mk_lt_mk.2 Nat.zero_lt_one : (⟨0, hM0⟩ : Fin M) < ⟨1,
    lt_of_lt_of_le (by omega) const.two_le⟩)
  have h0_le := const.nonneg ⟨0, hM0⟩
  have hsum_ge := Finset.single_le_sum (fun j _ ↦ const.nonneg j)
    (Finset.mem_univ (⟨1, lt_of_lt_of_le (by omega) const.two_le⟩ : Fin M))
  exact div_pos (by linarith) (by positivity)

/-- Conditional expected interference contributed by an external cluster at parent distance
`r = ‖x‖` (`\eqref{inter_cluster_omid}`, step `(a)`). -/
def clusterMeanInterferenceMark {M : ℕ} (const : ModulationConstellation M)
    (fd : ℝ → ℝ → ℝ) (r₀ D μ T : ℝ) (L : ℕ) (r : ℝ) : ℝ :=
  constellationMeanLevel const *
    ((∫ y in Ioi r₀, fd r y * ∑ i ∈ Finset.Icc 1 L, slotObservationProb r₀ D μ T L i y) /
      ∫ y in Ioi r₀, fd r y)

/-- Unfolding lemma for `clusterMeanInterferenceMark`. -/
theorem clusterMeanInterferenceMark_def {M : ℕ} (const : ModulationConstellation M)
    (fd : ℝ → ℝ → ℝ) (r₀ D μ T : ℝ) (L : ℕ) (r : ℝ) :
    clusterMeanInterferenceMark const fd r₀ D μ T L r = constellationMeanLevel const *
      ((∫ y in Ioi r₀, fd r y * ∑ i ∈ Finset.Icc 1 L, slotObservationProb r₀ D μ T L i y) /
        ∫ y in Ioi r₀, fd r y) := by rfl

/-! ### 2. Genuine probability measures and random variables for `ℐ_L^{intra}`, `ℐ_L^{inter}`,
`ℐ_L` -/

/-- Measurability of the time-slot observation probability
`d ↦ slotObservationProb r₀ D μ T L i d`. -/
theorem measurable_slotObservationProb (r₀ D μ T : ℝ) (L i : ℕ) :
    Measurable (slotObservationProb r₀ D μ T L i) := by
  have hfun : slotObservationProb r₀ D μ T L i = fun d ↦ Real.exp (-μ * (((L - i + 1 : ℕ) : ℝ)
      * T)) * ((1 / 2) * (TauCeti.Real.erf ((r₀ - d) / (2 * Real.sqrt (D * (((L - i + 1 : ℕ) : ℝ)
      * T)))) + TauCeti.Real.erf ((r₀ + d) / (2 * Real.sqrt (D * (((L - i + 1 : ℕ) : ℝ) * T)))))
      + (Real.sqrt (D * (((L - i + 1 : ℕ) : ℝ) * T)) / (Real.sqrt π * d)) * (Real.exp (-(r₀ + d) ^
      2 / (4 * D * (((L - i + 1 : ℕ) : ℝ) * T))) - Real.exp (-(r₀ - d) ^ 2 / (4 * D *
      (((L - i + 1 : ℕ) : ℝ) * T))))) :=
    funext fun d ↦
      (slotObservationProb_def r₀ D μ T L i d).trans (channelObservationProb_def _ _ _ _ _)
  rw [hfun]; have := TauCeti.Real.continuous_erf.measurable; fun_prop

/-- Reindexing a sum over `i : Fin n` at `i.1 + 1` to `Finset.Icc 1 n`. -/
theorem sum_fin_succ_eq_sum_Icc (n : ℕ) (f : ℕ → ℝ) :
    (∑ i : Fin n, f (i.1 + 1)) = ∑ k ∈ Finset.Icc 1 n, f k := by
  refine Finset.sum_bij (fun i _ ↦ i.1 + 1) (fun i _ ↦ Finset.mem_Icc.2 ⟨Nat.succ_pos _, i.isLt⟩)
    (fun i _ j _ h ↦ Fin.ext (by omega)) (fun k hk ↦ ?_) fun _ _ ↦ rfl
  rcases Finset.mem_Icc.1 hk with ⟨hk1, hkn⟩
  exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩

/-- Truncated conditional distance law on `(r₀, ∞)` obtained by normalizing `f` on `Ioi r₀`. -/
def conditionalDistanceMeasure (f : ℝ → ℝ) (r₀ : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (∫ y in Ioi r₀, f y))⁻¹ •
    (volume.restrict (Ioi r₀)).withDensity (fun y ↦ ENNReal.ofReal (f y))

/-- Unfolding lemma for `conditionalDistanceMeasure`. -/
theorem conditionalDistanceMeasure_def (f : ℝ → ℝ) (r₀ : ℝ) :
    conditionalDistanceMeasure f r₀ = (ENNReal.ofReal (∫ y in Ioi r₀, f y))⁻¹ •
      (volume.restrict (Ioi r₀)).withDensity (fun y ↦ ENNReal.ofReal (f y)) := by rfl

/-- Evaluation of `conditionalDistanceMeasure f r₀` on a measurable set `s`. -/
theorem conditionalDistanceMeasure_apply (f : ℝ → ℝ) (r₀ : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    conditionalDistanceMeasure f r₀ s =
      (ENNReal.ofReal (∫ y in Ioi r₀, f y))⁻¹ * ∫⁻ y in s ∩ Ioi r₀, ENNReal.ofReal (f y) := by
  rw [conditionalDistanceMeasure_def, smul_apply, smul_eq_mul, withDensity_apply _ hs,
    Measure.restrict_restrict hs]

/-- Measurability of `x ↦ conditionalDistanceMeasure (fd ‖x‖) r₀` for jointly measurable `fd`. -/
theorem measurable_conditionalDistanceMeasure_norm {fd : ℝ → ℝ → ℝ} (r₀ : ℝ)
    (hfd : Measurable (Function.uncurry fd)) :
    Measurable (fun x : Point3 ↦ conditionalDistanceMeasure (fd ‖x‖) r₀) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp_rw [conditionalDistanceMeasure_apply _ r₀ hs]
  have hnorm : Measurable (fun p : Point3 × ℝ ↦ fd ‖p.1‖ p.2) :=
    hfd.comp (continuous_norm.measurable.prodMap measurable_id)
  have hint_meas : Measurable (fun x : Point3 ↦ ∫ y in Ioi r₀, fd ‖x‖ y) :=
    hnorm.stronglyMeasurable.integral_prod_right'.measurable
  have hlin_meas : Measurable (fun x : Point3 ↦ ∫⁻ y in s ∩ Ioi r₀, ENNReal.ofReal (fd ‖x‖ y)) :=
    Measurable.lintegral_prod_right' (ν := volume.restrict (s ∩ Ioi r₀))
      (ENNReal.measurable_ofReal.comp hnorm)
  exact hint_meas.ennreal_ofReal.inv.mul hlin_meas

/-- `conditionalDistanceMeasure f r₀` is a finite measure whenever `0 < ∫ y in Ioi r₀, f y`. -/
theorem isFiniteMeasure_conditionalDistanceMeasure_of_pos {f : ℝ → ℝ} {r₀ : ℝ}
    (hZ : 0 < ∫ y in Ioi r₀, f y) : IsFiniteMeasure (conditionalDistanceMeasure f r₀) := by
  have hint : IntegrableOn f (Ioi r₀) := by
    by_contra hnot; rw [MeasureTheory.integral_undef hnot] at hZ; exact lt_irrefl _ hZ
  have hlin : (∫⁻ y in Ioi r₀, ENNReal.ofReal (f y)) < ∞ :=
    lt_of_le_of_lt (lintegral_mono fun y ↦ (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_eq
      (Real.eNorm_eq_ofReal_abs (f y)).symm) hint.hasFiniteIntegral
  refine ⟨?_⟩
  rw [conditionalDistanceMeasure_def, smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 hZ)) hlin

/-- `conditionalDistanceMeasure f r₀` is a probability measure whenever `f` is non-negative,
integrable, and has positive mass on `Ioi r₀`. -/
theorem isProbabilityMeasure_conditionalDistanceMeasure {f : ℝ → ℝ} {r₀ : ℝ}
    (hf_nn : ∀ y ∈ Ioi r₀, 0 ≤ f y) (hf_int : IntegrableOn f (Ioi r₀))
    (hZ : 0 < ∫ y in Ioi r₀, f y) :
    IsProbabilityMeasure (conditionalDistanceMeasure f r₀) := by
  refine ⟨?_⟩
  rw [conditionalDistanceMeasure_def, smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int
      (ae_restrict_of_forall_mem measurableSet_Ioi hf_nn)]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hZ).ne' ENNReal.ofReal_lt_top.ne

/-- Unconditionally, a distance drawn from `conditionalDistanceMeasure f r₀` almost surely
satisfies `r₀ < y`. -/
theorem ae_gt_conditionalDistanceMeasure (f : ℝ → ℝ) (r₀ : ℝ) :
    ∀ᵐ y ∂conditionalDistanceMeasure f r₀, r₀ < y := by
  rw [ae_iff, conditionalDistanceMeasure_def, smul_apply, smul_eq_mul]
  have hnull : (volume.restrict (Ioi r₀)) {y : ℝ | ¬ r₀ < y} = 0 := by
    rw [Measure.restrict_apply' measurableSet_Ioi,
      show {y : ℝ | ¬ r₀ < y} ∩ Ioi r₀ = ∅ by ext y; simp, measure_empty]
  rw [withDensity_absolutelyContinuous _ _ hnull, mul_zero]

/-- Characterization of Bochner integrability under `conditionalDistanceMeasure f r₀`. -/
theorem integrable_conditionalDistanceMeasure_iff {f : ℝ → ℝ} {r₀ : ℝ}
    (hf_meas : AEMeasurable f (volume.restrict (Ioi r₀)))
    (hf_nn : ∀ y ∈ Ioi r₀, 0 ≤ f y) (hZ : 0 < ∫ y in Ioi r₀, f y) (h : ℝ → ℝ) :
    Integrable h (conditionalDistanceMeasure f r₀) ↔
      IntegrableOn (fun y ↦ f y * h y) (Ioi r₀) := by
  have hne0 : (ENNReal.ofReal (∫ y in Ioi r₀, f y))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.2 ENNReal.ofReal_lt_top.ne
  have hnetop : (ENNReal.ofReal (∫ y in Ioi r₀, f y))⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hZ).ne'
  rw [conditionalDistanceMeasure_def, integrable_smul_measure hne0 hnetop,
    TauCeti.Probability.integrable_withDensity_ofReal_iff hf_meas
      (ae_restrict_of_forall_mem measurableSet_Ioi hf_nn)]
  rfl

/-- Expectation formula under `conditionalDistanceMeasure f r₀`. -/
theorem integral_conditionalDistanceMeasure {f : ℝ → ℝ} {r₀ : ℝ}
    (hf_meas : AEMeasurable f (volume.restrict (Ioi r₀)))
    (hf_nn : ∀ y ∈ Ioi r₀, 0 ≤ f y) (hZ : 0 < ∫ y in Ioi r₀, f y) (h : ℝ → ℝ) :
    ∫ y, h y ∂conditionalDistanceMeasure f r₀ =
      (∫ y in Ioi r₀, f y * h y) / ∫ y in Ioi r₀, f y := by
  rw [conditionalDistanceMeasure_def, integral_smul_measure,
    TauCeti.Probability.integral_withDensity_ofReal hf_meas
      (ae_restrict_of_forall_mem measurableSet_Ioi hf_nn),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ.le, smul_eq_mul, div_eq_inv_mul]
  simp only [smul_eq_mul]

/-- Uniform probability distribution on constellation symbol indices `Fin M`. -/
def uniformConstellationMeasure (M : ℕ) : Measure (Fin M) :=
  ((M : ℝ≥0∞)⁻¹) • Measure.count

/-- Unfolding lemma for `uniformConstellationMeasure`. -/
theorem uniformConstellationMeasure_def (M : ℕ) :
    uniformConstellationMeasure M = ((M : ℝ≥0∞)⁻¹) • Measure.count := by rfl

/-- `uniformConstellationMeasure M` is a finite measure for every `M : ℕ`. -/
instance instIsFiniteMeasureUniformConstellationMeasure (M : ℕ) :
    IsFiniteMeasure (uniformConstellationMeasure M) := by
  refine ⟨?_⟩
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [uniformConstellationMeasure_def]
  · rw [uniformConstellationMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENat.toENNReal_coe,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hM.ne') (ENNReal.natCast_ne_top M)]
    exact ENNReal.one_lt_top

/-- For `0 < M`, `uniformConstellationMeasure M` is a probability measure on `Fin M`. -/
theorem isProbabilityMeasure_uniformConstellationMeasure {M : ℕ} (hM : 0 < M) :
    IsProbabilityMeasure (uniformConstellationMeasure M) := by
  refine ⟨?_⟩
  rw [uniformConstellationMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hM.ne') (ENNReal.natCast_ne_top M)

/-- Expectation of a function `g : Fin M → ℝ` under `uniformConstellationMeasure M`. -/
theorem integral_uniformConstellationMeasure {M : ℕ} (hM : 0 < M) (g : Fin M → ℝ) :
    ∫ j, g j ∂uniformConstellationMeasure M = (∑ j : Fin M, g j) / (M : ℝ) := by
  have _ : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [uniformConstellationMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, integral_count, div_eq_inv_mul]

/-- Joint `(distance, symbol index)` sample law for a single slot conditioned on `d > r₀`. -/
def slotSampleMeasure {M : ℕ} (_const : ModulationConstellation M)
    (fd0 : ℝ → ℝ) (r₀ : ℝ) : Measure (ℝ × Fin M) :=
  (conditionalDistanceMeasure fd0 r₀).prod (uniformConstellationMeasure M)

/-- Unfolding lemma for `slotSampleMeasure`. -/
theorem slotSampleMeasure_def {M : ℕ} (const : ModulationConstellation M) (fd0 : ℝ → ℝ) (r₀ : ℝ) :
    slotSampleMeasure const fd0 r₀ =
      (conditionalDistanceMeasure fd0 r₀).prod (uniformConstellationMeasure M) := by rfl

/-- `slotSampleMeasure` is a probability measure under the `conditionalDistanceMeasure`
probability hypotheses. -/
theorem isProbabilityMeasure_slotSampleMeasure {M : ℕ} (const : ModulationConstellation M)
    {fd0 : ℝ → ℝ} {r₀ : ℝ}
    (hf_nn : ∀ y ∈ Ioi r₀, 0 ≤ fd0 y) (hf_int : IntegrableOn fd0 (Ioi r₀))
    (hZ : 0 < ∫ y in Ioi r₀, fd0 y) :
    IsProbabilityMeasure (slotSampleMeasure const fd0 r₀) := by
  have := isProbabilityMeasure_conditionalDistanceMeasure hf_nn hf_int hZ
  have :=
    isProbabilityMeasure_uniformConstellationMeasure (lt_of_lt_of_le (by omega) const.two_le)
  rw [slotSampleMeasure_def]; infer_instance

/-- Joint product law on `Fin (L - 1) → ℝ × Fin M` for the `L - 1` intra-cluster slots. -/
def intraClusterMeasure {M : ℕ} (const : ModulationConstellation M)
    (fd0 : ℝ → ℝ) (r₀ : ℝ) (L : ℕ) : Measure (Fin (L - 1) → ℝ × Fin M) :=
  Measure.pi fun _ : Fin (L - 1) ↦ slotSampleMeasure const fd0 r₀

/-- Unfolding lemma for `intraClusterMeasure`. -/
theorem intraClusterMeasure_def {M : ℕ} (const : ModulationConstellation M)
    (fd0 : ℝ → ℝ) (r₀ : ℝ) (L : ℕ) :
    intraClusterMeasure const fd0 r₀ L =
      Measure.pi fun _ : Fin (L - 1) ↦ slotSampleMeasure const fd0 r₀ := by rfl

/-- `intraClusterMeasure` is a probability measure under the `conditionalDistanceMeasure`
probability hypotheses. -/
theorem isProbabilityMeasure_intraClusterMeasure {M : ℕ} (const : ModulationConstellation M)
    {fd0 : ℝ → ℝ} {r₀ : ℝ} (L : ℕ)
    (hf_nn : ∀ y ∈ Ioi r₀, 0 ≤ fd0 y) (hf_int : IntegrableOn fd0 (Ioi r₀))
    (hZ : 0 < ∫ y in Ioi r₀, fd0 y) :
    IsProbabilityMeasure (intraClusterMeasure const fd0 r₀ L) := by
  have := isProbabilityMeasure_slotSampleMeasure const hf_nn hf_int hZ
  rw [intraClusterMeasure_def]; infer_instance

/-- Every intra-cluster slot distance under `intraClusterMeasure` almost surely exceeds `r₀`. -/
theorem ae_gt_intraClusterMeasure {M : ℕ} (const : ModulationConstellation M)
    (fd0 : ℝ → ℝ) (r₀ : ℝ) (L : ℕ) [SigmaFinite (conditionalDistanceMeasure fd0 r₀)] :
    ∀ᵐ ω ∂intraClusterMeasure const fd0 r₀ L, ∀ i : Fin (L - 1), r₀ < (ω i).1 := by
  have : SigmaFinite (slotSampleMeasure const fd0 r₀) := by
    rw [slotSampleMeasure_def]; infer_instance
  have hslot : ∀ᵐ p ∂slotSampleMeasure const fd0 r₀, r₀ < p.1 := by
    rw [ae_iff, slotSampleMeasure_def,
      show {p : ℝ × Fin M | ¬ r₀ < p.1} = {y : ℝ | ¬ r₀ < y} ×ˢ Set.univ by ext p; simp,
      Measure.prod_prod, ae_iff.1 (ae_gt_conditionalDistanceMeasure fd0 r₀), zero_mul]
  rw [intraClusterMeasure_def]
  exact ae_all_iff.2 fun i ↦ (Measure.tendsto_eval_ae_ae
    (μ := fun _ : Fin (L - 1) ↦ slotSampleMeasure const fd0 r₀) (i := i)).eventually hslot

/-- Random variable `ℐ_L^{intra}` on `Fin (L - 1) → ℝ × Fin M` (Eq. (11)). -/
def intraClusterInterferenceRV {M : ℕ} (const : ModulationConstellation M)
    (r₀ D μ T : ℝ) (L : ℕ) (ω : Fin (L - 1) → ℝ × Fin M) : ℝ :=
  intraClusterInterference r₀ D μ T L (fun i ↦ (ω i).1) (fun i ↦ const.levels (ω i).2)

/-- Unfolding lemma for `intraClusterInterferenceRV`. -/
theorem intraClusterInterferenceRV_def {M : ℕ} (const : ModulationConstellation M)
    (r₀ D μ T : ℝ) (L : ℕ) (ω : Fin (L - 1) → ℝ × Fin M) :
    intraClusterInterferenceRV const r₀ D μ T L ω =
      intraClusterInterference r₀ D μ T L (fun i ↦ (ω i).1)
        (fun i ↦ const.levels (ω i).2) := by rfl

/-- Measurability of `intraClusterInterferenceRV`. -/
@[fun_prop]
theorem measurable_intraClusterInterferenceRV {M : ℕ} (const : ModulationConstellation M)
    (r₀ D μ T : ℝ) (L : ℕ) :
    Measurable (intraClusterInterferenceRV const r₀ D μ T L) := by
  have heq : intraClusterInterferenceRV const r₀ D μ T L = fun ω ↦ ∑ i : Fin (L - 1),
      slotObservationProb r₀ D μ T L (i.1 + 1) (ω i).1 * const.levels (ω i).2 := by
    ext ω; rw [intraClusterInterferenceRV_def, intraClusterInterference_def]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_slotObservationProb r₀ D μ T L (i.1 + 1)).comp
      (measurable_fst.comp (measurable_pi_apply i))).mul
      (Measurable.of_discrete.comp (measurable_snd.comp (measurable_pi_apply i)))

/-- `intraClusterInterferenceRV` is almost surely non-negative under `intraClusterMeasure`. -/
theorem ae_nonneg_intraClusterInterferenceRV {M : ℕ} (const : ModulationConstellation M)
    (fd0 : ℝ → ℝ) {r₀ D μ T : ℝ} (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) (L : ℕ)
    [SigmaFinite (conditionalDistanceMeasure fd0 r₀)] :
    0 ≤ᵐ[intraClusterMeasure const fd0 r₀ L]
      intraClusterInterferenceRV const r₀ D μ T L := by
  filter_upwards [ae_gt_intraClusterMeasure const fd0 r₀ L] with ω hω
  rw [intraClusterInterferenceRV_def, intraClusterInterference_def]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (slotObservationProb_pos hr₀ hD hT (hr₀.trans (hω i))).le (const.nonneg _)

private def rawConditionalDistanceKernel (fd : ℝ → ℝ → ℝ) (r₀ : ℝ) : Kernel Point3 ℝ :=
  Kernel.withDensity (Kernel.const Point3 (volume.restrict (Ioi r₀)))
    (fun x y ↦ (∫⁻ z in Ioi r₀, ENNReal.ofReal (fd ‖x‖ z) ∂volume)⁻¹ * ENNReal.ofReal (fd ‖x‖ y))

private lemma measurableSet_rawConditionalDistanceKernel (fd : ℝ → ℝ → ℝ) (r₀ : ℝ) :
    MeasurableSet {x : Point3 | rawConditionalDistanceKernel fd r₀ x Set.univ = 1} :=
  (Kernel.measurable_coe (rawConditionalDistanceKernel fd r₀) MeasurableSet.univ)
    (measurableSet_singleton 1)

/-- Markov kernel from parent position `x : Point3` to conditioned daughter NM distance
`y ∈ Ioi r₀`, falling back to `Measure.dirac (r₀ + 1)` outside the normalizable locus. -/
def conditionalDistanceKernel (fd : ℝ → ℝ → ℝ) (r₀ : ℝ) : Kernel Point3 ℝ :=
  @Kernel.piecewise _ _ _ _
    {x : Point3 | rawConditionalDistanceKernel fd r₀ x Set.univ = 1}
    (Classical.decPred _) (measurableSet_rawConditionalDistanceKernel fd r₀)
    (rawConditionalDistanceKernel fd r₀) (Kernel.const Point3 (Measure.dirac (r₀ + 1)))

/-- `conditionalDistanceKernel fd r₀` is unconditionally a Markov kernel. -/
instance instIsMarkovKernelConditionalDistanceKernel (fd : ℝ → ℝ → ℝ) (r₀ : ℝ) :
    IsMarkovKernel (conditionalDistanceKernel fd r₀) := by
  classical
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [conditionalDistanceKernel,
    @Kernel.piecewise_apply' _ _ _ _ _ _ _ _ (Classical.decPred _)]
  split_ifs with hx
  · exact hx
  · simp [Kernel.const_apply]

/-- When `fd` is jointly measurable and `fd ‖x‖` is a positive-mass non-negative integrable
density on `Ioi r₀`, `conditionalDistanceKernel fd r₀ x` equals
`conditionalDistanceMeasure (fd ‖x‖) r₀`. -/
theorem conditionalDistanceKernel_apply_of_pos {fd : ℝ → ℝ → ℝ} {r₀ : ℝ}
    (hfd : Measurable (Function.uncurry fd)) {x : Point3}
    (hnn : ∀ y ∈ Ioi r₀, 0 ≤ fd ‖x‖ y) (hint : IntegrableOn (fd ‖x‖) (Ioi r₀))
    (hZ : 0 < ∫ y in Ioi r₀, fd ‖x‖ y) :
    conditionalDistanceKernel fd r₀ x = conditionalDistanceMeasure (fd ‖x‖) r₀ := by
  classical
  let w : Point3 → ℝ → ℝ≥0∞ := fun x' y ↦
    (∫⁻ z in Ioi r₀, ENNReal.ofReal (fd ‖x'‖ z) ∂volume)⁻¹ * ENNReal.ofReal (fd ‖x'‖ y)
  have hfd_norm : Measurable (fun p : Point3 × ℝ ↦ ENNReal.ofReal (fd ‖p.1‖ p.2)) :=
    ENNReal.measurable_ofReal.comp (hfd.comp (continuous_norm.measurable.prodMap measurable_id))
  have hw_meas : Measurable (Function.uncurry w) :=
    ((Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi r₀))
      hfd_norm).inv.comp measurable_fst).mul hfd_norm
  have hZ_eq : (∫⁻ z in Ioi r₀, ENNReal.ofReal (fd ‖x‖ z) ∂volume) =
      ENNReal.ofReal (∫ y in Ioi r₀, fd ‖x‖ y) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi hnn)).symm
  have hfx_meas : Measurable (fun y ↦ fd ‖x‖ y) :=
    hfd.comp (measurable_const.prodMk measurable_id)
  have hfx_enn : Measurable (fun y ↦ ENNReal.ofReal (fd ‖x‖ y)) :=
    ENNReal.measurable_ofReal.comp hfx_meas
  have hraw_eq :
      rawConditionalDistanceKernel fd r₀ x = conditionalDistanceMeasure (fd ‖x‖) r₀ := by
    rw [rawConditionalDistanceKernel, Kernel.withDensity_apply _ hw_meas, Kernel.const_apply,
      conditionalDistanceMeasure_def]
    ext s hs
    rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, withDensity_apply _ hs]
    dsimp [w]; rw [hZ_eq, lintegral_const_mul _ hfx_enn]
  have hprob : rawConditionalDistanceKernel fd r₀ x Set.univ = 1 := by
    have := isProbabilityMeasure_conditionalDistanceMeasure hnn hint hZ
    rw [hraw_eq, measure_univ]
  rw [conditionalDistanceKernel,
    @Kernel.piecewise_apply _ _ _ _ _ _ _ _ (Classical.decPred _)]
  split_ifs with hmem
  · exact hraw_eq
  · exact absurd hprob hmem

/-- Almost every distance sampled from `conditionalDistanceKernel fd r₀ x` exceeds `r₀`. -/
theorem ae_gt_conditionalDistanceKernel (fd : ℝ → ℝ → ℝ) (r₀ : ℝ) (x : Point3) :
    ∀ᵐ y ∂conditionalDistanceKernel fd r₀ x, r₀ < y := by
  classical
  rw [ae_iff, conditionalDistanceKernel,
    @Kernel.piecewise_apply' _ _ _ _ _ _ _ _ (Classical.decPred _)]
  split_ifs with hx
  · have hnull : (Kernel.const Point3 (volume.restrict (Ioi r₀)) x) {y : ℝ | ¬ r₀ < y} = 0 := by
      rw [Kernel.const_apply, Measure.restrict_apply' measurableSet_Ioi,
        show {y : ℝ | ¬ r₀ < y} ∩ Ioi r₀ = ∅ by ext y; simp, measure_empty]
    exact Kernel.withDensity_absolutelyContinuous _ _ hnull
  · simp [Kernel.const_apply]

/-- Single-slot Markov kernel sampling a conditioned NM distance and uniform symbol index. -/
def slotMarkKernel {M : ℕ} (_const : ModulationConstellation M)
    (fd : ℝ → ℝ → ℝ) (r₀ : ℝ) : Kernel Point3 (ℝ × Fin M) :=
  (conditionalDistanceKernel fd r₀).prod (Kernel.const Point3 (uniformConstellationMeasure M))

/-- Unfolding lemma for `slotMarkKernel`. -/
theorem slotMarkKernel_def {M : ℕ} (const : ModulationConstellation M)
    (fd : ℝ → ℝ → ℝ) (r₀ : ℝ) :
    slotMarkKernel const fd r₀ = (conditionalDistanceKernel fd r₀).prod
      (Kernel.const Point3 (uniformConstellationMeasure M)) := by rfl

/-- `slotMarkKernel const fd r₀` is a Markov kernel for every `ModulationConstellation M`. -/
instance instIsMarkovKernelSlotMarkKernel {M : ℕ} (const : ModulationConstellation M)
    (fd : ℝ → ℝ → ℝ) (r₀ : ℝ) : IsMarkovKernel (slotMarkKernel const fd r₀) := by
  have :=
    isProbabilityMeasure_uniformConstellationMeasure (lt_of_lt_of_le (by omega) const.two_le)
  rw [slotMarkKernel_def]; infer_instance

/-- Cluster-level Markov kernel generating `L` i.i.d. `(distance, symbol index)` marks
from `x`. -/
def clusterSlotMarkKernel {M : ℕ} (const : ModulationConstellation M)
    (fd : ℝ → ℝ → ℝ) (r₀ : ℝ) (L : ℕ) : Kernel Point3 (Fin L → ℝ × Fin M) :=
  (TauCeti.MeasureTheory.iidBlockKernel L).comap
    (slotMarkKernel const fd r₀).probabilityMeasure (Kernel.measurable_probabilityMeasure _)

/-- Unfolding lemma for `clusterSlotMarkKernel`. -/
theorem clusterSlotMarkKernel_def {M : ℕ} (const : ModulationConstellation M)
    (fd : ℝ → ℝ → ℝ) (r₀ : ℝ) (L : ℕ) :
    clusterSlotMarkKernel const fd r₀ L = (TauCeti.MeasureTheory.iidBlockKernel L).comap
      (slotMarkKernel const fd r₀).probabilityMeasure
      (Kernel.measurable_probabilityMeasure _) := by rfl

/-- `clusterSlotMarkKernel const fd r₀ L` is a Markov kernel. -/
instance instIsMarkovKernelClusterSlotMarkKernel {M : ℕ} (const : ModulationConstellation M)
    (fd : ℝ → ℝ → ℝ) (r₀ : ℝ) (L : ℕ) :
    IsMarkovKernel (clusterSlotMarkKernel const fd r₀ L) := by
  rw [clusterSlotMarkKernel_def]; infer_instance

/-- Fiber evaluation of `clusterSlotMarkKernel` as a finite i.i.d. product measure. -/
theorem clusterSlotMarkKernel_apply {M : ℕ} (const : ModulationConstellation M)
    (fd : ℝ → ℝ → ℝ) (r₀ : ℝ) (L : ℕ) (x : Point3) :
    clusterSlotMarkKernel const fd r₀ L x =
      Measure.pi fun _ : Fin L ↦
        (conditionalDistanceKernel fd r₀ x).prod (uniformConstellationMeasure M) := by
  rw [clusterSlotMarkKernel_def, Kernel.comap_apply, TauCeti.MeasureTheory.iidBlockKernel_apply,
    ProbabilityMeasure.toMeasure_pi]
  congr 1 with i
  rw [Kernel.probabilityMeasure_toMeasure, slotMarkKernel_def, Kernel.prod_apply,
    Kernel.const_apply]

/-- Almost every slot distance sampled from `clusterSlotMarkKernel const fd r₀ L x` exceeds
`r₀`. -/
theorem ae_gt_clusterSlotMarkKernel {M : ℕ} (const : ModulationConstellation M)
    (fd : ℝ → ℝ → ℝ) (r₀ : ℝ) (L : ℕ) (x : Point3) :
    ∀ᵐ y ∂clusterSlotMarkKernel const fd r₀ L x, ∀ i : Fin L, r₀ < (y i).1 := by
  have := isProbabilityMeasure_uniformConstellationMeasure
    (lt_of_lt_of_le (by omega) const.two_le)
  rw [clusterSlotMarkKernel_apply]
  have hslot : ∀ᵐ p ∂((conditionalDistanceKernel fd r₀ x).prod
      (uniformConstellationMeasure M)), r₀ < p.1 :=
    (measurePreserving_fst (μ := conditionalDistanceKernel fd r₀ x)
      (ν := uniformConstellationMeasure M)).quasiMeasurePreserving.ae
      (ae_gt_conditionalDistanceKernel fd r₀ x)
  exact ae_all_iff.2 fun i ↦ (Measure.tendsto_eval_ae_ae
    (μ := fun _ : Fin L ↦ (conditionalDistanceKernel fd r₀ x).prod
      (uniformConstellationMeasure M)) (i := i)).eventually hslot

/-- Intensity measure on `Point3 × (Fin L → ℝ × Fin M)` of the independently marked parent PPP
outside `{x | 2 * r₀ < ‖x‖}`. -/
def markedParentIntensity {M : ℕ} (const : ModulationConstellation M)
    (fd : ℝ → ℝ → ℝ) (lamP r₀ : ℝ) (L : ℕ) :
    Measure (Point3 × (Fin L → ℝ × Fin M)) :=
  (excludedParentIntensity lamP r₀).compProd (clusterSlotMarkKernel const fd r₀ L)

/-- Unfolding lemma for `markedParentIntensity`. -/
theorem markedParentIntensity_def {M : ℕ} (const : ModulationConstellation M)
    (fd : ℝ → ℝ → ℝ) (lamP r₀ : ℝ) (L : ℕ) :
    markedParentIntensity const fd lamP r₀ L =
      (excludedParentIntensity lamP r₀).compProd (clusterSlotMarkKernel const fd r₀ L) := by rfl

/-- `markedParentIntensity` is sigma-finite via finite-mass closed-ball cylinders. -/
instance instSigmaFiniteMarkedParentIntensity {M : ℕ} (const : ModulationConstellation M)
    (fd : ℝ → ℝ → ℝ) (lamP r₀ : ℝ) (L : ℕ) :
    SigmaFinite (markedParentIntensity const fd lamP r₀ L) := by
  let S : (markedParentIntensity const fd lamP r₀ L).FiniteSpanningSetsIn Set.univ :=
    { set := fun n ↦ Metric.closedBall (0 : Point3) (n : ℝ) ×ˢ Set.univ
      set_mem := fun _ ↦ Set.mem_univ _
      finite := fun n ↦ by
        rw [markedParentIntensity_def,
          Measure.compProd_apply_prod measurableSet_closedBall MeasurableSet.univ]
        simp_rw [measure_univ, setLIntegral_one]
        exact (isCompact_closedBall (0 : Point3) (n : ℝ)).measure_lt_top
      spanning := iUnion_eq_univ_iff.2 fun p ↦ ⟨⌈‖p.1‖⌉₊,
        Set.mem_prod.2 ⟨Metric.mem_closedBall.2 (by
          simpa [dist_zero_right] using Nat.le_ceil ‖p.1‖), Set.mem_univ _⟩⟩ }
  exact S.sigmaFinite

/-- Almost every parent position under `excludedParentIntensity lamP r₀` satisfies
`2 * r₀ < ‖x‖`. -/
theorem ae_gt_excludedParentIntensity (lamP r₀ : ℝ) :
    ∀ᵐ x ∂excludedParentIntensity lamP r₀, 2 * r₀ < ‖x‖ := by
  rw [ae_iff, excludedParentIntensity_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' (measurableSet_lt measurable_const continuous_norm.measurable),
    show {x : Point3 | ¬ 2 * r₀ < ‖x‖} ∩ {x : Point3 | 2 * r₀ < ‖x‖} = ∅ by ext x; simp,
    measure_empty, mul_zero]

/-- Support event on marked parent points: `2 * r₀ < ‖p.1‖` and `∀ i, r₀ < (p.2 i).1`. -/
def validMarkSet (r₀ : ℝ) (L M : ℕ) : Set (Point3 × (Fin L → ℝ × Fin M)) :=
  {p | 2 * r₀ < ‖p.1‖ ∧ ∀ i : Fin L, r₀ < (p.2 i).1}

/-- Unfolding lemma for `validMarkSet`. -/
theorem validMarkSet_def (r₀ : ℝ) (L M : ℕ) :
    validMarkSet r₀ L M = {p | 2 * r₀ < ‖p.1‖ ∧ ∀ i : Fin L, r₀ < (p.2 i).1} := by rfl

/-- Measurability of `validMarkSet r₀ L M`. -/
theorem measurableSet_validMarkSet (r₀ : ℝ) (L M : ℕ) :
    MeasurableSet (validMarkSet r₀ L M) := by
  rw [show validMarkSet r₀ L M = {p : Point3 × (Fin L → ℝ × Fin M) | 2 * r₀ < ‖p.1‖} ∩
      ⋂ i : Fin L, {p | r₀ < (p.2 i).1} by ext; simp [validMarkSet_def]]
  exact (measurableSet_lt measurable_const (continuous_norm.measurable.comp measurable_fst)).inter
    (MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const
      (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)))

/-- The complement of `validMarkSet r₀ L M` has zero `markedParentIntensity` measure. -/
theorem markedParentIntensity_compl_validMarkSet {M : ℕ} (const : ModulationConstellation M)
    (fd : ℝ → ℝ → ℝ) (lamP r₀ : ℝ) (L : ℕ) :
    markedParentIntensity const fd lamP r₀ L (validMarkSet r₀ L M)ᶜ = 0 := by
  have hae1 : ∀ᵐ p ∂markedParentIntensity const fd lamP r₀ L, 2 * r₀ < ‖p.1‖ := by
    rw [markedParentIntensity_def]
    exact Measure.ae_compProd_of_ae_fst _
      (measurableSet_lt measurable_const continuous_norm.measurable)
      (ae_gt_excludedParentIntensity lamP r₀)
  have hms : MeasurableSet {p : Point3 × (Fin L → ℝ × Fin M) | ∀ i : Fin L, r₀ < (p.2 i).1} := by
    rw [show {p : Point3 × (Fin L → ℝ × Fin M) | ∀ i : Fin L, r₀ < (p.2 i).1} =
        ⋂ i : Fin L, {p | r₀ < (p.2 i).1} by ext; simp]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const
      (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))
  have hae2 : ∀ᵐ p ∂markedParentIntensity const fd lamP r₀ L, ∀ i : Fin L, r₀ < (p.2 i).1 := by
    rw [markedParentIntensity_def]
    exact Measure.ae_compProd_of_ae_ae hms
      (ae_of_all _ fun x ↦ ae_gt_clusterSlotMarkKernel const fd r₀ L x)
  rw [show (validMarkSet r₀ L M)ᶜ = {p : Point3 × (Fin L → ℝ × Fin M) |
      ¬ (2 * r₀ < ‖p.1‖ ∧ ∀ i : Fin L, r₀ < (p.2 i).1)} by rfl, ← ae_iff]
  filter_upwards [hae1, hae2] with p hp1 hp2 using ⟨hp1, hp2⟩

/-- Canonical Poisson random measure law for the marked parent clusters. -/
def interClusterProcessLaw {M : ℕ} (const : ModulationConstellation M)
    (fd : ℝ → ℝ → ℝ) (lamP r₀ : ℝ) (L : ℕ) :
    Measure (Measure (Point3 × (Fin L → ℝ × Fin M))) :=
  (markedParentIntensity const fd lamP r₀ L).poissonLaw

/-- Unfolding lemma for `interClusterProcessLaw`. -/
theorem interClusterProcessLaw_def {M : ℕ} (const : ModulationConstellation M)
    (fd : ℝ → ℝ → ℝ) (lamP r₀ : ℝ) (L : ℕ) :
    interClusterProcessLaw const fd lamP r₀ L =
      (markedParentIntensity const fd lamP r₀ L).poissonLaw := by rfl

/-- Under `interClusterProcessLaw`, the identity map is a Poisson random measure with intensity
`markedParentIntensity const fd lamP r₀ L`. -/
theorem isPoissonRandomMeasure_interClusterProcessLaw {M : ℕ} (const : ModulationConstellation M)
    (fd : ℝ → ℝ → ℝ) (lamP r₀ : ℝ) (L : ℕ) :
    TauCeti.Probability.IsPoissonRandomMeasure (interClusterProcessLaw const fd lamP r₀ L) id
      (markedParentIntensity const fd lamP r₀ L) := by
  rw [interClusterProcessLaw_def]; exact Measure.isPoissonRandomMeasure_poissonLaw _

/-- `interClusterProcessLaw` is a probability measure. -/
instance instIsProbabilityMeasureInterClusterProcessLaw {M : ℕ}
    (const : ModulationConstellation M) (fd : ℝ → ℝ → ℝ) (lamP r₀ : ℝ) (L : ℕ) :
    IsProbabilityMeasure (interClusterProcessLaw const fd lamP r₀ L) :=
  (isPoissonRandomMeasure_interClusterProcessLaw const fd lamP r₀ L).isProbabilityMeasure

/-- Interference contributed by a single marked parent point `p = (x, (yᵢ, jᵢ)ᵢ)`. -/
def clusterInterferenceContribution {M : ℕ} (const : ModulationConstellation M)
    (r₀ D μ T : ℝ) (L : ℕ) (p : Point3 × (Fin L → ℝ × Fin M)) : ℝ :=
  ∑ i : Fin L, slotObservationProb r₀ D μ T L (i.1 + 1) (p.2 i).1 * const.levels (p.2 i).2

/-- Unfolding lemma for `clusterInterferenceContribution`. -/
theorem clusterInterferenceContribution_def {M : ℕ} (const : ModulationConstellation M)
    (r₀ D μ T : ℝ) (L : ℕ) (p : Point3 × (Fin L → ℝ × Fin M)) :
    clusterInterferenceContribution const r₀ D μ T L p = ∑ i : Fin L,
      slotObservationProb r₀ D μ T L (i.1 + 1) (p.2 i).1 * const.levels (p.2 i).2 := by rfl

/-- Measurability of `clusterInterferenceContribution`. -/
@[fun_prop]
theorem measurable_clusterInterferenceContribution {M : ℕ} (const : ModulationConstellation M)
    (r₀ D μ T : ℝ) (L : ℕ) :
    Measurable (clusterInterferenceContribution const r₀ D μ T L) := by
  rw [show clusterInterferenceContribution const r₀ D μ T L = fun p ↦ ∑ i : Fin L,
      slotObservationProb r₀ D μ T L (i.1 + 1) (p.2 i).1 * const.levels (p.2 i).2 from
    funext fun p ↦ clusterInterferenceContribution_def ..]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_slotObservationProb r₀ D μ T L (i.1 + 1)).comp
      (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))).mul
      (Measurable.of_discrete.comp
        (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)))

/-- Non-negativity of `clusterInterferenceContribution` on `validMarkSet r₀ L M`. -/
theorem clusterInterferenceContribution_nonneg_of_mem_validMarkSet {M : ℕ}
    (const : ModulationConstellation M) {r₀ D μ T : ℝ} (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T)
    {L : ℕ} {p : Point3 × (Fin L → ℝ × Fin M)} (hp : p ∈ validMarkSet r₀ L M) :
    0 ≤ clusterInterferenceContribution const r₀ D μ T L p := by
  rw [clusterInterferenceContribution_def]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (slotObservationProb_pos hr₀ hD hT (hr₀.trans (hp.2 i))).le (const.nonneg _)

/-- Random variable `ℐ_L^{inter}` evaluated on a marked point configuration `N` (Eq. (12)). -/
def interClusterInterferenceRV {M : ℕ} (const : ModulationConstellation M)
    (r₀ D μ T : ℝ) (L : ℕ) (N : Measure (Point3 × (Fin L → ℝ × Fin M))) : ℝ :=
  ∫ p, clusterInterferenceContribution const r₀ D μ T L p ∂N

/-- Unfolding lemma for `interClusterInterferenceRV`. -/
theorem interClusterInterferenceRV_def {M : ℕ} (const : ModulationConstellation M)
    (r₀ D μ T : ℝ) (L : ℕ) (N : Measure (Point3 × (Fin L → ℝ × Fin M))) :
    interClusterInterferenceRV const r₀ D μ T L N =
      ∫ p, clusterInterferenceContribution const r₀ D μ T L p ∂N := by rfl

/-- Bridge from a finite marked Dirac point sum to `interClusterInterference` (Eq. (12)). -/
theorem interClusterInterferenceRV_sum_dirac {M : ℕ} (const : ModulationConstellation M)
    (r₀ D μ T : ℝ) (L : ℕ) (parents : Finset Point3)
    (offsets : Point3 → Fin L → Point3) (syms : Point3 → Fin L → Fin M) :
    interClusterInterferenceRV const r₀ D μ T L
        (∑ x ∈ parents, Measure.dirac (x, fun i ↦ (‖x + offsets x i‖, syms x i))) =
      interClusterInterference r₀ D μ T L parents offsets
        (fun x i ↦ const.levels (syms x i)) := by
  classical
  let g := clusterInterferenceContribution const r₀ D μ T L
  have hg_meas : StronglyMeasurable g :=
    (measurable_clusterInterferenceContribution const r₀ D μ T L).stronglyMeasurable
  have hg_int : ∀ s : Finset Point3,
      Integrable g (∑ x ∈ s, Measure.dirac (x, fun i ↦ (‖x + offsets x i‖, syms x i))) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]; exact (integrable_dirac (by simp)).add_measure ih
  induction parents using Finset.induction_on with
  | empty => simp [interClusterInterferenceRV_def, interClusterInterference_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, interClusterInterferenceRV_def, interClusterInterference_def,
      Finset.sum_insert ha]
    change ∫ p, g p ∂(Measure.dirac _ + ∑ x ∈ s, _) = _
    rw [integral_add_measure (integrable_dirac (by simp)) (hg_int s),
      integral_dirac' g _ hg_meas]
    simpa [interClusterInterferenceRV_def, interClusterInterference_def, g,
      clusterInterferenceContribution_def] using ih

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

/-- `interClusterInterferenceRV` is almost surely non-negative under `interClusterProcessLaw`. -/
theorem ae_nonneg_interClusterInterferenceRV {M : ℕ} (const : ModulationConstellation M)
    (fd : ℝ → ℝ → ℝ) (lamP : ℝ) {r₀ D μ T : ℝ} (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T)
    (L : ℕ) :
    0 ≤ᵐ[interClusterProcessLaw const fd lamP r₀ L]
      interClusterInterferenceRV const r₀ D μ T L := by
  have hprm := isPoissonRandomMeasure_interClusterProcessLaw const fd lamP r₀ L
  have hlint : ∫⁻ N, N (validMarkSet r₀ L M)ᶜ ∂interClusterProcessLaw const fd lamP r₀ L = 0 := by
    have hcongr : (fun N : Measure (Point3 × (Fin L → ℝ × Fin M)) ↦ N (validMarkSet r₀ L M)ᶜ) =
        fun N ↦ ∫⁻ p, (validMarkSet r₀ L M)ᶜ.indicator 1 p ∂N :=
      funext fun N ↦ (lintegral_indicator_one (measurableSet_validMarkSet r₀ L M).compl).symm
    rw [hcongr]
    change ∫⁻ ω, ∫⁻ p, (validMarkSet r₀ L M)ᶜ.indicator 1 p ∂id ω
      ∂interClusterProcessLaw const fd lamP r₀ L = 0
    rw [prm_lintegral_lintegral_eq hprm
        (measurable_one.indicator (measurableSet_validMarkSet r₀ L M).compl),
      lintegral_indicator_one (measurableSet_validMarkSet r₀ L M).compl,
      markedParentIntensity_compl_validMarkSet]
  have hnull : ∀ᵐ N ∂interClusterProcessLaw const fd lamP r₀ L, N (validMarkSet r₀ L M)ᶜ = 0 :=
    (lintegral_eq_zero_iff
      (Measure.measurable_coe (measurableSet_validMarkSet r₀ L M).compl)).1 hlint
  filter_upwards [hnull] with N hN
  rw [interClusterInterferenceRV_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_iff.2 (by simpa [Set.compl_def] using hN)] with p hp
  exact clusterInterferenceContribution_nonneg_of_mem_validMarkSet const hr₀ hD hT hp

/-- In the single-cluster limit `lamP ≤ 0` (`λ_p = 0`), the marked inter-cluster Poisson point
configuration vanishes almost surely under `interClusterProcessLaw`. -/
theorem ae_eq_zero_interClusterProcessLaw_of_nonpos {M : ℕ} (const : ModulationConstellation M)
    (fd : ℝ → ℝ → ℝ) {lamP : ℝ} (hlamP : lamP ≤ 0) (r₀ : ℝ) (L : ℕ) :
    ∀ᵐ N ∂interClusterProcessLaw const fd lamP r₀ L, N = 0 := by
  have hexcl : excludedParentIntensity lamP r₀ = 0 := by
    rw [excludedParentIntensity_def, ENNReal.ofReal_of_nonpos hlamP, zero_smul]
  have hlint : ∫⁻ N, N Set.univ ∂interClusterProcessLaw const fd lamP r₀ L = 0 := by
    have hcongr : (fun N : Measure (Point3 × (Fin L → ℝ × Fin M)) ↦ N Set.univ) =
        fun N ↦ ∫⁻ _p, (1 : ℝ≥0∞) ∂N := funext fun _ ↦ lintegral_one.symm
    rw [hcongr]
    change ∫⁻ ω, ∫⁻ _p, (1 : ℝ≥0∞) ∂id ω ∂interClusterProcessLaw const fd lamP r₀ L = 0
    rw [prm_lintegral_lintegral_eq
        (isPoissonRandomMeasure_interClusterProcessLaw const fd lamP r₀ L) measurable_const,
      lintegral_one, markedParentIntensity_def, hexcl, Measure.compProd_apply MeasurableSet.univ,
      lintegral_zero_measure]
  have hnull : ∀ᵐ N ∂interClusterProcessLaw const fd lamP r₀ L, N Set.univ = 0 :=
    (lintegral_eq_zero_iff (Measure.measurable_coe MeasurableSet.univ)).1 hlint
  filter_upwards [hnull] with N hN
  exact Measure.measure_univ_eq_zero.1 hN

/-- In the single-cluster limit `lamP ≤ 0` (`λ_p = 0`), `interClusterInterferenceRV` vanishes
almost surely under `interClusterProcessLaw`. -/
theorem ae_interClusterInterferenceRV_eq_zero_of_nonpos {M : ℕ}
    (const : ModulationConstellation M) (fd : ℝ → ℝ → ℝ) {lamP : ℝ} (hlamP : lamP ≤ 0)
    (r₀ D μ T : ℝ) (L : ℕ) :
    ∀ᵐ N ∂interClusterProcessLaw const fd lamP r₀ L,
      interClusterInterferenceRV const r₀ D μ T L N = 0 := by
  filter_upwards [ae_eq_zero_interClusterProcessLaw_of_nonpos const fd hlamP r₀ L] with N hN
  rw [hN, interClusterInterferenceRV_def, integral_zero_measure]

/-- Joint product probability measure for `(ℐ_L^{intra}, ℐ_L^{inter})`. -/
def totalInterferenceMeasure {M : ℕ} (const : ModulationConstellation M)
    (fd0 : ℝ → ℝ) (fd : ℝ → ℝ → ℝ) (lamP r₀ : ℝ) (L : ℕ) :
    Measure ((Fin (L - 1) → ℝ × Fin M) × Measure (Point3 × (Fin L → ℝ × Fin M))) :=
  (intraClusterMeasure const fd0 r₀ L).prod (interClusterProcessLaw const fd lamP r₀ L)

/-- Unfolding lemma for `totalInterferenceMeasure`. -/
theorem totalInterferenceMeasure_def {M : ℕ} (const : ModulationConstellation M)
    (fd0 : ℝ → ℝ) (fd : ℝ → ℝ → ℝ) (lamP r₀ : ℝ) (L : ℕ) :
    totalInterferenceMeasure const fd0 fd lamP r₀ L =
      (intraClusterMeasure const fd0 r₀ L).prod
        (interClusterProcessLaw const fd lamP r₀ L) := by rfl

/-- `totalInterferenceMeasure` is a probability measure under the `conditionalDistanceMeasure`
probability hypotheses for `fd0`. -/
theorem isProbabilityMeasure_totalInterferenceMeasure {M : ℕ} (const : ModulationConstellation M)
    {fd0 : ℝ → ℝ} (fd : ℝ → ℝ → ℝ) (lamP : ℝ) {r₀ : ℝ} (L : ℕ)
    (hf_nn : ∀ y ∈ Ioi r₀, 0 ≤ fd0 y) (hf_int : IntegrableOn fd0 (Ioi r₀))
    (hZ : 0 < ∫ y in Ioi r₀, fd0 y) :
    IsProbabilityMeasure (totalInterferenceMeasure const fd0 fd lamP r₀ L) := by
  have := isProbabilityMeasure_intraClusterMeasure const L hf_nn hf_int hZ
  rw [totalInterferenceMeasure_def]; infer_instance

/-- Total interference random variable `ℐ_L = ℐ_L^{intra} + ℐ_L^{inter}` on the joint space. -/
def totalInterferenceRV {M : ℕ} (const : ModulationConstellation M)
    (r₀ D μ T : ℝ) (L : ℕ)
    (ω : (Fin (L - 1) → ℝ × Fin M) × Measure (Point3 × (Fin L → ℝ × Fin M))) : ℝ :=
  intraClusterInterferenceRV const r₀ D μ T L ω.1 +
    interClusterInterferenceRV const r₀ D μ T L ω.2

/-- Unfolding lemma for `totalInterferenceRV`. -/
theorem totalInterferenceRV_def {M : ℕ} (const : ModulationConstellation M)
    (r₀ D μ T : ℝ) (L : ℕ)
    (ω : (Fin (L - 1) → ℝ × Fin M) × Measure (Point3 × (Fin L → ℝ × Fin M))) :
    totalInterferenceRV const r₀ D μ T L ω = intraClusterInterferenceRV const r₀ D μ T L ω.1 +
      interClusterInterferenceRV const r₀ D μ T L ω.2 := by rfl

/-- `totalInterferenceRV` is almost surely non-negative under `totalInterferenceMeasure`. -/
theorem ae_nonneg_totalInterferenceRV {M : ℕ} (const : ModulationConstellation M)
    (fd0 : ℝ → ℝ) (fd : ℝ → ℝ → ℝ) (lamP : ℝ) {r₀ D μ T : ℝ}
    (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) (L : ℕ)
    [SigmaFinite (conditionalDistanceMeasure fd0 r₀)] :
    0 ≤ᵐ[totalInterferenceMeasure const fd0 fd lamP r₀ L]
      totalInterferenceRV const r₀ D μ T L := by
  have : SigmaFinite (intraClusterMeasure const fd0 r₀ L) := by
    have : SigmaFinite (slotSampleMeasure const fd0 r₀) := by
      rw [slotSampleMeasure_def]; infer_instance
    rw [intraClusterMeasure_def]; infer_instance
  have h01 : intraClusterMeasure const fd0 r₀ L
      {ω₁ | ¬ 0 ≤ intraClusterInterferenceRV const r₀ D μ T L ω₁} = 0 := by
    simpa using ae_iff.1 (ae_nonneg_intraClusterInterferenceRV const fd0 hr₀ hD hT L)
  have h02 : interClusterProcessLaw const fd lamP r₀ L
      {ω₂ | ¬ 0 ≤ interClusterInterferenceRV const r₀ D μ T L ω₂} = 0 := by
    simpa using ae_iff.1 (ae_nonneg_interClusterInterferenceRV const fd lamP hr₀ hD hT L)
  have hae1 : ∀ᵐ ω ∂totalInterferenceMeasure const fd0 fd lamP r₀ L,
      0 ≤ intraClusterInterferenceRV const r₀ D μ T L ω.1 := by
    rw [ae_iff, totalInterferenceMeasure_def, show {ω : (Fin (L - 1) → ℝ × Fin M) ×
        Measure (Point3 × (Fin L → ℝ × Fin M)) | ¬ 0 ≤ intraClusterInterferenceRV const r₀ D μ T L
        ω.1} = {ω₁ | ¬ 0 ≤ intraClusterInterferenceRV const r₀ D μ T L ω₁} ×ˢ Set.univ by
      ext p; simp, Measure.prod_prod, h01, zero_mul]
  have hae2 : ∀ᵐ ω ∂totalInterferenceMeasure const fd0 fd lamP r₀ L,
      0 ≤ interClusterInterferenceRV const r₀ D μ T L ω.2 := by
    rw [ae_iff, totalInterferenceMeasure_def, show {ω : (Fin (L - 1) → ℝ × Fin M) ×
        Measure (Point3 × (Fin L → ℝ × Fin M)) | ¬ 0 ≤ interClusterInterferenceRV const r₀ D μ T L
        ω.2} = Set.univ ×ˢ {ω₂ | ¬ 0 ≤ interClusterInterferenceRV const r₀ D μ T L ω₂} by
      ext p; simp, Measure.prod_prod, h02, mul_zero]
  filter_upwards [hae1, hae2] with ω hω1 hω2
  rw [totalInterferenceRV_def]; exact add_nonneg hω1 hω2

/-! ### 3. 3D-to-1D conditional distance measure bridges (Sections III–IV, Appendix B) -/

private lemma map_norm_add_tcpOffspringSpatialMeasure_eq_of_pdf {σ : ℝ} (hσ : 0 < σ)
    (x : Point3) (pdf : ℝ → ℝ) (hpdf_cont : Continuous pdf) (hpdf_nn : ∀ y, 0 ≤ y → 0 ≤ pdf y)
    (hcdf : ∀ y, 0 ≤ y →
      pcpConditionalDistanceCdf (tcpOffspringPdf σ) x y = ∫ t in (0 : ℝ)..y, pdf t) :
    (tcpOffspringSpatialMeasure σ).map (fun y ↦ ‖x + y‖) =
      (volume.restrict (Ioi (0 : ℝ))).withDensity (fun y ↦ ENNReal.ofReal (pdf y)) := by
  have := isProbabilityMeasure_tcpOffspringSpatialMeasure hσ
  have hnorm_meas : Measurable (fun y : Point3 ↦ ‖x + y‖) :=
    (continuous_norm.comp (continuous_const.add continuous_id)).measurable
  refine Measure.ext_of_Iic _ _ fun b ↦ ?_
  have hmap_cdf :
      (tcpOffspringSpatialMeasure σ).map (fun y ↦ ‖x + y‖) (Iic b) =
        ENNReal.ofReal (pcpConditionalDistanceCdf (tcpOffspringPdf σ) x b) := by
    have hprob := pcpConditionalDistanceCdf_eq_prob_add (P := tcpOffspringSpatialMeasure σ)
      (Y := id) measurable_id (continuous_tcpOffspringPdf σ).measurable
      (tcpOffspringPdf_nonneg hσ.le)
      (by rw [Measure.map_id, tcpOffspringSpatialMeasure_def, offspringSpatialMeasure_def]) x b
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ (Iic b)),
      Measure.map_apply hnorm_meas measurableSet_Iic,
      show (fun y : Point3 ↦ ‖x + y‖) ⁻¹' Iic b = {y : Point3 | ‖x + id y‖ ≤ b} by rfl,
      ← Measure.real_def, hprob]
  rw [hmap_cdf, withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    show Iic b ∩ Ioi (0 : ℝ) = Ioc (0 : ℝ) b by ext t; simp [and_comm]]
  by_cases hb : 0 < b
  · have hint : IntegrableOn pdf (Ioc (0 : ℝ) b) :=
      (hpdf_cont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) b)] pdf :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hpdf_nn t ht.1.le
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      ← intervalIntegral.integral_of_le hb.le, hcdf b hb.le]
  · have hb' : b ≤ 0 := not_lt.1 hb
    rw [Set.Ioc_eq_empty hb, Measure.restrict_empty, lintegral_zero_measure,
      pcpConditionalDistanceCdf_eq_zero_of_nonpos _ x hb', ENNReal.ofReal_zero]

private lemma cond_withDensity_Ioi_eq_conditionalDistanceMeasure {μ : Measure ℝ} {f : ℝ → ℝ}
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hmap : μ = (volume.restrict (Ioi (0 : ℝ))).withDensity (fun y ↦ ENNReal.ofReal (f y)))
    (hf_nn : ∀ y ∈ Ioi r₀, 0 ≤ f y) (hf_int : IntegrableOn f (Ioi r₀)) :
    μ[| Ioi r₀] = conditionalDistanceMeasure f r₀ := by
  have hres : μ.restrict (Ioi r₀) =
      (volume.restrict (Ioi r₀)).withDensity (fun y ↦ ENNReal.ofReal (f y)) := by
    rw [hmap, restrict_withDensity measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_eq_left.2 (Ioi_subset_Ioi hr₀)]
  have hmass : μ (Ioi r₀) = ENNReal.ofReal (∫ y in Ioi r₀, f y) := by
    rw [← (by simp [Measure.restrict_apply] : μ.restrict (Ioi r₀) Set.univ = μ (Ioi r₀)),
      hres, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hf_int
        (ae_restrict_of_forall_mem measurableSet_Ioi hf_nn)]
  rw [ProbabilityTheory.cond, hres, hmass, conditionalDistanceMeasure_def]

/-- **3D-to-1D conditional distance pushforward (Section III, Theorem 1, Eq. (7))**: for `σ > 0`
and `x ≠ 0`, pushing forward `tcpOffspringSpatialMeasure σ` by `y ↦ ‖x + y‖` gives the
absolutely continuous measure on `(0, ∞)` with density `tcpConditionalDistancePdf σ ‖x‖`. -/
theorem map_norm_add_tcpOffspringSpatialMeasure_eq {σ : ℝ} (hσ : 0 < σ)
    {x : Point3} (hx : x ≠ 0) :
    (tcpOffspringSpatialMeasure σ).map (fun y ↦ ‖x + y‖) =
      (volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun y ↦ ENNReal.ofReal (tcpConditionalDistancePdf σ ‖x‖ y)) :=
  map_norm_add_tcpOffspringSpatialMeasure_eq_of_pdf hσ x (tcpConditionalDistancePdf σ ‖x‖)
    (continuous_tcpConditionalDistancePdf σ ‖x‖)
    (fun _ hy ↦ tcpConditionalDistancePdf_nonneg hσ (norm_pos_iff.2 hx) hy)
    fun _ hy ↦ pcpConditionalDistanceCdf_tcpOffspringPdf_ne_zero hσ hx hy

/-- Restricting `(tcpOffspringSpatialMeasure σ).map (fun y ↦ ‖x + y‖)` to `Ioi r₀` for `r₀ ≥ 0`
yields `(volume.restrict (Ioi r₀)).withDensity (fun y ↦ ENNReal.ofReal (tcpConditionalDistancePdf
σ ‖x‖ y))`. -/
theorem restrict_map_norm_add_tcpOffspringSpatialMeasure_eq {σ r₀ : ℝ} (hσ : 0 < σ)
    (hr₀ : 0 ≤ r₀) {x : Point3} (hx : x ≠ 0) :
    ((tcpOffspringSpatialMeasure σ).map (fun y ↦ ‖x + y‖)).restrict (Ioi r₀) =
      (volume.restrict (Ioi r₀)).withDensity
        (fun y ↦ ENNReal.ofReal (tcpConditionalDistancePdf σ ‖x‖ y)) := by
  rw [map_norm_add_tcpOffspringSpatialMeasure_eq hσ hx, restrict_withDensity measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, Set.inter_eq_left.2 (Ioi_subset_Ioi hr₀)]

/-- **Section IV & Appendix B conditional distance bridge (`x ≠ 0`)**: conditioning the
pushforward distance law `(tcpOffspringSpatialMeasure σ).map (fun y ↦ ‖x + y‖)` on `Ioi r₀`
equals `conditionalDistanceMeasure (tcpConditionalDistancePdf σ ‖x‖) r₀`. -/
theorem cond_map_norm_add_tcpOffspringSpatialMeasure_eq {σ r₀ : ℝ} (hσ : 0 < σ)
    (hr₀ : 0 ≤ r₀) {x : Point3} (hx : x ≠ 0) :
    ((tcpOffspringSpatialMeasure σ).map (fun y ↦ ‖x + y‖))[| Ioi r₀] =
      conditionalDistanceMeasure (tcpConditionalDistancePdf σ ‖x‖) r₀ :=
  cond_withDensity_Ioi_eq_conditionalDistanceMeasure hr₀
    (map_norm_add_tcpOffspringSpatialMeasure_eq hσ hx)
    (fun _ hy ↦ tcpConditionalDistancePdf_nonneg hσ (norm_pos_iff.2 hx) (hr₀.trans hy.le))
    (integrableOn_tcpConditionalDistancePdf_Ioi hσ (norm_pos_iff.2 hx) hr₀)

/-- **Section IV & Appendix B Markov kernel bridge**: for `σ > 0`, `r₀ ≥ 0`, and `x ≠ 0`,
evaluating `conditionalDistanceKernel (tcpConditionalDistancePdf σ) r₀` at `x` equals the
conditioned pushforward distance law
`((tcpOffspringSpatialMeasure σ).map (fun y ↦ ‖x + y‖))[| Ioi r₀]`. -/
theorem conditionalDistanceKernel_tcp_eq_cond_map_norm_add {σ r₀ : ℝ} (hσ : 0 < σ)
    (hr₀ : 0 ≤ r₀) {x : Point3} (hx : x ≠ 0) :
    conditionalDistanceKernel (tcpConditionalDistancePdf σ) r₀ x =
      ((tcpOffspringSpatialMeasure σ).map (fun y ↦ ‖x + y‖))[| Ioi r₀] := by
  rw [conditionalDistanceKernel_apply_of_pos (measurable_tcpConditionalDistancePdf σ)
      (fun _ hy ↦ tcpConditionalDistancePdf_nonneg hσ (norm_pos_iff.2 hx) (hr₀.trans hy.le))
      (integrableOn_tcpConditionalDistancePdf_Ioi hσ (norm_pos_iff.2 hx) hr₀)
      (integral_Ioi_tcpConditionalDistancePdf_pos hσ (norm_pos_iff.2 hx) hr₀),
    cond_map_norm_add_tcpOffspringSpatialMeasure_eq hσ hr₀ hx]

/-- Specialization of `conditionalDistanceKernel (tcpConditionalDistancePdf σ) r₀ x` to
`conditionalDistanceMeasure (tcpConditionalDistancePdf σ ‖x‖) r₀` for `σ > 0`, `r₀ ≥ 0`,
and `x ≠ 0`. -/
theorem conditionalDistanceKernel_tcp_apply {σ r₀ : ℝ} (hσ : 0 < σ) (hr₀ : 0 ≤ r₀)
    {x : Point3} (hx : x ≠ 0) :
    conditionalDistanceKernel (tcpConditionalDistancePdf σ) r₀ x =
      conditionalDistanceMeasure (tcpConditionalDistancePdf σ ‖x‖) r₀ :=
  (conditionalDistanceKernel_tcp_eq_cond_map_norm_add hσ hr₀ hx).trans
    (cond_map_norm_add_tcpOffspringSpatialMeasure_eq hσ hr₀ hx)

/-- **3D-to-1D origin distance pushforward (Section III, Corollary 1, Eq. (9))**: for `σ > 0`,
pushing forward `tcpOffspringSpatialMeasure σ` by `fun y ↦ ‖y‖` yields the absolutely
continuous measure on `(0, ∞)` with density `tcpOriginDistancePdf σ`. -/
theorem map_norm_tcpOffspringSpatialMeasure_eq {σ : ℝ} (hσ : 0 < σ) :
    (tcpOffspringSpatialMeasure σ).map (fun y ↦ ‖y‖) =
      (volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun y ↦ ENNReal.ofReal (tcpOriginDistancePdf σ y)) := by
  simpa only [zero_add] using
    map_norm_add_tcpOffspringSpatialMeasure_eq_of_pdf hσ 0 (tcpOriginDistancePdf σ)
      (continuous_tcpOriginDistancePdf σ)
      (fun _ hy ↦ tcpOriginDistancePdf_nonneg hσ hy)
      fun _ hy ↦ pcpConditionalDistanceCdf_tcpOffspringPdf_zero hσ hy

/-- Restricting `(tcpOffspringSpatialMeasure σ).map (fun y ↦ ‖y‖)` to `Ioi r₀` for `r₀ ≥ 0`
yields `(volume.restrict (Ioi r₀)).withDensity (fun y ↦ ENNReal.ofReal (tcpOriginDistancePdf σ
y))`. -/
theorem restrict_map_norm_tcpOffspringSpatialMeasure_eq {σ r₀ : ℝ} (hσ : 0 < σ)
    (hr₀ : 0 ≤ r₀) :
    ((tcpOffspringSpatialMeasure σ).map (fun y ↦ ‖y‖)).restrict (Ioi r₀) =
      (volume.restrict (Ioi r₀)).withDensity
        (fun y ↦ ENNReal.ofReal (tcpOriginDistancePdf σ y)) := by
  rw [map_norm_tcpOffspringSpatialMeasure_eq hσ, restrict_withDensity measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, Set.inter_eq_left.2 (Ioi_subset_Ioi hr₀)]

/-- **Section IV & Appendix B reference-cluster distance bridge (`x = 0`)**: conditioning
`(tcpOffspringSpatialMeasure σ).map (fun y ↦ ‖y‖)` on `Ioi r₀` equals
`conditionalDistanceMeasure (tcpOriginDistancePdf σ) r₀`. -/
theorem cond_map_norm_tcpOffspringSpatialMeasure_eq {σ r₀ : ℝ} (hσ : 0 < σ) (hr₀ : 0 ≤ r₀) :
    ((tcpOffspringSpatialMeasure σ).map (fun y ↦ ‖y‖))[| Ioi r₀] =
      conditionalDistanceMeasure (tcpOriginDistancePdf σ) r₀ :=
  cond_withDensity_Ioi_eq_conditionalDistanceMeasure hr₀
    (map_norm_tcpOffspringSpatialMeasure_eq hσ)
    (fun _ hy ↦ tcpOriginDistancePdf_nonneg hσ (hr₀.trans hy.le))
    (integrableOn_tcpOriginDistancePdf_Ioi hσ hr₀)

end Papers.arxiv_2208_14213
