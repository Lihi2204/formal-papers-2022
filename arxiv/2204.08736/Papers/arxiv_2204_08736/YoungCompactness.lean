module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, Aleksei Volkov, "Planning
   problem for continuous-time finite state mean field game with compact action space",
   arXiv:2204.08736v1, https://arxiv.org/abs/2204.08736v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08736.Defs
public import PaperLib.Analysis.CalculusOfVariations.YoungMeasure
public import Mathlib.MeasureTheory.Measure.Prokhorov

import all Papers.arxiv_2204_08736.Defs
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Young-Measure Compactness, Disintegration, and Metricization

This module proves the equivalence between weakly measurable feedback strategies and Young
measures, the disintegration bridge between `YoungStrategy.ofWeaklyMeasurable` and
`YoungStrategy.kernel`, compactness of `YoungStrategy` via Prokhorov's theorem, equivalence
between narrow convergence and the dense-sequence metric `strategyDist`, and uniform time-integral
convergence for continuous test functions on `[0, T] × U`, corresponding to Sections 3 and 6 of
`PPMarkovMFG_a_arxiv.tex` (`arXiv:2204.08736`).

## Main declarations

- `Papers.«arxiv-2204.08736».isWeaklyMeasurableStrategy_iff_isYoungMeasure`
- `Papers.«arxiv-2204.08736».YoungStrategy.ofWeaklyMeasurable`,
  `Papers.«arxiv-2204.08736».YoungStrategy.ofWeaklyMeasurable_measure_eq_compProd`,
  `Papers.«arxiv-2204.08736».YoungStrategy.integral_eq_integral_kernel`,
  `Papers.«arxiv-2204.08736».YoungStrategy.integral_timeProb_eq`,
  `Papers.«arxiv-2204.08736».YoungStrategy.intervalIntegral_kernel_eq`,
  `Papers.«arxiv-2204.08736».YoungStrategy.ofWeaklyMeasurable_kernel_ae`,
  `Papers.«arxiv-2204.08736».YoungStrategy.isWeaklyMeasurableStrategy_kernel`
- `Papers.«arxiv-2204.08736».isClosed_range_youngStrategy_measure`,
  `Papers.«arxiv-2204.08736».instCompactSpaceYoungStrategy`
- `Papers.«arxiv-2204.08736».exists_dense_unit_continuousMap`,
  `Papers.«arxiv-2204.08736».strategyDist`,
  `Papers.«arxiv-2204.08736».tendsto_iff_strategyDist_tendsto`,
  `Papers.«arxiv-2204.08736».strategyDist_eq_zero_iff`,
  `Papers.«arxiv-2204.08736».tendsto_sup_intervalIntegral_young`

## Source correspondence

Corresponds to `PPMarkovMFG_a_arxiv.tex` (`arXiv:2204.08736`),
Sections `\ref{sect:randomized_control}` and `\ref{sect:regularization}`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2204_08736

noncomputable section

/-! ### 1. Equivalence of Weak Measurability and `IsYoungMeasure` (`§3`) -/

section WeakMeasurability

private theorem measurable_measureReal_closed {U : Type*} [MetricSpace U] [MeasurableSpace U]
    [BorelSpace U] (μ : ℝ → ProbabilityMeasure U)
    (hμ : ∀ ζ : C(U, ℝ), Measurable (fun t ↦ ∫ u, ζ u ∂(μ t : Measure U)))
    {F : Set U} (hF : IsClosed F) :
    Measurable (fun t ↦ (μ t : Measure U).real F) := by
  by_cases hne : F.Nonempty
  · let f : ℕ → C(U, ℝ) := fun n ↦
      ⟨fun u ↦ max (0 : ℝ) (1 - (n : ℝ) * Metric.infDist u F),
        continuous_const.max
          (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt F)))⟩
    have hf_lim : ∀ t : ℝ,
        Tendsto (fun n ↦ ∫ u, f n u ∂(μ t : Measure U)) atTop
          (𝓝 ((μ t : Measure U).real F)) := by
      intro t
      rw [show (μ t : Measure U).real F =
          ∫ u, F.indicator (fun _ ↦ (1 : ℝ)) u ∂(μ t : Measure U) by
        simp [integral_indicator hF.measurableSet]]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (f n).continuous.aestronglyMeasurable) (integrable_const _)
        (fun n ↦ Eventually.of_forall fun u ↦ ?_) (Eventually.of_forall fun u ↦ ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        exact max_le zero_le_one (by
          have : 0 ≤ (n : ℝ) * Metric.infDist u F :=
            mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg
          linarith)
      · by_cases hu : u ∈ F
        · simp [f, hu, Metric.infDist_zero_of_mem hu]
        · have hpos : 0 < Metric.infDist u F := (hF.notMem_iff_infDist_pos hne).mp hu
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist u F)
          have hev : ∀ᶠ n : ℕ in atTop, f n u = 0 := by
            filter_upwards [eventually_ge_atTop N] with n hn
            have : 1 ≤ (n : ℝ) * Metric.infDist u F :=
              ((div_lt_iff₀ hpos).mp (hN.trans_le (by exact_mod_cast hn))).le
            exact max_eq_left (by linarith)
          simpa [hu, f] using (tendsto_const_nhds (x := (0 : ℝ))).congr'
            (hev.mono fun _ hn ↦ hn.symm)
    exact measurable_of_tendsto_metrizable (fun n ↦ hμ (f n)) (tendsto_pi_nhds.mpr hf_lim)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp

private theorem measurable_measure_of_measurableSet {U : Type*} [MetricSpace U]
    [MeasurableSpace U] [BorelSpace U] (μ : ℝ → ProbabilityMeasure U)
    (hμ : ∀ ζ : C(U, ℝ), Measurable (fun t ↦ ∫ u, ζ u ∂(μ t : Measure U))) :
    ∀ s : Set U, MeasurableSet s → Measurable (fun t ↦ (μ t : Measure U) s) := by
  have hb : (inferInstance : MeasurableSpace U) =
      MeasurableSpace.generateFrom {F : Set U | IsClosed F} := by
    rw [BorelSpace.measurable_eq (α := U), borel_eq_generateFrom_isClosed]
  refine fun s hs ↦ MeasurableSpace.induction_on_inter hb
      (fun _ hs _ ht _ ↦ hs.inter ht) (by simp) (fun F hF ↦ ?_) (fun s hs hm ↦ ?_)
      (fun f hf_disj hf_meas hm ↦ ?_) s hs
  · rw [show (fun t ↦ (μ t : Measure U) F) =
        fun t ↦ ENNReal.ofReal ((μ t : Measure U).real F) from funext fun t ↦
      (ENNReal.ofReal_toReal (measure_ne_top (μ t : Measure U) F)).symm]
    exact (measurable_measureReal_closed μ hμ hF).ennreal_ofReal
  · rw [show (fun t ↦ (μ t : Measure U) sᶜ) = fun t ↦ 1 - (μ t : Measure U) s from
      funext fun t ↦ by rw [measure_compl hs (measure_ne_top _ _), measure_univ]]
    exact measurable_const.sub hm
  · rw [show (fun t ↦ (μ t : Measure U) (⋃ n, f n)) = fun t ↦ ∑' n, (μ t : Measure U) (f n)
      from funext fun t ↦ measure_iUnion hf_disj hf_meas]
    exact Measurable.tsum hm

/-- A randomized feedback strategy `ν : ℝ → Fin d → 𝒫(U)` is weakly measurable if and only if
each coordinate `t ↦ (ν t i : Measure U)` is a Young measure (`§3`). -/
theorem isWeaklyMeasurableStrategy_iff_isYoungMeasure {U : Type*} {d : ℕ}
    [MetricSpace U] [MeasurableSpace U] [BorelSpace U]
    (ν : ℝ → Fin d → ProbabilityMeasure U) :
    IsWeaklyMeasurableStrategy ν ↔
      ∀ i : Fin d, MeasureTheory.IsYoungMeasure (fun t ↦ (ν t i : Measure U)) := by
  constructor
  · intro h i
    rw [isWeaklyMeasurableStrategy_iff] at h
    rw [MeasureTheory.isYoungMeasure_iff]
    exact ⟨fun _ ↦ inferInstance, measurable_measure_of_measurableSet (fun t ↦ ν t i) (h i)⟩
  · intro h
    rw [isWeaklyMeasurableStrategy_iff]
    intro i ζ
    simpa [MeasureTheory.youngPairing_apply] using
      (h i).measurable_youngPairing ζ.continuous.stronglyMeasurable

end WeakMeasurability

/-! ### 2. Disintegration Bridge Between `ofWeaklyMeasurable` and `YoungStrategy.kernel` -/

section Disintegration

variable {T : ℝ} {U : Type*} {d : ℕ}
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]

omit [CompactSpace U] in
private theorem isYoungMeasure_Icc_of_weaklyMeasurable
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsWeaklyMeasurableStrategy ν) (i : Fin d) :
    MeasureTheory.IsYoungMeasure (fun t : Set.Icc (0 : ℝ) T ↦ (ν t.1 i : Measure U)) := by
  have hy := (isWeaklyMeasurableStrategy_iff_isYoungMeasure ν).mp hν i
  rw [MeasureTheory.isYoungMeasure_iff] at hy ⊢
  exact ⟨fun t ↦ hy.1 t.1, fun s hs ↦ (hy.2 s hs).comp measurable_subtype_coe⟩

/-- Constructs a `YoungStrategy` from a weakly measurable strategy `ν : ℝ → Fin d → 𝒫(U)` by
taking the semidirect product `(timeProb T hT) ⊗ₘ κᵢ` on `[0, T] × U` (`§3`, `§6`). -/
def YoungStrategy.ofWeaklyMeasurable (hT : 0 < T)
    (ν : ℝ → Fin d → ProbabilityMeasure U) (hν : IsWeaklyMeasurableStrategy ν) :
    YoungStrategy T hT U d where
  measure i :=
    ⟨(timeProb T hT : Measure (Set.Icc (0 : ℝ) T)) ⊗ₘ
        (isYoungMeasure_Icc_of_weaklyMeasurable hν i).toKernel,
      inferInstance⟩
  fst_eq i := by
    apply ProbabilityMeasure.toMeasure_injective
    let μ : ProbabilityMeasure (Set.Icc (0 : ℝ) T × U) :=
      ⟨(timeProb T hT : Measure (Set.Icc (0 : ℝ) T)) ⊗ₘ
          (isYoungMeasure_Icc_of_weaklyMeasurable hν i).toKernel,
        inferInstance⟩
    change (μ.map Prod.fst).toMeasure = (timeProb T hT).toMeasure
    rw [ProbabilityMeasure.toMeasure_map]
    exact Measure.fst_compProd _ _

/-- Disintegration characterization of `(YoungStrategy.ofWeaklyMeasurable hT ν hν).measure i` as
a semidirect product `(timeProb T hT) ⊗ₘ κ` with fiber `κ t = ν t.1 i`. -/
theorem YoungStrategy.ofWeaklyMeasurable_measure_eq_compProd (hT : 0 < T)
    (ν : ℝ → Fin d → ProbabilityMeasure U) (hν : IsWeaklyMeasurableStrategy ν) (i : Fin d) :
    ∃ (κ : ProbabilityTheory.Kernel (Set.Icc (0 : ℝ) T) U),
      ProbabilityTheory.IsMarkovKernel κ ∧
      (∀ t : Set.Icc (0 : ℝ) T, κ t = (ν t.1 i : Measure U)) ∧
      ((YoungStrategy.ofWeaklyMeasurable hT ν hν).measure i :
          Measure (Set.Icc (0 : ℝ) T × U)) =
        (timeProb T hT : Measure (Set.Icc (0 : ℝ) T)) ⊗ₘ κ :=
  ⟨_, inferInstance, fun t ↦ by simp [MeasureTheory.IsYoungMeasure.toKernel_apply], rfl⟩

/-- Disintegration formula relating joint integration against `η.measure i` to iterated
integration against `timeProb T hT` and `η.kernel` (`§3`, `§6`). -/
theorem YoungStrategy.integral_eq_integral_kernel [Nonempty U] {hT : 0 < T}
    (η : YoungStrategy T hT U d) (i : Fin d) {f : Set.Icc (0 : ℝ) T × U → ℝ}
    (hf : Integrable f (η.measure i : Measure (Set.Icc (0 : ℝ) T × U))) :
    ∫ p, f p ∂(η.measure i : Measure (Set.Icc (0 : ℝ) T × U)) =
      ∫ t, ∫ u, f (t, u) ∂(η.kernel t.1 i : Measure U) ∂(timeProb T hT : Measure _) := by
  have hfst : (η.measure i : Measure (Set.Icc (0 : ℝ) T × U)).fst =
      (timeProb T hT : Measure (Set.Icc (0 : ℝ) T)) := by
    simpa [ProbabilityMeasure.toMeasure_map, Measure.fst] using
      congr_arg ProbabilityMeasure.toMeasure (η.fst_eq i)
  have hdis := (Measure.integral_condKernel hf).symm
  rw [hfst] at hdis
  exact hdis.trans (integral_congr_ae (Eventually.of_forall fun t ↦ by
    simp [η.kernel_apply_of_mem t.2 i]))

/-- Relates integration against `timeProb T hT` to the scaled interval integral
`T⁻¹ * ∫₀ᵀ g(t) dt`. -/
theorem YoungStrategy.integral_timeProb_eq {hT : 0 < T} (g : ℝ → ℝ) :
    ∫ t : Set.Icc (0 : ℝ) T, g t.1 ∂(timeProb T hT : Measure (Set.Icc (0 : ℝ) T)) =
      T⁻¹ * ∫ t in (0 : ℝ)..T, g t := by
  have hm := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := (0 : ℝ)) (b := T))
  have hmap : (timeProb T hT : Measure (Set.Icc (0 : ℝ) T)).map Subtype.val =
      TauCeti.Probability.uniformMeasure 0 T := by
    rw [toMeasure_timeProb, timeMeasure_def, hm.map_comap, Subtype.range_coe]
    refine Measure.restrict_eq_self_of_ae_mem ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
    exact Set.Ioc_subset_Icc_self hx
  calc ∫ t : Set.Icc (0 : ℝ) T, g t.1 ∂(timeProb T hT : Measure (Set.Icc (0 : ℝ) T))
      = ∫ t : ℝ, g t ∂TauCeti.Probability.uniformMeasure 0 T := by rw [← hmap, hm.integral_map]
    _ = T⁻¹ * ∫ t in (0 : ℝ)..T, g t := by
        rw [TauCeti.Probability.integral_uniformMeasure hT.le g, sub_zero, smul_eq_mul]

/-- Interval-integral disintegration identity for continuous test functions on `[0, T] × U`. -/
theorem YoungStrategy.intervalIntegral_kernel_eq [Nonempty U] {hT : 0 < T}
    (η : YoungStrategy T hT U d) (i : Fin d) {f : Set.Icc (0 : ℝ) T × U → ℝ}
    (hf : Continuous f) :
    ∫ t in (0 : ℝ)..T,
        ∫ u, f (Set.projIcc 0 T hT.le t, u) ∂(η.kernel t i : Measure U) =
      T * ∫ p, f p ∂(η.measure i : Measure (Set.Icc (0 : ℝ) T × U)) := by
  rw [η.integral_eq_integral_kernel i
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  let g : ℝ → ℝ := fun t ↦ ∫ u, f (Set.projIcc 0 T hT.le t, u) ∂(η.kernel t i : Measure U)
  have hcongr : ∫ t : Set.Icc (0 : ℝ) T,
        ∫ u, f (t, u) ∂(η.kernel t.1 i : Measure U) ∂(timeProb T hT : Measure _) =
      ∫ t : Set.Icc (0 : ℝ) T, g t.1 ∂(timeProb T hT : Measure _) :=
    integral_congr_ae (Eventually.of_forall fun t ↦ by simp [g, Set.projIcc_val])
  rw [hcongr, YoungStrategy.integral_timeProb_eq (hT := hT) g, mul_inv_cancel_left₀ hT.ne']

/-- The disintegration kernel of `YoungStrategy.ofWeaklyMeasurable hT ν hν` agrees with `ν`
almost everywhere on `[0, T]`. -/
theorem YoungStrategy.ofWeaklyMeasurable_kernel_ae [Nonempty U] (hT : 0 < T)
    (ν : ℝ → Fin d → ProbabilityMeasure U) (hν : IsWeaklyMeasurableStrategy ν) (i : Fin d) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      (YoungStrategy.ofWeaklyMeasurable hT ν hν).kernel t i = ν t i := by
  let η := YoungStrategy.ofWeaklyMeasurable hT ν hν
  obtain ⟨κ, _, hκ_apply, hκ_eq⟩ :=
    YoungStrategy.ofWeaklyMeasurable_measure_eq_compProd hT ν hν i
  have hfst : (η.measure i : Measure (Set.Icc (0 : ℝ) T × U)).fst =
      (timeProb T hT : Measure (Set.Icc (0 : ℝ) T)) := by
    rw [hκ_eq]; exact Measure.fst_compProd _ _
  have hcomp : (η.measure i : Measure (Set.Icc (0 : ℝ) T × U)) =
      (η.measure i : Measure (Set.Icc (0 : ℝ) T × U)).fst ⊗ₘ κ := by
    rw [hfst, hκ_eq]
  have hae := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κ hcomp
  rw [hfst] at hae
  have hnull : (timeProb T hT : Measure (Set.Icc (0 : ℝ) T))
      {t : Set.Icc (0 : ℝ) T | η.kernel t.1 i ≠ ν t.1 i} = 0 := by
    rw [← ae_iff]
    filter_upwards [hae] with t ht
    exact ProbabilityMeasure.toMeasure_injective (by
      rw [η.kernel_apply_of_mem t.2 i, ← ht, hκ_apply t])
  obtain ⟨N, hN_sub, _, hN_zero⟩ := exists_measurable_superset_of_null hnull
  have hm := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := (0 : ℝ)) (b := T))
  rw [toMeasure_timeProb, timeMeasure_def, hm.comap_apply,
    TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, smul_apply, smul_eq_mul,
    mul_eq_zero] at hN_zero
  have h_icc : (volume.restrict (Set.Icc (0 : ℝ) T)) (Subtype.val '' N) = 0 := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact hN_zero.resolve_left (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
  have hae_N' : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), t ∉ Subtype.val '' N := by
    rw [ae_iff, show {t : ℝ | ¬ t ∉ Subtype.val '' N} = Subtype.val '' N from by
      ext t; simp only [Set.mem_ofPred_eq, not_not]]
    exact h_icc
  filter_upwards [ae_restrict_mem measurableSet_Icc, hae_N'] with t ht htN'
  exact by_contra fun hne ↦ htN' ⟨⟨t, ht⟩, hN_sub hne, rfl⟩

/-- The disintegration kernel `η.kernel` of any `YoungStrategy` is a weakly measurable
randomized feedback strategy (`§3`, `§6`). -/
theorem YoungStrategy.isWeaklyMeasurableStrategy_kernel [Nonempty U] {hT : 0 < T}
    (η : YoungStrategy T hT U d) :
    IsWeaklyMeasurableStrategy η.kernel := by
  rw [isWeaklyMeasurableStrategy_iff]
  intro i ζ
  let g : Set.Icc (0 : ℝ) T → ℝ :=
    fun t ↦ ∫ u, ζ u ∂((η.measure i : Measure (Set.Icc (0 : ℝ) T × U)).condKernel t)
  have hg_meas : Measurable g := by
    have hy := MeasureTheory.isYoungMeasure_of_isMarkovKernel
      (η.measure i : Measure (Set.Icc (0 : ℝ) T × U)).condKernel
    simpa [g, MeasureTheory.youngPairing_apply] using
      hy.measurable_youngPairing ζ.continuous.stronglyMeasurable
  let c : ℝ := ζ (Classical.arbitrary U)
  have heq : (fun t ↦ ∫ u, ζ u ∂(η.kernel t i : Measure U)) =
      Set.piecewise (Set.Icc (0 : ℝ) T) (g ∘ Set.projIcc 0 T hT.le) (fun _ ↦ c) := by
    ext t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) T
    · simp [Set.piecewise, ht, g, Set.projIcc_of_mem hT.le ht, η.kernel_apply_of_mem ht i]
    · have hker0 : η.kernel t i = ⟨Measure.dirac (Classical.arbitrary U), inferInstance⟩ := by
        classical
        change (if ht' : t ∈ Set.Icc (0 : ℝ) T then
          ((η.measure i : Measure (Set.Icc (0 : ℝ) T × U)).condKernel).probabilityMeasure
            ⟨t, ht'⟩
          else
            (⟨Measure.dirac (Classical.arbitrary U), inferInstance⟩ : ProbabilityMeasure U)) = _
        exact dite_eq_right_iff.mpr fun ht' ↦ absurd ht' ht
      rw [show (η.kernel t i : Measure U) = Measure.dirac (Classical.arbitrary U) from by
        rw [hker0]; rfl, integral_dirac]
      simp [Set.piecewise, ht, c]
  rw [heq]
  exact Measurable.piecewise measurableSet_Icc
    (hg_meas.comp continuous_projIcc.measurable) measurable_const

end Disintegration

/-! ### 3. Compactness of `YoungStrategy` (`§6`) -/

section Compactness

variable {T : ℝ} {hT : 0 < T} {U : Type*} {d : ℕ}
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]

/-- The image of `YoungStrategy` inside `Fin d → 𝒫([0, T] × U)` is closed (`§6`). -/
theorem isClosed_range_youngStrategy_measure :
    IsClosed (Set.range (YoungStrategy.measure :
      YoungStrategy T hT U d → Fin d → ProbabilityMeasure (Set.Icc (0 : ℝ) T × U))) := by
  rw [show Set.range (YoungStrategy.measure :
        YoungStrategy T hT U d → Fin d → ProbabilityMeasure (Set.Icc (0 : ℝ) T × U)) =
      ⋂ i : Fin d, {μ | (μ i).map Prod.fst = timeProb T hT} by
    ext μ; simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨η, hη⟩ i ↦ hη ▸ η.fst_eq i, fun h ↦ ⟨⟨μ, h⟩, rfl⟩⟩]
  exact isClosed_iInter fun i ↦ isClosed_singleton.preimage
    ((ProbabilityMeasure.continuous_map continuous_fst).comp (continuous_apply i))

/-- Compactness of `YoungStrategy T hT U d` in the induced narrow topology (`§6`). -/
instance instCompactSpaceYoungStrategy : CompactSpace (YoungStrategy T hT U d) :=
  ⟨by
    rw [isEmbedding_youngStrategy_measure.isCompact_iff, Set.image_univ]
    exact isClosed_range_youngStrategy_measure.isCompact⟩

end Compactness

/-! ### 4. Dense-Sequence Metric `strategyDist` (`\mathbf{d}`) and Narrow Convergence (`§6`) -/

section Metricization

variable {T : ℝ} {hT : 0 < T} {U : Type*} {d : ℕ}
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]

omit [MeasurableSpace U] [BorelSpace U] in
/-- Constructs a countable sequence `ψ : ℕ → C([0, T] × U, ℝ)` of unit-norm test functions whose
nonnegative ray span `{c • ψ l | 0 ≤ c, l : ℕ}` is dense in `C([0, T] × U, ℝ)` (`§6`). -/
theorem exists_dense_unit_continuousMap [Nonempty U] (hT : 0 < T) :
    ∃ ψ : ℕ → C(Set.Icc (0 : ℝ) T × U, ℝ),
      (∀ l : ℕ, ‖ψ l‖ = 1) ∧
      ∀ f : C(Set.Icc (0 : ℝ) T × U, ℝ), ∀ ε > 0,
        ∃ (c : ℝ), 0 ≤ c ∧ ∃ l : ℕ, ‖c • ψ l - f‖ < ε := by
  classical
  let X := Set.Icc (0 : ℝ) T × U
  have _ : Nonempty X := ⟨⟨⟨0, le_rfl, hT.le⟩, Classical.arbitrary U⟩⟩
  obtain ⟨g, hg⟩ := TopologicalSpace.exists_dense_seq C(X, ℝ)
  let g' : ℕ → C(X, ℝ) := fun l ↦ if g l = 0 then (1 : C(X, ℝ)) else g l
  have hg'_ne : ∀ l, g' l ≠ 0 := fun l ↦ by by_cases h0 : g l = 0 <;> simp [g', h0]
  let ψ : ℕ → C(X, ℝ) := fun l ↦ ‖g' l‖⁻¹ • g' l
  refine ⟨ψ, fun l ↦ ?_, fun f ε hε ↦ ?_⟩
  · have hpos : 0 < ‖g' l‖ := norm_pos_iff.mpr (hg'_ne l)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  · by_cases hf0 : f = 0
    · exact ⟨0, le_rfl, 0, by simpa [hf0] using hε⟩
    · obtain ⟨l, hl⟩ := hg.exists_dist_lt f (lt_min hε (norm_pos_iff.mpr hf0))
      have hg'l : g' l = g l := ite_eq_right_iff.mpr fun h0 ↦ by
        simp only [h0] at hl; exact absurd (hl.trans_le (min_le_right _ _)) (lt_irrefl _)
      have hpos : 0 < ‖g' l‖ := norm_pos_iff.mpr (hg'_ne l)
      refine ⟨‖g' l‖, hpos.le, l, ?_⟩
      rw [show ‖g' l‖ • ψ l = g l by
        rw [← hg'l]; dsimp only [ψ]; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul],
        ← dist_eq_norm, dist_comm]
      exact hl.trans_le (min_le_left _ _)

/-- Explicit metric `\mathbf{d}` on `YoungStrategy` induced by a test sequence `ψ` (`§6`). -/
def strategyDist (ψ : ℕ → C(Set.Icc (0 : ℝ) T × U, ℝ))
    (η₁ η₂ : YoungStrategy T hT U d) : ℝ :=
  ∑ i : Fin d, ∑' l : ℕ,
    (2 : ℝ)⁻¹ ^ (l + 1) *
      |∫ p, ψ l p ∂(η₁.measure i : Measure _) - ∫ p, ψ l p ∂(η₂.measure i : Measure _)|

theorem strategyDist_def (ψ : ℕ → C(Set.Icc (0 : ℝ) T × U, ℝ))
    (η₁ η₂ : YoungStrategy T hT U d) :
    strategyDist ψ η₁ η₂ =
      ∑ i : Fin d, ∑' l : ℕ,
        (2 : ℝ)⁻¹ ^ (l + 1) *
          |∫ p, ψ l p ∂(η₁.measure i : Measure _) - ∫ p, ψ l p ∂(η₂.measure i : Measure _)| := by
  rw [strategyDist]

private theorem abs_integral_continuousMap_le (μ : ProbabilityMeasure (Set.Icc (0 : ℝ) T × U))
    (φ : C(Set.Icc (0 : ℝ) T × U, ℝ)) :
    |∫ p, φ p ∂(μ : Measure _)| ≤ ‖φ‖ := by
  simpa [MeasureTheory.youngPairing_apply, BoundedContinuousFunction.norm_mkOfCompact] using
    MeasureTheory.abs_youngPairing_boundedContinuousFunction_le (μ : Measure _)
      (BoundedContinuousFunction.mkOfCompact φ)

private theorem strategyDist_term_le {ψ : ℕ → C(Set.Icc (0 : ℝ) T × U, ℝ)}
    (hψ : ∀ l, ‖ψ l‖ ≤ 1) (η₁ η₂ : YoungStrategy T hT U d) (i : Fin d) (l : ℕ) :
    (2 : ℝ)⁻¹ ^ (l + 1) *
        |∫ p, ψ l p ∂(η₁.measure i : Measure _) - ∫ p, ψ l p ∂(η₂.measure i : Measure _)| ≤
      (2 : ℝ)⁻¹ ^ l := by
  have h1 := (abs_integral_continuousMap_le (η₁.measure i) (ψ l)).trans (hψ l)
  have h2 := (abs_integral_continuousMap_le (η₂.measure i) (ψ l)).trans (hψ l)
  calc (2 : ℝ)⁻¹ ^ (l + 1) *
        |∫ p, ψ l p ∂(η₁.measure i : Measure _) - ∫ p, ψ l p ∂(η₂.measure i : Measure _)|
      ≤ (2 : ℝ)⁻¹ ^ (l + 1) *
          (|∫ p, ψ l p ∂(η₁.measure i : Measure _)| + |∫ p, ψ l p ∂(η₂.measure i : Measure _)|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (pow_nonneg (by norm_num) _)
    _ ≤ (2 : ℝ)⁻¹ ^ (l + 1) * (1 + 1) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (pow_nonneg (by norm_num) _)
    _ = (2 : ℝ)⁻¹ ^ l := by rw [pow_succ]; ring

private theorem summable_strategyDist_term {ψ : ℕ → C(Set.Icc (0 : ℝ) T × U, ℝ)}
    (hψ : ∀ l, ‖ψ l‖ ≤ 1) (η₁ η₂ : YoungStrategy T hT U d) (i : Fin d) :
    Summable (fun l : ℕ ↦ (2 : ℝ)⁻¹ ^ (l + 1) *
      |∫ p, ψ l p ∂(η₁.measure i : Measure _) - ∫ p, ψ l p ∂(η₂.measure i : Measure _)|) :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (pow_nonneg (by norm_num) _) (abs_nonneg _))
    (fun l ↦ strategyDist_term_le hψ η₁ η₂ i l)
    (by simpa only [one_div] using summable_geometric_two)

theorem strategyDist_nonneg (ψ : ℕ → C(Set.Icc (0 : ℝ) T × U, ℝ))
    (η₁ η₂ : YoungStrategy T hT U d) : 0 ≤ strategyDist ψ η₁ η₂ := by
  rw [strategyDist_def]
  exact Finset.sum_nonneg fun _ _ ↦
    tsum_nonneg fun _ ↦ mul_nonneg (pow_nonneg (by norm_num) _) (abs_nonneg _)

@[simp]
theorem strategyDist_self (ψ : ℕ → C(Set.Icc (0 : ℝ) T × U, ℝ))
    (η : YoungStrategy T hT U d) : strategyDist ψ η η = 0 := by simp [strategyDist_def]

theorem strategyDist_comm (ψ : ℕ → C(Set.Icc (0 : ℝ) T × U, ℝ))
    (η₁ η₂ : YoungStrategy T hT U d) :
    strategyDist ψ η₁ η₂ = strategyDist ψ η₂ η₁ := by
  simp only [strategyDist_def, abs_sub_comm]

theorem strategyDist_triangle {ψ : ℕ → C(Set.Icc (0 : ℝ) T × U, ℝ)} (hψ : ∀ l, ‖ψ l‖ ≤ 1)
    (η₁ η₂ η₃ : YoungStrategy T hT U d) :
    strategyDist ψ η₁ η₃ ≤ strategyDist ψ η₁ η₂ + strategyDist ψ η₂ η₃ := by
  simp only [strategyDist_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← (summable_strategyDist_term hψ η₁ η₂ i).tsum_add
    (summable_strategyDist_term hψ η₂ η₃ i)]
  refine (summable_strategyDist_term hψ η₁ η₃ i).tsum_le_tsum (fun l ↦ ?_)
    ((summable_strategyDist_term hψ η₁ η₂ i).add (summable_strategyDist_term hψ η₂ η₃ i))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (pow_nonneg (by norm_num) _)

/-- Equivalence between narrow convergence in `YoungStrategy` and convergence to `0` in
`strategyDist` (`§6`). -/
theorem tendsto_iff_strategyDist_tendsto {ι : Type*} {F : Filter ι}
    {ψ : ℕ → C(Set.Icc (0 : ℝ) T × U, ℝ)} (hψ_norm : ∀ l, ‖ψ l‖ ≤ 1)
    (hψ_dense : ∀ f : C(Set.Icc (0 : ℝ) T × U, ℝ), ∀ ε > 0,
      ∃ (c : ℝ), 0 ≤ c ∧ ∃ l : ℕ, ‖c • ψ l - f‖ < ε)
    {ηs : ι → YoungStrategy T hT U d} {γ : YoungStrategy T hT U d} :
    Tendsto ηs F (𝓝 γ) ↔ Tendsto (fun n ↦ strategyDist ψ (ηs n) γ) F (𝓝 0) := by
  constructor
  · intro h
    simp only [strategyDist_def]
    have hsum : Tendsto (fun n ↦ ∑ i : Fin d, ∑' l : ℕ, (2 : ℝ)⁻¹ ^ (l + 1) *
          |∫ p, ψ l p ∂((ηs n).measure i : Measure _) -
            ∫ p, ψ l p ∂(γ.measure i : Measure _)|) F (𝓝 (∑ _i : Fin d, (0 : ℝ))) := by
      refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
      have hi : Tendsto (fun n ↦ (ηs n).measure i) F (𝓝 (γ.measure i)) :=
        (continuous_apply i).continuousAt.tendsto.comp
          (continuous_youngStrategy_measure.continuousAt.tendsto.comp h)
      have ht : ∀ l : ℕ, Tendsto (fun n ↦ (2 : ℝ)⁻¹ ^ (l + 1) *
          |∫ p, ψ l p ∂((ηs n).measure i : Measure _) -
            ∫ p, ψ l p ∂(γ.measure i : Measure _)|) F (𝓝 0) := fun l ↦ by
        have hint := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hi)
          (BoundedContinuousFunction.mkOfCompact (ψ l))
        simpa [sub_self] using tendsto_const_nhds.mul
          (hint.sub (tendsto_const_nhds (x := ∫ p, ψ l p ∂(γ.measure i : Measure _)))).abs
      have hbound : ∀ n l, ‖(2 : ℝ)⁻¹ ^ (l + 1) *
          |∫ p, ψ l p ∂((ηs n).measure i : Measure _) -
            ∫ p, ψ l p ∂(γ.measure i : Measure _)|‖ ≤ (2 : ℝ)⁻¹ ^ l := fun n l ↦
        (Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (abs_nonneg _))).trans_le
          (strategyDist_term_le hψ_norm (ηs n) γ i l)
      simpa using tendsto_tsum_of_dominated_convergence
        (by simpa only [one_div] using summable_geometric_two) ht (Eventually.of_forall hbound)
    simpa using hsum
  · intro hd
    rw [isEmbedding_youngStrategy_measure.tendsto_nhds_iff, tendsto_pi_nhds]
    intro i
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    rw [Metric.tendsto_nhds]
    intro ε hε
    let f' : C(Set.Icc (0 : ℝ) T × U, ℝ) := ⟨f, f.continuous⟩
    obtain ⟨c, hc, l, hcl⟩ := hψ_dense f' (ε / 4) (by linarith)
    have happrox : ∀ μ : ProbabilityMeasure (Set.Icc (0 : ℝ) T × U),
        |∫ p, f p ∂(μ : Measure _) - c * ∫ p, ψ l p ∂(μ : Measure _)| ≤ ε / 4 := fun μ ↦ by
      let g : C(Set.Icc (0 : ℝ) T × U, ℝ) := f' - c • ψ l
      have h_eq : ∫ p, f p ∂(μ : Measure _) - c * ∫ p, ψ l p ∂(μ : Measure _) =
          ∫ p, g p ∂(μ : Measure _) := by
        rw [← integral_const_mul, ← integral_sub
          (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (((ψ l).continuous.const_mul c).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))]
        rfl
      exact h_eq ▸ (abs_integral_continuousMap_le μ g).trans (by
        simpa [g, norm_sub_rev] using hcl.le)
    have hterm_le : ∀ n, (2 : ℝ)⁻¹ ^ (l + 1) *
        |∫ p, ψ l p ∂((ηs n).measure i : Measure _) -
          ∫ p, ψ l p ∂(γ.measure i : Measure _)| ≤ strategyDist ψ (ηs n) γ := fun n ↦ by
      rw [strategyDist_def]
      exact Finset.single_le_sum (fun _ _ ↦ tsum_nonneg fun _ ↦
        mul_nonneg (pow_nonneg (by norm_num) _) (abs_nonneg _)) (Finset.mem_univ i) |>.trans'
        ((summable_strategyDist_term hψ_norm (ηs n) γ i).le_tsum l
          fun _ _ ↦ mul_nonneg (pow_nonneg (by norm_num) _) (abs_nonneg _))
    have hw_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (l + 1) := pow_pos (by norm_num) _
    have hc1 : 0 < c + 1 := by linarith
    have h_small : ∀ᶠ n in F, strategyDist ψ (ηs n) γ <
        ((2 : ℝ)⁻¹ ^ (l + 1)) * (ε / (2 * (c + 1))) := by
      filter_upwards [(Metric.tendsto_nhds.mp hd) _
        (mul_pos hw_pos (div_pos hε (mul_pos two_pos hc1)))] with n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (strategyDist_nonneg ψ (ηs n) γ)] at hn
    filter_upwards [h_small] with n hn
    have hψ_diff : c * |∫ p, ψ l p ∂((ηs n).measure i : Measure _) -
        ∫ p, ψ l p ∂(γ.measure i : Measure _)| < ε / 2 := calc
      c * |∫ p, ψ l p ∂((ηs n).measure i : Measure _) -
            ∫ p, ψ l p ∂(γ.measure i : Measure _)|
        ≤ (c + 1) * |∫ p, ψ l p ∂((ηs n).measure i : Measure _) -
            ∫ p, ψ l p ∂(γ.measure i : Measure _)| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (c + 1) * (ε / (2 * (c + 1))) := mul_lt_mul_of_pos_left
          ((mul_lt_mul_iff_right₀ hw_pos).mp ((hterm_le n).trans_lt hn)) hc1
      _ = ε / 2 := by field_simp [hc1.ne']
    rw [Real.dist_eq]
    dsimp only [Function.comp_apply]
    let A := ∫ p, f p ∂((ηs n).measure i : Measure _) -
      c * ∫ p, ψ l p ∂((ηs n).measure i : Measure _)
    let B := c *
      (∫ p, ψ l p ∂((ηs n).measure i : Measure _) - ∫ p, ψ l p ∂(γ.measure i : Measure _))
    let C := ∫ p, f p ∂(γ.measure i : Measure _) - c * ∫ p, ψ l p ∂(γ.measure i : Measure _)
    have h1 := happrox ((ηs n).measure i)
    have h2 := happrox (γ.measure i)
    have hB : |B| = c * |∫ p, ψ l p ∂((ηs n).measure i : Measure _) -
        ∫ p, ψ l p ∂(γ.measure i : Measure _)| := by dsimp only [B]; rw [abs_mul, abs_of_nonneg hc]
    rw [show ∫ p, f p ∂((ηs n).measure i : Measure _) - ∫ p, f p ∂(γ.measure i : Measure _) =
        A + B - C by dsimp only [A, B, C]; ring]
    linarith [abs_sub (A + B) C, abs_add_le A B]

theorem strategyDist_eq_zero_iff {ψ : ℕ → C(Set.Icc (0 : ℝ) T × U, ℝ)}
    (hψ_norm : ∀ l, ‖ψ l‖ ≤ 1)
    (hψ_dense : ∀ f : C(Set.Icc (0 : ℝ) T × U, ℝ), ∀ ε > 0,
      ∃ (c : ℝ), 0 ≤ c ∧ ∃ l : ℕ, ‖c • ψ l - f‖ < ε)
    {η₁ η₂ : YoungStrategy T hT U d} :
    strategyDist ψ η₁ η₂ = 0 ↔ η₁ = η₂ := by
  have h1 : Tendsto (fun _ : ℕ ↦ strategyDist ψ η₁ η₂) atTop (𝓝 0) ↔
      strategyDist ψ η₁ η₂ = 0 := tendsto_const_nhds_iff
  have h2 : Tendsto (fun _ : ℕ ↦ η₁) atTop (𝓝 η₂) ↔ η₁ = η₂ := tendsto_const_nhds_iff
  rw [← h1, ← h2]
  exact (tendsto_iff_strategyDist_tendsto hψ_norm hψ_dense).symm

end Metricization

/-! ### 5. Uniform Time-Integral Convergence Lemma (`§6`) -/

section UniformIntegral

variable {T : ℝ} {hT : 0 < T} {U : Type*} {d : ℕ}
  [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]

private theorem abs_integral_young_kernel_le (γ : YoungStrategy T hT U d) (i : Fin d)
    {f : Set.Icc (0 : ℝ) T → U → ℝ} (hf : Continuous (Function.uncurry f))
    {M : ℝ} (hM : ∀ (s : Set.Icc (0 : ℝ) T) (u : U), |f s u| ≤ M) (s : ℝ) :
    |∫ u, f (Set.projIcc 0 T hT.le s) u ∂(γ.kernel s i : Measure U)| ≤ M := by
  have hint : Integrable (fun u ↦ f (Set.projIcc 0 T hT.le s) u) (γ.kernel s i : Measure U) :=
    (hf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc |∫ u, f (Set.projIcc 0 T hT.le s) u ∂(γ.kernel s i : Measure U)|
      ≤ ∫ u, |f (Set.projIcc 0 T hT.le s) u| ∂(γ.kernel s i : Measure U) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ : U, M ∂(γ.kernel s i : Measure U) :=
        integral_mono hint.abs (integrable_const M) fun u ↦ hM _ u
    _ = M := by simp [measureReal_def]

private theorem intervalIntegrable_young_kernel (γ : YoungStrategy T hT U d) (i : Fin d)
    {f : Set.Icc (0 : ℝ) T → U → ℝ} (hf : Continuous (Function.uncurry f))
    {M : ℝ} (hM : ∀ (s : Set.Icc (0 : ℝ) T) (u : U), |f s u| ≤ M) (a b : ℝ) :
    IntervalIntegrable
      (fun s ↦ ∫ u, f (Set.projIcc 0 T hT.le s) u ∂(γ.kernel s i : Measure U)) volume a b := by
  have hcont : Continuous (fun p : ℝ × U ↦ f (Set.projIcc 0 T hT.le p.1) p.2) :=
    hf.comp ((continuous_projIcc (a := (0 : ℝ)) (b := T) (h := hT.le)).prodMap continuous_id)
  have hcar : MeasureTheory.IsCaratheodoryIntegrand
      (fun (s : ℝ) (u : U) ↦ f (Set.projIcc 0 T hT.le s) u) :=
    MeasureTheory.isCaratheodoryIntegrand_iff.2
      ⟨fun u ↦ (hcont.comp (continuous_id.prodMk continuous_const)).measurable,
        fun s ↦ hcont.comp (continuous_const.prodMk continuous_id)⟩
  have hm : Measurable
      (fun s ↦ ∫ u, f (Set.projIcc 0 T hT.le s) u ∂(γ.kernel s i : Measure U)) := by
    have hy := (isWeaklyMeasurableStrategy_iff_isYoungMeasure γ.kernel).mp
      γ.isWeaklyMeasurableStrategy_kernel i
    simpa [MeasureTheory.youngPairing_apply] using hy.measurable_youngPairing_caratheodory hcar
  refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M))
    hm.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
  dsimp only; rw [Real.norm_eq_abs]; exact abs_integral_young_kernel_le γ i hf hM s

private theorem abs_intervalIntegral_young_sub_le (γ : YoungStrategy T hT U d) (i : Fin d)
    {f : Set.Icc (0 : ℝ) T → U → ℝ} (hf : Continuous (Function.uncurry f))
    {M : ℝ} (hMb : ∀ (s : Set.Icc (0 : ℝ) T) (u : U), |f s u| ≤ M) (a b : ℝ) :
    |∫ s in a..b, ∫ u, f (Set.projIcc 0 T hT.le s) u ∂(γ.kernel s i : Measure U)| ≤
      M * |b - a| := by
  simpa [Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_of_norm_le_const
      (fun s _ ↦ (Real.norm_eq_abs _).trans_le (abs_integral_young_kernel_le γ i hf hMb s))

/-- Uniform convergence of time-integrated Young pairings `t ↦ ∫₀ᵗ ∫_U f(s, u) dη_i(s)(u) ds`
over `t ∈ [0, T]` under narrow convergence in `YoungStrategy` (`§6`). -/
theorem tendsto_sup_intervalIntegral_young {ι : Type*} {F : Filter ι}
    {ηs : ι → YoungStrategy T hT U d} {η : YoungStrategy T hT U d}
    (hη : Tendsto ηs F (𝓝 η)) (i : Fin d)
    {f : Set.Icc (0 : ℝ) T → U → ℝ} (hf : Continuous (Function.uncurry f)) :
    ∀ ε > 0, ∀ᶠ n in F, ∀ t ∈ Set.Icc (0 : ℝ) T,
      |(∫ s in (0 : ℝ)..t,
          ∫ u, f (Set.projIcc 0 T hT.le s) u ∂((ηs n).kernel s i : Measure U)) -
        (∫ s in (0 : ℝ)..t,
          ∫ u, f (Set.projIcc 0 T hT.le s) u ∂(η.kernel s i : Measure U))| < ε := by
  intro ε hε
  let fc : C(Set.Icc (0 : ℝ) T × U, ℝ) := ⟨Function.uncurry f, hf⟩
  let M : ℝ := ‖fc‖ + 1
  have hM_pos : 0 < M := by positivity
  have hMb : ∀ (s : Set.Icc (0 : ℝ) T) (u : U), |f s u| ≤ M := fun s u ↦
    (by simpa [fc, Real.norm_eq_abs] using fc.norm_coe_le_norm (s, u) : |f s u| ≤ ‖fc‖).trans
      (by linarith)
  let w : ℝ := ε / (12 * M)
  have hw_pos : 0 < w := div_pos hε (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (T * (8 * M) / ε)
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hstep : T / ((N : ℝ) + 1) < ε / (8 * M) := by
    rw [div_lt_div_iff₀ hN1_pos (by positivity)]; linarith [(div_lt_iff₀ hε).mp hN]
  let pts : Finset ℕ := Finset.range (N + 2)
  let tGrid : ℕ → ℝ := fun k ↦ (k : ℝ) * T / ((N : ℝ) + 1)
  let χ : ℕ → Set.Icc (0 : ℝ) T → ℝ := fun k s ↦ max 0 (min 1 (1 - (s.1 - tGrid k) / w))
  have hχ_cont : ∀ k, Continuous (χ k) := fun k ↦
    continuous_const.max (continuous_const.min
      (continuous_const.sub ((continuous_subtype_val.sub continuous_const).div_const w)))
  have hχ_one : ∀ k (s : Set.Icc (0 : ℝ) T), s.1 ≤ tGrid k → χ k s = 1 := fun k s hs ↦ by
    have : (s.1 - tGrid k) / w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hw_pos.le
    simp [χ, min_eq_left (by linarith : 1 ≤ 1 - (s.1 - tGrid k) / w)]
  have hχ_zero : ∀ k (s : Set.Icc (0 : ℝ) T), tGrid k + w ≤ s.1 → χ k s = 0 := fun k s hs ↦ by
    have : 1 ≤ (s.1 - tGrid k) / w := (one_le_div hw_pos).mpr (by linarith)
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  let testFn : ℕ → BoundedContinuousFunction (Set.Icc (0 : ℝ) T × U) ℝ := fun k ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun (p : Set.Icc (0 : ℝ) T × U) ↦ χ k p.1 * f p.1 p.2,
        ((hχ_cont k).comp continuous_fst).mul hf⟩
  have h_cutoff_err : ∀ (γ : YoungStrategy T hT U d) {k : ℕ} (hk : tGrid k ∈ Set.Icc (0 : ℝ) T),
      |T * ∫ p, testFn k p ∂(γ.measure i : Measure _) -
          ∫ s in (0 : ℝ)..tGrid k,
            ∫ u, f (Set.projIcc 0 T hT.le s) u ∂(γ.kernel s i : Measure U)| ≤ ε / 12 := by
    intro γ k hk
    let fTest : Set.Icc (0 : ℝ) T → U → ℝ := fun s u ↦ χ k s * f s u
    have hfTest_cont : Continuous (Function.uncurry fTest) :=
      ((hχ_cont k).comp continuous_fst).mul hf
    have hfTest_bound : ∀ (s : Set.Icc (0 : ℝ) T) (u : U), |fTest s u| ≤ M := fun s u ↦ by
      dsimp only [fTest]; rw [abs_mul, abs_of_nonneg (le_max_left _ _)]
      exact (mul_le_mul (max_le zero_le_one (min_le_left _ _)) (hMb s u)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
    let g : ℝ → ℝ := fun s ↦ ∫ u, f (Set.projIcc 0 T hT.le s) u ∂(γ.kernel s i : Measure U)
    let h : ℝ → ℝ := fun s ↦ χ k (Set.projIcc 0 T hT.le s) * g s
    have h_eq_mul : ∀ s, ∫ u, fTest (Set.projIcc 0 T hT.le s) u ∂(γ.kernel s i : Measure U) =
        h s := fun s ↦ by simp [h, fTest, g, integral_const_mul]
    have hfTest_eq : T * ∫ p, testFn k p ∂(γ.measure i : Measure _) =
        ∫ s in (0 : ℝ)..T, h s := by
      rw [show (fun p ↦ testFn k p) = Function.uncurry fTest from rfl,
        ← γ.intervalIntegral_kernel_eq i hfTest_cont]
      exact intervalIntegral.integral_congr fun s _ ↦ h_eq_mul s
    have h_int : ∀ a b, IntervalIntegrable h volume a b := fun a b ↦ by
      rw [← funext h_eq_mul]
      exact intervalIntegrable_young_kernel γ i hfTest_cont hfTest_bound a b
    let m := min T (tGrid k + w)
    have hleft : ∫ s in (0 : ℝ)..tGrid k, h s = ∫ s in (0 : ℝ)..tGrid k, g s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le hk.1] at hs
        simp [h, hχ_one k (Set.projIcc 0 T hT.le s)
          (by rw [Set.projIcc_of_mem hT.le ⟨hs.1, hs.2.trans hk.2⟩]; exact hs.2)]
    have hright : ∫ s in m..T, h s = 0 := by
      by_cases hmT : T ≤ tGrid k + w
      · simp [m, min_eq_left hmT]
      · push Not at hmT
        rw [show m = tGrid k + w from min_eq_right hmT.le]
        refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans
          intervalIntegral.integral_zero
        rw [Set.uIcc_of_le hmT.le] at hs
        have hs_mem : s ∈ Set.Icc (0 : ℝ) T := ⟨by linarith [hk.1, hw_pos, hs.1], hs.2⟩
        simp [h, hχ_zero k (Set.projIcc 0 T hT.le s)
          (by rw [Set.projIcc_of_mem hT.le hs_mem]; exact hs.1)]
    rw [hfTest_eq, ← intervalIntegral.integral_add_adjacent_intervals
        (h_int 0 (tGrid k)) (h_int (tGrid k) T),
      ← intervalIntegral.integral_add_adjacent_intervals (h_int (tGrid k) m) (h_int m T),
      hleft, hright, add_zero, add_sub_cancel_left]
    have hm_bound := abs_intervalIntegral_young_sub_le γ i hfTest_cont hfTest_bound (tGrid k) m
    rw [intervalIntegral.integral_congr fun s _ ↦ h_eq_mul s] at hm_bound
    have hm_sub : |m - tGrid k| ≤ w :=
      (abs_of_nonneg (sub_nonneg.mpr (le_min hk.2 (by linarith)))).trans_le
        (sub_le_iff_le_add'.mpr (min_le_right _ _))
    calc |∫ s in tGrid k..m, h s| ≤ M * |m - tGrid k| := hm_bound
      _ ≤ M * w := mul_le_mul_of_nonneg_left hm_sub hM_pos.le
      _ = ε / 12 := by simp only [w]; field_simp [hM_pos.ne']
  have hi : Tendsto (fun n ↦ (ηs n).measure i) F (𝓝 (η.measure i)) :=
    (continuous_apply i).continuousAt.tendsto.comp
      (continuous_youngStrategy_measure.continuousAt.tendsto.comp hη)
  have hgrid_conv : ∀ᶠ n in F, ∀ k ∈ pts,
      T * |∫ p, testFn k p ∂((ηs n).measure i : Measure _) -
          ∫ p, testFn k p ∂(η.measure i : Measure _)| < ε / 2 := by
    refine (Filter.eventually_all_finset pts).mpr fun k _ ↦ ?_
    have htend := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hi) (testFn k)
    have hmul : Tendsto (fun n ↦ T * |∫ p, testFn k p ∂((ηs n).measure i : Measure _) -
        ∫ p, testFn k p ∂(η.measure i : Measure _)|) F (𝓝 0) := by
      simpa [sub_self] using tendsto_const_nhds.mul
        (htend.sub (tendsto_const_nhds (x := ∫ p, testFn k p ∂(η.measure i : Measure _)))).abs
    filter_upwards [(Metric.tendsto_nhds.mp hmul) (ε / 2) (by positivity)] with n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hT.le (abs_nonneg _))] at hn
  filter_upwards [hgrid_conv] with n hn t ht
  let k : ℕ := Nat.floor (t * ((N : ℝ) + 1) / T)
  have hk_nonneg : 0 ≤ t * ((N : ℝ) + 1) / T := by have := ht.1; positivity
  have hk_le : k ≤ N + 1 :=
    Nat.floor_le_of_le (by rw [div_le_iff₀ hT]; push_cast; nlinarith [ht.2])
  have hk_icc : tGrid k ∈ Set.Icc (0 : ℝ) T :=
    ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg k) hT.le) hN1_pos.le,
      (div_le_iff₀ hN1_pos).mpr (by nlinarith [show (k : ℝ) ≤ (N : ℝ) + 1 by exact_mod_cast hk_le])⟩
  have hk_dist : |t - tGrid k| < ε / (8 * M) := by
    have h1 : tGrid k ≤ t :=
      (div_le_iff₀ hN1_pos).mpr ((le_div_iff₀ hT).mp (Nat.floor_le hk_nonneg))
    have h2 : t - tGrid k < T / ((N : ℝ) + 1) := by
      have := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t * ((N : ℝ) + 1) / T))
      rw [lt_div_iff₀ hN1_pos]
      linarith [show tGrid k * ((N : ℝ) + 1) = (k : ℝ) * T by
        simp only [tGrid]; field_simp [hN1_pos.ne']]
    exact (abs_of_nonneg (sub_nonneg.mpr h1)).trans_lt (h2.trans hstep)
  have hgrid_Lip : ∀ γ : YoungStrategy T hT U d,
      |(∫ s in (0 : ℝ)..t,
          ∫ u, f (Set.projIcc 0 T hT.le s) u ∂(γ.kernel s i : Measure U)) -
        (∫ s in (0 : ℝ)..tGrid k,
          ∫ u, f (Set.projIcc 0 T hT.le s) u ∂(γ.kernel s i : Measure U))| < ε / 8 := fun γ ↦ by
    let g := fun s ↦ ∫ u, f (Set.projIcc 0 T hT.le s) u ∂(γ.kernel s i : Measure U)
    change |(∫ s in (0 : ℝ)..t, g s) - (∫ s in (0 : ℝ)..tGrid k, g s)| < ε / 8
    rw [intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_young_kernel γ i hf hMb 0 t)
      (intervalIntegrable_young_kernel γ i hf hMb 0 (tGrid k))]
    calc |∫ s in tGrid k..t, g s|
        ≤ M * |t - tGrid k| := abs_intervalIntegral_young_sub_le γ i hf hMb (tGrid k) t
      _ < M * (ε / (8 * M)) := mul_lt_mul_of_pos_left hk_dist hM_pos
      _ = ε / 8 := by field_simp [hM_pos.ne']
  let I : YoungStrategy T hT U d → ℝ → ℝ := fun γ τ ↦
    ∫ s in (0 : ℝ)..τ, ∫ u, f (Set.projIcc 0 T hT.le s) u ∂(γ.kernel s i : Measure U)
  let J : YoungStrategy T hT U d → ℝ := fun γ ↦ T * ∫ p, testFn k p ∂(γ.measure i : Measure _)
  have ha1 := hgrid_Lip (ηs n)
  have ha2 : |I (ηs n) (tGrid k) - J (ηs n)| ≤ ε / 12 :=
    (abs_sub_comm _ _).trans_le (h_cutoff_err (ηs n) hk_icc)
  have ha3 : |J (ηs n) - J η| < ε / 2 := by
    simpa only [J, ← mul_sub, abs_mul, abs_of_nonneg hT.le] using
      hn k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le))
  have ha4 : |J η - I η (tGrid k)| ≤ ε / 12 := h_cutoff_err η hk_icc
  have ha5 : |I η (tGrid k) - I η t| < ε / 8 := (abs_sub_comm _ _).trans_lt (hgrid_Lip η)
  calc |I (ηs n) t - I η t|
      ≤ |I (ηs n) t - I (ηs n) (tGrid k)| + |I (ηs n) (tGrid k) - I η t| := abs_sub_le _ _ _
    _ ≤ |I (ηs n) t - I (ηs n) (tGrid k)| +
        (|I (ηs n) (tGrid k) - J (ηs n)| + |J (ηs n) - I η t|) :=
        add_le_add le_rfl (abs_sub_le _ _ _)
    _ ≤ |I (ηs n) t - I (ηs n) (tGrid k)| + (|I (ηs n) (tGrid k) - J (ηs n)| +
        (|J (ηs n) - J η| + (|J η - I η (tGrid k)| + |I η (tGrid k) - I η t|))) :=
        add_le_add le_rfl (add_le_add le_rfl
          ((abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_le _ _ _))))
    _ < ε := by linarith

end UniformIntegral

end

end Papers.arxiv_2204_08736
