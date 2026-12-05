module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Stability analysis of
   mean field type control system with major agent", arXiv:2212.05736,
   https://arxiv.org/abs/2212.05736. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Stability analysis of mean
field type control system with major agent", arXiv:2212.05736 (v1),
https://arxiv.org/abs/2212.05736. Original paper copyright (c) 2022 Yurii Averboukh, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md.
-/

public import Papers.arxiv_2212_05736.MinorStability

import PaperLib.MeasureTheory.Measure.PolishFiniteMeasure
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment

/-!
# Distribution Convergence and Stability of Motions

This module formalizes Subsection 6.4 (Lemma 6.4) and the
main stability result Theorem 4.3 of Yurii Averboukh, *"Stability
analysis of mean field type control system with major agent"* (`arXiv:2212.05736v1`).

## Main declarations

* `MinorControlDist.toWasserstein`: canonical embedding of $\alpha \in \mathcal{A}[m_0]$ into
  $\mathcal{P}^p(\mathbb{R}^d \times \mathcal{U})$.
* `tendsto_wasserstein_of_tendsto_narrow_minorControlDist`: convergence in $W_p$ of
  $\alpha^k \in \mathcal{A}[m_0^k]$ to $\alpha \in \mathcal{A}[m_0]$ whenever
  $W_p(m_0^k, m_0) \to 0$ and $\alpha^k \to \alpha$ narrowly (Lemma 6.4).
* `tendsto_motion_of_tendsto_data`: uniform convergence on $[0, T]$ of motions $(m^k, y^k)$ to
  $(m, y)$ under convergence of dynamics, initial states, initial distributions, and relaxed
  controls (Theorem 4.3).

## Source correspondence

Source file: `averboukh-stability_DI_ab.tex` (`arXiv:2212.05736v1`).

* Subsection 6.4 (`\label{lm:ditribution_convergence}`, Lemma 6.4):
  `tendsto_wasserstein_of_tendsto_narrow_minorControlDist`.
* Section 4 / Section 6 (`\label{th:stability}`, Theorem 4.3): `tendsto_motion_of_tendsto_data`.
-/

public section

noncomputable section

open Filter Set MeasureTheory TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_05736

section DistributionConvergence

/-- Every `α ∈ MinorControlDist T p d U m₀` has finite `p`-th moment on
`StateSpace d × RelaxedControl T U` because its first marginal `m₀` lies in `WassSpace p d` and
`RelaxedControl T U` is compact. -/
lemma MinorControlDist.hasFiniteMoment {T : ℝ} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp : p ≠ ∞) {d : ℕ} {U : Type*}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    {m₀ : WassSpace p d} (α : MinorControlDist T p d U m₀) :
    TauCeti.HasFiniteMoment p
      ((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) :
        Measure (StateSpace d × RelaxedControl T U)) := by
  let αM : Measure (StateSpace d × RelaxedControl T U) :=
    ((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) :
      Measure (StateSpace d × RelaxedControl T U))
  obtain ⟨q₀⟩ := nonempty_of_isProbabilityMeasure (μ := αM)
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp q₀]
  have hq_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  let D_U : ℝ := Metric.diam (Set.univ : Set (RelaxedControl T U))
  have hpt2 : ∀ q : StateSpace d × RelaxedControl T U,
      edist q₀ q ^ p.toReal ≤
        (2 : ℝ≥0∞) ^ p.toReal *
          (edist q₀.1 q.1 ^ p.toReal + ENNReal.ofReal D_U ^ p.toReal) := by
    intro q
    have hDU_le : edist q₀.2 q.2 ≤ ENNReal.ofReal D_U := by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal
        (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _))
    have hmax : edist q₀ q ≤ 2 * max (edist q₀.1 q.1) (ENNReal.ofReal D_U) := by
      rw [Prod.edist_eq]
      refine (max_le (le_max_left _ _) (hDU_le.trans (le_max_right _ _))).trans ?_
      exact le_mul_of_one_le_left bot_le (by norm_num)
    calc edist q₀ q ^ p.toReal
        ≤ (2 * max (edist q₀.1 q.1) (ENNReal.ofReal D_U)) ^ p.toReal :=
          ENNReal.rpow_le_rpow hmax hq_pos.le
      _ = (2 : ℝ≥0∞) ^ p.toReal * max (edist q₀.1 q.1) (ENNReal.ofReal D_U) ^ p.toReal :=
          ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le
      _ ≤ (2 : ℝ≥0∞) ^ p.toReal *
            (edist q₀.1 q.1 ^ p.toReal + ENNReal.ofReal D_U ^ p.toReal) := by
          gcongr
          rcases le_total (edist q₀.1 q.1) (ENNReal.ofReal D_U) with hle | hle
          · rw [max_eq_right hle]; exact le_add_of_nonneg_left bot_le
          · rw [max_eq_left hle]; exact le_add_of_nonneg_right bot_le
  have hα_fst : αM.map Prod.fst =
      (m₀ : ProbabilityMeasure (StateSpace d)).toMeasure := by
    have h : (((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)).map Prod.fst) :
        Measure (StateSpace d)) = (m₀ : ProbabilityMeasure (StateSpace d)).toMeasure :=
      congrArg ProbabilityMeasure.toMeasure α.fst_eq
    simpa [αM, ProbabilityMeasure.toMeasure_map] using h
  have hmeas_x : Measurable (fun x : StateSpace d ↦ edist q₀.1 x ^ p.toReal) :=
    (continuous_edist.comp (continuous_const.prodMk continuous_id)).measurable.pow_const _
  have hint_x : ∫⁻ q : StateSpace d × RelaxedControl T U, edist q₀.1 q.1 ^ p.toReal ∂αM =
      ∫⁻ x : StateSpace d, edist q₀.1 x ^ p.toReal
        ∂(m₀ : ProbabilityMeasure (StateSpace d)).toMeasure := by
    rw [← hα_fst, lintegral_map hmeas_x measurable_fst]
  have hm₀_fin : ∫⁻ x : StateSpace d, edist q₀.1 x ^ p.toReal
      ∂(m₀ : ProbabilityMeasure (StateSpace d)).toMeasure ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp q₀.1 _).mp m₀.hasFiniteMoment
  have hC2_ne_top : (2 : ℝ≥0∞) ^ p.toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hq_pos.le (by norm_num)
  have hDU_ne_top : ENNReal.ofReal D_U ^ p.toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hq_pos.le ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hpt2)
  have h_eq1 : (∫⁻ q : StateSpace d × RelaxedControl T U,
      (2 : ℝ≥0∞) ^ p.toReal * (edist q₀.1 q.1 ^ p.toReal + ENNReal.ofReal D_U ^ p.toReal)
        ∂αM) =
      (2 : ℝ≥0∞) ^ p.toReal *
        ((∫⁻ q : StateSpace d × RelaxedControl T U, edist q₀.1 q.1 ^ p.toReal ∂αM) +
          ENNReal.ofReal D_U ^ p.toReal) := by
    have hmul := MeasureTheory.lintegral_const_mul (μ := αM) ((2 : ℝ≥0∞) ^ p.toReal)
      (f := fun q : StateSpace d × RelaxedControl T U ↦
        edist q₀.1 q.1 ^ p.toReal + ENNReal.ofReal D_U ^ p.toReal)
      ((hmeas_x.comp measurable_fst).add measurable_const)
    have hadd := MeasureTheory.lintegral_add_right (μ := αM)
      (fun q : StateSpace d × RelaxedControl T U ↦ edist q₀.1 q.1 ^ p.toReal)
      (g := fun _ : StateSpace d × RelaxedControl T U ↦ ENNReal.ofReal D_U ^ p.toReal)
      measurable_const
    calc ∫⁻ q : StateSpace d × RelaxedControl T U,
          (2 : ℝ≥0∞) ^ p.toReal * (edist q₀.1 q.1 ^ p.toReal + ENNReal.ofReal D_U ^ p.toReal)
            ∂αM
        = (2 : ℝ≥0∞) ^ p.toReal * ∫⁻ q : StateSpace d × RelaxedControl T U,
            (edist q₀.1 q.1 ^ p.toReal + ENNReal.ofReal D_U ^ p.toReal) ∂αM := hmul
      _ = (2 : ℝ≥0∞) ^ p.toReal *
            ((∫⁻ q : StateSpace d × RelaxedControl T U, edist q₀.1 q.1 ^ p.toReal ∂αM) +
              ENNReal.ofReal D_U ^ p.toReal) := by
            rw [hadd, lintegral_const, measure_univ, mul_one]
  calc ∫⁻ q : StateSpace d × RelaxedControl T U,
      (2 : ℝ≥0∞) ^ p.toReal * (edist q₀.1 q.1 ^ p.toReal + ENNReal.ofReal D_U ^ p.toReal) ∂αM
      = (2 : ℝ≥0∞) ^ p.toReal *
          ((∫⁻ q : StateSpace d × RelaxedControl T U, edist q₀.1 q.1 ^ p.toReal ∂αM) +
            ENNReal.ofReal D_U ^ p.toReal) := h_eq1
    _ = (2 : ℝ≥0∞) ^ p.toReal *
          ((∫⁻ x : StateSpace d, edist q₀.1 x ^ p.toReal
            ∂(m₀ : ProbabilityMeasure (StateSpace d)).toMeasure) +
            ENNReal.ofReal D_U ^ p.toReal) := by rw [hint_x]
    _ ≠ ∞ := ENNReal.mul_ne_top hC2_ne_top (ENNReal.add_ne_top.mpr ⟨hm₀_fin, hDU_ne_top⟩)

/-- Canonical embedding of `α ∈ MinorControlDist T p d U m₀` into
`TauCeti.WassersteinSpace p (StateSpace d × RelaxedControl T U)`. -/
def MinorControlDist.toWasserstein {T : ℝ} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp : p ≠ ∞) {d : ℕ} {U : Type*}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    {m₀ : WassSpace p d} (α : MinorControlDist T p d U m₀) :
    TauCeti.WassersteinSpace p (StateSpace d × RelaxedControl T U) :=
  TauCeti.WassersteinSpace.mk α.val (α.hasFiniteMoment hp0 hp)

/-- Underlying probability measure of `MinorControlDist.toWasserstein`. -/
@[simp, grind =]
theorem MinorControlDist.coe_toWasserstein {T : ℝ} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp : p ≠ ∞) {d : ℕ} {U : Type*}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    {m₀ : WassSpace p d} (α : MinorControlDist T p d U m₀) :
    ((α.toWasserstein hp0 hp : ProbabilityMeasure (StateSpace d × RelaxedControl T U))) =
      (α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) :=
  TauCeti.WassersteinSpace.coe_mk α.val (α.hasFiniteMoment hp0 hp)

/-- Lemma 6.4: if `m₀s k → m₀` in `WassSpace p d` and
`αs k ∈ MinorControlDist T p d U (m₀s k)` converges narrowly to `α ∈ MinorControlDist T p d U m₀`,
then `αs k → α` in `WassersteinSpace p (StateSpace d × RelaxedControl T U)`. -/
theorem tendsto_wasserstein_of_tendsto_narrow_minorControlDist {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp0 : p ≠ 0) (hp : p ≠ ∞) {d : ℕ} {U : Type*}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    {m₀ : WassSpace p d} {α : MinorControlDist T p d U m₀}
    {m₀s : ℕ → WassSpace p d} {αs : ∀ k : ℕ, MinorControlDist T p d U (m₀s k)}
    (hm₀ : Tendsto m₀s atTop (𝓝 m₀))
    (hα_narrow : Tendsto (fun k : ℕ ↦
        (αs k : ProbabilityMeasure (StateSpace d × RelaxedControl T U)))
      atTop (𝓝 (α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)))) :
    Tendsto (fun k : ℕ ↦ (αs k).toWasserstein hp0 hp)
      atTop (𝓝 (α.toWasserstein hp0 hp)) := by
  obtain ⟨q₀⟩ := nonempty_of_isProbabilityMeasure
    (μ := (α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)).toMeasure)
  rw [TauCeti.WassersteinSpace.tendsto_iff_tendsto_toProbabilityMeasure_and_lintegral hp q₀]
  simp_rw [MinorControlDist.coe_toWasserstein]
  refine ⟨hα_narrow, ?_⟩
  have hq_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  refine TauCeti.tendsto_lintegral_edist_rpow hq_pos hα_narrow q₀ fun ε hε ↦ ?_
  let D_U : ℝ≥0 := ⟨Metric.diam (Set.univ : Set (RelaxedControl T U)), Metric.diam_nonneg⟩
  obtain ⟨R, hR⟩ := TauCeti.WassersteinSpace.exists_setLIntegral_edist_rpow_le hm₀ q₀.1 hε
  refine ⟨max R D_U, ?_⟩
  filter_upwards [hR] with k hk
  let r : ℝ≥0 := max R D_U
  have hr_DU : D_U ≤ r := le_max_right R D_U
  have hr_R : R ≤ r := le_max_left R D_U
  have hsub : {q : StateSpace d × RelaxedControl T U | r < nndist q₀ q} ⊆
      {q : StateSpace d × RelaxedControl T U | R ≤ nndist q₀.1 q.1} := by
    intro q hq
    simp only [Set.mem_ofPred_eq] at hq ⊢
    have h2 : nndist q₀.2 q.2 ≤ D_U :=
      Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
    change r < max (nndist q₀.1 q.1) (nndist q₀.2 q.2) at hq
    rcases lt_max_iff.mp hq with h1 | h2_gt
    · exact hr_R.trans h1.le
    · exact False.elim (not_lt.mpr (h2.trans hr_DU) h2_gt)
  have hpt : ∀ q ∈ {q : StateSpace d × RelaxedControl T U | r < nndist q₀ q},
      edist q₀ q ^ p.toReal ≤ edist q₀.1 q.1 ^ p.toReal := by
    intro q hq
    simp only [Set.mem_ofPred_eq] at hq
    have h2 : nndist q₀.2 q.2 ≤ D_U :=
      Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
    change r < max (nndist q₀.1 q.1) (nndist q₀.2 q.2) at hq
    have h1 : nndist q₀.2 q.2 ≤ nndist q₀.1 q.1 := by
      rcases lt_max_iff.mp hq with hlt | hgt
      · exact (h2.trans hr_DU).trans hlt.le
      · exact False.elim (not_lt.mpr (h2.trans hr_DU) hgt)
    have hed : edist q₀ q = edist q₀.1 q.1 := by
      rw [Prod.edist_eq, edist_nndist, edist_nndist]
      exact max_eq_left (ENNReal.coe_le_coe.mpr h1)
    rw [hed]
  have hmeas_set : MeasurableSet {x : StateSpace d | R ≤ nndist q₀.1 x} :=
    (isClosed_le continuous_const
      (continuous_nndist.comp (continuous_const.prodMk continuous_id))).measurableSet
  have hmeas_x : Measurable (fun x : StateSpace d ↦ edist q₀.1 x ^ p.toReal) :=
    (continuous_edist.comp (continuous_const.prodMk continuous_id)).measurable.pow_const _
  have hαk_fst : (αs k).val.toMeasure.map Prod.fst =
      (m₀s k : ProbabilityMeasure (StateSpace d)).toMeasure := by
    have h : ((αs k).val.map Prod.fst).toMeasure =
        (m₀s k : ProbabilityMeasure (StateSpace d)).toMeasure :=
      congrArg ProbabilityMeasure.toMeasure (αs k).fst_eq
    rwa [ProbabilityMeasure.toMeasure_map] at h
  calc ∫⁻ q in {q | r < nndist q₀ q}, edist q₀ q ^ p.toReal ∂(αs k).val.toMeasure
      ≤ ∫⁻ q in {q | r < nndist q₀ q}, edist q₀.1 q.1 ^ p.toReal ∂(αs k).val.toMeasure :=
        setLIntegral_mono'
          ((isOpen_lt continuous_const
            (continuous_nndist.comp (continuous_const.prodMk continuous_id))).measurableSet)
          hpt
    _ ≤ ∫⁻ q in {q | R ≤ nndist q₀.1 q.1}, edist q₀.1 q.1 ^ p.toReal ∂(αs k).val.toMeasure :=
        lintegral_mono_set hsub
    _ = ∫⁻ x in {x | R ≤ nndist q₀.1 x}, edist q₀.1 x ^ p.toReal
          ∂(m₀s k : ProbabilityMeasure (StateSpace d)).toMeasure := by
        rw [← hαk_fst, setLIntegral_map hmeas_set hmeas_x measurable_fst]
        rfl
    _ ≤ ε := hk

end DistributionConvergence

section MotionStability

private lemma tendsto_eLpNorm_sup_barAMinor {T A : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp0 : p ≠ 0) (hp : p ≠ ∞) {d d' : ℕ} {U V : Type*}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    (hT : 0 < T) (_hA : 0 ≤ A)
    (f : MinorDynamics T p d d' U V) (hf : IsSLLL0 A f)
    (m : C(TimeInterval T, WassSpace p d)) (y : CurveSpace T d')
    {m₀ : WassSpace p d} (α : MinorControlDist T p d U m₀)
    {T₀ : StateSpace d × RelaxedControl T U → CurveSpace T d}
    (hT₀_meas : Measurable T₀)
    (ζ : RelaxedControl T V)
    (hT₀_traj : ∀ q : StateSpace d × RelaxedControl T U,
      IsMinorTraj f m y q.1 q.2 ζ (T₀ q))
    (ζs : ℕ → RelaxedControl T V)
    (hζ_lim : Tendsto (fun k : ℕ ↦ (ζs k : FiniteMeasure (TimeInterval T × V)))
      atTop (𝓝 (ζ : FiniteMeasure (TimeInterval T × V))))
    {πs : ℕ → Measure ((StateSpace d × RelaxedControl T U) × (StateSpace d × RelaxedControl T U))}
    (hπs_fst : ∀ k : ℕ, (πs k).map Prod.fst = α.val.toMeasure)
    (K_B : ℝ)
    (hfin_KB_α : eLpNorm (fun q : StateSpace d × RelaxedControl T U ↦
      ENNReal.ofReal (K_B * (1 + ‖q.1‖))) p α.val.toMeasure ≠ ∞)
    (tEnd : TimeInterval T)
    (hG_dom : ∀ (k : ℕ) (q : StateSpace d × RelaxedControl T U),
      ENNReal.ofReal (⨆ s : subTimeInterval T tEnd,
        barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ (ζs k) s.1 q.1 q.2) ≤
        ENNReal.ofReal (K_B * (1 + ‖q.1‖))) :
    Tendsto (fun k : ℕ ↦
      (eLpNorm (fun z : (StateSpace d × RelaxedControl T U) × (StateSpace d × RelaxedControl T U) ↦
        ENNReal.ofReal (⨆ s : subTimeInterval T tEnd,
          barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ (ζs k) s.1 z.1.1 z.1.2))
        p (πs k)).toReal)
      atTop (𝓝 0) := by
  let Q := StateSpace d × RelaxedControl T U
  let Ω := Q × Q
  let G : ℕ → Q → ℝ≥0∞ := fun k q ↦ ENNReal.ofReal (⨆ s : subTimeInterval T tEnd,
    barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ (ζs k) s.1 q.1 q.2)
  have hT₀_cont : Continuous T₀ := continuous_minorTraj_family hT hf hT₀_traj
  have hrew : ∀ k : ℕ,
      eLpNorm (fun z : Ω ↦ G k z.1) p (πs k) = eLpNorm (G k) p α.val.toMeasure := by
    intro k
    have hmeas_G : AEStronglyMeasurable (G k) α.val.toMeasure :=
      aestronglyMeasurable_sup_barAMinor_on (π := α.val.toMeasure) hT f m y hT₀_meas
        measurable_fst measurable_snd ζ (ζs k) tEnd
    have heq := eLpNorm_map_measure (p := p) (μ := πs k)
      ((hπs_fst k) ▸ hmeas_G) measurable_fst.aemeasurable
    rw [hπs_fst k] at heq
    exact heq.symm
  have hq_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hq_inv : 0 < p.toReal⁻¹ := inv_pos.mpr hq_pos
  have hG_meas : ∀ k : ℕ, Measurable (G k) := by
    intro k
    obtain ⟨D, hD_count, hD_dense⟩ :=
      TopologicalSpace.exists_countable_dense (subTimeInterval T tEnd)
    have hcount : Countable D := hD_count.to_subtype
    have hne : Nonempty D := let ⟨d, hd⟩ := hD_dense.nonempty; ⟨⟨d, hd⟩⟩
    have hsup_eq : ∀ q : Q,
        (⨆ s : subTimeInterval T tEnd,
          barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ (ζs k) s.1 q.1 q.2) =
        ⨆ s : D, barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ (ζs k) s.1.1 q.1 q.2 := by
      intro q
      have hc : Continuous (fun s : subTimeInterval T tEnd ↦
          barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ (ζs k) s.1 q.1 q.2) := by
        simp_rw [barAMinor_apply]
        exact (continuous_norm_setIntegral_sub hT ζ (ζs k)
          (f.continuous_fII.comp (continuous_fst.prodMk
            (((T₀ q).continuous.comp continuous_fst).prodMk
              ((m.continuous.comp continuous_fst).prodMk
                ((y.continuous.comp continuous_fst).prodMk continuous_snd)))))).comp
          continuous_subtype_val
      have hbdd : BddAbove (Set.range fun s : D ↦
          barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ (ζs k) s.1.1 q.1 q.2) :=
        (isCompact_range hc).bddAbove.mono
          (Set.range_comp_subset_range Subtype.val fun s : subTimeInterval T tEnd ↦
            barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ (ζs k) s.1 q.1 q.2)
      refine le_antisymm (ciSup_le fun s ↦ le_of_forall_pos_lt_add fun ε hε ↦ ?_)
        (ciSup_le fun d ↦ le_ciSup (isCompact_range hc).bddAbove d.1)
      obtain ⟨d, hdD, hdBall⟩ := hD_dense.inter_nhds_nonempty
        (hc.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε))
      have hdist : |barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ (ζs k) d.1 q.1 q.2 -
          barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ (ζs k) s.1 q.1 q.2| < ε := by
        simpa [Real.dist_eq] using hdBall
      have hsup_ge : barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ (ζs k) d.1 q.1 q.2 ≤
          ⨆ u : D, barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ (ζs k) u.1.1 q.1 q.2 :=
        le_ciSup hbdd ⟨d, hdD⟩
      linarith [(abs_lt.mp hdist).1]
    have hG_eq : G k = fun q : Q ↦ ENNReal.ofReal
        (⨆ s : D, barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ (ζs k) s.1.1 q.1 q.2) := by
      funext q; dsimp only [G]; rw [hsup_eq q]
    rw [hG_eq]
    refine ENNReal.measurable_ofReal.comp (Measurable.iSup fun s ↦ ?_)
    simp_rw [barAMinor_apply]
    have hS : MeasurableSet {w : TimeInterval T × V | w.1.1 ≤ s.1.1} :=
      (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const).measurableSet
    have hf_red_cont : Continuous (fun a : TimeInterval T × StateSpace d × V ↦
        f.fII a.1 a.2.1 (m a.1) (y a.1) a.2.2) :=
      f.continuous_fII.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        ((m.continuous.comp continuous_fst).prodMk
          ((y.continuous.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))))
    have hjoint : Measurable (Function.uncurry fun (q : Q) (w : TimeInterval T × V) ↦
        Set.indicator {w : TimeInterval T × V | w.1.1 ≤ s.1.1}
          (fun w ↦ f.fII w.1 (T₀ q w.1) (m w.1) (y w.1) w.2) w) := by
      have hev : Measurable (fun b : Q × (TimeInterval T × V) ↦ T₀ b.1 b.2.1) :=
        (continuous_eval (X := TimeInterval T) (Y := StateSpace d)).measurable.comp
          ((hT₀_meas.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
      exact (hf_red_cont.measurable.comp ((measurable_fst.comp measurable_snd).prodMk
        (hev.prodMk (measurable_snd.comp measurable_snd)))).indicator
        (measurable_snd hS)
    simp_rw [← integral_indicator hS]
    have hm_int : ∀ ξ : RelaxedControl T V, Measurable (fun q : Q ↦
        ∫ w : TimeInterval T × V,
          Set.indicator {w : TimeInterval T × V | w.1.1 ≤ s.1.1}
            (fun w ↦ f.fII w.1 (T₀ q w.1) (m w.1) (y w.1) w.2) w
          ∂((ξ : FiniteMeasure (TimeInterval T × V)) : Measure _)) := fun ξ ↦
      hjoint.stronglyMeasurable.integral_prod_right'.measurable
    exact ((hm_int ζ).sub (hm_int (ζs k))).norm
  have hdom_int :
      ∫⁻ q : Q, ENNReal.ofReal (K_B * (1 + ‖q.1‖)) ^ p.toReal ∂α.val.toMeasure ≠ ∞ := by
    have hm_lin : AEMeasurable (fun q : Q ↦ ENNReal.ofReal (K_B * (1 + ‖q.1‖)))
        α.val.toMeasure :=
      (ENNReal.measurable_ofReal.comp
        (measurable_const.mul
          (measurable_const.add (continuous_norm.measurable.comp measurable_fst)))).aemeasurable
    rw [← eLpNorm_rpow_eq_lintegral hp0 hp hm_lin]
    exact (ENNReal.rpow_lt_top_of_nonneg hq_pos.le hfin_KB_α).ne
  have hint_lim : Tendsto (fun k : ℕ ↦ ∫⁻ q : Q, G k q ^ p.toReal ∂α.val.toMeasure)
      atTop (𝓝 0) := by
    have hdom := tendsto_lintegral_of_dominated_convergence (μ := α.val.toMeasure)
      (F := fun (k : ℕ) (q : Q) ↦ G k q ^ p.toReal)
      (f := fun _ : Q ↦ (0 : ℝ≥0∞))
      (fun q : Q ↦ ENNReal.ofReal (K_B * (1 + ‖q.1‖)) ^ p.toReal)
      (fun k ↦ (hG_meas k).pow_const p.toReal)
      (fun k ↦ ae_of_all _ fun q ↦ ENNReal.rpow_le_rpow (hG_dom k q) hq_pos.le)
      hdom_int
      (ae_of_all _ fun q ↦ by
        have hcont_fII : Continuous (fun w : TimeInterval T × V ↦
            f.fII w.1 (T₀ q w.1) (m w.1) (y w.1) w.2) :=
          f.continuous_fII.comp (continuous_fst.prodMk
            (((T₀ q).continuous.comp continuous_fst).prodMk
              ((m.continuous.comp continuous_fst).prodMk
                ((y.continuous.comp continuous_fst).prodMk continuous_snd))))
        have hsup_lim : Tendsto (fun k : ℕ ↦
            ⨆ s : subTimeInterval T tEnd,
              barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ (ζs k) s.1 q.1 q.2)
            atTop (𝓝 0) := by
          have hmaj_q := tendsto_setIntegral_major_narrow hT hcont_fII hζ_lim
          refine squeeze_zero (fun k ↦ le_ciSup_of_le
            (isCompact_range (by
              simp_rw [barAMinor_apply]
              exact (continuous_norm_setIntegral_sub hT ζ (ζs k) hcont_fII).comp
                continuous_subtype_val)).bddAbove
            ⟨tEnd, le_rfl⟩ (by rw [barAMinor_apply]; exact norm_nonneg _))
            (fun k ↦ ciSup_le fun s ↦ ?_) hmaj_q
          rw [barAMinor_apply, norm_sub_rev]
          exact le_ciSup (isCompact_range
            (continuous_norm_setIntegral_sub hT (ζs k) ζ hcont_fII)).bddAbove s.1
        have h0 : ENNReal.ofReal 0 ^ p.toReal = 0 := by
          rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hq_pos]
        rw [← h0]
        exact (ENNReal.continuous_rpow_const (y := p.toReal)).continuousAt.tendsto.comp
          (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsup_lim))
    simpa only [lintegral_zero] using hdom
  have heLp_lim : Tendsto (fun k : ℕ ↦ eLpNorm (G k) p α.val.toMeasure) atTop (𝓝 0) := by
    have hrew2 : (fun k : ℕ ↦ eLpNorm (G k) p α.val.toMeasure) =
        fun k : ℕ ↦ (∫⁻ q : Q, G k q ^ p.toReal ∂α.val.toMeasure) ^ p.toReal⁻¹ := by
      funext k
      have hae := (aestronglyMeasurable_sup_barAMinor_on (π := α.val.toMeasure)
        hT f m y hT₀_meas measurable_fst measurable_snd ζ (ζs k) tEnd).aemeasurable
      rw [← eLpNorm_rpow_eq_lintegral hp0 hp hae, ← ENNReal.rpow_mul,
        mul_inv_cancel₀ hq_pos.ne', ENNReal.rpow_one]
    rw [hrew2]
    have h0 : (0 : ℝ≥0∞) ^ p.toReal⁻¹ = 0 := ENNReal.zero_rpow_of_pos hq_inv
    rw [← h0]
    exact (ENNReal.continuous_rpow_const (y := p.toReal⁻¹)).continuousAt.tendsto.comp hint_lim
  have hG_lim : Tendsto (fun k : ℕ ↦ (eLpNorm (G k) p α.val.toMeasure).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp heLp_lim
  change Tendsto (fun k : ℕ ↦ (eLpNorm (fun z : Ω ↦ G k z.1) p (πs k)).toReal) atTop (𝓝 0)
  simp_rw [hrew]
  exact hG_lim

private lemma hatA_sup_le_linear {T A : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {d d' : ℕ} {U V : Type*}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace V] [Nonempty U] [Nonempty V]
    (hT : 0 < T) (hA : 0 ≤ A)
    (f : MinorDynamics T p d d' U V) (hf : IsSLLL0 A f)
    (m : C(TimeInterval T, WassSpace p d)) (y : CurveSpace T d')
    {T₀ : StateSpace d × RelaxedControl T U → CurveSpace T d}
    {c_my K_x : ℝ} (hmc : ∀ r : TimeInterval T, momentNorm p (m r) ≤ c_my)
    (hyc : ∀ r : TimeInterval T, ‖y r‖ ≤ c_my)
    (hxK : ∀ (q : StateSpace d × RelaxedControl T U) (r : TimeInterval T),
      ‖T₀ q r‖ ≤ K_x * (1 + ‖q.1‖))
    (tEnd : TimeInterval T)
    (z : (StateSpace d × RelaxedControl T U) × (StateSpace d × RelaxedControl T U)) :
    ENNReal.ofReal (⨆ s : subTimeInterval T tEnd,
      hatA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) s.1 z.1.1 z.1.2 z.2.1 z.2.2) ≤
      ENNReal.ofReal (2 * T * A * (1 + K_x + 2 * c_my) * (1 + ‖z.1.1‖)) := by
  refine ENNReal.ofReal_le_ofReal (ciSup_le fun s ↦ ?_)
  simp_rw [hatA_apply, phiMinor_apply]
  have hcont_fI : Continuous (fun w : TimeInterval T × U ↦
      f.fI w.1 (T₀ z.1 w.1) (m w.1) (y w.1) w.2) :=
    f.continuous_fI.comp (continuous_fst.prodMk
      (((T₀ z.1).continuous.comp continuous_fst).prodMk
        ((m.continuous.comp continuous_fst).prodMk
          ((y.continuous.comp continuous_fst).prodMk continuous_snd))))
  have hb_fI : ∀ w : TimeInterval T × U,
      ‖f.fI w.1 (T₀ z.1 w.1) (m w.1) (y w.1) w.2‖ ≤
        A * (1 + K_x + 2 * c_my) * (1 + ‖z.1.1‖) := by
    intro w
    have hsub := hf.1 w.1 (T₀ z.1 w.1) (m w.1) (y w.1) w.2 (Classical.arbitrary V)
    have hnn2 : 0 ≤ ‖f.fII w.1 (T₀ z.1 w.1) (m w.1) (y w.1) (Classical.arbitrary V)‖ :=
      norm_nonneg _
    have hx1 := hxK z.1 w.1
    have hm1 := hmc w.1
    have hy1 := hyc w.1
    have hnz : 0 ≤ ‖z.1.1‖ := norm_nonneg z.1.1
    have hc2 : 0 ≤ 2 * c_my := by
      have := (momentNorm_nonneg p (m w.1)).trans hm1; linarith
    have harg : 1 + ‖T₀ z.1 w.1‖ + momentNorm p (m w.1) + ‖y w.1‖ ≤
        (1 + K_x + 2 * c_my) * (1 + ‖z.1.1‖) := by
      calc 1 + ‖T₀ z.1 w.1‖ + momentNorm p (m w.1) + ‖y w.1‖
          ≤ 1 + K_x * (1 + ‖z.1.1‖) + c_my + c_my := by linarith
        _ ≤ 1 + K_x * (1 + ‖z.1.1‖) + 2 * c_my + (1 + 2 * c_my) * ‖z.1.1‖ := by
            linarith [mul_nonneg (show 0 ≤ 1 + 2 * c_my by linarith) hnz]
        _ = (1 + K_x + 2 * c_my) * (1 + ‖z.1.1‖) := by ring
    calc ‖f.fI w.1 (T₀ z.1 w.1) (m w.1) (y w.1) w.2‖
        ≤ ‖f.fI w.1 (T₀ z.1 w.1) (m w.1) (y w.1) w.2‖ +
            ‖f.fII w.1 (T₀ z.1 w.1) (m w.1) (y w.1) (Classical.arbitrary V)‖ :=
          le_add_of_nonneg_right hnn2
      _ ≤ A * (1 + ‖T₀ z.1 w.1‖ + momentNorm p (m w.1) + ‖y w.1‖) := hsub
      _ ≤ A * ((1 + K_x + 2 * c_my) * (1 + ‖z.1.1‖)) := mul_le_mul_of_nonneg_left harg hA
      _ = A * (1 + K_x + 2 * c_my) * (1 + ‖z.1.1‖) := by ring
  let B_fI : ℝ := A * (1 + K_x + 2 * c_my) * (1 + ‖z.1.1‖)
  have hB_nn : 0 ≤ B_fI := (norm_nonneg _).trans (hb_fI (s.1, Classical.arbitrary U))
  let S_s : Set (TimeInterval T × U) := {q : TimeInterval T × U | q.1.1 ≤ s.1.1}
  let g_fI : TimeInterval T × U → StateSpace d :=
    fun q ↦ f.fI q.1 (T₀ z.1 q.1) (m q.1) (y q.1) q.2
  have hi1 : ‖∫ q in S_s, g_fI q
      ∂((z.1.2 : FiniteMeasure (TimeInterval T × U)) : Measure (TimeInterval T × U))‖ ≤
      T * B_fI := by
    have h := norm_setIntegral_relaxedControl_le hT.le z.1.2 s.1 hcont_fI continuous_const hb_fI
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right s.1.2.2 hB_nn)
  have hi2 : ‖∫ q in S_s, g_fI q
      ∂((z.2.2 : FiniteMeasure (TimeInterval T × U)) : Measure (TimeInterval T × U))‖ ≤
      T * B_fI := by
    have h := norm_setIntegral_relaxedControl_le hT.le z.2.2 s.1 hcont_fI continuous_const hb_fI
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right s.1.2.2 hB_nn)
  have hnorm : ‖(∫ q in S_s, g_fI q
        ∂((z.1.2 : FiniteMeasure (TimeInterval T × U)) : Measure (TimeInterval T × U))) -
      (∫ q in S_s, g_fI q
        ∂((z.2.2 : FiniteMeasure (TimeInterval T × U)) : Measure (TimeInterval T × U)))‖ ≤
      2 * T * A * (1 + K_x + 2 * c_my) * (1 + ‖z.1.1‖) := by
    have hsub := norm_sub_le
      (∫ q in S_s, g_fI q
        ∂((z.1.2 : FiniteMeasure (TimeInterval T × U)) : Measure (TimeInterval T × U)))
      (∫ q in S_s, g_fI q
        ∂((z.2.2 : FiniteMeasure (TimeInterval T × U)) : Measure (TimeInterval T × U)))
    exact hsub.trans ((add_le_add hi1 hi2).trans_eq (by dsimp only [B_fI]; ring))
  exact hnorm

private lemma barAMinor_sup_le_linear {T A : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {d d' : ℕ} {U V : Type*}
    [MetricSpace U] [MeasurableSpace U]
    [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    [Nonempty U] [Nonempty V]
    (hT : 0 < T) (hA : 0 ≤ A)
    (f : MinorDynamics T p d d' U V) (hf : IsSLLL0 A f)
    (m : C(TimeInterval T, WassSpace p d)) (y : CurveSpace T d')
    {T₀ : StateSpace d × RelaxedControl T U → CurveSpace T d}
    {c_my K_x : ℝ} (hmc : ∀ r : TimeInterval T, momentNorm p (m r) ≤ c_my)
    (hyc : ∀ r : TimeInterval T, ‖y r‖ ≤ c_my)
    (hxK : ∀ (q : StateSpace d × RelaxedControl T U) (r : TimeInterval T),
      ‖T₀ q r‖ ≤ K_x * (1 + ‖q.1‖))
    (ζ ζ' : RelaxedControl T V) (tEnd : TimeInterval T)
    (q : StateSpace d × RelaxedControl T U) :
    ENNReal.ofReal (⨆ s : subTimeInterval T tEnd,
      barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ ζ' s.1 q.1 q.2) ≤
      ENNReal.ofReal (2 * T * A * (1 + K_x + 2 * c_my) * (1 + ‖q.1‖)) := by
  refine ENNReal.ofReal_le_ofReal (ciSup_le fun s ↦ ?_)
  rw [barAMinor_apply]
  have hcont_fII : Continuous (fun w : TimeInterval T × V ↦
      f.fII w.1 (T₀ q w.1) (m w.1) (y w.1) w.2) :=
    f.continuous_fII.comp (continuous_fst.prodMk
      (((T₀ q).continuous.comp continuous_fst).prodMk
        ((m.continuous.comp continuous_fst).prodMk
          ((y.continuous.comp continuous_fst).prodMk continuous_snd))))
  have hb_fII : ∀ w : TimeInterval T × V,
      ‖f.fII w.1 (T₀ q w.1) (m w.1) (y w.1) w.2‖ ≤
        A * (1 + K_x + 2 * c_my) * (1 + ‖q.1‖) := by
    intro w
    have hsub := hf.1 w.1 (T₀ q w.1) (m w.1) (y w.1) (Classical.arbitrary U) w.2
    have hnn1 : 0 ≤ ‖f.fI w.1 (T₀ q w.1) (m w.1) (y w.1) (Classical.arbitrary U)‖ :=
      norm_nonneg _
    have hx1 := hxK q w.1
    have hm1 := hmc w.1
    have hy1 := hyc w.1
    have hnz : 0 ≤ ‖q.1‖ := norm_nonneg q.1
    have hc2 : 0 ≤ 2 * c_my := by
      have := (momentNorm_nonneg p (m w.1)).trans hm1; linarith
    have harg : 1 + ‖T₀ q w.1‖ + momentNorm p (m w.1) + ‖y w.1‖ ≤
        (1 + K_x + 2 * c_my) * (1 + ‖q.1‖) := by
      calc 1 + ‖T₀ q w.1‖ + momentNorm p (m w.1) + ‖y w.1‖
          ≤ 1 + K_x * (1 + ‖q.1‖) + c_my + c_my := by linarith
        _ ≤ 1 + K_x * (1 + ‖q.1‖) + 2 * c_my + (1 + 2 * c_my) * ‖q.1‖ := by
            linarith [mul_nonneg (show 0 ≤ 1 + 2 * c_my by linarith) hnz]
        _ = (1 + K_x + 2 * c_my) * (1 + ‖q.1‖) := by ring
    calc ‖f.fII w.1 (T₀ q w.1) (m w.1) (y w.1) w.2‖
        ≤ ‖f.fI w.1 (T₀ q w.1) (m w.1) (y w.1) (Classical.arbitrary U)‖ +
            ‖f.fII w.1 (T₀ q w.1) (m w.1) (y w.1) w.2‖ := le_add_of_nonneg_left hnn1
      _ ≤ A * (1 + ‖T₀ q w.1‖ + momentNorm p (m w.1) + ‖y w.1‖) := hsub
      _ ≤ A * ((1 + K_x + 2 * c_my) * (1 + ‖q.1‖)) := mul_le_mul_of_nonneg_left harg hA
      _ = A * (1 + K_x + 2 * c_my) * (1 + ‖q.1‖) := by ring
  let B_fII : ℝ := A * (1 + K_x + 2 * c_my) * (1 + ‖q.1‖)
  have hB_nn : 0 ≤ B_fII := (norm_nonneg _).trans (hb_fII (s.1, Classical.arbitrary V))
  let S_s : Set (TimeInterval T × V) := {w : TimeInterval T × V | w.1.1 ≤ s.1.1}
  let g_fII : TimeInterval T × V → StateSpace d :=
    fun w ↦ f.fII w.1 (T₀ q w.1) (m w.1) (y w.1) w.2
  have hi1 : ‖∫ w in S_s, g_fII w
      ∂((ζ : FiniteMeasure (TimeInterval T × V)) : Measure (TimeInterval T × V))‖ ≤
      T * B_fII := by
    have h := norm_setIntegral_relaxedControl_le hT.le ζ s.1 hcont_fII continuous_const hb_fII
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right s.1.2.2 hB_nn)
  have hi2 : ‖∫ w in S_s, g_fII w
      ∂((ζ' : FiniteMeasure (TimeInterval T × V)) : Measure (TimeInterval T × V))‖ ≤
      T * B_fII := by
    have h := norm_setIntegral_relaxedControl_le hT.le ζ' s.1 hcont_fII continuous_const hb_fII
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right s.1.2.2 hB_nn)
  have hnorm : ‖(∫ w in S_s, g_fII w
        ∂((ζ : FiniteMeasure (TimeInterval T × V)) : Measure (TimeInterval T × V))) -
      (∫ w in S_s, g_fII w
        ∂((ζ' : FiniteMeasure (TimeInterval T × V)) : Measure (TimeInterval T × V)))‖ ≤
      2 * T * A * (1 + K_x + 2 * c_my) * (1 + ‖q.1‖) := by
    have hsub := norm_sub_le
      (∫ w in S_s, g_fII w
        ∂((ζ : FiniteMeasure (TimeInterval T × V)) : Measure (TimeInterval T × V)))
      (∫ w in S_s, g_fII w
        ∂((ζ' : FiniteMeasure (TimeInterval T × V)) : Measure (TimeInterval T × V)))
    exact hsub.trans ((add_le_add hi1 hi2).trans_eq (by dsimp only [B_fII]; ring))
  exact hnorm

private lemma eLpNorm_sup_hatA_sub_le {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {d d' : ℕ} {U V : Type*}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace V]
    (hT : 0 < T) (f : MinorDynamics T p d d' U V)
    (m : C(TimeInterval T, WassSpace p d)) (y : CurveSpace T d')
    {T₀ : StateSpace d × RelaxedControl T U → CurveSpace T d} (hT₀_meas : Measurable T₀)
    (π : Measure ((StateSpace d × RelaxedControl T U) × (StateSpace d × RelaxedControl T U)))
    {K_B : ℝ}
    (hfin_KB : eLpNorm (fun z : (StateSpace d × RelaxedControl T U) ×
        (StateSpace d × RelaxedControl T U) ↦
      ENNReal.ofReal (K_B * (1 + ‖z.1.1‖))) p π ≠ ∞)
    {t tEnd : TimeInterval T} (ht_end : t.1 ≤ tEnd.1)
    (hhat_dom_end : ∀ z : (StateSpace d × RelaxedControl T U) × (StateSpace d × RelaxedControl T U),
      ENNReal.ofReal (⨆ s : subTimeInterval T tEnd,
        hatA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) s.1 z.1.1 z.1.2 z.2.1 z.2.2) ≤
        ENNReal.ofReal (K_B * (1 + ‖z.1.1‖))) :
    (eLpNorm (fun z : (StateSpace d × RelaxedControl T U) × (StateSpace d × RelaxedControl T U) ↦
        ENNReal.ofReal (⨆ s : subTimeInterval T t,
          hatA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) s.1 z.1.1 z.1.2 z.2.1 z.2.2)) p π).toReal ≤
      (eLpNorm (fun z : (StateSpace d × RelaxedControl T U) × (StateSpace d × RelaxedControl T U) ↦
        ENNReal.ofReal (⨆ s : subTimeInterval T tEnd,
          hatA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) s.1 z.1.1 z.1.2 z.2.1 z.2.2)) p π).toReal := by
  let Ω := (StateSpace d × RelaxedControl T U) × (StateSpace d × RelaxedControl T U)
  have hae_t : AEStronglyMeasurable (fun z : Ω ↦ ENNReal.ofReal (⨆ s : subTimeInterval T t,
      hatA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) s.1 z.1.1 z.1.2 z.2.1 z.2.2)) π := by
    have hrew_t : (fun z : Ω ↦ ENNReal.ofReal (⨆ s : subTimeInterval T t,
        hatA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) s.1 z.1.1 z.1.2 z.2.1 z.2.2)) =
        fun z ↦ ENNReal.ofReal (⨆ s : subTimeInterval T t,
          hatA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) s.1 z.1.1 z.1.2 z.1.1 z.2.2) := by
      funext z; congr 1; exact iSup_congr fun s ↦ by simp only [hatA_apply]
    rw [hrew_t]
    exact aestronglyMeasurable_sup_hatA_on (π := π) hT f m y hT₀_meas
      (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
      (measurable_snd.comp measurable_snd) t
  have hae_end : AEStronglyMeasurable (fun z : Ω ↦ ENNReal.ofReal (⨆ s : subTimeInterval T tEnd,
      hatA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) s.1 z.1.1 z.1.2 z.2.1 z.2.2)) π := by
    have hrew_e : (fun z : Ω ↦ ENNReal.ofReal (⨆ s : subTimeInterval T tEnd,
        hatA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) s.1 z.1.1 z.1.2 z.2.1 z.2.2)) =
        fun z ↦ ENNReal.ofReal (⨆ s : subTimeInterval T tEnd,
          hatA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) s.1 z.1.1 z.1.2 z.1.1 z.2.2) := by
      funext z; congr 1; exact iSup_congr fun s ↦ by simp only [hatA_apply]
    rw [hrew_e]
    exact aestronglyMeasurable_sup_hatA_on (π := π) hT f m y hT₀_meas
      (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
      (measurable_snd.comp measurable_snd) tEnd
  have hfin_end : eLpNorm (fun z : Ω ↦ ENNReal.ofReal (⨆ s : subTimeInterval T tEnd,
      hatA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) s.1 z.1.1 z.1.2 z.2.1 z.2.2)) p π ≠ ∞ :=
    ne_top_of_le_ne_top hfin_KB (eLpNorm_mono_eNorm hae_end fun z ↦ by
      simpa only [eNorm_eq_self] using hhat_dom_end z)
  refine ENNReal.toReal_mono hfin_end (eLpNorm_mono_eNorm hae_t fun z ↦ ?_)
  rw [eNorm_eq_self]
  refine ENNReal.ofReal_le_ofReal (ciSup_le fun s ↦ ?_)
  have hcont_r : Continuous (fun r : TimeInterval T ↦
      hatA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) r z.1.1 z.1.2 z.2.1 z.2.2) := by
    simp_rw [hatA_apply, phiMinor_apply]
    exact continuous_norm_setIntegral_sub hT z.1.2 z.2.2
      (f.continuous_fI.comp (continuous_fst.prodMk
        (((T₀ z.1).continuous.comp continuous_fst).prodMk
          ((m.continuous.comp continuous_fst).prodMk
            ((y.continuous.comp continuous_fst).prodMk continuous_snd)))))
  exact le_ciSup_of_le (isCompact_range (hcont_r.comp continuous_subtype_val)).bddAbove
    ⟨s.1, s.2.trans ht_end⟩ le_rfl

private lemma eLpNorm_sup_barAMinor_sub_le {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {d d' : ℕ} {U V : Type*}
    [MetricSpace U] [MeasurableSpace U]
    [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    (hT : 0 < T) (f : MinorDynamics T p d d' U V)
    (m : C(TimeInterval T, WassSpace p d)) (y : CurveSpace T d')
    {T₀ : StateSpace d × RelaxedControl T U → CurveSpace T d} (hT₀_meas : Measurable T₀)
    (ζ ζ' : RelaxedControl T V)
    (π : Measure ((StateSpace d × RelaxedControl T U) × (StateSpace d × RelaxedControl T U)))
    {K_B : ℝ}
    (hfin_KB : eLpNorm (fun z : (StateSpace d × RelaxedControl T U) ×
        (StateSpace d × RelaxedControl T U) ↦
      ENNReal.ofReal (K_B * (1 + ‖z.1.1‖))) p π ≠ ∞)
    {t tEnd : TimeInterval T} (ht_end : t.1 ≤ tEnd.1)
    (hG_dom : ∀ q : StateSpace d × RelaxedControl T U,
      ENNReal.ofReal (⨆ s : subTimeInterval T tEnd,
        barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ ζ' s.1 q.1 q.2) ≤
        ENNReal.ofReal (K_B * (1 + ‖q.1‖))) :
    (eLpNorm (fun z : (StateSpace d × RelaxedControl T U) × (StateSpace d × RelaxedControl T U) ↦
        ENNReal.ofReal (⨆ s : subTimeInterval T t,
          barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ ζ' s.1 z.1.1 z.1.2)) p π).toReal ≤
      (eLpNorm (fun z : (StateSpace d × RelaxedControl T U) × (StateSpace d × RelaxedControl T U) ↦
        ENNReal.ofReal (⨆ s : subTimeInterval T tEnd,
          barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ ζ' s.1 z.1.1 z.1.2)) p π).toReal := by
  let Ω := (StateSpace d × RelaxedControl T U) × (StateSpace d × RelaxedControl T U)
  have hae_t := aestronglyMeasurable_sup_barAMinor_on (π := π) hT f m y hT₀_meas
    (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) ζ ζ' t
  have hae_end := aestronglyMeasurable_sup_barAMinor_on (π := π) hT f m y hT₀_meas
    (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) ζ ζ' tEnd
  have hfin_end : eLpNorm (fun z : Ω ↦ ENNReal.ofReal (⨆ s : subTimeInterval T tEnd,
      barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ ζ' s.1 z.1.1 z.1.2)) p π ≠ ∞ :=
    ne_top_of_le_ne_top hfin_KB (eLpNorm_mono_eNorm hae_end fun z ↦ by
      simpa only [eNorm_eq_self] using hG_dom z.1)
  refine ENNReal.toReal_mono hfin_end (eLpNorm_mono_eNorm hae_t fun z ↦ ?_)
  rw [eNorm_eq_self]
  refine ENNReal.ofReal_le_ofReal (ciSup_le fun s ↦ ?_)
  have hcont_r : Continuous (fun r : TimeInterval T ↦
      barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ ζ' r z.1.1 z.1.2) := by
    simp_rw [barAMinor_apply]
    exact continuous_norm_setIntegral_sub hT ζ ζ'
      (f.continuous_fII.comp (continuous_fst.prodMk
        (((T₀ z.1).continuous.comp continuous_fst).prodMk
          ((m.continuous.comp continuous_fst).prodMk
            ((y.continuous.comp continuous_fst).prodMk continuous_snd)))))
  exact le_ciSup_of_le (isCompact_range (hcont_r.comp continuous_subtype_val)).bddAbove
    ⟨s.1, s.2.trans ht_end⟩ le_rfl

/-- Theorem 4.3: let `1 ≤ p < ∞`, `T > 0`, `A ≥ 0`, and let
`(m^k, y^k)` be motions for `(f^k, g^k, m_0^k, y_0^k, α^k, ζ^k)` converging to `(m, y)`'s data
`(f, g, m_0, y_0, α, ζ)` in the sense that `dist_c(f^k, f) → 0`, `dist_c(g^k, g) → 0` for some
`c > growthBound ‖y₀‖ (momentNorm p m₀) A T`, `W_p(m_0^k, m_0) → 0`, `‖y_0^k - y_0‖ → 0`,
`α^k → α` narrowly, and `ζ^k → ζ` narrowly. Then
`sup_{t ∈ [0, T]} (W_p(m^k(t), m(t)) + ‖y^k(t) - y(t)‖) → 0` as `k → ∞`. -/
theorem tendsto_motion_of_tendsto_data {T A : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp0 : p ≠ 0) (hp : p ≠ ∞) {d d' : ℕ} {U V : Type*}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    (hT : 0 < T) (hA : 0 ≤ A)
    {f : MinorDynamics T p d d' U V} {g : MajorDynamics T p d d' V}
    (hf : IsSLLL0 A f) (hg : IsSLLL0Major A g)
    {fs : ℕ → MinorDynamics T p d d' U V} {gs : ℕ → MajorDynamics T p d d' V}
    (hfs : ∀ k : ℕ, IsSLLL0 A (fs k)) (hgs : ∀ k : ℕ, IsSLLL0Major A (gs k))
    {m₀ : WassSpace p d} {y₀ : StateSpace d'}
    {α : MinorControlDist T p d U m₀} {ζ : RelaxedControl T V}
    {m₀s : ℕ → WassSpace p d} {y₀s : ℕ → StateSpace d'}
    {αs : ∀ k : ℕ, MinorControlDist T p d U (m₀s k)} {ζs : ℕ → RelaxedControl T V}
    {m : C(TimeInterval T, WassSpace p d)} {y : CurveSpace T d'}
    {ms : ℕ → C(TimeInterval T, WassSpace p d)} {ys : ℕ → CurveSpace T d'}
    (hmot : IsMotion f g m₀ y₀ α ζ m y)
    (hmots : ∀ k : ℕ, IsMotion (fs k) (gs k) (m₀s k) (y₀s k) (αs k) (ζs k) (ms k) (ys k))
    {c : ℝ} (hc : growthBound ‖y₀‖ (momentNorm p m₀) A T < c)
    (hf_lim : Tendsto (fun k : ℕ ↦ edistMinor c f (fs k)) atTop (𝓝 0))
    (hg_lim : Tendsto (fun k : ℕ ↦ edistMajor c g (gs k)) atTop (𝓝 0))
    (hm₀_lim : Tendsto m₀s atTop (𝓝 m₀))
    (hy₀_lim : Tendsto y₀s atTop (𝓝 y₀))
    (hα_lim : Tendsto (fun k : ℕ ↦
        (αs k : ProbabilityMeasure (StateSpace d × RelaxedControl T U)))
      atTop (𝓝 (α : ProbabilityMeasure (StateSpace d × RelaxedControl T U))))
    (hζ_lim : Tendsto (fun k : ℕ ↦ (ζs k : FiniteMeasure (TimeInterval T × V)))
      atTop (𝓝 (ζ : FiniteMeasure (TimeInterval T × V)))) :
    Tendsto (fun k : ℕ ↦
        ⨆ t : TimeInterval T, dist (ms k t) (m t) + ‖ys k t - y t‖)
      atTop (𝓝 0) := by
  have : Nonempty (TimeInterval T) := ⟨⟨0, ⟨le_rfl, hT.le⟩⟩⟩
  let tEnd : TimeInterval T := ⟨T, ⟨hT.le, le_rfl⟩⟩
  -- Unpack trajectories for `(m, y)` and `(ms k, ys k)`
  obtain ⟨χ, hmaj, hm_eval, T₀, hT₀_meas, hT₀_traj, hχ_eq⟩ := hmot
  have hm_map : ∀ r : TimeInterval T,
      ((m r : ProbabilityMeasure (StateSpace d)) : Measure _) =
        (α.val.toMeasure.map fun q ↦ T₀ q r) := fun r ↦ by
    rw [hm_eval r, hχ_eq, Measure.map_map (continuous_evalAt r).measurable hT₀_meas]
    rfl
  choose χs hmajs hms_eval T₀s hT₀s_meas hT₀s_traj hχs_eq using hmots
  have hms_map : ∀ (k : ℕ) (r : TimeInterval T),
      ((ms k r : ProbabilityMeasure (StateSpace d)) : Measure _) =
        ((αs k).val.toMeasure.map fun q ↦ T₀s k q r) := fun k r ↦ by
    rw [hms_eval k r, hχs_eq k, Measure.map_map (continuous_evalAt r).measurable (hT₀s_meas k)]
    rfl
  -- Choose optimal `L^p` couplings between `α` and `αs k`
  let Ω := (StateSpace d × RelaxedControl T U) × (StateSpace d × RelaxedControl T U)
  have hopt_ex : ∀ k : ℕ, ∃ π : Measure Ω,
      TauCeti.IsOptimalCoupling (fun z : Ω ↦ edist z.1 z.2 ^ p.toReal) π
        α.val.toMeasure (αs k).val.toMeasure := fun k ↦
    TauCeti.exists_isOptimalCoupling_edist_rpow α.val.toMeasure (αs k).val.toMeasure p.toReal
  choose πs hπs_opt using hopt_ex
  have hπs_coup : ∀ k : ℕ,
      TauCeti.IsCoupling (πs k) α.val.toMeasure (αs k).val.toMeasure := fun k ↦
    ((TauCeti.isOptimalCoupling_edist_rpow_iff continuous_edist.measurable hp0 hp).mp
      (hπs_opt k)).1
  have hπs_cost : ∀ k : ℕ,
      (eLpNorm (fun z : Ω ↦ edist z.1 z.2) p (πs k)).toReal =
        dist (α.toWasserstein hp0 hp) ((αs k).toWasserstein hp0 hp) := by
    intro k
    have h1 := ((TauCeti.isOptimalCoupling_edist_rpow_iff continuous_edist.measurable hp0 hp).mp
      (hπs_opt k)).2
    rw [h1, TauCeti.WassersteinSpace.dist_def, MinorControlDist.coe_toWasserstein,
      MinorControlDist.coe_toWasserstein]
    rfl
  -- Lemma 6.4 gives `W_p(α, αs k) → 0`
  have hWα_lim : Tendsto (fun k : ℕ ↦
      (eLpNorm (fun z : Ω ↦ edist z.1 z.2) p (πs k)).toReal) atTop (𝓝 0) := by
    simp_rw [hπs_cost, dist_comm (α.toWasserstein hp0 hp)]
    exact tendsto_iff_dist_tendsto_zero.mp
      (tendsto_wasserstein_of_tendsto_narrow_minorControlDist hp0 hp hm₀_lim hα_lim)
  -- Eventually `growthBound ‖y₀s k‖ (momentNorm p (m₀s k)) A T ≤ c` and distances are finite
  have hgb_cont : Continuous (fun k_arg : ℝ × ℝ ↦
      (1 + k_arg.1 + k_arg.2) * Real.exp (3 * A * T)) :=
    ((continuous_const.add continuous_fst).add continuous_snd).mul continuous_const
  have hm₀_mom_lim : Tendsto (fun k ↦ momentNorm p (m₀s k)) atTop (𝓝 (momentNorm p m₀)) := by
    simp_rw [momentNorm_eq_dist_dirac]
    exact (continuous_const.dist continuous_id).continuousAt.tendsto.comp hm₀_lim
  have hy₀_norm_lim : Tendsto (fun k ↦ ‖y₀s k‖) atTop (𝓝 ‖y₀‖) :=
    continuous_norm.continuousAt.tendsto.comp hy₀_lim
  have hgb_lim : Tendsto (fun k ↦ growthBound ‖y₀s k‖ (momentNorm p (m₀s k)) A T)
      atTop (𝓝 (growthBound ‖y₀‖ (momentNorm p m₀) A T)) := by
    have hgb_eq : ∀ ynorm mnorm : ℝ, growthBound ynorm mnorm A T =
        (1 + ynorm + mnorm) * Real.exp (3 * A * T) := fun ynorm mnorm ↦ by
      change (1 + ynorm + mnorm) * Real.exp (3 * A * T) = _; rfl
    simp_rw [hgb_eq]
    exact hgb_cont.continuousAt.tendsto.comp (hy₀_norm_lim.prodMk_nhds hm₀_mom_lim)
  have hev_c : ∀ᶠ k : ℕ in atTop, growthBound ‖y₀s k‖ (momentNorm p (m₀s k)) A T ≤ c :=
    (hgb_lim.eventually (gt_mem_nhds hc)).mono fun _ h ↦ h.le
  have hev_df : ∀ᶠ k : ℕ in atTop, edistMinor c f (fs k) ≠ ∞ :=
    (hf_lim.eventually (gt_mem_nhds (ENNReal.zero_lt_top))).mono fun _ h ↦ h.ne
  have hev_dg : ∀ᶠ k : ℕ in atTop, edistMajor c g (gs k) ≠ ∞ :=
    (hg_lim.eventually (gt_mem_nhds (ENNReal.zero_lt_top))).mono fun _ h ↦ h.ne
  -- Convergence of each of the 5 RHS terms in Lemma 6.1 evaluated at `tEnd`
  have hterm0_lim : Tendsto (fun k : ℕ ↦
      (eLpNorm (fun z : Ω ↦ ‖z.1.1 - z.2.1‖ₑ) p (πs k)).toReal + ‖y₀ - y₀s k‖)
      atTop (𝓝 0) := by
    have hx_lim : Tendsto (fun k : ℕ ↦
        (eLpNorm (fun z : Ω ↦ ‖z.1.1 - z.2.1‖ₑ) p (πs k)).toReal) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦ ?_) hWα_lim
      have hfin : eLpNorm (fun z : Ω ↦ edist z.1 z.2) p (πs k) ≠ ∞ := by
        have h1 := ((TauCeti.isOptimalCoupling_edist_rpow_iff
          continuous_edist.measurable hp0 hp).mp (hπs_opt k)).2
        rw [h1]
        exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
          continuous_edist.measurable (α.hasFiniteMoment hp0 hp)).mp
          ((αs k).hasFiniteMoment hp0 hp)
      refine ENNReal.toReal_mono hfin (eLpNorm_mono_eNorm (by fun_prop) fun z ↦ ?_)
      rw [eNorm_eq_self, Prod.edist_eq, edist_dist, dist_eq_norm, ofReal_norm]
      exact le_max_left _ _
    have hy_lim : Tendsto (fun k : ℕ ↦ ‖y₀ - y₀s k‖) atTop (𝓝 0) := by
      simp_rw [← dist_eq_norm, dist_comm y₀]
      exact tendsto_iff_dist_tendsto_zero.mp hy₀_lim
    simpa using hx_lim.add hy_lim
  have hterm1_lim : Tendsto (fun k : ℕ ↦
      (edistMinor c f (fs k)).toReal + (edistMajor c g (gs k)).toReal) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (edistMinor c f (fs k)).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hf_lim
    have h2 : Tendsto (fun k : ℕ ↦ (edistMajor c g (gs k)).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hg_lim
    simpa using h1.add h2
  have hterm2_lim : Tendsto (fun k : ℕ ↦
      (eLpNorm (fun z : Ω ↦ ENNReal.ofReal (⨆ s : subTimeInterval T tEnd,
        hatA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) s.1 z.1.1 z.1.2 z.2.1 z.2.2)) p (πs k)).toReal)
      atTop (𝓝 0) :=
    tendsto_integral_minor_coupling hp0 hp hT hA hf hT₀_meas hT₀_traj hπs_coup hWα_lim tEnd
  have hterm3_lim : Tendsto (fun k : ℕ ↦
      ⨆ s : subTimeInterval T tEnd, ‖tildeA g m y ζ (ζs k) s.1‖) atTop (𝓝 0) := by
    have hmaj := tendsto_setIntegral_major_narrow hT (continuous_psiMajor g m y) hζ_lim
    refine squeeze_zero (fun k ↦ le_ciSup_of_le
      (isCompact_range (by
        simp_rw [tildeA_apply]
        exact (continuous_norm_setIntegral_sub hT ζ (ζs k)
          (continuous_psiMajor g m y)).comp continuous_subtype_val)).bddAbove
      ⟨tEnd, le_rfl⟩ (norm_nonneg _)) (fun k ↦ ?_) hmaj
    refine ciSup_le fun s ↦ ?_
    rw [tildeA_apply, norm_sub_rev]
    exact le_ciSup (isCompact_range
      (continuous_norm_setIntegral_sub hT (ζs k) ζ (continuous_psiMajor g m y))).bddAbove s.1
  -- Shared linear moment domination for `hatA` and `barAMinor`
  have hT₀_cont : Continuous T₀ := continuous_minorTraj_family hT hf hT₀_traj
  obtain ⟨z_arb⟩ := nonempty_of_isProbabilityMeasure (μ := α.val.toMeasure)
  have : Nonempty U := nonempty_of_relaxedControl hT z_arb.2
  have : Nonempty V := nonempty_of_relaxedControl hT ζ
  have hcont_m : Continuous (fun r : TimeInterval T ↦ momentNorm p (m r)) := by
    simp_rw [momentNorm_eq_dist_dirac]; exact continuous_const.dist m.continuous
  have hcont_y : Continuous (fun r : TimeInterval T ↦ ‖y r‖) := continuous_norm.comp y.continuous
  obtain ⟨cm, -, hcm⟩ := isCompact_univ.exists_isMaxOn ⟨tEnd, Set.mem_univ _⟩
    hcont_m.continuousOn
  obtain ⟨cy, -, hcy⟩ := isCompact_univ.exists_isMaxOn ⟨tEnd, Set.mem_univ _⟩
    hcont_y.continuousOn
  let c_my : ℝ := max (momentNorm p (m cm)) ‖y cy‖
  have hcmy_nn : 0 ≤ c_my := le_trans (momentNorm_nonneg p _) (le_max_left _ _)
  have hmc : ∀ r : TimeInterval T, momentNorm p (m r) ≤ c_my := fun r ↦
    (isMaxOn_iff.mp hcm r (Set.mem_univ r)).trans (le_max_left _ _)
  have hyc : ∀ r : TimeInterval T, ‖y r‖ ≤ c_my := fun r ↦
    (isMaxOn_iff.mp hcy r (Set.mem_univ r)).trans (le_max_right _ _)
  let K_x : ℝ := (1 + A * (1 + 2 * c_my) * T) * Real.exp (A * T)
  let K_B : ℝ := 2 * T * A * (1 + K_x + 2 * c_my)
  have hKB_nn : 0 ≤ K_B := by positivity
  have hxK : ∀ (q : StateSpace d × RelaxedControl T U) (r : TimeInterval T),
      ‖T₀ q r‖ ≤ K_x * (1 + ‖q.1‖) := by
    intro q r
    have hx_le := norm_isMinorTraj_le hT hA hcmy_nn hf hmc hyc (hT₀_traj q) r
    have h1 : ‖q.1‖ + A * (1 + 2 * c_my) * T ≤
        (1 + A * (1 + 2 * c_my) * T) * (1 + ‖q.1‖) := by
      have hnz : 0 ≤ ‖q.1‖ := norm_nonneg q.1
      have hAT : 0 ≤ A * (1 + 2 * c_my) * T := by positivity
      calc ‖q.1‖ + A * (1 + 2 * c_my) * T
          ≤ 1 + ‖q.1‖ + A * (1 + 2 * c_my) * T +
              A * (1 + 2 * c_my) * T * ‖q.1‖ := by
            linarith [mul_nonneg hAT hnz]
        _ = (1 + A * (1 + 2 * c_my) * T) * (1 + ‖q.1‖) := by ring
    calc ‖T₀ q r‖
        ≤ (‖q.1‖ + A * (1 + 2 * c_my) * T) * Real.exp (A * T) := hx_le
      _ ≤ ((1 + A * (1 + 2 * c_my) * T) * (1 + ‖q.1‖)) * Real.exp (A * T) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = K_x * (1 + ‖q.1‖) := by dsimp only [K_x]; ring
  let Q := StateSpace d × RelaxedControl T U
  have hα_fst : α.val.toMeasure.map Prod.fst =
      (m₀ : ProbabilityMeasure (StateSpace d)).toMeasure := by
    have h : (α.val.map Prod.fst).toMeasure =
        (m₀ : ProbabilityMeasure (StateSpace d)).toMeasure :=
      congrArg ProbabilityMeasure.toMeasure α.fst_eq
    rwa [ProbabilityMeasure.toMeasure_map] at h
  have hfin_1x_α : eLpNorm (fun q : Q ↦ ENNReal.ofReal (1 + ‖q.1‖)) p α.val.toMeasure ≠ ∞ := by
    have htri := @eLpNorm_add_le _ ℝ≥0∞ _ _ _ p α.val.toMeasure
      (fun _ : Q ↦ (1 : ℝ≥0∞)) (fun q : Q ↦ ‖q.1‖ₑ) _ Fact.out
    have hn_x : eLpNorm (fun q : Q ↦ ‖q.1‖ₑ) p α.val.toMeasure =
        ENNReal.ofReal (momentNorm p m₀) := by
      have heq := eLpNorm_map_measure (p := p) (μ := α.val.toMeasure)
        (g := fun x : StateSpace d ↦ ‖x‖ₑ) (f := Prod.fst)
        continuous_eNorm.aestronglyMeasurable measurable_fst.aemeasurable
      rw [hα_fst, eLpNorm_norm_eq_ofReal_momentNorm m₀] at heq
      exact heq.symm
    have hc1 : eLpNorm (fun _ : Q ↦ (1 : ℝ≥0∞)) p α.val.toMeasure = 1 := by
      rw [eLpNorm_const (1 : ℝ≥0∞) hp0 (IsProbabilityMeasure.ne_zero α.val.toMeasure),
        measure_univ, ENNReal.one_rpow, mul_one, eNorm_eq_self]
    have hle : eLpNorm (fun q : Q ↦ ENNReal.ofReal (1 + ‖q.1‖)) p α.val.toMeasure ≤
        1 + ENNReal.ofReal (momentNorm p m₀) := by
      calc eLpNorm (fun q : Q ↦ ENNReal.ofReal (1 + ‖q.1‖)) p α.val.toMeasure
          = eLpNorm (fun q : Q ↦ (1 : ℝ≥0∞) + ‖q.1‖ₑ) p α.val.toMeasure := by
            refine eLpNorm_congr_ae (ae_of_all _ fun q ↦ ?_)
            dsimp only
            rw [ENNReal.ofReal_add zero_le_one (norm_nonneg _), ENNReal.ofReal_one, ofReal_norm]
        _ ≤ eLpNorm (fun _ : Q ↦ (1 : ℝ≥0∞)) p α.val.toMeasure +
              eLpNorm (fun q : Q ↦ ‖q.1‖ₑ) p α.val.toMeasure := htri
        _ = 1 + ENNReal.ofReal (momentNorm p m₀) := by rw [hc1, hn_x]
    exact ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩) hle
  have hfin_KB_α : eLpNorm (fun q : Q ↦ ENNReal.ofReal (K_B * (1 + ‖q.1‖)))
      p α.val.toMeasure ≠ ∞ := by
    have hae : AEStronglyMeasurable (fun q : Q ↦ ENNReal.ofReal (1 + ‖q.1‖))
        α.val.toMeasure :=
      (ENNReal.measurable_ofReal.comp
        (measurable_const.add
          (continuous_norm.measurable.comp measurable_fst))).aestronglyMeasurable
    have hsc := eLpNorm_const_mul_enorm hp0 hp hKB_nn hae
    have heq_fn : (fun q : Q ↦ ENNReal.ofReal (K_B * (1 + ‖q.1‖))) =
        fun q : Q ↦ ENNReal.ofReal K_B * ENNReal.ofReal (1 + ‖q.1‖) := by
      funext q; exact ENNReal.ofReal_mul hKB_nn
    rw [heq_fn, hsc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_1x_α
  have hfin_KB_π : ∀ k : ℕ, eLpNorm (fun z : Ω ↦ ENNReal.ofReal (K_B * (1 + ‖z.1.1‖)))
      p (πs k) ≠ ∞ := by
    intro k
    have hae : AEStronglyMeasurable (fun q : Q ↦ ENNReal.ofReal (K_B * (1 + ‖q.1‖)))
        α.val.toMeasure :=
      (ENNReal.measurable_ofReal.comp
        (measurable_const.mul
          (measurable_const.add
            (continuous_norm.measurable.comp measurable_fst)))).aestronglyMeasurable
    have hfst_k : (πs k).map Prod.fst = α.val.toMeasure := (hπs_coup k).fst_eq
    have heq := eLpNorm_map_measure (p := p) (μ := πs k)
      (hfst_k ▸ hae) measurable_fst.aemeasurable
    rw [hfst_k] at heq
    change eLpNorm ((fun q : Q ↦ ENNReal.ofReal (K_B * (1 + ‖q.1‖))) ∘ Prod.fst) p (πs k) ≠ ∞
    rw [← heq]
    exact hfin_KB_α
  have hhat_dom_end : ∀ (k : ℕ) (z : Ω),
      ENNReal.ofReal (⨆ s : subTimeInterval T tEnd,
        hatA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) s.1 z.1.1 z.1.2 z.2.1 z.2.2) ≤
        ENNReal.ofReal (K_B * (1 + ‖z.1.1‖)) := fun _ z ↦
    hatA_sup_le_linear hT hA f hf m y hmc hyc hxK tEnd z
  have hG_dom : ∀ (k : ℕ) (q : Q),
      ENNReal.ofReal (⨆ s : subTimeInterval T tEnd,
        barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ (ζs k) s.1 q.1 q.2) ≤
        ENNReal.ofReal (K_B * (1 + ‖q.1‖)) := fun k q ↦
    barAMinor_sup_le_linear hT hA f hf m y hmc hyc hxK ζ (ζs k) tEnd q
  have hterm4_lim := tendsto_eLpNorm_sup_barAMinor hp0 hp hT hA f hf m y α hT₀_meas
    ζ hT₀_traj ζs hζ_lim (fun k ↦ (hπs_coup k).fst_eq) K_B hfin_KB_α tEnd hG_dom
  -- Combine all 5 terms with uniform constants `C₀, ..., C₄` from Lemma 6.1
  obtain ⟨C₀, C₁, C₂, C₃, C₄, hC0, hC1, hC2, hC3, hC4, hkey⟩ :=
    key_estimate_isMotion hp0 hp hT hA hf hg
      ⟨χ, hmaj, hm_eval, T₀, hT₀_meas, hT₀_traj, hχ_eq⟩ hc.le
  let t0 : ℕ → ℝ := fun k ↦
    (eLpNorm (fun z : Ω ↦ ‖z.1.1 - z.2.1‖ₑ) p (πs k)).toReal + ‖y₀ - y₀s k‖
  let t1 : ℕ → ℝ := fun k ↦
    (edistMinor c f (fs k)).toReal + (edistMajor c g (gs k)).toReal
  let t2 : ℕ → ℝ := fun k ↦
    (eLpNorm (fun z : Ω ↦ ENNReal.ofReal (⨆ s : subTimeInterval T tEnd,
      hatA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) s.1 z.1.1 z.1.2 z.2.1 z.2.2)) p (πs k)).toReal
  let t3 : ℕ → ℝ := fun k ↦ ⨆ s : subTimeInterval T tEnd, ‖tildeA g m y ζ (ζs k) s.1‖
  let t4 : ℕ → ℝ := fun k ↦
    (eLpNorm (fun z : Ω ↦ ENNReal.ofReal (⨆ s : subTimeInterval T tEnd,
      barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ (ζs k) s.1 z.1.1 z.1.2)) p (πs k)).toReal
  let B : ℕ → ℝ := fun k ↦
    C₀ * t0 k + C₁ * t1 k + C₂ * t2 k + C₃ * t3 k + C₄ * t4 k
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    have h0 : C₀ * 0 + C₁ * 0 + C₂ * 0 + C₃ * 0 + C₄ * 0 = 0 := by ring
    rw [← h0]
    exact ((((hterm0_lim.const_mul C₀).add (hterm1_lim.const_mul C₁)).add
      (hterm2_lim.const_mul C₂)).add (hterm3_lim.const_mul C₃)).add (hterm4_lim.const_mul C₄)
  have hbnd_k : ∀ k : ℕ, Continuous (fun t : TimeInterval T ↦
      dist (ms k t) (m t) + ‖ys k t - y t‖) :=
    fun k ↦ ((ms k).continuous.dist m.continuous).add
      (continuous_norm.comp ((ys k).continuous.sub y.continuous))
  refine squeeze_zero' (Filter.Eventually.of_forall fun k ↦ le_ciSup_of_le
    (isCompact_range (hbnd_k k)).bddAbove tEnd (add_nonneg dist_nonneg (norm_nonneg _))) ?_ hB_lim
  filter_upwards [hev_c, hev_df, hev_dg] with k hk_c hk_df hk_dg
  refine ciSup_le fun t ↦ ?_
  have h_est := hkey (hfs k) (hgs k)
    ⟨χs k, hmajs k, hms_eval k, T₀s k, hT₀s_meas k, hT₀s_traj k, hχs_eq k⟩
    hk_c hk_df hk_dg hT₀_meas hT₀_traj hm_map (hT₀s_meas k) (hT₀s_traj k) (hms_map k)
    (hπs_coup k) t
  have hsub_hat : (eLpNorm (fun z : Ω ↦ ENNReal.ofReal (⨆ s : subTimeInterval T t,
      hatA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) s.1 z.1.1 z.1.2 z.2.1 z.2.2)) p (πs k)).toReal ≤
      t2 k :=
    eLpNorm_sup_hatA_sub_le hT f m y hT₀_meas (πs k) (hfin_KB_π k) t.2.2 (hhat_dom_end k)
  have hsub_tilde : (⨆ s : subTimeInterval T t, ‖tildeA g m y ζ (ζs k) s.1‖) ≤ t3 k := by
    refine ciSup_le fun s ↦ ?_
    have hcont_r : Continuous (fun r : TimeInterval T ↦ ‖tildeA g m y ζ (ζs k) r‖) := by
      simp_rw [tildeA_apply]
      exact continuous_norm_setIntegral_sub hT ζ (ζs k) (continuous_psiMajor g m y)
    exact le_ciSup_of_le (isCompact_range (hcont_r.comp continuous_subtype_val)).bddAbove
      ⟨s.1, s.2.trans t.2.2⟩ le_rfl
  have hsub_bar : (eLpNorm (fun z : Ω ↦ ENNReal.ofReal (⨆ s : subTimeInterval T t,
      barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ (ζs k) s.1 z.1.1 z.1.2)) p (πs k)).toReal ≤
      t4 k :=
    eLpNorm_sup_barAMinor_sub_le hT f m y hT₀_meas ζ (ζs k) (πs k)
      (hfin_KB_π k) t.2.2 (hG_dom k)
  rw [dist_comm, norm_sub_rev]
  have h_est' : dist (m t) (ms k t) + ‖y t - ys k t‖ ≤
      C₀ * t0 k + C₁ * t1 k +
        C₂ * (eLpNorm (fun z : Ω ↦ ENNReal.ofReal (⨆ s : subTimeInterval T t,
          hatA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) s.1 z.1.1 z.1.2 z.2.1 z.2.2)) p (πs k)).toReal +
        C₃ * (⨆ s : subTimeInterval T t, ‖tildeA g m y ζ (ζs k) s.1‖) +
        C₄ * (eLpNorm (fun z : Ω ↦ ENNReal.ofReal (⨆ s : subTimeInterval T t,
          barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ (ζs k) s.1 z.1.1 z.1.2))
          p (πs k)).toReal := h_est
  calc dist (m t) (ms k t) + ‖y t - ys k t‖
      ≤ C₀ * t0 k + C₁ * t1 k +
          C₂ * (eLpNorm (fun z : Ω ↦ ENNReal.ofReal (⨆ s : subTimeInterval T t,
            hatA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) s.1 z.1.1 z.1.2 z.2.1 z.2.2)) p (πs k)).toReal +
          C₃ * (⨆ s : subTimeInterval T t, ‖tildeA g m y ζ (ζs k) s.1‖) +
          C₄ * (eLpNorm (fun z : Ω ↦ ENNReal.ofReal (⨆ s : subTimeInterval T t,
            barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ (ζs k) s.1 z.1.1 z.1.2))
            p (πs k)).toReal := h_est'
    _ ≤ C₀ * t0 k + C₁ * t1 k + C₂ * t2 k + C₃ * t3 k + C₄ * t4 k := by
        linarith [mul_le_mul_of_nonneg_left hsub_hat hC2,
          mul_le_mul_of_nonneg_left hsub_tilde hC3,
          mul_le_mul_of_nonneg_left hsub_bar hC4]

end MotionStability

end Papers.arxiv_2212_05736
