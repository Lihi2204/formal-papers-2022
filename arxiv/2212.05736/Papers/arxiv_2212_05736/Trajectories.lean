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

public import Papers.arxiv_2212_05736.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Topology.MetricSpace.Contracting
import PaperLib.MeasureTheory.Measure.PolishFiniteMeasure
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Relaxed-Control Integration, Moment Bounds, and Trajectory Growth

This module provides the shared analytic infrastructure for Sections 3–7 of Yurii Averboukh,
*"Stability analysis of mean field type control system with major agent"* (`arXiv:2212.05736v1`):

1. **Relaxed-control marginal integration**:
   clamping `clampTime`, reducing time-dependent integrals against `ξ : RelaxedControl T U` to
   Lebesgue interval integrals, norm bounds via `norm_setIntegral_relaxedControl_le`, and
   time-increment Lipschitz estimates.
2. **Wasserstein moment & pushforward inequalities**:
   expressing `momentNorm p m` via `eLpNorm`, bounding pushforward moments by `L^p` norms, and
   bounding `dist m₁ m₂` via `eLpNorm` under arbitrary couplings.
3. **Compactness of $\mathcal{A}[m_0]$ and fiberwise suprema**:
   tightness and Prokhorov compactness of `MinorControlDistSet T p d U m₀`, and continuity of
   fiberwise suprema over compact spaces.
4. **Minkowski interval-integral inequality and motion growth bound**:
   `eLpNorm_intervalIntegral_le` and `growthBound_of_isMotion`.

## Main declarations

* `clampTime`, `setIntegral_relaxedControl_fst`, `norm_setIntegral_relaxedControl_le`,
  `norm_setIntegral_relaxedControl_sub_le`: relaxed-control integration lemmas.
* `momentNorm_eq_eLpNorm_toReal`, `momentNorm_of_map_le_eLpNorm`, `dist_map_le_eLpNorm_coupling`:
  Wasserstein moment and coupling inequalities.
* `isCompact_minorControlDistSet`, `continuous_ciSup_compact`, `eLpNorm_intervalIntegral_le`,
  `growthBound_of_isMotion`: compactness and a priori motion growth bound `(18)`–`(19)`.

## Source correspondence

Source file: `averboukh-stability_DI_ab.tex` (`arXiv:2212.05736v1`).

* Section 3: relaxed-control integration identities.
* Section 5 (`\label{sect:existence}`, `(18)`–`(19)`): `growthBound_of_isMotion`.
* Section 7 (`\label{sect:Stackelberg}`, proof of Theorem 7.2): `isCompact_minorControlDistSet`.
-/

public section

noncomputable section

open Filter Set MeasureTheory TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_05736

section ClampedTime

/-- Continuous retraction of `ℝ` onto `TimeInterval T = [0, T]` when `0 ≤ T`. -/
def clampTime {T : ℝ} (hT : 0 ≤ T) (τ : ℝ) : TimeInterval T :=
  ⟨max 0 (min T τ), le_max_left 0 _, max_le hT (min_le_left T τ)⟩

@[simp]
theorem clampTime_of_mem {T : ℝ} (hT : 0 ≤ T) {τ : ℝ} (hτ : τ ∈ TimeInterval T) :
    clampTime hT τ = ⟨τ, hτ⟩ := by
  ext
  simp [clampTime, min_eq_right hτ.2, max_eq_right hτ.1]

theorem continuous_clampTime {T : ℝ} (hT : 0 ≤ T) : Continuous (clampTime hT) :=
  Continuous.subtype_mk
    (continuous_const.max (continuous_const.min continuous_id)) _

theorem lipschitzWith_clampTime {T : ℝ} (hT : 0 ≤ T) : LipschitzWith 1 (clampTime hT) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  simp only [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq, clampTime]
  calc |max 0 (min T a) - max 0 (min T b)|
      ≤ max |0 - 0| |min T a - min T b| := abs_max_sub_max_le_max 0 (min T a) 0 (min T b)
    _ = |min T a - min T b| := by simp
    _ ≤ max |T - T| |a - b| := abs_min_sub_min_le_max T a T b
    _ = |a - b| := by simp

end ClampedTime

section RelaxedIntegration

/-- Underlying `Measure` of a relaxed control `ξ : RelaxedControl T U`. -/
def RelaxedControl.measure {T : ℝ} {U : Type*} [MeasurableSpace U]
    (ξ : RelaxedControl T U) : Measure (TimeInterval T × U) :=
  ((ξ : FiniteMeasure (TimeInterval T × U)) : Measure (TimeInterval T × U))

theorem RelaxedControl.measure_def {T : ℝ} {U : Type*} [MeasurableSpace U]
    (ξ : RelaxedControl T U) :
    ξ.measure = ((ξ : FiniteMeasure (TimeInterval T × U)) : Measure (TimeInterval T × U)) := by
  unfold RelaxedControl.measure; rfl

instance RelaxedControl.instIsFiniteMeasure {T : ℝ} {U : Type*}
    [MeasurableSpace U] (ξ : RelaxedControl T U) : IsFiniteMeasure ξ.measure :=
  (ξ : FiniteMeasure (TimeInterval T × U)).2

/-- Pushing `timeLebesgue T` forward by `Subtype.val : TimeInterval T → ℝ` yields
`volume.restrict (Icc 0 T)`. -/
theorem map_val_timeLebesgue (T : ℝ) :
    ((timeLebesgue T : FiniteMeasure (TimeInterval T)) : Measure (TimeInterval T)).map
      Subtype.val = volume.restrict (Set.Icc (0 : ℝ) T) := by
  change (volume.comap (Subtype.val : TimeInterval T → ℝ)).map Subtype.val =
    volume.restrict (Set.Icc (0 : ℝ) T)
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).map_comap volume, Subtype.range_val]

/-- Pushing a relaxed control `ξ : RelaxedControl T U` forward by `fun q ↦ q.1.1` yields
`volume.restrict (Icc 0 T)`. -/
theorem map_fst_val_relaxedControl {T : ℝ} {U : Type*} [MeasurableSpace U]
    (ξ : RelaxedControl T U) :
    (ξ.measure.map fun q : TimeInterval T × U ↦ q.1.1) = volume.restrict (Set.Icc (0 : ℝ) T) := by
  have h1 : (fun q : TimeInterval T × U ↦ q.1.1) = Subtype.val ∘ Prod.fst := rfl
  rw [h1, ← Measure.map_map measurable_subtype_coe measurable_fst, RelaxedControl.measure_def]
  have hfst : ((ξ : FiniteMeasure (TimeInterval T × U)) : Measure (TimeInterval T × U)).map
      Prod.fst = ((timeLebesgue T : FiniteMeasure (TimeInterval T)) : Measure (TimeInterval T)) :=
    congrArg FiniteMeasure.toMeasure ξ.fst_eq
  rw [hfst, map_val_timeLebesgue]

/-- Any continuous function on `TimeInterval T × U` is Bochner integrable against a relaxed
control `ξ : RelaxedControl T U`. -/
theorem integrable_of_continuous_relaxedControl {T : ℝ} {U : Type*} [TopologicalSpace U]
    [MeasurableSpace U] [BorelSpace U] [CompactSpace U] {E : Type*}
    [NormedAddCommGroup E] (ξ : RelaxedControl T U)
    {φ : TimeInterval T × U → E} (hφ : Continuous φ) :
    Integrable φ ξ.measure :=
  hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)

/-- Time-only integral against `ξ : RelaxedControl T U` reduces to a Lebesgue interval integral. -/
theorem setIntegral_relaxedControl_fst {T : ℝ} {U : Type*} [TopologicalSpace U]
    [MeasurableSpace U] [OpensMeasurableSpace U] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hT : 0 ≤ T) (ξ : RelaxedControl T U) (t : TimeInterval T)
    {ψ : TimeInterval T → E} (hψ : Continuous ψ) :
    (∫ q : TimeInterval T × U in {q | q.1.1 ≤ t.1},
      ψ q.1 ∂((ξ : FiniteMeasure (TimeInterval T × U)) : Measure (TimeInterval T × U))) =
      ∫ τ in (0 : ℝ)..t.1, ψ (clampTime hT τ) := by
  rw [← RelaxedControl.measure_def]
  have hmeas_set : MeasurableSet {q : TimeInterval T × U | q.1.1 ≤ t.1} :=
    isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const |>.measurableSet
  rw [← integral_indicator hmeas_set]
  let g : ℝ → E := (Set.Iic t.1).indicator (fun τ ↦ ψ (clampTime hT τ))
  have hg_meas : AEStronglyMeasurable g
      (ξ.measure.map fun q : TimeInterval T × U ↦ q.1.1) := by
    rw [map_fst_val_relaxedControl]
    exact ((hψ.comp (continuous_clampTime hT)).aestronglyMeasurable).indicator measurableSet_Iic
  have hcomp : ∀ q : TimeInterval T × U,
      ({q : TimeInterval T × U | q.1.1 ≤ t.1}.indicator (fun q ↦ ψ q.1)) q = g q.1.1 := by
    intro q
    by_cases hq : q.1.1 ≤ t.1
    · simp only [g, Set.indicator_of_mem (show q ∈ {q | q.1.1 ≤ t.1} from hq),
        Set.indicator_of_mem (show q.1.1 ∈ Set.Iic t.1 from hq), clampTime_of_mem hT q.1.2]
    · simp only [g, Set.indicator_of_notMem (show q ∉ {q | q.1.1 ≤ t.1} from hq),
        Set.indicator_of_notMem (show q.1.1 ∉ Set.Iic t.1 from hq)]
  simp_rw [hcomp]
  rw [← integral_map (by fun_prop : Measurable fun q : TimeInterval T × U ↦ q.1.1).aemeasurable
      hg_meas,
    map_fst_val_relaxedControl, integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  have hinter : Set.Iic t.1 ∩ Set.Icc (0 : ℝ) T = Set.Ioc (0 : ℝ) t.1 ∪ {0} := by
    ext τ
    simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_union, mem_Ioc, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h0, _⟩
      rcases eq_or_lt_of_le h0 with rfl | h0'
      · exact Or.inr rfl
      · exact Or.inl ⟨h0', h1⟩
    · rintro (⟨h0, h1⟩ | rfl)
      · exact ⟨h1, h0.le, h1.trans t.2.2⟩
      · exact ⟨t.2.1, le_rfl, hT⟩
  have hcont_c : Continuous (fun τ : ℝ ↦ ψ (clampTime hT τ)) :=
    hψ.comp (continuous_clampTime hT)
  rw [hinter, setIntegral_union (disjoint_singleton_right.mpr (by simp))
    (measurableSet_singleton 0) hcont_c.integrableOn_Ioc
    (hcont_c.integrableOn_Icc.mono_set (Set.singleton_subset_iff.mpr ⟨le_rfl, hT⟩)),
    setIntegral_measure_zero _ Real.volume_singleton, add_zero,
    ← intervalIntegral.integral_of_le t.2.1]

/-- Norm of a `ξ`-integral bounded by a Lebesgue interval integral of a continuous majorant. -/
theorem norm_setIntegral_relaxedControl_le {T : ℝ} {U : Type*} [TopologicalSpace U]
    [MeasurableSpace U] [BorelSpace U] [CompactSpace U] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hT : 0 ≤ T) (ξ : RelaxedControl T U)
    (t : TimeInterval T) {φ : TimeInterval T × U → E} (hφ : Continuous φ)
    {M : TimeInterval T → ℝ} (hM : Continuous M)
    (hbound : ∀ q : TimeInterval T × U, ‖φ q‖ ≤ M q.1) :
    ‖∫ q : TimeInterval T × U in {q | q.1.1 ≤ t.1},
      φ q ∂((ξ : FiniteMeasure (TimeInterval T × U)) : Measure (TimeInterval T × U))‖ ≤
      ∫ τ in (0 : ℝ)..t.1, M (clampTime hT τ) := by
  rw [← RelaxedControl.measure_def]
  have hmeas_set : MeasurableSet {q : TimeInterval T × U | q.1.1 ≤ t.1} :=
    isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const |>.measurableSet
  have hint_φ : IntegrableOn φ {q | q.1.1 ≤ t.1} ξ.measure :=
    (integrable_of_continuous_relaxedControl ξ hφ).integrableOn
  have hint_M : IntegrableOn (fun q : TimeInterval T × U ↦ M q.1) {q | q.1.1 ≤ t.1}
      ξ.measure :=
    (integrable_of_continuous_relaxedControl ξ (hM.comp continuous_fst)).integrableOn
  calc ‖∫ q in {q | q.1.1 ≤ t.1}, φ q ∂ξ.measure‖
      ≤ ∫ q in {q | q.1.1 ≤ t.1}, ‖φ q‖ ∂ξ.measure :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ q in {q | q.1.1 ≤ t.1}, M q.1 ∂ξ.measure :=
        setIntegral_mono_on hint_φ.norm hint_M hmeas_set fun q _ ↦ hbound q
    _ = ∫ τ in (0 : ℝ)..t.1, M (clampTime hT τ) :=
        setIntegral_relaxedControl_fst hT ξ t hM

/-- Time-increment Lipschitz bound for integrals against a relaxed control `ξ : RelaxedControl T U`.
-/
theorem norm_setIntegral_relaxedControl_sub_le {T : ℝ} {U : Type*} [TopologicalSpace U]
    [MeasurableSpace U] [BorelSpace U] [CompactSpace U] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (_hT : 0 ≤ T) (ξ : RelaxedControl T U)
    {φ : TimeInterval T × U → E} (hφ : Continuous φ) {C : ℝ} (_hC : 0 ≤ C)
    (hbound : ∀ q : TimeInterval T × U, ‖φ q‖ ≤ C) (t₁ t₂ : TimeInterval T) :
    ‖(∫ q : TimeInterval T × U in {q | q.1.1 ≤ t₂.1},
        φ q ∂((ξ : FiniteMeasure (TimeInterval T × U)) : Measure (TimeInterval T × U))) -
      (∫ q : TimeInterval T × U in {q | q.1.1 ≤ t₁.1},
        φ q ∂((ξ : FiniteMeasure (TimeInterval T × U)) : Measure (TimeInterval T × U)))‖ ≤
      C * |t₂.1 - t₁.1| := by
  simp_rw [← RelaxedControl.measure_def]
  suffices hmono : ∀ a b : TimeInterval T, a.1 ≤ b.1 →
      ‖(∫ q in {q | q.1.1 ≤ b.1}, φ q ∂ξ.measure) -
        (∫ q in {q | q.1.1 ≤ a.1}, φ q ∂ξ.measure)‖ ≤
        C * (b.1 - a.1) by
    rcases le_total t₁.1 t₂.1 with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hmono t₁ t₂ hle
    · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      exact hmono t₂ t₁ hle
  intro a b hab
  let Sₐ : Set (TimeInterval T × U) := {q | q.1.1 ≤ a.1}
  let Sᵦ : Set (TimeInterval T × U) := {q | q.1.1 ≤ b.1}
  let Sdiff : Set (TimeInterval T × U) := {q | a.1 < q.1.1 ∧ q.1.1 ≤ b.1}
  have hSₐ : MeasurableSet Sₐ :=
    isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const |>.measurableSet
  have hSᵦ : MeasurableSet Sᵦ :=
    isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const |>.measurableSet
  have hSdiff : MeasurableSet Sdiff :=
    (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).measurableSet.inter
      hSᵦ
  have hunion : Sᵦ = Sₐ ∪ Sdiff := by
    ext q
    simp only [Sᵦ, Sₐ, Sdiff, mem_ofPred_eq, mem_union]
    constructor
    · intro hq
      rcases le_or_gt q.1.1 a.1 with hle | hgt
      · exact Or.inl hle
      · exact Or.inr ⟨hgt, hq⟩
    · rintro (hq | ⟨_, hq⟩)
      · exact hq.trans hab
      · exact hq
  have hdisj : Disjoint Sₐ Sdiff := by
    rw [Set.disjoint_left]
    intro q h1 h2
    linarith [show q.1.1 ≤ a.1 from h1, show a.1 < q.1.1 from h2.1]
  have hint_all : Integrable φ ξ.measure :=
    integrable_of_continuous_relaxedControl ξ hφ
  have hsplit : (∫ q in Sᵦ, φ q ∂ξ.measure) =
      (∫ q in Sₐ, φ q ∂ξ.measure) + (∫ q in Sdiff, φ q ∂ξ.measure) := by
    rw [hunion]
    exact setIntegral_union hdisj hSdiff hint_all.integrableOn hint_all.integrableOn
  rw [hsplit, add_sub_cancel_left]
  calc ‖∫ q in Sdiff, φ q ∂ξ.measure‖
      ≤ ∫ q in Sdiff, ‖φ q‖ ∂ξ.measure := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Sdiff, C ∂ξ.measure :=
        setIntegral_mono_on hint_all.norm.integrableOn (integrable_const C) hSdiff
          fun q _ ↦ hbound q
    _ = C * (ξ.measure.real Sdiff) := by simp [mul_comm]
    _ = C * (b.1 - a.1) := by
        congr 1
        have hpre : Sdiff = (fun q : TimeInterval T × U ↦ q.1.1) ⁻¹' Set.Ioc a.1 b.1 := rfl
        rw [hpre, Measure.real,
          ← Measure.map_apply (by fun_prop : Measurable fun q : TimeInterval T × U ↦ q.1.1)
            measurableSet_Ioc,
          map_fst_val_relaxedControl, Measure.restrict_apply measurableSet_Ioc]
        have hinter : Set.Ioc a.1 b.1 ∩ Set.Icc (0 : ℝ) T = Set.Ioc a.1 b.1 :=
          Set.inter_eq_left.mpr fun x hx ↦ ⟨a.2.1.trans hx.1.le, hx.2.trans b.2.2⟩
        rw [hinter, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

end RelaxedIntegration

section MomentAndCoupling

/-- `momentNorm p m` equals `(eLpNorm (fun x ↦ ‖x‖ₑ) p m).toReal`. -/
theorem momentNorm_eq_eLpNorm_toReal {d : ℕ} (p : ℝ≥0∞) (m : WassSpace p d) :
    momentNorm p m =
      (eLpNorm (fun x : StateSpace d ↦ ‖x‖ₑ) p
        ((m : ProbabilityMeasure (StateSpace d)) : Measure (StateSpace d))).toReal := by
  rw [momentNorm_def, TauCeti.wassersteinEDist_dirac_left measurable_edist]
  congr 1
  refine eLpNorm_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [edist_zero_left]
  rfl

/-- Bounding `momentNorm p m` of a pushforward measure by an `L^p` norm on the source space. -/
theorem momentNorm_of_map_le_eLpNorm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {p : ℝ≥0∞} {Φ : Ω → StateSpace d} (hΦ : Measurable Φ)
    {m : WassSpace p d} (hm : ((m : ProbabilityMeasure (StateSpace d)) : Measure _) = μ.map Φ)
    {R : Ω → ℝ} (hbound : ∀ ω, ‖Φ ω‖ ≤ R ω)
    (hfin : eLpNorm (fun ω ↦ ENNReal.ofReal (R ω)) p μ ≠ ∞) :
    momentNorm p m ≤ (eLpNorm (fun ω ↦ ENNReal.ofReal (R ω)) p μ).toReal := by
  rw [momentNorm_eq_eLpNorm_toReal, hm]
  have h1 : eLpNorm (fun x : StateSpace d ↦ ‖x‖ₑ) p (μ.map Φ) =
      eLpNorm (fun ω ↦ ‖Φ ω‖ₑ) p μ :=
    eLpNorm_map_measure (by fun_prop) hΦ.aemeasurable
  rw [h1]
  have hmono : eLpNorm (fun ω ↦ ‖Φ ω‖ₑ) p μ ≤ eLpNorm (fun ω ↦ ENNReal.ofReal (R ω)) p μ := by
    refine eLpNorm_mono_eNorm (by fun_prop) fun ω ↦ ?_
    rw [eNorm_eq_self, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hbound ω)
  exact ENNReal.toReal_mono hfin hmono

/-- Bounding `dist m₁ m₂` in `WassSpace p d` via `eLpNorm` of the displacement under any
coupling `π` of the source measures. -/
theorem dist_map_le_eLpNorm_coupling {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    {π : Measure (Ω₁ × Ω₂)} (hπ : TauCeti.IsCoupling π μ₁ μ₂)
    {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Φ₁ : Ω₁ → StateSpace d} {Φ₂ : Ω₂ → StateSpace d}
    (hΦ₁ : Measurable Φ₁) (hΦ₂ : Measurable Φ₂)
    {m₁ m₂ : WassSpace p d}
    (hm₁ : ((m₁ : ProbabilityMeasure (StateSpace d)) : Measure _) = μ₁.map Φ₁)
    (hm₂ : ((m₂ : ProbabilityMeasure (StateSpace d)) : Measure _) = μ₂.map Φ₂)
    (hfin : eLpNorm (fun z : Ω₁ × Ω₂ ↦ edist (Φ₁ z.1) (Φ₂ z.2)) p π ≠ ∞) :
    dist m₁ m₂ ≤
      (eLpNorm (fun z : Ω₁ × Ω₂ ↦ edist (Φ₁ z.1) (Φ₂ z.2)) p π).toReal := by
  rw [TauCeti.WassersteinSpace.dist_def, hm₁, hm₂]
  exact ENNReal.toReal_mono hfin
    (TauCeti.wassersteinEDist_map_le_eLpNorm_of_measurable_edist hπ measurable_edist
      hΦ₁.aemeasurable hΦ₂.aemeasurable)

end MomentAndCoupling

section CompactnessMinorDist

instance RelaxedControl.instOpensMeasurableSpace {T : ℝ} {U : Type*} [MetricSpace U]
    [CompactSpace U] [MeasurableSpace U] [BorelSpace U] :
    OpensMeasurableSpace (RelaxedControl T U) :=
  (Topology.IsInducing.mk (f := RelaxedControl.toFiniteMeasure)
    rfl).opensMeasurableSpace_finiteMeasure measurable_subtype_coe

instance RelaxedControl.instBorelSpace {T : ℝ} {U : Type*} [MetricSpace U]
    [CompactSpace U] [MeasurableSpace U] [BorelSpace U] :
    BorelSpace (RelaxedControl T U) :=
  Subtype.borelSpace _

/-- The set $\mathcal{A}[m_0]$ of minor-agent control distributions is compact in the narrow
topology on `ProbabilityMeasure (StateSpace d × RelaxedControl T U)`. -/
theorem isCompact_minorControlDistSet {T : ℝ} {p : ℝ≥0∞} {d : ℕ} {U : Type*}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    (m₀ : WassSpace p d) :
    IsCompact (MinorControlDistSet T p d U m₀) := by
  have hclosed : IsClosed (MinorControlDistSet T p d U m₀) :=
    isClosed_eq (ProbabilityMeasure.continuous_map continuous_fst) continuous_const
  have htight_fst :
      IsTightMeasureSet {((m₀ : ProbabilityMeasure (StateSpace d)) : Measure (StateSpace d))} :=
    isTightMeasureSet_singleton
  have htight : IsTightMeasureSet
      {((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) :
          Measure (StateSpace d × RelaxedControl T U)) |
        α ∈ MinorControlDistSet T p d U m₀} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight_fst ⊢
    intro ε hε
    obtain ⟨K, hKcomp, hK⟩ := htight_fst ε hε
    refine ⟨K ×ˢ Set.univ, hKcomp.prod isCompact_univ, ?_⟩
    rintro _ ⟨α, hα, rfl⟩
    have hsub : (K ×ˢ (Set.univ : Set (RelaxedControl T U)))ᶜ ⊆ Prod.fst ⁻¹' Kᶜ := by
      intro q hq
      simp only [mem_compl_iff, mem_prod, mem_univ, and_true, mem_preimage] at hq ⊢
      exact hq
    have hmap : ((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) :
          Measure (StateSpace d × RelaxedControl T U)).map Prod.fst =
        ((m₀ : ProbabilityMeasure (StateSpace d)) : Measure (StateSpace d)) :=
      congrArg ProbabilityMeasure.toMeasure (mem_minorControlDistSet_iff.mp hα)
    calc ((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) :
            Measure (StateSpace d × RelaxedControl T U)) (K ×ˢ Set.univ)ᶜ
        ≤ ((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) :
            Measure (StateSpace d × RelaxedControl T U)) (Prod.fst ⁻¹' Kᶜ) := measure_mono hsub
      _ = (((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) :
            Measure (StateSpace d × RelaxedControl T U)).map Prod.fst) Kᶜ :=
          (Measure.map_apply measurable_fst hKcomp.isClosed.measurableSet.compl).symm
      _ = ((m₀ : ProbabilityMeasure (StateSpace d)) : Measure (StateSpace d)) Kᶜ := by rw [hmap]
      _ ≤ ε := hK _ rfl
  exact (isCompact_closure_of_isTightMeasureSet htight).of_isClosed_subset hclosed subset_closure

instance instTopologicalSpaceMinorControlDist {T : ℝ} {p : ℝ≥0∞} {d : ℕ} {U : Type*}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    (m₀ : WassSpace p d) :
    TopologicalSpace (MinorControlDist T p d U m₀) :=
  instTopologicalSpaceSubtype

/-- `MinorControlDist T p d U m₀` is a compact topological space. -/
instance instCompactSpaceMinorControlDist {T : ℝ} {p : ℝ≥0∞} {d : ℕ} {U : Type*}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    (m₀ : WassSpace p d) :
    CompactSpace (MinorControlDist T p d U m₀) :=
  isCompact_iff_compactSpace.mp (isCompact_minorControlDistSet m₀)

end CompactnessMinorDist

section SupCompact

/-- For a compact nonempty space `U` and jointly continuous `F : X × U → ℝ`, the fiberwise
supremum `x ↦ ⨆ u : U, F (x, u)` is continuous. -/
theorem continuous_ciSup_compact {X U : Type*} [TopologicalSpace X] [MetricSpace U]
    [CompactSpace U] [Nonempty U] {F : X × U → ℝ} (hF : Continuous F) :
    Continuous (fun x : X ↦ ⨆ u : U, F (x, u)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hslice_bdd : ∀ x : X, BddAbove (Set.range fun u : U ↦ F (x, u)) := fun x ↦
    (isCompact_range (hF.comp (continuous_const.prodMk continuous_id))).bddAbove
  have hmem : ∀ x : X, ∀ u : U, F (x, u) ≤ ⨆ v : U, F (x, v) := fun x u ↦
    le_ciSup (hslice_bdd x) u
  have hex : ∀ u : U, ∃ W ∈ 𝓝 x₀, ∃ V ∈ 𝓝 u, ∀ x ∈ W, ∀ v ∈ V, |F (x, v) - F (x₀, v)| < ε / 2 := by
    intro u
    have hcont : ContinuousAt F (x₀, u) := hF.continuousAt
    have hnhds : F ⁻¹' Metric.ball (F (x₀, u)) (ε / 4) ∈ 𝓝 (x₀, u) :=
      hcont.preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    obtain ⟨W, hW, V, hV, hWV⟩ := hnhds
    refine ⟨W, hW, V, hV, fun x hx v hv ↦ ?_⟩
    have h1 : dist (F (x, v)) (F (x₀, u)) < ε / 4 := hWV (Set.mk_mem_prod hx hv)
    have h2 : dist (F (x₀, v)) (F (x₀, u)) < ε / 4 :=
      hWV (Set.mk_mem_prod (mem_of_mem_nhds hW) hv)
    rw [Real.dist_eq] at h1 h2
    calc |F (x, v) - F (x₀, v)|
        ≤ |F (x, v) - F (x₀, u)| + |F (x₀, u) - F (x₀, v)| :=
          abs_sub_le (F (x, v)) (F (x₀, u)) (F (x₀, v))
      _ = |F (x, v) - F (x₀, u)| + |F (x₀, v) - F (x₀, u)| := by rw [abs_sub_comm (F (x₀, u))]
      _ < ε / 4 + ε / 4 := add_lt_add h1 h2
      _ = ε / 2 := by ring
  choose W hW V hV hWV using hex
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover V (fun u _ ↦ hV u)
  let W₀ : Set X := ⋂ u ∈ t, W u
  have hW₀ : W₀ ∈ 𝓝 x₀ := (Filter.biInter_finset_mem t).mpr fun u _ ↦ hW u
  filter_upwards [hW₀] with x hx
  have hpoint : ∀ u : U, |F (x, u) - F (x₀, u)| ≤ ε / 2 := by
    intro u
    obtain ⟨v, hvt, huv⟩ := Set.mem_iUnion₂.mp (ht.2 (Set.mem_univ u))
    exact (hWV v x (Set.mem_iInter₂.mp hx v hvt) u huv).le
  have hupper : (⨆ u : U, F (x, u)) ≤ (⨆ u : U, F (x₀, u)) + ε / 2 := by
    refine ciSup_le fun u ↦ ?_
    have h1 := (abs_le.mp (hpoint u)).2
    linarith [hmem x₀ u]
  have hlower : (⨆ u : U, F (x₀, u)) ≤ (⨆ u : U, F (x, u)) + ε / 2 := by
    refine ciSup_le fun u ↦ ?_
    have h1 := (abs_le.mp (hpoint u)).1
    linarith [hmem x u]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end SupCompact

section MotionGrowthBound

/-- If `0 < T` and `ζ : RelaxedControl T V` exists, then `V` is nonempty. -/
theorem nonempty_of_relaxedControl {T : ℝ} {V : Type*} [MeasurableSpace V]
    (hT : 0 < T) (ζ : RelaxedControl T V) : Nonempty V := by
  by_contra hV
  have hempty : IsEmpty (TimeInterval T × V) := ⟨fun q ↦ hV ⟨q.2⟩⟩
  have h0 : (ζ.measure.map fun q : TimeInterval T × V ↦ q.1.1) univ = 0 := by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp [Measure.eq_zero_of_isEmpty ζ.measure]
  rw [map_fst_val_relaxedControl, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_eq_zero] at h0
  linarith

/-- Combined sublinear bound for `fI` and `fII` integrals under `IsSLLL0 A f` when `0 < T`. -/
theorem IsSLLL0.norm_fI_add_norm_fII_setIntegral_le {T A : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {d d' : ℕ} {U V : Type*}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    (hT : 0 < T) {f : MinorDynamics T p d d' U V} (hf : IsSLLL0 A f)
    (m : C(TimeInterval T, WassSpace p d)) (y : CurveSpace T d') (x : CurveSpace T d)
    (ξ : RelaxedControl T U) (ζ : RelaxedControl T V) (t : TimeInterval T) :
    ‖∫ w : TimeInterval T × U in {w | w.1.1 ≤ t.1},
        f.fI w.1 (x w.1) (m w.1) (y w.1) w.2
        ∂((ξ : FiniteMeasure (TimeInterval T × U)) : Measure (TimeInterval T × U))‖ +
      ‖∫ w : TimeInterval T × V in {w | w.1.1 ≤ t.1},
        f.fII w.1 (x w.1) (m w.1) (y w.1) w.2
        ∂((ζ : FiniteMeasure (TimeInterval T × V)) : Measure (TimeInterval T × V))‖ ≤
      ∫ τ in (0 : ℝ)..t.1,
        A * (1 + ‖x (clampTime hT.le τ)‖ + momentNorm p (m (clampTime hT.le τ)) +
          ‖y (clampTime hT.le τ)‖) := by
  have : Nonempty U := nonempty_of_relaxedControl hT ξ
  have : Nonempty V := nonempty_of_relaxedControl hT ζ
  let MI : TimeInterval T → ℝ := fun r ↦ ⨆ u : U, ‖f.fI r (x r) (m r) (y r) u‖
  let MII : TimeInterval T → ℝ := fun r ↦ ⨆ v : V, ‖f.fII r (x r) (m r) (y r) v‖
  have hcont_fI :
      Continuous (fun w : TimeInterval T × U ↦ f.fI w.1 (x w.1) (m w.1) (y w.1) w.2) :=
    f.continuous_fI.comp (continuous_fst.prodMk ((x.continuous.comp continuous_fst).prodMk
      ((m.continuous.comp continuous_fst).prodMk
        ((y.continuous.comp continuous_fst).prodMk continuous_snd))))
  have hcont_fII :
      Continuous (fun w : TimeInterval T × V ↦ f.fII w.1 (x w.1) (m w.1) (y w.1) w.2) :=
    f.continuous_fII.comp (continuous_fst.prodMk ((x.continuous.comp continuous_fst).prodMk
      ((m.continuous.comp continuous_fst).prodMk
        ((y.continuous.comp continuous_fst).prodMk continuous_snd))))
  have hMI_cont : Continuous MI := continuous_ciSup_compact (continuous_norm.comp hcont_fI)
  have hMII_cont : Continuous MII := continuous_ciSup_compact (continuous_norm.comp hcont_fII)
  have hI_le : ‖∫ w : TimeInterval T × U in {w | w.1.1 ≤ t.1},
        f.fI w.1 (x w.1) (m w.1) (y w.1) w.2
        ∂((ξ : FiniteMeasure (TimeInterval T × U)) : Measure (TimeInterval T × U))‖ ≤
      ∫ τ in (0 : ℝ)..t.1, MI (clampTime hT.le τ) := by
    refine norm_setIntegral_relaxedControl_le hT.le ξ t hcont_fI hMI_cont fun w ↦ ?_
    exact le_ciSup (isCompact_range ((continuous_norm.comp hcont_fI).comp
      (continuous_const.prodMk continuous_id))).bddAbove w.2
  have hII_le : ‖∫ w : TimeInterval T × V in {w | w.1.1 ≤ t.1},
        f.fII w.1 (x w.1) (m w.1) (y w.1) w.2
        ∂((ζ : FiniteMeasure (TimeInterval T × V)) : Measure (TimeInterval T × V))‖ ≤
      ∫ τ in (0 : ℝ)..t.1, MII (clampTime hT.le τ) := by
    refine norm_setIntegral_relaxedControl_le hT.le ζ t hcont_fII hMII_cont fun w ↦ ?_
    exact le_ciSup (isCompact_range ((continuous_norm.comp hcont_fII).comp
      (continuous_const.prodMk continuous_id))).bddAbove w.2
  have hsum_le : ∀ r : TimeInterval T,
      MI r + MII r ≤ A * (1 + ‖x r‖ + momentNorm p (m r) + ‖y r‖) := by
    intro r
    obtain ⟨u₀, -, hu₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      ((continuous_norm.comp hcont_fI).comp (continuous_const.prodMk continuous_id)).continuousOn
    obtain ⟨v₀, -, hv₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      ((continuous_norm.comp hcont_fII).comp (continuous_const.prodMk continuous_id)).continuousOn
    have hMI_eq : MI r ≤ ‖f.fI r (x r) (m r) (y r) u₀‖ :=
      ciSup_le fun u ↦ isMaxOn_iff.mp hu₀ u (Set.mem_univ u)
    have hMII_eq : MII r ≤ ‖f.fII r (x r) (m r) (y r) v₀‖ :=
      ciSup_le fun v ↦ isMaxOn_iff.mp hv₀ v (Set.mem_univ v)
    exact (add_le_add hMI_eq hMII_eq).trans (hf.1 r (x r) (m r) (y r) u₀ v₀)
  have hcont_m : Continuous (fun r : TimeInterval T ↦ momentNorm p (m r)) := by
    simp_rw [momentNorm_eq_dist_dirac]
    exact continuous_const.dist m.continuous
  have hcont_RHS : Continuous (fun r : TimeInterval T ↦
      A * (1 + ‖x r‖ + momentNorm p (m r) + ‖y r‖)) :=
    continuous_const.mul
      (((continuous_const.add (continuous_norm.comp x.continuous)).add hcont_m).add
        (continuous_norm.comp y.continuous))
  calc _ ≤ (∫ τ in (0 : ℝ)..t.1, MI (clampTime hT.le τ)) +
          (∫ τ in (0 : ℝ)..t.1, MII (clampTime hT.le τ)) := add_le_add hI_le hII_le
    _ = ∫ τ in (0 : ℝ)..t.1, (MI (clampTime hT.le τ) + MII (clampTime hT.le τ)) :=
        (intervalIntegral.integral_add
          ((hMI_cont.comp (continuous_clampTime hT.le)).intervalIntegrable _ _)
          ((hMII_cont.comp (continuous_clampTime hT.le)).intervalIntegrable _ _)).symm
    _ ≤ ∫ τ in (0 : ℝ)..t.1,
          A * (1 + ‖x (clampTime hT.le τ)‖ + momentNorm p (m (clampTime hT.le τ)) +
            ‖y (clampTime hT.le τ)‖) :=
        intervalIntegral.integral_mono_on t.2.1
          (((hMI_cont.add hMII_cont).comp (continuous_clampTime hT.le)).intervalIntegrable _ _)
          ((hcont_RHS.comp (continuous_clampTime hT.le)).intervalIntegrable _ _)
          fun τ _ ↦ hsum_le (clampTime hT.le τ)

/-- Minkowski's integral inequality for interval integrals `ω ↦ ∫ τ in 0..t, Φ ω τ` of
nonnegative jointly measurable continuous-in-time functions against a finite measure `μ`. -/
theorem eLpNorm_intervalIntegral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (hp1 : 1 ≤ p.toReal)
    {t : ℝ} (ht : 0 ≤ t)
    {Φ : Ω → ℝ → ℝ} (hΦ_meas : Measurable (Function.uncurry Φ))
    (hΦ_nonneg : ∀ ω τ, 0 ≤ Φ ω τ) (hΦ_cont : ∀ ω, Continuous (Φ ω)) :
    eLpNorm (fun ω ↦ ‖∫ τ in (0 : ℝ)..t, Φ ω τ‖ₑ) p μ ≤
      ∫⁻ τ in Set.Ioc 0 t, eLpNorm (fun ω ↦ ‖Φ ω τ‖ₑ) p μ := by
  have hp_pos : 0 < p.toReal := by linarith
  have hmeas_lhs : AEStronglyMeasurable (fun ω ↦ ‖∫ τ in (0 : ℝ)..t, Φ ω τ‖ₑ) μ := by
    have h1 : Measurable (fun ω ↦ ∫ τ in (0 : ℝ)..t, Φ ω τ) := by
      simp_rw [intervalIntegral.integral_of_le ht]
      exact hΦ_meas.stronglyMeasurable.integral_prod_right.measurable
    exact (continuous_eNorm.measurable.comp h1).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hmeas_lhs]
  have hpoint : ∀ ω : Ω,
      ‖‖∫ τ in (0 : ℝ)..t, Φ ω τ‖ₑ‖ₑ = ∫⁻ τ in Set.Ioc 0 t, ENNReal.ofReal (Φ ω τ) := by
    intro ω
    have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, Φ ω τ :=
      intervalIntegral.integral_nonneg ht fun τ _ ↦ hΦ_nonneg ω τ
    rw [eNorm_eNorm, Real.eNorm_eq_ofReal hint_nn, intervalIntegral.integral_of_le ht,
      ofReal_integral_eq_lintegral_ofReal (hΦ_cont ω).integrableOn_Ioc
        (ae_of_all _ fun τ ↦ hΦ_nonneg ω τ)]
  simp_rw [hpoint]
  calc (∫⁻ ω, (∫⁻ τ in Set.Ioc 0 t, ENNReal.ofReal (Φ ω τ)) ^ p.toReal ∂μ) ^ (1 / p.toReal)
      ≤ ∫⁻ τ in Set.Ioc 0 t, (∫⁻ ω, ENNReal.ofReal (Φ ω τ) ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
        TauCeti.lintegral_Lp_lintegral_le (f := fun ω τ ↦ ENNReal.ofReal (Φ ω τ))
          (ENNReal.measurable_ofReal.comp hΦ_meas).aemeasurable hp1
    _ = ∫⁻ τ in Set.Ioc 0 t, eLpNorm (fun ω ↦ ‖Φ ω τ‖ₑ) p μ := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
        have hmeas_slice : AEStronglyMeasurable (fun ω ↦ ‖Φ ω τ‖ₑ) μ :=
          (continuous_eNorm.measurable.comp
            (hΦ_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hmeas_slice]
        refine congrArg (· ^ (1 / p.toReal)) (lintegral_congr fun ω ↦ ?_)
        rw [eNorm_eNorm, Real.eNorm_eq_ofReal (hΦ_nonneg ω τ)]

/-- `eLpNorm (fun x ↦ ‖x‖ₑ) p m = ENNReal.ofReal (momentNorm p m)` for `1 ≤ p`. -/
theorem eLpNorm_norm_eq_ofReal_momentNorm {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : WassSpace p d) :
    eLpNorm (fun x : StateSpace d ↦ ‖x‖ₑ) p
      ((m : ProbabilityMeasure (StateSpace d)) : Measure (StateSpace d)) =
      ENNReal.ofReal (momentNorm p m) := by
  have h1 : eLpNorm (fun x : StateSpace d ↦ ‖x‖ₑ) p
      ((m : ProbabilityMeasure (StateSpace d)) : Measure (StateSpace d)) =
      TauCeti.wassersteinEDist p (Measure.dirac (0 : StateSpace d))
        ((m : ProbabilityMeasure (StateSpace d)) : Measure (StateSpace d)) := by
    rw [TauCeti.wassersteinEDist_dirac_left measurable_edist]
    refine eLpNorm_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [edist_zero_left]
    rfl
  have hne : TauCeti.wassersteinEDist p (Measure.dirac (0 : StateSpace d))
      ((m : ProbabilityMeasure (StateSpace d)) : Measure (StateSpace d)) ≠ ∞ := by
    have heq : TauCeti.wassersteinEDist p (Measure.dirac (0 : StateSpace d))
        ((m : ProbabilityMeasure (StateSpace d)) : Measure (StateSpace d)) =
        edist (diracWass p 0) m := by
      rw [TauCeti.WassersteinSpace.edist_def, coe_diracWass]
      simp [diracProba]
    rw [heq]
    exact edist_ne_top (diracWass p 0) m
  rw [momentNorm_def, ENNReal.ofReal_toReal hne, h1]

/-- Integral inequality for `momentNorm p (m s)` along any motion `(m, y)`. -/
theorem momentNorm_isMotion_le {T A : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {d d' : ℕ} {U V : Type*}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    (hT : 0 < T) (hA : 0 ≤ A)
    {f : MinorDynamics T p d d' U V} (hf : IsSLLL0 A f)
    {m₀ : WassSpace p d} {α : MinorControlDist T p d U m₀} {ζ : RelaxedControl T V}
    {m : C(TimeInterval T, WassSpace p d)} {y : CurveSpace T d'}
    {T₀ : StateSpace d × RelaxedControl T U → CurveSpace T d}
    (hT₀_meas : Measurable T₀)
    (hT₀_traj : ∀ q : StateSpace d × RelaxedControl T U, IsMinorTraj f m y q.1 q.2 ζ (T₀ q))
    (hm_map : ∀ r : TimeInterval T,
      ((m r : ProbabilityMeasure (StateSpace d)) : Measure _) =
        (((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) :
          Measure (StateSpace d × RelaxedControl T U)).map fun q ↦ T₀ q r))
    (s : TimeInterval T) :
    momentNorm p (m s) ≤ momentNorm p m₀ + A * ∫ τ in (0 : ℝ)..s.1,
      (1 + 2 * momentNorm p (m (clampTime hT.le τ)) + ‖y (clampTime hT.le τ)‖) := by
  have hp1 : 1 ≤ p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hp Fact.out
    simpa using h1
  let αM : Measure (StateSpace d × RelaxedControl T U) :=
    ((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) :
      Measure (StateSpace d × RelaxedControl T U))
  have hcont_m : Continuous (fun r : TimeInterval T ↦ momentNorm p (m r)) := by
    simp_rw [momentNorm_eq_dist_dirac]
    exact continuous_const.dist m.continuous
  have hcont_y : Continuous (fun r : TimeInterval T ↦ ‖y r‖) := continuous_norm.comp y.continuous
  have hm_eLpNorm : ∀ r : TimeInterval T,
      eLpNorm (fun q ↦ ‖T₀ q r‖ₑ) p αM = ENNReal.ofReal (momentNorm p (m r)) := by
    intro r
    have hcomp_meas : Measurable (fun q : StateSpace d × RelaxedControl T U ↦ T₀ q r) :=
      (continuous_evalAt r).measurable.comp hT₀_meas
    rw [← eLpNorm_norm_eq_ofReal_momentNorm (m r), hm_map r,
      eLpNorm_map_measure (by fun_prop) hcomp_meas.aemeasurable]
    rfl
  let B : ℝ := A * ∫ τ in (0 : ℝ)..s.1,
    (1 + momentNorm p (m (clampTime hT.le τ)) + ‖y (clampTime hT.le τ)‖)
  have hB_nn : 0 ≤ B := by
    refine mul_nonneg hA (intervalIntegral.integral_nonneg s.2.1 fun τ _ ↦ ?_)
    have h1 := momentNorm_nonneg p (m (clampTime hT.le τ))
    have h2 := norm_nonneg (y (clampTime hT.le τ))
    linarith
  let Φ : (StateSpace d × RelaxedControl T U) → ℝ → ℝ :=
    fun q τ ↦ ‖T₀ q (clampTime hT.le τ)‖
  have hΦ_meas : Measurable (Function.uncurry Φ) := by
    have heval : Measurable (fun z : CurveSpace T d × TimeInterval T ↦ z.1 z.2) :=
      (continuous_eval (X := TimeInterval T) (Y := StateSpace d)).measurable
    exact continuous_norm.measurable.comp
      (heval.comp ((hT₀_meas.comp measurable_fst).prodMk
        ((continuous_clampTime hT.le).measurable.comp measurable_snd)))
  have hΦ_cont : ∀ q, Continuous (Φ q) := fun q ↦
    (continuous_norm.comp (T₀ q).continuous).comp (continuous_clampTime hT.le)
  have hpoint : ∀ q : StateSpace d × RelaxedControl T U,
      ‖T₀ q s‖ ≤ ‖q.1‖ + B + A * ∫ τ in (0 : ℝ)..s.1, Φ q τ := by
    intro q
    have hstep := hf.norm_fI_add_norm_fII_setIntegral_le hT m y (T₀ q) q.2 ζ s
    have hcont_1 : Continuous (fun τ : ℝ ↦
        1 + momentNorm p (m (clampTime hT.le τ)) + ‖y (clampTime hT.le τ)‖) :=
      (continuous_const.add (hcont_m.comp (continuous_clampTime hT.le))).add
        (hcont_y.comp (continuous_clampTime hT.le))
    have hsplit : (∫ τ in (0 : ℝ)..s.1,
        A * (1 + Φ q τ + momentNorm p (m (clampTime hT.le τ)) + ‖y (clampTime hT.le τ)‖)) =
        B + A * ∫ τ in (0 : ℝ)..s.1, Φ q τ := by
      dsimp only [B]
      rw [intervalIntegral.integral_const_mul, ← mul_add,
        ← intervalIntegral.integral_add (hcont_1.intervalIntegrable _ _)
          ((hΦ_cont q).intervalIntegrable _ _)]
      congr 1
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      ring
    calc ‖T₀ q s‖
        = ‖q.1 + ((∫ q' in {q' | q'.1.1 ≤ s.1},
            f.fI q'.1 (T₀ q q'.1) (m q'.1) (y q'.1) q'.2
              ∂((q.2 : FiniteMeasure (TimeInterval T × U)) : Measure (TimeInterval T × U))) +
          (∫ q' in {q' | q'.1.1 ≤ s.1},
            f.fII q'.1 (T₀ q q'.1) (m q'.1) (y q'.1) q'.2
              ∂((ζ : FiniteMeasure (TimeInterval T × V)) : Measure (TimeInterval T × V))))‖ := by
          rw [hT₀_traj q s, add_assoc]
      _ ≤ ‖q.1‖ + (‖∫ q' in {q' | q'.1.1 ≤ s.1},
            f.fI q'.1 (T₀ q q'.1) (m q'.1) (y q'.1) q'.2
              ∂((q.2 : FiniteMeasure (TimeInterval T × U)) : Measure (TimeInterval T × U))‖ +
          ‖∫ q' in {q' | q'.1.1 ≤ s.1},
            f.fII q'.1 (T₀ q q'.1) (m q'.1) (y q'.1) q'.2
              ∂((ζ : FiniteMeasure (TimeInterval T × V)) : Measure (TimeInterval T × V))‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ ≤ ‖q.1‖ + ∫ τ in (0 : ℝ)..s.1,
            A * (1 + Φ q τ + momentNorm p (m (clampTime hT.le τ)) + ‖y (clampTime hT.le τ)‖) :=
          add_le_add le_rfl hstep
      _ = ‖q.1‖ + B + A * ∫ τ in (0 : ℝ)..s.1, Φ q τ := by
          rw [hsplit]
          ring
  have hmink : eLpNorm (fun q ↦ ‖A * ∫ τ in (0 : ℝ)..s.1, Φ q τ‖ₑ) p αM ≤
      ENNReal.ofReal (A * ∫ τ in (0 : ℝ)..s.1, momentNorm p (m (clampTime hT.le τ))) := by
    have hsmul : eLpNorm (fun q ↦ ‖A * ∫ τ in (0 : ℝ)..s.1, Φ q τ‖ₑ) p αM =
        ENNReal.ofReal A * eLpNorm (fun q ↦ ‖∫ τ in (0 : ℝ)..s.1, Φ q τ‖ₑ) p αM := by
      have hp1_nn : 0 ≤ p.toReal := by linarith
      have hmeas_int : AEStronglyMeasurable (fun q ↦ ‖∫ τ in (0 : ℝ)..s.1, Φ q τ‖ₑ) αM := by
        have hsm : Measurable (fun q ↦ ∫ τ in (0 : ℝ)..s.1, Φ q τ) := by
          simp_rw [intervalIntegral.integral_of_le s.2.1]
          exact hΦ_meas.stronglyMeasurable.integral_prod_right.measurable
        exact (continuous_eNorm.measurable.comp hsm).aestronglyMeasurable
      have hmeas_mul : AEStronglyMeasurable
          (fun q ↦ ‖A * ∫ τ in (0 : ℝ)..s.1, Φ q τ‖ₑ) αM := by
        have hsm : Measurable (fun q ↦ A * ∫ τ in (0 : ℝ)..s.1, Φ q τ) := by
          simp_rw [intervalIntegral.integral_of_le s.2.1]
          exact measurable_const.mul hΦ_meas.stronglyMeasurable.integral_prod_right.measurable
        exact (continuous_eNorm.measurable.comp hsm).aestronglyMeasurable
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hmeas_mul,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hmeas_int]
      simp only [eNorm_eNorm]
      have hcongr : (∫⁻ q, ‖A * ∫ τ in (0 : ℝ)..s.1, Φ q τ‖ₑ ^ p.toReal ∂αM) =
          ∫⁻ q, ENNReal.ofReal A ^ p.toReal * ‖∫ τ in (0 : ℝ)..s.1, Φ q τ‖ₑ ^ p.toReal ∂αM := by
        refine lintegral_congr fun q ↦ ?_
        simp only [eNorm_mul, Real.eNorm_eq_ofReal hA,
          ENNReal.mul_rpow_of_nonneg _ _ hp1_nn]
      rw [hcongr, lintegral_const_mul'' _ (hmeas_int.aemeasurable.pow_const p.toReal),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, mul_one_div_cancel (by linarith), ENNReal.rpow_one]
    have hcont_mc : Continuous (fun τ : ℝ ↦ momentNorm p (m (clampTime hT.le τ))) :=
      hcont_m.comp (continuous_clampTime hT.le)
    rw [hsmul, ENNReal.ofReal_mul hA, intervalIntegral.integral_of_le s.2.1,
      ofReal_integral_eq_lintegral_ofReal hcont_mc.integrableOn_Ioc
        (ae_of_all _ fun τ ↦ momentNorm_nonneg p _)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (eLpNorm_intervalIntegral_le hp0 hp hp1 s.2.1 hΦ_meas
      (fun _ _ ↦ norm_nonneg _) hΦ_cont).trans ?_
    refine le_of_eq (setLIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_)
    have hΦ_enorm : (fun ω ↦ ‖Φ ω τ‖ₑ) = (fun q ↦ ‖T₀ q (clampTime hT.le τ)‖ₑ) := by
      funext ω
      simp only [Φ, Real.eNorm_eq_ofReal (norm_nonneg _), ofReal_norm]
    rw [hΦ_enorm]
    exact hm_eLpNorm (clampTime hT.le τ)
  have hq1_norm : eLpNorm (fun q : StateSpace d × RelaxedControl T U ↦ ‖q.1‖ₑ)
      p αM = ENNReal.ofReal (momentNorm p m₀) := by
    have hfst : αM.map Prod.fst = ((m₀ : ProbabilityMeasure (StateSpace d)) : Measure _) :=
      congrArg ProbabilityMeasure.toMeasure α.fst_eq
    have h1 : eLpNorm (fun q : StateSpace d × RelaxedControl T U ↦ ‖q.1‖ₑ) p αM =
        eLpNorm (fun x : StateSpace d ↦ ‖x‖ₑ) p (αM.map Prod.fst) := by
      rw [eLpNorm_map_measure (by fun_prop) measurable_fst.aemeasurable]
      rfl
    rw [h1, hfst, eLpNorm_norm_eq_ofReal_momentNorm m₀]
  have hm_enorm : eLpNorm (fun q ↦ ‖T₀ q s‖ₑ) p αM ≤
      ENNReal.ofReal (momentNorm p m₀ + B +
        A * ∫ τ in (0 : ℝ)..s.1, momentNorm p (m (clampTime hT.le τ))) := by
    have hmeas_lhs : AEStronglyMeasurable
        (fun q : StateSpace d × RelaxedControl T U ↦ ‖T₀ q s‖ₑ) αM :=
      (continuous_eNorm.measurable.comp
        ((continuous_evalAt s).measurable.comp hT₀_meas)).aestronglyMeasurable
    have hdom : eLpNorm (fun q ↦ ‖T₀ q s‖ₑ) p αM ≤
        eLpNorm (fun q ↦ ‖q.1‖ₑ + ENNReal.ofReal B + ‖A * ∫ τ in (0 : ℝ)..s.1, Φ q τ‖ₑ)
          p αM := by
      refine eLpNorm_mono_eNorm hmeas_lhs fun q ↦ ?_
      have hI_nn : 0 ≤ A * ∫ τ in (0 : ℝ)..s.1, Φ q τ :=
        mul_nonneg hA (intervalIntegral.integral_nonneg s.2.1 fun τ _ ↦ norm_nonneg _)
      rw [eNorm_eNorm, eNorm_eq_self, Real.eNorm_eq_ofReal hI_nn]
      calc ‖T₀ q s‖ₑ
          ≤ ENNReal.ofReal (‖q.1‖ + B + A * ∫ τ in (0 : ℝ)..s.1, Φ q τ) := by
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hpoint q)
        _ = ‖q.1‖ₑ + ENNReal.ofReal B +
              ENNReal.ofReal (A * ∫ τ in (0 : ℝ)..s.1, Φ q τ) := by
            rw [ENNReal.ofReal_add (add_nonneg (norm_nonneg _) hB_nn) hI_nn,
              ENNReal.ofReal_add (norm_nonneg _) hB_nn, ofReal_norm]
    have hB_norm : eLpNorm (fun _ : StateSpace d × RelaxedControl T U ↦ ENNReal.ofReal B)
        p αM = ENNReal.ofReal B := by
      rw [eLpNorm_const (ENNReal.ofReal B) hp0 (IsProbabilityMeasure.ne_zero αM),
        measure_univ, ENNReal.one_rpow, mul_one, eNorm_eq_self]
    have htri1 : eLpNorm (fun q ↦ ‖q.1‖ₑ + ENNReal.ofReal B +
          ‖A * ∫ τ in (0 : ℝ)..s.1, Φ q τ‖ₑ) p αM ≤
        eLpNorm (fun q ↦ ‖q.1‖ₑ + ENNReal.ofReal B) p αM +
          eLpNorm (fun q ↦ ‖A * ∫ τ in (0 : ℝ)..s.1, Φ q τ‖ₑ) p αM :=
      @eLpNorm_add_le _ ℝ≥0∞ _ _ _ p αM
        (fun q ↦ ‖q.1‖ₑ + ENNReal.ofReal B)
        (fun q ↦ ‖A * ∫ τ in (0 : ℝ)..s.1, Φ q τ‖ₑ) _ Fact.out
    have htri2 : eLpNorm (fun q ↦ ‖q.1‖ₑ + ENNReal.ofReal B) p αM ≤
        eLpNorm (fun q ↦ ‖q.1‖ₑ) p αM +
          eLpNorm (fun _ ↦ ENNReal.ofReal B) p αM :=
      @eLpNorm_add_le _ ℝ≥0∞ _ _ _ p αM
        (fun q ↦ ‖q.1‖ₑ) (fun _ ↦ ENNReal.ofReal B) _ Fact.out
    calc eLpNorm (fun q ↦ ‖T₀ q s‖ₑ) p αM
        ≤ eLpNorm (fun q ↦ ‖q.1‖ₑ + ENNReal.ofReal B +
            ‖A * ∫ τ in (0 : ℝ)..s.1, Φ q τ‖ₑ) p αM := hdom
      _ ≤ eLpNorm (fun q ↦ ‖q.1‖ₑ) p αM +
            eLpNorm (fun _ ↦ ENNReal.ofReal B) p αM +
            eLpNorm (fun q ↦ ‖A * ∫ τ in (0 : ℝ)..s.1, Φ q τ‖ₑ) p αM :=
          htri1.trans (add_le_add htri2 le_rfl)
      _ ≤ ENNReal.ofReal (momentNorm p m₀) + ENNReal.ofReal B +
            ENNReal.ofReal (A * ∫ τ in (0 : ℝ)..s.1, momentNorm p (m (clampTime hT.le τ))) :=
          add_le_add (by rw [hq1_norm, hB_norm]) hmink
      _ = ENNReal.ofReal (momentNorm p m₀ + B +
            A * ∫ τ in (0 : ℝ)..s.1, momentNorm p (m (clampTime hT.le τ))) := by
          rw [← ENNReal.ofReal_add (momentNorm_nonneg p m₀) hB_nn,
            ← ENNReal.ofReal_add (add_nonneg (momentNorm_nonneg p m₀) hB_nn)
              (mul_nonneg hA (intervalIntegral.integral_nonneg s.2.1
                fun τ _ ↦ momentNorm_nonneg p _))]
  have hm_toReal : momentNorm p (m s) ≤ momentNorm p m₀ + B +
      A * ∫ τ in (0 : ℝ)..s.1, momentNorm p (m (clampTime hT.le τ)) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm_enorm
    rw [hm_eLpNorm s, ENNReal.toReal_ofReal (momentNorm_nonneg p (m s)),
      ENNReal.toReal_ofReal (add_nonneg (add_nonneg (momentNorm_nonneg p m₀) hB_nn)
        (mul_nonneg hA (intervalIntegral.integral_nonneg s.2.1
          fun τ _ ↦ momentNorm_nonneg p _)))] at h1
    exact h1
  have hcont_1 : Continuous (fun τ : ℝ ↦
      1 + momentNorm p (m (clampTime hT.le τ)) + ‖y (clampTime hT.le τ)‖) :=
    (continuous_const.add (hcont_m.comp (continuous_clampTime hT.le))).add
      (hcont_y.comp (continuous_clampTime hT.le))
  have hcont_2 : Continuous (fun τ : ℝ ↦ momentNorm p (m (clampTime hT.le τ))) :=
    hcont_m.comp (continuous_clampTime hT.le)
  have hcomb : B + A * ∫ τ in (0 : ℝ)..s.1, momentNorm p (m (clampTime hT.le τ)) =
      A * ∫ τ in (0 : ℝ)..s.1,
        (1 + 2 * momentNorm p (m (clampTime hT.le τ)) + ‖y (clampTime hT.le τ)‖) := by
    dsimp only [B]
    rw [← mul_add, ← intervalIntegral.integral_add (hcont_1.intervalIntegrable _ _)
      (hcont_2.intervalIntegrable _ _)]
    congr 1
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    ring
  linarith

/-- Gronwall bound for any motion `(m, y)` under `f ∈ SLLL₀[A]` and `g ∈ SLLL⁰[A]`:
`‖y t‖ + momentNorm p (m t) ≤ (1 + ‖y₀‖ + momentNorm p m₀) * exp (3 * A * t.1) ≤ growthBound ...`.
-/
theorem growthBound_of_isMotion {T A : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {d d' : ℕ} {U V : Type*}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    (hT : 0 < T) (hA : 0 ≤ A)
    {f : MinorDynamics T p d d' U V} {g : MajorDynamics T p d d' V}
    (hf : IsSLLL0 A f) (hg : IsSLLL0Major A g)
    {m₀ : WassSpace p d} {y₀ : StateSpace d'}
    {α : MinorControlDist T p d U m₀} {ζ : RelaxedControl T V}
    {m : C(TimeInterval T, WassSpace p d)} {y : CurveSpace T d'}
    (hmot : IsMotion f g m₀ y₀ α ζ m y) (t : TimeInterval T) :
    ‖y t‖ + momentNorm p (m t) ≤
      (1 + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * t.1) ∧
    ‖y t‖ + momentNorm p (m t) ≤
      growthBound ‖y₀‖ (momentNorm p m₀) A T := by
  obtain ⟨χ, hy_traj, hm_eval, T₀, hT₀_meas, hT₀_traj, hχ_eq⟩ := hmot
  let u : ℝ → ℝ := fun τ ↦ ‖y (clampTime hT.le τ)‖ + momentNorm p (m (clampTime hT.le τ))
  have hcont_m : Continuous (fun r : TimeInterval T ↦ momentNorm p (m r)) := by
    simp_rw [momentNorm_eq_dist_dirac]
    exact continuous_const.dist m.continuous
  have hcont_y : Continuous (fun r : TimeInterval T ↦ ‖y r‖) := continuous_norm.comp y.continuous
  have hu_cont : Continuous u := (hcont_y.add hcont_m).comp (continuous_clampTime hT.le)
  have hy_bound : ∀ s : TimeInterval T,
      ‖y s‖ ≤ ‖y₀‖ + A * ∫ τ in (0 : ℝ)..s.1,
        (1 + ‖y (clampTime hT.le τ)‖ + momentNorm p (m (clampTime hT.le τ))) := by
    intro s
    rw [hy_traj s]
    have hcont_g : Continuous (fun q : TimeInterval T × V ↦ g.g q.1 (y q.1) (m q.1) q.2) :=
      g.continuous_g.comp (continuous_fst.prodMk ((y.continuous.comp continuous_fst).prodMk
        ((m.continuous.comp continuous_fst).prodMk continuous_snd)))
    have hcont_M : Continuous (fun r : TimeInterval T ↦ A * (1 + ‖y r‖ + momentNorm p (m r))) :=
      continuous_const.mul ((continuous_const.add hcont_y).add hcont_m)
    calc ‖y₀ + ∫ q in {q | q.1.1 ≤ s.1}, g.g q.1 (y q.1) (m q.1) q.2
            ∂((ζ : FiniteMeasure (TimeInterval T × V)) : Measure (TimeInterval T × V))‖
        ≤ ‖y₀‖ + ‖∫ q in {q | q.1.1 ≤ s.1}, g.g q.1 (y q.1) (m q.1) q.2
            ∂((ζ : FiniteMeasure (TimeInterval T × V)) : Measure (TimeInterval T × V))‖ :=
          norm_add_le _ _
      _ ≤ ‖y₀‖ + ∫ τ in (0 : ℝ)..s.1,
            A * (1 + ‖y (clampTime hT.le τ)‖ + momentNorm p (m (clampTime hT.le τ))) :=
          add_le_add le_rfl (norm_setIntegral_relaxedControl_le hT.le ζ s hcont_g hcont_M
            fun q ↦ hg.1 q.1 (y q.1) (m q.1) q.2)
      _ = ‖y₀‖ + A * ∫ τ in (0 : ℝ)..s.1,
            (1 + ‖y (clampTime hT.le τ)‖ + momentNorm p (m (clampTime hT.le τ))) := by
          rw [intervalIntegral.integral_const_mul]
  have hm_map : ∀ r : TimeInterval T,
      ((m r : ProbabilityMeasure (StateSpace d)) : Measure _) =
        (((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) :
          Measure (StateSpace d × RelaxedControl T U)).map fun q ↦ T₀ q r) := by
    intro r
    rw [hm_eval r, hχ_eq, Measure.map_map (continuous_evalAt r).measurable hT₀_meas]
    rfl
  have hm_bound := momentNorm_isMotion_le hp0 hp hT hA hf hT₀_meas hT₀_traj hm_map
  let w : ℝ → ℝ := fun τ ↦ 1 + u τ
  have hw_cont : Continuous w := continuous_const.add hu_cont
  have hw_gron : ∀ r ∈ Set.Icc (0 : ℝ) T,
      w r ≤ (1 + ‖y₀‖ + momentNorm p m₀) + (3 * A) * ∫ τ in (0 : ℝ)..r, w τ := by
    intro r hr
    let r' : TimeInterval T := ⟨r, hr⟩
    have hwr : w r = 1 + ‖y r'‖ + momentNorm p (m r') := by
      simp only [w, u, r', clampTime_of_mem hT.le hr]
      ring
    rw [hwr]
    have h1 := hy_bound r'
    have h2 := hm_bound r'
    have hint1 : Continuous (fun τ : ℝ ↦
        1 + ‖y (clampTime hT.le τ)‖ + momentNorm p (m (clampTime hT.le τ))) :=
      (continuous_const.add (hcont_y.comp (continuous_clampTime hT.le))).add
        (hcont_m.comp (continuous_clampTime hT.le))
    have hint2 : Continuous (fun τ : ℝ ↦
        1 + 2 * momentNorm p (m (clampTime hT.le τ)) + ‖y (clampTime hT.le τ)‖) :=
      (continuous_const.add (continuous_const.mul (hcont_m.comp (continuous_clampTime hT.le)))).add
        (hcont_y.comp (continuous_clampTime hT.le))
    have hint_le : A * (∫ τ in (0 : ℝ)..r,
        (1 + ‖y (clampTime hT.le τ)‖ + momentNorm p (m (clampTime hT.le τ)))) +
        A * (∫ τ in (0 : ℝ)..r,
          (1 + 2 * momentNorm p (m (clampTime hT.le τ)) + ‖y (clampTime hT.le τ)‖)) ≤
        (3 * A) * ∫ τ in (0 : ℝ)..r, w τ := by
      have hadd := intervalIntegral.integral_add (hint1.intervalIntegrable (μ := volume) 0 r)
        (hint2.intervalIntegrable (μ := volume) 0 r)
      rw [← mul_add, ← hadd]
      have hmul : (3 * A) * ∫ τ in (0 : ℝ)..r, w τ =
          A * ∫ τ in (0 : ℝ)..r, (3 * w τ) := by
        rw [intervalIntegral.integral_const_mul]
        ring
      rw [hmul]
      refine mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_on hr.1
          ((hint1.add hint2).intervalIntegrable (μ := volume) 0 r)
          ((continuous_const.mul hw_cont).intervalIntegrable (μ := volume) 0 r) fun τ _ ↦ ?_) hA
      dsimp only [w, u]
      have hm_nn := momentNorm_nonneg p (m (clampTime hT.le τ))
      have hy_nn := norm_nonneg (y (clampTime hT.le τ))
      linarith
    linarith
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral
    hw_cont.continuousOn (by linarith) hw_gron t.1 t.2
  have hwt : w t.1 = 1 + ‖y t‖ + momentNorm p (m t) := by
    simp only [w, u, clampTime_of_mem hT.le t.2]
    ring
  rw [hwt] at hgron
  simp only [sub_zero] at hgron
  have hfirst : ‖y t‖ + momentNorm p (m t) ≤
      (1 + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * t.1) := by linarith
  refine ⟨hfirst, hfirst.trans ?_⟩
  change (1 + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * t.1) ≤
    (1 + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ?_
  · nlinarith [t.2.2]
  · have hm0_nn := momentNorm_nonneg p m₀
    have hy0_nn := norm_nonneg y₀
    linarith

end MotionGrowthBound

end Papers.arxiv_2212_05736
