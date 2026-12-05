module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Paštéka, "Metrics on N and the
   distribution of sequences", arXiv:2205.15365, https://arxiv.org/abs/2205.15365. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Completion
public import Papers.arxiv_2205_15365.AsymptoticDensity
public import Papers.arxiv_2205_15365.Distribution
public import Papers.arxiv_2205_15365.MetricSpaceUD
public import Papers.arxiv_2205_15365.MeasureDensity

import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Natural Metrics, Naturally Continuous Sequences, and Characterization of Naturality

Formalization of Sections 4–5 (lines 584–872) of Milan Paštéka,
*Metrics on $\mathbb{N}$ and the distribution of sequences* (`arXiv:2205.15365v1`), under standard
Lean axioms.

## Main declarations and source correspondence

All items correspond to `main.tex` (Sections 4–5, lines 584–872):
- Completion Borel/compact/`MeasureDensitySpace` helpers: `completionMeasurableSpace`,
  `compactSpace_completion_of_totallyBounded`, `naturalMeasureDensitySpace`.
- Natural measures and metrics (586–596): `IsNaturalMeasure`, `IsNaturalMetric`,
  `isSeqUniformlyContinuous_coe_iff_uniformContinuous`.
- Measure-density inequalities (`\ref{ineq}`, `\ref{asympdens}`, 602–625):
  `upperAsymptoticDensity_le_measureOuterDensity`,
  `mem_asymptoticDensitySystem_of_mem_measureDensityMeasurable` (and `_of_isNaturalMeasure`).
- Naturally continuous sequences (`\ref{wadf}`, 628–645): `IsNaturallyContinuous`,
  `bddRange_of_isNaturallyContinuous`, `hasWeakAsymptoticDistFun_of_isNaturallyContinuous`,
  `strictMonoOn_of_hasWeakAsymptoticDistFun_of_isNaturallyContinuous`.
- Distribution functions (`\ref{equivalenceI}`, `\ref{densint}`, `\ref{cadf1}`, 650–678):
  `hasAsymptoticDistFun_iff_cdf_seqExt_eq`,
  `mem_measureDensityMeasurable_preimage_Icc_of_isNaturallyContinuous`,
  `exists_continuous_hasAsymptoticDistFun_iff_measure_eq_zero`.
- Mean value, dispersion, Chebyshev (`\ref{mis1}`, `\ref{mis2}`, Point 24, 680–711):
  `hasMeanVal_eq_integral_seqExt`, `meanVal_eq_integral_seqExt`, `dispersion_eq_integral_seqExt`,
  `eq_zero_of_measure_one_seqExt_eq_zero`, `seqExt_eq_zero_of_forall_pos_measure_abs_gt_eq_zero`,
  `measureReal_abs_seqExt_sub_meanVal_ge_le`, `dispersion_eq_zero_iff_const`.
- Correlation and regression (Points 25–27, 712–743): `IsJointlyNaturallyContinuous`,
  `IsJointlyNaturallyContinuousFamily`, `corrCoeff`, `regSlope`, `regIntercept`,
  `dispersion_sub_reg_eq`, `corrCoeff_eq_one_iff`,
  `eq_iff_meanVal_sq_eq_of_jointlyNaturallyContinuous`,
  `eq_of_same_weakAsymptoticDistFun_of_meanVal_mul`.
- Characterizations of naturality (Section 5, `\ref{natural}`, `\ref{natural1}`, 745–872):
  `IsStronglyPositiveOn`, `isNaturalMetric_iff_exists_meanVal_and_pos_of_closedBall`,
  `isNaturalMetric_iff_ball_density_and_partition`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology Uniformity CompactlySupported

namespace Papers.arxiv_2205_15365

/-! ### Completion Infrastructure and Cesàro Mean Helpers -/

/-- The Borel measurable space on the completion of `(ℕ+, d)`. -/
@[reducible]
def completionMeasurableSpace (d : MetricSpace ℕ+) :
    MeasurableSpace (@UniformSpace.Completion ℕ+ d.toUniformSpace) :=
  @borel (@UniformSpace.Completion ℕ+ d.toUniformSpace)
    (@UniformSpace.toTopologicalSpace _
      (@UniformSpace.Completion.uniformSpace ℕ+ d.toUniformSpace))

/-- If `(ℕ+, d)` is totally bounded, its completion is compact. -/
theorem compactSpace_completion_of_totallyBounded (d : MetricSpace ℕ+)
    (hd : @TotallyBounded ℕ+ d.toUniformSpace Set.univ) :
    let _ := d; CompactSpace (UniformSpace.Completion ℕ+) := by
  let _ := d
  rw [← isCompact_univ_iff, isCompact_iff_totallyBounded_isComplete]
  refine ⟨?_, isComplete_univ⟩
  rw [show (Set.univ : Set (UniformSpace.Completion ℕ+)) =
      closure (((↑) : ℕ+ → UniformSpace.Completion ℕ+) '' Set.univ) by
    rw [Set.image_univ, UniformSpace.Completion.denseRange_coe.closure_range]]
  exact totallyBounded_closure.mpr
    ((_root_.totallyBounded_image_iff (UniformSpace.Completion.isUniformInducing_coe ℕ+)).mpr hd)

/-- Package a probability measure on the completion of totally bounded `(ℕ+, d)` as a
`MeasureDensitySpace`. -/
def naturalMeasureDensitySpace (d : MetricSpace ℕ+)
    (hd : @TotallyBounded ℕ+ d.toUniformSpace Set.univ)
    (P : @Measure (@UniformSpace.Completion ℕ+ d.toUniformSpace)
      (completionMeasurableSpace d))
    (hP : @IsProbabilityMeasure _ (completionMeasurableSpace d) P) :
    let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
    let _ := completionMeasurableSpace d
    have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
    MeasureDensitySpace (@UniformSpace.Completion ℕ+ d.toUniformSpace) :=
  let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
  let _ := completionMeasurableSpace d
  have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
  { P := P, isProb := hP, emb := (↑), denseRange_emb := UniformSpace.Completion.denseRange_coe }

private lemma hasMeanVal_const (c : ℝ) : hasMeanVal (fun _ : ℕ+ ↦ c) c :=
  tendsto_const_nhds.congr'
    (eventually_atTop.mpr ⟨1, fun _ hN ↦ (cesaroAvg_const (c := c) hN).symm⟩)

private lemma hasMeanVal.add {u v : ℕ+ → ℝ} {a b : ℝ}
    (hu : hasMeanVal u a) (hv : hasMeanVal v b) : hasMeanVal (fun n ↦ u n + v n) (a + b) :=
  (Tendsto.add hu hv).congr' (Eventually.of_forall fun N ↦ (cesaroAvg_add u v N).symm)

private lemma hasMeanVal.sub {u v : ℕ+ → ℝ} {a b : ℝ}
    (hu : hasMeanVal u a) (hv : hasMeanVal v b) : hasMeanVal (fun n ↦ u n - v n) (a - b) :=
  (Tendsto.sub hu hv).congr' (Eventually.of_forall fun N ↦ (cesaroAvg_sub u v N).symm)

private lemma hasMeanVal.const_mul (c : ℝ) {u : ℕ+ → ℝ} {a : ℝ} (hu : hasMeanVal u a) :
    hasMeanVal (fun n ↦ c * u n) (c * a) :=
  (Tendsto.const_mul c hu).congr' (Eventually.of_forall fun N ↦ (cesaroAvg_smul c u N).symm)

private lemma hasMeanVal.mono {u v : ℕ+ → ℝ} {a b : ℝ}
    (hu : hasMeanVal u a) (hv : hasMeanVal v b) (hle : ∀ n, u n ≤ v n) : a ≤ b :=
  le_of_tendsto_of_tendsto hu hv (Eventually.of_forall (cesaroAvg_mono hle))

private lemma cesaroAvg_finset_sum {ι : Type*} (I : Finset ι) (f : ι → ℕ+ → ℝ) (N : ℕ) :
    cesaroAvg (fun n ↦ ∑ i ∈ I, f i n) N = ∑ i ∈ I, cesaroAvg (f i) N := by
  simp only [cesaroAvg_def]; rw [Finset.sum_comm, Finset.mul_sum]

private lemma tendsto_finset_sum_real {ι α : Type*} {L : Filter α} (s : Finset ι)
    (u : ι → α → ℝ) (l : ι → ℝ) (hu : ∀ i ∈ s, Tendsto (u i) L (𝓝 (l i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, u i a) L (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hu a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

private lemma dispersion_eq_meanVal (v : ℕ+ → ℝ) :
    dispersion v = meanVal (fun n ↦ (v n - meanVal v) ^ 2) := rfl

private lemma exists_mem_Ioo_notMem_countable {C : Set ℝ} (hC : C.Countable)
    {a b : ℝ} (hab : a < b) : ∃ t ∈ Set.Ioo a b, t ∉ C := by
  have hdiff := measure_sdiff_null (s := Set.Ioo a b) (Set.Countable.measure_zero hC volume)
  have hlen : 0 < volume (Set.Ioo a b) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  rw [← hdiff] at hlen
  obtain ⟨t, ht1, ht2⟩ := nonempty_of_measure_ne_zero hlen.ne'
  exact ⟨t, ht1, ht2⟩

/-! ### Natural Measures and Natural Metrics -/

/-- A Borel probability measure `P` on the completion of `(ℕ+, d)` is *natural* if the canonical
sequence of positive integers is uniformly distributed with respect to `P` and every nonempty open
set has positive `P`-measure. -/
def IsNaturalMeasure (d : MetricSpace ℕ+)
    (P : @Measure (@UniformSpace.Completion ℕ+ d.toUniformSpace)
      (completionMeasurableSpace d)) : Prop :=
  let _ := d; let _ := completionMeasurableSpace d
  IsProbabilityMeasure P ∧ IsUniformlyDistributedIn ((↑) : ℕ+ → UniformSpace.Completion ℕ+) P ∧
    ∀ U : Set (UniformSpace.Completion ℕ+), IsOpen U → U.Nonempty → 0 < P U

/-- Definitional unfolding of `IsNaturalMeasure`. -/
lemma isNaturalMeasure_def (d : MetricSpace ℕ+)
    (P : @Measure (@UniformSpace.Completion ℕ+ d.toUniformSpace)
      (completionMeasurableSpace d)) :
    let _ := d; let _ := completionMeasurableSpace d
    IsNaturalMeasure d P ↔
      IsProbabilityMeasure P ∧ IsUniformlyDistributedIn ((↑) : ℕ+ → UniformSpace.Completion ℕ+) P ∧
        ∀ U : Set (UniformSpace.Completion ℕ+), IsOpen U → U.Nonempty → 0 < P U := Iff.rfl

/-- A metric `d` on `ℕ+` is *natural* if `(ℕ+, d)` is totally bounded and its completion admits
a natural measure. -/
def IsNaturalMetric (d : MetricSpace ℕ+) : Prop :=
  @TotallyBounded ℕ+ d.toUniformSpace Set.univ ∧
    ∃ P : @Measure (@UniformSpace.Completion ℕ+ d.toUniformSpace)
      (completionMeasurableSpace d), IsNaturalMeasure d P

/-- Definitional unfolding of `IsNaturalMetric`. -/
lemma isNaturalMetric_def (d : MetricSpace ℕ+) :
    IsNaturalMetric d ↔ @TotallyBounded ℕ+ d.toUniformSpace Set.univ ∧
      ∃ P : @Measure (@UniformSpace.Completion ℕ+ d.toUniformSpace)
        (completionMeasurableSpace d), IsNaturalMeasure d P := Iff.rfl

/-- Sequential uniform continuity along `Completion.coe'` coincides with uniform continuity on
`(ℕ+, d)`. -/
theorem isSeqUniformlyContinuous_coe_iff_uniformContinuous (d : MetricSpace ℕ+) (v : ℕ+ → ℝ) :
    let _ := d
    IsSeqUniformlyContinuous ((↑) : ℕ+ → UniformSpace.Completion ℕ+) v ↔
      @UniformContinuous ℕ+ ℝ d.toUniformSpace _ v := by
  let _ := d; rw [Metric.uniformContinuous_iff]
  constructor
  · intro hv ε hε; obtain ⟨δ, hδ, h⟩ := hv ε hε
    exact ⟨δ, hδ, fun {m n} hmn ↦ Real.dist_eq _ _ ▸
      h m n (by simpa [UniformSpace.Completion.dist_eq] using hmn)⟩
  · intro hv ε hε; obtain ⟨δ, hδ, h⟩ := hv ε hε
    exact ⟨δ, hδ, fun m n hmn ↦ Real.dist_eq _ _ ▸
      h (by simpa [UniformSpace.Completion.dist_eq] using hmn)⟩

/-! ### Section 4: Measure-Density Inequalities -/

/-- Upper asymptotic density is bounded above by outer measure density whenever the embedding
`X.emb` is uniformly distributed with respect to `X.P`. -/
theorem upperAsymptoticDensity_le_measureOuterDensity {M : Type*} [MetricSpace M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M] (X : MeasureDensitySpace M)
    (hUD : IsUniformlyDistributedIn X.emb X.P) (S : Set ℕ+) :
    upperAsymptoticDensity S ≤ measureOuterDensity X S := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have _ : IsProbabilityMeasure X.P := X.isProb
  have _ : X.P.WeaklyRegular := weaklyRegular_of_metric_probabilityMeasure X.P
  let K : Set M := closure (X.emb '' S)
  have hK_ne_top : X.P K ≠ ⊤ := measure_ne_top X.P K
  obtain ⟨V, hKV, hV_open, hPV⟩ := K.exists_isOpen_lt_add hK_ne_top (ENNReal.ofReal_pos.mpr hε).ne'
  have hPV_real : X.P.real V < measureOuterDensity X S + ε := by
    rw [measureOuterDensity_def]
    have hlt := ENNReal.toReal_strict_mono
      (ENNReal.add_ne_top.mpr ⟨hK_ne_top, ENNReal.ofReal_ne_top⟩) hPV
    rwa [ENNReal.toReal_add hK_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at hlt
  have hball_pc : ∀ x ∈ K, ∃ r > 0,
      Metric.ball x r ⊆ V ∧ IsPContinuitySet X.P (Metric.ball x r) := fun x hx ↦ by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hV_open x (hKV hx)
    obtain ⟨u, _, hu_bnd, _, hu_pc⟩ := exists_strictMono_tendsto_isPContinuitySet_ball X.P x hr
    exact ⟨u 0, (hu_bnd 0).1, (Metric.ball_subset_ball (hu_bnd 0).2.le).trans hsub, hu_pc 0⟩
  choose r hr_pos hr_sub hr_pc using fun x : K ↦ hball_pc x.1 x.2
  obtain ⟨t, ht⟩ := isClosed_closure.isCompact.elim_finite_subcover
    (fun x : K ↦ Metric.ball x.1 (r x)) (fun _ ↦ Metric.isOpen_ball) fun y hy ↦
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_pos ⟨y, hy⟩)⟩
  let O : Set M := ⋃ x ∈ t, Metric.ball x.1 (r x)
  have hO_pc : IsPContinuitySet X.P O := by
    classical
    change O ∈ {A : Set M | IsPContinuitySet X.P A}
    exact (isSetAlgebra_isPContinuitySet X.P).biUnion_mem t fun x _ ↦ hr_pc x
  have hO_dens := (isUniformlyDistributedIn_iff_forall_isPContinuitySet X.P X.emb).mp hUD O hO_pc
  calc upperAsymptoticDensity S
      ≤ upperAsymptoticDensity (X.emb ⁻¹' O) :=
        upperAsymptoticDensity_mono fun n hn ↦ ht (subset_closure ⟨n, hn, rfl⟩)
    _ = asymptoticDensity (X.emb ⁻¹' O) := (asymptoticDensity_def _).symm
    _ = X.P.real O := hO_dens.2
    _ ≤ X.P.real V := measureReal_mono (Set.iUnion₂_subset fun x _ ↦ hr_sub x)
    _ ≤ measureOuterDensity X S + ε := hPV_real.le

/-- Corollary of `upperAsymptoticDensity_le_measureOuterDensity` for a natural measure `P` on the
completion of `(ℕ+, d)`. -/
theorem upperAsymptoticDensity_le_measureOuterDensity_of_isNaturalMeasure (d : MetricSpace ℕ+)
    (hd : @TotallyBounded ℕ+ d.toUniformSpace Set.univ)
    (P : @Measure (@UniformSpace.Completion ℕ+ d.toUniformSpace)
      (completionMeasurableSpace d))
    (hP : IsNaturalMeasure d P) (S : Set ℕ+) :
    let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
    let _ := completionMeasurableSpace d
    have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
    upperAsymptoticDensity S ≤ measureOuterDensity (naturalMeasureDensitySpace d hd P hP.1) S :=
  let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
  let _ := completionMeasurableSpace d
  have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
  upperAsymptoticDensity_le_measureOuterDensity (naturalMeasureDensitySpace d hd P hP.1) hP.2.1 S

/-- Every $\nu^*$-measurable set has asymptotic density equal to its measure density when `X.emb`
is uniformly distributed with respect to `X.P`. -/
theorem mem_asymptoticDensitySystem_of_mem_measureDensityMeasurable {M : Type*}
    [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (X : MeasureDensitySpace M) (hUD : IsUniformlyDistributedIn X.emb X.P) {S : Set ℕ+}
    (hS : S ∈ measureDensityMeasurable X) :
    S ∈ asymptoticDensitySystem ∧ asymptoticDensity S = measureDensity X S := by
  have h1 := upperAsymptoticDensity_le_measureOuterDensity X hUD S
  have h2 := upperAsymptoticDensity_le_measureOuterDensity X hUD Sᶜ
  have hsum_nu : measureOuterDensity X S + measureOuterDensity X Sᶜ = 1 :=
    (mem_measureDensityMeasurable_iff X S).mp hS
  have hmem : S ∈ asymptoticDensitySystem :=
    (mem_asymptoticDensitySystem_iff_add_le_one S).mpr (by linarith)
  have hsum_d : upperAsymptoticDensity S + upperAsymptoticDensity Sᶜ = 1 := hmem
  refine ⟨hmem, ?_⟩
  rw [asymptoticDensity_def, measureDensity_def]; linarith

/-- Corollary of `mem_asymptoticDensitySystem_of_mem_measureDensityMeasurable` for a natural
measure `P` on the completion of `(ℕ+, d)`. -/
theorem mem_asymptoticDensitySystem_of_mem_measureDensityMeasurable_of_isNaturalMeasure
    (d : MetricSpace ℕ+) (hd : @TotallyBounded ℕ+ d.toUniformSpace Set.univ)
    (P : @Measure (@UniformSpace.Completion ℕ+ d.toUniformSpace)
      (completionMeasurableSpace d))
    (hP : IsNaturalMeasure d P) {S : Set ℕ+} :
    let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
    let _ := completionMeasurableSpace d
    have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
    S ∈ measureDensityMeasurable (naturalMeasureDensitySpace d hd P hP.1) →
    S ∈ asymptoticDensitySystem ∧
      asymptoticDensity S = measureDensity (naturalMeasureDensitySpace d hd P hP.1) S :=
  let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
  let _ := completionMeasurableSpace d
  have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
  fun hS ↦ mem_asymptoticDensitySystem_of_mem_measureDensityMeasurable
    (naturalMeasureDensitySpace d hd P hP.1) hP.2.1 hS

/-! ### Section 4: Naturally Continuous Sequences and Distribution Functions -/

/-- A sequence `v : ℕ+ → ℝ` is *naturally continuous* if it is uniformly continuous with respect
to some natural metric `d` on `ℕ+`. -/
def IsNaturallyContinuous (v : ℕ+ → ℝ) : Prop :=
  ∃ d : MetricSpace ℕ+, IsNaturalMetric d ∧ @UniformContinuous ℕ+ ℝ d.toUniformSpace _ v

/-- Definitional unfolding of `IsNaturallyContinuous`. -/
lemma isNaturallyContinuous_def (v : ℕ+ → ℝ) :
    IsNaturallyContinuous v ↔ ∃ d : MetricSpace ℕ+, IsNaturalMetric d ∧
      @UniformContinuous ℕ+ ℝ d.toUniformSpace _ v := Iff.rfl

/-- Every naturally continuous sequence has bounded range. -/
theorem bddRange_of_isNaturallyContinuous {v : ℕ+ → ℝ} (hv : IsNaturallyContinuous v) :
    BddBelow (Set.range v) ∧ BddAbove (Set.range v) := by
  rcases hv with ⟨d, ⟨hd, P, hP⟩, hv_uc⟩
  let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
  let _ := completionMeasurableSpace d
  have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
  exact bddRange_of_isSeqUniformlyContinuous (naturalMeasureDensitySpace d hd P hP.1)
    ((isSeqUniformlyContinuous_coe_iff_uniformContinuous d v).mpr hv_uc)

private lemma hasWeakAsymptoticDistFun_of_measureDensitySpace {M : Type*} [MetricSpace M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M] (X : MeasureDensitySpace M)
    (hUD : IsUniformlyDistributedIn X.emb X.P) {v : ℕ+ → ℝ}
    (hv_seq : IsSeqUniformlyContinuous X.emb v) :
    ∃ F : ℝ → ℝ, HasWeakAsymptoticDistFun v F := by
  have _ : IsProbabilityMeasure X.P := X.isProb
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := bddRange_of_isSeqUniformlyContinuous X hv_seq
  have hab : ∀ n : ℕ+, v n ∈ Set.Icc a b := fun n ↦ ⟨ha ⟨n, rfl⟩, hb ⟨n, rfl⟩⟩
  let F : ℝ → ℝ := fun x ↦ X.P.real (seqExt X v ⁻¹' Set.Iio x)
  have hweak := hasWeakMeasureDistFun_of_isSeqUniformlyContinuous X hv_seq
  refine ⟨F, ⟨a, ha⟩, ⟨b, hb⟩, hweak.1, fun x ↦ ⟨measureReal_nonneg,
      (measureReal_mono (Set.subset_univ _)).trans (by simp)⟩, ?_, ?_, fun x hx ↦ ?_⟩
  · refine tendsto_const_nhds.congr' (eventually_atBot.mpr ⟨a, fun x hx ↦ ?_⟩)
    have hemp : seqExt X v ⁻¹' Set.Iio x = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦
      (hx.trans (seqExt_mem_Icc X hv_seq hab y).1).not_gt hy
    simp [F, hemp]
  · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨b + 1, fun x hx ↦ ?_⟩)
    have huniv : seqExt X v ⁻¹' Set.Iio x = Set.univ := Set.eq_univ_iff_forall.mpr fun y ↦
      (seqExt_mem_Icc X hv_seq hab y).2.trans_lt (by linarith)
    simp [F, huniv]
  · exact (mem_asymptoticDensitySystem_of_mem_measureDensityMeasurable X hUD
      (hweak.2 x hx).1).imp id fun heq ↦ heq.trans (hweak.2 x hx).2

/-- Every naturally continuous sequence admits a weak asymptotic distribution function. -/
theorem hasWeakAsymptoticDistFun_of_isNaturallyContinuous {v : ℕ+ → ℝ}
    (hv : IsNaturallyContinuous v) : ∃ F : ℝ → ℝ, HasWeakAsymptoticDistFun v F := by
  rcases hv with ⟨d, ⟨hd, P, hP⟩, hv_uc⟩
  let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
  let _ := completionMeasurableSpace d
  have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
  exact hasWeakAsymptoticDistFun_of_measureDensitySpace (naturalMeasureDensitySpace d hd P hP.1)
    hP.2.1 ((isSeqUniformlyContinuous_coe_iff_uniformContinuous d v).mpr hv_uc)

private lemma strictMonoOn_of_measureDensitySpace {M : Type*} [MetricSpace M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M] (X : MeasureDensitySpace M)
    (hUD : IsUniformlyDistributedIn X.emb X.P)
    (hpos : ∀ U : Set M, IsOpen U → U.Nonempty → 0 < X.P U) {v : ℕ+ → ℝ}
    (hv_seq : IsSeqUniformlyContinuous X.emb v) {c d₀ : ℝ}
    (hdense : Set.Icc c d₀ ⊆ closure (Set.range v)) {F : ℝ → ℝ}
    (hF : HasWeakAsymptoticDistFun v F) : StrictMonoOn F (Set.Icc c d₀) := by
  have _ : IsProbabilityMeasure X.P := X.isProb
  let G : ℝ → ℝ := fun x ↦ X.P.real (seqExt X v ⁻¹' Set.Iio x)
  have hG_weak := hasWeakMeasureDistFun_of_isSeqUniformlyContinuous X hv_seq
  let C : Set ℝ := {x | ¬ ContinuousAt F x} ∪ {x | ¬ ContinuousAt G x}
  have hC_count : C.Countable :=
    hF.2.2.1.countable_not_continuousAt.union hG_weak.1.countable_not_continuousAt
  intro x₁ hx₁ x₂ hx₂ hx12
  obtain ⟨x', hx'_mem, hx'_cont⟩ :=
    exists_mem_Ioo_notMem_countable hC_count (by linarith : x₁ < (x₁ + x₂) / 2)
  obtain ⟨x'', hx''_mem, hx''_cont⟩ :=
    exists_mem_Ioo_notMem_countable hC_count (by linarith : (x₁ + x₂) / 2 < x₂)
  have hx'x'' : x' < x'' := hx'_mem.2.trans hx''_mem.1
  have hFG_eq : ∀ t : ℝ, t ∉ C → F t = G t := fun t ht ↦ by
    have hFt := hF.2.2.2.2.2.2 t (not_not.mp fun h ↦ ht (Or.inl h))
    have hGt := hG_weak.2 t (not_not.mp fun h ↦ ht (Or.inr h))
    exact hFt.2.symm.trans
      ((mem_asymptoticDensitySystem_of_mem_measureDensityMeasurable X hUD hGt.1).2.trans hGt.2)
  have hm₀_Icc : (x' + x'') / 2 ∈ Set.Icc c d₀ :=
    ⟨by linarith [hx₁.1, hx'_mem.1, hx'x''], by linarith [hx₂.2, hx''_mem.2, hx'x'']⟩
  obtain ⟨_, _, n, rfl⟩ := mem_closure_iff.mp (hdense hm₀_Icc) (Set.Ioo x' x'') isOpen_Ioo
    ⟨by linarith, by linarith⟩
  let U : Set M := seqExt X v ⁻¹' Set.Ioo x' x''
  have hU_open : IsOpen U := isOpen_Ioo.preimage (continuous_seqExt X hv_seq)
  have hU_real_pos : 0 < X.P.real U := ENNReal.toReal_pos
    (hpos U hU_open ⟨X.emb n, by rwa [Set.mem_preimage, seqExt_apply_emb X hv_seq n]⟩).ne'
    (measure_ne_top X.P U)
  have hU_sub : U ⊆ seqExt X v ⁻¹' Set.Iio x'' \ seqExt X v ⁻¹' Set.Iio x' := fun _ hy ↦
    ⟨hy.2, not_lt.mpr hy.1.le⟩
  have hdiff : G x'' - G x' =
      X.P.real (seqExt X v ⁻¹' Set.Iio x'' \ seqExt X v ⁻¹' Set.Iio x') :=
    (measureReal_sdiff (Set.preimage_mono (Set.Iio_subset_Iio hx'x''.le))
      ((measurable_seqExt X hv_seq) measurableSet_Iio) (measure_ne_top X.P _)).symm
  have hG_lt : G x' < G x'' := by
    linarith [measureReal_mono (μ := X.P) hU_sub (measure_ne_top X.P _)]
  linarith [hFG_eq x' hx'_cont, hFG_eq x'' hx''_cont,
    hF.2.2.1 hx'_mem.1.le, hF.2.2.1 hx''_mem.2.le]

/-- If a naturally continuous sequence `v` is dense in `[c, d₀]`, then every weak asymptotic
distribution function of `v` is strictly increasing on `[c, d₀]`. -/
theorem strictMonoOn_of_hasWeakAsymptoticDistFun_of_isNaturallyContinuous {v : ℕ+ → ℝ}
    (hv : IsNaturallyContinuous v) {c d₀ : ℝ}
    (hdense : Set.Icc c d₀ ⊆ closure (Set.range v)) {F : ℝ → ℝ}
    (hF : HasWeakAsymptoticDistFun v F) : StrictMonoOn F (Set.Icc c d₀) := by
  rcases hv with ⟨d, ⟨hd, P, hP⟩, hv_uc⟩
  let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
  let _ := completionMeasurableSpace d
  have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
  exact strictMonoOn_of_measureDensitySpace (naturalMeasureDensitySpace d hd P hP.1) hP.2.1 hP.2.2
    ((isSeqUniformlyContinuous_coe_iff_uniformContinuous d v).mpr hv_uc) hdense hF

/-- A `d`-uniformly continuous sequence `v` with respect to a natural measure `P` has a
continuous asymptotic distribution function `F` if and only if the continuous extension `seqExt X v`
has distribution function `F` under `P`. -/
theorem hasAsymptoticDistFun_iff_cdf_seqExt_eq (d : MetricSpace ℕ+)
    (hd : @TotallyBounded ℕ+ d.toUniformSpace Set.univ)
    (P : @Measure (@UniformSpace.Completion ℕ+ d.toUniformSpace)
      (completionMeasurableSpace d))
    (hP : IsNaturalMeasure d P) {v : ℕ+ → ℝ}
    (hv : @UniformContinuous ℕ+ ℝ d.toUniformSpace _ v) {F : ℝ → ℝ} (hF_cont : Continuous F) :
    let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
    let _ := completionMeasurableSpace d
    have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
    let X := naturalMeasureDensitySpace d hd P hP.1
    HasAsymptoticDistFun v F ↔ ∀ x : ℝ, P.real (seqExt X v ⁻¹' Set.Iio x) = F x := by
  intro _ _ _ _ X
  have _ : IsProbabilityMeasure P := hP.1
  have hv_seq : IsSeqUniformlyContinuous X.emb v :=
    (isSeqUniformlyContinuous_coe_iff_uniformContinuous d v).mpr hv
  constructor
  · intro hdist x
    let G : ℝ → ℝ := fun t ↦ P.real (seqExt X v ⁻¹' Set.Iio t)
    have hG_weak := hasWeakMeasureDistFun_of_isSeqUniformlyContinuous X hv_seq
    let s : ℕ → Set (UniformSpace.Completion ℕ+) :=
      fun k ↦ seqExt X v ⁻¹' Set.Iio (x - 1 / ((k : ℝ) + 1))
    have hs_mono : Monotone s := fun i j hij y hy ↦ by
      simp only [s, Set.mem_preimage, Set.mem_Iio] at hy ⊢
      have hij' : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hij
      linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (i : ℝ) + 1) hij']
    have hs_union : (⋃ k : ℕ, s k) = seqExt X v ⁻¹' Set.Iio x := by
      ext y; simp only [s, Set.mem_iUnion, Set.mem_preimage, Set.mem_Iio]
      exact ⟨fun ⟨k, hk⟩ ↦ by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity],
        fun hy ↦ let ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hy); ⟨k, by linarith⟩⟩
    have ht_left : Tendsto (fun k : ℕ ↦ G (x - 1 / ((k : ℝ) + 1))) atTop (𝓝 (G x)) := by
      have hm := (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
        (tendsto_measure_iUnion_atTop (μ := P) hs_mono)
      rw [hs_union] at hm; simpa only [Function.comp_def, ← measureReal_def, G, s] using hm
    have hchoose : ∀ k : ℕ, ∃ t ∈ Set.Ioo (x - 1 / ((k : ℝ) + 1)) x, ContinuousAt G t := fun k ↦
      let ⟨t, h1, h2⟩ := exists_mem_Ioo_notMem_countable hG_weak.1.countable_not_continuousAt
        (sub_lt_self x (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
      ⟨t, h1, not_not.mp h2⟩
    choose t ht_mem ht_cont using hchoose
    have ht_sub : Tendsto (fun k : ℕ ↦ x - 1 / ((k : ℝ) + 1)) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have ht_lim : Tendsto t atTop (𝓝 x) := tendsto_of_tendsto_of_tendsto_of_le_of_le ht_sub
      tendsto_const_nhds (fun k ↦ (ht_mem k).1.le) (fun k ↦ (ht_mem k).2.le)
    have hG_t : Tendsto (fun k : ℕ ↦ G (t k)) atTop (𝓝 (G x)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le ht_left tendsto_const_nhds
        (fun k ↦ hG_weak.1 (ht_mem k).1.le) (fun k ↦ hG_weak.1 (ht_mem k).2.le)
    have hEq_t : ∀ k : ℕ, G (t k) = F (t k) := fun k ↦ by
      have hG_at := hG_weak.2 (t k) (ht_cont k)
      exact ((mem_asymptoticDensitySystem_of_mem_measureDensityMeasurable X hP.2.1
        hG_at.1).2.trans hG_at.2).symm.trans (hdist.2.2 (t k)).2
    have hF_t : Tendsto (fun k : ℕ ↦ F (t k)) atTop (𝓝 (F x)) :=
      hF_cont.continuousAt.tendsto.comp ht_lim
    simp_rw [← hEq_t] at hF_t; exact tendsto_nhds_unique hG_t hF_t
  · intro hcdf
    have hcont_cdf : Continuous (fun x ↦ P.real (seqExt X v ⁻¹' Set.Iio x)) := by
      rw [show (fun x ↦ P.real (seqExt X v ⁻¹' Set.Iio x)) = F from funext hcdf]; exact hF_cont
    obtain ⟨hbb, hba⟩ := bddRange_of_isSeqUniformlyContinuous X hv_seq
    refine ⟨hbb, hba, fun x ↦ ?_⟩
    have hm := measureDensityMeasurable_preimage_Iio_of_continuousAt X hv_seq
      (hcont_cdf.continuousAt (x := x))
    have hd_eq := mem_asymptoticDensitySystem_of_mem_measureDensityMeasurable X hP.2.1 hm.1
    exact ⟨hd_eq.1, hd_eq.2.trans (hm.2.trans (hcdf x))⟩

/-- If `v` is `d`-uniformly continuous with continuous asymptotic distribution function `F`, then
for every `c ≤ d₀`, `v ⁻¹' Set.Icc c d₀` belongs to `measureDensityMeasurable X` and
`asymptoticDensitySystem`, and its asymptotic density, measure density, and
`P.real (seqExt X v ⁻¹' Set.Icc c d₀)` all coincide. -/
theorem mem_measureDensityMeasurable_preimage_Icc_of_isNaturallyContinuous
    (d : MetricSpace ℕ+) (hd : @TotallyBounded ℕ+ d.toUniformSpace Set.univ)
    (P : @Measure (@UniformSpace.Completion ℕ+ d.toUniformSpace)
      (completionMeasurableSpace d))
    (hP : IsNaturalMeasure d P) {v : ℕ+ → ℝ}
    (hv : @UniformContinuous ℕ+ ℝ d.toUniformSpace _ v)
    {F : ℝ → ℝ} (hF_cont : Continuous F) (hF : HasAsymptoticDistFun v F)
    {c d₀ : ℝ} (hcd : c ≤ d₀) :
    let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
    let _ := completionMeasurableSpace d
    have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
    let X := naturalMeasureDensitySpace d hd P hP.1
    v ⁻¹' Set.Icc c d₀ ∈ measureDensityMeasurable X ∧
      v ⁻¹' Set.Icc c d₀ ∈ asymptoticDensitySystem ∧
      asymptoticDensity (v ⁻¹' Set.Icc c d₀) = measureDensity X (v ⁻¹' Set.Icc c d₀) ∧
      measureDensity X (v ⁻¹' Set.Icc c d₀) = P.real (seqExt X v ⁻¹' Set.Icc c d₀) := by
  intro _ _ _ _ X
  have hv_seq : IsSeqUniformlyContinuous X.emb v :=
    (isSeqUniformlyContinuous_coe_iff_uniformContinuous d v).mpr hv
  have hcdf : ∀ x : ℝ, P.real (seqExt X v ⁻¹' Set.Iio x) = F x :=
    (hasAsymptoticDistFun_iff_cdf_seqExt_eq d hd P hP hv hF_cont).mp hF
  have hF_meas : HasMeasureDistFun X v F := fun x ↦ by
    have hcont : ContinuousAt (fun t ↦ P.real (seqExt X v ⁻¹' Set.Iio t)) x := by
      rw [show (fun t ↦ P.real (seqExt X v ⁻¹' Set.Iio t)) = F from funext hcdf]
      exact hF_cont.continuousAt
    have hm := measureDensityMeasurable_preimage_Iio_of_continuousAt X hv_seq hcont
    exact ⟨hm.1, hm.2.trans (hcdf x)⟩
  have h_step : ∀ ε > 0, ∃ δ > 0, F (d₀ + δ / 2) - F d₀ < ε := fun ε hε ↦ by
    obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.mp (hF_cont.continuousAt (x := d₀)) ε hε
    have hd1 := @hc (d₀ + δ / 2)
      (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith)
    rw [Real.dist_eq] at hd1; exact ⟨δ, hδ, (le_abs_self _).trans_lt hd1⟩
  have hIic_mem : v ⁻¹' Set.Iic d₀ ∈ measureDensityMeasurable X := by
    rw [(isDensityOn_measureDensityMeasurable X).mem_iff_approx]
    intro ε hε; obtain ⟨δ, hδ, hlt⟩ := h_step ε hε
    exact ⟨v ⁻¹' Set.Iio d₀, (hF_meas d₀).1, v ⁻¹' Set.Iio (d₀ + δ / 2),
      (hF_meas (d₀ + δ / 2)).1, Set.preimage_mono Set.Iio_subset_Iic_self,
      Set.preimage_mono fun t (ht : t ≤ d₀) ↦ lt_of_le_of_lt ht (by linarith),
      by rwa [(hF_meas (d₀ + δ / 2)).2, (hF_meas d₀).2]⟩
  have hIic_dens : measureDensity X (v ⁻¹' Set.Iic d₀) = F d₀ := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      ((hF_meas d₀).2 ▸ measureDensity_mono X (Set.preimage_mono Set.Iio_subset_Iic_self))
    obtain ⟨δ, hδ, hlt⟩ := h_step ε hε
    have hm : measureDensity X (v ⁻¹' Set.Iic d₀) ≤
        measureDensity X (v ⁻¹' Set.Iio (d₀ + δ / 2)) :=
      measureDensity_mono X (Set.preimage_mono fun t (ht : t ≤ d₀) ↦
        ht.trans_lt (lt_add_of_pos_right d₀ (half_pos hδ)))
    rw [(hF_meas (d₀ + δ / 2)).2] at hm; linarith
  have hpre : v ⁻¹' Set.Icc c d₀ = v ⁻¹' Set.Iic d₀ \ v ⁻¹' Set.Iio c := by
    ext n; simp [and_comm]
  have hIcc_meas : v ⁻¹' Set.Icc c d₀ ∈ measureDensityMeasurable X := by
    rw [hpre]; exact (isSetAlgebra_measureDensityMeasurable X).sdiff_mem hIic_mem (hF_meas c).1
  have hIcc_dens : measureDensity X (v ⁻¹' Set.Icc c d₀) = F d₀ - F c := by
    rw [hpre, measureDensity_sdiff_of_subset X (hF_meas c).1 hIic_mem
      (Set.preimage_mono fun t (ht : t < c) ↦ (lt_of_lt_of_le ht hcd).le),
      hIic_dens, (hF_meas c).2]
  have hIcc_asymp := mem_asymptoticDensitySystem_of_mem_measureDensityMeasurable X hP.2.1 hIcc_meas
  exact ⟨hIcc_meas, hIcc_asymp.1, hIcc_asymp.2,
    hIcc_dens.trans (measureReal_seqExt_mem_Icc_eq_sub X hv_seq hF_cont hF_meas hcd).symm⟩

/-- A `d`-uniformly continuous sequence `v` admits a continuous asymptotic distribution function
if and only if `seqExt X v` has no point masses under `P`. -/
theorem exists_continuous_hasAsymptoticDistFun_iff_measure_eq_zero (d : MetricSpace ℕ+)
    (hd : @TotallyBounded ℕ+ d.toUniformSpace Set.univ)
    (P : @Measure (@UniformSpace.Completion ℕ+ d.toUniformSpace)
      (completionMeasurableSpace d))
    (hP : IsNaturalMeasure d P) {v : ℕ+ → ℝ}
    (hv : @UniformContinuous ℕ+ ℝ d.toUniformSpace _ v) :
    let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
    let _ := completionMeasurableSpace d
    have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
    let X := naturalMeasureDensitySpace d hd P hP.1
    (∃ F : ℝ → ℝ, Continuous F ∧ HasAsymptoticDistFun v F) ↔
      ∀ x : ℝ, P (seqExt X v ⁻¹' {x}) = 0 := by
  intro _ _ _ _ X
  have hv_seq : IsSeqUniformlyContinuous X.emb v :=
    (isSeqUniformlyContinuous_coe_iff_uniformContinuous d v).mpr hv
  change (∃ F, Continuous F ∧ HasAsymptoticDistFun v F) ↔ ∀ x : ℝ, X.P (seqExt X v ⁻¹' {x}) = 0
  rw [← continuous_measureDistFun_iff_measure_seqExt_eq_zero X hv_seq]
  constructor
  · rintro ⟨F, hF_cont, hF⟩
    rw [← continuous_measureDistFun_iff_continuous_cdf_seqExt X hv_seq,
      show (fun x ↦ X.P.real (seqExt X v ⁻¹' Set.Iio x)) = F from
        funext ((hasAsymptoticDistFun_iff_cdf_seqExt_eq d hd P hP hv hF_cont).mp hF)]
    exact hF_cont
  · rintro ⟨F, hF_cont, hF⟩
    obtain ⟨hbb, hba⟩ := bddRange_of_isSeqUniformlyContinuous X hv_seq
    refine ⟨F, hF_cont, hbb, hba, fun x ↦ ?_⟩
    have hm := mem_asymptoticDensitySystem_of_mem_measureDensityMeasurable X hP.2.1 (hF x).1
    exact ⟨hm.1, hm.2.trans (hF x).2⟩

/-! ### Section 4: Mean Value, Dispersion, and Correlation -/

/-- A `d`-uniformly continuous sequence `v` has mean value equal to the integral of `seqExt X v`
against a natural measure `P`. -/
theorem hasMeanVal_eq_integral_seqExt (d : MetricSpace ℕ+)
    (hd : @TotallyBounded ℕ+ d.toUniformSpace Set.univ)
    (P : @Measure (@UniformSpace.Completion ℕ+ d.toUniformSpace)
      (completionMeasurableSpace d))
    (hP : IsNaturalMeasure d P) {v : ℕ+ → ℝ}
    (hv : @UniformContinuous ℕ+ ℝ d.toUniformSpace _ v) :
    let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
    let _ := completionMeasurableSpace d
    have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
    let X := naturalMeasureDensitySpace d hd P hP.1
    hasMeanVal v (∫ α, seqExt X v α ∂P) := by
  intro _ _ _ _ X
  have hv_seq : IsSeqUniformlyContinuous X.emb v :=
    (isSeqUniformlyContinuous_coe_iff_uniformContinuous d v).mpr hv
  have hf := hP.2.1 ⟨seqExt X v, continuous_seqExt X hv_seq⟩
  change hasMeanVal (fun n ↦ seqExt X v (X.emb n)) (∫ α, seqExt X v α ∂P) at hf
  have heq : cesaroAvg (fun n ↦ seqExt X v (X.emb n)) = cesaroAvg v := by
    ext N; congr 1; funext n; exact seqExt_apply_emb X hv_seq n
  rw [hasMeanVal_def] at hf ⊢; rwa [heq] at hf

/-- The mean value of a `d`-uniformly continuous sequence `v` equals `∫ α, seqExt X v α ∂P`. -/
theorem meanVal_eq_integral_seqExt (d : MetricSpace ℕ+)
    (hd : @TotallyBounded ℕ+ d.toUniformSpace Set.univ)
    (P : @Measure (@UniformSpace.Completion ℕ+ d.toUniformSpace)
      (completionMeasurableSpace d))
    (hP : IsNaturalMeasure d P) {v : ℕ+ → ℝ}
    (hv : @UniformContinuous ℕ+ ℝ d.toUniformSpace _ v) :
    let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
    let _ := completionMeasurableSpace d
    have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
    let X := naturalMeasureDensitySpace d hd P hP.1
    meanVal v = ∫ α, seqExt X v α ∂P :=
  let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
  let _ := completionMeasurableSpace d
  have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
  (hasMeanVal_eq_integral_seqExt d hd P hP hv).meanVal_eq

/-- The dispersion of a `d`-uniformly continuous sequence `v` equals
`∫ α, (seqExt X v α - meanVal v) ^ 2 ∂P`. -/
theorem dispersion_eq_integral_seqExt (d : MetricSpace ℕ+)
    (hd : @TotallyBounded ℕ+ d.toUniformSpace Set.univ)
    (P : @Measure (@UniformSpace.Completion ℕ+ d.toUniformSpace)
      (completionMeasurableSpace d))
    (hP : IsNaturalMeasure d P) {v : ℕ+ → ℝ}
    (hv : @UniformContinuous ℕ+ ℝ d.toUniformSpace _ v) :
    let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
    let _ := completionMeasurableSpace d
    have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
    let X := naturalMeasureDensitySpace d hd P hP.1
    dispersion v = ∫ α, (seqExt X v α - meanVal v) ^ 2 ∂P := by
  intro _ _ _ _ X
  have hv_seq : IsSeqUniformlyContinuous X.emb v :=
    (isSeqUniformlyContinuous_coe_iff_uniformContinuous d v).mpr hv
  let g : ℝ → ℝ := fun x ↦ (x - meanVal v) ^ 2
  have hg_cont : Continuous g := by fun_prop
  have hw_uc : @UniformContinuous ℕ+ ℝ d.toUniformSpace _ (fun n ↦ g (v n)) :=
    (isSeqUniformlyContinuous_coe_iff_uniformContinuous d _).mp
      (isSeqUniformlyContinuous_comp X hv_seq hg_cont)
  have h_disp : meanVal (fun n ↦ g (v n)) = ∫ α, seqExt X (fun n ↦ g (v n)) α ∂P :=
    meanVal_eq_integral_seqExt d hd P hP hw_uc
  rw [dispersion_eq_meanVal]
  simpa only [g, seqExt_comp X hv_seq hg_cont] using h_disp

private lemma dense_of_measure_eq_one (d : MetricSpace ℕ+)
    (hd : @TotallyBounded ℕ+ d.toUniformSpace Set.univ)
    (P : @Measure (@UniformSpace.Completion ℕ+ d.toUniformSpace)
      (completionMeasurableSpace d))
    (hP : IsNaturalMeasure d P)
    {S : Set (@UniformSpace.Completion ℕ+ d.toUniformSpace)} (hS : P S = 1) :
    let _ := d; Dense S := by
  let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
  let _ := completionMeasurableSpace d
  have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
  have _ : IsProbabilityMeasure P := hP.1
  rw [dense_iff_inter_open]
  intro U hU hU_ne; by_contra hdisj
  have hsub : S ⊆ Uᶜ := fun α hαS hαU ↦ hdisj ⟨α, hαU, hαS⟩
  have hUc_lt : P Uᶜ < 1 := by
    rw [prob_compl_eq_one_sub hU.measurableSet]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (hP.2.2 U hU hU_ne).ne'
  have hle : P S ≤ P Uᶜ := measure_mono hsub
  rw [hS] at hle; exact absurd hle hUc_lt.not_ge

/-- If `seqExt X v` vanishes on a set `S` with `P S = 1`, then `v n = 0` for all `n : ℕ+`. -/
theorem eq_zero_of_measure_one_seqExt_eq_zero (d : MetricSpace ℕ+)
    (hd : @TotallyBounded ℕ+ d.toUniformSpace Set.univ)
    (P : @Measure (@UniformSpace.Completion ℕ+ d.toUniformSpace)
      (completionMeasurableSpace d))
    (hP : IsNaturalMeasure d P) {v : ℕ+ → ℝ}
    (hv : @UniformContinuous ℕ+ ℝ d.toUniformSpace _ v)
    {S : Set (@UniformSpace.Completion ℕ+ d.toUniformSpace)} (hS_one : P S = 1) :
    let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
    let _ := completionMeasurableSpace d
    have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
    (∀ α ∈ S, seqExt (naturalMeasureDensitySpace d hd P hP.1) v α = 0) →
    ∀ n : ℕ+, v n = 0 := by
  intro _ _ _ _ hS_zero
  let X := naturalMeasureDensitySpace d hd P hP.1
  have hv_seq : IsSeqUniformlyContinuous X.emb v :=
    (isSeqUniformlyContinuous_coe_iff_uniformContinuous d v).mpr hv
  have hdense : Dense S := dense_of_measure_eq_one d hd P hP hS_one
  have hzero : seqExt X v = fun _ ↦ (0 : ℝ) :=
    (continuous_seqExt X hv_seq).ext_on hdense continuous_const hS_zero
  intro n; rw [← seqExt_apply_emb X hv_seq n, hzero]

/-- If `P {α | ε < |seqExt X v α|} = 0` for every `ε > 0`, then `seqExt X v` is identically
zero. -/
theorem seqExt_eq_zero_of_forall_pos_measure_abs_gt_eq_zero (d : MetricSpace ℕ+)
    (hd : @TotallyBounded ℕ+ d.toUniformSpace Set.univ)
    (P : @Measure (@UniformSpace.Completion ℕ+ d.toUniformSpace)
      (completionMeasurableSpace d))
    (hP : IsNaturalMeasure d P) {v : ℕ+ → ℝ}
    (hv : @UniformContinuous ℕ+ ℝ d.toUniformSpace _ v) :
    let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
    let _ := completionMeasurableSpace d
    have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
    (∀ ε > 0, P {α | ε < |seqExt (naturalMeasureDensitySpace d hd P hP.1) v α|} = 0) →
    ∀ α, seqExt (naturalMeasureDensitySpace d hd P hP.1) v α = 0 := by
  intro _ _ _ _ hzero
  let X := naturalMeasureDensitySpace d hd P hP.1
  have hv_seq : IsSeqUniformlyContinuous X.emb v :=
    (isSeqUniformlyContinuous_coe_iff_uniformContinuous d v).mpr hv
  intro α; by_contra hne
  let U : Set (UniformSpace.Completion ℕ+) := {β | |seqExt X v α| / 2 < |seqExt X v β|}
  exact absurd (hzero (|seqExt X v α| / 2) (half_pos (abs_pos.mpr hne)))
    (hP.2.2 U (isOpen_Ioi.preimage (continuous_seqExt X hv_seq).abs)
      ⟨α, by change |seqExt X v α| / 2 < |seqExt X v α|; linarith [abs_pos.mpr hne]⟩).ne'

/-- Chebyshev's inequality for the continuous extension `seqExt X v`. -/
theorem measureReal_abs_seqExt_sub_meanVal_ge_le (d : MetricSpace ℕ+)
    (hd : @TotallyBounded ℕ+ d.toUniformSpace Set.univ)
    (P : @Measure (@UniformSpace.Completion ℕ+ d.toUniformSpace)
      (completionMeasurableSpace d))
    (hP : IsNaturalMeasure d P) {v : ℕ+ → ℝ}
    (hv : @UniformContinuous ℕ+ ℝ d.toUniformSpace _ v) {ε : ℝ} (hε : 0 < ε) :
    let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
    let _ := completionMeasurableSpace d
    have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
    let X := naturalMeasureDensitySpace d hd P hP.1
    P.real {α | ε ≤ |seqExt X v α - meanVal v|} ≤ dispersion v / ε ^ 2 := by
  intro _ _ _ _ X
  have _ : IsProbabilityMeasure P := hP.1
  have hv_seq : IsSeqUniformlyContinuous X.emb v :=
    (isSeqUniformlyContinuous_coe_iff_uniformContinuous d v).mpr hv
  let S : Set (UniformSpace.Completion ℕ+) := {α | ε ≤ |seqExt X v α - meanVal v|}
  have hS_closed : IsClosed S :=
    isClosed_le continuous_const ((continuous_seqExt X hv_seq).sub continuous_const).abs
  have hf_int : Integrable (fun α ↦ (seqExt X v α - meanVal v) ^ 2) P :=
    (((continuous_seqExt X hv_seq).sub continuous_const).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 : ε ^ 2 * P.real S ≤ ∫ α in S, (seqExt X v α - meanVal v) ^ 2 ∂P := by
    calc ε ^ 2 * P.real S
        = ∫ _α in S, ε ^ 2 ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ α in S, (seqExt X v α - meanVal v) ^ 2 ∂P := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P S))
            hf_int.integrableOn hS_closed.measurableSet fun α hα ↦ ?_
          have hα' : ε ≤ |seqExt X v α - meanVal v| := hα
          simpa only [sq_abs] using sq_le_sq'
            (by linarith [abs_nonneg (seqExt X v α - meanVal v)]) hα'
  have h2 : ∫ α in S, (seqExt X v α - meanVal v) ^ 2 ∂P ≤
      ∫ α, (seqExt X v α - meanVal v) ^ 2 ∂P :=
    setIntegral_le_integral hf_int (Eventually.of_forall fun α ↦ sq_nonneg _)
  have hdisp : dispersion v = ∫ α, (seqExt X v α - meanVal v) ^ 2 ∂P :=
    dispersion_eq_integral_seqExt d hd P hP hv
  change P.real S ≤ dispersion v / ε ^ 2; rw [hdisp]
  exact (le_div_iff₀' (sq_pos_of_pos hε)).mpr (h1.trans h2)

private lemma const_of_dispersion_eq_zero (d : MetricSpace ℕ+)
    (hd : @TotallyBounded ℕ+ d.toUniformSpace Set.univ)
    (P : @Measure (@UniformSpace.Completion ℕ+ d.toUniformSpace) (completionMeasurableSpace d))
    (hP : IsNaturalMeasure d P) {v : ℕ+ → ℝ}
    (hv_uc : @UniformContinuous ℕ+ ℝ d.toUniformSpace _ v) (hdisp : dispersion v = 0) :
    let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
    let _ := completionMeasurableSpace d
    have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
    ∃ c : ℝ, ∀ n : ℕ+, v n = c := by
  intro _ _ _ _
  have _ : IsProbabilityMeasure P := hP.1
  let X := naturalMeasureDensitySpace d hd P hP.1
  have hv_seq : IsSeqUniformlyContinuous X.emb v :=
    (isSeqUniformlyContinuous_coe_iff_uniformContinuous d v).mpr hv_uc
  let u : ℕ+ → ℝ := fun n ↦ v n - meanVal v
  have hu_seq : IsSeqUniformlyContinuous X.emb u :=
    isSeqUniformlyContinuous_comp X hv_seq (continuous_sub_right (meanVal v))
  have hu_uc : @UniformContinuous ℕ+ ℝ d.toUniformSpace _ u :=
    (isSeqUniformlyContinuous_coe_iff_uniformContinuous d u).mp hu_seq
  have hseq_eq : seqExt X u = fun α ↦ seqExt X v α - meanVal v :=
    seqExt_comp X hv_seq (continuous_sub_right (meanVal v))
  have hzero : ∀ ε > 0, P {α | ε < |seqExt X u α|} = 0 := fun ε hε ↦ by
    have hsub : {α | ε < |seqExt X u α|} ⊆ {α | ε ≤ |seqExt X v α - meanVal v|} :=
      fun α hα ↦ by change ε < |seqExt X u α| at hα; rw [hseq_eq] at hα; exact le_of_lt hα
    have hcheb : P.real {α | ε ≤ |seqExt X v α - meanVal v|} ≤ dispersion v / ε ^ 2 :=
      measureReal_abs_seqExt_sub_meanVal_ge_le d hd P hP hv_uc hε
    rw [hdisp, zero_div] at hcheb
    exact (measureReal_eq_zero_iff (measure_ne_top P _)).mp
      (le_antisymm ((measureReal_mono hsub).trans hcheb) measureReal_nonneg)
  have hvan := seqExt_eq_zero_of_forall_pos_measure_abs_gt_eq_zero d hd P hP hu_uc hzero
  refine ⟨meanVal v, fun n ↦ ?_⟩
  have hvn : seqExt X u (X.emb n) = 0 := hvan (X.emb n)
  rw [seqExt_apply_emb X hu_seq n] at hvn; exact sub_eq_zero.mp hvn

/-- A naturally continuous sequence has zero dispersion if and only if it is constant. -/
theorem dispersion_eq_zero_iff_const {v : ℕ+ → ℝ} (hv : IsNaturallyContinuous v) :
    dispersion v = 0 ↔ ∃ c : ℝ, ∀ n : ℕ+, v n = c := by
  constructor
  · intro hdisp
    rcases hv with ⟨d, ⟨hd, P, hP⟩, hv_uc⟩
    exact const_of_dispersion_eq_zero d hd P hP hv_uc hdisp
  · rintro ⟨c, hc⟩
    have hmean : meanVal v = c := by rw [funext hc]; exact (hasMeanVal_const c).meanVal_eq
    rw [dispersion_eq_meanVal, show (fun n ↦ (v n - meanVal v) ^ 2) = fun _ ↦ (0 : ℝ) from
      funext fun n ↦ by rw [hc n, hmean, sub_self, sq, mul_zero]]
    exact (hasMeanVal_const 0).meanVal_eq

/-- Two sequences `u, v : ℕ+ → ℝ` are *jointly naturally continuous* if there exists a common
natural metric `d` with respect to which both are uniformly continuous. -/
def IsJointlyNaturallyContinuous (u v : ℕ+ → ℝ) : Prop :=
  ∃ d : MetricSpace ℕ+, IsNaturalMetric d ∧
    @UniformContinuous ℕ+ ℝ d.toUniformSpace _ u ∧
    @UniformContinuous ℕ+ ℝ d.toUniformSpace _ v

/-- Definitional unfolding of `IsJointlyNaturallyContinuous`. -/
lemma isJointlyNaturallyContinuous_def (u v : ℕ+ → ℝ) :
    IsJointlyNaturallyContinuous u v ↔ ∃ d : MetricSpace ℕ+, IsNaturalMetric d ∧
      @UniformContinuous ℕ+ ℝ d.toUniformSpace _ u ∧
      @UniformContinuous ℕ+ ℝ d.toUniformSpace _ v := Iff.rfl

/-- A family `v : ι → ℕ+ → ℝ` of sequences is *jointly naturally continuous* if there exists a
common natural metric `d` with respect to which every `v i` is uniformly continuous. -/
def IsJointlyNaturallyContinuousFamily {ι : Type*} (v : ι → ℕ+ → ℝ) : Prop :=
  ∃ d : MetricSpace ℕ+, IsNaturalMetric d ∧
    ∀ i : ι, @UniformContinuous ℕ+ ℝ d.toUniformSpace _ (v i)

/-- Definitional unfolding of `IsJointlyNaturallyContinuousFamily`. -/
lemma isJointlyNaturallyContinuousFamily_def {ι : Type*} (v : ι → ℕ+ → ℝ) :
    IsJointlyNaturallyContinuousFamily v ↔ ∃ d : MetricSpace ℕ+, IsNaturalMetric d ∧
      ∀ i : ι, @UniformContinuous ℕ+ ℝ d.toUniformSpace _ (v i) := Iff.rfl

/-- The correlation coefficient $\rho(u, v) = |E(uv) - E(u) E(v)| / (D(u) D(v))$. -/
def corrCoeff (u v : ℕ+ → ℝ) : ℝ :=
  |meanVal (fun n ↦ u n * v n) - meanVal u * meanVal v| /
    (Real.sqrt (dispersion u) * Real.sqrt (dispersion v))

/-- The linear regression slope $a = (E(uv) - E(u) E(v)) / D^2(v)$ for predicting `u` from
`v`. -/
def regSlope (u v : ℕ+ → ℝ) : ℝ :=
  (meanVal (fun n ↦ u n * v n) - meanVal u * meanVal v) / dispersion v

/-- The linear regression intercept $b = E(u) - a E(v)$ for predicting `u` from `v`. -/
def regIntercept (u v : ℕ+ → ℝ) : ℝ := meanVal u - regSlope u v * meanVal v

private lemma dispersion_nonneg_of_isNaturalMeasure (d : MetricSpace ℕ+)
    (hd : @TotallyBounded ℕ+ d.toUniformSpace Set.univ)
    (P : @Measure (@UniformSpace.Completion ℕ+ d.toUniformSpace)
      (completionMeasurableSpace d))
    (hP : IsNaturalMeasure d P) {v : ℕ+ → ℝ}
    (hv : @UniformContinuous ℕ+ ℝ d.toUniformSpace _ v) : 0 ≤ dispersion v := by
  let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
  let _ := completionMeasurableSpace d
  have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
  rw [dispersion_eq_integral_seqExt d hd P hP hv]; exact integral_nonneg fun _ ↦ sq_nonneg _

private lemma uc_lincomb_of_joint (d : MetricSpace ℕ+)
    (hd : @TotallyBounded ℕ+ d.toUniformSpace Set.univ)
    (P : @Measure (@UniformSpace.Completion ℕ+ d.toUniformSpace)
      (completionMeasurableSpace d))
    (hP : IsNaturalMeasure d P) {u v : ℕ+ → ℝ}
    (hu : @UniformContinuous ℕ+ ℝ d.toUniformSpace _ u)
    (hv : @UniformContinuous ℕ+ ℝ d.toUniformSpace _ v) {g : ℝ → ℝ → ℝ}
    (hg : Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2)) :
    let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
    let _ := completionMeasurableSpace d
    have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
    let X := naturalMeasureDensitySpace d hd P hP.1
    @UniformContinuous ℕ+ ℝ d.toUniformSpace _ (fun n ↦ g (u n) (v n)) ∧
      seqExt X (fun n ↦ g (u n) (v n)) = fun α ↦ g (seqExt X u α) (seqExt X v α) := by
  intro _ _ _ _ X
  have hu_seq : IsSeqUniformlyContinuous X.emb u :=
    (isSeqUniformlyContinuous_coe_iff_uniformContinuous d u).mpr hu
  have hv_seq : IsSeqUniformlyContinuous X.emb v :=
    (isSeqUniformlyContinuous_coe_iff_uniformContinuous d v).mpr hv
  have hcomp_cont : Continuous (fun α ↦ g (seqExt X u α) (seqExt X v α)) :=
    hg.comp ((continuous_seqExt X hu_seq).prodMk (continuous_seqExt X hv_seq))
  have hcomp_eq : ∀ n : ℕ+, g (seqExt X u (X.emb n)) (seqExt X v (X.emb n)) = g (u n) (v n) :=
    fun n ↦ by rw [seqExt_apply_emb X hu_seq n, seqExt_apply_emb X hv_seq n]
  exact ⟨(isSeqUniformlyContinuous_coe_iff_uniformContinuous d _).mp
      (isSeqUniformlyContinuous_of_continuous X hcomp_cont hcomp_eq),
    seqExt_eq_of_continuous X hcomp_cont hcomp_eq⟩

private lemma hasMeanVal_of_uc (d : MetricSpace ℕ+)
    (hd : @TotallyBounded ℕ+ d.toUniformSpace Set.univ)
    (P : @Measure (@UniformSpace.Completion ℕ+ d.toUniformSpace)
      (completionMeasurableSpace d))
    (hP : IsNaturalMeasure d P) {v : ℕ+ → ℝ}
    (hv : @UniformContinuous ℕ+ ℝ d.toUniformSpace _ v) : hasMeanVal v (meanVal v) := by
  let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
  let _ := completionMeasurableSpace d
  have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
  let X := naturalMeasureDensitySpace d hd P hP.1
  have hm : hasMeanVal v (∫ α, seqExt X v α ∂P) := hasMeanVal_eq_integral_seqExt d hd P hP hv
  have heq : meanVal v = ∫ α, seqExt X v α ∂P := meanVal_eq_integral_seqExt d hd P hP hv
  rwa [← heq] at hm

private lemma meanVal_aff_eq_zero (d : MetricSpace ℕ+)
    (hd : @TotallyBounded ℕ+ d.toUniformSpace Set.univ)
    (P : @Measure (@UniformSpace.Completion ℕ+ d.toUniformSpace)
      (completionMeasurableSpace d))
    (hP : IsNaturalMeasure d P) {u v : ℕ+ → ℝ}
    (hu : @UniformContinuous ℕ+ ℝ d.toUniformSpace _ u)
    (hv : @UniformContinuous ℕ+ ℝ d.toUniformSpace _ v) (a : ℝ) :
    meanVal (fun n ↦ u n - a * v n - (meanVal u - a * meanVal v)) = 0 := by
  have hm_w := ((hasMeanVal_of_uc d hd P hP hu).sub
    ((hasMeanVal_of_uc d hd P hP hv).const_mul a)).sub
    (hasMeanVal_const (meanVal u - a * meanVal v))
  rw [show meanVal u - a * meanVal v - (meanVal u - a * meanVal v) = 0 by ring] at hm_w
  exact hm_w.meanVal_eq

/-- Variance decomposition for linear regression of `u` on non-constant `v`:
$D^2(u - a v - b) = (1 - \rho(u, v)^2) D^2(u)$. -/
theorem dispersion_sub_reg_eq {u v : ℕ+ → ℝ} (huv : IsJointlyNaturallyContinuous u v)
    (hv_nc : ¬ ∃ c : ℝ, ∀ n : ℕ+, v n = c) :
    dispersion (fun n ↦ u n - regSlope u v * v n - regIntercept u v) =
      (1 - (corrCoeff u v) ^ 2) * dispersion u := by
  rcases huv with ⟨d, ⟨hd, P, hP⟩, hu_uc, hv_uc⟩
  let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
  let _ := completionMeasurableSpace d
  have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
  have _ : IsProbabilityMeasure P := hP.1
  let X := naturalMeasureDensitySpace d hd P hP.1
  have hu_seq : IsSeqUniformlyContinuous X.emb u :=
    (isSeqUniformlyContinuous_coe_iff_uniformContinuous d u).mpr hu_uc
  have hv_seq : IsSeqUniformlyContinuous X.emb v :=
    (isSeqUniformlyContinuous_coe_iff_uniformContinuous d v).mpr hv_uc
  have hint : ∀ φ : UniformSpace.Completion ℕ+ → ℝ, Continuous φ → Integrable φ P :=
    fun _ hφ ↦ hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdu_nn := dispersion_nonneg_of_isNaturalMeasure d hd P hP hu_uc
  have hdv_nn := dispersion_nonneg_of_isNaturalMeasure d hd P hP hv_uc
  have hdv_ne : dispersion v ≠ 0 := fun h0 ↦
    hv_nc ((dispersion_eq_zero_iff_const ⟨d, ⟨hd, P, hP⟩, hv_uc⟩).mp h0)
  let f : UniformSpace.Completion ℕ+ → ℝ := seqExt X u
  let g : UniformSpace.Completion ℕ+ → ℝ := seqExt X v
  have hf_cont : Continuous f := continuous_seqExt X hu_seq
  have hg_cont : Continuous g := continuous_seqExt X hv_seq
  let μu : ℝ := meanVal u; let μv : ℝ := meanVal v
  have hμu : μu = ∫ α, f α ∂P := meanVal_eq_integral_seqExt d hd P hP hu_uc
  have hμv : μv = ∫ α, g α ∂P := meanVal_eq_integral_seqExt d hd P hP hv_uc
  have hmul := uc_lincomb_of_joint d hd P hP hu_uc hv_uc (g := fun x y ↦ x * y) (by fun_prop)
  have hcov_int : meanVal (fun n ↦ u n * v n) = ∫ α, f α * g α ∂P := by
    have hm : meanVal (fun n ↦ u n * v n) = ∫ α, seqExt X (fun n ↦ u n * v n) α ∂P :=
      meanVal_eq_integral_seqExt d hd P hP hmul.1
    rwa [hmul.2] at hm
  let cov : ℝ := meanVal (fun n ↦ u n * v n) - μu * μv
  have hcov_eq : ∫ α, (f α - μu) * (g α - μv) ∂P = cov := by
    have ha := hint _ (hf_cont.mul hg_cont); have hb := (hint _ hg_cont).const_mul μu
    have hc := (hint _ hf_cont).const_mul μv
    have hfun : (fun α ↦ (f α - μu) * (g α - μv)) =
        fun α ↦ f α * g α - μu * g α - μv * f α + μu * μv := by ext α; ring
    rw [hfun, integral_add, integral_sub, integral_sub, integral_const_mul, integral_const_mul,
      integral_const]
    · simp only [smul_eq_mul, probReal_univ, one_mul, ← hcov_int, ← hμu, ← hμv, cov]; ring
    all_goals first | exact ha | exact hb | exact ha.sub hb | exact hc |
      exact (ha.sub hb).sub hc | exact integrable_const _
  let a : ℝ := regSlope u v; let b : ℝ := regIntercept u v
  let w : ℕ+ → ℝ := fun n ↦ u n - a * v n - b
  have hw := uc_lincomb_of_joint d hd P hP hu_uc hv_uc (g := fun x y ↦ x - a * y - b)
    (by fun_prop)
  have hw_mean : meanVal w = 0 := meanVal_aff_eq_zero d hd P hP hu_uc hv_uc a
  have hdisp_w : dispersion w = dispersion u - cov ^ 2 / dispersion v := by
    have hdw : dispersion w = ∫ α, (seqExt X w α - meanVal w) ^ 2 ∂P :=
      dispersion_eq_integral_seqExt d hd P hP hw.1
    rw [hdw, hw.2, hw_mean]
    have hfun : (fun α ↦ ((f α - a * g α - b) - 0) ^ 2) = fun α ↦
        (f α - μu) ^ 2 - 2 * a * ((f α - μu) * (g α - μv)) + a ^ 2 * (g α - μv) ^ 2 := by
      ext α; change ((f α - a * g α - (μu - a * μv)) - 0) ^ 2 = _; ring
    have hdu : dispersion u = ∫ α, (f α - μu) ^ 2 ∂P :=
      dispersion_eq_integral_seqExt d hd P hP hu_uc
    have hdv : dispersion v = ∫ α, (g α - μv) ^ 2 ∂P :=
      dispersion_eq_integral_seqExt d hd P hP hv_uc
    have h1 := hint _ ((hf_cont.sub (continuous_const (y := μu))).pow 2)
    have h2 := (hint _ ((hf_cont.sub (continuous_const (y := μu))).mul
      (hg_cont.sub (continuous_const (y := μv))))).const_mul (2 * a)
    have h3 := (hint _ ((hg_cont.sub (continuous_const (y := μv))).pow 2)).const_mul (a ^ 2)
    rw [hfun, integral_add, integral_sub, integral_const_mul, integral_const_mul, ← hdu, ← hdv,
      hcov_eq]
    · have ha_eq : a = cov / dispersion v := rfl; rw [ha_eq]; field_simp [hdv_ne]; ring
    all_goals first | exact h1 | exact h2 | exact h1.sub h2 | exact h3
  change dispersion w = (1 - (corrCoeff u v) ^ 2) * dispersion u; rw [hdisp_w]
  rcases eq_or_ne (dispersion u) 0 with hdu0 | hdu_ne
  · obtain ⟨c, hc⟩ := (dispersion_eq_zero_iff_const ⟨d, ⟨hd, P, hP⟩, hu_uc⟩).mp hdu0
    have hf_const : f = fun _ ↦ c := seqExt_eq_of_continuous X continuous_const fun n ↦ (hc n).symm
    have hμuc : μu = c := by rw [hμu, hf_const, integral_const]; simp
    have hcov0 : cov = 0 := by rw [← hcov_eq]; simp [hf_const, hμuc]
    rw [hcov0, hdu0]; simp
  · have hcorr_sq : (corrCoeff u v) ^ 2 = cov ^ 2 / (dispersion u * dispersion v) := by
      change (|cov| / (Real.sqrt (dispersion u) * Real.sqrt (dispersion v))) ^ 2 = _
      rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt hdu_nn, Real.sq_sqrt hdv_nn]
    rw [hcorr_sq]; field_simp [hdu_ne, hdv_ne]

/-- For jointly naturally continuous non-constant sequences `u, v`, `corrCoeff v u = 1` if and
only if `u n = regSlope u v * v n + regIntercept u v` for all `n`. -/
theorem corrCoeff_eq_one_iff {u v : ℕ+ → ℝ} (huv : IsJointlyNaturallyContinuous u v)
    (hu_nc : ¬ ∃ c : ℝ, ∀ n : ℕ+, u n = c) (hv_nc : ¬ ∃ c : ℝ, ∀ n : ℕ+, v n = c) :
    corrCoeff v u = 1 ↔ ∀ n : ℕ+, u n = regSlope u v * v n + regIntercept u v := by
  have hsymm : corrCoeff v u = corrCoeff u v := by simp only [corrCoeff, mul_comm]
  rcases huv with ⟨d, ⟨hd, P, hP⟩, hu_uc, hv_uc⟩
  let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
  let _ := completionMeasurableSpace d
  have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
  have hdu_ne : dispersion u ≠ 0 := fun h0 ↦
    hu_nc ((dispersion_eq_zero_iff_const ⟨d, ⟨hd, P, hP⟩, hu_uc⟩).mp h0)
  let a : ℝ := regSlope u v; let b : ℝ := regIntercept u v
  let w : ℕ+ → ℝ := fun n ↦ u n - a * v n - b
  have hw_jnc : IsNaturallyContinuous w :=
    ⟨d, ⟨hd, P, hP⟩, (uc_lincomb_of_joint d hd P hP hu_uc hv_uc
      (g := fun x y ↦ x - a * y - b) (by fun_prop)).1⟩
  have hw_mean : meanVal w = 0 := meanVal_aff_eq_zero d hd P hP hu_uc hv_uc a
  have hdisp := dispersion_sub_reg_eq ⟨d, ⟨hd, P, hP⟩, hu_uc, hv_uc⟩ hv_nc
  change dispersion w = (1 - (corrCoeff u v) ^ 2) * dispersion u at hdisp
  rw [hsymm]
  constructor
  · intro h1
    obtain ⟨c, hc⟩ := (dispersion_eq_zero_iff_const hw_jnc).mp (by rw [hdisp, h1]; ring)
    have hwc : meanVal w = c := by
      have hw_eq : w = fun _ ↦ c := funext hc
      rw [hw_eq]; exact (hasMeanVal_const c).meanVal_eq
    intro n; have hwn : u n - a * v n - b = 0 := (hc n).trans (hwc.symm.trans hw_mean); linarith
  · intro hline
    have hdw0 : dispersion w = 0 := (dispersion_eq_zero_iff_const hw_jnc).mpr
      ⟨0, fun n ↦ by change u n - a * v n - b = 0; linarith [hline n]⟩
    rw [hdw0] at hdisp
    have hsq1 : (corrCoeff u v) ^ 2 = 1 := by
      rcases mul_eq_zero.mp hdisp.symm with h | h
      · linarith
      · exact absurd h hdu_ne
    have hcorr_nn : 0 ≤ corrCoeff u v :=
      div_nonneg (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rcases mul_eq_zero.mp (by linarith : (corrCoeff u v - 1) * (corrCoeff u v + 1) = 0) with
      h | h <;> linarith

/-- Jointly naturally continuous sequences `u` and `v` are equal if and only if
`E(v) = E(u)`, `E(u^2) = E(v^2)`, and `E(uv) = E(v^2)`. -/
theorem eq_iff_meanVal_sq_eq_of_jointlyNaturallyContinuous {u v : ℕ+ → ℝ}
    (huv : IsJointlyNaturallyContinuous u v) :
    (∀ n : ℕ+, u n = v n) ↔
      meanVal v = meanVal u ∧
      meanVal (fun n ↦ u n ^ 2) = meanVal (fun n ↦ v n ^ 2) ∧
      meanVal (fun n ↦ u n * v n) = meanVal (fun n ↦ v n ^ 2) := by
  constructor
  · intro heq; rw [funext heq]; exact ⟨rfl, rfl, by simp_rw [sq]⟩
  · rintro ⟨hm_eq, hsq_eq, hmul_eq⟩
    rcases huv with ⟨d, ⟨hd, P, hP⟩, hu_uc, hv_uc⟩
    let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
    let _ := completionMeasurableSpace d
    have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
    let w : ℕ+ → ℝ := fun n ↦ u n - v n
    have hw := uc_lincomb_of_joint d hd P hP hu_uc hv_uc (g := fun x y ↦ x - y) (by fun_prop)
    have hm_w : meanVal w = 0 := by
      have hm := (hasMeanVal_of_uc d hd P hP hu_uc).sub (hasMeanVal_of_uc d hd P hP hv_uc)
      rw [hm_eq, sub_self] at hm; exact hm.meanVal_eq
    have hu2 := uc_lincomb_of_joint d hd P hP hu_uc hv_uc (g := fun x _ ↦ x ^ 2) (by fun_prop)
    have hv2 := uc_lincomb_of_joint d hd P hP hu_uc hv_uc (g := fun _ y ↦ y ^ 2) (by fun_prop)
    have huv_m := uc_lincomb_of_joint d hd P hP hu_uc hv_uc (g := fun x y ↦ x * y) (by fun_prop)
    have hm_w2 : hasMeanVal (fun n ↦ (w n - meanVal w) ^ 2)
        (meanVal (fun n ↦ u n ^ 2) - 2 * meanVal (fun n ↦ u n * v n) +
          meanVal (fun n ↦ v n ^ 2)) := by
      rw [show (fun n ↦ (w n - meanVal w) ^ 2) =
        fun n ↦ u n ^ 2 - 2 * (u n * v n) + v n ^ 2 from
          funext fun n ↦ by simp only [w, hm_w, sub_zero]; ring]
      exact ((hasMeanVal_of_uc d hd P hP hu2.1).sub
        ((hasMeanVal_of_uc d hd P hP huv_m.1).const_mul 2)).add
        (hasMeanVal_of_uc d hd P hP hv2.1)
    have hdisp_w : dispersion w = 0 := by
      rw [dispersion_eq_meanVal, hm_w2.meanVal_eq, hsq_eq, hmul_eq]; ring
    obtain ⟨c, hc⟩ := (dispersion_eq_zero_iff_const ⟨d, ⟨hd, P, hP⟩, hw.1⟩).mp hdisp_w
    have hwc : meanVal w = c := by
      have hw_eq : w = fun _ ↦ c := funext hc
      rw [hw_eq]; exact (hasMeanVal_const c).meanVal_eq
    intro n; exact sub_eq_zero.mp ((hc n).trans (hwc.symm.trans hm_w))

private lemma tendsto_measure_Iic_of_dense_eq (μ : Measure ℝ) [IsFiniteMeasure μ]
    (s : ℕ → ℝ) (hs_mem : ∀ k : ℕ, s k ∈ Set.Ioo (1 / ((k : ℝ) + 2)) (1 / ((k : ℝ) + 1)))
    (x : ℝ) :
    Tendsto (fun k : ℕ ↦ μ (Set.Iio (x + s k))) atTop (𝓝 (μ (Set.Iic x))) := by
  let S : ℕ → Set ℝ := fun k ↦ Set.Iio (x + 1 / ((k : ℝ) + 1))
  have hS_anti : Antitone S := fun i j hij t ht ↦ by
    simp only [S, Set.mem_Iio] at ht ⊢
    have hij' : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hij
    linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (i : ℝ) + 1) hij']
  have hS_inter : (⋂ k : ℕ, S k) = Set.Iic x := by
    ext t; simp only [S, Set.mem_iInter, Set.mem_Iio, Set.mem_Iic]
    refine ⟨fun ht ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_,
      fun htx k ↦ by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; linarith [ht k]
  have hlim : Tendsto (fun k : ℕ ↦ μ (S k)) atTop (𝓝 (μ (Set.Iic x))) := by
    have ht := tendsto_measure_iInter_atTop (μ := μ)
      (fun k ↦ measurableSet_Iio.nullMeasurableSet) hS_anti ⟨0, measure_ne_top μ _⟩
    rwa [hS_inter] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hlim.comp (tendsto_add_atTop_nat 1)) hlim
    (fun k ↦ measure_mono (Set.Iio_subset_Iio ?_)) (fun k ↦ measure_mono (Set.Iio_subset_Iio ?_))
  · have heq : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    simp only [heq]; linarith [(hs_mem k).1]
  · linarith [(hs_mem k).2]

/-- If jointly naturally continuous sequences `u, v` have the same weak asymptotic distribution
function `F` and satisfy `E(u v) = E(v^2)`, then `u n = v n` for all `n : ℕ+` (generalizing the
bounded `[a, b]` (`a < b`) source statement, since naturally continuous sequences are bounded). -/
theorem eq_of_same_weakAsymptoticDistFun_of_meanVal_mul {u v : ℕ+ → ℝ}
    (huv : IsJointlyNaturallyContinuous u v)
    (hF : ∃ F : ℝ → ℝ, HasWeakAsymptoticDistFun u F ∧ HasWeakAsymptoticDistFun v F)
    (hmul : meanVal (fun n ↦ u n * v n) = meanVal (fun n ↦ v n ^ 2)) :
    ∀ n : ℕ+, u n = v n := by
  rcases hF with ⟨F, hFu, hFv⟩
  rcases huv with ⟨d, ⟨hd, P, hP⟩, hu_uc, hv_uc⟩
  let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
  let _ := completionMeasurableSpace d
  have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
  have _ : IsProbabilityMeasure P := hP.1
  let X := naturalMeasureDensitySpace d hd P hP.1
  have hu_seq : IsSeqUniformlyContinuous X.emb u :=
    (isSeqUniformlyContinuous_coe_iff_uniformContinuous d u).mpr hu_uc
  have hv_seq : IsSeqUniformlyContinuous X.emb v :=
    (isSeqUniformlyContinuous_coe_iff_uniformContinuous d v).mpr hv_uc
  let Gu : ℝ → ℝ := fun x ↦ P.real (seqExt X u ⁻¹' Set.Iio x)
  let Gv : ℝ → ℝ := fun x ↦ P.real (seqExt X v ⁻¹' Set.Iio x)
  have hGu_weak := hasWeakMeasureDistFun_of_isSeqUniformlyContinuous X hu_seq
  have hGv_weak := hasWeakMeasureDistFun_of_isSeqUniformlyContinuous X hv_seq
  let C : Set ℝ :=
    {x | ¬ ContinuousAt F x} ∪ ({x | ¬ ContinuousAt Gu x} ∪ {x | ¬ ContinuousAt Gv x})
  have hC_count : C.Countable := hFu.2.2.1.countable_not_continuousAt.union
    (hGu_weak.1.countable_not_continuousAt.union hGv_weak.1.countable_not_continuousAt)
  let μu : Measure ℝ := P.map (seqExt X u); let μv : Measure ℝ := P.map (seqExt X v)
  have hμu_prob : IsProbabilityMeasure μu :=
    (Measure.isProbabilityMeasure_map_iff (measurable_seqExt X hu_seq).aemeasurable).mpr hP.1
  have hμv_prob : IsProbabilityMeasure μv :=
    (Measure.isProbabilityMeasure_map_iff (measurable_seqExt X hv_seq).aemeasurable).mpr hP.1
  have hμ_Iio_eq : ∀ t : ℝ, t ∉ C → μu (Set.Iio t) = μv (Set.Iio t) := fun t ht ↦ by
    have hGu_at := hGu_weak.2 t (not_not.mp fun h ↦ ht (Or.inr (Or.inl h)))
    have hGv_at := hGv_weak.2 t (not_not.mp fun h ↦ ht (Or.inr (Or.inr h)))
    have hF_eq_u : Gu t = F t :=
      ((mem_asymptoticDensitySystem_of_mem_measureDensityMeasurable X hP.2.1 hGu_at.1).2.trans
        hGu_at.2).symm.trans (hFu.2.2.2.2.2.2 t (not_not.mp fun h ↦ ht (Or.inl h))).2
    have hF_eq_v : Gv t = F t :=
      ((mem_asymptoticDensitySystem_of_mem_measureDensityMeasurable X hP.2.1 hGv_at.1).2.trans
        hGv_at.2).symm.trans (hFv.2.2.2.2.2.2 t (not_not.mp fun h ↦ ht (Or.inl h))).2
    rw [Measure.map_apply (measurable_seqExt X hu_seq) measurableSet_Iio,
      Measure.map_apply (measurable_seqExt X hv_seq) measurableSet_Iio,
      ← ENNReal.ofReal_toReal (measure_ne_top P (seqExt X u ⁻¹' Set.Iio t)),
      ← ENNReal.ofReal_toReal (measure_ne_top P (seqExt X v ⁻¹' Set.Iio t))]
    change ENNReal.ofReal (Gu t) = ENNReal.ofReal (Gv t); rw [hF_eq_u, hF_eq_v]
  have hμ_eq : μu = μv := Measure.ext_of_Iic μu μv fun x ↦ by
    have hchoose : ∀ k : ℕ, ∃ y ∈ Set.Ioo (x + 1 / ((k : ℝ) + 2)) (x + 1 / ((k : ℝ) + 1)),
        y ∉ C := fun k ↦ exists_mem_Ioo_notMem_countable hC_count (by
      have hdiv : 1 / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      linarith)
    choose y hy_mem hy_not using hchoose
    let s : ℕ → ℝ := fun k ↦ y k - x
    have hs_mem : ∀ k : ℕ, s k ∈ Set.Ioo (1 / ((k : ℝ) + 2)) (1 / ((k : ℝ) + 1)) :=
      fun k ↦ ⟨by linarith [(hy_mem k).1], by linarith [(hy_mem k).2]⟩
    have hu_lim := tendsto_measure_Iic_of_dense_eq μu s hs_mem x
    have hv_lim := tendsto_measure_Iic_of_dense_eq μv s hs_mem x
    have hs_eq : (fun k : ℕ ↦ μu (Set.Iio (x + s k))) = fun k : ℕ ↦ μv (Set.Iio (x + s k)) :=
      funext fun k ↦ by rw [show x + s k = y k by simp [s]]; exact hμ_Iio_eq (y k) (hy_not k)
    rw [hs_eq] at hu_lim; exact tendsto_nhds_unique hu_lim hv_lim
  have hmean_eq : meanVal v = meanVal u := by
    have hmu : meanVal u = ∫ α, seqExt X u α ∂P := meanVal_eq_integral_seqExt d hd P hP hu_uc
    have hmv : meanVal v = ∫ α, seqExt X v α ∂P := meanVal_eq_integral_seqExt d hd P hP hv_uc
    have hiu : ∫ α, seqExt X u α ∂P = ∫ x, x ∂μu := (integral_map
      (measurable_seqExt X hu_seq).aemeasurable continuous_id.aestronglyMeasurable).symm
    have hiv : ∫ α, seqExt X v α ∂P = ∫ x, x ∂μv := (integral_map
      (measurable_seqExt X hv_seq).aemeasurable continuous_id.aestronglyMeasurable).symm
    rw [hmv, hmu, hiu, hiv, hμ_eq]
  have hu2 := uc_lincomb_of_joint d hd P hP hu_uc hv_uc (g := fun x _ ↦ x ^ 2) (by fun_prop)
  have hv2 := uc_lincomb_of_joint d hd P hP hu_uc hv_uc (g := fun _ y ↦ y ^ 2) (by fun_prop)
  have hsq_eq : meanVal (fun n ↦ u n ^ 2) = meanVal (fun n ↦ v n ^ 2) := by
    have hmu2 : meanVal (fun n ↦ u n ^ 2) = ∫ α, seqExt X (fun n ↦ u n ^ 2) α ∂P :=
      meanVal_eq_integral_seqExt d hd P hP hu2.1
    have hmv2 : meanVal (fun n ↦ v n ^ 2) = ∫ α, seqExt X (fun n ↦ v n ^ 2) α ∂P :=
      meanVal_eq_integral_seqExt d hd P hP hv2.1
    have hiu2 : ∫ α, seqExt X u α ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂μu := (integral_map
      (measurable_seqExt X hu_seq).aemeasurable (continuous_pow 2).aestronglyMeasurable).symm
    have hiv2 : ∫ α, seqExt X v α ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂μv := (integral_map
      (measurable_seqExt X hv_seq).aemeasurable (continuous_pow 2).aestronglyMeasurable).symm
    rw [hmu2, hmv2, hu2.2, hv2.2, hiu2, hiv2, hμ_eq]
  exact (eq_iff_meanVal_sq_eq_of_jointlyNaturallyContinuous
    ⟨d, ⟨hd, P, hP⟩, hu_uc, hv_uc⟩).mpr ⟨hmean_eq, hsq_eq, hmul⟩

/-! ### Section 5: Characterization of Naturality -/

/-- A sequence `v : ℕ+ → ℝ` is *strongly positive* on `S : Set ℕ+` if there exists `k > 0`
such that `k ≤ v n` for all `n ∈ S`. -/
def IsStronglyPositiveOn (v : ℕ+ → ℝ) (S : Set ℕ+) : Prop :=
  ∃ k > 0, ∀ n ∈ S, k ≤ v n

/-- Definitional unfolding of `IsStronglyPositiveOn`. -/
lemma isStronglyPositiveOn_def (v : ℕ+ → ℝ) (S : Set ℕ+) :
    IsStronglyPositiveOn v S ↔ ∃ k > 0, ∀ n ∈ S, k ≤ v n := Iff.rfl

/-- A totally bounded metric `d` on `ℕ+` is natural if and only if every `d`-uniformly continuous
sequence has a mean value, and every nonnegative `d`-uniformly continuous sequence that is strongly
positive on some closed `d`-ball has strictly positive mean value. -/
theorem isNaturalMetric_iff_exists_meanVal_and_pos_of_closedBall (d : MetricSpace ℕ+)
    (hd : @TotallyBounded ℕ+ d.toUniformSpace Set.univ) :
    IsNaturalMetric d ↔
      (∀ v : ℕ+ → ℝ, @UniformContinuous ℕ+ ℝ d.toUniformSpace _ v →
        ∃ m : ℝ, hasMeanVal v m) ∧
      (∀ v : ℕ+ → ℝ, @UniformContinuous ℕ+ ℝ d.toUniformSpace _ v →
        (∀ n, 0 ≤ v n) →
        (∃ n₀ : ℕ+, ∃ r : ℝ, 0 < r ∧
          IsStronglyPositiveOn v (@Metric.closedBall ℕ+ d.toPseudoMetricSpace n₀ r)) →
        0 < meanVal v) := by
  let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
  let _ := completionMeasurableSpace d
  have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
  constructor
  · rintro ⟨_, P, hP⟩
    let X := naturalMeasureDensitySpace d hd P hP.1
    have _ : IsProbabilityMeasure P := hP.1
    refine ⟨fun v hv ↦ ⟨∫ α, seqExt X v α ∂P, hasMeanVal_eq_integral_seqExt d hd P hP hv⟩, ?_⟩
    rintro v hv hv_nn ⟨n₀, r, hr, k, hk_pos, hk_ball⟩
    have hv_seq : IsSeqUniformlyContinuous X.emb v :=
      (isSeqUniformlyContinuous_coe_iff_uniformContinuous d v).mpr hv
    have hf_nn : ∀ α : UniformSpace.Completion ℕ+, 0 ≤ seqExt X v α := fun α ↦ by
      have hsub : closure (Set.range X.emb) ⊆ seqExt X v ⁻¹' Set.Ici 0 :=
        closure_minimal (fun _ ⟨n, hn⟩ ↦ by
          rw [← hn, Set.mem_preimage, Set.mem_Ici, seqExt_apply_emb X hv_seq n]; exact hv_nn n)
          (isClosed_Ici.preimage (continuous_seqExt X hv_seq))
      rw [X.denseRange_emb.closure_range] at hsub; exact hsub (Set.mem_univ α)
    let U : Set (UniformSpace.Completion ℕ+) := Metric.ball (X.emb n₀) r
    have hU_open : IsOpen U := Metric.isOpen_ball
    have hU_pos : 0 < P.real U := ENNReal.toReal_pos
      (hP.2.2 U hU_open ⟨X.emb n₀, Metric.mem_ball_self hr⟩).ne' (measure_ne_top P U)
    have hU_ge_k : ∀ α ∈ U, k ≤ seqExt X v α := fun α hα ↦ by
      have hsub : U ⊆ closure (X.emb '' @Metric.closedBall ℕ+ d.toPseudoMetricSpace n₀ r) :=
        fun β hβ ↦ mem_closure_iff.mpr fun V hV hβV ↦ by
          obtain ⟨_, ⟨γV, γU⟩, m, rfl⟩ :=
            X.denseRange_emb.inter_open_nonempty _ (hV.inter hU_open) ⟨β, hβV, hβ⟩
          refine ⟨X.emb m, γV, m, ?_, rfl⟩
          change dist m n₀ ≤ r
          rw [← UniformSpace.Completion.dist_eq m n₀]; exact (Metric.mem_ball.mp γU).le
      have hcl : closure (X.emb '' @Metric.closedBall ℕ+ d.toPseudoMetricSpace n₀ r) ⊆
          seqExt X v ⁻¹' Set.Ici k :=
        closure_minimal (fun _ ⟨n, hn, hne⟩ ↦ by
          rw [← hne, Set.mem_preimage, Set.mem_Ici, seqExt_apply_emb X hv_seq n]
          exact hk_ball n hn) (isClosed_Ici.preimage (continuous_seqExt X hv_seq))
      exact hcl (hsub hα)
    have hind_le : ∀ α, U.indicator (fun _ ↦ k) α ≤ seqExt X v α := fun α ↦ by
      by_cases hα : α ∈ U
      · simpa only [Set.indicator_of_mem hα] using hU_ge_k α hα
      · simpa only [Set.indicator_of_notMem hα] using hf_nn α
    have hmean : meanVal v = ∫ α, seqExt X v α ∂P := meanVal_eq_integral_seqExt d hd P hP hv
    rw [hmean]
    calc (0 : ℝ) < k * P.real U := mul_pos hk_pos hU_pos
      _ = ∫ α, U.indicator (fun _ ↦ k) α ∂P := by
          rw [integral_indicator hU_open.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ α, seqExt X v α ∂P := integral_mono
          ((integrable_const k).indicator hU_open.measurableSet)
          ((continuous_seqExt X hv_seq).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) hind_le
  · rintro ⟨hexists, hpos⟩
    refine ⟨hd, ?_⟩
    let M := UniformSpace.Completion ℕ+
    let seq : C_c(M, ℝ) → ℕ+ → ℝ := fun g n ↦ g (n : M)
    have hseq_uc : ∀ g : C_c(M, ℝ), @UniformContinuous ℕ+ ℝ d.toUniformSpace _ (seq g) :=
      fun g ↦ (CompactSpace.uniformContinuous_of_continuous g.continuous).comp
        (UniformSpace.Completion.uniformContinuous_coe ℕ+)
    have hseq_has : ∀ g : C_c(M, ℝ), hasMeanVal (seq g) (meanVal (seq g)) := fun g ↦ by
      obtain ⟨m, hm⟩ := hexists (seq g) (hseq_uc g); rwa [hm.meanVal_eq]
    let Λ : C_c(M, ℝ) →ₚ[ℝ] ℝ :=
      { toFun := fun g ↦ meanVal (seq g)
        map_add' := fun g₁ g₂ ↦ ((hseq_has g₁).add (hseq_has g₂)).meanVal_eq
        map_smul' := fun c g ↦ ((hseq_has g).const_mul c).meanVal_eq
        monotone' := fun g₁ g₂ hle ↦ (hseq_has g₁).mono (hseq_has g₂) fun n ↦ hle _ }
    let P : Measure M := RealRMK.rieszMeasure Λ
    have hP_int : ∀ f : C(M, ℝ), ∫ α, f α ∂P = meanVal (fun n ↦ f (n : M)) :=
      fun f ↦ RealRMK.integral_rieszMeasure Λ ⟨f, HasCompactSupport.of_compactSpace f⟩
    have hP_prob : IsProbabilityMeasure P := ⟨by
      have h1 : P.real Set.univ = 1 := by
        simpa [integral_const, smul_eq_mul, mul_one] using
          (hP_int 1).trans (hasMeanVal_const 1).meanVal_eq
      rwa [Measure.real, ENNReal.toReal_eq_one_iff] at h1⟩
    refine ⟨P, hP_prob, ?_, ?_⟩
    · intro f
      have hf : hasMeanVal (fun n ↦ f (n : M)) (meanVal (fun n ↦ f (n : M))) :=
        hseq_has ⟨f, HasCompactSupport.of_compactSpace f⟩
      rwa [← hP_int f] at hf
    · intro U hU ⟨α₀, hα₀⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU α₀ hα₀
      obtain ⟨_, hn₀_ball, n₀, rfl⟩ :=
        (UniformSpace.Completion.denseRange_coe (α := ℕ+)).inter_open_nonempty
          (Metric.ball α₀ (ε / 2)) Metric.isOpen_ball ⟨α₀, Metric.mem_ball_self (half_pos hε)⟩
      let δ : ℝ := ε / 2; have hδ : 0 < δ := half_pos hε
      have hball_sub : Metric.ball (n₀ : M) δ ⊆ U := fun α hα ↦ hball <| by
        rw [Metric.mem_ball] at hα hn₀_ball ⊢
        calc dist α α₀ ≤ dist α (n₀ : M) + dist (n₀ : M) α₀ := dist_triangle _ _ _
          _ < δ + ε / 2 := add_lt_add hα hn₀_ball
          _ = ε := by simp [δ]
      let φ : M → ℝ := fun α ↦ max 0 (1 - dist α (n₀ : M) / δ)
      have hφ_cont : Continuous φ := continuous_const.max (continuous_const.sub
        ((continuous_dist.comp (continuous_id.prodMk continuous_const)).div_const δ))
      have hφ_uc : @UniformContinuous ℕ+ ℝ d.toUniformSpace _ (fun n ↦ φ (n : M)) :=
        (CompactSpace.uniformContinuous_of_continuous hφ_cont).comp
          (UniformSpace.Completion.uniformContinuous_coe ℕ+)
      have hφ_sp : IsStronglyPositiveOn (fun n ↦ φ (n : M))
          (@Metric.closedBall ℕ+ d.toPseudoMetricSpace n₀ (δ / 2)) :=
        ⟨1 / 2, by norm_num, fun n hn ↦ by
          have hle : dist (n : M) (n₀ : M) ≤ 1 / 2 * δ := by
            simpa only [Metric.mem_closedBall, UniformSpace.Completion.dist_eq] using
              (hn : dist n n₀ ≤ δ / 2).trans_eq (by ring)
          exact le_max_of_le_right (by linarith [(div_le_iff₀ hδ).mpr hle])⟩
      have hφ_int_pos : 0 < ∫ α, φ α ∂P := by
        rw [show ∫ α, φ α ∂P = meanVal (fun n ↦ φ (n : M)) from hP_int ⟨φ, hφ_cont⟩]
        exact hpos _ hφ_uc (fun _ ↦ le_max_left _ _) ⟨n₀, δ / 2, half_pos hδ, hφ_sp⟩
      have hφ_le_ind : ∀ α : M, φ α ≤ U.indicator (fun _ ↦ (1 : ℝ)) α := fun α ↦ by
        by_cases hαU : α ∈ U
        · rw [Set.indicator_of_mem hαU]
          exact max_le zero_le_one
            (by linarith [div_nonneg (dist_nonneg : 0 ≤ dist α (n₀ : M)) hδ.le])
        · rw [Set.indicator_of_notMem hαU]
          have hnot : δ ≤ dist α (n₀ : M) := by
            simpa [Metric.mem_ball] using fun h ↦ hαU (hball_sub h)
          exact max_le le_rfl (by linarith [(one_le_div hδ).mpr hnot])
      have hU_real_pos : 0 < P.real U := calc
        (0 : ℝ) < ∫ α, φ α ∂P := hφ_int_pos
        _ ≤ ∫ α, U.indicator (fun _ ↦ (1 : ℝ)) α ∂P := integral_mono
            (hφ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            ((integrable_const 1).indicator hU.measurableSet) hφ_le_ind
        _ = P.real U := integral_indicator_one hU.measurableSet
      simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P U)] using
        ENNReal.ofReal_pos.mpr hU_real_pos

/-- A metric `d` on `ℕ+` is natural if and only if:
(i) every open `d`-ball centered in `ℕ+` contains a smaller positive-radius `d`-ball belonging to
`asymptoticDensitySystem` with strictly positive asymptotic density, and
(ii) for every `ε > 0`, `ℕ+` admits a finite partition into bounded sets in
`asymptoticDensitySystem` of diameter strictly less than `ε`. -/
theorem isNaturalMetric_iff_ball_density_and_partition (d : MetricSpace ℕ+) :
    IsNaturalMetric d ↔
      (∀ (n : ℕ+) {ε : ℝ}, 0 < ε →
        ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε ∧
          (@Metric.ball ℕ+ d.toPseudoMetricSpace n ε') ∈ asymptoticDensitySystem ∧
          0 < asymptoticDensity (@Metric.ball ℕ+ d.toPseudoMetricSpace n ε')) ∧
      (∀ {ε : ℝ}, 0 < ε →
        ∃ (k : ℕ) (S : Fin k → Set ℕ+),
          Set.univ.PairwiseDisjoint S ∧ (⋃ i, S i) = Set.univ ∧
          (∀ i, S i ∈ asymptoticDensitySystem) ∧
          (∀ i, @Bornology.IsBounded ℕ+ d.toPseudoMetricSpace.toBornology (S i) ∧
            @Metric.diam ℕ+ d.toPseudoMetricSpace (S i) < ε)) := by
  let _ := d
  constructor
  · rintro ⟨hd, P, hP⟩
    let _ := compactSpace_completion_of_totallyBounded d hd
    let _ := completionMeasurableSpace d
    have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
    have _ : IsProbabilityMeasure P := hP.1
    let M := UniformSpace.Completion ℕ+
    constructor
    · intro n ε hε
      obtain ⟨u, _, hb, _, hp⟩ := exists_strictMono_tendsto_isPContinuitySet_ball P (n : M) hε
      have hpre : ((↑) : ℕ+ → M) ⁻¹' Metric.ball (n : M) (u 0) =
          @Metric.ball ℕ+ d.toPseudoMetricSpace n (u 0) := by ext m; simp [Metric.mem_ball]
      have hud := (isUniformlyDistributedIn_iff_forall_isPContinuitySet P ((↑) : ℕ+ → M)).mp
        hP.2.1 _ (hp 0)
      rw [hpre] at hud
      exact ⟨u 0, (hb 0).1, (hb 0).2.le, hud.1, hud.2 ▸ ENNReal.toReal_pos
        (hP.2.2 _ Metric.isOpen_ball ⟨(n : M), Metric.mem_ball_self (hb 0).1⟩).ne'
        (measure_ne_top P _)⟩
    · intro ε hε
      have hball_pc : ∀ α : M, ∃ r : ℝ, 0 < r ∧ r < ε / 3 ∧
          IsPContinuitySet P (Metric.ball α r) := fun α ↦
        let ⟨u, _, hb, _, hp⟩ := exists_strictMono_tendsto_isPContinuitySet_ball P α
          (by positivity : (0 : ℝ) < ε / 3)
        ⟨u 0, (hb 0).1, (hb 0).2, hp 0⟩
      choose r hr_pos hr_lt hr_pc using hball_pc
      obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
        (fun α : M ↦ Metric.ball α (r α)) (fun _ ↦ Metric.isOpen_ball) fun α _ ↦
        Set.mem_iUnion.mpr ⟨α, Metric.mem_ball_self (hr_pos α)⟩
      let e := t.equivFin
      let A : Fin t.card → Set M := fun i ↦ Metric.ball (e.symm i).1 (r (e.symm i).1)
      have hA_cov : (⋃ i, A i) = Set.univ := Set.eq_univ_iff_forall.mpr fun α ↦ by
        obtain ⟨β, hβt, hαβ⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ α))
        exact Set.mem_iUnion.mpr ⟨e ⟨β, hβt⟩, by simpa [A, e.symm_apply_apply] using hαβ⟩
      let B : Fin t.card → Set M := fun i ↦ A i \ ⋃ j : Fin t.card, ⋃ (_ : j < i), A j
      have hB_disj : Set.univ.PairwiseDisjoint B := fun i _ j _ hij ↦ Set.disjoint_left.mpr
        fun α hαi hαj ↦ (lt_or_gt_of_ne hij).elim
          (fun hlt ↦ hαj.2 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hlt, hαi.1⟩⟩))
          (fun hgt ↦ hαi.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hgt, hαj.1⟩⟩))
      have hB_cov : (⋃ i, B i) = Set.univ := Set.eq_univ_iff_forall.mpr fun α ↦ by
        classical
        have hne : (Finset.univ.filter fun i : Fin t.card ↦ α ∈ A i).Nonempty :=
          let ⟨i, hi⟩ := Set.mem_iUnion.mp (hA_cov ▸ Set.mem_univ α)
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        let i₀ := (Finset.univ.filter fun i : Fin t.card ↦ α ∈ A i).min' hne
        exact Set.mem_iUnion.mpr ⟨i₀, (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2, by
          simp only [Set.mem_iUnion, not_exists]; exact fun j hj hαj ↦
            (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hαj⟩)).not_gt hj⟩
      have hB_pc : ∀ i, IsPContinuitySet P (B i) := fun i ↦ by
        classical
        change B i ∈ {s : Set M | IsPContinuitySet P s}
        refine (isSetAlgebra_isPContinuitySet P).sdiff_mem (hr_pc (e.symm i).1) ?_
        have hbi : (⋃ j ∈ Finset.univ.filter (fun j : Fin t.card ↦ j < i), A j) ∈
            {s : Set M | IsPContinuitySet P s} :=
          (isSetAlgebra_isPContinuitySet P).biUnion_mem _ fun j _ ↦ hr_pc (e.symm j).1
        simpa [Set.mem_iUnion, Finset.mem_filter] using hbi
      let S : Fin t.card → Set ℕ+ := fun i ↦ ((↑) : ℕ+ → M) ⁻¹' B i
      refine ⟨t.card, S,
        fun i _ j _ hij ↦ (hB_disj (Set.mem_univ i) (Set.mem_univ j) hij).preimage _,
        ?_, fun i ↦ ((isUniformlyDistributedIn_iff_forall_isPContinuitySet P
          ((↑) : ℕ+ → M)).mp hP.2.1 (B i) (hB_pc i)).1, ?_⟩
      · ext n; simp only [S, Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
        exact Set.mem_iUnion.mp (hB_cov ▸ Set.mem_univ (n : M))
      · intro i
        have hdist_le : ∀ m ∈ S i, ∀ n ∈ S i, dist m n ≤ 2 * (ε / 3) := fun m hm n hn ↦ by
          have hmA : (m : M) ∈ A i := hm.1; have hnA : (n : M) ∈ A i := hn.1
          rw [Metric.mem_ball] at hmA hnA; have hr_bound := hr_lt (e.symm i).1
          calc dist m n = dist (m : M) (n : M) := (UniformSpace.Completion.dist_eq m n).symm
            _ ≤ dist (m : M) (e.symm i).1 + dist (e.symm i).1 (n : M) := dist_triangle _ _ _
            _ = dist (m : M) (e.symm i).1 + dist (n : M) (e.symm i).1 := by nth_rw 2 [dist_comm]
            _ ≤ 2 * (ε / 3) := by linarith
        exact ⟨Metric.isBounded_iff.mpr ⟨2 * (ε / 3), hdist_le⟩,
          (Metric.diam_le_of_forall_dist_le (by positivity) hdist_le).trans_lt (by linarith)⟩
  · rintro ⟨hball, hpart⟩
    have hd : @TotallyBounded ℕ+ d.toUniformSpace Set.univ := by
      classical
      rw [Metric.totallyBounded_iff]; intro ε hε
      obtain ⟨k, S, _, hcov, _, hdiam⟩ := hpart hε
      let I : Finset (Fin k) := Finset.univ.filter fun i ↦ (S i).Nonempty
      let y : ∀ i ∈ I, ℕ+ := fun i hi ↦ (Finset.mem_filter.mp hi).2.choose
      refine ⟨Set.range fun p : I ↦ y p.1 p.2, Set.finite_range _, fun n _ ↦ ?_⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ n)
      have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨n, hi⟩⟩
      exact Set.mem_iUnion₂.mpr ⟨y i hiI, ⟨⟨i, hiI⟩, rfl⟩, (Metric.dist_le_diam_of_mem
        (hdiam i).1 hi (Finset.mem_filter.mp hiI).2.choose_spec).trans_lt (hdiam i).2⟩
    rw [isNaturalMetric_iff_exists_meanVal_and_pos_of_closedBall d hd]
    have hmean_exists : ∀ v : ℕ+ → ℝ, @UniformContinuous ℕ+ ℝ d.toUniformSpace _ v →
        ∃ m : ℝ, hasMeanVal v m := fun v hv ↦ by
      classical
      refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun η hη ↦ ?_)
      let δ : ℝ := η / 3; have hδ : 0 < δ := by positivity
      obtain ⟨ε, hε, huc⟩ := (Metric.uniformContinuous_iff.mp hv) δ hδ
      obtain ⟨k, S, hdisj, hcov, hS_dens, hS_diam⟩ := hpart hε
      let I : Finset (Fin k) := Finset.univ.filter fun i ↦ (S i).Nonempty
      let pick : Fin k → ℕ+ := fun i ↦ if hi : (S i).Nonempty then hi.choose else 1
      let vε : ℕ+ → ℝ := fun n ↦ ∑ i ∈ I, (S i).indicator (fun _ ↦ v (pick i)) n
      have hvε_diff : ∀ n : ℕ+, |v n - vε n| ≤ δ := fun n ↦ by
        obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ n)
        have hi₀I : i₀ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, ⟨n, hi₀⟩⟩
        have hvε_eq : vε n = v (pick i₀) := by
          rw [show vε n = ∑ i ∈ I, (S i).indicator (fun _ ↦ v (pick i)) n from rfl,
            Finset.sum_eq_single i₀]
          · simp [hi₀]
          · intro j _ hji
            simp [Set.disjoint_left.mp (hdisj (Set.mem_univ i₀) (Set.mem_univ j) hji.symm) hi₀]
          · exact fun hnot ↦ absurd hi₀I hnot
        have hpick_mem : pick i₀ ∈ S i₀ := by
          dsimp only [pick]; split_ifs with h
          · exact h.choose_spec
          · exact absurd ⟨n, hi₀⟩ h
        rw [hvε_eq, ← Real.dist_eq]
        exact (huc ((Metric.dist_le_diam_of_mem (hS_diam i₀).1 hi₀ hpick_mem).trans_lt
          (hS_diam i₀).2)).le
      have hces_diff : ∀ N : ℕ, |cesaroAvg v N - cesaroAvg vε N| ≤ δ := fun N ↦ by
        rw [← cesaroAvg_sub]
        refine le_trans ?_ (cesaroAvg_le_const hδ.le hvε_diff N)
        rw [cesaroAvg_def, cesaroAvg_def, abs_mul, abs_of_nonneg (by positivity)]
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
      have hvε_ces : cesaroAvg vε = fun N : ℕ ↦
          ∑ i ∈ I, v (pick i) * cesaroAvg ((S i).indicator (fun _ ↦ (1 : ℝ))) N := by
        ext N; change cesaroAvg (fun n ↦ ∑ i ∈ I, (S i).indicator (fun _ ↦ v (pick i)) n) N = _
        rw [cesaroAvg_finset_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← cesaroAvg_smul]; congr 1; ext n; by_cases hn : n ∈ S i <;> simp [hn]
      let L : ℝ := ∑ i ∈ I, v (pick i) * asymptoticDensity (S i)
      have hvε_lim : Tendsto (cesaroAvg vε) atTop (𝓝 L) := by
        rw [hvε_ces]; exact tendsto_finset_sum_real I _ _ fun i _ ↦
          (tendsto_cesaroAvg_of_mem_asymptoticDensitySystem (hS_dens i)).const_mul (v (pick i))
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hvε_lim) (η / 6) (by positivity)
      refine ⟨N₀, fun m hm n hn ↦ ?_⟩; rw [Real.dist_eq]
      have h1 : |cesaroAvg v m - cesaroAvg vε m| ≤ η / 3 := hces_diff m
      have h2 : |cesaroAvg vε n - cesaroAvg v n| ≤ η / 3 :=
        abs_sub_comm (cesaroAvg vε n) (cesaroAvg v n) ▸ hces_diff n
      have h3 : |cesaroAvg vε m - L| < η / 6 := Real.dist_eq _ _ ▸ hN₀ m hm
      have h4 : |L - cesaroAvg vε n| < η / 6 := by
        rw [abs_sub_comm]; exact Real.dist_eq _ _ ▸ hN₀ n hn
      linarith [abs_sub_le (cesaroAvg v m) (cesaroAvg vε m) (cesaroAvg v n),
        abs_sub_le (cesaroAvg vε m) L (cesaroAvg vε n),
        abs_sub_le (cesaroAvg vε m) (cesaroAvg vε n) (cesaroAvg v n)]
    refine ⟨hmean_exists, ?_⟩
    rintro v hv hv_nn ⟨n₀, r, hr, k, hk_pos, hk_ball⟩
    obtain ⟨ε', _, hε'_le, hS_dens, hS_pos⟩ := hball n₀ hr
    let S : Set ℕ+ := @Metric.ball ℕ+ d.toPseudoMetricSpace n₀ ε'
    have hle : ∀ n : ℕ+, k * S.indicator (fun _ ↦ (1 : ℝ)) n ≤ v n := fun n ↦ by
      by_cases hn : n ∈ S
      · simp only [Set.indicator_of_mem hn, mul_one]
        exact hk_ball n (Metric.ball_subset_closedBall (Metric.ball_subset_ball hε'_le hn))
      · simp only [Set.indicator_of_notMem hn, mul_zero]; exact hv_nn n
    obtain ⟨m, hm⟩ := hmean_exists v hv
    have hS_mean : hasMeanVal (fun n ↦ k * S.indicator (fun _ ↦ (1 : ℝ)) n)
        (k * asymptoticDensity S) := ((hasMeanVal_def _ _).mpr
      (tendsto_cesaroAvg_of_mem_asymptoticDensitySystem hS_dens)).const_mul k
    rw [hm.meanVal_eq]; exact lt_of_lt_of_le (mul_pos hk_pos hS_pos) (hS_mean.mono hm hle)

end Papers.arxiv_2205_15365
