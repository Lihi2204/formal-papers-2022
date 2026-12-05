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

public import PaperLib.Probability.StochasticGeometry.ScheduledMarkedCluster
public import Papers.arxiv_2208_14213.SystemModel
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# 3D Poisson Cluster Process Spatial Model and Reference Cluster Reception

This module formalizes the three-dimensional Poisson cluster process (PCP) and Thomas cluster
process (TCP) spatial law, Slivnyak conditioning at the reference fusion center (FC), and the
slotted Poisson molecular reception model of Azimi-Abarghouyi, Dhillon, and Tassiulas
(`arXiv:2208.14213v1`, Sections II.A, II.C, and IV), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_14213.parentClusterIntensity`,
  `Papers.arxiv_2208_14213.excludedParentIntensity`: homogeneous parent PPP intensity
  `λ_p * volume` on `Point3` and exclusion-zone restricted parent intensity on `{x | 2r₀ < ‖x‖}`.
- `Papers.arxiv_2208_14213.offspringSpatialMeasure`,
  `Papers.arxiv_2208_14213.tcpOffspringSpatialMeasure`,
  `Papers.arxiv_2208_14213.tcpClusterIntensity`: offspring spatial density measure, 3D TCP
  offspring probability measure for `0 < σ`, and daughter cluster intensity `c • ν_TCP`.
- `Papers.arxiv_2208_14213.pcpSpatialLaw`, `Papers.arxiv_2208_14213.pcpSpatialProcess`,
  `Papers.arxiv_2208_14213.isPoissonRandomMeasure_pcpSpatialLaw`,
  `Papers.arxiv_2208_14213.ae_isLocallyFiniteMeasure_pcpSpatialProcess_tcp`,
  `Papers.arxiv_2208_14213.ae_isIntegerValued_pcpSpatialProcess_tcp`,
  `Papers.arxiv_2208_14213.lintegral_pcpSpatialProcess_apply_tcp`: canonical 3D Neyman–Scott
  PCP realization on `Measure.poissonLaw`, almost-sure local finiteness and pathwise integrality,
  and mean intensity formula `λ_p * c * volume A`.
- `Papers.arxiv_2208_14213.slivnyak_addDirac_zero_eq`,
  `Papers.arxiv_2208_14213.lintegral_palm_referenceFC`,
  `Papers.arxiv_2208_14213.slivnyak_mecke_parentCluster`,
  `Papers.arxiv_2208_14213.slivnyak_shift_addDirac_zero_eq`: Slivnyak shift and Mecke
  identities and reference FC conditioning at `0 : Point3`.
- `Papers.arxiv_2208_14213.receivedSignalRate`,
  `Papers.arxiv_2208_14213.receivedMoleculeLawAtFC`,
  `Papers.arxiv_2208_14213.referenceClusterRate`,
  `Papers.arxiv_2208_14213.receivedSignalRate_at_origin_eq_referenceClusterRate`,
  `Papers.arxiv_2208_14213.scheduledClusterScheme_eq_markedClusterLaw`,
  `Papers.arxiv_2208_14213.receivedSignalRate_at_origin_eq_clusterShotNoise`: slotted Poisson
  reception rate (`\eqref{signal}`), scheduled multi-slot marked cluster connection, and Eq. (10)
  reference-cluster decomposition.

## Source correspondence

- `Bio_Nano_SG_Revised.tex` (`arXiv:2208.14213v1`):
  - Section II.A (lines 197–207): `parentClusterIntensity`, `excludedParentIntensity`,
    `offspringSpatialMeasure`, `tcpOffspringSpatialMeasure`, `tcpClusterIntensity`,
    `pcpSpatialLaw`, `pcpSpatialProcess`, `isPoissonRandomMeasure_pcpSpatialLaw`,
    `ae_isLocallyFiniteMeasure_pcpSpatialProcess_tcp`,
    `ae_isIntegerValued_pcpSpatialProcess_tcp`, `lintegral_pcpSpatialProcess_apply_tcp`,
    `ae_pcpSpatialProcess_eq_zero_of_nonpos`.
  - Section IV (line 296, Slivnyak's theorem): `slivnyak_addDirac_zero_eq`,
    `lintegral_palm_referenceFC`, `slivnyak_mecke_parentCluster`,
    `slivnyak_shift_addDirac_zero_eq`.
  - Section II.C Eq. (5) and Section IV Eq. (10): `receivedSignalRate`,
    `receivedMoleculeLawAtFC`, `referenceClusterRate`,
    `receivedSignalRate_at_origin_eq_referenceClusterRate`, `receivedMoleculeLawAtFC_at_origin_eq`,
    `scheduledClusterScheme_eq_markedClusterLaw`,
    `receivedSignalRate_at_origin_eq_clusterShotNoise`, `table1ClusterModel_witness`.

## Formalization notes

None (constructed directly on canonical `TauCeti.Probability.PointProcess.Poisson` carriers
within `namespace Papers.arxiv_2208_14213`).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_14213

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. 3D Poisson cluster process spatial model (Section II.A) -/

/-- Homogeneous intensity measure `λ_p * volume` on `Point3` for the parent PPP `Φ_p` of cluster
centers (fusion centers). -/
def parentClusterIntensity (lamP : ℝ) : Measure Point3 :=
  ENNReal.ofReal lamP • (volume : Measure Point3)

/-- Defining equation for `parentClusterIntensity`. -/
theorem parentClusterIntensity_def (lamP : ℝ) :
    parentClusterIntensity lamP = ENNReal.ofReal lamP • (volume : Measure Point3) := by rfl

/-- `parentClusterIntensity lamP` is finite on compact sets. -/
instance instIsFiniteMeasureOnCompactsParentClusterIntensity (lamP : ℝ) :
    IsFiniteMeasureOnCompacts (parentClusterIntensity lamP) := by
  rw [parentClusterIntensity_def]; exact IsFiniteMeasureOnCompacts.smul volume ENNReal.ofReal_ne_top

/-- `parentClusterIntensity lamP` is sigma-finite for every `lamP : ℝ`. -/
instance instSigmaFiniteParentClusterIntensity (lamP : ℝ) :
    SigmaFinite (parentClusterIntensity lamP) := inferInstance

/-- Evaluation of `parentClusterIntensity lamP` on any set `A : Set Point3`. -/
theorem parentClusterIntensity_apply (lamP : ℝ) (A : Set Point3) :
    parentClusterIntensity lamP A = ENNReal.ofReal lamP * volume A := by
  rw [parentClusterIntensity_def, smul_apply, smul_eq_mul]

/-- When `lamP ≤ 0`, `parentClusterIntensity lamP` vanishes. -/
theorem parentClusterIntensity_eq_zero_of_nonpos {lamP : ℝ} (hlamP : lamP ≤ 0) :
    parentClusterIntensity lamP = 0 := by
  rw [parentClusterIntensity_def, ENNReal.ofReal_of_nonpos hlamP, zero_smul]

/-- Exclusion-zone restricted parent intensity measure `λ_p * volume|_{‖x‖ > 2r₀}` enforcing the
minimum separation `2r₀` between non-overlapping spherical FCs of radius `r₀`. -/
def excludedParentIntensity (lamP r₀ : ℝ) : Measure Point3 :=
  ENNReal.ofReal lamP • volume.restrict {x : Point3 | 2 * r₀ < ‖x‖}

/-- Defining equation for `excludedParentIntensity`. -/
theorem excludedParentIntensity_def (lamP r₀ : ℝ) :
    excludedParentIntensity lamP r₀ =
      ENNReal.ofReal lamP • volume.restrict {x : Point3 | 2 * r₀ < ‖x‖} := by rfl

/-- `excludedParentIntensity lamP r₀` is finite on compact sets. -/
instance instIsFiniteMeasureOnCompactsExcludedParentIntensity (lamP r₀ : ℝ) :
    IsFiniteMeasureOnCompacts (excludedParentIntensity lamP r₀) := by
  rw [excludedParentIntensity_def]; exact IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top

/-- `excludedParentIntensity lamP r₀` is sigma-finite for every `lamP r₀ : ℝ`. -/
instance instSigmaFiniteExcludedParentIntensity (lamP r₀ : ℝ) :
    SigmaFinite (excludedParentIntensity lamP r₀) := inferInstance

/-- The excluded parent intensity is dominated by the full homogeneous parent intensity. -/
theorem excludedParentIntensity_le_parentClusterIntensity (lamP r₀ : ℝ) :
    excludedParentIntensity lamP r₀ ≤ parentClusterIntensity lamP := by
  refine Measure.le_intro fun s _ _ ↦ ?_
  rw [excludedParentIntensity_def, parentClusterIntensity_def, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Measure.restrict_le_self s) bot_le

/-- Spatial offspring distribution measure on `Point3` induced by a density `fY : Point3 → ℝ`
(`ν(A) = ∫_A (fY y)⁺ dy`). -/
def offspringSpatialMeasure (fY : Point3 → ℝ) : Measure Point3 :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (fY y))

/-- Defining equation for `offspringSpatialMeasure`. -/
theorem offspringSpatialMeasure_def (fY : Point3 → ℝ) :
    offspringSpatialMeasure fY = volume.withDensity (fun y ↦ ENNReal.ofReal (fY y)) := by rfl

/-- Set evaluation of `offspringSpatialMeasure fY` on any measurable set `A : Set Point3`. -/
theorem offspringSpatialMeasure_apply (fY : Point3 → ℝ) {A : Set Point3} (hA : MeasurableSet A) :
    offspringSpatialMeasure fY A = ∫⁻ y in A, ENNReal.ofReal (fY y) ∂volume := by
  rw [offspringSpatialMeasure_def, withDensity_apply _ hA]

/-- Offspring spatial probability measure on `Point3` for the 3D Thomas cluster process (TCP)
with standard deviation `σ`, built from `tcpOffspringPdf σ`. -/
def tcpOffspringSpatialMeasure (σ : ℝ) : Measure Point3 :=
  offspringSpatialMeasure (tcpOffspringPdf σ)

/-- Defining equation for `tcpOffspringSpatialMeasure`. -/
theorem tcpOffspringSpatialMeasure_def (σ : ℝ) :
    tcpOffspringSpatialMeasure σ = offspringSpatialMeasure (tcpOffspringPdf σ) := by rfl

/-- For `0 < σ`, `tcpOffspringPdf σ` is Bochner integrable with respect to `volume` on `Point3`. -/
theorem integrable_tcpOffspringPdf {σ : ℝ} (hσ : 0 < σ) :
    Integrable (tcpOffspringPdf σ) volume := by
  by_contra hnot
  have h0 : ∫ y : Point3, tcpOffspringPdf σ y = 0 := integral_undef hnot
  linarith [integral_tcpOffspringPdf hσ]

/-- For `0 < σ`, `tcpOffspringSpatialMeasure σ` has total mass `1` on `Point3`. -/
theorem tcpOffspringSpatialMeasure_univ {σ : ℝ} (hσ : 0 < σ) :
    tcpOffspringSpatialMeasure σ Set.univ = 1 := by
  rw [tcpOffspringSpatialMeasure_def, offspringSpatialMeasure_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hint := integrable_tcpOffspringPdf hσ
  have hnonneg : ∀ᵐ y ∂(volume : Measure Point3), 0 ≤ tcpOffspringPdf σ y :=
    ae_of_all _ (tcpOffspringPdf_nonneg hσ.le)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg, integral_tcpOffspringPdf hσ,
    ENNReal.ofReal_one]

/-- For `0 < σ`, `tcpOffspringSpatialMeasure σ` is a probability measure on `Point3`. -/
theorem isProbabilityMeasure_tcpOffspringSpatialMeasure {σ : ℝ} (hσ : 0 < σ) :
    IsProbabilityMeasure (tcpOffspringSpatialMeasure σ) :=
  ⟨tcpOffspringSpatialMeasure_univ hσ⟩

/-- For `σ ≤ 0`, `tcpOffspringSpatialMeasure σ` vanishes identically. -/
theorem tcpOffspringSpatialMeasure_eq_zero {σ : ℝ} (hσ : σ ≤ 0) :
    tcpOffspringSpatialMeasure σ = 0 := by
  have hnonpos (y : Point3) : tcpOffspringPdf σ y ≤ 0 := by
    rw [tcpOffspringPdf_def]
    rcases eq_or_lt_of_le hσ with rfl | hlt
    · simp
    · have hσ3 : σ ^ 3 < 0 := Odd.pow_neg (by decide) hlt
      have hden : (2 * Real.pi) ^ ((3 : ℝ) / 2) * σ ^ 3 < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hσ3
      exact mul_nonpos_of_nonpos_of_nonneg (one_div_nonpos.mpr hden.le) (Real.exp_pos _).le
  have hzero : (fun y : Point3 ↦ ENNReal.ofReal (tcpOffspringPdf σ y)) = 0 := by
    ext y
    exact ENNReal.ofReal_of_nonpos (hnonpos y)
  rw [tcpOffspringSpatialMeasure_def, offspringSpatialMeasure_def, hzero, withDensity_zero]

/-- `tcpOffspringSpatialMeasure σ` is a finite measure for every `σ : ℝ`. -/
instance instIsFiniteMeasureTcpOffspringSpatialMeasure (σ : ℝ) :
    IsFiniteMeasure (tcpOffspringSpatialMeasure σ) := by
  by_cases hσ : 0 < σ
  · have := isProbabilityMeasure_tcpOffspringSpatialMeasure hσ; infer_instance
  · rw [tcpOffspringSpatialMeasure_eq_zero (not_lt.mp hσ)]; infer_instance

/-- `tcpOffspringSpatialMeasure σ` is sigma-finite for every `σ : ℝ`. -/
instance instSigmaFiniteTcpOffspringSpatialMeasure (σ : ℝ) :
    SigmaFinite (tcpOffspringSpatialMeasure σ) := inferInstance

/-- Daughter cluster intensity measure `c • ν_TCP` on `Point3` for a 3D TCP with mean offspring
count `c` per cluster and Gaussian spread `σ`. -/
def tcpClusterIntensity (σ c : ℝ) : Measure Point3 :=
  ENNReal.ofReal c • tcpOffspringSpatialMeasure σ

/-- Defining equation for `tcpClusterIntensity`. -/
theorem tcpClusterIntensity_def (σ c : ℝ) :
    tcpClusterIntensity σ c = ENNReal.ofReal c • tcpOffspringSpatialMeasure σ := by rfl

/-- `tcpClusterIntensity σ c` is a finite measure on `Point3` for every `σ c : ℝ`. -/
instance instIsFiniteMeasureTcpClusterIntensity (σ c : ℝ) :
    IsFiniteMeasure (tcpClusterIntensity σ c) := by
  rw [tcpClusterIntensity_def]; exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- `tcpClusterIntensity σ c` is sigma-finite for every `σ c : ℝ`. -/
instance instSigmaFiniteTcpClusterIntensity (σ c : ℝ) :
    SigmaFinite (tcpClusterIntensity σ c) := inferInstance

/-- For `0 < σ`, the total mass of `tcpClusterIntensity σ c` on `Point3` is `ENNReal.ofReal c`. -/
theorem tcpClusterIntensity_univ {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    tcpClusterIntensity σ c Set.univ = ENNReal.ofReal c := by
  rw [tcpClusterIntensity_def, smul_apply, smul_eq_mul,
    tcpOffspringSpatialMeasure_univ hσ, mul_one]

/-- Canonical probability law on germ–cluster configurations `Measure (Point3 × Measure Point3)`
for the 3D PCP with parent intensity `parentClusterIntensity lamP` and daughter cluster intensity
`νd`. -/
def pcpSpatialLaw (lamP : ℝ) (νd : Measure Point3) [SigmaFinite νd] :
    Measure (Measure (Point3 × Measure Point3)) :=
  ((parentClusterIntensity lamP).prod νd.poissonLaw).poissonLaw

/-- Defining equation for `pcpSpatialLaw`. -/
theorem pcpSpatialLaw_def (lamP : ℝ) (νd : Measure Point3) [SigmaFinite νd] :
    pcpSpatialLaw lamP νd =
      ((parentClusterIntensity lamP).prod νd.poissonLaw).poissonLaw := by rfl

/-- `pcpSpatialLaw lamP νd` is a probability measure whenever `νd` is sigma-finite. -/
instance instIsProbabilityMeasurePcpSpatialLaw (lamP : ℝ) (νd : Measure Point3)
    [SigmaFinite νd] :
    IsProbabilityMeasure (pcpSpatialLaw lamP νd) := by
  rw [pcpSpatialLaw_def]; infer_instance

/-- The offspring point process `Φ = ⋃_{x ∈ Φ_p} N^x` realized directly from a germ–cluster
configuration `M : Measure (Point3 × Measure Point3)` on `Point3`. -/
def pcpSpatialProcess (M : Measure (Point3 × Measure Point3)) : Measure Point3 :=
  M.bind (fun p ↦ if p.2 Set.univ < ∞ then p.2.map (fun y ↦ p.1 + y) else 0)

/-- Defining equation for `pcpSpatialProcess`. -/
theorem pcpSpatialProcess_def (M : Measure (Point3 × Measure Point3)) :
    pcpSpatialProcess M =
      M.bind (fun p ↦ if p.2 Set.univ < ∞ then p.2.map (fun y ↦ p.1 + y) else 0) := by rfl

private lemma measurable_pcpMeasureSection {S : Set (Point3 × Point3)} (hS : MeasurableSet S) :
    Measurable fun p : Point3 × Measure Point3 ↦
      if p.2 Set.univ < ∞ then p.2 {y | (p.1, y) ∈ S} else 0 := by
  let E : Set (Point3 × Measure Point3) := {p | p.2 Set.univ < ∞}
  have hE : MeasurableSet E :=
    measurableSet_lt ((Measure.measurable_coe MeasurableSet.univ).comp measurable_snd)
      measurable_const
  induction S, hS using MeasurableSpace.induction_on_inter generateFrom_prod.symm
      isPiSystem_prod with
  | empty => simp
  | basic S hS =>
    rcases hS with ⟨A, hA, B, hB, rfl⟩
    have hAB : MeasurableSet (E ∩ {p : Point3 × Measure Point3 | p.1 ∈ A}) :=
      hE.inter (hA.preimage measurable_fst)
    have heq : (fun p : Point3 × Measure Point3 ↦
        if p.2 Set.univ < ∞ then p.2 {y | (p.1, y) ∈ A ×ˢ B} else 0) =
        (E ∩ {p : Point3 × Measure Point3 | p.1 ∈ A}).indicator (fun p ↦ p.2 B) := by
      ext ⟨x, μ⟩
      by_cases hlt : μ Set.univ < ∞ <;> by_cases hx : x ∈ A <;> simp [E, hlt, hx]
    rw [heq]
    exact ((Measure.measurable_coe hB).comp measurable_snd).indicator hAB
  | compl S hSm ih =>
    have heq : (fun p : Point3 × Measure Point3 ↦
        if p.2 Set.univ < ∞ then p.2 {y | (p.1, y) ∈ Sᶜ} else 0) =
        fun p : Point3 × Measure Point3 ↦
          E.indicator (fun p ↦ p.2 Set.univ) p -
            (if p.2 Set.univ < ∞ then p.2 {y | (p.1, y) ∈ S} else 0) := by
      ext ⟨x, μ⟩
      by_cases hlt : μ Set.univ < ∞
      · have hsec : MeasurableSet {y : Point3 | (x, y) ∈ S} := measurable_prodMk_left hSm
        have hcompl : {y : Point3 | (x, y) ∈ Sᶜ} = {y : Point3 | (x, y) ∈ S}ᶜ := rfl
        simp only [E, mem_ofPred_eq, hlt, ↓reduceIte, indicator_of_mem, hcompl]
        exact measure_compl hsec (ne_top_of_le_ne_top hlt.ne (measure_mono (subset_univ _)))
      · simp [E, hlt]
    rw [heq]
    exact (((Measure.measurable_coe MeasurableSet.univ).comp measurable_snd).indicator hE).sub ih
  | iUnion f hfd hfm ih =>
    have heq : (fun p : Point3 × Measure Point3 ↦
        if p.2 Set.univ < ∞ then p.2 {y | (p.1, y) ∈ ⋃ n, f n} else 0) =
        fun p : Point3 × Measure Point3 ↦
          ∑' n, if p.2 Set.univ < ∞ then p.2 {y | (p.1, y) ∈ f n} else 0 := by
      ext ⟨x, μ⟩
      by_cases hlt : μ Set.univ < ∞
      · simp only [hlt, ↓reduceIte]
        have hunion : {y : Point3 | (x, y) ∈ ⋃ n, f n} = ⋃ n, {y : Point3 | (x, y) ∈ f n} := by
          ext y; simp
        have hdisj : Pairwise (Disjoint on fun n ↦ {y : Point3 | (x, y) ∈ f n}) :=
          fun _ _ hmn ↦ (hfd hmn).preimage (Prod.mk x)
        rw [hunion, measure_iUnion hdisj fun n ↦ measurable_prodMk_left (hfm n)]
      · simp [hlt]
    rw [heq]
    exact Measurable.tsum ih

private lemma measurable_pcpClusterShift :
    Measurable fun p : Point3 × Measure Point3 ↦
      if p.2 Set.univ < ∞ then p.2.map (fun y ↦ p.1 + y) else 0 := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have heq :
      (fun p : Point3 × Measure Point3 ↦
        (if p.2 Set.univ < ∞ then p.2.map (fun y ↦ p.1 + y) else 0) A) =
      fun p : Point3 × Measure Point3 ↦
        if p.2 Set.univ < ∞ then
          p.2 {y | (p.1, y) ∈ (fun q : Point3 × Point3 ↦ q.1 + q.2) ⁻¹' A}
        else 0 := by
    ext ⟨x, μ⟩
    by_cases hlt : μ Set.univ < ∞
    · simp only [hlt, ↓reduceIte]
      rw [Measure.map_apply (measurable_const_add x) hA]
      rfl
    · simp [hlt]
  rw [heq]
  exact measurable_pcpMeasureSection (hA.preimage measurable_add)

/-- Giry measurability of `pcpSpatialProcess`. -/
@[fun_prop]
theorem measurable_pcpSpatialProcess : Measurable pcpSpatialProcess := by
  have heq : pcpSpatialProcess = fun M : Measure (Point3 × Measure Point3) ↦
      M.bind (fun p ↦ if p.2 Set.univ < ∞ then p.2.map (fun y ↦ p.1 + y) else 0) :=
    funext pcpSpatialProcess_def
  rw [heq]
  exact Measure.measurable_bind' measurable_pcpClusterShift

/-- Under `pcpSpatialLaw lamP νd`, the coordinate identity map is a Poisson random measure with
germ–cluster intensity `(parentClusterIntensity lamP).prod νd.poissonLaw`. -/
theorem isPoissonRandomMeasure_pcpSpatialLaw (lamP : ℝ) (νd : Measure Point3)
    [SigmaFinite νd] :
    TauCeti.Probability.IsPoissonRandomMeasure (pcpSpatialLaw lamP νd) id
      ((parentClusterIntensity lamP).prod νd.poissonLaw) := by
  rw [pcpSpatialLaw_def]
  exact Measure.isPoissonRandomMeasure_poissonLaw _

/-- Mean point count of a general 3D PCP in a measurable set `A : Set Point3`:
`E[Φ(A)] = ENNReal.ofReal lamP * νd Set.univ * volume A`. -/
theorem lintegral_pcpSpatialProcess_apply (lamP : ℝ) (νd : Measure Point3) [SigmaFinite νd]
    (hνd : νd Set.univ < ∞) {A : Set Point3} (hA : MeasurableSet A) :
    ∫⁻ M, pcpSpatialProcess M A ∂pcpSpatialLaw lamP νd =
      ENNReal.ofReal lamP * νd Set.univ * volume A := by
  let shift : Point3 × Measure Point3 → Measure Point3 :=
    fun p ↦ if p.2 Set.univ < ∞ then p.2.map (fun y ↦ p.1 + y) else 0
  have hshift : Measurable shift := measurable_pcpClusterShift
  have hbind (M : Measure (Point3 × Measure Point3)) :
      pcpSpatialProcess M A = ∫⁻ p, shift p A ∂M := by
    rw [pcpSpatialProcess_def]
    exact Measure.bind_apply hA hshift.aemeasurable
  have hshiftA : Measurable fun p : Point3 × Measure Point3 ↦ shift p A :=
    (Measure.measurable_coe hA).comp hshift
  have hjoin :
      (∫⁻ M, pcpSpatialProcess M A ∂pcpSpatialLaw lamP νd) =
        ∫⁻ p, shift p A ∂((parentClusterIntensity lamP).prod νd.poissonLaw) := by
    simp_rw [hbind]
    rw [← Measure.lintegral_join (m := pcpSpatialLaw lamP νd) hshiftA.aemeasurable,
      pcpSpatialLaw_def, Measure.join_poissonLaw]
  rw [hjoin, lintegral_prod _ hshiftA.aemeasurable]
  have hinner (x : Point3) :
      (∫⁻ μ, shift (x, μ) A ∂νd.poissonLaw) = νd ((fun y ↦ x + y) ⁻¹' A) := by
    have hν_prm : TauCeti.Probability.IsPoissonRandomMeasure νd.poissonLaw id νd :=
      Measure.isPoissonRandomMeasure_poissonLaw νd
    have hlt : ∀ᵐ μ ∂νd.poissonLaw, μ Set.univ < ∞ :=
      hν_prm.ae_lt_top MeasurableSet.univ hνd
    have hae : (fun μ : Measure Point3 ↦ shift (x, μ) A) =ᵐ[νd.poissonLaw]
        fun μ : Measure Point3 ↦ μ ((fun y ↦ x + y) ⁻¹' A) := by
      filter_upwards [hlt] with μ hμ
      simp only [shift, hμ, ↓reduceIte]
      exact Measure.map_apply (measurable_const_add x) hA
    rw [lintegral_congr_ae hae,
      ← Measure.join_apply (hA.preimage (measurable_const_add x)),
      Measure.join_poissonLaw]
  simp_rw [hinner, parentClusterIntensity_def, lintegral_smul_measure]
  let S : Set (Point3 × Point3) := (fun q : Point3 × Point3 ↦ q.1 + q.2) ⁻¹' A
  have hS : MeasurableSet S := hA.preimage measurable_add
  have hlhs : (∫⁻ x, νd ((fun y ↦ x + y) ⁻¹' A) ∂(volume : Measure Point3)) =
      ∫⁻ x, ∫⁻ y, S.indicator (1 : Point3 × Point3 → ℝ≥0∞) (x, y) ∂νd ∂volume := by
    refine lintegral_congr fun x ↦ ?_
    have hind : (fun y : Point3 ↦ S.indicator (1 : Point3 × Point3 → ℝ≥0∞) (x, y)) =
        ((fun y ↦ x + y) ⁻¹' A).indicator 1 := by
      ext y; by_cases hy : x + y ∈ A <;> simp [S, hy]
    rw [hind, lintegral_indicator_one (hA.preimage (measurable_const_add x))]
  have hrhs : (∫⁻ y, ∫⁻ x, S.indicator (1 : Point3 × Point3 → ℝ≥0∞) (x, y) ∂volume ∂νd) =
      νd Set.univ * volume A := by
    have hsec (y : Point3) :
        (∫⁻ x, S.indicator (1 : Point3 × Point3 → ℝ≥0∞) (x, y) ∂volume) = volume A := by
      have hind : (fun x : Point3 ↦ S.indicator (1 : Point3 × Point3 → ℝ≥0∞) (x, y)) =
          ((fun x ↦ x + y) ⁻¹' A).indicator 1 := by
        ext x; by_cases hx : x + y ∈ A <;> simp [S, hx]
      rw [hind, lintegral_indicator_one (hA.preimage (measurable_add_const y)),
        measure_preimage_add_right volume y A]
    simp_rw [hsec]
    simp [mul_comm]
  rw [hlhs, lintegral_lintegral_swap (f := fun x y ↦ S.indicator (1 : Point3 × Point3 → ℝ≥0∞)
    (x, y)) (measurable_one.indicator hS).aemeasurable, hrhs, smul_eq_mul, mul_assoc]

private lemma ae_isLocallyFiniteMeasure_pcpSpatialProcess (lamP : ℝ) (νd : Measure Point3)
    [SigmaFinite νd] (hνd : νd Set.univ < ∞) :
    ∀ᵐ M ∂pcpSpatialLaw lamP νd, IsLocallyFiniteMeasure (pcpSpatialProcess M) := by
  have hball_lt (k : ℕ) :
      ∀ᵐ M ∂pcpSpatialLaw lamP νd, pcpSpatialProcess M (Metric.closedBall (0 : Point3) k) < ∞ := by
    have hmeas : Measurable fun M ↦ pcpSpatialProcess M (Metric.closedBall (0 : Point3) k) :=
      (Measure.measurable_coe measurableSet_closedBall).comp measurable_pcpSpatialProcess
    refine MeasureTheory.ae_lt_top hmeas ?_
    rw [lintegral_pcpSpatialProcess_apply lamP νd hνd measurableSet_closedBall]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hνd.ne)
      (isCompact_closedBall (0 : Point3) k).measure_lt_top.ne
  filter_upwards [ae_all_iff.2 hball_lt] with M hM
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
  refine ⟨Metric.ball (0 : Point3) k, Metric.isOpen_ball.mem_nhds (by simpa using hk), ?_⟩
  exact (measure_mono Metric.ball_subset_closedBall).trans_lt (hM k)

/-- For the 3D TCP with any `lamP σ c : ℝ`, almost every realization `pcpSpatialProcess M` is
locally finite on `Point3`. -/
theorem ae_isLocallyFiniteMeasure_pcpSpatialProcess_tcp (lamP σ c : ℝ) :
    ∀ᵐ M ∂pcpSpatialLaw lamP (tcpClusterIntensity σ c),
      IsLocallyFiniteMeasure (pcpSpatialProcess M) :=
  ae_isLocallyFiniteMeasure_pcpSpatialProcess lamP (tcpClusterIntensity σ c)
    (measure_lt_top _ Set.univ)

private def closedBallPiIntSet3 (C : Set (Set Point3)) : Set (Measure Point3) :=
  ⋂ k : ℕ, {μ : Measure Point3 |
    μ (Metric.closedBall (0 : Point3) k) < ∞ ∧
      ∀ s ∈ C, μ (s ∩ Metric.closedBall (0 : Point3) k) ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞)}

private lemma measurableSet_closedBallPiIntSet3 {C : Set (Set Point3)} (hCcount : C.Countable)
    (hCmeas : ∀ s ∈ C, MeasurableSet s) :
    MeasurableSet (closedBallPiIntSet3 C) := by
  refine MeasurableSet.iInter fun k ↦ ?_
  have heq : {μ : Measure Point3 |
      μ (Metric.closedBall (0 : Point3) k) < ∞ ∧
        ∀ s ∈ C, μ (s ∩ Metric.closedBall (0 : Point3) k) ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞)} =
      {μ : Measure Point3 | μ (Metric.closedBall (0 : Point3) k) < ∞} ∩
        ⋂ s ∈ C, {μ : Measure Point3 |
          μ (s ∩ Metric.closedBall (0 : Point3) k) ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞)} := by
    ext μ; simp
  rw [heq]
  refine (measurableSet_lt (Measure.measurable_coe measurableSet_closedBall)
    measurable_const).inter (MeasurableSet.biInter hCcount fun s hs ↦ ?_)
  exact (Set.countable_range _).measurableSet.preimage
    (Measure.measurable_coe ((hCmeas s hs).inter measurableSet_closedBall))

private lemma isIntegerValued_of_mem_closedBallPiIntSet3 {C : Set (Set Point3)}
    (hCgen : (inferInstance : MeasurableSpace Point3) = MeasurableSpace.generateFrom C)
    (hCpi : IsPiSystem C) (hCuniv : Set.univ ∈ C) (hCmeas : ∀ s ∈ C, MeasurableSet s)
    {μ : Measure Point3} (hμ : μ ∈ closedBallPiIntSet3 C) :
    μ.IsIntegerValued := by
  have hcover : ⋃ k : ℕ, Metric.closedBall (0 : Point3) k = Set.univ := by
    ext x
    simp only [mem_iUnion, Metric.mem_closedBall, dist_zero_right, mem_univ, iff_true]
    exact exists_nat_ge ‖x‖
  refine Measure.isIntegerValued_of_restrict hcover fun k ↦ ?_
  obtain ⟨_, hkC⟩ := mem_iInter.mp hμ k
  refine Measure.isIntegerValued_of_isPiSystem hCgen hCpi (fun s hs ↦ ?_) ?_
  · rw [Measure.restrict_apply (hCmeas s hs)]
    obtain ⟨n, hn⟩ := hkC s hs
    exact ⟨n, hn.symm⟩
  · rw [Measure.restrict_apply MeasurableSet.univ]
    obtain ⟨n, hn⟩ := hkC Set.univ hCuniv
    exact ⟨n, hn.symm⟩

private lemma mem_closedBallPiIntSet3_of_isIntegerValued {C : Set (Set Point3)}
    (hCmeas : ∀ s ∈ C, MeasurableSet s) {μ : Measure Point3}
    (hfin : ∀ k : ℕ, μ (Metric.closedBall (0 : Point3) k) < ∞) (hμ : μ.IsIntegerValued) :
    μ ∈ closedBallPiIntSet3 C := by
  refine mem_iInter.mpr fun k ↦ ⟨hfin k, fun s hs ↦ ?_⟩
  obtain ⟨n, hn⟩ := hμ.exists_eq_natCast ((hCmeas s hs).inter measurableSet_closedBall)
    ((measure_mono inter_subset_right).trans_lt (hfin k))
  exact ⟨n, hn.symm⟩

private lemma ae_isIntegerValued_pcpSpatialProcess (lamP : ℝ) (νd : Measure Point3)
    [SigmaFinite νd] (hνd : νd Set.univ < ∞) :
    ∀ᵐ M ∂pcpSpatialLaw lamP νd, (pcpSpatialProcess M).IsIntegerValued := by
  classical
  obtain ⟨C, hCcount, hCpi, hCuniv, hCgen⟩ :=
    MeasurableSpace.exists_countable_isPiSystem_generateFrom (α := Point3)
  have hCmeas : ∀ s ∈ C, MeasurableSet s :=
    fun s hs ↦ hCgen ▸ MeasurableSpace.measurableSet_generateFrom hs
  let S_int : Set (Measure Point3) :=
    {μ : Measure Point3 | μ Set.univ < ∞ ∧ ∀ s ∈ C, μ s ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞)}
  have hS_int_meas : MeasurableSet S_int := by
    have heq : S_int = {μ : Measure Point3 | μ Set.univ < ∞} ∩
        ⋂ s ∈ C, {μ : Measure Point3 | μ s ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞)} := by
      ext μ; simp [S_int]
    rw [heq]
    refine (measurableSet_lt (Measure.measurable_coe MeasurableSet.univ) measurable_const).inter
      (MeasurableSet.biInter hCcount fun s hs ↦ ?_)
    exact (Set.countable_range _).measurableSet.preimage (Measure.measurable_coe (hCmeas s hs))
  have hS_int_imp : ∀ μ ∈ S_int, μ.IsIntegerValued := by
    rintro μ ⟨_, hμC⟩
    refine Measure.isIntegerValued_of_isPiSystem hCgen hCpi (fun s hs ↦ ?_) ?_
    · obtain ⟨n, hn⟩ := hμC s hs; exact ⟨n, hn.symm⟩
    · obtain ⟨n, hn⟩ := hμC Set.univ hCuniv; exact ⟨n, hn.symm⟩
  let IntMeasSet := closedBallPiIntSet3 C
  have hIntMeasSet_meas : MeasurableSet IntMeasSet :=
    measurableSet_closedBallPiIntSet3 hCcount hCmeas
  let Λ : Measure (Point3 × Measure Point3) := (parentClusterIntensity lamP).prod νd.poissonLaw
  let GoodBase : Set (Point3 × Measure Point3) := {p : Point3 × Measure Point3 | p.2 ∈ S_int}
  have hGoodBase : MeasurableSet GoodBase := hS_int_meas.preimage measurable_snd
  have hΛGoodBase : Λ GoodBaseᶜ = 0 := by
    have hcompl : GoodBaseᶜ = Set.univ ×ˢ S_intᶜ := by ext ⟨x, μ⟩; simp [GoodBase]
    rw [hcompl, Measure.prod_prod]
    have hν_prm : TauCeti.Probability.IsPoissonRandomMeasure νd.poissonLaw id νd :=
      Measure.isPoissonRandomMeasure_poissonLaw νd
    have hae_int : ∀ᵐ μ ∂νd.poissonLaw, μ ∈ S_int := by
      filter_upwards [hν_prm.ae_lt_top MeasurableSet.univ hνd,
        hν_prm.ae_isIntegerValued] with μ hlt hint
      refine ⟨hlt, fun s hs ↦ ?_⟩
      obtain ⟨n, hn⟩ := hint.exists_eq_natCast (hCmeas s hs)
        ((measure_mono (subset_univ s)).trans_lt hlt)
      exact ⟨n, hn.symm⟩
    have hnull : νd.poissonLaw S_intᶜ = 0 := ae_iff.mp hae_int
    rw [hnull, mul_zero]
  let piece : ℕ → Measure (Point3 × Measure Point3) := fun n ↦ Λ.poissonPiece n
  let r : ℕ → ℝ≥0 := fun n ↦ (piece n Set.univ).toNNReal
  let Q : ℕ → Measure (Point3 × Measure Point3) := fun n ↦
    if piece n = 0 then Measure.dirac (0, 0) else (piece n Set.univ)⁻¹ • piece n
  have hQ_prob (n : ℕ) : IsProbabilityMeasure (Q n) := by
    dsimp [Q]
    split_ifs with h0
    · infer_instance
    · refine ⟨?_⟩
      rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel]
      · exact Measure.measure_univ_eq_zero.not.mpr h0
      · exact measure_ne_top (piece n) Set.univ
  have hQ_good (n : ℕ) : Q n GoodBaseᶜ = 0 := by
    dsimp [Q]
    split_ifs with h0
    · have h00 : ((0 : Point3), (0 : Measure Point3)) ∈ GoodBase :=
        ⟨by simp, fun _ _ ↦ ⟨0, by simp⟩⟩
      rw [Measure.dirac_apply' _ hGoodBase.compl]
      simp [h00]
    · rw [smul_apply, smul_eq_mul]
      have hle : piece n GoodBaseᶜ ≤ Λ GoodBaseᶜ := by
        change (Λ.poissonPiece n) GoodBaseᶜ ≤ Λ GoodBaseᶜ
        rw [Measure.poissonPiece_def]
        exact Measure.restrict_le_self GoodBaseᶜ
      rw [le_antisymm (hle.trans hΛGoodBase.le) bot_le, mul_zero]
  let Φ : ℕ × (ℕ → Point3 × Measure Point3) → Measure (Point3 × Measure Point3) :=
    fun p ↦ ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i)
  have hΦ : Measurable Φ :=
    measurable_from_prod_countable_right fun m ↦
      Finset.measurable_sum (Finset.range m) fun i _ ↦
        Measure.measurable_dirac.comp (measurable_pi_apply i)
  have hpieceLaw (n : ℕ) :
      (piece n).finitePoissonLawOf =
        ((poissonMeasure (r n)).prod (Measure.infinitePi fun _ : ℕ ↦ Q n)).map Φ := by
    by_cases h0 : piece n = 0
    · have hr0 : r n = 0 := by simp [r, h0]
      rw [h0, Measure.finitePoissonLawOf_zero, hr0, TauCeti.Probability.poissonMeasure_zero]
      let μQ := Measure.infinitePi fun _ : ℕ ↦ Q n
      have hmap : ((Measure.dirac (0 : ℕ)).prod μQ).map Φ =
          μQ.map (fun _ : ℕ → Point3 × Measure Point3 ↦
            (0 : Measure (Point3 × Measure Point3))) := by
        rw [Measure.dirac_prod, Measure.map_map hΦ measurable_prodMk_left]
        rfl
      rw [hmap, Measure.map_const, measure_univ, one_smul]
    · have hQeq : Q n = (piece n Set.univ)⁻¹ • piece n :=
        ite_eq_right fun h ↦ False.elim (h0 h)
      rw [Measure.finitePoissonLawOf_def, ← hQeq]
      exact TauCeti.Probability.finitePoissonLaw_eq_map_prod_infinitePi (r n) (Q n)
  let ν : ℕ → Measure (ℕ × (ℕ → Point3 × Measure Point3)) := fun n ↦
    (poissonMeasure (r n)).prod (Measure.infinitePi fun _ : ℕ ↦ Q n)
  let Ψ : (ℕ → ℕ × (ℕ → Point3 × Measure Point3)) → Measure (Point3 × Measure Point3) :=
    fun g ↦ Measure.sum (fun n ↦ Φ (g n))
  have hΨ : Measurable Ψ :=
    Measure.measurable_sum.comp (measurable_pi_iff.mpr fun n ↦ hΦ.comp (measurable_pi_apply n))
  have hlaw_eq : pcpSpatialLaw lamP νd = (Measure.infinitePi ν).map Ψ := by
    have hpi : Measure.infinitePi (fun n : ℕ ↦ (piece n).finitePoissonLawOf) =
        (Measure.infinitePi ν).map (fun g n ↦ Φ (g n)) := by
      simp_rw [hpieceLaw]
      exact (Measure.infinitePi_map_pi ν (fun _ ↦ hΦ)).symm
    have hcomp : (Measure.infinitePi ν).map Ψ =
        ((Measure.infinitePi ν).map (fun g n ↦ Φ (g n))).map Measure.sum :=
      (Measure.map_map Measure.measurable_sum
        (measurable_pi_iff.mpr fun n ↦ hΦ.comp (measurable_pi_apply n))).symm
    rw [← hpi] at hcomp
    have hlaw : pcpSpatialLaw lamP νd =
        (Measure.infinitePi fun n : ℕ ↦ (piece n).finitePoissonLawOf).map Measure.sum := by
      rw [pcpSpatialLaw_def, Measure.poissonLaw_def]
    exact hlaw.trans hcomp.symm
  let GoodConfig : Set (Measure (Point3 × Measure Point3)) :=
    pcpSpatialProcess ⁻¹' IntMeasSet
  have hGoodConfig : MeasurableSet GoodConfig :=
    hIntMeasSet_meas.preimage measurable_pcpSpatialProcess
  have hfin_law : ∀ᵐ M ∂pcpSpatialLaw lamP νd,
      ∀ k : ℕ, pcpSpatialProcess M (Metric.closedBall (0 : Point3) k) < ∞ := by
    filter_upwards [ae_isLocallyFiniteMeasure_pcpSpatialProcess lamP νd hνd] with M hloc k
    have : IsLocallyFiniteMeasure (pcpSpatialProcess M) := hloc
    exact (isCompact_closedBall (0 : Point3) k).measure_lt_top
  have hfin_set : MeasurableSet {M : Measure (Point3 × Measure Point3) |
      ∀ k : ℕ, pcpSpatialProcess M (Metric.closedBall (0 : Point3) k) < ∞} := by
    simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k ↦ measurableSet_lt
      ((Measure.measurable_coe measurableSet_closedBall).comp measurable_pcpSpatialProcess)
      measurable_const
  have hfin_pi : ∀ᵐ g ∂Measure.infinitePi ν,
      ∀ k : ℕ, pcpSpatialProcess (Ψ g) (Metric.closedBall (0 : Point3) k) < ∞ := by
    rw [hlaw_eq, ae_map_iff hΨ.aemeasurable hfin_set] at hfin_law
    exact hfin_law
  have hcoord (n i : ℕ) : ∀ᵐ g ∂Measure.infinitePi ν, (g n).2 i ∈ GoodBase := by
    have hmp : MeasurePreserving (fun g : ℕ → ℕ × (ℕ → Point3 × Measure Point3) ↦ (g n).2 i)
        (Measure.infinitePi ν) (Q n) :=
      ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q n) i).comp
        measurePreserving_snd).comp (measurePreserving_eval_infinitePi ν n)
    rw [ae_iff]
    have hpre : {g : ℕ → ℕ × (ℕ → Point3 × Measure Point3) | (g n).2 i ∉ GoodBase} =
        (fun g ↦ (g n).2 i) ⁻¹' GoodBaseᶜ := rfl
    rw [hpre, hmp.measure_preimage hGoodBase.compl.nullMeasurableSet, hQ_good n]
  have hall_coord : ∀ᵐ g ∂Measure.infinitePi ν, ∀ n i : ℕ, (g n).2 i ∈ GoodBase :=
    ae_all_iff.2 fun n ↦ ae_all_iff.2 (hcoord n)
  have hpi_good : ∀ᵐ g ∂Measure.infinitePi ν, Ψ g ∈ GoodConfig := by
    let shift : Point3 × Measure Point3 → Measure Point3 :=
      fun p ↦ if p.2 Set.univ < ∞ then p.2.map (fun y ↦ p.1 + y) else 0
    have hshift : Measurable shift := measurable_pcpClusterShift
    filter_upwards [hfin_pi, hall_coord] with g hg_fin hg_base
    refine mem_closedBallPiIntSet3_of_isIntegerValued hCmeas hg_fin ?_
    change ((Ψ g).bind shift).IsIntegerValued
    rw [Measure.bind_sum (fun n ↦ Φ (g n)) shift hshift.aemeasurable]
    refine Measure.IsIntegerValued.sum fun n ↦ ?_
    have hΦ_eq : Φ (g n) =
        Measure.sum fun i : ↥(Finset.range (g n).1) ↦ Measure.dirac ((g n).2 i.1) := by
      dsimp [Φ]
      rw [← Measure.sum_coe_finset]
    rw [hΦ_eq, Measure.bind_sum _ shift hshift.aemeasurable]
    refine Measure.IsIntegerValued.sum fun i ↦ ?_
    rw [Measure.dirac_bind hshift]
    have hlt : ((g n).2 i.1).2 Set.univ < ∞ := (hg_base n i.1).1
    have hint : ((g n).2 i.1).2.IsIntegerValued := hS_int_imp _ (hg_base n i.1)
    simp only [shift, hlt, ↓reduceIte]
    exact hint.map
  have hae_intset : ∀ᵐ M ∂pcpSpatialLaw lamP νd, pcpSpatialProcess M ∈ IntMeasSet := by
    rw [hlaw_eq]
    exact (ae_map_iff hΨ.aemeasurable hGoodConfig).mpr hpi_good
  filter_upwards [hae_intset] with M hM
  exact isIntegerValued_of_mem_closedBallPiIntSet3 hCgen hCpi hCuniv hCmeas hM

/-- For the 3D TCP with any `lamP σ c : ℝ`, almost every realization `pcpSpatialProcess M` is
integer-valued on `Point3`. -/
theorem ae_isIntegerValued_pcpSpatialProcess_tcp (lamP σ c : ℝ) :
    ∀ᵐ M ∂pcpSpatialLaw lamP (tcpClusterIntensity σ c),
      (pcpSpatialProcess M).IsIntegerValued :=
  ae_isIntegerValued_pcpSpatialProcess lamP (tcpClusterIntensity σ c) (measure_lt_top _ Set.univ)

/-- Mean point count of the 3D TCP in a measurable set `A : Set Point3`:
`E[Φ(A)] = λ_p * c * volume(A)` for `0 ≤ lamP`, `0 ≤ c`, `0 < σ`. -/
theorem lintegral_pcpSpatialProcess_apply_tcp {lamP σ c : ℝ} (hlamP : 0 ≤ lamP) (hc : 0 ≤ c)
    (hσ : 0 < σ) {A : Set Point3} (hA : MeasurableSet A) :
    ∫⁻ M, pcpSpatialProcess M A ∂pcpSpatialLaw lamP (tcpClusterIntensity σ c) =
      ENNReal.ofReal (lamP * c) * volume A := by
  have hfin : (tcpClusterIntensity σ c) Set.univ < ∞ := measure_lt_top _ Set.univ
  have hmul : ENNReal.ofReal lamP * ENNReal.ofReal c = ENNReal.ofReal (lamP * c) := by
    rw [← Real.coe_toNNReal lamP hlamP, ← Real.coe_toNNReal c hc,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  rw [lintegral_pcpSpatialProcess_apply lamP (tcpClusterIntensity σ c) hfin hA,
    tcpClusterIntensity_univ hσ c, hmul]

/-- In the single-cluster limit `lamP ≤ 0` (`λ_p = 0`, Section II.A), `pcpSpatialProcess M = 0`
almost surely under `pcpSpatialLaw lamP νd`. -/
theorem ae_pcpSpatialProcess_eq_zero_of_nonpos {lamP : ℝ} (hlamP : lamP ≤ 0)
    (νd : Measure Point3) [SigmaFinite νd] :
    ∀ᵐ M ∂pcpSpatialLaw lamP νd, pcpSpatialProcess M = 0 := by
  have hprm := isPoissonRandomMeasure_pcpSpatialLaw lamP νd
  rw [parentClusterIntensity_eq_zero_of_nonpos hlamP, Measure.zero_prod] at hprm
  filter_upwards [hprm.ae_eq_zero_measure] with M hM
  simp only [id_eq] at hM
  rw [pcpSpatialProcess_def, hM, Measure.bind_zero_left]

/-! ### 2. Slivnyak's theorem and reference cluster conditioning (Section IV) -/

/-- Conditioning on a reference parent FC at the origin `0 : Point3` evaluates to adding an
independent deterministic atom `Measure.dirac (Measure.dirac 0)` to the parent PPP
`(parentClusterIntensity lamP).poissonLaw`. -/
theorem slivnyak_addDirac_zero_eq (lamP : ℝ) :
    (parentClusterIntensity lamP).poissonLaw.map (fun μ ↦ μ + Measure.dirac 0) =
      ((parentClusterIntensity lamP).poissonLaw.prod
        (Measure.dirac (Measure.dirac (0 : Point3)))).map (fun p ↦ p.1 + p.2) := by
  rw [Measure.prod_dirac, Measure.map_map measurable_add measurable_prodMk_right]
  rfl

/-- **Slivnyak reference-FC conditioning at the origin (Section IV, line 296)**: integrating a
measurable functional `F : Measure Point3 → ℝ≥0∞` against the reference-FC shifted parent law
`(parentClusterIntensity lamP).poissonLaw.map (fun μ ↦ μ + Measure.dirac 0)` reduces to
evaluating `F (μ + Measure.dirac 0)` against the unconditioned parent PPP `Φ_p \ {0}`. -/
theorem lintegral_palm_referenceFC (lamP : ℝ) {F : Measure Point3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ μ, F μ ∂((parentClusterIntensity lamP).poissonLaw.map (fun μ ↦ μ + Measure.dirac 0)) =
      ∫⁻ μ, F (μ + Measure.dirac 0) ∂(parentClusterIntensity lamP).poissonLaw :=
  ProbabilityTheory.lintegral_map_addDirac_zero (parentClusterIntensity lamP) hF

/-- **Slivnyak–Mecke shift identity for the homogeneous parent PPP (Section IV, line 296)**:
integrating `F μ` over all parent centers `x ∈ μ` equals integrating `F (μ + Measure.dirac x)`
against `parentClusterIntensity lamP = ENNReal.ofReal lamP • volume`, and for every `x : Point3`
the translated and origin-shifted parent configurations `μ.map (fun y ↦ x + y) + Measure.dirac x`
and `μ + Measure.dirac x` are identically distributed. -/
theorem slivnyak_mecke_parentCluster (lamP : ℝ) {F : Measure Point3 → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ μ, ∫⁻ _x, F μ ∂μ ∂(parentClusterIntensity lamP).poissonLaw =
      ∫⁻ x, ∫⁻ μ, F (μ + Measure.dirac x) ∂(parentClusterIntensity lamP).poissonLaw
        ∂parentClusterIntensity lamP) ∧
      (∀ x : Point3,
        IdentDistrib (fun μ : Measure Point3 ↦ μ.map (fun y ↦ x + y) + Measure.dirac x)
          (fun μ : Measure Point3 ↦ μ + Measure.dirac x)
          (parentClusterIntensity lamP).poissonLaw
          (parentClusterIntensity lamP).poissonLaw) := by
  have hsf : SigmaFinite (ENNReal.ofReal lamP • (volume : Measure Point3)) := by
    rw [← parentClusterIntensity_def]
    infer_instance
  have hN : TauCeti.Probability.IsPoissonRandomMeasure
      (parentClusterIntensity lamP).poissonLaw id
      (ENNReal.ofReal lamP • (volume : Measure Point3)) := by
    rw [← parentClusterIntensity_def]
    exact Measure.isPoissonRandomMeasure_poissonLaw (parentClusterIntensity lamP)
  simpa only [← parentClusterIntensity_def, id_eq] using
    ProbabilityTheory.lintegral_palm_homogeneous_volume_zero
      (ENNReal.ofReal lamP) (volume : Measure Point3) hN hF

/-- **Stationary reduction to the origin FC (Section IV, line 296)**: shifting a parent PPP
conditioned on a point at `x : Point3` by `y ↦ -x + y` recovers the reference-FC conditioned law at
the origin `(parentClusterIntensity lamP).poissonLaw.map (fun μ ↦ μ + Measure.dirac 0)`. -/
theorem slivnyak_shift_addDirac_zero_eq (lamP : ℝ) (x : Point3) :
    ((parentClusterIntensity lamP).poissonLaw.map (fun μ ↦ μ + Measure.dirac x)).map
        (fun ν ↦ ν.map (fun y ↦ -x + y)) =
      (parentClusterIntensity lamP).poissonLaw.map (fun μ ↦ μ + Measure.dirac 0) := by
  have hshift : Measurable (fun y : Point3 ↦ -x + y) := measurable_const_add (-x)
  have hmap : Measurable (fun ν : Measure Point3 ↦ ν.map (fun y ↦ -x + y)) :=
    Measure.measurable_map _ hshift
  have hid := ((slivnyak_mecke_parentCluster lamP (measurable_const (a := (1 : ℝ≥0∞)))).2 x).comp
    hmap
  have heq : ((fun ν : Measure Point3 ↦ ν.map (fun y ↦ -x + y)) ∘
      fun μ : Measure Point3 ↦ μ.map (fun y ↦ x + y) + Measure.dirac x) =
      fun μ ↦ μ + Measure.dirac 0 := by
    funext μ
    have hadd : Measurable (fun y : Point3 ↦ x + y) := measurable_const_add x
    dsimp only [Function.comp_apply]
    rw [Measure.map_add _ _ hshift, Measure.map_map hshift hadd, Measure.map_dirac' hshift]
    simp
  rw [Measure.map_map hmap (measurable_add_const (Measure.dirac x))]
  simpa only [heq] using hid.map_eq.symm

/-! ### 3. Transmission scheme and slotted Poisson reception model (Section II.C, IV) -/

/-- Mean received molecule rate at an FC located at `z : Point3` at the end of time slot `L`
(`\eqref{signal}`): background noise `λ₀ T` plus summed slot observation probabilities times
released molecule counts across active parents `x ∈ parents` and slots `i ∈ {1, ..., L}`. -/
def receivedSignalRate (r₀ D μ T : ℝ) (L : ℕ) (parents : Finset Point3)
    (y : Point3 → Fin L → Point3) (X : Point3 → Fin L → ℝ) (z : Point3) (lam0 : ℝ) : ℝ :=
  lam0 * T + ∑ x ∈ parents, ∑ i : Fin L,
    slotObservationProb r₀ D μ T L (i.1 + 1) ‖x + y x i - z‖ * X x i

/-- Defining equation for `receivedSignalRate`. -/
theorem receivedSignalRate_def (r₀ D μ T : ℝ) (L : ℕ) (parents : Finset Point3)
    (y : Point3 → Fin L → Point3) (X : Point3 → Fin L → ℝ) (z : Point3) (lam0 : ℝ) :
    receivedSignalRate r₀ D μ T L parents y X z lam0 =
      lam0 * T + ∑ x ∈ parents, ∑ i : Fin L,
        slotObservationProb r₀ D μ T L (i.1 + 1) ‖x + y x i - z‖ * X x i := by rfl

/-- Non-negativity of `receivedSignalRate` when channel parameters are positive, noise rate and
transmission counts are non-negative, and no active NM coincides with the FC center `z`. -/
theorem receivedSignalRate_nonneg {r₀ D μ T : ℝ} (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T)
    {L : ℕ} {parents : Finset Point3} {y : Point3 → Fin L → Point3} {X : Point3 → Fin L → ℝ}
    {z : Point3} {lam0 : ℝ} (hlam0 : 0 ≤ lam0)
    (hdist : ∀ x ∈ parents, ∀ i : Fin L, x + y x i ≠ z)
    (hX : ∀ x ∈ parents, ∀ i : Fin L, 0 ≤ X x i) :
    0 ≤ receivedSignalRate r₀ D μ T L parents y X z lam0 := by
  rw [receivedSignalRate_def]
  refine add_nonneg (mul_nonneg hlam0 hT.le) (Finset.sum_nonneg fun x hx ↦ ?_)
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (hX x hx i)
  have hd : 0 < ‖x + y x i - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hdist x hx i))
  exact (slotObservationProb_pos hr₀ hD hT hd).le

/-- Poisson distribution of received molecules `Y_L^z` at an FC located at `z : Point3`
(`\eqref{signal}`). -/
def receivedMoleculeLawAtFC (r₀ D μ T : ℝ) (L : ℕ) (parents : Finset Point3)
    (y : Point3 → Fin L → Point3) (X : Point3 → Fin L → ℝ) (z : Point3) (lam0 : ℝ) :
    Measure ℕ :=
  receivedMoleculeLaw (Real.toNNReal (receivedSignalRate r₀ D μ T L parents y X z lam0))

/-- Defining equation for `receivedMoleculeLawAtFC`. -/
theorem receivedMoleculeLawAtFC_def (r₀ D μ T : ℝ) (L : ℕ) (parents : Finset Point3)
    (y : Point3 → Fin L → Point3) (X : Point3 → Fin L → ℝ) (z : Point3) (lam0 : ℝ) :
    receivedMoleculeLawAtFC r₀ D μ T L parents y X z lam0 =
      receivedMoleculeLaw
        (Real.toNNReal (receivedSignalRate r₀ D μ T L parents y X z lam0)) := by rfl

/-- `receivedMoleculeLawAtFC` is a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureReceivedMoleculeLawAtFC (r₀ D μ T : ℝ) (L : ℕ)
    (parents : Finset Point3) (y : Point3 → Fin L → Point3) (X : Point3 → Fin L → ℝ)
    (z : Point3) (lam0 : ℝ) :
    IsProbabilityMeasure (receivedMoleculeLawAtFC r₀ D μ T L parents y X z lam0) := by
  rw [receivedMoleculeLawAtFC_def]; infer_instance

/-- Real-valued Poisson PMF of `receivedMoleculeLawAtFC` when the rate is non-negative. -/
theorem receivedMoleculeLawAtFC_real_singleton {r₀ D μ T : ℝ} {L : ℕ}
    {parents : Finset Point3} {y : Point3 → Fin L → Point3} {X : Point3 → Fin L → ℝ}
    {z : Point3} {lam0 : ℝ}
    (hrate : 0 ≤ receivedSignalRate r₀ D μ T L parents y X z lam0) (n : ℕ) :
    (receivedMoleculeLawAtFC r₀ D μ T L parents y X z lam0).real {n} =
      Real.exp (-(receivedSignalRate r₀ D μ T L parents y X z lam0)) *
        (receivedSignalRate r₀ D μ T L parents y X z lam0) ^ n / (n.factorial : ℝ) := by
  rw [receivedMoleculeLawAtFC_def, receivedMoleculeLaw_real_singleton,
    Real.coe_toNNReal _ hrate]

/-- Total mean received molecule rate at the reference FC at the origin `0 : Point3` in Eq. (10):
`p_{LL}(‖y₀‖) X₀ + I_L^{intra} + I_L^{inter} + λ₀ T`. -/
def referenceClusterRate (r₀ D μ T : ℝ) (L : ℕ) (y₀ : Point3)
    (X₀ intraI interI lam0 : ℝ) : ℝ :=
  slotObservationProb r₀ D μ T L L ‖y₀‖ * X₀ + intraI + interI + lam0 * T

/-- Defining equation for `referenceClusterRate`. -/
theorem referenceClusterRate_def (r₀ D μ T : ℝ) (L : ℕ) (y₀ : Point3)
    (X₀ intraI interI lam0 : ℝ) :
    referenceClusterRate r₀ D μ T L y₀ X₀ intraI interI lam0 =
      slotObservationProb r₀ D μ T L L ‖y₀‖ * X₀ + intraI + interI + lam0 * T := by rfl

/-- Equivalence of Eq. (5) (`\eqref{signal}`) at the origin FC `z = 0` and Eq. (10): when the
reference FC `0 ∈ parents` has slot-`L` transmitter `y₀` releasing `X₀` molecules,
`receivedSignalRate` decomposes into desired signal, intra-cluster ISI over slots `1, ..., L - 1`,
inter-cluster interference over `parents.erase 0`, and background noise `λ₀ T`. -/
theorem receivedSignalRate_at_origin_eq_referenceClusterRate
    {r₀ D μ T : ℝ} {L : ℕ} (hL : 1 ≤ L) {parents : Finset Point3} (h0 : (0 : Point3) ∈ parents)
    {y : Point3 → Fin L → Point3} {X : Point3 → Fin L → ℝ} {y₀ : Point3} {X₀ : ℝ}
    (hy₀ : y 0 ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ = y₀)
    (hX₀ : X 0 ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ = X₀) {lam0 : ℝ} :
    receivedSignalRate r₀ D μ T L parents y X 0 lam0 =
      referenceClusterRate r₀ D μ T L y₀ X₀
        (∑ i : Fin (L - 1),
          slotObservationProb r₀ D μ T L (i.1 + 1)
            ‖y 0 ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le L 1)⟩‖ *
            X 0 ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le L 1)⟩)
        (∑ x ∈ parents.erase 0, ∑ i : Fin L,
          slotObservationProb r₀ D μ T L (i.1 + 1) ‖x + y x i‖ * X x i)
        lam0 := by
  rw [receivedSignalRate_def, referenceClusterRate_def]
  simp_rw [sub_zero]
  rw [← Finset.add_sum_erase parents _ h0]
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hL) with ⟨m, rfl⟩
  rw [Fin.sum_univ_castSucc]
  have hlast :
      slotObservationProb r₀ D μ T (m + 1) ((Fin.last m).1 + 1)
          ‖0 + y 0 (Fin.last m)‖ * X 0 (Fin.last m) =
        slotObservationProb r₀ D μ T (m + 1) (m + 1) ‖y₀‖ * X₀ := by
    have heq : (Fin.last m : Fin (m + 1)) = ⟨m + 1 - 1, Nat.sub_lt hL Nat.one_pos⟩ := rfl
    rw [heq, zero_add, hy₀, hX₀]; rfl
  have hcast :
      (∑ i : Fin m,
        slotObservationProb r₀ D μ T (m + 1) (i.castSucc.1 + 1)
          ‖0 + y 0 i.castSucc‖ * X 0 i.castSucc) =
      ∑ i : Fin (m + 1 - 1),
        slotObservationProb r₀ D μ T (m + 1) (i.1 + 1)
          ‖y 0 ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le (m + 1) 1)⟩‖ *
          X 0 ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le (m + 1) 1)⟩ :=
    Finset.sum_congr rfl fun i _ ↦ by rw [zero_add]; rfl
  rw [hlast, hcast]; ring

/-- Equality of the Poisson received molecule law at the origin FC `0 : Point3` (`\eqref{signal}`)
with the Eq. (10) reference cluster Poisson distribution. -/
theorem receivedMoleculeLawAtFC_at_origin_eq
    {r₀ D μ T : ℝ} {L : ℕ} (hL : 1 ≤ L) {parents : Finset Point3} (h0 : (0 : Point3) ∈ parents)
    {y : Point3 → Fin L → Point3} {X : Point3 → Fin L → ℝ} {y₀ : Point3} {X₀ : ℝ}
    (hy₀ : y 0 ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ = y₀)
    (hX₀ : X 0 ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ = X₀) {lam0 : ℝ} :
    receivedMoleculeLawAtFC r₀ D μ T L parents y X 0 lam0 =
      receivedMoleculeLaw (Real.toNNReal (referenceClusterRate r₀ D μ T L y₀ X₀
        (∑ i : Fin (L - 1),
          slotObservationProb r₀ D μ T L (i.1 + 1)
            ‖y 0 ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le L 1)⟩‖ *
            X 0 ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le L 1)⟩)
        (∑ x ∈ parents.erase 0, ∑ i : Fin L,
          slotObservationProb r₀ D μ T L (i.1 + 1) ‖x + y x i‖ * X x i)
        lam0)) := by
  rw [receivedMoleculeLawAtFC_def,
    receivedSignalRate_at_origin_eq_referenceClusterRate hL h0 hy₀ hX₀]

/-- Scheduled single-NM-per-slot marked cluster law (`\eqref{signal}`, Section II.C): for a
parent PPP intensity `Λ` on `Point3` and a single-slot Markov kernel `κ : Kernel Point3 M`
sampling each slot's scheduled NM mark `m ∈ M`, `markedClusterLaw Λ κ L` realizes the scheduled
`L`-slot cluster configuration `(x, (m₁, ..., m_L))` with intensity
`markedClusterIntensity Λ κ L = Λ ⊗ₘ multiSlotMarkKernel κ L`. -/
theorem scheduledClusterScheme_eq_markedClusterLaw
    {M : Type*} [MeasurableSpace M] (Λ : Measure Point3) [SigmaFinite Λ]
    (κ : Kernel Point3 M) [IsMarkovKernel κ] (L : ℕ) :
    ProbabilityTheory.markedClusterLaw Λ κ L =
      (ProbabilityTheory.markedClusterIntensity Λ κ L).poissonLaw :=
  ProbabilityTheory.markedClusterLaw_def Λ κ L

/-- On any finite parent configuration `parents : Finset Point3` with scheduled single-NM slot
marks `m : Point3 → Fin L → Point3 × ℝ`, the slotted reception rate `receivedSignalRate` at the
origin FC (`\eqref{signal}`) equals `λ₀ T + clusterShotNoise h L N` on the marked point measure
`N = ∑ x ∈ parents, Measure.dirac (x, m x)`. -/
theorem receivedSignalRate_at_origin_eq_clusterShotNoise
    (r₀ D μ T lam0 : ℝ) (L : ℕ) (parents : Finset Point3)
    (m : Point3 → Fin L → Point3 × ℝ) :
    let h : ℕ → (Point3 × ℝ) → ℝ := fun i q ↦
      slotObservationProb r₀ D μ T L i ‖q.1‖ * q.2
    receivedSignalRate r₀ D μ T L parents
        (fun x i ↦ (m x i).1 - x) (fun x i ↦ (m x i).2) 0 lam0 =
      lam0 * T + ProbabilityTheory.clusterShotNoise h L
        (∑ x ∈ parents, Measure.dirac (x, m x)) := by
  classical
  intro h
  rw [receivedSignalRate_def, ProbabilityTheory.clusterShotNoise_apply]
  simp_rw [add_sub_cancel, sub_zero]
  have hslot_meas (k : ℕ) : Measurable (slotObservationProb r₀ D μ T L k) := by
    let t : ℝ := (((L - k + 1 : ℕ) : ℝ) * T)
    have hfun : slotObservationProb r₀ D μ T L k = fun d ↦ Real.exp (-μ * t) *
        ((1 / 2) * (TauCeti.Real.erf ((r₀ - d) / (2 * Real.sqrt (D * t))) +
            TauCeti.Real.erf ((r₀ + d) / (2 * Real.sqrt (D * t)))) +
          (Real.sqrt (D * t) / (Real.sqrt Real.pi * d)) *
            (Real.exp (-(r₀ + d) ^ 2 / (4 * D * t)) -
              Real.exp (-(r₀ - d) ^ 2 / (4 * D * t)))) :=
      funext fun d ↦
        (slotObservationProb_def r₀ D μ T L k d).trans (channelObservationProb_def _ _ _ _ _)
    rw [hfun]; have := TauCeti.Real.continuous_erf.measurable; fun_prop
  have hmeas : StronglyMeasurable (ProbabilityTheory.clusterSlotSum h L :
      Point3 × (Fin L → Point3 × ℝ) → ℝ) := by
    rw [ProbabilityTheory.clusterSlotSum_def]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦ ((hslot_meas (i.1 + 1)).comp
      (continuous_norm.measurable.comp
        (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)))).mul
      (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd))).stronglyMeasurable
  have hint : ∀ s : Finset Point3,
      Integrable (ProbabilityTheory.clusterSlotSum h L)
        (∑ x ∈ s, Measure.dirac (x, m x)) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]; exact (integrable_dirac (by simp)).add_measure ih
  have hsum : (∫ p, ProbabilityTheory.clusterSlotSum h L p
        ∂(∑ x ∈ parents, Measure.dirac (x, m x))) =
      ∑ x ∈ parents, ∑ i : Fin L,
        slotObservationProb r₀ D μ T L (i.1 + 1) ‖(m x i).1‖ * (m x i).2 := by
    induction parents using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change ∫ p, ProbabilityTheory.clusterSlotSum h L p
          ∂(Measure.dirac (a, m a) + ∑ x ∈ s, Measure.dirac (x, m x)) = _
      rw [integral_add_measure (integrable_dirac (by simp)) (hint s),
        integral_dirac' _ _ hmeas, ih]
      simp [ProbabilityTheory.clusterSlotSum_apply, h]
  rw [hsum]

/-- Non-vacuity witness on the Table 1 regime (`λ_p = 2e-6`, `r₀ = 5`, `‖y₀‖ = 10`, `D = 40`,
`μ = 0.1`, `σ = 20`, `T = 0.5`, `L = 5`, `c = 10`): the TCP cluster intensity has total mass
`10`, the PCP realizations are almost surely integer-valued and locally finite, and the unit ball
has expected offspring count `(2e-6 * 10) * volume (Metric.ball 0 1)`. -/
theorem table1ClusterModel_witness :
    let lamP : ℝ := 2e-6
    let σ : ℝ := 20
    let c : ℝ := 10
    tcpClusterIntensity σ c Set.univ = ENNReal.ofReal c ∧
      (∀ᵐ M ∂pcpSpatialLaw lamP (tcpClusterIntensity σ c),
        (pcpSpatialProcess M).IsIntegerValued) ∧
      (∀ᵐ M ∂pcpSpatialLaw lamP (tcpClusterIntensity σ c),
        IsLocallyFiniteMeasure (pcpSpatialProcess M)) ∧
      ∫⁻ M, pcpSpatialProcess M (Metric.ball (0 : Point3) 1)
          ∂pcpSpatialLaw lamP (tcpClusterIntensity σ c) =
        ENNReal.ofReal (lamP * c) * volume (Metric.ball (0 : Point3) 1) :=
  ⟨tcpClusterIntensity_univ (by norm_num) 10,
    ae_isIntegerValued_pcpSpatialProcess_tcp 2e-6 20 10,
    ae_isLocallyFiniteMeasure_pcpSpatialProcess_tcp 2e-6 20 10,
    lintegral_pcpSpatialProcess_apply_tcp (by norm_num) (by norm_num) (by norm_num)
      measurableSet_ball⟩

end Papers.arxiv_2208_14213
