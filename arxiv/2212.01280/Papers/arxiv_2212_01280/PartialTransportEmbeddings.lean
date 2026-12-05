module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Bate and Ana Lucía García Pulido,
"Bi-Lipschitz embeddings of the space of unordered m-tuples with a partial transportation metric",
arXiv:2212.01280, https://arxiv.org/abs/2212.01280 (DOI: 10.1007/s00208-024-02831-x,
Mathematische Annalen, 2024). Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.MeasureTheory.OptimalTransport.AlmgrenEmbedding
public import PaperLib.Topology.MetricSpace.BiLipschitzDistortion
public import PaperLib.Topology.MetricSpace.ShortcutMetric
public import Papers.arxiv_2212_01280.PartialTransport
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import TauCeti.MeasureTheory.OptimalTransport.Gluing

/-!
# Shortcut Wasserstein Embeddings and Metric Structures for Partial Transportation

This module formalizes the isometric and bi-Lipschitz embeddings of Figalli–Gigli partial
transportation spaces into Wasserstein spaces on the one-point shortcut completion $\Omega^*$,
together with the metric structures on $Wb_p^1(\Omega)$ ($1 \le p \le \infty$) and
$\mathcal{M}b_p(\Omega)$ ($1 \le p < \infty$), plus the compiling counterexample showing that
$Wb_\infty$ fails definiteness on $\mathcal{M}b_\infty(\Omega)$ (`arXiv:2212.01280`, Section 3).

## Main declarations

- `Papers.«arxiv-2212.01280».iotaUnitBall`,
  `Papers.«arxiv-2212.01280».wbEDist_eq_wassersteinEDist_iotaUnitBall`.
- `Papers.«arxiv-2212.01280».iotaUnitBallHalf`,
  `Papers.«arxiv-2212.01280».edist_iotaUnitBallHalf`,
  `Papers.«arxiv-2212.01280».PartialTransportUnitBall.instMetricSpace`,
  `Papers.«arxiv-2212.01280».dist_iotaUnitBallHalf_eq`,
  `Papers.«arxiv-2212.01280».biLipschitzWith_iotaUnitBallHalf`,
  `Papers.«arxiv-2212.01280».isBiLipschitzDistortion_one_iotaUnitBallHalf`,
  `Papers.«arxiv-2212.01280».isBiLipschitzDistortion_iotaUnitBallHalf`.
- `Papers.«arxiv-2212.01280».iotaInf`,
  `Papers.«arxiv-2212.01280».wbEDist_eq_wassersteinEDist_iotaInf`,
  `Papers.«arxiv-2212.01280».wassersteinEDist_iotaInf_infty_dirac`,
  `Papers.«arxiv-2212.01280».wassersteinEDist_iotaInf_ne_top`,
  `Papers.«arxiv-2212.01280».measure_gt_infDist_lt_top`,
  `Papers.«arxiv-2212.01280».wbEDist_triangle`,
  `Papers.«arxiv-2212.01280».eq_of_wbEDist_eq_zero`,
  `Papers.«arxiv-2212.01280».PartialTransportSpace.instMetricSpace`,
  `Papers.«arxiv-2212.01280».PartialTransportUnitBall.isometry_toPartialTransportSpace`,
  `Papers.«arxiv-2212.01280».erratum_FG_wass_infty_non_metric`.

## Source correspondence

- `shortcut-almgren.tex` (`arXiv:2212.01280`):
  - `\label{scut-equiv}`: `iotaUnitBall`, `wbEDist_eq_wassersteinEDist_iotaUnitBall`.
  - Corollary after `\label{scut-equiv}`: `iotaUnitBallHalf`, `dist_iotaUnitBallHalf_eq`,
    `biLipschitzWith_iotaUnitBallHalf`, `isBiLipschitzDistortion_one_iotaUnitBallHalf`,
    `isBiLipschitzDistortion_iotaUnitBallHalf`.
  - `\label{inf-boundary}` and following remark: `iotaInf`, `wbEDist_eq_wassersteinEDist_iotaInf`,
    `wassersteinEDist_iotaInf_infty_dirac`, `wassersteinEDist_iotaInf_ne_top`,
    `PartialTransportSpace.instMetricSpace`.
  - `\label{FG-wass}` (`p = \infty` remark): `erratum_FG_wass_infty_non_metric`.

## Formalization Notes

- Definition `\label{FG-wass}` remarks that analogous metric statements hold on
  $\mathcal{M}b_p(\Omega)$ when $p = \infty$; `erratum_FG_wass_infty_non_metric` proves on
  $\Omega = (0, 3) \subset \mathbb{R}$ that two distinct measures in `PartialTransportSpace ∞ Ω`
  have `wbEDist Ω ∞ μ₁.toMeasure μ₂.toMeasure = 0` (`Papers/arxiv-2212.01280/README.md`,
  `## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_01280

open MeasureTheory
open scoped MeasureTheory

/-! ### Private Auxiliary Lemmas -/

section PrivateHelpers

private lemma measurable_edist_of_separable {X : Type*} [PseudoMetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] :
    Measurable fun z : X × X ↦ edist z.1 z.2 := by
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  exact measurable_edist

private lemma mem_of_infDist_compl_pos {X : Type*} [PseudoMetricSpace X] {Ω : Set X} {x : X}
    (h : 0 < Metric.infDist x Ωᶜ) : x ∈ Ω :=
  by_contra fun hx ↦ h.ne' (Metric.infDist_zero_of_mem hx)

private lemma restrict_apply_subset {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s t : Set α} (hs : MeasurableSet s) (hst : s ⊆ t) : μ.restrict t s = μ s := by
  rw [Measure.restrict_apply hs, Set.inter_eq_left.mpr hst]

private lemma measure_add_dirac_image_ofMem {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {Ω : Set X} (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty)
    (μ : Measure Ω) (c : ℝ≥0∞) {s : Set Ω} (hs : MeasurableSet s) :
    ((μ.map Metric.ShortcutSpace.ofMem + c • Measure.dirac Metric.ShortcutSpace.boundary :
        Measure (Metric.ShortcutSpace Ω))
      (Metric.ShortcutSpace.ofMem '' s)) = μ s := by
  let μ₀ : Measure (Metric.ShortcutSpace Ω) :=
    μ.map Metric.ShortcutSpace.ofMem + c • Measure.dirac Metric.ShortcutSpace.boundary
  change μ₀ (Metric.ShortcutSpace.ofMem '' s) = μ s
  have hemb := Metric.ShortcutSpace.measurableEmbedding_ofMem hΩ hΩc
  have hm : MeasurableSet (Metric.ShortcutSpace.ofMem '' s) := hemb.measurableSet_image.mpr hs
  have hnot : Metric.ShortcutSpace.boundary ∉ Metric.ShortcutSpace.ofMem '' s := by
    rintro ⟨x, -, hx⟩; exact Metric.ShortcutSpace.ofMem_ne_boundary x hx
  rw [add_apply, Measure.map_apply hemb.measurable hm, hemb.injective.preimage_image,
    smul_apply, Measure.dirac_apply' _ hm, Set.indicator_of_notMem hnot, smul_eq_mul,
    mul_zero, add_zero]

private lemma eLpNorm_add_diag_map_eq {X : Type*} [PseudoMetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (p : ℝ≥0∞) (μ ν : Measure (X × X))
    {f : X × X → X} (hf : Measurable f) :
    eLpNorm (fun z : X × X ↦ edist z.1 z.2) p (μ + ν.map fun w ↦ (f w, f w)) =
      eLpNorm (fun z : X × X ↦ edist z.1 z.2) p μ := by
  let d : X × X → ℝ≥0∞ := fun z ↦ edist z.1 z.2
  have hd : Measurable d := measurable_edist_of_separable
  let D : Set (X × X) := {z | d z ≠ 0}
  have hD : MeasurableSet D := hd (measurableSet_singleton (0 : ℝ≥0∞)).compl
  have hind : D.indicator d = d := funext fun z ↦ by
    by_cases hz : d z = 0
    · rw [Set.indicator_of_notMem (by simpa [D] using hz), hz]
    · exact Set.indicator_of_mem hz d
  have hν : (ν.map fun w ↦ (f w, f w)) D = 0 := by
    rw [Measure.map_apply (hf.prodMk hf) hD,
      show (fun w : X × X ↦ (f w, f w)) ⁻¹' D = ∅ by ext w; simp [D, d], measure_empty]
  calc
    eLpNorm d p (μ + ν.map fun w ↦ (f w, f w)) = eLpNorm (D.indicator d) p _ := by rw [hind]
    _ = eLpNorm d p ((μ + ν.map fun w ↦ (f w, f w)).restrict D) :=
        eLpNorm_indicator_eq_eLpNorm_restrict hD.nullMeasurableSet
    _ = eLpNorm d p (μ.restrict D) := by
        rw [Measure.restrict_add, Measure.restrict_eq_zero.mpr hν, add_zero]
    _ = eLpNorm (D.indicator d) p μ :=
        (eLpNorm_indicator_eq_eLpNorm_restrict hD.nullMeasurableSet).symm
    _ = eLpNorm d p μ := by rw [hind]

private lemma measure_map_sum {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ι → Measure α) {f : α → β} (hf : Measurable f) :
    (Measure.sum μ).map f = Measure.sum fun i ↦ (μ i).map f := by
  ext s hs
  rw [Measure.map_apply hf hs, Measure.sum_apply _ (hf hs), Measure.sum_apply _ hs]
  exact tsum_congr fun i ↦ (Measure.map_apply hf hs).symm

private lemma measure_eq_of_eq_on_isClosed {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X} [IsFiniteMeasure μ]
    (h : ∀ F : Set X, IsClosed F → μ F = ν F) : μ = ν := by
  have huniv : μ Set.univ = ν Set.univ := h Set.univ isClosed_univ
  refine Measure.ext_of_generateFrom_of_iUnion (C := {U : Set X | IsOpen U})
    (B := fun _ : ℕ ↦ Set.univ) (BorelSpace.measurable_eq (α := X)) isPiSystem_isOpen
    (Set.iUnion_const Set.univ) (fun _ ↦ isOpen_univ) (fun _ ↦ measure_ne_top μ Set.univ) ?_
  intro U hU
  have hμ_add : μ U + μ Uᶜ = μ Set.univ := measure_add_measure_compl hU.measurableSet
  have hν_add : ν U + ν Uᶜ = ν Set.univ := measure_add_measure_compl hU.measurableSet
  rw [← h Uᶜ hU.isClosed_compl, ← huniv] at hν_add
  exact (ENNReal.add_left_inj (measure_ne_top μ Uᶜ)).mp (hμ_add.trans hν_add.symm)

end PrivateHelpers

/-! ### 1. Isometric Embedding of the Unit-Mass Ball into Mass-2 Measures on `Ω*` -/

section UnitBallEmbedding

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {Ω : Set X}

/-- Canonical map `ι : Wb_p^1(Ω) → 2 W_p(Ω*)` sending a sub-probability measure `μ` on `Ω` to
`μ.map ofMem + (2 - μ(Ω)) • δ_∂` on `Metric.ShortcutSpace Ω`. -/
def iotaUnitBall (μ : Measure Ω) : Measure (Metric.ShortcutSpace Ω) :=
  μ.map Metric.ShortcutSpace.ofMem +
    (2 - μ Set.univ) • Measure.dirac Metric.ShortcutSpace.boundary

/-- Definitional formula for `Papers.«arxiv-2212.01280».iotaUnitBall`. -/
theorem iotaUnitBall_def (μ : Measure Ω) :
    iotaUnitBall μ =
      μ.map Metric.ShortcutSpace.ofMem +
        (2 - μ Set.univ) • Measure.dirac Metric.ShortcutSpace.boundary :=
  rfl

/-- `iotaUnitBall` maps the zero measure on `Ω` to `2 • δ_∂`. -/
@[simp]
theorem iotaUnitBall_zero :
    iotaUnitBall (0 : Measure Ω) = (2 : ℝ≥0∞) • Measure.dirac Metric.ShortcutSpace.boundary := by
  simp [iotaUnitBall]

/-- Every sub-probability measure `μ` on `Ω` is mapped by `iotaUnitBall` to a measure of total
mass `2` on `Metric.ShortcutSpace Ω`. -/
theorem iotaUnitBall_univ [OpensMeasurableSpace X] {μ : Measure Ω} (hμ : μ Set.univ ≤ 1) :
    iotaUnitBall μ Set.univ = 2 := by
  rw [iotaUnitBall_def, add_apply,
    Measure.map_apply (Metric.ShortcutSpace.measurable_ofMem Ω) MeasurableSet.univ,
    Set.preimage_univ, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, smul_eq_mul, mul_one]
  exact add_tsub_cancel_of_le (hμ.trans (by norm_num))

/-- The image of a sub-probability measure under `iotaUnitBall` is a finite measure. -/
theorem isFiniteMeasure_iotaUnitBall [OpensMeasurableSpace X] {μ : Measure Ω}
    (hμ : μ Set.univ ≤ 1) : IsFiniteMeasure (iotaUnitBall μ) :=
  ⟨by rw [iotaUnitBall_univ hμ]; exact ENNReal.ofNat_lt_top⟩

/-- On an open proper subset `Ω` of a Borel pseudometric space, `iotaUnitBall` is injective. -/
theorem iotaUnitBall_injective [BorelSpace X] (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) :
    Function.Injective (iotaUnitBall (Ω := Ω)) := by
  intro μ ν h
  ext s hs
  have h1 := measure_add_dirac_image_ofMem hΩ hΩc μ (2 - μ Set.univ) hs
  have h2 := measure_add_dirac_image_ofMem hΩ hΩc ν (2 - ν Set.univ) hs
  change iotaUnitBall μ (Metric.ShortcutSpace.ofMem '' s) = μ s at h1
  change iotaUnitBall ν (Metric.ShortcutSpace.ofMem '' s) = ν s at h2
  rw [← h1, h, h2]

/-- **Isometric shortcut embedding of the unit-mass ball**: for any open proper subset `Ω` of a
separable Borel pseudometric space, `1 ≤ p ≤ ∞`, and sub-probability measures `μ, ν` on `Ω`,
`wbEDist Ω p μ ν = W_p(iotaUnitBall μ, iotaUnitBall ν)`. -/
theorem wbEDist_eq_wassersteinEDist_iotaUnitBall [SeparableSpace X] [BorelSpace X]
    (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {μ ν : Measure Ω} (hμ : μ Set.univ ≤ 1) (hν : ν Set.univ ≤ 1) :
    wbEDist Ω p μ ν = TauCeti.wassersteinEDist p (iotaUnitBall μ) (iotaUnitBall ν) := by
  refine le_antisymm
    (partialToShortcut_lower hΩ hΩc hp μ ν (2 - μ Set.univ) (2 - ν Set.univ)) ?_
  refine le_wbEDist fun γ hγ ↦ ?_
  have hΩm : MeasurableSet Ω := hΩ.measurableSet
  have hΩcm : MeasurableSet Ωᶜ := hΩm.compl
  have hμ_eq : γ (Ω ×ˢ Ω) + γ (Ω ×ˢ Ωᶜ) = μ Set.univ := by
    have hunion : (Ω ×ˢ Ω) ∪ (Ω ×ˢ Ωᶜ) = Prod.fst ⁻¹' Ω := by
      ext ⟨x, y⟩; simp [Set.mem_prod]; tauto
    rw [← measure_union (Set.disjoint_prod.mpr (Or.inr disjoint_compl_right)) (hΩm.prod hΩcm),
      hunion, ← Measure.fst_apply hΩm, ← Measure.restrict_apply_univ Ω, hγ.fst_eq,
      Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ]
  have hν_eq : γ (Ω ×ˢ Ω) + γ (Ωᶜ ×ˢ Ω) = ν Set.univ := by
    have hunion : (Ω ×ˢ Ω) ∪ (Ωᶜ ×ˢ Ω) = Prod.snd ⁻¹' Ω := by
      ext ⟨x, y⟩; simp [Set.mem_prod]; tauto
    rw [← measure_union (Set.disjoint_prod.mpr (Or.inl disjoint_compl_right)) (hΩcm.prod hΩm),
      hunion, ← Measure.snd_apply hΩm, ← Measure.restrict_apply_univ Ω, hγ.snd_eq,
      Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ]
  have hsum_le : γ (Ω ×ˢ Ω) + γ (Ωᶜ ×ˢ Ω) + γ (Ω ×ˢ Ωᶜ) ≤ 2 := by
    calc
      γ (Ω ×ˢ Ω) + γ (Ωᶜ ×ˢ Ω) + γ (Ω ×ˢ Ωᶜ)
          ≤ (γ (Ω ×ˢ Ω) + γ (Ωᶜ ×ˢ Ω)) + (γ (Ω ×ˢ Ω) + γ (Ω ×ˢ Ωᶜ)) :=
        add_le_add_right le_add_self _
      _ = ν Set.univ + μ Set.univ := by rw [hν_eq, hμ_eq]
      _ ≤ 1 + 1 := add_le_add hν hμ
      _ = 2 := by norm_num
  set κ : ℝ≥0∞ := 2 - (γ (Ω ×ˢ Ω) + γ (Ωᶜ ×ˢ Ω) + γ (Ω ×ˢ Ωᶜ))
  have hc₁ : γ (Ωᶜ ×ˢ Ω) + κ = 2 - μ Set.univ := by
    refine (ENNReal.add_left_inj (hμ.trans_lt ENNReal.one_lt_top).ne).mp ?_
    calc
      γ (Ωᶜ ×ˢ Ω) + κ + μ Set.univ
          = (γ (Ω ×ˢ Ω) + γ (Ωᶜ ×ˢ Ω) + γ (Ω ×ˢ Ωᶜ)) + κ := by rw [← hμ_eq]; ac_rfl
      _ = 2 := add_tsub_cancel_of_le hsum_le
      _ = 2 - μ Set.univ + μ Set.univ := (tsub_add_cancel_of_le (hμ.trans (by norm_num))).symm
  have hc₂ : γ (Ω ×ˢ Ωᶜ) + κ = 2 - ν Set.univ := by
    refine (ENNReal.add_left_inj (hν.trans_lt ENNReal.one_lt_top).ne).mp ?_
    calc
      γ (Ω ×ˢ Ωᶜ) + κ + ν Set.univ
          = (γ (Ω ×ˢ Ω) + γ (Ωᶜ ×ˢ Ω) + γ (Ω ×ˢ Ωᶜ)) + κ := by rw [← hν_eq]; ac_rfl
      _ = 2 := add_tsub_cancel_of_le hsum_le
      _ = 2 - ν Set.univ + ν Set.univ := (tsub_add_cancel_of_le (hν.trans (by norm_num))).symm
  exact partialToShortcut_upper hΩ hΩc p hγ hc₁ hc₂

end UnitBallEmbedding

/-! ### 2. Metric Structure on `PartialTransportUnitBall` and Bi-Lipschitz Embedding -/

section UnitBallMetric

section IotaHalf

variable {X : Type*} [PseudoMetricSpace X] [SeparableSpace X]
  [MeasurableSpace X] [BorelSpace X] {Ω : Set X} {p : ℝ≥0∞}
  [hΩ : Fact (IsOpen Ω)] [hΩc : Fact Ωᶜ.Nonempty] [hp : Fact (1 ≤ p)]

/-- Rescaled map `μ ↦ 2⁻¹ • iotaUnitBall μ` embedding `PartialTransportUnitBall p Ω` into the
finite-moment probability Wasserstein space `TauCeti.WassersteinSpace p (Metric.ShortcutSpace Ω)`.
-/
def iotaUnitBallHalf (μ : PartialTransportUnitBall p Ω) :
    TauCeti.WassersteinSpace p (Metric.ShortcutSpace Ω) := by
  have hprob : IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • iotaUnitBall μ.toMeasure) :=
    ⟨by
      rw [smul_apply, iotaUnitBall_univ μ.measure_univ_le_one, smul_eq_mul,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩
  have hfin : TauCeti.HasFiniteMoment p ((2 : ℝ≥0∞)⁻¹ • iotaUnitBall μ.toMeasure) := by
    have : SecondCountableTopology (Metric.ShortcutSpace Ω) :=
      UniformSpace.secondCountable_of_separable _
    have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
    rw [TauCeti.hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top measurable_edist
      Metric.ShortcutSpace.boundary]
    have hdirac : Measure.dirac (Metric.ShortcutSpace.boundary : Metric.ShortcutSpace Ω) =
        (2 : ℝ≥0∞)⁻¹ • iotaUnitBall (0 : Measure Ω) := by
      rw [iotaUnitBall_zero, smul_smul, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
        one_smul]
    rw [hdirac, TauCeti.wassersteinEDist_smul (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
      (ENNReal.inv_ne_top.mpr two_ne_zero),
      ← wbEDist_eq_wassersteinEDist_iotaUnitBall hΩ.out hΩc.out hp.out (by simp)
        μ.measure_univ_le_one, wbEDist_comm measurable_edist]
    exact ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (ENNReal.inv_ne_top.mpr two_ne_zero))
      μ.wbEDist_zero_ne_top
  exact TauCeti.WassersteinSpace.mk ⟨(2 : ℝ≥0∞)⁻¹ • iotaUnitBall μ.toMeasure, hprob⟩ hfin

/-- The underlying measure of `iotaUnitBallHalf μ` is `2⁻¹ • iotaUnitBall μ.toMeasure`. -/
@[simp]
theorem toMeasure_iotaUnitBallHalf (μ : PartialTransportUnitBall p Ω) :
    ((iotaUnitBallHalf μ : ProbabilityMeasure (Metric.ShortcutSpace Ω)) :
        Measure (Metric.ShortcutSpace Ω)) =
      (2 : ℝ≥0∞)⁻¹ • iotaUnitBall μ.toMeasure :=
  (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans
    (ProbabilityMeasure.coe_mk _ _)

/-- `iotaUnitBallHalf` is injective on `PartialTransportUnitBall p Ω`. -/
theorem iotaUnitBallHalf_injective :
    Function.Injective (iotaUnitBallHalf (X := X) (Ω := Ω) (p := p)) := by
  intro μ ν h
  have hmeas : (2 : ℝ≥0∞)⁻¹ • iotaUnitBall μ.toMeasure =
      (2 : ℝ≥0∞)⁻¹ • iotaUnitBall ν.toMeasure := by
    have h1 := congrArg (fun ρ : TauCeti.WassersteinSpace p (Metric.ShortcutSpace Ω) ↦
      ((ρ : ProbabilityMeasure (Metric.ShortcutSpace Ω)) : Measure (Metric.ShortcutSpace Ω))) h
    simpa only [toMeasure_iotaUnitBallHalf] using h1
  have hiota : iotaUnitBall μ.toMeasure = iotaUnitBall ν.toMeasure := by
    simpa only [smul_smul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_smul] using
      congrArg ((2 : ℝ≥0∞) • ·) hmeas
  exact PartialTransportUnitBall.ext (iotaUnitBall_injective hΩ.out hΩc.out hiota)

/-- Exact `wassersteinEDist` scaling formula for `iotaUnitBallHalf`. -/
theorem wassersteinEDist_iotaUnitBallHalf (μ ν : PartialTransportUnitBall p Ω) :
    TauCeti.wassersteinEDist p
        ((iotaUnitBallHalf μ : ProbabilityMeasure (Metric.ShortcutSpace Ω)) :
          Measure (Metric.ShortcutSpace Ω))
        ((iotaUnitBallHalf ν : ProbabilityMeasure (Metric.ShortcutSpace Ω)) :
          Measure (Metric.ShortcutSpace Ω)) =
      (2 : ℝ≥0∞)⁻¹ ^ (1 / p).toReal * wbEDist Ω p μ.toMeasure ν.toMeasure := by
  rw [toMeasure_iotaUnitBallHalf, toMeasure_iotaUnitBallHalf,
    TauCeti.wassersteinEDist_smul (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
      (ENNReal.inv_ne_top.mpr two_ne_zero),
    ← wbEDist_eq_wassersteinEDist_iotaUnitBall hΩ.out hΩc.out hp.out
      μ.measure_univ_le_one ν.measure_univ_le_one]

end IotaHalf

section UnitBallMetricInstances

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
  [MeasurableSpace X] [BorelSpace X] {Ω : Set X} {p : ℝ≥0∞}
  [hΩ : Fact (IsOpen Ω)] [hΩc : Fact Ωᶜ.Nonempty] [hp : Fact (1 ≤ p)]

/-- Exact extended-distance scaling formula for `iotaUnitBallHalf` into
`TauCeti.WassersteinSpace p (Metric.ShortcutSpace Ω)`. -/
theorem edist_iotaUnitBallHalf (μ ν : PartialTransportUnitBall p Ω) :
    edist (iotaUnitBallHalf μ) (iotaUnitBallHalf ν) =
      (2 : ℝ≥0∞)⁻¹ ^ (1 / p).toReal * wbEDist Ω p μ.toMeasure ν.toMeasure := by
  rw [TauCeti.WassersteinSpace.edist_def, wassersteinEDist_iotaUnitBallHalf]

/-- Canonical `PseudoMetricSpace` structure on `PartialTransportUnitBall p Ω` induced by
`wbEDist Ω p`. -/
noncomputable instance PartialTransportUnitBall.instPseudoMetricSpace :
    PseudoMetricSpace (PartialTransportUnitBall p Ω) := by
  have hc0 : (2 : ℝ≥0∞)⁻¹ ^ (1 / p).toReal ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top)
      (ENNReal.inv_ne_top.mpr two_ne_zero)).ne'
  have hc_top : (2 : ℝ≥0∞)⁻¹ ^ (1 / p).toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (ENNReal.inv_ne_top.mpr two_ne_zero)
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have hd_X : Measurable fun z : X × X ↦ edist z.1 z.2 := measurable_edist
  let pe : PseudoEMetricSpace (PartialTransportUnitBall p Ω) :=
    PseudoEMetricSpace.ofEDist (fun μ ν ↦ wbEDist Ω p μ.toMeasure ν.toMeasure)
      (fun μ ↦ wbEDist_self_of_measurable_edist hd_X p μ.toMeasure)
      (fun μ ν ↦ wbEDist_comm hd_X p μ.toMeasure ν.toMeasure)
      (fun μ ν ρ ↦ by
        have htri := edist_triangle (iotaUnitBallHalf μ) (iotaUnitBallHalf ν)
          (iotaUnitBallHalf ρ)
        rw [edist_iotaUnitBallHalf, edist_iotaUnitBallHalf, edist_iotaUnitBallHalf,
          ← mul_add] at htri
        exact (ENNReal.mul_le_mul_iff_right hc0 hc_top).mp htri)
  exact @PseudoEMetricSpace.toPseudoMetricSpace _ pe fun μ ν ↦
    wbEDist_ne_top_of_wbEDist_zero_ne_top hd_X hp.out
      μ.wbEDist_zero_ne_top ν.wbEDist_zero_ne_top

/-- The extended distance on `PartialTransportUnitBall p Ω` is `wbEDist Ω p`. -/
@[simp]
theorem PartialTransportUnitBall.edist_def (μ ν : PartialTransportUnitBall p Ω) :
    edist μ ν = wbEDist Ω p μ.toMeasure ν.toMeasure :=
  rfl

/-- The real distance on `PartialTransportUnitBall p Ω` is `(wbEDist Ω p _ _).toReal`. -/
@[simp]
theorem PartialTransportUnitBall.dist_def (μ ν : PartialTransportUnitBall p Ω) :
    dist μ ν = (wbEDist Ω p μ.toMeasure ν.toMeasure).toReal :=
  rfl

/-- Canonical `MetricSpace` structure on `PartialTransportUnitBall p Ω` induced by `wbEDist Ω p`.
-/
noncomputable instance PartialTransportUnitBall.instMetricSpace :
    MetricSpace (PartialTransportUnitBall p Ω) where
  toPseudoMetricSpace := PartialTransportUnitBall.instPseudoMetricSpace
  eq_of_dist_eq_zero {μ ν} h := by
    have hed : edist μ ν = 0 := by rw [edist_dist, h, ENNReal.ofReal_zero]
    have hhalf : edist (iotaUnitBallHalf μ) (iotaUnitBallHalf ν) = 0 := by
      rw [edist_iotaUnitBallHalf, ← PartialTransportUnitBall.edist_def, hed, mul_zero]
    exact iotaUnitBallHalf_injective (edist_eq_zero.mp hhalf)

/-- **Exact similarity formula**: `iotaUnitBallHalf` rescales distances on
`PartialTransportUnitBall p Ω` by the exact factor `2 ^ (-(1 / p.toReal))` (equal to `1` at
`p = ∞`). -/
theorem dist_iotaUnitBallHalf_eq (μ ν : PartialTransportUnitBall p Ω) :
    dist (iotaUnitBallHalf μ) (iotaUnitBallHalf ν) =
      (2 : ℝ) ^ (-(1 / p.toReal)) * dist μ ν := by
  rw [dist_edist, dist_edist, edist_iotaUnitBallHalf, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_div, ENNReal.toReal_one,
    Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, PartialTransportUnitBall.edist_def]

/-- Explicit two-sided distance bounds
`dist μ ν / 2 ≤ dist (iotaUnitBallHalf μ) (iotaUnitBallHalf ν) ≤ dist μ ν` for all `1 ≤ p ≤ ∞`. -/
theorem dist_iotaUnitBallHalf_bounds (μ ν : PartialTransportUnitBall p Ω) :
    dist μ ν / 2 ≤ dist (iotaUnitBallHalf μ) (iotaUnitBallHalf ν) ∧
      dist (iotaUnitBallHalf μ) (iotaUnitBallHalf ν) ≤ dist μ ν := by
  rw [dist_iotaUnitBallHalf_eq]
  have hfac : (2 : ℝ)⁻¹ ≤ (2 : ℝ) ^ (-(1 / p.toReal)) ∧ (2 : ℝ) ^ (-(1 / p.toReal)) ≤ 1 := by
    by_cases hp_top : p = ∞
    · subst hp_top; norm_num
    · have hp_real : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp.out
      have hdiv_le : 1 / p.toReal ≤ 1 := div_le_one_of_le₀ hp_real (by linarith)
      have hdiv_nonneg : 0 ≤ 1 / p.toReal := by positivity
      exact ⟨(show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num).trans_le
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)),
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq
          (Real.rpow_zero 2)⟩
  refine ⟨?_, ?_⟩
  · rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right hfac.1 (dist_nonneg (x := μ) (y := ν))
  · simpa using mul_le_mul_of_nonneg_right hfac.2 (dist_nonneg (x := μ) (y := ν))

/-- `iotaUnitBallHalf` is `(2, 1)`-bi-Lipschitz from `PartialTransportUnitBall p Ω` into
`TauCeti.WassersteinSpace p (Metric.ShortcutSpace Ω)`. -/
theorem biLipschitzWith_iotaUnitBallHalf :
    BiLipschitzWith 2 1 (iotaUnitBallHalf (X := X) (Ω := Ω) (p := p)) := by
  rw [biLipschitzWith_iff_dist]
  intro μ ν
  obtain ⟨hlo, hhi⟩ := dist_iotaUnitBallHalf_bounds μ ν
  exact ⟨by change dist μ ν ≤ (2 : ℝ) * dist (iotaUnitBallHalf μ) (iotaUnitBallHalf ν); linarith,
    by simpa using hhi⟩

/-- Because `iotaUnitBallHalf` is an exact similarity, its scale-invariant bi-Lipschitz distortion
is `1`. -/
theorem isBiLipschitzDistortion_one_iotaUnitBallHalf :
    Metric.IsBiLipschitzDistortion 1 (iotaUnitBallHalf (X := X) (Ω := Ω) (p := p)) := by
  refine ⟨(2 : ℝ) ^ (-(1 / p.toReal)), Real.rpow_pos_of_pos zero_lt_two _, fun μ ν ↦ ?_⟩
  rw [dist_iotaUnitBallHalf_eq]; simp

/-- `iotaUnitBallHalf` bi-Lipschitz embeds `PartialTransportUnitBall p Ω` into
`TauCeti.WassersteinSpace p (Metric.ShortcutSpace Ω)` with distortion `2`. -/
theorem isBiLipschitzDistortion_iotaUnitBallHalf :
    Metric.IsBiLipschitzDistortion 2 (iotaUnitBallHalf (X := X) (Ω := Ω) (p := p)) :=
  (isBiLipschitzDistortion_one_iotaUnitBallHalf (X := X) (Ω := Ω) (p := p)).mono (by norm_num)

end UnitBallMetricInstances

end UnitBallMetric

/-! ### 3. Infinite-Boundary Embedding and Metric Structure on `PartialTransportSpace` -/

section InfiniteBoundaryEmbedding

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {Ω : Set X}

/-- Canonical infinite-boundary embedding `ι'(μ) = μ.map ofMem + ∞ • δ_∂` of measures on `Ω` into
measures on `Metric.ShortcutSpace Ω`. -/
def iotaInf (μ : Measure Ω) : Measure (Metric.ShortcutSpace Ω) :=
  μ.map Metric.ShortcutSpace.ofMem +
    (∞ : ℝ≥0∞) • Measure.dirac Metric.ShortcutSpace.boundary

/-- Definitional formula for `Papers.«arxiv-2212.01280».iotaInf`. -/
theorem iotaInf_def (μ : Measure Ω) :
    iotaInf μ =
      μ.map Metric.ShortcutSpace.ofMem +
        (∞ : ℝ≥0∞) • Measure.dirac Metric.ShortcutSpace.boundary :=
  rfl

/-- `iotaInf` sends the zero measure on `Ω` to `∞ • δ_∂`. -/
@[simp]
theorem iotaInf_zero :
    iotaInf (0 : Measure Ω) = (∞ : ℝ≥0∞) • Measure.dirac Metric.ShortcutSpace.boundary := by
  simp [iotaInf]

/-- On an open proper subset `Ω` of a Borel pseudometric space, `iotaInf` is injective. -/
theorem iotaInf_injective [BorelSpace X] (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) :
    Function.Injective (iotaInf (Ω := Ω)) := by
  intro μ ν h
  ext s hs
  have h1 := measure_add_dirac_image_ofMem hΩ hΩc μ ∞ hs
  have h2 := measure_add_dirac_image_ofMem hΩ hΩc ν ∞ hs
  change iotaInf μ (Metric.ShortcutSpace.ofMem '' s) = μ s at h1
  change iotaInf ν (Metric.ShortcutSpace.ofMem '' s) = ν s at h2
  rw [← h1, h, h2]

/-- **Isometric infinite-boundary embedding**: for any open proper subset `Ω` of a separable Borel
pseudometric space, `1 ≤ p ≤ ∞`, and arbitrary measures `μ, ν` on `Ω`,
`wbEDist Ω p μ ν = W_p(iotaInf μ, iotaInf ν)`. -/
theorem wbEDist_eq_wassersteinEDist_iotaInf [SeparableSpace X] [BorelSpace X]
    (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) {p : ℝ≥0∞} (hp : 1 ≤ p) (μ ν : Measure Ω) :
    wbEDist Ω p μ ν = TauCeti.wassersteinEDist p (iotaInf μ) (iotaInf ν) :=
  le_antisymm (partialToShortcut_lower hΩ hΩc hp μ ν ∞ ∞)
    (le_wbEDist fun _ hγ ↦ partialToShortcut_upper hΩ hΩc p hγ (add_top _) (add_top _))

/-- The `p`-Wasserstein distance from `iotaInf μ` to `∞ • δ_∂` equals `wbEDist Ω p μ 0`. -/
theorem wassersteinEDist_iotaInf_infty_dirac [SeparableSpace X] [BorelSpace X]
    (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (μ : PartialTransportSpace p Ω) :
    TauCeti.wassersteinEDist p (iotaInf μ.toMeasure)
        ((∞ : ℝ≥0∞) • Measure.dirac Metric.ShortcutSpace.boundary) =
      wbEDist Ω p μ.toMeasure 0 := by
  rw [← iotaInf_zero, ← wbEDist_eq_wassersteinEDist_iotaInf hΩ hΩc hp]

/-- Every element of `PartialTransportSpace p Ω` maps under `iotaInf` to a measure at finite
`p`-Wasserstein distance from `∞ • δ_∂`. -/
theorem wassersteinEDist_iotaInf_ne_top [SeparableSpace X] [BorelSpace X]
    (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (μ : PartialTransportSpace p Ω) :
    TauCeti.wassersteinEDist p (iotaInf μ.toMeasure)
        ((∞ : ℝ≥0∞) • Measure.dirac Metric.ShortcutSpace.boundary) ≠ ∞ := by
  rw [wassersteinEDist_iotaInf_infty_dirac hΩ hΩc hp μ]
  exact μ.wbEDist_zero_ne_top

/-- **Finiteness on positive-distance interior bands**: for `1 ≤ p < ∞`, any measure `μ` on an open
subset `Ω` with `wbEDist Ω p μ 0 < ∞` assigns finite measure to `{x ∈ Ω | δ < infDist x Ωᶜ}` for
every `δ > 0`. -/
theorem measure_gt_infDist_lt_top [SeparableSpace X] [BorelSpace X]
    (hΩ : IsOpen Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {μ : Measure Ω} (hμ : wbEDist Ω p μ 0 ≠ ∞) {δ : ℝ} (hδ : 0 < δ) :
    μ {x : Ω | δ < Metric.infDist x.1 Ωᶜ} < ∞ := by
  have hd_X : Measurable fun z : X × X ↦ edist z.1 z.2 := measurable_edist_of_separable
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  obtain ⟨γ, hγ, hγ_lt⟩ := wbEDist_lt_iff.mp hμ.lt_top
  set U_X : Set X := Ω ∩ {x : X | δ < Metric.infDist x Ωᶜ}
  have hU_meas : MeasurableSet U_X :=
    (hΩ.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt Ωᶜ))).measurableSet
  have hpre : Subtype.val ⁻¹' U_X = {x : Ω | δ < Metric.infDist x.1 Ωᶜ} := by ext x; simp [U_X]
  have hμU : μ {x : Ω | δ < Metric.infDist x.1 Ωᶜ} = γ (U_X ×ˢ Ωᶜ) := by
    have h0 : γ (U_X ×ˢ Ω) = 0 := nonpos_iff_eq_zero.mp <| by
      calc
        γ (U_X ×ˢ Ω) ≤ γ (Prod.snd ⁻¹' Ω) := measure_mono fun z hz ↦ hz.2
        _ = γ.snd Ω := (Measure.snd_apply hΩ.measurableSet).symm
        _ = (γ.snd.restrict Ω) Set.univ := (Measure.restrict_apply_univ Ω).symm
        _ = ((0 : Measure Ω).map Subtype.val) Set.univ := by rw [hγ.snd_eq]
        _ = 0 := by simp
    have hunion : (U_X ×ˢ Ω) ∪ (U_X ×ˢ Ωᶜ) = Prod.fst ⁻¹' U_X := by
      ext ⟨x, y⟩; simp [Set.mem_prod]; tauto
    rw [← hpre, ← Measure.map_apply measurable_subtype_coe hU_meas, ← hγ.fst_eq,
      restrict_apply_subset _ hU_meas Set.inter_subset_left, Measure.fst_apply hU_meas, ← hunion,
      measure_union (Set.disjoint_prod.mpr (Or.inr disjoint_compl_right))
        (hU_meas.prod hΩ.measurableSet.compl), h0, zero_add]
  rw [hμU]
  have hint_lt : ∫⁻ z : X × X, edist z.1 z.2 ^ p.toReal ∂γ < ∞ := by
    simpa only [eNorm_eq_self] using (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp_top
      hd_X.aestronglyMeasurable).mp hγ_lt
  have hr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hδ_pow_ne : ENNReal.ofReal δ ^ p.toReal ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hδ) ENNReal.ofReal_ne_top).ne'
  have hle : ENNReal.ofReal δ ^ p.toReal * γ (U_X ×ˢ Ωᶜ) ≤
      ∫⁻ z : X × X, edist z.1 z.2 ^ p.toReal ∂γ := by
    calc
      ENNReal.ofReal δ ^ p.toReal * γ (U_X ×ˢ Ωᶜ)
          = ∫⁻ _ in U_X ×ˢ Ωᶜ, ENNReal.ofReal δ ^ p.toReal ∂γ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ z in U_X ×ˢ Ωᶜ, edist z.1 z.2 ^ p.toReal ∂γ :=
        setLIntegral_mono' (hU_meas.prod hΩ.measurableSet.compl) fun z hz ↦
          ENNReal.rpow_le_rpow (by
            rw [edist_dist]
            exact ENNReal.ofReal_le_ofReal (hz.1.2.le.trans (Metric.infDist_le_dist_of_mem hz.2)))
            hr_pos.le
      _ ≤ ∫⁻ z : X × X, edist z.1 z.2 ^ p.toReal ∂γ := setLIntegral_le_lintegral _ _
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top hδ_pow_ne] at hle
  exact (lt_irrefl ∞) (hint_lt.trans_le' hle)

end InfiniteBoundaryEmbedding

section PartialTransportMetric

private def distBand {X : Type*} [PseudoMetricSpace X] (Ω : Set X) : ℕ → Set X
  | 0 => Ω ∩ {x : X | 1 < Metric.infDist x Ωᶜ}
  | k + 1 => Ω ∩ {x : X | ((k + 2 : ℕ) : ℝ)⁻¹ < Metric.infDist x Ωᶜ ∧
      Metric.infDist x Ωᶜ ≤ ((k + 1 : ℕ) : ℝ)⁻¹}

private lemma distBand_properties {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {Ω : Set X} (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) :
    (∀ k, MeasurableSet (distBand Ω k)) ∧ (∀ k, distBand Ω k ⊆ Ω) ∧
      (Pairwise fun i j ↦ Disjoint (distBand Ω i) (distBand Ω j)) ∧
      (⋃ k, distBand Ω k = Ω) := by
  have hmeas : ∀ k, MeasurableSet (distBand Ω k) := fun k ↦ by
    cases k with
    | zero =>
      exact hΩ.measurableSet.inter
        (isOpen_lt continuous_const (Metric.continuous_infDist_pt Ωᶜ)).measurableSet
    | succ k =>
      exact hΩ.measurableSet.inter
        ((isOpen_lt continuous_const (Metric.continuous_infDist_pt Ωᶜ)).measurableSet.inter
          (isClosed_le (Metric.continuous_infDist_pt Ωᶜ) continuous_const).measurableSet)
  have hsub : ∀ k, distBand Ω k ⊆ Ω := fun k ↦ by cases k <;> exact Set.inter_subset_left
  have hdisj : Pairwise fun i j ↦ Disjoint (distBand Ω i) (distBand Ω j) := by
    have hlt : ∀ {i j : ℕ}, i < j → Disjoint (distBand Ω i) (distBand Ω j) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ m =>
          have h3 : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos m)
          linarith [show (1 : ℝ) < Metric.infDist x Ωᶜ from hxi.2,
            show Metric.infDist x Ωᶜ ≤ ((m + 1 : ℕ) : ℝ)⁻¹ from hxj.2.2]
      | succ m =>
        cases j with
        | zero => omega
        | succ n =>
          have hinv : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ ((m + 2 : ℕ) : ℝ)⁻¹ :=
            inv_anti₀ (by positivity) (by exact_mod_cast (by omega : m + 2 ≤ n + 1))
          linarith [hxi.2.1, hxj.2.2]
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt h
    · exact (hlt h).symm
  have hunion : ⋃ k, distBand Ω k = Ω := by
    refine subset_antisymm (Set.iUnion_subset hsub) fun x hx ↦ ?_
    have hpos : 0 < Metric.infDist x Ωᶜ :=
      (hΩ.isClosed_compl.notMem_iff_infDist_pos hΩc).mp (by simpa using hx)
    by_cases hgt : 1 < Metric.infDist x Ωᶜ
    · exact Set.mem_iUnion.mpr ⟨0, hx, hgt⟩
    · push Not at hgt
      set d : ℝ := Metric.infDist x Ωᶜ
      set n : ℕ := Nat.floor d⁻¹
      have hn_pos : 1 ≤ n := Nat.le_floor (by simpa using (one_le_inv₀ hpos).mpr hgt)
      refine Set.mem_iUnion.mpr ⟨n - 1 + 1, hx, ?_, ?_⟩
      · have hcast : ((n - 1 + 2 : ℕ) : ℝ) = (n : ℝ) + 1 := by
          rw [show n - 1 + 2 = n + 1 by omega]; push_cast; ring
        rw [hcast]
        simpa only [inv_inv] using inv_strictAnti₀ (by positivity) (Nat.lt_floor_add_one d⁻¹)
      · rw [show ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) by rw [show n - 1 + 1 = n by omega]]
        have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn_pos)
        have hle_inv : (n : ℝ) ≤ d⁻¹ := Nat.floor_le (inv_nonneg.mpr hpos.le)
        simpa only [inv_inv] using inv_anti₀ hn_real hle_inv
  exact ⟨hmeas, hsub, hdisj, hunion⟩

private lemma bandGlue_exists {X : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] {Ω : Set X} (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) {μ ν ρ : Measure Ω} (hν : wbEDist Ω p ν 0 ≠ ∞)
    {γ₁ γ₂ : Measure (X × X)} (hγ₁ : IsPartialCoupling Ω γ₁ μ ν)
    (hγ₂ : IsPartialCoupling Ω γ₂ ν ρ) :
    ∃ Γ : Measure (X × X × X),
      Γ.map (Prod.map id Prod.fst) = γ₁.restrict (Set.univ ×ˢ Ω) ∧
        Γ.snd = γ₂.restrict (Ω ×ˢ Set.univ) := by
  have hsbX : StandardBorelSpace X := standardBorel_of_polish
  obtain ⟨hA_meas, hA_sub, hA_disj, hA_union⟩ := distBand_properties hΩ hΩc
  set A := distBand Ω
  let π : ℕ → Measure (X × X) := fun k ↦ γ₁.restrict (Set.univ ×ˢ A k)
  let σ : ℕ → Measure (X × X) := fun k ↦ γ₂.restrict (A k ×ˢ Set.univ)
  have hmid : ∀ k, (π k).snd = (σ k).fst := fun k ↦ by
    ext s hs
    have hpre1 : (Prod.snd : X × X → X) ⁻¹' s ∩ ((Set.univ : Set X) ×ˢ A k) =
        (Prod.snd : X × X → X) ⁻¹' (s ∩ A k) := by ext ⟨x, y⟩; simp
    have hpre2 : (Prod.fst : X × X → X) ⁻¹' s ∩ (A k ×ˢ (Set.univ : Set X)) =
        (Prod.fst : X × X → X) ⁻¹' (s ∩ A k) := by ext ⟨x, y⟩; simp
    rw [Measure.snd_apply hs, Measure.fst_apply hs,
      Measure.restrict_apply' (MeasurableSet.univ.prod (hA_meas k)),
      Measure.restrict_apply' ((hA_meas k).prod MeasurableSet.univ), hpre1, hpre2,
      ← Measure.snd_apply (hs.inter (hA_meas k)), ← Measure.fst_apply (hs.inter (hA_meas k)),
      ← restrict_apply_subset γ₁.snd (hs.inter (hA_meas k))
        (Set.inter_subset_right.trans (hA_sub k)),
      ← restrict_apply_subset γ₂.fst (hs.inter (hA_meas k))
        (Set.inter_subset_right.trans (hA_sub k)), hγ₁.snd_eq, hγ₂.fst_eq]
  have hglue : ∀ k, ∃ Γ : Measure (X × X × X),
      Γ.map (Prod.map id Prod.fst) = π k ∧ Γ.snd = σ k := fun k ↦ by
    have _ : IsFiniteMeasure (σ k) := ⟨by
      have hpre : (Set.univ : Set (X × X)) ∩ (A k ×ˢ (Set.univ : Set X)) =
          (Prod.fst : X × X → X) ⁻¹' A k := by ext ⟨x, y⟩; simp
      rw [Measure.restrict_apply' ((hA_meas k).prod MeasurableSet.univ), hpre,
        ← Measure.fst_apply (hA_meas k), ← restrict_apply_subset γ₂.fst (hA_meas k) (hA_sub k),
        hγ₂.fst_eq, Measure.map_apply measurable_subtype_coe (hA_meas k)]
      cases k with
      | zero =>
        have hsub0 : Subtype.val ⁻¹' A 0 ⊆ {x : Ω | 1 < Metric.infDist x.1 Ωᶜ} := fun _ hx ↦ hx.2
        exact (measure_mono hsub0).trans_lt
          (measure_gt_infDist_lt_top hΩ hp hp_top hν zero_lt_one)
      | succ m =>
        have hsubm : Subtype.val ⁻¹' A (m + 1) ⊆
            {x : Ω | ((m + 2 : ℕ) : ℝ)⁻¹ < Metric.infDist x.1 Ωᶜ} := fun _ hx ↦ hx.2.1
        exact (measure_mono hsubm).trans_lt
          (measure_gt_infDist_lt_top hΩ hp hp_top hν (by positivity))⟩
    exact MeasureTheory.Measure.exists_glue_of_standardBorel_right (π k) (σ k) (hmid k)
  let Γk : ℕ → Measure (X × X × X) := fun k ↦ (hglue k).choose
  refine ⟨Measure.sum Γk, ?_, ?_⟩
  · rw [measure_map_sum Γk (measurable_id.prodMap measurable_fst)]
    ext s hs
    rw [Measure.sum_apply _ hs, Measure.restrict_apply hs]
    simp_rw [show ∀ k, ((Γk k).map (Prod.map id Prod.fst)) s = γ₁ (s ∩ (Set.univ ×ˢ A k)) from
      fun k ↦ by rw [(hglue k).choose_spec.1, Measure.restrict_apply hs]]
    have hdisj : Pairwise fun i j ↦ Disjoint (s ∩ (Set.univ ×ˢ A i)) (s ∩ (Set.univ ×ˢ A j)) :=
      fun i j hij ↦ (Set.disjoint_prod.mpr (Or.inr (hA_disj hij))).mono
        Set.inter_subset_right Set.inter_subset_right
    rw [← measure_iUnion hdisj fun k ↦ hs.inter (MeasurableSet.univ.prod (hA_meas k)),
      ← Set.inter_iUnion, ← Set.prod_iUnion, hA_union]
  · rw [Measure.snd, measure_map_sum Γk measurable_snd]
    ext s hs
    rw [Measure.sum_apply _ hs, Measure.restrict_apply hs]
    simp_rw [show ∀ k, ((Γk k).map Prod.snd) s = γ₂ (s ∩ (A k ×ˢ Set.univ)) from
      fun k ↦ by rw [← Measure.snd, (hglue k).choose_spec.2, Measure.restrict_apply hs]]
    have hdisj : Pairwise fun i j ↦ Disjoint (s ∩ (A i ×ˢ Set.univ)) (s ∩ (A j ×ˢ Set.univ)) :=
      fun i j hij ↦ (Set.disjoint_prod.mpr (Or.inl (hA_disj hij))).mono
        Set.inter_subset_right Set.inter_subset_right
    rw [← measure_iUnion hdisj fun k ↦ hs.inter ((hA_meas k).prod MeasurableSet.univ),
      ← Set.inter_iUnion, ← Set.iUnion_prod_const, hA_union]

/-- **Triangle inequality for `wbEDist`**: on an open proper subset `Ω` of a complete separable
Borel metric space and `1 ≤ p < ∞`, `wbEDist Ω p μ ρ ≤ wbEDist Ω p μ ν + wbEDist Ω p ν ρ`
whenever the intermediate measure `ν` has finite `wbEDist` to `0`. -/
theorem wbEDist_triangle {X : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] {Ω : Set X} (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) {μ ν ρ : Measure Ω}
    (hν : wbEDist Ω p ν 0 ≠ ∞) :
    wbEDist Ω p μ ρ ≤ wbEDist Ω p μ ν + wbEDist Ω p ν ρ := by
  refine ENNReal.le_iInf₂_add_iInf₂ fun γ₁ hγ₁ γ₂ hγ₂ ↦ ?_
  obtain ⟨Γ, hΓ_fst, hΓ_snd⟩ := bandGlue_exists hΩ hΩc hp hp_top hν hγ₁ hγ₂
  let fL : X × X → X × X × X := fun w ↦ (w.1, w.2, w.2)
  let fR : X × X → X × X × X := fun w ↦ (w.1, w.1, w.2)
  have hfL : Measurable fL := measurable_fst.prodMk (measurable_snd.prodMk measurable_snd)
  have hfR : Measurable fR := measurable_fst.prodMk (measurable_fst.prodMk measurable_snd)
  let Γt : Measure (X × X × X) :=
    Γ + (γ₁.restrict (Ω ×ˢ Ωᶜ)).map fL + (γ₂.restrict (Ωᶜ ×ˢ Ω)).map fR
  have hΓt_12 : Γt.map (Prod.map id Prod.fst) =
      γ₁.restrict (Set.univ ×ˢ Ω) + γ₁.restrict (Ω ×ˢ Ωᶜ) +
        (γ₂.restrict (Ωᶜ ×ˢ Ω)).map (fun w : X × X ↦ (w.1, w.1)) := by
    have hm12 : Measurable (Prod.map (id : X → X) (Prod.fst : X × X → X)) :=
      measurable_id.prodMap measurable_fst
    rw [Measure.map_add _ _ hm12, Measure.map_add _ _ hm12, hΓ_fst,
      Measure.map_map hm12 hfL, Measure.map_map hm12 hfR]
    change _ + (γ₁.restrict (Ω ×ˢ Ωᶜ)).map id + _ = _
    rw [Measure.map_id]; rfl
  have hΓt_23 : Γt.snd =
      γ₂.restrict (Ω ×ˢ Set.univ) + γ₂.restrict (Ωᶜ ×ˢ Ω) +
        (γ₁.restrict (Ω ×ˢ Ωᶜ)).map (fun w : X × X ↦ (w.2, w.2)) := by
    rw [Measure.snd_add, Measure.snd_add, hΓ_snd, Measure.snd, Measure.snd,
      Measure.map_map measurable_snd hfL, Measure.map_map measurable_snd hfR]
    change _ + _ + (γ₂.restrict (Ωᶜ ×ˢ Ω)).map id = _
    rw [Measure.map_id]; exact add_right_comm _ _ _
  have hγ_coup : IsPartialCoupling Ω (Γt.map (Prod.map id Prod.snd)) μ ρ := by
    constructor
    · ext s hs
      have hsΩ : MeasurableSet (s ∩ Ω) := hs.inter hΩ.measurableSet
      have hfst_eq : (Γt.map (Prod.map id Prod.snd)).fst =
          (Γt.map (Prod.map id Prod.fst)).fst := by
        rw [Measure.fst, Measure.map_map measurable_fst (measurable_id.prodMap measurable_snd),
          Measure.fst, Measure.map_map measurable_fst (measurable_id.prodMap measurable_fst)]
        rfl
      rw [Measure.restrict_apply hs, hfst_eq, hΓt_12,
        Measure.fst_add, Measure.fst_add, add_apply, add_apply]
      have h3 : ((γ₂.restrict (Ωᶜ ×ˢ Ω)).map (fun w : X × X ↦ (w.1, w.1))).fst (s ∩ Ω) = 0 := by
        rw [Measure.fst_apply hsΩ,
          Measure.map_apply (measurable_fst.prodMk measurable_fst) (measurable_fst hsΩ),
          Measure.restrict_apply' (hΩ.measurableSet.compl.prod hΩ.measurableSet),
          show (fun w : X × X ↦ (w.1, w.1)) ⁻¹' (Prod.fst ⁻¹' (s ∩ Ω)) ∩ (Ωᶜ ×ˢ Ω) = ∅ by
            ext ⟨x, y⟩; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod,
              Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
            rintro ⟨⟨-, hx⟩, hxc, -⟩; exact hxc hx,
          measure_empty]
      rw [h3, add_zero, Measure.fst_apply hsΩ, Measure.fst_apply hsΩ,
        Measure.restrict_apply' (MeasurableSet.univ.prod hΩ.measurableSet),
        Measure.restrict_apply' (hΩ.measurableSet.prod hΩ.measurableSet.compl),
        show Prod.fst ⁻¹' (s ∩ Ω) ∩ (Set.univ ×ˢ Ω) = (s ∩ Ω) ×ˢ Ω by ext ⟨x, y⟩; simp,
        show Prod.fst ⁻¹' (s ∩ Ω) ∩ (Ω ×ˢ Ωᶜ) = (s ∩ Ω) ×ˢ Ωᶜ by ext ⟨x, y⟩; simp; tauto,
        ← measure_union (Set.disjoint_prod.mpr (Or.inr disjoint_compl_right))
          (hsΩ.prod hΩ.measurableSet.compl),
        show ((s ∩ Ω) ×ˢ Ω) ∪ ((s ∩ Ω) ×ˢ Ωᶜ) = Prod.fst ⁻¹' (s ∩ Ω) by
          ext ⟨x, y⟩; simp; tauto,
        ← Measure.fst_apply hsΩ, ← Measure.restrict_apply hs, hγ₁.fst_eq]
    · ext s hs
      have hsΩ : MeasurableSet (s ∩ Ω) := hs.inter hΩ.measurableSet
      have hsnd_eq : (Γt.map (Prod.map id Prod.snd)).snd = Γt.snd.snd := by
        rw [Measure.snd, Measure.map_map measurable_snd (measurable_id.prodMap measurable_snd),
          Measure.snd, Measure.snd, Measure.map_map measurable_snd measurable_snd]
        rfl
      rw [Measure.restrict_apply hs, hsnd_eq, hΓt_23,
        Measure.snd_add, Measure.snd_add, add_apply, add_apply]
      have h3 : ((γ₁.restrict (Ω ×ˢ Ωᶜ)).map (fun w : X × X ↦ (w.2, w.2))).snd (s ∩ Ω) = 0 := by
        rw [Measure.snd_apply hsΩ,
          Measure.map_apply (measurable_snd.prodMk measurable_snd) (measurable_snd hsΩ),
          Measure.restrict_apply' (hΩ.measurableSet.prod hΩ.measurableSet.compl),
          show (fun w : X × X ↦ (w.2, w.2)) ⁻¹' (Prod.snd ⁻¹' (s ∩ Ω)) ∩ (Ω ×ˢ Ωᶜ) = ∅ by
            ext ⟨x, y⟩; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod,
              Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
            rintro ⟨⟨-, hy⟩, -, hyc⟩; exact hyc hy,
          measure_empty]
      rw [h3, add_zero, Measure.snd_apply hsΩ, Measure.snd_apply hsΩ,
        Measure.restrict_apply' (hΩ.measurableSet.prod MeasurableSet.univ),
        Measure.restrict_apply' (hΩ.measurableSet.compl.prod hΩ.measurableSet),
        show Prod.snd ⁻¹' (s ∩ Ω) ∩ (Ω ×ˢ Set.univ) = Ω ×ˢ (s ∩ Ω) by ext ⟨x, y⟩; simp; tauto,
        show Prod.snd ⁻¹' (s ∩ Ω) ∩ (Ωᶜ ×ˢ Ω) = Ωᶜ ×ˢ (s ∩ Ω) by ext ⟨x, y⟩; simp; tauto,
        ← measure_union (Set.disjoint_prod.mpr (Or.inl disjoint_compl_right))
          (hΩ.measurableSet.compl.prod hsΩ),
        show (Ω ×ˢ (s ∩ Ω)) ∪ (Ωᶜ ×ˢ (s ∩ Ω)) = Prod.snd ⁻¹' (s ∩ Ω) by
          ext ⟨x, y⟩; simp; tauto,
        ← Measure.snd_apply hsΩ, ← Measure.restrict_apply hs, hγ₂.snd_eq]
  have hd_X : Measurable fun z : X × X ↦ edist z.1 z.2 := measurable_edist_of_separable
  have hf13 : Measurable fun w : X × X × X ↦ edist w.1 w.2.2 :=
    hd_X.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have htri_eLp :
      eLpNorm (fun z : X × X ↦ edist z.1 z.2) p (Γt.map (Prod.map id Prod.snd)) ≤
        eLpNorm (fun z : X × X ↦ edist z.1 z.2) p (Γt.map (Prod.map id Prod.fst)) +
          eLpNorm (fun z : X × X ↦ edist z.1 z.2) p Γt.snd := by
    rw [eLpNorm_map_measure hd_X.aestronglyMeasurable
        (measurable_id.prodMap measurable_snd).aemeasurable,
      eLpNorm_map_measure hd_X.aestronglyMeasurable
        (measurable_id.prodMap measurable_fst).aemeasurable,
      Measure.snd, eLpNorm_map_measure hd_X.aestronglyMeasurable measurable_snd.aemeasurable]
    refine (eLpNorm_mono_eNorm_ae hf13.aestronglyMeasurable (.of_forall fun w ↦ ?_)).trans
      (eLpNorm_add_le hp)
    simp only [eNorm_eq_self, Pi.add_apply, Function.comp_apply]
    exact edist_triangle w.1 w.2.1 w.2.2
  refine (wbEDist_le hγ_coup p).trans (htri_eLp.trans (add_le_add ?_ ?_))
  · rw [hΓt_12, eLpNorm_add_diag_map_eq p _ _ measurable_fst,
      ← Measure.restrict_union (Set.disjoint_prod.mpr (Or.inr disjoint_compl_right))
        (hΩ.measurableSet.prod hΩ.measurableSet.compl)]
    exact eLpNorm_restrict_le _ _ _ _
  · rw [hΓt_23, eLpNorm_add_diag_map_eq p _ _ measurable_snd,
      ← Measure.restrict_union (Set.disjoint_prod.mpr (Or.inl disjoint_compl_right))
        (hΩ.measurableSet.compl.prod hΩ.measurableSet)]
    exact eLpNorm_restrict_le _ _ _ _

private lemma map_subtype_le_of_wbEDist_eq_zero {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] {Ω : Set X} (hΩ : IsOpen Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) {μ₁ ν₁ : Measure Ω}
    (hν₁ : wbEDist Ω p ν₁ 0 ≠ ∞) (h0₁ : wbEDist Ω p μ₁ ν₁ = 0)
    {δ : ℝ} (hδ : 0 < δ) {F : Set X} (hF : IsClosed F)
    (hF_sub : F ⊆ {x : X | δ ≤ Metric.infDist x Ωᶜ}) :
    (μ₁.map Subtype.val) F ≤ (ν₁.map Subtype.val) F := by
  have hd_X : Measurable fun z : X × X ↦ edist z.1 z.2 := measurable_edist_of_separable
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set q : ℝ := p.toReal
  have hq_pos : 0 < q := ENNReal.toReal_pos hp0 hp_top
  have hF_Ω : F ⊆ Ω := fun _ hx ↦ mem_of_infDist_compl_pos (hδ.trans_le (hF_sub hx))
  have hthick_sub : ∀ r : ℝ, 0 < r → r < δ / 2 →
      Metric.thickening r F ⊆ {x : X | δ / 2 < Metric.infDist x Ωᶜ} := fun r _ hr y hy ↦ by
    obtain ⟨x, hxF, hyx⟩ := Metric.mem_thickening_iff.mp hy
    rw [dist_comm] at hyx
    change δ / 2 < Metric.infDist y Ωᶜ
    linarith [Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := Ωᶜ),
      show δ ≤ Metric.infDist x Ωᶜ from hF_sub hxF]
  have hthick_Ω : ∀ r : ℝ, 0 < r → r < δ / 2 → Metric.thickening r F ⊆ Ω :=
    fun r hr hrl _ hy ↦ mem_of_infDist_compl_pos ((half_pos hδ).trans (hthick_sub r hr hrl hy))
  have hstep_r : ∀ r : ℝ, 0 < r → r < δ / 2 →
      (μ₁.map Subtype.val) F ≤ (ν₁.map Subtype.val) (Metric.thickening r F) := by
    intro r hr hrl
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hr_pow_ne0 : ENNReal.ofReal r ^ q ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hr) ENNReal.ofReal_ne_top).ne'
    have hr_pow_ne_top : ENNReal.ofReal r ^ q ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg hq_pos.le ENNReal.ofReal_ne_top
    set η : ℝ≥0∞ := ENNReal.ofReal r * (ε : ℝ≥0∞) ^ (1 / q)
    have hη_pos : 0 < η := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hr).ne'
      (ENNReal.rpow_pos (ENNReal.coe_pos.mpr hε) ENNReal.coe_ne_top).ne'
    obtain ⟨γ, hγ, hγ_lt⟩ := wbEDist_lt_iff.mp (h0₁.symm ▸ hη_pos)
    let T : Set (X × X) := {z : X × X | ENNReal.ofReal r ≤ edist z.1 z.2}
    have hT_meas : MeasurableSet T := measurableSet_le measurable_const hd_X
    have hcov : Prod.fst ⁻¹' F ⊆ Prod.snd ⁻¹' (Metric.thickening r F) ∪ T := by
      rintro ⟨x, y⟩ hxF
      by_cases hy : y ∈ Metric.thickening r F
      · exact Or.inl hy
      · right
        change ENNReal.ofReal r ≤ edist x y
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal (le_of_not_gt fun hlt ↦
          hy (Metric.mem_thickening_iff.mpr ⟨x, hxF, dist_comm x y ▸ hlt⟩))
    have hcheb : γ T ≤ (ε : ℝ≥0∞) := by
      refine (ENNReal.mul_le_mul_iff_right hr_pow_ne0 hr_pow_ne_top).mp ?_
      calc
        ENNReal.ofReal r ^ q * γ T
            = ∫⁻ _ in T, ENNReal.ofReal r ^ q ∂γ := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ z in T, edist z.1 z.2 ^ q ∂γ :=
          setLIntegral_mono' hT_meas fun _ hz ↦ ENNReal.rpow_le_rpow hz hq_pos.le
        _ ≤ ∫⁻ z : X × X, edist z.1 z.2 ^ q ∂γ := setLIntegral_le_lintegral _ _
        _ = eLpNorm (fun z : X × X ↦ edist z.1 z.2) p γ ^ q := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hd_X.aestronglyMeasurable,
            ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
          simp only [eNorm_eq_self, q]
        _ ≤ η ^ q := ENNReal.rpow_le_rpow hγ_lt.le hq_pos.le
        _ = ENNReal.ofReal r ^ q * (ε : ℝ≥0∞) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
    calc
      (μ₁.map Subtype.val) F = (γ.fst.restrict Ω) F := by rw [hγ.fst_eq]
      _ = γ (Prod.fst ⁻¹' F) := by
        rw [restrict_apply_subset _ hF.measurableSet hF_Ω, Measure.fst_apply hF.measurableSet]
      _ ≤ γ (Prod.snd ⁻¹' (Metric.thickening r F) ∪ T) := measure_mono hcov
      _ ≤ γ (Prod.snd ⁻¹' (Metric.thickening r F)) + γ T := measure_union_le _ _
      _ = (ν₁.map Subtype.val) (Metric.thickening r F) + γ T := by
        rw [← Measure.snd_apply Metric.isOpen_thickening.measurableSet,
          ← restrict_apply_subset γ.snd Metric.isOpen_thickening.measurableSet
            (hthick_Ω r hr hrl), hγ.snd_eq]
      _ ≤ (ν₁.map Subtype.val) (Metric.thickening r F) + (ε : ℝ≥0∞) := add_le_add_right hcheb _
  let rseq : ℕ → ℝ := fun k ↦ δ / (2 * ((k + 2 : ℕ) : ℝ))
  have hr_pos : ∀ k, 0 < rseq k := fun _ ↦ by positivity
  have hr_lt : ∀ k, rseq k < δ / 2 := fun k ↦
    div_lt_div_of_pos_left hδ zero_lt_two
      (by linarith [show (1 : ℝ) < ((k + 2 : ℕ) : ℝ) by exact_mod_cast (by omega : 1 < k + 2)])
  let S : ℕ → Set X := fun k ↦ Metric.thickening (rseq k) F
  have hS_anti : Antitone S := fun _ _ hij ↦ Metric.thickening_mono
    (div_le_div_of_nonneg_left hδ.le (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right hij 2) zero_le_two)) _
  have hS_inter : ⋂ k, S k = F := by
    refine subset_antisymm ?_
      (Set.subset_iInter fun k ↦ Metric.self_subset_thickening (hr_pos k) F)
    intro y hy
    rw [← hF.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (δ / (2 * ε))
    have hrk : rseq k < ε := by
      have hlt : δ / (2 * ε) < ((k + 2 : ℕ) : ℝ) :=
        hk.trans (by exact_mod_cast (by omega : k < k + 2))
      rw [div_lt_iff₀ (by positivity)] at hlt
      exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
    obtain ⟨x, hxF, hyx⟩ := Metric.mem_thickening_iff.mp (Set.mem_iInter.mp hy k)
    exact ⟨x, hxF, hyx.trans hrk⟩
  have hS0_ne : (ν₁.map Subtype.val) (S 0) ≠ ∞ := by
    rw [Measure.map_apply measurable_subtype_coe Metric.isOpen_thickening.measurableSet]
    exact ((measure_mono (s := Subtype.val ⁻¹' S 0) fun _ hx ↦
      hthick_sub (rseq 0) (hr_pos 0) (hr_lt 0) hx).trans_lt
      (measure_gt_infDist_lt_top hΩ hp hp_top hν₁ (half_pos hδ))).ne
  have htend : Tendsto (fun k ↦ (ν₁.map Subtype.val) (S k)) atTop (𝓝 ((ν₁.map Subtype.val) F)) :=
    hS_inter ▸ tendsto_measure_iInter_atTop (fun _ ↦ Metric.isOpen_thickening.nullMeasurableSet)
      hS_anti ⟨0, hS0_ne⟩
  exact ge_of_tendsto' htend fun k ↦ hstep_r (rseq k) (hr_pos k) (hr_lt k)

/-- **Definiteness of `wbEDist`**: for `1 ≤ p < ∞` on an open proper subset `Ω` of a separable
Borel metric space, two measures in $\mathcal{M}b_p(\Omega)$ with `wbEDist Ω p μ ν = 0` are equal.
-/
theorem eq_of_wbEDist_eq_zero {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] {Ω : Set X} (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) {μ ν : Measure Ω}
    (hμ : wbEDist Ω p μ 0 ≠ ∞) (hν : wbEDist Ω p ν 0 ≠ ∞)
    (h0 : wbEDist Ω p μ ν = 0) : μ = ν := by
  have hd_X : Measurable fun z : X × X ↦ edist z.1 z.2 := measurable_edist_of_separable
  let B : ℕ → Set X := fun k ↦ {x : X | ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Metric.infDist x Ωᶜ}
  have hB_closed : ∀ k, IsClosed (B k) := fun k ↦
    isClosed_le continuous_const (Metric.continuous_infDist_pt Ωᶜ)
  have hB_sub : ∀ k, B k ⊆ Ω := fun k _ hx ↦
    mem_of_infDist_compl_pos ((by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹).trans_le hx)
  have hB_mono : Monotone B := fun i j hij _ hx ↦
    (inv_anti₀ (by positivity : (0 : ℝ) < ((i + 1 : ℕ) : ℝ))
      (by exact_mod_cast Nat.add_le_add_right hij 1)).trans hx
  have hB_union : ⋃ k, B k = Ω := by
    refine subset_antisymm (Set.iUnion_subset hB_sub) fun x hx ↦ ?_
    have hpos : 0 < Metric.infDist x Ωᶜ :=
      (hΩ.isClosed_compl.notMem_iff_infDist_pos hΩc).mp (by simpa using hx)
    obtain ⟨k, hk⟩ := exists_nat_gt (Metric.infDist x Ωᶜ)⁻¹
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    change ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Metric.infDist x Ωᶜ
    simpa only [inv_inv] using inv_anti₀ (by positivity)
      (hk.trans (by exact_mod_cast Nat.lt_succ_self k)).le
  have hrestrict_eq : ∀ k,
      (μ.map Subtype.val).restrict (B k) = (ν.map Subtype.val).restrict (B k) := fun k ↦ by
    have _ : IsFiniteMeasure ((μ.map Subtype.val).restrict (B k)) := ⟨by
      rw [Measure.restrict_apply_univ,
        Measure.map_apply measurable_subtype_coe (hB_closed k).measurableSet]
      refine (measure_mono fun x hx ↦ ?_).trans_lt
        (measure_gt_infDist_lt_top hΩ hp hp_top hμ
          (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ / 2))
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ := by positivity
      change ((k + 1 : ℕ) : ℝ)⁻¹ / 2 < Metric.infDist x.1 Ωᶜ
      linarith [show ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Metric.infDist x.1 Ωᶜ from hx]⟩
    refine measure_eq_of_eq_on_isClosed fun F hF ↦ ?_
    rw [Measure.restrict_apply hF.measurableSet, Measure.restrict_apply hF.measurableSet]
    exact le_antisymm
      (map_subtype_le_of_wbEDist_eq_zero hΩ hp hp_top hν h0 (by positivity)
        (hF.inter (hB_closed k)) Set.inter_subset_right)
      (map_subtype_le_of_wbEDist_eq_zero hΩ hp hp_top hμ ((wbEDist_comm hd_X p μ ν).symm.trans h0)
        (by positivity) (hF.inter (hB_closed k)) Set.inter_subset_right)
  ext s hs
  let S : Set X := Subtype.val '' s
  have hS_meas : MeasurableSet S :=
    (MeasurableEmbedding.subtype_coe hΩ.measurableSet).measurableSet_image.mpr hs
  have hS_union : ⋃ k, (S ∩ B k) = S := by
    rw [← Set.inter_iUnion, hB_union, Set.inter_eq_left.mpr (by rintro x ⟨y, -, rfl⟩; exact y.2)]
  have htend : ∀ ρ : Measure Ω,
      Tendsto (fun k ↦ (ρ.map Subtype.val) (S ∩ B k)) atTop (𝓝 ((ρ.map Subtype.val) S)) :=
    fun ρ ↦ by
      have ht := tendsto_measure_iUnion_atTop (μ := ρ.map Subtype.val)
        (fun _ _ hij ↦ Set.inter_subset_inter_right S (hB_mono hij))
      rwa [hS_union] at ht
  have hterm_eq : (fun k ↦ (μ.map Subtype.val) (S ∩ B k)) =
      fun k ↦ (ν.map Subtype.val) (S ∩ B k) := funext fun k ↦ by
    rw [← Measure.restrict_apply hS_meas, hrestrict_eq k, Measure.restrict_apply hS_meas]
  have hmap_eq : (μ.map Subtype.val) S = (ν.map Subtype.val) S :=
    tendsto_nhds_unique (hterm_eq ▸ htend μ) (htend ν)
  simpa only [S, Measure.map_apply measurable_subtype_coe hS_meas,
    Subtype.val_injective.preimage_image] using hmap_eq

section PartialTransportSpaceInstances

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
  [MeasurableSpace X] [BorelSpace X] {Ω : Set X} {p : ℝ≥0∞}
  [hΩ : Fact (IsOpen Ω)] [hΩc : Fact Ωᶜ.Nonempty] [hp : Fact (1 ≤ p)] [hp_top : Fact (p ≠ ∞)]

/-- Canonical `PseudoMetricSpace` structure on `PartialTransportSpace p Ω` for `1 ≤ p < ∞`,
induced by `wbEDist Ω p`. -/
noncomputable instance PartialTransportSpace.instPseudoMetricSpace :
    PseudoMetricSpace (PartialTransportSpace p Ω) := by
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have hd_X : Measurable fun z : X × X ↦ edist z.1 z.2 := measurable_edist
  let pe : PseudoEMetricSpace (PartialTransportSpace p Ω) :=
    PseudoEMetricSpace.ofEDist (fun μ ν ↦ wbEDist Ω p μ.toMeasure ν.toMeasure)
      (fun μ ↦ wbEDist_self_of_measurable_edist hd_X p μ.toMeasure)
      (fun μ ν ↦ wbEDist_comm hd_X p μ.toMeasure ν.toMeasure)
      (fun μ ν ρ ↦ wbEDist_triangle hΩ.out hΩc.out hp.out hp_top.out ν.wbEDist_zero_ne_top)
  exact @PseudoEMetricSpace.toPseudoMetricSpace _ pe fun μ ν ↦
    wbEDist_ne_top_of_wbEDist_zero_ne_top hd_X hp.out μ.wbEDist_zero_ne_top ν.wbEDist_zero_ne_top

/-- The extended distance on `PartialTransportSpace p Ω` is `wbEDist Ω p`. -/
@[simp]
theorem PartialTransportSpace.edist_def (μ ν : PartialTransportSpace p Ω) :
    edist μ ν = wbEDist Ω p μ.toMeasure ν.toMeasure :=
  rfl

/-- The real distance on `PartialTransportSpace p Ω` is `(wbEDist Ω p _ _).toReal`. -/
@[simp]
theorem PartialTransportSpace.dist_def (μ ν : PartialTransportSpace p Ω) :
    dist μ ν = (wbEDist Ω p μ.toMeasure ν.toMeasure).toReal :=
  rfl

/-- Canonical `MetricSpace` structure on `PartialTransportSpace p Ω` for `1 ≤ p < ∞`, induced by
`wbEDist Ω p`. -/
noncomputable instance PartialTransportSpace.instMetricSpace :
    MetricSpace (PartialTransportSpace p Ω) where
  toPseudoMetricSpace := PartialTransportSpace.instPseudoMetricSpace
  eq_of_dist_eq_zero {μ ν} h := by
    have h0 : wbEDist Ω p μ.toMeasure ν.toMeasure = 0 := by
      rw [← PartialTransportSpace.edist_def, edist_dist, h, ENNReal.ofReal_zero]
    exact PartialTransportSpace.ext
      (eq_of_wbEDist_eq_zero hΩ.out hΩc.out hp.out hp_top.out
        μ.wbEDist_zero_ne_top ν.wbEDist_zero_ne_top h0)

/-- The canonical inclusion `PartialTransportUnitBall.toPartialTransportSpace` is an isometry. -/
theorem PartialTransportUnitBall.isometry_toPartialTransportSpace :
    Isometry (PartialTransportUnitBall.toPartialTransportSpace (X := X) (p := p) (Ω := Ω)) :=
  fun _ _ ↦ rfl

end PartialTransportSpaceInstances

end PartialTransportMetric

/-! ### 4. Counterexample to Metricity of `Wb_∞` on Unbounded-Mass Borel Measures -/

section PInftyErratum

private lemma eLpNorm_infty_sum_dirac_le {α : Type*} [MeasurableSpace α]
    {x : ℕ → α} {f : α → ℝ≥0∞} (hf_meas : Measurable f) {C : ℝ≥0∞} (hf : ∀ k, f (x k) ≤ C) :
    eLpNorm f ∞ (Measure.sum fun k : ℕ ↦ Measure.dirac (x k)) ≤ C := by
  rw [eLpNorm_exponent_top hf_meas.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm]
  refine essSup_le_of_ae_le C (Measure.ae_sum_iff.mpr fun k ↦ ?_)
  have hm : MeasurableSet {z : α | ‖f z‖ₑ ≤ C} :=
    measurableSet_le hf_meas.eNorm measurable_const
  rw [ae_dirac_iff hm]
  simpa using hf k

private lemma measure_sum_dirac_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (x : ℕ → α) {f : α → β} (hf : Measurable f) :
    (Measure.sum fun k : ℕ ↦ Measure.dirac (x k)).map f =
      Measure.sum fun k : ℕ ↦ Measure.dirac (f (x k)) := by
  rw [measure_map_sum _ hf]
  refine congrArg Measure.sum (funext fun k ↦ ?_)
  exact Measure.map_dirac' hf (x k)

private lemma ennreal_tsum_eq_sum_range_add_tsum_nat_add (n : ℕ) (f : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, f k) = (∑ k ∈ Finset.range n, f k) + ∑' j : ℕ, f (n + j) := by
  rw [← sum_add_tsum_compl (Finset.range n) f]
  congr 1
  let e : ℕ ≃ ↑((Finset.range n : Set ℕ)ᶜ) :=
    ⟨fun j ↦ ⟨n + j, by simp⟩, fun j ↦ j.1 - n,
      fun j ↦ by simp,
      fun ⟨v, hv⟩ ↦ Subtype.ext (by
        have hlt : ¬ v < n := by simpa using hv
        change n + (v - n) = v
        omega)⟩
  exact (Equiv.tsum_eq e (fun i : ↑((Finset.range n : Set ℕ)ᶜ) ↦ f i.1)).symm

/-- **Erratum counterexample for the $p = \infty$ remark in Definition `\label{FG-wass}`**:
contrary to the claim in `shortcut-almgren.tex:251`, $Wb_\infty$ fails definiteness on
$\mathcal{M}b_\infty(\Omega)$ for $\Omega = (0, 3) \subset \mathbb{R}$. Specifically, the
Borel measures $\mu_1 = \sum_{k=0}^{\infty} \delta_{1 + 1/(k+1)}$ and
$\mu_2 = \delta_1 + \mu_1$ on $\Omega$ both have $Wb_\infty(\mu_i, 0) \le 2 < \infty$ (hence
belong to `PartialTransportSpace ∞ Ω`), satisfy $\mu_1 \ne \mu_2$ (evaluating on $\{1\}$), and
yet satisfy `wbEDist Ω ∞ μ₁.toMeasure μ₂.toMeasure = 0` via Hilbert's-hotel shifts sending
$1 + 1/(N+1) \mapsto 1$ and $1 + 1/(k+1) \mapsto 1 + 1/k$ for $k > N$. -/
theorem erratum_FG_wass_infty_non_metric :
    let Ω : Set ℝ := Set.Ioo 0 3
    IsOpen Ω ∧ Ωᶜ.Nonempty ∧
      ∃ μ₁ μ₂ : PartialTransportSpace ∞ Ω,
        μ₁ ≠ μ₂ ∧ wbEDist Ω ∞ μ₁.toMeasure μ₂.toMeasure = 0 := by
  let Ω : Set ℝ := Set.Ioo 0 3
  have hΩ : IsOpen Ω := isOpen_Ioo
  have hΩc : Ωᶜ.Nonempty := ⟨0, by simp [Ω]⟩
  let a_val : ℕ → ℝ := fun k ↦ 1 + ((k + 1 : ℕ) : ℝ)⁻¹
  have ha_mem : ∀ k : ℕ, a_val k ∈ Ω := fun k ↦ by
    have hk_ge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hinv_pos : 0 < ((k + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by positivity)
    have hinv_le : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk_ge
    exact ⟨by linarith, by linarith⟩
  let a : ℕ → Ω := fun k ↦ ⟨a_val k, ha_mem k⟩
  let x₀ : Ω := ⟨1, by norm_num [Ω]⟩
  let m₁ : Measure Ω := Measure.sum fun k : ℕ ↦ Measure.dirac (a k)
  let m₂ : Measure Ω := Measure.dirac x₀ + m₁
  have hd_X : Measurable fun z : ℝ × ℝ ↦ edist z.1 z.2 := measurable_edist_of_separable
  have hm₁_fin : wbEDist Ω ∞ m₁ 0 ≠ ∞ := by
    let f : Ω → ℝ × ℝ := fun z ↦ (z.1, (0 : ℝ))
    have hf : Measurable f := measurable_subtype_coe.prodMk measurable_const
    let γ : Measure (ℝ × ℝ) := m₁.map f
    have hγ : IsPartialCoupling Ω γ m₁ 0 := by
      constructor
      · have hfst : γ.fst = m₁.map Subtype.val := by
          rw [Measure.fst, Measure.map_map measurable_fst hf]; rfl
        rw [hfst]; ext s hs
        rw [Measure.restrict_apply hs,
          Measure.map_apply measurable_subtype_coe (hs.inter hΩ.measurableSet),
          Measure.map_apply measurable_subtype_coe hs]
        congr 1; ext z; simp
      · have hsnd : γ.snd = m₁ Set.univ • Measure.dirac (0 : ℝ) := by
          rw [Measure.snd, Measure.map_map measurable_snd hf]
          exact Measure.map_const m₁ (0 : ℝ)
        rw [hsnd]; ext s hs
        have h0not : (0 : ℝ) ∉ s ∩ Ω := fun h ↦ by linarith [h.2.1]
        rw [Measure.restrict_apply hs, smul_apply,
          Measure.dirac_apply' (0 : ℝ) (hs.inter hΩ.measurableSet),
          Set.indicator_of_notMem h0not, smul_eq_mul, mul_zero,
          Measure.map_zero, FunLike.coe_zero, Pi.zero_apply]
    have hle : eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) ∞ γ ≤ 2 := by
      rw [show γ = Measure.sum fun k : ℕ ↦ Measure.dirac (f (a k)) from
        measure_sum_dirac_map a hf]
      refine eLpNorm_infty_sum_dirac_le hd_X fun k ↦ ?_
      change edist (a_val k) (0 : ℝ) ≤ 2
      rw [edist_dist, Real.dist_eq, sub_zero]
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by positivity)
      have hle1 : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos k)
      have habs : |1 + ((k + 1 : ℕ) : ℝ)⁻¹| ≤ 2 := by
        rw [abs_of_pos (by linarith)]
        linarith
      exact (ENNReal.ofReal_le_ofReal habs).trans_eq (ENNReal.ofReal_ofNat 2)
    exact ne_top_of_le_ne_top (by norm_num) ((wbEDist_le hγ ∞).trans hle)
  have hm₂_fin : wbEDist Ω ∞ m₂ 0 ≠ ∞ := by
    let f : Ω → ℝ × ℝ := fun z ↦ (z.1, (0 : ℝ))
    have hf : Measurable f := measurable_subtype_coe.prodMk measurable_const
    let g : ℕ → ℝ × ℝ
      | 0 => (1, 0)
      | k + 1 => f (a k)
    let γ : Measure (ℝ × ℝ) := m₂.map f
    have hγ : IsPartialCoupling Ω γ m₂ 0 := by
      constructor
      · have hfst : γ.fst = m₂.map Subtype.val := by
          rw [Measure.fst, Measure.map_map measurable_fst hf]; rfl
        rw [hfst]; ext s hs
        rw [Measure.restrict_apply hs,
          Measure.map_apply measurable_subtype_coe (hs.inter hΩ.measurableSet),
          Measure.map_apply measurable_subtype_coe hs]
        congr 1; ext z; simp
      · have hsnd : γ.snd = m₂ Set.univ • Measure.dirac (0 : ℝ) := by
          rw [Measure.snd, Measure.map_map measurable_snd hf]
          exact Measure.map_const m₂ (0 : ℝ)
        rw [hsnd]; ext s hs
        have h0not : (0 : ℝ) ∉ s ∩ Ω := fun h ↦ by linarith [h.2.1]
        rw [Measure.restrict_apply hs, smul_apply,
          Measure.dirac_apply' (0 : ℝ) (hs.inter hΩ.measurableSet),
          Set.indicator_of_notMem h0not, smul_eq_mul, mul_zero,
          Measure.map_zero, FunLike.coe_zero, Pi.zero_apply]
    have hγ_sum : γ = Measure.sum fun k : ℕ ↦ Measure.dirac (g k) := by
      rw [show γ = m₂.map f from rfl, show m₂ = Measure.dirac x₀ + m₁ from rfl,
        Measure.map_add _ _ hf, Measure.map_dirac' hf x₀,
        measure_sum_dirac_map a hf]
      ext s hs
      rw [add_apply, Measure.sum_apply _ hs, Measure.sum_apply _ hs]
      symm
      rw [ennreal_tsum_eq_sum_range_add_tsum_nat_add 1 (fun k ↦ Measure.dirac (g k) s),
        Finset.sum_range_one, Measure.dirac_apply' _ hs]
      exact congrArg₂ (· + ·) rfl (tsum_congr fun j ↦ by rw [Nat.add_comm 1 j])
    have hle : eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) ∞ γ ≤ 2 := by
      rw [hγ_sum]
      refine eLpNorm_infty_sum_dirac_le hd_X fun k ↦ ?_
      cases k with
      | zero =>
        change edist (1 : ℝ) (0 : ℝ) ≤ 2
        rw [edist_dist, Real.dist_eq, sub_zero, abs_one]
        exact ENNReal.ofReal_one.le.trans (by norm_num)
      | succ k =>
        change edist (a_val k) (0 : ℝ) ≤ 2
        rw [edist_dist, Real.dist_eq, sub_zero]
        have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by positivity)
        have hle1 : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos k)
        have habs : |a_val k| ≤ 2 := by
          change |1 + ((k + 1 : ℕ) : ℝ)⁻¹| ≤ 2
          rw [abs_of_pos (by linarith)]
          linarith
        exact (ENNReal.ofReal_le_ofReal habs).trans_eq (ENNReal.ofReal_ofNat 2)
    exact ne_top_of_le_ne_top (by norm_num) ((wbEDist_le hγ ∞).trans hle)
  let μ₁ : PartialTransportSpace ∞ Ω := ⟨m₁, hm₁_fin⟩
  let μ₂ : PartialTransportSpace ∞ Ω := ⟨m₂, hm₂_fin⟩
  have hne : μ₁ ≠ μ₂ := by
    intro heq
    have hmeas := congrArg PartialTransportSpace.toMeasure heq
    have hs1 : m₁ {x₀} = 0 := by
      have hm_sing : MeasurableSet ({x₀} : Set Ω) := measurableSet_singleton x₀
      rw [show m₁ = Measure.sum fun k : ℕ ↦ Measure.dirac (a k) from rfl,
        Measure.sum_apply _ hm_sing]
      have hterm : ∀ k : ℕ, Measure.dirac (a k) ({x₀} : Set Ω) = 0 := fun k ↦ by
        rw [Measure.dirac_apply' _ hm_sing]
        refine Set.indicator_of_notMem ?_ _
        intro hmem
        have hval : x₀.1 = a_val k := (congrArg Subtype.val (Set.mem_singleton_iff.mp hmem)).symm
        have hinv : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by positivity)
        linarith [show (x₀ : ℝ) = 1 from rfl, show a_val k = 1 + ((k + 1 : ℕ) : ℝ)⁻¹ from rfl]
      simp [hterm]
    have hs2 : m₂ {x₀} = 1 := by
      have hm_sing : MeasurableSet ({x₀} : Set Ω) := measurableSet_singleton x₀
      rw [show m₂ = Measure.dirac x₀ + m₁ from rfl, add_apply, hs1, add_zero,
        Measure.dirac_apply' _ hm_sing, Set.indicator_of_mem (Set.mem_singleton x₀), Pi.one_apply]
    have hcongr := congrArg (fun ρ : Measure Ω ↦ ρ {x₀}) hmeas
    rw [hs1, hs2] at hcongr
    exact zero_ne_one hcongr
  have hzero : wbEDist Ω ∞ m₁ m₂ = 0 := by
    refine nonpos_iff_eq_zero.mp (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
    rw [zero_add]
    obtain ⟨N, hN⟩ := exists_nat_gt ((ε : ℝ)⁻¹)
    have hε_pos : (0 : ℝ) < ε := hε
    have hinv_lt : ((N + 1 : ℕ) : ℝ)⁻¹ < ε := by
      have hN1 : (ε : ℝ)⁻¹ < ((N + 1 : ℕ) : ℝ) :=
        hN.trans (by exact_mod_cast Nat.lt_succ_self N)
      simpa only [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hε_pos) hN1
    let q_val : ℕ → ℝ := fun k ↦
      if k < N then a_val k
      else if k = N then 1
      else a_val (k - 1)
    let γN : Measure (ℝ × ℝ) := Measure.sum fun k : ℕ ↦ Measure.dirac (a_val k, q_val k)
    have hγN : IsPartialCoupling Ω γN m₁ m₂ := by
      constructor
      · rw [Measure.fst, measure_map_sum _ measurable_fst]
        ext s hs
        rw [Measure.restrict_apply hs, Measure.sum_apply _ (hs.inter hΩ.measurableSet),
          Measure.map_apply measurable_subtype_coe hs,
          show m₁ = Measure.sum fun k : ℕ ↦ Measure.dirac (a k) from rfl,
          Measure.sum_apply _ (measurable_subtype_coe hs)]
        refine tsum_congr fun k ↦ ?_
        rw [Measure.map_dirac' measurable_fst (a_val k, q_val k),
          Measure.dirac_apply' _ (hs.inter hΩ.measurableSet),
          Measure.dirac_apply' _ (measurable_subtype_coe hs)]
        by_cases hmem : a_val k ∈ s
        · have hmem1 : a_val k ∈ s ∩ Ω := ⟨hmem, ha_mem k⟩
          have hmem2 : a k ∈ Subtype.val ⁻¹' s := hmem
          simp [hmem1, hmem2]
        · have hmem1 : a_val k ∉ s ∩ Ω := fun h ↦ hmem h.1
          have hmem2 : a k ∉ Subtype.val ⁻¹' s := hmem
          simp [hmem1, hmem2]
      · rw [Measure.snd, measure_map_sum _ measurable_snd]
        ext s hs
        let fL : ℕ → ℝ≥0∞ := fun k ↦ Measure.dirac (q_val k) (s ∩ Ω)
        let fR : ℕ → ℝ≥0∞ := fun k ↦ Measure.dirac (a k) (Subtype.val ⁻¹' s)
        have hL_cong : (∑' k : ℕ, (Measure.map Prod.snd (Measure.dirac (a_val k, q_val k)))
            (s ∩ Ω)) = ∑' k : ℕ, fL k := tsum_congr fun k ↦ by
          rw [Measure.map_dirac' measurable_snd (a_val k, q_val k)]
        have hL_eq : (∑' k : ℕ, fL k) =
            (∑ k ∈ Finset.range N, fL k) + fL N + ∑' j : ℕ, fL (N + 1 + j) := by
          rw [ennreal_tsum_eq_sum_range_add_tsum_nat_add (N + 1) fL, Finset.sum_range_succ,
            add_assoc]
        have hR_split2 :
            Measure.dirac x₀ (Subtype.val ⁻¹' s) + ∑' k : ℕ, fR k =
              (∑ k ∈ Finset.range N, fR k) + Measure.dirac x₀ (Subtype.val ⁻¹' s) +
                ∑' j : ℕ, fR (N + j) := by
          rw [ennreal_tsum_eq_sum_range_add_tsum_nat_add N fR, ← add_assoc,
            add_comm (Measure.dirac x₀ (Subtype.val ⁻¹' s))]
        have hhead : (∑ k ∈ Finset.range N, fL k) = ∑ k ∈ Finset.range N, fR k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hlt : k < N := Finset.mem_range.mp hk
          simp only [fL, fR, q_val, hlt, ↓reduceIte]
          rw [Measure.dirac_apply' _ (hs.inter hΩ.measurableSet),
            Measure.dirac_apply' _ (measurable_subtype_coe hs)]
          by_cases hmem : a_val k ∈ s
          · have h1 : a_val k ∈ s ∩ Ω := ⟨hmem, ha_mem k⟩
            have h2 : a k ∈ Subtype.val ⁻¹' s := hmem
            rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Pi.one_apply, Pi.one_apply]
          · have h1 : a_val k ∉ s ∩ Ω := fun h ↦ hmem h.1
            have h2 : a k ∉ Subtype.val ⁻¹' s := hmem
            rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
        have hmid : fL N = Measure.dirac x₀ (Subtype.val ⁻¹' s) := by
          have hnotlt : ¬ N < N := lt_irrefl N
          simp only [fL, q_val, hnotlt, ↓reduceIte]
          rw [Measure.dirac_apply' _ (hs.inter hΩ.measurableSet),
            Measure.dirac_apply' _ (measurable_subtype_coe hs)]
          by_cases hmem : (1 : ℝ) ∈ s
          · have h1mem : (1 : ℝ) ∈ Ω := ⟨by norm_num, by norm_num⟩
            have h1 : (1 : ℝ) ∈ s ∩ Ω := ⟨hmem, h1mem⟩
            have h2 : x₀ ∈ Subtype.val ⁻¹' s := hmem
            rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Pi.one_apply, Pi.one_apply]
          · have h1 : (1 : ℝ) ∉ s ∩ Ω := fun h ↦ hmem h.1
            have h2 : x₀ ∉ Subtype.val ⁻¹' s := hmem
            rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
        have htail : (∑' j : ℕ, fL (N + 1 + j)) = ∑' j : ℕ, fR (N + j) := by
          refine tsum_congr fun j ↦ ?_
          have hnotlt : ¬ N + 1 + j < N := by omega
          have hneN : N + 1 + j ≠ N := by omega
          have hsub : N + 1 + j - 1 = N + j := by omega
          simp only [fL, fR, q_val, hnotlt, hneN, ↓reduceIte, hsub]
          rw [Measure.dirac_apply' _ (hs.inter hΩ.measurableSet),
            Measure.dirac_apply' _ (measurable_subtype_coe hs)]
          by_cases hmem : a_val (N + j) ∈ s
          · have h1 : a_val (N + j) ∈ s ∩ Ω := ⟨hmem, ha_mem (N + j)⟩
            have h2 : a (N + j) ∈ Subtype.val ⁻¹' s := hmem
            rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Pi.one_apply, Pi.one_apply]
          · have h1 : a_val (N + j) ∉ s ∩ Ω := fun h ↦ hmem h.1
            have h2 : a (N + j) ∉ Subtype.val ⁻¹' s := hmem
            rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
        rw [Measure.restrict_apply hs, Measure.sum_apply _ (hs.inter hΩ.measurableSet),
          Measure.map_apply measurable_subtype_coe hs,
          show m₂ = Measure.dirac x₀ + m₁ from rfl, add_apply,
          show m₁ = Measure.sum fun k : ℕ ↦ Measure.dirac (a k) from rfl,
          Measure.sum_apply _ (measurable_subtype_coe hs),
          hL_cong, hL_eq]
        change (∑ k ∈ Finset.range N, fL k) + fL N + ∑' j : ℕ, fL (N + 1 + j) =
          Measure.dirac x₀ (Subtype.val ⁻¹' s) + ∑' k : ℕ, fR k
        rw [hR_split2, hhead, hmid, htail]
    have heLp : eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) ∞ γN ≤
        ENNReal.ofReal (((N + 1 : ℕ) : ℝ)⁻¹) := by
      refine eLpNorm_infty_sum_dirac_le hd_X fun k ↦ ?_
      change edist (a_val k) (q_val k) ≤ ENNReal.ofReal (((N + 1 : ℕ) : ℝ)⁻¹)
      rw [edist_dist, Real.dist_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [q_val]
      split_ifs with hlt heq
      · rw [sub_self, abs_zero]
        positivity
      · subst heq
        simp only [a_val, add_sub_cancel_left]
        rw [abs_of_pos (by positivity)]
      · have hk_gt : N < k := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
        have hk1_ge : N + 1 ≤ k - 1 + 1 := by omega
        have hsub_eq : a_val k - a_val (k - 1) =
            ((k + 1 : ℕ) : ℝ)⁻¹ - ((k - 1 + 1 : ℕ) : ℝ)⁻¹ := by
          simp only [a_val]; ring
        rw [hsub_eq, abs_sub_comm, abs_of_nonneg (by
          apply sub_nonneg.mpr
          exact inv_anti₀ (by positivity) (by exact_mod_cast (by omega : k - 1 + 1 ≤ k + 1)))]
        have hpos1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by positivity)
        have hle_inv : ((k - 1 + 1 : ℕ) : ℝ)⁻¹ ≤ ((N + 1 : ℕ) : ℝ)⁻¹ :=
          inv_anti₀ (by positivity) (by exact_mod_cast hk1_ge)
        linarith
    have hε_eq : (ε : ℝ≥0∞) = ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_coe_nnreal.symm
    exact ((wbEDist_le hγN ∞).trans heLp).trans (hε_eq ▸ ENNReal.ofReal_le_ofReal hinv_lt.le)
  exact ⟨hΩ, hΩc, μ₁, μ₂, hne, hzero⟩

end PInftyErratum

end Papers.arxiv_2212_01280
