module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Bernard, "Loskot-Rudnicki's
   inequality and General Relative Entropy inequality for Cauchy problems preserving
   positivity", arXiv:2206.12249 (v1), https://arxiv.org/abs/2206.12249. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2206_12249.FunctionKBSpace
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Generator.Basic

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Normed.Operator.Resolvent.Perturbation
import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact

/-!
# Neutron Transport $C_0$-Semigroup with Absorbing Boundary Conditions

This module formalizes the linear neutron transport phase space and absorbing-boundary
free-streaming $C_0$-semigroup on $L^1(\Omega \times V)$ under standard Lean axioms for
Étienne Bernard, *"Loskot-Rudnicki's inequality and General Relative Entropy inequality for
Cauchy problems preserving positivity"*, `arXiv:2206.12249v1`:

1. **Phase-space measure and absorbing-boundary free-streaming contraction semigroup**:
   - `PhaseSpace`, `phaseMeasure`, `TransportL1`: phase space $\mathbb{R}^d \times \mathbb{R}^d$
     equipped with the product Lebesgue measure $(\mathrm{vol}|_\Omega) \otimes (\mathrm{vol}|_V)$
     and the Banach lattice $L^1(\Omega \times V)$.
   - `survivesSet`, `freeStreamRaw`, `freeStreamOp`, `freeStreamSemigroup`: absorbing-boundary
     free-streaming contraction semigroup $(S_0(t) f)(x, v) = \mathbf{1}_{\{\forall s \in [0, t],\,
     x - s v \in \Omega\}} f(x - t v, v)$ on `TransportL1 Ω V`, preserving the positive cone and
     contracting total mass.
2. **Classical directional-derivative generator bridge**:
   - `transportDrift`, `transportDrift_def`, `transportDrift_eq_neg_inner_gradient`,
     `mem_domain_freeStreamSemigroup_of_contDiff`, `generator_freeStreamSemigroup_of_contDiff`:
     every $C^1$ test function $\varphi$ with compact support in $\Omega \times \mathbb{R}^d$ lies
     in the domain of the free-streaming generator with generator action
     $-v \cdot \nabla_x \varphi(x, v)$.

(The fiberwise scattering extension, perturbed transport semigroup, Section 3.2 Proposition 3.1,
and 3D witnesses continue in `TransportScattering`, `TransportEvolution`, and `TransportGRE`.)

## Main declarations

- `Papers.arxiv_2206_12249.PhaseSpace`, `Papers.arxiv_2206_12249.phaseMeasure`,
  `Papers.arxiv_2206_12249.phaseMeasure_def`, `Papers.arxiv_2206_12249.TransportL1`,
  `Papers.arxiv_2206_12249.survivesSet`, `Papers.arxiv_2206_12249.mem_survivesSet_iff`,
  `Papers.arxiv_2206_12249.freeStreamRaw`, `Papers.arxiv_2206_12249.freeStreamRaw_def`
- `Papers.arxiv_2206_12249.freeStreamOp`, `Papers.arxiv_2206_12249.freeStreamOp_apply`,
  `Papers.arxiv_2206_12249.opNorm_freeStreamOp_le`,
  `Papers.arxiv_2206_12249.freeStreamOp_nonneg`,
  `Papers.arxiv_2206_12249.integral_freeStreamOp_le`,
  `Papers.arxiv_2206_12249.freeStreamOp_zero`, `Papers.arxiv_2206_12249.freeStreamOp_add`
- `Papers.arxiv_2206_12249.freeStreamSemigroup`,
  `Papers.arxiv_2206_12249.freeStreamSemigroup_apply`,
  `Papers.arxiv_2206_12249.freeStreamSemigroup_realOperator_of_nonneg`,
  `Papers.arxiv_2206_12249.freeStreamSemigroup_nonneg`,
  `Papers.arxiv_2206_12249.integral_freeStreamSemigroup_le`
- `Papers.arxiv_2206_12249.transportDrift`, `Papers.arxiv_2206_12249.transportDrift_def`,
  `Papers.arxiv_2206_12249.transportDrift_eq_neg_inner_gradient`,
  `Papers.arxiv_2206_12249.mem_domain_freeStreamSemigroup_of_contDiff`,
  `Papers.arxiv_2206_12249.generator_freeStreamSemigroup_of_contDiff`

## Source correspondence

- `GREArXiv.tex`, Section 3.2:
  - Lines 238–249 (eq. `(3)`, absorbing-boundary transport problem on
    $\Omega \times V$): `PhaseSpace`, `phaseMeasure`, `TransportL1`, `survivesSet`,
    `freeStreamRaw`, `freeStreamOp`, `freeStreamSemigroup`, `transportDrift`,
    `transportDrift_eq_neg_inner_gradient`, `mem_domain_freeStreamSemigroup_of_contDiff`,
    `generator_freeStreamSemigroup_of_contDiff`.
-/

public noncomputable section

namespace Papers.arxiv_2206_12249

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### Phase Space and Absorbing-Boundary Free-Streaming Semigroup -/

section FreeStreaming

/-- Phase space $\mathbb{R}^d \times \mathbb{R}^d$ of position-velocity pairs `(x, v)`. -/
abbrev PhaseSpace (d : ℕ) :=
  EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

/-- Product Lebesgue measure $(\mathrm{vol}|_\Omega) \otimes (\mathrm{vol}|_V)$ on
`PhaseSpace d`. -/
@[expose] def phaseMeasure {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d))) :
    Measure (PhaseSpace d) :=
  (volume.restrict Ω).prod (volume.restrict V)

/-- Defining identity for `phaseMeasure`. -/
theorem phaseMeasure_def {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d))) :
    phaseMeasure Ω V = (volume.restrict Ω).prod (volume.restrict V) := rfl

/-- The Lebesgue space $L^1(\Omega \times V)$ equipped with `phaseMeasure Ω V`. -/
abbrev TransportL1 {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d))) :=
  Lp ℝ 1 (phaseMeasure Ω V)

/-- Set of phase-space points `(x, v)` whose backward trajectory `x - s • v` remains inside `Ω`
for all `s ∈ [0, t]`. -/
@[expose] def survivesSet {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    Set (PhaseSpace d) :=
  {p | ∀ s ∈ Set.Icc (0 : ℝ) t, p.1 - s • p.2 ∈ Ω}

/-- Membership characterization for `survivesSet`. -/
@[simp, grind =] theorem mem_survivesSet_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {t : ℝ}
    {p : PhaseSpace d} :
    p ∈ survivesSet Ω t ↔ ∀ s ∈ Set.Icc (0 : ℝ) t, p.1 - s • p.2 ∈ Ω := Iff.rfl

/-- Pointwise absorbing-boundary free-streaming shift on `PhaseSpace d → ℝ`. -/
@[expose] def freeStreamRaw {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (g : PhaseSpace d → ℝ) (p : PhaseSpace d) : ℝ := by
  classical
  exact if p ∈ survivesSet Ω t then g (p.1 - t • p.2, p.2) else 0

/-- Defining identity for `freeStreamRaw`. -/
theorem freeStreamRaw_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (g : PhaseSpace d → ℝ) (p : PhaseSpace d) :
    freeStreamRaw Ω t g p =
      by classical exact if p ∈ survivesSet Ω t then g (p.1 - t • p.2, p.2) else 0 := rfl

private lemma phaseMeasure_le_volume_prod {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d))) :
    phaseMeasure Ω V ≤ volume.prod volume := by
  rw [phaseMeasure_def]
  exact Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self

private lemma isFiniteMeasureOnCompacts_phaseMeasure {d : ℕ}
    (Ω V : Set (EuclideanSpace ℝ (Fin d))) :
    IsFiniteMeasureOnCompacts (phaseMeasure Ω V) where
  lt_top_of_isCompact _ hK := (phaseMeasure_le_volume_prod Ω V _).trans_lt hK.measure_lt_top

private lemma integral_eq_norm_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : Lp ℝ 1 μ} (hf : 0 ≤ f) :
    ∫ x, f x ∂μ = ‖f‖ := by
  rw [MeasureTheory.L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [(Lp.coeFn_le 0 f).mpr hf, Lp.coeFn_zero (ℝ) 1 μ] with x hx h0
  rw [h0, Pi.zero_apply] at hx
  exact (Real.norm_of_nonneg hx).symm

private lemma memLp_of_continuous_hasCompactSupport {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasureOnCompacts μ] {ψ : α → ℝ} (hcont : Continuous ψ)
    (hsupp : HasCompactSupport ψ) :
    MemLp ψ 1 μ :=
  memLp_one_iff_integrable.mpr (hcont.integrable_of_hasCompactSupport hsupp)

private lemma survivesSet_zero {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    survivesSet Ω 0 = {p | p.1 ∈ Ω} := by
  ext p; simp [survivesSet]

private lemma survivesSet_add {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    survivesSet Ω (s + t) =
      survivesSet Ω s ∩ {p | (p.1 - s • p.2, p.2) ∈ survivesSet Ω t} := by
  ext ⟨x, v⟩
  simp only [mem_survivesSet_iff, mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
  refine ⟨fun h ↦ ⟨fun r hr ↦ h r ⟨hr.1, hr.2.trans (le_add_of_nonneg_right ht)⟩,
    fun r hr ↦ ?_⟩, fun ⟨h1, h2⟩ u hu ↦ ?_⟩
  · have hsub : x - s • v - r • v = x - (s + r) • v := by rw [add_smul, sub_sub]
    rw [hsub]
    exact h (s + r) ⟨add_nonneg hs hr.1, by linarith [hr.2]⟩
  · by_cases hus : u ≤ s
    · exact h1 u ⟨hu.1, hus⟩
    · push Not at hus
      have hsub : x - u • v = x - s • v - (u - s) • v := by
        rw [sub_sub, ← add_smul, add_sub_cancel]
      rw [hsub]
      exact h2 (u - s) ⟨sub_nonneg.mpr hus.le, sub_le_iff_le_add'.mpr hu.2⟩

private lemma freeStreamRaw_add {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (g : PhaseSpace d → ℝ) (p : PhaseSpace d) :
    freeStreamRaw Ω s (freeStreamRaw Ω t g) p = freeStreamRaw Ω (s + t) g p := by
  classical
  simp only [freeStreamRaw_def, survivesSet_add Ω hs ht, mem_inter_iff, Set.mem_ofPred_eq]
  by_cases h1 : p ∈ survivesSet Ω s <;>
    by_cases h2 : (p.1 - s • p.2, p.2) ∈ survivesSet Ω t <;>
    simp [h1, h2, sub_sub, ← add_smul]

private lemma isOpen_survivesSet {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (t : ℝ) :
    IsOpen (survivesSet Ω t) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hopen : IsOpen {q : PhaseSpace d × ℝ | q.1.1 - q.2 • q.1.2 ∈ Ω} :=
    hΩ.preimage (by fun_prop)
  have hsub : ({p} : Set (PhaseSpace d)) ×ˢ Set.Icc (0 : ℝ) t ⊆
      {q : PhaseSpace d × ℝ | q.1.1 - q.2 • q.1.2 ∈ Ω} := by
    rintro ⟨q, s⟩ ⟨hq, hs⟩
    rw [Set.mem_singleton_iff] at hq
    subst hq
    exact hp s hs
  obtain ⟨u, w, hu, _, hpu, htw, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hopen hsub
  refine Filter.mem_of_superset (hu.mem_nhds (hpu (Set.mem_singleton p))) fun q hq s hs ↦ ?_
  exact huv (Set.mk_mem_prod hq (htw hs))

private lemma measurableSet_survivesSet {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (t : ℝ) :
    MeasurableSet (survivesSet Ω t) :=
  (isOpen_survivesSet hΩ t).measurableSet

private def shearMeasurableEquiv {d : ℕ} (t : ℝ) : PhaseSpace d ≃ᵐ PhaseSpace d where
  toFun p := (p.1 - t • p.2, p.2)
  invFun p := (p.1 + t • p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := by dsimp; fun_prop
  measurable_invFun := by dsimp; fun_prop

private lemma measurePreserving_shear {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite ν] (t : ℝ) :
    MeasurePreserving (shearMeasurableEquiv (d := d) t) (volume.prod ν) (volume.prod ν) where
  measurable := (shearMeasurableEquiv t).measurable
  map_eq := by
    symm
    refine Measure.prod_eq fun s t' hs ht' ↦ ?_
    have hpre : MeasurableSet ((shearMeasurableEquiv (d := d) t) ⁻¹' (s ×ˢ t')) :=
      (hs.prod ht').preimage (shearMeasurableEquiv t).measurable
    have h1 : (volume.prod ν) ((shearMeasurableEquiv (d := d) t) ⁻¹' (s ×ˢ t')) =
        ∫⁻ y, (volume : Measure (EuclideanSpace ℝ (Fin d)))
          ((fun x ↦ (x, y)) ⁻¹' ((shearMeasurableEquiv (d := d) t) ⁻¹' (s ×ˢ t'))) ∂ν :=
      Measure.prod_apply_symm (α := EuclideanSpace ℝ (Fin d)) (β := EuclideanSpace ℝ (Fin d)) hpre
    have h2 : (volume.prod ν) (s ×ˢ t') =
        ∫⁻ y, (volume : Measure (EuclideanSpace ℝ (Fin d)))
          ((fun x ↦ (x, y)) ⁻¹' (s ×ˢ t')) ∂ν :=
      Measure.prod_apply_symm (α := EuclideanSpace ℝ (Fin d)) (β := EuclideanSpace ℝ (Fin d))
        (hs.prod ht')
    rw [Measure.map_apply (shearMeasurableEquiv t).measurable (hs.prod ht'), h1,
      ← Measure.prod_prod, h2]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ t'
    · have hp1 : (fun x ↦ (x, y)) ⁻¹' (shearMeasurableEquiv t ⁻¹' (s ×ˢ t')) =
          (fun x ↦ x - t • y) ⁻¹' s := by
        ext x; simp [shearMeasurableEquiv, hy]
      have hp2 : (fun x ↦ (x, y)) ⁻¹' (s ×ˢ t') = s := by
        ext x; simp [hy]
      rw [hp1, hp2]
      exact (measurePreserving_sub_right volume (t • y)).measure_preimage hs.nullMeasurableSet
    · have hp1 : (fun x ↦ (x, y)) ⁻¹' (shearMeasurableEquiv t ⁻¹' (s ×ˢ t')) = ∅ := by
        ext x; simp [shearMeasurableEquiv, hy]
      have hp2 : (fun x ↦ (x, y)) ⁻¹' (s ×ˢ t') = ∅ := by
        ext x; simp [hy]
      rw [hp1, hp2]

private lemma phaseMeasure_eq_restrict {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d))) :
    phaseMeasure Ω V = (volume.prod (volume.restrict V)).restrict (Ω ×ˢ Set.univ) := by
  rw [phaseMeasure_def, Measure.restrict_prod_eq_prod_univ]

private lemma phaseMeasure_le_prod {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d))) :
    phaseMeasure Ω V ≤ volume.prod (volume.restrict V) := by
  rw [phaseMeasure_eq_restrict]
  exact Measure.restrict_le_self

private lemma freeStreamRaw_eq_indicator {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) {t : ℝ}
    (ht : 0 ≤ t) (g : PhaseSpace d → ℝ) :
    freeStreamRaw Ω t g =
      (survivesSet Ω t).indicator
        (fun p ↦ ((Ω ×ˢ Set.univ).indicator g) (shearMeasurableEquiv t p)) := by
  classical
  ext p
  simp only [freeStreamRaw_def, Set.indicator, shearMeasurableEquiv, MeasurableEquiv.coe_mk,
    Equiv.coe_fn_mk, Set.mem_prod, Set.mem_univ, and_true]
  split_ifs with hsurv hmem
  · rfl
  · exact absurd (hsurv t ⟨ht, le_rfl⟩) hmem
  · rfl

private lemma aestronglyMeasurable_freeStreamRaw {d : ℕ}
    {Ω V : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {t : ℝ} (ht : 0 ≤ t)
    {g : PhaseSpace d → ℝ} (hg : AEStronglyMeasurable g (phaseMeasure Ω V)) :
    AEStronglyMeasurable (freeStreamRaw Ω t g) (phaseMeasure Ω V) := by
  rw [freeStreamRaw_eq_indicator Ω ht g]
  have hind : AEStronglyMeasurable ((Ω ×ˢ Set.univ).indicator g)
      (volume.prod (volume.restrict V)) := by
    rw [aestronglyMeasurable_indicator_iff (hΩ.measurableSet.prod MeasurableSet.univ),
      ← phaseMeasure_eq_restrict]
    exact hg
  have hcomp : AEStronglyMeasurable
      (fun p ↦ ((Ω ×ˢ Set.univ).indicator g) (shearMeasurableEquiv t p))
      (volume.prod (volume.restrict V)) :=
    ((measurePreserving_shear (volume.restrict V) t).aestronglyMeasurable_comp_iff
      (shearMeasurableEquiv t).measurableEmbedding).mpr hind
  exact (hcomp.indicator (measurableSet_survivesSet hΩ t)).mono_measure (phaseMeasure_le_prod Ω V)

private lemma eLpNorm_freeStreamRaw_le {d : ℕ}
    {Ω V : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {t : ℝ} (ht : 0 ≤ t)
    {g : PhaseSpace d → ℝ} (hg : AEStronglyMeasurable g (phaseMeasure Ω V)) :
    eLpNorm (freeStreamRaw Ω t g) 1 (phaseMeasure Ω V) ≤ eLpNorm g 1 (phaseMeasure Ω V) := by
  rw [freeStreamRaw_eq_indicator Ω ht g]
  have hind : AEStronglyMeasurable ((Ω ×ˢ Set.univ).indicator g)
      (volume.prod (volume.restrict V)) := by
    rw [aestronglyMeasurable_indicator_iff (hΩ.measurableSet.prod MeasurableSet.univ),
      ← phaseMeasure_eq_restrict]
    exact hg
  calc eLpNorm ((survivesSet Ω t).indicator
          (fun p ↦ ((Ω ×ˢ Set.univ).indicator g) (shearMeasurableEquiv t p))) 1
          (phaseMeasure Ω V)
      ≤ eLpNorm ((survivesSet Ω t).indicator
          (fun p ↦ ((Ω ×ˢ Set.univ).indicator g) (shearMeasurableEquiv t p))) 1
          (volume.prod (volume.restrict V)) :=
        eLpNorm_mono_measure _ (phaseMeasure_le_prod Ω V)
    _ ≤ eLpNorm (fun p ↦ ((Ω ×ˢ Set.univ).indicator g) (shearMeasurableEquiv t p)) 1
          (volume.prod (volume.restrict V)) :=
        eLpNorm_indicator_le (f := _) (measurableSet_survivesSet hΩ t).nullMeasurableSet
    _ = eLpNorm ((Ω ×ˢ Set.univ).indicator g) 1 (volume.prod (volume.restrict V)) :=
        eLpNorm_comp_measurePreserving hind (measurePreserving_shear (volume.restrict V) t)
    _ = eLpNorm g 1 (phaseMeasure Ω V) := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict
          (hΩ.measurableSet.prod MeasurableSet.univ).nullMeasurableSet,
          ← phaseMeasure_eq_restrict]

private lemma memLp_freeStreamRaw {d : ℕ}
    {Ω V : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {t : ℝ} (ht : 0 ≤ t)
    {g : PhaseSpace d → ℝ} (hg : MemLp g 1 (phaseMeasure Ω V)) :
    MemLp (freeStreamRaw Ω t g) 1 (phaseMeasure Ω V) :=
  lt_of_le_of_lt (eLpNorm_freeStreamRaw_le hΩ ht hg.aestronglyMeasurable) hg.eLpNorm_lt_top

private lemma freeStreamRaw_ae_congr {d : ℕ}
    {Ω V : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {t : ℝ} (ht : 0 ≤ t)
    {g₁ g₂ : PhaseSpace d → ℝ} (h : g₁ =ᵐ[phaseMeasure Ω V] g₂) :
    freeStreamRaw Ω t g₁ =ᵐ[phaseMeasure Ω V] freeStreamRaw Ω t g₂ := by
  have hind : (Ω ×ˢ Set.univ).indicator g₁ =ᵐ[volume.prod (volume.restrict V)]
      (Ω ×ˢ Set.univ).indicator g₂ := by
    have hrest : g₁ =ᵐ[(volume.prod (volume.restrict V)).restrict (Ω ×ˢ Set.univ)] g₂ := by
      rwa [← phaseMeasure_eq_restrict]
    filter_upwards [(ae_restrict_iff' (hΩ.measurableSet.prod MeasurableSet.univ)).mp hrest]
      with p hp
    by_cases hmem : p ∈ Ω ×ˢ Set.univ
    · simpa [hmem] using hp hmem
    · simp [hmem]
  have hcomp :
      (fun p ↦ ((Ω ×ˢ Set.univ).indicator g₁) (shearMeasurableEquiv t p)) =ᵐ[
        volume.prod (volume.restrict V)]
      (fun p ↦ ((Ω ×ˢ Set.univ).indicator g₂) (shearMeasurableEquiv t p)) :=
    (measurePreserving_shear (volume.restrict V) t).quasiMeasurePreserving.ae_eq_comp hind
  have hsub :
      (fun p ↦ ((Ω ×ˢ Set.univ).indicator g₁) (shearMeasurableEquiv t p)) =ᵐ[
        phaseMeasure Ω V]
      (fun p ↦ ((Ω ×ˢ Set.univ).indicator g₂) (shearMeasurableEquiv t p)) :=
    ae_mono (phaseMeasure_le_prod Ω V) hcomp
  rw [freeStreamRaw_eq_indicator Ω ht g₁, freeStreamRaw_eq_indicator Ω ht g₂]
  exact hsub.indicator

/-- Absorbing-boundary free-streaming contraction operator on `TransportL1 Ω V` at time
`t ≥ 0`. -/
def freeStreamOp {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω) (t : ℝ)
    (ht : 0 ≤ t) : TransportL1 Ω V →L[ℝ] TransportL1 Ω V :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_freeStreamRaw hΩ ht (Lp.memLp f)).toLp (freeStreamRaw Ω t f)
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add, Lp.ext_iff]
        filter_upwards [MemLp.coeFn_toLp (memLp_freeStreamRaw hΩ ht (Lp.memLp (f + g))),
          MemLp.coeFn_toLp ((memLp_freeStreamRaw hΩ ht (Lp.memLp f)).add
            (memLp_freeStreamRaw hΩ ht (Lp.memLp g))),
          freeStreamRaw_ae_congr hΩ ht (Lp.coeFn_add f g)] with p hp1 hp2 hp3
        rw [hp1, hp2, hp3]
        classical
        simp only [freeStreamRaw_def, Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, Lp.ext_iff]
        filter_upwards [MemLp.coeFn_toLp (memLp_freeStreamRaw hΩ ht (Lp.memLp (c • f))),
          Lp.coeFn_smul c ((memLp_freeStreamRaw hΩ ht (Lp.memLp f)).toLp (freeStreamRaw Ω t f)),
          MemLp.coeFn_toLp (memLp_freeStreamRaw hΩ ht (Lp.memLp f)),
          freeStreamRaw_ae_congr hΩ ht (Lp.coeFn_smul c f)] with p hp1 hp2 hp3 hp4
        rw [hp1, hp2, Pi.smul_apply, hp3, hp4]
        classical
        simp only [freeStreamRaw_def, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring }
    1
    (fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, Lp.norm_toLp]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_freeStreamRaw_le hΩ ht (Lp.aestronglyMeasurable f)))

/-- Almost-everywhere representative characterization of `freeStreamOp`. -/
theorem freeStreamOp_apply {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω)
    (t : ℝ) (ht : 0 ≤ t) (f : TransportL1 Ω V) :
    (freeStreamOp Ω V hΩ t ht f : PhaseSpace d → ℝ) =ᵐ[phaseMeasure Ω V]
      freeStreamRaw Ω t f :=
  MemLp.coeFn_toLp (memLp_freeStreamRaw hΩ ht (Lp.memLp f))

/-- `freeStreamOp` has operator norm at most `1`. -/
theorem opNorm_freeStreamOp_le {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖freeStreamOp Ω V hΩ t ht‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `freeStreamOp` preserves the positive cone of `TransportL1 Ω V`. -/
theorem freeStreamOp_nonneg {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω)
    (t : ℝ) (ht : 0 ≤ t) {f : TransportL1 Ω V} (hf : 0 ≤ f) :
    0 ≤ freeStreamOp Ω V hΩ t ht f := by
  rw [← Lp.coeFn_le]
  have hnonneg : (0 : PhaseSpace d → ℝ) ≤ᵐ[phaseMeasure Ω V] f := by
    filter_upwards [(Lp.coeFn_le 0 f).mpr hf,
      Lp.coeFn_zero (ℝ) 1 (phaseMeasure Ω V)] with p hp h0
    rwa [h0] at hp
  have hind : (0 : PhaseSpace d → ℝ) ≤ᵐ[volume.prod (volume.restrict V)]
      (Ω ×ˢ Set.univ).indicator f := by
    have hrest : (0 : PhaseSpace d → ℝ) ≤ᵐ[(volume.prod (volume.restrict V)).restrict
        (Ω ×ˢ Set.univ)] f := by
      rwa [← phaseMeasure_eq_restrict]
    filter_upwards [(ae_restrict_iff' (hΩ.measurableSet.prod MeasurableSet.univ)).mp hrest]
      with p hp
    by_cases hmem : p ∈ Ω ×ˢ Set.univ
    · simpa [hmem] using hp hmem
    · simp [hmem]
  have hcomp : (0 : PhaseSpace d → ℝ) ≤ᵐ[phaseMeasure Ω V]
      fun p ↦ ((Ω ×ˢ Set.univ).indicator f) (shearMeasurableEquiv t p) :=
    ae_mono (phaseMeasure_le_prod Ω V)
      ((measurePreserving_shear (volume.restrict V) t).quasiMeasurePreserving.ae hind)
  filter_upwards [freeStreamOp_apply Ω V hΩ t ht f, hcomp,
    Lp.coeFn_zero (ℝ) 1 (phaseMeasure Ω V)] with p hp1 hp2 h0
  rw [h0, hp1, freeStreamRaw_eq_indicator Ω ht f]
  by_cases hsurv : p ∈ survivesSet Ω t
  · simpa [hsurv] using hp2
  · simp [hsurv]

/-- Absorbing-boundary free streaming does not increase total mass of nonnegative densities. -/
theorem integral_freeStreamOp_le {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω)
    (t : ℝ) (ht : 0 ≤ t) {f : TransportL1 Ω V} (hf : 0 ≤ f) :
    ∫ p, freeStreamOp Ω V hΩ t ht f p ∂phaseMeasure Ω V ≤
      ∫ p, f p ∂phaseMeasure Ω V := by
  rw [integral_eq_norm_of_nonneg (freeStreamOp_nonneg Ω V hΩ t ht hf),
    integral_eq_norm_of_nonneg hf]
  exact ((freeStreamOp Ω V hΩ t ht).le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg f) (opNorm_freeStreamOp_le Ω V hΩ t ht))

/-- `freeStreamOp` at time `0` is the identity operator. -/
theorem freeStreamOp_zero {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω) :
    freeStreamOp Ω V hΩ 0 le_rfl = ContinuousLinearMap.id ℝ (TransportL1 Ω V) := by
  ext f : 1
  rw [ContinuousLinearMap.id_apply, Lp.ext_iff]
  have hΩmem : ∀ᵐ q ∂phaseMeasure Ω V, q.1 ∈ Ω := by
    rw [phaseMeasure_eq_restrict]
    exact (ae_restrict_iff' (hΩ.measurableSet.prod MeasurableSet.univ)).mpr
      (Eventually.of_forall fun _ hq ↦ hq.1)
  filter_upwards [freeStreamOp_apply Ω V hΩ 0 le_rfl f, hΩmem] with p hp hpΩ
  rw [hp, freeStreamRaw_def, survivesSet_zero]
  classical
  simp [hpΩ]

/-- Semigroup composition law `S₀(s + t) = S₀(s) ∘ S₀(t)` for `freeStreamOp`. -/
theorem freeStreamOp_add {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    freeStreamOp Ω V hΩ (s + t) (add_nonneg hs ht) =
      (freeStreamOp Ω V hΩ s hs).comp (freeStreamOp Ω V hΩ t ht) := by
  ext f : 1
  rw [ContinuousLinearMap.comp_apply, Lp.ext_iff]
  have hcongr := freeStreamRaw_ae_congr hΩ hs (freeStreamOp_apply Ω V hΩ t ht f)
  filter_upwards [freeStreamOp_apply Ω V hΩ (s + t) (add_nonneg hs ht) f,
    freeStreamOp_apply Ω V hΩ s hs (freeStreamOp Ω V hΩ t ht f), hcongr] with p hp1 hp2 hp3
  rw [hp1, hp2, hp3, freeStreamRaw_add Ω hs ht]

private lemma exists_radius_staying_in_open {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) {L₁ : Set (EuclideanSpace ℝ (Fin d))} (hL₁ : IsCompact L₁)
    (hL₁_sub : L₁ ⊆ Ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ L₁, ∀ y : EuclideanSpace ℝ (Fin d), dist y x < δ → y ∈ Ω := by
  by_cases hΩu : Ω = Set.univ
  · subst hΩu; exact ⟨1, zero_lt_one, fun _ _ _ _ ↦ Set.mem_univ _⟩
  have hne : Ωᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ hΩu (Set.compl_empty_iff.mp h)
  by_cases hL₁_empty : L₁ = ∅
  · subst hL₁_empty; exact ⟨1, zero_lt_one, fun _ hx ↦ False.elim hx⟩
  obtain ⟨x₀, hx₀, hmin⟩ :=
    hL₁.exists_isMinOn (Set.nonempty_iff_ne_empty.mpr hL₁_empty)
      (Metric.continuous_infDist_pt Ωᶜ).continuousOn
  have hpos : 0 < Metric.infDist x₀ Ωᶜ :=
    (hΩ.isClosed_compl.notMem_iff_infDist_pos hne).mp (by simpa using hL₁_sub hx₀)
  refine ⟨Metric.infDist x₀ Ωᶜ, hpos, fun x hx y hy ↦ ?_⟩
  have hle : Metric.infDist x₀ Ωᶜ ≤ Metric.infDist x Ωᶜ := hmin hx
  have hnot_compl : y ∉ Ωᶜ := by
    rw [hΩ.isClosed_compl.notMem_iff_infDist_pos hne]
    have htri : Metric.infDist x Ωᶜ ≤ Metric.infDist y Ωᶜ + dist x y :=
      Metric.infDist_le_infDist_add_dist
    rw [dist_comm] at htri
    linarith
  simpa using hnot_compl

private lemma freeStreamRaw_eq_shift_of_compact_in_domain {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {φ : PhaseSpace d → ℝ} (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ Ω ×ˢ Set.univ) :
    ∃ (t₀ : ℝ) (K : Set (PhaseSpace d)),
      0 < t₀ ∧ IsCompact K ∧
        ∀ {t : ℝ}, 0 ≤ t → t ≤ t₀ → ∀ p : PhaseSpace d,
          freeStreamRaw Ω t φ p = φ (p.1 - t • p.2, p.2) ∧
            (p ∉ K → freeStreamRaw Ω t φ p = 0 ∧ φ p = 0) := by
  let L₁ : Set (EuclideanSpace ℝ (Fin d)) := Prod.fst '' tsupport φ
  let L₂ : Set (EuclideanSpace ℝ (Fin d)) := Prod.snd '' tsupport φ
  have hL₁ : IsCompact L₁ := hφ_supp.isCompact.image continuous_fst
  have hL₂ : IsCompact L₂ := hφ_supp.isCompact.image continuous_snd
  obtain ⟨δ, hδ, hball⟩ := exists_radius_staying_in_open hΩ hL₁
    (by rintro _ ⟨p, hp, rfl⟩; exact (hφ_sub hp).1)
  obtain ⟨R, hR⟩ := hL₂.exists_bound_of_continuousOn continuous_norm.continuousOn
  let R' : ℝ := max R 1
  have hR' : 1 ≤ R' := le_max_right R 1
  have hL₂_bound : ∀ v ∈ L₂, ‖v‖ ≤ R' := fun v hv ↦ by
    have hv' := hR v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg v)] at hv'
    exact hv'.trans (le_max_left R 1)
  let t₀ : ℝ := δ / (2 * R')
  have ht₀ : 0 < t₀ := by positivity
  refine ⟨t₀, Metric.cthickening (δ / 2) L₁ ×ˢ L₂, ht₀, hL₁.cthickening.prod hL₂,
    fun {t} ht htt₀ ⟨x, v⟩ ↦ ?_⟩
  have h_eq : freeStreamRaw Ω t φ (x, v) = φ (x - t • v, v) := by
    classical
    rw [freeStreamRaw_def]
    split_ifs with hsurv
    · rfl
    · symm
      refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hsurv fun s hs ↦ ?_
      have hx_t : x - t • v ∈ L₁ := ⟨(x - t • v, v), hmem, rfl⟩
      have hv_L₂ : v ∈ L₂ := ⟨(x - t • v, v), hmem, rfl⟩
      have hdist : dist (x - s • v) (x - t • v) < δ := by
        rw [dist_eq_norm, sub_sub_sub_cancel_left, ← sub_smul, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hs.2)]
        calc (t - s) * ‖v‖ ≤ t * R' :=
              mul_le_mul (by linarith [hs.1]) (hL₂_bound v hv_L₂) (norm_nonneg v) ht
          _ ≤ t₀ * R' := mul_le_mul_of_nonneg_right htt₀ (by positivity)
          _ = δ / 2 := by dsimp [t₀]; field_simp [show R' ≠ 0 by linarith]
          _ < δ := half_lt_self hδ
      exact hball (x - t • v) hx_t (x - s • v) hdist
  refine ⟨h_eq, fun hnotK ↦ ⟨?_, ?_⟩⟩
  · rw [h_eq]
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hnotK ⟨?_, ⟨(x - t • v, v), hmem, rfl⟩⟩
    have hx_t : x - t • v ∈ L₁ := ⟨(x - t • v, v), hmem, rfl⟩
    have hv_L₂ : v ∈ L₂ := ⟨(x - t • v, v), hmem, rfl⟩
    refine Metric.mem_cthickening_of_dist_le x (x - t • v) (δ / 2) L₁ hx_t ?_
    rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    calc t * ‖v‖ ≤ t₀ * R' := mul_le_mul htt₀ (hL₂_bound v hv_L₂) (norm_nonneg v) (by positivity)
      _ = δ / 2 := by dsimp [t₀]; field_simp [show R' ≠ 0 by linarith]
  · refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hnotK ⟨?_, ⟨(x, v), hmem, rfl⟩⟩
    exact Metric.self_subset_cthickening L₁ (⟨(x, v), hmem, rfl⟩ : x ∈ L₁)

private lemma tendsto_freeStreamOp_of_compact_in_domain {d : ℕ}
    (Ω V : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω)
    {φ : PhaseSpace d → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ Ω ×ˢ Set.univ) (hφ_mem : MemLp φ 1 (phaseMeasure Ω V)) :
    Tendsto (fun t : ℝ≥0 ↦ freeStreamOp Ω V hΩ (t : ℝ) t.2 (hφ_mem.toLp φ))
      (nhds 0) (nhds (hφ_mem.toLp φ)) := by
  have _ : IsFiniteMeasureOnCompacts (phaseMeasure Ω V) :=
    isFiniteMeasureOnCompacts_phaseMeasure Ω V
  obtain ⟨t₀, K, ht₀, hK, hshift⟩ :=
    freeStreamRaw_eq_shift_of_compact_in_domain hΩ hφ_supp hφ_sub
  obtain ⟨C, hC⟩ := hφ_supp.isCompact.exists_bound_of_continuousOn hφ_cont.continuousOn
  let M : ℝ := 2 * max C 0
  have hφ_bound : ∀ p : PhaseSpace d, ‖φ p‖ ≤ max C 0 := fun p ↦ by
    by_cases hp : p ∈ tsupport φ
    · exact (hC p hp).trans (le_max_left C 0)
    · rw [image_eq_zero_of_notMem_tsupport hp, norm_zero]
      exact le_max_right C 0
  have hint_tendsto :
      Tendsto (fun t : ℝ≥0 ↦ ∫ p, ‖freeStreamRaw Ω (t : ℝ) φ p - φ p‖ ∂phaseMeasure Ω V)
        (nhds 0) (nhds (∫ p, (0 : ℝ) ∂phaseMeasure Ω V)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := K.indicator fun _ ↦ M) ?_ ?_ ?_ ?_
    · filter_upwards [Iio_mem_nhds (show (0 : ℝ≥0) < ⟨t₀, ht₀.le⟩ from ht₀)] with t ht
      exact ((aestronglyMeasurable_freeStreamRaw hΩ t.2 hφ_mem.aestronglyMeasurable).sub
        hφ_mem.aestronglyMeasurable).norm
    · filter_upwards [Iio_mem_nhds (show (0 : ℝ≥0) < ⟨t₀, ht₀.le⟩ from ht₀)] with t ht
      refine Eventually.of_forall fun p ↦ ?_
      have htt₀ : (t : ℝ) ≤ t₀ := le_of_lt ht
      by_cases hpK : p ∈ K
      · simp only [hpK, Set.indicator_of_mem, Real.norm_eq_abs, abs_abs]
        have hshift_eq : freeStreamRaw Ω (t : ℝ) φ p = φ (p.1 - (t : ℝ) • p.2, p.2) :=
          (hshift t.2 htt₀ p).1
        rw [hshift_eq]
        calc |φ (p.1 - (t : ℝ) • p.2, p.2) - φ p|
            ≤ |φ (p.1 - (t : ℝ) • p.2, p.2)| + |φ p| := abs_sub _ _
          _ ≤ max C 0 + max C 0 := add_le_add (hφ_bound _) (hφ_bound _)
          _ = M := by ring
      · simp only [hpK, not_false_eq_true, Set.indicator_of_notMem, norm_norm, norm_le_zero_iff,
          sub_eq_zero]
        exact ((hshift t.2 htt₀ p).2 hpK).1.trans ((hshift t.2 htt₀ p).2 hpK).2.symm
    · exact (integrableOn_const (hs := hK.measure_lt_top.ne)).integrable_indicator
        hK.measurableSet
    · refine Eventually.of_forall fun p ↦ ?_
      have hcont : Continuous (fun t : ℝ≥0 ↦ ‖φ (p.1 - (t : ℝ) • p.2, p.2) - φ p‖) := by
        fun_prop
      have hlim : Tendsto (fun t : ℝ≥0 ↦ ‖φ (p.1 - (t : ℝ) • p.2, p.2) - φ p‖)
          (nhds 0) (nhds 0) := by
        simpa using (hcont.tendsto 0)
      refine hlim.congr' ?_
      filter_upwards [Iio_mem_nhds (show (0 : ℝ≥0) < ⟨t₀, ht₀.le⟩ from ht₀)] with t ht
      have hshift_eq : freeStreamRaw Ω (t : ℝ) φ p = φ (p.1 - (t : ℝ) • p.2, p.2) :=
        (hshift t.2 (le_of_lt ht) p).1
      rw [hshift_eq]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [integral_zero] at hint_tendsto
  refine hint_tendsto.congr fun t ↦ ?_
  rw [MeasureTheory.L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (freeStreamOp Ω V hΩ (t : ℝ) t.2 (hφ_mem.toLp φ)) (hφ_mem.toLp φ),
    freeStreamOp_apply Ω V hΩ (t : ℝ) t.2 (hφ_mem.toLp φ),
    freeStreamRaw_ae_congr hΩ t.2 (MemLp.coeFn_toLp hφ_mem),
    MemLp.coeFn_toLp hφ_mem] with p hsub hop hcongr hφp
  rw [hsub, Pi.sub_apply, hop.trans hcongr, hφp]
  rfl

private lemma exists_compact_in_domain_approx {d : ℕ}
    (Ω V : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω)
    (f : TransportL1 Ω V) {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : PhaseSpace d → ℝ) (_hφ_cont : Continuous φ) (_hφ_supp : HasCompactSupport φ)
      (_hφ_sub : tsupport φ ⊆ Ω ×ˢ Set.univ) (hφ_mem : MemLp φ 1 (phaseMeasure Ω V)),
      ‖f - hφ_mem.toLp φ‖ ≤ ε := by
  have _ : IsFiniteMeasureOnCompacts (phaseMeasure Ω V) :=
    isFiniteMeasureOnCompacts_phaseMeasure Ω V
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨g, hg_supp, hg_sub, hg_cont, hg_mem⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le_of_locallyCompactSpace
      ENNReal.one_ne_top hε2
  let K₀ : Set (EuclideanSpace ℝ (Fin d)) := Prod.fst '' tsupport g
  let K₂ : Set (EuclideanSpace ℝ (Fin d)) := Prod.snd '' tsupport g
  have hK₀ : IsCompact K₀ := hg_supp.isCompact.image continuous_fst
  have hK₂ : IsCompact K₂ := hg_supp.isCompact.image continuous_snd
  obtain ⟨C, hC⟩ := hg_supp.isCompact.exists_bound_of_continuousOn hg_cont.continuousOn
  let M : ℝ := max C 1
  have hM : 1 ≤ M := le_max_right C 1
  have hg_bound : ∀ p, ‖g p‖ ≤ M := fun p ↦ by
    by_cases hp : p ∈ tsupport g
    · exact (hC p hp).trans (le_max_left C 1)
    · rw [image_eq_zero_of_notMem_tsupport hp, norm_zero]
      exact zero_le_one.trans hM
  let η : ℝ := (ε / 2) / (M * ((volume K₂).toReal + 1))
  have hη : 0 < η := by positivity
  have hmeas_lt : volume (Ω ∩ K₀) < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.inter_subset_right) hK₀.measure_lt_top
  obtain ⟨K₁, hK₁_sub, hK₁, hK₁_vol⟩ :=
    (hΩ.measurableSet.inter hK₀.measurableSet).exists_isCompact_lt_add
      hmeas_lt.ne (ENNReal.ofReal_pos.mpr hη).ne'
  have hK₁_Ω : K₁ ⊆ Ω := hK₁_sub.trans Set.inter_subset_left
  obtain ⟨δ, hδ, hball⟩ := exists_radius_staying_in_open hΩ hK₁ hK₁_Ω
  have hcthick_Ω : Metric.cthickening (δ / 2) K₁ ⊆ Ω := by
    intro y hy
    obtain ⟨x, hxK₁, hdist⟩ := Metric.mem_thickening_iff.mp
      (Metric.cthickening_subset_thickening (δ₁ := ⟨δ / 2, by positivity⟩)
        (half_lt_self hδ) K₁ hy)
    exact hball x hxK₁ y hdist
  have hdisj : Disjoint (Metric.thickening (δ / 2) K₁)ᶜ K₁ := by
    rw [Set.disjoint_left]
    intro x hx_out hxK₁
    exact hx_out (Metric.self_subset_thickening (half_pos hδ) K₁ hxK₁)
  obtain ⟨χ, hχ_zero, hχ_one, hχ_range⟩ :=
    exists_continuous_zero_one_of_isClosed
      (isClosed_compl_iff.mpr Metric.isOpen_thickening) hK₁.isClosed hdisj
  let φ : PhaseSpace d → ℝ := fun p ↦ χ p.1 * g p
  have hφ_cont : Continuous φ := (χ.continuous.comp continuous_fst).mul hg_cont
  have hφ_supp : HasCompactSupport φ := hg_supp.mul_left
  have hφ_sub : tsupport φ ⊆ Ω ×ˢ Set.univ := by
    have hsub : tsupport φ ⊆ Metric.cthickening (δ / 2) K₁ ×ˢ Set.univ := by
      refine closure_minimal (fun p hp ↦ ?_) (hK₁.cthickening.isClosed.prod isClosed_univ)
      refine ⟨Metric.thickening_subset_cthickening (δ / 2) K₁ ?_, trivial⟩
      by_contra hp_out
      apply hp
      simp [φ, hχ_zero hp_out]
    exact hsub.trans (Set.prod_mono_left hcthick_Ω)
  have hφ_mem : MemLp φ 1 (phaseMeasure Ω V) :=
    memLp_of_continuous_hasCompactSupport hφ_cont hφ_supp
  refine ⟨φ, hφ_cont, hφ_supp, hφ_sub, hφ_mem, ?_⟩
  have hae_diff :
      (fun p ↦ ‖(g - φ) p‖) ≤ᵐ[phaseMeasure Ω V]
        (fun p ↦ ‖(((Ω ∩ K₀) \ K₁) ×ˢ K₂).indicator (fun _ ↦ M) p‖) := by
    rw [phaseMeasure_eq_restrict]
    refine (ae_restrict_iff' (hΩ.measurableSet.prod MeasurableSet.univ)).mpr ?_
    refine Eventually.of_forall fun ⟨x, v⟩ hΩv ↦ ?_
    have hxΩ : x ∈ Ω := hΩv.1
    by_cases hmem : (x, v) ∈ ((Ω ∩ K₀) \ K₁) ×ˢ K₂
    · simp only [hmem, Set.indicator_of_mem, Pi.sub_apply, Real.norm_eq_abs,
        abs_of_nonneg (zero_le_one.trans hM)]
      have h1 : g (x, v) - φ (x, v) = (1 - χ x) * g (x, v) := by dsimp [φ]; ring
      rw [h1, abs_mul]
      have hχ1 : |1 - χ x| ≤ 1 := by
        rw [abs_le]
        exact ⟨by linarith [(hχ_range x).2], by linarith [(hχ_range x).1]⟩
      exact (mul_le_mul hχ1 (hg_bound (x, v)) (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
    · simp only [hmem, Set.indicator_of_notMem, not_false_eq_true, norm_zero, Pi.sub_apply,
        norm_le_zero_iff, sub_eq_zero]
      by_cases hts : (x, v) ∈ tsupport g
      · have hxK₀ : x ∈ K₀ := ⟨(x, v), hts, rfl⟩
        have hvK₂ : v ∈ K₂ := ⟨(x, v), hts, rfl⟩
        have hxK₁ : x ∈ K₁ := by
          by_contra hxK₁
          exact hmem ⟨⟨⟨hxΩ, hxK₀⟩, hxK₁⟩, hvK₂⟩
        simp [φ, hχ_one hxK₁]
      · simp [φ, image_eq_zero_of_notMem_tsupport hts]
  have hdiff_norm : ‖hg_mem.toLp g - hφ_mem.toLp φ‖ ≤ ε / 2 := by
    rw [← MemLp.toLp_sub, Lp.norm_toLp]
    have heLp : eLpNorm (g - φ) 1 (phaseMeasure Ω V) ≤ ENNReal.ofReal (ε / 2) := by
      calc eLpNorm (g - φ) 1 (phaseMeasure Ω V)
          ≤ eLpNorm ((((Ω ∩ K₀) \ K₁) ×ˢ K₂).indicator fun _ ↦ M) 1 (phaseMeasure Ω V) :=
            eLpNorm_mono_ae (hg_mem.aestronglyMeasurable.sub hφ_mem.aestronglyMeasurable) hae_diff
        _ ≤ ‖M‖ₑ * phaseMeasure Ω V (((Ω ∩ K₀) \ K₁) ×ˢ K₂) ^ (1 : ℝ≥0∞).toReal⁻¹ :=
            (eLpNorm_indicator_const_le (μ := phaseMeasure Ω V) M 1
              (((hΩ.measurableSet.inter hK₀.measurableSet).diff hK₁.measurableSet).prod
                hK₂.measurableSet).nullMeasurableSet).trans_eq (by simp)
        _ = ENNReal.ofReal M *
              (volume.restrict Ω ((Ω ∩ K₀) \ K₁) * volume.restrict V K₂) := by
            rw [ENNReal.toReal_one, inv_one, ENNReal.rpow_one, phaseMeasure_def, Measure.prod_prod,
              Real.eNorm_eq_ofReal (zero_le_one.trans hM)]
        _ ≤ ENNReal.ofReal M * (ENNReal.ofReal η * volume K₂) := by
            gcongr
            · calc volume.restrict Ω ((Ω ∩ K₀) \ K₁) ≤ volume ((Ω ∩ K₀) \ K₁) :=
                    Measure.restrict_apply_le Ω ((Ω ∩ K₀) \ K₁)
                _ ≤ ENNReal.ofReal η := by
                    rw [measure_sdiff hK₁_sub hK₁.nullMeasurableSet hK₁.measure_lt_top.ne]
                    exact tsub_le_iff_left.mpr hK₁_vol.le
            · exact Measure.restrict_le_self
        _ ≤ ENNReal.ofReal (ε / 2) := by
            rw [← ENNReal.ofReal_toReal hK₂.measure_lt_top.ne, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            dsimp [η]
            have hden : 0 < M * ((volume K₂).toReal + 1) := by positivity
            calc M * ((ε / 2) / (M * ((volume K₂).toReal + 1)) * (volume K₂).toReal)
                = (ε / 2) * ((M * (volume K₂).toReal) / (M * ((volume K₂).toReal + 1))) := by
                  ring
              _ ≤ (ε / 2) * 1 := by
                  gcongr
                  rw [div_le_one hden]
                  nlinarith [ENNReal.toReal_nonneg (a := volume K₂)]
              _ = ε / 2 := mul_one _
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  calc ‖f - hφ_mem.toLp φ‖
      ≤ ‖f - hg_mem.toLp g‖ + ‖hg_mem.toLp g - hφ_mem.toLp φ‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / 2 + ε / 2 := by
        refine add_le_add ?_ hdiff_norm
        rw [Lp.norm_def, eLpNorm_congr_ae ((Lp.coeFn_sub f (hg_mem.toLp g)).trans
          (EventuallyEq.rfl.sub (MemLp.coeFn_toLp hg_mem)))]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_sub).trans_eq
          (ENNReal.toReal_ofReal (by positivity))
    _ = ε := add_halves ε

/-- Absorbing-boundary free-streaming contraction $C_0$-semigroup on `TransportL1 Ω V`. -/
def freeStreamSemigroup {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω) :
    TauCeti.Semigroups.ContractionSemigroup (TransportL1 Ω V) where
  toFun t := freeStreamOp Ω V hΩ (t : ℝ) t.2
  map_zero' := freeStreamOp_zero Ω V hΩ
  map_add' s t := freeStreamOp_add Ω V hΩ s.2 t.2
  contracting t := opNorm_freeStreamOp_le Ω V hΩ (t : ℝ) t.2
  continuousAt_zero' f := by
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨φ, hφ_cont, hφ_supp, hφ_sub, hφ_mem, happrox⟩ :=
      exists_compact_in_domain_approx Ω V hΩ f (by positivity : 0 < ε / 3)
    have htend := (Metric.tendsto_nhds.mp
      (tendsto_freeStreamOp_of_compact_in_domain Ω V hΩ hφ_cont hφ_supp hφ_sub hφ_mem))
      (ε / 3) (by positivity)
    filter_upwards [htend] with t ht
    rw [dist_eq_norm] at ht ⊢
    simp only [NNReal.coe_zero, freeStreamOp_zero, ContinuousLinearMap.id_apply]
    have h1 : ‖freeStreamOp Ω V hΩ (t : ℝ) t.2 (f - hφ_mem.toLp φ)‖ ≤ ε / 3 :=
      ((freeStreamOp Ω V hΩ (t : ℝ) t.2).le_opNorm _).trans
        (mul_le_mul (opNorm_freeStreamOp_le Ω V hΩ (t : ℝ) t.2) happrox
          (norm_nonneg _) zero_le_one |>.trans_eq (one_mul _))
    have hdecomp : freeStreamOp Ω V hΩ (t : ℝ) t.2 f - f =
        freeStreamOp Ω V hΩ (t : ℝ) t.2 (f - hφ_mem.toLp φ) +
          (freeStreamOp Ω V hΩ (t : ℝ) t.2 (hφ_mem.toLp φ) - hφ_mem.toLp φ) +
          (hφ_mem.toLp φ - f) := by
      rw [map_sub]; abel
    calc ‖freeStreamOp Ω V hΩ (t : ℝ) t.2 f - f‖
        ≤ ‖freeStreamOp Ω V hΩ (t : ℝ) t.2 (f - hφ_mem.toLp φ) +
              (freeStreamOp Ω V hΩ (t : ℝ) t.2 (hφ_mem.toLp φ) - hφ_mem.toLp φ)‖ +
            ‖hφ_mem.toLp φ - f‖ := by
          rw [hdecomp]; exact norm_add_le _ _
      _ ≤ ‖freeStreamOp Ω V hΩ (t : ℝ) t.2 (f - hφ_mem.toLp φ)‖ +
            ‖freeStreamOp Ω V hΩ (t : ℝ) t.2 (hφ_mem.toLp φ) - hφ_mem.toLp φ‖ +
            ‖f - hφ_mem.toLp φ‖ := by
          rw [norm_sub_rev (hφ_mem.toLp φ) f]
          gcongr
          exact norm_add_le _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring

/-- Pointwise evaluation of `freeStreamSemigroup`. -/
@[simp, grind =] theorem freeStreamSemigroup_apply {d : ℕ}
    (Ω V : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω) (t : ℝ≥0) :
    freeStreamSemigroup Ω V hΩ t = freeStreamOp Ω V hΩ (t : ℝ) t.2 := by
  rfl

/-- Real-time evaluation of `freeStreamSemigroup` for `0 ≤ t`. -/
theorem freeStreamSemigroup_realOperator_of_nonneg {d : ℕ}
    (Ω V : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω) {t : ℝ} (ht : 0 ≤ t) :
    (freeStreamSemigroup Ω V hΩ).realOperator t = freeStreamOp Ω V hΩ t ht := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
  simp only [TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    freeStreamSemigroup_apply, Real.coe_toNNReal t ht]

/-- `freeStreamSemigroup` preserves nonnegativity for all `0 ≤ t`. -/
theorem freeStreamSemigroup_nonneg {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : IsOpen Ω) {t : ℝ} (ht : 0 ≤ t) {f : TransportL1 Ω V} (hf : 0 ≤ f) :
    0 ≤ (freeStreamSemigroup Ω V hΩ).realOperator t f := by
  rw [freeStreamSemigroup_realOperator_of_nonneg Ω V hΩ ht]
  exact freeStreamOp_nonneg Ω V hΩ t ht hf

/-- Mass-contraction inequality for `freeStreamSemigroup` on nonnegative densities. -/
theorem integral_freeStreamSemigroup_le {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : IsOpen Ω) {t : ℝ} (ht : 0 ≤ t) {f : TransportL1 Ω V} (hf : 0 ≤ f) :
    ∫ p, (freeStreamSemigroup Ω V hΩ).realOperator t f p ∂phaseMeasure Ω V ≤
      ∫ p, f p ∂phaseMeasure Ω V := by
  rw [freeStreamSemigroup_realOperator_of_nonneg Ω V hΩ ht]
  exact integral_freeStreamOp_le Ω V hΩ t ht hf

end FreeStreaming

/-! ### Classical Directional-Derivative Generator Bridge -/

section GeneratorBridge

/-- Classical transport drift `-v · ∇_x φ(x, v)` expressed via the spatial Fréchet
derivative `-(fderiv ℝ φ (x, v) (v, 0))`. -/
@[expose] def transportDrift {d : ℕ} (φ : PhaseSpace d → ℝ) (p : PhaseSpace d) : ℝ :=
  -(fderiv ℝ φ p (p.2, 0))

/-- Defining identity for `transportDrift`. -/
theorem transportDrift_def {d : ℕ} (φ : PhaseSpace d → ℝ) (p : PhaseSpace d) :
    transportDrift φ p = -(fderiv ℝ φ p (p.2, 0)) := rfl

/-- On differentiable test functions, `transportDrift φ (x, v)` agrees with the Euclidean inner
product `-⟪v, ∇_x φ(x, v)⟫`. -/
theorem transportDrift_eq_neg_inner_gradient {d : ℕ} {φ : PhaseSpace d → ℝ}
    {x v : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ (x, v)) :
    transportDrift φ (x, v) = -inner ℝ v (gradient (fun y ↦ φ (y, v)) x) := by
  have h_embed : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (y, v))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod 0) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const v x)
  have h_comp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ φ (y, v))
      ((fderiv ℝ φ (x, v)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod 0)) x :=
    hφ.hasFDerivAt.comp x h_embed
  have h_fderiv : fderiv ℝ (fun y ↦ φ (y, v)) x v = fderiv ℝ φ (x, v) (v, 0) := by
    rw [h_comp.fderiv]; simp
  rw [transportDrift_def, ← h_fderiv, inner_gradient_right, RCLike.conj_to_real]

private lemma tendsto_quotient_freeStreamOp_of_contDiff {d : ℕ}
    (Ω V : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω)
    {φ : PhaseSpace d → ℝ} (hφ_diff : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ Ω ×ˢ Set.univ) :
    ∃ (hφ_mem : MemLp φ 1 (phaseMeasure Ω V))
      (hdrift_mem : MemLp (transportDrift φ) 1 (phaseMeasure Ω V)),
      Tendsto
        (fun t : ℝ ↦ (1 / t) •
          ((freeStreamSemigroup Ω V hΩ).realOperator t (hφ_mem.toLp φ) - hφ_mem.toLp φ))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (hdrift_mem.toLp (transportDrift φ))) := by
  have _ : IsFiniteMeasureOnCompacts (phaseMeasure Ω V) :=
    isFiniteMeasureOnCompacts_phaseMeasure Ω V
  have hφ_mem : MemLp φ 1 (phaseMeasure Ω V) :=
    memLp_of_continuous_hasCompactSupport hφ_diff.continuous hφ_supp
  have hfderiv_cont : Continuous (fderiv ℝ φ) := hφ_diff.continuous_fderiv one_ne_zero
  have hdrift_cont : Continuous (transportDrift φ) :=
    (hfderiv_cont.clm_apply (continuous_snd.prodMk continuous_const)).neg
  have hdrift_supp : HasCompactSupport (transportDrift φ) := by
    refine HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact fun p hp ↦ ?_
    by_contra hnot
    have hzero : ∀ᶠ q in nhds p, φ q = 0 := by
      have hopen : IsOpen (tsupport φ)ᶜ := isOpen_compl_iff.mpr (isClosed_tsupport (f := φ))
      filter_upwards [hopen.mem_nhds hnot] with q hq
      exact image_eq_zero_of_notMem_tsupport hq
    have hf0 : fderiv ℝ φ p = 0 :=
      (Filter.EventuallyEq.fderiv_eq hzero).trans (fderiv_const_apply 0)
    exact hp (by simp [transportDrift_def, hf0])
  have hdrift_mem : MemLp (transportDrift φ) 1 (phaseMeasure Ω V) :=
    memLp_of_continuous_hasCompactSupport hdrift_cont hdrift_supp
  refine ⟨hφ_mem, hdrift_mem, ?_⟩
  obtain ⟨t₀, K, ht₀, hK, hshift⟩ :=
    freeStreamRaw_eq_shift_of_compact_in_domain hΩ hφ_supp hφ_sub
  let L₂ : Set (EuclideanSpace ℝ (Fin d)) := Prod.snd '' tsupport φ
  have hL₂ : IsCompact L₂ := hφ_supp.isCompact.image continuous_snd
  obtain ⟨R, hR⟩ := hL₂.exists_bound_of_continuousOn continuous_norm.continuousOn
  let R' : ℝ := max R 1
  have hR' : 1 ≤ R' := le_max_right R 1
  have hL₂_bound : ∀ v ∈ L₂, ‖v‖ ≤ R' := fun v hv ↦ by
    have hv' := hR v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg v)] at hv'
    exact hv'.trans (le_max_left R 1)
  have hdiff_all : ∀ p : PhaseSpace d, DifferentiableAt ℝ φ p :=
    fun p ↦ hφ_diff.differentiable one_ne_zero p
  have hunif : UniformContinuous (transportDrift φ) :=
    hdrift_supp.uniformContinuous_of_continuous hdrift_cont
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := ε / ((phaseMeasure Ω V K).toReal + 1)
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuous_iff.mp hunif η hη
  have hmem_nhds : Set.Ioo (0 : ℝ) (min t₀ (δ / (2 * R'))) ∈ nhdsWithin 0 (Set.Ioi 0) :=
    Ioo_mem_nhdsGT (lt_min ht₀ (by positivity))
  filter_upwards [hmem_nhds] with t ht
  have ht0 : 0 < t := ht.1
  let ht_nonneg : 0 ≤ t := ht0.le
  rw [Real.dist_eq, sub_zero, abs_norm, MeasureTheory.L1.norm_eq_integral_norm,
    freeStreamSemigroup_realOperator_of_nonneg Ω V hΩ ht_nonneg]
  let diffLp : TransportL1 Ω V :=
    (1 / t) • (freeStreamOp Ω V hΩ t ht_nonneg (hφ_mem.toLp φ) - hφ_mem.toLp φ) -
      hdrift_mem.toLp (transportDrift φ)
  have hae_bound :
      (fun p : PhaseSpace d ↦ ‖(diffLp : PhaseSpace d → ℝ) p‖)
        ≤ᵐ[phaseMeasure Ω V] K.indicator fun _ ↦ η := by
    filter_upwards [Lp.coeFn_sub
        ((1 / t) • (freeStreamOp Ω V hΩ t ht_nonneg (hφ_mem.toLp φ) - hφ_mem.toLp φ))
        (hdrift_mem.toLp (transportDrift φ)),
      Lp.coeFn_smul (1 / t)
        (freeStreamOp Ω V hΩ t ht_nonneg (hφ_mem.toLp φ) - hφ_mem.toLp φ),
      Lp.coeFn_sub (freeStreamOp Ω V hΩ t ht_nonneg (hφ_mem.toLp φ)) (hφ_mem.toLp φ),
      freeStreamOp_apply Ω V hΩ t ht_nonneg (hφ_mem.toLp φ),
      freeStreamRaw_ae_congr hΩ ht_nonneg (MemLp.coeFn_toLp hφ_mem),
      MemLp.coeFn_toLp hφ_mem, MemLp.coeFn_toLp hdrift_mem]
      with p h1 h2 h3 hop hcongr hφp hdp
    have hp_eq : (diffLp : PhaseSpace d → ℝ) p =
        (1 / t) * (freeStreamRaw Ω t φ p - φ p) - transportDrift φ p := by
      calc (diffLp : PhaseSpace d → ℝ) p
          = (1 / t) * ((freeStreamOp Ω V hΩ t ht_nonneg (hφ_mem.toLp φ) : PhaseSpace d → ℝ) p -
              (hφ_mem.toLp φ : PhaseSpace d → ℝ) p) -
              (hdrift_mem.toLp (transportDrift φ) : PhaseSpace d → ℝ) p := by
            rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.sub_apply]
        _ = (1 / t) * (freeStreamRaw Ω t φ p - φ p) - transportDrift φ p := by
            rw [hop.trans hcongr, hφp, hdp]
    rw [hp_eq]
    have htt₀ : t ≤ t₀ := (le_of_lt ht.2).trans (min_le_left _ _)
    by_cases hpK : p ∈ K
    · simp only [hpK, Set.indicator_of_mem, Real.norm_eq_abs]
      rw [(hshift ht_nonneg htt₀ p).1]
      by_cases hpL₂ : p.2 ∈ L₂
      · have hline_deriv : ∀ s : ℝ,
            HasDerivAt (fun u : ℝ ↦ φ (p.1 - u • p.2, p.2))
              (transportDrift φ (p.1 - s • p.2, p.2)) s := by
          intro s
          have hγ : HasDerivAt (fun u : ℝ ↦ (p.1 - u • p.2, p.2)) (-p.2, 0) s := by
            have h1' : HasDerivAt (fun u : ℝ ↦ p.1 - u • p.2) (-p.2) s := by
              simpa using ((hasDerivAt_id s).smul_const p.2).const_sub p.1
            exact h1'.prodMk (hasDerivAt_const s p.2)
          have hcomp := (hdiff_all (p.1 - s • p.2, p.2)).hasFDerivAt.comp_hasDerivAt s hγ
          convert hcomp using 1
          · rfl
          · simp only [transportDrift_def]
            rw [← ContinuousLinearMap.map_neg, Prod.neg_mk, neg_zero]
        have hpath_cont : Continuous (fun s : ℝ ↦ (p.1 - s • p.2, p.2)) := by fun_prop
        have hint_path : IntervalIntegrable
            (fun s : ℝ ↦ transportDrift φ (p.1 - s • p.2, p.2)) volume 0 t :=
          (hdrift_cont.comp hpath_cont).intervalIntegrable 0 t
        have hftc : φ (p.1 - t • p.2, p.2) - φ p =
            ∫ s in (0 : ℝ)..t, transportDrift φ (p.1 - s • p.2, p.2) := by
          have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hline_deriv s) hint_path
          simpa using this.symm
        have hdiff_int : (1 / t) * (φ (p.1 - t • p.2, p.2) - φ p) - transportDrift φ p =
            (1 / t) * ∫ s in (0 : ℝ)..t,
              (transportDrift φ (p.1 - s • p.2, p.2) - transportDrift φ p) := by
          rw [hftc, intervalIntegral.integral_sub hint_path intervalIntegrable_const,
            intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          field_simp [ht0.ne']
        rw [hdiff_int, abs_mul, abs_of_pos (one_div_pos.mpr ht0)]
        have hint_le : |∫ s in (0 : ℝ)..t,
              (transportDrift φ (p.1 - s • p.2, p.2) - transportDrift φ p)| ≤ η * t := by
          rw [← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_).trans_eq
            (by rw [sub_zero, abs_of_pos ht0])
          rw [Set.uIoc_of_le ht0.le] at hs
          rw [Real.norm_eq_abs]
          refine (hδ_unif ?_).le
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
          dsimp only
          rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1.le]
          calc s * ‖p.2‖ ≤ t * R' :=
                mul_le_mul hs.2 (hL₂_bound p.2 hpL₂) (norm_nonneg p.2) ht_nonneg
            _ < (δ / (2 * R')) * R' :=
                mul_lt_mul_of_pos_right (lt_of_lt_of_le ht.2 (min_le_right _ _)) (by positivity)
            _ = δ / 2 := by field_simp [show R' ≠ 0 by linarith]
            _ < δ := half_lt_self hδ
        calc (1 / t) * |∫ s in (0 : ℝ)..t,
                (transportDrift φ (p.1 - s • p.2, p.2) - transportDrift φ p)|
            ≤ (1 / t) * (η * t) := mul_le_mul_of_nonneg_left hint_le (by positivity)
          _ = η := by field_simp [ht0.ne']
      · have hzero_line : ∀ s : ℝ, φ (p.1 - s • p.2, p.2) = 0 := fun s ↦
          image_eq_zero_of_notMem_tsupport fun hmem ↦ hpL₂ ⟨(p.1 - s • p.2, p.2), hmem, rfl⟩
        have hd0 : transportDrift φ p = 0 := by
          have hzero_nhds : ∀ᶠ q in nhds p, φ q = 0 := by
            have hopen : IsOpen (tsupport φ)ᶜ := isOpen_compl_iff.mpr (isClosed_tsupport (f := φ))
            filter_upwards [hopen.mem_nhds fun hmem ↦ hpL₂ ⟨p, hmem, rfl⟩] with q hq
            exact image_eq_zero_of_notMem_tsupport hq
          have hf0 : fderiv ℝ φ p = 0 :=
            (Filter.EventuallyEq.fderiv_eq hzero_nhds).trans (fderiv_const_apply 0)
          simp [transportDrift_def, hf0]
        have h0 := hzero_line 0
        simp only [zero_smul, sub_zero] at h0
        simp [hzero_line t, h0, hd0, hη.le]
    · obtain ⟨h0a, h0b⟩ := (hshift ht_nonneg htt₀ p).2 hpK
      have hd0 : transportDrift φ p = 0 := by
        have hzero_nhds : ∀ᶠ q in nhds p, φ q = 0 := by
          filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hpK] with q hq
          exact ((hshift ht_nonneg htt₀ q).2 hq).2
        have hf0 : fderiv ℝ φ p = 0 :=
          (Filter.EventuallyEq.fderiv_eq hzero_nhds).trans (fderiv_const_apply 0)
        simp [transportDrift_def, hf0]
      simp [hpK, h0a, h0b, hd0]
  calc ∫ p, ‖(diffLp : PhaseSpace d → ℝ) p‖ ∂phaseMeasure Ω V
      ≤ ∫ p, K.indicator (fun _ ↦ η) p ∂phaseMeasure Ω V :=
        integral_mono_ae
          (memLp_one_iff_integrable.mp (Lp.memLp diffLp)).norm
          ((integrableOn_const (hs := hK.measure_lt_top.ne)).integrable_indicator hK.measurableSet)
          hae_bound
    _ = η * (phaseMeasure Ω V K).toReal := by
        rw [integral_indicator hK.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]
        rfl
    _ < ε := by
        dsimp [η]
        have hden : 0 < (phaseMeasure Ω V K).toReal + 1 := by positivity
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
        nlinarith [ENNReal.toReal_nonneg (a := phaseMeasure Ω V K)]

/-- Any $C^1$ test function `φ` with compact support inside `Ω ×ˢ Set.univ` belongs to the
domain of the free-streaming generator. -/
theorem mem_domain_freeStreamSemigroup_of_contDiff {d : ℕ}
    (Ω V : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω)
    {φ : PhaseSpace d → ℝ} (hφ_diff : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ Ω ×ˢ Set.univ)
    (hφ_mem : MemLp φ 1 (phaseMeasure Ω V)) :
    hφ_mem.toLp φ ∈ (freeStreamSemigroup Ω V hΩ).toStronglyContinuousSemigroup.domain := by
  obtain ⟨hφ_mem', hdrift_mem, htend⟩ :=
    tendsto_quotient_freeStreamOp_of_contDiff Ω V hΩ hφ_diff hφ_supp hφ_sub
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.mem_domain_iff_tendsto]
  refine ⟨hdrift_mem.toLp (transportDrift φ), ?_⟩
  convert htend using 1

/-- **Classical directional-derivative generator bridge (eq. `(3)`)**: on any $C^1$ test
function `φ` with compact support inside `Ω ×ˢ Set.univ`, the generator of `freeStreamSemigroup`
acts by `-v · ∇_x φ(x, v)`. -/
theorem generator_freeStreamSemigroup_of_contDiff {d : ℕ}
    (Ω V : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω)
    {φ : PhaseSpace d → ℝ} (hφ_diff : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ Ω ×ˢ Set.univ)
    (hφ_mem : MemLp φ 1 (phaseMeasure Ω V))
    (hdrift_mem : MemLp (transportDrift φ) 1 (phaseMeasure Ω V)) :
    (freeStreamSemigroup Ω V hΩ).toStronglyContinuousSemigroup.generator
        ⟨hφ_mem.toLp φ, by
          rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
          exact mem_domain_freeStreamSemigroup_of_contDiff Ω V hΩ hφ_diff hφ_supp hφ_sub hφ_mem⟩ =
      hdrift_mem.toLp (transportDrift φ) := by
  obtain ⟨hφ_mem', hdrift_mem', htend⟩ :=
    tendsto_quotient_freeStreamOp_of_contDiff Ω V hΩ hφ_diff hφ_supp hφ_sub
  have hgen := (freeStreamSemigroup Ω V hΩ).toStronglyContinuousSemigroup.generator_eq_of_tendsto
    (mem_domain_freeStreamSemigroup_of_contDiff Ω V hΩ hφ_diff hφ_supp hφ_sub hφ_mem') htend
  convert hgen using 1

end GeneratorBridge

end Papers.arxiv_2206_12249
