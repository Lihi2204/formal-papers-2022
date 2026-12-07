module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Molinarolo, "Existence of
   solutions for a singularly perturbed nonlinear non-autonomous transmission problem",
   arXiv:2211.12533, https://arxiv.org/abs/2211.12533. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Analytic.StarShapedIntegral
public import PaperLib.Analysis.PDE.HarmonicLayerPotential.SchauderTheory
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

import Mathlib.MeasureTheory.Integral.Bochner.Set
import PaperLib.Analysis.PDE.SchauderLayerFoundation.AdjointCompactness
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartGeometry
import PaperLib.Analysis.PDE.SchauderLayerFoundation.DomainComponentDecomposition
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ExteriorGreenRepresentation
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.Normed.Module.Ball.Exterior

/-!
# Classical Potential Theory (Section 3) and Appendix (Section 9)

This module formalizes the classical harmonic layer-potential theorems of Section 3
(Theorems 3.4–3.7) and the Banach-space real-analyticity and Pettis-integral results of
Section 9 (Definitions 9.1–9.2, Theorem 9.3) of Riccardo Molinarolo, *Existence of solutions for
a singularly perturbed nonlinear non-autonomous transmission problem* (`arXiv:2211.12533v1`), on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2211_12533.singleAndDoubleLayer_properties_singleLayer`,
  `Papers.arxiv_2211_12533.singleAndDoubleLayer_properties_doubleLayerAndGreen` (Theorem 3.4).
* `Papers.arxiv_2211_12533.doubleLayerBoundary_isCompact` (Theorem 3.5).
* `Papers.arxiv_2211_12533.doubleLayerHalfAdd_ker_iff`,
  `Papers.arxiv_2211_12533.doubleLayerHalfSub_ker_iff`,
  `Papers.arxiv_2211_12533.exists_component_decomposition_and_doubleLayerHalf_ker` (Theorem 3.6).
* `Papers.arxiv_2211_12533.doubleLayerHalfId_isFredholm_index_zero`,
  `Papers.arxiv_2211_12533.adjointDoubleLayerPerturbCLE` (Theorem 3.7).
* `Papers.arxiv_2211_12533.realAnalytic_iff_multilinear_series`,
  `Papers.arxiv_2211_12533.hasIntervalPettisIntegral_iff_dual`,
  `Papers.arxiv_2211_12533.pettisIntegral_starShaped_analytic` (Definitions 9.1–9.2, Theorem 9.3).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_12533

open Filter HolderPotential InnerProductSpace MeasureTheory Metric Set Topology
open PaperLib.Analysis.PDE.SchauderLayerFoundation (
  finite_connectedComponents_interior_and_compl_closure
  disjoint_frontier_connectedComponent_compl_closure
  disjoint_frontier_connectedComponent_interior
  isBoundedCkHolderDomain_connectedComponent_compl_closure
  isBoundedCkHolderDomain_connectedComponent_interior)
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

section ClassicalPotentialAndAppendix

/-- **Theorem 3.4(i)–(iv)** (`arXiv:2211.12533v1`): single-layer harmonicity away
from `∂Ω` and at infinity, `C^{1,α}` interior and exterior-shell continuity, interior and exterior
normal-derivative jump relations, and `V_Ω : C^{0,α}(∂Ω) ≃L[ℝ] C^{1,α}(∂Ω)`. -/
theorem singleAndDoubleLayer_properties_singleLayer {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    (∀ μ : TauCeti.HolderSpace α (frontier Ω) ℝ,
      HarmonicOnNhd (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w)) (frontier Ω)ᶜ ∧
      IsHarmonicAtInfinity (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w))) ∧
    (∀ (μ : TauCeti.HolderSpace α (frontier Ω) ℝ) (z : closure Ω),
      singleLayerPlusCLM hn hα₀ hα₁ hΩ μ z =
        singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w) z.1) ∧
    (∀ {R : ℝ} (hR : 0 < R) (hcl : closure Ω ⊆ Metric.ball 0 R)
        (μ : TauCeti.HolderSpace α (frontier Ω) ℝ)
        (z : closure (Metric.ball 0 R \ closure Ω)),
      singleLayerMinusShellCLM hn hα₀ hα₁ hΩ hR hcl μ z =
        singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w) z.1) ∧
    (∀ (μ : TauCeti.HolderSpace α (frontier Ω) ℝ) (z : frontier Ω),
      HarmonicClosureC1Holder.normalDerivCLM hΩ (singleLayerPlusCLM hn hα₀ hα₁ hΩ μ) z =
        -(2 : ℝ)⁻¹ * μ z + adjointDoubleLayerCLM hn hα₀ hα₁ hΩ μ z) ∧
    (∀ {R : ℝ} (hR : 0 < R) (hcl : closure Ω ⊆ Metric.ball 0 R)
        (μ : TauCeti.HolderSpace α (frontier Ω) ℝ) (z : frontier Ω),
      (singleLayerMinusShellCLM hn hα₀ hα₁ hΩ hR hcl μ).gradHolder
          ⟨z.1, frontier_subset_closure
            ((frontier_sdiff_closure_of_isC1Domain
              (TauCeti.PDE.isC1Domain_ball (by omega) 0 hR)
              (isC1Domain_of_isBoundedCkHolderDomain hΩ) hcl).symm ▸ Set.mem_union_right _ z.2)⟩
          (TauCeti.PDE.c1OutwardNormal (by omega) Ω z.1) =
        (2 : ℝ)⁻¹ * μ z + adjointDoubleLayerCLM hn hα₀ hα₁ hΩ μ z) ∧
    (∀ (μ : TauCeti.HolderSpace α (frontier Ω) ℝ) (z : frontier Ω),
      singleLayerBoundaryCLE hn hα₀ hα₁ hΩ μ z =
        singleLayerBoundaryOp Ω (extFrontierFun Ω fun w ↦ μ w) z.1) := by
  refine ⟨fun μ ↦ ⟨singleLayer_harmonicOnNhd hn hα₀ hα₁ hΩ μ,
      singleLayer_isHarmonicAtInfinity hn hα₀ hα₁ hΩ μ⟩,
    singleLayerPlusCLM_apply hn hα₀ hα₁ hΩ,
    fun hR hcl μ z ↦ by rw [singleLayerMinusShellCLM_apply],
    normalDeriv_singleLayerPlusCLM hn hα₀ hα₁ hΩ,
    fun {R} hR hcl μ z ↦ ?_,
    singleLayerBoundaryCLE_apply hn hα₀ hα₁ hΩ⟩
  have hΩsh := isBoundedCkHolderDomain_sdiff_closure
    (TauCeti.PDE.isBoundedCkHolderDomain_ball (by omega) le_rfl hα₀.le hα₁.le hR 0) hΩ hcl
  have hnd := normalDeriv_singleLayerMinusShellCLM hn hα₀ hα₁ hΩ hR hcl hΩsh μ z
  have hnorm_neg :
      TauCeti.PDE.c1OutwardNormal (by omega : 0 < n) (Metric.ball 0 R \ closure Ω) z.1 =
        -TauCeti.PDE.c1OutwardNormal (by omega : 0 < n) Ω z.1 :=
    c1OutwardNormal_sdiff_closure_inner (TauCeti.PDE.isC1Domain_ball (by omega) 0 hR)
      (isC1Domain_of_isBoundedCkHolderDomain hΩ) hcl z.2
  rw [HarmonicClosureC1Holder.normalDerivCLM_apply, hnorm_neg, map_neg] at hnd
  linarith

/-- **Theorem 3.4(v)–(viii)** (`arXiv:2211.12533v1`): double-layer harmonicity,
interior and exterior jump formulas, normal-derivative matching across `∂Ω`, and Green's
representation formula. -/
theorem singleAndDoubleLayer_properties_doubleLayerAndGreen {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    (∀ μ : BoundaryC1Holder α Ω,
      HarmonicOnNhd (doubleLayerPotential (by omega) Ω (extFrontierFun Ω fun w ↦ μ w))
        (frontier Ω)ᶜ ∧
      IsHarmonicAtInfinity (doubleLayerPotential (by omega) Ω (extFrontierFun Ω fun w ↦ μ w))) ∧
    (∀ μ : BoundaryC1Holder α Ω,
      HarmonicClosureC1Holder.boundaryTraceCLM hΩ (doubleLayerPlusCLM hn hα₀ hα₁ hΩ μ) =
        (2 : ℝ)⁻¹ • μ + doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ μ) ∧
    (∀ {R : ℝ} (hR : 0 < R) (hcl : closure Ω ⊆ Metric.ball 0 R)
        (hΩsh : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) (Metric.ball 0 R \ closure Ω))
        (μ : BoundaryC1Holder α Ω),
      (∀ z : closure (Metric.ball 0 R \ closure Ω), z.1 ∈ (closure Ω)ᶜ →
        doubleLayerMinusShellCLM hn hα₀ hα₁ hΩ hR hcl hΩsh μ z =
          doubleLayerPotential (by omega) Ω (extFrontierFun Ω fun w ↦ μ w) z.1) ∧
      (∀ (z : closure (Metric.ball 0 R \ closure Ω)) (hz : z.1 ∈ frontier Ω),
        doubleLayerMinusShellCLM hn hα₀ hα₁ hΩ hR hcl hΩsh μ z =
          -(2 : ℝ)⁻¹ * μ ⟨z.1, hz⟩ + doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ μ ⟨z.1, hz⟩) ∧
      (∀ z : frontier Ω,
        (doubleLayerMinusShellCLM hn hα₀ hα₁ hΩ hR hcl hΩsh μ).gradHolder
            ⟨z.1, frontier_subset_closure
              ((frontier_sdiff_closure_of_isC1Domain
                (TauCeti.PDE.isC1Domain_ball (by omega) 0 hR)
                (isC1Domain_of_isBoundedCkHolderDomain hΩ) hcl).symm ▸ Set.mem_union_right _ z.2)⟩
            (TauCeti.PDE.c1OutwardNormal (by omega) Ω z.1) =
          HarmonicClosureC1Holder.normalDerivCLM hΩ (doubleLayerPlusCLM hn hα₀ hα₁ hΩ μ) z)) ∧
    (∀ (u : HarmonicClosureC1Holder α Ω) (x : EuclideanSpace ℝ (Fin n)),
      let wv := doubleLayerPotential (by omega) Ω
          (extFrontierFun Ω fun z ↦ HarmonicClosureC1Holder.boundaryTraceCLM hΩ u z) x -
        singleLayerPotential Ω
          (extFrontierFun Ω fun z ↦ HarmonicClosureC1Holder.normalDerivCLM hΩ u z) x
      (∀ hx : x ∈ Ω, wv = u ⟨x, subset_closure hx⟩) ∧
      (∀ hx : x ∈ frontier Ω, wv = (2 : ℝ)⁻¹ * u ⟨x, frontier_subset_closure hx⟩) ∧
      (x ∈ (closure Ω)ᶜ → wv = 0)) := by
  refine ⟨fun μ ↦ ⟨doubleLayer_harmonicOnNhd hn hα₀ hα₁ hΩ μ,
      doubleLayer_isHarmonicAtInfinity hn hα₀ hα₁ hΩ μ⟩,
    boundaryTrace_doubleLayerPlusCLM hn hα₀ hα₁ hΩ,
    fun {R} hR hcl hΩsh μ ↦ ⟨fun _ hz ↦
        doubleLayerMinusShellCLM_apply_of_compl_closure hn hα₀ hα₁ hΩ hR hcl hΩsh μ hz,
      fun _ hz ↦ doubleLayerMinusShellCLM_apply_of_frontier hn hα₀ hα₁ hΩ hR hcl hΩsh μ hz,
      fun z ↦ ?_⟩,
    fun u _x ↦ ⟨fun hx ↦ greenRepresentation_interior hn hα₀ hα₁ hΩ u hx,
      fun hx ↦ greenRepresentation_frontier hn hα₀ hα₁ hΩ u hx,
      fun hx ↦ greenRepresentation_exterior hn hα₀ hα₁ hΩ u hx⟩⟩
  have hjump :=
    normalDeriv_doubleLayerPlus_add_doubleLayerMinusShell hn hα₀ hα₁ hΩ hR hcl hΩsh μ z
  have hnorm_neg :
      TauCeti.PDE.c1OutwardNormal (by omega : 0 < n) (Metric.ball 0 R \ closure Ω) z.1 =
        -TauCeti.PDE.c1OutwardNormal (by omega : 0 < n) Ω z.1 :=
    c1OutwardNormal_sdiff_closure_inner (TauCeti.PDE.isC1Domain_ball (by omega) 0 hR)
      (isC1Domain_of_isBoundedCkHolderDomain hΩ) hcl z.2
  rw [HarmonicClosureC1Holder.normalDerivCLM_apply hΩsh, hnorm_neg, map_neg] at hjump
  linarith

/-- **Theorem 3.5** (`arXiv:2211.12533v1`): compactness of
`W_{∂Ω} : C^{1,α}(∂Ω) →L[ℝ] C^{1,α}(∂Ω)`. -/
theorem doubleLayerBoundary_isCompact {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    IsCompactOperator (doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ) :=
  isCompactOperator_doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ

private lemma exists_shell_domain {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ R : ℝ, 0 < R ∧ closure Ω ⊆ Metric.ball 0 R ∧
      TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) (Metric.ball 0 R \ closure Ω) := by
  obtain ⟨R, hR, hcl⟩ :=
    PaperLib.Analysis.PDE.SchauderLayerFoundation.exists_ball_containing_closure hΩ.isBounded
  exact ⟨R, hR, hcl, isBoundedCkHolderDomain_sdiff_closure
    (TauCeti.PDE.isBoundedCkHolderDomain_ball (by omega : 2 ≤ n) le_rfl hα₀.le hα₁.le hR 0) hΩ hcl⟩

private lemma mem_frontier_ball_sdiff {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 3 ≤ n) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {R : ℝ} (hR : 0 < R)
    (hcl : closure Ω ⊆ Metric.ball 0 R) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    x ∈ frontier (Metric.ball 0 R \ closure Ω) :=
  (frontier_sdiff_closure_of_isC1Domain (TauCeti.PDE.isC1Domain_ball (by omega) 0 hR)
    (isC1Domain_of_isBoundedCkHolderDomain hΩ) hcl).symm ▸ Set.mem_union_right _ hx

private lemma eq_const_on_closure_of_eqOn {n : ℕ} {α : ℝ≥0}
    {V S : Set (EuclideanSpace ℝ (Fin n))} (w : HarmonicClosureC1Holder α V) (hSV : S ⊆ V)
    {c : ℝ} (hw : ∀ y (hy : y ∈ S), w ⟨y, subset_closure (hSV hy)⟩ = c)
    {z : closure V} (hz : z.1 ∈ closure S) : w z = c := by
  by_contra hne
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    w.toClosureC1Holder.valHolder.continuous.continuousAt
    |w z - c| (abs_pos.mpr (sub_ne_zero.mpr hne))
  obtain ⟨y, hyS, hyd⟩ := Metric.mem_closure_iff.mp hz δ hδ
  have hd := hball (x := ⟨y, subset_closure (hSV hyS)⟩)
    (by simpa [Subtype.dist_eq, dist_comm] using hyd)
  simp only [ClosureC1Holder.valHolder_apply,
    HarmonicClosureC1Holder.toClosureC1Holder_apply] at hd
  rw [hw y hyS, Real.dist_eq, abs_sub_comm] at hd
  exact (lt_irrefl _ hd).elim

private lemma gradHolder_eq_zero_of_eqOn_open {n : ℕ} {α : ℝ≥0}
    {V : Set (EuclideanSpace ℝ (Fin n))} (w : HarmonicClosureC1Holder α V)
    (hgrad : ∀ y (hy : y ∈ V), w.gradHolder ⟨y, subset_closure hy⟩ = 0)
    (z : closure V) : w.gradHolder z = 0 := by
  by_contra hne
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    w.gradHolder.continuous.continuousAt
    ‖w.gradHolder z‖ (norm_pos_iff.mpr hne)
  obtain ⟨y, hyV, hyd⟩ := Metric.mem_closure_iff.mp z.2 δ hδ
  have hd := hball (x := ⟨y, subset_closure hyV⟩)
    (by simpa [Subtype.dist_eq, dist_comm] using hyd)
  rw [hgrad y hyV, dist_zero_left] at hd
  exact (lt_irrefl _ hd).elim

private lemma eqOn_zero_of_continuousOn_ae_eq_zero {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : IsOpen s)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f s)
    (hae : f =ᵐ[volume.restrict s] 0) : ∀ x ∈ s, f x = 0 :=
  Measure.eqOn_open_of_ae_eq hae hs hf continuousOn_const

private lemma isHarmonicAtInfinity_of_eqOn_compl_closedBall {n : ℕ}
    {u f : EuclideanSpace ℝ (Fin n) → ℝ} {R : ℝ} (hR : 0 < R)
    (hu : IsHarmonicAtInfinity u) (heq : ∀ x, R < ‖x‖ → f x = u x) : IsHarmonicAtInfinity f := by
  obtain ⟨v, hv_harm, hv_eq⟩ := isHarmonicAtInfinity_iff.mp hu
  refine isHarmonicAtInfinity_iff.mpr ⟨v, hv_harm, ?_⟩
  filter_upwards [hv_eq, nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (inv_pos.mpr hR)),
    self_mem_nhdsWithin] with y hyv hyb hy_ne
  have hy0 : y ≠ 0 := mem_compl_singleton_iff.mp hy_ne
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hR_lt : R < ‖(‖y‖ ^ 2)⁻¹ • y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), sq, mul_inv, mul_assoc,
      inv_mul_cancel₀ hyn.ne', mul_one]
    exact (lt_inv_comm₀ hyn hR).mp (by simpa [Metric.mem_ball, dist_zero_right] using hyb)
  rw [hyv, InnerProductSpace.kelvinTransform_eq_smul_inv_norm_sq u hy0,
    InnerProductSpace.kelvinTransform_eq_smul_inv_norm_sq f hy0, heq _ hR_lt]

private lemma toClosureC1Holder_constCLM {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (c : ℝ) :
    (HarmonicClosureC1Holder.constCLM (α := α) (U := Ω) c).toClosureC1Holder =
      ClosureC1Holder.constCLM c := by
  apply ClosureC1Holder.ext; intro w
  rw [HarmonicClosureC1Holder.toClosureC1Holder_apply, HarmonicClosureC1Holder.constCLM_apply,
    ClosureC1Holder.constCLM_apply]

private lemma normalDerivCLM_constCLM {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (c : ℝ) :
    HarmonicClosureC1Holder.normalDerivCLM hΩ (HarmonicClosureC1Holder.constCLM c) = 0 := by
  apply TauCeti.HolderSpace.ext; intro z
  rw [HarmonicClosureC1Holder.normalDerivCLM_apply, HarmonicClosureC1Holder.gradHolder_eq,
    toClosureC1Holder_constCLM, ClosureC1Holder.gradHolder_constCLM,
    TauCeti.HolderSpace.zero_apply, _root_.zero_apply, TauCeti.HolderSpace.zero_apply]

private lemma singleLayer_normalDeriv_constCLM {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    singleLayerPotential Ω (extFrontierFun Ω fun w ↦
      HarmonicClosureC1Holder.normalDerivCLM hΩ (HarmonicClosureC1Holder.constCLM c) w) x = 0 := by
  have hfun : (extFrontierFun Ω fun w ↦ HarmonicClosureC1Holder.normalDerivCLM hΩ
      (HarmonicClosureC1Holder.constCLM c) w) = 0 := by
    simp only [normalDerivCLM_constCLM, TauCeti.HolderSpace.zero_apply]
    ext y
    by_cases hy : y ∈ frontier Ω
    · simp [hy]
    · rw [extFrontierFun_of_notMem _ hy, Pi.zero_apply]
  rw [hfun, singleLayerPotential_zero]

private lemma frontier_connectedComponentIn_subset_compl {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {U : Set X} (hU : IsOpen U) (p : X) :
    frontier (connectedComponentIn U p) ⊆ Uᶜ := by
  intro z hz hzU
  have hopen : IsOpen (connectedComponentIn U z) := hU.connectedComponentIn
  obtain ⟨y, hyz, hyU⟩ := _root_.mem_closure_iff.mp hz.1 _ hopen (mem_connectedComponentIn hzU)
  have heq : connectedComponentIn U p = connectedComponentIn U z :=
    (connectedComponentIn_eq hyU).trans (connectedComponentIn_eq hyz).symm
  exact hz.2 (hU.connectedComponentIn.interior_eq.symm ▸ (heq.symm ▸ mem_connectedComponentIn hzU))

private lemma integral_finset_sum_measure_aux {X ι : Type*} [MeasurableSpace X]
    {f : X → ℝ} (S : Finset ι) (ν : ι → Measure X)
    (hf : ∀ i ∈ S, Integrable f (ν i)) :
    Integrable f (∑ i ∈ S, ν i) ∧ ∫ x, f x ∂(∑ i ∈ S, ν i) = ∑ i ∈ S, ∫ x, f x ∂(ν i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | @insert a s has ih =>
    have hfa : Integrable f (ν a) := hf a (Finset.mem_insert_self a s)
    obtain ⟨hfs, hint⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact ⟨hfa.add_measure hfs, by rw [integral_add_measure hfa hfs, hint]⟩

private lemma doubleLayerMinusShell_uExt {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {R : ℝ} (hR : 0 < R)
    (hcl : closure Ω ⊆ Metric.ball 0 R)
    (hΩsh : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) (Metric.ball 0 R \ closure Ω))
    (μ : BoundaryC1Holder α Ω) :
    let u := doubleLayerPotential (by omega) Ω (extFrontierFun Ω fun w ↦ μ w)
    let wM := doubleLayerMinusShellCLM hn hα₀ hα₁ hΩ hR hcl hΩsh μ
    let uExt : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      by classical exact if x ∈ (closure Ω)ᶜ then u x else wM.toClosureC1Holder.extZero x
    HarmonicOnNhd uExt (closure Ω)ᶜ ∧ IsHarmonicAtInfinity uExt ∧
      ContinuousOn uExt Ωᶜ ∧ ∀ z : closure (Metric.ball 0 R \ closure Ω), wM z = uExt z.1 := by
  intro u wM uExt
  have huExt_compl x (hx : x ∈ (closure Ω)ᶜ) : uExt x = u x := by
    dsimp only [uExt]; classical exact ite_eq_left_iff.mpr fun h ↦ absurd hx h
  have huExt_cl x (hx : x ∉ (closure Ω)ᶜ) : uExt x = wM.toClosureC1Holder.extZero x := by
    dsimp only [uExt]; classical exact ite_eq_right_iff.mpr fun h ↦ absurd h hx
  have hu_harm : HarmonicOnNhd uExt (closure Ω)ᶜ := fun x hx ↦
    (harmonicAt_congr_nhds (Filter.eventuallyEq_of_mem (isClosed_closure.isOpen_compl.mem_nhds hx)
      huExt_compl)).mpr (doubleLayer_harmonicOnNhd hn hα₀ hα₁ hΩ μ x
        fun hfr ↦ hx (frontier_subset_closure hfr))
  have hu_inf : IsHarmonicAtInfinity uExt := isHarmonicAtInfinity_of_eqOn_compl_closedBall hR
    (doubleLayer_isHarmonicAtInfinity hn hα₀ hα₁ hΩ μ) fun x hx ↦ huExt_compl x fun hm ↦ by
      have := mem_ball_zero_iff.mp (hcl hm); linarith
  have hu_eq : ∀ z : closure (Metric.ball 0 R \ closure Ω), wM z = uExt z.1 := fun z ↦ by
    by_cases hzc : z.1 ∈ (closure Ω)ᶜ
    · rw [huExt_compl z.1 hzc]
      exact doubleLayerMinusShellCLM_apply_of_compl_closure hn hα₀ hα₁ hΩ hR hcl hΩsh μ hzc
    · rw [huExt_cl z.1 hzc, wM.toClosureC1Holder.extZero_of_mem z.2,
        HarmonicClosureC1Holder.toClosureC1Holder_apply]
  refine ⟨hu_harm, hu_inf, fun x hx ↦ ?_, hu_eq⟩
  by_cases hxc : x ∈ (closure Ω)ᶜ
  · exact (hu_harm x hxc).1.continuousAt.continuousWithinAt
  · have hfr : x ∈ frontier Ω := ⟨not_not.mp hxc, hΩ.isOpen.interior_eq.symm ▸ hx⟩
    have hcont : ContinuousOn uExt (closure (Metric.ball 0 R \ closure Ω)) :=
      continuousOn_iff_continuous_domRestrict.mpr
        (wM.toClosureC1Holder.valHolder.continuous.congr fun q ↦ by
          change wM.toClosureC1Holder.valHolder q = uExt q.1
          rw [ClosureC1Holder.valHolder_apply, HarmonicClosureC1Holder.toClosureC1Holder_apply,
            hu_eq q])
    refine (hcont x (frontier_subset_closure (mem_frontier_ball_sdiff hn hΩ hR hcl hfr))).mono_left
      (nhdsWithin_le_iff.mpr (Filter.eventually_of_mem
        (inter_mem_nhdsWithin _ (isOpen_ball.mem_nhds (hcl (frontier_subset_closure hfr))))
        fun y ⟨hyc, hyb⟩ ↦ by
          by_cases hy_comp : y ∈ (closure Ω)ᶜ
          · exact subset_closure ⟨hyb, hy_comp⟩
          · exact frontier_subset_closure (mem_frontier_ball_sdiff hn hΩ hR hcl
              ⟨not_not.mp hy_comp, hΩ.isOpen.interior_eq.symm ▸ hyc⟩)))

private lemma fderiv_doubleLayer_eq_zero_of_halfId_add_eq_zero {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {μ : BoundaryC1Holder α Ω}
    (hker : ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (BoundaryC1Holder α Ω) +
      doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ) μ = 0) :
    ∀ x ∈ (closure Ω)ᶜ,
      fderiv ℝ (doubleLayerPotential (by omega) Ω (extFrontierFun Ω fun w ↦ μ w)) x = 0 := by
  have htr :
      HarmonicClosureC1Holder.boundaryTraceCLM hΩ (doubleLayerPlusCLM hn hα₀ hα₁ hΩ μ) = 0 := by
    rw [boundaryTrace_doubleLayerPlusCLM]
    simpa only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply] using hker
  have hwplus : doubleLayerPlusCLM hn hα₀ hα₁ hΩ μ = 0 :=
    boundaryTraceCLM_injective hΩ (htr.trans (map_zero _).symm)
  obtain ⟨R, hR, hcl, hΩsh⟩ := exists_shell_domain hn hα₀ hα₁ hΩ
  let wM := doubleLayerMinusShellCLM hn hα₀ hα₁ hΩ hR hcl hΩsh μ
  let u := doubleLayerPotential (by omega) Ω (extFrontierFun Ω fun w ↦ μ w)
  let uExt : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    by classical exact if x ∈ (closure Ω)ᶜ then u x else wM.toClosureC1Holder.extZero x
  obtain ⟨hu_harm, hu_inf, _, hu_eq⟩ := doubleLayerMinusShell_uExt hn hα₀ hα₁ hΩ hR hcl hΩsh μ
  obtain ⟨hint, hint_eq⟩ :=
    greenFirstIdentity_exterior_shell hn hα₀ hα₁ hΩ hR hcl hΩsh uExt wM hu_harm hu_inf hu_eq
  have hnd_zero : ∀ w : frontier Ω, HarmonicClosureC1Holder.normalDerivCLM hΩsh wM
      ⟨w.1, mem_frontier_ball_sdiff hn hΩ hR hcl w.2⟩ = 0 := fun w ↦ by
    have hsum := normalDeriv_doubleLayerPlus_add_doubleLayerMinusShell hn hα₀ hα₁ hΩ hR hcl hΩsh μ w
    rwa [hwplus, map_zero, TauCeti.HolderSpace.zero_apply, zero_add] at hsum
  have hbdry_zero :
      (∫ x, extFrontierFun Ω (fun w ↦ wM ⟨w.1, frontier_subset_closure
            (mem_frontier_ball_sdiff hn hΩ hR hcl w.2)⟩) x *
          extFrontierFun Ω (fun w ↦ HarmonicClosureC1Holder.normalDerivCLM hΩsh wM
            ⟨w.1, mem_frontier_ball_sdiff hn hΩ hR hcl w.2⟩) x
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)) = 0 := by
    trans ∫ _ : EuclideanSpace ℝ (Fin n), (0 : ℝ) ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)
    · congr 1; ext x
      by_cases hx : x ∈ frontier Ω
      · rw [extFrontierFun_of_mem _ hx, extFrontierFun_of_mem _ hx, hnd_zero ⟨x, hx⟩, mul_zero]
      · simp [extFrontierFun_of_notMem, hx]
    · exact integral_zero _ _
  have hae_zero := (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    hint).mp (hint_eq.trans hbdry_zero)
  have hcont : ContinuousOn (fun x ↦ ‖fderiv ℝ uExt x‖ ^ 2) (closure Ω)ᶜ := fun x hx ↦
    (((hu_harm x hx).1.fderiv_right (m := 1)
      (by norm_num)).continuousAt.norm.pow 2).continuousWithinAt
  intro x hx
  have hev : u =ᶠ[𝓝 x] uExt :=
    Filter.eventuallyEq_of_mem (isClosed_closure.isOpen_compl.mem_nhds hx) fun y hy ↦ by
      dsimp only [uExt]; classical exact (ite_eq_left_iff.mpr fun h ↦ absurd hy h).symm
  rw [hev.fderiv_eq]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    (eqOn_zero_of_continuousOn_ae_eq_zero isClosed_closure.isOpen_compl hcont hae_zero x hx))

private lemma eq_zero_of_tendsto_cocompact {n : ℕ} (hn : 0 < n) {c : ℝ}
    (hlim : Tendsto (fun _ : EuclideanSpace ℝ (Fin n) ↦ c)
      (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0)) : c = 0 := by
  by_contra hne
  obtain ⟨K, hK, hKc⟩ := mem_cocompact.mp (hlim (Metric.ball_mem_nhds 0 (abs_pos.mpr hne)))
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_ball 0
  let x : EuclideanSpace ℝ (Fin n) := (max R₀ 0 + 1) • EuclideanSpace.single ⟨0, hn⟩ 1
  have hxc := hKc fun hxK ↦ by
    have hnrm : ‖x‖ = max R₀ 0 + 1 := by
      simp [x, norm_smul, abs_of_nonneg (by positivity : 0 ≤ max R₀ 0 + 1)]
    have := mem_ball_zero_iff.mp (hR₀ hxK); linarith [le_max_left R₀ 0]
  simp only [mem_preimage, mem_ball, dist_zero_right, Real.norm_eq_abs] at hxc
  exact lt_irrefl |c| hxc

private lemma compl_closedBall_subset_unbounded_component {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n)
    {R : ℝ} (hclR : closure Ω ⊆ Metric.ball 0 R)
    {x : EuclideanSpace ℝ (Fin n)}
    (hunb : ¬ Bornology.IsBounded (connectedComponentIn (closure Ω)ᶜ x)) :
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ⊆
      connectedComponentIn (closure Ω)ᶜ x := by
  have hpc := TauCeti.isPathConnected_compl_closedBall (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n)) (0 : EuclideanSpace ℝ (Fin n)) R
  obtain ⟨q, hqU, hqCB⟩ : ∃ q ∈ connectedComponentIn (closure Ω)ᶜ x,
      q ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
    by_contra h; push Not at h; exact hunb (isBounded_closedBall.subset h)
  have hsub : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ⊆ (closure Ω)ᶜ :=
    fun _ hw hcl ↦ hw (ball_subset_closedBall (hclR hcl))
  rw [connectedComponentIn_eq hqU]
  exact hpc.isConnected.isPreconnected.subset_connectedComponentIn hqCB hsub

private lemma measure_restrict_biUnion_finset_eq_sum {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : Finset (Set X))
    (hmeas : ∀ A ∈ S, MeasurableSet A)
    (hdisj : (S : Set (Set X)).PairwiseDisjoint id) :
    μ.restrict (⋃ A ∈ S, A) = ∑ A ∈ S, μ.restrict A := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert A s hAs ih =>
    have hdisj_As : Disjoint A (⋃ B ∈ s, B) := by
      rw [Set.disjoint_iUnion₂_right]
      intro B hBs
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self A s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hBs))
        (fun hAB ↦ hAs (hAB ▸ hBs))
    have hmeas_s : MeasurableSet (⋃ B ∈ s, B) :=
      MeasurableSet.biUnion s.countable_toSet fun B hBs ↦
        hmeas B (Finset.mem_insert_of_mem hBs)
    rw [Finset.set_biUnion_insert, Measure.restrict_union hdisj_As hmeas_s,
      Finset.sum_insert hAs,
      ih (fun B hBs ↦ hmeas B (Finset.mem_insert_of_mem hBs))
        (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert A s)))]

private lemma doubleLayerKernel_integrable_of_notMem_frontier {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (μ : BoundaryC1Holder α Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ frontier Ω) :
    Integrable (fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x - y)
      (TauCeti.PDE.c1OutwardNormal (by omega) Ω y) * extFrontierFun Ω (fun w ↦ μ w) y)
      (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  let g : frontier Ω → ℝ := fun w ↦
    fderiv ℝ (laplaceFundamentalSolution n) (x - w.1)
      (TauCeti.PDE.c1OutwardNormal (by omega) Ω w.1) * μ w
  have heq : (fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x - y)
      (TauCeti.PDE.c1OutwardNormal (by omega) Ω y) * extFrontierFun Ω (fun w ↦ μ w) y) =
      extFrontierFun Ω g := by
    ext y
    by_cases hy : y ∈ frontier Ω
    · simp [g, extFrontierFun_of_mem _ hy]
    · simp [extFrontierFun_of_notMem _ hy]
  rw [heq]
  refine PaperLib.Analysis.PDE.SchauderLayerFoundation.integrable_extFrontierFun_of_continuous
    hΩ (g := g) ?_
  have hcont_k : Continuous (fun w : frontier Ω ↦
      fderiv ℝ (laplaceFundamentalSolution n) (x - w.1)) := by
    rw [continuous_iff_continuousAt]
    intro w
    have hne : x - w.1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (h ▸ w.2)
    exact ((analyticOnNhd_fderiv_laplaceFundamentalSolution n (x - w.1)
      (mem_compl_singleton_iff.mpr hne)).continuousAt.comp
      (continuousAt_const.sub continuousAt_id)).comp continuous_subtype_val.continuousAt
  have hcont_n : Continuous (fun w : frontier Ω ↦
      TauCeti.PDE.c1OutwardNormal (by omega) Ω w.1) :=
    (c1OutwardNormalHolder hα₁.le hΩ).continuous.congr fun w ↦
      c1OutwardNormalHolder_apply hα₁.le hΩ w
  have hcont_μ : Continuous (fun w : frontier Ω ↦ μ w) :=
    μ.valHolder.continuous.congr fun w ↦ BoundaryC1Holder.valHolder_apply μ w
  exact (hcont_k.clm_apply hcont_n).mul hcont_μ

/-- **Theorem 3.6(i)** (`arXiv:2211.12533v1`): for any bounded `C^{1,α}` open set `Ω ⊆ ℝⁿ`
(`n ≥ 3`, `0 < α < 1`), `μ ∈ ker(1/2 I + W_{∂Ω})` if and only if `μ` vanishes on the boundary of
every unbounded connected component of `(closure Ω)ᶜ` and is constant on the boundary of every
bounded connected component of `(closure Ω)ᶜ`. -/
theorem doubleLayerHalfAdd_ker_iff {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (μ : BoundaryC1Holder α Ω) :
    ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (BoundaryC1Holder α Ω) +
      doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ) μ = 0 ↔
    ∀ x ∈ (closure Ω)ᶜ,
      (¬ Bornology.IsBounded (connectedComponentIn (closure Ω)ᶜ x) →
        ∀ z : frontier Ω, z.1 ∈ frontier (connectedComponentIn (closure Ω)ᶜ x) → μ z = 0) ∧
      (Bornology.IsBounded (connectedComponentIn (closure Ω)ᶜ x) →
        ∃ c : ℝ, ∀ z : frontier Ω, z.1 ∈ frontier (connectedComponentIn (closure Ω)ᶜ x) →
          μ z = c) := by
  classical
  constructor
  · intro hker
    have hfd := fderiv_doubleLayer_eq_zero_of_halfId_add_eq_zero hn hα₀ hα₁ hΩ hker
    let u := doubleLayerPotential (by omega) Ω (extFrontierFun Ω fun w ↦ μ w)
    have hu_harm := doubleLayer_harmonicOnNhd hn hα₀ hα₁ hΩ μ
    obtain ⟨R, hR, hclR, hΩsh⟩ := exists_shell_domain hn hα₀ hα₁ hΩ
    let wM := doubleLayerMinusShellCLM hn hα₀ hα₁ hΩ hR hclR hΩsh μ
    have hμ_eq_neg (z : frontier Ω) :
        μ z = -wM ⟨z.1, frontier_subset_closure (mem_frontier_ball_sdiff hn hΩ hR hclR z.2)⟩ := by
      have hz_m := doubleLayerMinusShellCLM_apply_of_frontier hn hα₀ hα₁ hΩ hR hclR hΩsh μ
        (z := ⟨z.1, frontier_subset_closure (mem_frontier_ball_sdiff hn hΩ hR hclR z.2)⟩) z.2
      have hz_p := congrArg (fun φ : BoundaryC1Holder α Ω ↦ φ z) hker
      simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
        BoundaryC1Holder.add_apply, BoundaryC1Holder.smul_apply, BoundaryC1Holder.zero_apply,
        smul_eq_mul] at hz_p
      linarith
    intro x hx
    let U := connectedComponentIn (closure Ω)ᶜ x
    have hU_open : IsOpen U := isClosed_closure.isOpen_compl.connectedComponentIn
    have hU_sub : U ⊆ (closure Ω)ᶜ := connectedComponentIn_subset _ _
    have hu_const : ∀ y ∈ U, u y = u x := fun y hy ↦
      hU_open.is_const_of_fderiv_eq_zero isPreconnected_connectedComponentIn
        (fun w hw ↦
          ((hu_harm w fun hfr ↦ hU_sub hw (frontier_subset_closure hfr)).1.differentiableAt
            (by norm_num)).differentiableWithinAt)
        (fun w hw ↦ hfd w (hU_sub hw)) hy (mem_connectedComponentIn hx)
    have hwM_frontier (z : frontier Ω) (hzU : z.1 ∈ frontier U) :
        wM ⟨z.1, frontier_subset_closure (mem_frontier_ball_sdiff hn hΩ hR hclR z.2)⟩ = u x := by
      have hz_cl : z.1 ∈ closure (U ∩ Metric.ball 0 R) := by
        rw [_root_.mem_closure_iff]
        intro W hW hzW
        have hW' : IsOpen (W ∩ Metric.ball 0 R) := hW.inter isOpen_ball
        have hzW' : z.1 ∈ W ∩ Metric.ball 0 R := ⟨hzW, hclR (frontier_subset_closure z.2)⟩
        obtain ⟨y, ⟨hyW, hyB⟩, hyU⟩ := _root_.mem_closure_iff.mp hzU.1 _ hW' hzW'
        exact ⟨y, hyW, hyU, hyB⟩
      exact eq_const_on_closure_of_eqOn wM (S := U ∩ Metric.ball 0 R)
        (fun _ hy ↦ ⟨hy.2, hU_sub hy.1⟩)
        (fun y hy ↦ by
          rw [doubleLayerMinusShellCLM_apply_of_compl_closure hn hα₀ hα₁ hΩ hR hclR hΩsh μ
            (hU_sub hy.1)]
          exact hu_const y hy.1)
        hz_cl
    refine ⟨fun hunb z hzU ↦ ?_, fun _ ↦ ⟨-u x, fun z hzU ↦ ?_⟩⟩
    · have hsub_cb := compl_closedBall_subset_unbounded_component hn hclR hunb
      have hux0 : u x = 0 := eq_zero_of_tendsto_cocompact (by omega)
        (((doubleLayer_isHarmonicAtInfinity hn hα₀ hα₁ hΩ μ).tendsto_zero hn).congr'
          (eventually_of_mem (mem_cocompact.mpr
            ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, Subset.rfl⟩)
            fun y hy ↦ hu_const y (hsub_cb hy)))
      rw [hμ_eq_neg z, hwM_frontier z hzU, hux0, neg_zero]
    · rw [hμ_eq_neg z, hwM_frontier z hzU]
  · intro hcond
    have hw0 : doubleLayerPlusCLM hn hα₀ hα₁ hΩ μ = 0 := by
      apply HarmonicClosureC1Holder.ext
      intro z
      rw [HarmonicClosureC1Holder.zero_apply]
      refine eq_const_on_closure_of_eqOn _ Subset.rfl (fun x hx ↦ ?_) z.2
      rw [doubleLayerPlusCLM_apply_of_mem hn hα₀ hα₁ hΩ μ hx, doubleLayerPotential_def]
      have hfin :=
        (finite_connectedComponents_interior_and_compl_closure
          hΩ).2
      have hdisj_cov :=
        disjoint_frontier_connectedComponent_compl_closure
          hΩ
      let CSet := { U : Set (EuclideanSpace ℝ (Fin n)) |
        ∃ p ∈ (closure Ω)ᶜ, U = connectedComponentIn (closure Ω)ᶜ p }
      have hC_fin : CSet.Finite := Set.finite_coe_iff.mp hfin
      let S : Finset (Set (EuclideanSpace ℝ (Fin n))) :=
        hC_fin.toFinset.image frontier
      have hS_closed : ∀ F ∈ S, IsClosed F := by
        intro F hF; rcases Finset.mem_image.mp hF with ⟨U, _, rfl⟩; exact isClosed_frontier
      have hS_sub : ∀ F ∈ S, F ⊆ frontier Ω := by
        intro F hF
        rcases Finset.mem_image.mp hF with ⟨U, hU, rfl⟩
        rcases (hC_fin.mem_toFinset.mp hU) with ⟨p, _, rfl⟩
        intro z hz
        have hfr_compl : frontier (closure Ω)ᶜ = frontier Ω := by
          rw [frontier_compl, frontier, closure_closure,
            (isC1Domain_of_isBoundedCkHolderDomain hΩ).interior_closure_eq, frontier,
            hΩ.isOpen.interior_eq]
        rw [← hfr_compl]
        have hopen : IsOpen (closure Ω)ᶜ := isClosed_closure.isOpen_compl
        exact ⟨closure_mono (connectedComponentIn_subset _ _) hz.1,
          fun hi ↦ frontier_connectedComponentIn_subset_compl hopen p hz (hopen.interior_eq ▸ hi)⟩
      have hS_disj : (S : Set (Set (EuclideanSpace ℝ (Fin n)))).PairwiseDisjoint id := by
        intro F₁ hF₁ F₂ hF₂ hne
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hF₁) with ⟨U₁, hU₁, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hF₂) with ⟨U₂, hU₂, rfl⟩
        rcases hC_fin.mem_toFinset.mp hU₁ with ⟨p₁, hp₁, rfl⟩
        rcases hC_fin.mem_toFinset.mp hU₂ with ⟨p₂, hp₂, rfl⟩
        exact hdisj_cov.1 hp₁ hp₂ fun heq ↦ hne (congrArg frontier heq)
      have hS_cov : (⋃ F ∈ S, F) = frontier Ω := by
        refine Subset.antisymm (iUnion₂_subset hS_sub) fun z hz ↦ ?_
        obtain ⟨p, hp, hzp⟩ := hdisj_cov.2 z hz
        exact mem_biUnion (Finset.mem_image.mpr
          ⟨connectedComponentIn (closure Ω)ᶜ p, hC_fin.mem_toFinset.mpr ⟨p, hp, rfl⟩, rfl⟩) hzp
      have hmeas_sum : TauCeti.PDE.euclideanSurfaceMeasure Ω =
          ∑ F ∈ S, (TauCeti.PDE.euclideanSurfaceMeasure Ω).restrict F := by
        have hres : (TauCeti.PDE.euclideanSurfaceMeasure Ω).restrict (frontier Ω) =
            TauCeti.PDE.euclideanSurfaceMeasure Ω := by
          rw [TauCeti.PDE.euclideanSurfaceMeasure_def,
            Measure.restrict_restrict isClosed_frontier.measurableSet, inter_self]
        nth_rw 1 [← hres, ← hS_cov]
        exact measure_restrict_biUnion_finset_eq_sum _ S
          (fun F hF ↦ (hS_closed F hF).measurableSet) hS_disj
      let f_int : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
        fderiv ℝ (laplaceFundamentalSolution n) (x - y)
          (TauCeti.PDE.c1OutwardNormal (by omega) Ω y) * extFrontierFun Ω (fun w ↦ μ w) y
      have hf_int : Integrable f_int (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
        doubleLayerKernel_integrable_of_notMem_frontier hn hα₁ hΩ μ
          fun hfr ↦ hfr.2 (hΩ.isOpen.interior_eq.symm ▸ hx)
      rw [hmeas_sum, (integral_finset_sum_measure_aux S
        (fun F ↦ (TauCeti.PDE.euclideanSurfaceMeasure Ω).restrict F)
        (fun _ _ ↦ hf_int.restrict)).2, neg_eq_zero]
      refine Finset.sum_eq_zero fun F hF ↦ ?_
      rcases Finset.mem_image.mp hF with ⟨U, hU, rfl⟩
      rcases hC_fin.mem_toFinset.mp hU with ⟨p, hp, rfl⟩
      by_cases hUbdd : Bornology.IsBounded (connectedComponentIn (closure Ω)ᶜ p)
      · obtain ⟨c, hc⟩ := (hcond p hp).2 hUbdd
        obtain ⟨hU_dom, _, hU_fr, hU_norm, hU_meas⟩ :=
          isBoundedCkHolderDomain_connectedComponent_compl_closure
            hΩ hp hUbdd
        rw [← hU_meas]
        let u_c : HarmonicClosureC1Holder α (connectedComponentIn (closure Ω)ᶜ p) :=
          HarmonicClosureC1Holder.constCLM c
        have hx_not_cl : x ∈ (closure (connectedComponentIn (closure Ω)ᶜ p))ᶜ := by
          intro hxcl
          obtain ⟨y, hyΩ, hyU⟩ := _root_.mem_closure_iff.mp hxcl Ω hΩ.isOpen hx
          exact (connectedComponentIn_subset _ _ hyU) (subset_closure hyΩ)
        have hgr := greenRepresentation_exterior hn hα₀ hα₁ hU_dom u_c hx_not_cl
        rw [singleLayer_normalDeriv_constCLM hU_dom c x,
          sub_zero, doubleLayerPotential_def, neg_eq_zero] at hgr
        have hae : f_int =ᵐ[TauCeti.PDE.euclideanSurfaceMeasure
            (connectedComponentIn (closure Ω)ᶜ p)] fun y ↦
            -(fderiv ℝ (laplaceFundamentalSolution n) (x - y)
                (TauCeti.PDE.c1OutwardNormal (by omega) (connectedComponentIn (closure Ω)ᶜ p) y) *
              extFrontierFun (connectedComponentIn (closure Ω)ᶜ p)
                (fun w ↦ HarmonicClosureC1Holder.boundaryTraceCLM hU_dom u_c w) y) := by
          rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
            ae_restrict_iff' isClosed_frontier.measurableSet]
          refine Filter.Eventually.of_forall fun y hy ↦ ?_
          have hyΩ := hU_fr hy
          dsimp only [f_int]
          have hnorm_eq : TauCeti.PDE.c1OutwardNormal (by omega) Ω y =
              -TauCeti.PDE.c1OutwardNormal (by omega) (connectedComponentIn (closure Ω)ᶜ p) y := by
            rw [hU_norm y hy, neg_neg]
          rw [hnorm_eq, map_neg, extFrontierFun_of_mem _ hyΩ, hc ⟨y, hyΩ⟩ hy,
            extFrontierFun_of_mem _ hy, HarmonicClosureC1Holder.boundaryTraceCLM_apply,
            HarmonicClosureC1Holder.constCLM_apply, neg_mul]
        rw [integral_congr_ae hae, integral_neg, hgr, neg_zero]
      · have hzero := (hcond p hp).1 hUbdd
        have hU_fr : frontier (connectedComponentIn (closure Ω)ᶜ p) ⊆ frontier Ω :=
          hS_sub _ hF
        have hae : f_int =ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure Ω).restrict
            (frontier (connectedComponentIn (closure Ω)ᶜ p))] fun _ ↦ (0 : ℝ) := by
          rw [EventuallyEq, ae_restrict_iff' isClosed_frontier.measurableSet]
          refine Filter.Eventually.of_forall fun y hy ↦ ?_
          dsimp only [f_int]
          rw [extFrontierFun_of_mem _ (hU_fr hy), hzero ⟨y, hU_fr hy⟩ hy, mul_zero]
        rw [integral_congr_ae hae, integral_zero]
    have htr := congrArg (HarmonicClosureC1Holder.boundaryTraceCLM hΩ) hw0
    rw [boundaryTrace_doubleLayerPlusCLM hn hα₀ hα₁ hΩ μ, map_zero] at htr
    simpa only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply] using htr

/-- **Theorem 3.6(ii)** (`arXiv:2211.12533v1`): for any bounded `C^{1,α}` open set `Ω ⊆ ℝⁿ`
(`n ≥ 3`, `0 < α < 1`), `μ ∈ ker(-1/2 I + W_{∂Ω})` if and only if `μ` is constant on the boundary
of every connected component of `Ω`. -/
theorem doubleLayerHalfSub_ker_iff {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (μ : BoundaryC1Holder α Ω) :
    (-(2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (BoundaryC1Holder α Ω) +
      doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ) μ = 0 ↔
    ∀ x ∈ Ω, ∃ c : ℝ, ∀ z : frontier Ω, z.1 ∈ frontier (connectedComponentIn Ω x) → μ z = c := by
  classical
  constructor
  · intro hker
    obtain ⟨R, hR, hcl, hΩsh⟩ := exists_shell_domain hn hα₀ hα₁ hΩ
    let wM := doubleLayerMinusShellCLM hn hα₀ hα₁ hΩ hR hcl hΩsh μ
    let uExt : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ by
      classical exact if x ∈ (closure Ω)ᶜ then
        doubleLayerPotential (by omega) Ω (extFrontierFun Ω fun w ↦ μ w) x
      else wM.toClosureC1Holder.extZero x
    obtain ⟨hu_harm, hu_inf, hu_cont, hu_eq⟩ :=
      doubleLayerMinusShell_uExt hn hα₀ hα₁ hΩ hR hcl hΩsh μ
    have hker_pt (z : frontier Ω) :
        -(2 : ℝ)⁻¹ * μ z + doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ μ z = 0 := by
      have hz := congrArg (fun φ : BoundaryC1Holder α Ω ↦ φ z) hker
      simpa only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
        BoundaryC1Holder.add_apply, BoundaryC1Holder.smul_apply, BoundaryC1Holder.zero_apply,
        smul_eq_mul] using hz
    have hu_bdry : EqOn uExt 0 (frontier Ω) := fun x hx ↦ by
      have h1 := (hu_eq ⟨x, frontier_subset_closure (mem_frontier_ball_sdiff hn hΩ hR hcl hx)⟩).symm
      change uExt x = wM _ at h1
      rw [h1, doubleLayerMinusShellCLM_apply_of_frontier hn hα₀ hα₁ hΩ hR hcl hΩsh μ hx]
      exact hker_pt ⟨x, hx⟩
    have hu_zero : EqOn uExt (0 : EuclideanSpace ℝ (Fin n) → ℝ) Ωᶜ :=
      eqOn_exterior_of_harmonicOnNhd_isHarmonicAtInfinity hn hΩ.isOpen hΩ.isBounded hu_cont
        continuousOn_const hu_harm (fun _ _ ↦ harmonicAt_const 0) hu_inf
        (isHarmonicAtInfinity_zero n) hu_bdry
    have hwM_zero : wM = 0 := by
      apply HarmonicClosureC1Holder.ext; intro z; rw [HarmonicClosureC1Holder.zero_apply]
      refine eq_const_on_closure_of_eqOn wM Subset.rfl (fun y hy ↦ ?_) z.2
      have h1 := hu_eq ⟨y, subset_closure hy⟩; change wM ⟨y, subset_closure hy⟩ = uExt y at h1
      rw [h1]; exact hu_zero fun ho ↦ hy.2 (subset_closure ho)
    let wP := doubleLayerPlusCLM hn hα₀ hα₁ hΩ μ
    have hnd_p : HarmonicClosureC1Holder.normalDerivCLM hΩ wP = 0 := by
      apply TauCeti.HolderSpace.ext; intro z
      have hsum :=
        normalDeriv_doubleLayerPlus_add_doubleLayerMinusShell hn hα₀ hα₁ hΩ hR hcl hΩsh μ z
      rwa [show doubleLayerMinusShellCLM hn hα₀ hα₁ hΩ hR hcl hΩsh μ = wM from rfl,
        hwM_zero, map_zero, TauCeti.HolderSpace.zero_apply, add_zero] at hsum
    have hg := greenFirstIdentity_interior hn hα₀ hα₁ hΩ wP wP
    have hbdry_zero :
        (∫ x, extFrontierFun Ω (fun w ↦ wP ⟨w.1, frontier_subset_closure w.2⟩) x *
            extFrontierFun Ω (fun w ↦ HarmonicClosureC1Holder.normalDerivCLM hΩ wP w) x
          ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)) = 0 := by
      trans ∫ _ : EuclideanSpace ℝ (Fin n), (0 : ℝ) ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)
      · congr 1; ext x
        by_cases hx : x ∈ frontier Ω
        · rw [extFrontierFun_of_mem _ hx, extFrontierFun_of_mem _ hx, hnd_p,
            TauCeti.HolderSpace.zero_apply, mul_zero]
        · simp [extFrontierFun_of_notMem, hx]
      · exact integral_zero _ _
    rw [hbdry_zero] at hg
    let g₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      if hx : x ∈ closure Ω then ‖wP.gradHolder ⟨x, hx⟩‖ ^ 2 else 0
    rw [setIntegral_congr_fun hΩ.isOpen.measurableSet (g := g₀) fun x hx ↦ by
      dsimp only [g₀]
      rw [dite_eq_left hx, dite_eq_left (subset_closure hx),
        real_inner_self_eq_norm_sq, InnerProductSpace.toDualSymmL_apply,
        LinearIsometryEquiv.norm_map]] at hg
    have hg₀_cont : ContinuousOn g₀ (closure Ω) := continuousOn_iff_continuous_domRestrict.mpr
      ((wP.gradHolder.continuous.norm.pow 2).congr fun z ↦ by
        change ‖wP.gradHolder z‖ ^ 2 = g₀ z.1; dsimp only [g₀]; rw [dite_eq_left z.2])
    have hint_g := (hg₀_cont.integrableOn_compact (μ := volume)
      hΩ.isBounded.isCompact_closure).mono_set subset_closure
    have hae_g := (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x ↦ by
      dsimp only [g₀]; split_ifs <;> positivity) hint_g).mp hg
    have hgrad_zero : ∀ y (hy : y ∈ Ω), wP.gradHolder ⟨y, subset_closure hy⟩ = 0 := fun y hy ↦ by
      have h0 := eqOn_zero_of_continuousOn_ae_eq_zero hΩ.isOpen
        (hg₀_cont.mono subset_closure) hae_g y hy
      dsimp only [g₀] at h0; rw [dite_eq_left (subset_closure hy)] at h0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    intro x hx
    let V := connectedComponentIn Ω x
    have hV_open : IsOpen V := hΩ.isOpen.connectedComponentIn
    have hV_sub : V ⊆ Ω := connectedComponentIn_subset _ _
    refine ⟨wP ⟨x, subset_closure hx⟩, fun z hzV ↦ ?_⟩
    have hwP_const : ∀ y (hy : y ∈ V), wP ⟨y, subset_closure (hV_sub hy)⟩ =
        wP ⟨x, subset_closure hx⟩ := fun y hy ↦ by
      have hceq := hV_open.is_const_of_fderiv_eq_zero isPreconnected_connectedComponentIn
        (fun q hq ↦ (wP.toClosureC1Holder.hasFDerivAt_extZero
          (hΩ.isOpen.interior_eq.symm ▸ hV_sub hq)).differentiableAt.differentiableWithinAt)
        (fun q hq ↦ by
          have hd := wP.toClosureC1Holder.hasFDerivAt_extZero
            (hΩ.isOpen.interior_eq.symm ▸ hV_sub hq)
          rw [← HarmonicClosureC1Holder.gradHolder_eq, hgrad_zero q (hV_sub hq)] at hd
          exact hd.fderiv) hy (mem_connectedComponentIn hx)
      rwa [wP.toClosureC1Holder.extZero_of_mem (subset_closure (hV_sub hy)),
        wP.toClosureC1Holder.extZero_of_mem (subset_closure hx),
        HarmonicClosureC1Holder.toClosureC1Holder_apply,
        HarmonicClosureC1Holder.toClosureC1Holder_apply] at hceq
    have hwP_z : wP ⟨z.1, frontier_subset_closure z.2⟩ = wP ⟨x, subset_closure hx⟩ :=
      eq_const_on_closure_of_eqOn wP hV_sub hwP_const (frontier_subset_closure hzV)
    rw [doubleLayerPlusCLM_apply_of_frontier hn hα₀ hα₁ hΩ μ z.2] at hwP_z
    linarith [hker_pt z]
  · intro hcond
    have hfin :=
      (finite_connectedComponents_interior_and_compl_closure
        hΩ).1
    have hdisj_cov :=
      disjoint_frontier_connectedComponent_interior hΩ
    let CSet := { V : Set (EuclideanSpace ℝ (Fin n)) | ∃ p ∈ Ω, V = connectedComponentIn Ω p }
    have hC_fin : CSet.Finite := Set.finite_coe_iff.mp hfin
    let S : Finset (Set (EuclideanSpace ℝ (Fin n))) := hC_fin.toFinset.image frontier
    have hS_closed : ∀ F ∈ S, IsClosed F := by
      intro F hF; rcases Finset.mem_image.mp hF with ⟨V, _, rfl⟩; exact isClosed_frontier
    have hS_sub : ∀ F ∈ S, F ⊆ frontier Ω := by
      intro F hF
      rcases Finset.mem_image.mp hF with ⟨V, hV, rfl⟩
      rcases hC_fin.mem_toFinset.mp hV with ⟨p, hp, rfl⟩
      exact (isBoundedCkHolderDomain_connectedComponent_interior
        hΩ hp).2.2.1
    have hS_disj : (S : Set (Set (EuclideanSpace ℝ (Fin n)))).PairwiseDisjoint id := by
      intro F₁ hF₁ F₂ hF₂ hne
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hF₁) with ⟨V₁, hV₁, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hF₂) with ⟨V₂, hV₂, rfl⟩
      rcases hC_fin.mem_toFinset.mp hV₁ with ⟨p₁, hp₁, rfl⟩
      rcases hC_fin.mem_toFinset.mp hV₂ with ⟨p₂, hp₂, rfl⟩
      exact hdisj_cov.1 hp₁ hp₂ fun heq ↦ hne (congrArg frontier heq)
    have hS_cov : (⋃ F ∈ S, F) = frontier Ω := by
      refine Subset.antisymm (iUnion₂_subset hS_sub) fun z hz ↦ ?_
      obtain ⟨p, hp, hzp⟩ := hdisj_cov.2 z hz
      exact mem_biUnion (Finset.mem_image.mpr
        ⟨connectedComponentIn Ω p, hC_fin.mem_toFinset.mpr ⟨p, hp, rfl⟩, rfl⟩) hzp
    have hmeas_sum : TauCeti.PDE.euclideanSurfaceMeasure Ω =
        ∑ F ∈ S, (TauCeti.PDE.euclideanSurfaceMeasure Ω).restrict F := by
      have hres : (TauCeti.PDE.euclideanSurfaceMeasure Ω).restrict (frontier Ω) =
          TauCeti.PDE.euclideanSurfaceMeasure Ω := by
        rw [TauCeti.PDE.euclideanSurfaceMeasure_def,
          Measure.restrict_restrict isClosed_frontier.measurableSet, inter_self]
      nth_rw 1 [← hres, ← hS_cov]
      exact measure_restrict_biUnion_finset_eq_sum _ S
        (fun F hF ↦ (hS_closed F hF).measurableSet) hS_disj
    let wP := doubleLayerPlusCLM hn hα₀ hα₁ hΩ μ
    have hwP_on_comp (p : EuclideanSpace ℝ (Fin n)) (hp : p ∈ Ω) (c : ℝ)
        (hc : ∀ z : frontier Ω, z.1 ∈ frontier (connectedComponentIn Ω p) → μ z = c)
        (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ connectedComponentIn Ω p) :
        wP ⟨x, subset_closure (connectedComponentIn_subset Ω p hx)⟩ = c := by
      have hxΩ : x ∈ Ω := connectedComponentIn_subset Ω p hx
      rw [doubleLayerPlusCLM_apply_of_mem hn hα₀ hα₁ hΩ μ hxΩ, doubleLayerPotential_def]
      let f_int : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
        fderiv ℝ (laplaceFundamentalSolution n) (x - y)
          (TauCeti.PDE.c1OutwardNormal (by omega) Ω y) * extFrontierFun Ω (fun w ↦ μ w) y
      have hf_int : Integrable f_int (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
        doubleLayerKernel_integrable_of_notMem_frontier hn hα₁ hΩ μ
          fun hfr ↦ hfr.2 (hΩ.isOpen.interior_eq.symm ▸ hxΩ)
      rw [hmeas_sum, (integral_finset_sum_measure_aux S
        (fun F ↦ (TauCeti.PDE.euclideanSurfaceMeasure Ω).restrict F)
        (fun _ _ ↦ hf_int.restrict)).2, ← Finset.sum_neg_distrib]
      have hF0_mem : frontier (connectedComponentIn Ω p) ∈ S :=
        Finset.mem_image.mpr
          ⟨connectedComponentIn Ω p, hC_fin.mem_toFinset.mpr ⟨p, hp, rfl⟩, rfl⟩
      rw [Finset.sum_eq_single (frontier (connectedComponentIn Ω p))]
      · obtain ⟨hV_dom, _, hV_fr, hV_norm, hV_meas⟩ :=
          isBoundedCkHolderDomain_connectedComponent_interior
            hΩ hp
        rw [← hV_meas]
        let u_c : HarmonicClosureC1Holder α (connectedComponentIn Ω p) :=
          HarmonicClosureC1Holder.constCLM c
        have hgr := greenRepresentation_interior hn hα₀ hα₁ hV_dom u_c hx
        rw [singleLayer_normalDeriv_constCLM hV_dom c x,
          sub_zero, doubleLayerPotential_def, HarmonicClosureC1Holder.constCLM_apply] at hgr
        have hae : f_int =ᵐ[TauCeti.PDE.euclideanSurfaceMeasure (connectedComponentIn Ω p)]
            fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x - y)
                (TauCeti.PDE.c1OutwardNormal (by omega) (connectedComponentIn Ω p) y) *
              extFrontierFun (connectedComponentIn Ω p)
                (fun w ↦ HarmonicClosureC1Holder.boundaryTraceCLM hV_dom u_c w) y := by
          rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
            ae_restrict_iff' isClosed_frontier.measurableSet]
          refine Filter.Eventually.of_forall fun y hy ↦ ?_
          dsimp only [f_int]
          rw [← hV_norm y hy, extFrontierFun_of_mem _ (hV_fr hy), hc ⟨y, hV_fr hy⟩ hy,
            extFrontierFun_of_mem _ hy, HarmonicClosureC1Holder.boundaryTraceCLM_apply,
            HarmonicClosureC1Holder.constCLM_apply]
        rw [integral_congr_ae hae]
        exact hgr
      · intro F hFS hFne
        rcases Finset.mem_image.mp hFS with ⟨V, hV, rfl⟩
        rcases hC_fin.mem_toFinset.mp hV with ⟨q, hq, rfl⟩
        obtain ⟨cq, hcq⟩ := hcond q hq
        obtain ⟨hV_dom, _, hV_fr, hV_norm, hV_meas⟩ :=
          isBoundedCkHolderDomain_connectedComponent_interior
            hΩ hq
        rw [← hV_meas]
        let u_c : HarmonicClosureC1Holder α (connectedComponentIn Ω q) :=
          HarmonicClosureC1Holder.constCLM cq
        have hcomp_ne : connectedComponentIn Ω p ≠ connectedComponentIn Ω q :=
          fun heq ↦ hFne (congrArg frontier heq).symm
        have hx_not_cl : x ∈ (closure (connectedComponentIn Ω q))ᶜ := by
          intro hxcl
          obtain ⟨y, hyP, hyQ⟩ := _root_.mem_closure_iff.mp hxcl
            (connectedComponentIn Ω p) hΩ.isOpen.connectedComponentIn hx
          exact hcomp_ne ((connectedComponentIn_eq hyP).trans (connectedComponentIn_eq hyQ).symm)
        have hgr := greenRepresentation_exterior hn hα₀ hα₁ hV_dom u_c hx_not_cl
        rw [singleLayer_normalDeriv_constCLM hV_dom cq x,
          sub_zero, doubleLayerPotential_def] at hgr
        have hae : f_int =ᵐ[TauCeti.PDE.euclideanSurfaceMeasure (connectedComponentIn Ω q)]
            fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x - y)
                (TauCeti.PDE.c1OutwardNormal (by omega) (connectedComponentIn Ω q) y) *
              extFrontierFun (connectedComponentIn Ω q)
                (fun w ↦ HarmonicClosureC1Holder.boundaryTraceCLM hV_dom u_c w) y := by
          rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
            ae_restrict_iff' isClosed_frontier.measurableSet]
          refine Filter.Eventually.of_forall fun y hy ↦ ?_
          dsimp only [f_int]
          rw [← hV_norm y hy, extFrontierFun_of_mem _ (hV_fr hy), hcq ⟨y, hV_fr hy⟩ hy,
            extFrontierFun_of_mem _ hy, HarmonicClosureC1Holder.boundaryTraceCLM_apply,
            HarmonicClosureC1Holder.constCLM_apply]
        rw [integral_congr_ae hae]
        exact hgr
      · intro hnot; exact absurd hF0_mem hnot
    ext z
    obtain ⟨p, hp, hzp⟩ := hdisj_cov.2 z.1 z.2
    obtain ⟨c, hc⟩ := hcond p hp
    have hwP_z : wP ⟨z.1, frontier_subset_closure z.2⟩ = c :=
      eq_const_on_closure_of_eqOn wP (connectedComponentIn_subset Ω p)
        (fun y hy ↦ hwP_on_comp p hp c hc y hy) (frontier_subset_closure hzp)
    rw [doubleLayerPlusCLM_apply_of_frontier hn hα₀ hα₁ hΩ μ z.2] at hwP_z
    have hμz : μ z = c := hc z hzp
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
      BoundaryC1Holder.add_apply, BoundaryC1Holder.smul_apply, BoundaryC1Holder.zero_apply,
      smul_eq_mul]
    linarith

/-- **Theorem 3.6 (Finite Component Enumeration)** (`arXiv:2211.12533v1`): every bounded `C^{1,α}`
open set `Ω ⊆ ℝⁿ` (`n ≥ 3`, `0 < α < 1`) decomposes into finitely many bounded interior connected
components `Ω_1, ..., Ω_N` and finitely many exterior connected components `Ω^-_0, Ω^-_1, ...,
Ω^-_M` (with `Ω^-_0` uniquely unbounded and `Ω^-_1, ..., Ω^-_M` bounded), and both kernel
characterizations of `ker(± 1/2 I + W_{∂Ω})` hold with respect to this decomposition. -/
theorem exists_component_decomposition_and_doubleLayerHalf_ker {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ (N M : ℕ)
      (Ω_int : Fin N → Set (EuclideanSpace ℝ (Fin n)))
      (Ω_ext₀ : Set (EuclideanSpace ℝ (Fin n)))
      (Ω_ext : Fin M → Set (EuclideanSpace ℝ (Fin n))),
      Function.Injective Ω_int ∧
      Function.Injective Ω_ext ∧
      (∀ j, ∃ x ∈ Ω, Ω_int j = connectedComponentIn Ω x) ∧
      (∀ x ∈ Ω, ∃ j, connectedComponentIn Ω x = Ω_int j) ∧
      (∃ x ∈ (closure Ω)ᶜ, Ω_ext₀ = connectedComponentIn (closure Ω)ᶜ x) ∧
      ¬ Bornology.IsBounded Ω_ext₀ ∧
      (∀ j, ∃ x ∈ (closure Ω)ᶜ, Ω_ext j = connectedComponentIn (closure Ω)ᶜ x) ∧
      (∀ j, Bornology.IsBounded (Ω_ext j)) ∧
      (∀ x ∈ (closure Ω)ᶜ,
        connectedComponentIn (closure Ω)ᶜ x = Ω_ext₀ ∨
          ∃ j, connectedComponentIn (closure Ω)ᶜ x = Ω_ext j) ∧
      (∀ μ : BoundaryC1Holder α Ω,
        ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (BoundaryC1Holder α Ω) +
          doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ) μ = 0 ↔
        (∀ z : frontier Ω, z.1 ∈ frontier Ω_ext₀ → μ z = 0) ∧
          ∀ j : Fin M, ∃ c : ℝ, ∀ z : frontier Ω, z.1 ∈ frontier (Ω_ext j) → μ z = c) ∧
      (∀ μ : BoundaryC1Holder α Ω,
        (-(2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (BoundaryC1Holder α Ω) +
          doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ) μ = 0 ↔
        ∀ j : Fin N, ∃ c : ℝ, ∀ z : frontier Ω, z.1 ∈ frontier (Ω_int j) → μ z = c) := by
  classical
  obtain ⟨hfin_int, hfin_ext⟩ :=
    finite_connectedComponents_interior_and_compl_closure
      hΩ
  have : Fintype { V : Set (EuclideanSpace ℝ (Fin n)) // ∃ x ∈ Ω, V = connectedComponentIn Ω x } :=
    Fintype.ofFinite _
  let eInt := Fintype.equivFin
    { V : Set (EuclideanSpace ℝ (Fin n)) // ∃ x ∈ Ω, V = connectedComponentIn Ω x }
  let N := Fintype.card
    { V : Set (EuclideanSpace ℝ (Fin n)) // ∃ x ∈ Ω, V = connectedComponentIn Ω x }
  let Ω_int : Fin N → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦ (eInt.symm j).1
  obtain ⟨R, hR, hclR⟩ :=
    PaperLib.Analysis.PDE.SchauderLayerFoundation.exists_ball_containing_closure hΩ.isBounded
  have hpc_ext := TauCeti.isPathConnected_compl_closedBall (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n)) (0 : EuclideanSpace ℝ (Fin n)) R
  obtain ⟨y₀, hy₀⟩ := hpc_ext.nonempty
  have hy₀_compl : y₀ ∈ (closure Ω)ᶜ := fun hcl ↦ hy₀ (ball_subset_closedBall (hclR hcl))
  let Ω_ext₀ := connectedComponentIn (closure Ω)ᶜ y₀
  have hcb_sub : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ⊆ Ω_ext₀ :=
    hpc_ext.isConnected.isPreconnected.subset_connectedComponentIn hy₀
      fun _ hw hcl ↦ hw (ball_subset_closedBall (hclR hcl))
  have hΩ_ext₀_unb : ¬ Bornology.IsBounded Ω_ext₀ := by
    intro hbdd
    obtain ⟨R₁, hR₁⟩ := hbdd.subset_ball (0 : EuclideanSpace ℝ (Fin n))
    let p : EuclideanSpace ℝ (Fin n) :=
      (max R R₁ + 1) • EuclideanSpace.single ⟨0, by omega⟩ 1
    have hp_norm : ‖p‖ = max R R₁ + 1 := by
      simp [p, norm_smul, abs_of_nonneg (by linarith [le_max_left R R₁, hR] : 0 ≤ max R R₁ + 1)]
    have hp_cb : p ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ := by
      simp only [mem_compl_iff, mem_closedBall_zero_iff, hp_norm]
      linarith [le_max_left R R₁]
    have hp_R₁ := mem_ball_zero_iff.mp (hR₁ (hcb_sub hp_cb))
    linarith [hp_norm, le_max_right R R₁]
  have hunb_unique : ∀ x ∈ (closure Ω)ᶜ,
      ¬ Bornology.IsBounded (connectedComponentIn (closure Ω)ᶜ x) →
      connectedComponentIn (closure Ω)ᶜ x = Ω_ext₀ := fun _ _ hunb ↦
    connectedComponentIn_eq
      (compl_closedBall_subset_unbounded_component hn hclR hunb hy₀)
  let ExtBdd := { U : Set (EuclideanSpace ℝ (Fin n)) //
    (∃ x ∈ (closure Ω)ᶜ, U = connectedComponentIn (closure Ω)ᶜ x) ∧ Bornology.IsBounded U }
  have : Finite ExtBdd :=
    Finite.of_injective (fun u : ExtBdd ↦ (⟨u.1, u.2.1⟩ :
      { U : Set (EuclideanSpace ℝ (Fin n)) //
        ∃ x ∈ (closure Ω)ᶜ, U = connectedComponentIn (closure Ω)ᶜ x }))
      fun _ _ h ↦ Subtype.ext (congrArg (fun q ↦ q.1) h)
  have : Fintype ExtBdd := Fintype.ofFinite _
  let eExt := Fintype.equivFin ExtBdd
  let M := Fintype.card ExtBdd
  let Ω_ext : Fin M → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦ (eExt.symm j).1
  refine ⟨N, M, Ω_int, Ω_ext₀, Ω_ext,
    fun i j h ↦ eInt.symm.injective (Subtype.ext h),
    fun i j h ↦ eExt.symm.injective (Subtype.ext h),
    fun j ↦ (eInt.symm j).2,
    fun x hx ↦ ⟨eInt ⟨connectedComponentIn Ω x, x, hx, rfl⟩, by simp [Ω_int]⟩,
    ⟨y₀, hy₀_compl, rfl⟩,
    hΩ_ext₀_unb,
    fun j ↦ (eExt.symm j).2.1,
    fun j ↦ (eExt.symm j).2.2,
    fun x hx ↦ ?_,
    fun μ ↦ ?_,
    fun μ ↦ ?_⟩
  · by_cases hbdd : Bornology.IsBounded (connectedComponentIn (closure Ω)ᶜ x)
    · exact Or.inr ⟨eExt ⟨connectedComponentIn (closure Ω)ᶜ x, ⟨x, hx, rfl⟩, hbdd⟩,
        by simp [Ω_ext]⟩
    · exact Or.inl (hunb_unique x hx hbdd)
  · rw [doubleLayerHalfAdd_ker_iff hn hα₀ hα₁ hΩ μ]
    constructor
    · intro h
      refine ⟨(h y₀ hy₀_compl).1 hΩ_ext₀_unb, fun j ↦ ?_⟩
      obtain ⟨x, hx, hx_eq⟩ := (eExt.symm j).2.1
      have hxbdd : Bornology.IsBounded (connectedComponentIn (closure Ω)ᶜ x) :=
        hx_eq ▸ (eExt.symm j).2.2
      simpa only [Ω_ext, hx_eq] using (h x hx).2 hxbdd
    · rintro ⟨h0, hbdd_c⟩ x hx
      refine ⟨fun hunb ↦ by rw [hunb_unique x hx hunb]; exact h0, fun hbdd ↦ ?_⟩
      let j := eExt ⟨connectedComponentIn (closure Ω)ᶜ x, ⟨x, hx, rfl⟩, hbdd⟩
      have hj : Ω_ext j = connectedComponentIn (closure Ω)ᶜ x := by simp [Ω_ext, j]
      simpa only [hj] using hbdd_c j
  · rw [doubleLayerHalfSub_ker_iff hn hα₀ hα₁ hΩ μ]
    constructor
    · intro h j
      obtain ⟨x, hx, hx_eq⟩ := (eInt.symm j).2
      simpa only [Ω_int, hx_eq] using h x hx
    · intro h x hx
      let j := eInt ⟨connectedComponentIn Ω x, x, hx, rfl⟩
      have hj : Ω_int j = connectedComponentIn Ω x := by simp [Ω_int, j]
      simpa only [hj] using h j

/-- **Theorem 3.7(i)** (`arXiv:2211.12533v1`): `± 1/2 I + W_{∂Ω}` are
Fredholm operators of index `0` on `C^{1,α}(∂Ω)`. -/
theorem doubleLayerHalfId_isFredholm_index_zero {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    (((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (BoundaryC1Holder α Ω) +
        doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ).IsFredholm ∧
      ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (BoundaryC1Holder α Ω) +
        doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ).index = 0) ∧
    ((-(2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (BoundaryC1Holder α Ω) +
        doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ).IsFredholm ∧
      (-(2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (BoundaryC1Holder α Ω) +
        doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ).index = 0) :=
  ⟨⟨isFredholm_halfId_add_doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ,
      index_halfId_add_doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ⟩,
    ⟨isFredholm_negHalfId_add_doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ,
      index_negHalfId_add_doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ⟩⟩

private lemma eq_zero_of_adjointDoubleLayer_perturb_eq_zero {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {τ : ℝ} (hτ : |τ| < 1) {μ : TauCeti.HolderSpace α (frontier Ω) ℝ}
    (hμ : ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (TauCeti.HolderSpace α (frontier Ω) ℝ) +
      τ • adjointDoubleLayerCLM hn hα₀ hα₁ hΩ) μ = 0) : μ = 0 := by
  classical
  let u := singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w)
  obtain ⟨R, hR, hcl, hΩsh⟩ := exists_shell_domain hn hα₀ hα₁ hΩ
  let vPlus := singleLayerPlusCLM hn hα₀ hα₁ hΩ μ
  let vMinus := singleLayerMinusShellCLM hn hα₀ hα₁ hΩ hR hcl μ
  have hu_cont : Continuous u := singleLayer_continuous hn hα₀ hα₁ hΩ μ
  have hu_harm := singleLayer_harmonicOnNhd hn hα₀ hα₁ hΩ μ
  have hu_inf := singleLayer_isHarmonicAtInfinity hn hα₀ hα₁ hΩ μ
  have hu_harm_ext : HarmonicOnNhd u (closure Ω)ᶜ :=
    hu_harm.mono (compl_subset_compl.mpr frontier_subset_closure)
  let I_plus : ℝ := ∫ x in Ω, if hx : x ∈ Ω then
    inner ℝ (InnerProductSpace.toDualSymmL (vPlus.gradHolder ⟨x, subset_closure hx⟩))
      (InnerProductSpace.toDualSymmL (vPlus.gradHolder ⟨x, subset_closure hx⟩)) else 0
  let I_minus : ℝ := ∫ x in (closure Ω)ᶜ, ‖fderiv ℝ u x‖ ^ 2
  have hIp0 : 0 ≤ I_plus := setIntegral_nonneg hΩ.isOpen.measurableSet fun x hx ↦ by
    simp only [hx, ↓reduceDIte]; exact real_inner_self_nonneg
  have hIm0 : 0 ≤ I_minus :=
    setIntegral_nonneg isClosed_closure.isOpen_compl.measurableSet fun _ _ ↦ sq_nonneg _
  have hG_plus := greenFirstIdentity_interior hn hα₀ hα₁ hΩ vPlus vPlus
  have ⟨hI_int, hG_minus⟩ := greenFirstIdentity_exterior_shell hn hα₀ hα₁ hΩ hR hcl hΩsh
    u vMinus hu_harm_ext hu_inf (singleLayerMinusShellCLM_apply hn hα₀ hα₁ hΩ hR hcl μ)
  let Wval (w : frontier Ω) := adjointDoubleLayerCLM hn hα₀ hα₁ hΩ μ w
  let g1 (w : frontier Ω) := u w.1 * (-2⁻¹ * μ w + Wval w)
  let g2 (w : frontier Ω) := u w.1 * -(2⁻¹ * μ w + Wval w)
  have hG1_eq : I_plus = ∫ x, extFrontierFun Ω g1 x ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
    dsimp only [I_plus]; rw [hG_plus]; congr 1; ext x
    by_cases hx : x ∈ frontier Ω
    · rw [extFrontierFun_of_mem _ hx, extFrontierFun_of_mem _ hx, extFrontierFun_of_mem _ hx,
        singleLayerPlusCLM_apply, normalDeriv_singleLayerPlusCLM]
    · simp [extFrontierFun_of_notMem, hx]
  have hG2_eq : I_minus = ∫ x, extFrontierFun Ω g2 x ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
    dsimp only [I_minus]; rw [hG_minus]; congr 1; ext x
    by_cases hx : x ∈ frontier Ω
    · rw [extFrontierFun_of_mem _ hx, extFrontierFun_of_mem _ hx, extFrontierFun_of_mem _ hx,
        singleLayerMinusShellCLM_apply, normalDeriv_singleLayerMinusShellCLM]
    · simp [extFrontierFun_of_notMem, hx]
  have hW_cont : Continuous Wval := (adjointDoubleLayerCLM hn hα₀ hα₁ hΩ μ).continuous
  have hcomb_int : ((1 - τ) / 2) * I_plus + ((1 + τ) / 2) * I_minus = 0 := by
    rw [hG1_eq, hG2_eq, ← integral_const_mul, ← integral_const_mul, ← integral_add
      ((PaperLib.Analysis.PDE.SchauderLayerFoundation.integrable_extFrontierFun_of_continuous hΩ
        (g := g1) ((hu_cont.comp continuous_subtype_val).mul
          ((μ.continuous.const_mul (-2⁻¹)).add hW_cont))).const_mul _)
      ((PaperLib.Analysis.PDE.SchauderLayerFoundation.integrable_extFrontierFun_of_continuous hΩ
        (g := g2) ((hu_cont.comp continuous_subtype_val).mul
          (((μ.continuous.const_mul 2⁻¹).add hW_cont).neg))).const_mul _)]
    have hzero (x : EuclideanSpace ℝ (Fin n)) :
        ((1 - τ) / 2) * extFrontierFun Ω g1 x + ((1 + τ) / 2) * extFrontierFun Ω g2 x = 0 := by
      by_cases hx : x ∈ frontier Ω
      · rw [extFrontierFun_of_mem _ hx, extFrontierFun_of_mem _ hx]
        have hT : 2⁻¹ * μ ⟨x, hx⟩ + τ * Wval ⟨x, hx⟩ = 0 := by
          simpa [Wval] using
            congrArg (fun f : TauCeti.HolderSpace α (frontier Ω) ℝ ↦ f ⟨x, hx⟩) hμ
        dsimp only [g1, g2]; linear_combination -u x * hT
      · simp [extFrontierFun_of_notMem, hx]
    simp_rw [hzero, integral_zero]
  have ⟨hI_minus_zero, hI_plus_zero⟩ : I_minus = 0 ∧ I_plus = 0 :=
    ⟨by nlinarith [abs_lt.mp hτ], by nlinarith [abs_lt.mp hτ]⟩
  let g₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    if hx : x ∈ closure Ω then ‖vPlus.gradHolder ⟨x, hx⟩‖ ^ 2 else 0
  have hIp_g₀ : ∫ x in Ω, g₀ x = 0 := by
    rw [← hI_plus_zero]
    exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ by
      dsimp only [g₀]
      rw [dite_eq_left hx, dite_eq_left (subset_closure hx),
        real_inner_self_eq_norm_sq, InnerProductSpace.toDualSymmL_apply,
        LinearIsometryEquiv.norm_map]
  have hg₀_cont : ContinuousOn g₀ (closure Ω) := continuousOn_iff_continuous_domRestrict.mpr
    ((vPlus.gradHolder.continuous.norm.pow 2).congr fun z ↦ by
      change ‖vPlus.gradHolder z‖ ^ 2 = g₀ z.1; dsimp only [g₀]; rw [dite_eq_left z.2])
  have hint_g₀ := (hg₀_cont.integrableOn_compact (μ := volume)
    hΩ.isBounded.isCompact_closure).mono_set subset_closure
  have hae_g₀ := (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x ↦ by
    dsimp only [g₀]; split_ifs <;> positivity) hint_g₀).mp hIp_g₀
  have hgrad_plus_zero : ∀ z : closure Ω, vPlus.gradHolder z = 0 :=
    gradHolder_eq_zero_of_eqOn_open vPlus fun x hx ↦ by
      have h0 := eqOn_zero_of_continuousOn_ae_eq_zero hΩ.isOpen
        (hg₀_cont.mono subset_closure) hae_g₀ x hx
      dsimp only [g₀] at h0; rw [dite_eq_left (subset_closure hx)] at h0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hcont_ext : ContinuousOn (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) (closure Ω)ᶜ := fun x hx ↦
    (((hu_harm_ext x hx).1.fderiv_right (m := 1)
      (by norm_num)).continuousAt.norm.pow 2).continuousWithinAt
  have hae_ext := (setIntegral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hI_int).mp hI_minus_zero
  have hfd_ext_zero : ∀ x ∈ (closure Ω)ᶜ, fderiv ℝ u x = 0 := fun x hx ↦
    norm_eq_zero.mp (sq_eq_zero_iff.mp
      (eqOn_zero_of_continuousOn_ae_eq_zero isClosed_closure.isOpen_compl hcont_ext hae_ext x hx))
  have hgrad_minus_zero : ∀ z : closure (Metric.ball 0 R \ closure Ω), vMinus.gradHolder z = 0 :=
    gradHolder_eq_zero_of_eqOn_open vMinus fun x hx ↦ by
      rw [HarmonicClosureC1Holder.gradHolder_eq]
      have hhd := ClosureC1Holder.hasFDerivAt_interior hΩsh.isOpen vMinus.toClosureC1Holder hx
        (g := u) fun y hy ↦ (singleLayerMinusShellCLM_apply hn hα₀ hα₁ hΩ hR hcl μ
          ⟨y, subset_closure hy⟩).symm
      rw [← hhd.fderiv]
      exact hfd_ext_zero x hx.2
  ext z
  have hjump := normalDeriv_singleLayer_jump hn hα₀ hα₁ hΩ hR hcl hΩsh μ z
  rw [HarmonicClosureC1Holder.normalDerivCLM_apply hΩ,
    HarmonicClosureC1Holder.normalDerivCLM_apply hΩsh,
    show (singleLayerPlusCLM hn hα₀ hα₁ hΩ μ) = vPlus from rfl,
    show (singleLayerMinusShellCLM hn hα₀ hα₁ hΩ hR hcl μ) = vMinus from rfl,
    hgrad_plus_zero, hgrad_minus_zero, _root_.zero_apply, _root_.zero_apply, add_zero] at hjump
  rw [TauCeti.HolderSpace.zero_apply]
  linarith

private lemma adjointDoubleLayer_perturb_exists_cle {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃ T : TauCeti.HolderSpace α (frontier Ω) ℝ ≃L[ℝ] TauCeti.HolderSpace α (frontier Ω) ℝ,
      (T : TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ] TauCeti.HolderSpace α (frontier Ω) ℝ) =
        (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (TauCeti.HolderSpace α (frontier Ω) ℝ) +
          τ • adjointDoubleLayerCLM hn hα₀ hα₁ hΩ := by
  let Wstar := adjointDoubleLayerCLM hn hα₀ hα₁ hΩ
  have hW_comp : IsCompactOperator Wstar :=
    PaperLib.Analysis.PDE.SchauderLayerFoundation.isCompactOperator_adjointDoubleLayerCLM
      hn hα₀ hα₁ hΩ Wstar (adjointDoubleLayerCLM_apply hn hα₀ hα₁ hΩ)
  have ⟨hFred, hIdx⟩ :=
    PaperLib.Analysis.PDE.SchauderLayerFoundation.isFredholm_halfId_add_smul_adjointDoubleLayerCLM
      (E := TauCeti.HolderSpace α (frontier Ω) ℝ) (c := (2 : ℝ)⁻¹) (τ := τ) (by norm_num) hW_comp
  exact hFred.isInvertible_of_injective_of_index_eq_zero (fun μ₁ μ₂ hμ ↦ sub_eq_zero.mp
    (eq_zero_of_adjointDoubleLayer_perturb_eq_zero hn hα₀ hα₁ hΩ (abs_lt.mpr hτ)
      (by rw [map_sub, hμ, sub_self]))) hIdx

/-- **Theorem 3.7(ii)** (`arXiv:2211.12533v1`): for any bounded `C^{1,α}` open set `Ω ⊆ ℝⁿ`
(`n ≥ 3`, `0 < α < 1`) and `τ ∈ (-1, 1)`, `1/2 I + τ W^*_{∂Ω}` is a continuous linear automorphism
of `C^{0,α}(∂Ω)`. -/
def adjointDoubleLayerPerturbCLE {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    TauCeti.HolderSpace α (frontier Ω) ℝ ≃L[ℝ] TauCeti.HolderSpace α (frontier Ω) ℝ :=
  (adjointDoubleLayer_perturb_exists_cle hn hα₀ hα₁ hΩ hτ).choose

theorem adjointDoubleLayerPerturbCLE_eq {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    (adjointDoubleLayerPerturbCLE hn hα₀ hα₁ hΩ hτ :
      TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ] TauCeti.HolderSpace α (frontier Ω) ℝ) =
      (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (TauCeti.HolderSpace α (frontier Ω) ℝ) +
        τ • adjointDoubleLayerCLM hn hα₀ hα₁ hΩ :=
  (adjointDoubleLayer_perturb_exists_cle hn hα₀ hα₁ hΩ hτ).choose_spec

@[simp]
theorem adjointDoubleLayerPerturbCLE_apply {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1)
    (μ : TauCeti.HolderSpace α (frontier Ω) ℝ) (z : frontier Ω) :
    adjointDoubleLayerPerturbCLE hn hα₀ hα₁ hΩ hτ μ z =
      (2 : ℝ)⁻¹ * μ z + τ * adjointDoubleLayerCLM hn hα₀ hα₁ hΩ μ z := by
  have h := congrArg (fun T ↦ T μ z) (adjointDoubleLayerPerturbCLE_eq hn hα₀ hα₁ hΩ hτ)
  simpa only [ContinuousLinearEquiv.coe_coe, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.id_apply, TauCeti.HolderSpace.add_apply, TauCeti.HolderSpace.smul_apply,
    smul_eq_mul] using h

/-- **Definition 9.1** (`arXiv:2211.12533v1`): real analyticity on an open set
`U ⊆ X` is equivalent to local convergence of Cauchy-bounded multilinear series. -/
theorem realAnalytic_iff_multilinear_series {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {U : Set X} :
    AnalyticOnNhd ℝ f U ↔
      ∀ x ∈ U, ∃ ρ > (0 : ℝ), ∃ M > (0 : ℝ),
        ∃ a : (j : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ X) Y,
          (∀ j, ‖a j‖ ≤ M * ρ⁻¹ ^ j) ∧
          ∀ y ∈ Metric.ball x ρ, HasSum (fun j ↦ a j (fun _ ↦ y - x)) (f y) :=
  AnalyticOnNhd.iff_exists_multilinear_series_bound

/-- **Definition 9.2** (`arXiv:2211.12533v1`): interval Pettis integral
characterization via continuous linear functionals `L ∈ X'`. -/
theorem hasIntervalPettisIntegral_iff_dual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : ℝ → X} {a b : ℝ} {x : X} :
    MeasureTheory.HasIntervalPettisIntegral F a b x ↔
      ∀ L : StrongDual ℝ X,
        IntegrableOn (fun τ ↦ L (F τ)) (Set.Ioo a b) volume ∧ L x = ∫ τ in Set.Ioo a b, L (F τ) :=
  MeasureTheory.hasIntervalPettisIntegral_iff

/-- **Theorem 9.3** (`arXiv:2211.12533v1`): for a Banach-space map `A`
real analytic on a star-shaped open set `U` and `f ∈ L¹(0, 1)`, the Pettis integral
`∫_0^1 f(τ) A(τ w) dτ` exists for every `w ∈ U` and defines a real-analytic map on `U`. -/
theorem pettisIntegral_starShaped_analytic {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {U : Set X} {A : X → Y} {f : ℝ → ℝ}
    (hU_star : StarConvex ℝ 0 U) (hA : AnalyticOnNhd ℝ A U)
    (hf : IntegrableOn f (Set.Ioo 0 1) volume) :
    (∀ w ∈ U, MeasureTheory.IsIntervalPettisIntegrable (fun τ ↦ f τ • A (τ • w)) 0 1) ∧
      AnalyticOnNhd ℝ
        (fun w ↦ MeasureTheory.intervalPettisIntegral (fun τ ↦ f τ • A (τ • w)) 0 1) U :=
  ⟨fun _ hw ↦ (hA.integrableOn_smul_comp_line
      (fun _ hz _ hτ ↦ hU_star.smul_mem hz hτ.1 hτ.2) hf hw).isIntervalPettisIntegrable,
    hA.intervalPettisIntegral_smul_of_starConvex hU_star hf⟩

end ClassicalPotentialAndAppendix

end Papers.arxiv_2211_12533

end
