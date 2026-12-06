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
public import PaperLib.Analysis.Holder.DomainOperations
public import PaperLib.Analysis.Holder.TwoBoundaryGluing
public import PaperLib.Analysis.PDE.HarmonicLayerPotential.NonSingularAnalytic
public import PaperLib.Analysis.PDE.HarmonicLayerPotential.SchauderTheory
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Domain Setup, Classical Potential Theory, Standing Hypotheses, and Appendix

This module introduces the standing geometric and analytic framework of Sections 1, 2, 3, 5, 7,
and 9 (Appendix) of Riccardo Molinarolo, *Existence of solutions for a singularly perturbed
nonlinear non-autonomous transmission problem* (`arXiv:2211.12533v1`), on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers. Every declaration in this module—including the Section 3
potential-theory exports built on `PaperLib.Analysis.PDE.HarmonicLayerPotential.SchauderTheory`,
`outerDirichletSol`, and the Section 9 Appendix exports—is proved strictly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2211_12533.IsTransmissionDomainPair`: standing `C^{1,α}` geometry of `Ωo` and
  `Ωi` in `ℝⁿ` (`n ≥ 3`, `0 < α < 1`).
* `Papers.arxiv_2211_12533.criticalRadius`, `Papers.arxiv_2211_12533.perforatedDomain`:
  critical dilation radius `ε₀ ∈ (0, 1]` and perforated domain `Ω(ε) = Ωo \ closure (ε • Ωi)`.
* `Papers.arxiv_2211_12533.IsTransmissionSolution`: the nonlinear non-autonomous transmission
  problem in `Ω(ε)` and `ε • Ωi`.
* `Papers.arxiv_2211_12533.outerDirichletSol`: unique interior Dirichlet solution `u^o` for
  boundary datum `f^o`.
* `Papers.arxiv_2211_12533.HasZeroOrderMatch`, `Papers.arxiv_2211_12533.HasC2BoundaryData`,
  `Papers.arxiv_2211_12533.HasRealAnalyticNemytskii`: standing hypotheses and partial
  derivatives of `F` and `G`, together with Nemytskii operator constructors.
* Section 3 potential-theory exports (`singleAndDoubleLayer_properties_*`,
  `doubleLayerBoundary_isCompact`, `doubleLayerHalfAdd_ker_perforated_domain`,
  `doubleLayerHalfSub_ker_connected`, `doubleLayerHalfId_isFredholm_index_zero`,
  `adjointDoubleLayerPerturbCLE`) and Section 9 Appendix exports
  (`realAnalytic_iff_multilinear_series`, `hasIntervalPettisIntegral_iff_dual`,
  `pettisIntegral_starShaped_analytic`).

## Source correspondence

* `main.tex` (`arXiv:2211.12533v1`): Section 1 (`princeq`),
  Section 3 (`sdp`, `Schaudercompact`, `fredalt`, `frediso`),
  Section 5 (`u^o`, `zetaicond`, `F1`), Section 7 (`\mathcal{N}_H`,
  `realanalhp`), and Section 9 (`anal`, `Pettisint`, `Sf(w)A(tw)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_12533

open Filter HolderPotential InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

section DomainSetup

/-- Standing geometric assumptions of Section 1 of `arXiv:2211.12533v1`: `n ≥ 3`, `α ∈ (0, 1)`,
`Ωo, Ωi ⊆ ℝⁿ` bounded open connected `C^{1,α}` domains with connected exteriors
`(closure Ωo)ᶜ`, `(closure Ωi)ᶜ`, and `0 ∈ Ωo ∩ Ωi`. -/
def IsTransmissionDomainPair {n : ℕ} (α : ℝ≥0)
    (Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  3 ≤ n ∧ (0 < (α : ℝ) ∧ (α : ℝ) < 1) ∧
    TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωo ∧
    TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωi ∧
    IsPreconnected Ωo ∧ IsPreconnected Ωi ∧
    IsPreconnected (closure Ωo)ᶜ ∧ IsPreconnected (closure Ωi)ᶜ ∧
    (0 : EuclideanSpace ℝ (Fin n)) ∈ Ωo ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈ Ωi

theorem isTransmissionDomainPair_def {n : ℕ} (α : ℝ≥0)
    (Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))) :
    IsTransmissionDomainPair α Ωo Ωi =
      (3 ≤ n ∧ (0 < (α : ℝ) ∧ (α : ℝ) < 1) ∧
        TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωo ∧
        TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωi ∧
        IsPreconnected Ωo ∧ IsPreconnected Ωi ∧
        IsPreconnected (closure Ωo)ᶜ ∧ IsPreconnected (closure Ωi)ᶜ ∧
        (0 : EuclideanSpace ℝ (Fin n)) ∈ Ωo ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈ Ωi) := by
  rw [IsTransmissionDomainPair]

namespace IsTransmissionDomainPair

variable {n : ℕ} {α : ℝ≥0} {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}

theorem hn (h : IsTransmissionDomainPair α Ωo Ωi) : 3 ≤ n := by exact h.1
theorem hn_pos (h : IsTransmissionDomainPair α Ωo Ωi) : 0 < n := by have := h.1; omega
theorem hn_ne_two (h : IsTransmissionDomainPair α Ωo Ωi) : n ≠ 2 := by have := h.1; omega
theorem hα₀ (h : IsTransmissionDomainPair α Ωo Ωi) : 0 < (α : ℝ) := by exact h.2.1.1
theorem hα₁ (h : IsTransmissionDomainPair α Ωo Ωi) : (α : ℝ) < 1 := by exact h.2.1.2
theorem hα_le_one (h : IsTransmissionDomainPair α Ωo Ωi) : (α : ℝ) ≤ 1 := by exact h.2.1.2.le
theorem hΩo (h : IsTransmissionDomainPair α Ωo Ωi) :
    TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωo := by exact h.2.2.1
theorem hΩi (h : IsTransmissionDomainPair α Ωo Ωi) :
    TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωi := by exact h.2.2.2.1
theorem hΩo_conn (h : IsTransmissionDomainPair α Ωo Ωi) : IsPreconnected Ωo := by
  exact h.2.2.2.2.1
theorem hΩi_conn (h : IsTransmissionDomainPair α Ωo Ωi) : IsPreconnected Ωi := by
  exact h.2.2.2.2.2.1
theorem hΩo_ext_conn (h : IsTransmissionDomainPair α Ωo Ωi) :
    IsPreconnected (closure Ωo)ᶜ := by exact h.2.2.2.2.2.2.1
theorem hΩi_ext_conn (h : IsTransmissionDomainPair α Ωo Ωi) :
    IsPreconnected (closure Ωi)ᶜ := by exact h.2.2.2.2.2.2.2.1
theorem h0_mem_Ωo (h : IsTransmissionDomainPair α Ωo Ωi) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ Ωo := by exact h.2.2.2.2.2.2.2.2.1
theorem h0_mem_Ωi (h : IsTransmissionDomainPair α Ωo Ωi) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ Ωi := by exact h.2.2.2.2.2.2.2.2.2

theorem hC1o (h : IsTransmissionDomainPair α Ωo Ωi) :
    TauCeti.PDE.IsC1Domain h.hn_pos Ωo :=
  isC1Domain_of_isBoundedCkHolderDomain h.hΩo

theorem hC1i (h : IsTransmissionDomainPair α Ωo Ωi) :
    TauCeti.PDE.IsC1Domain h.hn_pos Ωi :=
  isC1Domain_of_isBoundedCkHolderDomain h.hΩi

theorem h0_notMem_frontier_Ωo (h : IsTransmissionDomainPair α Ωo Ωi) :
    (0 : EuclideanSpace ℝ (Fin n)) ∉ frontier Ωo := fun hfr ↦
  (h.hΩo.isOpen.frontier_eq.symm ▸ hfr).2 h.h0_mem_Ωo

theorem h0_notMem_frontier_Ωi (h : IsTransmissionDomainPair α Ωo Ωi) :
    (0 : EuclideanSpace ℝ (Fin n)) ∉ frontier Ωi := fun hfr ↦
  (h.hΩi.isOpen.frontier_eq.symm ▸ hfr).2 h.h0_mem_Ωi

theorem hfin_o (h : IsTransmissionDomainPair α Ωo Ωi) :
    TauCeti.PDE.euclideanSurfaceMeasure Ωo (frontier Ωo) < ⊤ :=
  TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain
    h.hΩo.isBoundedLipschitzDomain

theorem hfin_i (h : IsTransmissionDomainPair α Ωo Ωi) :
    TauCeti.PDE.euclideanSurfaceMeasure Ωi (frontier Ωi) < ⊤ :=
  TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain
    h.hΩi.isBoundedLipschitzDomain

end IsTransmissionDomainPair

/-- Critical dilation radius `ε₀ = sup {θ ∈ (0, 1) | ∀ ε ∈ (-θ, θ), ε • closure Ωi ⊆ Ωo}`. -/
def criticalRadius {n : ℕ} (Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup {θ : ℝ | θ ∈ Set.Ioo 0 1 ∧ ∀ ε ∈ Set.Ioo (-θ) θ, ε • closure Ωi ⊆ Ωo}

theorem criticalRadius_def {n : ℕ} (Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))) :
    criticalRadius Ωo Ωi =
      sSup {θ : ℝ | θ ∈ Set.Ioo 0 1 ∧ ∀ ε ∈ Set.Ioo (-θ) θ, ε • closure Ωi ⊆ Ωo} := by
  rw [criticalRadius]

private lemma criticalRadius_set_bddAbove {n : ℕ}
    (Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))) :
    BddAbove {θ : ℝ | θ ∈ Set.Ioo 0 1 ∧ ∀ ε ∈ Set.Ioo (-θ) θ, ε • closure Ωi ⊆ Ωo} :=
  ⟨1, fun _ hθ ↦ hθ.1.2.le⟩

theorem criticalRadius_le_one {n : ℕ}
    (Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))) : criticalRadius Ωo Ωi ≤ 1 := by
  by_cases hne :
      {θ : ℝ | θ ∈ Set.Ioo 0 1 ∧ ∀ ε ∈ Set.Ioo (-θ) θ, ε • closure Ωi ⊆ Ωo}.Nonempty
  · exact csSup_le hne fun _ hθ ↦ hθ.1.2.le
  · rw [criticalRadius_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact zero_le_one

theorem criticalRadius_pos {n : ℕ} {α : ℝ≥0} {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hdom : IsTransmissionDomainPair α Ωo Ωi) : 0 < criticalRadius Ωo Ωi := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hdom.hΩo.isOpen 0 hdom.h0_mem_Ωo
  obtain ⟨R, hR⟩ := hdom.hΩi.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let θ : ℝ := min (1 / 2) (r / (2 * (max R 0 + 1)))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_mem :
      θ ∈ {t : ℝ | t ∈ Set.Ioo 0 1 ∧ ∀ ε ∈ Set.Ioo (-t) t, ε • closure Ωi ⊆ Ωo} := by
    refine ⟨⟨hθ_pos, (min_le_left _ _).trans_lt (by norm_num)⟩, ?_⟩
    rintro ε hε _ ⟨y, hy, rfl⟩
    have hyR : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp (closure_minimal hR isClosed_closedBall hy)
    have hε_abs : |ε| < θ := abs_lt.mpr hε
    refine hball (mem_ball_zero_iff.mpr ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |ε| * ‖y‖ ≤ |ε| * (max R 0 + 1) := by gcongr; linarith [le_max_left R 0]
      _ ≤ θ * (max R 0 + 1) := by gcongr
      _ ≤ (r / (2 * (max R 0 + 1))) * (max R 0 + 1) := by gcongr; exact min_le_right _ _
      _ = r / 2 := by field_simp
      _ < r := half_lt_self hr
  exact hθ_pos.trans_le (le_csSup (criticalRadius_set_bddAbove Ωo Ωi) hθ_mem)

theorem smul_closure_subset_of_abs_lt_criticalRadius {n : ℕ}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    (hε : ε ∈ Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi)) :
    ε • closure Ωi ⊆ Ωo := by
  have habs : |ε| < criticalRadius Ωo Ωi := abs_lt.mpr hε
  obtain ⟨θ, hθ_mem, hlt⟩ := exists_lt_of_lt_csSup
    (by
      by_contra hne
      rw [criticalRadius_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty] at habs
      linarith [abs_nonneg ε])
    habs
  exact hθ_mem.2 ε (abs_lt.mp hlt)

theorem smul_mem_open_of_mem_Ioo {n : ℕ} {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    (hε : ε ∈ Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi))
    {t : EuclideanSpace ℝ (Fin n)} (ht : t ∈ closure Ωi) : ε • t ∈ Ωo :=
  smul_closure_subset_of_abs_lt_criticalRadius hε (Set.smul_mem_smul_set ht)

theorem smul_notMem_frontier_of_mem_Ioo {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi))
    {t : EuclideanSpace ℝ (Fin n)} (ht : t ∈ closure Ωi) : ε • t ∉ frontier Ωo :=
  fun hfr ↦ (hdom.hΩo.isOpen.frontier_eq.symm ▸ hfr).2 (smul_mem_open_of_mem_Ioo hε ht)

theorem rescaledOutBoundary_mem_of_mem_Ioo {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi)) :
    ε ∈ rescaledDoubleLayerOutBoundarySet Ωo Ωi :=
  mem_rescaledDoubleLayerOutBoundarySet_iff.mpr fun _ hxo _ hyi heq ↦
    smul_notMem_frontier_of_mem_Ioo hdom hε (frontier_subset_closure hyi)
      (sub_eq_zero.mp heq ▸ hxo)

theorem rescaledIn_mem_of_mem_Ioo {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi)) :
    ε ∈ rescaledDoubleLayerInSet Ωi Ωo :=
  mem_rescaledDoubleLayerInSet_iff.mpr fun _ ht ↦ smul_notMem_frontier_of_mem_Ioo hdom hε ht

/-- Perforated domain `Ω(ε) = Ωo \ closure (ε • Ωi)`. -/
abbrev perforatedDomain {n : ℕ} (Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Ωo \ closure (ε • Ωi)

theorem perforatedDomain_def {n : ℕ} (Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    perforatedDomain Ωo Ωi ε = Ωo \ closure (ε • Ωi) := by
  rw [perforatedDomain]

theorem closure_smul_eq_smul_closure {n : ℕ} (Ωi : Set (EuclideanSpace ℝ (Fin n)))
    {ε : ℝ} (hε : ε ≠ 0) : closure (ε • Ωi) = ε • closure Ωi := by
  apply Subset.antisymm
  · have hsub := image_closure_subset_closure_image
      (f := fun x : EuclideanSpace ℝ (Fin n) ↦ ε⁻¹ • x)
      (continuous_const_smul ε⁻¹) (s := ε • Ωi)
    have himg : (fun y : EuclideanSpace ℝ (Fin n) ↦ ε⁻¹ • y) '' (ε • Ωi) = Ωi := by
      ext y
      exact ⟨fun ⟨z, ⟨w, hw, hwz⟩, hzy⟩ ↦ by subst hwz hzy; simpa [inv_smul_smul₀ hε] using hw,
        fun hy ↦ ⟨ε • y, ⟨y, hy, rfl⟩, inv_smul_smul₀ hε y⟩⟩
    intro x hx
    exact ⟨ε⁻¹ • x, himg ▸ hsub ⟨x, hx, rfl⟩, smul_inv_smul₀ hε x⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hsub := image_closure_subset_closure_image
      (f := fun x : EuclideanSpace ℝ (Fin n) ↦ ε • x)
      (continuous_const_smul ε) (s := Ωi)
    have himg : (fun x : EuclideanSpace ℝ (Fin n) ↦ ε • x) '' Ωi = ε • Ωi := by
      ext z; exact Iff.rfl
    exact himg ▸ hsub ⟨y, hy, rfl⟩

theorem closure_smul_subset_Ωo {n : ℕ} {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < criticalRadius Ωo Ωi) :
    closure (ε • Ωi) ⊆ Ωo := by
  rw [closure_smul_eq_smul_closure Ωi hε0.ne']
  exact smul_closure_subset_of_abs_lt_criticalRadius ⟨by linarith, hε1⟩

theorem isBoundedCkHolderDomain_smul_inner {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {ε : ℝ} (hε0 : 0 < ε) :
    TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) (ε • Ωi) :=
  isBoundedCkHolderDomain_smul hdom.hΩi hε0

theorem IsTransmissionDomainPair.smul_inner {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {ε : ℝ} (hε0 : 0 < ε) :
    IsTransmissionDomainPair α Ωo (ε • Ωi) := by
  rw [isTransmissionDomainPair_def]
  refine ⟨hdom.hn, ⟨hdom.hα₀, hdom.hα₁⟩, hdom.hΩo, isBoundedCkHolderDomain_smul hdom.hΩi hε0,
    hdom.hΩo_conn, ?_, hdom.hΩo_ext_conn, ?_, hdom.h0_mem_Ωo, ⟨0, hdom.h0_mem_Ωi, smul_zero ε⟩⟩
  · have himg : ε • Ωi = (fun x ↦ ε • x) '' Ωi := by ext z; exact Iff.rfl
    rw [himg]
    exact hdom.hΩi_conn.image _ (continuous_const_smul ε).continuousOn
  · have himg : (closure (ε • Ωi))ᶜ = (fun x ↦ ε • x) '' (closure Ωi)ᶜ := by
      ext z
      rw [closure_smul_eq_smul_closure Ωi hε0.ne']
      exact ⟨fun hz ↦ ⟨ε⁻¹ • z, fun hm ↦ hz ⟨ε⁻¹ • z, hm, smul_inv_smul₀ hε0.ne' z⟩,
        smul_inv_smul₀ hε0.ne' z⟩,
        fun ⟨y, hy, hyz⟩ hm ↦ by
          obtain ⟨w, hw, hwz⟩ := hm
          exact hy ((smul_right_injective _ hε0.ne' (hwz.trans hyz.symm)) ▸ hw)⟩
    rw [himg]
    exact hdom.hΩi_ext_conn.image _ (continuous_const_smul ε).continuousOn

theorem isBoundedCkHolderDomain_perforated {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < criticalRadius Ωo Ωi) :
    TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) (perforatedDomain Ωo Ωi ε) :=
  isBoundedCkHolderDomain_sdiff_closure hdom.hΩo
    (isBoundedCkHolderDomain_smul_inner hdom hε0) (closure_smul_subset_Ωo hε0 hε1)

theorem frontier_perforated_eq {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < criticalRadius Ωo Ωi) :
    frontier (perforatedDomain Ωo Ωi ε) = frontier Ωo ∪ frontier (ε • Ωi) :=
  frontier_sdiff_closure_of_isC1Domain hdom.hC1o
    (isC1Domain_smul hdom.hC1i hε0) (closure_smul_subset_Ωo hε0 hε1)

theorem frontier_outer_subset_perforated {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < criticalRadius Ωo Ωi) :
    frontier Ωo ⊆ frontier (perforatedDomain Ωo Ωi ε) :=
  frontier_outer_subset hdom.hC1o (isC1Domain_smul hdom.hC1i hε0)
    (closure_smul_subset_Ωo hε0 hε1)

theorem frontier_inner_subset_perforated {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < criticalRadius Ωo Ωi) :
    frontier (ε • Ωi) ⊆ frontier (perforatedDomain Ωo Ωi ε) :=
  frontier_inner_subset hdom.hC1o (isC1Domain_smul hdom.hC1i hε0)
    (closure_smul_subset_Ωo hε0 hε1)

/-- Nonlinear non-autonomous transmission problem `\eqref{princeq}` of Section 1 for
`(uo, ui) ∈ C^{1,α}(\overline{Ω(ε)}) × C^{1,α}(\overline{ε Ωi})` (`ε ∈ (0, ε₀)`). -/
def IsTransmissionSolution {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (fo : BoundaryC1Holder α Ωo)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < criticalRadius Ωo Ωi)
    (uo : ClosureC1Holder α (perforatedDomain Ωo Ωi ε) ℝ)
    (ui : ClosureC1Holder α (ε • Ωi) ℝ) : Prop :=
  HarmonicOnNhd uo.extZero (perforatedDomain Ωo Ωi ε) ∧
  HarmonicOnNhd ui.extZero (ε • Ωi) ∧
  (∀ x (hx : x ∈ frontier Ωo),
    uo ⟨x, frontier_subset_closure (frontier_outer_subset_perforated hdom hε0 hε1 hx)⟩ =
      fo ⟨x, hx⟩) ∧
  (∀ x (hx : x ∈ frontier (ε • Ωi)),
    uo ⟨x, frontier_subset_closure (frontier_inner_subset_perforated hdom hε0 hε1 hx)⟩ =
      F ε (ε⁻¹ • x) (ui ⟨x, frontier_subset_closure hx⟩)) ∧
  (∀ x (hx : x ∈ frontier (ε • Ωi)),
    uo.gradHolder ⟨x, frontier_subset_closure (frontier_inner_subset_perforated hdom hε0 hε1 hx)⟩
        (TauCeti.PDE.c1OutwardNormal hdom.hn_pos (ε • Ωi) x) -
      ui.gradHolder ⟨x, frontier_subset_closure hx⟩
        (TauCeti.PDE.c1OutwardNormal hdom.hn_pos (ε • Ωi) x) =
      G ε (ε⁻¹ • x) (ui ⟨x, frontier_subset_closure hx⟩))

theorem isTransmissionSolution_iff {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (fo : BoundaryC1Holder α Ωo)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < criticalRadius Ωo Ωi)
    (uo : ClosureC1Holder α (perforatedDomain Ωo Ωi ε) ℝ)
    (ui : ClosureC1Holder α (ε • Ωi) ℝ) :
    IsTransmissionSolution hdom F G fo ε hε0 hε1 uo ui ↔
      HarmonicOnNhd uo.extZero (perforatedDomain Ωo Ωi ε) ∧
      HarmonicOnNhd ui.extZero (ε • Ωi) ∧
      (∀ x (hx : x ∈ frontier Ωo),
        uo ⟨x, frontier_subset_closure (frontier_outer_subset_perforated hdom hε0 hε1 hx)⟩ =
          fo ⟨x, hx⟩) ∧
      (∀ x (hx : x ∈ frontier (ε • Ωi)),
        uo ⟨x, frontier_subset_closure (frontier_inner_subset_perforated hdom hε0 hε1 hx)⟩ =
          F ε (ε⁻¹ • x) (ui ⟨x, frontier_subset_closure hx⟩)) ∧
      (∀ x (hx : x ∈ frontier (ε • Ωi)),
        uo.gradHolder
            ⟨x, frontier_subset_closure (frontier_inner_subset_perforated hdom hε0 hε1 hx)⟩
            (TauCeti.PDE.c1OutwardNormal hdom.hn_pos (ε • Ωi) x) -
          ui.gradHolder ⟨x, frontier_subset_closure hx⟩
            (TauCeti.PDE.c1OutwardNormal hdom.hn_pos (ε • Ωi) x) =
          G ε (ε⁻¹ • x) (ui ⟨x, frontier_subset_closure hx⟩)) := by
  rw [IsTransmissionSolution]

end DomainSetup

section OuterDirichletAndBoundaryHypotheses

/-- Unique solution `u^o ∈ C^{1,α}_{harm}(\overline{Ωo})` of the interior Dirichlet problem
`Δ u^o = 0` in `Ωo`, `u^o = f^o` on `∂Ωo`. -/
def outerDirichletSol {n : ℕ} {α : ℝ≥0} {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hdom : IsTransmissionDomainPair α Ωo Ωi) (fo : BoundaryC1Holder α Ωo) :
    HarmonicClosureC1Holder α Ωo := by
  classical
  exact if h : ∃ u : HarmonicClosureC1Holder α Ωo,
      HarmonicClosureC1Holder.boundaryTraceCLM hdom.hΩo u = fo
    then h.choose else 0

theorem outerDirichletSol_eq_of_boundaryTrace {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {fo : BoundaryC1Holder α Ωo} {u : HarmonicClosureC1Holder α Ωo}
    (hu : HarmonicClosureC1Holder.boundaryTraceCLM hdom.hΩo u = fo) :
    outerDirichletSol hdom fo = u := by
  classical
  have hex : ∃ v : HarmonicClosureC1Holder α Ωo,
      HarmonicClosureC1Holder.boundaryTraceCLM hdom.hΩo v = fo := ⟨u, hu⟩
  have hdef : outerDirichletSol hdom fo = hex.choose := by
    rw [outerDirichletSol, dite_eq_left hex]
  exact hdef.trans (boundaryTraceCLM_injective hdom.hΩo (hex.choose_spec.trans hu.symm))

@[simp]
theorem outerDirichletSol_zero {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi) :
    outerDirichletSol hdom 0 = 0 :=
  outerDirichletSol_eq_of_boundaryTrace hdom (map_zero _)

theorem outerDirichletSol_eq_dirichletCLE {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (fo : BoundaryC1Holder α Ωo) :
    outerDirichletSol hdom fo = dirichletCLE hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo fo :=
  outerDirichletSol_eq_of_boundaryTrace hdom
    (boundaryTraceCLM_dirichletCLE hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo fo)

@[simp]
theorem boundaryTraceCLM_outerDirichletSol {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (fo : BoundaryC1Holder α Ωo) :
    HarmonicClosureC1Holder.boundaryTraceCLM hdom.hΩo (outerDirichletSol hdom fo) = fo := by
  rw [outerDirichletSol_eq_dirichletCLE]
  exact boundaryTraceCLM_dirichletCLE hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo fo

@[simp]
theorem outerDirichletSol_frontier {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (fo : BoundaryC1Holder α Ωo) (z : frontier Ωo) :
    outerDirichletSol hdom fo ⟨z.1, frontier_subset_closure z.2⟩ = fo z := by
  rw [← HarmonicClosureC1Holder.boundaryTraceCLM_apply hdom.hΩo,
    boundaryTraceCLM_outerDirichletSol]

theorem harmonicOnNhd_outerDirichletSol {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (fo : BoundaryC1Holder α Ωo) :
    HarmonicOnNhd (outerDirichletSol hdom fo).toClosureC1Holder.extZero Ωo := by
  have h := (outerDirichletSol hdom fo).harmonicOnNhd_extZero
  rwa [hdom.hΩo.isOpen.interior_eq] at h

theorem analyticOnNhd_outerDirichletSol {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (fo : BoundaryC1Holder α Ωo) :
    AnalyticOnNhd ℝ (outerDirichletSol hdom fo).toClosureC1Holder.extZero Ωo :=
  (harmonicOnNhd_outerDirichletSol hdom fo).analyticOnNhd

theorem analyticOnNhd_fderiv_outerDirichletSol {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (fo : BoundaryC1Holder α Ωo) :
    AnalyticOnNhd ℝ (fderiv ℝ (outerDirichletSol hdom fo).toClosureC1Holder.extZero) Ωo :=
  (analyticOnNhd_outerDirichletSol hdom fo).fderiv

theorem analyticOnNhd_fderiv2_outerDirichletSol {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (fo : BoundaryC1Holder α Ωo) :
    AnalyticOnNhd ℝ
      (fun x ↦ fderiv ℝ (fderiv ℝ (outerDirichletSol hdom fo).toClosureC1Holder.extZero) x) Ωo :=
  (analyticOnNhd_fderiv_outerDirichletSol hdom fo).fderiv

theorem fderiv_outerDirichletSol_eq_gradHolder {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (fo : BoundaryC1Holder α Ωo) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ωo) :
    fderiv ℝ (outerDirichletSol hdom fo).toClosureC1Holder.extZero x =
      (outerDirichletSol hdom fo).gradHolder ⟨x, subset_closure hx⟩ := by
  rw [HarmonicClosureC1Holder.gradHolder_eq]
  exact ((outerDirichletSol hdom fo).toClosureC1Holder.hasFDerivAt_extZero
    (hdom.hΩo.isOpen.interior_eq.symm ▸ hx)).fderiv

/-- Zero-order matching hypothesis `\eqref{zetaicond}` of Section 5 at `ζi ∈ ℝ`:
`F(0, t, ζi) = u^o(0)` for all `t ∈ ∂Ωi`, and `(∂_ζ F)(0, t, ζi)` equals a constant `λ > 0`
on `∂Ωi`. -/
def HasZeroOrderMatch {n : ℕ} {α : ℝ≥0} {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hdom : IsTransmissionDomainPair α Ωo Ωi) (fo : BoundaryC1Holder α Ωo)
    (F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (ζi : ℝ) : Prop :=
  (∀ t ∈ frontier Ωi, F 0 t ζi = outerDirichletSol hdom fo ⟨0, subset_closure hdom.h0_mem_Ωo⟩) ∧
  ∃ lam : ℝ, 0 < lam ∧ ∀ t ∈ frontier Ωi, HasDerivAt (fun z ↦ F 0 t z) lam ζi

theorem hasZeroOrderMatch_iff {n : ℕ} {α : ℝ≥0} {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hdom : IsTransmissionDomainPair α Ωo Ωi) (fo : BoundaryC1Holder α Ωo)
    (F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (ζi : ℝ) :
    HasZeroOrderMatch hdom fo F ζi ↔
      (∀ t ∈ frontier Ωi,
        F 0 t ζi = outerDirichletSol hdom fo ⟨0, subset_closure hdom.h0_mem_Ωo⟩) ∧
      ∃ lam : ℝ, 0 < lam ∧ ∀ t ∈ frontier Ωi, HasDerivAt (fun z ↦ F 0 t z) lam ζi := by
  rw [HasZeroOrderMatch]

/-- Constant positive value of `(∂_ζ F)(0, ·, ζi)` given by `HasZeroOrderMatch`. -/
def zeroOrderMatchConst {n : ℕ} {α : ℝ≥0} {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    {hdom : IsTransmissionDomainPair α Ωo Ωi} {fo : BoundaryC1Holder α Ωo}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi) : ℝ :=
  hζ.2.choose

theorem zeroOrderMatchConst_pos {n : ℕ} {α : ℝ≥0} {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    {hdom : IsTransmissionDomainPair α Ωo Ωi} {fo : BoundaryC1Holder α Ωo}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi) : 0 < zeroOrderMatchConst hζ := by
  exact hζ.2.choose_spec.1

theorem hasDerivAt_zeroOrderMatch {n : ℕ} {α : ℝ≥0} {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    {hdom : IsTransmissionDomainPair α Ωo Ωi} {fo : BoundaryC1Holder α Ωo}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi) {t : EuclideanSpace ℝ (Fin n)}
    (ht : t ∈ frontier Ωi) :
    HasDerivAt (fun z ↦ F 0 t z) (zeroOrderMatchConst hζ) ζi := by
  exact hζ.2.choose_spec.2 t ht

theorem deriv_zeroOrderMatch_eq {n : ℕ} {α : ℝ≥0} {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    {hdom : IsTransmissionDomainPair α Ωo Ωi} {fo : BoundaryC1Holder α Ωo}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi) {t : EuclideanSpace ℝ (Fin n)}
    (ht : t ∈ frontier Ωi) :
    deriv (fun z ↦ F 0 t z) ζi = zeroOrderMatchConst hζ :=
  (hasDerivAt_zeroOrderMatch hζ ht).deriv

/-- Hypothesis `\eqref{F1}` of Section 5: for every `t ∈ ∂Ωi`, `(ε, ζ) ↦ F(ε, t, ζ)` is of
class `C²` on `(-ε₀, ε₀) × ℝ`. -/
def HasC2BoundaryData {n : ℕ} (ε₀ : ℝ) (Ωi : Set (EuclideanSpace ℝ (Fin n)))
    (F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ∀ t ∈ frontier Ωi, ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ F p.1 t p.2) (Set.Ioo (-ε₀) ε₀ ×ˢ Set.univ)

theorem hasC2BoundaryData_iff {n : ℕ} {ε₀ : ℝ} {Ωi : Set (EuclideanSpace ℝ (Fin n))}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    HasC2BoundaryData ε₀ Ωi F ↔
      ∀ t ∈ frontier Ωi,
        ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ F p.1 t p.2) (Set.Ioo (-ε₀) ε₀ ×ˢ Set.univ) := by
  rw [HasC2BoundaryData]

/-- Partial derivative `∂_ε H(ε, t, ζ)`. -/
def partialEps {n : ℕ} (H : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (ε : ℝ) (t : EuclideanSpace ℝ (Fin n)) (ζ : ℝ) : ℝ :=
  deriv (fun r ↦ H r t ζ) ε

/-- Partial derivative `∂_ζ H(ε, t, ζ)`. -/
def partialZeta {n : ℕ} (H : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (ε : ℝ) (t : EuclideanSpace ℝ (Fin n)) (ζ : ℝ) : ℝ :=
  deriv (fun z ↦ H ε t z) ζ

/-- Second partial derivative `∂²_ε F(ε, t, ζ)`. -/
def partialEps2 {n : ℕ} (F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (ε : ℝ) (t : EuclideanSpace ℝ (Fin n)) (ζ : ℝ) : ℝ :=
  deriv (fun r ↦ partialEps F r t ζ) ε

/-- Mixed second partial derivative `∂_ε ∂_ζ F(ε, t, ζ)`. -/
def partialEpsZeta {n : ℕ} (F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (ε : ℝ) (t : EuclideanSpace ℝ (Fin n)) (ζ : ℝ) : ℝ :=
  deriv (fun r ↦ partialZeta F r t ζ) ε

/-- Second partial derivative `∂²_ζ F(ε, t, ζ)`. -/
def partialZeta2 {n : ℕ} (F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (ε : ℝ) (t : EuclideanSpace ℝ (Fin n)) (ζ : ℝ) : ℝ :=
  deriv (fun z ↦ partialZeta F ε t z) ζ

theorem partialEps_def {n : ℕ} (H : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (ε : ℝ) (t : EuclideanSpace ℝ (Fin n)) (ζ : ℝ) :
    partialEps H ε t ζ = deriv (fun r ↦ H r t ζ) ε := by
  rw [partialEps]

theorem partialZeta_def {n : ℕ} (H : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (ε : ℝ) (t : EuclideanSpace ℝ (Fin n)) (ζ : ℝ) :
    partialZeta H ε t ζ = deriv (fun z ↦ H ε t z) ζ := by
  rw [partialZeta]

theorem partialEps2_def {n : ℕ} (F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (ε : ℝ) (t : EuclideanSpace ℝ (Fin n)) (ζ : ℝ) :
    partialEps2 F ε t ζ = deriv (fun r ↦ partialEps F r t ζ) ε := by
  rw [partialEps2]

theorem partialEpsZeta_def {n : ℕ} (F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (ε : ℝ) (t : EuclideanSpace ℝ (Fin n)) (ζ : ℝ) :
    partialEpsZeta F ε t ζ = deriv (fun r ↦ partialZeta F r t ζ) ε := by
  rw [partialEpsZeta]

theorem partialZeta2_def {n : ℕ} (F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (ε : ℝ) (t : EuclideanSpace ℝ (Fin n)) (ζ : ℝ) :
    partialZeta2 F ε t ζ = deriv (fun z ↦ partialZeta F ε t z) ζ := by
  rw [partialZeta2]

theorem partialZeta_zero_eq_zeroOrderMatchConst {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} {hdom : IsTransmissionDomainPair α Ωo Ωi}
    {fo : BoundaryC1Holder α Ωo} {F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi) {t : EuclideanSpace ℝ (Fin n)}
    (ht : t ∈ frontier Ωi) :
    partialZeta F 0 t ζi = zeroOrderMatchConst hζ :=
  deriv_zeroOrderMatch_eq hζ ht

theorem hasC2BoundaryData_hasFDerivAt_partial {n : ℕ} {ε₀ : ℝ}
    {Ωi : Set (EuclideanSpace ℝ (Fin n))} {F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hF : HasC2BoundaryData ε₀ Ωi F) {t : EuclideanSpace ℝ (Fin n)} (ht : t ∈ frontier Ωi)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (-ε₀) ε₀) (ζ : ℝ) :
    HasDerivAt (fun r ↦ F r t ζ) (partialEps F ε t ζ) ε ∧
    HasDerivAt (fun z ↦ F ε t z) (partialZeta F ε t ζ) ζ ∧
    HasDerivAt (fun r ↦ partialEps F r t ζ) (partialEps2 F ε t ζ) ε ∧
    HasDerivAt (fun r ↦ partialZeta F r t ζ) (partialEpsZeta F ε t ζ) ε ∧
    HasDerivAt (fun z ↦ partialZeta F ε t z) (partialZeta2 F ε t ζ) ζ := by
  let g : ℝ × ℝ → ℝ := fun p ↦ F p.1 t p.2
  have hg_cd : ContDiffOn ℝ 2 g (Set.Ioo (-ε₀) ε₀ ×ˢ Set.univ) := hF t ht
  have hopen : IsOpen (Set.Ioo (-ε₀) ε₀ ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hpt : (ε, ζ) ∈ Set.Ioo (-ε₀) ε₀ ×ˢ (Set.univ : Set ℝ) := ⟨hε, Set.mem_univ ζ⟩
  have hg_at : ContDiffAt ℝ 2 g (ε, ζ) := hg_cd.contDiffAt (hopen.mem_nhds hpt)
  have h1 : ContDiffOn ℝ 1 (fun r ↦ g (r, ζ)) (Set.Ioo (-ε₀) ε₀) :=
    (hg_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun r hr ↦ ⟨hr, Set.mem_univ ζ⟩).of_le one_le_two
  have h2 : ContDiffOn ℝ 1 (fun z ↦ g (ε, z)) Set.univ :=
    (hg_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun z _ ↦ ⟨hε, Set.mem_univ z⟩).of_le one_le_two
  have hg1_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ g p (1, 0))
      (Set.Ioo (-ε₀) ε₀ ×ˢ Set.univ) :=
    ((hg_cd.fderiv_of_isOpen hopen (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
      contDiffOn_const)
  have hg2_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ g p (0, 1))
      (Set.Ioo (-ε₀) ε₀ ×ˢ Set.univ) :=
    ((hg_cd.fderiv_of_isOpen hopen (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
      contDiffOn_const)
  have heq1 : ∀ r ∈ Set.Ioo (-ε₀) ε₀, ∀ z : ℝ,
      partialEps F r t z = fderiv ℝ g (r, z) (1, 0) := fun r hr z ↦ by
    have hmem : (r, z) ∈ Set.Ioo (-ε₀) ε₀ ×ˢ (Set.univ : Set ℝ) := ⟨hr, Set.mem_univ z⟩
    have hdiff := ((hg_cd.contDiffAt (hopen.mem_nhds hmem)).differentiableAt
      (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).hasFDerivAt
    have hlin := (hasDerivAt_id r).prodMk (hasDerivAt_const r z)
    rw [partialEps_def]
    exact (hdiff.comp_hasDerivAt r hlin).deriv
  have heq2 : ∀ r ∈ Set.Ioo (-ε₀) ε₀, ∀ z : ℝ,
      partialZeta F r t z = fderiv ℝ g (r, z) (0, 1) := fun r hr z ↦ by
    have hmem : (r, z) ∈ Set.Ioo (-ε₀) ε₀ ×ˢ (Set.univ : Set ℝ) := ⟨hr, Set.mem_univ z⟩
    have hdiff := ((hg_cd.contDiffAt (hopen.mem_nhds hmem)).differentiableAt
      (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).hasFDerivAt
    have hlin := (hasDerivAt_const z r).prodMk (hasDerivAt_id z)
    rw [partialZeta_def]
    exact (hdiff.comp_hasDerivAt z hlin).deriv
  have hd_eps : DifferentiableAt ℝ (fun r ↦ g (r, ζ)) ε :=
    (h1.contDiffAt (isOpen_Ioo.mem_nhds hε)).differentiableAt one_ne_zero
  have hd_zeta : DifferentiableAt ℝ (fun z ↦ g (ε, z)) ζ :=
    (h2.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ ζ))).differentiableAt one_ne_zero
  have hd_eps2 : DifferentiableAt ℝ (fun r ↦ partialEps F r t ζ) ε := by
    have hcon : (fun r ↦ partialEps F r t ζ) =ᶠ[𝓝 ε] fun r ↦ fderiv ℝ g (r, ζ) (1, 0) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hε) fun r hr ↦ heq1 r hr ζ
    refine hcon.differentiableAt_iff.mpr ?_
    exact ((hg1_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun r hr ↦ ⟨hr, Set.mem_univ ζ⟩).contDiffAt (isOpen_Ioo.mem_nhds hε)).differentiableAt
      one_ne_zero
  have hd_ez : DifferentiableAt ℝ (fun r ↦ partialZeta F r t ζ) ε := by
    have hcon : (fun r ↦ partialZeta F r t ζ) =ᶠ[𝓝 ε] fun r ↦ fderiv ℝ g (r, ζ) (0, 1) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hε) fun r hr ↦ heq2 r hr ζ
    refine hcon.differentiableAt_iff.mpr ?_
    exact ((hg2_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun r hr ↦ ⟨hr, Set.mem_univ ζ⟩).contDiffAt (isOpen_Ioo.mem_nhds hε)).differentiableAt
      one_ne_zero
  have hd_zz : DifferentiableAt ℝ (fun z ↦ partialZeta F ε t z) ζ := by
    have hcon : (fun z ↦ partialZeta F ε t z) = fun z ↦ fderiv ℝ g (ε, z) (0, 1) :=
      funext fun z ↦ heq2 ε hε z
    rw [hcon]
    exact ((hg2_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun z _ ↦ ⟨hε, Set.mem_univ z⟩).contDiffAt
      (isOpen_univ.mem_nhds (Set.mem_univ ζ))).differentiableAt one_ne_zero
  exact ⟨hd_eps.hasDerivAt, hd_zeta.hasDerivAt, hd_eps2.hasDerivAt,
    hd_ez.hasDerivAt, hd_zz.hasDerivAt⟩

end OuterDirichletAndBoundaryHypotheses

section NemytskiiOperators

/-- Pointwise superposition (Nemytskii) operator `𝒩_H(ε, v)(t) = H(ε, t, v(t))` of Section 7
on `frontier Ωi`. -/
def nemytskiiFun {n : ℕ} (Ωi : Set (EuclideanSpace ℝ (Fin n)))
    (H : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (ε : ℝ) (v : frontier Ωi → ℝ)
    (t : frontier Ωi) : ℝ :=
  H ε t.1 (v t)

@[simp]
theorem nemytskiiFun_apply {n : ℕ} (Ωi : Set (EuclideanSpace ℝ (Fin n)))
    (H : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (ε : ℝ) (v : frontier Ωi → ℝ)
    (t : frontier Ωi) :
    nemytskiiFun Ωi H ε v t = H ε t.1 (v t) := by
  rw [nemytskiiFun]

/-- Real analyticity of the Nemytskii operator `𝒩_H` from `(-ε₀, ε₀) × C^{1,α}(∂Ωi)` into
`C^{1,α}(∂Ωi)`. -/
@[expose] def HasC1HolderNemytskii {n : ℕ} (α : ℝ≥0) (ε₀ : ℝ)
    (Ωi : Set (EuclideanSpace ℝ (Fin n))) (H : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ∃ NH : ℝ × BoundaryC1Holder α Ωi → BoundaryC1Holder α Ωi,
    AnalyticOnNhd ℝ NH (Set.Ioo (-ε₀) ε₀ ×ˢ Set.univ) ∧
    ∀ ε ∈ Set.Ioo (-ε₀) ε₀, ∀ v : BoundaryC1Holder α Ωi, ∀ t : frontier Ωi,
      NH (ε, v) t = H ε t.1 (v t)

/-- Real analyticity of the Nemytskii operator `𝒩_H` from `(-ε₀, ε₀) × C^{1,α}(∂Ωi)` into
`C^{0,α}(∂Ωi)`. -/
@[expose] def HasHolderNemytskii {n : ℕ} (α : ℝ≥0) (ε₀ : ℝ)
    (Ωi : Set (EuclideanSpace ℝ (Fin n))) (H : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ∃ NH : ℝ × BoundaryC1Holder α Ωi → TauCeti.HolderSpace α (frontier Ωi) ℝ,
    AnalyticOnNhd ℝ NH (Set.Ioo (-ε₀) ε₀ ×ˢ Set.univ) ∧
    ∀ ε ∈ Set.Ioo (-ε₀) ε₀, ∀ v : BoundaryC1Holder α Ωi, ∀ t : frontier Ωi,
      NH (ε, v) t = H ε t.1 (v t)

/-- Canonical `C^{1,α}(∂Ωi)`-valued Nemytskii operator associated with `HasC1HolderNemytskii`. -/
def nemytskiiC1HolderOp {n : ℕ} {α : ℝ≥0} {ε₀ : ℝ}
    {Ωi : Set (EuclideanSpace ℝ (Fin n))} {H : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hH : HasC1HolderNemytskii α ε₀ Ωi H) :
    ℝ × BoundaryC1Holder α Ωi → BoundaryC1Holder α Ωi :=
  hH.choose

theorem analyticOnNhd_nemytskiiC1HolderOp {n : ℕ} {α : ℝ≥0} {ε₀ : ℝ}
    {Ωi : Set (EuclideanSpace ℝ (Fin n))} {H : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hH : HasC1HolderNemytskii α ε₀ Ωi H) :
    AnalyticOnNhd ℝ (nemytskiiC1HolderOp hH) (Set.Ioo (-ε₀) ε₀ ×ˢ Set.univ) := by
  exact hH.choose_spec.1

@[simp]
theorem nemytskiiC1HolderOp_apply {n : ℕ} {α : ℝ≥0} {ε₀ : ℝ}
    {Ωi : Set (EuclideanSpace ℝ (Fin n))} {H : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hH : HasC1HolderNemytskii α ε₀ Ωi H) {ε : ℝ} (hε : ε ∈ Set.Ioo (-ε₀) ε₀)
    (v : BoundaryC1Holder α Ωi) (t : frontier Ωi) :
    nemytskiiC1HolderOp hH (ε, v) t = H ε t.1 (v t) := by
  exact hH.choose_spec.2 ε hε v t

/-- Canonical `C^{0,α}(∂Ωi)`-valued Nemytskii operator associated with `HasHolderNemytskii`. -/
def nemytskiiHolderOp {n : ℕ} {α : ℝ≥0} {ε₀ : ℝ}
    {Ωi : Set (EuclideanSpace ℝ (Fin n))} {H : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hH : HasHolderNemytskii α ε₀ Ωi H) :
    ℝ × BoundaryC1Holder α Ωi → TauCeti.HolderSpace α (frontier Ωi) ℝ :=
  hH.choose

theorem analyticOnNhd_nemytskiiHolderOp {n : ℕ} {α : ℝ≥0} {ε₀ : ℝ}
    {Ωi : Set (EuclideanSpace ℝ (Fin n))} {H : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hH : HasHolderNemytskii α ε₀ Ωi H) :
    AnalyticOnNhd ℝ (nemytskiiHolderOp hH) (Set.Ioo (-ε₀) ε₀ ×ˢ Set.univ) := by
  exact hH.choose_spec.1

@[simp]
theorem nemytskiiHolderOp_apply {n : ℕ} {α : ℝ≥0} {ε₀ : ℝ}
    {Ωi : Set (EuclideanSpace ℝ (Fin n))} {H : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hH : HasHolderNemytskii α ε₀ Ωi H) {ε : ℝ} (hε : ε ∈ Set.Ioo (-ε₀) ε₀)
    (v : BoundaryC1Holder α Ωi) (t : frontier Ωi) :
    nemytskiiHolderOp hH (ε, v) t = H ε t.1 (v t) := by
  exact hH.choose_spec.2 ε hε v t

/-- Hypothesis `\eqref{realanalhp}` of Section 7: `𝒩_F` is real analytic from
`(-ε₀, ε₀) × C^{1,α}(∂Ωi)` to `C^{1,α}(∂Ωi)`, and `𝒩_G` is real analytic from
`(-ε₀, ε₀) × C^{1,α}(∂Ωi)` to `C^{0,α}(∂Ωi)`. -/
@[expose] def HasRealAnalyticNemytskii {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (_hdom : IsTransmissionDomainPair α Ωo Ωi)
    (F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  HasC1HolderNemytskii α (criticalRadius Ωo Ωi) Ωi F ∧
  HasHolderNemytskii α (criticalRadius Ωo Ωi) Ωi G

theorem hasRealAnalyticNemytskii_iff {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    HasRealAnalyticNemytskii hdom F G ↔
      HasC1HolderNemytskii α (criticalRadius Ωo Ωi) Ωi F ∧
      HasHolderNemytskii α (criticalRadius Ωo Ωi) Ωi G := by
  rw [HasRealAnalyticNemytskii]

/-- Canonical `C^{1,α}(∂Ωi)` Nemytskii operator `𝒩_F` under `\eqref{realanalhp}`. -/
def nemytskiiOpF {n : ℕ} {α : ℝ≥0} {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    {hdom : IsTransmissionDomainPair α Ωo Ωi}
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hra : HasRealAnalyticNemytskii hdom F G) :
    ℝ × BoundaryC1Holder α Ωi → BoundaryC1Holder α Ωi :=
  nemytskiiC1HolderOp hra.1

/-- Canonical `C^{0,α}(∂Ωi)` Nemytskii operator `𝒩_G` under `\eqref{realanalhp}`. -/
def nemytskiiOpG {n : ℕ} {α : ℝ≥0} {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    {hdom : IsTransmissionDomainPair α Ωo Ωi}
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hra : HasRealAnalyticNemytskii hdom F G) :
    ℝ × BoundaryC1Holder α Ωi → TauCeti.HolderSpace α (frontier Ωi) ℝ :=
  nemytskiiHolderOp hra.2

theorem analyticOnNhd_nemytskiiOpF {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} {hdom : IsTransmissionDomainPair α Ωo Ωi}
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hra : HasRealAnalyticNemytskii hdom F G) :
    AnalyticOnNhd ℝ (nemytskiiOpF hra)
      (Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi) ×ˢ Set.univ) := by
  exact analyticOnNhd_nemytskiiC1HolderOp hra.1

theorem analyticOnNhd_nemytskiiOpG {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} {hdom : IsTransmissionDomainPair α Ωo Ωi}
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hra : HasRealAnalyticNemytskii hdom F G) :
    AnalyticOnNhd ℝ (nemytskiiOpG hra)
      (Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi) ×ˢ Set.univ) := by
  exact analyticOnNhd_nemytskiiHolderOp hra.2

@[simp]
theorem nemytskiiOpF_apply {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} {hdom : IsTransmissionDomainPair α Ωo Ωi}
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hra : HasRealAnalyticNemytskii hdom F G)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi))
    (v : BoundaryC1Holder α Ωi) (t : frontier Ωi) :
    nemytskiiOpF hra (ε, v) t = F ε t.1 (v t) := by
  exact nemytskiiC1HolderOp_apply hra.1 hε v t

@[simp]
theorem nemytskiiOpG_apply {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} {hdom : IsTransmissionDomainPair α Ωo Ωi}
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hra : HasRealAnalyticNemytskii hdom F G)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi))
    (v : BoundaryC1Holder α Ωi) (t : frontier Ωi) :
    nemytskiiOpG hra (ε, v) t = G ε t.1 (v t) := by
  exact nemytskiiHolderOp_apply hra.2 hε v t

end NemytskiiOperators

section ClassicalPotentialAndAppendix

private lemma harmonicClosureC1Holder_eq_of_eqOn_open {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u v : HarmonicClosureC1Holder α Ω}
    (h : ∀ x (hx : x ∈ Ω), u ⟨x, subset_closure hx⟩ = v ⟨x, subset_closure hx⟩) : u = v := by
  apply HarmonicClosureC1Holder.ext; intro z
  by_contra hne
  have hdiff_cont : Continuous (fun w : closure Ω ↦
      u.toClosureC1Holder.valHolder w - v.toClosureC1Holder.valHolder w) :=
    u.toClosureC1Holder.valHolder.continuous.sub v.toClosureC1Holder.valHolder.continuous
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    (hdiff_cont.continuousAt : ContinuousAt _ z)
    |u z - v z| (abs_pos.mpr (sub_ne_zero.mpr hne))
  obtain ⟨y, hy_mem, hyd⟩ := Metric.mem_closure_iff.mp z.2 δ hδ
  have hd := hball (x := ⟨y, subset_closure hy_mem⟩)
    (by simpa [Subtype.dist_eq, dist_comm] using hyd)
  simp only [ClosureC1Holder.valHolder_apply, HarmonicClosureC1Holder.toClosureC1Holder_apply,
    h y hy_mem, sub_self, Real.dist_eq, zero_sub, abs_neg] at hd
  exact lt_irrefl _ hd

private lemma normalDerivCLM_constCLM_eq_zero {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (c : ℝ) :
    HarmonicClosureC1Holder.normalDerivCLM hΩ
      (HarmonicClosureC1Holder.constCLM (α := α) (U := Ω) c) = 0 := by
  ext z
  rw [HarmonicClosureC1Holder.normalDerivCLM_apply, HarmonicClosureC1Holder.gradHolder_eq,
    TauCeti.HolderSpace.zero_apply]
  have hceq : (HarmonicClosureC1Holder.constCLM (α := α) (U := Ω) c).toClosureC1Holder =
      ClosureC1Holder.constCLM c := by
    apply ClosureC1Holder.ext; intro w; simp
  rw [hceq, ClosureC1Holder.gradHolder_constCLM, TauCeti.HolderSpace.zero_apply,
    _root_.zero_apply]

private lemma singleLayerPotential_zero_of_closure {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω) :
    singleLayerPotential Ω
      (extFrontierFun Ω fun w ↦ (0 : TauCeti.HolderSpace α (frontier Ω) ℝ) w) x = 0 := by
  rw [← singleLayerPlusCLM_apply hn hα₀ hα₁ hΩ 0 ⟨x, hx⟩, map_zero,
    HarmonicClosureC1Holder.zero_apply]

private lemma singleLayerPotential_zero_of_compl {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (closure Ω)ᶜ) :
    singleLayerPotential Ω
      (extFrontierFun Ω fun w ↦ (0 : TauCeti.HolderSpace α (frontier Ω) ℝ) w) x = 0 := by
  obtain ⟨R₀, hR₀⟩ := hΩ.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R : ℝ := max (max R₀ 0) ‖x‖ + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  have hcl : closure Ω ⊆ Metric.ball 0 R :=
    (closure_minimal hR₀ isClosed_closedBall).trans fun y hy ↦ mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hy).trans_lt (by
        dsimp only [R]; linarith [le_max_left R₀ 0, le_max_left (max R₀ 0) ‖x‖]))
  have hx_mem : x ∈ Metric.ball 0 R \ closure Ω :=
    ⟨mem_ball_zero_iff.mpr (by dsimp only [R]; linarith [le_max_right (max R₀ 0) ‖x‖]), hx⟩
  have h0 : singleLayerMinusShellCLM hn hα₀ hα₁ hΩ hR hcl 0 ⟨x, subset_closure hx_mem⟩ = 0 := by
    rw [map_zero, HarmonicClosureC1Holder.zero_apply]
  rwa [singleLayerMinusShellCLM_apply] at h0

/-- **Theorem 3.4(i)–(iv)** (`\label{sdp}` of `arXiv:2211.12533v1`): single-layer harmonicity away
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

/-- **Theorem 3.4(v)–(viii)** (`\label{sdp}` of `arXiv:2211.12533v1`): double-layer harmonicity,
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

/-- **Theorem 3.5** (`\label{Schaudercompact}` of `arXiv:2211.12533v1`): compactness of
`W_{∂Ω} : C^{1,α}(∂Ω) →L[ℝ] C^{1,α}(∂Ω)`. -/
theorem doubleLayerBoundary_isCompact {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    IsCompactOperator (doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ) :=
  isCompactOperator_doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ

/-- **Theorem 3.6(i)** (`\label{fredalt}` of `arXiv:2211.12533v1`) on single-hole perforated
domains `Ωo \ closure Ωh`: `μ ∈ ker(1/2 I + W_{∂Ω})` if and only if `μ` vanishes on `∂Ωo` and is
constant on `∂Ωh`. -/
theorem doubleLayerHalfAdd_ker_perforated_domain {n : ℕ} {α : ℝ≥0}
    {Ωo Ωh : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωh)
    (hcl : closure Ωh ⊆ Ωo) (μ : BoundaryC1Holder α (Ωo \ closure Ωh)) :
    ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (BoundaryC1Holder α (Ωo \ closure Ωh)) +
      doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁
        (isBoundedCkHolderDomain_sdiff_closure hdom.hΩo hdom.hΩi hcl)) μ = 0 ↔
    (∀ z : frontier (Ωo \ closure Ωh), z.1 ∈ frontier Ωo → μ z = 0) ∧
      ∃ c : ℝ, ∀ z : frontier (Ωo \ closure Ωh), z.1 ∈ frontier Ωh → μ z = c := by
  let hΩ := isBoundedCkHolderDomain_sdiff_closure hdom.hΩo hdom.hΩi hcl
  refine ⟨doubleLayerHalfAdd_ker_perforated hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo hdom.hΩi hcl
      hdom.hΩo_ext_conn hdom.hΩi_conn, ?_⟩
  rintro ⟨hμo, c, hμh⟩
  have hw0 : doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hΩ μ = 0 := by
    apply harmonicClosureC1Holder_eq_of_eqOn_open
    intro x hx
    rw [HarmonicClosureC1Holder.zero_apply,
      doubleLayerPlusCLM_apply_of_mem hdom.hn hdom.hα₀ hdom.hα₁ hΩ μ hx,
      doubleLayerPotential_def,
      euclideanSurfaceMeasure_sdiff_closure hdom.hC1o hdom.hC1i hcl]
    let f_int : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      fderiv ℝ (laplaceFundamentalSolution n) (x - y)
        (TauCeti.PDE.c1OutwardNormal hdom.hn_pos (Ωo \ closure Ωh) y) *
        extFrontierFun (Ωo \ closure Ωh) (fun w ↦ μ w) y
    have hae_o : f_int =ᵐ[TauCeti.PDE.euclideanSurfaceMeasure Ωo] fun _ ↦ (0 : ℝ) := by
      rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
        ae_restrict_iff' isClosed_frontier.measurableSet]
      refine Filter.Eventually.of_forall fun y hy ↦ ?_
      have hy_fr := frontier_outer_subset hdom.hC1o hdom.hC1i hcl hy
      dsimp only [f_int]
      rw [extFrontierFun_of_mem _ hy_fr, hμo ⟨y, hy_fr⟩ hy, mul_zero]
    have hf_o : Integrable f_int (TauCeti.PDE.euclideanSurfaceMeasure Ωo) :=
      (integrable_zero _ _ _).congr hae_o.symm
    let u_c : HarmonicClosureC1Holder α Ωh := HarmonicClosureC1Holder.constCLM c
    let g_h : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      fderiv ℝ (laplaceFundamentalSolution n) (x - y)
        (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωh y) *
        extFrontierFun Ωh (fun w ↦ HarmonicClosureC1Holder.boundaryTraceCLM hdom.hΩi u_c w) y
    have hae_h : f_int =ᵐ[TauCeti.PDE.euclideanSurfaceMeasure Ωh] fun y ↦ -g_h y := by
      rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
        ae_restrict_iff' isClosed_frontier.measurableSet]
      refine Filter.Eventually.of_forall fun y hy ↦ ?_
      have hy_fr := frontier_inner_subset hdom.hC1o hdom.hC1i hcl hy
      dsimp only [f_int, g_h]
      rw [c1OutwardNormal_sdiff_closure_inner hdom.hC1o hdom.hC1i hcl hy, map_neg,
        extFrontierFun_of_mem _ hy_fr, hμh ⟨y, hy_fr⟩ hy, extFrontierFun_of_mem _ hy,
        HarmonicClosureC1Holder.boundaryTraceCLM_apply, HarmonicClosureC1Holder.constCLM_apply,
        neg_mul]
    have hf_h : Integrable f_int (TauCeti.PDE.euclideanSurfaceMeasure Ωh) := by
      have : IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ωh) := by
        refine ⟨?_⟩
        rw [TauCeti.PDE.euclideanSurfaceMeasure_univ]
        have hf := hdom.hfin_i
        rwa [TauCeti.PDE.euclideanSurfaceMeasure_apply Ωh isClosed_frontier.measurableSet,
          inter_self] at hf
      refine Integrable.congr ?_ hae_h.symm
      have hcont_k : ContinuousOn (fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x - y))
          (frontier Ωh) := fun y hy ↦
        ((analyticOnNhd_fderiv_laplaceFundamentalSolution n (x - y)
          (mem_compl_singleton_iff.mpr (sub_ne_zero.mpr fun heq ↦
            hx.2 (heq ▸ frontier_subset_closure hy)))).continuousAt.comp
          (continuousAt_const.sub continuousAt_id)).continuousWithinAt
      have hcomp_h : IsCompact (frontier Ωh) :=
        hdom.hΩi.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier
          frontier_subset_closure
      obtain ⟨B, hB⟩ := hcomp_h.exists_bound_of_continuousOn hcont_k
      have hmeas : AEStronglyMeasurable (fun y ↦ -g_h y)
          (TauCeti.PDE.euclideanSurfaceMeasure Ωh) := by
        rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
        refine ContinuousOn.aestronglyMeasurable (fun y hy ↦ ?_) isClosed_frontier.measurableSet
        have hcont_n : ContinuousWithinAt (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωh)
            (frontier Ωh) y := by
          have hc := continuousOn_iff_continuous_domRestrict.mpr
            ((c1OutwardNormalHolder hdom.hα_le_one hdom.hΩi).continuous.congr
              fun z ↦ c1OutwardNormalHolder_apply hdom.hα_le_one hdom.hΩi z)
          exact hc y hy
        have hcont_m : ContinuousWithinAt
            (extFrontierFun Ωh fun w ↦ HarmonicClosureC1Holder.boundaryTraceCLM hdom.hΩi u_c w)
            (frontier Ωh) y := by
          have hc := continuousOn_iff_continuous_domRestrict.mpr
            ((HarmonicClosureC1Holder.boundaryTraceCLM hdom.hΩi u_c).valHolder.continuous.congr
              fun z ↦ (BoundaryC1Holder.valHolder_apply _ z).trans
                (extFrontierFun_of_mem _ z.2).symm)
          exact hc y hy
        exact (((hcont_k y hy).clm_apply hcont_n).mul hcont_m).neg
      refine Integrable.of_bound hmeas (B * |c|) ?_
      rw [TauCeti.PDE.euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
      refine Filter.Eventually.of_forall fun y hy ↦ ?_
      dsimp only [g_h]
      rw [norm_neg, norm_mul, extFrontierFun_of_mem _ hy,
        HarmonicClosureC1Holder.boundaryTraceCLM_apply, HarmonicClosureC1Holder.constCLM_apply,
        Real.norm_eq_abs]
      have h1 := (fderiv ℝ (laplaceFundamentalSolution n) (x - y)).le_opNorm
        (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωh y)
      rw [TauCeti.PDE.norm_c1OutwardNormal hdom.hC1i hy, mul_one] at h1
      exact mul_le_mul (h1.trans (hB y hy)) le_rfl (abs_nonneg c)
        ((norm_nonneg _).trans (hB y hy))
    change -∫ y, f_int y ∂(TauCeti.PDE.euclideanSurfaceMeasure Ωo +
      TauCeti.PDE.euclideanSurfaceMeasure Ωh) = 0
    rw [integral_add_measure hf_o hf_h,
      (integral_congr_ae hae_o).trans (integral_zero (EuclideanSpace ℝ (Fin n)) ℝ), zero_add,
      integral_congr_ae hae_h, integral_neg, neg_neg]
    have hgr := greenRepresentation_exterior hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi u_c hx.2
    rw [normalDerivCLM_constCLM_eq_zero hdom.hΩi c,
      singleLayerPotential_zero_of_compl hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi hx.2,
      sub_zero, doubleLayerPotential_def] at hgr
    exact neg_eq_zero.mp hgr
  have htr := congrArg (HarmonicClosureC1Holder.boundaryTraceCLM hΩ) hw0
  rw [boundaryTrace_doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hΩ μ, map_zero] at htr
  simpa only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply] using htr

/-- **Theorem 3.6(ii)** (`\label{fredalt}` of `arXiv:2211.12533v1`) on preconnected domains `Ω`:
`μ ∈ ker(-1/2 I + W_{∂Ω})` if and only if `μ` is constant on `∂Ω`. -/
theorem doubleLayerHalfSub_ker_connected {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (hΩ_conn : IsPreconnected Ω)
    (μ : BoundaryC1Holder α Ω) :
    (-(2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (BoundaryC1Holder α Ω) +
      doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ) μ = 0 ↔
    ∃ c : ℝ, ∀ z : frontier Ω, μ z = c := by
  refine ⟨doubleLayerHalfSub_ker_eq_const_of_isPreconnected hn hα₀ hα₁ hΩ hΩ_conn, ?_⟩
  rintro ⟨c, hc⟩
  let u : HarmonicClosureC1Holder α Ω := HarmonicClosureC1Holder.constCLM c
  have htr : HarmonicClosureC1Holder.boundaryTraceCLM hΩ u = μ := by
    ext z
    rw [HarmonicClosureC1Holder.boundaryTraceCLM_apply, HarmonicClosureC1Holder.constCLM_apply,
      hc z]
  have hnd0 : HarmonicClosureC1Holder.normalDerivCLM hΩ u = 0 :=
    normalDerivCLM_constCLM_eq_zero hΩ c
  have hw_eq : doubleLayerPlusCLM hn hα₀ hα₁ hΩ μ = u := by
    apply harmonicClosureC1Holder_eq_of_eqOn_open
    intro x hx
    rw [doubleLayerPlusCLM_apply_of_mem hn hα₀ hα₁ hΩ μ hx]
    have hgr := greenRepresentation_interior hn hα₀ hα₁ hΩ u hx
    rw [htr, hnd0, singleLayerPotential_zero_of_closure hn hα₀ hα₁ hΩ (subset_closure hx),
      sub_zero] at hgr
    exact hgr
  have hbdry := congrArg (HarmonicClosureC1Holder.boundaryTraceCLM hΩ) hw_eq
  rw [boundaryTrace_doubleLayerPlusCLM hn hα₀ hα₁ hΩ μ, htr] at hbdry
  ext z
  have hz := congrArg (fun φ : BoundaryC1Holder α Ω ↦ φ z) hbdry
  simp only [BoundaryC1Holder.add_apply, BoundaryC1Holder.smul_apply, smul_eq_mul] at hz
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
    BoundaryC1Holder.add_apply, BoundaryC1Holder.smul_apply, BoundaryC1Holder.zero_apply,
    smul_eq_mul]
  linarith

/-- **Theorem 3.7(i)** (`\label{frediso}` of `arXiv:2211.12533v1`): `± 1/2 I + W_{∂Ω}` are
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

/-- **Theorem 3.7(ii)** (`\label{frediso}` of `arXiv:2211.12533v1`): for `τ ∈ (-1, 1)`,
`1/2 I + τ W^*_{∂Ω}` is a continuous linear automorphism of `C^{0,α}(∂Ω)`. -/
def adjointDoubleLayerPerturbCLE {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (hΩ_conn : IsPreconnected Ω)
    (hΩ_ext_conn : IsPreconnected (closure Ω)ᶜ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    TauCeti.HolderSpace α (frontier Ω) ℝ ≃L[ℝ] TauCeti.HolderSpace α (frontier Ω) ℝ :=
  adjointDoubleLayer_perturb_cle hn hα₀ hα₁ hΩ hΩ_conn hΩ_ext_conn (abs_lt.mpr hτ)

/-- **Definition 9.1** (`\label{anal}` of `arXiv:2211.12533v1`): real analyticity on an open set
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

/-- **Definition 9.2** (`\label{Pettisint}` of `arXiv:2211.12533v1`): interval Pettis integral
characterization via continuous linear functionals `L ∈ X'`. -/
theorem hasIntervalPettisIntegral_iff_dual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : ℝ → X} {a b : ℝ} {x : X} :
    MeasureTheory.HasIntervalPettisIntegral F a b x ↔
      ∀ L : StrongDual ℝ X,
        IntegrableOn (fun τ ↦ L (F τ)) (Set.Ioo a b) volume ∧ L x = ∫ τ in Set.Ioo a b, L (F τ) :=
  MeasureTheory.hasIntervalPettisIntegral_iff

/-- **Theorem 9.3** (`\label{Sf(w)A(tw)}` of `arXiv:2211.12533v1`): for a Banach-space map `A`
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
