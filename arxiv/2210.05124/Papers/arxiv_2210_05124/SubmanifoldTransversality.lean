module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abigail Hickok, "Persistence Diagram Bundles: A
Multidimensional Generalization of Vineyards", arXiv:2210.05124 (v2),
https://arxiv.org/abs/2210.05124. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Geometry.Manifold.Transversality.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import TauCeti.Analysis.Calculus.TransverseIntersection
import TauCeti.Geometry.Manifold.IsManifold.Pi
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Sard.Basic

/-!
# Submanifold Transversality, Regular Value Restrictions, and Multi-Function Sard Perturbations

This module develops the submanifold transversality, regular-value restriction, vector-valued Sard,
difference-operator surjectivity, and monotone perturbation-cone machinery underlying Section 4.3
and Appendix A.2 of Abigail Hickok, *Persistence Diagram Bundles: A Multidimensional Generalization
of Vineyards* (`arXiv:2210.05124v2`), proved under standard Lean axioms.

1. **Submanifold transversality and transverse intersections**: `IsTransverseSubmanifolds` models
   transverse intersection $S_1 \pitchfork S_2$ on a charted manifold (`theory.tex`, footnote 3,
   line 498). We prove symmetry, emptiness when $d_1 + d_2 < \dim E$, and the embedded submanifold
   structure and tangent-space intersection formula for $S_1 \cap S_2$ when $\dim E \le d_1 + d_2$.
2. **Regular value of restriction**: when a smooth embedded
   submanifold $Z \subseteq B$ intersects a regular fiber $g^{-1}(y)$ transversely, $y$ remains a
   regular value of the restriction $g|_Z : Z \to \mathbb{R}$ for every smooth-embedding manifold
   structure on $Z$.
3. **Multi-function Sard, difference operators, and monotone perturbation cone**: we establish
   Lebesgue nullity of critical values on `Fin m → ℝ`, pullback of Lebesgue-null sets along
   surjective linear operators, regular fiber submanifolds and coordinate tangent intersections,
   surjectivity of reduced and chain difference operators `pairDiffLinearMap`, and measurability,
   positive Lebesgue volume, and almost-everywhere restriction for the monotone perturbation cone
   `perturbationCone`.

## Main declarations

- `Papers.arxiv_2210_05124.IsTransverseSubmanifolds`,
  `Papers.arxiv_2210_05124.isTransverseSubmanifolds_def`,
  `Papers.arxiv_2210_05124.isTransverseSubmanifolds_iff`,
  `Papers.arxiv_2210_05124.IsTransverseSubmanifolds.symm`,
  `Papers.arxiv_2210_05124.inter_eq_empty_of_isTransverseSubmanifolds`,
  `Papers.arxiv_2210_05124.submanifoldTangentSubspace_inter_of_isTransverseSubmanifolds`,
  `Papers.arxiv_2210_05124.isEmbeddedSubmanifold_inter_of_isTransverseSubmanifolds`.
- `Papers.arxiv_2210_05124.not_submanifoldTangentSubspace_le_ker_of_isTransverseSubmanifolds`,
  `Papers.arxiv_2210_05124.surjective_mfderiv_comp_subtypeL_of_isTransverseSubmanifolds`,
  `Papers.arxiv_2210_05124.isRegularValue_restrict_submanifold_of_isSmoothEmbedding`,
  `Papers.arxiv_2210_05124.isRegularValue_restrict_submanifold`.
- `Papers.arxiv_2210_05124.volume_not_isRegularValue_eq_zero`,
  `Papers.arxiv_2210_05124.volume_preimage_eq_zero_of_surjective_linearMap`,
  `Papers.arxiv_2210_05124.ae_isRegularValue_comp_surjective_linearMap`,
  `Papers.arxiv_2210_05124.preimage_eq_empty_of_isRegularValue_of_finrank_lt`,
  `Papers.arxiv_2210_05124.isEmbeddedSubmanifold_preimage_of_isRegularValue`,
  `Papers.arxiv_2210_05124.isRegularPoint_coord_of_isRegularPoint`,
  `Papers.arxiv_2210_05124.submanifoldTangentSubspace_preimage_of_isRegularValue`,
  `Papers.arxiv_2210_05124.submanifoldTangentSubspace_preimage_eq_iInf_coord`,
  `Papers.arxiv_2210_05124.isRegularValue_fin_one_iff`.
- `Papers.arxiv_2210_05124.pairDiffLinearMap`,
  `Papers.arxiv_2210_05124.surjective_reducedDiffLinearMap`,
  `Papers.arxiv_2210_05124.surjective_chainDiffLinearMap`.
- `Papers.arxiv_2210_05124.perturbationCone`,
  `Papers.arxiv_2210_05124.measurableSet_perturbationCone`,
  `Papers.arxiv_2210_05124.volume_perturbationCone_pos`,
  `Papers.arxiv_2210_05124.ae_restrict_perturbationCone_of_ae`.

## Source correspondence

- `theory.tex`:
  - `\label{eq:Adef}` (lines 427–430): `Papers.arxiv_2210_05124.perturbationCone`,
    `Papers.arxiv_2210_05124.measurableSet_perturbationCone`,
    `Papers.arxiv_2210_05124.volume_perturbationCone_pos`,
    `Papers.arxiv_2210_05124.ae_restrict_perturbationCone_of_ae`.
  - Footnote 3 (line 498): `Papers.arxiv_2210_05124.IsTransverseSubmanifolds`,
    `Papers.arxiv_2210_05124.inter_eq_empty_of_isTransverseSubmanifolds`,
    `Papers.arxiv_2210_05124.submanifoldTangentSubspace_inter_of_isTransverseSubmanifolds`,
    `Papers.arxiv_2210_05124.isEmbeddedSubmanifold_inter_of_isTransverseSubmanifolds`.
  - `\label{lem:manifolds}` and `\label{lem:manifold_transverse}` (lines 497–527, 993–1010):
    `Papers.arxiv_2210_05124.ae_isRegularValue_comp_surjective_linearMap`,
    `Papers.arxiv_2210_05124.surjective_reducedDiffLinearMap`,
    `Papers.arxiv_2210_05124.surjective_chainDiffLinearMap`.
  - `\label{lem:RV_restriction}` (lines 1039–1052):
    `Papers.arxiv_2210_05124.not_submanifoldTangentSubspace_le_ker_of_isTransverseSubmanifolds`,
    `Papers.arxiv_2210_05124.isRegularValue_restrict_submanifold`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_05124

open Filter Function MeasureTheory Module Set Topology
open scoped ContDiff Manifold MeasureTheory Topology

/-! ### Section 1: Submanifold Transversality and Transverse Intersection -/

section SubmanifoldTransversalityDefs

variable {E H B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace B] [ChartedSpace H B]

/-- Two subsets `S₁, S₂ ⊆ B` of a charted real manifold `(B, I)` intersect transversely
(`S₁ pitchfork S₂`) if at every common point `p ∈ S₁ ∩ S₂`, their intrinsic tangent subspaces span
the ambient tangent space `TangentSpace I p`. -/
def IsTransverseSubmanifolds (I : ModelWithCorners ℝ E H) (S₁ S₂ : Set B) : Prop :=
  ∀ p ∈ S₁ ∩ S₂,
    Manifold.submanifoldTangentSubspace I S₁ p ⊔ Manifold.submanifoldTangentSubspace I S₂ p = ⊤

/-- Unfolding characterization of `IsTransverseSubmanifolds`. -/
theorem isTransverseSubmanifolds_def (I : ModelWithCorners ℝ E H) (S₁ S₂ : Set B) :
    IsTransverseSubmanifolds I S₁ S₂ ↔
      ∀ p ∈ S₁ ∩ S₂,
        Manifold.submanifoldTangentSubspace I S₁ p ⊔
          Manifold.submanifoldTangentSubspace I S₂ p = ⊤ :=
  Iff.rfl

@[simp, grind =]
theorem isTransverseSubmanifolds_iff {I : ModelWithCorners ℝ E H} {S₁ S₂ : Set B} :
    IsTransverseSubmanifolds I S₁ S₂ ↔
      ∀ p, p ∈ S₁ → p ∈ S₂ →
        Manifold.submanifoldTangentSubspace I S₁ p ⊔
          Manifold.submanifoldTangentSubspace I S₂ p = ⊤ :=
  ⟨fun h p hp₁ hp₂ ↦ h p ⟨hp₁, hp₂⟩, fun h p hp ↦ h p hp.1 hp.2⟩

/-- Symmetry of submanifold transversality. -/
theorem IsTransverseSubmanifolds.symm {I : ModelWithCorners ℝ E H} {S₁ S₂ : Set B}
    (h : IsTransverseSubmanifolds I S₁ S₂) :
    IsTransverseSubmanifolds I S₂ S₁ := by
  rw [isTransverseSubmanifolds_iff] at h ⊢
  intro p hp₂ hp₁
  rw [sup_comm]
  exact h p hp₁ hp₂

/-- Disjoint subsets intersect transversely by vacuity. -/
theorem isTransverseSubmanifolds_of_inter_eq_empty {I : ModelWithCorners ℝ E H} {S₁ S₂ : Set B}
    (h : S₁ ∩ S₂ = ∅) :
    IsTransverseSubmanifolds I S₁ S₂ := by
  intro p hp
  rw [h] at hp
  exact hp.elim

/-- The empty set intersects any subset transversely on the left. -/
theorem isTransverseSubmanifolds_empty_left (I : ModelWithCorners ℝ E H) (S : Set B) :
    IsTransverseSubmanifolds I ∅ S :=
  isTransverseSubmanifolds_of_inter_eq_empty (empty_inter S)

/-- Any subset intersects the empty set transversely on the right. -/
theorem isTransverseSubmanifolds_empty_right (I : ModelWithCorners ℝ E H) (S : Set B) :
    IsTransverseSubmanifolds I S ∅ :=
  isTransverseSubmanifolds_of_inter_eq_empty (inter_empty S)

end SubmanifoldTransversalityDefs

section TransverseIntersection

variable {E H B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]

/-- Reading an embedded submanifold in the preferred extended chart `extChartAt I p` produces a
smooth slice chart of `E` around `extChartAt I p p` flattening the chart image onto a subspace. -/
private theorem exists_extChart_sliceChart {d : ℕ} {S : Set B}
    (hS : Manifold.IsEmbeddedSubmanifold I ∞ d S) {p : B} (hp : p ∈ S) :
    ∃ (e' : OpenPartialHomeomorph E E) (L : Submodule ℝ E),
      extChartAt I p p ∈ e'.source ∧
      (∀ z ∈ e'.source, ContDiffAt ℝ ∞ e' z) ∧
      (∀ z ∈ e'.target, ContDiffAt ℝ ∞ e'.symm z) ∧
      TauCeti.IsSliceChart e' (L : Set E) (extChartAt I p '' (S ∩ (extChartAt I p).source)) ∧
      L.ClosedComplemented := by
  obtain ⟨hd, hcharts⟩ := (Manifold.isEmbeddedSubmanifold_def I ∞ d S).1 hS
  obtain ⟨e, hpsrc, hslice, he, hesymm⟩ := hcharts p hp
  let F := Fin d → ℝ
  let G := Fin (Module.finrank ℝ E - d) → ℝ
  have hdim : Module.finrank ℝ (F × G) = Module.finrank ℝ E := by
    simp only [F, G, Module.finrank_prod, Module.finrank_fin_fun]
    omega
  let A : (F × G) ≃L[ℝ] E := (LinearEquiv.ofFinrankEq (F × G) E hdim).toContinuousLinearEquiv
  let φ : OpenPartialHomeomorph B E := (chartAt H p).transHomeomorph I.toHomeomorph
  have hφ_src : φ.source = (extChartAt I p).source := by
    rw [OpenPartialHomeomorph.transHomeomorph_source, extChartAt_source]
  have hφ_tgt : φ.target = (extChartAt I p).target := by
    ext w
    simp only [φ, OpenPartialHomeomorph.transHomeomorph_target, mem_preimage,
      ModelWithCorners.toHomeomorph_symm_apply, extChartAt_target, I.range_eq_univ, mem_inter_iff,
      mem_univ, and_true]
  let e' : OpenPartialHomeomorph E E := (φ.symm.trans e).transHomeomorph A.toHomeomorph
  let L : Submodule ℝ E :=
    (LinearMap.ker (ContinuousLinearMap.snd ℝ F G).toLinearMap).map A.toLinearMap
  have hp_left : φ.symm (extChartAt I p p) = p :=
    (extChartAt I p).left_inv (mem_extChartAt_source p)
  have hpe' : extChartAt I p p ∈ e'.source := by
    rw [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, hφ_tgt]
    exact ⟨mem_extChartAt_target p, by simpa only [mem_preimage, hp_left] using hpsrc⟩
  have hc_fwd : ∀ z ∈ e'.source, ContDiffAt ℝ ∞ e' z := by
    intro z hz
    rw [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, hφ_tgt] at hz
    have h1 : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I p).symm z :=
      (contMDiffOn_extChartAt_symm (I := I) (x := p)).contMDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hz.1)
    have h2 : ContMDiffAt I 𝓘(ℝ, F × G) ∞ e ((extChartAt I p).symm z) :=
      he.contMDiffAt (e.open_source.mem_nhds hz.2)
    exact A.contDiff.contDiffAt.comp z (contMDiffAt_iff_contDiffAt.1 (h2.comp z h1))
  have hc_inv : ∀ w ∈ e'.target, ContDiffAt ℝ ∞ e'.symm w := by
    intro w hw
    rw [OpenPartialHomeomorph.transHomeomorph_target, mem_preimage,
      ContinuousLinearEquiv.coe_symm_toHomeomorph, OpenPartialHomeomorph.trans_target,
      OpenPartialHomeomorph.symm_target, hφ_src] at hw
    have h1 : ContMDiffAt 𝓘(ℝ, F × G) I ∞ e.symm (A.symm w) :=
      hesymm.contMDiffAt (e.open_target.mem_nhds hw.1)
    have hw_chart : e.symm (A.symm w) ∈ (chartAt H p).source := by
      have hw2 : e.symm (A.symm w) ∈ (extChartAt I p).source := hw.2
      rwa [extChartAt_source] at hw2
    have h2 : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I p) (e.symm (A.symm w)) :=
      contMDiffAt_extChartAt' hw_chart
    exact (contMDiffAt_iff_contDiffAt.1 (h2.comp (A.symm w) h1)).comp w A.symm.contDiff.contDiffAt
  have hsl :
      TauCeti.IsSliceChart e' (L : Set E) (extChartAt I p '' (S ∩ (extChartAt I p).source)) := by
    refine TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_
    rw [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, hφ_tgt] at hz
    have hz_img : z ∈ extChartAt I p '' (S ∩ (extChartAt I p).source) ↔
        (extChartAt I p).symm z ∈ S :=
      ⟨by rintro ⟨q, ⟨hqS, hqsrc⟩, rfl⟩; rwa [(extChartAt I p).left_inv hqsrc],
       fun hzS ↦ ⟨(extChartAt I p).symm z, ⟨hzS, (extChartAt I p).map_target hz.1⟩,
         (extChartAt I p).right_inv hz.1⟩⟩
    rw [hz_img]
    have hmem_e := hslice.mem_iff (y := (extChartAt I p).symm z) hz.2
    rw [hmem_e]
    change e ((extChartAt I p).symm z) ∈ Set.univ ×ˢ ({0} : Set G) ↔
      A (e ((extChartAt I p).symm z)) ∈ (L : Set E)
    simp only [L, mem_prod, mem_univ, mem_singleton_iff, true_and, SetLike.mem_coe,
      Submodule.mem_map, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.coe_snd']
    exact ⟨fun h0 ↦ ⟨e ((extChartAt I p).symm z), h0, rfl⟩,
      fun ⟨u, hu0, huA⟩ ↦ by rw [← A.injective huA]; exact hu0⟩
  exact ⟨e', L, hpe', hc_fwd, hc_inv, hsl,
    Submodule.ClosedComplemented.of_finiteDimensional_quotient L.isClosed_of_finiteDimensional⟩

/-- **Manifold Transverse Intersection (Low-Dimension Empty Case).** If two smooth embedded
submanifolds `S₁` and `S₂` of dimensions `d₁` and `d₂` intersect transversely and
`d₁ + d₂ < finrank ℝ E`, then `S₁ ∩ S₂ = ∅`. -/
theorem inter_eq_empty_of_isTransverseSubmanifolds {d₁ d₂ : ℕ} {S₁ S₂ : Set B}
    (hS₁ : Manifold.IsEmbeddedSubmanifold I ∞ d₁ S₁)
    (hS₂ : Manifold.IsEmbeddedSubmanifold I ∞ d₂ S₂)
    (htr : IsTransverseSubmanifolds I S₁ S₂)
    (hdim : d₁ + d₂ < Module.finrank ℝ E) :
    S₁ ∩ S₂ = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro p ⟨hp₁, hp₂⟩
  have hhr : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by simp
  have h1 := hS₁.finrank_submanifoldTangentSubspace hhr hp₁
  have h2 := hS₂.finrank_submanifoldTangentSubspace hhr hp₂
  have hsup := htr p ⟨hp₁, hp₂⟩
  have hineq := Submodule.finrank_sup_add_finrank_inf_eq
    (Manifold.submanifoldTangentSubspace I S₁ p)
    (Manifold.submanifoldTangentSubspace I S₂ p)
  have htanE : Module.finrank ℝ (TangentSpace I p) = Module.finrank ℝ E := rfl
  rw [hsup, finrank_top, htanE, h1, h2] at hineq
  omega

/-- **Manifold Transverse Intersection (Tangent Space Formula).** If two smooth embedded
submanifolds `S₁` and `S₂` intersect transversely, then at every `p ∈ S₁ ∩ S₂` the intrinsic
tangent subspace of `S₁ ∩ S₂` equals the intersection of the intrinsic tangent subspaces of `S₁`
and `S₂`. -/
theorem submanifoldTangentSubspace_inter_of_isTransverseSubmanifolds {d₁ d₂ : ℕ} {S₁ S₂ : Set B}
    (hS₁ : Manifold.IsEmbeddedSubmanifold I ∞ d₁ S₁)
    (hS₂ : Manifold.IsEmbeddedSubmanifold I ∞ d₂ S₂)
    (htr : IsTransverseSubmanifolds I S₁ S₂)
    {p : B} (hp : p ∈ S₁ ∩ S₂) :
    Manifold.submanifoldTangentSubspace I (S₁ ∩ S₂) p =
      Manifold.submanifoldTangentSubspace I S₁ p ⊓ Manifold.submanifoldTangentSubspace I S₂ p := by
  obtain ⟨e₁, L₁, hp₁, hc₁, hs₁, hsl₁, hL₁⟩ := exists_extChart_sliceChart hS₁ hp.1
  obtain ⟨e₂, L₂, hp₂, hc₂, hs₂, hsl₂, hL₂⟩ := exists_extChart_sliceChart hS₂ hp.2
  have hset : extChartAt I p '' ((S₁ ∩ S₂) ∩ (extChartAt I p).source) =
      (extChartAt I p '' (S₁ ∩ (extChartAt I p).source)) ∩
        (extChartAt I p '' (S₂ ∩ (extChartAt I p).source)) := by
    ext w
    constructor
    · rintro ⟨q, ⟨⟨hq₁, hq₂⟩, hqsrc⟩, rfl⟩
      exact ⟨⟨q, ⟨hq₁, hqsrc⟩, rfl⟩, ⟨q, ⟨hq₂, hqsrc⟩, rfl⟩⟩
    · rintro ⟨⟨q₁, ⟨hq₁, hq₁src⟩, rfl⟩, ⟨q₂, ⟨hq₂, hq₂src⟩, hEq⟩⟩
      have hqEq : q₂ = q₁ := (extChartAt I p).injOn hq₂src hq₁src hEq
      subst hqEq
      exact ⟨q₂, ⟨⟨hq₁, hq₂⟩, hq₂src⟩, rfl⟩
  let T₁ : Submodule ℝ E :=
    Submodule.span ℝ (tangentConeAt ℝ (extChartAt I p '' (S₁ ∩ (extChartAt I p).source))
      (extChartAt I p p))
  let T₂ : Submodule ℝ E :=
    Submodule.span ℝ (tangentConeAt ℝ (extChartAt I p '' (S₂ ∩ (extChartAt I p).source))
      (extChartAt I p p))
  have htr_chart : T₁ ⊔ T₂ = ⊤ := by
    have h := htr p hp
    rw [Manifold.submanifoldTangentSubspace_def, Manifold.submanifoldTangentSubspace_def] at h
    exact h
  have hI_compl : (T₁ ⊓ T₂).ClosedComplemented :=
    Submodule.ClosedComplemented.of_finiteDimensional_quotient
      (T₁ ⊓ T₂).isClosed_of_finiteDimensional
  have hspan := TauCeti.span_tangentConeAt_inter_of_span_tangentConeAt_sup_eq_top
    (n := ∞) (by simp) hsl₁ hsl₂ hp₁ hp₂ hc₁ hc₂
    ((hs₁ _ (e₁.map_source hp₁)).differentiableAt (by simp))
    ((hs₂ _ (e₂.map_source hp₂)).differentiableAt (by simp))
    htr_chart hL₁ hL₂ hI_compl
  rw [Manifold.submanifoldTangentSubspace_def, Manifold.submanifoldTangentSubspace_def,
    Manifold.submanifoldTangentSubspace_def, hset]
  exact hspan

/-- **Manifold Transverse Intersection Theorem.** If two smooth embedded submanifolds `S₁` and `S₂`
of dimensions `d₁` and `d₂` intersect transversely with `finrank ℝ E ≤ d₁ + d₂`, then `S₁ ∩ S₂` is
a smooth embedded submanifold of dimension `d₁ + d₂ - finrank ℝ E`. -/
theorem isEmbeddedSubmanifold_inter_of_isTransverseSubmanifolds {d₁ d₂ : ℕ} {S₁ S₂ : Set B}
    (hS₁ : Manifold.IsEmbeddedSubmanifold I ∞ d₁ S₁)
    (hS₂ : Manifold.IsEmbeddedSubmanifold I ∞ d₂ S₂)
    (htr : IsTransverseSubmanifolds I S₁ S₂)
    (hdim : Module.finrank ℝ E ≤ d₁ + d₂) :
    Manifold.IsEmbeddedSubmanifold I ∞ (d₁ + d₂ - Module.finrank ℝ E) (S₁ ∩ S₂) := by
  have hd₁ : d₁ ≤ Module.finrank ℝ E := ((Manifold.isEmbeddedSubmanifold_def I ∞ d₁ S₁).1 hS₁).1
  have hd₂ : d₂ ≤ Module.finrank ℝ E := ((Manifold.isEmbeddedSubmanifold_def I ∞ d₂ S₂).1 hS₂).1
  let d := d₁ + d₂ - Module.finrank ℝ E
  have hd_le : d ≤ Module.finrank ℝ E := by omega
  refine (Manifold.isEmbeddedSubmanifold_def I ∞ d (S₁ ∩ S₂)).2 ⟨hd_le, fun p hp ↦ ?_⟩
  obtain ⟨e₁, L₁, hp₁, hc₁, hs₁, hsl₁, hL₁⟩ := exists_extChart_sliceChart hS₁ hp.1
  obtain ⟨e₂, L₂, hp₂, hc₂, hs₂, hsl₂, hL₂⟩ := exists_extChart_sliceChart hS₂ hp.2
  let T₁ : Submodule ℝ E := Submodule.span ℝ
    (tangentConeAt ℝ (extChartAt I p '' (S₁ ∩ (extChartAt I p).source)) (extChartAt I p p))
  let T₂ : Submodule ℝ E := Submodule.span ℝ
    (tangentConeAt ℝ (extChartAt I p '' (S₂ ∩ (extChartAt I p).source)) (extChartAt I p p))
  have htr_chart : T₁ ⊔ T₂ = ⊤ := by
    have h := htr p hp
    rw [Manifold.submanifoldTangentSubspace_def, Manifold.submanifoldTangentSubspace_def] at h
    exact h
  have hI_compl : (T₁ ⊓ T₂).ClosedComplemented :=
    Submodule.ClosedComplemented.of_finiteDimensional_quotient
      (T₁ ⊓ T₂).isClosed_of_finiteDimensional
  obtain ⟨eE, hpeE, hcE, hsE, hslE⟩ :=
    TauCeti.exists_isSliceChart_inter_of_span_tangentConeAt_sup_eq_top
      (n := ∞) (by simp) hsl₁ hsl₂ hp₁ hp₂ hc₁ hc₂
      ((hs₁ _ (e₁.map_source hp₁)).differentiableAt (by simp))
      ((hs₂ _ (e₂.map_source hp₂)).differentiableAt (by simp))
      htr_chart hL₁ hL₂ hI_compl
  have hhr : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by simp
  have hdim_T₁ : Module.finrank ℝ T₁ = d₁ := by
    have h := hS₁.finrank_submanifoldTangentSubspace hhr hp.1
    rw [Manifold.submanifoldTangentSubspace_def] at h
    exact h
  have hdim_T₂ : Module.finrank ℝ T₂ = d₂ := by
    have h := hS₂.finrank_submanifoldTangentSubspace hhr hp.2
    rw [Manifold.submanifoldTangentSubspace_def] at h
    exact h
  have hdim_inf : Module.finrank ℝ ↥(T₁ ⊓ T₂) = d := by
    have hsup_inf := Submodule.finrank_sup_add_finrank_inf_eq T₁ T₂
    rw [htr_chart, finrank_top, hdim_T₁, hdim_T₂] at hsup_inf
    omega
  obtain ⟨K, hK⟩ := (T₁ ⊓ T₂).exists_isCompl
  have hdim_K : Module.finrank ℝ K = Module.finrank ℝ E - d := by
    have hsup_inf := Submodule.finrank_sup_add_finrank_inf_eq (T₁ ⊓ T₂) K
    rw [hK.sup_eq_top, hK.inf_eq_bot, finrank_top, finrank_bot, add_zero, hdim_inf] at hsup_inf
    omega
  let eSplit : E ≃L[ℝ] ↥(T₁ ⊓ T₂) × K :=
    ((T₁ ⊓ T₂).prodEquivOfIsCompl K hK).symm.toContinuousLinearEquiv
  let Φ₁ : ↥(T₁ ⊓ T₂) ≃L[ℝ] (Fin d → ℝ) :=
    (LinearEquiv.ofFinrankEq ↥(T₁ ⊓ T₂) (Fin d → ℝ)
      (by rw [hdim_inf, Module.finrank_fin_fun])).toContinuousLinearEquiv
  let Φ₂ : K ≃L[ℝ] (Fin (Module.finrank ℝ E - d) → ℝ) :=
    (LinearEquiv.ofFinrankEq K (Fin (Module.finrank ℝ E - d) → ℝ)
      (by rw [hdim_K, Module.finrank_fin_fun])).toContinuousLinearEquiv
  let Ψ : E ≃L[ℝ] ((Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) :=
    eSplit.trans (Φ₁.prodCongr Φ₂)
  let φ : OpenPartialHomeomorph B E := (chartAt H p).transHomeomorph I.toHomeomorph
  have hφ_src : φ.source = (extChartAt I p).source := by
    rw [OpenPartialHomeomorph.transHomeomorph_source, extChartAt_source]
  have hφ_tgt : φ.target = (extChartAt I p).target := by
    ext w
    simp only [φ, OpenPartialHomeomorph.transHomeomorph_target, mem_preimage,
      ModelWithCorners.toHomeomorph_symm_apply, extChartAt_target, I.range_eq_univ, mem_inter_iff,
      mem_univ, and_true]
  let chart : OpenPartialHomeomorph B ((Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) :=
    (φ.trans eE).transHomeomorph Ψ.toHomeomorph
  have hp_chart : p ∈ chart.source := by
    rw [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.trans_source, hφ_src]
    exact ⟨mem_extChartAt_source p, hpeE⟩
  have hΨ_mem : ∀ v : E, Ψ v ∈ Set.univ ×ˢ ({0} : Set (Fin (Module.finrank ℝ E - d) → ℝ)) ↔
      v ∈ T₁ ⊓ T₂ := by
    intro v
    simp only [Ψ, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodCongr_apply,
      mem_prod, mem_univ, mem_singleton_iff, true_and, map_eq_zero_iff Φ₂ Φ₂.injective, eSplit]
    exact Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero (T₁ ⊓ T₂) K hK
  have hsl_chart : TauCeti.IsSliceChart chart
      (Set.univ ×ˢ ({0} : Set (Fin (Module.finrank ℝ E - d) → ℝ))) (S₁ ∩ S₂) := by
    refine TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_
    rw [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.trans_source,
      hφ_src] at hz
    change z ∈ S₁ ∩ S₂ ↔ Ψ (eE (extChartAt I p z)) ∈ _
    rw [hΨ_mem]
    have hmemE := hslE.mem_iff (y := extChartAt I p z) hz.2
    change extChartAt I p z ∈ (extChartAt I p '' (S₁ ∩ (extChartAt I p).source)) ∩
      (extChartAt I p '' (S₂ ∩ (extChartAt I p).source)) ↔
      eE (extChartAt I p z) ∈ T₁ ⊓ T₂ at hmemE
    rw [← hmemE]
    constructor
    · intro hzS
      exact ⟨⟨z, ⟨hzS.1, hz.1⟩, rfl⟩, ⟨z, ⟨hzS.2, hz.1⟩, rfl⟩⟩
    · rintro ⟨⟨q₁, ⟨hq₁, hq₁src⟩, hEq₁⟩, ⟨q₂, ⟨hq₂, hq₂src⟩, hEq₂⟩⟩
      have h1 : q₁ = z := (extChartAt I p).injOn hq₁src hz.1 hEq₁
      have h2 : q₂ = z := (extChartAt I p).injOn hq₂src hz.1 hEq₂
      subst h1 h2
      exact ⟨hq₁, hq₂⟩
  have hchart_fwd : ContMDiffOn I 𝓘(ℝ, (Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) ∞
      chart chart.source := by
    intro z hz
    rw [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.trans_source,
      hφ_src] at hz
    have hz_c : z ∈ (chartAt H p).source := by simpa only [extChartAt_source] using hz.1
    have h1 : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I p) z := contMDiffAt_extChartAt' hz_c
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ eE (extChartAt I p z) :=
      contMDiffAt_iff_contDiffAt.2 (hcE _ hz.2)
    have h3 : ContMDiffAt I 𝓘(ℝ, (Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) ∞
        (Ψ ∘ eE ∘ extChartAt I p) z :=
      Ψ.contDiff.contMDiff.contMDiffAt.comp z (h2.comp z h1)
    exact h3.contMDiffWithinAt
  have hchart_symm : ContMDiffOn 𝓘(ℝ, (Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) I ∞
      chart.symm chart.target := by
    intro w hw
    rw [OpenPartialHomeomorph.transHomeomorph_target, mem_preimage,
      ContinuousLinearEquiv.coe_symm_toHomeomorph, OpenPartialHomeomorph.trans_target,
      hφ_tgt] at hw
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ eE.symm (Ψ.symm w) :=
      contMDiffAt_iff_contDiffAt.2 (hsE _ hw.1)
    have h2 : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I p).symm (eE.symm (Ψ.symm w)) :=
      (contMDiffOn_extChartAt_symm (I := I) (x := p)).contMDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hw.2)
    have h3 : ContMDiffAt 𝓘(ℝ, (Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) I ∞
        ((extChartAt I p).symm ∘ eE.symm ∘ Ψ.symm) w :=
      (h2.comp (Ψ.symm w) h1).comp w Ψ.symm.contDiff.contMDiff.contMDiffAt
    exact h3.contMDiffWithinAt
  exact ⟨chart, hp_chart, hsl_chart, hchart_fwd, hchart_symm⟩

end TransverseIntersection

/-! ### Section 2: Regular Value of Restriction and Multi-Function Sard Perturbations -/

section RegularValueRestriction

variable {E H B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]

/-- At any common point `z ∈ Z ∩ g ⁻¹' {y}` where a submanifold `Z` intersects a regular level set
`g ⁻¹' {y}` transversely, `mfderiv I 𝓘(ℝ) g z` does not vanish identically on
`submanifoldTangentSubspace I Z z`. -/
theorem not_submanifoldTangentSubspace_le_ker_of_isTransverseSubmanifolds
    {g : B → ℝ} {y : ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g) (hreg : TauCeti.IsRegularValue I 𝓘(ℝ) g y)
    {Z : Set B} (htr : IsTransverseSubmanifolds I Z (g ⁻¹' {y}))
    {z : B} (hz : z ∈ Z ∩ g ⁻¹' {y}) :
    ¬ Manifold.submanifoldTangentSubspace I Z z ≤
      LinearMap.ker (mfderiv I 𝓘(ℝ) g z).toLinearMap := by
  intro hle
  have hker := Manifold.submanifoldTangentSubspace_preimage_regularValue
    (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp) hg BoundarylessManifold.isInteriorPoint hreg hz.2
  have hsup := htr z hz
  rw [hker, sup_eq_right.2 hle] at hsup
  obtain ⟨v, hv⟩ := (TauCeti.isRegularPoint_iff.1 (hreg.isRegularPoint hz.2))
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (g z)).symm (1 : ℝ))
  have h0 : mfderiv I 𝓘(ℝ) g z v = 0 := by
    change v ∈ LinearMap.ker (mfderiv I 𝓘(ℝ) g z).toLinearMap; rw [hsup]; trivial
  have h1 : mvfderiv I g z v = 1 := by rw [mvfderiv_apply_eq_mfderiv_apply, hv]; rfl
  have h0' : mvfderiv I g z v = 0 := by rw [mvfderiv_apply_eq_mfderiv_apply, h0]; rfl
  exact one_ne_zero (h1.symm.trans h0')

/-- Restricting `mfderiv I 𝓘(ℝ) g z` to `submanifoldTangentSubspace I Z z` is surjective when `Z`
intersects the regular fiber `g ⁻¹' {y}` transversely at `z`. -/
theorem surjective_mfderiv_comp_subtypeL_of_isTransverseSubmanifolds
    {g : B → ℝ} {y : ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g) (hreg : TauCeti.IsRegularValue I 𝓘(ℝ) g y)
    {Z : Set B} (htr : IsTransverseSubmanifolds I Z (g ⁻¹' {y}))
    {z : B} (hz : z ∈ Z ∩ g ⁻¹' {y}) :
    Surjective
      ((mfderiv I 𝓘(ℝ) g z).comp (Manifold.submanifoldTangentSubspace I Z z).subtypeL) := by
  have hnotle := not_submanifoldTangentSubspace_le_ker_of_isTransverseSubmanifolds hg hreg htr hz
  have hne : ((mvfderiv I g z).comp
      (Manifold.submanifoldTangentSubspace I Z z).subtypeL).toLinearMap ≠ 0 := by
    intro h0; apply hnotle; intro v hv
    have happ : mvfderiv I g z v = 0 := LinearMap.congr_fun h0 ⟨v, hv⟩
    rw [mvfderiv_apply_eq_mfderiv_apply] at happ
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g z)).map_eq_zero_iff.1 happ
  intro w
  obtain ⟨u, hu⟩ : ∃ u,
      ((mvfderiv I g z).comp (Manifold.submanifoldTangentSubspace I Z z).subtypeL) u =
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (g z) w :=
    (LinearMap.surjective_iff_ne_zero.2 hne) (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g z) w)
  refine ⟨u, (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g z)).injective ?_⟩
  rw [NormedSpace.fromTangentSpace_apply]
  simpa only [ContinuousLinearMap.comp_apply, mvfderiv_apply_eq_mfderiv_apply] using hu

/-- **Regular Value of Restriction.** If `g : B → ℝ` is smooth,
`y : ℝ` is a regular value of `g`, and `Z ⊆ B` is a `d`-dimensional smooth embedded submanifold
intersecting `g ⁻¹' {y}` transversely, then for any smooth-embedding manifold structure on `Z` of
dimension `d`, `y` is a regular value of the restriction `g ∘ Subtype.val : Z → ℝ`. -/
theorem isRegularValue_restrict_submanifold_of_isSmoothEmbedding
    {E_Z H_Z : Type*} [NormedAddCommGroup E_Z] [NormedSpace ℝ E_Z]
    [TopologicalSpace H_Z] {I_Z : ModelWithCorners ℝ E_Z H_Z}
    {g : B → ℝ} {y : ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g) (hreg : TauCeti.IsRegularValue I 𝓘(ℝ) g y)
    {d : ℕ} {Z : Set B} [ChartedSpace H_Z Z]
    (hZ : Manifold.IsEmbeddedSubmanifold I ∞ d Z)
    (hEmb : Manifold.IsSmoothEmbedding I_Z I ∞ (Subtype.val : Z → B))
    (hdim : Module.finrank ℝ E_Z = d)
    (htr : IsTransverseSubmanifolds I Z (g ⁻¹' {y})) :
    TauCeti.IsRegularValue I_Z 𝓘(ℝ) (g ∘ (Subtype.val : Z → B)) y := by
  rw [TauCeti.isRegularValue_iff]
  intro z hgz
  have hhr : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by simp
  have hgd : MDifferentiableAt I 𝓘(ℝ) g z.1 := (hg z.1).mdifferentiableAt (by simp)
  have hvd : MDifferentiableAt I_Z I (Subtype.val : Z → B) z :=
    (hEmb.contMDiff z).mdifferentiableAt (by simp)
  rw [TauCeti.isRegularPoint_comp_iff hgd hvd]
  have hrange : (mfderiv I_Z I (Subtype.val : Z → B) z).range =
      Manifold.submanifoldTangentSubspace I Z z.1 :=
    Manifold.range_mfderiv_subtypeVal_eq_submanifoldTangentSubspace hhr hZ hEmb hdim z
  rw [hrange]
  have hz_mem : z.1 ∈ Z ∩ g ⁻¹' {y} := ⟨z.2, hgz⟩
  have hsurj := surjective_mfderiv_comp_subtypeL_of_isTransverseSubmanifolds hg hreg htr hz_mem
  rw [Submodule.eq_top_iff']
  intro w
  obtain ⟨⟨v, hv⟩, rfl⟩ := hsurj w
  exact ⟨v, hv, rfl⟩

/-- **Regular Value of Restriction (Induced Smooth Manifold Form).**
Under the hypotheses of `\label{lem:RV_restriction}`, `Z` admits an induced smooth-embedding
manifold structure modeled on `Fin d → ℝ` on which `y` is a regular value of `g ∘ Subtype.val`. -/
theorem isRegularValue_restrict_submanifold
    {g : B → ℝ} {y : ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g) (hreg : TauCeti.IsRegularValue I 𝓘(ℝ) g y)
    {d : ℕ} {Z : Set B} (hZ : Manifold.IsEmbeddedSubmanifold I ∞ d Z)
    (htr : IsTransverseSubmanifolds I Z (g ⁻¹' {y})) :
    ∃ C : ChartedSpace (Fin d → ℝ) Z,
      let _ := C
      IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ Z ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin d → ℝ) I ∞ (Subtype.val : Z → B) ∧
      TauCeti.IsRegularValue 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ) (g ∘ (Subtype.val : Z → B)) y := by
  have hhr : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by simp
  obtain ⟨C, hman, hEmb⟩ := hZ.exists_inducedManifold_isSmoothEmbedding hhr
  let _ := C
  refine ⟨C, hman, hEmb,
    isRegularValue_restrict_submanifold_of_isSmoothEmbedding hg hreg hZ hEmb
      (Module.finrank_fin_fun ℝ) htr⟩

end RegularValueRestriction

section PerturbedRegularValues

variable {E H B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]

/-- **Vector-valued Sard theorem on `Fin m → ℝ`.** On a boundaryless Lindelöf smooth manifold `B`,
the set of non-regular (critical) values of any smooth map `G : B → (Fin m → ℝ)` has Lebesgue
`volume` zero. -/
theorem volume_not_isRegularValue_eq_zero [LindelofSpace B] {m : ℕ}
    {G : B → (Fin m → ℝ)} (hG : ContMDiff I 𝓘(ℝ, Fin m → ℝ) ∞ G) :
    MeasureTheory.volume {c : Fin m → ℝ | ¬ TauCeti.IsRegularValue I 𝓘(ℝ, Fin m → ℝ) G c} = 0 := by
  have hnull := hG.isNullSet_image_criticalPoints (by simp)
  have hset : {c : Fin m → ℝ | ¬ TauCeti.IsRegularValue I 𝓘(ℝ, Fin m → ℝ) G c} =
      G '' {x : B | ¬ TauCeti.IsRegularPoint I 𝓘(ℝ, Fin m → ℝ) G x} := by
    ext c
    rw [mem_ofPred_eq, TauCeti.isRegularValue_iff_notMem_image, not_not]
  rw [hset]
  have hchart := hnull.chartwise (0 : Fin m → ℝ) MeasureTheory.volume
  have hext : extChartAt 𝓘(ℝ, Fin m → ℝ) (0 : Fin m → ℝ) ''
      ((G '' {x : B | ¬ TauCeti.IsRegularPoint I 𝓘(ℝ, Fin m → ℝ) G x}) ∩
        (extChartAt 𝓘(ℝ, Fin m → ℝ) (0 : Fin m → ℝ)).source) =
      G '' {x : B | ¬ TauCeti.IsRegularPoint I 𝓘(ℝ, Fin m → ℝ) G x} := by
    simp
  rwa [hext] at hchart

/-- Pulling back a Lebesgue-null subset of `Fin m → ℝ` along any surjective linear map
`L : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ)` produces a Lebesgue-null subset of `Fin N → ℝ`. -/
theorem volume_preimage_eq_zero_of_surjective_linearMap {N m : ℕ}
    (L : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hL : Surjective L)
    {s : Set (Fin m → ℝ)} (hs : MeasureTheory.volume s = 0) :
    MeasureTheory.volume (L ⁻¹' s) = 0 := by
  obtain ⟨t, hst, htm, ht0⟩ := exists_measurable_superset_of_null hs
  have hae_t : ∀ᵐ y ∂(MeasureTheory.volume : Measure (Fin m → ℝ)), y ∈ tᶜ := by
    rw [ae_iff]
    have heq_t : {a : Fin m → ℝ | a ∉ tᶜ} = t := by ext y; simp
    rwa [heq_t]
  have hae_L : ∀ᵐ x ∂(MeasureTheory.volume : Measure (Fin N → ℝ)), L x ∈ tᶜ :=
    (MeasureTheory.ae_comp_linearMap_mem_iff L MeasureTheory.volume MeasureTheory.volume hL
      htm.compl).2 hae_t
  have hLt0 : MeasureTheory.volume (L ⁻¹' t) = 0 := by
    have h : MeasureTheory.volume {x : Fin N → ℝ | L x ∉ tᶜ} = 0 := ae_iff.1 hae_L
    have heq : {x : Fin N → ℝ | L x ∉ tᶜ} = L ⁻¹' t := by
      ext x
      simp
    rwa [heq] at h
  exact measure_mono_null (preimage_mono hst) hLt0

/-- **Perturbed Sard Theorem along Surjective Linear Operators.** For any smooth map
`G : B → (Fin m → ℝ)` on a boundaryless Lindelöf smooth manifold `B` and any surjective linear map
`L : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ)`, `L a` is a regular value of `G` for Lebesgue-almost every
`a : Fin N → ℝ`. -/
theorem ae_isRegularValue_comp_surjective_linearMap [LindelofSpace B] {N m : ℕ}
    {G : B → (Fin m → ℝ)} (hG : ContMDiff I 𝓘(ℝ, Fin m → ℝ) ∞ G)
    (L : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hL : Surjective L) :
    ∀ᵐ a ∂(MeasureTheory.volume : Measure (Fin N → ℝ)),
      TauCeti.IsRegularValue I 𝓘(ℝ, Fin m → ℝ) G (L a) := by
  rw [ae_iff]
  exact volume_preimage_eq_zero_of_surjective_linearMap L hL
    (volume_not_isRegularValue_eq_zero hG)

omit [I.Boundaryless] [IsManifold I ∞ B] in
/-- If `c : Fin m → ℝ` is a regular value of `G : B → (Fin m → ℝ)` and `finrank ℝ E < m`, then
the fiber `G ⁻¹' {c}` is empty. -/
theorem preimage_eq_empty_of_isRegularValue_of_finrank_lt {m : ℕ}
    {G : B → (Fin m → ℝ)} {c : Fin m → ℝ}
    (hreg : TauCeti.IsRegularValue I 𝓘(ℝ, Fin m → ℝ) G c)
    (hdim : Module.finrank ℝ E < m) :
    G ⁻¹' {c} = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro p hp
  have hsurj : Surjective (mfderiv I 𝓘(ℝ, Fin m → ℝ) G p) :=
    TauCeti.isRegularPoint_iff.1 (hreg.isRegularPoint hp)
  have hle : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin m → ℝ) (G p)) ≤
      Module.finrank ℝ (TangentSpace I p) :=
    LinearMap.finrank_le_finrank_of_surjective hsurj
  have htanE : Module.finrank ℝ (TangentSpace I p) = Module.finrank ℝ E := rfl
  have htanF : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin m → ℝ) (G p)) = m :=
    Module.finrank_fin_fun ℝ
  omega

/-- If `c : Fin m → ℝ` is a regular value of a smooth map `G : B → (Fin m → ℝ)` and
`m ≤ finrank ℝ E`, then `G ⁻¹' {c}` is a smooth `(finrank ℝ E - m)`-dimensional embedded
submanifold of `B`. -/
theorem isEmbeddedSubmanifold_preimage_of_isRegularValue {m : ℕ}
    {G : B → (Fin m → ℝ)} {c : Fin m → ℝ}
    (hG : ContMDiff I 𝓘(ℝ, Fin m → ℝ) ∞ G)
    (hreg : TauCeti.IsRegularValue I 𝓘(ℝ, Fin m → ℝ) G c)
    (hdim : m ≤ Module.finrank ℝ E) :
    Manifold.IsEmbeddedSubmanifold I ∞ (Module.finrank ℝ E - m) (G ⁻¹' {c}) := by
  have hhr : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by simp
  simpa only [Module.finrank_fin_fun] using
    Manifold.isEmbeddedSubmanifold_preimage_regularValue hhr hG
      BoundarylessManifold.isInteriorPoint hreg
      (by simpa only [Module.finrank_fin_fun] using hdim)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ B] in
/-- At a regular point `p` of a smooth map `G : B → (Fin m → ℝ)`, `p` is also a regular point of
every coordinate component `fun q ↦ G q r`. -/
theorem isRegularPoint_coord_of_isRegularPoint {m : ℕ} {G : B → (Fin m → ℝ)}
    (hG : ContMDiff I 𝓘(ℝ, Fin m → ℝ) ∞ G) {p : B}
    (hreg : TauCeti.IsRegularPoint I 𝓘(ℝ, Fin m → ℝ) G p) (r : Fin m) :
    TauCeti.IsRegularPoint I 𝓘(ℝ) (fun q ↦ G q r) p := by
  rw [TauCeti.isRegularPoint_iff]
  have hGm : MDifferentiableAt I 𝓘(ℝ, Fin m → ℝ) G p := (hG p).mdifferentiableAt (by simp)
  have hsurj_G : Surjective (mvfderiv I G p) := by
    intro y
    obtain ⟨v, hv⟩ := TauCeti.isRegularPoint_iff.1 hreg
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (G p)).symm y)
    refine ⟨v, ?_⟩
    rw [mvfderiv_apply_eq_mfderiv_apply, hv]
    rfl
  intro w
  obtain ⟨v, hv⟩ := hsurj_G (Pi.single r (NormedSpace.fromTangentSpace (𝕜 := ℝ) (G p r) w))
  refine ⟨v, ?_⟩
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (G p r)).injective
  rw [NormedSpace.fromTangentSpace_apply, ← mvfderiv_apply_eq_mfderiv_apply,
    TauCeti.mvfderiv_apply hGm r, ContinuousLinearMap.comp_apply, hv,
    ContinuousLinearMap.proj_apply, Pi.single_eq_same]

/-- Intrinsic tangent subspace of a vector-valued regular fiber `G ⁻¹' {c}` as the intersection of
the kernels of its coordinate differentials. -/
theorem submanifoldTangentSubspace_preimage_of_isRegularValue {m : ℕ}
    {G : B → (Fin m → ℝ)} {c : Fin m → ℝ}
    (hG : ContMDiff I 𝓘(ℝ, Fin m → ℝ) ∞ G)
    (hreg : TauCeti.IsRegularValue I 𝓘(ℝ, Fin m → ℝ) G c)
    {p : B} (hp : p ∈ G ⁻¹' {c}) :
    Manifold.submanifoldTangentSubspace I (G ⁻¹' {c}) p =
      ⨅ r : Fin m, LinearMap.ker (mfderiv I 𝓘(ℝ) (fun q ↦ G q r) p).toLinearMap := by
  have hhr : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by simp
  have hGm : MDifferentiableAt I 𝓘(ℝ, Fin m → ℝ) G p := (hG p).mdifferentiableAt (by simp)
  rw [Manifold.submanifoldTangentSubspace_preimage_regularValue hhr hG
    BoundarylessManifold.isInteriorPoint hreg hp]
  ext v
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_iInf]
  constructor
  · intro hv r
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (G p r)).injective
    rw [map_zero, NormedSpace.fromTangentSpace_apply, ← mvfderiv_apply_eq_mfderiv_apply,
      TauCeti.mvfderiv_apply hGm r, ContinuousLinearMap.comp_apply]
    have hv' : mvfderiv I G p v = 0 := by
      rw [mvfderiv_apply_eq_mfderiv_apply, hv]
      rfl
    rw [hv', map_zero]
  · intro hv
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (G p)).injective
    rw [map_zero, NormedSpace.fromTangentSpace_apply, ← mvfderiv_apply_eq_mfderiv_apply]
    ext r
    have hr := hv r
    have hr' : mvfderiv I (fun q ↦ G q r) p v = 0 := by
      rw [mvfderiv_apply_eq_mfderiv_apply, hr]
      rfl
    rw [TauCeti.mvfderiv_apply hGm r, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply] at hr'
    exact hr'

/-- When `c : Fin m → ℝ` is a regular value of `G` and each `c r` is a regular value of its `r`-th
coordinate `fun q ↦ G q r`, the intrinsic tangent subspace of `G ⁻¹' {c}` at `p ∈ G ⁻¹' {c}` equals
the intersection of the intrinsic tangent subspaces of the coordinate fibers
`(fun q ↦ G q r) ⁻¹' {c r}`. -/
theorem submanifoldTangentSubspace_preimage_eq_iInf_coord {m : ℕ}
    {G : B → (Fin m → ℝ)} {c : Fin m → ℝ}
    (hG : ContMDiff I 𝓘(ℝ, Fin m → ℝ) ∞ G)
    (hreg : TauCeti.IsRegularValue I 𝓘(ℝ, Fin m → ℝ) G c)
    (hreg_coord : ∀ r : Fin m, TauCeti.IsRegularValue I 𝓘(ℝ) (fun q ↦ G q r) (c r))
    {p : B} (hp : p ∈ G ⁻¹' {c}) :
    Manifold.submanifoldTangentSubspace I (G ⁻¹' {c}) p =
      ⨅ r : Fin m, Manifold.submanifoldTangentSubspace I ((fun q ↦ G q r) ⁻¹' {c r}) p := by
  have hhr : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by simp
  rw [submanifoldTangentSubspace_preimage_of_isRegularValue hG hreg hp]
  refine iInf_congr fun r ↦ ?_
  have hpr : p ∈ (fun q ↦ G q r) ⁻¹' {c r} := by
    have hpc : G p = c := hp
    simp [hpc]
  have hGr : ContMDiff I 𝓘(ℝ) ∞ (fun q ↦ G q r) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) r).contDiff.contMDiff.comp hG
  exact (Manifold.submanifoldTangentSubspace_preimage_regularValue hhr hGr
    BoundarylessManifold.isInteriorPoint (hreg_coord r) hpr).symm

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ B] in
/-- For `m = 1`, `c : Fin 1 → ℝ` is a regular value of `G` if and only if `c 0` is a regular value
of `fun q ↦ G q 0`. -/
theorem isRegularValue_fin_one_iff {G : B → (Fin 1 → ℝ)} (hG : ContMDiff I 𝓘(ℝ, Fin 1 → ℝ) ∞ G)
    {c : Fin 1 → ℝ} :
    TauCeti.IsRegularValue I 𝓘(ℝ, Fin 1 → ℝ) G c ↔
      TauCeti.IsRegularValue I 𝓘(ℝ) (fun q ↦ G q 0) (c 0) := by
  rw [TauCeti.isRegularValue_iff, TauCeti.isRegularValue_iff]
  refine forall_congr' fun p ↦ ?_
  have heq : G p = c ↔ G p 0 = c 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun r ↦ by rw [Fin.eq_zero r]; exact h⟩
  rw [heq]
  refine imp_congr_right fun _ ↦ ?_
  have hGm : MDifferentiableAt I 𝓘(ℝ, Fin 1 → ℝ) G p := (hG p).mdifferentiableAt (by simp)
  constructor
  · intro hp
    exact isRegularPoint_coord_of_isRegularPoint hG hp 0
  · intro hp
    rw [TauCeti.isRegularPoint_iff] at hp ⊢
    intro w
    obtain ⟨v, hv⟩ := hp ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (G p 0)).symm
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (G p) w 0))
    refine ⟨v, ?_⟩
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (G p)).injective
    rw [NormedSpace.fromTangentSpace_apply, ← mvfderiv_apply_eq_mfderiv_apply]
    ext r
    rw [Fin.eq_zero r]
    have hv' : mvfderiv I (fun q ↦ G q 0) p v =
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (G p) w 0 := by
      rw [mvfderiv_apply_eq_mfderiv_apply, hv]
      rfl
    rw [TauCeti.mvfderiv_apply hGm 0, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply] at hv'
    exact hv'

end PerturbedRegularValues

section DifferenceLinearMaps

/-- The linear perturbation operator `a ↦ fun r ↦ a (j r) - a (i r)` associated to an `m`-tuple of
index pairs `(i r, j r)`. -/
@[expose] def pairDiffLinearMap {N m : ℕ} (i j : Fin m → Fin N) :
    (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun a r := a (j r) - a (i r)
  map_add' _ _ := funext fun _ ↦ by dsimp; ring
  map_smul' _ _ := funext fun _ ↦ by dsimp; ring

@[simp, grind =]
theorem pairDiffLinearMap_apply {N m : ℕ} (i j : Fin m → Fin N) (a : Fin N → ℝ) (r : Fin m) :
    pairDiffLinearMap i j a r = a (j r) - a (i r) :=
  rfl

/-- **Surjectivity of `m`-reduced difference maps.** If `i : Fin m → Fin N` is strictly antitone
(`i_0 > i_1 > ... > i_{m-1}`) and `j r < i r` for every `r`, then `pairDiffLinearMap i j` is
surjective: it is triangular in the decreasing pivot variables `a (i r)`. -/
theorem surjective_reducedDiffLinearMap {N m : ℕ} {i j : Fin m → Fin N}
    (hi : StrictAnti i) (hij : ∀ r : Fin m, j r < i r) :
    Surjective (pairDiffLinearMap i j) := by
  induction m with
  | zero =>
    intro y
    exact ⟨0, Subsingleton.elim _ _⟩
  | succ m ih =>
    intro y
    let i' : Fin m → Fin N := fun r ↦ i r.succ
    let j' : Fin m → Fin N := fun r ↦ j r.succ
    have hi' : StrictAnti i' := fun r s hrs ↦ hi (Fin.succ_lt_succ_iff.2 hrs)
    have hij' : ∀ r : Fin m, j' r < i' r := fun r ↦ hij r.succ
    obtain ⟨a₀, ha₀⟩ := ih hi' hij' (fun r ↦ y r.succ)
    let a : Fin N → ℝ := Function.update a₀ (i 0) (a₀ (j 0) - y 0)
    refine ⟨a, funext fun r ↦ ?_⟩
    refine Fin.cases ?_ (fun s ↦ ?_) r
    · have hj_ne : j 0 ≠ i 0 := (hij 0).ne
      simp [a, Function.update_of_ne hj_ne]
    · have hi_lt : i s.succ < i 0 := hi (Fin.succ_pos s)
      have hj_lt : j s.succ < i 0 := (hij s.succ).trans hi_lt
      have his_ne : i s.succ ≠ i 0 := hi_lt.ne
      have hjs_ne : j s.succ ≠ i 0 := hj_lt.ne
      have hs := congrFun ha₀ s
      simp only [pairDiffLinearMap_apply, a, Function.update_of_ne his_ne,
        Function.update_of_ne hjs_ne]
      exact hs

/-- **Surjectivity of chain difference maps.** For any strictly increasing sequence
`idx : Fin k → Fin N` (`j_0 < j_1 < ... < j_{k-1}`), the consecutive-difference linear map
`a ↦ fun r : Fin (k - 1) ↦ a (idx ⟨r.1, ...⟩) - a (idx ⟨r.1 + 1, ...⟩)` is surjective. -/
theorem surjective_chainDiffLinearMap {N k : ℕ} {idx : Fin k → Fin N} (hidx : StrictMono idx) :
    Surjective (pairDiffLinearMap
      (fun r : Fin (k - 1) ↦ idx ⟨r.1 + 1, by omega⟩)
      (fun r : Fin (k - 1) ↦ idx ⟨r.1, by omega⟩)) := by
  let rev : Fin (k - 1) ≃ Fin (k - 1) := Fin.revPerm
  let i_rev : Fin (k - 1) → Fin N := fun r ↦ idx ⟨(rev r).1 + 1, by omega⟩
  let j_rev : Fin (k - 1) → Fin N := fun r ↦ idx ⟨(rev r).1, by omega⟩
  have hi_rev : StrictAnti i_rev := by
    intro r s hrs
    apply hidx
    rw [Fin.mk_lt_mk]
    have hrev : rev s < rev r := Fin.rev_lt_rev.2 hrs
    omega
  have hij_rev : ∀ r : Fin (k - 1), j_rev r < i_rev r := fun r ↦
    hidx (by rw [Fin.mk_lt_mk]; omega)
  have hsurj_rev := surjective_reducedDiffLinearMap hi_rev hij_rev
  intro y
  obtain ⟨a, ha⟩ := hsurj_rev (fun r ↦ y (rev r))
  refine ⟨a, funext fun r ↦ ?_⟩
  have h := congrFun ha (rev r)
  simpa only [pairDiffLinearMap_apply, i_rev, j_rev, rev, Fin.revPerm_apply, Fin.rev_rev] using h

end DifferenceLinearMaps

section PerturbationCone

/-- The monotone perturbation cone `A := {a ∈ ℝ^N | a_i ≤ a_j for all i ≤ j}` of filtration shift
vectors. -/
@[expose] def perturbationCone (N : ℕ) : Set (Fin N → ℝ) :=
  {a | Monotone a}

/-- Unfolding characterization of `perturbationCone`. -/
theorem perturbationCone_def (N : ℕ) :
    perturbationCone N = {a : Fin N → ℝ | Monotone a} :=
  rfl

@[simp, grind =]
theorem mem_perturbationCone_iff {N : ℕ} {a : Fin N → ℝ} :
    a ∈ perturbationCone N ↔ ∀ i j : Fin N, i ≤ j → a i ≤ a j :=
  ⟨fun ha _ _ hij ↦ ha hij, fun ha i j hij ↦ ha i j hij⟩

/-- Measurability of the monotone perturbation cone `perturbationCone N`. -/
theorem measurableSet_perturbationCone (N : ℕ) :
    MeasurableSet (perturbationCone N) := by
  have heq : perturbationCone N =
      ⋂ (i : Fin N) (j : Fin N) (_ : i ≤ j), {a : Fin N → ℝ | a i ≤ a j} := by
    ext a
    simp only [mem_perturbationCone_iff, mem_iInter, mem_ofPred_eq]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)

/-- The monotone perturbation cone `perturbationCone N` has strictly positive Lebesgue `volume` in
`Fin N → ℝ`, witnessed by the open unit cube `∏ k, (k, k + 1)`. -/
theorem volume_perturbationCone_pos (N : ℕ) :
    0 < MeasureTheory.volume (perturbationCone N) := by
  let C : Set (Fin N → ℝ) := Set.pi Set.univ fun k : Fin N ↦ Set.Ioo (k.1 : ℝ) ((k.1 : ℝ) + 1)
  have hsub : C ⊆ perturbationCone N := by
    intro a ha
    rw [mem_perturbationCone_iff]
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hi : a i < (i.1 : ℝ) + 1 := (ha i (mem_univ i)).2
      have hj : (j.1 : ℝ) < a j := (ha j (mem_univ j)).1
      have hij_nat : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
  have hvol : MeasureTheory.volume C = 1 := by
    rw [Real.volume_pi_Ioo]
    simp
  exact (hvol ▸ zero_lt_one).trans_le (measure_mono hsub)

/-- Any property holding for Lebesgue-almost every `a : Fin N → ℝ` also holds almost everywhere
with respect to Lebesgue `volume` restricted to `perturbationCone N`. -/
theorem ae_restrict_perturbationCone_of_ae {N : ℕ} {P : (Fin N → ℝ) → Prop}
    (h : ∀ᵐ a ∂(MeasureTheory.volume : Measure (Fin N → ℝ)), P a) :
    ∀ᵐ a ∂(MeasureTheory.volume.restrict (perturbationCone N)), P a :=
  ae_restrict_of_ae h

end PerturbationCone

end Papers.arxiv_2210_05124
