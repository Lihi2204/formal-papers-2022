module

/- Source paper attribution (adapted work):
   Adapted from: Ekaterina Pervova, "Finite-dimensional diffeological vector spaces being and not
   being coproducts", arXiv:2212.02297v1 (2022-12-05), https://arxiv.org/abs/2212.02297v1.
   Copyright (c) 2022 Ekaterina Pervova, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/

public import PaperLib.Geometry.Diffeology.DirectSum
public import PaperLib.Geometry.Diffeology.VectorSpace
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.ContinuousMap.Polynomial
public import TauCeti.Geometry.Diffeology.Manifold

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Algebra.SeparationQuotient.Section
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Geometry.Manifold.ConstantRank
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Translation

/-!
# Section 1 Background: Topological, Banach, and Smooth-Manifold Direct Sums

Formalization of the Section 1 classical background from Ekaterina Pervova,
*Finite-dimensional diffeological vector spaces being and not being coproducts*,
`arXiv:2212.02297` (`2022-12-05`), covering algebraic versus topological direct sums across:

1. **Finite-dimensional Hausdorff topological vector spaces**: every algebraic direct sum
   `IsCompl V₁ V₂` is a topological direct sum `Submodule.IsTopCompl V₁ V₂`, yielding
   `V ≃L[𝕜] V₁ × V₂` (`Papers.«arxiv-2212.02297».isTopCompl_of_isCompl_finiteDimensional_t2`,
   `Papers.«arxiv-2212.02297».prodEquivOfIsComplFiniteDimensionalT2`).
2. **Non-Hausdorff finite-dimensional topological vector spaces**: structural decomposition
   `V ≃L[ℝ] H × N` into a finite-dimensional Hausdorff TVS `H` and the indiscrete closure
   `N = (⊥ : Submodule ℝ V).topologicalClosure`
   (`Papers.«arxiv-2212.02297».nonHausdorff_finiteDimensional_tvs_prod`),
   repaired topological direct sum criterion `N ≤ (N ⊓ V₁) ⊔ (N ⊓ V₂)`
   (`Papers.«arxiv-2212.02297».isTopCompl_iff_closure_zero_splits_finiteDimensional`), and a
   non-Hausdorff two-dimensional counterexample
   (`Papers.«arxiv-2212.02297».erratum1_nonHausdorff_finiteDim_tvs_not_isTopCompl`).
3. **Infinite-dimensional `C[0, 1]`**: the polynomials `M` together with `x ↦ |x - 1/2|` span
   a dense-complement algebraic direct sum in `C([0, 1], ℝ)` that is not topological
   (`Papers.«arxiv-2212.02297».continuousMap_poly_span_not_isTopCompl`).
4. **Banach spaces**: repaired closed-complement theorem
   (`Papers.«arxiv-2212.02297».isTopCompl_of_isClosed_banach`)
   and a counterexample on `ℓ²(ℕ, ℝ)` via an unbounded linear functional
   (`Papers.«arxiv-2212.02297».erratum2_banach_lp2_not_isTopCompl`).
5. **Finite-dimensional smooth manifold vector spaces**: any `T₂` finite-dimensional smooth manifold
   vector space `V` is smoothly linearly diffeomorphic to `Fin d → ℝ`
   (`Papers.«arxiv-2212.02297».smoothManifoldVectorSpace_contMDiffEquiv`), induces the fine
   diffeology under `TauCeti.manifoldDiffeology`, and splits every algebraic complement as a
   diffeological direct sum `V ≃ᵈ V₁ × V₂`
   (`Papers.«arxiv-2212.02297».smoothManifoldVectorSpace_isTopCompl_diffeological`).

## Main declarations

* `Papers.«arxiv-2212.02297».isTopCompl_of_isCompl_finiteDimensional_t2`
* `Papers.«arxiv-2212.02297».prodEquivOfIsComplFiniteDimensionalT2`
* `Papers.«arxiv-2212.02297».nonHausdorff_finiteDimensional_tvs_prod`
* `Papers.«arxiv-2212.02297».isTopCompl_iff_closure_zero_splits_finiteDimensional`
* `Papers.«arxiv-2212.02297».isTopCompl_iff_closure_zero_eq_finiteDimensional`
* `Papers.«arxiv-2212.02297».erratum1_nonHausdorff_finiteDim_tvs_not_isTopCompl`
* `Papers.«arxiv-2212.02297».continuousMap_poly_span_not_isTopCompl`
* `Papers.«arxiv-2212.02297».isTopCompl_of_isClosed_banach`
* `Papers.«arxiv-2212.02297».erratum2_banach_lp2_not_isTopCompl`
* `Papers.«arxiv-2212.02297».smoothManifoldVectorSpace_contMDiffEquiv`
* `Papers.«arxiv-2212.02297».smoothManifoldVectorSpace_isTopCompl_diffeological`
* `Papers.«arxiv-2212.02297».exists_isSmoothDirectSum_maximalIsotropicSubspace_finiteDimensional`

## Source correspondence

* `main.tex` (`arXiv:2212.02297`, `2022-12-05`),
  Section 1 (lines 64–85).

## Formalization notes

* **Erratum 1 (Section 1, lines 68–70)**: The unqualified statement that every algebraic direct
  sum in a non-Hausdorff finite-dimensional topological vector space is topological does not hold
  without requiring the indiscrete subspace `N = closure {0}` to split across the summands, as
  witnessed by `Papers.«arxiv-2212.02297».erratum1_nonHausdorff_finiteDim_tvs_not_isTopCompl` and
  repaired by `Papers.«arxiv-2212.02297».isTopCompl_iff_closure_zero_splits_finiteDimensional`.
* **Erratum 2 (Section 1, line 72)**: The statement that every algebraic direct sum in a Banach
  space is a topological direct sum requires both summands to be closed, as witnessed on
  `ℓ²(ℕ, ℝ)` by `Papers.«arxiv-2212.02297».erratum2_banach_lp2_not_isTopCompl` and repaired by
  `Papers.«arxiv-2212.02297».isTopCompl_of_isClosed_banach`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_02297

open Diffeology Function Set Filter Submodule TauCeti.Diffeology
open scoped Manifold Topology ContDiff ENNReal

/-! ### 1. Finite-dimensional Hausdorff topological vector spaces -/

/-- In a finite-dimensional Hausdorff topological vector space over a complete nontrivially normed
field, every algebraic direct sum decomposition `IsCompl V₁ V₂` is a topological direct sum. -/
theorem isTopCompl_of_isCompl_finiteDimensional_t2 {𝕜 V : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V]
    {V₁ V₂ : Submodule 𝕜 V} (h : IsCompl V₁ V₂) :
    IsTopCompl V₁ V₂ :=
  Submodule.IsCompl.isTopCompl_of_isClosed_of_finiteDimensional h V₁.isClosed_of_finiteDimensional

/-- Continuous linear equivalence `V ≃L[𝕜] V₁ × V₂` induced by an algebraic complement `IsCompl V₁
V₂` in a finite-dimensional Hausdorff topological vector space over a complete nontrivially normed
field. -/
def prodEquivOfIsComplFiniteDimensionalT2 {𝕜 V : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V]
    {V₁ V₂ : Submodule 𝕜 V} (h : IsCompl V₁ V₂) :
    V ≃L[𝕜] V₁ × V₂ :=
  (V₁.prodEquivOfIsTopCompl V₂ (isTopCompl_of_isCompl_finiteDimensional_t2 h)).symm

/-! ### 2. Non-Hausdorff finite-dimensional TVS structure and Erratum 1 -/

private lemma indiscrete_of_subset_closure_zero {V : Type*}
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    {N : AddSubgroup V} (hN : (N : Set V) ⊆ closure ({0} : Set V)) :
    (inferInstance : TopologicalSpace N) = ⊤ := by
  ext U
  rw [TopologicalSpace.isOpen_top_iff, isOpen_induced_iff]
  constructor
  · rintro ⟨W, hW, rfl⟩
    by_cases hne : (Subtype.val ⁻¹' W : Set N).Nonempty
    · right
      obtain ⟨⟨x, hxN⟩, hxW⟩ := hne
      have h0W : (0 : V) ∈ W := by
        have hxcl : x ∈ closure ({0} : Set V) := hN hxN
        obtain ⟨y, hyW, hy0⟩ := mem_closure_iff.mp hxcl W hW hxW
        rwa [mem_singleton_iff.mp hy0] at hyW
      ext ⟨y, hyN⟩
      simp only [mem_preimage, mem_univ, iff_true]
      have hycl : y ∈ closure ({0} : Set V) := hN hyN
      let W' : Set V := (fun z ↦ y - z) ⁻¹' W
      have hW'open : IsOpen W' := hW.preimage (continuous_const.sub continuous_id)
      have hyW' : y ∈ W' := by simpa [W'] using h0W
      obtain ⟨z, hzW', hz0⟩ := mem_closure_iff.mp hycl W' hW'open hyW'
      have hz0' : z = 0 := mem_singleton_iff.mp hz0
      simpa [W', hz0'] using hzW'
    · left
      exact not_nonempty_iff_eq_empty.mp hne
  · rintro (rfl | rfl)
    · exact ⟨∅, isOpen_empty, rfl⟩
    · exact ⟨univ, isOpen_univ, rfl⟩

private lemma ker_mkCLM_eq_topologicalClosure_bot {𝕜 V : Type*} [DivisionRing 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousConstSMul 𝕜 V] :
    LinearMap.ker (SeparationQuotient.mkCLM 𝕜 V : V →ₗ[𝕜] SeparationQuotient V) =
      (⊥ : Submodule 𝕜 V).topologicalClosure := by
  ext x
  change SeparationQuotient.mk x = 0 ↔ x ∈ (⊥ : Submodule 𝕜 V).topologicalClosure
  rw [← SeparationQuotient.mk_zero, SeparationQuotient.mk_eq_mk,
    addGroup_inseparable_iff, sub_zero, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    Submodule.bot_coe, singleton_zero]

/-- Structure theorem for finite-dimensional real topological vector spaces: any finite-dimensional
real TVS `V` splits continuously and linearly as `V ≃L[ℝ] H × N`, where `H` is a
finite-dimensional Hausdorff subspace and `N = (⊥ : Submodule ℝ V).topologicalClosure` carries the
indiscrete (`⊤`) subspace topology. -/
theorem nonHausdorff_finiteDimensional_tvs_prod (V : Type*)
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [FiniteDimensional ℝ V] :
    ∃ (H : Submodule ℝ V),
      H.IsTopCompl (Submodule.topologicalClosure (⊥ : Submodule ℝ V)) ∧
      T2Space H ∧ FiniteDimensional ℝ H ∧
      (inferInstance : TopologicalSpace
        (Submodule.topologicalClosure (⊥ : Submodule ℝ V))) = ⊤ ∧
      Nonempty (V ≃L[ℝ] H × Submodule.topologicalClosure (⊥ : Submodule ℝ V)) := by
  let q := SeparationQuotient.mkCLM ℝ V
  let s := SeparationQuotient.outCLM ℝ V
  have hcomp : Function.LeftInverse q s := SeparationQuotient.mk_outCLM ℝ
  have hcompl : s.range.IsTopCompl q.ker :=
    ContinuousLinearMap.isTopCompl_range_ker_of_leftInverse s q hcomp
  have hq_ker : q.ker = (⊥ : Submodule ℝ V).topologicalClosure :=
    ker_mkCLM_eq_topologicalClosure_bot
  rw [hq_ker] at hcompl
  have hT2 : T2Space s.range := by
    have hinj : Function.Injective (fun x : s.range ↦ SeparationQuotient.mk (x : V)) := by
      rintro ⟨x, y, hy⟩ ⟨x', y', hy'⟩ h
      have hxy : q x = q x' := h
      have hyx : q x = y := by
        change SeparationQuotient.mk x = y
        have hsy : s y = x := hy
        rw [← hsy, SeparationQuotient.mk_outCLM]
      have hyx' : q x' = y' := by
        change SeparationQuotient.mk x' = y'
        have hsy' : s y' = x' := hy'
        rw [← hsy', SeparationQuotient.mk_outCLM]
      have hyy' : y = y' := hyx.symm.trans (hxy.trans hyx')
      subst hyy'
      exact Subtype.ext (hy.symm.trans hy')
    exact T2Space.of_injective_continuous hinj
      (SeparationQuotient.continuous_mk.comp continuous_subtype_val)
  refine ⟨s.range, hcompl, hT2, inferInstance, ?_, ⟨(s.range.prodEquivOfIsTopCompl _ hcompl).symm⟩⟩
  exact indiscrete_of_subset_closure_zero
    (N := (⊥ : Submodule ℝ V).topologicalClosure.toAddSubgroup)
    (by rw [Submodule.coe_toAddSubgroup, Submodule.topologicalClosure_coe, Submodule.bot_coe,
      singleton_zero])

/-- Repaired topological direct sum criterion for finite-dimensional real topological vector spaces:
an algebraic direct sum `IsCompl V₁ V₂` in `V` is a topological direct sum `IsTopCompl V₁ V₂` if
and only if `N = (⊥ : Submodule ℝ V).topologicalClosure` splits across `V₁` and `V₂`, i.e.
`N ≤ (N ⊓ V₁) ⊔ (N ⊓ V₂)` (equivalently `N = (N ⊓ V₁) ⊔ (N ⊓ V₂)`). -/
theorem isTopCompl_iff_closure_zero_splits_finiteDimensional {V : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [FiniteDimensional ℝ V]
    {V₁ V₂ : Submodule ℝ V} (h : IsCompl V₁ V₂) :
    IsTopCompl V₁ V₂ ↔
      (⊥ : Submodule ℝ V).topologicalClosure ≤
        ((⊥ : Submodule ℝ V).topologicalClosure ⊓ V₁) ⊔
          ((⊥ : Submodule ℝ V).topologicalClosure ⊓ V₂) := by
  let N : Submodule ℝ V := (⊥ : Submodule ℝ V).topologicalClosure
  let p₁ : V →ₗ[ℝ] V := V₁.projection V₂ h
  rw [Submodule.IsCompl.isTopCompl_iff h]
  constructor
  · intro hp₁ x hx
    have hxcl : x ∈ closure ({0} : Set V) := by
      rw [← SetLike.mem_coe, topologicalClosure_coe, bot_coe] at hx
      rwa [singleton_zero]
    have hp₁x_cl : p₁ x ∈ closure ({0} : Set V) := by
      have himg := mem_closure_image hp₁.continuousAt hxcl
      simpa only [image_singleton, map_zero] using himg
    have hp₁xN : p₁ x ∈ N := by
      rw [← SetLike.mem_coe, topologicalClosure_coe, bot_coe]
      exact hp₁x_cl
    have hxsub : x - p₁ x ∈ N ⊓ V₂ := by
      refine ⟨N.sub_mem hx hp₁xN, ?_⟩
      rw [← ker_projection h, SetLike.mem_coe, LinearMap.mem_ker, map_sub]
      simp [p₁, projection_apply_left h ⟨p₁ x, projection_apply_mem h x⟩]
    have hsum : x = p₁ x + (x - p₁ x) := (add_sub_cancel (p₁ x) x).symm
    rw [hsum]
    exact add_mem_sup ⟨hp₁xN, projection_apply_mem h x⟩ hxsub
  · intro hN
    have hker : ∀ x y : V, Inseparable x y →
        SeparationQuotient.mk (p₁ x) = SeparationQuotient.mk (p₁ y) := by
      intro x y hxy
      rw [SeparationQuotient.mk_eq_mk, addGroup_inseparable_iff, ← map_sub]
      have hsubN : x - y ∈ N := by
        rw [addGroup_inseparable_iff] at hxy
        rw [← SetLike.mem_coe, topologicalClosure_coe, bot_coe, singleton_zero]
        exact hxy
      obtain ⟨n₁, hn₁, n₂, hn₂, hdecomp⟩ := mem_sup.mp (hN hsubN)
      have hp₁eq : p₁ (x - y) = n₁ := by
        rw [← hdecomp, map_add, projection_apply_left h ⟨n₁, hn₁.2⟩,
          projection_apply_right h ⟨n₂, hn₂.2⟩, add_zero]
      rw [hp₁eq]
      have hn₁' := hn₁.1
      rw [topologicalClosure_coe, bot_coe, singleton_zero] at hn₁'
      exact hn₁'
    let q := SeparationQuotient.mkCLM ℝ V
    let f : SeparationQuotient V →ₗ[ℝ] SeparationQuotient V :=
      { toFun := Quotient.lift (fun x ↦ q (p₁ x)) fun x y hxy ↦ hker x y hxy
        map_add' := Quotient.ind₂ fun x y ↦ by
          change q (p₁ (x + y)) = q (p₁ x) + q (p₁ y)
          rw [map_add, map_add]
        map_smul' := fun r ↦ Quotient.ind fun x ↦ by
          change q (p₁ (r • x)) = r • q (p₁ x)
          rw [map_smul, map_smul] }
    have hfcont : Continuous f := f.continuous_of_finiteDimensional
    have hcomp : SeparationQuotient.mk ∘ p₁ = f ∘ SeparationQuotient.mk := rfl
    have hqcomp : Continuous (SeparationQuotient.mk ∘ p₁) := by
      rw [hcomp]
      exact hfcont.comp SeparationQuotient.continuous_mk
    exact SeparationQuotient.isInducing_mk.continuous_iff.mpr hqcomp

/-- Equality form of `Submodule.isTopCompl_iff_closure_zero_splits_finiteDimensional`: in a
finite-dimensional real TVS `V`, `IsCompl V₁ V₂` is a topological direct sum iff
`N = (N ⊓ V₁) ⊔ (N ⊓ V₂)` for `N = (⊥ : Submodule ℝ V).topologicalClosure`. -/
theorem isTopCompl_iff_closure_zero_eq_finiteDimensional {V : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [FiniteDimensional ℝ V]
    {V₁ V₂ : Submodule ℝ V} (h : IsCompl V₁ V₂) :
    IsTopCompl V₁ V₂ ↔
      (⊥ : Submodule ℝ V).topologicalClosure =
        ((⊥ : Submodule ℝ V).topologicalClosure ⊓ V₁) ⊔
          ((⊥ : Submodule ℝ V).topologicalClosure ⊓ V₂) := by
  rw [isTopCompl_iff_closure_zero_splits_finiteDimensional h]
  exact ⟨fun hle ↦ le_antisymm hle (sup_le inf_le_left inf_le_left), fun heq ↦ heq.le⟩

/-- **Erratum 1 counterexample**: on `V := ℝ × ℝ` endowed with the topology induced by
`(x, y) ↦ x - y`, `V` is a two-dimensional real topological vector space, the coordinate axes
`V₁ = ℝ · (1, 0)` and `V₂ = ℝ · (0, 1)` form an algebraic direct sum with Hausdorff (`T2Space`)
subspace topologies, yet `¬ Submodule.IsTopCompl V₁ V₂`. -/
theorem erratum1_nonHausdorff_finiteDim_tvs_not_isTopCompl :
    let t : TopologicalSpace (ℝ × ℝ) :=
      TopologicalSpace.induced (fun p : ℝ × ℝ ↦ p.1 - p.2) inferInstance
    let V₁ : Submodule ℝ (ℝ × ℝ) := Submodule.span ℝ {(1, 0)}
    let V₂ : Submodule ℝ (ℝ × ℝ) := Submodule.span ℝ {(0, 1)}
    @IsTopologicalAddGroup (ℝ × ℝ) t _ ∧
      @ContinuousSMul ℝ (ℝ × ℝ) _ inferInstance t ∧
      FiniteDimensional ℝ (ℝ × ℝ) ∧
      IsCompl V₁ V₂ ∧
      @T2Space V₁ (@instTopologicalSpaceSubtype (ℝ × ℝ) (· ∈ V₁) t) ∧
      @T2Space V₂ (@instTopologicalSpaceSubtype (ℝ × ℝ) (· ∈ V₂) t) ∧
      ¬ @Submodule.IsTopCompl ℝ _ (ℝ × ℝ) t _ _ V₁ V₂ := by
  intro t V₁ V₂
  let φ : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ p.1 - p.2
      map_add' := fun p q ↦ by simp; ring
      map_smul' := fun r p ↦ by simp; ring }
  have ht : t = TopologicalSpace.induced φ inferInstance := rfl
  have hadd : @IsTopologicalAddGroup (ℝ × ℝ) t _ := by
    rw [ht]
    exact isTopologicalAddGroup_induced φ
  have hsmul : @ContinuousSMul ℝ (ℝ × ℝ) _ inferInstance t := by
    rw [ht]
    exact continuousSMul_induced φ.toMulActionHom
  have hcompl : IsCompl V₁ V₂ := by
    constructor
    · rw [_root_.disjoint_iff]
      refine eq_bot_iff.mpr ?_
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hy
      have hx0 : a = x ∧ 0 = y := by simpa using Prod.ext_iff.mp ha
      have hy0 : 0 = x ∧ b = y := by simpa using Prod.ext_iff.mp hb
      exact Prod.ext hy0.1.symm hx0.2.symm
    · rw [_root_.codisjoint_iff, Submodule.eq_top_iff']
      intro ⟨x, y⟩
      have hx : (x, (0 : ℝ)) ∈ V₁ := Submodule.mem_span_singleton.mpr ⟨x, by simp⟩
      have hy : ((0 : ℝ), y) ∈ V₂ := Submodule.mem_span_singleton.mpr ⟨y, by simp⟩
      simpa using Submodule.add_mem_sup hx hy
  have hT2_1 : @T2Space V₁ (@instTopologicalSpaceSubtype (ℝ × ℝ) (· ∈ V₁) t) := by
    let : TopologicalSpace (ℝ × ℝ) := t
    have hcont : Continuous (fun p : V₁ ↦ φ p.1) :=
      continuous_induced_dom.comp continuous_subtype_val
    have hinj : Function.Injective (fun p : V₁ ↦ φ p.1) := by
      rintro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ h
      obtain ⟨a₁, ha₁⟩ := Submodule.mem_span_singleton.mp h₁
      obtain ⟨a₂, ha₂⟩ := Submodule.mem_span_singleton.mp h₂
      have hy₁ : y₁ = 0 := (Prod.ext_iff.mp ha₁).2.symm.trans (by simp)
      have hy₂ : y₂ = 0 := (Prod.ext_iff.mp ha₂).2.symm.trans (by simp)
      have hsub : x₁ - y₁ = x₂ - y₂ := h
      rw [hy₁, hy₂, sub_zero, sub_zero] at hsub
      exact Subtype.ext (Prod.ext hsub (hy₁.trans hy₂.symm))
    exact T2Space.of_injective_continuous hinj hcont
  have hT2_2 : @T2Space V₂ (@instTopologicalSpaceSubtype (ℝ × ℝ) (· ∈ V₂) t) := by
    let : TopologicalSpace (ℝ × ℝ) := t
    have hcont : Continuous (fun p : V₂ ↦ φ p.1) :=
      continuous_induced_dom.comp continuous_subtype_val
    have hinj : Function.Injective (fun p : V₂ ↦ φ p.1) := by
      rintro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ h
      obtain ⟨b₁, hb₁⟩ := Submodule.mem_span_singleton.mp h₁
      obtain ⟨b₂, hb₂⟩ := Submodule.mem_span_singleton.mp h₂
      have hx₁ : x₁ = 0 := (Prod.ext_iff.mp hb₁).1.symm.trans (by simp)
      have hx₂ : x₂ = 0 := (Prod.ext_iff.mp hb₂).1.symm.trans (by simp)
      have hsub : x₁ - y₁ = x₂ - y₂ := h
      rw [hx₁, hx₂, zero_sub, zero_sub, neg_inj] at hsub
      exact Subtype.ext (Prod.ext (hx₁.trans hx₂.symm) hsub)
    exact T2Space.of_injective_continuous hinj hcont
  refine ⟨hadd, hsmul, inferInstance, hcompl, hT2_1, hT2_2, fun htop ↦ ?_⟩
  let : TopologicalSpace (ℝ × ℝ) := t
  have hcont_p : Continuous (V₁.projection V₂ hcompl) := htop.continuous_projection
  have h11_mem : ((1 : ℝ), (1 : ℝ)) ∈ closure ({(0 : ℝ × ℝ)} : Set (ℝ × ℝ)) := by
    rw [_root_.mem_closure_iff]
    intro U hU h11U
    change IsOpen[t] U at hU
    rw [ht, isOpen_induced_iff] at hU
    obtain ⟨W, _, rfl⟩ := hU
    refine ⟨0, ?_, rfl⟩
    simpa [φ] using h11U
  have hinsep : Inseparable ((1 : ℝ), (1 : ℝ)) (0, 0) := by
    have hsub : ((1 : ℝ), (1 : ℝ)) - (0, 0) = (1, 1) := by ext <;> norm_num
    rw [addGroup_inseparable_iff, hsub, ← singleton_zero]
    exact h11_mem
  have hp_insep : Inseparable (V₁.projection V₂ hcompl (1, 1))
      (V₁.projection V₂ hcompl (0, 0)) := hinsep.map hcont_p
  have hp11 : V₁.projection V₂ hcompl (1, 1) = (1, 0) := by
    have h10 : ((1 : ℝ), (0 : ℝ)) ∈ V₁ := Submodule.subset_span (mem_singleton _)
    have h01 : ((0 : ℝ), (1 : ℝ)) ∈ V₂ := Submodule.subset_span (mem_singleton _)
    have h11 : ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) := by ext <;> norm_num
    rw [h11, map_add, Submodule.projection_apply_left hcompl ⟨(1, 0), h10⟩,
      Submodule.projection_apply_right hcompl ⟨(0, 1), h01⟩, add_zero]
  have hp00 : V₁.projection V₂ hcompl ((0 : ℝ), (0 : ℝ)) = (0, 0) :=
    map_zero (V₁.projection V₂ hcompl)
  rw [hp11, hp00] at hp_insep
  have hφ_cont : Continuous φ := by
    change Continuous[t, _] φ
    rw [ht]
    exact continuous_induced_dom
  have h10 : φ (1, 0) = φ (0, 0) := (hp_insep.map hφ_cont).eq
  norm_num [φ] at h10

/-! ### 3. Infinite-dimensional `C[0, 1]` non-topological direct sum -/

/-- On `I := Set.Icc (0 : ℝ) 1`, the polynomial subspace `M = (polynomialFunctions I).toSubmodule`
and the line spanned by `f(x) = |x - 1/2|` form an algebraic direct sum in `V = M ⊔ (ℝ ∙ f)`
whose induced subspace decomposition `IsCompl M' N'` is not topological (`¬ IsTopCompl M' N'`). -/
theorem continuousMap_poly_span_not_isTopCompl :
    let I : Set ℝ := Set.Icc 0 1
    let M : Submodule ℝ C(I, ℝ) := (polynomialFunctions I).toSubmodule
    let f : C(I, ℝ) := ⟨fun x ↦ |x.1 - (1 / 2 : ℝ)|,
      continuous_abs.comp (continuous_subtype_val.sub continuous_const)⟩
    let V : Submodule ℝ C(I, ℝ) := M ⊔ Submodule.span ℝ {f}
    let M' : Submodule ℝ V := M.comap V.subtype
    let N' : Submodule ℝ V := (Submodule.span ℝ {f}).comap V.subtype
    f ∉ M ∧ IsCompl M' N' ∧ ¬ IsTopCompl M' N' := by
  intro I M f V M' N'
  have hfM : f ∉ M := by
    intro hmem
    change f ∈ (polynomialFunctions I : Set C(I, ℝ)) at hmem
    rw [polynomialFunctions_coe] at hmem
    obtain ⟨p, hp⟩ := hmem
    have heq : (abs : ℝ → ℝ) =ᶠ[𝓝 (0 : ℝ)] fun u ↦ p.eval (u + (1 / 2 : ℝ)) := by
      have hnbd : Set.Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ) ∈ 𝓝 (0 : ℝ) :=
        Ioo_mem_nhds (by norm_num) (by norm_num)
      refine Filter.eventuallyEq_of_mem hnbd fun u hu ↦ ?_
      have huI : u + (1 / 2 : ℝ) ∈ I :=
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hpt := ContinuousMap.congr_fun hp ⟨u + (1 / 2 : ℝ), huI⟩
      simpa [f, Polynomial.toContinuousMapOnAlgHom_apply] using hpt.symm
    have hcomp : DifferentiableAt ℝ (fun u : ℝ ↦ p.eval (u + (1 / 2 : ℝ))) 0 :=
      (p.differentiableAt (x := 0 + (1 / 2 : ℝ))).comp 0
        ((differentiableAt_id).add (differentiableAt_const _))
    exact not_differentiableAt_abs_zero (hcomp.congr_of_eventuallyEq heq)
  have hdisj : Disjoint M (Submodule.span ℝ {f}) := by
    rw [disjoint_iff]
    refine eq_bot_iff.mpr fun g ⟨hgM, hgN⟩ ↦ ?_
    obtain ⟨c, rfl⟩ := mem_span_singleton.mp hgN
    by_cases hc : c = 0
    · simp [hc]
    · exact False.elim (hfM ((M.smul_mem_iff hc).mp hgM))
  have hcompl : IsCompl M' N' := by
    constructor
    · rw [disjoint_iff]
      refine eq_bot_iff.mpr fun ⟨g, hgV⟩ ⟨hgM, hgN⟩ ↦ ?_
      have hgMN : g ∈ M ⊓ Submodule.span ℝ {f} := ⟨hgM, hgN⟩
      rw [disjoint_iff.mp hdisj] at hgMN
      exact Subtype.ext hgMN
    · rw [codisjoint_iff, eq_top_iff']
      intro ⟨g, hgV⟩
      obtain ⟨m, hm, n, hn, rfl⟩ := mem_sup.mp hgV
      have hmV : m ∈ V := mem_sup_left hm
      have hnV : n ∈ V := mem_sup_right hn
      have hmk : (⟨m + n, hgV⟩ : V) = ⟨m, hmV⟩ + ⟨n, hnV⟩ := rfl
      rw [hmk]
      exact add_mem_sup hm hn
  refine ⟨hfM, hcompl, fun htop ↦ ?_⟩
  let π₂ : V →L[ℝ] N' := N'.projectionOntoL M' htop.symm
  have hfV : f ∈ V := mem_sup_right (mem_span_singleton_self f)
  let f₀ : V := ⟨f, hfV⟩
  have hf₀N' : f₀ ∈ N' := mem_span_singleton_self f
  let f₀' : N' := ⟨f₀, hf₀N'⟩
  have hπ₂f₀ : π₂ f₀ = f₀' := projectionOntoL_apply_left htop.symm f₀'
  have hf_ne : f ≠ 0 := by
    intro h0
    have h0' : f ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 :=
      congrArg (fun g : C(I, ℝ) ↦ g ⟨0, left_mem_Icc.mpr zero_le_one⟩) h0
    norm_num [f] at h0'
  have hpos : 0 < ‖f₀'‖ := by
    change 0 < ‖f‖
    exact norm_pos_iff.mpr hf_ne
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (π₂.continuous.continuousAt (x := f₀))
    ‖f₀'‖ hpos
  have hcl : f ∈ closure (M : Set C(I, ℝ)) := by
    have htop_cl := polynomialFunctions_closure_eq_top (0 : ℝ) 1
    change f ∈ ((polynomialFunctions I).topologicalClosure : Set C(I, ℝ))
    rw [htop_cl]
    trivial
  obtain ⟨m, hmM, hmf⟩ := Metric.mem_closure_iff.mp hcl δ hδ
  let m₀ : V := ⟨m, mem_sup_left hmM⟩
  have hm₀M' : m₀ ∈ M' := hmM
  have hπ₂m₀ : π₂ m₀ = 0 := projectionOntoL_apply_right htop.symm ⟨m₀, hm₀M'⟩
  have hdist_m₀ : dist m₀ f₀ < δ := by
    change dist m f < δ
    rwa [dist_comm]
  have hlt := hball hdist_m₀
  rw [hπ₂m₀, hπ₂f₀] at hlt
  change dist (0 : C(I, ℝ)) f < ‖f‖ at hlt
  rw [dist_zero_left] at hlt
  exact lt_irrefl _ hlt

/-! ### 4. Banach spaces and Erratum 2 -/

/-- Repaired Banach direct sum theorem: in a Banach space over a complete nontrivially normed field,
any algebraic direct sum `IsCompl V₁ V₂` of closed subspaces is a topological direct sum. -/
theorem isTopCompl_of_isClosed_banach {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {V₁ V₂ : Submodule 𝕜 E} (h : IsCompl V₁ V₂)
    (h₁ : IsClosed (V₁ : Set E)) (h₂ : IsClosed (V₂ : Set E)) :
    IsTopCompl V₁ V₂ :=
  Submodule.IsCompl.isTopCompl_of_isClosed h h₁ h₂

private lemma linearIndependent_lp_single_two :
    LinearIndependent ℝ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have heval := congrArg (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x i) hg
  rw [lp.coeFn_sum] at heval
  simpa [Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single, Pi.single_apply,
    hi] using heval

/-- **Erratum 2 counterexample**: in the real Hilbert/Banach space `E := lp (fun _ : ℕ ↦ ℝ) 2`,
extending `lp.single 2 n 1 ↦ (n : ℝ)` via a Hamel basis gives a discontinuous linear functional
`φ : E →ₗ[ℝ] ℝ`, and `E = LinearMap.ker φ ⊕ (ℝ · lp.single 2 1 1)` is an algebraic direct sum
that is not a topological direct sum. -/
theorem erratum2_banach_lp2_not_isTopCompl :
    ∃ (φ : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] ℝ),
      (∀ n : ℕ, φ (lp.single 2 n (1 : ℝ)) = (n : ℝ)) ∧
      ¬ Continuous φ ∧
      let V₁ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := LinearMap.ker φ
      let V₂ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
        Submodule.span ℝ {lp.single 2 1 (1 : ℝ)}
      IsCompl V₁ V₂ ∧ ¬ IsTopCompl V₁ V₂ := by
  classical
  let E := lp (fun _ : ℕ ↦ ℝ) 2
  let e : ℕ → E := fun n ↦ lp.single 2 n (1 : ℝ)
  have hli : LinearIndependent ℝ e := linearIndependent_lp_single_two
  let b := Module.Basis.extend hli.linearIndepOn_id
  let val : ↥(hli.linearIndepOn_id.extend (subset_univ _)) → ℝ := fun x ↦
    if h : ∃ n : ℕ, e n = x.1 then (h.choose : ℝ) else 0
  let φ : E →ₗ[ℝ] ℝ := b.constr ℝ val
  have hφ_e : ∀ n : ℕ, φ (e n) = (n : ℝ) := fun n ↦ by
    have hn : e n ∈ hli.linearIndepOn_id.extend (subset_univ _) :=
      hli.linearIndepOn_id.subset_extend (subset_univ _) ⟨n, rfl⟩
    have hbn : b ⟨e n, hn⟩ = e n := Module.Basis.extend_apply_self hli.linearIndepOn_id ⟨e n, hn⟩
    rw [← hbn, Module.Basis.constr_basis]
    have hex : ∃ m : ℕ, e m = e n := ⟨n, rfl⟩
    have hch : hex.choose = n := hli.injective hex.choose_spec
    simp [val, hex, hch]
  have hnot_cont : ¬ Continuous φ := by
    intro hcont
    have h0 : ContinuousAt φ 0 := hcont.continuousAt
    rw [Metric.continuousAt_iff] at h0
    obtain ⟨δ, hδ, hball⟩ := h0 1 zero_lt_one
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / δ)
    let x : E := (δ / 2) • e n
    have hx_dist : dist x 0 < δ := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, mul_one]
      linarith
    have hlt := hball hx_dist
    rw [map_zero, dist_zero_right, Real.norm_eq_abs, show φ x = (δ / 2) * (n : ℝ) by
      simp [x, hφ_e n]] at hlt
    have hgt : 1 < (δ / 2) * (n : ℝ) := by
      have hn' : 2 / δ < (n : ℝ) := hn
      calc (1 : ℝ) = (δ / 2) * (2 / δ) := by field_simp
        _ < (δ / 2) * (n : ℝ) := by gcongr
    exact absurd hlt (not_lt.mpr (le_trans hgt.le (le_abs_self _)))
  let V₁ : Submodule ℝ E := LinearMap.ker φ
  let V₂ : Submodule ℝ E := span ℝ {e 1}
  have he1 : φ (e 1) = 1 := by simpa using hφ_e 1
  have hcompl : IsCompl V₁ V₂ := by
    constructor
    · rw [disjoint_iff]
      refine eq_bot_iff.mpr fun x ⟨hx1, hx2⟩ ↦ ?_
      obtain ⟨c, rfl⟩ := mem_span_singleton.mp hx2
      have h0 : φ (c • e 1) = 0 := hx1
      rw [map_smul, smul_eq_mul, he1, mul_one] at h0
      simp [h0]
    · rw [codisjoint_iff, eq_top_iff']
      intro x
      have hx1 : x - φ x • e 1 ∈ V₁ := by
        rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, he1, mul_one, sub_self]
      have hx2 : φ x • e 1 ∈ V₂ := mem_span_singleton.mpr ⟨φ x, rfl⟩
      simpa using add_mem_sup hx1 hx2
  refine ⟨φ, hφ_e, hnot_cont, hcompl, fun htop ↦ hnot_cont ?_⟩
  have hclosed : IsClosed (V₁ : Set E) := htop.isClosed
  exact φ.continuous_of_isClosed_ker hclosed

/-! ### 5. Finite-dimensional smooth manifold vector spaces -/

private lemma isTopologicalAddGroup_of_contMDiff {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ChartedSpace E V]
    (hadd : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : V × V ↦ p.1 + p.2)
    (hsmul : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × V ↦ p.1 • p.2) :
    IsTopologicalAddGroup V :=
  { continuous_add := hadd.continuous
    continuous_neg := by
      have hneg : (Neg.neg : V → V) = fun v ↦ (-1 : ℝ) • v := funext fun v ↦ by simp
      rw [hneg]
      exact hsmul.continuous.comp (continuous_const.prodMk continuous_id) }

private lemma contMDiff_finset_sum_of_contMDiff {E V ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [AddCommMonoid V] [TopologicalSpace V] [ChartedSpace E V]
    (hadd : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : V × V ↦ p.1 + p.2)
    (s : Finset ι) (g : ι → E' → V)
    (hg : ∀ i ∈ s, ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ (g i)) :
    ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ fun x ↦ ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using contMDiff_const
  | insert a t hat ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a t, g i x) =
        fun x ↦ g a x + ∑ i ∈ t, g i x := funext fun x ↦ Finset.sum_insert hat
    rw [hsum]
    exact hadd.comp ((hg a (Finset.mem_insert_self a t)).prodMk
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)))

private lemma contMDiff_linearMap_fin {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ChartedSpace E V]
    (hadd : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : V × V ↦ p.1 + p.2)
    (hsmul : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × V ↦ p.1 • p.2)
    {d : ℕ} (L : (Fin d → ℝ) →ₗ[ℝ] V) :
    ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ∞ L := by
  have hexpr : (L : (Fin d → ℝ) → V) = fun x ↦ ∑ i : Fin d, x i • L (Pi.single i 1) := by
    ext x
    have hx : x = ∑ i : Fin d, x i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
  rw [hexpr]
  refine contMDiff_finset_sum_of_contMDiff hadd Finset.univ _ fun i _ ↦ ?_
  have hproj : ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ) ∞ fun x : Fin d → ℝ ↦ x i :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).contDiff.contMDiff
  exact hsmul.comp (hproj.prodMk contMDiff_const)

private def addRightDiffeomorph {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup V] [TopologicalSpace V] [ChartedSpace E V]
    (hadd : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : V × V ↦ p.1 + p.2)
    (c : V) :
    V ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ V where
  toEquiv := Equiv.addRight c
  contMDiff_toFun := hadd.comp (contMDiff_id.prodMk contMDiff_const)
  contMDiff_invFun := hadd.comp (contMDiff_id.prodMk contMDiff_const)

private lemma addRightDiffeomorph_apply {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup V] [TopologicalSpace V] [ChartedSpace E V]
    (hadd : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : V × V ↦ p.1 + p.2)
    (c x : V) :
    addRightDiffeomorph hadd c x = x + c := rfl

private def addRightFinDiffeomorph (d : ℕ) (c : Fin d → ℝ) :
    (Fin d → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℝ), 𝓘(ℝ, Fin d → ℝ)⟯ (Fin d → ℝ) where
  toEquiv := Equiv.addRight c
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff

private lemma addRightFinDiffeomorph_apply (d : ℕ) (c x : Fin d → ℝ) :
    addRightFinDiffeomorph d c x = x + c := rfl

private lemma mfderiv_linear_add_right {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup V] [TopologicalSpace V] [ChartedSpace E V]
    (hadd : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : V × V ↦ p.1 + p.2)
    {d : ℕ} (L : (Fin d → ℝ) → V) (hL_add : ∀ u v, L (u + v) = L u + L v)
    (hL : ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ∞ L) (z w : Fin d → ℝ) :
    (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) L z w : E) =
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (addRightDiffeomorph hadd (L z)) (L 0))
        ((mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) L (0 : Fin d → ℝ)) w) : E) := by
  let T₁ := addRightDiffeomorph hadd (L z)
  have hcomp : (fun u : Fin d → ℝ ↦ L (u + z)) = T₁ ∘ L := by
    ext u
    exact hL_add u z
  have hmdL : MDifferentiable 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) L :=
    hL.mdifferentiable (WithTop.coe_ne_zero.mpr (by simp))
  have h1 : mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) (fun u ↦ L (u + z)) (0 : Fin d → ℝ) =
      mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) L ((0 : Fin d → ℝ) + z) := by
    have hadd_md : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ)
        (fun u : Fin d → ℝ ↦ u + z) 0 :=
      ((contDiff_id.add contDiff_const : ContDiff ℝ ∞ _).contMDiff).mdifferentiable
        (by simp) 0
    have hcomp_mf := mfderiv_comp (I := 𝓘(ℝ, Fin d → ℝ)) (I' := 𝓘(ℝ, Fin d → ℝ))
      (I'' := 𝓘(ℝ, E)) (0 : Fin d → ℝ) (hmdL ((0 : Fin d → ℝ) + z)) hadd_md
    have hmf_add : mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ)
        (fun u : Fin d → ℝ ↦ u + z) (0 : Fin d → ℝ) =
        ContinuousLinearMap.id ℝ (Fin d → ℝ) := by
      rw [mfderiv_eq_fderiv]
      exact ((hasFDerivAt_id (0 : Fin d → ℝ)).add_const z).fderiv
    change mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) (L ∘ fun u : Fin d → ℝ ↦ u + z) (0 : Fin d → ℝ) = _
    rw [hcomp_mf, hmf_add]
    ext v
    rfl
  have h_pt : ∀ a b : Fin d → ℝ, a = b →
      (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) L a w : E) =
        (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) L b w : E) := by
    rintro a _ rfl
    rfl
  have h2 : (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) (fun u ↦ L (u + z)) (0 : Fin d → ℝ) w : E) =
      (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) L z w : E) := by
    have h1' : (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) (fun u ↦ L (u + z)) (0 : Fin d → ℝ) w : E) =
        (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) L ((0 : Fin d → ℝ) + z) w : E) :=
      congrArg (fun M : TangentSpace 𝓘(ℝ, Fin d → ℝ) 0 →L[ℝ] E ↦ M w) h1
    exact h1'.trans (h_pt _ _ (zero_add z))
  have h3 : (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) (fun u ↦ L (u + z)) (0 : Fin d → ℝ) w : E) =
      (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) (T₁ ∘ L) (0 : Fin d → ℝ) w : E) :=
    congrArg (fun g : (Fin d → ℝ) → V ↦
      (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) g (0 : Fin d → ℝ) w : E)) hcomp
  have h4 := mfderiv_comp_apply (I := 𝓘(ℝ, Fin d → ℝ)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E))
    (0 : Fin d → ℝ) (T₁.mdifferentiable (WithTop.coe_ne_zero.mpr (by simp)) (L 0))
    (hmdL 0) w
  exact h2.symm.trans (h3.trans h4)

/-- If `V` is a real vector space carrying a `T₂` smooth manifold structure modelled on a
finite-dimensional normed space `E` for which addition and scalar multiplication are `ContMDiff`,
then any linear equivalence `L : (Fin d → ℝ) ≃ₗ[ℝ] V` is a smooth (`C^∞`) diffeomorphism
(`ContMDiff` in both directions). -/
theorem smoothManifoldVectorSpace_contMDiffEquiv {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V]
    [ChartedSpace E V] [IsManifold 𝓘(ℝ, E) ∞ V]
    (hadd : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : V × V ↦ p.1 + p.2)
    (hsmul : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × V ↦ p.1 • p.2)
    {d : ℕ} (L : (Fin d → ℝ) ≃ₗ[ℝ] V) :
    ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ∞ L ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin d → ℝ) ∞ L.symm := by
  have : IsTopologicalAddGroup V := isTopologicalAddGroup_of_contMDiff hadd hsmul
  have : ContinuousSMul ℝ V := ⟨hsmul.continuous⟩
  have : FiniteDimensional ℝ V := L.finiteDimensional
  have hL : ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ∞ L :=
    contMDiff_linearMap_fin hadd hsmul L.toLinearMap
  -- Translation equivariance implies constant rank of `mfderiv L`.
  have hrank : ∀ y : Fin d → ℝ,
      TauCeti.mfderivRank 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) L y =
        TauCeti.mfderivRank 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) L 0 := fun y ↦ by
    let T₀ := addRightFinDiffeomorph d y
    let T₁ := addRightDiffeomorph hadd (L y)
    have hcomp : (L : (Fin d → ℝ) → V) ∘ T₀ = T₁ ∘ L := by
      ext w
      rw [comp_apply, comp_apply, addRightFinDiffeomorph_apply, addRightDiffeomorph_apply,
        L.map_add]
    have h1 : TauCeti.mfderivRank 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) (L ∘ T₀) 0 =
        TauCeti.mfderivRank 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) L (T₀ 0) :=
      T₀.mfderivRank_comp_diffeomorph (WithTop.coe_ne_zero.mpr (by simp)) L 0
    have hT₀0 : T₀ 0 = y := by
      rw [addRightFinDiffeomorph_apply, zero_add]
    rw [hT₀0] at h1
    have h2 : TauCeti.mfderivRank 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) (T₁ ∘ L) 0 =
        TauCeti.mfderivRank 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) L 0 :=
      T₁.mfderivRank_diffeomorph_comp (WithTop.coe_ne_zero.mpr (by simp)) L 0
    rw [← h1, hcomp, h2]
  -- Constant rank theorem + `L` homeomorphism force `mfderiv L 0` surjective.
  have hsurj0 : Surjective (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) L 0) := by
    obtain ⟨φ, ψ, h0φ, -, -, -, -, hψ0, -, -, hmaps, hlin⟩ :=
      hL.contMDiffOn.exists_openPartialHomeomorph_comp_eq_mfderiv_comp isOpen_univ (mem_univ 0)
        (by simp) (fun y _ ↦ (hrank y).le)
    let A : (Fin d → ℝ) →L[ℝ] E :=
      (tangentSpaceCastModel 𝓘(ℝ, E) (L 0)).toContinuousLinearMap ∘L
        mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) L 0 ∘L
        (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) 0).symm.toContinuousLinearMap
    have hLφ_open : IsOpen (L '' φ.source) :=
      L.toContinuousLinearEquiv.toHomeomorph.isOpenMap _ φ.open_source
    have himage_eq : ψ '' (L '' φ.source) = ψ.target ∩ ψ.symm ⁻¹' (L '' φ.source) := by
      ext w
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        have hLy : L y ∈ ψ.source := hmaps hy
        refine ⟨ψ.map_source hLy, ?_⟩
        rw [mem_preimage, ψ.left_inv hLy]
        exact ⟨y, hy, rfl⟩
      · rintro ⟨hwT, y, hy, hyEq⟩
        refine ⟨L y, ⟨y, hy, rfl⟩, ?_⟩
        rw [hyEq, ψ.right_inv hwT]
    have hψL_open : IsOpen (ψ '' (L '' φ.source)) := by
      rw [himage_eq]
      exact ψ.continuousOn_symm.isOpen_inter_preimage ψ.open_target hLφ_open
    have h0_mem : (0 : E) ∈ ψ '' (L '' φ.source) :=
      ⟨L 0, ⟨0, h0φ, rfl⟩, hψ0⟩
    have hsub_range : ψ '' (L '' φ.source) ⊆ (LinearMap.range A.toLinearMap : Set E) := by
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [hlin y hy]
      exact ⟨φ y, rfl⟩
    have hrange_top : LinearMap.range A.toLinearMap = ⊤ :=
      (absorbent_nhds_zero (𝕜 := ℝ) (hψL_open.mem_nhds h0_mem)).mono hsub_range |>.submodule_eq_top
    have hAsurj : Surjective A := LinearMap.range_eq_top.mp hrange_top
    intro w
    obtain ⟨v, hv⟩ := hAsurj (tangentSpaceCastModel 𝓘(ℝ, E) (L 0) w)
    refine ⟨(tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) 0).symm v, ?_⟩
    exact (tangentSpaceCastModel 𝓘(ℝ, E) (L 0)).injective hv
  -- Translation equivariance + 1-parameter group periodicity force `mfderiv L 0` injective.
  have hinj0 : Injective (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) L 0) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let v₀ : Fin d → ℝ := v
    have hv_all : ∀ z : Fin d → ℝ, mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) L z v₀ = 0 := fun z ↦ by
      have h1 := mfderiv_linear_add_right hadd L L.map_add hL z v₀
      change (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) L z v₀ : E) = (0 : E)
      rw [h1]
      change ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (addRightDiffeomorph hadd (L z)) (L 0))
        ((mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) L (0 : Fin d → ℝ)) v) : E) = 0
      rw [hv]
      exact ContinuousLinearMap.map_zero _
    have hper := (MDifferentiable.forall_periodic_smul_iff
      (hL.mdifferentiable (WithTop.coe_ne_zero.mpr (by simp)))).mpr hv_all
    have hL1 := hper (1 : ℝ) (0 : Fin d → ℝ)
    change L ((0 : Fin d → ℝ) + (1 : ℝ) • v₀) = L 0 at hL1
    rw [one_smul, zero_add] at hL1
    exact L.injective hL1
  -- Translate invertibility of `mfderiv L 0` to every `z : Fin d → ℝ`.
  let e₀ : TangentSpace 𝓘(ℝ, Fin d → ℝ) (0 : Fin d → ℝ) ≃L[ℝ] TangentSpace 𝓘(ℝ, E) (L 0) :=
    (LinearEquiv.ofBijective (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) L 0).toLinearMap
      ⟨hinj0, hsurj0⟩).toContinuousLinearEquiv
  let e₀' : (Fin d → ℝ) ≃L[ℝ] E :=
    (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) (0 : Fin d → ℝ)).symm.trans
      (e₀.trans (tangentSpaceCastModel 𝓘(ℝ, E) (L 0)))
  have he_all : ∀ z : Fin d → ℝ,
      ∃ e : TangentSpace 𝓘(ℝ, Fin d → ℝ) z ≃L[ℝ] TangentSpace 𝓘(ℝ, E) (L z),
        (e : TangentSpace 𝓘(ℝ, Fin d → ℝ) z →L[ℝ] TangentSpace 𝓘(ℝ, E) (L z)) =
          mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) L z := fun z ↦ by
    let T₁ := addRightDiffeomorph hadd (L z)
    let e₁ : TangentSpace 𝓘(ℝ, E) (L 0) ≃L[ℝ] TangentSpace 𝓘(ℝ, E) (T₁ (L 0)) :=
      T₁.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr (by simp)) (L 0)
    let e₁' : E ≃L[ℝ] E :=
      (tangentSpaceCastModel 𝓘(ℝ, E) (L 0)).symm.trans
        (e₁.trans (tangentSpaceCastModel 𝓘(ℝ, E) (T₁ (L 0))))
    let e' : TangentSpace 𝓘(ℝ, Fin d → ℝ) z ≃L[ℝ] TangentSpace 𝓘(ℝ, E) (L z) :=
      (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) z).trans
        (e₀'.trans (e₁'.trans (tangentSpaceCastModel 𝓘(ℝ, E) (L z)).symm))
    refine ⟨e', ContinuousLinearMap.ext fun w ↦ ?_⟩
    let w₀ : Fin d → ℝ := w
    have he'w : (e' w : E) =
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) T₁ (L 0))
          ((mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) L (0 : Fin d → ℝ)) w₀) : E) := by
      have he₁_coe : (e₁ : TangentSpace 𝓘(ℝ, E) (L 0) →L[ℝ] TangentSpace 𝓘(ℝ, E) (T₁ (L 0))) =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) T₁ (L 0) :=
        T₁.mfderivToContinuousLinearEquiv_coe (WithTop.coe_ne_zero.mpr (by simp)) (x := L 0)
      have he₀_coe : (e₀ : TangentSpace 𝓘(ℝ, Fin d → ℝ) (0 : Fin d → ℝ) →L[ℝ]
            TangentSpace 𝓘(ℝ, E) (L 0)) =
          mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) L (0 : Fin d → ℝ) := rfl
      change (e₁ (e₀ w₀) : E) = _
      rw [← ContinuousLinearEquiv.coe_coe e₁, he₁_coe, ← ContinuousLinearEquiv.coe_coe e₀,
        he₀_coe]
    exact he'w.trans (mfderiv_linear_add_right hadd L L.map_add hL z w₀).symm
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ∞ L :=
    TauCeti.isLocalDiffeomorph_of_mfderiv_eq hL (by simp) he_all
  let Φ : (Fin d → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℝ), 𝓘(ℝ, E)⟯ V :=
    hloc.diffeomorphOfBijective L.bijective
  have hΦsymm : (Φ.symm : V → Fin d → ℝ) = L.symm := by
    funext v
    have hcoe : (Φ : (Fin d → ℝ) → V) = L :=
      IsLocalDiffeomorph.coe_diffeomorphOfBijective hloc L.bijective
    apply L.injective
    have hfv := Φ.apply_symm_apply v
    rw [hcoe] at hfv
    exact hfv.trans (L.apply_symm_apply v).symm
  exact ⟨hL, hΦsymm ▸ Φ.symm.contMDiff⟩

/-- A `T₂` smooth manifold vector space modelled on a finite-dimensional real normed space `E`
is finite-dimensional over `ℝ`, carries the fine diffeology under `TauCeti.manifoldDiffeology`,
has smooth algebraic projections onto complementary subspaces, and splits every algebraic
direct sum `IsCompl V₁ V₂` as a diffeological direct sum `V ≃ᵈ V₁ × V₂`. -/
theorem smoothManifoldVectorSpace_isTopCompl_diffeological {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V]
    [ChartedSpace E V] [IsManifold 𝓘(ℝ, E) ∞ V]
    (hadd : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : V × V ↦ p.1 + p.2)
    (hsmul : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × V ↦ p.1 • p.2)
    {V₁ V₂ : Submodule ℝ V} (hcompl : IsCompl V₁ V₂) :
    let dV : DiffeologicalSpace V := TauCeti.manifoldDiffeology E V
    let dProd : DiffeologicalSpace (V₁ × V₂) :=
      @TauCeti.Diffeology.instDiffeologicalSpaceProd V₁ V₂
        (@TauCeti.Diffeology.instDiffeologicalSpaceSubtype V dV (· ∈ V₁))
        (@TauCeti.Diffeology.instDiffeologicalSpaceSubtype V dV (· ∈ V₂))
    FiniteDimensional ℝ V ∧
      @IsFineDiffeologicalVectorSpace V _ _ dV ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (V₁.projection V₂ hcompl) ∧
      Submodule.IsTopCompl V₁ V₂ ∧
      ∃ φ : @DDiffeomorph V (V₁ × V₂) dV dProd,
        ⇑φ = (V₁.prodEquivOfIsCompl V₂ hcompl).symm ∧
        ⇑(@DDiffeomorph.symm V (V₁ × V₂) dV dProd φ) = V₁.prodEquivOfIsCompl V₂ hcompl := by
  intro dV dProd
  have : IsTopologicalAddGroup V := isTopologicalAddGroup_of_contMDiff hadd hsmul
  have : ContinuousSMul ℝ V := ⟨hsmul.continuous⟩
  have : LocallyCompactSpace E := inferInstance
  have : LocallyCompactSpace V := ChartedSpace.locallyCompactSpace E V
  have hfin : FiniteDimensional ℝ V := FiniteDimensional.of_locallyCompactSpace ℝ
  let d := Module.finrank ℝ V
  let L : (Fin d → ℝ) ≃ₗ[ℝ] V := (Module.finBasis ℝ V).equivFun.symm
  obtain ⟨hL, hLsymm⟩ := smoothManifoldVectorSpace_contMDiffEquiv hadd hsmul L
  have hL_dsmooth : @DSmooth (Fin d → ℝ) V _ dV L := by
    let : DiffeologicalSpace V := dV
    exact hL.dSmooth
  have hLsymm_dsmooth : @DSmooth V (Fin d → ℝ) dV _ L.symm := by
    let : DiffeologicalSpace V := dV
    exact hLsymm.dSmooth
  let L_dequiv : @DSmoothLinearEquiv (Fin d → ℝ) V _ _ _ _ _ dV :=
    ⟨L, hL_dsmooth, hLsymm_dsmooth⟩
  have hfineV : @IsFineDiffeologicalVectorSpace V _ _ dV := by
    let : DiffeologicalSpace V := dV
    exact (isFineDiffeologicalVectorSpace_congr L_dequiv).mp inferInstance
  have hproj : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (V₁.projection V₂ hcompl) := by
    let T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
      L.symm.toLinearMap ∘ₗ (V₁.projection V₂ hcompl) ∘ₗ L.toLinearMap
    have hT : ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ T :=
      T.toContinuousLinearMap.contDiff.contMDiff
    have heq : (V₁.projection V₂ hcompl : V → V) = L ∘ T ∘ L.symm := by
      ext v
      simp [T]
    rw [heq]
    exact hL.comp (hT.comp hLsymm)
  have htop : Submodule.IsTopCompl V₁ V₂ :=
    isTopCompl_of_isCompl_finiteDimensional_t2 hcompl
  refine ⟨hfin, hfineV, hproj, htop, ?_⟩
  let : DiffeologicalSpace V := dV
  have : IsFineDiffeologicalVectorSpace V := hfineV
  have : IsFineDiffeologicalVectorSpace V₁ := isFine_submodule V₁
  have : IsFineDiffeologicalVectorSpace V₂ := isFine_submodule V₂
  have : IsFineDiffeologicalVectorSpace (V₁ × V₂) := isFine_prod
  have : IsDiffeologicalModule ℝ V := IsFineDiffeologicalVectorSpace.isDiffeologicalModule
  have : IsDiffeologicalModule ℝ (V₁ × V₂) := IsFineDiffeologicalVectorSpace.isDiffeologicalModule
  let e := (V₁.prodEquivOfIsCompl V₂ hcompl).symm
  exact ⟨{ toEquiv := e.toEquiv
           dSmooth_toFun := IsFineDiffeologicalVectorSpace.dSmooth_linearMap e.toLinearMap
           dSmooth_invFun := IsFineDiffeologicalVectorSpace.dSmooth_linearMap e.symm.toLinearMap },
    rfl, rfl⟩

/-- Section 1 (`main.tex`, line 78): every finite-dimensional diffeological real vector space `V`
admits a smooth direct sum decomposition into a fine subspace of dimension equal to the
diffeological dual `DSmoothLinearMap V ℝ` and `maximalIsotropicSubspace V`. -/
theorem exists_isSmoothDirectSum_maximalIsotropicSubspace_finiteDimensional (V : Type*)
    [AddCommGroup V] [Module ℝ V] [DiffeologicalSpace V]
    [IsDiffeologicalModule ℝ V] [FiniteDimensional ℝ V] :
    ∃ W : Submodule ℝ V, IsFineDiffeologicalVectorSpace W ∧
      Module.finrank ℝ W = Module.finrank ℝ (DSmoothLinearMap V ℝ) ∧
      IsSmoothDirectSum V W (maximalIsotropicSubspace V) :=
  exists_isSmoothDirectSum_maximalIsotropicSubspace V

end Papers.arxiv_2212_02297
