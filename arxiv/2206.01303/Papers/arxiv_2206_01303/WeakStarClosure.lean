module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel A. Hokamp, "Spaces of Bounded
   Measurable Functions Invariant Under a Group Action", arXiv:2206.01303 (v1),
   https://arxiv.org/abs/2206.01303. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Papers.arxiv_2206_01303.WeakStarLp

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Dual

/-!
# Weak*-Closures, Weak* Hahn–Banach Separation, and `L^p(μ)` Closure Containment

This module develops weak*-closed sets and weak*-closures (`weakStarClosure`,
`weakStarClosureSubmodule`) in `Lp 𝕜 ∞ μ`, proves weak* Hahn–Banach separation for linear
subspaces (`exists_L1_annihilator_integral_eq_one`), constructs the canonical continuous linear
inclusion `inftyToLp 𝕜 μ p : Lp 𝕜 ∞ μ →L[𝕜] Lp 𝕜 p μ` (`1 ≤ p ≤ ∞`), proves weak*-to-weak
continuity `WeakStarLp 𝕜 μ → WeakSpace 𝕜 (Lp 𝕜 p μ)` for `1 ≤ p < ∞`, and establishes the
closure containment `Ȳ* ⊆ Ȳ^p ∩ L^∞(μ)` for convex sets and subspaces.

## Main declarations

- `Papers.arxiv_2206_01303.LpSpace.IsWeakStarClosed`,
  `Papers.arxiv_2206_01303.LpSpace.weakStarClosure`,
  `Papers.arxiv_2206_01303.LpSpace.weakStarClosureSubmodule`: weak*-closed sets and
  weak*-closures `Ȳ*` in `Lp 𝕜 ∞ μ`.
- `Papers.arxiv_2206_01303.LpSpace.exists_L1_annihilator_integral_eq_one`,
  `Papers.arxiv_2206_01303.LpSpace.mem_weakStarClosure_submodule_iff_forall_L1_integral_eq_zero`:
  weak* Hahn–Banach subspace separation and annihilator characterization of weak*-closures.
- `Papers.arxiv_2206_01303.LpSpace.inftyToLp`,
  `Papers.arxiv_2206_01303.LpSpace.continuous_weakStarLp_to_weakSpace_Lp`,
  `Papers.arxiv_2206_01303.LpSpace.weakStarClosure_subset_preimage_closure_inftyToLp`,
  `Papers.arxiv_2206_01303.LpSpace.weakStarClosureSubmodule_le_comap_topologicalClosure`: the
  inclusion `Lp 𝕜 ∞ μ →L[𝕜] Lp 𝕜 p μ`, weak*-to-weak continuity for `1 ≤ p < ∞`, and
  containment `Ȳ* ⊆ Ȳ^p ∩ L^∞(μ)`.

## Source correspondence

- Section 2 (`main.tex:121-122`): `LpSpace.IsWeakStarClosed`, `LpSpace.weakStarClosure`,
  `LpSpace.weakStarClosureSubmodule`.
- Remark 2.1 (`main.tex:124-128`):
  `LpSpace.inftyToLp`, `LpSpace.continuous_weakStarLp_to_weakSpace_Lp`,
  `LpSpace.weakStarClosure_subset_preimage_closure_inftyToLp`,
  `LpSpace.weakStarClosureSubmodule_le_comap_topologicalClosure`.
- Section 5 (`main.tex:393-394`, Hahn–Banach weak*-separation):
  `LpSpace.exists_L1_annihilator_integral_eq_one`,
  `LpSpace.mem_weakStarClosure_submodule_iff_forall_L1_integral_eq_zero`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2206_01303

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace LpSpace

/-! ### Weak*-closed sets, weak*-closures, and weak* Hahn–Banach separation -/

section WeakStarClosure

variable {𝕜 : Type*} [RCLike 𝕜] {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A subset `Y ⊆ Lp 𝕜 ∞ μ` is weak*-closed if its image in `WeakStarLp 𝕜 μ` is closed. -/
@[expose, nolint defsWithUnderscore] def IsWeakStarClosed (Y : Set (Lp 𝕜 ∞ μ)) : Prop :=
  IsClosed (toWeakStarLp 𝕜 μ '' Y)

/-- Unfolding equation for `IsWeakStarClosed`. -/
theorem isWeakStarClosed_def (Y : Set (Lp 𝕜 ∞ μ)) :
    IsWeakStarClosed Y = IsClosed (toWeakStarLp 𝕜 μ '' Y) :=
  rfl

@[simp, grind =]
theorem isWeakStarClosed_iff {Y : Set (Lp 𝕜 ∞ μ)} :
    IsWeakStarClosed Y ↔ IsClosed (toWeakStarLp 𝕜 μ '' Y) :=
  Iff.rfl

/-- On a finite measure space, `Y ⊆ Lp 𝕜 ∞ μ` is weak*-closed if and only if its image in
`WeakDual 𝕜 (Lp 𝕜 1 μ)` under `dualOneEquiv` is closed. -/
theorem isWeakStarClosed_iff_weakDual [IsFiniteMeasure μ] {Y : Set (Lp 𝕜 ∞ μ)} :
    IsWeakStarClosed Y ↔
      IsClosed ((fun f ↦ StrongDual.toWeakDual (Lp.dualOneEquiv 𝕜 μ f)) '' Y) := by
  rw [isWeakStarClosed_iff,
    ← (weakStarLpEquivWeakDual 𝕜 μ).toHomeomorph.isClosed_image, image_image]
  simp only [ContinuousLinearEquiv.coe_toHomeomorph, weakStarLpEquivWeakDual_toWeakStarLp]

/-- Every weak*-closed subset of `Lp 𝕜 ∞ μ` is norm-closed. -/
theorem IsWeakStarClosed.isClosed {Y : Set (Lp 𝕜 ∞ μ)} (hY : IsWeakStarClosed Y) :
    IsClosed Y := by
  have hpre : toWeakStarLp 𝕜 μ ⁻¹' (toWeakStarLp 𝕜 μ '' Y) = Y :=
    preimage_image_eq Y (toWeakStarLp 𝕜 μ).injective
  rw [← hpre]
  exact hY.preimage continuous_toWeakStarLp

/-- The empty set in `Lp 𝕜 ∞ μ` is weak*-closed. -/
theorem isWeakStarClosed_empty : IsWeakStarClosed (∅ : Set (Lp 𝕜 ∞ μ)) := by
  simp

/-- The whole space `Lp 𝕜 ∞ μ` is weak*-closed. -/
theorem isWeakStarClosed_univ : IsWeakStarClosed (univ : Set (Lp 𝕜 ∞ μ)) := by
  rw [isWeakStarClosed_iff, image_univ, (toWeakStarLp 𝕜 μ).surjective.range_eq]
  exact isClosed_univ

/-- The intersection of two weak*-closed sets in `Lp 𝕜 ∞ μ` is weak*-closed. -/
theorem IsWeakStarClosed.inter {Y₁ Y₂ : Set (Lp 𝕜 ∞ μ)} (h₁ : IsWeakStarClosed Y₁)
    (h₂ : IsWeakStarClosed Y₂) : IsWeakStarClosed (Y₁ ∩ Y₂) := by
  rw [isWeakStarClosed_iff, image_inter (toWeakStarLp 𝕜 μ).injective]
  exact IsClosed.inter h₁ h₂

/-- The weak*-closure `Ȳ*` of a subset `Y ⊆ Lp 𝕜 ∞ μ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def weakStarClosure (Y : Set (Lp 𝕜 ∞ μ)) : Set (Lp 𝕜 ∞ μ) :=
  (toWeakStarLp 𝕜 μ).symm '' closure (toWeakStarLp 𝕜 μ '' Y)

/-- Unfolding equation for `weakStarClosure`. -/
theorem weakStarClosure_def (Y : Set (Lp 𝕜 ∞ μ)) :
    weakStarClosure Y = (toWeakStarLp 𝕜 μ).symm '' closure (toWeakStarLp 𝕜 μ '' Y) :=
  rfl

/-- Transporting `weakStarClosure Y` to `WeakStarLp 𝕜 μ` recovers the topological closure of
`toWeakStarLp 𝕜 μ '' Y`. -/
theorem image_toWeakStarLp_weakStarClosure (Y : Set (Lp 𝕜 ∞ μ)) :
    toWeakStarLp 𝕜 μ '' weakStarClosure Y = closure (toWeakStarLp 𝕜 μ '' Y) := by
  rw [weakStarClosure_def, image_image]
  simp

@[simp]
theorem toWeakStarLp_mem_closure_iff {Y : Set (Lp 𝕜 ∞ μ)} {f : Lp 𝕜 ∞ μ} :
    toWeakStarLp 𝕜 μ f ∈ closure (toWeakStarLp 𝕜 μ '' Y) ↔ f ∈ weakStarClosure Y := by
  rw [weakStarClosure_def]
  exact ⟨fun h ↦ ⟨toWeakStarLp 𝕜 μ f, h, (toWeakStarLp 𝕜 μ).symm_apply_apply f⟩,
    by rintro ⟨y, hy, rfl⟩; simpa using hy⟩

/-- Membership in `weakStarClosure Y` via topological closure in `WeakStarLp 𝕜 μ`. -/
theorem mem_weakStarClosure_iff {Y : Set (Lp 𝕜 ∞ μ)} {f : Lp 𝕜 ∞ μ} :
    f ∈ weakStarClosure Y ↔ toWeakStarLp 𝕜 μ f ∈ closure (toWeakStarLp 𝕜 μ '' Y) :=
  toWeakStarLp_mem_closure_iff.symm

/-- Every subset of `Lp 𝕜 ∞ μ` is contained in its weak*-closure. -/
theorem subset_weakStarClosure (Y : Set (Lp 𝕜 ∞ μ)) :
    Y ⊆ weakStarClosure Y := by
  intro f hf
  exact mem_weakStarClosure_iff.2 (subset_closure (mem_image_of_mem _ hf))

/-- The norm-closure of `Y ⊆ Lp 𝕜 ∞ μ` is contained in its weak*-closure. -/
theorem closure_subset_weakStarClosure (Y : Set (Lp 𝕜 ∞ μ)) :
    closure Y ⊆ weakStarClosure Y := by
  intro f hf
  rw [mem_weakStarClosure_iff]
  exact continuous_toWeakStarLp.continuousOn.image_closure (mem_image_of_mem _ hf)

/-- The weak*-closure of any subset of `Lp 𝕜 ∞ μ` is weak*-closed. -/
theorem isWeakStarClosed_weakStarClosure (Y : Set (Lp 𝕜 ∞ μ)) :
    IsWeakStarClosed (weakStarClosure Y) := by
  rw [isWeakStarClosed_iff, image_toWeakStarLp_weakStarClosure]
  exact isClosed_closure

/-- `weakStarClosure Y` is the smallest weak*-closed subset containing `Y`. -/
theorem weakStarClosure_minimal {Y Z : Set (Lp 𝕜 ∞ μ)} (hYZ : Y ⊆ Z)
    (hZ : IsWeakStarClosed Z) : weakStarClosure Y ⊆ Z := by
  intro f hf
  have hmem : toWeakStarLp 𝕜 μ f ∈ toWeakStarLp 𝕜 μ '' Z :=
    closure_minimal (image_mono hYZ) hZ (mem_weakStarClosure_iff.1 hf)
  exact (toWeakStarLp 𝕜 μ).injective.mem_set_image.1 hmem

/-- A weak*-closed subset of `Lp 𝕜 ∞ μ` equals its own weak*-closure. -/
theorem IsWeakStarClosed.weakStarClosure_eq {Y : Set (Lp 𝕜 ∞ μ)} (hY : IsWeakStarClosed Y) :
    weakStarClosure Y = Y :=
  Subset.antisymm (weakStarClosure_minimal Subset.rfl hY) (subset_weakStarClosure Y)

@[simp]
theorem weakStarClosure_idem (Y : Set (Lp 𝕜 ∞ μ)) :
    weakStarClosure (weakStarClosure Y) = weakStarClosure Y :=
  (isWeakStarClosed_weakStarClosure Y).weakStarClosure_eq

/-- Weak*-closure is monotone with respect to set inclusion. -/
theorem weakStarClosure_mono {Y₁ Y₂ : Set (Lp 𝕜 ∞ μ)} (h : Y₁ ⊆ Y₂) :
    weakStarClosure Y₁ ⊆ weakStarClosure Y₂ :=
  weakStarClosure_minimal (h.trans (subset_weakStarClosure Y₂))
    (isWeakStarClosed_weakStarClosure Y₂)

/-- A subset of `Lp 𝕜 ∞ μ` is weak*-closed if and only if it coincides with its weak*-closure. -/
theorem isWeakStarClosed_iff_weakStarClosure_eq_self {Y : Set (Lp 𝕜 ∞ μ)} :
    IsWeakStarClosed Y ↔ weakStarClosure Y = Y :=
  ⟨IsWeakStarClosed.weakStarClosure_eq, fun h ↦ h ▸ isWeakStarClosed_weakStarClosure Y⟩

@[simp]
theorem weakStarClosure_empty : weakStarClosure (∅ : Set (Lp 𝕜 ∞ μ)) = ∅ :=
  isWeakStarClosed_empty.weakStarClosure_eq

@[simp]
theorem weakStarClosure_univ : weakStarClosure (univ : Set (Lp 𝕜 ∞ μ)) = univ :=
  isWeakStarClosed_univ.weakStarClosure_eq

/-- The weak*-closure of a real-convex subset of `Lp 𝕜 ∞ μ` is real-convex. -/
theorem weakStarClosure_convex {Y : Set (Lp 𝕜 ∞ μ)} (hY : Convex ℝ Y) :
    Convex ℝ (weakStarClosure Y) := by
  rw [weakStarClosure_def]
  have hlin₁ : Convex ℝ (toWeakStarLp 𝕜 μ '' Y) :=
    hY.linear_image ((toWeakStarLp 𝕜 μ).restrictScalars ℝ).toLinearMap
  exact hlin₁.closure.linear_image ((toWeakStarLp 𝕜 μ).symm.restrictScalars ℝ).toLinearMap

/-- Any weak*-continuous map `T : Lp 𝕜 ∞ μ → Lp 𝕜 ∞ μ` maps `weakStarClosure Y` into
`weakStarClosure (T '' Y)`. -/
theorem image_weakStarClosure_subset {T : Lp 𝕜 ∞ μ → Lp 𝕜 ∞ μ}
    (hT : Continuous (fun f : WeakStarLp 𝕜 μ ↦ toWeakStarLp 𝕜 μ (T ((toWeakStarLp 𝕜 μ).symm f))))
    (Y : Set (Lp 𝕜 ∞ μ)) :
    T '' weakStarClosure Y ⊆ weakStarClosure (T '' Y) := by
  rintro _ ⟨f, hf, rfl⟩
  rw [mem_weakStarClosure_iff] at hf ⊢
  have himg := hT.continuousOn.image_closure
    (mem_image_of_mem
      (fun g : WeakStarLp 𝕜 μ ↦ toWeakStarLp 𝕜 μ (T ((toWeakStarLp 𝕜 μ).symm g))) hf)
  simpa only [LinearEquiv.symm_apply_apply, image_image] using himg

/-- The weak*-closure of a `𝕜`-linear subspace `Y ≤ Lp 𝕜 ∞ μ`, bundled as a submodule. -/
@[expose, nolint defsWithUnderscore]
noncomputable def weakStarClosureSubmodule (Y : Submodule 𝕜 (Lp 𝕜 ∞ μ)) :
    Submodule 𝕜 (Lp 𝕜 ∞ μ) :=
  (Y.map (toWeakStarLp 𝕜 μ).toLinearMap).topologicalClosure.comap (toWeakStarLp 𝕜 μ).toLinearMap

/-- Unfolding equation for `weakStarClosureSubmodule`. -/
theorem weakStarClosureSubmodule_def (Y : Submodule 𝕜 (Lp 𝕜 ∞ μ)) :
    weakStarClosureSubmodule Y =
      (Y.map (toWeakStarLp 𝕜 μ).toLinearMap).topologicalClosure.comap
        (toWeakStarLp 𝕜 μ).toLinearMap :=
  rfl

@[simp]
theorem coe_weakStarClosureSubmodule (Y : Submodule 𝕜 (Lp 𝕜 ∞ μ)) :
    (weakStarClosureSubmodule Y : Set (Lp 𝕜 ∞ μ)) = weakStarClosure (Y : Set (Lp 𝕜 ∞ μ)) := by
  ext f
  simp only [weakStarClosureSubmodule_def, Submodule.comap_coe, Submodule.topologicalClosure_coe,
    Submodule.map_coe, LinearEquiv.coe_coe, mem_preimage, toWeakStarLp_mem_closure_iff]

@[simp]
theorem mem_weakStarClosureSubmodule_iff {Y : Submodule 𝕜 (Lp 𝕜 ∞ μ)} {f : Lp 𝕜 ∞ μ} :
    f ∈ weakStarClosureSubmodule Y ↔ f ∈ weakStarClosure (Y : Set (Lp 𝕜 ∞ μ)) := by
  rw [← SetLike.mem_coe, coe_weakStarClosureSubmodule]

/-- Every submodule `Y ≤ Lp 𝕜 ∞ μ` is contained in `weakStarClosureSubmodule Y`. -/
theorem le_weakStarClosureSubmodule (Y : Submodule 𝕜 (Lp 𝕜 ∞ μ)) :
    Y ≤ weakStarClosureSubmodule Y := by
  rw [← SetLike.coe_subset_coe, coe_weakStarClosureSubmodule]
  exact subset_weakStarClosure (Y : Set (Lp 𝕜 ∞ μ))

/-- The norm-closure of a submodule `Y ≤ Lp 𝕜 ∞ μ` is contained in `weakStarClosureSubmodule Y`. -/
theorem topologicalClosure_le_weakStarClosureSubmodule (Y : Submodule 𝕜 (Lp 𝕜 ∞ μ)) :
    Y.topologicalClosure ≤ weakStarClosureSubmodule Y := by
  rw [← SetLike.coe_subset_coe, coe_weakStarClosureSubmodule, Submodule.topologicalClosure_coe]
  exact closure_subset_weakStarClosure (Y : Set (Lp 𝕜 ∞ μ))

/-- The underlying set of `weakStarClosureSubmodule Y` is weak*-closed. -/
theorem isWeakStarClosed_weakStarClosureSubmodule (Y : Submodule 𝕜 (Lp 𝕜 ∞ μ)) :
    IsWeakStarClosed (weakStarClosureSubmodule Y : Set (Lp 𝕜 ∞ μ)) := by
  rw [coe_weakStarClosureSubmodule]
  exact isWeakStarClosed_weakStarClosure (Y : Set (Lp 𝕜 ∞ μ))

/-- `weakStarClosureSubmodule Y` is the least weak*-closed submodule containing `Y`. -/
theorem weakStarClosureSubmodule_minimal {Y Z : Submodule 𝕜 (Lp 𝕜 ∞ μ)} (hYZ : Y ≤ Z)
    (hZ : IsWeakStarClosed (Z : Set (Lp 𝕜 ∞ μ))) :
    weakStarClosureSubmodule Y ≤ Z := by
  rw [← SetLike.coe_subset_coe, coe_weakStarClosureSubmodule]
  exact weakStarClosure_minimal hYZ hZ

/-- A weak*-closed submodule of `Lp 𝕜 ∞ μ` equals its own `weakStarClosureSubmodule`. -/
theorem IsWeakStarClosed.weakStarClosureSubmodule_eq {Y : Submodule 𝕜 (Lp 𝕜 ∞ μ)}
    (hY : IsWeakStarClosed (Y : Set (Lp 𝕜 ∞ μ))) :
    weakStarClosureSubmodule Y = Y :=
  SetLike.coe_injective (by rw [coe_weakStarClosureSubmodule, hY.weakStarClosure_eq])

/-- A submodule `Y ≤ Lp 𝕜 ∞ μ` equals `weakStarClosureSubmodule Y` if and only if it is
weak*-closed. -/
theorem weakStarClosureSubmodule_eq_self_iff {Y : Submodule 𝕜 (Lp 𝕜 ∞ μ)} :
    weakStarClosureSubmodule Y = Y ↔ IsWeakStarClosed (Y : Set (Lp 𝕜 ∞ μ)) := by
  rw [← SetLike.coe_set_eq, coe_weakStarClosureSubmodule,
    isWeakStarClosed_iff_weakStarClosure_eq_self]

/-- `weakStarClosureSubmodule` is monotone with respect to submodule inclusion. -/
theorem weakStarClosureSubmodule_mono {Y₁ Y₂ : Submodule 𝕜 (Lp 𝕜 ∞ μ)} (h : Y₁ ≤ Y₂) :
    weakStarClosureSubmodule Y₁ ≤ weakStarClosureSubmodule Y₂ := by
  rw [← SetLike.coe_subset_coe, coe_weakStarClosureSubmodule, coe_weakStarClosureSubmodule]
  exact weakStarClosure_mono h

@[simp]
theorem weakStarClosureSubmodule_idem (Y : Submodule 𝕜 (Lp 𝕜 ∞ μ)) :
    weakStarClosureSubmodule (weakStarClosureSubmodule Y) = weakStarClosureSubmodule Y :=
  (isWeakStarClosed_weakStarClosureSubmodule Y).weakStarClosureSubmodule_eq

@[simp]
theorem weakStarClosureSubmodule_top :
    weakStarClosureSubmodule (⊤ : Submodule 𝕜 (Lp 𝕜 ∞ μ)) = ⊤ := by
  apply SetLike.coe_injective
  simp

@[simp]
theorem weakStarClosureSubmodule_bot [SigmaFinite μ] :
    weakStarClosureSubmodule (⊥ : Submodule 𝕜 (Lp 𝕜 ∞ μ)) = ⊥ := by
  refine IsWeakStarClosed.weakStarClosureSubmodule_eq ?_
  rw [isWeakStarClosed_iff, Submodule.bot_coe, image_singleton]
  exact isClosed_singleton

/-- Weak* Hahn–Banach separation for subspaces of `Lp 𝕜 ∞ μ`: if `Y ≤ Lp 𝕜 ∞ μ` is a `𝕜`-linear
subspace and `g ∉ weakStarClosure Y`, then there exists `h : Lp 𝕜 1 μ` that annihilates `Y` under
integration and satisfies `∫ x, g x * h x ∂μ = 1`. -/
theorem exists_L1_annihilator_integral_eq_one (Y : Submodule 𝕜 (Lp 𝕜 ∞ μ)) {g : Lp 𝕜 ∞ μ}
    (hg : g ∉ weakStarClosure (Y : Set (Lp 𝕜 ∞ μ))) :
    ∃ h : Lp 𝕜 1 μ, (∀ f ∈ Y, ∫ x, f x * h x ∂μ = 0) ∧ ∫ x, g x * h x ∂μ = 1 := by
  let W : Submodule 𝕜 (WeakStarLp 𝕜 μ) :=
    (Y.map (toWeakStarLp 𝕜 μ).toLinearMap).topologicalClosure
  have hgW : toWeakStarLp 𝕜 μ g ∉ (W : Set (WeakStarLp 𝕜 μ)) := by
    simpa only [W, Submodule.topologicalClosure_coe, Submodule.map_coe, LinearEquiv.coe_coe,
      toWeakStarLp_mem_closure_iff] using hg
  obtain ⟨l, u, hW, hu⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜)
    (W.restrictScalars ℝ).convex (Y.map (toWeakStarLp 𝕜 μ).toLinearMap).isClosed_topologicalClosure
    hgW
  have hlW : ∀ w ∈ W, l w = 0 := by
    intro w hw
    by_contra hne
    have hlt := hW _ (W.smul_mem (((u + 1 : ℝ) : 𝕜) / l w) hw)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne, RCLike.ofReal_re] at hlt
    linarith
  have hu0 : 0 < u := by
    simpa only [map_zero] using hW 0 W.zero_mem
  have hlg : l (toWeakStarLp 𝕜 μ g) ≠ 0 := by
    intro hzero
    rw [hzero, map_zero] at hu
    exact (hu0.trans hu).false
  let Γ : StrongDual 𝕜 (WeakStarLp 𝕜 μ) := (l (toWeakStarLp 𝕜 μ g))⁻¹ • l
  obtain ⟨h, hh⟩ := exists_L1_rep_of_strongDual_weakStarLp Γ
  refine ⟨h, fun f hf ↦ ?_, ?_⟩
  · have hfW : toWeakStarLp 𝕜 μ f ∈ W :=
      Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem hf)
    rw [← hh f]
    simp [Γ, hlW _ hfW]
  · rw [← hh g]
    simp [Γ, inv_mul_cancel₀ hlg]

/-- A function `g : Lp 𝕜 ∞ μ` belongs to the weak*-closure of a `𝕜`-submodule `Y ≤ Lp 𝕜 ∞ μ` if
and only if every `h : Lp 𝕜 1 μ` whose integral pairing vanishes on `Y` also vanishes on `g`. -/
theorem mem_weakStarClosure_submodule_iff_forall_L1_integral_eq_zero
    (Y : Submodule 𝕜 (Lp 𝕜 ∞ μ)) {g : Lp 𝕜 ∞ μ} :
    g ∈ weakStarClosure (Y : Set (Lp 𝕜 ∞ μ)) ↔
      ∀ h : Lp 𝕜 1 μ, (∀ f ∈ Y, ∫ x, f x * h x ∂μ = 0) → ∫ x, g x * h x ∂μ = 0 := by
  refine ⟨fun hg h hh ↦ ?_, fun h ↦ ?_⟩
  · have hclosed : IsClosed
        {F : WeakStarLp 𝕜 μ | ∫ x, (toWeakStarLp 𝕜 μ).symm F x * h x ∂μ = 0} :=
      isClosed_eq (continuous_integral_weakStarLp h) continuous_const
    have hsub : toWeakStarLp 𝕜 μ '' (Y : Set (Lp 𝕜 ∞ μ)) ⊆
        {F : WeakStarLp 𝕜 μ | ∫ x, (toWeakStarLp 𝕜 μ).symm F x * h x ∂μ = 0} := by
      rintro _ ⟨f, hf, rfl⟩
      simpa only [mem_ofPred_eq, LinearEquiv.symm_apply_apply] using hh f hf
    have hg' := closure_minimal hsub hclosed (mem_weakStarClosure_iff.1 hg)
    simpa only [mem_ofPred_eq, LinearEquiv.symm_apply_apply] using hg'
  · by_contra hg
    obtain ⟨h₀, hh₀Y, hh₀g⟩ := exists_L1_annihilator_integral_eq_one Y hg
    exact one_ne_zero (hh₀g.symm.trans (h h₀ hh₀Y))

end WeakStarClosure

/-! ### Continuous inclusion `Lp 𝕜 ∞ μ →L[𝕜] Lp 𝕜 p μ` and weak* vs. `L^p` closures -/

section InftyToLp

variable {𝕜 : Type*} [RCLike 𝕜] {α : Type*} [MeasurableSpace α]

variable (𝕜) in
/-- On a finite measure space, the canonical continuous linear inclusion from `Lp 𝕜 ∞ μ` into
`Lp 𝕜 p μ` for `1 ≤ p ≤ ∞`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def inftyToLp (μ : Measure α) [IsFiniteMeasure μ] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : Lp 𝕜 ∞ μ →L[𝕜] Lp 𝕜 p μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).mono_exponent le_top).toLp f
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Lp.coeFn_add f g)
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Lp.coeFn_smul c f) }
    ((μ univ).toReal ^ p.toReal⁻¹)
    fun f ↦ by
      have hnorm : ‖(((Lp.memLp f).mono_exponent le_top).toLp f : Lp 𝕜 p μ)‖ =
          (eLpNorm f p μ).toReal := by
        rw [Lp.norm_def]
        exact congrArg ENNReal.toReal (eLpNorm_congr_ae (MemLp.coeFn_toLp _))
      have hbound : eLpNorm f p μ ≤ eLpNorm f ∞ μ * μ univ ^ p.toReal⁻¹ := by
        simpa [one_div] using
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := p) (q := ∞) le_top
            (Lp.aestronglyMeasurable f)
      have hfin : μ univ ^ p.toReal⁻¹ ≠ ∞ :=
        ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ univ)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hnorm, Lp.norm_def, mul_comm]
      calc
        (eLpNorm f p μ).toReal ≤ (eLpNorm f ∞ μ * μ univ ^ p.toReal⁻¹).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) hfin) hbound
        _ = (eLpNorm f ∞ μ).toReal * (μ univ).toReal ^ p.toReal⁻¹ := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_rpow]

/-- Unfolding equation for `inftyToLp 𝕜 μ p` at a function `f`. -/
theorem inftyToLp_def {μ : Measure α} [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp 𝕜 ∞ μ) :
    inftyToLp 𝕜 μ p f = ((Lp.memLp f).mono_exponent le_top).toLp f :=
  rfl

/-- Pointwise a.e. characterization of `inftyToLp 𝕜 μ p`. -/
theorem coeFn_inftyToLp {μ : Measure α} [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp 𝕜 ∞ μ) :
    (inftyToLp 𝕜 μ p f : α → 𝕜) =ᵐ[μ] (f : α → 𝕜) := by
  rw [inftyToLp_def]
  exact MemLp.coeFn_toLp _

/-- Norm bound for the inclusion `inftyToLp 𝕜 μ p`. -/
theorem norm_inftyToLp_le {μ : Measure α} [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp 𝕜 ∞ μ) :
    ‖inftyToLp 𝕜 μ p f‖ ≤ (μ univ).toReal ^ p.toReal⁻¹ * ‖f‖ :=
  (inftyToLp 𝕜 μ p).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ (by positivity) _) f

/-- The canonical inclusion `inftyToLp 𝕜 μ p : Lp 𝕜 ∞ μ →L[𝕜] Lp 𝕜 p μ` is injective. -/
theorem inftyToLp_injective {μ : Measure α} [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Function.Injective (inftyToLp 𝕜 μ p) := by
  intro f g h
  refine Lp.ext ((coeFn_inftyToLp (p := p) f).symm.trans ?_)
  rw [h]
  exact coeFn_inftyToLp (p := p) g

@[simp]
theorem inftyToLp_top {μ : Measure α} [IsFiniteMeasure μ] :
    inftyToLp 𝕜 μ ∞ = ContinuousLinearMap.id 𝕜 (Lp 𝕜 ∞ μ) := by
  ext1 f
  exact Lp.ext (coeFn_inftyToLp f)

@[simp]
theorem inftyToLp_toLp_continuousMap [TopologicalSpace α] [BorelSpace α] [CompactSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : C(α, 𝕜)) :
    inftyToLp 𝕜 μ p (ContinuousMap.toLp ∞ μ 𝕜 u) = ContinuousMap.toLp p μ 𝕜 u := by
  have h₁ : (ContinuousMap.toLp ∞ μ 𝕜 u : α → 𝕜) =ᵐ[μ] u := ContinuousMap.coeFn_toLp μ u
  have h₂ : (ContinuousMap.toLp p μ 𝕜 u : α → 𝕜) =ᵐ[μ] u := ContinuousMap.coeFn_toLp μ u
  exact Lp.ext ((coeFn_inftyToLp (p := p) _).trans (h₁.trans h₂.symm))

/-- Integrating `inftyToLp 𝕜 μ 1 f` against `h : Lp 𝕜 ∞ μ` agrees with integrating `f` against
`h`. -/
theorem integral_inftyToLp_one_mul {μ : Measure α} [IsFiniteMeasure μ]
    (f : Lp 𝕜 ∞ μ) (h : Lp 𝕜 ∞ μ) :
    ∫ x, inftyToLp 𝕜 μ 1 f x * h x ∂μ = ∫ x, f x * h x ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [coeFn_inftyToLp (p := 1) f] with x hx
  rw [hx]

/-- Integrating `inftyToLp 𝕜 μ 1 f` agrees with integrating `f`. -/
theorem integral_inftyToLp_one {μ : Measure α} [IsFiniteMeasure μ] (f : Lp 𝕜 ∞ μ) :
    ∫ x, inftyToLp 𝕜 μ 1 f x ∂μ = ∫ x, f x ∂μ :=
  integral_congr_ae (coeFn_inftyToLp (p := 1) f)

/-- On a finite measure space, for `1 ≤ p < ∞`, every continuous `𝕜`-linear functional on
`Lp 𝕜 p μ` restricts along `inftyToLp 𝕜 μ p` to integration against an `Lp 𝕜 1 μ` function. -/
theorem exists_L1_integral_eq_of_strongDual_Lp {μ : Measure α} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (Λ : StrongDual 𝕜 (Lp 𝕜 p μ)) :
    ∃ g₁ : Lp 𝕜 1 μ, ∀ F : Lp 𝕜 ∞ μ, Λ (inftyToLp 𝕜 μ p F) = ∫ x, F x * g₁ x ∂μ := by
  have hp1 : 1 ≤ p := Fact.out
  rcases hp1.eq_or_lt with rfl | hp_gt
  · obtain ⟨g, rfl⟩ := Lp.exists_toDual_eq Λ
    refine ⟨inftyToLp 𝕜 μ 1 g, fun F ↦ ?_⟩
    rw [Lp.toDual_apply]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_inftyToLp (p := 1) F, coeFn_inftyToLp (p := 1) g] with x hF hg
    rw [hF, hg, mul_comm]
  · let q : ℝ≥0∞ := ENNReal.conjExponent p
    have hqp : q.HolderConjugate p := (ENNReal.HolderConjugate.conjExponent hp1).symm
    have hq1 : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
    obtain ⟨g, rfl⟩ := Lp.toDual_surjective (𝕜 := 𝕜) (μ := μ) (p := q) (q := p) hp_gt hp Λ
    let g₁ : Lp 𝕜 1 μ := ((Lp.memLp g).mono_exponent hq1.out).toLp g
    refine ⟨g₁, fun F ↦ ?_⟩
    rw [Lp.toDual_apply]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_inftyToLp (p := p) F, MemLp.coeFn_toLp ((Lp.memLp g).mono_exponent
      hq1.out)] with x hF hg₁
    rw [hF, hg₁, mul_comm]

/-- On a finite measure space, for `1 ≤ p < ∞`, the weak*-topology on `Lp 𝕜 ∞ μ` is stronger than
the subspace topology inherited from `Lp 𝕜 p μ` equipped with its weak topology: the canonical
map `WeakStarLp 𝕜 μ → WeakSpace 𝕜 (Lp 𝕜 p μ)` is continuous. -/
theorem continuous_weakStarLp_to_weakSpace_Lp {μ : Measure α} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Continuous (fun f : WeakStarLp 𝕜 μ ↦
      toWeakSpace 𝕜 (Lp 𝕜 p μ) (inftyToLp 𝕜 μ p ((toWeakStarLp 𝕜 μ).symm f))) := by
  refine WeakBilin.continuous_of_continuous_eval (topDualPairing 𝕜 (Lp 𝕜 p μ)).flip fun Λ ↦ ?_
  obtain ⟨g₁, hg₁⟩ := exists_L1_integral_eq_of_strongDual_Lp hp Λ
  have hfun : (fun f : WeakStarLp 𝕜 μ ↦
      (topDualPairing 𝕜 (Lp 𝕜 p μ)).flip
        (toWeakSpace 𝕜 (Lp 𝕜 p μ) (inftyToLp 𝕜 μ p ((toWeakStarLp 𝕜 μ).symm f))) Λ) =
      fun f : WeakStarLp 𝕜 μ ↦ ∫ x, (toWeakStarLp 𝕜 μ).symm f x * g₁ x ∂μ := by
    ext f
    exact hg₁ ((toWeakStarLp 𝕜 μ).symm f)
  rw [hfun]
  exact continuous_integral_weakStarLp g₁

/-- On a finite measure space, for any real-convex subset `Y ⊆ Lp 𝕜 ∞ μ` and any `1 ≤ p < ∞`,
the weak*-closure of `Y` is contained in the preimage under `inftyToLp 𝕜 μ p` of the
`Lp 𝕜 p μ`-norm closure of `inftyToLp 𝕜 μ p '' Y` (`Ȳ* ⊆ Ȳ^p ∩ L^∞(μ)`). -/
theorem weakStarClosure_subset_preimage_closure_inftyToLp {μ : Measure α} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {Y : Set (Lp 𝕜 ∞ μ)} (hY : Convex ℝ Y) :
    weakStarClosure Y ⊆ inftyToLp 𝕜 μ p ⁻¹' closure (inftyToLp 𝕜 μ p '' Y) := by
  intro f hf
  let ι : WeakStarLp 𝕜 μ → WeakSpace 𝕜 (Lp 𝕜 p μ) :=
    fun w ↦ toWeakSpace 𝕜 (Lp 𝕜 p μ) (inftyToLp 𝕜 μ p ((toWeakStarLp 𝕜 μ).symm w))
  have hι : Continuous ι := continuous_weakStarLp_to_weakSpace_Lp hp
  have hf_img : ι (toWeakStarLp 𝕜 μ f) ∈ closure (ι '' (toWeakStarLp 𝕜 μ '' Y)) :=
    hι.continuousOn.image_closure
      (mem_image_of_mem ι (mem_weakStarClosure_iff.1 hf))
  have himg_eq : ι '' (toWeakStarLp 𝕜 μ '' Y) =
      toWeakSpace 𝕜 (Lp 𝕜 p μ) '' (inftyToLp 𝕜 μ p '' Y) := by
    ext z
    simp only [ι, mem_image, exists_exists_and_eq_and, LinearEquiv.symm_apply_apply]
  have hYp_conv : Convex ℝ (inftyToLp 𝕜 μ p '' Y) :=
    hY.linear_image ((inftyToLp 𝕜 μ p).restrictScalars ℝ).toLinearMap
  rw [himg_eq, ← hYp_conv.toWeakSpace_closure 𝕜] at hf_img
  have hf_app : ι (toWeakStarLp 𝕜 μ f) = toWeakSpace 𝕜 (Lp 𝕜 p μ) (inftyToLp 𝕜 μ p f) := by
    simp only [ι, LinearEquiv.symm_apply_apply]
  rw [hf_app] at hf_img
  exact (toWeakSpace 𝕜 (Lp 𝕜 p μ)).injective.mem_set_image.1 hf_img

/-- Submodule form of `weakStarClosure_subset_preimage_closure_inftyToLp`: on a finite measure
space, for `1 ≤ p < ∞` and any `𝕜`-submodule `Y ≤ Lp 𝕜 ∞ μ`, `weakStarClosureSubmodule Y` is
contained in the pullback along `inftyToLp 𝕜 μ p` of the `Lp 𝕜 p μ`-closure of `Y`. -/
theorem weakStarClosureSubmodule_le_comap_topologicalClosure {μ : Measure α} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (Y : Submodule 𝕜 (Lp 𝕜 ∞ μ)) :
    weakStarClosureSubmodule Y ≤
      (Y.map (inftyToLp 𝕜 μ p).toLinearMap).topologicalClosure.comap
        (inftyToLp 𝕜 μ p).toLinearMap := by
  rw [← SetLike.coe_subset_coe, coe_weakStarClosureSubmodule, Submodule.comap_coe,
    Submodule.topologicalClosure_coe, Submodule.map_coe, ContinuousLinearMap.coe_coe]
  exact weakStarClosure_subset_preimage_closure_inftyToLp hp (Y.restrictScalars ℝ).convex

end InftyToLp

end LpSpace

end Papers.arxiv_2206_01303
