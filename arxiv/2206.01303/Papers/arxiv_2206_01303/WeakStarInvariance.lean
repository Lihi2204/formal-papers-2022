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

public import Papers.arxiv_2206_01303.InvariantMeasure
public import Papers.arxiv_2206_01303.WeakStarClosure

import Papers.arxiv_2206_01303.HaarSmoothing
import TauCeti.MeasureTheory.Function.Holder

/-!
# Weak*-Homeomorphic Group Actions, Weak*-Invariant Closures, and the `L^2`–Weak* Bridge

This module formalizes the weak*-continuity and `G`-invariance results on `L^∞(μ)` together with
the `L^2(μ)`–weak* closure identification from Samuel A. Hokamp, *Spaces of Bounded Measurable
Functions Invariant Under a Group Action* (`arXiv:2206.01303v1`), Sections 3, 4, and 5:

1. **Weak*-homeomorphic group action on `L^∞(μ)`**: for any measure-preserving action of a group
   `G` on `(X, μ)`, each precomposition operator `L_α (f) = f ∘ φ_α` (`α : G`) is a topological
   `ℂ`-linear automorphism (`precompWeakStarCLE`) and weak*-homeomorphism
   (`precompWeakStarHomeomorph`) of `WeakStarLp ℂ μ`, corresponding on finite measure spaces to a
   continuous `ℂ`-linear automorphism of `WeakDual ℂ (Lp ℂ 1 μ)` (`precompWeakDualCLE`).
2. **Preservation of `G`-invariance under weak*-closure**: if `Y ⊆ Lp ℂ ∞ μ` is `G`-invariant, then
   its weak*-closure `weakStarClosure Y` (and, for submodules, `weakStarClosureSubmodule Y`) is
   `G`-invariant (`IsActionInvariantSet.weakStarClosure`,
   `IsActionInvariant.weakStarClosureSubmodule`).
3. **Weak*-continuity of the orbit map**: for a continuous action of a topological group `G` on a
   compact Hausdorff space `X` with a regular finite `G`-invariant Borel measure `μ`, the orbit map
   `α ↦ g ∘ φ_α` from `G` into `WeakStarLp ℂ μ` is continuous for every `g ∈ Lp ℂ ∞ μ`
   (`continuous_toWeakStarLp_precompSMul`).
4. **Identification of weak*-closure and `L^2(μ)`-closure slice (`Ȳ* = Ȳ^2 ∩ L^∞(μ)`)**: when a
   compact group `G` acts continuously and transitively on a compact Hausdorff space `X` equipped
   with a regular `G`-invariant Borel probability measure `μ`, any `g ∈ Lp ℂ ∞ μ` outside the
   weak*-closure of a `G`-invariant subspace `Y ≤ Lp ℂ ∞ μ` also lies outside the `L^2(μ)`-norm
   closure of `Y` (`notMem_closure_inftyToLp_two_of_notMem_weakStarClosure`). Combined with the
   convex weak-closure containment `Ȳ* ⊆ Ȳ^2 ∩ L^∞(μ)`, this yields the exact equality
   `Ȳ* = Ȳ^2 ∩ L^∞(μ)` (`weakStarClosure_eq_preimage_closure_inftyToLp_two`,
   `weakStarClosureSubmodule_eq_comap_topologicalClosure_two`).

## Main declarations

- `Papers.arxiv_2206_01303.LpSpace.continuous_precompWeakStar`,
  `Papers.arxiv_2206_01303.LpSpace.precompWeakStarCLE`,
  `Papers.arxiv_2206_01303.LpSpace.precompWeakStarHomeomorph`,
  `Papers.arxiv_2206_01303.LpSpace.precompWeakDualCLE`:
  weak*-continuity, continuous linear equivalence, and homeomorphism induced by `f ↦ f ∘ φ_α` on
  `WeakStarLp ℂ μ` and `WeakDual ℂ (Lp ℂ 1 μ)`.
- `Papers.arxiv_2206_01303.LpSpace.image_precompSMul_weakStarClosure`,
  `Papers.arxiv_2206_01303.LpSpace.IsActionInvariantSet.weakStarClosure`,
  `Papers.arxiv_2206_01303.LpSpace.IsActionInvariant.weakStarClosureSubmodule`: equivariance of
  `weakStarClosure` and `G`-invariance of weak*-closures of sets and subspaces in `Lp ℂ ∞ μ`.
- `Papers.arxiv_2206_01303.LpSpace.inftyToLp_precompSMul`,
  `Papers.arxiv_2206_01303.LpSpace.IsActionInvariantSet.image_inftyToLp`,
  `Papers.arxiv_2206_01303.LpSpace.IsActionInvariant.map_inftyToLp`,
  `Papers.arxiv_2206_01303.LpSpace.IsActionInvariant.comap_inftyToLp`,
  `Papers.arxiv_2206_01303.LpSpace.IsActionInvariant.of_map_continuousMap_toLp`: `G`-equivariance
  of `inftyToLp` and transport of `G`-invariance across `inftyToLp` and `ContinuousMap.toLp`.
- `Papers.arxiv_2206_01303.LpSpace.continuous_toWeakStarLp_precompSMul`,
  `Papers.arxiv_2206_01303.LpSpace.continuous_integral_precompSMul_infty_mul`: weak*-continuity of
  the orbit map `α ↦ toWeakStarLp ℂ μ (precompSMul ∞ μ α g)` and scalar continuity of its `L^1(μ)`
  pairings.
- `Papers.arxiv_2206_01303.LpSpace.notMem_closure_inftyToLp_two_of_notMem_weakStarClosure`
  (and `inftyToLp_two_notMem_topologicalClosure_of_notMem_weakStarClosureSubmodule`):
  separation of `g ∉ Ȳ*` from the `L^2(μ)`-closure of a `G`-invariant subspace `Y ≤ Lp ℂ ∞ μ` via
  Haar-convolution smoothing.
- `Papers.arxiv_2206_01303.LpSpace.weakStarClosure_eq_preimage_closure_inftyToLp_two`,
  `Papers.arxiv_2206_01303.LpSpace.weakStarClosureSubmodule_eq_comap_topologicalClosure_two`
  (and `IsActionInvariant.isWeakStarClosed_iff_eq_comap_topologicalClosure_two`,
  `weakStarClosureSubmodule_map_toLp_eq_comap_topologicalClosure_two`):
  exact equality `Ȳ* = Ȳ^2 ∩ L^∞(μ)` and weak*-closedness characterization for `G`-invariant
  subspaces.

## Source correspondence

- Theorem 3.3 `\label{weak* cont}` (`main.tex:299-309`):
  `LpSpace.continuous_precompWeakStar`, `LpSpace.precompWeakStarCLE`,
  `LpSpace.precompWeakStarHomeomorph`, `LpSpace.precompWeakDualCLE`.
- Corollary 3.4 `\label{Linf G-inv closure}` (`main.tex:311-313`):
  `LpSpace.image_precompSMul_weakStarClosure`,
  `LpSpace.IsActionInvariantSet.weakStarClosure`,
  `LpSpace.IsActionInvariant.weakStarClosureSubmodule`.
- Lemma 4.3 `\label{main lemma}` (`main.tex:356-358`, proof `main.tex:392-403`):
  `LpSpace.notMem_closure_inftyToLp_two_of_notMem_weakStarClosure`,
  `LpSpace.inftyToLp_two_notMem_topologicalClosure_of_notMem_weakStarClosureSubmodule`.
- Remark 4.4 `\label{main remark}` (`main.tex:360-362`):
  `LpSpace.weakStarClosure_eq_preimage_closure_inftyToLp_two`,
  `LpSpace.weakStarClosureSubmodule_eq_comap_topologicalClosure_two`,
  `LpSpace.IsActionInvariant.isWeakStarClosed_iff_eq_comap_topologicalClosure_two`,
  `LpSpace.mem_weakStarClosure_iff_inftyToLp_two_mem_closure`,
  `LpSpace.weakStarClosureSubmodule_map_toLp_eq_comap_topologicalClosure_two`.
- Lemma 5.1 `\label{cont map}` (`main.tex:382-390`):
  `LpSpace.continuous_toWeakStarLp_precompSMul`,
  `LpSpace.continuous_integral_precompSMul_infty_mul`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2206_01303

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Topology

namespace LpSpace

/-! ### Weak*-homeomorphic group action `L_α` on `L^∞(μ)` and `WeakDual` -/

section PrecompWeakStar

variable {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]

/-- For a measure-preserving action of `G` on `(X, μ)` and any `α : G`, precomposition
`f ↦ f ∘ (α • ·)` is continuous on `WeakStarLp ℂ μ`. -/
@[fun_prop]
theorem continuous_precompWeakStar {μ : Measure X} [SMulInvariantMeasure G X μ] (α : G) :
    Continuous (fun f : WeakStarLp ℂ μ ↦
      toWeakStarLp ℂ μ (precompSMul (𝕜 := ℂ) ∞ μ α ((toWeakStarLp ℂ μ).symm f))) := by
  refine continuous_toWeakStarLp_comp_iff.2 fun g ↦ ?_
  have hswitch : (fun f : WeakStarLp ℂ μ ↦
      ∫ x, precompSMul (𝕜 := ℂ) ∞ μ α ((toWeakStarLp ℂ μ).symm f) x * g x ∂μ) =
      fun f : WeakStarLp ℂ μ ↦
        ∫ x, (toWeakStarLp ℂ μ).symm f x * precompSMul (𝕜 := ℂ) 1 μ α⁻¹ g x ∂μ := by
    ext f
    exact integral_precompSMul_mul_eq (p := ∞) (q := 1) μ α ((toWeakStarLp ℂ μ).symm f) g
  rw [hswitch]
  exact continuous_integral_weakStarLp (precompSMul (𝕜 := ℂ) 1 μ α⁻¹ g)

/-- Precomposition `f ↦ f ∘ (α • ·)` as a continuous `ℂ`-linear equivalence on `WeakStarLp ℂ μ`
with inverse given by `α⁻¹`. -/
@[expose] noncomputable def precompWeakStarCLE (μ : Measure X) [SMulInvariantMeasure G X μ]
    (α : G) : WeakStarLp ℂ μ ≃L[ℂ] WeakStarLp ℂ μ where
  toFun f := toWeakStarLp ℂ μ (precompSMul (𝕜 := ℂ) ∞ μ α ((toWeakStarLp ℂ μ).symm f))
  invFun f := toWeakStarLp ℂ μ (precompSMul (𝕜 := ℂ) ∞ μ α⁻¹ ((toWeakStarLp ℂ μ).symm f))
  left_inv f := by simp
  right_inv f := by simp
  map_add' f₁ f₂ := by simp [map_add]
  map_smul' c f := by simp [map_smul]
  continuous_toFun := continuous_precompWeakStar α
  continuous_invFun := continuous_precompWeakStar α⁻¹

/-- Unfolding equation for `precompWeakStarCLE μ α` on `WeakStarLp ℂ μ`. -/
theorem precompWeakStarCLE_def (μ : Measure X) [SMulInvariantMeasure G X μ] (α : G)
    (f : WeakStarLp ℂ μ) :
    precompWeakStarCLE μ α f =
      toWeakStarLp ℂ μ (precompSMul (𝕜 := ℂ) ∞ μ α ((toWeakStarLp ℂ μ).symm f)) :=
  rfl

@[simp, grind =]
theorem precompWeakStarCLE_toWeakStarLp {μ : Measure X} [SMulInvariantMeasure G X μ]
    (α : G) (f : Lp ℂ ∞ μ) :
    precompWeakStarCLE μ α (toWeakStarLp ℂ μ f) =
      toWeakStarLp ℂ μ (precompSMul (𝕜 := ℂ) ∞ μ α f) := by
  rw [precompWeakStarCLE_def, LinearEquiv.symm_apply_apply]

@[simp]
theorem toWeakStarLp_symm_precompWeakStarCLE {μ : Measure X} [SMulInvariantMeasure G X μ]
    (α : G) (f : WeakStarLp ℂ μ) :
    (toWeakStarLp ℂ μ).symm (precompWeakStarCLE μ α f) =
      precompSMul (𝕜 := ℂ) ∞ μ α ((toWeakStarLp ℂ μ).symm f) := by
  rw [precompWeakStarCLE_def, LinearEquiv.symm_apply_apply]

@[simp]
theorem precompWeakStarCLE_symm (μ : Measure X) [SMulInvariantMeasure G X μ] (α : G) :
    (precompWeakStarCLE μ α).symm = precompWeakStarCLE μ α⁻¹ := by
  ext f
  rfl

@[simp]
theorem precompWeakStarCLE_one (μ : Measure X) [SMulInvariantMeasure G X μ] :
    precompWeakStarCLE μ (1 : G) = ContinuousLinearEquiv.refl ℂ (WeakStarLp ℂ μ) := by
  ext f
  simp [precompWeakStarCLE_def]

/-- Contravariant group composition law `precompWeakStarCLE μ (α * β) =
(precompWeakStarCLE μ α).trans (precompWeakStarCLE μ β)` matching `precompSMul_mul`. -/
theorem precompWeakStarCLE_mul (μ : Measure X) [SMulInvariantMeasure G X μ] (α β : G) :
    precompWeakStarCLE μ (α * β) =
      (precompWeakStarCLE μ α).trans (precompWeakStarCLE μ β) := by
  ext f
  simp [precompWeakStarCLE_def, precompSMul_mul]

/-- Pointwise contravariant composition law for `precompWeakStarCLE`. -/
theorem precompWeakStarCLE_mul_apply {μ : Measure X} [SMulInvariantMeasure G X μ]
    (α β : G) (f : WeakStarLp ℂ μ) :
    precompWeakStarCLE μ (α * β) f =
      precompWeakStarCLE μ β (precompWeakStarCLE μ α f) := by
  rw [precompWeakStarCLE_mul, ContinuousLinearEquiv.trans_apply]

/-- Precomposition `L_α (f) = f ∘ (α • ·)` as a homeomorphism of `L^∞(μ)` equipped with the
weak*-topology (`WeakStarLp ℂ μ`). -/
@[expose] noncomputable def precompWeakStarHomeomorph (μ : Measure X) [SMulInvariantMeasure G X μ]
    (α : G) : WeakStarLp ℂ μ ≃ₜ WeakStarLp ℂ μ :=
  (precompWeakStarCLE μ α).toHomeomorph

/-- Unfolding equation for `precompWeakStarHomeomorph`. -/
theorem precompWeakStarHomeomorph_def (μ : Measure X) [SMulInvariantMeasure G X μ] (α : G) :
    precompWeakStarHomeomorph μ α = (precompWeakStarCLE μ α).toHomeomorph :=
  rfl

@[simp, grind =]
theorem precompWeakStarHomeomorph_apply {μ : Measure X} [SMulInvariantMeasure G X μ]
    (α : G) (f : WeakStarLp ℂ μ) :
    precompWeakStarHomeomorph μ α f = precompWeakStarCLE μ α f :=
  rfl

@[simp]
theorem precompWeakStarHomeomorph_symm (μ : Measure X) [SMulInvariantMeasure G X μ] (α : G) :
    (precompWeakStarHomeomorph μ α).symm = precompWeakStarHomeomorph μ α⁻¹ := by
  ext f
  rfl

@[simp]
theorem precompWeakStarHomeomorph_one (μ : Measure X) [SMulInvariantMeasure G X μ] :
    precompWeakStarHomeomorph μ (1 : G) = Homeomorph.refl (WeakStarLp ℂ μ) := by
  ext f
  simp

/-- On a finite `G`-invariant measure space, the continuous `ℂ`-linear automorphism of
`WeakDual ℂ (Lp ℂ 1 μ)` obtained by conjugating `precompWeakStarCLE μ α` along the
Riesz–Radon–Nikodym isomorphism `weakStarLpEquivWeakDual ℂ μ`. -/
@[expose] noncomputable def precompWeakDualCLE (μ : Measure X) [IsFiniteMeasure μ]
    [SMulInvariantMeasure G X μ] (α : G) :
    WeakDual ℂ (Lp ℂ 1 μ) ≃L[ℂ] WeakDual ℂ (Lp ℂ 1 μ) :=
  (weakStarLpEquivWeakDual ℂ μ).symm.trans
    ((precompWeakStarCLE μ α).trans (weakStarLpEquivWeakDual ℂ μ))

/-- Unfolding equation for `precompWeakDualCLE`. -/
theorem precompWeakDualCLE_def (μ : Measure X) [IsFiniteMeasure μ]
    [SMulInvariantMeasure G X μ] (α : G) :
    precompWeakDualCLE μ α =
      (weakStarLpEquivWeakDual ℂ μ).symm.trans
        ((precompWeakStarCLE μ α).trans (weakStarLpEquivWeakDual ℂ μ)) :=
  rfl

@[simp]
theorem precompWeakDualCLE_weakStarLpEquivWeakDual {μ : Measure X} [IsFiniteMeasure μ]
    [SMulInvariantMeasure G X μ] (α : G) (f : WeakStarLp ℂ μ) :
    precompWeakDualCLE μ α (weakStarLpEquivWeakDual ℂ μ f) =
      weakStarLpEquivWeakDual ℂ μ (precompWeakStarCLE μ α f) := by
  simp [precompWeakDualCLE_def]

@[simp, grind =]
theorem precompWeakDualCLE_apply {μ : Measure X} [IsFiniteMeasure μ]
    [SMulInvariantMeasure G X μ] (α : G) (φ : WeakDual ℂ (Lp ℂ 1 μ)) (g : Lp ℂ 1 μ) :
    precompWeakDualCLE μ α φ g = φ (precompSMul (𝕜 := ℂ) 1 μ α⁻¹ g) := by
  obtain ⟨f, rfl⟩ := (weakStarLpEquivWeakDual ℂ μ).surjective φ
  obtain ⟨F, rfl⟩ := (toWeakStarLp ℂ μ).surjective f
  rw [precompWeakDualCLE_weakStarLpEquivWeakDual, precompWeakStarCLE_toWeakStarLp,
    weakStarLpEquivWeakDual_apply, weakStarLpEquivWeakDual_apply]
  exact integral_precompSMul_mul_eq (p := ∞) (q := 1) μ α F g

@[simp]
theorem precompWeakDualCLE_symm (μ : Measure X) [IsFiniteMeasure μ]
    [SMulInvariantMeasure G X μ] (α : G) :
    (precompWeakDualCLE μ α).symm = precompWeakDualCLE μ α⁻¹ := by
  ext φ
  simp [precompWeakDualCLE_def]

@[simp]
theorem precompWeakDualCLE_one (μ : Measure X) [IsFiniteMeasure μ]
    [SMulInvariantMeasure G X μ] :
    precompWeakDualCLE μ (1 : G) = ContinuousLinearEquiv.refl ℂ (WeakDual ℂ (Lp ℂ 1 μ)) := by
  ext φ
  simp [precompWeakDualCLE_def]

/-- Contravariant group composition law for `precompWeakDualCLE`. -/
theorem precompWeakDualCLE_mul (μ : Measure X) [IsFiniteMeasure μ]
    [SMulInvariantMeasure G X μ] (α β : G) :
    precompWeakDualCLE μ (α * β) =
      (precompWeakDualCLE μ α).trans (precompWeakDualCLE μ β) := by
  ext φ
  simp [precompWeakDualCLE_def, precompWeakStarCLE_mul]

end PrecompWeakStar

/-! ### Preservation of `G`-invariance under weak*-closures and `L^∞ → L^p` inclusions -/

section WeakStarInvariantClosure

variable {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]

/-- Precomposition `precompSMul ∞ μ α` commutes with `weakStarClosure` on `Lp ℂ ∞ μ`. -/
theorem image_precompSMul_weakStarClosure {μ : Measure X} [SMulInvariantMeasure G X μ]
    (α : G) (Y : Set (Lp ℂ ∞ μ)) :
    precompSMul (𝕜 := ℂ) ∞ μ α '' weakStarClosure Y =
      weakStarClosure (precompSMul (𝕜 := ℂ) ∞ μ α '' Y) := by
  refine Subset.antisymm (image_weakStarClosure_subset (continuous_precompWeakStar α) Y) ?_
  intro f hf
  have hinv := image_weakStarClosure_subset (continuous_precompWeakStar α⁻¹)
    (precompSMul (𝕜 := ℂ) ∞ μ α '' Y) ⟨f, hf, rfl⟩
  have himg : precompSMul (𝕜 := ℂ) ∞ μ α⁻¹ '' (precompSMul (𝕜 := ℂ) ∞ μ α '' Y) = Y := by
    rw [image_image]
    simp
  rw [himg] at hinv
  exact ⟨precompSMul (𝕜 := ℂ) ∞ μ α⁻¹ f, hinv, precompSMul_precompSMul_inv ∞ μ α f⟩

/-- If a subset `Y ⊆ Lp ℂ ∞ μ` is `G`-invariant, then its weak*-closure `weakStarClosure Y` is
`G`-invariant. -/
theorem IsActionInvariantSet.weakStarClosure {μ : Measure X} [SMulInvariantMeasure G X μ]
    {Y : Set (Lp ℂ ∞ μ)} (hY : IsActionInvariantSet G Y) :
    IsActionInvariantSet G (weakStarClosure Y) := by
  intro f hf α
  have himg : precompSMul (𝕜 := ℂ) ∞ μ α '' Y ⊆ Y := by
    rintro _ ⟨y, hy, rfl⟩
    exact hY hy α
  exact weakStarClosure_mono himg
    (image_weakStarClosure_subset (continuous_precompWeakStar α) Y ⟨f, hf, rfl⟩)

/-- If a `ℂ`-linear subspace `Y ≤ Lp ℂ ∞ μ` is `G`-invariant, then its weak*-closure
`weakStarClosureSubmodule Y` is `G`-invariant. -/
theorem IsActionInvariant.weakStarClosureSubmodule {μ : Measure X} [SMulInvariantMeasure G X μ]
    {Y : Submodule ℂ (Lp ℂ ∞ μ)} (hY : IsActionInvariant G Y) :
    IsActionInvariant G (weakStarClosureSubmodule Y) := by
  intro f hf α
  rw [mem_weakStarClosureSubmodule_iff] at hf ⊢
  exact IsActionInvariantSet.weakStarClosure hY hf α

/-- On a finite `G`-invariant measure space, the canonical inclusion `inftyToLp 𝕜 μ p` commutes
with `precompSMul` for every `1 ≤ p ≤ ∞`. -/
theorem inftyToLp_precompSMul {𝕜 : Type*} [RCLike 𝕜] {μ : Measure X} [IsFiniteMeasure μ]
    [SMulInvariantMeasure G X μ] (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : G) (f : Lp 𝕜 ∞ μ) :
    inftyToLp 𝕜 μ p (precompSMul (𝕜 := 𝕜) ∞ μ α f) =
      precompSMul (𝕜 := 𝕜) p μ α (inftyToLp 𝕜 μ p f) := by
  apply Lp.ext
  filter_upwards [coeFn_inftyToLp (p := p) (precompSMul (𝕜 := 𝕜) ∞ μ α f),
    coeFn_precompSMul (𝕜 := 𝕜) ∞ μ α f,
    coeFn_precompSMul (𝕜 := 𝕜) p μ α (inftyToLp 𝕜 μ p f),
    (measurePreserving_smul α μ).quasiMeasurePreserving.ae_eq_comp
      (coeFn_inftyToLp (p := p) f)] with x h1 h2 h3 h4
  rw [h1, h2, h3]
  exact h4.symm

/-- Mapping a `G`-invariant subset `Y ⊆ Lp ℂ ∞ μ` along `inftyToLp ℂ μ p` yields a `G`-invariant
subset of `Lp ℂ p μ`. -/
theorem IsActionInvariantSet.image_inftyToLp {μ : Measure X} [IsFiniteMeasure μ]
    [SMulInvariantMeasure G X μ] (p : ℝ≥0∞) [Fact (1 ≤ p)] {Y : Set (Lp ℂ ∞ μ)}
    (hY : IsActionInvariantSet G Y) :
    IsActionInvariantSet G (inftyToLp ℂ μ p '' Y) := by
  rintro _ ⟨f, hf, rfl⟩ α
  exact ⟨precompSMul (𝕜 := ℂ) ∞ μ α f, hY hf α, inftyToLp_precompSMul p α f⟩

/-- Mapping a `G`-invariant subspace `Y ≤ Lp ℂ ∞ μ` along `inftyToLp ℂ μ p` yields a `G`-invariant
subspace of `Lp ℂ p μ`. -/
theorem IsActionInvariant.map_inftyToLp {μ : Measure X} [IsFiniteMeasure μ]
    [SMulInvariantMeasure G X μ] (p : ℝ≥0∞) [Fact (1 ≤ p)] {Y : Submodule ℂ (Lp ℂ ∞ μ)}
    (hY : IsActionInvariant G Y) :
    IsActionInvariant G (Y.map (inftyToLp ℂ μ p).toLinearMap) := by
  rintro _ ⟨f, hf, rfl⟩ α
  exact ⟨precompSMul (𝕜 := ℂ) ∞ μ α f, hY hf α, inftyToLp_precompSMul p α f⟩

/-- Pulling back a `G`-invariant subspace `Z ≤ Lp ℂ p μ` along `inftyToLp ℂ μ p` yields a
`G`-invariant subspace of `Lp ℂ ∞ μ`. -/
theorem IsActionInvariant.comap_inftyToLp {μ : Measure X} [IsFiniteMeasure μ]
    [SMulInvariantMeasure G X μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] {Z : Submodule ℂ (Lp ℂ p μ)}
    (hZ : IsActionInvariant G Z) :
    IsActionInvariant G (Z.comap (inftyToLp ℂ μ p).toLinearMap) := by
  intro f hf α
  rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, inftyToLp_precompSMul]
  exact hZ hf α

end WeakStarInvariantClosure

/-- Mapping a `G`-invariant subspace `S ≤ C(X, ℂ)` into `Lp ℂ p μ` (`1 ≤ p ≤ ∞`) via
`ContinuousMap.toLp p μ ℂ` produces a `G`-invariant subspace of `Lp ℂ p μ`. -/
theorem IsActionInvariant.of_map_continuousMap_toLp {G X : Type*} [Group G]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : Measure X) [IsFiniteMeasure μ] [SMulInvariantMeasure G X μ]
    {S : Submodule ℂ C(X, ℂ)} (hS : ContinuousFn.IsActionInvariant G S) :
    IsActionInvariant G (S.map (ContinuousMap.toLp p μ ℂ).toLinearMap) := by
  rintro _ ⟨u, hu, rfl⟩ α
  exact ⟨ContinuousFn.precompSMul (𝕜 := ℂ) α u, hS hu α, toLp_precompSMul (𝕜 := ℂ) p μ α u⟩

/-! ### Weak*-continuity of the orbit map `α ↦ g ∘ φ_α` -/

section OrbitWeakStarContinuity

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X]

/-- For a continuous action of a topological group `G` on a compact Hausdorff space `X` equipped
with a regular finite `G`-invariant Borel measure `μ`, the scalar pairing
`α ↦ ∫ x, (precompSMul ∞ μ α g) x * h x ∂μ` is continuous on `G` for all `g ∈ Lp ℂ ∞ μ` and
`h ∈ Lp ℂ 1 μ`. -/
theorem continuous_integral_precompSMul_infty_mul
    (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] [SMulInvariantMeasure G X μ]
    (g : Lp ℂ ∞ μ) (h : Lp ℂ 1 μ) :
    Continuous (fun α : G ↦ ∫ x, precompSMul (𝕜 := ℂ) ∞ μ α g x * h x ∂μ) := by
  have hswitch : (fun α : G ↦ ∫ x, precompSMul (𝕜 := ℂ) ∞ μ α g x * h x ∂μ) =
      fun α : G ↦ ((ContinuousLinearMap.mul ℂ ℂ).lpPairing μ ∞ 1 g)
        (precompSMul (𝕜 := ℂ) 1 μ α⁻¹ h) := by
    ext α
    rw [ContinuousLinearMap.lpPairing_mul_eq_integral]
    exact integral_precompSMul_mul_eq (p := ∞) (q := 1) μ α g h
  rw [hswitch]
  exact ((ContinuousLinearMap.mul ℂ ℂ).lpPairing μ ∞ 1 g).continuous.comp
    ((continuous_precompSMul ENNReal.one_ne_top μ h).comp continuous_inv)

/-- For a continuous action of a topological group `G` on a compact Hausdorff space `X` equipped
with a regular finite `G`-invariant Borel measure `μ`, the orbit map
`α ↦ toWeakStarLp ℂ μ (precompSMul ∞ μ α g)` from `G` into `WeakStarLp ℂ μ` is continuous for every
`g ∈ Lp ℂ ∞ μ`. -/
theorem continuous_toWeakStarLp_precompSMul
    (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] [SMulInvariantMeasure G X μ]
    (g : Lp ℂ ∞ μ) :
    Continuous (fun α : G ↦ toWeakStarLp ℂ μ (precompSMul (𝕜 := ℂ) ∞ μ α g)) :=
  continuous_toWeakStarLp_comp_iff.2 (continuous_integral_precompSMul_infty_mul μ g)

end OrbitWeakStarContinuity

/-! ### `L^2(μ)`–weak* separation and closure identification `Ȳ* = Ȳ^2 ∩ L^∞(μ)` -/

section L2WeakStarBridgeHelpers

private theorem inner_toLp_two_star_eq_integral {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (u : C(X, ℂ)) (w : Lp ℂ 2 μ) :
    ⟪ContinuousMap.toLp 2 μ ℂ (star u), w⟫_ℂ = ∫ x, w x * u x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (star u)] with x hx
  rw [hx]
  simp [RCLike.inner_apply]

private theorem integrable_bump_mul_integral_precompSMul {G X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] [SMulInvariantMeasure G X μ]
    (ψ : C(G, ℝ)) (F : Lp ℂ ∞ μ) (h : Lp ℂ 1 μ) :
    Integrable
      (fun α : G ↦ (ψ α : ℂ) * ∫ x, precompSMul (𝕜 := ℂ) ∞ μ α F x * h x ∂μ)
      (TauCeti.haarProb G) :=
  ((Complex.continuous_ofReal.comp ψ.continuous).mul
    (continuous_integral_precompSMul_infty_mul μ F h)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem integral_haarConvSmoothL2_inftyToLp_mul {G X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
    [MulAction.IsPretransitive G X]
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular] [SMulInvariantMeasure G X μ]
    (ψ : C(G, ℝ)) (F : Lp ℂ ∞ μ) (h : Lp ℂ 1 μ) :
    ∫ x, ContinuousFn.haarConvSmoothL2 μ ψ (inftyToLp ℂ μ 2 F) x * h x ∂μ =
      ∫ α : G, (ψ α : ℂ) * (∫ x, precompSMul (𝕜 := ℂ) ∞ μ α F x * h x ∂μ)
        ∂TauCeti.haarProb G := by
  let F₂ : Lp ℂ 2 μ := inftyToLp ℂ μ 2 F
  let S : C(X, ℂ) := ContinuousFn.haarConvSmoothL2 μ ψ F₂
  let B : Lp ℂ ∞ μ →L[ℂ] Lp ℂ 1 μ →L[ℂ] ℂ := (ContinuousLinearMap.mul ℂ ℂ).lpPairing μ ∞ 1
  let L₁ : Lp ℂ 1 μ →L[ℂ] ℂ := B (ContinuousMap.toLp ∞ μ ℂ S)
  have hL₁_apply : ∀ v : Lp ℂ 1 μ, L₁ v = ∫ x, S x * v x ∂μ := fun v ↦ by
    change B (ContinuousMap.toLp ∞ μ ℂ S) v = ∫ x, S x * v x ∂μ
    rw [ContinuousLinearMap.lpPairing_mul_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μ S] with x hx
    rw [hx]
  let L₂ : Lp ℂ 1 μ →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun v ↦
        ∫ α : G, (ψ α : ℂ) * (∫ x, precompSMul (𝕜 := ℂ) ∞ μ α F x * v x ∂μ) ∂TauCeti.haarProb G
      map_add' := fun v₁ v₂ ↦ by
        rw [← integral_add (integrable_bump_mul_integral_precompSMul μ ψ F v₁)
          (integrable_bump_mul_integral_precompSMul μ ψ F v₂)]
        refine integral_congr_ae (Eventually.of_forall fun α ↦ ?_)
        dsimp only
        rw [← ContinuousLinearMap.lpPairing_mul_eq_integral (𝕜 := ℂ),
          ← ContinuousLinearMap.lpPairing_mul_eq_integral (𝕜 := ℂ),
          ← ContinuousLinearMap.lpPairing_mul_eq_integral (𝕜 := ℂ), map_add, mul_add]
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply]
        rw [← integral_smul]
        refine integral_congr_ae (Eventually.of_forall fun α ↦ ?_)
        dsimp only
        rw [← ContinuousLinearMap.lpPairing_mul_eq_integral (𝕜 := ℂ),
          ← ContinuousLinearMap.lpPairing_mul_eq_integral (𝕜 := ℂ), map_smul, smul_eq_mul,
          smul_eq_mul, mul_left_comm] }
    (‖ψ‖ * (‖B‖ * ‖F‖))
    fun v ↦ by
      calc
        ‖∫ α : G, (ψ α : ℂ) * (∫ x, precompSMul (𝕜 := ℂ) ∞ μ α F x * v x ∂μ)
            ∂TauCeti.haarProb G‖
            ≤ ∫ α : G, ‖(ψ α : ℂ) * (∫ x, precompSMul (𝕜 := ℂ) ∞ μ α F x * v x ∂μ)‖
                ∂TauCeti.haarProb G :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ _ : G, ‖ψ‖ * (‖B‖ * ‖F‖) * ‖v‖ ∂TauCeti.haarProb G := by
          refine integral_mono (integrable_bump_mul_integral_precompSMul μ ψ F v).norm
            (integrable_const _) fun α ↦ ?_
          rw [norm_mul, Complex.norm_real,
            ← ContinuousLinearMap.lpPairing_mul_eq_integral (𝕜 := ℂ), mul_assoc]
          refine mul_le_mul (ContinuousMap.norm_coe_le_norm ψ α) ?_ (norm_nonneg _)
            (norm_nonneg _)
          calc
            ‖B (precompSMul (𝕜 := ℂ) ∞ μ α F) v‖
                ≤ ‖B (precompSMul (𝕜 := ℂ) ∞ μ α F)‖ * ‖v‖ :=
              (B (precompSMul (𝕜 := ℂ) ∞ μ α F)).le_opNorm v
            _ ≤ ‖B‖ * ‖precompSMul (𝕜 := ℂ) ∞ μ α F‖ * ‖v‖ :=
              mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg v)
            _ = (‖B‖ * ‖F‖) * ‖v‖ := by rw [norm_precompSMul]
        _ = ‖ψ‖ * (‖B‖ * ‖F‖) * ‖v‖ := by simp
  suffices hEq : L₁ h = L₂ h by
    rw [← hL₁_apply h]
    exact hEq
  have hdense : DenseRange (ContinuousMap.toLp 1 μ ℂ) :=
    ContinuousMap.toLp_denseRange ℂ μ ℂ ENNReal.one_ne_top
  refine hdense.induction ?_ (isClosed_eq L₁.continuous L₂.continuous) h
  rintro _ ⟨u, rfl⟩
  rw [hL₁_apply]
  have hlhs : ∫ x, S x * (ContinuousMap.toLp 1 μ ℂ u) x ∂μ =
      ⟪ContinuousMap.toLp 2 μ ℂ (star u), ContinuousMap.toLp 2 μ ℂ S⟫_ℂ := by
    rw [inner_toLp_two_star_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) μ u,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ S] with x hu hS
    rw [hu, hS]
  have hint_boch : Integrable (fun α : G ↦ (ψ α : ℂ) • precompSMul (𝕜 := ℂ) 2 μ α F₂)
      (TauCeti.haarProb G) :=
    ((Complex.continuous_ofReal.comp ψ.continuous).smul
      (continuous_precompSMul (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ F₂)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hlhs, ContinuousFn.toLp_two_haarConvSmoothL2 μ ψ F₂,
    ← innerSL_apply_apply ℂ,
    ← (innerSL ℂ (ContinuousMap.toLp 2 μ ℂ (star u))).integral_comp_comm hint_boch]
  change ∫ α : G, ⟪ContinuousMap.toLp 2 μ ℂ (star u),
      (ψ α : ℂ) • precompSMul (𝕜 := ℂ) 2 μ α F₂⟫_ℂ ∂TauCeti.haarProb G =
    ∫ α : G, (ψ α : ℂ) *
      (∫ x, precompSMul (𝕜 := ℂ) ∞ μ α F x * (ContinuousMap.toLp 1 μ ℂ u) x ∂μ)
      ∂TauCeti.haarProb G
  refine integral_congr_ae (Eventually.of_forall fun α ↦ ?_)
  dsimp only
  rw [inner_smul_right, inner_toLp_two_star_eq_integral]
  congr 1
  have hF₂_eq : precompSMul (𝕜 := ℂ) 2 μ α F₂ =
      inftyToLp ℂ μ 2 (precompSMul (𝕜 := ℂ) ∞ μ α F) :=
    (inftyToLp_precompSMul 2 α F).symm
  rw [hF₂_eq]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_inftyToLp (p := 2) (precompSMul (𝕜 := ℂ) ∞ μ α F),
    ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) μ u] with x hF hu
  rw [hF, hu]

end L2WeakStarBridgeHelpers

section L2WeakStarBridge

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X] [MulAction.IsPretransitive G X]
  {μ : Measure X} [IsProbabilityMeasure μ] [μ.Regular] [SMulInvariantMeasure G X μ]

/-- Let `G` be a compact topological group acting continuously and transitively on a compact
Hausdorff space `X` with a regular `G`-invariant Borel probability measure `μ`. If
`Y ≤ Lp ℂ ∞ μ` is a `G`-invariant subspace and `g ∈ Lp ℂ ∞ μ` does not belong to
`weakStarClosure Y`, then `inftyToLp ℂ μ 2 g` does not belong to the `L^2(μ)`-norm closure of
`inftyToLp ℂ μ 2 '' Y`. -/
theorem notMem_closure_inftyToLp_two_of_notMem_weakStarClosure
    {Y : Submodule ℂ (Lp ℂ ∞ μ)} (hY : IsActionInvariant G Y)
    {g : Lp ℂ ∞ μ} (hg : g ∉ weakStarClosure (Y : Set (Lp ℂ ∞ μ))) :
    inftyToLp ℂ μ 2 g ∉ closure (inftyToLp ℂ μ 2 '' (Y : Set (Lp ℂ ∞ μ))) := by
  obtain ⟨h, hhY, hhg⟩ := exists_L1_annihilator_integral_eq_one Y hg
  let φ : G → ℝ := fun α ↦ (∫ x, precompSMul (𝕜 := ℂ) ∞ μ α g x * h x ∂μ).re
  have hφ_cont : Continuous φ :=
    Complex.continuous_re.comp (continuous_integral_precompSMul_infty_mul μ g h)
  have hN : {α : G | (1 / 2 : ℝ) < φ α} ∈ 𝓝 (1 : G) :=
    (isOpen_lt continuous_const hφ_cont).mem_nhds (by
      change (1 / 2 : ℝ) < (∫ x, precompSMul (𝕜 := ℂ) ∞ μ (1 : G) g x * h x ∂μ).re
      rw [precompSMul_one, hhg]
      norm_num)
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  obtain ⟨ψ, hψ_nonneg, hψ_supp, hψ_int⟩ := exists_continuous_bump_nhds_one hN
  let Λ₁ : StrongDual ℂ (Lp ℂ 2 μ) :=
    (((ContinuousLinearMap.mul ℂ ℂ).lpPairing μ ∞ 1).flip h).comp
      ((ContinuousMap.toLp ∞ μ ℂ).comp (ContinuousFn.haarConvSmoothL2 μ ψ))
  have hΛ₁_apply : ∀ w : Lp ℂ 2 μ,
      Λ₁ w = ∫ x, ContinuousFn.haarConvSmoothL2 μ ψ w x * h x ∂μ := fun w ↦ by
    change ((ContinuousLinearMap.mul ℂ ℂ).lpPairing μ ∞ 1
      (ContinuousMap.toLp ∞ μ ℂ (ContinuousFn.haarConvSmoothL2 μ ψ w))) h = _
    rw [ContinuousLinearMap.lpPairing_mul_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μ
      (ContinuousFn.haarConvSmoothL2 μ ψ w)] with x hx
    rw [hx]
  have hΛ₁_zero : closure (inftyToLp ℂ μ 2 '' (Y : Set (Lp ℂ ∞ μ))) ⊆
      {w : Lp ℂ 2 μ | Λ₁ w = 0} := by
    refine closure_minimal ?_ (isClosed_eq Λ₁.continuous continuous_const)
    rintro _ ⟨f, hf, rfl⟩
    change Λ₁ (inftyToLp ℂ μ 2 f) = 0
    rw [hΛ₁_apply, integral_haarConvSmoothL2_inftyToLp_mul μ ψ f h]
    have hzero : ∀ α : G,
        (ψ α : ℂ) * (∫ x, precompSMul (𝕜 := ℂ) ∞ μ α f x * h x ∂μ) = 0 := fun α ↦ by
      rw [hhY _ (hY hf α), mul_zero]
    simp_rw [hzero]
    exact integral_zero _ _
  have hΛ₁_g : (1 / 2 : ℝ) ≤ (Λ₁ (inftyToLp ℂ μ 2 g)).re := by
    rw [hΛ₁_apply, integral_haarConvSmoothL2_inftyToLp_mul μ ψ g h]
    have hre : (∫ α : G, (ψ α : ℂ) * (∫ x, precompSMul (𝕜 := ℂ) ∞ μ α g x * h x ∂μ)
        ∂TauCeti.haarProb G).re = ∫ α : G, ψ α * φ α ∂TauCeti.haarProb G := by
      have hcomm := (Complex.reCLM.integral_comp_comm
        (integrable_bump_mul_integral_precompSMul μ ψ g h)).symm
      exact hcomm.trans (integral_congr_ae (Eventually.of_forall fun α ↦ by simp [φ]))
    rw [hre]
    have hle : ∀ α : G, ψ α * (1 / 2 : ℝ) ≤ ψ α * φ α := fun α ↦ by
      by_cases hα : α ∈ {β : G | (1 / 2 : ℝ) < φ β}
      · exact mul_le_mul_of_nonneg_left (le_of_lt hα) (hψ_nonneg α)
      · rw [hψ_supp α hα, zero_mul, zero_mul]
    calc
      (1 / 2 : ℝ) = ∫ α : G, ψ α * (1 / 2 : ℝ) ∂TauCeti.haarProb G := by
        rw [integral_mul_const, hψ_int, one_mul]
      _ ≤ ∫ α : G, ψ α * φ α ∂TauCeti.haarProb G :=
        integral_mono
          ((ψ.continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).mul_const _)
          ((ψ.continuous.mul hφ_cont).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          hle
  intro hg_mem
  have h0 : Λ₁ (inftyToLp ℂ μ 2 g) = 0 := hΛ₁_zero hg_mem
  rw [h0, Complex.zero_re] at hΛ₁_g
  linarith

/-- Submodule form of `notMem_closure_inftyToLp_two_of_notMem_weakStarClosure`: if `Y ≤ Lp ℂ ∞ μ`
is `G`-invariant and `g ∉ weakStarClosureSubmodule Y`, then `inftyToLp ℂ μ 2 g` does not belong to
`(Y.map (inftyToLp ℂ μ 2).toLinearMap).topologicalClosure`. -/
theorem inftyToLp_two_notMem_topologicalClosure_of_notMem_weakStarClosureSubmodule
    {Y : Submodule ℂ (Lp ℂ ∞ μ)} (hY : IsActionInvariant G Y)
    {g : Lp ℂ ∞ μ} (hg : g ∉ weakStarClosureSubmodule Y) :
    inftyToLp ℂ μ 2 g ∉ (Y.map (inftyToLp ℂ μ 2).toLinearMap).topologicalClosure := by
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Submodule.map_coe,
    ContinuousLinearMap.coe_coe]
  rw [mem_weakStarClosureSubmodule_iff] at hg
  exact notMem_closure_inftyToLp_two_of_notMem_weakStarClosure hY hg

/-- For any `G`-invariant subspace `Y ≤ Lp ℂ ∞ μ`, the weak*-closure of `Y` coincides with the
preimage under `inftyToLp ℂ μ 2` of the `L^2(μ)`-norm closure of `inftyToLp ℂ μ 2 '' Y`
(`Ȳ* = Ȳ^2 ∩ L^∞(μ)`). -/
theorem weakStarClosure_eq_preimage_closure_inftyToLp_two
    {Y : Submodule ℂ (Lp ℂ ∞ μ)} (hY : IsActionInvariant G Y) :
    weakStarClosure (Y : Set (Lp ℂ ∞ μ)) =
      inftyToLp ℂ μ 2 ⁻¹' closure (inftyToLp ℂ μ 2 '' (Y : Set (Lp ℂ ∞ μ))) := by
  refine Subset.antisymm
    (weakStarClosure_subset_preimage_closure_inftyToLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (Y.restrictScalars ℝ).convex)
    fun g hg ↦ ?_
  by_contra hg_not
  exact notMem_closure_inftyToLp_two_of_notMem_weakStarClosure hY hg_not hg

/-- Pointwise membership equivalence `g ∈ weakStarClosure Y ↔ inftyToLp ℂ μ 2 g ∈ closure (...)`
for a `G`-invariant subspace `Y ≤ Lp ℂ ∞ μ`. -/
theorem mem_weakStarClosure_iff_inftyToLp_two_mem_closure
    {Y : Submodule ℂ (Lp ℂ ∞ μ)} (hY : IsActionInvariant G Y) {g : Lp ℂ ∞ μ} :
    g ∈ weakStarClosure (Y : Set (Lp ℂ ∞ μ)) ↔
      inftyToLp ℂ μ 2 g ∈ closure (inftyToLp ℂ μ 2 '' (Y : Set (Lp ℂ ∞ μ))) := by
  rw [weakStarClosure_eq_preimage_closure_inftyToLp_two hY, mem_preimage]

/-- Submodule form of `weakStarClosure_eq_preimage_closure_inftyToLp_two`: for any `G`-invariant
subspace `Y ≤ Lp ℂ ∞ μ`, `weakStarClosureSubmodule Y` equals the pullback along `inftyToLp ℂ μ 2`
of the `L^2(μ)`-topological closure of `Y.map (inftyToLp ℂ μ 2)`. -/
theorem weakStarClosureSubmodule_eq_comap_topologicalClosure_two
    {Y : Submodule ℂ (Lp ℂ ∞ μ)} (hY : IsActionInvariant G Y) :
    weakStarClosureSubmodule Y =
      ((Y.map (inftyToLp ℂ μ 2).toLinearMap).topologicalClosure).comap
        (inftyToLp ℂ μ 2).toLinearMap := by
  apply SetLike.coe_injective
  rw [coe_weakStarClosureSubmodule, Submodule.comap_coe, Submodule.topologicalClosure_coe,
    Submodule.map_coe, ContinuousLinearMap.coe_coe]
  exact weakStarClosure_eq_preimage_closure_inftyToLp_two hY

/-- A `G`-invariant subspace `Y ≤ Lp ℂ ∞ μ` is weak*-closed if and only if it equals the pullback
along `inftyToLp ℂ μ 2` of its `L^2(μ)`-topological closure. -/
theorem IsActionInvariant.isWeakStarClosed_iff_eq_comap_topologicalClosure_two
    {Y : Submodule ℂ (Lp ℂ ∞ μ)} (hY : IsActionInvariant G Y) :
    IsWeakStarClosed (Y : Set (Lp ℂ ∞ μ)) ↔
      Y = ((Y.map (inftyToLp ℂ μ 2).toLinearMap).topologicalClosure).comap
        (inftyToLp ℂ μ 2).toLinearMap := by
  rw [← weakStarClosureSubmodule_eq_self_iff,
    weakStarClosureSubmodule_eq_comap_topologicalClosure_two hY, eq_comm]

variable (μ) in
/-- For any `G`-invariant subspace `S ≤ C(X, ℂ)`, the weak*-closure in `Lp ℂ ∞ μ` of
`S.map (ContinuousMap.toLp ∞ μ ℂ)` equals the pullback along `inftyToLp ℂ μ 2` of the
`L^2(μ)`-topological closure of `S.map (ContinuousMap.toLp 2 μ ℂ)`. -/
theorem weakStarClosureSubmodule_map_toLp_eq_comap_topologicalClosure_two
    {S : Submodule ℂ C(X, ℂ)} (hS : ContinuousFn.IsActionInvariant G S) :
    weakStarClosureSubmodule (S.map (ContinuousMap.toLp ∞ μ ℂ).toLinearMap) =
      ((S.map (ContinuousMap.toLp 2 μ ℂ).toLinearMap).topologicalClosure).comap
        (inftyToLp ℂ μ 2).toLinearMap := by
  have hinv : IsActionInvariant G (S.map (ContinuousMap.toLp ∞ μ ℂ).toLinearMap) :=
    IsActionInvariant.of_map_continuousMap_toLp ∞ μ hS
  rw [weakStarClosureSubmodule_eq_comap_topologicalClosure_two hinv, ← Submodule.map_comp]
  have hcomp : (inftyToLp ℂ μ 2).toLinearMap.comp (ContinuousMap.toLp ∞ μ ℂ).toLinearMap =
      (ContinuousMap.toLp 2 μ ℂ).toLinearMap := by
    ext1 u
    exact inftyToLp_toLp_continuousMap (p := 2) u
  rw [hcomp]

end L2WeakStarBridge

end LpSpace

end Papers.arxiv_2206_01303
