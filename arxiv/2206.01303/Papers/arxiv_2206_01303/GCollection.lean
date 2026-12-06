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

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2206_01303.WeakStarInvariance

/-!
# `G`-Collections, Orthogonal Block Projections, and Direct-Sum Closures

This module formalizes `G`-collections of minimal invariant subspaces of `C(X, ℂ)`, the
orthogonal projections `π_i` onto the blocks `H_i`, the algebraic direct sums `E_Ω`, their
`L^2(μ)`-orthogonal expansion `f = ∑' i, π_i f`, and the `L^2(μ)` and weak* closure descriptions
of `E_Ω` from Samuel A. Hokamp, *Spaces of Bounded Measurable Functions Invariant Under a Group
Action* (`arXiv:2206.01303v1`), Sections 2, 3, and 4.

## Main declarations

- `Papers.arxiv_2206_01303.IsPreGCollection`,
  `Papers.arxiv_2206_01303.IsGCollection`: collections `𝒢 = (H_i)_{i ∈ I}` of closed
  `G`-minimal subspaces of `C(X, ℂ)` that are pairwise `L^2(μ)`-orthogonal, form a Hilbert direct
  sum of `L^2(μ)`, and satisfy the stabilizer-intersection dimension condition
  `dim_ℂ (H_i ∩ H(x)) = 1`.
- `Papers.arxiv_2206_01303.LpSpace.blockSubspaceL2`,
  `Papers.arxiv_2206_01303.LpSpace.blockProj`,
  `Papers.arxiv_2206_01303.LpSpace.blockProj_precompSMul`: the `L^2(μ)` block subspaces and
  their orthogonal projections `π_i : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ`, together with `G`-equivariance of
  `π_i`.
- `Papers.arxiv_2206_01303.ContinuousFn.directSumSubspaceC`,
  `Papers.arxiv_2206_01303.LpSpace.directSumSubspaceLp`: algebraic direct sums `E_Ω` in `C(X, ℂ)`
  and `Lp ℂ p μ`, and their `G`-invariance.
- `Papers.arxiv_2206_01303.LpSpace.hasSum_blockProj`,
  `Papers.arxiv_2206_01303.LpSpace.tsum_blockProj`,
  `Papers.arxiv_2206_01303.LpSpace.mem_topologicalClosure_directSumSubspaceLp_two_iff`:
  unconditional `L^2(μ)` expansion `f = ∑' i, π_i f` and characterization of `Ē_Ω^2` by vanishing
  of `π_i f` for `i ∉ Ω`.
- `Papers.arxiv_2206_01303.LpSpace.isWeakStarClosed_weakStarClosure_directSumSubspace`,
  `Papers.arxiv_2206_01303.LpSpace.isActionInvariant_weakStarClosure_directSumSubspace`,
  `Papers.arxiv_2206_01303.LpSpace.weakStarClosure_directSumSubspace_eq_comap_two`,
  `Papers.arxiv_2206_01303.LpSpace.mem_weakStarClosure_directSumSubspace_iff`: weak*-closedness,
  `G`-invariance, and exact description
  `Ē_Ω^* = Ē_Ω^2 ∩ L^∞(μ) = {f ∈ L^∞(μ) : ∀ i ∉ Ω, π_i f = 0}`.

## Source correspondence

- Definition 2.9 (`main.tex:199-213`, Definition 4.2 of Hokamp, `arXiv:2110.12060`):
  `IsPreGCollection`, `IsGCollection`.
- Definition 2.11 (`main.tex:234-236`, Definition 4.7 of Hokamp, `arXiv:2110.12060`):
  `LpSpace.blockSubspaceL2`, `LpSpace.blockProj`.
- Remark 2.12 (`main.tex:238-240`): `LpSpace.blockProj_precompSMul`.
- Definition 2.13 (`main.tex:242-244`, Definition 4.8 of Hokamp, `arXiv:2110.12060`):
  `ContinuousFn.directSumSubspaceC`, `LpSpace.directSumSubspaceLp`.
- Remark 2.14 (`main.tex:246-248`):
  `ContinuousFn.isActionInvariant_directSumSubspaceC`,
  `LpSpace.isActionInvariant_directSumSubspaceLp`.
- Remark 2.15 (`main.tex:250-252`):
  `LpSpace.hasSum_blockProj`, `LpSpace.tsum_blockProj`,
  `LpSpace.eq_zero_of_forall_blockProj_eq_zero`.
- Remark 2.16 (`main.tex:256-259`):
  `LpSpace.mem_topologicalClosure_directSumSubspaceLp_two_iff`.
- Remark 3.5 (`main.tex:315-317`):
  `LpSpace.isWeakStarClosed_weakStarClosure_directSumSubspace`,
  `LpSpace.isActionInvariant_weakStarClosure_directSumSubspace`.
- Remark 4.5 (`main.tex:364-366`):
  `LpSpace.weakStarClosure_directSumSubspace_eq_comap_two`,
  `LpSpace.mem_weakStarClosure_directSumSubspace_iff`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2206_01303

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Topology

/-! ### `G`-collections on `C(X, ℂ)` -/

section GCollectionDef

variable (G : Type*) [Group G] {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
  (μ : Measure X) [IsFiniteMeasure μ]

/-- A family `H : I → Submodule ℂ C(X, ℂ)` satisfies properties `(1)`–`(3)` of a `G`-collection
(without necessarily satisfying the stabilizer-dimension property `(*)`):
1. Each `H i` is uniformly closed and `G`-minimal in `C(X, ℂ)`;
2. Distinct blocks `H i` and `H j` (`i ≠ j`) are orthogonal in `L^2(μ)`;
3. `Lp ℂ 2 μ` is the Hilbert direct sum of the images `(H i).map (toLp 2 μ ℂ)`. -/
@[expose, nolint defsWithUnderscore]
def IsPreGCollection {I : Type*} (H : I → Submodule ℂ C(X, ℂ)) : Prop :=
  (∀ i : I, IsClosed (H i : Set C(X, ℂ)) ∧ ContinuousFn.IsActionMinimal G (H i)) ∧
  (Pairwise fun i j : I ↦ ∀ f₁ ∈ H i, ∀ f₂ ∈ H j,
    ∫ x, f₁ x * starRingEnd ℂ (f₂ x) ∂μ = 0) ∧
  IsHilbertSum ℂ
    (fun i : I ↦ ↥((H i).map (ContinuousMap.toLp 2 μ ℂ).toLinearMap))
    (fun i : I ↦ ((H i).map (ContinuousMap.toLp 2 μ ℂ).toLinearMap).subtypeₗᵢ)

/-- Unfolding equation for `IsPreGCollection`. -/
theorem isPreGCollection_def {I : Type*} (H : I → Submodule ℂ C(X, ℂ)) :
    IsPreGCollection G μ H =
      ((∀ i : I, IsClosed (H i : Set C(X, ℂ)) ∧ ContinuousFn.IsActionMinimal G (H i)) ∧
       (Pairwise fun i j : I ↦ ∀ f₁ ∈ H i, ∀ f₂ ∈ H j,
         ∫ x, f₁ x * starRingEnd ℂ (f₂ x) ∂μ = 0) ∧
       IsHilbertSum ℂ
         (fun i : I ↦ ↥((H i).map (ContinuousMap.toLp 2 μ ℂ).toLinearMap))
         (fun i : I ↦ ((H i).map (ContinuousMap.toLp 2 μ ℂ).toLinearMap).subtypeₗᵢ)) := rfl

/-- A family `H : I → Submodule ℂ C(X, ℂ)` is a **`G`-collection** if it satisfies `(1)`–`(3)` of
`IsPreGCollection` together with property `(*)`: `dim_ℂ (H i ⊓ H(x)) = 1` for every `x : X` and
`i : I`. -/
@[expose, nolint defsWithUnderscore]
def IsGCollection {I : Type*} (H : I → Submodule ℂ C(X, ℂ)) : Prop :=
  IsPreGCollection G μ H ∧
    ∀ (x : X) (i : I),
      Module.finrank ℂ ↥(H i ⊓ ContinuousFn.stabilizerInvariantSubspace G x) = 1

/-- Unfolding equation for `IsGCollection`. -/
theorem isGCollection_def {I : Type*} (H : I → Submodule ℂ C(X, ℂ)) :
    IsGCollection G μ H =
      (IsPreGCollection G μ H ∧
        ∀ (x : X) (i : I),
          Module.finrank ℂ ↥(H i ⊓ ContinuousFn.stabilizerInvariantSubspace G x) = 1) := rfl

@[simp, grind =]
theorem isGCollection_iff {I : Type*} {H : I → Submodule ℂ C(X, ℂ)} :
    IsGCollection G μ H ↔
      IsPreGCollection G μ H ∧
        ∀ (x : X) (i : I),
          Module.finrank ℂ ↥(H i ⊓ ContinuousFn.stabilizerInvariantSubspace G x) = 1 := Iff.rfl

end GCollectionDef

namespace IsPreGCollection

variable {G X I : Type*} [Group G] [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {μ : Measure X} [IsFiniteMeasure μ] {H : I → Submodule ℂ C(X, ℂ)}

/-- Each block `H i` of a pre-`G`-collection is uniformly closed in `C(X, ℂ)`. -/
theorem isClosed (hH : IsPreGCollection G μ H) (i : I) :
    IsClosed (H i : Set C(X, ℂ)) :=
  (hH.1 i).1

/-- Each block `H i` of a pre-`G`-collection is `G`-minimal in `C(X, ℂ)`. -/
theorem isActionMinimal (hH : IsPreGCollection G μ H) (i : I) :
    ContinuousFn.IsActionMinimal G (H i) :=
  (hH.1 i).2

/-- Each block `H i` of a pre-`G`-collection is `G`-invariant in `C(X, ℂ)`. -/
theorem isActionInvariant (hH : IsPreGCollection G μ H) (i : I) :
    ContinuousFn.IsActionInvariant G (H i) :=
  (hH.isActionMinimal i).isActionInvariant

/-- Distinct blocks `H i` and `H j` (`i ≠ j`) are orthogonal in `L^2(μ)`. -/
theorem orthogonal_integral (hH : IsPreGCollection G μ H) {i j : I} (hij : i ≠ j)
    {f₁ f₂ : C(X, ℂ)} (hf₁ : f₁ ∈ H i) (hf₂ : f₂ ∈ H j) :
    ∫ x, f₁ x * starRingEnd ℂ (f₂ x) ∂μ = 0 :=
  hH.2.1 hij f₁ hf₁ f₂ hf₂

/-- `Lp ℂ 2 μ` is the Hilbert direct sum of the `L^2(μ)` images of the blocks `H i`. -/
theorem isHilbertSum (hH : IsPreGCollection G μ H) :
    IsHilbertSum ℂ
      (fun i : I ↦ ↥((H i).map (ContinuousMap.toLp 2 μ ℂ).toLinearMap))
      (fun i : I ↦ ((H i).map (ContinuousMap.toLp 2 μ ℂ).toLinearMap).subtypeₗᵢ) :=
  hH.2.2

end IsPreGCollection

namespace IsGCollection

variable {G X I : Type*} [Group G] [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {μ : Measure X} [IsFiniteMeasure μ] {H : I → Submodule ℂ C(X, ℂ)}

/-- Underlying `IsPreGCollection` of a `G`-collection. -/
theorem toIsPreGCollection (hH : IsGCollection G μ H) : IsPreGCollection G μ H := hH.1

/-- Property `(*)`: `dim_ℂ (H i ⊓ H(x)) = 1` for every `x : X` and `i : I`. -/
theorem finrank_inf_stabilizerInvariantSubspace (hH : IsGCollection G μ H) (x : X) (i : I) :
    Module.finrank ℂ ↥(H i ⊓ ContinuousFn.stabilizerInvariantSubspace G x) = 1 :=
  hH.2 x i

end IsGCollection

/-! ### Algebraic direct sums `E_Ω` in `C(X, ℂ)` -/

namespace ContinuousFn

section DirectSumC

variable {X I : Type*} [TopologicalSpace X] (H : I → Submodule ℂ C(X, ℂ))

/-- For `Ω : Set I`, the algebraic direct sum `E_Ω = ∑_{i ∈ Ω} H_i` as a `ℂ`-subspace of
`C(X, ℂ)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def directSumSubspaceC (Ω : Set I) : Submodule ℂ C(X, ℂ) :=
  ⨆ i ∈ Ω, H i

/-- Unfolding equation for `directSumSubspaceC`. -/
theorem directSumSubspaceC_def (Ω : Set I) :
    directSumSubspaceC H Ω = ⨆ i ∈ Ω, H i := rfl

/-- Each block `H i` with `i ∈ Ω` is contained in `directSumSubspaceC H Ω`. -/
theorem le_directSumSubspaceC {Ω : Set I} {i : I} (hi : i ∈ Ω) :
    H i ≤ directSumSubspaceC H Ω :=
  le_iSup₂ (f := fun j (_ : j ∈ Ω) ↦ H j) i hi

/-- `directSumSubspaceC H` is monotone in `Ω : Set I`. -/
theorem directSumSubspaceC_mono {Ω₁ Ω₂ : Set I} (h : Ω₁ ⊆ Ω₂) :
    directSumSubspaceC H Ω₁ ≤ directSumSubspaceC H Ω₂ :=
  iSup₂_mono' fun i hi ↦ ⟨i, h hi, le_rfl⟩

@[simp]
theorem directSumSubspaceC_empty : directSumSubspaceC H (∅ : Set I) = ⊥ := by
  simp [directSumSubspaceC_def]

/-- Each algebraic direct sum `E_Ω` is `G`-invariant when every block `H i` is `G`-invariant. -/
theorem isActionInvariant_directSumSubspaceC {G : Type*} [Group G] [CompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (hinv : ∀ i : I, IsActionInvariant G (H i))
    (Ω : Set I) :
    IsActionInvariant G (directSumSubspaceC H Ω) :=
  IsActionInvariant.iSup fun i ↦ IsActionInvariant.iSup fun _ ↦ hinv i

end DirectSumC

end ContinuousFn

/-! ### Orthogonal projections `π_i`, `L^2(μ)` expansions, and `E_Ω` closures -/

namespace LpSpace

section BlockProjections

variable {X I : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ] (H : I → Submodule ℂ C(X, ℂ))

/-- The closed `L^2(μ)` subspace generated by the image of `H i` in `Lp ℂ 2 μ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def blockSubspaceL2 (i : I) : Submodule ℂ (Lp ℂ 2 μ) :=
  ((H i).map (ContinuousMap.toLp 2 μ ℂ).toLinearMap).topologicalClosure

/-- Unfolding equation for `blockSubspaceL2`. -/
theorem blockSubspaceL2_def (i : I) :
    blockSubspaceL2 μ H i =
      ((H i).map (ContinuousMap.toLp 2 μ ℂ).toLinearMap).topologicalClosure := rfl

local instance instCompleteSpaceBlockSubspaceL2 (i : I) : CompleteSpace (blockSubspaceL2 μ H i) :=
  ((H i).map (ContinuousMap.toLp 2 μ ℂ).toLinearMap).isClosed_topologicalClosure.completeSpace_coe

/-- The orthogonal projection `π_i : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ` onto `blockSubspaceL2 μ H i`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def blockProj (i : I) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (blockSubspaceL2 μ H i).starProjection

/-- Unfolding equation for `blockProj`. -/
theorem blockProj_def (i : I) :
    blockProj μ H i = (blockSubspaceL2 μ H i).starProjection := rfl

/-- Every `blockProj μ H i f` lies in `blockSubspaceL2 μ H i`. -/
theorem blockProj_mem (i : I) (f : Lp ℂ 2 μ) :
    blockProj μ H i f ∈ blockSubspaceL2 μ H i :=
  Submodule.starProjection_apply_mem (blockSubspaceL2 μ H i) f

/-- `blockProj μ H i f = f` if and only if `f ∈ blockSubspaceL2 μ H i`. -/
theorem blockProj_eq_self_iff {i : I} {f : Lp ℂ 2 μ} :
    blockProj μ H i f = f ↔ f ∈ blockSubspaceL2 μ H i :=
  Submodule.starProjection_eq_self_iff

/-- `blockProj μ H i f = 0` if and only if `f ∈ (blockSubspaceL2 μ H i)ᗮ`. -/
theorem blockProj_eq_zero_iff {i : I} {f : Lp ℂ 2 μ} :
    blockProj μ H i f = 0 ↔ f ∈ (blockSubspaceL2 μ H i)ᗮ :=
  Submodule.starProjection_apply_eq_zero_iff (blockSubspaceL2 μ H i)

/-- Idempotence `π_i (π_i f) = π_i f`. -/
@[simp]
theorem blockProj_idem (i : I) (f : Lp ℂ 2 μ) :
    blockProj μ H i (blockProj μ H i f) = blockProj μ H i f :=
  (blockProj_eq_self_iff μ H).mpr (blockProj_mem μ H i f)

/-- Self-adjointness of `blockProj μ H i` in `Lp ℂ 2 μ`. -/
theorem inner_blockProj_left (i : I) (f g : Lp ℂ 2 μ) :
    ⟪blockProj μ H i f, g⟫_ℂ = ⟪f, blockProj μ H i g⟫_ℂ :=
  Submodule.inner_starProjection_left_eq_right (blockSubspaceL2 μ H i) f g

/-- For `u ∈ H i`, `blockProj μ H i (toLp 2 μ ℂ u) = toLp 2 μ ℂ u`. -/
theorem blockProj_toLp_of_mem {i : I} {u : C(X, ℂ)} (hu : u ∈ H i) :
    blockProj μ H i (ContinuousMap.toLp 2 μ ℂ u) = ContinuousMap.toLp 2 μ ℂ u :=
  (blockProj_eq_self_iff μ H).mpr (Submodule.le_topologicalClosure _ ⟨u, hu, rfl⟩)

/-- **Remark 2.12 (Theorem 4.5 of Hokamp, `arXiv:2110.12060`, equivariance part)**: when `H i` is
`G`-invariant, the orthogonal projection `π_i` commutes with `precompSMul 2 μ α` for every
`α : G`. -/
theorem blockProj_precompSMul {G : Type*} [Group G] [MulAction G X] [ContinuousConstSMul G X]
    [SMulInvariantMeasure G X μ] {i : I} (hinv : ContinuousFn.IsActionInvariant G (H i))
    (α : G) (f : Lp ℂ 2 μ) :
    blockProj μ H i (precompSMul (𝕜 := ℂ) 2 μ α f) =
      precompSMul (𝕜 := ℂ) 2 μ α (blockProj μ H i f) := by
  let W : Submodule ℂ (Lp ℂ 2 μ) := blockSubspaceL2 μ H i
  have hWinv : IsActionInvariant G W :=
    (IsActionInvariant.of_map_continuousMap_toLp 2 μ hinv).topologicalClosure
  have hmem : precompSMul (𝕜 := ℂ) 2 μ α (blockProj μ H i f) ∈ W :=
    hWinv (blockProj_mem μ H i f) α
  have horth :
      precompSMul (𝕜 := ℂ) 2 μ α f - precompSMul (𝕜 := ℂ) 2 μ α (blockProj μ H i f) ∈ Wᗮ := by
    rw [← map_sub]
    exact IsActionInvariant.orthogonal hWinv
      ((blockProj_eq_zero_iff μ H).mp (by simp [map_sub])) α
  have hsum : precompSMul (𝕜 := ℂ) 2 μ α (blockProj μ H i f) +
      (precompSMul (𝕜 := ℂ) 2 μ α f - precompSMul (𝕜 := ℂ) 2 μ α (blockProj μ H i f)) =
      precompSMul (𝕜 := ℂ) 2 μ α f := add_sub_cancel _ _
  have hproj := congrArg (blockProj μ H i) hsum
  rw [map_add, (blockProj_eq_self_iff μ H).mpr hmem,
    (blockProj_eq_zero_iff μ H).mpr horth, add_zero] at hproj
  exact hproj.symm

end BlockProjections

section DirectSumLp

variable {X I : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ] (p : ℝ≥0∞) [Fact (1 ≤ p)]
  (H : I → Submodule ℂ C(X, ℂ))

/-- For `Ω : Set I`, the algebraic direct sum `E_Ω` mapped into `Lp ℂ p μ` (`1 ≤ p ≤ ∞`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def directSumSubspaceLp (Ω : Set I) : Submodule ℂ (Lp ℂ p μ) :=
  (ContinuousFn.directSumSubspaceC H Ω).map (ContinuousMap.toLp p μ ℂ).toLinearMap

/-- Unfolding equation for `directSumSubspaceLp`. -/
theorem directSumSubspaceLp_def (Ω : Set I) :
    directSumSubspaceLp μ p H Ω =
      (ContinuousFn.directSumSubspaceC H Ω).map (ContinuousMap.toLp p μ ℂ).toLinearMap := rfl

/-- `directSumSubspaceLp μ p H` is monotone in `Ω : Set I`. -/
theorem directSumSubspaceLp_mono {Ω₁ Ω₂ : Set I} (h : Ω₁ ⊆ Ω₂) :
    directSumSubspaceLp μ p H Ω₁ ≤ directSumSubspaceLp μ p H Ω₂ :=
  Submodule.map_mono (ContinuousFn.directSumSubspaceC_mono H h)

/-- Each `L^p(μ)` block image `(H i).map (toLp p μ ℂ)` (`i ∈ Ω`) lies in
`directSumSubspaceLp μ p H Ω`. -/
theorem map_le_directSumSubspaceLp {Ω : Set I} {i : I} (hi : i ∈ Ω) :
    (H i).map (ContinuousMap.toLp p μ ℂ).toLinearMap ≤ directSumSubspaceLp μ p H Ω :=
  Submodule.map_mono (ContinuousFn.le_directSumSubspaceC H hi)

/-- `directSumSubspaceLp μ p H Ω` is `G`-invariant whenever every block `H i` is `G`-invariant. -/
theorem isActionInvariant_directSumSubspaceLp {G : Type*} [Group G] [MulAction G X]
    [ContinuousConstSMul G X] [SMulInvariantMeasure G X μ]
    (hinv : ∀ i : I, ContinuousFn.IsActionInvariant G (H i)) (Ω : Set I) :
    IsActionInvariant G (directSumSubspaceLp μ p H Ω) :=
  IsActionInvariant.of_map_continuousMap_toLp p μ
    (ContinuousFn.isActionInvariant_directSumSubspaceC H hinv Ω)

end DirectSumLp

section HilbertExpansion

variable {G X I : Type*} [Group G] [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {μ : Measure X} [IsFiniteMeasure μ] {H : I → Submodule ℂ C(X, ℂ)}

private theorem blockSubspaceL2_orthogonal (hH : IsPreGCollection G μ H) {i j : I} (hij : i ≠ j) :
    ∀ u ∈ blockSubspaceL2 μ H i, ∀ v ∈ blockSubspaceL2 μ H j, ⟪u, v⟫_ℂ = 0 := by
  have horth_base : ∀ u ∈ (H i).map (ContinuousMap.toLp 2 μ ℂ).toLinearMap,
      ∀ v ∈ (H j).map (ContinuousMap.toLp 2 μ ℂ).toLinearMap, ⟪u, v⟫_ℂ = 0 := by
    rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩
    dsimp only [ContinuousLinearMap.coe_coe]
    rw [L2.inner_def (𝕜 := ℂ)]
    have hae : (fun x ↦ ⟪(ContinuousMap.toLp 2 μ ℂ f₁ : X → ℂ) x,
        (ContinuousMap.toLp 2 μ ℂ f₂ : X → ℂ) x⟫_ℂ) =ᵐ[μ]
        fun x ↦ f₂ x * starRingEnd ℂ (f₁ x) := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f₁,
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f₂] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, mul_comm]
    rw [integral_congr_ae hae]
    exact hH.orthogonal_integral hij.symm hf₂ hf₁
  intro u hu v hv
  have h1 : ∀ v₀ ∈ (H j).map (ContinuousMap.toLp 2 μ ℂ).toLinearMap, ⟪u, v₀⟫_ℂ = 0 := by
    intro v₀ hv₀
    have hcl : ((H i).map (ContinuousMap.toLp 2 μ ℂ).toLinearMap).topologicalClosure ≤
        (Submodule.span ℂ {v₀})ᗮ := by
      rw [← SetLike.coe_subset_coe, Submodule.topologicalClosure_coe]
      refine closure_minimal ?_ (Submodule.isClosed_orthogonal _)
      rintro w hw
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
      exact horth_base w hw v₀ hv₀
    have hu' := hcl hu
    rwa [Submodule.mem_orthogonal_singleton_iff_inner_left] at hu'
  have hcl2 : ((H j).map (ContinuousMap.toLp 2 μ ℂ).toLinearMap).topologicalClosure ≤
      (Submodule.span ℂ {u})ᗮ := by
    rw [← SetLike.coe_subset_coe, Submodule.topologicalClosure_coe]
    refine closure_minimal ?_ (Submodule.isClosed_orthogonal _)
    rintro w hw
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact h1 w hw
  have hv' := hcl2 hv
  rwa [Submodule.mem_orthogonal_singleton_iff_inner_right] at hv'

/-- **Remark 2.15**: for any pre-`G`-collection `H` and any `f ∈ Lp ℂ 2 μ`,
the projections `blockProj μ H i f` sum unconditionally to `f` in `Lp ℂ 2 μ`. -/
theorem hasSum_blockProj (hH : IsPreGCollection G μ H) (f : Lp ℂ 2 μ) :
    HasSum (fun i : I ↦ blockProj μ H i f) f := by
  let V : I → Submodule ℂ (Lp ℂ 2 μ) :=
    fun i ↦ (H i).map (ContinuousMap.toLp 2 μ ℂ).toLinearMap
  let x := hH.isHilbertSum.linearIsometryEquiv f
  have hsum_f : HasSum (fun i : I ↦ (V i).subtypeₗᵢ (x i)) f := by
    simpa [x] using hH.isHilbertSum.hasSum_linearIsometryEquiv_symm x
  have hterm : ∀ i : I, blockProj μ H i f = (V i).subtypeₗᵢ (x i) := fun i ↦ by
    have hproj_sum : HasSum (fun j : I ↦ blockProj μ H i ((V j).subtypeₗᵢ (x j)))
        (blockProj μ H i f) :=
      HasSum.map hsum_f (blockProj μ H i).toAddMonoidHom (blockProj μ H i).continuous
    have hsingle : HasSum (fun j : I ↦ blockProj μ H i ((V j).subtypeₗᵢ (x j)))
        ((V i).subtypeₗᵢ (x i)) := by
      have h0 : ∀ j : I, j ≠ i → blockProj μ H i ((V j).subtypeₗᵢ (x j)) = 0 := by
        intro j hji
        rw [blockProj_eq_zero_iff, Submodule.mem_orthogonal]
        intro u hu
        exact blockSubspaceL2_orthogonal hH hji.symm u hu ((V j).subtypeₗᵢ (x j))
          (Submodule.le_topologicalClosure _ (x j).2)
      have hself : blockProj μ H i ((V i).subtypeₗᵢ (x i)) = (V i).subtypeₗᵢ (x i) :=
        (blockProj_eq_self_iff μ H).mpr (Submodule.le_topologicalClosure _ (x i).2)
      have hsingle0 := hasSum_single i h0
      rwa [hself] at hsingle0
    exact hproj_sum.unique hsingle
  exact hsum_f.congr_fun hterm

/-- **Remark 2.15**: `(∑' i : I, blockProj μ H i f) = f` in `Lp ℂ 2 μ`. -/
theorem tsum_blockProj (hH : IsPreGCollection G μ H) (f : Lp ℂ 2 μ) :
    (∑' i : I, blockProj μ H i f) = f :=
  (hasSum_blockProj hH f).tsum_eq

/-- If `blockProj μ H i f = 0` for all `i : I`, then `f = 0`. -/
theorem eq_zero_of_forall_blockProj_eq_zero (hH : IsPreGCollection G μ H) {f : Lp ℂ 2 μ}
    (hf : ∀ i : I, blockProj μ H i f = 0) : f = 0 := by
  have h := tsum_blockProj hH f
  simp_rw [hf, tsum_zero] at h
  exact h.symm

/-- **Remark 2.16**: for every `Ω : Set I`, the `L^2(μ)`-closure of
`directSumSubspaceLp μ 2 H Ω` consists precisely of those `f ∈ Lp ℂ 2 μ` with `π_i f = 0` for all
`i ∉ Ω`. -/
theorem mem_topologicalClosure_directSumSubspaceLp_two_iff (hH : IsPreGCollection G μ H)
    (Ω : Set I) (f : Lp ℂ 2 μ) :
    f ∈ (directSumSubspaceLp μ 2 H Ω).topologicalClosure ↔
      ∀ i : I, i ∉ Ω → blockProj μ H i f = 0 := by
  refine ⟨fun hf i hi ↦ ?_, fun hf ↦ ?_⟩
  · have hker : (directSumSubspaceLp μ 2 H Ω).topologicalClosure ≤
        LinearMap.ker (blockProj μ H i).toLinearMap := by
      rw [← SetLike.coe_subset_coe, Submodule.topologicalClosure_coe]
      refine closure_minimal ?_ (blockProj μ H i).isClosed_ker
      rintro _ ⟨u, hu, rfl⟩
      change blockProj μ H i (ContinuousMap.toLp 2 μ ℂ u) = 0
      rw [blockProj_eq_zero_iff, Submodule.mem_orthogonal]
      intro w hw
      induction hu using Submodule.iSup_induction' with
      | mem j u' hu' =>
        induction hu' using Submodule.iSup_induction' with
        | mem hjΩ v hv =>
          have hji : j ≠ i := fun h ↦ hi (h ▸ hjΩ)
          exact blockSubspaceL2_orthogonal hH hji.symm w hw (ContinuousMap.toLp 2 μ ℂ v)
            (Submodule.le_topologicalClosure _ ⟨v, hv, rfl⟩)
        | zero => simp
        | add _ _ _ _ h1 h2 => rw [map_add, inner_add_right, h1, h2, add_zero]
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [map_add, inner_add_right, h1, h2, add_zero]
    exact hker hf
  · have hsum := hasSum_blockProj hH f
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    refine (directSumSubspaceLp μ 2 H Ω).isClosed_topologicalClosure.mem_of_tendsto hsum
      (Filter.Eventually.of_forall fun s ↦ ?_)
    refine sum_mem fun i _ ↦ ?_
    by_cases hi : i ∈ Ω
    · have hle : blockSubspaceL2 μ H i ≤ (directSumSubspaceLp μ 2 H Ω).topologicalClosure :=
        Submodule.topologicalClosure_mono (map_le_directSumSubspaceLp μ 2 H hi)
      exact hle (blockProj_mem μ H i f)
    · rw [hf i hi]
      exact Submodule.zero_mem _

/-- **Remark 3.5**: for every `Ω : Set I`, `weakStarClosureSubmodule (directSumSubspaceLp μ ∞ H Ω)`
is weak*-closed in `Lp ℂ ∞ μ`. -/
theorem isWeakStarClosed_weakStarClosure_directSumSubspace (Ω : Set I) :
    IsWeakStarClosed
      (weakStarClosureSubmodule (directSumSubspaceLp μ ∞ H Ω) : Set (Lp ℂ ∞ μ)) :=
  isWeakStarClosed_weakStarClosureSubmodule _

/-- **Remark 3.5**: for every `Ω : Set I`, `weakStarClosureSubmodule (directSumSubspaceLp μ ∞ H Ω)`
is `G`-invariant in `Lp ℂ ∞ μ`. -/
theorem isActionInvariant_weakStarClosure_directSumSubspace [SMulInvariantMeasure G X μ]
    (hH : IsPreGCollection G μ H) (Ω : Set I) :
    IsActionInvariant G (weakStarClosureSubmodule (directSumSubspaceLp μ ∞ H Ω)) :=
  (isActionInvariant_directSumSubspaceLp μ ∞ H hH.isActionInvariant Ω).weakStarClosureSubmodule

/-- **Remark 4.5 (pullback form)**: for every `Ω : Set I`,
`Ē_Ω^* = Ē_Ω^2 ∩ L^∞(μ)`. -/
theorem weakStarClosure_directSumSubspace_eq_comap_two
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space X]
    [ContinuousSMul G X] [MulAction.IsPretransitive G X]
    [IsProbabilityMeasure μ] [μ.Regular] [SMulInvariantMeasure G X μ]
    (hH : IsPreGCollection G μ H) (Ω : Set I) :
    weakStarClosureSubmodule (directSumSubspaceLp μ ∞ H Ω) =
      ((directSumSubspaceLp μ 2 H Ω).topologicalClosure).comap
        (inftyToLp ℂ μ 2).toLinearMap :=
  weakStarClosureSubmodule_map_toLp_eq_comap_topologicalClosure_two μ
    (ContinuousFn.isActionInvariant_directSumSubspaceC H hH.isActionInvariant Ω)

/-- **Remark 4.5 (projection-vanishing form)**: for every `Ω : Set I` and
`f : Lp ℂ ∞ μ`, `f ∈ Ē_Ω^*` if and only if `π_i (inftyToLp ℂ μ 2 f) = 0` for all `i ∉ Ω`. -/
theorem mem_weakStarClosure_directSumSubspace_iff
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space X]
    [ContinuousSMul G X] [MulAction.IsPretransitive G X]
    [IsProbabilityMeasure μ] [μ.Regular] [SMulInvariantMeasure G X μ]
    (hH : IsPreGCollection G μ H) (Ω : Set I) (f : Lp ℂ ∞ μ) :
    f ∈ weakStarClosureSubmodule (directSumSubspaceLp μ ∞ H Ω) ↔
      ∀ i : I, i ∉ Ω → blockProj μ H i (inftyToLp ℂ μ 2 f) = 0 := by
  rw [weakStarClosure_directSumSubspace_eq_comap_two hH Ω, Submodule.mem_comap,
    ContinuousLinearMap.coe_coe, mem_topologicalClosure_directSumSubspaceLp_two_iff hH Ω]

end HilbertExpansion

end LpSpace

end Papers.arxiv_2206_01303
