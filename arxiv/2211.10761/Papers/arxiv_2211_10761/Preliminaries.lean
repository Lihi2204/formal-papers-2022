module

/- Source paper attribution (adapted work):
Author: Mykhailo Zarichnyi
Title: There is no universal proper metric spaces for asymptotic dimension 1
Source: arXiv:2211.10761 (2022-11-19), https://arxiv.org/abs/2211.10761
Copyright © 2022 Mykhailo Zarichnyi (retained under the license).
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
Distributed without warranties (see Section 5 of CC BY 4.0).
Modifications: this Lean 4 module is an AI-generated formalization adapted from the source
preprint; no endorsement by the original author is implied. -/

public import Papers.arxiv_2211_10761.Defs
public import PaperLib.Topology.Coarse.Invariance

import PaperLib.Topology.Coarse.MetricNet

/-!
# Metric Asymptotic Dimension, Coarse Embeddings, and Bounded Geometry Preliminaries

This module formalizes the metric and coarse-geometric preliminary results from Sections 1, 2,
and 4 of Mykhailo Zarichnyi, *There is no universal proper metric spaces for asymptotic dimension 1*
(`arXiv:2211.10761 (2022-11-19)`, https://arxiv.org/abs/2211.10761), together with exact bridges
to `CoarseSpace` and `TauCeti`, counterexamples to literal control-function wording in Section 2,
and concrete witnesses on `ℝ`, `ℤ`, and `ℕ →ᵇ ℝ`, inside `namespace Papers.arxiv_2211_10761`.

1. **Uniformly bounded and `D`-discrete families and asymptotic dimension**:
   `IsUniformlyBoundedFamily`, `IsDDiscreteFamily` (bridged to pairwise distance infima on
   nonempty members via `isDDiscreteFamily_iff_sInf`), and `HasAsdimLE`, with exact equivalences
   `hasAsdimLE_iff_hasAsymptoticDimLE` and `hasAsdimLE_iff_asymptoticDim_le` to Gromov asymptotic
   dimension on `CoarseSpace.ofPseudoMetricSpace`, plus witnesses on `ℝ` and `ℤ`.
2. **Geodesic spaces, coarsely uniform maps, Dranishnikov's theorem, and coarse embeddings**:
   isometric-interval geodesic metric spaces (`IsGeodesicMetricSpace`, bridged to
   `TauCeti.IsGeodesicSpace`), monotone control-function coarsely uniform maps
   (`IsCoarselyUniform`, bridged to `CoarseSpace.IsBornologous`), Dranishnikov's theorem
   (`dranishnikov_geodesic_coarselyUniform_isAsymptoticallyLipschitz`), and metric coarse
   embeddings (`IsMetricCoarseEmbedding`, bridged to `CoarseSpace.IsCoarseEmbedding`).
3. **Literal control-function counterexamples**:
   formal verification that the literal antitone wording (`LiteralCoarselyUniform` and
   `LiteralCoarselyUniformIoi`) is unsatisfiable, and that reusing the upper control symbol `φ`
   in the lower coarse-embedding inequality (`LiteralCoarseEmbeddingSameBound`) excludes the
   genuine coarse embedding `x ↦ (⌊x⌋ : ℤ)` from `ℝ` into `ℤ`.
4. **Unit-scale bounded geometry**:
   `HasBoundedGeometryAtOne`, its guarded `Set.ncard` characterization, isometric pullback,
   implication `HasBoundedGeometryAtOne.toCoarseHasBoundedGeometry`, positive witnesses on `ℝ`
   and `ℤ`, and an infinite-dimensional negative witness on `ℕ →ᵇ ℝ`.
-/

public section

open Filter Set Metric
open scoped BoundedContinuousFunction

namespace Papers.arxiv_2211_10761

/-! ### 1. Uniformly Bounded Families, `D`-Discrete Families, and Asymptotic Dimension -/

section SectionOneDefinitions

variable {X : Type*} [PseudoMetricSpace X]

/-- Characterization of `IsUniformlyBoundedFamily` via `Metric.IsBoundedCover` with a strictly
positive diameter bound `M > 0`. -/
theorem isUniformlyBoundedFamily_iff_isBoundedCover {𝒰 : Set (Set X)} :
    IsUniformlyBoundedFamily 𝒰 ↔ ∃ M : ℝ, 0 < M ∧ IsBoundedCover M 𝒰 := by
  rw [isUniformlyBoundedFamily_def]
  refine exists_congr fun M ↦ and_congr_right fun hM ↦ ?_
  exact (isBoundedCover_iff_isBounded_and_diam_le hM.le).symm

/-- Passing to a subfamily preserves `IsUniformlyBoundedFamily`. -/
theorem IsUniformlyBoundedFamily.subset {𝒰 𝒱 : Set (Set X)} (h𝒱 : IsUniformlyBoundedFamily 𝒱)
    (hsub : 𝒰 ⊆ 𝒱) : IsUniformlyBoundedFamily 𝒰 := by
  rw [isUniformlyBoundedFamily_def] at h𝒱 ⊢
  rcases h𝒱 with ⟨M, hM, h⟩
  exact ⟨M, hM, fun A hA ↦ h A (hsub hA)⟩

/-- Explicit equational unfolding of `IsDDiscreteFamily`. -/
theorem isDDiscreteFamily_def (D : ℝ) (𝒰 : Set (Set X)) :
    IsDDiscreteFamily D 𝒰 ↔ 𝒰.Pairwise fun A B ↦ ∀ a ∈ A, ∀ b ∈ B, D ≤ dist a b :=
  isDDiscreteFamily_iff

/-- Infimum characterization of `IsDDiscreteFamily`: `𝒰` is `D`-discrete if and only if for every
pair of distinct nonempty members `A, B ∈ 𝒰`, `D` is at most the infimum of pairwise distances
`{d : ℝ | ∃ a ∈ A, ∃ b ∈ B, dist a b = d}`. Guarding by `A.Nonempty ∧ B.Nonempty` avoids the
totalized value `sInf (∅ : Set ℝ) = 0`. -/
theorem isDDiscreteFamily_iff_sInf {D : ℝ} {𝒰 : Set (Set X)} :
    IsDDiscreteFamily D 𝒰 ↔
      𝒰.Pairwise fun A B ↦
        A.Nonempty ∧ B.Nonempty → D ≤ sInf {d : ℝ | ∃ a ∈ A, ∃ b ∈ B, dist a b = d} := by
  rw [isDDiscreteFamily_def]
  refine ⟨fun h A hA B hB hne ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ ↦ ?_,
    fun h A hA B hB hne a ha b hb ↦ ?_⟩
  · have hS_ne : {d : ℝ | ∃ a ∈ A, ∃ b ∈ B, dist a b = d}.Nonempty :=
      ⟨dist a₀ b₀, a₀, ha₀, b₀, hb₀, rfl⟩
    refine le_csInf hS_ne ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact h hA hB hne a ha b hb
  · have hbdd : BddBelow {d : ℝ | ∃ a' ∈ A, ∃ b' ∈ B, dist a' b' = d} :=
      ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact dist_nonneg⟩
    have hmem : dist a b ∈ {d : ℝ | ∃ a' ∈ A, ∃ b' ∈ B, dist a' b' = d} :=
      ⟨a, ha, b, hb, rfl⟩
    exact (h hA hB hne ⟨⟨a, ha⟩, ⟨b, hb⟩⟩).trans (csInf_le hbdd hmem)

/-- For a family `𝒰` of nonempty sets, `IsDDiscreteFamily D 𝒰` is unconditionally equivalent to
`D ≤ sInf {d | ∃ a ∈ A, ∃ b ∈ B, dist a b = d}` for all distinct `A, B ∈ 𝒰`. -/
theorem isDDiscreteFamily_iff_sInf_of_nonempty {D : ℝ} {𝒰 : Set (Set X)}
    (h𝒰 : ∀ A ∈ 𝒰, A.Nonempty) :
    IsDDiscreteFamily D 𝒰 ↔
      𝒰.Pairwise fun A B ↦ D ≤ sInf {d : ℝ | ∃ a ∈ A, ∃ b ∈ B, dist a b = d} := by
  rw [isDDiscreteFamily_iff_sInf]
  exact ⟨fun h A hA B hB hne ↦ h hA hB hne ⟨h𝒰 A hA, h𝒰 B hB⟩,
    fun h A hA B hB hne _ ↦ h hA hB hne⟩

end SectionOneDefinitions

section AsdimLE

/-- Exact equivalence between the `D`-discrete coloring definition `HasAsdimLE n X` and
`CoarseSpace.HasAsymptoticDimLE n X` on `CoarseSpace.ofPseudoMetricSpace X`. -/
theorem hasAsdimLE_iff_hasAsymptoticDimLE {n : ℕ} {X : Type*} [PseudoMetricSpace X] :
    HasAsdimLE n X ↔ @CoarseSpace.HasAsymptoticDimLE n X (CoarseSpace.ofPseudoMetricSpace X) := by
  rw [hasAsdimLE_def, CoarseSpace.hasAsymptoticDimLE_ofPseudoMetricSpace_iff_dDiscrete]
  simp_rw [isDDiscreteFamily_def]
  refine forall₂_congr fun D _ ↦ exists_congr fun 𝒰 ↦ and_congr_left fun _ ↦ ?_
  rw [isUniformlyBoundedFamily_iff_isBoundedCover]
  refine exists_congr fun M ↦ and_congr_right fun _ ↦ ?_
  simp_rw [isBoundedCover_def, mem_iUnion, forall_exists_index]
  exact ⟨fun h i A hA ↦ h A i hA, fun h A i hA ↦ h i A hA⟩

/-- Exact equivalence between `HasAsdimLE n X` and `CoarseSpace.asymptoticDim X ≤ n` on
`CoarseSpace.ofPseudoMetricSpace X`. -/
theorem hasAsdimLE_iff_asymptoticDim_le {n : ℕ} {X : Type*} [PseudoMetricSpace X] :
    HasAsdimLE n X ↔ @CoarseSpace.asymptoticDim X (CoarseSpace.ofPseudoMetricSpace X) ≤ n :=
  hasAsdimLE_iff_hasAsymptoticDimLE.trans
    (@CoarseSpace.asymptoticDim_le_natCast_iff X (CoarseSpace.ofPseudoMetricSpace X) n).symm

/-- Monotonicity of `HasAsdimLE` in the dimension bound `n`. -/
theorem HasAsdimLE.mono {m n : ℕ} {X : Type*} [PseudoMetricSpace X]
    (h : HasAsdimLE m X) (hmn : m ≤ n) : HasAsdimLE n X := by
  rw [hasAsdimLE_iff_asymptoticDim_le] at h ⊢
  exact h.trans (WithTop.coe_le_coe.mpr hmn)

/-- Rescaling a pseudometric space by `α > 0` preserves and reflects `HasAsdimLE n`. -/
theorem hasAsdimLE_withScaledDist_iff {n : ℕ} (α : ℝ) (X : Type*) [Fact (0 < α)]
    [PseudoMetricSpace X] :
    HasAsdimLE n (WithScaledDist α X) ↔ HasAsdimLE n X := by
  rw [hasAsdimLE_iff_hasAsymptoticDimLE, hasAsdimLE_iff_hasAsymptoticDimLE,
    hasAsymptoticDimLE_withScaledDist_iff]

/-- Concrete positive witness: the real line `ℝ` has asymptotic dimension at most `1`. -/
theorem hasAsdimLE_one_real : HasAsdimLE 1 ℝ := by
  rw [hasAsdimLE_iff_asymptoticDim_le, CoarseSpace.asymptoticDim_ofPseudoMetricSpace_real]
  exact le_rfl

/-- Concrete negative witness: the real line `ℝ` does not have asymptotic dimension `0`. -/
theorem not_hasAsdimLE_zero_real : ¬ HasAsdimLE 0 ℝ := by
  rw [hasAsdimLE_iff_hasAsymptoticDimLE,
    ← @CoarseSpace.asymptoticDim_eq_zero_iff ℝ (CoarseSpace.ofPseudoMetricSpace ℝ),
    CoarseSpace.asymptoticDim_ofPseudoMetricSpace_real]
  exact one_ne_zero

/-- Concrete positive witness: the integers `ℤ` have asymptotic dimension at most `1`. -/
theorem hasAsdimLE_one_int : HasAsdimLE 1 ℤ := by
  rw [hasAsdimLE_iff_asymptoticDim_le, CoarseSpace.asymptoticDim_ofPseudoMetricSpace_int]
  exact le_rfl

/-- Concrete negative witness: the integers `ℤ` do not have asymptotic dimension `0`. -/
theorem not_hasAsdimLE_zero_int : ¬ HasAsdimLE 0 ℤ := by
  rw [hasAsdimLE_iff_hasAsymptoticDimLE,
    ← @CoarseSpace.asymptoticDim_eq_zero_iff ℤ (CoarseSpace.ofPseudoMetricSpace ℤ),
    CoarseSpace.asymptoticDim_ofPseudoMetricSpace_int]
  exact one_ne_zero

end AsdimLE

/-! ### 2. Geodesic Spaces, Coarsely Uniform Maps, Dranishnikov's Theorem, and Coarse Embeddings -/

section GeodesicAndCoarseMaps

/-- Exact equivalence between `IsGeodesicMetricSpace X` and `TauCeti.IsGeodesicSpace X`. -/
theorem isGeodesicMetricSpace_iff_tauCeti {X : Type*} [MetricSpace X] :
    IsGeodesicMetricSpace X ↔ TauCeti.IsGeodesicSpace X := by
  rw [isGeodesicMetricSpace_def]
  exact TauCeti.isGeodesicSpace_iff_exists_isometry_Icc.symm

/-- Rescaling a geodesic metric space `X` by `α > 0` yields a geodesic metric space
`WithScaledDist α X`. -/
theorem IsGeodesicMetricSpace.withScaledDist {X : Type*} [MetricSpace X]
    (hX : IsGeodesicMetricSpace X) (α : ℝ) [Fact (0 < α)] :
    IsGeodesicMetricSpace (WithScaledDist α X) := by
  have hgeo : TauCeti.IsGeodesicSpace X := isGeodesicMetricSpace_iff_tauCeti.mp hX
  exact isGeodesicMetricSpace_iff_tauCeti.mpr inferInstance

/-- Concrete positive witness: `ℝ` is a geodesic metric space. -/
theorem isGeodesicMetricSpace_real : IsGeodesicMetricSpace ℝ :=
  isGeodesicMetricSpace_iff_tauCeti.mpr inferInstance

/-- Exact equivalence between `IsAsymptoticallyLipschitz` and `Metric.IsAsymptoticallyLipschitz`. -/
theorem isAsymptoticallyLipschitz_iff_metric {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} :
    IsAsymptoticallyLipschitz f ↔ Metric.IsAsymptoticallyLipschitz f := by
  rw [isAsymptoticallyLipschitz_def, Metric.isAsymptoticallyLipschitz_iff_pos_pos]

/-- Exact equivalence between `IsCoarselyUniform` and `CoarseSpace.IsBornologous` for the
metric coarse structures `CoarseSpace.ofPseudoMetricSpace`. -/
theorem isCoarselyUniform_iff_isBornologous {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} :
    IsCoarselyUniform f ↔
      @CoarseSpace.IsBornologous X Y (CoarseSpace.ofPseudoMetricSpace X)
        (CoarseSpace.ofPseudoMetricSpace Y) f := by
  rw [isCoarselyUniform_def]
  exact CoarseSpace.isBornologous_ofPseudoMetricSpace_iff_exists_monotoneOn.symm

/-- The identity map on any pseudometric space is coarsely uniform. -/
theorem isCoarselyUniform_id {X : Type*} [PseudoMetricSpace X] :
    IsCoarselyUniform (id : X → X) :=
  isCoarselyUniform_iff_isBornologous.mpr
    (@CoarseSpace.IsBornologous.id X (CoarseSpace.ofPseudoMetricSpace X))

/-- **Dranishnikov's theorem**: every coarsely uniform map `f : X → Y` out of a geodesic metric
space `X` into a pseudometric space `Y` is asymptotically Lipschitz. -/
theorem dranishnikov_geodesic_coarselyUniform_isAsymptoticallyLipschitz
    {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y] {f : X → Y}
    (hX : IsGeodesicMetricSpace X) (hf : IsCoarselyUniform f) :
    IsAsymptoticallyLipschitz f := by
  have hgeo : TauCeti.IsGeodesicSpace X := isGeodesicMetricSpace_iff_tauCeti.mp hX
  exact isAsymptoticallyLipschitz_iff_metric.mpr
    (@CoarseSpace.IsBornologous.isAsymptoticallyLipschitz_of_isGeodesicSpace X Y _ _ hgeo f
      (isCoarselyUniform_iff_isBornologous.mp hf))

/-- Dot-notation `Metric.IsAsymptoticallyLipschitz` form of Dranishnikov's theorem for coarsely
uniform maps out of geodesic metric spaces. -/
theorem IsCoarselyUniform.isAsymptoticallyLipschitz_of_isGeodesicMetricSpace
    {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y] {f : X → Y}
    (hf : IsCoarselyUniform f) (hX : IsGeodesicMetricSpace X) :
    Metric.IsAsymptoticallyLipschitz f :=
  isAsymptoticallyLipschitz_iff_metric.mp
    (dranishnikov_geodesic_coarselyUniform_isAsymptoticallyLipschitz hX hf)

/-- Exact equivalence between `IsMetricCoarseEmbedding` and `CoarseSpace.IsCoarseEmbedding`
for the metric coarse structures `CoarseSpace.ofPseudoMetricSpace`. -/
theorem isMetricCoarseEmbedding_iff_isCoarseEmbedding {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} :
    IsMetricCoarseEmbedding f ↔
      @CoarseSpace.IsCoarseEmbedding X Y (CoarseSpace.ofPseudoMetricSpace X)
        (CoarseSpace.ofPseudoMetricSpace Y) f := by
  rw [isMetricCoarseEmbedding_def, isCoarselyUniform_def]
  exact CoarseSpace.isCoarseEmbedding_ofPseudoMetricSpace_iff_exists_monotoneOn.symm

/-- Every metric coarse embedding is coarsely uniform. -/
theorem IsMetricCoarseEmbedding.isCoarselyUniform {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : IsMetricCoarseEmbedding f) :
    IsCoarselyUniform f := by
  rw [isMetricCoarseEmbedding_def] at hf
  exact hf.1

/-- Unit-separation threshold for a metric coarse embedding: there exists `k : ℕ` with `1 ≤ k` such
that `k ≤ dist x y` implies `1 ≤ dist (f x) (f y)`. -/
theorem IsMetricCoarseEmbedding.exists_nat_dist_ge_one {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : IsMetricCoarseEmbedding f) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ x y : X, (k : ℝ) ≤ dist x y → 1 ≤ dist (f x) (f y) :=
  (isMetricCoarseEmbedding_iff_isCoarseEmbedding.mp hf).exists_nat_dist_ge_one

/-- Asymptotic dimension pulls back monotonically along any metric coarse embedding `f : X → Y`. -/
theorem IsMetricCoarseEmbedding.hasAsdimLE {n : ℕ} {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : IsMetricCoarseEmbedding f) (hY : HasAsdimLE n Y) :
    HasAsdimLE n X := by
  rw [hasAsdimLE_iff_hasAsymptoticDimLE] at hY ⊢
  exact @CoarseSpace.IsCoarseEmbedding.hasAsymptoticDimLE X Y
    (CoarseSpace.ofPseudoMetricSpace X) (CoarseSpace.ofPseudoMetricSpace Y) f
    (isMetricCoarseEmbedding_iff_isCoarseEmbedding.mp hf) n hY

end GeodesicAndCoarseMaps

/-! ### 3. Counterexamples to Literal Control-Function Wording -/

section LiteralControlCounterexamples

/-- Literal antitone control-function predicate using `AntitoneOn φ (Set.Ici 0)` ("non-increasing")
together with `Tendsto φ atTop atTop`. -/
def LiteralCoarselyUniform {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) : Prop :=
  ∃ φ : ℝ → ℝ, AntitoneOn φ (Set.Ici 0) ∧ Set.MapsTo φ (Set.Ici 0) (Set.Ici 0) ∧
    Tendsto φ atTop atTop ∧ ∀ x y : X, dist (f x) (f y) ≤ φ (dist x y)

/-- Explicit equational unfolding of `LiteralCoarselyUniform`. -/
theorem literalCoarselyUniform_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) :
    LiteralCoarselyUniform f ↔
      ∃ φ : ℝ → ℝ, AntitoneOn φ (Set.Ici 0) ∧ Set.MapsTo φ (Set.Ici 0) (Set.Ici 0) ∧
        Tendsto φ atTop atTop ∧ ∀ x y : X, dist (f x) (f y) ≤ φ (dist x y) :=
  Iff.rfl

/-- No map `f : X → Y` between pseudometric spaces satisfies `LiteralCoarselyUniform`, since no
function antitone on `[0, ∞)` can tend to `+∞`. -/
theorem not_literalCoarselyUniform {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) : ¬ LiteralCoarselyUniform f := by
  rw [literalCoarselyUniform_def]
  rintro ⟨φ, hanti, _, htop, _⟩
  exact CoarseSpace.not_exists_antitoneOn_tendsto_atTop ⟨φ, hanti, htop⟩

/-- Concrete counterexample on the proper geodesic metric space `ℝ`: even the identity map
`id : ℝ → ℝ` fails `LiteralCoarselyUniform`. -/
theorem not_literalCoarselyUniform_id_real : ¬ LiteralCoarselyUniform (id : ℝ → ℝ) :=
  not_literalCoarselyUniform (id : ℝ → ℝ)

/-- Open-positive-ray variant of the literal antitone control-function condition, restricting
`φ` to `(0, ∞)` and requiring the upper bound only on distinct points `x ≠ y`. -/
def LiteralCoarselyUniformIoi {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) : Prop :=
  ∃ φ : ℝ → ℝ, AntitoneOn φ (Set.Ioi 0) ∧ Set.MapsTo φ (Set.Ioi 0) (Set.Ioi 0) ∧
    Tendsto φ atTop atTop ∧ ∀ x y : X, x ≠ y → dist (f x) (f y) ≤ φ (dist x y)

/-- Explicit equational unfolding of `LiteralCoarselyUniformIoi`. -/
theorem literalCoarselyUniformIoi_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) :
    LiteralCoarselyUniformIoi f ↔
      ∃ φ : ℝ → ℝ, AntitoneOn φ (Set.Ioi 0) ∧ Set.MapsTo φ (Set.Ioi 0) (Set.Ioi 0) ∧
        Tendsto φ atTop atTop ∧ ∀ x y : X, x ≠ y → dist (f x) (f y) ≤ φ (dist x y) :=
  Iff.rfl

/-- No map `f : X → Y` satisfies `LiteralCoarselyUniformIoi`, since no function antitone on
`(0, ∞)` can tend to `+∞`. -/
theorem not_literalCoarselyUniformIoi {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) : ¬ LiteralCoarselyUniformIoi f := by
  rw [literalCoarselyUniformIoi_def]
  rintro ⟨φ, hanti, _, htop, _⟩
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp (htop (Filter.mem_atTop (φ 1 + 1)))
  have h1_mem : (1 : ℝ) ∈ Set.Ioi 0 := mem_Ioi.mpr zero_lt_one
  have ht_mem : max b 1 ∈ Set.Ioi 0 := mem_Ioi.mpr (zero_lt_one.trans_le (le_max_right b 1))
  have hle : φ (max b 1) ≤ φ 1 := hanti h1_mem ht_mem (le_max_right b 1)
  have hge : φ 1 + 1 ≤ φ (max b 1) := hb (max b 1) (le_max_left b 1)
  linarith

/-- Literal single-symbol control-function predicate requiring one non-decreasing function
`φ : ℝ → ℝ` on `[0, ∞)` tending to `+∞` to bound `dist (f x) (f y)` both above and below. -/
def LiteralCoarseEmbeddingSameBound {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) : Prop :=
  ∃ φ : ℝ → ℝ, MonotoneOn φ (Set.Ici 0) ∧ Set.MapsTo φ (Set.Ici 0) (Set.Ici 0) ∧
    Tendsto φ atTop atTop ∧
    (∀ x y : X, dist (f x) (f y) ≤ φ (dist x y)) ∧
    (∀ x y : X, φ (dist x y) ≤ dist (f x) (f y))

/-- Explicit equational unfolding of `LiteralCoarseEmbeddingSameBound`. -/
theorem literalCoarseEmbeddingSameBound_def {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (f : X → Y) :
    LiteralCoarseEmbeddingSameBound f ↔
      ∃ φ : ℝ → ℝ, MonotoneOn φ (Set.Ici 0) ∧ Set.MapsTo φ (Set.Ici 0) (Set.Ici 0) ∧
        Tendsto φ atTop atTop ∧
        (∀ x y : X, dist (f x) (f y) ≤ φ (dist x y)) ∧
        (∀ x y : X, φ (dist x y) ≤ dist (f x) (f y)) :=
  Iff.rfl

/-- The integer floor map `x ↦ (⌊x⌋ : ℤ)` from `ℝ` to `ℤ` is a metric coarse embedding. -/
theorem isMetricCoarseEmbedding_intFloor :
    IsMetricCoarseEmbedding (fun x : ℝ ↦ (⌊x⌋ : ℤ)) := by
  rw [isMetricCoarseEmbedding_def, isCoarselyUniform_def]
  refine ⟨⟨fun t ↦ t + 1,
      fun _ _ _ _ h ↦ by dsimp only; linarith,
      fun t ht ↦ mem_Ici.mpr (by linarith [mem_Ici.mp ht]),
      tendsto_atTop_add_const_right atTop 1 tendsto_id, fun x y ↦ ?_⟩,
    ⟨fun t ↦ max (t - 1) 0,
      fun _ _ _ _ h ↦ max_le_max (sub_le_sub_right h 1) le_rfl,
      fun _ _ ↦ mem_Ici.mpr (le_max_right _ _),
      tendsto_atTop_mono (fun t ↦ le_max_left (t - 1) 0)
        (tendsto_atTop_add_const_right atTop (-1) tendsto_id),
      fun x y ↦ ?_⟩⟩
  · rw [Int.dist_eq, Real.dist_eq, abs_sub_le_iff]
    rcases abs_sub_le_iff.mp (le_rfl : |x - y| ≤ |x - y|) with ⟨hxy₁, hxy₂⟩
    have hx₁ : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
    have hx₂ : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
    have hy₁ : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
    have hy₂ : y < (⌊y⌋ : ℝ) + 1 := Int.lt_floor_add_one y
    constructor <;> linarith
  · refine max_le ?_ dist_nonneg
    rw [Int.dist_eq, Real.dist_eq]
    have hx₁ : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
    have hx₂ : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
    have hy₁ : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
    have hy₂ : y < (⌊y⌋ : ℝ) + 1 := Int.lt_floor_add_one y
    rcases le_total ((⌊x⌋ : ℝ) - (⌊y⌋ : ℝ)) 0 with hle | hge
    · rw [abs_of_nonpos hle]
      exact sub_le_iff_le_add.mpr (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
    · rw [abs_of_nonneg hge]
      exact sub_le_iff_le_add.mpr (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)

/-- The integer floor map `x ↦ (⌊x⌋ : ℤ)` is a `CoarseSpace.IsCoarseEmbedding` between the proper
metric spaces `ℝ` and `ℤ`. -/
theorem isCoarseEmbedding_intFloor :
    @CoarseSpace.IsCoarseEmbedding ℝ ℤ (CoarseSpace.ofPseudoMetricSpace ℝ)
      (CoarseSpace.ofPseudoMetricSpace ℤ) (fun x : ℝ ↦ (⌊x⌋ : ℤ)) :=
  isMetricCoarseEmbedding_iff_isCoarseEmbedding.mp isMetricCoarseEmbedding_intFloor

/-- The floor coarse embedding `x ↦ (⌊x⌋ : ℤ)` fails `LiteralCoarseEmbeddingSameBound`, because
pairs `(0, 1/2)` and `(1/2, 1)` have equal input distance `1/2` in `ℝ` but distinct output
distances `0` and `1` in `ℤ`. -/
theorem not_literalCoarseEmbeddingSameBound_intFloor :
    ¬ LiteralCoarseEmbeddingSameBound (fun x : ℝ ↦ (⌊x⌋ : ℤ)) := by
  rw [literalCoarseEmbeddingSameBound_def]
  rintro ⟨φ, _, _, _, hle, hge⟩
  have hhalf₀ : ⌊(0 : ℝ)⌋ = (0 : ℤ) := Int.floor_zero
  have hhalf₁ : ⌊(1 / 2 : ℝ)⌋ = (0 : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hone : ⌊(1 : ℝ)⌋ = (1 : ℤ) := Int.floor_one
  have hd₁ : dist (0 : ℝ) (1 / 2) = 1 / 2 := by
    rw [Real.dist_eq]; norm_num
  have hd₂ : dist (1 / 2 : ℝ) 1 = 1 / 2 := by
    rw [Real.dist_eq]; norm_num
  have hφ_le_zero : φ (1 / 2) ≤ 0 := by
    have h := hge 0 (1 / 2)
    rw [hd₁, hhalf₀, hhalf₁, dist_self] at h
    exact h
  have hone_le_φ : 1 ≤ φ (1 / 2) := by
    have h := hle (1 / 2) 1
    rw [hd₂, hhalf₁, hone, Int.dist_eq] at h
    norm_num at h
    exact h
  linarith

/-- Combined control-function discrepancy witness between the proper metric spaces `ℝ` and `ℤ` of
asymptotic dimension at most `1`: `x ↦ (⌊x⌋ : ℤ)` satisfies both `IsMetricCoarseEmbedding` and
`CoarseSpace.IsCoarseEmbedding`, yet refutes `LiteralCoarseEmbeddingSameBound`. -/
theorem isCoarseEmbedding_intFloor_and_not_literalSameBound :
    IsMetricCoarseEmbedding (fun x : ℝ ↦ (⌊x⌋ : ℤ)) ∧
    @CoarseSpace.IsCoarseEmbedding ℝ ℤ (CoarseSpace.ofPseudoMetricSpace ℝ)
      (CoarseSpace.ofPseudoMetricSpace ℤ) (fun x : ℝ ↦ (⌊x⌋ : ℤ)) ∧
    ¬ LiteralCoarseEmbeddingSameBound (fun x : ℝ ↦ (⌊x⌋ : ℤ)) :=
  ⟨isMetricCoarseEmbedding_intFloor, isCoarseEmbedding_intFloor,
    not_literalCoarseEmbeddingSameBound_intFloor⟩

end LiteralControlCounterexamples

/-! ### 4. Unit-Scale Bounded Geometry and Concrete Witnesses -/

section BoundedGeometryAtOne

/-- Guarded `Set.ncard` characterization of `HasBoundedGeometryAtOne`: every `1`-separated
subset `A ⊆ Metric.ball x R` (`R > 0`) is finite and satisfies `A.ncard ≤ C`. -/
theorem hasBoundedGeometryAtOne_iff_ncard {X : Type*} [PseudoMetricSpace X] :
    HasBoundedGeometryAtOne X ↔
      ∀ R : ℝ, 0 < R → ∃ C : ℕ, ∀ (x : X) (A : Set X),
        A ⊆ Metric.ball x R → Metric.IsSeparatedBy 1 A → A.Finite ∧ A.ncard ≤ C := by
  simp_rw [hasBoundedGeometryAtOne_def, Set.encard_le_coe_iff_finite_ncard_le]

/-- Unit-scale bounded geometry pulls back along any isometric embedding `f : X → Y`. -/
theorem HasBoundedGeometryAtOne.of_isometry {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hY : HasBoundedGeometryAtOne Y) (hf : Isometry f) :
    HasBoundedGeometryAtOne X := by
  rw [hasBoundedGeometryAtOne_def] at hY ⊢
  intro R hR
  obtain ⟨C, hC⟩ := hY R hR
  refine ⟨C, fun x A hA hsep ↦ ?_⟩
  have himg_sub : f '' A ⊆ Metric.ball (f x) R := by
    rintro _ ⟨a, ha, rfl⟩
    rw [mem_ball, hf.dist_eq]
    exact mem_ball.mp (hA ha)
  have himg_sep : IsSeparatedBy 1 (f '' A) := by
    rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ hne
    rw [hf.dist_eq]
    exact hsep ha₁ ha₂ (fun h ↦ hne (congrArg f h))
  have hinj : InjOn f A := fun a₁ ha₁ a₂ ha₂ heq ↦ by
    by_contra hne
    have h1 : (1 : ℝ) ≤ dist a₁ a₂ := hsep ha₁ ha₂ hne
    rw [← hf.dist_eq, heq, dist_self] at h1
    linarith
  rw [← hinj.encard_image]
  exact hC (f x) (f '' A) himg_sub himg_sep

/-- Unit-scale bounded geometry implies coarse bounded geometry
`@CoarseSpace.HasBoundedGeometry X (CoarseSpace.ofPseudoMetricSpace X)` via a maximal
`1`-separated net. -/
theorem HasBoundedGeometryAtOne.toCoarseHasBoundedGeometry {X : Type*} [PseudoMetricSpace X]
    (hX : HasBoundedGeometryAtOne X) :
    @CoarseSpace.HasBoundedGeometry X (CoarseSpace.ofPseudoMetricSpace X) := by
  rw [hasBoundedGeometryAtOne_def] at hX
  obtain ⟨B, _, hB_sep, hB_cov, _⟩ :=
    Metric.exists_maximal_isSeparatedBy (C := (Set.univ : Set X)) zero_lt_one
  refine (@CoarseSpace.hasBoundedGeometry_iff X (CoarseSpace.ofPseudoMetricSpace X)).mpr
    ⟨B, ?_, ?_⟩
  · refine CoarseSpace.isCoarselyDense_ofPseudoMetricSpace_iff.mpr ⟨1, zero_le_one, fun x ↦ ?_⟩
    obtain ⟨b, hbB, hxb⟩ := mem_iUnion₂.mp (hB_cov (mem_univ x))
    exact ⟨b, hbB, (dist_comm b x ▸ mem_ball.mp hxb).le⟩
  · refine CoarseSpace.isUniformlyLocallyFiniteSet_ofPseudoMetricSpace_iff.mpr fun R ↦ ?_
    obtain ⟨C, hC⟩ := hX (max R 0 + 1) (by positivity)
    refine ⟨C, fun x ↦ Set.encard_le_coe_iff_finite_ncard_le.mp ?_⟩
    refine hC x {y ∈ B | dist x y ≤ R} ?_ (fun a ha b hb hne ↦ hB_sep ha.1 hb.1 hne)
    intro y hy
    rw [mem_ball, dist_comm]
    have hR : dist x y ≤ max R 0 := hy.2.trans (le_max_left R 0)
    linarith

/-- Concrete positive witness: the real line `ℝ` satisfies `HasBoundedGeometryAtOne`. -/
theorem hasBoundedGeometryAtOne_real : HasBoundedGeometryAtOne ℝ := by
  rw [hasBoundedGeometryAtOne_def]
  intro R hR
  let N : ℕ := ⌈R⌉₊
  refine ⟨2 * N + 1, fun x A hA hsep ↦ ?_⟩
  let I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let φ : ℝ → ℤ := fun a ↦ ⌊a - x⌋
  have hmaps : MapsTo φ A (I : Set ℤ) := by
    intro a ha
    have hlt : |a - x| < (N : ℝ) :=
      (Real.dist_eq a x ▸ mem_ball.mp (hA ha)).trans_le (Nat.le_ceil R)
    rcases abs_lt.mp hlt with ⟨hlo, hhi⟩
    rw [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨Int.le_floor.mpr (by push_cast; linarith), ?_⟩
    have hfl_lt : (⌊a - x⌋ : ℝ) < ((N : ℤ) : ℝ) := by
      push_cast
      exact (Int.floor_le (a - x)).trans_lt hhi
    exact (Int.cast_lt.mp hfl_lt).le
  have hinj : InjOn φ A := by
    intro a₁ ha₁ a₂ ha₂ heq
    by_contra hne
    have hge : (1 : ℝ) ≤ |a₁ - a₂| := Real.dist_eq a₁ a₂ ▸ hsep ha₁ ha₂ hne
    have h₁_lo : (⌊a₁ - x⌋ : ℝ) ≤ a₁ - x := Int.floor_le (a₁ - x)
    have h₁_hi : a₁ - x < (⌊a₁ - x⌋ : ℝ) + 1 := Int.lt_floor_add_one (a₁ - x)
    have h₂_lo : (⌊a₂ - x⌋ : ℝ) ≤ a₂ - x := Int.floor_le (a₂ - x)
    have h₂_hi : a₂ - x < (⌊a₂ - x⌋ : ℝ) + 1 := Int.lt_floor_add_one (a₂ - x)
    have heq' : (⌊a₁ - x⌋ : ℝ) = (⌊a₂ - x⌋ : ℝ) := congrArg Int.cast heq
    have hlt : |a₁ - a₂| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hcard : I.card = 2 * N + 1 := by
    rw [Int.card_Icc]
    omega
  calc
    A.encard ≤ (I : Set ℤ).encard := encard_le_encard_of_injOn hmaps hinj
    _ = (I.card : ℕ∞) := encard_coe_eq_coe_finsetCard I
    _ = ((2 * N + 1 : ℕ) : ℕ∞) := by rw [hcard]

/-- Concrete discrete positive witness: the integer metric space `ℤ` satisfies
`HasBoundedGeometryAtOne`. -/
theorem hasBoundedGeometryAtOne_int : HasBoundedGeometryAtOne ℤ :=
  hasBoundedGeometryAtOne_real.of_isometry (Isometry.of_dist_eq fun m n ↦ (Int.dist_eq m n).symm)

/-- Infinite-dimensional negative witness: the Banach space `ℕ →ᵇ ℝ` (`ℓ^∞(ℕ)`) fails
`HasBoundedGeometryAtOne`. -/
theorem not_hasBoundedGeometryAtOne_bcf : ¬ HasBoundedGeometryAtOne (ℕ →ᵇ ℝ) := by
  rw [hasBoundedGeometryAtOne_iff_ncard]
  intro h
  obtain ⟨C, hC⟩ := h 2 zero_lt_two
  exact not_exists_nat_ncard_le_of_isSeparatedBy_closedBall_bcf
    ⟨C, fun A hA hsep ↦ hC 0 A (hA.trans (closedBall_subset_ball one_lt_two)) hsep⟩

end BoundedGeometryAtOne

end Papers.arxiv_2211_10761

end
