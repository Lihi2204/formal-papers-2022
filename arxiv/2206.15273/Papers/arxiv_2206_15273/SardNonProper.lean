module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse van Oostrum, Johannes Müller, Nihat
   Ay, "Invariance Properties of the Natural Gradient in Overparametrised Systems",
   arXiv:2206.15273 (v1), https://arxiv.org/abs/2206.15273, DOI:
   https://doi.org/10.1007/s41884-022-00067-9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_15273.Projection
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Sard.Basic

import PaperLib.Analysis.Real.CardanoCubic
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Intrinsic Submanifold Gradient and Sard's Theorem for Non-Proper Points

This module formalizes the intrinsic Riemannian gradient identification on `Smooth(M)`
(Definition 1, Eq. (2)) and Section 4 (*Occurrence of non-proper points*, Proposition 1,
lines 637–652) of van Oostrum, Müller, and Ay (`arXiv:2206.15273v1`), *Invariance Properties of
the Natural Gradient in Overparametrised Systems*:

1. **Openness of the non-singular parameter locus**: Taking the union `U = ⋃ p ∈ Smooth(M), U_p`
   of local embedded-submanifold neighborhoods, we show `U ∩ M = Smooth(M)`, so the parameter
   preimage `Ξ ∩ φ ⁻¹' Smooth(M)` is open in `Fin d → ℝ`
   (`exists_isOpen_inter_eq_nonSingularPoints`, `isOpen_inter_preimage_nonSingularPoints`).
2. **Intrinsic tangent space and Riemannian gradient of `Smooth(M)`**: At every `p ∈ Smooth(M)`,
   the intrinsic tangent subspace `T_p M` equals `T_p Smooth(M)`
   (`submanifoldTangentSubspace_eq_of_mem_nonSingularPoints_embedded`), and when `S` is a
   `k`-dimensional smooth embedded submanifold (or `S = Smooth(M)` with an induced `k`-dimensional
   smooth manifold structure making `Subtype.val : S → Z` a smooth embedding), `T_p S` equals the
   range of the differential of the subtype inclusion
   (`range_mfderiv_subtypeVal_eq_submanifoldTangentSubspace`,
   `range_mfderiv_subtypeVal_eq_submanifoldTangentSubspace_of_nonSingularPoints`). Equipping
   `S` (`U ∩ M = S` with `U` open) with the pullback Riemannian metric, the pushforward of the
   intrinsic Riemannian gradient of `L ∘ Subtype.val` equals `naturalGrad 𝓘(ℝ, E) M L p.1`
   (`mfderiv_subtypeVal_mgradient_pullback_eq_naturalGrad`).
3. **Properness as regularity and Sard's theorem (Proposition 1)**: Following the paper's
   fixed-dimension measure-zero definition (line 639), `Smooth(M)` being a manifold is modeled
   with a uniform dimension `k`. A parameter point `x ∈ Ξ ∩ φ ⁻¹' Smooth(M)` is proper for `φ` if
   and only if it is a regular point of the restricted smooth map
   `φ_S : Ξ ∩ φ ⁻¹' Smooth(M) → Smooth(M)` (`isProperAt_iff_isRegularPoint_restrict`). Applying
   Sard's theorem (`ContMDiff.isNullSet_image_criticalPoints`) shows that the image of the
   non-proper points has measure zero in `Smooth(M)` for any induced `k`-dimensional smooth
   embedding (`isNullSet_image_not_isProperAt_of_smoothEmbedding`) and hence whenever `Smooth(M)`
   is a `k`-dimensional embedded submanifold (`isNullSet_image_not_isProperAt`), and likewise for
   points where `dφ_ξ(∇̃_ξ L) ≠ grad_{φ(ξ)}^M L`
   (`isNullSet_image_naturalParamGradOnModel_ne_naturalGrad_of_smoothEmbedding`,
   `isNullSet_image_naturalParamGradOnModel_ne_naturalGrad`).
4. **Mixed-dimension stratum decomposition**: Without assuming a single uniform dimension for
   `Smooth(M)`, `nonSingularPointsDim` decomposes `Smooth(M)` into its pure `k`-dimensional strata
   (`nonSingularPoints_eq_iUnion_nonSingularPointsDim`), each of which is unconditionally a
   `k`-dimensional smooth embedded submanifold of `Z` (`isEmbeddedSubmanifold_nonSingularPointsDim`)
   on which the images of non-proper points and points where `dφ_ξ(∇̃_ξ L) ≠ grad_{φ(ξ)}^M L` have
   `k`-dimensional measure zero (`isNullSet_image_not_isProperAt_nonSingularPointsDim`,
   `isNullSet_image_naturalParamGradOnModel_ne_naturalGrad_nonSingularPointsDim`); constant
   tangent dimension `k` forces `Smooth(M)` itself to be a `k`-dimensional embedded submanifold
   (`isEmbeddedSubmanifold_nonSingularPoints_of_const_finrank`). We also record an unconditional
   cubic non-properness witness `witness_sardNonProper_cubic` on `ℝ²` exhibiting both proper
   (`ξ₁ = 1`) and non-proper (`ξ₀ = 0`) points mapping into `Smooth(M)` whose non-proper image
   is a non-empty null set.

## Main declarations

- `exists_isOpen_inter_eq_nonSingularPoints`
- `isOpen_inter_preimage_nonSingularPoints`
- `submanifoldTangentSubspace_eq_of_mem_nonSingularPoints_embedded`
- `nonSingularPointsDim`, `nonSingularPoints_eq_iUnion_nonSingularPointsDim`,
  `exists_isOpen_inter_eq_nonSingularPointsDim`, `isOpen_inter_preimage_nonSingularPointsDim`,
  `submanifoldTangentSubspace_eq_of_mem_nonSingularPointsDim`
- `range_mfderiv_subtypeVal_eq_submanifoldTangentSubspace`
- `range_mfderiv_subtypeVal_eq_submanifoldTangentSubspace_of_nonSingularPoints`
- `mfderiv_subtypeVal_mgradient_pullback_eq_naturalGrad`
- `isProperAt_iff_isRegularPoint_restrict`
- `isNullSet_image_not_isProperAt_of_smoothEmbedding`
- `isNullSet_image_not_isProperAt`
- `isNullSet_image_naturalParamGradOnModel_ne_naturalGrad_of_smoothEmbedding`
- `isNullSet_image_naturalParamGradOnModel_ne_naturalGrad`
- `isEmbeddedSubmanifold_nonSingularPointsDim`,
  `isEmbeddedSubmanifold_nonSingularPoints_of_const_finrank`,
  `isNullSet_image_not_isProperAt_nonSingularPointsDim`,
  `isNullSet_image_naturalParamGradOnModel_ne_naturalGrad_nonSingularPointsDim`
- `witness_sardNonProper_cubic`
-/

public section

open Bundle Function Manifold Matrix Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2206_15273

/-! ### Openness of the non-singular parameter locus and tangent-space identification -/

section OpenLocusAndTangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z]

/-- For every subset `M ⊆ Z`, the union `U = ⋃ p ∈ nonSingularPoints I M, U_p` of local
embedded-submanifold neighborhoods is open in `Z` and satisfies `U ∩ M = nonSingularPoints I M`. -/
theorem exists_isOpen_inter_eq_nonSingularPoints (M : Set Z) :
    ∃ U : Set Z, IsOpen U ∧ U ∩ M = nonSingularPoints I M := by
  classical
  choose U k hU hpU hsub using fun p : nonSingularPoints I M ↦ p.2.2
  refine ⟨⋃ p : nonSingularPoints I M, U p, isOpen_iUnion hU, ?_⟩
  ext q
  simp only [mem_inter_iff, mem_iUnion]
  refine ⟨?_, fun hq ↦ ⟨⟨⟨q, hq⟩, hpU ⟨q, hq⟩⟩, hq.1⟩⟩
  rintro ⟨⟨p, hqp⟩, hqM⟩
  exact ⟨hqM, U p, k p, hU p, hqp, hsub p⟩

/-- If `Ξ ⊆ Fin d → ℝ` is open and `φ : (Fin d → ℝ) → Z` is smooth on `Ξ`, then the parameter
locus `Ξ ∩ φ ⁻¹' nonSingularPoints I (φ '' Ξ)` of points mapped into `Smooth(M)` is open in
`Fin d → ℝ`. -/
theorem isOpen_inter_preimage_nonSingularPoints {d : ℕ} {Ξ : Set (Fin d → ℝ)}
    (hΞ : IsOpen Ξ) {φ : (Fin d → ℝ) → Z}
    (hφ : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) I ∞ φ Ξ) :
    IsOpen (Ξ ∩ φ ⁻¹' nonSingularPoints I (φ '' Ξ)) := by
  obtain ⟨U, hU, hUM⟩ := exists_isOpen_inter_eq_nonSingularPoints I (φ '' Ξ)
  have hpre : Ξ ∩ φ ⁻¹' nonSingularPoints I (φ '' Ξ) = Ξ ∩ φ ⁻¹' U := by
    ext ξ
    simp only [mem_inter_iff, mem_preimage]
    refine ⟨fun ⟨hξ, hφξ⟩ ↦ ⟨hξ, ?_⟩, fun ⟨hξ, hφξ⟩ ↦ ⟨hξ, ?_⟩⟩
    · have hmem : φ ξ ∈ U ∩ (φ '' Ξ) := by rwa [hUM]
      exact hmem.1
    · rw [← hUM]
      exact ⟨hφξ, ⟨ξ, hξ, rfl⟩⟩
  rw [hpre]
  exact hφ.continuousOn.isOpen_inter_preimage hΞ hU

/-- At any non-singular point `p ∈ nonSingularPoints I M` of a subset `M ⊆ Z` in a boundaryless
manifold, the intrinsic tangent subspace of `M` agrees with that of `nonSingularPoints I M`. -/
theorem submanifoldTangentSubspace_eq_of_mem_nonSingularPoints_embedded [I.Boundaryless]
    {M : Set Z} {p : Z} (hp : p ∈ nonSingularPoints I M) :
    Manifold.submanifoldTangentSubspace I M p =
      Manifold.submanifoldTangentSubspace I (nonSingularPoints I M) p := by
  obtain ⟨U, k, hU, hpU, hsub, hTM⟩ := submanifoldTangentSubspace_eq_of_mem_nonSingularPoints I hp
  have hset : nonSingularPoints I M ∩ U = U ∩ M := by
    ext q
    simp only [mem_inter_iff]
    exact ⟨fun ⟨hqS, hqU⟩ ↦ ⟨hqU, hqS.1⟩,
      fun ⟨hqU, hqM⟩ ↦ ⟨⟨hqM, U, k, hU, hqU, hsub⟩, hqU⟩⟩
  rw [hTM, ← hset, Manifold.submanifoldTangentSubspace_inter_isOpen hU hpU]

/-- The `k`-dimensional stratum of `Smooth(M)`: points `p ∈ M` around which `M` is locally a
`k`-dimensional smooth embedded submanifold of `Z`. -/
@[expose] def nonSingularPointsDim (M : Set Z) (k : ℕ) : Set Z :=
  {p ∈ M | ∃ U : Set Z, IsOpen U ∧ p ∈ U ∧ Manifold.IsEmbeddedSubmanifold I ∞ k (U ∩ M)}

@[simp] theorem mem_nonSingularPointsDim_iff {M : Set Z} {k : ℕ} {p : Z} :
    p ∈ nonSingularPointsDim I M k ↔
      p ∈ M ∧ ∃ U : Set Z, IsOpen U ∧ p ∈ U ∧ Manifold.IsEmbeddedSubmanifold I ∞ k (U ∩ M) :=
  Iff.rfl

/-- Every pure-dimensional stratum lies inside `Smooth(M)`. -/
theorem nonSingularPointsDim_subset_nonSingularPoints (M : Set Z) (k : ℕ) :
    nonSingularPointsDim I M k ⊆ nonSingularPoints I M :=
  fun _ ⟨hpM, U, hU, hpU, hsub⟩ ↦ ⟨hpM, U, k, hU, hpU, hsub⟩

/-- `Smooth(M)` is the union of its pure-dimensional strata `nonSingularPointsDim I M k`. -/
theorem nonSingularPoints_eq_iUnion_nonSingularPointsDim (M : Set Z) :
    nonSingularPoints I M = ⋃ k : ℕ, nonSingularPointsDim I M k := by
  ext p
  simp only [mem_nonSingularPoints_iff, mem_iUnion, mem_nonSingularPointsDim_iff]
  exact ⟨fun ⟨hpM, U, k, hU, hpU, hsub⟩ ↦ ⟨k, hpM, U, hU, hpU, hsub⟩,
    fun ⟨k, hpM, U, hU, hpU, hsub⟩ ↦ ⟨hpM, U, k, hU, hpU, hsub⟩⟩

/-- For every `k`, the `k`-dimensional stratum `nonSingularPointsDim I M k` is the intersection
of `M` with an open subset of `Z`. -/
theorem exists_isOpen_inter_eq_nonSingularPointsDim (M : Set Z) (k : ℕ) :
    ∃ U : Set Z, IsOpen U ∧ U ∩ M = nonSingularPointsDim I M k := by
  classical
  choose U hU hpU hsub using fun p : nonSingularPointsDim I M k ↦ p.2.2
  refine ⟨⋃ p : nonSingularPointsDim I M k, U p, isOpen_iUnion hU, ?_⟩
  ext q
  simp only [mem_inter_iff, mem_iUnion]
  refine ⟨?_, fun hq ↦ ⟨⟨⟨q, hq⟩, hpU ⟨q, hq⟩⟩, hq.1⟩⟩
  rintro ⟨⟨p, hqp⟩, hqM⟩
  exact ⟨hqM, U p, hU p, hqp, hsub p⟩

/-- If `Ξ ⊆ Fin d → ℝ` is open and `φ : (Fin d → ℝ) → Z` is smooth on `Ξ`, then the parameter
preimage `Ξ ∩ φ ⁻¹' nonSingularPointsDim I (φ '' Ξ) k` of the `k`-dimensional stratum is open in
`Fin d → ℝ`. -/
theorem isOpen_inter_preimage_nonSingularPointsDim {d : ℕ} {Ξ : Set (Fin d → ℝ)}
    (hΞ : IsOpen Ξ) {φ : (Fin d → ℝ) → Z}
    (hφ : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) I ∞ φ Ξ) (k : ℕ) :
    IsOpen (Ξ ∩ φ ⁻¹' nonSingularPointsDim I (φ '' Ξ) k) := by
  obtain ⟨U, hU, hUM⟩ := exists_isOpen_inter_eq_nonSingularPointsDim I (φ '' Ξ) k
  have hpre : Ξ ∩ φ ⁻¹' nonSingularPointsDim I (φ '' Ξ) k = Ξ ∩ φ ⁻¹' U := by
    ext ξ
    simp only [mem_inter_iff, mem_preimage]
    refine ⟨fun ⟨hξ, hφξ⟩ ↦ ⟨hξ, ?_⟩, fun ⟨hξ, hφξ⟩ ↦ ⟨hξ, ?_⟩⟩
    · have hmem : φ ξ ∈ U ∩ (φ '' Ξ) := by rwa [hUM]
      exact hmem.1
    · rw [← hUM]
      exact ⟨hφξ, ⟨ξ, hξ, rfl⟩⟩
  rw [hpre]
  exact hφ.continuousOn.isOpen_inter_preimage hΞ hU

/-- At any point `p` of the `k`-dimensional stratum `nonSingularPointsDim I M k` in a boundaryless
manifold, the intrinsic tangent subspace of `M` agrees with that of the stratum. -/
theorem submanifoldTangentSubspace_eq_of_mem_nonSingularPointsDim [I.Boundaryless]
    {M : Set Z} {k : ℕ} {p : Z} (hp : p ∈ nonSingularPointsDim I M k) :
    Manifold.submanifoldTangentSubspace I M p =
      Manifold.submanifoldTangentSubspace I (nonSingularPointsDim I M k) p := by
  obtain ⟨U, hU, hUM⟩ := exists_isOpen_inter_eq_nonSingularPointsDim I M k
  have hpU : p ∈ U := (hUM ▸ hp).1
  have hset : M ∩ U = nonSingularPointsDim I M k := by rwa [inter_comm]
  rw [← hset, Manifold.submanifoldTangentSubspace_inter_isOpen hU hpU]

end OpenLocusAndTangent

/-! ### Differential range and intrinsic Riemannian gradient on embedded submanifolds -/

section InducedSubmanifoldTangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ, E) ∞ Z]

omit [FiniteDimensional ℝ E] in
private theorem range_mfderiv_subtypeVal_le_submanifoldTangentSubspace
    (k : ℕ) {S : Set Z} [ChartedSpace (Fin k → ℝ) S] [IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ S]
    (hEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) ∞ (Subtype.val : S → Z))
    (p : S) :
    LinearMap.range
        (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (Subtype.val : S → Z) p).toLinearMap ≤
      Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) S p.1 := by
  rintro _ ⟨v, rfl⟩
  let e := extChartAt 𝓘(ℝ, Fin k → ℝ) p
  let v₀ : Fin k → ℝ := v
  let g : (Fin k → ℝ) → E :=
    extChartAt 𝓘(ℝ, E) p.1 ∘ (Subtype.val : S → Z) ∘ e.symm
  have hleft_p : e.symm (e p) = p :=
    e.left_inv (mem_extChartAt_source (I := 𝓘(ℝ, Fin k → ℝ)) p)
  have he_symm_cd : ContMDiffAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ) ∞ e.symm (e p) :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, Fin k → ℝ)) (x := p)).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, Fin k → ℝ)) p).mem_nhds
        (mem_extChartAt_target (I := 𝓘(ℝ, Fin k → ℝ)) p))
  have he_symm_md : MDifferentiableAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ) e.symm (e p) :=
    he_symm_cd.mdifferentiableAt (by simp)
  have hval_md : MDifferentiableAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E)
      (Subtype.val : S → Z) (e.symm (e p)) := by
    rw [hleft_p]
    exact (hEmb.contMDiff p).mdifferentiableAt (by simp)
  have he_symm_has : HasMFDerivAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ) e.symm (e p)
      (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Fin k → ℝ) p)) := by
    have h1 := mfderivWithin_range_extChartAt_symm (I := 𝓘(ℝ, Fin k → ℝ)) (x := p)
    rw [(𝓘(ℝ, Fin k → ℝ)).range_eq_univ, mfderivWithin_univ] at h1
    have hmd : MDifferentiableAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ) e.symm (e p) :=
      he_symm_cd.mdifferentiableAt (by simp)
    have hhas := hmd.hasMFDerivAt
    rwa [h1] at hhas
  have hval_has : HasMFDerivAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (Subtype.val : S → Z) (e.symm (e p))
      (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (Subtype.val : S → Z) p) := by
    rw [hleft_p]
    exact ((hEmb.contMDiff p).mdifferentiableAt (by simp)).hasMFDerivAt
  have heZ_has : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p.1)
      ((Subtype.val : S → Z) (e.symm (e p)))
      (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) p.1)) := by
    rw [hleft_p]
    have hmd := mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) (mem_chart_source E p.1)
    have hhas := hmd.hasMFDerivAt
    rwa [mfderiv_extChartAt_self] at hhas
  have hcomp := heZ_has.comp (e p) (hval_has.comp (e p) he_symm_has)
  let γ : ℝ → E := fun t ↦ g (e p + t • v₀)
  have hc : HasDerivAt (fun t : ℝ ↦ e p + t • v₀) v₀ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v₀).const_add (e p)
  have hγ_deriv : HasDerivAt γ
      (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (Subtype.val : S → Z) p v) 0 := by
    have hfd0 := hcomp.hasFDerivAt
    rw [← add_zero (e p), ← zero_smul ℝ v₀] at hfd0
    exact hfd0.comp_hasDerivAt 0 hc
  have htarget_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), e p + t • v₀ ∈ e.target := by
    have h0 : e p + (0 : ℝ) • v₀ ∈ e.target := by
      rw [zero_smul, add_zero]
      exact mem_extChartAt_target (I := 𝓘(ℝ, Fin k → ℝ)) p
    exact hc.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, Fin k → ℝ)) p).mem_nhds h0)
  have hsrc_nhds : ∀ᶠ t in 𝓝 (0 : ℝ),
      ((Subtype.val : S → Z) ∘ e.symm) (e p + t • v₀) ∈ (extChartAt 𝓘(ℝ, E) p.1).source := by
    have hcont : ContinuousAt (((Subtype.val : S → Z) ∘ e.symm) ∘
        fun t : ℝ ↦ e p + t • v₀) 0 :=
      ContinuousAt.comp (g := (Subtype.val : S → Z) ∘ e.symm)
        (by rw [zero_smul, add_zero]; exact (hval_md.comp (e p) he_symm_md).continuousAt)
        hc.continuousAt
    refine hcont.preimage_mem_nhds ?_
    simp only [Function.comp_apply, zero_smul, add_zero, hleft_p]
    exact extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) p.1
  have hcone := hγ_deriv.mem_tangentConeAt
    (S := extChartAt 𝓘(ℝ, E) p.1 '' (S ∩ (extChartAt 𝓘(ℝ, E) p.1).source))
    ((htarget_nhds.and hsrc_nhds).mono fun t ⟨_, hsrc⟩ ↦
      ⟨((Subtype.val : S → Z) ∘ e.symm) (e p + t • v₀),
        ⟨(e.symm (e p + t • v₀)).2, hsrc⟩, rfl⟩)
  have hγ0 : γ 0 = extChartAt 𝓘(ℝ, E) p.1 p.1 := by
    simp only [γ, g, Function.comp_apply, zero_smul, add_zero, hleft_p]
  rw [hγ0] at hcone
  rw [Manifold.submanifoldTangentSubspace_def]
  exact Submodule.subset_span (R := ℝ) (M := E) hcone

/-- For a `k`-dimensional smooth embedded submanifold `S ⊆ Z` endowed with an induced smooth
manifold structure modeled on `Fin k → ℝ` for which `Subtype.val : S → Z` is a smooth embedding,
the range of `mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (Subtype.val : S → Z) p` equals the intrinsic
tangent subspace `Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) S p.1` at every point `p : S`. -/
theorem range_mfderiv_subtypeVal_eq_submanifoldTangentSubspace
    (k : ℕ) {S : Set Z} [ChartedSpace (Fin k → ℝ) S] [IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ S]
    (hS : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) ∞ k S)
    (hEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) ∞ (Subtype.val : S → Z))
    (p : S) :
    LinearMap.range
        (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (Subtype.val : S → Z) p).toLinearMap =
      Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) S p.1 := by
  refine Submodule.eq_of_le_of_finrank_eq
    (range_mfderiv_subtypeVal_le_submanifoldTangentSubspace k hEmb p) ?_
  have hinj : Injective (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (Subtype.val : S → Z) p) :=
    hEmb.isImmersion.mfderiv_injective (by simp) p
  have hfin_ts : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin k → ℝ) p) = k :=
    Module.finrank_fin_fun ℝ
  rw [LinearMap.finrank_range_of_inj hinj, hfin_ts,
    hS.finrank_submanifoldTangentSubspace (by simp) p.2]

/-- For `S = nonSingularPoints 𝓘(ℝ, E) M` endowed with any induced `k`-dimensional smooth manifold
structure modeled on `Fin k → ℝ` for which `Subtype.val : S → Z` is a smooth embedding, the range
of `mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (Subtype.val : S → Z) p` equals the intrinsic tangent subspace
`Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) S p.1` at every point `p : S` (without assuming a
separate global `IsEmbeddedSubmanifold` witness). -/
theorem range_mfderiv_subtypeVal_eq_submanifoldTangentSubspace_of_nonSingularPoints
    (k : ℕ) (M : Set Z)
    [ChartedSpace (Fin k → ℝ) (nonSingularPoints 𝓘(ℝ, E) M)]
    [IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ (nonSingularPoints 𝓘(ℝ, E) M)]
    (hEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) ∞
      (Subtype.val : nonSingularPoints 𝓘(ℝ, E) M → Z))
    (p : nonSingularPoints 𝓘(ℝ, E) M) :
    LinearMap.range
        (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E)
          (Subtype.val : nonSingularPoints 𝓘(ℝ, E) M → Z) p).toLinearMap =
      Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) (nonSingularPoints 𝓘(ℝ, E) M) p.1 := by
  let S := nonSingularPoints 𝓘(ℝ, E) M
  have hle := range_mfderiv_subtypeVal_le_submanifoldTangentSubspace k hEmb p
  have hinj : Injective (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (Subtype.val : S → Z) p) :=
    hEmb.isImmersion.mfderiv_injective (by simp) p
  have hfin_ts : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin k → ℝ) p) = k :=
    Module.finrank_fin_fun ℝ
  have hk_le_finrank :
      k ≤ Module.finrank ℝ (Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) S p.1) := by
    have hmono := Submodule.finrank_mono hle
    rwa [LinearMap.finrank_range_of_inj hinj, hfin_ts] at hmono
  obtain ⟨U, kp, hU, hpU, hsub⟩ := p.2.2
  have hUM_eq : U ∩ M = S ∩ U := by
    ext q
    simp only [mem_inter_iff]
    exact ⟨fun ⟨hqU, hqM⟩ ↦ ⟨⟨hqM, U, kp, hU, hqU, hsub⟩, hqU⟩,
      fun ⟨hqS, hqU⟩ ↦ ⟨hqU, hqS.1⟩⟩
  have hfin_tan : Module.finrank ℝ (Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) S p.1) = kp := by
    rw [← Manifold.submanifoldTangentSubspace_inter_isOpen hU hpU, ← hUM_eq]
    exact hsub.finrank_submanifoldTangentSubspace (by simp) ⟨hpU, p.2.1⟩
  obtain ⟨_, hcharts⟩ := (Manifold.isEmbeddedSubmanifold_iff 𝓘(ℝ, E) ∞ kp (U ∩ M)).mp hsub
  obtain ⟨e, hp_e, hslice, he_cd, hesymm_cd⟩ := hcharts p.1 ⟨hpU, p.2.1⟩
  let zeroTail : Fin (Module.finrank ℝ E - kp) → ℝ := 0
  let ι₀ : (Fin kp → ℝ) → (Fin kp → ℝ) × (Fin (Module.finrank ℝ E - kp) → ℝ) :=
    fun x ↦ (x, zeroTail)
  have hι₀_cont : Continuous ι₀ := continuous_id.prodMk continuous_const
  have hι₀_cd : ContDiff ℝ ∞ ι₀ := contDiff_id.prodMk contDiff_const
  let W₁ : Set (Fin kp → ℝ) := ι₀ ⁻¹' e.target
  have hW₁_open : IsOpen W₁ := e.open_target.preimage hι₀_cont
  have hesymm_cont : ContinuousOn (fun x : Fin kp → ℝ ↦ e.symm (ι₀ x)) W₁ :=
    e.continuousOn_symm.comp hι₀_cont.continuousOn (fun _ hx ↦ hx)
  let W : Set (Fin kp → ℝ) := W₁ ∩ (fun x : Fin kp → ℝ ↦ e.symm (ι₀ x)) ⁻¹' U
  have hW_open : IsOpen W := hesymm_cont.isOpen_inter_preimage hW₁_open hU
  let W_opens : TopologicalSpace.Opens (Fin kp → ℝ) := ⟨W, hW_open⟩
  have hx₀_W₁ : (e p.1).1 ∈ W₁ := by
    have h2 : (e p.1).2 = 0 := (hslice p.1 hp_e).mp ⟨hpU, p.2.1⟩
    change ((e p.1).1, zeroTail) ∈ e.target
    have heq : ((e p.1).1, zeroTail) = e p.1 := Prod.ext rfl h2.symm
    rw [heq]
    exact e.map_source hp_e
  have hx₀_U : e.symm (ι₀ (e p.1).1) ∈ U := by
    have h2 : (e p.1).2 = 0 := (hslice p.1 hp_e).mp ⟨hpU, p.2.1⟩
    have heq : ι₀ (e p.1).1 = e p.1 := Prod.ext rfl h2.symm
    rw [heq, e.left_inv hp_e]
    exact hpU
  let x₀ : W_opens := ⟨(e p.1).1, hx₀_W₁, hx₀_U⟩
  have hh_mem : ∀ x : W_opens, e.symm (ι₀ x.1) ∈ S := by
    intro x
    have htar : ι₀ x.1 ∈ e.target := x.2.1
    have hsrc : e.symm (ι₀ x.1) ∈ e.source := e.map_target htar
    have hright : e (e.symm (ι₀ x.1)) = ι₀ x.1 := e.right_inv htar
    have hslice2 : (e (e.symm (ι₀ x.1))).2 = 0 := by rw [hright]
    have hUM : e.symm (ι₀ x.1) ∈ U ∩ M := (hslice _ hsrc).mpr hslice2
    exact ⟨hUM.2, U, kp, hU, x.2.2, hsub⟩
  let h_S : W_opens → S := fun x ↦ ⟨e.symm (ι₀ x.1), hh_mem x⟩
  have hcd_val : ContMDiff 𝓘(ℝ, Fin kp → ℝ) 𝓘(ℝ, E) ∞ ((Subtype.val : S → Z) ∘ h_S) := by
    intro x
    have hι₀_at : ContMDiffAt 𝓘(ℝ, Fin kp → ℝ)
        𝓘(ℝ, (Fin kp → ℝ) × (Fin (Module.finrank ℝ E - kp) → ℝ)) ∞
        (fun y : W_opens ↦ ι₀ y.1) x :=
      (hι₀_cd.contMDiff.contMDiffAt).comp x (contMDiff_subtype_val x)
    change ContMDiffAt 𝓘(ℝ, Fin kp → ℝ) 𝓘(ℝ, E) ∞
      ((e.symm : _ → Z) ∘ (fun y : W_opens ↦ ι₀ y.1)) x
    exact (hesymm_cd.contMDiffAt (e.open_target.mem_nhds x.2.1)).comp x hι₀_at
  have hcont_val : Continuous ((Subtype.val : S → Z) ∘ h_S) := hcd_val.continuous
  have hcd_hS : ContMDiff 𝓘(ℝ, Fin kp → ℝ) 𝓘(ℝ, Fin k → ℝ) ∞ h_S :=
    (ContMDiff.iff_comp_isImmersion hEmb.isImmersion).mpr
      ⟨hEmb.isEmbedding.isInducing.continuous_iff.mpr hcont_val, hcd_val⟩
  let g : S → (Fin kp → ℝ) := fun q ↦ (e q.1).1
  have hg_cd : ContMDiffAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin kp → ℝ) ∞ g p := by
    have he_at : ContMDiffAt 𝓘(ℝ, E)
        𝓘(ℝ, (Fin kp → ℝ) × (Fin (Module.finrank ℝ E - kp) → ℝ)) ∞ e p.1 :=
      he_cd.contMDiffAt (e.open_source.mem_nhds hp_e)
    have hfst : ContMDiffAt 𝓘(ℝ, (Fin kp → ℝ) × (Fin (Module.finrank ℝ E - kp) → ℝ))
        𝓘(ℝ, Fin kp → ℝ) ∞ Prod.fst (e p.1) :=
      (ContinuousLinearMap.fst ℝ (Fin kp → ℝ)
        (Fin (Module.finrank ℝ E - kp) → ℝ)).contDiff.contMDiff.contMDiffAt
    exact hfst.comp p (he_at.comp p (hEmb.contMDiff p))
  have hcomp_eq : g ∘ h_S = (Subtype.val : W_opens → Fin kp → ℝ) := by
    ext x i
    change (e (e.symm (ι₀ x.1))).1 i = x.1 i
    rw [e.right_inv x.2.1]
  have hh_x₀ : h_S x₀ = p := by
    apply Subtype.ext
    have h2 : (e p.1).2 = 0 := (hslice p.1 hp_e).mp ⟨hpU, p.2.1⟩
    have heq : ι₀ (e p.1).1 = e p.1 := Prod.ext rfl h2.symm
    change e.symm (ι₀ (e p.1).1) = p.1
    rw [heq, e.left_inv hp_e]
  have hchain :
      (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin kp → ℝ) g p).comp
          (mfderiv 𝓘(ℝ, Fin kp → ℝ) 𝓘(ℝ, Fin k → ℝ) h_S x₀) =
        mfderiv 𝓘(ℝ, Fin kp → ℝ) 𝓘(ℝ, Fin kp → ℝ)
          (Subtype.val : W_opens → Fin kp → ℝ) x₀ := by
    have h1 := mfderiv_comp x₀ (hh_x₀ ▸ hg_cd.mdifferentiableAt (by simp))
      ((hcd_hS x₀).mdifferentiableAt (by simp))
    rw [hh_x₀] at h1
    rw [← h1, hcomp_eq]
  have hW_inv :=
    (TauCeti.isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, Fin kp → ℝ))
      (n := 1) x₀).isInvertible_mfderiv one_ne_zero
  have hsurj_g : Surjective (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin kp → ℝ) g p) := by
    intro w
    let w' : TangentSpace 𝓘(ℝ, Fin kp → ℝ) x₀.1 := w
    let v_inv := (mfderiv 𝓘(ℝ, Fin kp → ℝ) 𝓘(ℝ, Fin kp → ℝ)
      (Subtype.val : W_opens → Fin kp → ℝ) x₀).inverse w'
    refine ⟨(mfderiv 𝓘(ℝ, Fin kp → ℝ) 𝓘(ℝ, Fin k → ℝ) h_S x₀ v_inv : Fin k → ℝ), ?_⟩
    have hcomp_w := congr_arg (fun L : TangentSpace 𝓘(ℝ, Fin kp → ℝ) x₀ →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin kp → ℝ) x₀.1 ↦ L v_inv) hchain
    rw [hW_inv.self_apply_inverse] at hcomp_w
    exact hcomp_w
  have hkp_le_k : kp ≤ k := by
    have hle_fin := (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin kp → ℝ) g p).toLinearMap.finrank_range_le
    have hfin_dom : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin k → ℝ) p) = k :=
      Module.finrank_fin_fun ℝ
    have hfin_cod : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin kp → ℝ) (g p)) = kp :=
      Module.finrank_fin_fun ℝ
    rw [LinearMap.range_eq_top.mpr hsurj_g, finrank_top, hfin_cod, hfin_dom] at hle_fin
    exact hle_fin
  have hfin_eq : Module.finrank ℝ (Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) S p.1) = k := by
    rw [hfin_tan]
    omega
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [LinearMap.finrank_range_of_inj hinj, hfin_ts, hfin_eq]

/-- **Definition 1 (Intrinsic Riemannian gradient bridge)**: When `S = U ∩ M` (`U` open in `Z`)
is a `k`-dimensional smooth embedded submanifold equipped with the pullback Riemannian metric from
`(Z, gZ)`, pushing forward the intrinsic Riemannian gradient `TauCeti.Manifold.mgradient` of
`L ∘ Subtype.val` at `p : S` recovers `naturalGrad 𝓘(ℝ, E) M L p.1`. -/
theorem mfderiv_subtypeVal_mgradient_pullback_eq_naturalGrad
    (k : ℕ) {M S : Set Z} [ChartedSpace (Fin k → ℝ) S] [IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ S]
    (hS : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) ∞ k S)
    (hEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) ∞ (Subtype.val : S → Z))
    {U : Set Z} (hU : IsOpen U) (hUM : U ∩ M = S)
    [RiemannianBundle (fun x : Z ↦ TangentSpace 𝓘(ℝ, E) x)]
    (gZ : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : Z ↦ TangentSpace 𝓘(ℝ, E) x))
    (hgZ : ∀ x (v w : TangentSpace 𝓘(ℝ, E) x), inner ℝ v w = gZ.inner x v w)
    (p : S) (hpU : p.1 ∈ U) {L : Z → ℝ} (hL : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) L p.1) :
    let gS := gZ.pullback (Subtype.val : S → Z) hEmb.contMDiff
      (fun x ↦ hEmb.isImmersion.mfderiv_injective (by simp) x)
    let _ : RiemannianBundle (fun x : S ↦ TangentSpace 𝓘(ℝ, Fin k → ℝ) x) :=
      ⟨gS.toRiemannianMetric⟩
    mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (Subtype.val : S → Z) p
        (TauCeti.Manifold.mgradient 𝓘(ℝ, Fin k → ℝ) (L ∘ Subtype.val) p) =
      naturalGrad 𝓘(ℝ, E) M L p.1 := by
  intro gS _
  let dι := mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (Subtype.val : S → Z) p
  let W := Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) M p.1
  have hW_eq : W = LinearMap.range dι.toLinearMap := by
    have hSU : M ∩ U = S := by rwa [inter_comm]
    calc W = Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) (M ∩ U) p.1 :=
          (Manifold.submanifoldTangentSubspace_inter_isOpen hU hpU).symm
      _ = Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) S p.1 := by congr 1
      _ = LinearMap.range dι.toLinearMap :=
          (range_mfderiv_subtypeVal_eq_submanifoldTangentSubspace k hS hEmb p).symm
  have hlhs_mem : dι (TauCeti.Manifold.mgradient 𝓘(ℝ, Fin k → ℝ) (L ∘ Subtype.val) p) ∈ W := by
    rw [hW_eq]
    exact ⟨_, rfl⟩
  have hdiff_mem :
      dι (TauCeti.Manifold.mgradient 𝓘(ℝ, Fin k → ℝ) (L ∘ Subtype.val) p) -
        naturalGrad 𝓘(ℝ, E) M L p.1 ∈ W :=
    W.sub_mem hlhs_mem (naturalGrad_mem 𝓘(ℝ, E) M L p.1)
  have hortho : ∀ w ∈ W,
      inner ℝ (dι (TauCeti.Manifold.mgradient 𝓘(ℝ, Fin k → ℝ) (L ∘ Subtype.val) p) -
        naturalGrad 𝓘(ℝ, E) M L p.1) w = 0 := by
    intro w hw
    rw [hW_eq] at hw
    obtain ⟨v, rfl⟩ := hw
    have hι_md : MDifferentiableAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (Subtype.val : S → Z) p :=
      (hEmb.contMDiff p).mdifferentiableAt (by simp)
    have hcomp : mvfderiv 𝓘(ℝ, Fin k → ℝ) (L ∘ Subtype.val) p v =
        mvfderiv 𝓘(ℝ, E) L p.1 (dι v) := by
      simp only [mvfderiv, mfderiv_comp p hL hι_md, ContinuousLinearMap.comp_apply, dι]
      rfl
    have hpull : gS.inner p (TauCeti.Manifold.mgradient 𝓘(ℝ, Fin k → ℝ) (L ∘ Subtype.val) p) v =
        gZ.inner p.1 (dι (TauCeti.Manifold.mgradient 𝓘(ℝ, Fin k → ℝ) (L ∘ Subtype.val) p))
          (dι v) :=
      gZ.pullback_inner (Subtype.val : S → Z) hEmb.contMDiff
        (fun x ↦ hEmb.isImmersion.mfderiv_injective (by simp) x) p _ v
    have h1 : inner ℝ (dι (TauCeti.Manifold.mgradient 𝓘(ℝ, Fin k → ℝ) (L ∘ Subtype.val) p))
        (dι v) = mvfderiv 𝓘(ℝ, E) L p.1 (dι v) := by
      rw [hgZ p.1, ← hpull, ← gS.inner_riemannianBundle,
        TauCeti.Manifold.inner_mgradient, hcomp]
    have h2 : inner ℝ (naturalGrad 𝓘(ℝ, E) M L p.1) (dι v) =
        mvfderiv 𝓘(ℝ, E) L p.1 (dι v) :=
      inner_naturalGrad_eq 𝓘(ℝ, E) M L p.1 (show dι v ∈ W by rw [hW_eq]; exact ⟨v, rfl⟩)
    rw [inner_sub_left]
    exact sub_eq_zero.mpr (h1.trans h2.symm)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hortho _ hdiff_mem))

end InducedSubmanifoldTangent

/-! ### Regularity equivalence and Sard's theorem (Proposition 1) -/

section RegularityAndSard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ, E) ∞ Z]

/-- Let `Ξ ⊆ Fin d → ℝ` be open, `φ : (Fin d → ℝ) → Z` be smooth on `Ξ`, and
`S = nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ)` be endowed with an induced `k`-dimensional smooth
manifold structure modeled on `Fin k → ℝ` for which `Subtype.val : S → Z` is a smooth embedding.
On the open parameter domain `UΩ : TopologicalSpace.Opens (Fin d → ℝ)` with carrier `Ξ ∩ φ ⁻¹' S`,
the restricted map `φ_S : UΩ → S` is smooth, and `φ` is proper at `x.1` if and only if `x` is a
regular point of `φ_S`. -/
theorem isProperAt_iff_isRegularPoint_restrict
    {d k : ℕ} {Ξ : Set (Fin d → ℝ)} (hΞ : IsOpen Ξ) {φ : (Fin d → ℝ) → Z}
    (hφ : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ∞ φ Ξ)
    [ChartedSpace (Fin k → ℝ) (nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ))]
    [IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ (nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ))]
    (hEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) ∞
      (Subtype.val : nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ) → Z)) :
    let UΩ : TopologicalSpace.Opens (Fin d → ℝ) :=
      ⟨Ξ ∩ φ ⁻¹' nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ),
        isOpen_inter_preimage_nonSingularPoints 𝓘(ℝ, E) hΞ hφ⟩
    let φ_S : UΩ → nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ) := fun x ↦ ⟨φ x.1, x.2.2⟩
    ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin k → ℝ) ∞ φ_S ∧
      ∀ x : UΩ, IsProperAt 𝓘(ℝ, E) φ Ξ x.1 ↔
        TauCeti.IsRegularPoint 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin k → ℝ) φ_S x := by
  intro UΩ φ_S
  let S := nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ)
  have hcomp_eq : (Subtype.val : S → Z) ∘ φ_S = φ ∘ (Subtype.val : UΩ → Fin d → ℝ) := rfl
  have hcont_val : Continuous ((Subtype.val : S → Z) ∘ φ_S) := by
    rw [hcomp_eq]
    exact hφ.continuousOn.comp_continuous continuous_subtype_val fun x ↦ x.2.1
  have hcont_φS : Continuous φ_S :=
    hEmb.isEmbedding.isInducing.continuous_iff.mpr hcont_val
  have hcd_val : ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ∞ ((Subtype.val : S → Z) ∘ φ_S) := by
    rw [hcomp_eq]
    intro x
    exact (hφ.contMDiffAt (hΞ.mem_nhds x.2.1)).comp x (contMDiff_subtype_val x)
  have hcd_φS : ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin k → ℝ) ∞ φ_S :=
    (ContMDiff.iff_comp_isImmersion hEmb.isImmersion).mpr ⟨hcont_φS, hcd_val⟩
  refine ⟨hcd_φS, fun x ↦ ?_⟩
  have hφ_md : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) φ x.1 :=
    (hφ.contMDiffAt (hΞ.mem_nhds x.2.1)).mdifferentiableAt (by simp)
  have hU_md : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ)
      (Subtype.val : UΩ → Fin d → ℝ) x :=
    (contMDiff_subtype_val (n := ∞) x).mdifferentiableAt (by simp)
  have hφS_md : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin k → ℝ) φ_S x :=
    (hcd_φS x).mdifferentiableAt (by simp)
  have hS_md : MDifferentiableAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (Subtype.val : S → Z) (φ_S x) :=
    (hEmb.contMDiff (φ_S x)).mdifferentiableAt (by simp)
  have hU_inv :=
    (TauCeti.isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, Fin d → ℝ)) (n := 1) x).isInvertible_mfderiv
      one_ne_zero
  have hrange_left :
      LinearMap.range (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) φ x.1).toLinearMap =
        LinearMap.range
          (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ((Subtype.val : S → Z) ∘ φ_S) x).toLinearMap := by
    rw [hcomp_eq, mfderiv_comp x hφ_md hU_md]
    ext w
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨(mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ)
        (Subtype.val : UΩ → Fin d → ℝ) x).inverse u,
        by rw [hU_inv.self_apply_inverse, hu]⟩,
      fun ⟨u, hu⟩ ↦ ⟨mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ)
        (Subtype.val : UΩ → Fin d → ℝ) x u, hu⟩⟩
  have hrange_comp :
      LinearMap.range
          (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ((Subtype.val : S → Z) ∘ φ_S) x).toLinearMap =
        Submodule.map (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (Subtype.val : S → Z) (φ_S x)).toLinearMap
          (LinearMap.range (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin k → ℝ) φ_S x).toLinearMap) := by
    ext w
    simp only [mfderiv_comp x hS_md hφS_md, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply, Submodule.mem_map]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨_, ⟨u, rfl⟩, hu⟩, fun ⟨_, ⟨u, rfl⟩, hu⟩ ↦ ⟨u, hu⟩⟩
  have hinj : Injective (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (Subtype.val : S → Z) (φ_S x)) :=
    hEmb.isImmersion.mfderiv_injective (by simp) (φ_S x)
  have hprop_iff :
      IsProperAt 𝓘(ℝ, E) φ Ξ x.1 ↔
        Submodule.span ℝ (Set.range (pushforwardCoordVec 𝓘(ℝ, E) φ x.1)) =
          Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) (φ '' Ξ) (φ x.1) :=
    ⟨fun h ↦ h.2.2, fun h ↦ ⟨x.2.1, x.2.2, h⟩⟩
  rw [hprop_iff, span_range_pushforwardCoordVec_eq_range_mfderiv,
    submanifoldTangentSubspace_eq_of_mem_nonSingularPoints_embedded 𝓘(ℝ, E) x.2.2,
    ← range_mfderiv_subtypeVal_eq_submanifoldTangentSubspace_of_nonSingularPoints k (φ '' Ξ) hEmb
      (φ_S x),
    hrange_left, hrange_comp, TauCeti.isRegularPoint_iff]
  constructor
  · intro heq u
    have hu : (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (Subtype.val : S → Z) (φ_S x)) u ∈
        Submodule.map
          (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (Subtype.val : S → Z) (φ_S x)).toLinearMap
          (LinearMap.range (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin k → ℝ) φ_S x).toLinearMap) := by
      rw [heq]
      exact ⟨u, rfl⟩
    rcases hu with ⟨_, ⟨v, rfl⟩, hvu⟩
    exact ⟨v, hinj hvu⟩
  · intro hsurj
    have htop : LinearMap.range (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin k → ℝ) φ_S x).toLinearMap = ⊤ :=
      LinearMap.range_eq_top.mpr hsurj
    rw [htop, Submodule.map_top]

/-- **Proposition 1 (Section 4, *Occurrence of non-proper points*, lines 641–643)**:
For any induced `k`-dimensional smooth manifold structure on
`S = nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ)` (`Smooth(M)`) modeled on `Fin k → ℝ` for which
`Subtype.val : S → Z` is a smooth embedding, the image of the set of parameter points `ξ ∈ Ξ` at
which `φ` is not proper has measure zero in `S`. -/
theorem isNullSet_image_not_isProperAt_of_smoothEmbedding
    {d k : ℕ} {Ξ : Set (Fin d → ℝ)} (hΞ : IsOpen Ξ) {φ : (Fin d → ℝ) → Z}
    (hφ : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ∞ φ Ξ)
    [ChartedSpace (Fin k → ℝ) (nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ))]
    [IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ (nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ))]
    (hEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) ∞
      (Subtype.val : nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ) → Z)) :
    TauCeti.IsNullSet 𝓘(ℝ, Fin k → ℝ)
      {p : nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ) |
        ∃ ξ ∈ Ξ, φ ξ = p.1 ∧ ¬ IsProperAt 𝓘(ℝ, E) φ Ξ ξ} := by
  let UΩ : TopologicalSpace.Opens (Fin d → ℝ) :=
    ⟨Ξ ∩ φ ⁻¹' nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ),
      isOpen_inter_preimage_nonSingularPoints 𝓘(ℝ, E) hΞ hφ⟩
  let φ_S : UΩ → nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ) := fun x ↦ ⟨φ x.1, x.2.2⟩
  obtain ⟨hcd_φS, hiff⟩ := isProperAt_iff_isRegularPoint_restrict hΞ hφ hEmb
  have hsard := hcd_φS.isNullSet_image_criticalPoints (by simp)
  have hset :
      {p : nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ) |
        ∃ ξ ∈ Ξ, φ ξ = p.1 ∧ ¬ IsProperAt 𝓘(ℝ, E) φ Ξ ξ} =
      φ_S '' {x : UΩ | ¬ TauCeti.IsRegularPoint 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin k → ℝ) φ_S x} := by
    ext p
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨ξ, hξΞ, hφξ, hnprop⟩
      have hξS : φ ξ ∈ nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ) := hφξ.symm ▸ p.2
      let x : UΩ := ⟨ξ, hξΞ, hξS⟩
      refine ⟨x, fun hreg ↦ hnprop ((hiff x).mpr hreg), ?_⟩
      exact Subtype.ext hφξ
    · rintro ⟨x, hnreg, rfl⟩
      exact ⟨x.1, x.2.1, rfl, fun hprop ↦ hnreg ((hiff x).mp hprop)⟩
  rw [hset]
  exact hsard

/-- **Proposition 1 (Section 4, *Occurrence of non-proper points*, lines 641–643)**:
If `S = nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ)` (`Smooth(M)`) is a `k`-dimensional smooth embedded
submanifold of `Z`, then there exists an induced smooth manifold structure on `S` for which
`Subtype.val : S → Z` is a smooth embedding and the image of the set of parameter points `ξ ∈ Ξ`
at which `φ` is not proper has measure zero in `S`. -/
theorem isNullSet_image_not_isProperAt
    {d k : ℕ} {Ξ : Set (Fin d → ℝ)} (hΞ : IsOpen Ξ) {φ : (Fin d → ℝ) → Z}
    (hφ : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ∞ φ Ξ)
    (hS : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) ∞ k (nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ))) :
    ∃ C : ChartedSpace (Fin k → ℝ) (nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ)),
      let _ := C
      IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ (nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ)) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) ∞
        (Subtype.val : nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ) → Z) ∧
      TauCeti.IsNullSet 𝓘(ℝ, Fin k → ℝ)
        {p : nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ) |
          ∃ ξ ∈ Ξ, φ ξ = p.1 ∧ ¬ IsProperAt 𝓘(ℝ, E) φ Ξ ξ} := by
  obtain ⟨C, hM_S, hEmb⟩ := hS.exists_inducedManifold_smoothEmbedding
  let _ := C
  exact ⟨C, hM_S, hEmb, isNullSet_image_not_isProperAt_of_smoothEmbedding hΞ hφ hEmb⟩

/-- **Section 4 Consequence (line 651)**: For any induced `k`-dimensional smooth manifold structure
on `S = nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ)` (`Smooth(M)`) for which `Subtype.val : S → Z` is a
smooth embedding and any choice of inner inverses `G_pinv ξ` of `G(ξ)` on `Ξ`, the set of points in
`S` where `dφ_ξ(∇̃_ξ L)` differs from the natural gradient `grad_{φ(ξ)}^M L` has measure zero in
`S`. -/
theorem isNullSet_image_naturalParamGradOnModel_ne_naturalGrad_of_smoothEmbedding
    [RiemannianBundle (fun p : Z ↦ TangentSpace 𝓘(ℝ, E) p)]
    {d k : ℕ} {Ξ : Set (Fin d → ℝ)} (hΞ : IsOpen Ξ) {φ : (Fin d → ℝ) → Z}
    (hφ : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ∞ φ Ξ)
    [ChartedSpace (Fin k → ℝ) (nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ))]
    [IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ (nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ))]
    (hEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) ∞
      (Subtype.val : nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ) → Z))
    (L : Z → ℝ) (G_pinv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (hG_pinv : ∀ ξ ∈ Ξ, Matrix.IsInnerInverse (gramMatrix 𝓘(ℝ, E) φ ξ) (G_pinv ξ)) :
    TauCeti.IsNullSet 𝓘(ℝ, Fin k → ℝ)
      {p : nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ) |
        ∃ ξ ∈ Ξ, φ ξ = p.1 ∧
          naturalParamGradOnModel 𝓘(ℝ, E) φ L (G_pinv ξ) ξ ≠
            naturalGrad 𝓘(ℝ, E) (φ '' Ξ) L p.1} := by
  refine (isNullSet_image_not_isProperAt_of_smoothEmbedding hΞ hφ hEmb).mono ?_
  rintro p ⟨ξ, hξΞ, hφξ, hne⟩
  refine ⟨ξ, hξΞ, hφξ, fun hprop ↦ hne ?_⟩
  rw [naturalParamGradOnModel_eq_naturalGrad 𝓘(ℝ, E) (hG_pinv ξ hξΞ) hprop, hφξ]

/-- **Section 4 Consequence (line 651)**: When `S = nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ)` is a
`k`-dimensional smooth embedded submanifold of a Riemannian manifold `(Z, g)`, there exists an
induced smooth manifold structure on `S` for which `Subtype.val : S → Z` is a smooth embedding and,
for any choice of inner inverses `G_pinv ξ` of `G(ξ)` on `Ξ`, the set of points in `S` where
`dφ_ξ(∇̃_ξ L)` differs from `grad_{φ(ξ)}^M L` has measure zero in `S`. -/
theorem isNullSet_image_naturalParamGradOnModel_ne_naturalGrad
    [RiemannianBundle (fun p : Z ↦ TangentSpace 𝓘(ℝ, E) p)]
    {d k : ℕ} {Ξ : Set (Fin d → ℝ)} (hΞ : IsOpen Ξ) {φ : (Fin d → ℝ) → Z}
    (hφ : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ∞ φ Ξ)
    (hS : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) ∞ k (nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ)))
    (L : Z → ℝ) (G_pinv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (hG_pinv : ∀ ξ ∈ Ξ, Matrix.IsInnerInverse (gramMatrix 𝓘(ℝ, E) φ ξ) (G_pinv ξ)) :
    ∃ C : ChartedSpace (Fin k → ℝ) (nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ)),
      let _ := C
      IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ (nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ)) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) ∞
        (Subtype.val : nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ) → Z) ∧
      TauCeti.IsNullSet 𝓘(ℝ, Fin k → ℝ)
        {p : nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ) |
          ∃ ξ ∈ Ξ, φ ξ = p.1 ∧
            naturalParamGradOnModel 𝓘(ℝ, E) φ L (G_pinv ξ) ξ ≠
              naturalGrad 𝓘(ℝ, E) (φ '' Ξ) L p.1} := by
  obtain ⟨C, hM_S, hEmb⟩ := hS.exists_inducedManifold_smoothEmbedding
  let _ := C
  exact ⟨C, hM_S, hEmb,
    isNullSet_image_naturalParamGradOnModel_ne_naturalGrad_of_smoothEmbedding
      hΞ hφ hEmb L G_pinv hG_pinv⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Z] in
/-- For every `k ≤ finrank ℝ E`, the `k`-dimensional stratum `nonSingularPointsDim 𝓘(ℝ, E) M k`
is unconditionally a `k`-dimensional `C^∞` embedded submanifold of `Z`. -/
theorem isEmbeddedSubmanifold_nonSingularPointsDim {M : Set Z} {k : ℕ}
    (hk : k ≤ Module.finrank ℝ E) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) ∞ k (nonSingularPointsDim 𝓘(ℝ, E) M k) := by
  rw [Manifold.isEmbeddedSubmanifold_iff]
  refine ⟨hk, fun y hy ↦ ?_⟩
  obtain ⟨hyM, U, hU, hyU, hsub⟩ := hy
  obtain ⟨_, hcharts⟩ := (Manifold.isEmbeddedSubmanifold_iff 𝓘(ℝ, E) ∞ k (U ∩ M)).mp hsub
  obtain ⟨e, hysrc, hslice, he, hesymm⟩ := hcharts y ⟨hyU, hyM⟩
  refine ⟨e.restrOpen U hU, ⟨hysrc, hyU⟩, ?_,
    he.mono (by rw [OpenPartialHomeomorph.restrOpen_source]; exact inter_subset_left),
    hesymm.mono fun w hw ↦ ?_⟩
  · intro x hx
    have hxe : x ∈ e.source := hx.1
    have hxU : x ∈ U := hx.2
    have hx_iff : x ∈ nonSingularPointsDim 𝓘(ℝ, E) M k ↔ x ∈ U ∩ M :=
      ⟨fun hxS ↦ ⟨hxU, hxS.1⟩, fun hxUM ↦ ⟨hxUM.2, U, hU, hxU, hsub⟩⟩
    rw [hx_iff]
    exact hslice x hxe
  · change w ∈ (e.restrOpen U hU).toPartialEquiv.target at hw
    rw [OpenPartialHomeomorph.restrOpen_toPartialEquiv, PartialEquiv.restr_target] at hw
    exact hw.1

omit [FiniteDimensional ℝ E] in
/-- If every point of `Smooth(M)` has the same tangent-space dimension `k ≤ finrank ℝ E`, then
`Smooth(M)` coincides with `nonSingularPointsDim 𝓘(ℝ, E) M k` and is automatically a
`k`-dimensional `C^∞` embedded submanifold of `Z`. -/
theorem isEmbeddedSubmanifold_nonSingularPoints_of_const_finrank {M : Set Z} {k : ℕ}
    (hk : k ≤ Module.finrank ℝ E)
    (hdim : ∀ p ∈ nonSingularPoints 𝓘(ℝ, E) M,
      Module.finrank ℝ (Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) M p) = k) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) ∞ k (nonSingularPoints 𝓘(ℝ, E) M) := by
  have hEq : nonSingularPoints 𝓘(ℝ, E) M = nonSingularPointsDim 𝓘(ℝ, E) M k := by
    ext p
    refine ⟨fun hp ↦ ?_,
      fun hp ↦ nonSingularPointsDim_subset_nonSingularPoints 𝓘(ℝ, E) M k hp⟩
    obtain ⟨U, kp, hU, hpU, hsub, hTM⟩ :=
      submanifoldTangentSubspace_eq_of_mem_nonSingularPoints 𝓘(ℝ, E) hp
    have hkp : kp = k := by
      have h1 := hsub.finrank_submanifoldTangentSubspace (by simp) ⟨hpU, hp.1⟩
      rw [← hTM, hdim p hp] at h1
      exact h1.symm
    subst hkp
    exact ⟨hp.1, U, hU, hpU, hsub⟩
  rw [hEq]
  exact isEmbeddedSubmanifold_nonSingularPointsDim hk

/-- **Proposition 1 (unconditional pure-dimensional stratum form, Section 4, lines 641–643)**:
Without assuming that `Smooth(M)` has a single uniform dimension, for every `k ≤ finrank ℝ E`
the `k`-dimensional stratum `S_k = nonSingularPointsDim 𝓘(ℝ, E) (φ '' Ξ) k` of `Smooth(M)`
admits an induced `k`-dimensional smooth manifold structure for which `Subtype.val : S_k → Z` is
a smooth embedding and the image in `S_k` of the set of parameter points `ξ ∈ Ξ` at which `φ` is
not proper has `k`-dimensional measure zero in `S_k`. -/
theorem isNullSet_image_not_isProperAt_nonSingularPointsDim
    {d k : ℕ} (hk : k ≤ Module.finrank ℝ E) {Ξ : Set (Fin d → ℝ)} (hΞ : IsOpen Ξ)
    {φ : (Fin d → ℝ) → Z} (hφ : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ∞ φ Ξ) :
    let S_k := nonSingularPointsDim 𝓘(ℝ, E) (φ '' Ξ) k
    ∃ C : ChartedSpace (Fin k → ℝ) S_k,
      let _ := C
      IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ S_k ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) ∞ (Subtype.val : S_k → Z) ∧
      TauCeti.IsNullSet 𝓘(ℝ, Fin k → ℝ)
        {p : S_k | ∃ ξ ∈ Ξ, φ ξ = p.1 ∧ ¬ IsProperAt 𝓘(ℝ, E) φ Ξ ξ} := by
  intro S_k
  have hSk : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) ∞ k S_k :=
    isEmbeddedSubmanifold_nonSingularPointsDim hk
  obtain ⟨C, hM_Sk, hEmb⟩ := hSk.exists_inducedManifold_smoothEmbedding
  let _ := C
  refine ⟨C, hM_Sk, hEmb, ?_⟩
  let UΩ : TopologicalSpace.Opens (Fin d → ℝ) :=
    ⟨Ξ ∩ φ ⁻¹' S_k, isOpen_inter_preimage_nonSingularPointsDim 𝓘(ℝ, E) hΞ hφ k⟩
  let φ_S : UΩ → S_k := fun x ↦ ⟨φ x.1, x.2.2⟩
  have hcomp_eq : (Subtype.val : S_k → Z) ∘ φ_S = φ ∘ (Subtype.val : UΩ → Fin d → ℝ) := rfl
  have hcont_val : Continuous ((Subtype.val : S_k → Z) ∘ φ_S) := by
    rw [hcomp_eq]
    exact hφ.continuousOn.comp_continuous continuous_subtype_val fun x ↦ x.2.1
  have hcont_φS : Continuous φ_S :=
    hEmb.isEmbedding.isInducing.continuous_iff.mpr hcont_val
  have hcd_val : ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ∞ ((Subtype.val : S_k → Z) ∘ φ_S) := by
    rw [hcomp_eq]
    intro x
    exact (hφ.contMDiffAt (hΞ.mem_nhds x.2.1)).comp x (contMDiff_subtype_val x)
  have hcd_φS : ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin k → ℝ) ∞ φ_S :=
    (ContMDiff.iff_comp_isImmersion hEmb.isImmersion).mpr ⟨hcont_φS, hcd_val⟩
  have hiff : ∀ x : UΩ, IsProperAt 𝓘(ℝ, E) φ Ξ x.1 ↔
      TauCeti.IsRegularPoint 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin k → ℝ) φ_S x := by
    intro x
    have hφ_md : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) φ x.1 :=
      (hφ.contMDiffAt (hΞ.mem_nhds x.2.1)).mdifferentiableAt (by simp)
    have hU_md : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ)
        (Subtype.val : UΩ → Fin d → ℝ) x :=
      (contMDiff_subtype_val (n := ∞) x).mdifferentiableAt (by simp)
    have hφS_md : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin k → ℝ) φ_S x :=
      (hcd_φS x).mdifferentiableAt (by simp)
    have hS_md : MDifferentiableAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (Subtype.val : S_k → Z) (φ_S x) :=
      (hEmb.contMDiff (φ_S x)).mdifferentiableAt (by simp)
    have hU_inv :=
      (TauCeti.isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, Fin d → ℝ)) (n := 1) x)
        |>.isInvertible_mfderiv one_ne_zero
    have hrange_left :
        LinearMap.range (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) φ x.1).toLinearMap =
          LinearMap.range
            (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ((Subtype.val : S_k → Z) ∘ φ_S) x).toLinearMap := by
      rw [hcomp_eq, mfderiv_comp x hφ_md hU_md]
      ext w
      simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
      exact ⟨fun ⟨u, hu⟩ ↦ ⟨(mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ)
          (Subtype.val : UΩ → Fin d → ℝ) x).inverse u,
          by rw [hU_inv.self_apply_inverse, hu]⟩,
        fun ⟨u, hu⟩ ↦ ⟨mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ)
          (Subtype.val : UΩ → Fin d → ℝ) x u, hu⟩⟩
    have hrange_comp :
        LinearMap.range
            (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ((Subtype.val : S_k → Z) ∘ φ_S) x).toLinearMap =
          Submodule.map
            (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (Subtype.val : S_k → Z) (φ_S x)).toLinearMap
            (LinearMap.range (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin k → ℝ) φ_S x).toLinearMap) := by
      ext w
      simp only [mfderiv_comp x hS_md hφS_md, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.comp_apply, Submodule.mem_map]
      exact ⟨fun ⟨u, hu⟩ ↦ ⟨_, ⟨u, rfl⟩, hu⟩, fun ⟨_, ⟨u, rfl⟩, hu⟩ ↦ ⟨u, hu⟩⟩
    have hinj : Injective (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (Subtype.val : S_k → Z) (φ_S x)) :=
      hEmb.isImmersion.mfderiv_injective (by simp) (φ_S x)
    have hx_ns : φ x.1 ∈ nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ) :=
      nonSingularPointsDim_subset_nonSingularPoints 𝓘(ℝ, E) (φ '' Ξ) k x.2.2
    have hprop_iff :
        IsProperAt 𝓘(ℝ, E) φ Ξ x.1 ↔
          Submodule.span ℝ (Set.range (pushforwardCoordVec 𝓘(ℝ, E) φ x.1)) =
            Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) (φ '' Ξ) (φ x.1) :=
      ⟨fun h ↦ h.2.2, fun h ↦ ⟨x.2.1, hx_ns, h⟩⟩
    rw [hprop_iff, span_range_pushforwardCoordVec_eq_range_mfderiv,
      submanifoldTangentSubspace_eq_of_mem_nonSingularPointsDim 𝓘(ℝ, E) x.2.2,
      ← range_mfderiv_subtypeVal_eq_submanifoldTangentSubspace k hSk hEmb (φ_S x),
      hrange_left, hrange_comp, TauCeti.isRegularPoint_iff]
    constructor
    · intro heq u
      have hu : (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (Subtype.val : S_k → Z) (φ_S x)) u ∈
          Submodule.map
            (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (Subtype.val : S_k → Z) (φ_S x)).toLinearMap
            (LinearMap.range (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin k → ℝ) φ_S x).toLinearMap) := by
        rw [heq]
        exact ⟨u, rfl⟩
      rcases hu with ⟨_, ⟨v, rfl⟩, hvu⟩
      exact ⟨v, hinj hvu⟩
    · intro hsurj
      have htop :
          LinearMap.range (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin k → ℝ) φ_S x).toLinearMap = ⊤ :=
        LinearMap.range_eq_top.mpr hsurj
      rw [htop, Submodule.map_top]
  have hsard := hcd_φS.isNullSet_image_criticalPoints (by simp)
  have hset :
      {p : S_k | ∃ ξ ∈ Ξ, φ ξ = p.1 ∧ ¬ IsProperAt 𝓘(ℝ, E) φ Ξ ξ} =
        φ_S '' {x : UΩ | ¬ TauCeti.IsRegularPoint 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin k → ℝ) φ_S x} := by
    ext p
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨ξ, hξΞ, hφξ, hnprop⟩
      have hξS : φ ξ ∈ S_k := hφξ.symm ▸ p.2
      let x : UΩ := ⟨ξ, hξΞ, hξS⟩
      refine ⟨x, fun hreg ↦ hnprop ((hiff x).mpr hreg), ?_⟩
      exact Subtype.ext hφξ
    · rintro ⟨x, hnreg, rfl⟩
      exact ⟨x.1, x.2.1, rfl, fun hprop ↦ hnreg ((hiff x).mp hprop)⟩
  rw [hset]
  exact hsard

/-- **Section 4 Consequence (unconditional pure-dimensional stratum form, line 651)**:
Without assuming that `Smooth(M)` has a single uniform dimension, for every `k ≤ finrank ℝ E`
the `k`-dimensional stratum `S_k = nonSingularPointsDim 𝓘(ℝ, E) (φ '' Ξ) k` admits an induced
`k`-dimensional smooth manifold structure for which `Subtype.val : S_k → Z` is a smooth embedding
and the set of points in `S_k` where `dφ_ξ(∇̃_ξ L) ≠ grad_{φ(ξ)}^M L` has `k`-dimensional measure
zero in `S_k`. -/
theorem isNullSet_image_naturalParamGradOnModel_ne_naturalGrad_nonSingularPointsDim
    [RiemannianBundle (fun p : Z ↦ TangentSpace 𝓘(ℝ, E) p)]
    {d k : ℕ} (hk : k ≤ Module.finrank ℝ E) {Ξ : Set (Fin d → ℝ)} (hΞ : IsOpen Ξ)
    {φ : (Fin d → ℝ) → Z} (hφ : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ∞ φ Ξ)
    (L : Z → ℝ) (G_pinv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (hG_pinv : ∀ ξ ∈ Ξ, Matrix.IsInnerInverse (gramMatrix 𝓘(ℝ, E) φ ξ) (G_pinv ξ)) :
    let S_k := nonSingularPointsDim 𝓘(ℝ, E) (φ '' Ξ) k
    ∃ C : ChartedSpace (Fin k → ℝ) S_k,
      let _ := C
      IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ S_k ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) ∞ (Subtype.val : S_k → Z) ∧
      TauCeti.IsNullSet 𝓘(ℝ, Fin k → ℝ)
        {p : S_k |
          ∃ ξ ∈ Ξ, φ ξ = p.1 ∧
            naturalParamGradOnModel 𝓘(ℝ, E) φ L (G_pinv ξ) ξ ≠
              naturalGrad 𝓘(ℝ, E) (φ '' Ξ) L p.1} := by
  intro S_k
  obtain ⟨C, hM_Sk, hEmb, hnull⟩ :=
    isNullSet_image_not_isProperAt_nonSingularPointsDim hk hΞ hφ
  let _ := C
  refine ⟨C, hM_Sk, hEmb, hnull.mono ?_⟩
  rintro p ⟨ξ, hξΞ, hφξ, hne⟩
  refine ⟨ξ, hξΞ, hφξ, fun hprop ↦ hne ?_⟩
  rw [naturalParamGradOnModel_eq_naturalGrad 𝓘(ℝ, E) (hG_pinv ξ hξΞ) hprop, hφξ]

end RegularityAndSard

/-! ### Unconditional non-degenerate witness for Section 4 (Proposition 1) -/

section Witness

private noncomputable def toEuclidean2CLE :
    (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv

private noncomputable def cubicCurve (ξ : Fin 1 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(ξ 0) ^ 3, 0]

private theorem cubicCurve_contDiff : ContDiff ℝ ∞ cubicCurve := by
  refine toEuclidean2CLE.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact (contDiff_pi.mp contDiff_id 0).pow 3
  · exact contDiff_const

private theorem cubicCurve_range :
    cubicCurve '' Set.univ = {p : EuclideanSpace ℝ (Fin 2) | p.ofLp 1 = 0} := by
  ext p
  simp only [Set.image_univ, Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨by rintro ⟨ξ, rfl⟩; simp [cubicCurve], fun hp1 ↦ ?_⟩
  refine ⟨fun _ ↦ Real.signedCbrt (p.ofLp 0), ?_⟩
  apply toEuclidean2CLE.symm.injective
  ext i
  fin_cases i
  · simp [cubicCurve, toEuclidean2CLE]
  · simp [cubicCurve, toEuclidean2CLE, hp1]

private theorem cubicCurve_hasFDerivAt (ξ : Fin 1 → ℝ) :
    HasFDerivAt cubicCurve
      (toEuclidean2CLE.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 2 ↦
          match i with
          | 0 => (3 * (ξ 0) ^ 2) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
          | 1 => 0)) ξ := by
  refine toEuclidean2CLE.toContinuousLinearMap.hasFDerivAt.comp ξ (hasFDerivAt_pi.mpr fun i ↦ ?_)
  fin_cases i
  · dsimp only
    have hpow :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.pow 3 (x := ξ)
    convert hpow using 1
    · ext v
      simp
    · ext v
      simp [nsmul_eq_mul]
  · exact hasFDerivAt_const (0 : ℝ) ξ

private theorem pushforwardCoordVec_cubic_of_hasFDerivAt
    {f' : (Fin 1 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)} {ξ : Fin 1 → ℝ}
    (hφ : HasFDerivAt cubicCurve f' ξ) (i : Fin 1) :
    pushforwardCoordVec 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) cubicCurve ξ i = f' (Pi.single i 1) := by
  rw [pushforwardCoordVec_def, mfderiv_eq_fderiv, hφ.fderiv]
  rfl

/-- **Unconditional non-degenerate witness for Section 4 (`IsProperAt` and Proposition 1)**:
For `φ(ξ) = (ξ³, 0)` on `Ξ = ℝ` into `Z = ℝ²`:
- `M = φ '' ℝ = {(x, y) ∈ ℝ² | y = 0}` is a `1`-dimensional smooth embedded submanifold with
  `Smooth(M) = M`;
- `ξ₁ = 1` is a proper point of `φ` (`IsProperAt`);
- `ξ₀ = 0` maps to `(0, 0) ∈ Smooth(M)` yet is not proper (`¬ IsProperAt`), because `dφ_0 = 0`;
- under the induced smooth manifold structure on `S = Smooth(M)` from
  `isNullSet_image_not_isProperAt`, the non-proper image in `S` is non-empty (containing `⟨0, _⟩`)
  and has measure zero (`TauCeti.IsNullSet`). -/
theorem witness_sardNonProper_cubic :
    let φ : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 2) :=
      fun ξ ↦ WithLp.toLp 2 ![(ξ 0) ^ 3, 0]
    let M : Set (EuclideanSpace ℝ (Fin 2)) := φ '' Set.univ
    let S : Set (EuclideanSpace ℝ (Fin 2)) :=
      nonSingularPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) M
    let ξ₁ : Fin 1 → ℝ := fun _ ↦ 1
    let ξ₀ : Fin 1 → ℝ := 0
    M = {p : EuclideanSpace ℝ (Fin 2) | p.ofLp 1 = 0} ∧
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ 1 M ∧
      S = M ∧
      IsProperAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ Set.univ ξ₁ ∧
      (φ ξ₀ ∈ S ∧ ¬ IsProperAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ Set.univ ξ₀) ∧
      ∃ C : ChartedSpace (Fin 1 → ℝ) S,
        let _ := C
        IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ S ∧
        Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
          (Subtype.val : S → EuclideanSpace ℝ (Fin 2)) ∧
        (∃ h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ S,
          (⟨0, h0⟩ : S) ∈
            {p : S | ∃ ξ ∈ Set.univ, φ ξ = p.1 ∧
              ¬ IsProperAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ Set.univ ξ}) ∧
        {p : S | ∃ ξ ∈ Set.univ, φ ξ = p.1 ∧
          ¬ IsProperAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ Set.univ ξ}.Nonempty ∧
        TauCeti.IsNullSet 𝓘(ℝ, Fin 1 → ℝ)
          {p : S | ∃ ξ ∈ Set.univ, φ ξ = p.1 ∧
            ¬ IsProperAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ Set.univ ξ} := by
  change
    let M : Set (EuclideanSpace ℝ (Fin 2)) := cubicCurve '' Set.univ
    let S : Set (EuclideanSpace ℝ (Fin 2)) :=
      nonSingularPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) M
    let ξ₁ : Fin 1 → ℝ := fun _ ↦ 1
    let ξ₀ : Fin 1 → ℝ := 0
    M = {p : EuclideanSpace ℝ (Fin 2) | p.ofLp 1 = 0} ∧
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ 1 M ∧
      S = M ∧
      IsProperAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) cubicCurve Set.univ ξ₁ ∧
      (cubicCurve ξ₀ ∈ S ∧ ¬ IsProperAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) cubicCurve Set.univ ξ₀) ∧
      ∃ C : ChartedSpace (Fin 1 → ℝ) S,
        let _ := C
        IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ S ∧
        Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
          (Subtype.val : S → EuclideanSpace ℝ (Fin 2)) ∧
        (∃ h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ S,
          (⟨0, h0⟩ : S) ∈
            {p : S | ∃ ξ ∈ Set.univ, cubicCurve ξ = p.1 ∧
              ¬ IsProperAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) cubicCurve Set.univ ξ}) ∧
        {p : S | ∃ ξ ∈ Set.univ, cubicCurve ξ = p.1 ∧
          ¬ IsProperAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) cubicCurve Set.univ ξ}.Nonempty ∧
        TauCeti.IsNullSet 𝓘(ℝ, Fin 1 → ℝ)
          {p : S | ∃ ξ ∈ Set.univ, cubicCurve ξ = p.1 ∧
            ¬ IsProperAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) cubicCurve Set.univ ξ}
  intro M S ξ₁ ξ₀
  have hM_eq : M = {p : EuclideanSpace ℝ (Fin 2) | p.ofLp 1 = 0} := cubicCurve_range
  let gCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 1 → ℝ) :=
    ContinuousLinearMap.pi fun _ : Fin 1 ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
        toEuclidean2CLE.symm.toContinuousLinearMap
  let g : EuclideanSpace ℝ (Fin 2) → (Fin 1 → ℝ) := gCLM
  have hg_cd : ContDiff ℝ ∞ g := gCLM.contDiff
  have hpre : M = g ⁻¹' {0} := by
    rw [hM_eq]
    ext p
    simp [g, gCLM, toEuclidean2CLE, funext_iff]
  have hreg : TauCeti.IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, Fin 1 → ℝ) g 0 := by
    refine TauCeti.isRegularValue_iff.mpr fun x _ ↦
      TauCeti.isRegularPoint_iff.mpr fun w ↦ ?_
    refine ⟨WithLp.toLp 2 ![0, w 0], ?_⟩
    rw [mfderiv_eq_fderiv, gCLM.hasFDerivAt.fderiv]
    dsimp only [TangentSpace]
    ext j
    fin_cases j
    simp [gCLM, toEuclidean2CLE]
    rfl
  have hsub : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ 1 M := by
    rw [hpre]
    have hsub_raw := Manifold.isEmbeddedSubmanifold_preimage_regularValue
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (J := 𝓘(ℝ, Fin 1 → ℝ))
      (c := (0 : Fin 1 → ℝ)) (r := ∞) (by simp) hg_cd.contMDiff
      (by simp [ModelWithCorners.IsInteriorPoint]) hreg (by simp)
    convert hsub_raw using 1
    simp
  have hS_eq : S = M := by
    ext p
    exact ⟨fun hp ↦ hp.1,
      fun hp ↦ ⟨hp, Set.univ, 1, isOpen_univ, Set.mem_univ p, by rwa [Set.univ_inter]⟩⟩
  have hTS_iff : ∀ p ∈ M, ∀ v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p,
      v ∈ Manifold.submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) M p ↔
        (v : EuclideanSpace ℝ (Fin 2)).ofLp 1 = 0 := by
    intro p hp v
    have hp_pre : p ∈ g ⁻¹' {0} := by rwa [← hpre]
    have hker := Manifold.submanifoldTangentSubspace_preimage_regularValue
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (J := 𝓘(ℝ, Fin 1 → ℝ))
      (c := (0 : Fin 1 → ℝ)) (r := ∞) (by simp) hg_cd.contMDiff
      (by simp [ModelWithCorners.IsInteriorPoint]) hreg hp_pre
    rw [← hpre] at hker
    rw [hker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mfderiv_eq_fderiv,
      gCLM.hasFDerivAt.fderiv]
    simp [gCLM, toEuclidean2CLE, funext_iff]
    rfl
  have hξ₁_mem : cubicCurve ξ₁ ∈ M := ⟨ξ₁, Set.mem_univ _, rfl⟩
  have hξ₁_S : cubicCurve ξ₁ ∈ S := by rwa [hS_eq]
  let v₁ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (cubicCurve ξ₁) :=
    WithLp.toLp 2 ![3, 0]
  have hpush₁ : pushforwardCoordVec 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) cubicCurve ξ₁ 0 = v₁ := by
    rw [pushforwardCoordVec_cubic_of_hasFDerivAt (cubicCurve_hasFDerivAt ξ₁) 0]
    apply toEuclidean2CLE.symm.injective
    ext i
    fin_cases i <;> simp [v₁, ξ₁, toEuclidean2CLE]
  have hprop1 : IsProperAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) cubicCurve Set.univ ξ₁ := by
    refine ⟨Set.mem_univ _, hξ₁_S, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      rintro v ⟨i, rfl⟩
      obtain rfl := Fin.eq_zero i
      rw [hpush₁]
      change v₁ ∈ Manifold.submanifoldTangentSubspace
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) M (cubicCurve ξ₁)
      rw [hTS_iff _ hξ₁_mem]
      simp [v₁]
    · intro w hw
      rw [hTS_iff _ hξ₁_mem] at hw
      have hw_eq : w = ((w : EuclideanSpace ℝ (Fin 2)).ofLp 0 / 3) •
          pushforwardCoordVec 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) cubicCurve ξ₁ 0 := by
        rw [hpush₁]
        apply (NormedSpace.fromTangentSpace (cubicCurve ξ₁)).injective
        rw [map_smul]
        ext i
        fin_cases i
        · change (w : EuclideanSpace ℝ (Fin 2)).ofLp 0 =
            (w : EuclideanSpace ℝ (Fin 2)).ofLp 0 / 3 * 3
          ring
        · change (w : EuclideanSpace ℝ (Fin 2)).ofLp 1 =
            (w : EuclideanSpace ℝ (Fin 2)).ofLp 0 / 3 * 0
          rw [hw, mul_zero]
      rw [hw_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  have hξ₀_val : cubicCurve ξ₀ = 0 := by
    apply toEuclidean2CLE.symm.injective
    ext i
    fin_cases i <;> simp [cubicCurve, ξ₀, toEuclidean2CLE]
  have hξ₀_mem : cubicCurve ξ₀ ∈ M := ⟨ξ₀, Set.mem_univ _, rfl⟩
  have hξ₀_S : cubicCurve ξ₀ ∈ S := by rwa [hS_eq]
  have hpush₀ : pushforwardCoordVec 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) cubicCurve ξ₀ 0 = 0 := by
    rw [pushforwardCoordVec_cubic_of_hasFDerivAt (cubicCurve_hasFDerivAt ξ₀) 0]
    apply toEuclidean2CLE.symm.injective
    ext i
    fin_cases i <;> simp [ξ₀, toEuclidean2CLE] <;> rfl
  have hnprop0 : ¬ IsProperAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) cubicCurve Set.univ ξ₀ := by
    rintro ⟨_, _, hspan⟩
    let e₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (cubicCurve ξ₀) :=
      WithLp.toLp 2 ![1, 0]
    have he₀_mem : e₀ ∈ Manifold.submanifoldTangentSubspace
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) M (cubicCurve ξ₀) := by
      rw [hTS_iff _ hξ₀_mem]
      simp [e₀]
    rw [← hspan] at he₀_mem
    have hspan_bot : Submodule.span ℝ
        (Set.range (pushforwardCoordVec 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) cubicCurve ξ₀)) = ⊥ := by
      rw [eq_bot_iff, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      obtain rfl := Fin.eq_zero i
      rw [hpush₀]
      simp
    rw [hspan_bot, Submodule.mem_bot] at he₀_mem
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) he₀_mem
    change (1 : ℝ) = 0 at h0
    norm_num at h0
  have hS_sub : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ 1
      (nonSingularPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (cubicCurve '' Set.univ)) := by
    change Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ 1 S
    rw [hS_eq]
    exact hsub
  obtain ⟨C, hM_S, hEmb, hnull⟩ := isNullSet_image_not_isProperAt (k := 1) isOpen_univ
    cubicCurve_contDiff.contMDiff.contMDiffOn hS_sub
  have h0_S : (0 : EuclideanSpace ℝ (Fin 2)) ∈ S := hξ₀_val ▸ hξ₀_S
  have h0_in_img : (⟨0, h0_S⟩ : S) ∈
      {p : S | ∃ ξ ∈ Set.univ, cubicCurve ξ = p.1 ∧
        ¬ IsProperAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) cubicCurve Set.univ ξ} :=
    ⟨ξ₀, Set.mem_univ _, hξ₀_val, hnprop0⟩
  refine ⟨hM_eq, hsub, hS_eq, hprop1, ⟨hξ₀_S, hnprop0⟩, C, ?_⟩
  let _ := C
  exact ⟨hM_S, hEmb, ⟨h0_S, h0_in_img⟩, ⟨⟨0, h0_S⟩, h0_in_img⟩, hnull⟩

end Witness

end Papers.arxiv_2206_15273
