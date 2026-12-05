module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Stoneham, "Constructing Well-bounded
   Operators not of type (B) on a Class of Inductive Limits", arXiv:2208.08633 (v1),
   https://arxiv.org/abs/2208.08633. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.WellBounded
public import Papers.arxiv_2208_08633.PisierSpace

import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2208_08633.ProjectionLift
import Papers.arxiv_2208_08633.ProjectionSeries
import Papers.arxiv_2208_08633.ProjectionSeriesTypeB
import Papers.arxiv_2208_08633.StepProjections

/-!
# Well-Bounded Operators Not of Type (B) on Pisier's Inductive Limits

This module completes the formalization of Stoneham (`arXiv:2208.08633v1`) under standard Lean
axioms:

1. **Shift linear isometric equivalence (`pisierShiftEquiv`)**: Identifies Pisier's inductive
   limit $X_E$ with $X_{\tilde{E}}$ via the shifted tower $E_{n+1} \simeq_{\ell i} (\tilde{E})_n$.
2. **Uniformly bounded increasing projection sequences on $X_E$
   (`exists_increasingProjSeq_pisierInductiveLimit`,
   `exists_increasingProjSeq_not_sot_pisierInductiveLimit`)**: Transports an increasing
   sequence of projections from $\tilde{E}$ to $X_{\tilde{E}} \simeq_{\ell i} X_E$ and shows
   that the lifted sequence fails to converge in the strong operator topology.
3. **Well-bounded operators not of type (B) on $X_E$
   (`exists_wellBounded_not_typeB_pisierInductiveLimit`)**: Constructs a projection-series
   operator on $X_E$ that is well-bounded yet not of type (B), together with concrete
   specializations on $E = \mathbb{C}$ and $E = \ell^2(\mathbb{N}, \mathbb{C})$.

## Source correspondence

-  (`main.tex:576-582`): `pisierShiftEquiv`,
  `exists_increasingProjSeq_pisierInductiveLimit`,
  `exists_increasingProjSeq_not_sot_pisierInductiveLimit`.
- Main Theorem (`main.tex:586-592`): `exists_wellBounded_not_typeB_pisierInductiveLimit`,
  `exists_wellBounded_not_typeB_pisierInductiveLimit_complex`,
  `exists_wellBounded_not_typeB_pisierInductiveLimit_lpTwo`.

## Formalization Notes

None.
-/

public section

open Filter Topology

namespace Papers.arxiv_2208_08633

universe u

/-! ### Part 1: Shift Linear Isometric Equivalence $X_E \simeq_{\ell i} X_{\tilde{E}}$ -/

section ShiftEquivalence

private theorem iteratedTransition_congr {𝕜 : Type*} [RCLike 𝕜]
    {E₁ E₂ : ℕ → Type*} [∀ n, NormedAddCommGroup (E₁ n)] [∀ n, NormedSpace 𝕜 (E₁ n)]
    [∀ n, NormedAddCommGroup (E₂ n)] [∀ n, NormedSpace 𝕜 (E₂ n)]
    {j₁ : ∀ n, E₁ n →ₗᵢ[𝕜] E₁ (n + 1)} {j₂ : ∀ n, E₂ n →ₗᵢ[𝕜] E₂ (n + 1)}
    (e : ∀ n, E₁ n ≃ₗᵢ[𝕜] E₂ n)
    (he : ∀ n (x : E₁ n), e (n + 1) (j₁ n x) = j₂ n (e n x))
    {m n : ℕ} (hmn : m ≤ n) (x : E₁ m) :
    e n (iteratedTransition j₁ m n hmn x) = iteratedTransition j₂ m n hmn (e m x) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    rw [iteratedTransition_succ j₁ m k hmk, iteratedTransition_succ j₂ m k hmk]
    simp [he, ih]

private noncomputable def indCongrSubmodule {𝕜 : Type*} [RCLike 𝕜]
    {E₁ : ℕ → Type*} [∀ n, NormedAddCommGroup (E₁ n)] [∀ n, NormedSpace 𝕜 (E₁ n)]
    (j₁ : ∀ n, E₁ n →ₗᵢ[𝕜] E₁ (n + 1)) :
    Submodule 𝕜 (BanachInductiveLimit j₁) :=
  ⨆ n : ℕ, LinearMap.range (indMap j₁ n).toLinearMap

private theorem mem_indCongrSubmodule_iff {𝕜 : Type*} [RCLike 𝕜]
    {E₁ : ℕ → Type*} [∀ n, NormedAddCommGroup (E₁ n)] [∀ n, NormedSpace 𝕜 (E₁ n)]
    (j₁ : ∀ n, E₁ n →ₗᵢ[𝕜] E₁ (n + 1)) (z : BanachInductiveLimit j₁) :
    z ∈ indCongrSubmodule j₁ ↔ ∃ n : ℕ, ∃ x : E₁ n, indMap j₁ n x = z := by
  let R : ℕ → Submodule 𝕜 (BanachInductiveLimit j₁) :=
    fun n ↦ LinearMap.range (indMap j₁ n).toLinearMap
  have hmono : Monotone R := by
    intro m n hmn w hw
    rcases hw with ⟨x, rfl⟩
    exact ⟨iteratedTransition j₁ m n hmn x, by simp [indMap_iteratedTransition]⟩
  change z ∈ ⨆ n : ℕ, R n ↔ _
  rw [Submodule.mem_iSup_of_directed R hmono.directed_le]
  rfl

private theorem denseRange_indCongrSubmodule {𝕜 : Type*} [RCLike 𝕜]
    {E₁ : ℕ → Type*} [∀ n, NormedAddCommGroup (E₁ n)] [∀ n, NormedSpace 𝕜 (E₁ n)]
    (j₁ : ∀ n, E₁ n →ₗᵢ[𝕜] E₁ (n + 1)) :
    DenseRange (indCongrSubmodule j₁).subtype := by
  rw [DenseRange]
  have hsub : (⋃ n : ℕ, Set.range (indMap j₁ n)) ⊆
      Set.range (indCongrSubmodule j₁).subtype := by
    rintro _ ⟨_, ⟨n, rfl⟩, x, rfl⟩
    have hx : indMap j₁ n x ∈ indCongrSubmodule j₁ :=
      (mem_indCongrSubmodule_iff j₁ _).mpr ⟨n, x, rfl⟩
    exact ⟨⟨indMap j₁ n x, hx⟩, rfl⟩
  exact (dense_iUnion_range_indMap j₁).mono hsub

private theorem indCongr_wellDefined {𝕜 : Type*} [RCLike 𝕜]
    {E₁ E₂ : ℕ → Type*} [∀ n, NormedAddCommGroup (E₁ n)] [∀ n, NormedSpace 𝕜 (E₁ n)]
    [∀ n, NormedAddCommGroup (E₂ n)] [∀ n, NormedSpace 𝕜 (E₂ n)]
    {j₁ : ∀ n, E₁ n →ₗᵢ[𝕜] E₁ (n + 1)} {j₂ : ∀ n, E₂ n →ₗᵢ[𝕜] E₂ (n + 1)}
    (e : ∀ n, E₁ n ≃ₗᵢ[𝕜] E₂ n)
    (he : ∀ n (x : E₁ n), e (n + 1) (j₁ n x) = j₂ n (e n x))
    {n m : ℕ} {x : E₁ n} {y : E₁ m} (hxy : indMap j₁ n x = indMap j₁ m y) :
    indMap j₂ n (e n x) = indMap j₂ m (e m y) := by
  wlog hnm : n ≤ m generalizing n m x y
  · exact (this hxy.symm (le_of_not_ge hnm)).symm
  rw [← indMap_iteratedTransition j₁ n m hnm x] at hxy
  have htx : iteratedTransition j₁ n m hnm x = y := (indMap j₁ m).injective hxy
  rw [← indMap_iteratedTransition j₂ n m hnm (e n x),
    ← iteratedTransition_congr e he hnm x, htx]

private noncomputable def indCongrBaseLM {𝕜 : Type*} [RCLike 𝕜]
    {E₁ E₂ : ℕ → Type*} [∀ n, NormedAddCommGroup (E₁ n)] [∀ n, NormedSpace 𝕜 (E₁ n)]
    [∀ n, NormedAddCommGroup (E₂ n)] [∀ n, NormedSpace 𝕜 (E₂ n)]
    {j₁ : ∀ n, E₁ n →ₗᵢ[𝕜] E₁ (n + 1)} {j₂ : ∀ n, E₂ n →ₗᵢ[𝕜] E₂ (n + 1)}
    (e : ∀ n, E₁ n ≃ₗᵢ[𝕜] E₂ n)
    (he : ∀ n (x : E₁ n), e (n + 1) (j₁ n x) = j₂ n (e n x)) :
    indCongrSubmodule j₁ →ₗ[𝕜] BanachInductiveLimit j₂ :=
  let hmem : ∀ z : indCongrSubmodule j₁,
      ∃ n : ℕ, ∃ x : E₁ n, indMap j₁ n x = (z : BanachInductiveLimit j₁) := fun z ↦
    (mem_indCongrSubmodule_iff j₁ z).mp z.2
  let idx : indCongrSubmodule j₁ → ℕ := fun z ↦ (hmem z).choose
  let vec : ∀ z : indCongrSubmodule j₁, E₁ (idx z) := fun z ↦ (hmem z).choose_spec.choose
  have hvec : ∀ z : indCongrSubmodule j₁, indMap j₁ (idx z) (vec z) = z := fun z ↦
    (hmem z).choose_spec.choose_spec
  let raw : indCongrSubmodule j₁ → BanachInductiveLimit j₂ := fun z ↦
    indMap j₂ (idx z) (e (idx z) (vec z))
  have hraw_eq : ∀ (n : ℕ) (x : E₁ n) (hz : indMap j₁ n x ∈ indCongrSubmodule j₁),
      raw ⟨indMap j₁ n x, hz⟩ = indMap j₂ n (e n x) := fun n x hz ↦
    indCongr_wellDefined e he (hvec ⟨indMap j₁ n x, hz⟩)
  { toFun := raw
    map_add' := fun z₁ z₂ ↦ by
      let n₁ := idx z₁
      let n₂ := idx z₂
      let N := max n₁ n₂
      let x₁ : E₁ N := iteratedTransition j₁ n₁ N (le_max_left n₁ n₂) (vec z₁)
      let x₂ : E₁ N := iteratedTransition j₁ n₂ N (le_max_right n₁ n₂) (vec z₂)
      have hz₁ : indMap j₁ N x₁ = z₁ := by
        dsimp only [x₁]; rw [indMap_iteratedTransition, hvec z₁]
      have hz₂ : indMap j₁ N x₂ = z₂ := by
        dsimp only [x₂]; rw [indMap_iteratedTransition, hvec z₂]
      have hsum : indMap j₁ N (x₁ + x₂) = (z₁ + z₂ : BanachInductiveLimit j₁) := by
        rw [map_add, hz₁, hz₂]
      have he₁ : indMap j₂ N (e N x₁) = raw z₁ := by
        dsimp only [raw, x₁]
        rw [iteratedTransition_congr e he (le_max_left n₁ n₂), indMap_iteratedTransition]
      have he₂ : indMap j₂ N (e N x₂) = raw z₂ := by
        dsimp only [raw, x₂]
        rw [iteratedTransition_congr e he (le_max_right n₁ n₂), indMap_iteratedTransition]
      calc
        raw (z₁ + z₂)
          = raw ⟨indMap j₁ N (x₁ + x₂), hsum ▸ (z₁ + z₂).2⟩ := by
            congr 1; exact Subtype.ext hsum.symm
        _ = indMap j₂ N (e N (x₁ + x₂)) := hraw_eq N (x₁ + x₂) _
        _ = indMap j₂ N (e N x₁) + indMap j₂ N (e N x₂) := by rw [map_add, map_add]
        _ = raw z₁ + raw z₂ := by rw [he₁, he₂]
    map_smul' := fun c z ↦ by
      have hsm : indMap j₁ (idx z) (c • vec z) = (c • z : BanachInductiveLimit j₁) := by
        rw [map_smul, hvec z]
      calc
        raw (c • z)
          = raw ⟨indMap j₁ (idx z) (c • vec z), hsm ▸ (c • z).2⟩ := by
            congr 1; exact Subtype.ext hsm.symm
        _ = indMap j₂ (idx z) (e (idx z) (c • vec z)) := hraw_eq (idx z) (c • vec z) _
        _ = c • raw z := by rw [map_smul, map_smul] }

private theorem indCongrBaseLM_indMap {𝕜 : Type*} [RCLike 𝕜]
    {E₁ E₂ : ℕ → Type*} [∀ n, NormedAddCommGroup (E₁ n)] [∀ n, NormedSpace 𝕜 (E₁ n)]
    [∀ n, NormedAddCommGroup (E₂ n)] [∀ n, NormedSpace 𝕜 (E₂ n)]
    {j₁ : ∀ n, E₁ n →ₗᵢ[𝕜] E₁ (n + 1)} {j₂ : ∀ n, E₂ n →ₗᵢ[𝕜] E₂ (n + 1)}
    (e : ∀ n, E₁ n ≃ₗᵢ[𝕜] E₂ n)
    (he : ∀ n (x : E₁ n), e (n + 1) (j₁ n x) = j₂ n (e n x))
    (n : ℕ) (x : E₁ n) (hz : indMap j₁ n x ∈ indCongrSubmodule j₁) :
    indCongrBaseLM e he ⟨indMap j₁ n x, hz⟩ = indMap j₂ n (e n x) := by
  let hmem : ∀ z : indCongrSubmodule j₁,
      ∃ m : ℕ, ∃ y : E₁ m, indMap j₁ m y = (z : BanachInductiveLimit j₁) := fun z ↦
    (mem_indCongrSubmodule_iff j₁ z).mp z.2
  exact indCongr_wellDefined e he (hmem ⟨indMap j₁ n x, hz⟩).choose_spec.choose_spec

private theorem norm_indCongrBaseLM {𝕜 : Type*} [RCLike 𝕜]
    {E₁ E₂ : ℕ → Type*} [∀ n, NormedAddCommGroup (E₁ n)] [∀ n, NormedSpace 𝕜 (E₁ n)]
    [∀ n, NormedAddCommGroup (E₂ n)] [∀ n, NormedSpace 𝕜 (E₂ n)]
    {j₁ : ∀ n, E₁ n →ₗᵢ[𝕜] E₁ (n + 1)} {j₂ : ∀ n, E₂ n →ₗᵢ[𝕜] E₂ (n + 1)}
    (e : ∀ n, E₁ n ≃ₗᵢ[𝕜] E₂ n)
    (he : ∀ n (x : E₁ n), e (n + 1) (j₁ n x) = j₂ n (e n x))
    (z : indCongrSubmodule j₁) :
    ‖indCongrBaseLM e he z‖ = ‖(indCongrSubmodule j₁).subtype z‖ := by
  obtain ⟨n, x, hx⟩ := (mem_indCongrSubmodule_iff j₁ z).mp z.2
  have hz : z = ⟨indMap j₁ n x, hx ▸ z.2⟩ := Subtype.ext hx.symm
  rw [hz, indCongrBaseLM_indMap e he]
  change ‖indMap j₂ n (e n x)‖ = ‖indMap j₁ n x‖
  rw [LinearIsometry.norm_map, LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]

private noncomputable def indCongrLinearIsometry {𝕜 : Type*} [RCLike 𝕜]
    {E₁ E₂ : ℕ → Type*} [∀ n, NormedAddCommGroup (E₁ n)] [∀ n, NormedSpace 𝕜 (E₁ n)]
    [∀ n, NormedAddCommGroup (E₂ n)] [∀ n, NormedSpace 𝕜 (E₂ n)]
    {j₁ : ∀ n, E₁ n →ₗᵢ[𝕜] E₁ (n + 1)} {j₂ : ∀ n, E₂ n →ₗᵢ[𝕜] E₂ (n + 1)}
    (e : ∀ n, E₁ n ≃ₗᵢ[𝕜] E₂ n)
    (he : ∀ n (x : E₁ n), e (n + 1) (j₁ n x) = j₂ n (e n x)) :
    BanachInductiveLimit j₁ →ₗᵢ[𝕜] BanachInductiveLimit j₂ :=
  (indCongrBaseLM e he).extendOfIsometry (denseRange_indCongrSubmodule j₁)
    (norm_indCongrBaseLM e he)

private theorem indCongrLinearIsometry_indMap {𝕜 : Type*} [RCLike 𝕜]
    {E₁ E₂ : ℕ → Type*} [∀ n, NormedAddCommGroup (E₁ n)] [∀ n, NormedSpace 𝕜 (E₁ n)]
    [∀ n, NormedAddCommGroup (E₂ n)] [∀ n, NormedSpace 𝕜 (E₂ n)]
    {j₁ : ∀ n, E₁ n →ₗᵢ[𝕜] E₁ (n + 1)} {j₂ : ∀ n, E₂ n →ₗᵢ[𝕜] E₂ (n + 1)}
    (e : ∀ n, E₁ n ≃ₗᵢ[𝕜] E₂ n)
    (he : ∀ n (x : E₁ n), e (n + 1) (j₁ n x) = j₂ n (e n x))
    (n : ℕ) (x : E₁ n) :
    indCongrLinearIsometry e he (indMap j₁ n x) = indMap j₂ n (e n x) := by
  have hx : indMap j₁ n x ∈ indCongrSubmodule j₁ :=
    (mem_indCongrSubmodule_iff j₁ _).mpr ⟨n, x, rfl⟩
  let z : indCongrSubmodule j₁ := ⟨indMap j₁ n x, hx⟩
  change ((indCongrBaseLM e he).extendOfIsometry (denseRange_indCongrSubmodule j₁)
      (norm_indCongrBaseLM e he)) ((indCongrSubmodule j₁).subtype z) =
    indMap j₂ n (e n x)
  rw [LinearMap.extendOfIsometry_eq]
  exact indCongrBaseLM_indMap e he n x hx

private noncomputable def indCongrEquiv {𝕜 : Type*} [RCLike 𝕜]
    {E₁ E₂ : ℕ → Type*} [∀ n, NormedAddCommGroup (E₁ n)] [∀ n, NormedSpace 𝕜 (E₁ n)]
    [∀ n, NormedAddCommGroup (E₂ n)] [∀ n, NormedSpace 𝕜 (E₂ n)]
    {j₁ : ∀ n, E₁ n →ₗᵢ[𝕜] E₁ (n + 1)} {j₂ : ∀ n, E₂ n →ₗᵢ[𝕜] E₂ (n + 1)}
    (e : ∀ n, E₁ n ≃ₗᵢ[𝕜] E₂ n)
    (he : ∀ n (x : E₁ n), e (n + 1) (j₁ n x) = j₂ n (e n x)) :
    BanachInductiveLimit j₁ ≃ₗᵢ[𝕜] BanachInductiveLimit j₂ :=
  let F := indCongrLinearIsometry e he
  LinearIsometryEquiv.ofSurjective F fun y ↦ by
    have hsub : (⋃ n : ℕ, Set.range (indMap j₂ n)) ⊆ Set.range F := by
      rintro _ ⟨_, ⟨n, rfl⟩, w, rfl⟩
      exact ⟨indMap j₁ n ((e n).symm w), by
        rw [indCongrLinearIsometry_indMap, (e n).apply_symm_apply]⟩
    have huniv : (Set.univ : Set (BanachInductiveLimit j₂)) ⊆ Set.range F := by
      rw [← (dense_iUnion_range_indMap j₂).closure_eq]
      exact closure_minimal hsub F.isometry.isUniformInducing.isComplete_range.isClosed
    exact huniv (Set.mem_univ y)

private theorem indCongrEquiv_indMap {𝕜 : Type*} [RCLike 𝕜]
    {E₁ E₂ : ℕ → Type*} [∀ n, NormedAddCommGroup (E₁ n)] [∀ n, NormedSpace 𝕜 (E₁ n)]
    [∀ n, NormedAddCommGroup (E₂ n)] [∀ n, NormedSpace 𝕜 (E₂ n)]
    {j₁ : ∀ n, E₁ n →ₗᵢ[𝕜] E₁ (n + 1)} {j₂ : ∀ n, E₂ n →ₗᵢ[𝕜] E₂ (n + 1)}
    (e : ∀ n, E₁ n ≃ₗᵢ[𝕜] E₂ n)
    (he : ∀ n (x : E₁ n), e (n + 1) (j₁ n x) = j₂ n (e n x))
    (n : ℕ) (x : E₁ n) :
    indCongrEquiv e he (indMap j₁ n x) = indMap j₂ n (e n x) :=
  indCongrLinearIsometry_indMap e he n x

private noncomputable def pisierStepBundle
    (b : Σ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X),
      PLift (CompleteSpace X)) :
    Σ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X), PLift (CompleteSpace X) :=
  let ⟨X, hNACG, hNS, ⟨hCS⟩⟩ := b
  let _ := hNACG
  let _ := hNS
  let _ := hCS
  ⟨PisierStep X, inferInstance, inferInstance, ⟨inferInstance⟩⟩

private noncomputable def pisierStepBundleEmbed
    (b : Σ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X),
      PLift (CompleteSpace X)) :
    @LinearIsometry ℂ ℂ _ _ (RingHom.id ℂ) b.1 (pisierStepBundle b).1
      b.2.1.toSeminormedAddCommGroup (pisierStepBundle b).2.1.toSeminormedAddCommGroup
      b.2.2.1.toModule (pisierStepBundle b).2.2.1.toModule :=
  @pisierEmbed b.1 b.2.1 b.2.2.1 b.2.2.2.down

private theorem pisierIterBundle_succ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (n : ℕ) :
    pisierIterBundle E (n + 1) = pisierIterBundle (PisierStep E) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change pisierStepBundle (pisierIterBundle E (n + 1)) =
      pisierStepBundle (pisierIterBundle (PisierStep E) n)
    rw [ih]

private noncomputable def pisierBundleEquiv
    {b₁ b₂ : Σ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X),
      PLift (CompleteSpace X)}
    (h : b₁ = b₂) :
    @LinearIsometryEquiv ℂ ℂ _ _ (RingHom.id ℂ) (RingHom.id ℂ) _ _
      b₁.1 b₂.1 b₁.2.1.toSeminormedAddCommGroup b₂.2.1.toSeminormedAddCommGroup
      b₁.2.2.1.toModule b₂.2.2.1.toModule :=
  h ▸ @LinearIsometryEquiv.refl ℂ b₁.1 _
    b₁.2.1.toSeminormedAddCommGroup b₁.2.2.1.toModule

private theorem pisierBundleEquiv_stepEmbed
    {b₁ b₂ : Σ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X),
      PLift (CompleteSpace X)}
    (h₁ : b₁ = b₂) (h₂ : pisierStepBundle b₁ = pisierStepBundle b₂) (x : b₁.1) :
    pisierBundleEquiv h₂ (pisierStepBundleEmbed b₁ x) =
      pisierStepBundleEmbed b₂ (pisierBundleEquiv h₁ x) := by
  subst h₁
  rw [Subsingleton.elim h₂ rfl]
  rfl

/-- Canonical stage linear isometric equivalence identifying `PisierIter E (n + 1)` with
`PisierIter (PisierStep E) n`. -/
noncomputable def pisierIterShiftEquiv (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (n : ℕ) :
    PisierIter E (n + 1) ≃ₗᵢ[ℂ] PisierIter (PisierStep E) n :=
  pisierBundleEquiv (pisierIterBundle_succ E n)

@[simp]
theorem pisierIterShiftEquiv_zero (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (x : PisierStep E) :
    pisierIterShiftEquiv E 0 x = x := by
  dsimp only [pisierIterShiftEquiv]
  rw [Subsingleton.elim (pisierIterBundle_succ E 0) rfl]
  rfl

@[simp]
theorem pisierIterShiftEquiv_zero_symm (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (x : PisierStep E) :
    (pisierIterShiftEquiv E 0).symm x = x := by
  dsimp only [pisierIterShiftEquiv]
  rw [Subsingleton.elim (pisierIterBundle_succ E 0) rfl]
  rfl

private theorem pisierIterShiftEquiv_embed (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (n : ℕ) (x : PisierIter E (n + 1)) :
    pisierIterShiftEquiv E (n + 1) (pisierIterEmbed E (n + 1) x) =
      pisierIterEmbed (PisierStep E) n (pisierIterShiftEquiv E n x) := by
  rw [pisierIterEmbed_apply, pisierIterEmbed_apply]
  exact pisierBundleEquiv_stepEmbed (pisierIterBundle_succ E n)
    (pisierIterBundle_succ E (n + 1)) x

/-- Shift linear isometric equivalence identifying Pisier's inductive limit $X_E$ with
$X_{\tilde{E}}$. -/
noncomputable def pisierShiftEquiv (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] :
    PisierInductiveLimit E ≃ₗᵢ[ℂ] PisierInductiveLimit (PisierStep E) :=
  (indShiftEquiv (pisierIterEmbed E)).trans
    (indCongrEquiv (pisierIterShiftEquiv E) (pisierIterShiftEquiv_embed E))

@[simp]
theorem pisierShiftEquiv_toInd_succ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (n : ℕ) (x : PisierIter E (n + 1)) :
    pisierShiftEquiv E (pisierToInd E (n + 1) x) =
      pisierToInd (PisierStep E) n (pisierIterShiftEquiv E n x) := by
  dsimp only [pisierShiftEquiv]
  rw [pisierToInd_def, pisierToInd_def, LinearIsometryEquiv.trans_apply,
    indShiftEquiv_indMap_succ, indCongrEquiv_indMap]

@[simp]
theorem pisierShiftEquiv_symm_toInd (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (n : ℕ) (x : PisierIter (PisierStep E) n) :
    (pisierShiftEquiv E).symm (pisierToInd (PisierStep E) n x) =
      pisierToInd E (n + 1) ((pisierIterShiftEquiv E n).symm x) := by
  apply (pisierShiftEquiv E).injective
  rw [LinearIsometryEquiv.apply_symm_apply, pisierShiftEquiv_toInd_succ,
    LinearIsometryEquiv.apply_symm_apply]

@[simp]
theorem pisierShiftEquiv_toInd_zero (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (x : E) :
    pisierShiftEquiv E (pisierToInd E 0 x) = pisierToInd (PisierStep E) 0 (pisierEmbed E x) := by
  rw [← pisierToInd_embed E 0 (x : PisierIter E 0), pisierShiftEquiv_toInd_succ,
    pisierIterEmbed_apply E 0 (x : PisierIter E 0)]
  exact congrArg (pisierToInd (PisierStep E) 0) (pisierIterShiftEquiv_zero E (pisierEmbed E x))

end ShiftEquivalence

/-! ### Part 2: Increasing Projection Sequences and Main Well-Boundedness Theorem -/

section MainTheorems

private noncomputable def conjByLinearIsometryEquiv {X : Type*} {Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (e : X ≃ₗᵢ[ℂ] Y) (T : Y →L[ℂ] Y) : X →L[ℂ] X :=
  e.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv T

private theorem conjByLinearIsometryEquiv_apply {X : Type*} {Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (e : X ≃ₗᵢ[ℂ] Y) (T : Y →L[ℂ] Y) (x : X) :
    conjByLinearIsometryEquiv e T x = e.symm (T (e x)) := by
  simp [conjByLinearIsometryEquiv, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply]

private theorem norm_conjByLinearIsometryEquiv_le {X : Type*} {Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (e : X ≃ₗᵢ[ℂ] Y) (T : Y →L[ℂ] Y) :
    ‖conjByLinearIsometryEquiv e T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ ?_
  rw [conjByLinearIsometryEquiv_apply, e.symm.norm_map]
  exact (T.le_opNorm (e x)).trans_eq (by rw [e.norm_map])

private theorem isIncreasingProjSeq_conjByLinearIsometryEquiv {X : Type*} {Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (e : X ≃ₗᵢ[ℂ] Y) {R : ℕ → Y →L[ℂ] Y}
    (hR : ContinuousLinearMap.IsIncreasingProjSeq R)
    (hbdd : BddAbove (Set.range fun n ↦ ‖R n‖)) :
    ContinuousLinearMap.IsIncreasingProjSeq (fun n ↦ conjByLinearIsometryEquiv e (R n)) ∧
      BddAbove (Set.range fun n ↦ ‖conjByLinearIsometryEquiv e (R n)‖) := by
  have hcomp : ∀ k l : ℕ,
      (conjByLinearIsometryEquiv e (R k)).comp (conjByLinearIsometryEquiv e (R l)) =
        conjByLinearIsometryEquiv e (R (min k l)) := fun k l ↦ by
    ext x
    simp only [ContinuousLinearMap.comp_apply, conjByLinearIsometryEquiv_apply,
      e.apply_symm_apply]
    have hkl := DFunLike.congr_fun (hR.comp_eq_min k l) (e x)
    exact congrArg e.symm hkl
  have hidem : ∀ k : ℕ, IsIdempotentElem (conjByLinearIsometryEquiv e (R k)) := fun k ↦ by
    change (conjByLinearIsometryEquiv e (R k)).comp (conjByLinearIsometryEquiv e (R k)) =
      conjByLinearIsometryEquiv e (R k)
    rw [hcomp, min_self]
  have hinj : Function.Injective (fun n ↦ conjByLinearIsometryEquiv e (R n)) := fun k l heq ↦ by
    apply hR.injective
    ext y
    have hval := congrArg (fun T : X →L[ℂ] X ↦ e (T (e.symm y))) heq
    simpa [conjByLinearIsometryEquiv_apply] using hval
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨ContinuousLinearMap.isIncreasingProjSeq_iff.mpr ⟨hidem, hcomp, hinj⟩,
    ⟨max C 0, ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  exact (norm_conjByLinearIsometryEquiv_le e (R n)).trans
    ((hC ⟨n, rfl⟩).trans (le_max_left C 0))

/-- For every nontrivial complex Banach space `E`, Pisier's inductive limit
`PisierInductiveLimit E` admits a uniformly bounded increasing sequence of continuous linear
projections that fails to converge in the strong operator topology. -/
theorem exists_increasingProjSeq_not_sot_pisierInductiveLimit
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Nontrivial E] :
    ∃ P : ℕ → PisierInductiveLimit E →L[ℂ] PisierInductiveLimit E,
      ContinuousLinearMap.IsIncreasingProjSeq P ∧
      BddAbove (Set.range fun k ↦ ‖P k‖) ∧
      ∃ x : PisierInductiveLimit E, ¬ ∃ y : PisierInductiveLimit E,
        Tendsto (fun k ↦ P k x) atTop (𝓝 y) := by
  obtain ⟨P_step, hP_step_inc, hP_step_bdd⟩ := exists_increasingProjSeq_pisierStep E
  obtain ⟨P_ind, hP_ind_inc, hP_ind_bdd, _, hP_ind_toInd⟩ :=
    exists_lift_increasingProjSeq_pisierInd hP_step_inc hP_step_bdd
  let e : PisierInductiveLimit E ≃ₗᵢ[ℂ] PisierInductiveLimit (PisierStep E) :=
    pisierShiftEquiv E
  let P_hat : ℕ → PisierInductiveLimit E →L[ℂ] PisierInductiveLimit E :=
    fun k ↦ conjByLinearIsometryEquiv e (P_ind k)
  obtain ⟨hP_hat_inc, hP_hat_bdd⟩ :=
    isIncreasingProjSeq_conjByLinearIsometryEquiv e hP_ind_inc hP_ind_bdd
  obtain ⟨z, hz⟩ := exists_not_tendsto_pisierStepProj hP_step_inc
  let x₀ : PisierInductiveLimit E := e.symm (pisierToInd (PisierStep E) 1 z)
  refine ⟨P_hat, hP_hat_inc, hP_hat_bdd, x₀, ?_⟩
  rintro ⟨y, hy⟩
  have hiter_eq : ∀ k : ℕ,
      P_hat k x₀ = e.symm (pisierToInd (PisierStep E) 1 (pisierStepProj (P_step k) z)) :=
    fun k ↦ by
      dsimp only [P_hat, x₀]
      rw [conjByLinearIsometryEquiv_apply, e.apply_symm_apply, hP_ind_toInd k 1 z,
        pisierIterProj_succ, pisierIterProj_zero]
      rfl
  have hcauchy_hat : CauchySeq (fun k ↦ P_hat k x₀) := hy.cauchySeq
  have h_iso : Isometry (fun w : PisierStep (PisierStep E) ↦
      e.symm (pisierToInd (PisierStep E) 1 w)) :=
    e.symm.isometry.comp (pisierToInd (PisierStep E) 1).isometry
  have hcauchy_step : CauchySeq (fun k ↦ pisierStepProj (P_step k) z) := by
    rw [Metric.cauchySeq_iff] at hcauchy_hat ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_hat ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [← h_iso.dist_eq, ← hiter_eq m, ← hiter_eq n]
    exact hN m hm n hn
  exact hz (cauchySeq_tendsto_of_complete hcauchy_step)

/-- For every nontrivial complex Banach space `E`, Pisier's inductive limit
`PisierInductiveLimit E` admits a uniformly bounded increasing sequence of continuous linear
projections. -/
theorem exists_increasingProjSeq_pisierInductiveLimit
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Nontrivial E] :
    ∃ P : ℕ → PisierInductiveLimit E →L[ℂ] PisierInductiveLimit E,
      ContinuousLinearMap.IsIncreasingProjSeq P ∧ BddAbove (Set.range fun k ↦ ‖P k‖) := by
  obtain ⟨P, hP_inc, hP_bdd, _⟩ := exists_increasingProjSeq_not_sot_pisierInductiveLimit E
  exact ⟨P, hP_inc, hP_bdd⟩

/-- For every nontrivial complex Banach space `E`, Pisier's inductive limit
`PisierInductiveLimit E` admits a well-bounded continuous linear operator that is not of
type (B). -/
theorem exists_wellBounded_not_typeB_pisierInductiveLimit
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Nontrivial E] :
    ∃ T : PisierInductiveLimit E →L[ℂ] PisierInductiveLimit E,
      T.IsWellBounded ∧ ¬ T.IsWellBoundedTypeB := by
  obtain ⟨P, hP_inc, hP_bdd, x₀, hx₀⟩ := exists_increasingProjSeq_not_sot_pisierInductiveLimit E
  let lam : ℕ → ℝ := fun k ↦ 1 - (1 / 2 : ℝ) ^ k
  have hstrict : StrictMono lam := fun i j hij ↦ by
    dsimp only [lam]
    have hpow : (1 / 2 : ℝ) ^ j < (1 / 2 : ℝ) ^ i :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hij
    linarith
  have hlim : Tendsto lam atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [lam] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  refine ⟨projSeriesOp lam P, isWellBounded_projSeriesOp hstrict.monotone hlim hP_inc hP_bdd, ?_⟩
  rw [isWellBoundedTypeB_projSeriesOp_iff_forall_exists_tendsto hstrict hlim hP_inc hP_bdd]
  intro hall
  exact hx₀ (hall x₀)

/-- Intended-domain specialization for the one-dimensional Hilbert space `ℂ`:
`PisierInductiveLimit ℂ` admits a well-bounded operator that is not of type (B). -/
theorem exists_wellBounded_not_typeB_pisierInductiveLimit_complex :
    ∃ T : PisierInductiveLimit ℂ →L[ℂ] PisierInductiveLimit ℂ,
      T.IsWellBounded ∧ ¬ T.IsWellBoundedTypeB :=
  exists_wellBounded_not_typeB_pisierInductiveLimit ℂ

/-- Intended-domain specialization for the infinite-dimensional Hilbert space
`lp (fun _ : ℕ ↦ ℂ) 2`: `PisierInductiveLimit (lp (fun _ : ℕ ↦ ℂ) 2)` admits a well-bounded
operator that is not of type (B). -/
theorem exists_wellBounded_not_typeB_pisierInductiveLimit_lpTwo :
    ∃ T : PisierInductiveLimit (lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ]
        PisierInductiveLimit (lp (fun _ : ℕ ↦ ℂ) 2),
      T.IsWellBounded ∧ ¬ T.IsWellBoundedTypeB := by
  have _ : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) :=
    ⟨⟨lp.single 2 0 (1 : ℂ), 0, fun h ↦ by
      simpa using congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f 0) h⟩⟩
  exact exists_wellBounded_not_typeB_pisierInductiveLimit (lp (fun _ : ℕ ↦ ℂ) 2)

end MainTheorems

end Papers.arxiv_2208_08633
