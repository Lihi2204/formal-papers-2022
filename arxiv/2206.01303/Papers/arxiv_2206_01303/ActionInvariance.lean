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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.UrysohnsLemma

/-!
# Group-Invariant Function Spaces, Equivariance, Minimality, and Stabilizer Subspaces

This module formalizes the group-action preliminaries on raw function spaces and `C(X, ℂ)` from
Samuel A. Hokamp, *Spaces of Bounded Measurable Functions Invariant Under a Group Action*
(`arXiv:2206.01303v1`), Sections 2 and 3.

## Main declarations

- `Papers.arxiv_2206_01303.RawFn.IsActionInvariantSet`,
  `Papers.arxiv_2206_01303.RawFn.IsActionInvariantSubspace`: `G`-invariance for subsets and
  `ℂ`-subspaces of `X → ℂ`.
- `Papers.arxiv_2206_01303.ContinuousFn.continuousFnSubmodule`,
  `Papers.arxiv_2206_01303.ContinuousFn.isActionInvariantSubspace_continuousFnSubmodule_iff`:
  `C(X, ℂ)` as a subspace of `X → ℂ` and continuity of each action map `x ↦ α • x` iff `C(X, ℂ)`
  is `G`-invariant.
- `Papers.arxiv_2206_01303.ContinuousFn.precompSMul`,
  `Papers.arxiv_2206_01303.ContinuousFn.continuous_precompSMul`: bijective `𝕜`-linear isometries
  `f ↦ f ∘ (α • ·)` on `C(X, E)` and strong continuity of the orbit map `α ↦ precompSMul α f`.
- `Papers.arxiv_2206_01303.ContinuousFn.IsActionInvariantSet`,
  `Papers.arxiv_2206_01303.ContinuousFn.IsActionInvariant`,
  `Papers.arxiv_2206_01303.ContinuousFn.IsActionInvariant.topologicalClosure`: `G`-invariance
  in `C(X, ℂ)` and its preservation under uniform closure.
- `Papers.arxiv_2206_01303.ContinuousFn.IsActionEquivariantBetween`,
  `Papers.arxiv_2206_01303.ContinuousFn.IsActionEquivariant`: linear maps commuting with `G`.
- `Papers.arxiv_2206_01303.ContinuousFn.IsActionMinimal`: `G`-minimal subspaces of `C(X, ℂ)`.
- `Papers.arxiv_2206_01303.ContinuousFn.stabilizerInvariantSubspace`: stabilizer-invariant
  subspaces `H(x) ⊆ C(X, ℂ)`.

## Source correspondence

- Definition 2.3 (`main.tex:138-140`): `RawFn.IsActionInvariantSet`,
  `RawFn.IsActionInvariantSubspace`, `ContinuousFn.IsActionInvariantSet`,
  `ContinuousFn.IsActionInvariant`.
- Remark 2.4 (`main.tex:142-145`):
  `ContinuousFn.isActionInvariantSubspace_continuousFnSubmodule_iff`.
- Definition 2.6 (`main.tex:171-173`, Definition 2.3 of Hokamp, `arXiv:2110.12060`):
  `ContinuousFn.IsActionEquivariantBetween`, `ContinuousFn.IsActionEquivariant`.
- Definition 2.7 (`main.tex:175-177`, Definition 2.4 of Hokamp, `arXiv:2110.12060`):
  `ContinuousFn.IsActionMinimal`.
- Definition 2.8 (`main.tex:193-197`, Definition 4.1 of Hokamp, `arXiv:2110.12060`):
  `ContinuousFn.stabilizerInvariantSubspace`.
- Theorem 3.1 (`main.tex:285-293`, `C(X)` case): `ContinuousFn.precompSMul`.
- Corollary 3.2 (`main.tex:295-297`, `C(X)` case): `ContinuousFn.IsActionInvariantSet.closure`,
  `ContinuousFn.IsActionInvariant.topologicalClosure`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2206_01303

open Filter Set TopologicalSpace
open scoped Topology

/-! ### `G`-invariant spaces of raw functions `X → ℂ` -/

namespace RawFn

section RawInvariance

variable (G : Type*) {X : Type*} [SMul G X]

/-- A subset `Y` of `X → ℂ` is invariant under `G` if `x ↦ f (α • x)` lies in `Y` for all `f ∈ Y`
and `α : G`. -/
@[expose, nolint defsWithUnderscore] def IsActionInvariantSet (Y : Set (X → ℂ)) : Prop :=
  ∀ ⦃f : X → ℂ⦄, f ∈ Y → ∀ α : G, (fun x ↦ f (α • x)) ∈ Y

/-- Unfolding equation for `IsActionInvariantSet`. -/
theorem isActionInvariantSet_def (Y : Set (X → ℂ)) :
    IsActionInvariantSet G Y = (∀ ⦃f⦄, f ∈ Y → ∀ α : G, (fun x ↦ f (α • x)) ∈ Y) := rfl

@[simp, grind =] theorem isActionInvariantSet_iff {Y : Set (X → ℂ)} :
    IsActionInvariantSet G Y ↔ ∀ ⦃f⦄, f ∈ Y → ∀ α : G, (fun x ↦ f (α • x)) ∈ Y := Iff.rfl

/-- A `ℂ`-linear subspace `Y` of `X → ℂ` is invariant under `G` if `x ↦ f (α • x)` lies in `Y` for
all `f ∈ Y` and `α : G`. -/
@[expose, nolint defsWithUnderscore]
def IsActionInvariantSubspace (Y : Submodule ℂ (X → ℂ)) : Prop :=
  ∀ ⦃f : X → ℂ⦄, f ∈ Y → ∀ α : G, (fun x ↦ f (α • x)) ∈ Y

/-- Unfolding equation for `IsActionInvariantSubspace`. -/
theorem isActionInvariantSubspace_def (Y : Submodule ℂ (X → ℂ)) :
    IsActionInvariantSubspace G Y = (∀ ⦃f⦄, f ∈ Y → ∀ α : G, (fun x ↦ f (α • x)) ∈ Y) := rfl

@[simp, grind =] theorem isActionInvariantSubspace_iff {Y : Submodule ℂ (X → ℂ)} :
    IsActionInvariantSubspace G Y ↔ ∀ ⦃f⦄, f ∈ Y → ∀ α : G, (fun x ↦ f (α • x)) ∈ Y := Iff.rfl

/-- The trivial subspace `⊥ ≤ X → ℂ` is `G`-invariant. -/
theorem IsActionInvariantSubspace.bot :
    IsActionInvariantSubspace G (⊥ : Submodule ℂ (X → ℂ)) := by
  intro f hf α; rw [Submodule.mem_bot] at hf ⊢; ext x; simp [hf]

/-- The whole function space `⊤ ≤ X → ℂ` is `G`-invariant. -/
theorem IsActionInvariantSubspace.top :
    IsActionInvariantSubspace G (⊤ : Submodule ℂ (X → ℂ)) := fun _ _ _ ↦ Submodule.mem_top

end RawInvariance

end RawFn

/-! ### `G`-invariant spaces of continuous functions, `G`-equivariance, `G`-minimality, and
`H(x)` -/

namespace ContinuousFn

/-- Continuous complex-valued functions on `X` viewed as a `ℂ`-linear subspace of `X → ℂ`. -/
@[expose, nolint defsWithUnderscore]
def continuousFnSubmodule (X : Type*) [TopologicalSpace X] : Submodule ℂ (X → ℂ) where
  carrier := {f : X → ℂ | Continuous f}
  zero_mem' := continuous_zero
  add_mem' hf hg := hf.add hg
  smul_mem' _ _ hf := continuous_const.smul hf

/-- Unfolding equation for `continuousFnSubmodule`. -/
theorem continuousFnSubmodule_def (X : Type*) [TopologicalSpace X] :
    (continuousFnSubmodule X : Set (X → ℂ)) = {f : X → ℂ | Continuous f} := rfl

@[simp, grind =] theorem mem_continuousFnSubmodule_iff {X : Type*} [TopologicalSpace X]
    {f : X → ℂ} : f ∈ continuousFnSubmodule X ↔ Continuous f := Iff.rfl

/-- On a compact Hausdorff space `X`, the subspace of continuous complex-valued functions is
invariant under `G` if and only if every action map `x ↦ α • x` (`α : G`) is continuous. -/
theorem isActionInvariantSubspace_continuousFnSubmodule_iff {G X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [SMul G X] :
    RawFn.IsActionInvariantSubspace G (continuousFnSubmodule X) ↔
      ∀ α : G, Continuous (fun x : X ↦ α • x) := by
  refine ⟨fun hinv α ↦ ?_, fun hcont _ hf α ↦ hf.comp (hcont α)⟩
  rw [continuous_iff_isClosed]; intro s hs
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro x hx
  obtain ⟨g, hg0, hg1, -⟩ := exists_continuous_zero_one_of_isClosed (X := X)
    isClosed_singleton hs (disjoint_singleton_left.mpr hx)
  have hcomp : Continuous (fun y : X ↦ (g (α • y) : ℂ)) :=
    hinv (Complex.continuous_ofReal.comp g.continuous) α
  exact ⟨{y : X | (g (α • y) : ℂ) ≠ 1}, fun y hy hmem ↦ hy (by simp [hg1 hmem]),
    isOpen_ne_fun hcomp continuous_const, by change (g (α • x) : ℂ) ≠ 1; simp [hg0 rfl]⟩

section PrecompSMul

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompactSpace X]

/-- Precomposition `f ↦ (x ↦ f (α • x))` as a `𝕜`-linear isometric equivalence on `C(X, E)` for a
compact space `X`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def precompSMul (α : G) : C(X, E) ≃ₗᵢ[𝕜] C(X, E) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun f ↦ f.comp ⟨fun x ↦ α • x, continuous_const_smul α⟩
      invFun := fun f ↦ f.comp ⟨fun x ↦ α⁻¹ • x, continuous_const_smul α⁻¹⟩
      left_inv := fun f ↦ by ext x; simp
      right_inv := fun f ↦ by ext x; simp
      map_add' := fun f g ↦ by ext x; simp
      map_smul' := fun c f ↦ by ext x; simp }
    (fun f ↦ (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦
      ContinuousMap.norm_coe_le_norm f (α • x))
    (fun f ↦ (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦
      ContinuousMap.norm_coe_le_norm f (α⁻¹ • x))

/-- Unfolding equation for `precompSMul`. -/
theorem precompSMul_def (α : G) (f : C(X, E)) :
    precompSMul (𝕜 := 𝕜) α f = f.comp ⟨fun x ↦ α • x, continuous_const_smul α⟩ := rfl

@[simp, grind =] theorem precompSMul_apply (α : G) (f : C(X, E)) (x : X) :
    precompSMul (𝕜 := 𝕜) α f x = f (α • x) := by
  rw [precompSMul_def]; rfl

@[simp] theorem precompSMul_symm (α : G) :
    (precompSMul α : C(X, E) ≃ₗᵢ[𝕜] C(X, E)).symm = precompSMul α⁻¹ := by
  ext f x; rfl

@[simp] theorem precompSMul_one (f : C(X, E)) : precompSMul (𝕜 := 𝕜) (1 : G) f = f := by
  ext x; simp

/-- Contravariant group composition law `precompSMul (α * β) = precompSMul β ∘ precompSMul α`. -/
theorem precompSMul_mul (α β : G) (f : C(X, E)) :
    precompSMul (𝕜 := 𝕜) (α * β) f = precompSMul (𝕜 := 𝕜) β (precompSMul (𝕜 := 𝕜) α f) := by
  ext x; simp [mul_smul]

@[simp] theorem precompSMul_inv_precompSMul (α : G) (f : C(X, E)) :
    precompSMul (𝕜 := 𝕜) α⁻¹ (precompSMul (𝕜 := 𝕜) α f) = f := by
  rw [← precompSMul_mul, mul_inv_cancel, precompSMul_one]

@[simp] theorem precompSMul_precompSMul_inv (α : G) (f : C(X, E)) :
    precompSMul (𝕜 := 𝕜) α (precompSMul (𝕜 := 𝕜) α⁻¹ f) = f := by
  rw [← precompSMul_mul, inv_mul_cancel, precompSMul_one]

/-- `precompSMul α` preserves the supremum norm on `C(X, E)`. -/
theorem norm_precompSMul (α : G) (f : C(X, E)) : ‖precompSMul (𝕜 := 𝕜) α f‖ = ‖f‖ :=
  (precompSMul (𝕜 := 𝕜) α).norm_map f

end PrecompSMul

/-- Strong continuity of the orbit map `α ↦ precompSMul α f` from `G` into `C(X, E)` equipped with
the supremum norm on a compact space `X`. -/
theorem continuous_precompSMul {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [CompactSpace X] [MulAction G X] [ContinuousSMul G X]
    {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] (f : C(X, E)) :
    Continuous (fun α : G ↦ precompSMul (𝕜 := 𝕜) α f) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (f.continuous.comp (continuous_fst.smul continuous_snd))

section InvariantSubspaces

variable (G : Type*) {X : Type*} [Group G] [TopologicalSpace X] [CompactSpace X]
  [MulAction G X] [ContinuousConstSMul G X]

/-- A subset `Y` of `C(X, ℂ)` is `G`-invariant if `precompSMul α f ∈ Y` for all `f ∈ Y`, `α : G`. -/
@[expose, nolint defsWithUnderscore] def IsActionInvariantSet (Y : Set C(X, ℂ)) : Prop :=
  ∀ ⦃f : C(X, ℂ)⦄, f ∈ Y → ∀ α : G, precompSMul (𝕜 := ℂ) α f ∈ Y

/-- Unfolding equation for `IsActionInvariantSet`. -/
theorem isActionInvariantSet_def (Y : Set C(X, ℂ)) :
    IsActionInvariantSet G Y = (∀ ⦃f⦄, f ∈ Y → ∀ α : G, precompSMul (𝕜 := ℂ) α f ∈ Y) := rfl

@[simp, grind =]
theorem isActionInvariantSet_iff {Y : Set C(X, ℂ)} :
    IsActionInvariantSet G Y ↔ ∀ ⦃f⦄, f ∈ Y → ∀ α : G, precompSMul (𝕜 := ℂ) α f ∈ Y := Iff.rfl

variable {G} in
/-- The uniform closure of a `G`-invariant subset of `C(X, ℂ)` is `G`-invariant. -/
theorem IsActionInvariantSet.closure {Y : Set C(X, ℂ)} (hY : IsActionInvariantSet G Y) :
    IsActionInvariantSet G (closure Y) :=
  fun _ hf α ↦ map_mem_closure (precompSMul (𝕜 := ℂ) α).continuous hf fun _ hg ↦ hY hg α

/-- A `ℂ`-linear subspace `Y` of `C(X, ℂ)` is `G`-invariant if `precompSMul α f ∈ Y` for all
`f ∈ Y` and `α : G`. -/
@[expose, nolint defsWithUnderscore] def IsActionInvariant (Y : Submodule ℂ C(X, ℂ)) : Prop :=
  ∀ ⦃f : C(X, ℂ)⦄, f ∈ Y → ∀ α : G, precompSMul (𝕜 := ℂ) α f ∈ Y

/-- Unfolding equation for `IsActionInvariant`. -/
theorem isActionInvariant_def (Y : Submodule ℂ C(X, ℂ)) :
    IsActionInvariant G Y = (∀ ⦃f⦄, f ∈ Y → ∀ α : G, precompSMul (𝕜 := ℂ) α f ∈ Y) := rfl

@[simp, grind =]
theorem isActionInvariant_iff {Y : Submodule ℂ C(X, ℂ)} :
    IsActionInvariant G Y ↔ ∀ ⦃f⦄, f ∈ Y → ∀ α : G, precompSMul (𝕜 := ℂ) α f ∈ Y := Iff.rfl

/-- The trivial subspace `⊥ ≤ C(X, ℂ)` is `G`-invariant. -/
theorem IsActionInvariant.bot : IsActionInvariant G (⊥ : Submodule ℂ C(X, ℂ)) := by
  intro f hf α; rw [Submodule.mem_bot] at hf ⊢; simp [hf]

/-- The whole space `⊤ ≤ C(X, ℂ)` is `G`-invariant. -/
theorem IsActionInvariant.top : IsActionInvariant G (⊤ : Submodule ℂ C(X, ℂ)) :=
  fun _ _ _ ↦ Submodule.mem_top

variable {G} in
/-- The supremum of two `G`-invariant subspaces of `C(X, ℂ)` is `G`-invariant. -/
theorem IsActionInvariant.sup {Y₁ Y₂ : Submodule ℂ C(X, ℂ)}
    (h₁ : IsActionInvariant G Y₁) (h₂ : IsActionInvariant G Y₂) :
    IsActionInvariant G (Y₁ ⊔ Y₂) := by
  intro f hf α; rcases Submodule.mem_sup.mp hf with ⟨y, hy, z, hz, rfl⟩
  rw [map_add]; exact add_mem (Submodule.mem_sup_left (h₁ hy α)) (Submodule.mem_sup_right (h₂ hz α))

variable {G} in
/-- The intersection of two `G`-invariant subspaces of `C(X, ℂ)` is `G`-invariant. -/
theorem IsActionInvariant.inf {Y₁ Y₂ : Submodule ℂ C(X, ℂ)}
    (h₁ : IsActionInvariant G Y₁) (h₂ : IsActionInvariant G Y₂) :
    IsActionInvariant G (Y₁ ⊓ Y₂) := fun _ hf α ↦ ⟨h₁ hf.1 α, h₂ hf.2 α⟩

variable {G} in
/-- The supremum of an arbitrary family of `G`-invariant subspaces of `C(X, ℂ)` is `G`-invariant. -/
theorem IsActionInvariant.iSup {ι : Sort*} {Y : ι → Submodule ℂ C(X, ℂ)}
    (hY : ∀ i, IsActionInvariant G (Y i)) : IsActionInvariant G (⨆ i, Y i) := by
  intro f hf α; induction hf using Submodule.iSup_induction' with
  | mem i y hy => exact Submodule.mem_iSup_of_mem i (hY i hy α)
  | zero => simp
  | add _ _ _ _ hy hz => rw [map_add]; exact add_mem hy hz

variable {G} in
/-- Membership of `precompSMul α f` in a `G`-invariant subspace is equivalent to `f ∈ Y`. -/
theorem IsActionInvariant.precompSMul_mem_iff {Y : Submodule ℂ C(X, ℂ)}
    (hY : IsActionInvariant G Y) (α : G) {f : C(X, ℂ)} :
    precompSMul (𝕜 := ℂ) α f ∈ Y ↔ f ∈ Y := ⟨fun h ↦ by simpa using hY h α⁻¹, fun h ↦ hY h α⟩

variable {G} in
/-- The uniform closure of a `G`-invariant subspace of `C(X, ℂ)` is `G`-invariant. -/
theorem IsActionInvariant.topologicalClosure {Y : Submodule ℂ C(X, ℂ)}
    (hY : IsActionInvariant G Y) : IsActionInvariant G Y.topologicalClosure :=
  IsActionInvariantSet.closure hY

/-- A `ℂ`-linear map `T : Y₁ →ₗ[ℂ] Y₂` between `G`-invariant subspaces of `C(X, ℂ)` commutes with
`G` if `T (f ∘ φ_α) = (T f) ∘ φ_α` for all `f ∈ Y₁` and `α : G`. -/
@[expose, nolint defsWithUnderscore] def IsActionEquivariantBetween {Y₁ Y₂ : Submodule ℂ C(X, ℂ)}
    (hY₁ : IsActionInvariant G Y₁) (hY₂ : IsActionInvariant G Y₂) (T : Y₁ →ₗ[ℂ] Y₂) : Prop :=
  ∀ (f : Y₁) (α : G),
    T ⟨precompSMul (𝕜 := ℂ) α f.1, hY₁ f.2 α⟩ = ⟨precompSMul (𝕜 := ℂ) α (T f).1, hY₂ (T f).2 α⟩

/-- Unfolding equation for `IsActionEquivariantBetween`. -/
theorem isActionEquivariantBetween_def {Y₁ Y₂ : Submodule ℂ C(X, ℂ)}
    (hY₁ : IsActionInvariant G Y₁) (hY₂ : IsActionInvariant G Y₂) (T : Y₁ →ₗ[ℂ] Y₂) :
    IsActionEquivariantBetween G hY₁ hY₂ T = (∀ (f : Y₁) (α : G),
      T ⟨precompSMul (𝕜 := ℂ) α f.1, hY₁ f.2 α⟩ =
        ⟨precompSMul (𝕜 := ℂ) α (T f).1, hY₂ (T f).2 α⟩) := rfl

@[simp, grind =]
theorem isActionEquivariantBetween_iff {Y₁ Y₂ : Submodule ℂ C(X, ℂ)}
    {hY₁ : IsActionInvariant G Y₁} {hY₂ : IsActionInvariant G Y₂} {T : Y₁ →ₗ[ℂ] Y₂} :
    IsActionEquivariantBetween G hY₁ hY₂ T ↔ ∀ (f : Y₁) (α : G),
      T ⟨precompSMul (𝕜 := ℂ) α f.1, hY₁ f.2 α⟩ =
        ⟨precompSMul (𝕜 := ℂ) α (T f).1, hY₂ (T f).2 α⟩ := Iff.rfl

variable {G} in
/-- The zero linear map between `G`-invariant subspaces commutes with `G`. -/
theorem IsActionEquivariantBetween.zero {Y₁ Y₂ : Submodule ℂ C(X, ℂ)}
    (hY₁ : IsActionInvariant G Y₁) (hY₂ : IsActionInvariant G Y₂) :
    IsActionEquivariantBetween G hY₁ hY₂ (0 : Y₁ →ₗ[ℂ] Y₂) := by intro _ _; ext x; simp

variable {G} in
/-- Scalar multiples of a `G`-equivariant linear map commute with `G`. -/
theorem IsActionEquivariantBetween.smul {Y₁ Y₂ : Submodule ℂ C(X, ℂ)}
    {hY₁ : IsActionInvariant G Y₁} {hY₂ : IsActionInvariant G Y₂}
    {T : Y₁ →ₗ[ℂ] Y₂} (hT : IsActionEquivariantBetween G hY₁ hY₂ T) (c : ℂ) :
    IsActionEquivariantBetween G hY₁ hY₂ (c • T) := by
  intro f α; ext x
  simpa using congrArg (c * ·) (DFunLike.congr_fun (congrArg Subtype.val (hT f α)) x)

variable {G} in
/-- Composition of `G`-equivariant linear maps commutes with `G`. -/
theorem IsActionEquivariantBetween.comp {Y₁ Y₂ Y₃ : Submodule ℂ C(X, ℂ)}
    {hY₁ : IsActionInvariant G Y₁} {hY₂ : IsActionInvariant G Y₂} {hY₃ : IsActionInvariant G Y₃}
    {S : Y₂ →ₗ[ℂ] Y₃} {T : Y₁ →ₗ[ℂ] Y₂} (hS : IsActionEquivariantBetween G hY₂ hY₃ S)
    (hT : IsActionEquivariantBetween G hY₁ hY₂ T) :
    IsActionEquivariantBetween G hY₁ hY₃ (S.comp T) := by
  intro f α; rw [LinearMap.comp_apply, hT f α, hS (T f) α]; rfl

/-- A linear transformation `T : Y →ₗ[ℂ] Y` on a `G`-invariant subspace `Y ⊆ C(X, ℂ)` commutes with
`G` if `T (f ∘ φ_α) = (T f) ∘ φ_α` for all `f ∈ Y` and `α : G`. -/
@[expose, nolint defsWithUnderscore]
def IsActionEquivariant {Y : Submodule ℂ C(X, ℂ)} (hY : IsActionInvariant G Y)
    (T : Y →ₗ[ℂ] Y) : Prop := IsActionEquivariantBetween G hY hY T

/-- Unfolding equation for `IsActionEquivariant`. -/
theorem isActionEquivariant_def {Y : Submodule ℂ C(X, ℂ)} (hY : IsActionInvariant G Y)
    (T : Y →ₗ[ℂ] Y) : IsActionEquivariant G hY T = IsActionEquivariantBetween G hY hY T := rfl

@[simp, grind =]
theorem isActionEquivariant_iff {Y : Submodule ℂ C(X, ℂ)} {hY : IsActionInvariant G Y}
    {T : Y →ₗ[ℂ] Y} : IsActionEquivariant G hY T ↔ ∀ (f : Y) (α : G),
      T ⟨precompSMul (𝕜 := ℂ) α f.1, hY f.2 α⟩ =
        ⟨precompSMul (𝕜 := ℂ) α (T f).1, hY (T f).2 α⟩ := Iff.rfl

variable {G} in
/-- The identity map on a `G`-invariant subspace commutes with `G`. -/
theorem IsActionEquivariant.id {Y : Submodule ℂ C(X, ℂ)} (hY : IsActionInvariant G Y) :
    IsActionEquivariant G hY (LinearMap.id : Y →ₗ[ℂ] Y) := fun _ _ ↦ rfl

/-- A subspace `Y ⊆ C(X, ℂ)` is `G`-minimal if it is nonzero, `G`-invariant, and contains no
proper nonzero `G`-invariant subspace. -/
@[expose, nolint defsWithUnderscore] def IsActionMinimal (Y : Submodule ℂ C(X, ℂ)) : Prop :=
  Y ≠ ⊥ ∧ IsActionInvariant G Y ∧
    ∀ Z : Submodule ℂ C(X, ℂ), Z ≤ Y → IsActionInvariant G Z → Z = ⊥ ∨ Z = Y

/-- Unfolding equation for `IsActionMinimal`. -/
theorem isActionMinimal_def (Y : Submodule ℂ C(X, ℂ)) : IsActionMinimal G Y =
    (Y ≠ ⊥ ∧ IsActionInvariant G Y ∧
      ∀ Z : Submodule ℂ C(X, ℂ), Z ≤ Y → IsActionInvariant G Z → Z = ⊥ ∨ Z = Y) := rfl

@[simp, grind =]
theorem isActionMinimal_iff {Y : Submodule ℂ C(X, ℂ)} : IsActionMinimal G Y ↔
    Y ≠ ⊥ ∧ IsActionInvariant G Y ∧
      ∀ Z : Submodule ℂ C(X, ℂ), Z ≤ Y → IsActionInvariant G Z → Z = ⊥ ∨ Z = Y := Iff.rfl

variable {G} in
/-- Every `G`-minimal subspace is nonzero. -/
theorem IsActionMinimal.ne_bot {Y : Submodule ℂ C(X, ℂ)} (hY : IsActionMinimal G Y) : Y ≠ ⊥ :=
  hY.1

variable {G} in
/-- Every `G`-minimal subspace is nontrivial. -/
theorem IsActionMinimal.nontrivial {Y : Submodule ℂ C(X, ℂ)} (hY : IsActionMinimal G Y) :
    Nontrivial Y := Submodule.nontrivial_iff_ne_bot.mpr hY.1

variable {G} in
/-- Every `G`-minimal subspace is `G`-invariant. -/
theorem IsActionMinimal.isActionInvariant {Y : Submodule ℂ C(X, ℂ)} (hY : IsActionMinimal G Y) :
    IsActionInvariant G Y := hY.2.1

variable {G} in
/-- A `G`-invariant subspace of a `G`-minimal subspace is either `⊥` or the whole space. -/
theorem IsActionMinimal.eq_bot_or_eq_of_le {Y Z : Submodule ℂ C(X, ℂ)}
    (hY : IsActionMinimal G Y) (hZY : Z ≤ Y) (hZ : IsActionInvariant G Z) : Z = ⊥ ∨ Z = Y :=
  hY.2.2 Z hZY hZ

variable {G} in
/-- Every `1`-dimensional `G`-invariant subspace of `C(X, ℂ)` is `G`-minimal. -/
theorem IsActionMinimal.of_finrank_eq_one {Y : Submodule ℂ C(X, ℂ)}
    (hinv : IsActionInvariant G Y) (hdim : Module.finrank ℂ Y = 1) : IsActionMinimal G Y := by
  have : FiniteDimensional ℂ Y := FiniteDimensional.of_finrank_eq_succ hdim
  refine ⟨fun hbot ↦ zero_ne_one (by rwa [hbot, finrank_bot] at hdim), hinv, fun Z hZY _ ↦ ?_⟩
  have : FiniteDimensional ℂ Z := Submodule.finiteDimensional_of_le hZY
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hdim ▸ Submodule.finrank_mono hZY) with h0 | h1
  · exact Or.inl (Submodule.finrank_eq_zero.mp h0)
  · exact Or.inr (Submodule.eq_of_le_of_finrank_eq hZY (h1.trans hdim.symm))

/-- For `x : X`, the subspace `H(x) ⊆ C(X, ℂ)` of continuous functions unchanged under every
group element `α : G` stabilizing `x` (`α • x = x`). -/
@[expose, nolint defsWithUnderscore]
def stabilizerInvariantSubspace (x : X) : Submodule ℂ C(X, ℂ) where
  carrier := {f : C(X, ℂ) | ∀ α : G, α • x = x → f = precompSMul (𝕜 := ℂ) α f}
  zero_mem' _ _ := by simp
  add_mem' hf hg α hα := by rw [map_add, ← hf α hα, ← hg α hα]
  smul_mem' _ _ hf α hα := by rw [map_smul, ← hf α hα]

/-- Unfolding equation for `stabilizerInvariantSubspace`. -/
theorem stabilizerInvariantSubspace_def (x : X) :
    (stabilizerInvariantSubspace G x : Set C(X, ℂ)) =
      {f : C(X, ℂ) | ∀ α : G, α • x = x → f = precompSMul (𝕜 := ℂ) α f} := rfl

@[simp, grind =]
theorem mem_stabilizerInvariantSubspace_iff {x : X} {f : C(X, ℂ)} :
    f ∈ stabilizerInvariantSubspace G x ↔
      ∀ α : G, α • x = x → f = precompSMul (𝕜 := ℂ) α f := Iff.rfl

/-- Each stabilizer-invariant subspace `H(x)` is uniformly closed in `C(X, ℂ)`. -/
theorem isClosed_stabilizerInvariantSubspace (x : X) :
    IsClosed (stabilizerInvariantSubspace G x : Set C(X, ℂ)) := by
  have heq : (stabilizerInvariantSubspace G x : Set C(X, ℂ)) =
      ⋂ (α : G) (_ : α • x = x), {f : C(X, ℂ) | f = precompSMul (𝕜 := ℂ) α f} := by ext f; simp
  rw [heq]
  exact isClosed_iInter fun α ↦ isClosed_iInter fun _ ↦
    isClosed_eq continuous_id (precompSMul (𝕜 := ℂ) α).continuous

/-- Constant functions belong to `H(x)`. -/
theorem const_mem_stabilizerInvariantSubspace (x : X) (c : ℂ) :
    ContinuousMap.const X c ∈ stabilizerInvariantSubspace G x := by intro _ _; ext; rfl

/-- Covariance of `H(x)` under the group action: `f ∈ H(β • x)` iff `precompSMul β f ∈ H(x)`. -/
theorem mem_stabilizerInvariantSubspace_smul_iff (β : G) (x : X) (f : C(X, ℂ)) :
    f ∈ stabilizerInvariantSubspace G (β • x) ↔
      precompSMul (𝕜 := ℂ) β f ∈ stabilizerInvariantSubspace G x := by
  refine ⟨fun hf α hα ↦ ?_, fun hf α hα ↦ ?_⟩
  · have hstab : (β * α * β⁻¹) • (β • x) = β • x := by simp [mul_smul, inv_smul_smul, hα]
    ext y; simpa [mul_smul] using DFunLike.congr_fun (hf (β * α * β⁻¹) hstab) (β • y)
  · have hstab : (β⁻¹ * α * β) • x = x := by rw [mul_assoc, mul_smul, mul_smul, hα, inv_smul_smul]
    ext y; simpa [mul_smul] using DFunLike.congr_fun (hf (β⁻¹ * α * β) hstab) (β⁻¹ • y)

/-- Each `H(x)` is closed under pointwise multiplication. -/
theorem mul_mem_stabilizerInvariantSubspace {x : X} {f g : C(X, ℂ)}
    (hf : f ∈ stabilizerInvariantSubspace G x) (hg : g ∈ stabilizerInvariantSubspace G x) :
    f * g ∈ stabilizerInvariantSubspace G x := by
  intro α hα; ext y
  have h1 := DFunLike.congr_fun (hf α hα) y
  have h2 := DFunLike.congr_fun (hg α hα) y
  simp only [precompSMul_apply, ContinuousMap.mul_apply] at h1 h2 ⊢
  rw [← h1, ← h2]

/-- Each `H(x)` is closed under pointwise complex conjugation (`star`). -/
theorem star_mem_stabilizerInvariantSubspace {x : X} {f : C(X, ℂ)}
    (hf : f ∈ stabilizerInvariantSubspace G x) :
    star f ∈ stabilizerInvariantSubspace G x := by
  intro α hα; ext y
  simpa using congrArg (starRingEnd ℂ) (DFunLike.congr_fun (hf α hα) y)

end InvariantSubspaces

end ContinuousFn

end Papers.arxiv_2206_01303
