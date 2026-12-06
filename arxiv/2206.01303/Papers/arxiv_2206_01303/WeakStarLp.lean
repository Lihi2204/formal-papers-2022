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

public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.MeasureTheory.Function.L1Space.Dual

import TauCeti.MeasureTheory.Function.Holder

/-!
# Weak*-Topology on `L^∞(μ)` and Representation of Weak*-Continuous Functionals

This module constructs the canonical weak*-topology on `Lp 𝕜 ∞ μ`
(`Papers.arxiv_2206_01303.LpSpace.WeakStarLp`), identifies it on finite measure spaces with
`WeakDual 𝕜 (Lp 𝕜 1 μ)` via the Riesz–Radon–Nikodym isomorphism
(`Papers.arxiv_2206_01303.LpSpace.weakStarLpEquivWeakDual`), and proves the `L^1(μ)`
representation of weak*-continuous linear functionals
(`Papers.arxiv_2206_01303.LpSpace.exists_L1_rep_of_strongDual_weakStarLp`).

## Main declarations

- `Papers.arxiv_2206_01303.LpSpace.integralPairing`,
  `Papers.arxiv_2206_01303.LpSpace.WeakStarLp`,
  `Papers.arxiv_2206_01303.LpSpace.toWeakStarLp`: the canonical integral pairing between
  `Lp 𝕜 ∞ μ` and `Lp 𝕜 1 μ`, the weak*-topological space `WeakStarLp 𝕜 μ`, and the linear
  equivalence `Lp 𝕜 ∞ μ ≃ₗ[𝕜] WeakStarLp 𝕜 μ`.
- `Papers.arxiv_2206_01303.LpSpace.continuous_integral_weakStarLp`,
  `Papers.arxiv_2206_01303.LpSpace.continuous_toWeakStarLp_comp_iff`,
  `Papers.arxiv_2206_01303.LpSpace.tendsto_toWeakStarLp_iff`: characterization of
  weak*-continuity and convergence by all `L^1(μ)`-pairings `x ↦ ∫ y, φ x y * g y ∂μ`.
- `Papers.arxiv_2206_01303.LpSpace.weakStarLpEquivWeakDual`: the topological linear
  isomorphism `WeakStarLp 𝕜 μ ≃L[𝕜] WeakDual 𝕜 (Lp 𝕜 1 μ)` on finite measure spaces.
- `Papers.arxiv_2206_01303.LpSpace.exists_L1_rep_of_strongDual_weakStarLp`: representation of
  weak*-continuous linear functionals on `WeakStarLp 𝕜 μ` by `L^1(μ)` functions.

## Source correspondence

Formalizes the weak*-topological foundations of Samuel A. Hokamp, *Spaces of Bounded Measurable
Functions Invariant Under a Group Action* (`arXiv:2206.01303v1`):

- Section 2 (`main.tex:121-122`): `LpSpace.WeakStarLp`, `LpSpace.toWeakStarLp`.
- Section 3 (`main.tex:303-305`) and Section 5 (`main.tex:387`):
  `LpSpace.continuous_integral_weakStarLp`, `LpSpace.continuous_toWeakStarLp_comp_iff`,
  `LpSpace.weakStarLpEquivWeakDual`.
- Section 5 (`main.tex:393-394`, `L^1(μ)` representation of weak*-continuous functionals):
  `LpSpace.exists_L1_rep_of_strongDual_weakStarLp`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2206_01303

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace LpSpace

/-! ### Integral pairing and weak*-topology on `Lp 𝕜 ∞ μ` -/

section WeakStarTopology

variable {𝕜 : Type*} [RCLike 𝕜] {α : Type*} [MeasurableSpace α]

variable (𝕜) in
/-- The canonical bilinear integral pairing `(f, g) ↦ ∫ x, f x * g x ∂μ` between `Lp 𝕜 ∞ μ`
and `Lp 𝕜 1 μ`. -/
@[nolint defsWithUnderscore]
noncomputable def integralPairing (μ : Measure α) :
    Lp 𝕜 ∞ μ →ₗ[𝕜] Lp 𝕜 1 μ →ₗ[𝕜] 𝕜 :=
  (ContinuousLinearMap.coeLM 𝕜).comp
    ((ContinuousLinearMap.mul 𝕜 𝕜).lpPairing μ ∞ 1).toLinearMap

variable (𝕜) in
/-- Unfolding equation for `integralPairing`. -/
theorem integralPairing_def (μ : Measure α) :
    integralPairing 𝕜 μ =
      (ContinuousLinearMap.coeLM 𝕜).comp
        ((ContinuousLinearMap.mul 𝕜 𝕜).lpPairing μ ∞ 1).toLinearMap :=
  (rfl)

@[simp, grind =]
theorem integralPairing_apply {μ : Measure α} (f : Lp 𝕜 ∞ μ) (g : Lp 𝕜 1 μ) :
    integralPairing 𝕜 μ f g = ∫ x, f x * g x ∂μ := by
  rw [integralPairing_def, LinearMap.comp_apply, ContinuousLinearMap.coeLM_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.lpPairing_mul_eq_integral]

variable (𝕜) in
/-- On a σ-finite measure space, `integralPairing` coincides with `MeasureTheory.Lp.toDual`
viewed as a bilinear map. -/
theorem integralPairing_eq_toDual (μ : Measure α) [SigmaFinite μ] :
    integralPairing 𝕜 μ =
      (ContinuousLinearMap.coeLM 𝕜).comp (Lp.toDual 𝕜 μ ∞ 1).toLinearMap := by
  ext f g
  simp

/-- On a σ-finite measure space, the integral pairing separates points of `Lp 𝕜 ∞ μ`. -/
theorem integralPairing_injective {μ : Measure α} [SigmaFinite μ] :
    Function.Injective (integralPairing 𝕜 μ) := by
  intro f₁ f₂ h
  apply (Lp.toDual 𝕜 μ ∞ 1).injective
  ext g
  simpa only [Lp.toDual_apply, integralPairing_apply] using LinearMap.congr_fun h g

variable (𝕜) in
/-- The space `Lp 𝕜 ∞ μ` equipped with the weak*-topology induced by integration against
elements of `Lp 𝕜 1 μ`. -/
@[expose, nolint defsWithUnderscore] def WeakStarLp (μ : Measure α) : Type _ :=
  WeakBilin (integralPairing 𝕜 μ)

/-- Additive group structure on `WeakStarLp 𝕜 μ`. -/
@[nolint defsWithUnderscore]
noncomputable instance instAddCommGroupWeakStarLp {μ : Measure α} :
    AddCommGroup (WeakStarLp 𝕜 μ) :=
  inferInstanceAs (AddCommGroup (WeakBilin (integralPairing 𝕜 μ)))

/-- Inhabited instance on `WeakStarLp 𝕜 μ`. -/
@[nolint defsWithUnderscore]
noncomputable instance instInhabitedWeakStarLp {μ : Measure α} :
    Inhabited (WeakStarLp 𝕜 μ) :=
  ⟨0⟩

/-- Scalar `𝕜`-module structure on `WeakStarLp 𝕜 μ`. -/
@[nolint defsWithUnderscore]
noncomputable instance instModuleWeakStarLp {μ : Measure α} :
    Module 𝕜 (WeakStarLp 𝕜 μ) :=
  inferInstanceAs (Module 𝕜 (WeakBilin (integralPairing 𝕜 μ)))

/-- Real vector space structure on `WeakStarLp 𝕜 μ`. -/
@[nolint defsWithUnderscore]
noncomputable instance instModuleRealWeakStarLp {μ : Measure α} :
    Module ℝ (WeakStarLp 𝕜 μ) :=
  inferInstanceAs (Module ℝ (WeakBilin (integralPairing 𝕜 μ)))

/-- Compatibility of the `ℝ`- and `𝕜`-actions on `WeakStarLp 𝕜 μ`. -/
instance instIsScalarTowerRealWeakStarLp {μ : Measure α} :
    IsScalarTower ℝ 𝕜 (WeakStarLp 𝕜 μ) :=
  inferInstanceAs (IsScalarTower ℝ 𝕜 (WeakBilin (integralPairing 𝕜 μ)))

/-- The weak*-topology on `WeakStarLp 𝕜 μ` induced by `integralPairing 𝕜 μ`. -/
@[nolint defsWithUnderscore]
instance instTopologicalSpaceWeakStarLp {μ : Measure α} :
    TopologicalSpace (WeakStarLp 𝕜 μ) :=
  inferInstanceAs (TopologicalSpace (WeakBilin (integralPairing 𝕜 μ)))

/-- Addition and negation are weak*-continuous on `WeakStarLp 𝕜 μ`. -/
instance instIsTopologicalAddGroupWeakStarLp {μ : Measure α} :
    IsTopologicalAddGroup (WeakStarLp 𝕜 μ) :=
  inferInstanceAs (IsTopologicalAddGroup (WeakBilin (integralPairing 𝕜 μ)))

/-- Scalar multiplication by `𝕜` is weak*-continuous on `WeakStarLp 𝕜 μ`. -/
instance instContinuousSMulWeakStarLp {μ : Measure α} :
    ContinuousSMul 𝕜 (WeakStarLp 𝕜 μ) :=
  inferInstanceAs (ContinuousSMul 𝕜 (WeakBilin (integralPairing 𝕜 μ)))

/-- Scalar multiplication by `ℝ` is weak*-continuous on `WeakStarLp 𝕜 μ`. -/
instance instContinuousSMulRealWeakStarLp {μ : Measure α} :
    ContinuousSMul ℝ (WeakStarLp 𝕜 μ) :=
  IsScalarTower.continuousSMul 𝕜

/-- The weak*-topology on `WeakStarLp 𝕜 μ` is locally convex over `ℝ`. -/
instance instLocallyConvexSpaceRealWeakStarLp {μ : Measure α} :
    LocallyConvexSpace ℝ (WeakStarLp 𝕜 μ) :=
  inferInstanceAs (LocallyConvexSpace ℝ (WeakBilin (integralPairing 𝕜 μ)))

/-- On a σ-finite measure space, `WeakStarLp 𝕜 μ` is Hausdorff. -/
instance instT2SpaceWeakStarLp {μ : Measure α} [SigmaFinite μ] :
    T2Space (WeakStarLp 𝕜 μ) :=
  (WeakBilin.isEmbedding integralPairing_injective).t2Space

variable (𝕜) in
/-- The canonical `𝕜`-linear equivalence identifying `Lp 𝕜 ∞ μ` with `WeakStarLp 𝕜 μ`. -/
@[nolint defsWithUnderscore]
noncomputable def toWeakStarLp (μ : Measure α) :
    Lp 𝕜 ∞ μ ≃ₗ[𝕜] WeakStarLp 𝕜 μ :=
  LinearEquiv.refl 𝕜 (Lp 𝕜 ∞ μ)

variable (𝕜) in
/-- Unfolding equation for `toWeakStarLp`. -/
theorem toWeakStarLp_def (μ : Measure α) :
    toWeakStarLp 𝕜 μ = LinearEquiv.refl 𝕜 (Lp 𝕜 ∞ μ) :=
  (rfl)

/-- For each `g : Lp 𝕜 1 μ`, integration `f ↦ ∫ x, f x * g x ∂μ` is continuous on
`WeakStarLp 𝕜 μ`. -/
@[fun_prop]
theorem continuous_integral_weakStarLp {μ : Measure α} (g : Lp 𝕜 1 μ) :
    Continuous (fun f : WeakStarLp 𝕜 μ ↦ ∫ x, (toWeakStarLp 𝕜 μ).symm f x * g x ∂μ) := by
  simp_rw [← integralPairing_apply]
  exact WeakBilin.eval_continuous (integralPairing 𝕜 μ) g

/-- A map `φ : X → Lp 𝕜 ∞ μ` is weak*-continuous if and only if for every `g : Lp 𝕜 1 μ`, the
scalar pairing `x ↦ ∫ y, φ x y * g y ∂μ` is continuous. -/
theorem continuous_toWeakStarLp_comp_iff {μ : Measure α} {X : Type*} [TopologicalSpace X]
    {φ : X → Lp 𝕜 ∞ μ} :
    Continuous (fun x ↦ toWeakStarLp 𝕜 μ (φ x)) ↔
      ∀ g : Lp 𝕜 1 μ, Continuous (fun x ↦ ∫ y, φ x y * g y ∂μ) := by
  refine ⟨fun h g ↦ ?_, fun h ↦ ?_⟩
  · have hcomp := (continuous_integral_weakStarLp g).comp h
    simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using hcomp
  · refine WeakBilin.continuous_of_continuous_eval (integralPairing 𝕜 μ) fun g ↦ ?_
    change Continuous (fun a ↦ integralPairing 𝕜 μ (φ a) g)
    simp_rw [integralPairing_apply]
    exact h g

/-- The norm topology on `Lp 𝕜 ∞ μ` is finer than the weak*-topology: `toWeakStarLp 𝕜 μ` is
continuous. -/
@[fun_prop]
theorem continuous_toWeakStarLp {μ : Measure α} :
    Continuous (toWeakStarLp 𝕜 μ) := by
  refine continuous_toWeakStarLp_comp_iff.2 fun g ↦ ?_
  have hcont : Continuous
      (fun f : Lp 𝕜 ∞ μ ↦ ((ContinuousLinearMap.mul 𝕜 𝕜).lpPairing μ ∞ 1 f) g) :=
    (ContinuousLinearMap.apply 𝕜 𝕜 g).continuous.comp
      ((ContinuousLinearMap.mul 𝕜 𝕜).lpPairing μ ∞ 1).continuous
  simpa only [ContinuousLinearMap.lpPairing_mul_eq_integral] using hcont

/-- On a σ-finite measure space, convergence in `WeakStarLp 𝕜 μ` is equivalent to convergence of
integrals against every `g : Lp 𝕜 1 μ`. -/
theorem tendsto_toWeakStarLp_iff {μ : Measure α} [SigmaFinite μ] {ι : Type*} {l : Filter ι}
    {φ : ι → Lp 𝕜 ∞ μ} {f : Lp 𝕜 ∞ μ} :
    Tendsto (fun i ↦ toWeakStarLp 𝕜 μ (φ i)) l (𝓝 (toWeakStarLp 𝕜 μ f)) ↔
      ∀ g : Lp 𝕜 1 μ, Tendsto (fun i ↦ ∫ x, φ i x * g x ∂μ) l (𝓝 (∫ x, f x * g x ∂μ)) := by
  refine (WeakBilin.tendsto_iff_forall_eval_tendsto (B := integralPairing 𝕜 μ)
    (f := fun i ↦ toWeakStarLp 𝕜 μ (φ i)) (x := toWeakStarLp 𝕜 μ f)
    integralPairing_injective).trans ?_
  refine forall_congr' fun g ↦ ?_
  change Tendsto (fun i ↦ integralPairing 𝕜 μ (φ i) g) l (𝓝 (integralPairing 𝕜 μ f g)) ↔ _
  simp_rw [integralPairing_apply]

variable (𝕜) in
/-- On a finite measure space, the Riesz–Radon–Nikodym theorem induces a topological `𝕜`-linear
isomorphism between `WeakStarLp 𝕜 μ` and `WeakDual 𝕜 (Lp 𝕜 1 μ)`. -/
@[nolint defsWithUnderscore]
noncomputable def weakStarLpEquivWeakDual (μ : Measure α) [IsFiniteMeasure μ] :
    WeakStarLp 𝕜 μ ≃L[𝕜] WeakDual 𝕜 (Lp 𝕜 1 μ) where
  toLinearEquiv := (toWeakStarLp 𝕜 μ).symm.trans
    ((Lp.dualOneEquiv 𝕜 μ).toLinearEquiv.trans StrongDual.toWeakDual)
  continuous_toFun := by
    refine WeakDual.continuous_of_continuous_eval fun g ↦ ?_
    change Continuous (fun a : WeakStarLp 𝕜 μ ↦
      (StrongDual.toWeakDual (Lp.dualOneEquiv 𝕜 μ ((toWeakStarLp 𝕜 μ).symm a))) g)
    have hfun : (fun a : WeakStarLp 𝕜 μ ↦
        (StrongDual.toWeakDual (Lp.dualOneEquiv 𝕜 μ ((toWeakStarLp 𝕜 μ).symm a))) g) =
        fun a : WeakStarLp 𝕜 μ ↦ ∫ x, (toWeakStarLp 𝕜 μ).symm a x * g x ∂μ := by
      ext a
      rw [StrongDual.toWeakDual_apply, Lp.coe_dualOneEquiv, Lp.toDual_apply]
    rw [hfun]
    exact continuous_integral_weakStarLp g
  continuous_invFun := by
    change Continuous (fun φ : WeakDual 𝕜 (Lp 𝕜 1 μ) ↦
      toWeakStarLp 𝕜 μ ((Lp.dualOneEquiv 𝕜 μ).symm (WeakDual.toStrongDual φ)))
    refine continuous_toWeakStarLp_comp_iff.2 fun g ↦ ?_
    have hg : (fun φ : WeakDual 𝕜 (Lp 𝕜 1 μ) ↦
        ∫ y, (Lp.dualOneEquiv 𝕜 μ).symm (WeakDual.toStrongDual φ) y * g y ∂μ) =
        fun φ : WeakDual 𝕜 (Lp 𝕜 1 μ) ↦ φ g := by
      ext φ
      rw [Lp.integral_dualOneEquiv_symm_mul, WeakDual.toStrongDual_apply]
    rw [hg]
    exact WeakDual.eval_continuous g

variable (𝕜) in
/-- Unfolding equation for the underlying linear equivalence of `weakStarLpEquivWeakDual`. -/
theorem weakStarLpEquivWeakDual_toLinearEquiv (μ : Measure α) [IsFiniteMeasure μ] :
    (weakStarLpEquivWeakDual 𝕜 μ).toLinearEquiv =
      (toWeakStarLp 𝕜 μ).symm.trans
        ((Lp.dualOneEquiv 𝕜 μ).toLinearEquiv.trans StrongDual.toWeakDual) :=
  (rfl)

/-- Applying `weakStarLpEquivWeakDual` to `toWeakStarLp 𝕜 μ f` yields `dualOneEquiv 𝕜 μ f` in
`WeakDual 𝕜 (Lp 𝕜 1 μ)`. -/
theorem weakStarLpEquivWeakDual_toWeakStarLp {μ : Measure α} [IsFiniteMeasure μ]
    (f : Lp 𝕜 ∞ μ) :
    weakStarLpEquivWeakDual 𝕜 μ (toWeakStarLp 𝕜 μ f) =
      StrongDual.toWeakDual (Lp.dualOneEquiv 𝕜 μ f) := by
  change StrongDual.toWeakDual
      (Lp.dualOneEquiv 𝕜 μ ((toWeakStarLp 𝕜 μ).symm (toWeakStarLp 𝕜 μ f))) =
    StrongDual.toWeakDual (Lp.dualOneEquiv 𝕜 μ f)
  rw [LinearEquiv.symm_apply_apply]

@[simp, grind =]
theorem weakStarLpEquivWeakDual_apply {μ : Measure α} [IsFiniteMeasure μ]
    (f : Lp 𝕜 ∞ μ) (g : Lp 𝕜 1 μ) :
    weakStarLpEquivWeakDual 𝕜 μ (toWeakStarLp 𝕜 μ f) g = ∫ x, f x * g x ∂μ := by
  rw [weakStarLpEquivWeakDual_toWeakStarLp, StrongDual.toWeakDual_apply, Lp.coe_dualOneEquiv,
    Lp.toDual_apply]

@[simp]
theorem weakStarLpEquivWeakDual_symm_toWeakDual {μ : Measure α} [IsFiniteMeasure μ]
    (φ : StrongDual 𝕜 (Lp 𝕜 1 μ)) :
    (weakStarLpEquivWeakDual 𝕜 μ).symm (StrongDual.toWeakDual φ) =
      toWeakStarLp 𝕜 μ ((Lp.dualOneEquiv 𝕜 μ).symm φ) :=
  (rfl)

/-- Every continuous `𝕜`-linear functional on `WeakStarLp 𝕜 μ` is represented by integration
against an element of `Lp 𝕜 1 μ`. -/
theorem exists_L1_rep_of_strongDual_weakStarLp {μ : Measure α}
    (Γ : StrongDual 𝕜 (WeakStarLp 𝕜 μ)) :
    ∃ h : Lp 𝕜 1 μ, ∀ F : Lp 𝕜 ∞ μ, Γ (toWeakStarLp 𝕜 μ F) = ∫ x, F x * h x ∂μ := by
  obtain ⟨h, rfl⟩ := LinearMap.dualEmbedding_surjective (integralPairing 𝕜 μ) Γ
  refine ⟨h, fun F ↦ ?_⟩
  change integralPairing 𝕜 μ F h = ∫ x, F x * h x ∂μ
  exact integralPairing_apply F h

end WeakStarTopology

end LpSpace

end Papers.arxiv_2206_01303
