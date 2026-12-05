module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Akshay Kumar and Varun Jindal, "The finest locally convex topology of an extended locally convex
space", arXiv:2208.00389 (v1), https://arxiv.org/abs/2208.00389. Original paper copyright (c) 2022
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.LocallyConvex.Separation
public import Papers.arxiv_2208_00389.Structure

import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The Finest Locally Convex Topology of an Extended Locally Convex Space

This module formalizes Section 3 (with separation and examples split into `Separation.lean` and
the function-space application in `FunctionSpace.lean`) of Kumar and Jindal, constructing the
finest locally convex topology $\tau_F$ coarser than a given extended locally convex topology $\tau$
and proving its core seminorm, dual, finitely-compatible-norm, and Hausdorff properties.

## Main declarations

- `ExtendedLocallyConvex.IsLocallyConvexTopology`, `ExtendedLocallyConvex.flcTopology`: the
  canonical finest locally convex topology $\tau_F$ coarser than an elcs topology $\tau$
  (Theorem 3.2 and Definition 3.3).
- `ExtendedLocallyConvex.flcTopology_isLocallyConvex`, `ExtendedLocallyConvex.le_flcTopology`,
  `ExtendedLocallyConvex.flcTopology_le_of_le`, `ExtendedLocallyConvex.exists_unique_flcTopology`:
  existence, uniqueness, and universal property of $\tau_F$ (Theorem 3.2 ).
- `ExtendedLocallyConvex.exists_le_minkowski_of_continuous_seminorm`: Lemma 3.4.
- `ExtendedLocallyConvex.continuous_seminorm_iff_flc`: Theorem 3.5, showing $(X, \tau)$ and
  $(X, \tau_F)$ have the same continuous seminorms.
- `ExtendedLocallyConvex.continuous_linearMap_iff_flc`: Corollary 3.6, showing $(X, \tau)$ and
  $(X, \tau_F)$
  have the same continuous dual.
- `ExtendedLocallyConvex.IsFinitelyCompatibleNorm`,
  `ExtendedLocallyConvex.flcTopology_eq_finitelyCompatible`: Definition 3.7 and coincidence
  $\tau_F = \tau_{P_X}$ for an extended
  normed linear space.
- `ExtendedLocallyConvex.t2Space_iff_flc`: Proposition 3.9.
- `ExtendedLocallyConvex.exists_continuous_linearMap_ne_zero`: Corollary 3.10.

## Source correspondence

`reference_file.tex` (`arXiv:2208.00389v1`):
- Section 3, Theorem 3.2 & Definition 3.3:
  `flcTopology`, `flcTopology_isLocallyConvex`, `le_flcTopology`, `flcTopology_le_of_le`,
  `exists_unique_flcTopology`.
- Section 3, Lemma 3.4:
  `exists_le_minkowski_of_continuous_seminorm`.
- Section 3, Theorem 3.5:
  `continuous_seminorm_iff_flc`.
- Section 3, Corollary 3.6:
  `continuous_linearMap_iff_flc`.
- Section 3, Definition 3.7:
  `IsFinitelyCompatibleNorm`, `flcTopology_eq_finitelyCompatible`.
- Section 3, Proposition 3.9:
  `t2Space_iff_flc`.
- Section 3, Corollary 3.10:
  `exists_continuous_linearMap_ne_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ComplexOrder ENNReal Pointwise

namespace Papers.arxiv_2208_00389

namespace ExtendedLocallyConvex

section WithTopologyWrappers

private def WithTopology (X : Type*) (_ : TopologicalSpace X) : Type _ := X

private instance instTopWithTopology {X : Type*} (τ : TopologicalSpace X) :
    TopologicalSpace (WithTopology X τ) := τ

private instance instAddWithTopology {X : Type*} [AddCommGroup X] (τ : TopologicalSpace X) :
    AddCommGroup (WithTopology X τ) := inferInstanceAs (AddCommGroup X)

private instance instModWithTopology {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (τ : TopologicalSpace X) : Module 𝕜 (WithTopology X τ) := inferInstanceAs (Module 𝕜 X)

private instance instTowerWithTopology {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [SMul ℝ 𝕜] [IsScalarTower ℝ 𝕜 X] (τ : TopologicalSpace X) :
    IsScalarTower ℝ 𝕜 (WithTopology X τ) := inferInstanceAs (IsScalarTower ℝ 𝕜 X)

end WithTopologyWrappers

section Construction

variable {𝕜 X : Type*}

/-- Predicate characterizing when a topology `σ` on a `𝕜`-vector space `X` is a locally convex
vector topology (`IsTopologicalAddGroup`, `ContinuousSMul 𝕜`, `LocallyConvexSpace ℝ`). -/
def IsLocallyConvexTopology (𝕜 : Type*) (X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] (σ : TopologicalSpace X) : Prop :=
  @IsTopologicalAddGroup X σ _ ∧ @ContinuousSMul 𝕜 X _ _ σ ∧ @LocallyConvexSpace ℝ X _ _ _ _ σ

theorem isLocallyConvexTopology_def [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Module ℝ X]
    (σ : TopologicalSpace X) :
    IsLocallyConvexTopology 𝕜 X σ =
      (@IsTopologicalAddGroup X σ _ ∧ @ContinuousSMul 𝕜 X _ _ σ ∧
        @LocallyConvexSpace ℝ X _ _ _ _ σ) :=
  rfl

/-- The family of all `τ`-continuous real-valued `𝕜`-seminorms on `(X, τ)`. -/
def continuousSeminormSet [SeminormedRing 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] : Set (Seminorm 𝕜 X) :=
  {p : Seminorm 𝕜 X | Continuous p}

@[simp]
theorem mem_continuousSeminormSet [SeminormedRing 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] {p : Seminorm 𝕜 X} :
    p ∈ continuousSeminormSet (𝕜 := 𝕜) (X := X) ↔ Continuous p :=
  Iff.rfl

/-- The family of all `τ`-continuous `𝕜`-seminorms indexed by themselves. -/
def continuousSeminormFamily [SeminormedRing 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] :
    SeminormFamily 𝕜 X (continuousSeminormSet (𝕜 := 𝕜) (X := X)) :=
  fun p ↦ p.1

theorem continuousSeminormFamily_def [SeminormedRing 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] :
    continuousSeminormFamily (𝕜 := 𝕜) (X := X) = fun p ↦ p.1 :=
  rfl

@[simp]
theorem continuousSeminormFamily_apply [SeminormedRing 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (p : continuousSeminormSet (𝕜 := 𝕜) (X := X)) (x : X) :
    continuousSeminormFamily p x = p.1 x :=
  rfl

/-- The finest locally convex topology `τ_F` coarser than `τ`, generated by the family of all
`τ`-continuous seminorms. -/
@[instance_reducible]
noncomputable def flcTopology (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] : TopologicalSpace X :=
  (continuousSeminormFamily (𝕜 := 𝕜) (X := X)).moduleFilterBasis.topology

theorem flcTopology_def [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] :
    flcTopology 𝕜 (X := X) =
      (continuousSeminormFamily (𝕜 := 𝕜) (X := X)).moduleFilterBasis.topology :=
  rfl

variable [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]

/-- `(X, τ_F)` has `WithSeminorms` with respect to the family of all `τ`-continuous seminorms. -/
theorem withSeminorms_flcTopology [t : TopologicalSpace X] :
    @WithSeminorms 𝕜 X (@continuousSeminormSet 𝕜 X _ _ _ t) _ _ _
      (@continuousSeminormFamily 𝕜 X _ _ _ t) (@flcTopology 𝕜 X _ _ _ t) := by
  let _ : TopologicalSpace X := @flcTopology 𝕜 X _ _ _ t
  exact ⟨rfl⟩

variable [Module ℝ X] [IsScalarTower ℝ 𝕜 X]

/-- `(X, τ_F)` is a locally convex topological vector space over `𝕜`. -/
theorem flcTopology_isLocallyConvex [t : TopologicalSpace X] :
    IsLocallyConvexTopology 𝕜 X (@flcTopology 𝕜 X _ _ _ t) := by
  let _ : TopologicalSpace X := @flcTopology 𝕜 X _ _ _ t
  have hws : WithSeminorms (@continuousSeminormFamily 𝕜 X _ _ _ t) :=
    @withSeminorms_flcTopology 𝕜 X _ _ _ t
  exact ⟨hws.isTopologicalAddGroup, hws.continuousSMul, hws.toLocallyConvexSpace⟩

omit [Module ℝ X] [IsScalarTower ℝ 𝕜 X] in
/-- Continuity of a finite supremum of continuous seminorms under an arbitrary topology `t`. -/
theorem continuous_finset_sup_seminorm {ι : Type*} [t : TopologicalSpace X]
    (s : Finset ι) (f : ι → Seminorm 𝕜 X) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (⇑(s.sup f : Seminorm 𝕜 X)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    exact continuous_const
  | insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous (⇑(s.sup f : Seminorm 𝕜 X)) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sup_insert]
    exact h1.max h2

/-- The finest locally convex topology `τ_F` is coarser than `τ` (in Mathlib's `TopologicalSpace`
order, `t ≤ flcTopology 𝕜`, i.e., every `τ_F`-open set is `τ`-open). -/
theorem le_flcTopology [t : TopologicalSpace X] [IsTopologicalAddGroup X] :
    t ≤ @flcTopology 𝕜 X _ _ _ t := by
  have haddF : @IsTopologicalAddGroup X (@flcTopology 𝕜 X _ _ _ t) _ :=
    (@flcTopology_isLocallyConvex 𝕜 X _ _ _ _ _ t).1
  have hwsF : @WithSeminorms 𝕜 X _ _ _ _ (@continuousSeminormFamily 𝕜 X _ _ _ t)
      (@flcTopology 𝕜 X _ _ _ t) := @withSeminorms_flcTopology 𝕜 X _ _ _ t
  refine topologicalSpace_le_of_nhds_zero inferInstance haddF fun V hV ↦ ?_
  have hbasis : (@nhds X (@flcTopology 𝕜 X _ _ _ t) 0).HasBasis
      (fun sr : Finset (@continuousSeminormSet 𝕜 X _ _ _ t) × ℝ ↦ 0 < sr.2)
      (fun sr ↦ (sr.1.sup (@continuousSeminormFamily 𝕜 X _ _ _ t)).ball 0 sr.2) := by
    let _ : TopologicalSpace X := @flcTopology 𝕜 X _ _ _ t
    exact hwsF.hasBasis_zero_ball
  obtain ⟨⟨s, r⟩, hr, hsub⟩ := hbasis.mem_iff.mp hV
  let q : Seminorm 𝕜 X := s.sup (@continuousSeminormFamily 𝕜 X _ _ _ t)
  have hcont_sup : Continuous q :=
    continuous_finset_sup_seminorm s (@continuousSeminormFamily 𝕜 X _ _ _ t) fun p _ ↦ p.2
  have hopen : IsOpen (q.ball 0 r) := by
    have heq : q.ball 0 r = q ⁻¹' Iio r := by
      ext x
      simp
    rw [heq]
    exact hcont_sup.isOpen_preimage (Iio r) isOpen_Iio
  have hmem0 : (0 : X) ∈ q.ball 0 r := by
    simpa [Seminorm.mem_ball_zero] using hr
  exact Filter.mem_of_superset (hopen.mem_nhds hmem0) hsub

/-- If `σ` is any locally convex vector topology on `X` coarser than `τ` (`t ≤ σ`), then `σ` is
coarser than `τ_F` (`flcTopology 𝕜 ≤ σ`). -/
theorem flcTopology_le_of_le [t : TopologicalSpace X]
    {σ : TopologicalSpace X} (hσ : IsLocallyConvexTopology 𝕜 X σ) (hστ : t ≤ σ) :
    @flcTopology 𝕜 X _ _ _ t ≤ σ := by
  have haddF : @IsTopologicalAddGroup X (@flcTopology 𝕜 X _ _ _ t) _ :=
    (@flcTopology_isLocallyConvex 𝕜 X _ _ _ _ _ t).1
  have hwsF : @WithSeminorms 𝕜 X _ _ _ _ (@continuousSeminormFamily 𝕜 X _ _ _ t)
      (@flcTopology 𝕜 X _ _ _ t) := @withSeminorms_flcTopology 𝕜 X _ _ _ t
  refine topologicalSpace_le_of_nhds_zero haddF hσ.1 fun V hV ↦ ?_
  have _ : IsTopologicalAddGroup (WithTopology X σ) := hσ.1
  have _ : ContinuousSMul 𝕜 (WithTopology X σ) := hσ.2.1
  have _ : LocallyConvexSpace ℝ (WithTopology X σ) := hσ.2.2
  have _ : ContinuousSMul ℝ (WithTopology X σ) := IsScalarTower.continuousSMul 𝕜
  have _ : LocallyConvexSpace 𝕜 (WithTopology X σ) := by
    rw [locallyConvexSpace_iff_exists_convex_subset]
    intro x W hW
    obtain ⟨S, hS, hSc, hSW⟩ :=
      (locallyConvexSpace_iff_exists_convex_subset ℝ (WithTopology X σ)).mp inferInstance x W hW
    exact ⟨S, hS, convex_RCLike_iff_convex_real.mpr hSc, hSW⟩
  obtain ⟨U, ⟨hU_0, hU_open, hU_bal, hU_conv⟩, hUV⟩ :=
    (nhds_hasBasis_absConvex_open 𝕜 (WithTopology X σ)).mem_iff.mp hV
  have hU_nhds : U ∈ 𝓝 (0 : WithTopology X σ) := hU_open.mem_nhds hU_0
  have hU_abs : Absorbent ℝ (U : Set (WithTopology X σ)) :=
    absorbent_nhds_zero (E := WithTopology X σ) hU_nhds
  have hU_convR : Convex ℝ (U : Set (WithTopology X σ)) :=
    convex_RCLike_iff_convex_real.mp hU_conv
  let p : Seminorm 𝕜 X := gaugeSeminorm (E := WithTopology X σ) hU_bal hU_convR hU_abs
  have hp_cont_σ : @Continuous X ℝ σ _ p :=
    continuous_gauge (E := WithTopology X σ) hU_convR hU_nhds
  have hp_cont_t : @Continuous X ℝ t _ p := by
    rw [@continuous_def X ℝ t _]
    intro W hW
    exact hστ (p ⁻¹' W) (@Continuous.isOpen_preimage X ℝ σ _ p hp_cont_σ W hW)
  have hball_eq : p.ball 0 1 = U :=
    gaugeSeminorm_ball_one (E := WithTopology X σ) (hs₀ := hU_bal) (hs₁ := hU_convR)
      (hs₂ := hU_abs) hU_open
  have hball_mem : p.ball 0 1 ∈ @nhds X (@flcTopology 𝕜 X _ _ _ t) 0 := by
    have hcontF : @Continuous X ℝ (@flcTopology 𝕜 X _ _ _ t) _ p := by
      let _ : TopologicalSpace X := @flcTopology 𝕜 X _ _ _ t
      exact hwsF.continuous_seminorm ⟨p, hp_cont_t⟩
    have hopenF : @IsOpen X (@flcTopology 𝕜 X _ _ _ t) (p.ball 0 1) := by
      have heq : p.ball 0 1 = p ⁻¹' Iio 1 := by ext x; simp
      rw [heq]
      exact @Continuous.isOpen_preimage X ℝ (@flcTopology 𝕜 X _ _ _ t) _ p hcontF (Iio 1)
        isOpen_Iio
    have h0_mem : (0 : X) ∈ p.ball 0 1 := by simp
    exact @IsOpen.mem_nhds X (@flcTopology 𝕜 X _ _ _ t) 0 (p.ball 0 1) hopenF h0_mem
  rw [hball_eq] at hball_mem
  exact Filter.mem_of_superset hball_mem hUV

/-- For any elcs `(X, τ)`, there exists a unique locally convex topology `τ_F` on `X` which is the
finest locally convex topology coarser than `τ`. -/
theorem exists_unique_flcTopology [t : TopologicalSpace X] (he : IsExtendedLocallyConvex 𝕜 X) :
    ∃! τF : TopologicalSpace X,
      IsLocallyConvexTopology 𝕜 X τF ∧ t ≤ τF ∧
        ∀ σ : TopologicalSpace X, IsLocallyConvexTopology 𝕜 X σ → t ≤ σ → τF ≤ σ := by
  have hadd : IsTopologicalAddGroup X := he.1
  refine ⟨@flcTopology 𝕜 X _ _ _ t,
    ⟨@flcTopology_isLocallyConvex 𝕜 X _ _ _ _ _ t,
     @le_flcTopology 𝕜 X _ _ _ _ _ t hadd,
     fun _ hσ hle ↦ @flcTopology_le_of_le 𝕜 X _ _ _ _ _ t _ hσ hle⟩,
    ?_⟩
  rintro τ' ⟨hτ'_lc, hτ'_le, hτ'_max⟩
  exact le_antisymm
    (hτ'_max _ (@flcTopology_isLocallyConvex 𝕜 X _ _ _ _ _ t)
      (@le_flcTopology 𝕜 X _ _ _ _ _ t hadd))
    (@flcTopology_le_of_le 𝕜 X _ _ _ _ _ t τ' hτ'_lc hτ'_le)

/-- Monotonicity of `flcTopology`: if `t₁ ≤ t₂` (i.e., `t₁` is finer than `t₂`), then
`flcTopology` for `t₁` is finer than `flcTopology` for `t₂`. -/
theorem flcTopology_mono {t₁ t₂ : TopologicalSpace X}
    (h2 : @IsTopologicalAddGroup X t₂ _) (hle : t₁ ≤ t₂) :
    @flcTopology 𝕜 X _ _ _ t₁ ≤ @flcTopology 𝕜 X _ _ _ t₂ := by
  have hle2 : t₂ ≤ @flcTopology 𝕜 X _ _ _ t₂ := @le_flcTopology 𝕜 X _ _ _ _ _ t₂ h2
  exact @flcTopology_le_of_le 𝕜 X _ _ _ _ _ t₁ (@flcTopology 𝕜 X _ _ _ t₂)
    (@flcTopology_isLocallyConvex 𝕜 X _ _ _ _ _ t₂) (hle.trans hle2)

/-- For any neighborhood base `B` of `0` in a topological space `(X, τ)` and every continuous
seminorm `ρ` on `(X, τ)`, there exists `W ∈ B` such that `ρ ≤ ρ_W`. -/
theorem exists_le_minkowski_of_continuous_seminorm [TopologicalSpace X]
    {B : Set (Set X)} (hB : (𝓝 (0 : X)).HasBasis (· ∈ B) id)
    {ρ : Seminorm 𝕜 X} (hρ : Continuous ρ) :
    ∃ W ∈ B, ∀ x : X, ENNReal.ofReal (ρ x) ≤ extendedGauge W x := by
  have hopen : IsOpen (ρ ⁻¹' Iio 1) := hρ.isOpen_preimage (Iio 1) isOpen_Iio
  have hmem : ρ ⁻¹' Iio 1 ∈ 𝓝 (0 : X) := hopen.mem_nhds (by simp)
  obtain ⟨W, hWB, hWsub⟩ := hB.mem_iff.mp hmem
  refine ⟨W, hWB, fun x ↦ ?_⟩
  refine le_iInf fun t ↦ le_iInf fun ht ↦ le_iInf fun hx ↦ ?_
  rcases hx with ⟨w, hw, rfl⟩
  have hw_lt : ρ w < 1 := hWsub hw
  have hρ_smul : ρ (t • w) = t * ρ w := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul_eq_mul, RCLike.norm_ofReal,
      abs_of_pos ht]
  change ENNReal.ofReal (ρ (t • w)) ≤ ENNReal.ofReal t
  rw [hρ_smul]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [apply_nonneg ρ w])

/-- For an elcs `(X, τ)` with finest locally convex topology `τ_F`, a seminorm on `X` is
continuous with respect to `τ` if and only if it is continuous with respect to `τ_F`. -/
theorem continuous_seminorm_iff_flc [t : TopologicalSpace X] (he : IsExtendedLocallyConvex 𝕜 X)
    (ρ : Seminorm 𝕜 X) :
    @Continuous X ℝ t _ ρ ↔ @Continuous X ℝ (@flcTopology 𝕜 X _ _ _ t) _ ρ := by
  have hadd : IsTopologicalAddGroup X := he.1
  constructor
  · intro hρ
    let _ : TopologicalSpace X := @flcTopology 𝕜 X _ _ _ t
    exact (@withSeminorms_flcTopology 𝕜 X _ _ _ t).continuous_seminorm ⟨ρ, hρ⟩
  · intro hρF
    rw [@continuous_def X ℝ t _]
    intro U hU
    exact @le_flcTopology 𝕜 X _ _ _ _ _ t hadd (ρ ⁻¹' U)
      (@Continuous.isOpen_preimage X ℝ (@flcTopology 𝕜 X _ _ _ t) _ ρ hρF U hU)

omit [Module ℝ X] [IsScalarTower ℝ 𝕜 X] in
/-- Helper: a linear functional `f : X →ₗ[𝕜] 𝕜` is continuous with respect to a group topology `τ`
iff the seminorm `x ↦ ‖f x‖` is continuous with respect to `τ`. -/
theorem continuous_linearMap_iff_continuous_norm_seminorm {τ : TopologicalSpace X}
    (hadd : @IsTopologicalAddGroup X τ _) (f : X →ₗ[𝕜] 𝕜) :
    @Continuous X 𝕜 τ _ f ↔
      @Continuous X ℝ τ _ ((normSeminorm 𝕜 𝕜).comp f) := by
  let _ : TopologicalSpace X := τ
  have _ : IsTopologicalAddGroup X := hadd
  constructor
  · intro hf
    exact continuous_norm.comp hf
  · intro hnorm
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt, Metric.nhds_basis_ball.tendsto_right_iff]
    intro ε hε
    have hopen : IsOpen ((fun y : X ↦ ‖f y‖) ⁻¹' Iio ε) :=
      hnorm.isOpen_preimage (Iio ε) isOpen_Iio
    have h0 : (fun y : X ↦ ‖f y‖) ⁻¹' Iio ε ∈ 𝓝 (0 : X) := hopen.mem_nhds (by simpa using hε)
    have hcont_sub : ContinuousAt (fun y : X ↦ y - x) x :=
      (continuous_id.sub continuous_const).continuousAt
    have hpre : (fun y : X ↦ y - x) ⁻¹' ((fun y : X ↦ ‖f y‖) ⁻¹' Iio ε) ∈ 𝓝 x :=
      hcont_sub.preimage_mem_nhds (by simpa [sub_self] using h0)
    refine Filter.mem_of_superset hpre fun y hy ↦ ?_
    simpa [Metric.mem_ball, dist_eq_norm, map_sub] using hy

/-- For an elcs `(X, τ)` with finest locally convex topology `τ_F`, `(X, τ)` and `(X, τ_F)` have
the same continuous linear functionals. -/
theorem continuous_linearMap_iff_flc [t : TopologicalSpace X] (he : IsExtendedLocallyConvex 𝕜 X)
    (f : X →ₗ[𝕜] 𝕜) :
    @Continuous X 𝕜 t _ f ↔ @Continuous X 𝕜 (@flcTopology 𝕜 X _ _ _ t) _ f := by
  have hadd : IsTopologicalAddGroup X := he.1
  have haddF : @IsTopologicalAddGroup X (@flcTopology 𝕜 X _ _ _ t) _ :=
    (@flcTopology_isLocallyConvex 𝕜 X _ _ _ _ _ t).1
  rw [continuous_linearMap_iff_continuous_norm_seminorm hadd,
    continuous_linearMap_iff_continuous_norm_seminorm haddF]
  exact continuous_seminorm_iff_flc he ((normSeminorm 𝕜 𝕜).comp f)

omit [Module ℝ X] [IsScalarTower ℝ 𝕜 X] in
/-- Helper: given a continuous extended seminorm `ρ` on `(X, τ)` and any real seminorm `μ` on an
algebraic complement `M` of `ρ.finiteSubmodule`, the direct-sum seminorm `x ↦ (ρ x_f).toReal +
μ x_M` is continuous on `(X, τ)`. -/
theorem continuous_directSum_seminorm [t : TopologicalSpace X] [IsTopologicalAddGroup X]
    {p : ExtendedSeminorm 𝕜 X} (hp : Continuous p) {M : Submodule 𝕜 X}
    (hPM : IsCompl p.finiteSubmodule M) (μ : Seminorm 𝕜 M) :
    let e := Submodule.prodEquivOfIsCompl p.finiteSubmodule M hPM
    let q : Seminorm 𝕜 X :=
      p.toSeminormOnFinite.comp (LinearMap.fst 𝕜 p.finiteSubmodule M ∘ₗ e.symm.toLinearMap) +
      μ.comp (LinearMap.snd 𝕜 p.finiteSubmodule M ∘ₗ e.symm.toLinearMap)
    Continuous q ∧ (∀ x : X, ENNReal.ofReal (q x) ≤ p x) := by
  intro e q
  have hle : ∀ x : X, ENNReal.ofReal (q x) ≤ p x := by
    intro x
    by_cases hx : p x = ⊤
    · simp [hx]
    · have hxM : x ∈ p.finiteSubmodule := lt_top_iff_ne_top.mpr hx
      have heq : e.symm x = (⟨x, hxM⟩, 0) := by
        apply e.injective
        rw [e.apply_symm_apply]
        change x = (x + 0 : X)
        rw [add_zero]
      have hqx : q x = (p x).toReal := by
        simp [q, heq]
      rw [hqx, ENNReal.ofReal_toReal hx]
  refine ⟨?_, hle⟩
  rw [← ExtendedSeminorm.ofSeminorm_continuous_iff]
  rw [(ExtendedSeminorm.ofSeminorm q).continuous_iff_le_topology inferInstance]
  have hle_p : t ≤ p.topology := (p.continuous_iff_le_topology inferInstance).mp hp
  exact hle_p.trans (ExtendedSeminorm.topology_anti hle)

/-- A finitely compatible norm on an extended normed linear space `(X, N)` is a norm `q` on `X`
(`q x = 0 → x = 0`) that is equivalent to `N` on the finite subspace `X_{fin}`. -/
def IsFinitelyCompatibleNorm (N : ExtendedNorm 𝕜 X) (q : Seminorm 𝕜 X) : Prop :=
  (∀ x : X, q x = 0 → x = 0) ∧
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ x : N.toExtendedSeminorm.finiteSubmodule,
        c₁ * (N x.1).toReal ≤ q x.1 ∧ q x.1 ≤ c₂ * (N x.1).toReal

omit [Module ℝ X] [IsScalarTower ℝ 𝕜 X] in
theorem isFinitelyCompatibleNorm_def (N : ExtendedNorm 𝕜 X) (q : Seminorm 𝕜 X) :
    IsFinitelyCompatibleNorm N q =
      ((∀ x : X, q x = 0 → x = 0) ∧
        ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
          ∀ x : N.toExtendedSeminorm.finiteSubmodule,
            c₁ * (N x.1).toReal ≤ q x.1 ∧ q x.1 ≤ c₂ * (N x.1).toReal) :=
  rfl

omit [Module ℝ X] [IsScalarTower ℝ 𝕜 X] in
/-- Helper: constructing an `ℓ¹`-norm on any `𝕜`-vector space `M` via a Hamel basis. -/
noncomputable def hamelL1Seminorm (M : Type*) [AddCommGroup M] [Module 𝕜 M] : Seminorm 𝕜 M :=
  let b := Module.Basis.ofVectorSpace 𝕜 M
  Seminorm.of (fun x : M ↦ (b.repr x).sum fun _ a ↦ ‖a‖)
    (fun x y ↦ by
      rw [map_add]
      classical
      calc ((b.repr x + b.repr y).sum fun _ a ↦ ‖a‖)
          ≤ ((b.repr x).support ∪ (b.repr y).support).sum (fun i ↦ ‖(b.repr x + b.repr y) i‖) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ norm_nonneg _)
            exact Finsupp.support_add
        _ ≤ ((b.repr x).support ∪ (b.repr y).support).sum (fun i ↦ ‖b.repr x i‖ + ‖b.repr y i‖) :=
            Finset.sum_le_sum fun i _ ↦ norm_add_le _ _
        _ = ((b.repr x).support ∪ (b.repr y).support).sum (fun i ↦ ‖b.repr x i‖) +
              ((b.repr x).support ∪ (b.repr y).support).sum (fun i ↦ ‖b.repr y i‖) :=
            Finset.sum_add_distrib
        _ = ((b.repr x).sum fun _ a ↦ ‖a‖) + ((b.repr y).sum fun _ a ↦ ‖a‖) := by
            congr 1
            · exact (Finset.sum_subset Finset.subset_union_left
                (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi])).symm
            · exact (Finset.sum_subset Finset.subset_union_right
                (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi])).symm)
    (fun c x ↦ by
      rw [map_smul]
      classical
      by_cases hc : c = 0
      · simp [hc]
      · simp only [Finsupp.sum]
        rw [Finset.mul_sum]
        have hsup : (c • b.repr x).support = (b.repr x).support := by
          ext i
          simp [Finsupp.mem_support_iff, hc]
        rw [hsup]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [norm_mul])

omit [Module ℝ X] [IsScalarTower ℝ 𝕜 X] in
/-- The Hamel `ℓ¹`-seminorm is a definite norm (`hamelL1Seminorm M x = 0 → x = 0`). -/
theorem eq_zero_of_hamelL1Seminorm_eq_zero {M : Type*} [AddCommGroup M] [Module 𝕜 M]
    {x : M} (hx : hamelL1Seminorm (𝕜 := 𝕜) M x = 0) : x = 0 := by
  let b := Module.Basis.ofVectorSpace 𝕜 M
  have hsum : ∑ i ∈ (b.repr x).support, ‖b.repr x i‖ = 0 := hx
  have hzero : ∀ i ∈ (b.repr x).support, ‖b.repr x i‖ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)).mp hsum
  have hrepr : b.repr x = 0 := by
    ext i
    by_cases hi : i ∈ (b.repr x).support
    · exact norm_eq_zero.mp (hzero i hi)
    · exact Finsupp.notMem_support_iff.mp hi
  exact b.repr.injective (by simpa using hrepr)

/-- For an extended normed space `(X, N)`, the topology `τ_{P_X}` generated by all finitely
compatible norms coincides with the finest locally convex topology `τ_F`. -/
theorem flcTopology_eq_finitelyCompatible (N : ExtendedNorm 𝕜 X) :
    let P : Set (Seminorm 𝕜 X) := {q | IsFinitelyCompatibleNorm N q}
    let fam : SeminormFamily 𝕜 X P := fun q ↦ q.1
    let τPX : TopologicalSpace X := fam.moduleFilterBasis.topology
    @flcTopology 𝕜 X _ _ _ N.topology = τPX := by
  have hadd : @IsTopologicalAddGroup X N.topology _ := N.toExtendedSeminorm.isTopologicalAddGroup
  let P : Set (Seminorm 𝕜 X) := {q | IsFinitelyCompatibleNorm N q}
  let fam : SeminormFamily 𝕜 X P := fun q ↦ q.1
  let τPX : TopologicalSpace X := fam.moduleFilterBasis.topology
  have hwsPX : @WithSeminorms 𝕜 X P _ _ _ fam τPX := ⟨rfl⟩
  have hlcPX : IsLocallyConvexTopology 𝕜 X τPX := by
    let _ : TopologicalSpace X := τPX
    exact ⟨hwsPX.isTopologicalAddGroup, hwsPX.continuousSMul, hwsPX.toLocallyConvexSpace⟩
  have hle_PX : N.topology ≤ τPX := by
    refine topologicalSpace_le_of_nhds_zero hadd hlcPX.1 fun V hV ↦ ?_
    have hbasis : (@nhds X τPX 0).HasBasis
        (fun sr : Finset P × ℝ ↦ 0 < sr.2) (fun sr ↦ (sr.1.sup fam).ball 0 sr.2) := by
      let _ : TopologicalSpace X := τPX
      exact hwsPX.hasBasis_zero_ball
    obtain ⟨⟨s, r⟩, hr, hsub⟩ := hbasis.mem_iff.mp hV
    have hcont_q : ∀ q : P, @Continuous X ℝ N.topology _ q.1 := by
      rintro ⟨q, _, c₁, c₂, _, hc₂, hcb⟩
      rw [← ExtendedSeminorm.ofSeminorm_continuous_iff]
      rw [(ExtendedSeminorm.ofSeminorm q).continuous_iff_le_topology hadd]
      refine ExtendedSeminorm.topology_le_of_le_mul (c := ENNReal.ofReal c₂)
        ENNReal.ofReal_ne_top fun x ↦ ?_
      by_cases hx : N x = ⊤
      · have hc₂_ne : ENNReal.ofReal c₂ ≠ 0 := (ENNReal.ofReal_pos.mpr hc₂).ne'
        simp [hx, ENNReal.mul_top hc₂_ne]
      · have hmem : x ∈ N.toExtendedSeminorm.finiteSubmodule := lt_top_iff_ne_top.mpr hx
        have hle := (hcb ⟨x, hmem⟩).2
        change ENNReal.ofReal (q x) ≤ ENNReal.ofReal c₂ * N x
        rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_mul hc₂.le]
        exact ENNReal.ofReal_le_ofReal hle
    let qsup : Seminorm 𝕜 X := s.sup fam
    have hcont_sup : @Continuous X ℝ N.topology _ qsup :=
      continuous_finset_sup_seminorm (t := N.topology) s fam fun q _ ↦ hcont_q q
    have hopen : @IsOpen X N.topology (qsup.ball 0 r) := by
      have heq : qsup.ball 0 r = qsup ⁻¹' Iio r := by
        ext x; simp
      rw [heq]
      exact @Continuous.isOpen_preimage X ℝ N.topology _ qsup hcont_sup (Iio r) isOpen_Iio
    have h0_mem : (0 : X) ∈ qsup.ball 0 r := by simpa [Seminorm.mem_ball_zero] using hr
    exact Filter.mem_of_superset (@IsOpen.mem_nhds X N.topology 0 _ hopen h0_mem) hsub
  refine le_antisymm (@flcTopology_le_of_le 𝕜 X _ _ _ _ _ N.topology τPX hlcPX hle_PX) ?_
  have haddF : @IsTopologicalAddGroup X (@flcTopology 𝕜 X _ _ _ N.topology) _ :=
    (@flcTopology_isLocallyConvex 𝕜 X _ _ _ _ _ N.topology).1
  have hwsF : @WithSeminorms 𝕜 X _ _ _ _ (@continuousSeminormFamily 𝕜 X _ _ _ N.topology)
      (@flcTopology 𝕜 X _ _ _ N.topology) := @withSeminorms_flcTopology 𝕜 X _ _ _ N.topology
  refine topologicalSpace_le_of_nhds_zero hlcPX.1 haddF fun V hV ↦ ?_
  have hbasisF : (@nhds X (@flcTopology 𝕜 X _ _ _ N.topology) 0).HasBasis
      (fun sr : Finset (@continuousSeminormSet 𝕜 X _ _ _ N.topology) × ℝ ↦ 0 < sr.2)
      (fun sr ↦ (sr.1.sup (@continuousSeminormFamily 𝕜 X _ _ _ N.topology)).ball 0 sr.2) := by
    let _ : TopologicalSpace X := @flcTopology 𝕜 X _ _ _ N.topology
    exact hwsF.hasBasis_zero_ball
  obtain ⟨⟨s, r⟩, hr, hsub⟩ := hbasisF.mem_iff.mp hV
  let ρ : Seminorm 𝕜 X := s.sup (@continuousSeminormFamily 𝕜 X _ _ _ N.topology)
  have hρ_cont : @Continuous X ℝ N.topology _ ρ :=
    continuous_finset_sup_seminorm (t := N.topology) s
      (@continuousSeminormFamily 𝕜 X _ _ _ N.topology) fun p _ ↦ p.2
  have hρ_le_N : ∃ C : ℝ, 0 < C ∧ ∀ x : N.toExtendedSeminorm.finiteSubmodule,
      ρ x.1 ≤ C * (N x.1).toReal := by
    have hopen : @IsOpen X N.topology (ρ ⁻¹' Iio 1) :=
      @Continuous.isOpen_preimage X ℝ N.topology _ ρ hρ_cont (Iio 1) isOpen_Iio
    have hmem : ρ ⁻¹' Iio 1 ∈ @nhds X N.topology 0 :=
      @IsOpen.mem_nhds X N.topology 0 _ hopen (by simp)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := (N.toExtendedSeminorm.hasBasis_nhds_zero).mem_iff.mp hmem
    let δ' : ℝ := if δ = ⊤ then 1 else δ.toReal
    have hδ'_pos : 0 < δ' := by
      by_cases htop : δ = ⊤
      · simp [δ', htop]
      · simp only [δ', htop, ↓reduceIte]
        exact ENNReal.toReal_pos hδ_pos.ne' htop
    have hδ'_le : ENNReal.ofReal δ' ≤ δ := by
      by_cases htop : δ = ⊤
      · simp [htop]
      · simp [δ', htop, ENNReal.ofReal_toReal htop]
    refine ⟨2 / δ', by positivity, fun x ↦ ?_⟩
    by_cases hx0 : x.1 = 0
    · simp [hx0]
    · have hNx_pos : 0 < (N x.1).toReal := by
        refine ENNReal.toReal_pos ?_ x.2.ne
        intro h0
        exact hx0 (N.eq_zero_of_map_eq_zero h0)
      let c : ℝ := δ' / (2 * (N x.1).toReal)
      have hc_pos : 0 < c := by positivity
      have hcx_ball : (c : 𝕜) • x.1 ∈ N.toExtendedSeminorm.ball 0 δ := by
        rw [ExtendedSeminorm.mem_ball_zero, N.toExtendedSeminorm.map_smul_eq_mul,
          ← ofReal_norm, RCLike.norm_ofReal, abs_of_pos hc_pos, ← ENNReal.ofReal_toReal x.2.ne,
          ← ENNReal.ofReal_mul hc_pos.le, ExtendedNorm.coe_toExtendedSeminorm]
        have hcalc : c * (N x.1).toReal = δ' / 2 := by
          dsimp only [c]; field_simp [hNx_pos.ne']
        rw [hcalc]
        exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hδ'_pos).mpr (by linarith)) hδ'_le
      have hρ_cx : ρ ((c : 𝕜) • x.1) < 1 := hδ_sub hcx_ball
      rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos hc_pos] at hρ_cx
      have hmul : ρ x.1 < 1 / c := (lt_div_iff₀ hc_pos).mpr (by rwa [mul_comm] at hρ_cx)
      have heq : 1 / c = (2 / δ') * (N x.1).toReal := by
        dsimp only [c]; field_simp [hδ'_pos.ne', hNx_pos.ne']
      linarith
  rcases hρ_le_N with ⟨C, hC_pos, hC⟩
  obtain ⟨M, hMN⟩ := Submodule.exists_isCompl N.toExtendedSeminorm.finiteSubmodule
  let e := Submodule.prodEquivOfIsCompl N.toExtendedSeminorm.finiteSubmodule M hMN
  let projF : X →ₗ[𝕜] N.toExtendedSeminorm.finiteSubmodule :=
    LinearMap.fst 𝕜 N.toExtendedSeminorm.finiteSubmodule M ∘ₗ e.symm.toLinearMap
  let projM : X →ₗ[𝕜] M :=
    LinearMap.snd 𝕜 N.toExtendedSeminorm.finiteSubmodule M ∘ₗ e.symm.toLinearMap
  let q : Seminorm 𝕜 X :=
    (N.toExtendedSeminorm.toSeminormOnFinite.comp projF) +
    ((hamelL1Seminorm (𝕜 := 𝕜) M).comp projM) +
    ((ρ.comp M.subtype).comp projM)
  have hqP : q ∈ P := by
    refine ⟨fun x hx ↦ ?_, 1, 1, zero_lt_one, zero_lt_one, fun x ↦ ?_⟩
    · have h1 : N.toExtendedSeminorm.toSeminormOnFinite (projF x) = 0 := by
        have hnn1 : 0 ≤ N.toExtendedSeminorm.toSeminormOnFinite (projF x) := apply_nonneg _ _
        have hnn2 : 0 ≤ hamelL1Seminorm (𝕜 := 𝕜) M (projM x) := apply_nonneg _ _
        have hnn3 : 0 ≤ ρ (M.subtype (projM x)) := apply_nonneg _ _
        change N.toExtendedSeminorm.toSeminormOnFinite (projF x) +
          hamelL1Seminorm (𝕜 := 𝕜) M (projM x) + ρ (M.subtype (projM x)) = 0 at hx
        linarith
      have h2 : hamelL1Seminorm (𝕜 := 𝕜) M (projM x) = 0 := by
        have hnn1 : 0 ≤ N.toExtendedSeminorm.toSeminormOnFinite (projF x) := apply_nonneg _ _
        have hnn2 : 0 ≤ hamelL1Seminorm (𝕜 := 𝕜) M (projM x) := apply_nonneg _ _
        have hnn3 : 0 ≤ ρ (M.subtype (projM x)) := apply_nonneg _ _
        change N.toExtendedSeminorm.toSeminormOnFinite (projF x) +
          hamelL1Seminorm (𝕜 := 𝕜) M (projM x) + ρ (M.subtype (projM x)) = 0 at hx
        linarith
      have hpF0 : projF x = 0 := by
        have hfin : N (projF x).1 ≠ ⊤ := (projF x).2.ne
        have hN0 : N (projF x).1 = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).mp h1).resolve_right hfin
        exact Subtype.ext (N.eq_zero_of_map_eq_zero hN0)
      have hpM0 : projM x = 0 := eq_zero_of_hamelL1Seminorm_eq_zero h2
      have hsum : ((projF x : X) + (projM x : X)) = x := by
        simpa [projF, projM, e] using e.apply_symm_apply x
      rw [← hsum, hpF0, hpM0]
      simp
    · have heq : e.symm x.1 = (x, 0) := by
        apply e.injective
        rw [e.apply_symm_apply]
        change x.1 = (x.1 + 0 : X)
        rw [add_zero]
      have hqx : q x.1 = (N x.1).toReal := by
        simp [q, projF, projM, heq]
      simp [hqx]
  have hρ_le_q : ∀ x : X, ρ x ≤ max C 1 * q x := by
    intro x
    have hsum : x = (projF x : X) + (projM x : X) := by
      simpa [projF, projM, e] using (e.apply_symm_apply x).symm
    have htri : ρ x ≤ ρ (projF x).1 + ρ (projM x).1 := by
      conv_lhs => rw [hsum]
      exact map_add_le_add ρ _ _
    have hF : ρ (projF x).1 ≤ max C 1 * (N (projF x).1).toReal :=
      (hC (projF x)).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) ENNReal.toReal_nonneg)
    have hM : ρ (projM x).1 ≤ max C 1 * ρ (projM x).1 :=
      le_mul_of_one_le_left (apply_nonneg ρ _) (le_max_right C 1)
    have hnnL1 : 0 ≤ hamelL1Seminorm (𝕜 := 𝕜) M (projM x) := apply_nonneg _ _
    have hmax_pos : 0 ≤ max C 1 := le_trans zero_le_one (le_max_right C 1)
    change ρ x ≤ max C 1 *
      ((N (projF x).1).toReal + hamelL1Seminorm (𝕜 := 𝕜) M (projM x) + ρ (projM x).1)
    nlinarith
  have hq_cont_PX : @Continuous X ℝ τPX _ q := by
    let _ : TopologicalSpace X := τPX
    exact hwsPX.continuous_seminorm ⟨q, hqP⟩
  have hmax_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hball_mem : q.ball 0 (r / max C 1) ∈ @nhds X τPX 0 := by
    have hopen : @IsOpen X τPX (q.ball 0 (r / max C 1)) := by
      have heq : q.ball 0 (r / max C 1) = q ⁻¹' Iio (r / max C 1) := by
        ext x; simp
      rw [heq]
      exact @Continuous.isOpen_preimage X ℝ τPX _ q hq_cont_PX (Iio _) isOpen_Iio
    have h0_mem : (0 : X) ∈ q.ball 0 (r / max C 1) := by
      simpa [Seminorm.mem_ball_zero] using div_pos hr hmax_pos
    exact @IsOpen.mem_nhds X τPX 0 _ hopen h0_mem
  refine Filter.mem_of_superset hball_mem fun x hx ↦ hsub ?_
  rw [Seminorm.mem_ball_zero] at hx ⊢
  calc ρ x ≤ max C 1 * q x := hρ_le_q x
    _ < max C 1 * (r / max C 1) := mul_lt_mul_of_pos_left hx hmax_pos
    _ = r := mul_div_cancel₀ r hmax_pos.ne'

/-- An elcs `(X, τ)` is Hausdorff if and only if its finest locally convex topology `(X, τ_F)` is
Hausdorff. -/
theorem t2Space_iff_flc [t : TopologicalSpace X] (he : IsExtendedLocallyConvex 𝕜 X) :
    @T2Space X t ↔ @T2Space X (@flcTopology 𝕜 X _ _ _ t) := by
  have hadd : IsTopologicalAddGroup X := he.1
  have hlcF := @flcTopology_isLocallyConvex 𝕜 X _ _ _ _ _ t
  have hwsF : @WithSeminorms 𝕜 X _ _ _ _ (@continuousSeminormFamily 𝕜 X _ _ _ t)
      (@flcTopology 𝕜 X _ _ _ t) := @withSeminorms_flcTopology 𝕜 X _ _ _ t
  constructor
  · intro ht2
    let _ : T2Space X := ht2
    obtain ⟨S, htS⟩ := (isExtendedLocallyConvex_iff_isExtendedSeminormedSpace (𝕜 := 𝕜)).mp he
    have hT1_F : @T1Space X (@flcTopology 𝕜 X _ _ _ t) := by
      let _ : TopologicalSpace X := @flcTopology 𝕜 X _ _ _ t
      refine hwsF.T1_of_separating ?_
      intro x hx
      have hex_p : ∃ p ∈ S, p x ≠ 0 := by
        by_contra hall
        push Not at hall
        have hmem_nhds : ∀ U ∈ @nhds X t 0, x ∈ U := by
          intro U hU
          have hU' : U ∈ ⨅ p : S, @nhds X p.1.topology 0 := by
            have ht' : t = ⨅ p : S, p.1.topology := by rw [htS, iInf_subtype']
            rwa [ht', nhds_iInf] at hU
          rw [Filter.mem_iInf] at hU'
          rcases hU' with ⟨I, _, W, hW, hWU⟩
          rw [hWU, mem_iInter]
          intro p
          obtain ⟨r, hr, hrsub⟩ := (p.1.1.hasBasis_nhds_zero).mem_iff.mp (hW p)
          exact hrsub (by simp [hall p.1.1 p.1.2, hr])
        have hx0 : x ∉ ({(0 : X)}ᶜ : Set X) := by
          intro hnot
          have h0in : (0 : X) ∈ ({x}ᶜ : Set X) := by simpa using hx.symm
          have hmem := hmem_nhds ({x}ᶜ) (@IsOpen.mem_nhds X t 0 ({x}ᶜ)
            (@IsClosed.isOpen_compl X t ({x}) (@isClosed_singleton X t _ x)) h0in)
          exact hmem rfl
        exact hx (by simpa using hx0)
      rcases hex_p with ⟨p, hpS, hpx_ne⟩
      have hp_cont : @Continuous X ℝ≥0∞ t _ p :=
        (p.continuous_iff_le_topology hadd).mpr (htS ▸ iInf₂_le p hpS)
      obtain ⟨M, hPM⟩ := Submodule.exists_isCompl p.finiteSubmodule
      let e := Submodule.prodEquivOfIsCompl p.finiteSubmodule M hPM
      let q : Seminorm 𝕜 X :=
        p.toSeminormOnFinite.comp (LinearMap.fst 𝕜 p.finiteSubmodule M ∘ₗ e.symm.toLinearMap) +
        (hamelL1Seminorm (𝕜 := 𝕜) M).comp
          (LinearMap.snd 𝕜 p.finiteSubmodule M ∘ₗ e.symm.toLinearMap)
      have hq_cont : @Continuous X ℝ t _ q :=
        (@continuous_directSum_seminorm 𝕜 X _ _ _ t hadd p hp_cont M hPM
          (hamelL1Seminorm (𝕜 := 𝕜) M)).1
      refine ⟨⟨q, hq_cont⟩, ?_⟩
      intro hq0
      have h1 : p.toSeminormOnFinite (e.symm x).1 = 0 := by
        have hnn1 : 0 ≤ p.toSeminormOnFinite (e.symm x).1 := apply_nonneg _ _
        have hnn2 : 0 ≤ hamelL1Seminorm (𝕜 := 𝕜) M (e.symm x).2 := apply_nonneg _ _
        change p.toSeminormOnFinite (e.symm x).1 +
          hamelL1Seminorm (𝕜 := 𝕜) M (e.symm x).2 = 0 at hq0
        linarith
      have h2 : hamelL1Seminorm (𝕜 := 𝕜) M (e.symm x).2 = 0 := by
        have hnn1 : 0 ≤ p.toSeminormOnFinite (e.symm x).1 := apply_nonneg _ _
        have hnn2 : 0 ≤ hamelL1Seminorm (𝕜 := 𝕜) M (e.symm x).2 := apply_nonneg _ _
        change p.toSeminormOnFinite (e.symm x).1 +
          hamelL1Seminorm (𝕜 := 𝕜) M (e.symm x).2 = 0 at hq0
        linarith
      have hM0 : (e.symm x).2 = 0 := eq_zero_of_hamelL1Seminorm_eq_zero h2
      have hxF : x = (e.symm x).1.1 := by
        have hsum : (e.symm x).1.1 + (e.symm x).2.1 = x := by
          simpa [e] using e.apply_symm_apply x
        rw [hM0] at hsum
        simpa using hsum.symm
      have hp0 : p (e.symm x).1.1 = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).mp h1).resolve_right (e.symm x).1.2.ne
      exact hpx_ne (hxF ▸ hp0)
    let _ : TopologicalSpace X := @flcTopology 𝕜 X _ _ _ t
    have _ : IsTopologicalAddGroup X := hlcF.1
    have _ : T1Space X := hT1_F
    infer_instance
  · intro ht2F
    exact @t2Space_antitone X t (@flcTopology 𝕜 X _ _ _ t)
      (@le_flcTopology 𝕜 X _ _ _ _ _ t hadd) ht2F

/-- In a Hausdorff elcs `(X, τ)`, for every nonzero `x : X` there exists a continuous linear
functional `f` on `(X, τ)` such that `f x ≠ 0`. -/
theorem exists_continuous_linearMap_ne_zero [t : TopologicalSpace X]
    (he : IsExtendedLocallyConvex 𝕜 X) [T2Space X] {x : X} (hx : x ≠ 0) :
    ∃ f : X →ₗ[𝕜] 𝕜, Continuous f ∧ f x ≠ 0 := by
  have ht2F : @T2Space X (@flcTopology 𝕜 X _ _ _ t) := (t2Space_iff_flc he).mp inferInstance
  have hlcF := @flcTopology_isLocallyConvex 𝕜 X _ _ _ _ _ t
  have hwsF : @WithSeminorms 𝕜 X _ _ _ _ (@continuousSeminormFamily 𝕜 X _ _ _ t)
      (@flcTopology 𝕜 X _ _ _ t) := @withSeminorms_flcTopology 𝕜 X _ _ _ t
  have hsep : ∃ p : @continuousSeminormSet 𝕜 X _ _ _ t, p.1 x ≠ 0 := by
    let _ : TopologicalSpace X := @flcTopology 𝕜 X _ _ _ t
    have _ : T1Space X := @T2Space.t1Space _ _ ht2F
    exact (hwsF.separating_iff_T1).mpr inferInstance x hx
  obtain ⟨p, hp0⟩ := hsep
  have hp_pos : 0 < p.1 x := lt_of_le_of_ne (apply_nonneg p.1 x) (Ne.symm hp0)
  let S : Submodule 𝕜 X := Submodule.span 𝕜 {x}
  let coord : S → 𝕜 := fun y ↦ Classical.choose (Submodule.mem_span_singleton.mp y.2)
  have hcoord : ∀ y : S, coord y • x = y.1 := fun y ↦
    Classical.choose_spec (Submodule.mem_span_singleton.mp y.2)
  let g₀ : S →ₗ[𝕜] 𝕜 :=
    { toFun := fun y ↦ coord y * (p.1 x : 𝕜)
      map_add' := fun y z ↦ by
        have heq : coord (y + z) • x = (coord y + coord z) • x := by
          rw [hcoord (y + z), add_smul, hcoord y, hcoord z]; rfl
        have hce : coord (y + z) = coord y + coord z := smul_left_injective 𝕜 hx heq
        rw [hce, add_mul]
      map_smul' := fun a y ↦ by
        have heq : coord (a • y) • x = (a * coord y) • x := by
          rw [hcoord (a • y), mul_smul, hcoord y]; rfl
        have hce : coord (a • y) = a * coord y := smul_left_injective 𝕜 hx heq
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [hce, mul_assoc] }
  have hg₀_x : g₀ ⟨x, Submodule.subset_span (mem_singleton x)⟩ = (p.1 x : 𝕜) := by
    have hc1 : coord ⟨x, Submodule.subset_span (mem_singleton x)⟩ = 1 :=
      smul_left_injective 𝕜 hx (by simpa using hcoord ⟨x, Submodule.subset_span (mem_singleton x)⟩)
    change coord ⟨x, Submodule.subset_span (mem_singleton x)⟩ * (p.1 x : 𝕜) = (p.1 x : 𝕜)
    rw [hc1, one_mul]
  have hle_p : ∀ y : S, ‖g₀ y‖ ≤ p.1 y.1 := by
    intro y
    change ‖coord y * (p.1 x : 𝕜)‖ ≤ p.1 y.1
    rw [← hcoord y, map_smul_eq_mul p.1, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hp_pos.le]
  have hex_g : ∃ g : X →ₗ[𝕜] 𝕜, @Continuous X 𝕜 (@flcTopology 𝕜 X _ _ _ t) _ g ∧
      ∀ y : S, g y.1 = g₀ y := by
    let _ : TopologicalSpace X := @flcTopology 𝕜 X _ _ _ t
    have _ : IsTopologicalAddGroup X := hlcF.1
    have _ : ContinuousSMul 𝕜 X := hlcF.2.1
    have _ : PolynormableSpace 𝕜 X := hwsF.toPolynormableSpace
    obtain ⟨g, hg_ext, _⟩ :=
      Module.Dual.exists_continuous_extension_of_le_seminorm S g₀
        (hwsF.continuous_seminorm p) hle_p
    exact ⟨g.toLinearMap, g.continuous, hg_ext⟩
  obtain ⟨g, hg_contF, hg_ext⟩ := hex_g
  refine ⟨g, (continuous_linearMap_iff_flc he g).mpr hg_contF, ?_⟩
  rw [hg_ext ⟨x, Submodule.subset_span (mem_singleton x)⟩, hg₀_x]
  exact_mod_cast hp_pos.ne'

end Construction

end ExtendedLocallyConvex

end Papers.arxiv_2208_00389
