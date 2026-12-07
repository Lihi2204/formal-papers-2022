module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Keurti, Hsiao-Ru Pan, Michel
   Besserve, Benjamin F. Grewe, Bernhard Schölkopf, "Homomorphism Autoencoder -- Learning Group
   Structured Representations from Observed Transitions", arXiv:2207.12067 (v3),
   https://arxiv.org/abs/2207.12067v3. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Notation.Pi.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Constructions

/-!
# Group Actions, Group-Structured Representations, and Disentanglement

This module formalizes the group-theoretic and representation-theoretic foundations of the
Homomorphism Autoencoder (HAE) framework (`arXiv:2207.12067v3`):

1. **Group actions, orbits, transitivity, and faithfulness**:
   Induced permutation homomorphisms `G →* Equiv.Perm W`, orbits `G • w`, transitivity
   (`IsTransitiveAction`, characterized by single-orbit coverage `actionOrbit G w = Set.univ`),
   and faithfulness (`IsFaithfulAction`, injectivity of the permutation representation).
2. **Group-structured representations**:
   Equivariance of the composite encoding map `h ∘ b : W → Z` intertwining a group action on world
   states `W` with a linear representation `ρ : G →* (Z →L[ℝ] Z)ˣ` (`IsGroupStructured`),
   together with equivariant post-composition (`isGroupStructured_comp_equivariant`).
3. **Invariant subspace restrictions**:
   Restriction of continuous linear operators (`restrictCLM`) and invertible continuous linear
   operators (`restrictGL`) to invariant submodules `V : Submodule ℝ Z`, continuity of operator
   restriction (`continuous_restrictCLM`), restriction of continuous representations
   `ρ : G →ₜ* (Z →L[ℝ] Z)ˣ` to `restrictContinuousGL : G →ₜ* (V →L[ℝ] V)ˣ`, and kernel
   characterization (`ker_restrictContinuousGL`).
4. **Disentangled representations**:
   Direct-sum decompositions `DirectSum.IsInternal Zsub` equipped with factor subrepresentations
   `ρsub : ∀ i, G i →* (Zsub i →L[ℝ] Zsub i)ˣ` (`IsDisentangledRep`), and triviality of each
   factor subgroup `G i` on complementary blocks `Zsub j` for `i ≠ j`
   (`isDisentangledRep_trivial_on_other_blocks`).
5. **Concrete 2D toroidal representation**:
   The `SO(2) × SO(2) ≃ Circle × Circle` planar-rotation representation on
   `EuclideanSpace ℝ (Fin 4)` (`circleRotCLM`, `circleRotGL`, `torusAction`, `torusFeatureMap`,
   `torusBlockRep`, `torusSub0`, `torusSub1`), proof of disentanglement
   (`torusBlockRep_isDisentangledRep`), and angular equivariance
   (`torusFeatureMap_angle_equivariant`).

## Main declarations

* `Papers.arxiv_2207_12067.actionToPerm`, `Papers.arxiv_2207_12067.actionToPerm_apply`,
  `Papers.arxiv_2207_12067.actionOrbit`, `Papers.arxiv_2207_12067.mem_actionOrbit_iff`,
  `Papers.arxiv_2207_12067.IsTransitiveAction`,
  `Papers.arxiv_2207_12067.isTransitiveAction_iff`,
  `Papers.arxiv_2207_12067.isTransitiveAction_iff_orbit_eq_univ`,
  `Papers.arxiv_2207_12067.IsFaithfulAction`,
  `Papers.arxiv_2207_12067.isFaithfulAction_iff`,
  `Papers.arxiv_2207_12067.isFaithfulAction_iff_eq_one`.
* `Papers.arxiv_2207_12067.IsGroupStructured`,
  `Papers.arxiv_2207_12067.isGroupStructured_iff`,
  `Papers.arxiv_2207_12067.isGroupStructured_comp_equivariant`,
  `Papers.arxiv_2207_12067.isGroupStructured_precomp_equivariant`.
* `Papers.arxiv_2207_12067.restrictCLM`, `Papers.arxiv_2207_12067.restrictCLM_apply`,
  `Papers.arxiv_2207_12067.continuous_restrictCLM`, `Papers.arxiv_2207_12067.restrictGL`,
  `Papers.arxiv_2207_12067.restrictGL_apply`,
  `Papers.arxiv_2207_12067.restrictContinuousGL`,
  `Papers.arxiv_2207_12067.restrictContinuousGL_apply`,
  `Papers.arxiv_2207_12067.mem_ker_restrictContinuousGL`,
  `Papers.arxiv_2207_12067.ker_restrictContinuousGL`.
* `Papers.arxiv_2207_12067.IsDisentangledRep`,
  `Papers.arxiv_2207_12067.isDisentangledRep_trivial_on_other_blocks`,
  `Papers.arxiv_2207_12067.isDisentangledRep_apply_sum`.
* `Papers.arxiv_2207_12067.circleRotCLM`, `Papers.arxiv_2207_12067.circleRotCLM_apply_zero`,
  `Papers.arxiv_2207_12067.circleRotCLM_apply_one`, `Papers.arxiv_2207_12067.circleRotCLM_one`,
  `Papers.arxiv_2207_12067.circleRotCLM_mul`,
  `Papers.arxiv_2207_12067.continuous_circleRotCLM`, `Papers.arxiv_2207_12067.circleRotGL`,
  `Papers.arxiv_2207_12067.circleRotGL_apply`, `Papers.arxiv_2207_12067.torusAction`,
  `Papers.arxiv_2207_12067.torusAction_smul`,
  `Papers.arxiv_2207_12067.torusAction_isTransitive`,
  `Papers.arxiv_2207_12067.torusAction_isFaithful`,
  `Papers.arxiv_2207_12067.torusFeatureMap`,
  `Papers.arxiv_2207_12067.torusFeatureMap_apply_zero`,
  `Papers.arxiv_2207_12067.torusFeatureMap_apply_one`,
  `Papers.arxiv_2207_12067.torusFeatureMap_apply_two`,
  `Papers.arxiv_2207_12067.torusFeatureMap_apply_three`,
  `Papers.arxiv_2207_12067.torusFeatureMap_injective`,
  `Papers.arxiv_2207_12067.torusBlockCLM`,
  `Papers.arxiv_2207_12067.torusBlockCLM_apply_zero`,
  `Papers.arxiv_2207_12067.torusBlockCLM_apply_one`,
  `Papers.arxiv_2207_12067.torusBlockCLM_apply_two`,
  `Papers.arxiv_2207_12067.torusBlockCLM_apply_three`,
  `Papers.arxiv_2207_12067.torusBlockCLM_one`,
  `Papers.arxiv_2207_12067.torusBlockCLM_mul`,
  `Papers.arxiv_2207_12067.continuous_torusBlockCLM`,
  `Papers.arxiv_2207_12067.torusBlockRep`,
  `Papers.arxiv_2207_12067.torusBlockRep_apply_zero`,
  `Papers.arxiv_2207_12067.torusBlockRep_apply_one`,
  `Papers.arxiv_2207_12067.torusBlockRep_apply_two`,
  `Papers.arxiv_2207_12067.torusBlockRep_apply_three`,
  `Papers.arxiv_2207_12067.torusSub0`, `Papers.arxiv_2207_12067.torusSub1`,
  `Papers.arxiv_2207_12067.mem_torusSub0_iff`, `Papers.arxiv_2207_12067.mem_torusSub1_iff`,
  `Papers.arxiv_2207_12067.torusPiEquiv`, `Papers.arxiv_2207_12067.torusPiEquiv_apply`,
  `Papers.arxiv_2207_12067.torusPiEquiv_symm_apply`,
  `Papers.arxiv_2207_12067.torusBlockRep_isDisentangledRep`,
  `Papers.arxiv_2207_12067.instIsDisentangledRepTorusBlockRep`,
  `Papers.arxiv_2207_12067.torusFeatureMap_equivariant`,
  `Papers.arxiv_2207_12067.torusFeatureMap_isGroupStructured`,
  `Papers.arxiv_2207_12067.torusFeatureMap_angle_equivariant`,
  `Papers.arxiv_2207_12067.torusBlockRep_angle_formula`.

## Source correspondence

* `main.tex` (`sec:sbdrl`, `eq:expectedrho`): group-structured representations, disentangled
  representations across direct product decompositions, and the 2D toroidal representation.
* `supplement.tex` (`app:grp`, `def:grp_act`, `def:grp_rep`): group actions, induced permutation
  homomorphisms, orbits, transitivity, and faithfulness.

## Formalization Notes

* Appendix A (`supplement.tex`, Definition "Faithful Group Action") parenthetically describes the
  action homomorphism $G \to \mathrm{Sym}(X)$ as "bijective (an isomorphism)" before giving the
  standard injectivity condition $\forall g_1 \neq g_2 \in G, \exists x \in X, g_1 \cdot x \neq
  g_2 \cdot x$. Formalized as injectivity of `actionToPerm G W` in agreement with the displayed
  formula and standard usage.
-/

@[expose] public section

namespace Papers.arxiv_2207_12067

section GroupActions

variable (G W : Type*) [Group G] [MulAction G W]

/-- The group homomorphism `G →* Equiv.Perm W` induced by a left group action of `G` on `W`. -/
def actionToPerm : G →* Equiv.Perm W :=
  MulAction.toPermHom G W

variable {G W} in
@[simp, grind =]
theorem actionToPerm_apply (g : G) (w : W) :
    actionToPerm G W g w = g • w :=
  rfl

variable {W} in
/-- The orbit `{g • w | g ∈ G}` of an element `w : W` under the action of `G`. -/
def actionOrbit (w : W) : Set W :=
  MulAction.orbit G w

variable {G W} in
@[simp, grind =]
theorem mem_actionOrbit_iff {w x : W} :
    x ∈ actionOrbit G w ↔ ∃ g : G, g • w = x :=
  Iff.rfl

/-- A group action of `G` on `W` is transitive if every point can be carried to every other
point by some group element. -/
def IsTransitiveAction : Prop :=
  ∀ w₁ w₂ : W, ∃ g : G, g • w₁ = w₂

variable {G W} in
@[simp, grind =]
theorem isTransitiveAction_iff :
    IsTransitiveAction G W ↔ ∀ w₁ w₂ : W, ∃ g : G, g • w₁ = w₂ :=
  Iff.rfl

/-- An action of `G` on `W` is transitive if and only if the orbit of every element is `Set.univ`.
-/
theorem isTransitiveAction_iff_orbit_eq_univ :
    IsTransitiveAction G W ↔ ∀ w : W, actionOrbit G w = Set.univ := by
  simp only [isTransitiveAction_iff, Set.eq_univ_iff_forall, mem_actionOrbit_iff]

/-- A group action of `G` on `W` is faithful if the induced permutation homomorphism
`actionToPerm G W` is injective. -/
def IsFaithfulAction : Prop :=
  Function.Injective (actionToPerm G W)

variable {G W} in
@[simp, grind =]
theorem isFaithfulAction_iff :
    IsFaithfulAction G W ↔ ∀ g₁ g₂ : G, (∀ w : W, g₁ • w = g₂ • w) → g₁ = g₂ := by
  simp only [IsFaithfulAction, Function.Injective, Equiv.ext_iff, actionToPerm_apply]

/-- A group action of `G` on `W` is faithful if and only if only `1 : G` acts trivially on all
points of `W`. -/
theorem isFaithfulAction_iff_eq_one :
    IsFaithfulAction G W ↔ ∀ g : G, (∀ w : W, g • w = w) → g = 1 := by
  rw [isFaithfulAction_iff]
  refine ⟨fun h g hg ↦ h g 1 fun w ↦ by rw [hg w, one_smul],
    fun h g₁ g₂ hg ↦ eq_of_mul_inv_eq_one <| h (g₁ * g₂⁻¹) fun w ↦ ?_⟩
  rw [mul_smul, hg (g₂⁻¹ • w), smul_inv_smul]

end GroupActions

section GroupStructured

/-- A pair `(ρ, h)` consisting of a continuous-linear group representation
`ρ : G →* (Z →L[ℝ] Z)ˣ` and an inference map `h : O → Z` is group-structured with respect to
world-state action `G` on `W` and generative map `b : W → O` if `h ∘ b` is `G`-equivariant. -/
def IsGroupStructured {G W O Z : Type*} [Group G] [MulAction G W]
    [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    (b : W → O) (h : O → Z) (ρ : G →* (Z →L[ℝ] Z)ˣ) : Prop :=
  ∀ (g : G) (w : W), h (b (g • w)) = (ρ g : Z →L[ℝ] Z) (h (b w))

@[simp, grind =]
theorem isGroupStructured_iff {G W O Z : Type*} [Group G] [MulAction G W]
    [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    {b : W → O} {h : O → Z} {ρ : G →* (Z →L[ℝ] Z)ˣ} :
    IsGroupStructured b h ρ ↔
      ∀ (g : G) (w : W), h (b (g • w)) = (ρ g : Z →L[ℝ] Z) (h (b w)) :=
  Iff.rfl

/-- Post-composing the inference map `h` of a group-structured representation with a
`G`-equivariant map `ψ : Z → Z'` intertwining `ρ` and `ρ'` preserves group-structuredness. -/
theorem isGroupStructured_comp_equivariant {G W O Z Z' : Type*} [Group G] [MulAction G W]
    [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    [AddCommGroup Z'] [Module ℝ Z'] [TopologicalSpace Z'] [IsTopologicalAddGroup Z']
    {b : W → O} {h : O → Z} {ρ : G →* (Z →L[ℝ] Z)ˣ}
    {ψ : Z → Z'} {ρ' : G →* (Z' →L[ℝ] Z')ˣ}
    (hb : IsGroupStructured b h ρ)
    (hψ : ∀ (g : G) (z : Z), ψ ((ρ g : Z →L[ℝ] Z) z) = (ρ' g : Z' →L[ℝ] Z') (ψ z)) :
    IsGroupStructured b (ψ ∘ h) ρ' := by
  intro g w
  simp only [Function.comp_apply, hb g w, hψ]

/-- Pre-composing the generative map `b : W → O` of a group-structured representation with a
`G`-equivariant map `φ : W' → W` preserves group-structuredness. -/
theorem isGroupStructured_precomp_equivariant {G W W' O Z : Type*} [Group G]
    [MulAction G W] [MulAction G W']
    [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    {b : W → O} {h : O → Z} {ρ : G →* (Z →L[ℝ] Z)ˣ} {φ : W' → W}
    (hb : IsGroupStructured b h ρ)
    (hφ : ∀ (g : G) (w' : W'), φ (g • w') = g • φ w') :
    IsGroupStructured (b ∘ φ) h ρ := by
  intro g w'
  simp only [Function.comp_apply, hφ g w', hb g (φ w')]

end GroupStructured

section SubspaceRestriction

/-- Restriction of a continuous `ℝ`-linear operator `T : Z →L[ℝ] Z` to a `T`-invariant
submodule `V : Submodule ℝ Z`. -/
def restrictCLM {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    (T : Z →L[ℝ] Z) (V : Submodule ℝ Z)
    (hV : ∀ z ∈ V, T z ∈ V) : V →L[ℝ] V :=
  T.restrict hV

@[simp, grind =]
theorem restrictCLM_apply {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    (T : Z →L[ℝ] Z) (V : Submodule ℝ Z)
    (hV : ∀ z ∈ V, T z ∈ V) (z : V) :
    (restrictCLM T V hV z : Z) = T z :=
  rfl

/-- Continuity of operator restriction to a submodule `V : Submodule ℝ Z` along any continuous
family of `V`-preserving operators. -/
theorem continuous_restrictCLM {X Z : Type*} [TopologicalSpace X]
    [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    [ContinuousConstSMul ℝ Z] {f : X → Z →L[ℝ] Z} (hf : Continuous f)
    (V : Submodule ℝ Z) (hV : ∀ x, ∀ z ∈ V, f x z ∈ V) :
    Continuous fun x ↦ restrictCLM (f x) V (hV x) := by
  have hemb : Topology.IsEmbedding (V.subtypeL.comp : (V →L[ℝ] V) → V →L[ℝ] Z) :=
    ContinuousLinearMap.isEmbedding_postcomp V.subtypeL V.isEmbedding_subtypeL
  rw [hemb.continuous_iff]
  have hcomp : (V.subtypeL.comp ∘ fun x ↦ restrictCLM (f x) V (hV x)) =
      fun x ↦ (ContinuousLinearMap.precomp Z V.subtypeL) (f x) := by
    ext x v
    rfl
  rw [hcomp]
  exact (ContinuousLinearMap.precomp Z V.subtypeL).continuous.comp hf

/-- Restriction of an invertible continuous `ℝ`-linear operator `T : (Z →L[ℝ] Z)ˣ` to a
submodule `V` invariant under both `T` and `T⁻¹`. -/
def restrictGL {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    [IsTopologicalAddGroup Z] (T : (Z →L[ℝ] Z)ˣ) (V : Submodule ℝ Z)
    (hT : ∀ z ∈ V, (T : Z →L[ℝ] Z) z ∈ V)
    (hTinv : ∀ z ∈ V, (↑T⁻¹ : Z →L[ℝ] Z) z ∈ V) : (V →L[ℝ] V)ˣ where
  val := restrictCLM (T : Z →L[ℝ] Z) V hT
  inv := restrictCLM (↑T⁻¹ : Z →L[ℝ] Z) V hTinv
  val_inv := by
    ext v
    simp only [mul_apply_eq_comp, restrictCLM_apply, one_apply_eq_self]
    exact DFunLike.congr_fun T.val_inv (v : Z)
  inv_val := by
    ext v
    simp only [mul_apply_eq_comp, restrictCLM_apply, one_apply_eq_self]
    exact DFunLike.congr_fun T.inv_val (v : Z)

@[simp, grind =]
theorem restrictGL_apply {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    [IsTopologicalAddGroup Z] (T : (Z →L[ℝ] Z)ˣ) (V : Submodule ℝ Z)
    (hT : ∀ z ∈ V, (T : Z →L[ℝ] Z) z ∈ V)
    (hTinv : ∀ z ∈ V, (↑T⁻¹ : Z →L[ℝ] Z) z ∈ V) (z : V) :
    ((restrictGL T V hT hTinv : V →L[ℝ] V) z : Z) = (T : Z →L[ℝ] Z) z :=
  rfl

/-- Restriction of a continuous representation `ρ : G →ₜ* (Z →L[ℝ] Z)ˣ` to a `G`-invariant
submodule `V : Submodule ℝ Z`, yielding a continuous representation `G →ₜ* (V →L[ℝ] V)ˣ`. -/
def restrictContinuousGL {G Z : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    [ContinuousConstSMul ℝ Z] (ρ : G →ₜ* (Z →L[ℝ] Z)ˣ) (V : Submodule ℝ Z)
    (hV : ∀ g : G, ∀ z ∈ V, (ρ g : Z →L[ℝ] Z) z ∈ V) :
    G →ₜ* (V →L[ℝ] V)ˣ where
  toFun g := restrictGL (ρ g) V (hV g) fun z hz ↦ by
    rw [← map_inv]
    exact hV g⁻¹ z hz
  map_one' := by
    ext v
    simp only [restrictGL_apply, map_one, Units.val_one, one_apply_eq_self]
  map_mul' g₁ g₂ := by
    ext v
    simp only [Units.val_mul, mul_apply_eq_comp, restrictGL_apply, map_mul]
  continuous_toFun := by
    rw [Units.continuous_iff]
    refine ⟨continuous_restrictCLM (Units.continuous_val.comp ρ.continuous) V hV, ?_⟩
    have hinv : ∀ g : G, ∀ z ∈ V, (↑(ρ g)⁻¹ : Z →L[ℝ] Z) z ∈ V := fun g z hz ↦ by
      rw [← map_inv]
      exact hV g⁻¹ z hz
    exact continuous_restrictCLM (Units.continuous_coe_inv.comp ρ.continuous) V hinv

@[simp, grind =]
theorem restrictContinuousGL_apply {G Z : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    [ContinuousConstSMul ℝ Z] (ρ : G →ₜ* (Z →L[ℝ] Z)ˣ) (V : Submodule ℝ Z)
    (hV : ∀ g : G, ∀ z ∈ V, (ρ g : Z →L[ℝ] Z) z ∈ V) (g : G) (z : V) :
    ((restrictContinuousGL ρ V hV g : V →L[ℝ] V) z : Z) = (ρ g : Z →L[ℝ] Z) z :=
  rfl

theorem mem_ker_restrictContinuousGL {G Z : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    [ContinuousConstSMul ℝ Z] (ρ : G →ₜ* (Z →L[ℝ] Z)ˣ) (V : Submodule ℝ Z)
    (hV : ∀ g : G, ∀ z ∈ V, (ρ g : Z →L[ℝ] Z) z ∈ V) (g : G) :
    g ∈ (restrictContinuousGL ρ V hV).ker ↔ ∀ z ∈ V, (ρ g : Z →L[ℝ] Z) z = z := by
  rw [MonoidHom.mem_ker, Units.ext_iff, ContinuousLinearMap.ext_iff]
  simp only [ContinuousMonoidHom.coe_toMonoidHom, Units.val_one, one_apply_eq_self,
    Subtype.forall]
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ Subtype.ext ?_⟩
  · exact congrArg Subtype.val (h z hz)
  · exact h z hz

/-- The kernel of the restricted continuous representation `restrictContinuousGL ρ V hV` consists
precisely of the group elements acting as the identity on `V`. -/
theorem ker_restrictContinuousGL {G Z : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    [ContinuousConstSMul ℝ Z] (ρ : G →ₜ* (Z →L[ℝ] Z)ˣ) (V : Submodule ℝ Z)
    (hV : ∀ g : G, ∀ z ∈ V, (ρ g : Z →L[ℝ] Z) z ∈ V) :
    ((restrictContinuousGL ρ V hV).ker : Set G) =
      { g : G | ∀ z ∈ V, (ρ g : Z →L[ℝ] Z) z = z } := by
  ext g
  exact mem_ker_restrictContinuousGL ρ V hV g

end SubspaceRestriction

section DisentangledRepresentations

/-- A representation `ρ : (∀ i : Fin n, G i) →* (Z →L[ℝ] Z)ˣ` of a direct product of groups is
disentangled with respect to a family of submodules `Zsub : Fin n → Submodule ℝ Z` if `Z` decomposes
as the internal direct sum `⨁ i, Zsub i` and there exist subrepresentations
`ρsub : ∀ i, G i →* (Zsub i →L[ℝ] Zsub i)ˣ` such that `ρ g` acts on each `Zsub i` via
`ρsub i (g i)`. -/
class IsDisentangledRep {n : ℕ} (G : Fin n → Type*) [∀ i, Group (G i)]
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    (Zsub : Fin n → Submodule ℝ Z)
    (ρ : (∀ i : Fin n, G i) →* (Z →L[ℝ] Z)ˣ) : Prop where
  /-- The submodules `Zsub i` form an internal direct sum decomposition of `Z`. -/
  isInternal : DirectSum.IsInternal Zsub
  /-- Each factor group `G i` acts on `Zsub i` via a subrepresentation `ρsub i`, matching `ρ`. -/
  existsSubreps : ∃ ρsub : ∀ i : Fin n, G i →* (Zsub i →L[ℝ] Zsub i)ˣ,
    ∀ (g : ∀ i : Fin n, G i) (i : Fin n) (z : Zsub i),
      (ρ g : Z →L[ℝ] Z) (z : Z) = ((ρsub i (g i) : Zsub i →L[ℝ] Zsub i) z : Z)

/-- In a disentangled representation, each factor subgroup `G i` acts trivially on every
complementary block `Zsub j` with `i ≠ j`. -/
theorem isDisentangledRep_trivial_on_other_blocks {n : ℕ}
    {G : Fin n → Type*} [∀ i, Group (G i)]
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    {Zsub : Fin n → Submodule ℝ Z}
    {ρ : (∀ i : Fin n, G i) →* (Z →L[ℝ] Z)ˣ}
    (h : IsDisentangledRep G Zsub ρ)
    {i j : Fin n} (hij : i ≠ j) (gᵢ : G i) (z : Zsub j) :
    (ρ (Pi.mulSingle i gᵢ) : Z →L[ℝ] Z) (z : Z) = z := by
  obtain ⟨ρsub, hblock⟩ := h.existsSubreps
  rw [hblock (Pi.mulSingle i gᵢ) j z, Pi.mulSingle_eq_of_ne' hij gᵢ,
    map_one, Units.val_one, one_apply_eq_self]

/-- Action of a disentangled representation on a direct-sum decomposition `∑ i, z i` with
`z i : Zsub i`. -/
theorem isDisentangledRep_apply_sum {n : ℕ}
    {G : Fin n → Type*} [∀ i, Group (G i)]
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    {Zsub : Fin n → Submodule ℝ Z}
    {ρ : (∀ i : Fin n, G i) →* (Z →L[ℝ] Z)ˣ}
    (h : IsDisentangledRep G Zsub ρ)
    (g : ∀ i : Fin n, G i) (z : ∀ i : Fin n, Zsub i) :
    (ρ g : Z →L[ℝ] Z) (∑ i : Fin n, (z i : Z)) =
      ∑ i : Fin n, (ρ (Pi.mulSingle i (g i)) : Z →L[ℝ] Z) (z i : Z) := by
  obtain ⟨ρsub, hblock⟩ := h.existsSubreps
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hblock g i (z i), hblock (Pi.mulSingle i (g i)) i (z i), Pi.mulSingle_eq_same]

end DisentangledRepresentations

section TorusRepresentation

private lemma circle_dist_sq (z₁ z₂ : Circle) :
    dist z₁ z₂ ^ 2 = ((z₁ : ℂ).re - (z₂ : ℂ).re) ^ 2 + ((z₁ : ℂ).im - (z₂ : ℂ).im) ^ 2 := by
  change dist (z₁ : ℂ) (z₂ : ℂ) ^ 2 = _
  rw [Complex.dist_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, sq]

/-- Planar 2D rotation linear operator on `EuclideanSpace ℝ (Fin 2)` corresponding to `z : Circle`.
-/
noncomputable def circleRotCLM (z : Circle) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun x := !₂[(z : ℂ).re * x 0 - (z : ℂ).im * x 1,
                     (z : ℂ).im * x 0 + (z : ℂ).re * x 1]
      map_add' x y := by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' r x := by
        ext i
        fin_cases i <;> simp <;> ring }

@[simp, grind =]
theorem circleRotCLM_apply_zero (z : Circle) (x : EuclideanSpace ℝ (Fin 2)) :
    circleRotCLM z x 0 = (z : ℂ).re * x 0 - (z : ℂ).im * x 1 :=
  rfl

@[simp, grind =]
theorem circleRotCLM_apply_one (z : Circle) (x : EuclideanSpace ℝ (Fin 2)) :
    circleRotCLM z x 1 = (z : ℂ).im * x 0 + (z : ℂ).re * x 1 :=
  rfl

@[simp]
theorem circleRotCLM_one : circleRotCLM 1 = 1 := by
  ext x i
  fin_cases i <;> simp

@[simp]
theorem circleRotCLM_mul (z₁ z₂ : Circle) :
    circleRotCLM (z₁ * z₂) = circleRotCLM z₁ * circleRotCLM z₂ := by
  ext x i
  change circleRotCLM (z₁ * z₂) x i = circleRotCLM z₁ (circleRotCLM z₂ x) i
  rcases i with ⟨_ | _ | _, hi⟩
  · simp [Circle.coe_mul, Complex.mul_re, Complex.mul_im]; ring
  · simp [Circle.coe_mul, Complex.mul_re, Complex.mul_im]; ring
  · omega

/-- The planar rotation map `Circle → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)` is
continuous. -/
theorem continuous_circleRotCLM : Continuous circleRotCLM := by
  refine Metric.continuous_iff.mpr fun z₀ ε hε ↦ ⟨ε, hε, fun z hz ↦ ?_⟩
  rw [dist_eq_norm]
  have hbound : ‖circleRotCLM z - circleRotCLM z₀‖ ≤ dist z z₀ := by
    refine ContinuousLinearMap.opNorm_le_bound _ dist_nonneg fun x ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg dist_nonneg (norm_nonneg _))]
    rw [mul_pow, circle_dist_sq]
    conv_lhs => rw [EuclideanSpace.norm_sq_eq]
    conv_rhs => rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, sub_apply,
      PiLp.sub_apply, circleRotCLM_apply_zero, circleRotCLM_apply_one]
    exact le_of_eq (by ring)
  exact lt_of_le_of_lt hbound hz

/-- Continuous 2D rotation representation
`Circle →ₜ* (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ`. -/
noncomputable def circleRotGL :
    Circle →ₜ* (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ where
  toFun z :=
    { val := circleRotCLM z
      inv := circleRotCLM z⁻¹
      val_inv := by rw [← circleRotCLM_mul, mul_inv_cancel, circleRotCLM_one]
      inv_val := by rw [← circleRotCLM_mul, inv_mul_cancel, circleRotCLM_one] }
  map_one' := Units.ext circleRotCLM_one
  map_mul' z₁ z₂ := Units.ext (circleRotCLM_mul z₁ z₂)
  continuous_toFun :=
    Units.continuous_iff.mpr ⟨continuous_circleRotCLM, continuous_circleRotCLM.comp continuous_inv⟩

@[simp, grind =]
theorem circleRotGL_apply (z : Circle) :
    (circleRotGL z : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
      circleRotCLM z :=
  rfl

/-- Translation action of the 2D torus `Circle × Circle` on itself by componentwise
multiplication. -/
@[instance_reducible]
noncomputable def torusAction : MulAction (Circle × Circle) (Circle × Circle) where
  smul g w := (g.1 * w.1, g.2 * w.2)
  one_smul w := Prod.ext (one_mul w.1) (one_mul w.2)
  mul_smul g₁ g₂ w := Prod.ext (mul_assoc g₁.1 g₂.1 w.1) (mul_assoc g₁.2 g₂.2 w.2)

theorem torusAction_smul (g w : Circle × Circle) :
    g • w = (g.1 * w.1, g.2 * w.2) :=
  rfl

/-- The translation action of `Circle × Circle` on itself is transitive. -/
theorem torusAction_isTransitive :
    IsTransitiveAction (Circle × Circle) (Circle × Circle) := by
  intro w₁ w₂
  exact ⟨(w₂.1 * w₁.1⁻¹, w₂.2 * w₁.2⁻¹),
    Prod.ext (inv_mul_cancel_right w₂.1 w₁.1) (inv_mul_cancel_right w₂.2 w₁.2)⟩

/-- The translation action of `Circle × Circle` on itself is faithful. -/
theorem torusAction_isFaithful :
    IsFaithfulAction (Circle × Circle) (Circle × Circle) := by
  rw [isFaithfulAction_iff]
  intro g₁ g₂ h
  have h1 := h (1, 1)
  simpa only [torusAction_smul, mul_one] using h1

/-- Canonical 4D feature embedding of the 2D torus `Circle × Circle` into
`EuclideanSpace ℝ (Fin 4)` via `(Re w₁, Im w₁, Re w₂, Im w₂)`. -/
noncomputable def torusFeatureMap (w : Circle × Circle) : EuclideanSpace ℝ (Fin 4) :=
  !₂[(w.1 : ℂ).re, (w.1 : ℂ).im, (w.2 : ℂ).re, (w.2 : ℂ).im]

@[simp, grind =]
theorem torusFeatureMap_apply_zero (w : Circle × Circle) :
    torusFeatureMap w 0 = (w.1 : ℂ).re :=
  rfl

@[simp, grind =]
theorem torusFeatureMap_apply_one (w : Circle × Circle) :
    torusFeatureMap w 1 = (w.1 : ℂ).im :=
  rfl

@[simp, grind =]
theorem torusFeatureMap_apply_two (w : Circle × Circle) :
    torusFeatureMap w 2 = (w.2 : ℂ).re :=
  rfl

@[simp, grind =]
theorem torusFeatureMap_apply_three (w : Circle × Circle) :
    torusFeatureMap w 3 = (w.2 : ℂ).im :=
  rfl

/-- The 4D torus feature map `torusFeatureMap` is injective. -/
theorem torusFeatureMap_injective : Function.Injective torusFeatureMap := by
  intro w₁ w₂ h
  have h0 : (w₁.1 : ℂ).re = (w₂.1 : ℂ).re := congrArg (fun x ↦ x 0) h
  have h1 : (w₁.1 : ℂ).im = (w₂.1 : ℂ).im := congrArg (fun x ↦ x 1) h
  have h2 : (w₁.2 : ℂ).re = (w₂.2 : ℂ).re := congrArg (fun x ↦ x 2) h
  have h3 : (w₁.2 : ℂ).im = (w₂.2 : ℂ).im := congrArg (fun x ↦ x 3) h
  exact Prod.ext (Circle.ext (Complex.ext h0 h1)) (Circle.ext (Complex.ext h2 h3))

/-- Block-diagonal 2D rotation linear operator on `EuclideanSpace ℝ (Fin 4)` associated with
`g : Circle × Circle`. -/
noncomputable def torusBlockCLM (g : Circle × Circle) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun x := !₂[(g.1 : ℂ).re * x 0 - (g.1 : ℂ).im * x 1,
                     (g.1 : ℂ).im * x 0 + (g.1 : ℂ).re * x 1,
                     (g.2 : ℂ).re * x 2 - (g.2 : ℂ).im * x 3,
                     (g.2 : ℂ).im * x 2 + (g.2 : ℂ).re * x 3]
      map_add' x y := by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' r x := by
        ext i
        fin_cases i <;> simp <;> ring }

@[simp, grind =]
theorem torusBlockCLM_apply_zero (g : Circle × Circle) (x : EuclideanSpace ℝ (Fin 4)) :
    torusBlockCLM g x 0 = (g.1 : ℂ).re * x 0 - (g.1 : ℂ).im * x 1 :=
  rfl

@[simp, grind =]
theorem torusBlockCLM_apply_one (g : Circle × Circle) (x : EuclideanSpace ℝ (Fin 4)) :
    torusBlockCLM g x 1 = (g.1 : ℂ).im * x 0 + (g.1 : ℂ).re * x 1 :=
  rfl

@[simp, grind =]
theorem torusBlockCLM_apply_two (g : Circle × Circle) (x : EuclideanSpace ℝ (Fin 4)) :
    torusBlockCLM g x 2 = (g.2 : ℂ).re * x 2 - (g.2 : ℂ).im * x 3 :=
  rfl

@[simp, grind =]
theorem torusBlockCLM_apply_three (g : Circle × Circle) (x : EuclideanSpace ℝ (Fin 4)) :
    torusBlockCLM g x 3 = (g.2 : ℂ).im * x 2 + (g.2 : ℂ).re * x 3 :=
  rfl

/-- The identity element of `Circle × Circle` maps to the identity operator under `torusBlockCLM`.
-/
@[simp]
theorem torusBlockCLM_one : torusBlockCLM 1 = 1 := by
  ext x i
  fin_cases i <;> simp

/-- `torusBlockCLM` preserves multiplication on `Circle × Circle`. -/
@[simp]
theorem torusBlockCLM_mul (g₁ g₂ : Circle × Circle) :
    torusBlockCLM (g₁ * g₂) = torusBlockCLM g₁ * torusBlockCLM g₂ := by
  ext x i
  change torusBlockCLM (g₁ * g₂) x i = torusBlockCLM g₁ (torusBlockCLM g₂ x) i
  rcases i with ⟨_ | _ | _ | _ | _, hi⟩
  · simp [Circle.coe_mul, Complex.mul_re, Complex.mul_im]; ring
  · simp [Circle.coe_mul, Complex.mul_re, Complex.mul_im]; ring
  · simp [Circle.coe_mul, Complex.mul_re, Complex.mul_im]; ring
  · simp [Circle.coe_mul, Complex.mul_re, Complex.mul_im]; ring
  · omega

/-- Continuity of `torusBlockCLM` on `Circle × Circle`. -/
theorem continuous_torusBlockCLM : Continuous torusBlockCLM := by
  refine Metric.continuous_iff.mpr fun g₀ ε hε ↦ ⟨ε, hε, fun g hg ↦ ?_⟩
  rw [dist_eq_norm]
  have hbound : ‖torusBlockCLM g - torusBlockCLM g₀‖ ≤ dist g g₀ := by
    refine ContinuousLinearMap.opNorm_le_bound _ dist_nonneg fun x ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg dist_nonneg (norm_nonneg _))]
    have h1 : dist g.1 g₀.1 ^ 2 ≤ dist g g₀ ^ 2 := by
      have hle : dist g.1 g₀.1 ≤ dist g g₀ := le_max_left (dist g.1 g₀.1) (dist g.2 g₀.2)
      nlinarith [dist_nonneg (x := g.1) (y := g₀.1)]
    have h2 : dist g.2 g₀.2 ^ 2 ≤ dist g g₀ ^ 2 := by
      have hle : dist g.2 g₀.2 ≤ dist g g₀ := le_max_right (dist g.1 g₀.1) (dist g.2 g₀.2)
      nlinarith [dist_nonneg (x := g.2) (y := g₀.2)]
    have hnorm_sq : ‖(torusBlockCLM g - torusBlockCLM g₀) x‖ ^ 2 =
        dist g.1 g₀.1 ^ 2 * (x 0 ^ 2 + x 1 ^ 2) +
          dist g.2 g₀.2 ^ 2 * (x 2 ^ 2 + x 3 ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq, circle_dist_sq g.1 g₀.1, circle_dist_sq g.2 g₀.2]
      simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, sub_apply,
        PiLp.sub_apply, torusBlockCLM_apply_zero, torusBlockCLM_apply_one,
        torusBlockCLM_apply_two, torusBlockCLM_apply_three]
      ring
    rw [hnorm_sq, mul_pow, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  exact lt_of_le_of_lt hbound hg

/-- Block-diagonal continuous linear representation
`(Circle × Circle) →ₜ* (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))ˣ`
acting by independent 2D planar rotations on coordinates `(0, 1)` and `(2, 3)`. -/
noncomputable def torusBlockRep :
    (Circle × Circle) →ₜ* (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))ˣ where
  toFun g :=
    { val := torusBlockCLM g
      inv := torusBlockCLM g⁻¹
      val_inv := by rw [← torusBlockCLM_mul, mul_inv_cancel, torusBlockCLM_one]
      inv_val := by rw [← torusBlockCLM_mul, inv_mul_cancel, torusBlockCLM_one] }
  map_one' := Units.ext torusBlockCLM_one
  map_mul' g₁ g₂ := Units.ext (torusBlockCLM_mul g₁ g₂)
  continuous_toFun :=
    Units.continuous_iff.mpr
      ⟨continuous_torusBlockCLM, continuous_torusBlockCLM.comp continuous_inv⟩

@[simp, grind =]
theorem torusBlockRep_apply_zero (g : Circle × Circle) (x : EuclideanSpace ℝ (Fin 4)) :
    (torusBlockRep g : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) x 0 =
      (g.1 : ℂ).re * x 0 - (g.1 : ℂ).im * x 1 :=
  rfl

@[simp, grind =]
theorem torusBlockRep_apply_one (g : Circle × Circle) (x : EuclideanSpace ℝ (Fin 4)) :
    (torusBlockRep g : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) x 1 =
      (g.1 : ℂ).im * x 0 + (g.1 : ℂ).re * x 1 :=
  rfl

@[simp, grind =]
theorem torusBlockRep_apply_two (g : Circle × Circle) (x : EuclideanSpace ℝ (Fin 4)) :
    (torusBlockRep g : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) x 2 =
      (g.2 : ℂ).re * x 2 - (g.2 : ℂ).im * x 3 :=
  rfl

@[simp, grind =]
theorem torusBlockRep_apply_three (g : Circle × Circle) (x : EuclideanSpace ℝ (Fin 4)) :
    (torusBlockRep g : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) x 3 =
      (g.2 : ℂ).im * x 2 + (g.2 : ℂ).re * x 3 :=
  rfl

/-- First 2-dimensional coordinate subspace `Z₀ ⊆ EuclideanSpace ℝ (Fin 4)` (supported on
coordinates `0, 1`), acted upon by the first `Circle` factor. -/
def torusSub0 : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) where
  carrier := { z | z 2 = 0 ∧ z 3 = 0 }
  zero_mem' := by simp
  add_mem' hx hy := by simp [hx.1, hy.1, hx.2, hy.2]
  smul_mem' r x hx := by simp [hx.1, hx.2]

/-- Second 2-dimensional coordinate subspace `Z₁ ⊆ EuclideanSpace ℝ (Fin 4)` (supported on
coordinates `2, 3`), acted upon by the second `Circle` factor. -/
def torusSub1 : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) where
  carrier := { z | z 0 = 0 ∧ z 1 = 0 }
  zero_mem' := by simp
  add_mem' hx hy := by simp [hx.1, hy.1, hx.2, hy.2]
  smul_mem' r x hx := by simp [hx.1, hx.2]

@[simp, grind =]
theorem mem_torusSub0_iff (z : EuclideanSpace ℝ (Fin 4)) :
    z ∈ torusSub0 ↔ z 2 = 0 ∧ z 3 = 0 :=
  Iff.rfl

@[simp, grind =]
theorem mem_torusSub1_iff (z : EuclideanSpace ℝ (Fin 4)) :
    z ∈ torusSub1 ↔ z 0 = 0 ∧ z 1 = 0 :=
  Iff.rfl

/-- Canonical multiplicative isomorphism `(Fin 2 → Circle) ≃* Circle × Circle`. -/
noncomputable def torusPiEquiv : (Fin 2 → Circle) ≃* Circle × Circle where
  toFun g := (g 0, g 1)
  invFun p := ![p.1, p.2]
  left_inv g := by
    ext i
    fin_cases i <;> rfl
  right_inv p := by ext <;> rfl
  map_mul' g₁ g₂ := rfl

@[simp, grind =]
theorem torusPiEquiv_apply (g : Fin 2 → Circle) :
    torusPiEquiv g = (g 0, g 1) :=
  rfl

@[simp, grind =]
theorem torusPiEquiv_symm_apply (p : Circle × Circle) :
    torusPiEquiv.symm p = ![p.1, p.2] :=
  rfl

private abbrev torusSubPair : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 4)) :=
  ![torusSub0, torusSub1]

private def torusDirectSumInv (z : EuclideanSpace ℝ (Fin 4)) :
    ∀ i : Fin 2, torusSubPair i
  | ⟨0, _⟩ => ⟨!₂[z 0, z 1, 0, 0], by simp [torusSub0]⟩
  | ⟨1, _⟩ => ⟨!₂[0, 0, z 2, z 3], by simp [torusSub1]⟩

private theorem isInternal_torusSub : DirectSum.IsInternal ![torusSub0, torusSub1] := by
  let equivFun : (∀ i : Fin 2, torusSubPair i) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun f := (f 0 : EuclideanSpace ℝ (Fin 4)) + (f 1 : EuclideanSpace ℝ (Fin 4))
      map_add' f g := by
        rw [Pi.add_apply, Pi.add_apply, Submodule.coe_add, Submodule.coe_add]
        abel
      map_smul' r f := by
        simp only [RingHom.id_apply, Pi.smul_apply, Submodule.coe_smul, smul_add]
      invFun := torusDirectSumInv
      left_inv f := by
        ext i j
        have h02 : (f 0 : EuclideanSpace ℝ (Fin 4)) 2 = 0 := (f 0).2.1
        have h03 : (f 0 : EuclideanSpace ℝ (Fin 4)) 3 = 0 := (f 0).2.2
        have h10 : (f 1 : EuclideanSpace ℝ (Fin 4)) 0 = 0 := (f 1).2.1
        have h11 : (f 1 : EuclideanSpace ℝ (Fin 4)) 1 = 0 := (f 1).2.2
        fin_cases i <;> fin_cases j <;> simp [torusDirectSumInv, h02, h03, h10, h11]
      right_inv z := by
        ext j
        fin_cases j <;> simp [torusDirectSumInv] }
  let e : DirectSum (Fin 2) (fun i ↦ torusSubPair i) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (DirectSum.linearEquivFunOnFintype ℝ (Fin 2) (fun i ↦ torusSubPair i)).trans equivFun
  have hcoe : DirectSum.coeLinearMap torusSubPair = e.toLinearMap := by
    apply DirectSum.linearMap_ext
    intro i
    ext x j
    change (DirectSum.coeLinearMap torusSubPair
        (DirectSum.lof ℝ (Fin 2) (fun i ↦ torusSubPair i) i x) :
        EuclideanSpace ℝ (Fin 4)) j =
      (equivFun (DirectSum.linearEquivFunOnFintype ℝ (Fin 2) (fun i ↦ torusSubPair i)
        (DirectSum.lof ℝ (Fin 2) (fun i ↦ torusSubPair i) i x))) j
    rw [DirectSum.coeLinearMap_lof, DirectSum.linearEquivFunOnFintype_lof]
    fin_cases i
    · change (x : EuclideanSpace ℝ (Fin 4)) j =
        (x : EuclideanSpace ℝ (Fin 4)) j + ((0 : torusSubPair 1) : EuclideanSpace ℝ (Fin 4)) j
      simp
    · change (x : EuclideanSpace ℝ (Fin 4)) j =
        ((0 : torusSubPair 0) : EuclideanSpace ℝ (Fin 4)) j + (x : EuclideanSpace ℝ (Fin 4)) j
      simp
  change Function.Bijective (DirectSum.coeLinearMap torusSubPair)
  rw [hcoe]
  exact e.bijective

private noncomputable def torusSub0Hom : Circle →* (torusSub0 →L[ℝ] torusSub0)ˣ where
  toFun c := restrictGL (torusBlockRep (c, 1)) torusSub0
    (fun z hz ↦ by
      rw [mem_torusSub0_iff] at hz ⊢
      simp [hz.1, hz.2])
    (fun z hz ↦ by
      have hinv : (torusBlockRep (c, 1))⁻¹ = torusBlockRep (c⁻¹, 1) := by
        rw [← map_inv, Prod.inv_mk, inv_one]
      rw [mem_torusSub0_iff] at hz ⊢
      simp [hinv, hz.1, hz.2])
  map_one' := by
    apply Units.ext
    apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    simp only [restrictGL_apply, Units.val_one, one_apply_eq_self]
    rw [← Prod.one_eq_mk, map_one, Units.val_one, one_apply_eq_self]
  map_mul' c₁ c₂ := by
    apply Units.ext
    apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    simp only [restrictGL_apply, Units.val_mul, mul_apply_eq_comp]
    have hmul : torusBlockRep (c₁ * c₂, 1) =
        torusBlockRep (c₁, 1) * torusBlockRep (c₂, 1) := by
      rw [← map_mul, Prod.mk_mul_mk, mul_one]
    rw [hmul, Units.val_mul, mul_apply_eq_comp]

private noncomputable def torusSub1Hom : Circle →* (torusSub1 →L[ℝ] torusSub1)ˣ where
  toFun c := restrictGL (torusBlockRep (1, c)) torusSub1
    (fun z hz ↦ by
      rw [mem_torusSub1_iff] at hz ⊢
      simp [hz.1, hz.2])
    (fun z hz ↦ by
      have hinv : (torusBlockRep (1, c))⁻¹ = torusBlockRep (1, c⁻¹) := by
        rw [← map_inv, Prod.inv_mk, inv_one]
      rw [mem_torusSub1_iff] at hz ⊢
      simp [hinv, hz.1, hz.2])
  map_one' := by
    apply Units.ext
    apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    simp only [restrictGL_apply, Units.val_one, one_apply_eq_self]
    rw [← Prod.one_eq_mk, map_one, Units.val_one, one_apply_eq_self]
  map_mul' c₁ c₂ := by
    apply Units.ext
    apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    simp only [restrictGL_apply, Units.val_mul, mul_apply_eq_comp]
    have hmul : torusBlockRep (1, c₁ * c₂) =
        torusBlockRep (1, c₁) * torusBlockRep (1, c₂) := by
      rw [← map_mul, Prod.mk_mul_mk, mul_one]
    rw [hmul, Units.val_mul, mul_apply_eq_comp]

private noncomputable def torusSubRepFamily :
    ∀ i : Fin 2, Circle →* (![torusSub0, torusSub1] i →L[ℝ] ![torusSub0, torusSub1] i)ˣ
  | ⟨0, _⟩ => torusSub0Hom
  | ⟨1, _⟩ => torusSub1Hom

/-- The 2D toroidal block-diagonal representation `torusBlockRep` is disentangled with respect
to the direct-sum decomposition `EuclideanSpace ℝ (Fin 4) = torusSub0 ⊕ torusSub1` and the
product group `Circle × Circle`. -/
theorem torusBlockRep_isDisentangledRep :
    IsDisentangledRep (fun _ : Fin 2 ↦ Circle) ![torusSub0, torusSub1]
      (torusBlockRep.toMonoidHom.comp torusPiEquiv.toMonoidHom) where
  isInternal := isInternal_torusSub
  existsSubreps := by
    refine ⟨torusSubRepFamily, fun g i z ↦ ?_⟩
    fin_cases i
    · rcases z with ⟨zval, hzval⟩
      change zval ∈ torusSub0 at hzval
      rw [mem_torusSub0_iff] at hzval
      change (torusBlockRep (g 0, g 1) :
            EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) zval =
          ((torusSub0Hom (g 0) : torusSub0 →L[ℝ] torusSub0) ⟨zval, hzval⟩ :
            EuclideanSpace ℝ (Fin 4))
      ext j
      fin_cases j
      · simp [torusSub0Hom]
      · simp [torusSub0Hom]
      · simp [torusSub0Hom, hzval.1, hzval.2]
      · simp [torusSub0Hom, hzval.1, hzval.2]
    · rcases z with ⟨zval, hzval⟩
      change zval ∈ torusSub1 at hzval
      rw [mem_torusSub1_iff] at hzval
      change (torusBlockRep (g 0, g 1) :
            EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) zval =
          ((torusSub1Hom (g 1) : torusSub1 →L[ℝ] torusSub1) ⟨zval, hzval⟩ :
            EuclideanSpace ℝ (Fin 4))
      ext j
      fin_cases j
      · simp [torusSub1Hom, hzval.1, hzval.2]
      · simp [torusSub1Hom, hzval.1, hzval.2]
      · simp [torusSub1Hom]
      · simp [torusSub1Hom]

/-- Typeclass instance witnessing that `torusBlockRep` is a disentangled representation on
`torusSub0 ⊕ torusSub1`. -/
instance instIsDisentangledRepTorusBlockRep :
    IsDisentangledRep (fun _ : Fin 2 ↦ Circle) ![torusSub0, torusSub1]
      (torusBlockRep.toMonoidHom.comp torusPiEquiv.toMonoidHom) :=
  torusBlockRep_isDisentangledRep

/-- Equivariance of `torusFeatureMap` under `torusAction` and `torusBlockRep`. -/
theorem torusFeatureMap_equivariant (g w : Circle × Circle) :
    torusFeatureMap (g • w) =
      (torusBlockRep g : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
        (torusFeatureMap w) := by
  ext i
  fin_cases i <;>
    simp [Circle.coe_mul, Complex.mul_re, Complex.mul_im] <;>
    ring

/-- The pair `(torusBlockRep, torusFeatureMap)` is a group-structured representation of the
2-torus `Circle × Circle`. -/
theorem torusFeatureMap_isGroupStructured :
    IsGroupStructured id torusFeatureMap torusBlockRep.toMonoidHom :=
  fun g w ↦ torusFeatureMap_equivariant g w

private lemma circle_exp_re (t : ℝ) : (Circle.exp t : ℂ).re = Real.cos t := by
  rw [Circle.coe_exp, Complex.exp_mul_I]
  simp [Complex.add_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

private lemma circle_exp_im (t : ℝ) : (Circle.exp t : ℂ).im = Real.sin t := by
  rw [Circle.coe_exp, Complex.exp_mul_I]
  simp [Complex.add_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re]

private lemma two_pi_mul_div_add (θ w : ℝ) :
    2 * Real.pi * (θ / (2 * Real.pi) + w) = θ + 2 * Real.pi * w := by
  field_simp

private lemma torusFeatureMap_exp_two_pi (w₁ w₂ : ℝ) :
    torusFeatureMap (Circle.exp (2 * Real.pi * w₁), Circle.exp (2 * Real.pi * w₂)) =
      !₂[Real.cos (2 * Real.pi * w₁), Real.sin (2 * Real.pi * w₁),
         Real.cos (2 * Real.pi * w₂), Real.sin (2 * Real.pi * w₂)] := by
  ext i
  fin_cases i
  · exact circle_exp_re (2 * Real.pi * w₁)
  · exact circle_exp_im (2 * Real.pi * w₁)
  · exact circle_exp_re (2 * Real.pi * w₂)
  · exact circle_exp_im (2 * Real.pi * w₂)

/-- Angular coordinate equivariance on the 2-torus: translating normalized torus coordinates
`(w₁, w₂)` by `(θ₁ / (2π), θ₂ / (2π))` corresponds to applying the block-diagonal rotation
`torusBlockRep (Circle.exp θ₁, Circle.exp θ₂)` to `torusFeatureMap`. -/
theorem torusFeatureMap_angle_equivariant (θ₁ θ₂ w₁ w₂ : ℝ) :
    torusFeatureMap
      (Circle.exp (2 * Real.pi * (θ₁ / (2 * Real.pi) + w₁)),
       Circle.exp (2 * Real.pi * (θ₂ / (2 * Real.pi) + w₂))) =
      (torusBlockRep (Circle.exp θ₁, Circle.exp θ₂) :
        EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
        (torusFeatureMap
          (Circle.exp (2 * Real.pi * w₁), Circle.exp (2 * Real.pi * w₂))) := by
  rw [two_pi_mul_div_add, two_pi_mul_div_add, Circle.exp_add, Circle.exp_add]
  exact torusFeatureMap_equivariant (Circle.exp θ₁, Circle.exp θ₂)
    (Circle.exp (2 * Real.pi * w₁), Circle.exp (2 * Real.pi * w₂))

/-- Explicit trigonometric coordinate formula for the 2D toroidal block-diagonal representation on
`(cos(2π w₁), sin(2π w₁), cos(2π w₂), sin(2π w₂))ᵀ`. -/
theorem torusBlockRep_angle_formula (θ₁ θ₂ w₁ w₂ : ℝ) :
    (torusBlockRep (Circle.exp θ₁, Circle.exp θ₂) :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      !₂[Real.cos (2 * Real.pi * w₁), Real.sin (2 * Real.pi * w₁),
         Real.cos (2 * Real.pi * w₂), Real.sin (2 * Real.pi * w₂)] =
      !₂[Real.cos (2 * Real.pi * (θ₁ / (2 * Real.pi) + w₁)),
         Real.sin (2 * Real.pi * (θ₁ / (2 * Real.pi) + w₁)),
         Real.cos (2 * Real.pi * (θ₂ / (2 * Real.pi) + w₂)),
         Real.sin (2 * Real.pi * (θ₂ / (2 * Real.pi) + w₂))] := by
  rw [← torusFeatureMap_exp_two_pi w₁ w₂,
    ← torusFeatureMap_exp_two_pi (θ₁ / (2 * Real.pi) + w₁) (θ₂ / (2 * Real.pi) + w₂)]
  exact (torusFeatureMap_angle_equivariant θ₁ θ₂ w₁ w₂).symm

end TorusRepresentation

end Papers.arxiv_2207_12067
