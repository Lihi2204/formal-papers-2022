module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Aristov, "The structure of the
   linearizer of a connected complex Lie group", arXiv:2203.04145 (v4),
   https://arxiv.org/abs/2203.04145, DOI: https://doi.org/10.1134/S0037446623020039. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.ComplexGroup.StructurePillars
public import TauCeti.Geometry.Manifold.PullbackGroupoid

import Mathlib.Data.ZMod.Basic

/-!
# Auxiliary Results on the Complex Linearizer (`arXiv:2203.04145v4`)

This module formalizes the auxiliary theorems, lemmas, and propositions in Oleg Aristov,
"The structure of the linearizer of a connected complex Lie group" (`arXiv:2203.04145v4`,
*Siberian Math. J.* 64:2 (2023), 287--290; `main.tex`):

1. **Lemma 5 (`main.tex` lines 120--132) and Disconnected Counterexample
   Witnesses**:
   * Sharp repair `complexLinearizer_quotient_eq_map` for any finite-dimensional complex analytic
     Lie group `G` and any normal closed complex Lie subgroup `H ≤ complexLinearizer E G`, plus the
     automatic connected specialization `complexLinearizer_quotient_eq_map_of_preconnected` (needing
     no explicit normality hypothesis because `complexLinearizer E G ≤ Subgroup.center G`) and the
     biholomorphic equivalence `complexLieEquivLinearizerQuotient`.
   * Standard-Lean-axioms counterexample `TorusSwapGroup = (ℂ / ℤ[i])² ⋊ (ℤ / 2ℤ)` proving
     `exists_closedComplexLieSubgroup_le_linearizer_not_normal` (together with non-vacuity theorem
     `torusSwapFirstFactor_nonvacuity`): in a disconnected complex Lie group, a closed complex Lie
     subgroup of `complexLinearizer E G` need not be normal in `G`.
   * Standard-Lean-axioms counterexample `exists_complexLieGroup_not_linear_quotient_linearizer`:
     for a disconnected complex Lie group, `G ⧸ complexLinearizer E G` need not be complex-linear.
2. **Theorem 3 (`main.tex` lines 85--88)** and **Theorem 4 (
   `main.tex` lines 96--115)**:
   * `theorem3_isComplexLinear_iff_solvableRadical`: a connected complex Lie group is complex-linear
     iff its solvable radical is complex-linear.
   * `theorem4_complexLinearizer_solvableRadical_eq` and
     `theorem4_complexLieEquiv_linearizer_solvableRadical`: for any connected complex Lie group `G`
     with solvable radical `R`, `Lin_ℂ(R) = Lin_ℂ(G)`.
3. **Proposition 6 (`main.tex` lines 134--148)**:
   * `complexLinearizer_eq_bot_of_discrete`, `prop6_connectedSpace_complexLinearizer`, and
     `prop6_isConnected_complexLinearizer`: if `G` is connected, `Lin_ℂ(G)` is connected.

## Main declarations

* `Papers.arxiv_2203_04145.complexLinearizer_quotient_eq_map`,
  `Papers.arxiv_2203_04145.complexLinearizer_quotient_eq_map_of_preconnected`,
  `Papers.arxiv_2203_04145.complexLieEquivLinearizerQuotient`.
* `Papers.arxiv_2203_04145.TorusSwapGroup`,
  `Papers.arxiv_2203_04145.torusSwapFirstFactor`,
  `Papers.arxiv_2203_04145.torusSwapFirstFactor_nonvacuity`,
  `Papers.arxiv_2203_04145.not_normal_torusSwapFirstFactor`,
  `Papers.arxiv_2203_04145.exists_closedComplexLieSubgroup_le_linearizer_not_normal`,
  `Papers.arxiv_2203_04145.exists_complexLieGroup_not_linear_quotient_linearizer`.
* `Papers.arxiv_2203_04145.theorem3_isComplexLinear_iff_solvableRadical`,
  `Papers.arxiv_2203_04145.theorem4_complexLinearizer_solvableRadical_eq`,
  `Papers.arxiv_2203_04145.theorem4_complexLieEquiv_linearizer_solvableRadical`.
* `Papers.arxiv_2203_04145.complexLinearizer_eq_bot_of_discrete`,
  `Papers.arxiv_2203_04145.prop6_connectedSpace_complexLinearizer`,
  `Papers.arxiv_2203_04145.prop6_isConnected_complexLinearizer`.

## Source correspondence

* `main.tex`, lines 85--88 (Theorem 3,
  `arXiv:2203.04145v4`): `Papers.arxiv_2203_04145.theorem3_isComplexLinear_iff_solvableRadical`.
* `main.tex`, lines 96--115 (Theorem 4,
  `arXiv:2203.04145v4`): `Papers.arxiv_2203_04145.theorem4_complexLinearizer_solvableRadical_eq`,
  `Papers.arxiv_2203_04145.theorem4_complexLieEquiv_linearizer_solvableRadical`.
* `main.tex`, lines 120--132 (Lemma 5,
  `arXiv:2203.04145v4`): `Papers.arxiv_2203_04145.complexLinearizer_quotient_eq_map`,
  `Papers.arxiv_2203_04145.complexLinearizer_quotient_eq_map_of_preconnected`,
  `Papers.arxiv_2203_04145.complexLieEquivLinearizerQuotient`,
  `Papers.arxiv_2203_04145.exists_closedComplexLieSubgroup_le_linearizer_not_normal`,
  `Papers.arxiv_2203_04145.exists_complexLieGroup_not_linear_quotient_linearizer`.
* `main.tex`, lines 134--148 (Proposition 6,
  `arXiv:2203.04145v4`): `Papers.arxiv_2203_04145.complexLinearizer_eq_bot_of_discrete`,
  `Papers.arxiv_2203_04145.prop6_connectedSpace_complexLinearizer`,
  `Papers.arxiv_2203_04145.prop6_isConnected_complexLinearizer`.

## Formalization notes

In Lemma 5 (`main.tex` lines 120--123), `G` is stated to be a complex Lie group
and `H` a closed subgroup of `Lin_ℂ(G)`, without assuming connectedness of `G` or normality of
`H` in `G`. When `G` is connected, `Lin_ℂ(G) ≤ Z(G)` makes normality automatic; for disconnected
`G`, `TorusSwapGroup = (ℂ / ℤ[i])² ⋊ (ℤ / 2ℤ)` exhibits a nontrivial closed complex Lie subgroup
`H ≤ Lin_ℂ(G)` that is not normal in `G`
(`exists_closedComplexLieSubgroup_le_linearizer_not_normal`).
In addition, the intermediate remark at `main.tex` lines 111 and 125 that `G / Lin_ℂ(G)` is
always complex-linear requires connectedness (or component finiteness), as witnessed on
`InfiniteElemTwoGroup` (`exists_complexLieGroup_not_linear_quotient_linearizer`), whereas Lemma 5
itself holds for every normal closed complex Lie subgroup `H ≤ Lin_ℂ(G)` by direct representation
descent. See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2203_04145

open Filter Function LieGroup Manifold PaperLib.ComplexLieGroup Set Topology
open scoped ContDiff LieGroup Manifold Pointwise Topology

noncomputable section

/-! ### 1. Lemma 5: Linearizer of a quotient complex Lie group -/

section Lemma5

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]

/-- **Lemma 5** (`main.tex` lines 120--132, sharp general form): for any
finite-dimensional complex analytic Lie group `G` and any normal closed complex Lie subgroup
`H ◁ G` satisfying `H ≤ complexLinearizer E G`, the complex linearizer of `G ⧸ H` equals the image
of `complexLinearizer E G` under `QuotientGroup.mk' H`. -/
theorem complexLinearizer_quotient_eq_map {H : Subgroup G} [H.Normal]
    (hH : IsComplexLieSubgroup E H) (hH_le : H ≤ complexLinearizer E G) :
    let _ := hH.quotientChartedSpace
    complexLinearizer (E ⧸ hH.modelSubmodule) (G ⧸ H) =
      (complexLinearizer E G).map (QuotientGroup.mk' H) := by
  let _ := hH.quotientChartedSpace
  let _ := hH.quotientLieGroup
  dsimp only
  refine le_antisymm ?_
    (map_complexLinearizer_le (QuotientGroup.mk' H) hH.mdifferentiable_quotientMk)
  intro q hq
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H q
  refine Subgroup.mem_map_of_mem _ (mem_complexLinearizer_iff.mpr fun n ρ hρ ↦ ?_)
  have hker : H ≤ ρ.ker := fun h hh ↦
    MonoidHom.mem_ker.mpr (mem_complexLinearizer_iff.mp (hH_le hh) n ρ hρ)
  let ρbar := QuotientGroup.lift H ρ hker
  have hρbar : MDifferentiable 𝓘(ℂ, E ⧸ hH.modelSubmodule)
      𝓘(ℂ, (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
      (fun y ↦ (ρbar y : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))) :=
    hH.mdifferentiable_quotient_iff.mpr hρ
  simpa [ρbar] using mem_complexLinearizer_iff.mp hq n ρbar hρbar

/-- **Lemma 5 on preconnected groups** (`main.tex` lines 120--132): when `G` is
preconnected, every closed complex Lie subgroup `H ≤ complexLinearizer E G` is automatically
central (`H.Normal`) and satisfies `Lin_ℂ(G ⧸ H) = (Lin_ℂ(G)).map (QuotientGroup.mk' H)`. -/
theorem complexLinearizer_quotient_eq_map_of_preconnected [PreconnectedSpace G]
    {H : Subgroup G} (hH : IsComplexLieSubgroup E H) (hH_le : H ≤ complexLinearizer E G) :
    let _ : H.Normal := Subgroup.normal_of_le_center (hH_le.trans complexLinearizer_le_center)
    let _ := hH.quotientChartedSpace
    complexLinearizer (E ⧸ hH.modelSubmodule) (G ⧸ H) =
      (complexLinearizer E G).map (QuotientGroup.mk' H) := by
  let _ : H.Normal := Subgroup.normal_of_le_center (hH_le.trans complexLinearizer_le_center)
  exact complexLinearizer_quotient_eq_map hH hH_le

/-- Biholomorphic isomorphism form of **Lemma 5**: for any normal closed complex
Lie subgroup `H ◁ G` with `H ≤ complexLinearizer E G`, `(complexLinearizer E G) ⧸ (H.subgroupOf
(complexLinearizer E G))` is biholomorphically isomorphic to `complexLinearizer _ (G ⧸ H)`. -/
def complexLieEquivLinearizerQuotient {H : Subgroup G} [H.Normal]
    (hH : IsComplexLieSubgroup E H) (hH_le : H ≤ complexLinearizer E G) :
    let hL := isComplexLieSubgroup_complexLinearizer (E := E) (G := G)
    let _ := hL.chartedSpace
    let _ := hL.lieGroup
    let hHL : IsComplexLieSubgroup hL.modelSubmodule (H.subgroupOf (complexLinearizer E G)) :=
      hH.comap (complexLinearizer E G).subtype hL.mdifferentiable_subtypeVal
    let _ := hHL.quotientChartedSpace
    let _ := hH.quotientChartedSpace
    let _ := hH.quotientLieGroup
    let hLQ := isComplexLieSubgroup_complexLinearizer
      (E := E ⧸ hH.modelSubmodule) (G := G ⧸ H)
    let _ := hLQ.chartedSpace
    ComplexLieEquiv (hL.modelSubmodule ⧸ hHL.modelSubmodule)
      (complexLinearizer E G ⧸ H.subgroupOf (complexLinearizer E G))
      hLQ.modelSubmodule (complexLinearizer (E ⧸ hH.modelSubmodule) (G ⧸ H)) := by
  let hL := isComplexLieSubgroup_complexLinearizer (E := E) (G := G)
  let _ := hL.chartedSpace
  let _ := hL.lieGroup
  let K : Subgroup (complexLinearizer E G) := H.subgroupOf (complexLinearizer E G)
  let hHL : IsComplexLieSubgroup hL.modelSubmodule K :=
    hH.comap (complexLinearizer E G).subtype hL.mdifferentiable_subtypeVal
  let _ := hHL.quotientChartedSpace
  dsimp only
  have hK_map : K.map (complexLinearizer E G).subtype = H := by
    ext x
    simp only [K, Subgroup.mem_map, Subgroup.mem_subgroupOf, Subtype.exists]
    exact ⟨fun ⟨_, _, hxH, h⟩ ↦ h ▸ hxH, fun hxH ↦ ⟨x, hH_le hxH, hxH, rfl⟩⟩
  have _ : (K.map (complexLinearizer E G).subtype).Normal := hK_map.symm ▸ inferInstance
  let hK' := hL.of_subgroup_map_subtype hHL
  let _ := hK'.quotientChartedSpace
  let _ := hK'.quotientLieGroup
  let _ := hH.quotientChartedSpace
  let _ := hH.quotientLieGroup
  have hIm_eq : (complexLinearizer E G).map
      (QuotientGroup.mk' (K.map (complexLinearizer E G).subtype)) =
      complexLinearizer (E ⧸ hK'.modelSubmodule) (G ⧸ K.map (complexLinearizer E G).subtype) :=
    (complexLinearizer_quotient_eq_map hK' (hK_map.symm ▸ hH_le)).symm
  have hIm : IsComplexLieSubgroup (E ⧸ hK'.modelSubmodule)
      ((complexLinearizer E G).map (QuotientGroup.mk' (K.map (complexLinearizer E G).subtype))) :=
    hIm_eq.symm ▸ isComplexLieSubgroup_complexLinearizer
  let e1 := complexLieEquivQuotientMapOfIsComplexLieSubgroup hL hHL hIm
  let eQ := complexLieEquivQuotientOfEq hK' hH hK_map
  let hLQ_K' := isComplexLieSubgroup_complexLinearizer
    (E := E ⧸ hK'.modelSubmodule) (G := G ⧸ K.map (complexLinearizer E G).subtype)
  let hLQ := isComplexLieSubgroup_complexLinearizer (E := E ⧸ hH.modelSubmodule) (G := G ⧸ H)
  let _ := hIm.chartedSpace
  let _ := hLQ_K'.chartedSpace
  let _ := hLQ.chartedSpace
  let eSub : ComplexLieEquiv hIm.modelSubmodule
      ((complexLinearizer E G).map (QuotientGroup.mk' (K.map (complexLinearizer E G).subtype)))
      hLQ_K'.modelSubmodule
      (complexLinearizer (E ⧸ hK'.modelSubmodule) (G ⧸ K.map (complexLinearizer E G).subtype)) :=
    { toMulEquiv := MulEquiv.subgroupCongr hIm_eq
      mdifferentiable_toFun := hLQ_K'.mdifferentiable_into_iff.mpr hIm.mdifferentiable_subtypeVal
      mdifferentiable_invFun := hIm.mdifferentiable_into_iff.mpr hLQ_K'.mdifferentiable_subtypeVal }
  exact (e1.trans eSub).trans eQ.complexLinearizerCongr

end Lemma5

/-! ### 2. Standard-axiom counterexamples for disconnected `G` in Lemma 5 -/

section DisconnectedCounterexamples

/-- Discrete `0`-dimensional complex Lie group carrier `ZMod 2` written multiplicatively. -/
abbrev ParityTwoGroup : Type := Multiplicative (ZMod 2)

/-- Discrete topology on `ParityTwoGroup`. -/
local instance instTopologicalSpaceParityTwoGroup : TopologicalSpace ParityTwoGroup := ⊥

/-- `ParityTwoGroup` carries the discrete topology. -/
local instance instDiscreteTopologyParityTwoGroup : DiscreteTopology ParityTwoGroup := ⟨rfl⟩

/-- Canonical `0`-dimensional `ChartedSpace (Fin 0 → ℂ)` on `ParityTwoGroup`. -/
local instance instChartedSpaceParityTwoGroup : ChartedSpace (Fin 0 → ℂ) ParityTwoGroup :=
  let c : ParityTwoGroup → OpenPartialHomeomorph ParityTwoGroup (Fin 0 → ℂ) := fun x ↦
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ x
      source := {x}
      target := Set.univ
      map_source' := fun _ _ ↦ Set.mem_univ 0
      map_target' := fun _ _ ↦ Set.mem_singleton x
      left_inv' := fun _ hy ↦ (Set.mem_singleton_iff.mp hy).symm
      right_inv' := fun v _ ↦ Subsingleton.elim 0 v
      open_source := isOpen_discrete {x}
      open_target := isOpen_univ
      continuousOn_toFun := continuous_const.continuousOn
      continuousOn_invFun := continuous_const.continuousOn }
  { atlas := Set.range c
    chartAt := c
    mem_chart_source := fun x ↦ Set.mem_singleton x
    chart_mem_atlas := fun x ↦ ⟨x, rfl⟩ }

private lemma contDiffWithinAt_zero_model {E₀ F : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [Subsingleton E₀]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (g : E₀ → F) (s : Set E₀) (a : E₀) :
    ContDiffWithinAt ℂ ω g s a := by
  have hg : g = fun _ ↦ g 0 := funext fun v ↦ congrArg g (Subsingleton.elim v 0)
  rw [hg]
  exact contDiff_const.contDiffWithinAt

/-- `ParityTwoGroup` is a `0`-dimensional complex analytic manifold. -/
local instance instIsManifoldParityTwoGroup : IsManifold 𝓘(ℂ, Fin 0 → ℂ) ω ParityTwoGroup :=
  isManifold_of_contDiffOn 𝓘(ℂ, Fin 0 → ℂ) ω ParityTwoGroup fun _ _ _ _ v _ ↦
    contDiffWithinAt_zero_model _ _ v

/-- `ParityTwoGroup` is a `0`-dimensional complex analytic Lie group. -/
local instance instLieGroupParityTwoGroup : LieGroup 𝓘(ℂ, Fin 0 → ℂ) ω ParityTwoGroup where
  contMDiff_mul := fun _ ↦ contMDiffAt_iff.mpr
    ⟨continuous_of_discreteTopology.continuousAt, contDiffWithinAt_zero_model _ _ _⟩
  contMDiff_inv := fun _ ↦ contMDiffAt_iff.mpr
    ⟨continuous_of_discreteTopology.continuousAt, contDiffWithinAt_zero_model _ _ _⟩

/-- Coordinate-swap action of `ZMod 2` on `GaussianComplexTorus × GaussianComplexTorus`. -/
def swapAct (b : ZMod 2) (p : GaussianComplexTorus × GaussianComplexTorus) :
    GaussianComplexTorus × GaussianComplexTorus :=
  if b = 0 then p else (p.2, p.1)

private lemma swapAct_zero (p : GaussianComplexTorus × GaussianComplexTorus) :
    swapAct 0 p = p := rfl

private lemma swapAct_one (p : GaussianComplexTorus × GaussianComplexTorus) :
    swapAct 1 p = (p.2, p.1) := by
  change (if (1 : ZMod 2) = 0 then p else (p.2, p.1)) = (p.2, p.1)
  rw [ite_eq_right_iff]; intro h; exact absurd h (by decide)

private lemma zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma swapAct_add (b₁ b₂ : ZMod 2) (p : GaussianComplexTorus × GaussianComplexTorus) :
    swapAct (b₁ + b₂) p = swapAct b₁ (swapAct b₂ p) := by
  rcases zmod2_cases b₁ with rfl | rfl <;> rcases zmod2_cases b₂ with rfl | rfl
  · rfl
  · simp [swapAct_zero, swapAct_one]
  · simp [swapAct_zero, swapAct_one]
  · rw [show (1 : ZMod 2) + 1 = 0 from rfl, swapAct_zero, swapAct_one, swapAct_one]

private lemma swapAct_mul (b : ZMod 2) (p q : GaussianComplexTorus × GaussianComplexTorus) :
    swapAct b (p * q) = swapAct b p * swapAct b q := by
  rcases zmod2_cases b with rfl | rfl <;> simp [swapAct_zero, swapAct_one]

private lemma swapAct_one_torus (b : ZMod 2) :
    swapAct b (1 : GaussianComplexTorus × GaussianComplexTorus) = 1 := by
  rcases zmod2_cases b with rfl | rfl <;> rfl

/-- The disconnected `2`-dimensional complex analytic Lie group `(ℂ / ℤ[i])² ⋊ (ℤ / 2ℤ)`, where
the nontrivial element of `ℤ / 2ℤ` swaps the two `GaussianComplexTorus` factors. -/
@[ext]
structure TorusSwapGroup where
  /-- Underlying compact complex `2`-torus component. -/
  torus : GaussianComplexTorus × GaussianComplexTorus
  /-- Parity component in `ℤ / 2ℤ` acting by coordinate swap. -/
  parity : ZMod 2

/-- Bijection between `TorusSwapGroup` and `(GaussianComplexTorus × GaussianComplexTorus) ×
ParityTwoGroup`. -/
def torusSwapEquivProd :
    TorusSwapGroup ≃ (GaussianComplexTorus × GaussianComplexTorus) × ParityTwoGroup where
  toFun g := (g.torus, Multiplicative.ofAdd g.parity)
  invFun p := ⟨p.1, Multiplicative.toAdd p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Product topology on `TorusSwapGroup`. -/
instance instTopologicalSpaceTorusSwapGroup : TopologicalSpace TorusSwapGroup :=
  TopologicalSpace.induced torusSwapEquivProd inferInstance

/-- Homeomorphism between `TorusSwapGroup` and `(GaussianComplexTorus × GaussianComplexTorus) ×
ParityTwoGroup`. -/
def torusSwapHomeomorphProd :
    TorusSwapGroup ≃ₜ (GaussianComplexTorus × GaussianComplexTorus) × ParityTwoGroup :=
  torusSwapEquivProd.toHomeomorphOfIsInducing ⟨rfl⟩

private lemma torusSwapHomeomorphProd_symm_apply
    (p : (GaussianComplexTorus × GaussianComplexTorus) × ParityTwoGroup) :
    torusSwapHomeomorphProd.symm p = ⟨p.1, Multiplicative.toAdd p.2⟩ := rfl

/-- Model normed `ℂ`-space `(ℂ × ℂ) × (Fin 0 → ℂ)` for `TorusSwapGroup`. -/
abbrev TorusSwapModel : Type := (ℂ × ℂ) × (Fin 0 → ℂ)

/-- Canonical `ChartedSpace TorusSwapModel TorusSwapGroup`. -/
instance instChartedSpaceTorusSwapGroup : ChartedSpace TorusSwapModel TorusSwapGroup :=
  torusSwapHomeomorphProd.pullbackChartedSpace (H := TorusSwapModel)

/-- `TorusSwapGroup` is a complex analytic (`C^ω`) manifold. -/
instance instIsManifoldTorusSwapGroup : IsManifold 𝓘(ℂ, TorusSwapModel) ω TorusSwapGroup :=
  torusSwapHomeomorphProd.pullback_isManifold 𝓘(ℂ, TorusSwapModel) ω

/-- Semidirect multiplication on `TorusSwapGroup`. -/
instance instMulTorusSwapGroup : Mul TorusSwapGroup where
  mul g h := ⟨g.torus * swapAct g.parity h.torus, g.parity + h.parity⟩

/-- Identity element of `TorusSwapGroup`. -/
instance instOneTorusSwapGroup : One TorusSwapGroup where
  one := ⟨1, 0⟩

/-- Semidirect inverse on `TorusSwapGroup`. -/
instance instInvTorusSwapGroup : Inv TorusSwapGroup where
  inv g := ⟨swapAct (-g.parity) g.torus⁻¹, -g.parity⟩

private lemma torusSwapGroup_mul_torus (g h : TorusSwapGroup) :
    (g * h).torus = g.torus * swapAct g.parity h.torus := rfl

private lemma torusSwapGroup_mul_parity (g h : TorusSwapGroup) :
    (g * h).parity = g.parity + h.parity := rfl

private lemma torusSwapGroup_one_torus : (1 : TorusSwapGroup).torus = 1 := rfl

private lemma torusSwapGroup_one_parity : (1 : TorusSwapGroup).parity = 0 := rfl

private lemma torusSwapGroup_inv_torus (g : TorusSwapGroup) :
    g⁻¹.torus = swapAct (-g.parity) g.torus⁻¹ := rfl

private lemma torusSwapGroup_inv_parity (g : TorusSwapGroup) :
    g⁻¹.parity = -g.parity := rfl

/-- Semidirect group structure on `TorusSwapGroup`. -/
instance instGroupTorusSwapGroup : Group TorusSwapGroup where
  mul_assoc a b c := by
    ext1
    · rw [torusSwapGroup_mul_torus, torusSwapGroup_mul_torus, torusSwapGroup_mul_parity,
        torusSwapGroup_mul_torus, torusSwapGroup_mul_torus, swapAct_add, swapAct_mul, mul_assoc]
    · exact add_assoc a.parity b.parity c.parity
  one_mul a := by
    ext1
    · rw [torusSwapGroup_mul_torus, torusSwapGroup_one_torus, torusSwapGroup_one_parity,
        swapAct_zero, one_mul]
    · exact zero_add a.parity
  mul_one a := by
    ext1
    · rw [torusSwapGroup_mul_torus, torusSwapGroup_one_torus, swapAct_one_torus, mul_one]
    · exact add_zero a.parity
  inv_mul_cancel a := by
    ext1
    · rw [torusSwapGroup_mul_torus, torusSwapGroup_inv_torus, torusSwapGroup_inv_parity,
        torusSwapGroup_one_torus, ← swapAct_mul, inv_mul_cancel, swapAct_one_torus]
    · exact neg_add_cancel a.parity

private lemma mdifferentiable_swapAct (b : ZMod 2) :
    MDifferentiable 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) (swapAct b) := by
  rcases zmod2_cases b with rfl | rfl
  · exact mdifferentiable_id
  · change MDifferentiable _ _ (fun p : GaussianComplexTorus × GaussianComplexTorus ↦ (p.2, p.1))
    exact mdifferentiable_prodMk_prodModel mdifferentiable_snd_prodModel
      mdifferentiable_fst_prodModel

private lemma contMDiff_toProd :
    ContMDiff 𝓘(ℂ, TorusSwapModel) 𝓘(ℂ, TorusSwapModel) ω torusSwapHomeomorphProd := by
  rw [← torusSwapHomeomorphProd.coe_pullbackDiffeomorph 𝓘(ℂ, TorusSwapModel) ω]
  exact (torusSwapHomeomorphProd.pullbackDiffeomorph 𝓘(ℂ, TorusSwapModel) ω).contMDiff

private lemma contMDiff_ofProd :
    ContMDiff 𝓘(ℂ, TorusSwapModel) 𝓘(ℂ, TorusSwapModel) ω torusSwapHomeomorphProd.symm := by
  rw [← torusSwapHomeomorphProd.coe_pullbackDiffeomorph_symm 𝓘(ℂ, TorusSwapModel) ω]
  exact (torusSwapHomeomorphProd.pullbackDiffeomorph 𝓘(ℂ, TorusSwapModel) ω).symm.contMDiff

/-- `TorusSwapGroup` is a `2`-dimensional complex analytic Lie group. -/
instance instLieGroupTorusSwapGroup : LieGroup 𝓘(ℂ, TorusSwapModel) ω TorusSwapGroup where
  contMDiff_mul := by
    rintro ⟨g₀, h₀⟩
    let U : Set (TorusSwapGroup × TorusSwapGroup) :=
      {q | q.1.parity = g₀.parity ∧ q.2.parity = h₀.parity}
    have hcont_par : Continuous (fun g : TorusSwapGroup ↦ Multiplicative.ofAdd g.parity) :=
      continuous_snd.comp torusSwapHomeomorphProd.continuous
    have hU_open : IsOpen U :=
      ((isOpen_discrete {Multiplicative.ofAdd g₀.parity}).preimage
        (hcont_par.comp continuous_fst)).inter
      ((isOpen_discrete {Multiplicative.ofAdd h₀.parity}).preimage
        (hcont_par.comp continuous_snd))
    have hmemU : (g₀, h₀) ∈ U := ⟨rfl, rfl⟩
    let fixedMul : TorusSwapGroup × TorusSwapGroup → TorusSwapGroup := fun q ↦
      torusSwapHomeomorphProd.symm
        ((q.1.torus * swapAct g₀.parity q.2.torus,
          Multiplicative.ofAdd (g₀.parity + h₀.parity)))
    have htorus1 : ContMDiff (𝓘(ℂ, TorusSwapModel).prod 𝓘(ℂ, TorusSwapModel)) 𝓘(ℂ, ℂ × ℂ) ω
        (fun q : TorusSwapGroup × TorusSwapGroup ↦ q.1.torus) :=
      contMDiff_fst_prodModel.comp (contMDiff_toProd.comp contMDiff_fst)
    have htorus2 : ContMDiff (𝓘(ℂ, TorusSwapModel).prod 𝓘(ℂ, TorusSwapModel)) 𝓘(ℂ, ℂ × ℂ) ω
        (fun q : TorusSwapGroup × TorusSwapGroup ↦ swapAct g₀.parity q.2.torus) :=
      ((mdifferentiable_swapAct g₀.parity).contMDiff (n := ω)).comp
        (contMDiff_fst_prodModel.comp (contMDiff_toProd.comp contMDiff_snd))
    have hfixed : ContMDiff (𝓘(ℂ, TorusSwapModel).prod 𝓘(ℂ, TorusSwapModel))
        𝓘(ℂ, TorusSwapModel) ω fixedMul :=
      contMDiff_ofProd.comp (contMDiff_prodMk_prodModel (htorus1.mul htorus2) contMDiff_const)
    refine (hfixed (g₀, h₀)).congr_of_eventuallyEq ?_
    filter_upwards [hU_open.mem_nhds hmemU] with q ⟨hq1, hq2⟩
    ext1
    · dsimp only [fixedMul]
      rw [torusSwapHomeomorphProd_symm_apply, torusSwapGroup_mul_torus, hq1]
    · dsimp only [fixedMul]
      rw [torusSwapHomeomorphProd_symm_apply, torusSwapGroup_mul_parity, hq1, hq2, toAdd_ofAdd]
  contMDiff_inv := by
    intro g₀
    let U : Set TorusSwapGroup := {q | q.parity = g₀.parity}
    have hcont_par : Continuous (fun g : TorusSwapGroup ↦ Multiplicative.ofAdd g.parity) :=
      continuous_snd.comp torusSwapHomeomorphProd.continuous
    have hU_open : IsOpen U :=
      (isOpen_discrete {Multiplicative.ofAdd g₀.parity}).preimage hcont_par
    let fixedInv : TorusSwapGroup → TorusSwapGroup := fun q ↦
      torusSwapHomeomorphProd.symm
        (swapAct (-g₀.parity) q.torus⁻¹, Multiplicative.ofAdd (-g₀.parity))
    have htorus : ContMDiff 𝓘(ℂ, TorusSwapModel) 𝓘(ℂ, ℂ × ℂ) ω
        (fun q : TorusSwapGroup ↦ swapAct (-g₀.parity) q.torus⁻¹) :=
      ((mdifferentiable_swapAct (-g₀.parity)).contMDiff (n := ω)).comp
        ((_root_.contMDiff_inv 𝓘(ℂ, ℂ × ℂ) ω).comp (contMDiff_fst_prodModel.comp contMDiff_toProd))
    have hfixed : ContMDiff 𝓘(ℂ, TorusSwapModel) 𝓘(ℂ, TorusSwapModel) ω fixedInv :=
      contMDiff_ofProd.comp (contMDiff_prodMk_prodModel htorus contMDiff_const)
    refine (hfixed g₀).congr_of_eventuallyEq ?_
    filter_upwards [hU_open.mem_nhds rfl] with q hq
    have hq_par : q.parity = g₀.parity := hq
    ext1
    · dsimp only [fixedInv]
      rw [torusSwapHomeomorphProd_symm_apply, torusSwapGroup_inv_torus, hq_par]
    · dsimp only [fixedInv]
      rw [torusSwapHomeomorphProd_symm_apply, torusSwapGroup_inv_parity, hq_par, toAdd_ofAdd]

/-- Holomorphic inclusion of the first `GaussianComplexTorus` factor into `TorusSwapGroup`. -/
def torusSwapFirstHom : GaussianComplexTorus →* TorusSwapGroup where
  toFun t := ⟨(t, 1), 0⟩
  map_one' := rfl
  map_mul' s t := by
    ext1
    · rw [torusSwapGroup_mul_torus, swapAct_zero, Prod.mk_mul_mk, mul_one]
    · exact (zero_add 0).symm

private lemma mdifferentiable_torusSwapFirstHom :
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, TorusSwapModel) torusSwapFirstHom := by
  have heq : (torusSwapFirstHom : GaussianComplexTorus → TorusSwapGroup) =
      fun t ↦ torusSwapHomeomorphProd.symm ((t, 1), 1) := rfl
  rw [heq]
  exact (contMDiff_ofProd.mdifferentiable (by simp)).comp
    (mdifferentiable_prodMk_prodModel
      (mdifferentiable_prodMk_prodModel mdifferentiable_id mdifferentiable_const)
      mdifferentiable_const)

/-- Holomorphic projection from `TorusSwapGroup` onto `(GaussianComplexTorus × ParityTwoGroup)` is
replaced for the first-factor kernel cut-out by the second-coordinate + parity map: `g ∈ H` iff
`g.torus.2 = 1 ∧ g.parity = 0`. -/
def torusSwapFirstFactor : Subgroup TorusSwapGroup :=
  torusSwapFirstHom.range

private lemma mem_torusSwapFirstFactor_iff {g : TorusSwapGroup} :
    g ∈ torusSwapFirstFactor ↔ g.torus.2 = 1 ∧ g.parity = 0 := by
  simp only [torusSwapFirstFactor, MonoidHom.mem_range, torusSwapFirstHom, MonoidHom.coe_mk,
    OneHom.coe_mk]
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨h2, hp⟩; refine ⟨g.torus.1, ?_⟩; ext1
    · exact Prod.ext rfl h2.symm
    · exact hp.symm

/-- `torusSwapFirstFactor` is contained in `complexLinearizer TorusSwapModel TorusSwapGroup`. -/
theorem torusSwapFirstFactor_le_complexLinearizer :
    torusSwapFirstFactor ≤ complexLinearizer TorusSwapModel TorusSwapGroup := by
  rintro _ ⟨t, rfl⟩
  have htop : t ∈ complexLinearizer ℂ GaussianComplexTorus := by
    rw [complexLinearizer_eq_top_of_compact_preconnected]; trivial
  exact map_complexLinearizer_le torusSwapFirstHom mdifferentiable_torusSwapFirstHom ⟨t, htop, rfl⟩

/-- `torusSwapFirstFactor` is a closed complex Lie subgroup of `TorusSwapGroup`. -/
theorem isComplexLieSubgroup_torusSwapFirstFactor :
    IsComplexLieSubgroup TorusSwapModel torusSwapFirstFactor := by
  have hcont_snd : Continuous (fun g : TorusSwapGroup ↦ g.torus.2) :=
    continuous_snd.comp (continuous_fst.comp torusSwapHomeomorphProd.continuous)
  have hcont_par : Continuous (fun g : TorusSwapGroup ↦ Multiplicative.ofAdd g.parity) :=
    continuous_snd.comp torusSwapHomeomorphProd.continuous
  have hclosed : IsClosed (torusSwapFirstFactor : Set TorusSwapGroup) := by
    have hset : (torusSwapFirstFactor : Set TorusSwapGroup) =
        {g | g.torus.2 = 1} ∩ {g | Multiplicative.ofAdd g.parity = 1} := by
      ext g; simp [Set.mem_inter_iff, mem_torusSwapFirstFactor_iff]
    rw [hset]
    let _ := t2Space_of_complexLieGroup (E := ℂ) (n := ω) (G := GaussianComplexTorus)
    exact (isClosed_eq hcont_snd continuous_const).inter
      (isClosed_eq hcont_par continuous_const)
  refine isComplexLieSubgroup_iff.mpr ⟨hclosed, fun X hX z ↦ ?_⟩
  let f₂ : TorusSwapGroup → GaussianComplexTorus := fun g ↦ g.torus.2
  have hf₂_holo : MDifferentiable 𝓘(ℂ, TorusSwapModel) 𝓘(ℂ, ℂ) f₂ :=
    mdifferentiable_snd_prodModel.comp
      (mdifferentiable_fst_prodModel.comp (contMDiff_toProd.mdifferentiable (by simp)))
  let H₀ : Subgroup TorusSwapGroup :=
    { carrier := {g | g.parity = 0}
      one_mem' := rfl
      mul_mem' := fun {a b} ha hb ↦ by change a.parity + b.parity = 0; rw [ha, hb, add_zero]
      inv_mem' := fun {a} ha ↦ by change -a.parity = 0; rw [ha, neg_zero] }
  have hH₀_closed : IsClosed (H₀ : Set TorusSwapGroup) :=
    (isClosed_discrete {(1 : ParityTwoGroup)}).preimage hcont_par
  have hH₀_lie : IsComplexLieSubgroup TorusSwapModel H₀ :=
    isComplexLieSubgroup_iff.mpr ⟨hH₀_closed, fun Y _ w ↦ by
      have hcurvY : Continuous (fun u : ℂ ↦
          Multiplicative.ofAdd (complexLieExp (u • Y)).parity) := by
        let v : TorusSwapModel := tangentSpaceCastModel 𝓘(ℂ, TorusSwapModel) 1 Y
        have heq : (fun u : ℂ ↦ complexLieExp (u • Y)) =
            (fun u : TorusSwapModel ↦ complexLieExp
              ((tangentSpaceCastModel 𝓘(ℂ, TorusSwapModel) 1).symm u)) ∘
              (fun u : ℂ ↦ u • v) := by funext u; simp [v, map_smul]
        refine hcont_par.comp ?_
        rw [heq]
        exact mdifferentiable_complexLieExp.continuous.comp
          (continuous_id.smul continuous_const)
      have hc := isPreconnected_univ.constant hcurvY.continuousOn (x := w) trivial (y := 0) trivial
      have hinj := Multiplicative.ofAdd.injective hc
      rwa [zero_smul, complexLieExp_zero, torusSwapGroup_one_parity] at hinj⟩
  let _ := hH₀_lie.chartedSpace
  let _ := hH₀_lie.lieGroup
  let proj₂ : H₀ →* GaussianComplexTorus :=
    { toFun := fun g ↦ g.1.torus.2
      map_one' := rfl
      map_mul' := fun a b ↦ by
        rw [Subgroup.coe_mul, torusSwapGroup_mul_torus, show a.1.parity = 0 from a.2,
          swapAct_zero, Prod.snd_mul] }
  have hproj₂_holo : MDifferentiable 𝓘(ℂ, hH₀_lie.modelSubmodule) 𝓘(ℂ, ℂ) proj₂ :=
    hf₂_holo.comp hH₀_lie.mdifferentiable_subtypeVal
  let K₂ : Subgroup H₀ := proj₂.ker
  have hK₂_lie : IsComplexLieSubgroup hH₀_lie.modelSubmodule K₂ :=
    isComplexLieSubgroup_ker proj₂ hproj₂_holo
  have hmap_eq : K₂.map H₀.subtype = torusSwapFirstFactor := by
    ext g
    simp only [K₂, proj₂, Subgroup.mem_map, MonoidHom.mem_ker, MonoidHom.coe_mk, OneHom.coe_mk,
      Subtype.exists, mem_torusSwapFirstFactor_iff]
    exact ⟨fun ⟨_, hp, h2, h⟩ ↦ h ▸ ⟨h2, hp⟩, fun ⟨h2, hp⟩ ↦ ⟨g, hp, h2, rfl⟩⟩
  exact hmap_eq ▸
    (isComplexLieSubgroup_iff.mp (hH₀_lie.of_subgroup_map_subtype hK₂_lie)).2
      X (hmap_eq.symm ▸ hX) z

/-- Non-vacuity witness for `torusSwapFirstFactor`: it is a nontrivial closed complex Lie subgroup
contained in `complexLinearizer TorusSwapModel TorusSwapGroup`, and `TorusSwapGroup` is
disconnected. -/
theorem torusSwapFirstFactor_nonvacuity :
    Nontrivial torusSwapFirstFactor ∧
      IsComplexLieSubgroup TorusSwapModel torusSwapFirstFactor ∧
      torusSwapFirstFactor ≤ complexLinearizer TorusSwapModel TorusSwapGroup ∧
      ¬ ConnectedSpace TorusSwapGroup := by
  obtain ⟨t, ht⟩ := exists_ne (1 : GaussianComplexTorus)
  have hnt : Nontrivial torusSwapFirstFactor :=
    ⟨⟨torusSwapFirstHom t, t, rfl⟩, 1, fun h ↦ ht <| by
      have h1 := congrArg (fun g : TorusSwapGroup ↦ g.torus.1) (congrArg Subtype.val h)
      rwa [OneMemClass.coe_one, torusSwapGroup_one_torus] at h1⟩
  have hdisc : ¬ ConnectedSpace TorusSwapGroup := fun hconn ↦ by
    have hcont_par : Continuous (fun g : TorusSwapGroup ↦ Multiplicative.ofAdd g.parity) :=
      continuous_snd.comp torusSwapHomeomorphProd.continuous
    have hc := isPreconnected_univ.constant hcont_par.continuousOn
      (x := (⟨1, 1⟩ : TorusSwapGroup)) trivial (y := (1 : TorusSwapGroup)) trivial
    have h10 : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective hc
    exact absurd h10 (by decide)
  exact ⟨hnt, isComplexLieSubgroup_torusSwapFirstFactor,
    torusSwapFirstFactor_le_complexLinearizer, hdisc⟩

/-- `torusSwapFirstFactor` is not a normal subgroup of `TorusSwapGroup`. -/
theorem not_normal_torusSwapFirstFactor : ¬ torusSwapFirstFactor.Normal := by
  intro hnorm
  obtain ⟨t, ht⟩ := exists_ne (1 : GaussianComplexTorus)
  let x : TorusSwapGroup := torusSwapFirstHom t
  have hx : x ∈ torusSwapFirstFactor := ⟨t, rfl⟩
  let s : TorusSwapGroup := ⟨1, 1⟩
  have hconj : s * x * s⁻¹ ∈ torusSwapFirstFactor := hnorm.conj_mem x hx s
  have h2 : (s * x * s⁻¹).torus.2 = t := by
    rw [torusSwapGroup_mul_torus, torusSwapGroup_mul_torus, torusSwapGroup_mul_parity,
      torusSwapGroup_inv_torus]
    dsimp only [s, x, torusSwapFirstHom, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [one_mul, add_zero, show -(1 : ZMod 2) = 1 from rfl, inv_one, swapAct_one_torus,
      swapAct_one_torus, mul_one, swapAct_one]
  exact ht (h2.symm.trans (mem_torusSwapFirstFactor_iff.mp hconj).1)

/-- **Standard-Lean-axioms counterexample to unguarded Lemma 5 (`main.tex` lines 120--123)**: there
exists a finite-dimensional complex analytic Lie group `G` and a nontrivial closed complex Lie
subgroup `H ≤ complexLinearizer E G` such that `H` is not normal in `G`. -/
theorem exists_closedComplexLieSubgroup_le_linearizer_not_normal :
    ∃ (E G : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : FiniteDimensional ℂ E)
      (_ : TopologicalSpace G) (_ : ChartedSpace E G) (_ : Group G) (_ : LieGroup 𝓘(ℂ, E) ω G)
      (H : Subgroup G),
      Nontrivial H ∧ IsComplexLieSubgroup E H ∧ H ≤ complexLinearizer E G ∧ ¬ H.Normal :=
  ⟨TorusSwapModel, TorusSwapGroup, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, torusSwapFirstFactor,
    torusSwapFirstFactor_nonvacuity.1, isComplexLieSubgroup_torusSwapFirstFactor,
    torusSwapFirstFactor_le_complexLinearizer, not_normal_torusSwapFirstFactor⟩

/-- **Standard-Lean-axioms counterexample to disconnected linearizer-quotient linearity (`main.tex`
lines 111, 125)**: there exists a finite-dimensional complex analytic Lie group `G` whose quotient
`G ⧸ complexLinearizer E G` is not complex-linear. -/
theorem exists_complexLieGroup_not_linear_quotient_linearizer :
    ∃ (E G : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : FiniteDimensional ℂ E)
      (_ : TopologicalSpace G) (_ : ChartedSpace E G) (_ : Group G) (_ : LieGroup 𝓘(ℂ, E) ω G),
      let hL := isComplexLieSubgroup_complexLinearizer (E := E) (G := G)
      let _ := hL.quotientChartedSpace
      ¬ IsComplexLinearLieGroup (E ⧸ hL.modelSubmodule) (G ⧸ complexLinearizer E G) :=
  ⟨Fin 0 → ℂ, InfiniteElemTwoGroup, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    not_isComplexLinearLieGroup_quotient_linearizer_infiniteElemTwoGroup⟩

end DisconnectedCounterexamples

/-! ### 3. Theorem 3 and Theorem 4 -/

section RadicalLinearizerTheorems

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G] [ConnectedSpace G]

/-- **Theorem 3** (`main.tex` lines 85--88; Aristov 2019, Theorem 2.1): a
connected finite-dimensional complex analytic Lie group `G` is complex-linear if and only if its
complex solvable radical `complexSolvableRadical E G` is complex-linear. -/
theorem theorem3_isComplexLinear_iff_solvableRadical :
    let hR := (hilgert_neeb_isComplexLieSubgroup_complexSolvableRadical (E := E) (G := G)).choose
    let _ := hR.chartedSpace
    IsComplexLinearLieGroup E G ↔
      IsComplexLinearLieGroup hR.modelSubmodule (complexSolvableRadical E G) := by
  let hR := (hilgert_neeb_isComplexLieSubgroup_complexSolvableRadical (E := E) (G := G)).choose
  exact isComplexLinearLieGroup_iff_solvableRadical hR

/-- **Theorem 4** (`main.tex` lines 96--115): for any connected finite-dimensional
complex analytic Lie group `G` with complex solvable radical `R = complexSolvableRadical E G`, the
complex linearizer of `R` (viewed as a subgroup of `G`) coincides with `complexLinearizer E G`. -/
theorem theorem4_complexLinearizer_solvableRadical_eq :
    let hR := (hilgert_neeb_isComplexLieSubgroup_complexSolvableRadical (E := E) (G := G)).choose
    let _ := hR.chartedSpace
    (complexLinearizer hR.modelSubmodule (complexSolvableRadical E G)).map
        (complexSolvableRadical E G).subtype =
      complexLinearizer E G := by
  let R := complexSolvableRadical E G
  let hR := (hilgert_neeb_isComplexLieSubgroup_complexSolvableRadical (E := E) (G := G)).choose
  let _ := hR.chartedSpace
  let _ := hR.lieGroup
  let _ : ConnectedSpace R := connectedSpace_complexSolvableRadical
  let LR₀ := complexLinearizer hR.modelSubmodule R
  let hLR₀ := isComplexLieSubgroup_complexLinearizer (E := hR.modelSubmodule) (G := R)
  let LR : Subgroup G := LR₀.map R.subtype
  have hle : LR ≤ complexLinearizer E G :=
    map_complexLinearizer_le R.subtype hR.mdifferentiable_subtypeVal
  refine le_antisymm hle ?_
  have hLR_cent : LR ≤ Subgroup.center G := hle.trans complexLinearizer_le_center
  let _ : LR.Normal := Subgroup.normal_of_le_center hLR_cent
  let _ : IsMulCommutative LR :=
    ⟨⟨fun a b ↦ Subtype.ext (by
      rw [Subgroup.coe_mul, Subgroup.coe_mul]
      exact Subgroup.mem_center_iff.mp (hLR_cent b.2) a.1)⟩⟩
  let hLR : IsComplexLieSubgroup E LR := hR.of_subgroup_map_subtype hLR₀
  let _ : LieAlgebra.IsSolvable hLR.complexLieIdeal :=
    isSolvable_complexLieIdeal_of_isMulCommutative hLR
  let _ := hLR.quotientChartedSpace
  let _ := hLR.quotientLieGroup
  let _ : ConnectedSpace (G ⧸ LR) :=
    (QuotientGroup.mk'_surjective LR).connectedSpace hLR.mdifferentiable_quotientMk.continuous
  have hrad_map : R.map (QuotientGroup.mk' LR) =
      complexSolvableRadical (E ⧸ hLR.modelSubmodule) (G ⧸ LR) :=
    map_complexSolvableRadical_quotientMk hLR
  let hR_quot := (hilgert_neeb_isComplexLieSubgroup_complexSolvableRadical
    (E := E ⧸ hLR.modelSubmodule) (G := G ⧸ LR)).choose
  have hIm : IsComplexLieSubgroup (E ⧸ hLR.modelSubmodule) (R.map (QuotientGroup.mk' LR)) :=
    hrad_map.symm ▸ hR_quot
  let _ := hLR₀.quotientChartedSpace
  let _ := hIm.chartedSpace
  let _ := hR_quot.chartedSpace
  let e2 := complexLieEquivQuotientMapOfIsComplexLieSubgroup hR hLR₀ hIm
  let eCongr : ComplexLieEquiv hIm.modelSubmodule (R.map (QuotientGroup.mk' LR))
      hR_quot.modelSubmodule (complexSolvableRadical (E ⧸ hLR.modelSubmodule) (G ⧸ LR)) :=
    { toMulEquiv := MulEquiv.subgroupCongr hrad_map
      mdifferentiable_toFun := hR_quot.mdifferentiable_into_iff.mpr hIm.mdifferentiable_subtypeVal
      mdifferentiable_invFun :=
        hIm.mdifferentiable_into_iff.mpr hR_quot.mdifferentiable_subtypeVal }
  have hR_quot_lin : IsComplexLinearLieGroup hR_quot.modelSubmodule
      (complexSolvableRadical (E ⧸ hLR.modelSubmodule) (G ⧸ LR)) :=
    (e2.trans eCongr).isComplexLinearLieGroup_iff.mp
      (hilgert_neeb_quotient_linearizer_isComplexLinear (E := hR.modelSubmodule) (G := R))
  have hG_quot_lin : IsComplexLinearLieGroup (E ⧸ hLR.modelSubmodule) (G ⧸ LR) :=
    aristov_isComplexLinear_of_solvableRadical hR_quot hR_quot_lin
  have hbot := complexLinearizer_eq_bot_of_isComplexLinearLieGroup hG_quot_lin
  intro g hg
  have hmk : QuotientGroup.mk' LR g ∈
      complexLinearizer (E ⧸ hLR.modelSubmodule) (G ⧸ LR) :=
    map_complexLinearizer_le (QuotientGroup.mk' LR) hLR.mdifferentiable_quotientMk ⟨g, hg, rfl⟩
  rw [hbot, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hmk
  exact hmk

/-- Biholomorphic equivalence form of **Theorem 4**: `complexLinearizer` of
`complexSolvableRadical E G` is biholomorphically isomorphic to `complexLinearizer E G`. -/
def theorem4_complexLieEquiv_linearizer_solvableRadical :
    let hR := (hilgert_neeb_isComplexLieSubgroup_complexSolvableRadical (E := E) (G := G)).choose
    let _ := hR.chartedSpace
    let _ := hR.lieGroup
    let hLR := isComplexLieSubgroup_complexLinearizer
      (E := hR.modelSubmodule) (G := complexSolvableRadical E G)
    let _ := hLR.chartedSpace
    let hLG := isComplexLieSubgroup_complexLinearizer (E := E) (G := G)
    let _ := hLG.chartedSpace
    ComplexLieEquiv hLR.modelSubmodule
      (complexLinearizer hR.modelSubmodule (complexSolvableRadical E G))
      hLG.modelSubmodule (complexLinearizer E G) := by
  let hR := (hilgert_neeb_isComplexLieSubgroup_complexSolvableRadical (E := E) (G := G)).choose
  let _ := hR.chartedSpace
  let _ := hR.lieGroup
  let hLR := isComplexLieSubgroup_complexLinearizer
    (E := hR.modelSubmodule) (G := complexSolvableRadical E G)
  let hMap := hR.of_subgroup_map_subtype hLR
  let hLG := isComplexLieSubgroup_complexLinearizer (E := E) (G := G)
  let _ := hLR.chartedSpace
  let _ := hMap.chartedSpace
  let _ := hLG.chartedSpace
  let eSub : ComplexLieEquiv hMap.modelSubmodule
      ((complexLinearizer hR.modelSubmodule (complexSolvableRadical E G)).map
        (complexSolvableRadical E G).subtype)
      hLG.modelSubmodule (complexLinearizer E G) :=
    { toMulEquiv := MulEquiv.subgroupCongr theorem4_complexLinearizer_solvableRadical_eq
      mdifferentiable_toFun := hLG.mdifferentiable_into_iff.mpr hMap.mdifferentiable_subtypeVal
      mdifferentiable_invFun := hMap.mdifferentiable_into_iff.mpr hLG.mdifferentiable_subtypeVal }
  exact (complexLieEquivSubgroupMapSubtype hR hLR).symm.trans eSub

end RadicalLinearizerTheorems

/-! ### 4. Proposition 6: Connectedness of `complexLinearizer` -/

section Proposition6

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G] [ConnectedSpace G]

/-- Auxiliary lemma for Proposition 6 (`main.tex` lines 145--147): if `G` is connected and
`complexLinearizer E G` carries the discrete subspace topology, then `complexLinearizer E G = ⊥`.
-/
theorem complexLinearizer_eq_bot_of_discrete [DiscreteTopology (complexLinearizer E G)] :
    complexLinearizer E G = ⊥ := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℂ, E) ω
  let _ : T2Space G := t2Space_of_complexLieGroup (E := E) (n := ω)
  let _ : LocallyCompactSpace G := locallyCompactSpace_of_complexLieGroup (E := E) (G := G)
  let D := complexLinearizer E G
  let hD := isComplexLieSubgroup_complexLinearizer (E := E) (G := G)
  have hD_cent : D ≤ Subgroup.center G := complexLinearizer_le_center
  let _ : IsMulCommutative D :=
    ⟨⟨fun a b ↦ Subtype.ext (by
      rw [Subgroup.coe_mul, Subgroup.coe_mul]
      exact Subgroup.mem_center_iff.mp (hD_cent b.2) a.1)⟩⟩
  obtain ⟨K, hK_comp, hK_gen⟩ :=
    hofmann_neeb_exists_isCompact_closure_eq_top (isComplexLieSubgroup_iff.mp hD).1
  have hfg : Group.FG D := Subgroup.fg_of_discrete_compactlyGenerated hK_comp hK_gen
  let D_Z : Subgroup (Subgroup.center G) := D.subgroupOf (Subgroup.center G)
  let _ : CommGroup D_Z :=
    { (inferInstance : Group D_Z) with
      mul_comm := fun a b ↦ Subtype.ext (Subtype.ext (by
        rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul]
        exact Subgroup.mem_center_iff.mp b.1.2 a.1.1)) }
  let eDZ : D ≃* D_Z :=
    { toFun := fun d ↦ ⟨⟨d.1, hD_cent d.2⟩, d.2⟩
      invFun := fun z ↦ ⟨z.1.1, z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have _ : Group.FG D_Z := by
    obtain ⟨S, hS, hS_fin⟩ := Group.fg_iff.mp hfg
    refine Group.fg_iff.mpr ⟨eDZ '' S, ?_, hS_fin.image eDZ⟩
    change Subgroup.closure (eDZ.toMonoidHom '' S) = ⊤
    rw [← MonoidHom.map_closure, hS]
    exact Subgroup.map_top_of_surjective eDZ.toMonoidHom eDZ.surjective
  let _ : Group.ResiduallyFinite D_Z := Group.residuallyFinite_of_commGroup_fg D_Z
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  by_contra hg1
  have hneZ : eDZ ⟨g, hg⟩ ≠ 1 := fun h ↦
    hg1 (congrArg Subtype.val (eDZ.injective (h.trans (map_one eDZ).symm)))
  obtain ⟨Λ₀, hΛ₀_not⟩ := Group.exists_finiteIndexNormalSubgroup_notMem (eDZ ⟨g, hg⟩) hneZ
  let Λ₁ : Subgroup D := Λ₀.comap eDZ.toMonoidHom
  have hΛ₁_not : (⟨g, hg⟩ : D) ∉ Λ₁ := hΛ₀_not
  let Λ' : Subgroup G := Λ₁.map D.subtype
  have hΛ'_le_D : Λ' ≤ D := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2
  have _ : Λ'.Normal := Subgroup.normal_of_le_center (hΛ'_le_D.trans hD_cent)
  have hΛ' : IsComplexLieSubgroup E Λ' :=
    isComplexLieSubgroup_of_subgroup_discrete (isComplexLieSubgroup_iff.mp hD).1 hΛ'_le_D
  let _ := hΛ'.quotientChartedSpace
  let _ := hΛ'.quotientLieGroup
  let _ : ConnectedSpace (G ⧸ Λ') :=
    (QuotientGroup.mk'_surjective Λ').connectedSpace hΛ'.mdifferentiable_quotientMk.continuous
  have hlin_eq : complexLinearizer (E ⧸ hΛ'.modelSubmodule) (G ⧸ Λ') =
      D.map (QuotientGroup.mk' Λ') :=
    complexLinearizer_quotient_eq_map hΛ' hΛ'_le_D
  have hfin_map : _root_.Finite (D.map (QuotientGroup.mk' Λ')) :=
    finite_quotient_of_finiteIndex_map D Λ₁
  let Z₁ := complexLinearizer (E ⧸ hΛ'.modelSubmodule) (G ⧸ Λ')
  have _ : _root_.Finite Z₁ := by
    dsimp only [Z₁]
    rw [hlin_eq]
    exact hfin_map
  have hZ₁_cent : Z₁ ≤ Subgroup.center (G ⧸ Λ') := complexLinearizer_le_center
  have hQ_lin := hilgert_neeb_quotient_linearizer_isComplexLinear
    (E := E ⧸ hΛ'.modelSubmodule) (G := G ⧸ Λ')
  have hG₁_lin : IsComplexLinearLieGroup (E ⧸ hΛ'.modelSubmodule) (G ⧸ Λ') :=
    hilgert_neeb_isComplexLinear_of_finite_central_quotient hZ₁_cent hQ_lin
  have hZ₁_bot : Z₁ = ⊥ := complexLinearizer_eq_bot_of_isComplexLinearLieGroup hG₁_lin
  have hg_in_Z₁ : QuotientGroup.mk' Λ' g ∈ Z₁ := by
    rw [show Z₁ = _ from hlin_eq]
    exact Subgroup.mem_map_of_mem _ hg
  rw [hZ₁_bot, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hg_in_Z₁
  rcases Subgroup.mem_map.mp hg_in_Z₁ with ⟨x, hx, hxg⟩
  exact hΛ₁_not ((Subtype.ext hxg : x = ⟨g, hg⟩) ▸ hx)

/-- **Proposition 6** (`main.tex` lines 134--148): if a finite-dimensional
complex analytic Lie group `G` is connected, then `complexLinearizer E G` is connected. -/
theorem prop6_connectedSpace_complexLinearizer :
    ConnectedSpace (complexLinearizer E G) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℂ, E) ω
  let Λ := complexLinearizer E G
  let hΛ := isComplexLieSubgroup_complexLinearizer (E := E) (G := G)
  let Λ₀ : Subgroup G := (Subgroup.connectedComponentOfOne Λ).map Λ.subtype
  let _ : Λ₀.Normal := hΛ.normal_connectedComponentOfOne
  let hΛ₀ : IsComplexLieSubgroup E Λ₀ := hΛ.connectedComponentOfOne
  have hΛ₀_le : Λ₀ ≤ Λ := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2
  let _ := hΛ₀.quotientChartedSpace
  let _ := hΛ₀.quotientLieGroup
  let _ : ConnectedSpace (G ⧸ Λ₀) :=
    (QuotientGroup.mk'_surjective Λ₀).connectedSpace hΛ₀.mdifferentiable_quotientMk.continuous
  have hlin_quot : complexLinearizer (E ⧸ hΛ₀.modelSubmodule) (G ⧸ Λ₀) =
      Λ.map (QuotientGroup.mk' Λ₀) :=
    complexLinearizer_quotient_eq_map hΛ₀ hΛ₀_le
  have hdisc_map : DiscreteTopology (Λ.map (QuotientGroup.mk' Λ₀)) :=
    discreteTopology_map_quotientMk_connectedComponentOfOne hΛ
  let _ : DiscreteTopology (complexLinearizer (E ⧸ hΛ₀.modelSubmodule) (G ⧸ Λ₀)) := by
    rw [hlin_quot]; exact hdisc_map
  have hbot : complexLinearizer (E ⧸ hΛ₀.modelSubmodule) (G ⧸ Λ₀) = ⊥ :=
    complexLinearizer_eq_bot_of_discrete
  have hcomp_univ : connectedComponent (1 : Λ) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hmk : QuotientGroup.mk' Λ₀ x.1 ∈
        complexLinearizer (E ⧸ hΛ₀.modelSubmodule) (G ⧸ Λ₀) := by
      rw [hlin_quot]
      exact Subgroup.mem_map_of_mem _ x.2
    rw [hbot, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hmk
    rcases Subgroup.mem_map.mp hmk with ⟨y, hy, hyx⟩
    exact (Subtype.ext hyx : y = x) ▸ hy
  exact { toPreconnectedSpace := ⟨by rw [← hcomp_univ]; exact isPreconnected_connectedComponent⟩
          toNonempty := ⟨1⟩ }

/-- Subset-connectedness form of **Proposition 6** (`main.tex` lines 134--136).
-/
theorem prop6_isConnected_complexLinearizer :
    IsConnected (complexLinearizer E G : Set G) :=
  isConnected_iff_connectedSpace.mpr prop6_connectedSpace_complexLinearizer

end Proposition6

end

end Papers.arxiv_2203_04145
