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

public import Papers.arxiv_2203_04145.AuxiliaryResults

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import TauCeti.Geometry.Lie.Exponential.Units.Compatibility

/-!
# Main Structure Theorem for the Complex Linearizer (`arXiv:2203.04145v4`)

This module proves the main theorem and Stein corollary of Oleg Aristov, "The structure of the
linearizer of a connected complex Lie group" (`arXiv:2203.04145v4`, *Siberian Math. J.* 64:2
(2023), 287--290; `main.tex`), together with concrete
intended-domain instantiations:

1. **Coincidence of Morimoto Subgroups (`main.tex` lines 156--161)**:
   * `morimotoSubgroup_complexLinearizer_eq` and `complexLieEquiv_morimotoSubgroup_linearizer`:
     for every connected finite-dimensional complex analytic Lie group `G`, the Morimoto subgroup of
     `complexLinearizer E G` coincides with `morimotoSubgroup E G`.
2. **Stein Torus Complexification & Bijection (`main.tex` lines 177--179)**:
   * For a commutative maximal compact subgroup `K` of a connected Stein complex Lie group `G`, its
     complex-span integral subgroup `K*` is biholomorphically isomorphic to `(ℂˣ)^r` with
     `r = finrank ℝ (lieSubalgebraOfSubgroup K)` and is therefore complex-linear; moreover, any
     holomorphic quotient projection `σ : G →* G₁` restricting to `K ≃ₜ* K₁` restricts to a
     bijection `K* → K₁*`.
3. **Elimination of the Vector Factor (`main.tex` lines 167--187)**:
   * `not_nonempty_complexLieEquiv_linearizer_multiplicative_complex`: no connected complex Lie
     group with solvable complex Lie algebra has `complexLinearizer` biholomorphic to
     `Multiplicative ℂ`.
4. **Theorem 1 (`main.tex` lines 69--72, proof lines 155--188)** and
   **Corollary 2 (`main.tex` lines 77--79)**:
   * `theorem1_complexLinearizer_structure`: for any connected finite-dimensional complex analytic
     Lie group `G`, there exists `k : ℕ` such that `complexLinearizer E G` is biholomorphically
     isomorphic to `morimotoSubgroup E G × (Fin k → ℂˣ)`.
   * `corollary2_complexLinearizer_stein`: for any connected Stein finite-dimensional complex
     analytic Lie group `G`, there exists `k : ℕ` such that `complexLinearizer E G` is
     biholomorphically isomorphic to `Fin k → ℂˣ`.
5. **Intended-Domain Instantiations**:
   * `complexLinearizer_gaussianTorus_prod_pi_units`: on `GaussianComplexTorus × (Fin k → ℂˣ)`,
     both the Morimoto subgroup and the complex linearizer equal the nontrivial compact torus factor
     `GaussianComplexTorus × {1}`.
   * `complexLinearizer_multiplicative_fin_complex_stein`: on the pure vector Stein group
     `Multiplicative (Fin m → ℂ)` (`ℂ^m`), the complex linearizer is biholomorphically `(ℂˣ)^0`.

## Main declarations

* `Papers.arxiv_2203_04145.morimotoSubgroup_complexLinearizer_eq`,
  `Papers.arxiv_2203_04145.complexLieEquiv_morimotoSubgroup_linearizer`.
* `Papers.arxiv_2203_04145.not_nonempty_complexLieEquiv_linearizer_multiplicative_complex`.
* `Papers.arxiv_2203_04145.theorem1_complexLinearizer_structure`,
  `Papers.arxiv_2203_04145.corollary2_complexLinearizer_stein`.
* `Papers.arxiv_2203_04145.complexLinearizer_gaussianTorus_prod_pi_units`,
  `Papers.arxiv_2203_04145.complexLinearizer_multiplicative_fin_complex_stein`.

## Source correspondence

* `main.tex`, lines 57--59 (`\eqref{Mdec}`, `arXiv:2203.04145v4`):
  `PaperLib.ComplexLieGroup.morimoto_abelian_decomposition`
  (applied in `theorem1_complexLinearizer_structure`).
* `main.tex`, lines 69--72 and 155--188 (Theorem 1, `arXiv:2203.04145v4`):
  `Papers.arxiv_2203_04145.morimotoSubgroup_complexLinearizer_eq`,
  `Papers.arxiv_2203_04145.complexLieEquiv_morimotoSubgroup_linearizer`,
  `Papers.arxiv_2203_04145.not_nonempty_complexLieEquiv_linearizer_multiplicative_complex`,
  `Papers.arxiv_2203_04145.theorem1_complexLinearizer_structure`.
* `main.tex`, lines 77--79 (Corollary 2,
  `arXiv:2203.04145v4`): `Papers.arxiv_2203_04145.corollary2_complexLinearizer_stein`.

## Formalization notes

None in Theorem 1 or Corollary 2 (uses the repaired Lemma 5 from `AuxiliaryResults`; see
`README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2203_04145

open Filter Function LieGroup Manifold PaperLib.ComplexLieGroup Set Topology TauCeti.Lie
open scoped ContDiff LieGroup Manifold Pointwise Topology

noncomputable section

/-! ### 1. Coincidence of Morimoto subgroups of `G` and `Lin_ℂ(G)` (`main.tex` lines 156--161) -/

section MorimotoCoincidence

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G] [ConnectedSpace G]

/-- First step in the proof of Theorem 1 (`main.tex` lines 156--161): the Morimoto subgroup of
`complexLinearizer E G` equals `(morimotoSubgroup E G).subgroupOf (complexLinearizer E G)`. -/
theorem morimotoSubgroup_complexLinearizer_eq :
    let hΛ := isComplexLieSubgroup_complexLinearizer (E := E) (G := G)
    let _ := hΛ.chartedSpace
    let _ := hΛ.lieGroup
    morimotoSubgroup hΛ.modelSubmodule (complexLinearizer E G) =
      (morimotoSubgroup E G).subgroupOf (complexLinearizer E G) := by
  let Λ := complexLinearizer E G
  let hΛ := isComplexLieSubgroup_complexLinearizer (E := E) (G := G)
  let _ := hΛ.chartedSpace
  let _ := hΛ.lieGroup
  let _ : ConnectedSpace Λ := prop6_connectedSpace_complexLinearizer
  have hΛ_cent : Λ ≤ Subgroup.center G := complexLinearizer_le_center
  let _ : IsMulCommutative Λ :=
    ⟨⟨fun a b ↦ Subtype.ext (by
      rw [Subgroup.coe_mul, Subgroup.coe_mul]
      exact Subgroup.mem_center_iff.mp (hΛ_cent b.2) a.1)⟩⟩
  let M := morimotoSubgroup E G
  let hM := isComplexLieSubgroup_morimotoSubgroup (E := E) (G := G)
  have hM_le : M ≤ Λ := morimotoSubgroup_le_complexLinearizer
  let M_Λ : Subgroup Λ := M.subgroupOf Λ
  let _ : M_Λ.Normal :=
    ⟨fun x hx g ↦ by rwa [IsMulCommutative.is_comm.comm g x, mul_inv_cancel_right]⟩
  let hM_Λ : IsComplexLieSubgroup hΛ.modelSubmodule M_Λ :=
    hM.comap Λ.subtype hΛ.mdifferentiable_subtypeVal
  have hM_map : M_Λ.map Λ.subtype = M := by
    ext x
    simp only [M_Λ, Subgroup.mem_map, Subgroup.mem_subgroupOf, Subtype.exists]
    exact ⟨fun ⟨_, _, hxM, h⟩ ↦ h ▸ hxM, fun hxM ↦ ⟨x, hM_le hxM, hxM, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · let hM' := hΛ.of_subgroup_map_subtype hM_Λ
    have _ : (M_Λ.map Λ.subtype).Normal := by rw [hM_map]; infer_instance
    let _ := hM'.quotientChartedSpace
    let _ := hM'.quotientLieGroup
    let _ := hM.quotientChartedSpace
    let _ := hM.quotientLieGroup
    let _ : AlgebraicGeometry.IsSteinManifold (E ⧸ hM.modelSubmodule) (G ⧸ M) :=
      morimoto_quotient_isSteinManifold (E := E) (G := G)
    let _ : AlgebraicGeometry.IsSteinManifold (E ⧸ hM'.modelSubmodule) (G ⧸ M_Λ.map Λ.subtype) :=
      AlgebraicGeometry.isSteinManifold_of_complexLieEquiv
        (complexLieEquivQuotientOfEq hM' hM hM_map)
    have hIm_eq : Λ.map (QuotientGroup.mk' (M_Λ.map Λ.subtype)) =
        complexLinearizer (E ⧸ hM'.modelSubmodule) (G ⧸ M_Λ.map Λ.subtype) :=
      (complexLinearizer_quotient_eq_map hM' (by rw [hM_map]; exact hM_le)).symm
    have hIm : IsComplexLieSubgroup (E ⧸ hM'.modelSubmodule)
        (Λ.map (QuotientGroup.mk' (M_Λ.map Λ.subtype))) := by
      rw [hIm_eq]; exact isComplexLieSubgroup_complexLinearizer
    let _ := hM_Λ.quotientChartedSpace
    let _ := hIm.chartedSpace
    let _ : AlgebraicGeometry.IsSteinManifold hIm.modelSubmodule
        (Λ.map (QuotientGroup.mk' (M_Λ.map Λ.subtype))) := hIm.isSteinManifold
    have hStein_quot : AlgebraicGeometry.IsSteinManifold
        (hΛ.modelSubmodule ⧸ hM_Λ.modelSubmodule) (Λ ⧸ M_Λ) :=
      AlgebraicGeometry.isSteinManifold_of_complexLieEquiv
        (complexLieEquivQuotientMapOfIsComplexLieSubgroup hΛ hM_Λ hIm)
    exact morimotoSubgroup_le hM_Λ hStein_quot
  · refine le_morimotoSubgroup_of_forall_mdifferentiable_const hM_Λ ?_
    dsimp only
    let _ := hM_Λ.chartedSpace
    let _ := hM.chartedSpace
    let hM' := hΛ.of_subgroup_map_subtype hM_Λ
    let _ := hM'.chartedSpace
    let eSub : ComplexLieEquiv hM.modelSubmodule M hM'.modelSubmodule (M_Λ.map Λ.subtype) :=
      { toMulEquiv := MulEquiv.subgroupCongr hM_map.symm
        mdifferentiable_toFun := hM'.mdifferentiable_into_iff.mpr hM.mdifferentiable_subtypeVal
        mdifferentiable_invFun := hM.mdifferentiable_into_iff.mpr hM'.mdifferentiable_subtypeVal }
    let eM : ComplexLieEquiv hM.modelSubmodule M hM_Λ.modelSubmodule M_Λ :=
      eSub.trans (complexLieEquivSubgroupMapSubtype hΛ hM_Λ)
    obtain ⟨_, hMconst⟩ := morimoto_connected_and_holomorphic_const (E := E) (G := G)
    intro f hf x
    have hconstM := hMconst (f ∘ eM) (hf.comp eM.mdifferentiable) (eM.symm x)
    simpa [Function.comp_apply, map_one] using hconstM

/-- Canonical biholomorphic equivalence between `morimotoSubgroup E G` and the Morimoto subgroup of
`complexLinearizer E G` (`main.tex` lines 156--161). -/
def complexLieEquiv_morimotoSubgroup_linearizer :
    let hΛ := isComplexLieSubgroup_complexLinearizer (E := E) (G := G)
    let _ := hΛ.chartedSpace
    let _ := hΛ.lieGroup
    let hM := isComplexLieSubgroup_morimotoSubgroup (E := E) (G := G)
    let hM₁ := isComplexLieSubgroup_morimotoSubgroup
      (E := hΛ.modelSubmodule) (G := complexLinearizer E G)
    let _ := hM.chartedSpace
    let _ := hM₁.chartedSpace
    ComplexLieEquiv hM.modelSubmodule (morimotoSubgroup E G)
      hM₁.modelSubmodule (morimotoSubgroup hΛ.modelSubmodule (complexLinearizer E G)) := by
  let Λ := complexLinearizer E G
  let hΛ := isComplexLieSubgroup_complexLinearizer (E := E) (G := G)
  let _ := hΛ.chartedSpace
  let _ := hΛ.lieGroup
  let M := morimotoSubgroup E G
  let hM := isComplexLieSubgroup_morimotoSubgroup (E := E) (G := G)
  let hM₁ := isComplexLieSubgroup_morimotoSubgroup (E := hΛ.modelSubmodule) (G := Λ)
  have hM_le : M ≤ Λ := morimotoSubgroup_le_complexLinearizer
  let M_Λ : Subgroup Λ := M.subgroupOf Λ
  let hM_Λ : IsComplexLieSubgroup hΛ.modelSubmodule M_Λ :=
    hM.comap Λ.subtype hΛ.mdifferentiable_subtypeVal
  have hM_map : M_Λ.map Λ.subtype = M := by
    ext x
    simp only [M_Λ, Subgroup.mem_map, Subgroup.mem_subgroupOf, Subtype.exists]
    exact ⟨fun ⟨_, _, hxM, h⟩ ↦ h ▸ hxM, fun hxM ↦ ⟨x, hM_le hxM, hxM, rfl⟩⟩
  let hM' := hΛ.of_subgroup_map_subtype hM_Λ
  let _ := hM.chartedSpace
  let _ := hM'.chartedSpace
  let _ := hM_Λ.chartedSpace
  let _ := hM₁.chartedSpace
  let e1 : ComplexLieEquiv hM.modelSubmodule M hM'.modelSubmodule (M_Λ.map Λ.subtype) :=
    { toMulEquiv := MulEquiv.subgroupCongr hM_map.symm
      mdifferentiable_toFun := hM'.mdifferentiable_into_iff.mpr hM.mdifferentiable_subtypeVal
      mdifferentiable_invFun := hM.mdifferentiable_into_iff.mpr hM'.mdifferentiable_subtypeVal }
  let e3 : ComplexLieEquiv hM_Λ.modelSubmodule M_Λ hM₁.modelSubmodule
      (morimotoSubgroup hΛ.modelSubmodule Λ) :=
    { toMulEquiv := MulEquiv.subgroupCongr morimotoSubgroup_complexLinearizer_eq.symm
      mdifferentiable_toFun := hM₁.mdifferentiable_into_iff.mpr hM_Λ.mdifferentiable_subtypeVal
      mdifferentiable_invFun := hM_Λ.mdifferentiable_into_iff.mpr hM₁.mdifferentiable_subtypeVal }
  exact (e1.trans (complexLieEquivSubgroupMapSubtype hΛ hM_Λ)).trans e3

end MorimotoCoincidence

/-! ### 2. Stein torus complexification and complex-span bijection (`main.tex` lines 177--179) -/

section SteinTorusComplexification

private lemma mfderiv_apply_piFin_val {n : ℕ} (x : Fin n → ℂˣ) (i : Fin n)
    (u : TangentSpace 𝓘(ℂ, Fin n → ℂ) x) :
    tangentSpaceCastModel 𝓘(ℂ, ℂ) (x i)
      (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) (fun y : Fin n → ℂˣ ↦ y i) x u) =
      (tangentSpaceCastModel 𝓘(ℂ, Fin n → ℂ) x u) i := by
  let L_i : TangentSpace 𝓘(ℂ, Fin n → ℂ) x →L[ℂ] TangentSpace 𝓘(ℂ, ℂ) (x i) :=
    (tangentSpaceCastModel 𝓘(ℂ, ℂ) (x i)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i ∘L
      (tangentSpaceCastModel 𝓘(ℂ, Fin n → ℂ) x).toContinuousLinearMap
  have hev : writtenInExtChartAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) x (fun y : Fin n → ℂˣ ↦ y i) =ᶠ[
      𝓝 (extChartAt 𝓘(ℂ, Fin n → ℂ) x x)] (fun z : Fin n → ℂ ↦ z i) := by
    filter_upwards [(isOpen_set_pi Set.finite_univ fun k _ ↦
        (chartAt ℂ (x k)).open_target).mem_nhds fun k _ ↦
        (chartAt ℂ (x k)).map_source (mem_chart_source ℂ (x k))] with z hz
    change chartAt ℂ (x i) ((chartAt ℂ (x i)).symm (z i)) = z i
    exact (chartAt ℂ (x i)).right_inv (hz i trivial)
  let proj_i := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i
  have hL_eq : (tangentSpaceCastModel 𝓘(ℂ, ℂ) (x i)).toContinuousLinearMap ∘L L_i ∘L
      (tangentSpaceCastModel 𝓘(ℂ, Fin n → ℂ) x).symm.toContinuousLinearMap = proj_i := by
    ext; simp [L_i, proj_i]
  rw [HasMFDerivAt.mfderiv ⟨(continuous_apply i).continuousAt, hL_eq ▸
    (proj_i.hasFDerivAt.congr_of_eventuallyEq hev).hasFDerivWithinAt⟩]
  simp [L_i]

private lemma complexLieExp_units_val (z : GroupLieAlgebra 𝓘(ℂ, ℂ) ℂˣ) :
    (complexLieExp (E := ℂ) (G := ℂˣ) z : ℂ) =
      Complex.exp (tangentSpaceCastModel 𝓘(ℂ, ℂ) (1 : ℂˣ) z) := by
  let _ : LieGroup 𝓘(ℝ, ℂ) ω ℂˣ := lieGroup_real_omega
  let _ : LieGroup 𝓘(ℝ, ℂ) ∞ ℂˣ := lieGroup_real_infty
  let _ : LieGroup 𝓘(ℝ, ℂ) (minSmoothness ℝ 3) ℂˣ := LieGroup.of_le le_top
  let _ : FiniteDimensional ℝ ℂ := Module.Finite.trans ℂ ℂ
  let X := realificationDerivationEquiv (E := ℂ) (G := ℂˣ) z
  have h2 := congrArg (fun φ : ContinuousMonoidHom (Multiplicative ℝ) ℂˣ ↦
    (φ (Multiplicative.ofAdd (1 : ℝ)) : ℂ)) (oneParameterSubgroup_eq_expUnitHom X)
  rw [oneParameterSubgroup_apply, one_smul, ← complexLieExp_def] at h2
  rw [h2, TauCeti.coe_expUnitHom_complex, Complex.ofReal_one, one_mul, unitsLieAlgebraEquiv_apply]
  refine congrArg Complex.exp ((congrArg (fun u : GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ ↦ (u : ℂ))
    (leftInvariantDerivationLieEquivGroupLieAlgebra_apply (I := 𝓘(ℝ, ℂ)) (G := ℂˣ)
      BoundarylessManifold.isInteriorPoint X)).symm.trans ?_)
  rw [show X = realificationDerivationEquiv (E := ℂ) (G := ℂˣ) z from rfl,
    realificationDerivationEquiv_apply, realificationDerivationLieEquiv_apply,
    ← leftInvariantDerivationLieEquivGroupLieAlgebra_symm_apply
      BoundarylessManifold.isInteriorPoint, LieEquiv.apply_symm_apply,
    restrictScalarsLieEquiv_apply, TauCeti.tangentSpaceRestrictScalarsSelfLinearEquiv_apply,
    AddEquiv.apply_symm_apply]
  rfl

private lemma complexLieExp_pi_units_val {n : ℕ} (v : Fin n → ℂ) (i : Fin n) :
    ((complexLieExp (E := Fin n → ℂ) (G := Fin n → ℂˣ)
        ((tangentSpaceCastModel 𝓘(ℂ, Fin n → ℂ) (1 : Fin n → ℂˣ)).symm v) i : ℂˣ) : ℂ) =
      Complex.exp (v i) := by
  let eLie := tangentSpaceCastModel 𝓘(ℂ, Fin n → ℂ) (1 : Fin n → ℂˣ)
  let proj : (Fin n → ℂˣ) →* ℂˣ := Pi.evalMonoidHom (fun _ : Fin n ↦ ℂˣ) i
  have hcast : ∀ {y : ℂˣ} (_ : y = 1) (u : TangentSpace 𝓘(ℂ, ℂ) y), tangentSpaceCastModel
      𝓘(ℂ, ℂ) 1 (tangentSpaceCast 𝓘(ℂ, ℂ) y 1 u) = tangentSpaceCastModel 𝓘(ℂ, ℂ) y u := by
    rintro y rfl u; exact congrArg _ (eq_of_heq (TauCeti.heq_tangentSpaceCast rfl u))
  have hv : tangentSpaceCastModel 𝓘(ℂ, ℂ) (1 : ℂˣ) ((tangentSpaceCast 𝓘(ℂ, ℂ) (proj 1) 1)
      (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) proj 1 (eLie.symm v))) = v i := by
    rw [hcast (map_one proj), show (proj : (Fin n → ℂˣ) → ℂˣ) = fun y ↦ y i from rfl]
    simpa [eLie] using (mfderiv_apply_piFin_val (1 : Fin n → ℂˣ) i (eLie.symm v)).trans
      (congrFun (eLie.apply_symm_apply v) i)
  change ((proj (complexLieExp (eLie.symm v)) : ℂˣ) : ℂ) = Complex.exp (v i)
  rw [map_complexLieExp proj (mdifferentiable_apply_piFin i) (eLie.symm v),
    complexLieExp_units_val, hv]

private lemma finrank_eq_of_complexLieEquiv {E G E' G' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
    [TopologicalSpace G'] [ChartedSpace E' G'] [Group G']
    (e : ComplexLieEquiv E G E' G') :
    Module.finrank ℂ E = Module.finrank ℂ E' := by
  let L₁ : E →ₗ[ℂ] E' :=
    (tangentSpaceCastModel 𝓘(ℂ, E') (e 1)).toLinearMap.comp
      ((mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') e 1).toLinearMap.comp
        (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm.toLinearMap)
  let L₂ : E' →ₗ[ℂ] E :=
    (tangentSpaceCastModel 𝓘(ℂ, E) (e.symm 1)).toLinearMap.comp
      ((mfderiv 𝓘(ℂ, E') 𝓘(ℂ, E) e.symm 1).toLinearMap.comp
        (tangentSpaceCastModel 𝓘(ℂ, E') (1 : G')).symm.toLinearMap)
  have h1 : Function.Injective L₁ :=
    (tangentSpaceCastModel 𝓘(ℂ, E') (e 1)).injective.comp
      ((e.injective_mfderiv 1).comp (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm.injective)
  have h2 : Function.Injective L₂ :=
    (tangentSpaceCastModel 𝓘(ℂ, E) (e.symm 1)).injective.comp
      ((e.symm.injective_mfderiv 1).comp (tangentSpaceCastModel 𝓘(ℂ, E') (1 : G')).symm.injective)
  exact le_antisymm (LinearMap.finrank_le_finrank_of_injective h1)
    (LinearMap.finrank_le_finrank_of_injective h2)

private lemma injective_mfderiv_of_holomorphic_injOn_circle {a a₁ : ℕ}
    (φ : (Fin a → ℂˣ) →* (Fin a₁ → ℂˣ))
    (hφ : MDifferentiable 𝓘(ℂ, Fin a → ℂ) 𝓘(ℂ, Fin a₁ → ℂ) φ)
    (hMaps : Set.MapsTo φ { u : Fin a → ℂˣ | ∀ i, ‖(u i : ℂ)‖ = 1 }
      { u : Fin a₁ → ℂˣ | ∀ i, ‖(u i : ℂ)‖ = 1 })
    (hInj : Set.InjOn φ { u : Fin a → ℂˣ | ∀ i, ‖(u i : ℂ)‖ = 1 }) :
    Function.Injective (mfderiv 𝓘(ℂ, Fin a → ℂ) 𝓘(ℂ, Fin a₁ → ℂ) φ 1) := by
  let S_a : Set (Fin a → ℂˣ) := { u | ∀ i, ‖(u i : ℂ)‖ = 1 }
  let eLie := tangentSpaceCastModel 𝓘(ℂ, Fin a → ℂ) (1 : Fin a → ℂˣ)
  let eLie₁ := tangentSpaceCastModel 𝓘(ℂ, Fin a₁ → ℂ) (1 : Fin a₁ → ℂˣ)
  let dφ := complexLieHomOfHolomorphic φ hφ
  let L : (Fin a → ℂ) →ₗ[ℂ] (Fin a₁ → ℂ) :=
    eLie₁.toLinearMap.comp (dφ.toLinearMap.comp eLie.symm.toLinearMap)
  let expA (v : Fin a → ℂ) : Fin a → ℂˣ :=
    complexLieExp (E := Fin a → ℂ) (G := Fin a → ℂˣ) (eLie.symm v)
  let expA₁ (v : Fin a₁ → ℂ) : Fin a₁ → ℂˣ :=
    complexLieExp (E := Fin a₁ → ℂ) (G := Fin a₁ → ℂˣ) (eLie₁.symm v)
  have hexp_map (v : Fin a → ℂ) : φ (expA v) = expA₁ (L v) := by
    dsimp only [expA, expA₁]
    rw [show L v = eLie₁ (dφ (eLie.symm v)) from rfl, eLie₁.symm_apply_apply]
    exact map_complexLieExp_hom φ hφ (eLie.symm v)
  have hreal (x : Fin a → ℝ) (i : Fin a₁) : (L (fun j ↦ (x j : ℂ)) i).im = 0 := by
    let w : Fin a → ℂ := fun j ↦ (x j : ℂ) * Complex.I
    have hw_S : expA w ∈ S_a := fun j ↦ by
      change ‖((complexLieExp (eLie.symm w) j : ℂˣ) : ℂ)‖ = 1
      rw [complexLieExp_pi_units_val]; simp [w, mul_comm]
    have h1 := (hexp_map w ▸ hMaps hw_S) i
    simp only [expA₁] at h1
    rw [complexLieExp_pi_units_val, Complex.norm_exp, Real.exp_eq_one_iff] at h1
    have hd := congrArg (fun v : Fin a₁ → ℂ ↦ (v i).im) (map_smul L (-Complex.I) w)
    rw [← show (fun j ↦ (x j : ℂ)) = (-Complex.I) • w from funext fun j ↦
      by simp [w, mul_left_comm]] at hd
    simpa [h1] using hd
  have hreal_inj (x : Fin a → ℝ) (hx : L (fun j ↦ (x j : ℂ)) = 0) : x = 0 := by
    funext j₀
    by_contra hxj₀
    let t : ℝ := (|x j₀|)⁻¹
    have ht_abs : |t * x j₀| = 1 := by
      rw [abs_mul, abs_inv, abs_abs, inv_mul_cancel₀ (abs_ne_zero.mpr hxj₀)]
    let w : Fin a → ℂ := fun j ↦ ((t * x j : ℝ) : ℂ) * Complex.I
    have hw_eq : w = ((t : ℂ) * Complex.I) • (fun j ↦ (x j : ℂ)) := by
      ext j; simp only [Complex.ofReal_mul, Pi.smul_apply, smul_eq_mul, w]; ring
    have hw_S : expA w ∈ S_a := fun j ↦ by
      change ‖((complexLieExp (eLie.symm w) j : ℂˣ) : ℂ)‖ = 1
      rw [complexLieExp_pi_units_val, Complex.norm_exp]; simp [w]
    have hφw : φ (expA w) = φ 1 := by
      rw [hexp_map, hw_eq, map_smul, hx, smul_zero, map_one]
      simp [expA₁]
    have hexp1 : expA w = 1 := hInj hw_S (fun _ ↦ by simp) hφw
    have hj₀ : ((expA w j₀ : ℂˣ) : ℂ) = 1 := by rw [hexp1]; rfl
    simp only [expA] at hj₀
    rw [complexLieExp_pi_units_val, Complex.exp_eq_one_iff] at hj₀
    obtain ⟨m, hm⟩ := hj₀
    have him : t * x j₀ = (m : ℝ) * (2 * Real.pi) := by
      simpa [w, mul_assoc] using congrArg Complex.im hm
    have habs := congrArg abs him
    rw [ht_abs, abs_mul, abs_of_pos (mul_pos zero_lt_two Real.pi_pos)] at habs
    rcases eq_or_ne m 0 with rfl | hm0
    · norm_num at habs
    · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      nlinarith [Real.pi_gt_three]
  have hL_inj : Function.Injective L := (injective_iff_map_eq_zero L).mpr fun z hz ↦ by
    let x : Fin a → ℝ := fun j ↦ (z j).re
    let y : Fin a → ℝ := fun j ↦ (z j).im
    have hz_decomp : z = (fun j ↦ (x j : ℂ)) + Complex.I • (fun j ↦ (y j : ℂ)) :=
      funext fun j ↦ Complex.ext (by simp [x]) (by simp [y])
    rw [hz_decomp, map_add, map_smul] at hz
    have hy_re (i : Fin a₁) : (L (fun j ↦ (y j : ℂ)) i).re = 0 := by
      have him := congrArg Complex.im (congrFun hz i)
      simp only [Pi.add_apply, Complex.add_im, Pi.smul_apply, smul_eq_mul, Complex.mul_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, Pi.zero_apply,
        Complex.zero_im] at him
      linarith [hreal x i]
    have hyL0 : L (fun j ↦ (y j : ℂ)) = 0 :=
      funext fun i ↦ Complex.ext (hy_re i) (hreal y i)
    rw [hyL0, smul_zero, add_zero] at hz
    have hx0 := hreal_inj x hz
    have hy0 := hreal_inj y hyL0
    rw [hz_decomp, hx0, hy0]; ext j; simp
  intro u₁ u₂ hu
  have hcast : ∀ {p : Fin a₁ → ℂˣ} (_ : p = 1) (ξ : TangentSpace 𝓘(ℂ, Fin a₁ → ℂ) p),
      eLie₁ (tangentSpaceCast 𝓘(ℂ, Fin a₁ → ℂ) p 1 ξ) =
        tangentSpaceCastModel 𝓘(ℂ, Fin a₁ → ℂ) p ξ := by
    rintro p rfl ξ; exact congrArg eLie₁ (eq_of_heq (TauCeti.heq_tangentSpaceCast rfl ξ))
  have hLu : L (eLie u₁) = L (eLie u₂) := by
    change eLie₁ (dφ (eLie.symm (eLie u₁))) = eLie₁ (dφ (eLie.symm (eLie u₂)))
    dsimp only [dφ]
    rw [eLie.symm_apply_apply, eLie.symm_apply_apply, complexLieHomOfHolomorphic_apply,
      complexLieHomOfHolomorphic_apply, hcast (map_one φ), hcast (map_one φ), hu]
  exact eLie.injective (hL_inj hLu)

private theorem stein_torus_complexSpan_structure {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [ConnectedSpace G] [AlgebraicGeometry.IsSteinManifold E G]
    {K : Subgroup G} (hK : IsMaximalCompactSubgroup K) [ConnectedSpace K] [IsMulCommutative K] :
    ∃ (hKstar : IsComplexLieSubgroup E (complexSpanIntegralSubgroup E G K)) (a : ℕ),
      let _ := hKstar.chartedSpace
      IsComplexLinearLieGroup hKstar.modelSubmodule (complexSpanIntegralSubgroup E G K) ∧
      ∃ e : ComplexLieEquiv hKstar.modelSubmodule (complexSpanIntegralSubgroup E G K)
          (Fin a → ℂ) (Fin a → ℂˣ),
        ((K.comap (complexSpanIntegralSubgroup E G K).subtype).map e.toMulEquiv.toMonoidHom :
          Set (Fin a → ℂˣ)) = { u : Fin a → ℂˣ | ∀ i : Fin a, ‖(u i : ℂ)‖ = 1 } := by
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
  let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le le_top
  let Kstar := complexSpanIntegralSubgroup E G K
  have hKKstar : K ≤ Kstar :=
    le_complexSpanIntegralSubgroup_of_isCompact_connected_comm hK.isCompact
  obtain ⟨hKstar, hKstar_sub⟩ :=
    hilgert_neeb_isComplexLieSubgroup_complexSpanIntegralSubgroup (E := E) hK
  let _ := hKstar.chartedSpace
  let _ := hKstar.lieGroup
  let _ : ConnectedSpace Kstar := connectedSpace_complexSpanIntegralSubgroup K
  let _ : IsMulCommutative Kstar :=
    isMulCommutative_complexSpanIntegralSubgroup_of_isMulCommutative K
  let _ : AlgebraicGeometry.IsSteinManifold hKstar.modelSubmodule Kstar := hKstar.isSteinManifold
  have hMK_bot : morimotoSubgroup hKstar.modelSubmodule Kstar = ⊥ :=
    morimotoSubgroup_eq_bot_of_isSteinManifold hKstar.modelSubmodule Kstar
  let hMK := isComplexLieSubgroup_morimotoSubgroup (E := hKstar.modelSubmodule) (G := Kstar)
  let _ := hMK.chartedSpace
  let _ : Subsingleton (morimotoSubgroup hKstar.modelSubmodule Kstar) :=
    ⟨fun x y ↦ Subtype.ext <| by
      have hx : x.1 ∈ (⊥ : Subgroup Kstar) := hMK_bot ▸ x.2
      have hy : y.1 ∈ (⊥ : Subgroup Kstar) := hMK_bot ▸ y.2
      rw [Subgroup.mem_bot] at hx hy; exact hx.trans hy.symm⟩
  obtain ⟨a, b, ⟨eMor⟩⟩ :=
    morimoto_abelian_decomposition (E := hKstar.modelSubmodule) (A := Kstar)
  let eDropM : ComplexLieEquiv ((hMK.modelSubmodule × (Fin a → ℂ)) × (Fin b → ℂ))
      ((morimotoSubgroup hKstar.modelSubmodule Kstar × (Fin a → ℂˣ)) × Multiplicative (Fin b → ℂ))
      ((Fin a → ℂ) × (Fin b → ℂ)) ((Fin a → ℂˣ) × Multiplicative (Fin b → ℂ)) :=
    (complexLieEquivProdSubsingletonLeft
      (E' := hMK.modelSubmodule) (G' := morimotoSubgroup hKstar.modelSubmodule Kstar)
      (E := Fin a → ℂ) (G := Fin a → ℂˣ)).prodCongr ComplexLieEquiv.refl
  let eAB := eMor.trans eDropM
  have hfin_eq : Module.finrank ℂ hKstar.modelSubmodule = a + b := by
    have hf := finrank_eq_of_complexLieEquiv eAB
    simpa [Module.finrank_prod, Module.finrank_fin_fun] using hf
  have hfin_sub : Module.finrank ℂ hKstar.modelSubmodule =
      Module.finrank ℂ (complexSpanLieSubalgebra E G K) := by
    let castE := (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).toLinearEquiv
    have hmap : hKstar.modelSubmodule =
        (complexSpanLieSubalgebra E G K).toSubmodule.map castE.toLinearMap := by
      ext v
      rw [IsComplexLieSubgroup.mem_modelSubmodule_iff, ← LieSubalgebra.mem_toSubmodule,
        hKstar_sub, Submodule.mem_map]
      exact ⟨fun hv ↦ ⟨castE.symm v, hv, castE.apply_symm_apply v⟩,
        fun ⟨u, hu, huv⟩ ↦ huv ▸ (castE.symm_apply_apply u).symm ▸ hu⟩
    rw [hmap]
    exact LinearEquiv.finrank_map_eq castE (complexSpanLieSubalgebra E G K).toSubmodule
  have hdim : a + b ≤ Module.finrank ℝ (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) K) :=
    hfin_eq ▸ hfin_sub ▸ finrank_complexSpanLieSubalgebra_le K
  obtain ⟨hb0, _⟩ :=
    eq_zero_and_eq_finrank_of_isCompact_pi_units_prod_multiplicative hKstar eAB hKKstar
      hK.isCompact hdim
  have hcirc := image_fst_eq_unitCircle_of_isCompact_pi_units_prod_multiplicative hKstar eAB
    hKKstar hK.isCompact hdim
  subst hb0
  let eU : ComplexLieEquiv hKstar.modelSubmodule Kstar (Fin a → ℂ) (Fin a → ℂˣ) :=
    eAB.trans (complexLieEquivProdSubsingletonRight
      (E := Fin a → ℂ) (G := Fin a → ℂˣ)
      (E' := Fin 0 → ℂ) (G' := Multiplicative (Fin 0 → ℂ)))
  have hlin : IsComplexLinearLieGroup hKstar.modelSubmodule Kstar :=
    eU.isComplexLinearLieGroup_iff.mpr (isComplexLinearLieGroup_pi_units_complex a)
  refine ⟨hKstar, a, hlin, eU, ?_⟩
  have hhom_eq : eU.toMulEquiv.toMonoidHom =
      (MonoidHom.fst (Fin a → ℂˣ) (Multiplicative (Fin 0 → ℂ))).comp
        eAB.toMulEquiv.toMonoidHom := by
    ext x i
    simp [eU]
  rwa [hhom_eq]

end SteinTorusComplexification

/-! ### 3. Ruling out `Lin_ℂ(G) ≃ Multiplicative ℂ` (`main.tex` lines 167--187) -/

section CoreContradiction

/-- Core contradiction step in Theorem 1 (`main.tex` lines 167--187): no connected
finite-dimensional complex analytic Lie group `G` with solvable complex Lie algebra has
`complexLinearizer E G` biholomorphically isomorphic to `Multiplicative ℂ`. -/
theorem not_nonempty_complexLieEquiv_linearizer_multiplicative_complex {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [ConnectedSpace G] [LieAlgebra.IsSolvable (GroupLieAlgebra 𝓘(ℂ, E) G)] :
    let hΛ := isComplexLieSubgroup_complexLinearizer (E := E) (G := G)
    let _ := hΛ.chartedSpace
    ¬ Nonempty
      (ComplexLieEquiv hΛ.modelSubmodule (complexLinearizer E G) ℂ (Multiplicative ℂ)) := by
  let Λ := complexLinearizer E G
  let hΛ := isComplexLieSubgroup_complexLinearizer (E := E) (G := G)
  let _ := hΛ.chartedSpace
  let _ := hΛ.lieGroup
  dsimp only
  rintro ⟨eLin⟩
  let E₁ := E ⧸ hΛ.modelSubmodule
  let G₁ := G ⧸ Λ
  let _ := hΛ.quotientChartedSpace
  let _ := hΛ.quotientLieGroup
  let σ : G →* G₁ := QuotientGroup.mk' Λ
  have hσ_holo : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E₁) σ := hΛ.mdifferentiable_quotientMk
  let _ : ConnectedSpace G₁ := (QuotientGroup.mk'_surjective Λ).connectedSpace hσ_holo.continuous
  let _ : ConnectedSpace Λ :=
    (eLin.toHomeomorph.trans
      ⟨Multiplicative.toAdd, continuous_toAdd, continuous_ofAdd⟩).connectedSpace_iff.mpr
      inferInstance
  have hG₁_lin : IsComplexLinearLieGroup E₁ G₁ :=
    hilgert_neeb_quotient_linearizer_isComplexLinear (E := E) (G := G)
  -- Step 1 (`main.tex` lines 174--175): Both `G` and `G₁` are Stein manifolds.
  have hMG_bot : morimotoSubgroup E G = ⊥ := by
    rw [eq_bot_iff]
    intro m hm
    rw [Subgroup.mem_bot]
    let hM := isComplexLieSubgroup_morimotoSubgroup (E := E) (G := G)
    let _ := hM.chartedSpace
    have hM_le : morimotoSubgroup E G ≤ Λ := morimotoSubgroup_le_complexLinearizer
    let inc : morimotoSubgroup E G → Λ := fun x ↦ ⟨x.1, hM_le x.2⟩
    have hinc_holo : MDifferentiable 𝓘(ℂ, hM.modelSubmodule) 𝓘(ℂ, hΛ.modelSubmodule) inc :=
      hΛ.mdifferentiable_into_iff.mpr hM.mdifferentiable_subtypeVal
    let coord : morimotoSubgroup E G → ℂ := fun x ↦ Multiplicative.toAdd (eLin (inc x))
    have hcoord_holo : MDifferentiable 𝓘(ℂ, hM.modelSubmodule) 𝓘(ℂ, ℂ) coord :=
      mdifferentiable_toAdd.comp (eLin.mdifferentiable.comp hinc_holo)
    obtain ⟨_, hMconst⟩ := morimoto_connected_and_holomorphic_const (E := E) (G := G)
    have hconst := hMconst coord hcoord_holo ⟨m, hm⟩
    have h1 : coord 1 = 0 := by simp [coord, inc]
    have he0 : eLin ⟨m, hM_le hm⟩ = 1 :=
      Multiplicative.toAdd.injective (hconst.trans h1)
    exact congrArg Subtype.val (eLin.injective (he0.trans (map_one eLin).symm))
  let _ : AlgebraicGeometry.IsSteinManifold E G := by
    let hM := isComplexLieSubgroup_morimotoSubgroup (E := E) (G := G)
    let hB := isComplexLieSubgroup_bot (E := E) (G := G)
    let _ := hM.quotientChartedSpace
    let _ := hB.quotientChartedSpace
    let _ : AlgebraicGeometry.IsSteinManifold (E ⧸ hM.modelSubmodule) (G ⧸ morimotoSubgroup E G) :=
      morimoto_quotient_isSteinManifold (E := E) (G := G)
    exact AlgebraicGeometry.isSteinManifold_of_complexLieEquiv
      (((complexLieEquivQuotientOfEq hM hB hMG_bot).trans
        (complexLieEquivQuotientBot (E := E) (G := G))).symm)
  have hMG₁_bot : morimotoSubgroup E₁ G₁ = ⊥ :=
    eq_bot_iff.mpr ((morimotoSubgroup_le_complexLinearizer (E := E₁) (G := G₁)).trans
      (le_of_eq (complexLinearizer_quotient_self_eq_bot (E := E) (G := G))))
  let _ : AlgebraicGeometry.IsSteinManifold E₁ G₁ := by
    let hM₁ := isComplexLieSubgroup_morimotoSubgroup (E := E₁) (G := G₁)
    let hB₁ := isComplexLieSubgroup_bot (E := E₁) (G := G₁)
    let _ := hM₁.quotientChartedSpace
    let _ := hB₁.quotientChartedSpace
    let _ : AlgebraicGeometry.IsSteinManifold
        (E₁ ⧸ hM₁.modelSubmodule) (G₁ ⧸ morimotoSubgroup E₁ G₁) :=
      morimoto_quotient_isSteinManifold (E := E₁) (G := G₁)
    exact AlgebraicGeometry.isSteinManifold_of_complexLieEquiv
      (((complexLieEquivQuotientOfEq hM₁ hB₁ hMG₁_bot).trans
        (complexLieEquivQuotientBot (E := E₁) (G := G₁))).symm)
  -- Step 2 (`main.tex` line 167): Maximal compact tori `K ≤ G` and `K₁ = σ(K) ≤ G₁`.
  have _ : LieAlgebra.IsSolvable (GroupLieAlgebra 𝓘(ℂ, E) G ⧸ hΛ.complexLieIdeal) :=
    hΛ.complexLieIdeal.surjective_mkQ.lieAlgebra_isSolvable
  have hG₁_solv : LieAlgebra.IsSolvable (GroupLieAlgebra 𝓘(ℂ, E₁) G₁) :=
    (LieAlgebra.solvable_iff_equiv_solvable hΛ.quotientLieAlgebraEquiv).mp inferInstance
  obtain ⟨⟨K, hK⟩, hK_props⟩ := hilgert_neeb_exists_isMaximalCompactSubgroup (E := E) (G := G)
  let _ : ConnectedSpace K := (hK_props K hK).1
  let _ : IsMulCommutative K := (hK_props K hK).2 inferInstance
  let K₁ : Subgroup G₁ := K.map σ
  have hK₁ : IsMaximalCompactSubgroup K₁ :=
    hilgert_neeb_isMaximalCompactSubgroup_map_quotientMk hΛ hK
  obtain ⟨_, hK₁_props⟩ := hilgert_neeb_exists_isMaximalCompactSubgroup (E := E₁) (G := G₁)
  let _ : ConnectedSpace K₁ := (hK₁_props K₁ hK₁).1
  let _ : IsMulCommutative K₁ := (hK₁_props K₁ hK₁).2 hG₁_solv
  let _ := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
  let eK : K ≃ₜ* K₁ :=
    continuousMulEquivMapOfKerMultiplicativeComplex hΛ eLin hK.isCompact
  have hspan_map : (complexSpanIntegralSubgroup E G K).map σ =
      complexSpanIntegralSubgroup E₁ G₁ K₁ :=
    map_complexSpanIntegralSubgroup_eq σ hσ_holo hK.isClosed eK
      (continuousMulEquivMapOfKerMultiplicativeComplex_apply hΛ eLin hK.isCompact)
  -- Step 3 (`main.tex` lines 177--179): `K*` is complex-linear and `σ` is injective on `K*`.
  obtain ⟨hKstar, a, hKstar_lin, eU, hcirc⟩ :=
    stein_torus_complexSpan_structure (E := E) (G := G) hK
  obtain ⟨hK₁star, a₁, _, eU₁, hcirc₁⟩ :=
    stein_torus_complexSpan_structure (E := E₁) (G := G₁) hK₁
  let _ := hKstar.chartedSpace
  let _ := hKstar.lieGroup
  let _ := hK₁star.chartedSpace
  let _ := hK₁star.lieGroup
  let σKstar : complexSpanIntegralSubgroup E G K →* complexSpanIntegralSubgroup E₁ G₁ K₁ :=
    { toFun := fun x ↦ ⟨σ x.1, hspan_map ▸ Subgroup.mem_map_of_mem σ x.2⟩
      map_one' := Subtype.ext (by
        dsimp only
        rw [OneMemClass.coe_one, OneMemClass.coe_one]
        exact map_one σ)
      map_mul' := fun x y ↦ Subtype.ext (by
        dsimp only
        rw [Subgroup.coe_mul, Subgroup.coe_mul]
        exact map_mul σ x.1 y.1) }
  have hσKstar_holo : MDifferentiable 𝓘(ℂ, hKstar.modelSubmodule)
      𝓘(ℂ, hK₁star.modelSubmodule) σKstar :=
    hK₁star.mdifferentiable_into_iff.mpr (hσ_holo.comp hKstar.mdifferentiable_subtypeVal)
  let φ : (Fin a → ℂˣ) →* (Fin a₁ → ℂˣ) :=
    (eU₁.toMulEquiv.toMonoidHom.comp σKstar).comp eU.symm.toMulEquiv.toMonoidHom
  have hφ_apply (u : Fin a → ℂˣ) : φ u = eU₁ (σKstar (eU.symm u)) := rfl
  have hφ_holo : MDifferentiable 𝓘(ℂ, Fin a → ℂ) 𝓘(ℂ, Fin a₁ → ℂ) φ :=
    eU₁.mdifferentiable.comp (hσKstar_holo.comp eU.mdifferentiable_symm)
  have hKKstar : K ≤ complexSpanIntegralSubgroup E G K :=
    le_complexSpanIntegralSubgroup_of_isCompact_connected_comm hK.isCompact
  have hK₁K₁star : K₁ ≤ complexSpanIntegralSubgroup E₁ G₁ K₁ :=
    le_complexSpanIntegralSubgroup_of_isCompact_connected_comm hK₁.isCompact
  have hφ_maps : Set.MapsTo φ { u : Fin a → ℂˣ | ∀ i, ‖(u i : ℂ)‖ = 1 }
      { u : Fin a₁ → ℂˣ | ∀ i, ‖(u i : ℂ)‖ = 1 } := by
    rw [← hcirc, ← hcirc₁]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨σKstar x, Subgroup.mem_map_of_mem _ hx, ?_⟩
    change eU₁ (σKstar x) = φ (eU x)
    rw [hφ_apply, eU.symm_apply_apply]
  have hφ_injOn : Set.InjOn φ { u : Fin a → ℂˣ | ∀ i, ‖(u i : ℂ)‖ = 1 } := by
    rw [← hcirc]
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hφ_eq
    change φ (eU x₁) = φ (eU x₂) at hφ_eq
    rw [hφ_apply, hφ_apply, eU.symm_apply_apply, eU.symm_apply_apply] at hφ_eq
    have hσ_eq : σ x₁.1 = σ x₂.1 := congrArg Subtype.val (eU₁.injective hφ_eq)
    have heK_eq : eK ⟨x₁.1, hx₁⟩ = eK ⟨x₂.1, hx₂⟩ := Subtype.ext (by
      rw [continuousMulEquivMapOfKerMultiplicativeComplex_apply,
        continuousMulEquivMapOfKerMultiplicativeComplex_apply]
      exact hσ_eq)
    have hx_eq : x₁ = x₂ :=
      Subtype.ext (congrArg (Subtype.val : K → G) (eK.injective heK_eq))
    exact congrArg eU hx_eq
  have hφ_surj : Function.Surjective φ := fun v ↦ by
    have hσ_surj : (eU₁.symm v).1 ∈ (complexSpanIntegralSubgroup E G K).map σ :=
      hspan_map.symm ▸ (eU₁.symm v).2
    rcases Subgroup.mem_map.mp hσ_surj with ⟨x, hx, hσx⟩
    refine ⟨eU ⟨x, hx⟩, ?_⟩
    have hsub : σKstar ⟨x, hx⟩ = eU₁.symm v := Subtype.ext hσx
    rw [hφ_apply, eU.symm_apply_apply, hsub, eU₁.apply_symm_apply]
  have hφ_mf_inj := injective_mfderiv_of_holomorphic_injOn_circle φ hφ_holo hφ_maps hφ_injOn
  have ha_le : a ≤ a₁ := by
    let eLie := tangentSpaceCastModel 𝓘(ℂ, Fin a → ℂ) (1 : Fin a → ℂˣ)
    let eLie₁ := tangentSpaceCastModel 𝓘(ℂ, Fin a₁ → ℂ) (1 : Fin a₁ → ℂˣ)
    let L : (Fin a → ℂ) →ₗ[ℂ] (Fin a₁ → ℂ) :=
      eLie₁.toLinearMap.comp ((mfderiv 𝓘(ℂ, Fin a → ℂ) 𝓘(ℂ, Fin a₁ → ℂ) φ 1).toLinearMap.comp
        eLie.symm.toLinearMap)
    have hLinj : Function.Injective L :=
      eLie₁.injective.comp (hφ_mf_inj.comp eLie.symm.injective)
    simpa [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hLinj
  have ha₁_le : a₁ ≤ a := by
    let eLie := tangentSpaceCastModel 𝓘(ℂ, Fin a → ℂ) (1 : Fin a → ℂˣ)
    let eLie₁ := tangentSpaceCastModel 𝓘(ℂ, Fin a₁ → ℂ) (1 : Fin a₁ → ℂˣ)
    let dφ := complexLieHomOfHolomorphic φ hφ_holo
    let L : (Fin a → ℂ) →ₗ[ℂ] (Fin a₁ → ℂ) :=
      eLie₁.toLinearMap.comp (dφ.toLinearMap.comp eLie.symm.toLinearMap)
    have hLsurj : Function.Surjective L := by
      let _ : LieGroup 𝓘(ℝ, Fin a → ℂ) ∞ (Fin a → ℂˣ) := lieGroup_real_infty
      let _ : FiniteDimensional ℝ (Fin a → ℂ) := Module.Finite.trans ℂ _
      let _ := t2Space_of_complexLieGroup (E := Fin a → ℂ) (n := ω) (G := Fin a → ℂˣ)
      let _ : BoundarylessManifold 𝓘(ℝ, Fin a → ℂ) (Fin a → ℂˣ) :=
        ContMDiffMul.boundarylessManifold
      suffices hbasis : ∀ j : Fin a₁,
          (fun k : Fin a₁ ↦ if k = j then (1 : ℂ) else 0) ∈ LinearMap.range L by
        intro w
        have hmem : (∑ j : Fin a₁, w j •
            (fun k : Fin a₁ ↦ if k = j then (1 : ℂ) else 0)) ∈ LinearMap.range L :=
          Submodule.sum_mem _ fun j _ ↦ (LinearMap.range L).smul_mem (w j) (hbasis j)
        have hsum : (∑ j : Fin a₁, w j •
            (fun k : Fin a₁ ↦ if k = j then (1 : ℂ) else 0)) = w := by
          ext k; simp
        rwa [hsum] at hmem
      intro j
      classical
      let _ := t2Space_of_complexLieGroup (E := E₁) (n := ω) (G := G₁)
      let γ₁ : Multiplicative ℝ → K₁ := fun t ↦
        let u : Fin a₁ → ℂˣ := complexLieExp (E := Fin a₁ → ℂ) (G := Fin a₁ → ℂˣ)
          (eLie₁.symm (fun k ↦
            if k = j then ((Multiplicative.toAdd t : ℝ) : ℂ) * Complex.I else 0))
        have hu_S : u ∈ ({ w : Fin a₁ → ℂˣ | ∀ i, ‖(w i : ℂ)‖ = 1 } : Set _) := fun i ↦ by
          dsimp only [u]; rw [complexLieExp_pi_units_val, Complex.norm_exp]
          by_cases hij : i = j <;> simp [hij]
        have hu_map : u ∈ ((K₁.comap (complexSpanIntegralSubgroup E₁ G₁ K₁).subtype).map
            eU₁.toMulEquiv.toMonoidHom : Set _) := hcirc₁ ▸ hu_S
        ⟨(eU₁.symm u).1, by
          rcases hu_map with ⟨y, hy, hyu⟩
          have hy_eq : y = eU₁.symm u := eU₁.injective (hyu.trans (eU₁.apply_symm_apply u).symm)
          exact hy_eq ▸ hy⟩
      have hγ₁_val (t : Multiplicative ℝ) :
          eU₁ ⟨(γ₁ t).1, hK₁K₁star (γ₁ t).2⟩ =
            complexLieExp (E := Fin a₁ → ℂ) (G := Fin a₁ → ℂˣ)
              (eLie₁.symm (fun k ↦
                if k = j then ((Multiplicative.toAdd t : ℝ) : ℂ) * Complex.I else 0)) := by
        dsimp only [γ₁]
        exact eU₁.apply_symm_apply _
      have hγ₁_cont : Continuous γ₁ := by
        refine (hK₁.isClosed.isClosedEmbedding_subtypeVal.isInducing.continuous_iff.mpr ?_)
        change Continuous (fun t : Multiplicative ℝ ↦
          (eU₁.symm (complexLieExp (E := Fin a₁ → ℂ) (G := Fin a₁ → ℂˣ)
            (eLie₁.symm (fun k ↦
              if k = j then ((Multiplicative.toAdd t : ℝ) : ℂ) * Complex.I else 0))) : G₁))
        refine continuous_subtype_val.comp (eU₁.mdifferentiable_symm.continuous.comp ?_)
        refine (mdifferentiable_complexLieExp
          (E := Fin a₁ → ℂ) (G := Fin a₁ → ℂˣ)).continuous.comp ?_
        refine eLie₁.symm.continuous.comp (continuous_pi fun k ↦ ?_)
        by_cases hkj : k = j
        · simp only [hkj, ↓reduceIte]
          exact (Complex.continuous_ofReal.comp continuous_toAdd).mul continuous_const
        · simp only [hkj, ↓reduceIte]; exact continuous_const
      let γ_hom : ContinuousMonoidHom (Multiplicative ℝ) (Fin a → ℂˣ) :=
        { toFun := fun t ↦ eU ⟨(eK.symm (γ₁ t)).1, hKKstar (eK.symm (γ₁ t)).2⟩
          map_one' := by
            have h1 : γ₁ 1 = 1 := Subtype.ext <| by
              have hv := hγ₁_val 1
              simp only [toAdd_one, Complex.ofReal_zero, zero_mul, ite_self] at hv
              have he0 : complexLieExp (E := Fin a₁ → ℂ) (G := Fin a₁ → ℂˣ)
                  (eLie₁.symm (fun _ ↦ 0)) = 1 := by
                rw [show (fun _ : Fin a₁ ↦ (0 : ℂ)) = 0 from rfl, map_zero, complexLieExp_zero]
              exact congrArg (fun z : complexSpanIntegralSubgroup E₁ G₁ K₁ ↦ z.1)
                (eU₁.injective (hv.trans (he0.trans (map_one eU₁).symm)))
            rw [h1, map_one]; exact map_one eU
          map_mul' := fun s t ↦ by
            have hm : γ₁ (s * t) = γ₁ s * γ₁ t := Subtype.ext <| by
              have hst := hγ₁_val (s * t)
              have hs := hγ₁_val s
              have ht := hγ₁_val t
              let vs : Fin a₁ → ℂ := fun k ↦
                if k = j then ((Multiplicative.toAdd s : ℝ) : ℂ) * Complex.I else 0
              let vt : Fin a₁ → ℂ := fun k ↦
                if k = j then ((Multiplicative.toAdd t : ℝ) : ℂ) * Complex.I else 0
              have hv_sum : (fun k : Fin a₁ ↦ if k = j then
                  ((Multiplicative.toAdd (s * t) : ℝ) : ℂ) * Complex.I else 0) = vs + vt := by
                ext k; by_cases hkj : k = j <;> simp [vs, vt, hkj, toAdd_mul, add_mul]
              have hexp_mul : complexLieExp (E := Fin a₁ → ℂ) (G := Fin a₁ → ℂˣ)
                  (eLie₁.symm (vs + vt)) =
                  complexLieExp (eLie₁.symm vs) * complexLieExp (eLie₁.symm vt) := by
                ext k
                change (complexLieExp (eLie₁.symm (vs + vt)) k : ℂ) =
                  (complexLieExp (eLie₁.symm vs) k : ℂ) *
                    (complexLieExp (eLie₁.symm vt) k : ℂ)
                rw [complexLieExp_pi_units_val, complexLieExp_pi_units_val,
                  complexLieExp_pi_units_val, Pi.add_apply, Complex.exp_add]
              rw [hv_sum, hexp_mul, ← hs, ← ht, ← map_mul] at hst
              exact congrArg (fun z : complexSpanIntegralSubgroup E₁ G₁ K₁ ↦ z.1)
                (eU₁.injective hst)
            rw [hm, map_mul]
            have hsub_mul : (⟨(eK.symm (γ₁ s) * eK.symm (γ₁ t)).1,
                hKKstar (eK.symm (γ₁ s) * eK.symm (γ₁ t)).2⟩ :
                  complexSpanIntegralSubgroup E G K) =
                ⟨(eK.symm (γ₁ s)).1, hKKstar (eK.symm (γ₁ s)).2⟩ *
                  ⟨(eK.symm (γ₁ t)).1, hKKstar (eK.symm (γ₁ t)).2⟩ :=
              Subtype.ext rfl
            rw [hsub_mul]
            exact map_mul eU _ _
          continuous_toFun := eU.mdifferentiable.continuous.comp
            ((continuous_subtype_val.comp (eK.symm.continuous.comp hγ₁_cont)).subtype_mk _) }
      obtain ⟨D, hD_eq⟩ := oneParameterSubgroup_surjective (I := 𝓘(ℝ, Fin a → ℂ)) γ_hom
      let rA := realificationDerivationEquiv (E := Fin a → ℂ) (G := Fin a → ℂˣ)
      let v₀ : Fin a → ℂ := eLie (rA.symm D)
      have hφ_curve (t : ℝ) : φ (complexLieExp (eLie.symm ((t : ℂ) • v₀))) =
          complexLieExp (eLie₁.symm (fun k ↦ if k = j then (t : ℂ) * Complex.I else 0)) := by
        have ht1 := congrArg (fun ψ : ContinuousMonoidHom (Multiplicative ℝ) (Fin a → ℂˣ) ↦
          ψ (Multiplicative.ofAdd t)) hD_eq
        rw [oneParameterSubgroup_apply] at ht1
        have hexp_eq : lieExp (I := 𝓘(ℝ, Fin a → ℂ)) (t • D) =
            complexLieExp (eLie.symm ((t : ℂ) • v₀)) := by
          rw [complexLieExp_def, map_smul, eLie.symm_apply_apply,
            show (t : ℂ) • rA.symm D = t • rA.symm D from (algebraMap_smul ℂ t _).symm,
            map_smul, rA.apply_symm_apply]
        rw [← hexp_eq, ht1]
        have hσ_app : σKstar ⟨(eK.symm (γ₁ (Multiplicative.ofAdd t))).1,
            hKKstar (eK.symm (γ₁ (Multiplicative.ofAdd t))).2⟩ =
            ⟨(γ₁ (Multiplicative.ofAdd t)).1, hK₁K₁star (γ₁ (Multiplicative.ofAdd t)).2⟩ := by
          apply Subtype.ext
          change σ (eK.symm (γ₁ (Multiplicative.ofAdd t))).1 = (γ₁ (Multiplicative.ofAdd t)).1
          have heK := eK.apply_symm_apply (γ₁ (Multiplicative.ofAdd t))
          exact (continuousMulEquivMapOfKerMultiplicativeComplex_apply hΛ eLin hK.isCompact
            _).symm.trans (congrArg Subtype.val heK)
        change φ (eU ⟨(eK.symm (γ₁ (Multiplicative.ofAdd t))).1,
          hKKstar (eK.symm (γ₁ (Multiplicative.ofAdd t))).2⟩) = _
        rw [hφ_apply, eU.symm_apply_apply, hσ_app, hγ₁_val]
        rfl
      refine ⟨(-Complex.I) • v₀, ?_⟩
      ext k
      have hval_t (t : ℝ) : Complex.exp ((t : ℂ) * L v₀ k) =
          Complex.exp (if k = j then (t : ℂ) * Complex.I else 0) := by
        have hc := congrArg (fun u : Fin a₁ → ℂˣ ↦ (u k : ℂ)) (hφ_curve t)
        have hlhs : (φ (complexLieExp (eLie.symm ((t : ℂ) • v₀))) k : ℂ) =
            Complex.exp ((t : ℂ) * L v₀ k) := by
          have hm := map_complexLieExp_hom φ hφ_holo (eLie.symm ((t : ℂ) • v₀))
          have hd : dφ (eLie.symm ((t : ℂ) • v₀)) = eLie₁.symm ((t : ℂ) • L v₀) := by
            rw [map_smul, map_smul, map_smul]
            congr 1
          rw [hm, hd, complexLieExp_pi_units_val, Pi.smul_apply, smul_eq_mul]
        rw [hlhs, complexLieExp_pi_units_val] at hc
        exact hc
      let target : ℂ := if k = j then Complex.I else 0
      have hLv₀ : L v₀ k = target := by
        by_contra hne
        let δ : ℂ := L v₀ k - target
        have hnorm_pos : 0 < ‖δ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        let t₀ : ℝ := ‖δ‖⁻¹
        have hite_eq : (if k = j then (t₀ : ℂ) * Complex.I else 0) = (t₀ : ℂ) * target := by
          by_cases hkj : k = j <;> simp [target, hkj]
        have hexp1 : Complex.exp ((t₀ : ℂ) * δ) = 1 := by
          rw [show (t₀ : ℂ) * δ = (t₀ : ℂ) * L v₀ k - (t₀ : ℂ) * target from mul_sub _ _ _,
            Complex.exp_sub, hval_t t₀, hite_eq, div_self (Complex.exp_ne_zero _)]
        obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp1
        have hnorm := congrArg norm hm
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
          inv_mul_cancel₀ hnorm_pos.ne', norm_mul, norm_mul, norm_mul, Complex.norm_intCast,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          Complex.norm_I, mul_one] at hnorm
        rcases eq_or_ne m 0 with rfl | hm0
        · norm_num at hnorm
        · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
          nlinarith [Real.pi_gt_three]
      rw [map_smul, Pi.smul_apply, smul_eq_mul, hLv₀]
      by_cases hkj : k = j <;> simp [target, hkj]
    have h1 := LinearMap.finrank_range_le L
    rw [LinearMap.range_eq_top.mpr hLsurj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at h1
    exact h1
  have ha_eq : a = a₁ := le_antisymm ha_le ha₁_le
  subst ha_eq
  have hφ_mf_surj : Function.Surjective (mfderiv 𝓘(ℂ, Fin a → ℂ) 𝓘(ℂ, Fin a → ℂ) φ 1) := by
    let eLie := tangentSpaceCastModel 𝓘(ℂ, Fin a → ℂ) (1 : Fin a → ℂˣ)
    let eLie₁ := tangentSpaceCastModel 𝓘(ℂ, Fin a → ℂ) (φ 1)
    let L : (Fin a → ℂ) →ₗ[ℂ] (Fin a → ℂ) :=
      eLie₁.toLinearMap.comp ((mfderiv 𝓘(ℂ, Fin a → ℂ) 𝓘(ℂ, Fin a → ℂ) φ 1).toLinearMap.comp
        eLie.symm.toLinearMap)
    have hLinj : Function.Injective L :=
      eLie₁.injective.comp (hφ_mf_inj.comp eLie.symm.injective)
    have hLsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hLinj
    intro w
    obtain ⟨v, hv⟩ := hLsurj (eLie₁ w)
    exact ⟨eLie.symm v, eLie₁.injective hv⟩
  have hφ_surjOn : Set.SurjOn φ { u : Fin a → ℂˣ | ∀ i, ‖(u i : ℂ)‖ = 1 }
      { u : Fin a → ℂˣ | ∀ i, ‖(u i : ℂ)‖ = 1 } := by
    intro u hu
    rw [← hcirc₁] at hu
    rcases hu with ⟨y, hy, rfl⟩
    let k₀ : K := eK.symm ⟨y.1, hy⟩
    have hk_mem : eU ⟨k₀.1, hKKstar k₀.2⟩ ∈ { w : Fin a → ℂˣ | ∀ i, ‖(w i : ℂ)‖ = 1 } := by
      rw [← hcirc]
      exact ⟨⟨k₀.1, hKKstar k₀.2⟩, k₀.2, rfl⟩
    refine ⟨eU ⟨k₀.1, hKKstar k₀.2⟩, hk_mem, ?_⟩
    have hσk : σKstar ⟨k₀.1, hKKstar k₀.2⟩ = y := by
      apply Subtype.ext
      change σ (eK.symm ⟨y.1, hy⟩).1 = y.1
      exact (continuousMulEquivMapOfKerMultiplicativeComplex_apply hΛ eLin hK.isCompact
        _).symm.trans (congrArg Subtype.val (eK.apply_symm_apply ⟨y.1, hy⟩))
    rw [hφ_apply, eU.symm_apply_apply, hσk]
    rfl
  have hφ_bij : Function.Bijective φ :=
    bijective_of_holomorphic_pi_units_bij_circle φ hφ_holo hφ_mf_surj
      ⟨hφ_maps, hφ_injOn, hφ_surjOn⟩
  have hσKstar_inj : Function.Injective σKstar := fun x₁ x₂ hx ↦ by
    have h1 : φ (eU x₁) = φ (eU x₂) := by
      rw [hφ_apply, hφ_apply, eU.symm_apply_apply, eU.symm_apply_apply, hx]
    exact eU.injective (hφ_bij.1 h1)
  -- Step 4 (`main.tex` lines 181--187): Semidirect decomposition `G₁ = B₁ ⋊ K₁*` lifts to
  -- `G = B ⋊ K*`, forcing `G` to be complex-linear.
  obtain ⟨B₁, _, hB₁, _, _, hmul₁, hdisj₁⟩ :=
    hilgert_neeb_exists_semidirect_of_isComplexLinear hG₁_lin hK₁
  let B : Subgroup G := B₁.comap σ
  let hB : IsComplexLieSubgroup E B := hB₁.comap σ hσ_holo
  let _ : SimplyConnectedSpace B :=
    simplyConnectedSpace_comap_of_ker_multiplicative hΛ eLin.toContinuousMulEquiv B₁
  have hmul : ∀ g : G, ∃ b ∈ B, ∃ l ∈ complexSpanIntegralSubgroup E G K, g = b * l := fun g ↦ by
    obtain ⟨b₁, hb₁, l₁, hl₁, hgl₁⟩ := hmul₁ (σ g)
    have hl₁_map : l₁ ∈ (complexSpanIntegralSubgroup E G K).map σ := hspan_map.symm ▸ hl₁
    rcases Subgroup.mem_map.mp hl₁_map with ⟨l, hl, hσl⟩
    refine ⟨g * l⁻¹, ?_, l, hl, by group⟩
    change σ (g * l⁻¹) ∈ B₁
    rw [map_mul, map_inv, hgl₁, hσl, mul_inv_cancel_right]
    exact hb₁
  have hdisj : B ⊓ complexSpanIntegralSubgroup E G K = ⊥ := by
    rw [eq_bot_iff]
    rintro g ⟨hgB, hgK⟩
    have hσg : σ g ∈ B₁ ⊓ complexSpanIntegralSubgroup E₁ G₁ K₁ :=
      ⟨hgB, hspan_map ▸ Subgroup.mem_map_of_mem σ hgK⟩
    rw [hdisj₁, Subgroup.mem_bot] at hσg
    have hx1 : σKstar ⟨g, hgK⟩ = 1 := Subtype.ext hσg
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val (hσKstar_inj (hx1.trans (map_one _).symm)))
  have hincl_inj : Function.Injective (complexLieSubalgebra E B hB).incl := Subtype.val_injective
  have _ : LieAlgebra.IsSolvable (complexLieSubalgebra E B hB) := hincl_inj.lieAlgebra_isSolvable
  have hG_lin : IsComplexLinearLieGroup E G :=
    hilgert_neeb_isComplexLinear_of_semidirect hK hKstar hKstar_lin hB hmul hdisj
  have hΛ_bot : Λ = ⊥ := complexLinearizer_eq_bot_of_isComplexLinearLieGroup hG_lin
  have hne : eLin.symm (Multiplicative.ofAdd (1 : ℂ)) ≠ eLin.symm (Multiplicative.ofAdd 0) :=
    fun h ↦ one_ne_zero (Multiplicative.ofAdd.injective (eLin.symm.injective h))
  refine hne (Subtype.ext ?_)
  have hx1 : (eLin.symm (Multiplicative.ofAdd (1 : ℂ))).1 ∈ (⊥ : Subgroup G) := by
    rw [← hΛ_bot]; exact (eLin.symm (Multiplicative.ofAdd (1 : ℂ))).2
  have hx0 : (eLin.symm (Multiplicative.ofAdd (0 : ℂ))).1 ∈ (⊥ : Subgroup G) := by
    rw [← hΛ_bot]; exact (eLin.symm (Multiplicative.ofAdd (0 : ℂ))).2
  rw [Subgroup.mem_bot] at hx1 hx0
  exact hx1.trans hx0.symm

end CoreContradiction

/-! ### 4. Main Theorem 1 and Corollary 2 -/

section MainTheoremAndCorollary

private def complexLieEquivQuotientProdFst {E₁ G₁ E₂ G₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [TopologicalSpace G₁] [ChartedSpace E₁ G₁] [Group G₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [FiniteDimensional ℂ E₂]
    [TopologicalSpace G₂] [ChartedSpace E₂ G₂] [Group G₂] [LieGroup 𝓘(ℂ, E₂) ω G₂]
    {A : Type*} {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℂ EA]
    [FiniteDimensional ℂ EA] [TopologicalSpace A] [ChartedSpace EA A] [Group A]
    [LieGroup 𝓘(ℂ, EA) ω A]
    (e : ComplexLieEquiv EA A (E₁ × E₂) (G₁ × G₂)) :
    let π₂ : A →* G₂ := (MonoidHom.snd G₁ G₂).comp e.toMulEquiv.toMonoidHom
    let hπ₂ : MDifferentiable 𝓘(ℂ, EA) 𝓘(ℂ, E₂) π₂ :=
      mdifferentiable_snd_prodModel.comp e.mdifferentiable
    let hK := isComplexLieSubgroup_ker π₂ hπ₂
    let _ := hK.quotientChartedSpace
    ComplexLieEquiv (EA ⧸ hK.modelSubmodule) (A ⧸ π₂.ker) E₂ G₂ := by
  let π₂ : A →* G₂ := (MonoidHom.snd G₁ G₂).comp e.toMulEquiv.toMonoidHom
  have hπ₂ : MDifferentiable 𝓘(ℂ, EA) 𝓘(ℂ, E₂) π₂ :=
    mdifferentiable_snd_prodModel.comp e.mdifferentiable
  let hK := isComplexLieSubgroup_ker π₂ hπ₂
  let _ := hK.quotientChartedSpace
  let sec : G₂ →* A :=
    e.symm.toMulEquiv.toMonoidHom.comp (MonoidHom.inr G₁ G₂)
  have hsec_holo : MDifferentiable 𝓘(ℂ, E₂) 𝓘(ℂ, EA) sec :=
    e.mdifferentiable_symm.comp
      (mdifferentiable_prodMk_prodModel mdifferentiable_const mdifferentiable_id)
  let fwd : A ⧸ π₂.ker →* G₂ := QuotientGroup.kerLift π₂
  let inv : G₂ →* A ⧸ π₂.ker := (QuotientGroup.mk' π₂.ker).comp sec
  have hright (y : G₂) : fwd (inv y) = y := by
    change π₂ (e.symm (1, y)) = y
    simp [π₂]
  have hleft (q : A ⧸ π₂.ker) : inv (fwd q) = q := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective π₂.ker q
    apply QuotientGroup.eq.mpr
    rw [MonoidHom.mem_ker, map_mul, map_inv]
    have h1 : π₂ (sec (π₂ a)) = π₂ a := hright (π₂ a)
    change (π₂ (sec (π₂ a)))⁻¹ * π₂ a = 1
    rw [h1, inv_mul_cancel]
  exact
    { toFun := fwd
      invFun := inv
      left_inv := hleft
      right_inv := hright
      map_mul' := map_mul fwd
      mdifferentiable_toFun := hK.mdifferentiable_quotient_iff.mpr hπ₂
      mdifferentiable_invFun := hK.mdifferentiable_quotientMk.comp hsec_holo }

/-- **Theorem 1** (`main.tex` lines 69--72, proof lines 155--188): for every
connected finite-dimensional complex analytic Lie group `G` and its Morimoto subgroup
`M = morimotoSubgroup E G`, there exists `k : ℕ` such that `complexLinearizer E G` is
biholomorphically isomorphic to `M × (Fin k → ℂˣ)`. -/
theorem theorem1_complexLinearizer_structure {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [ConnectedSpace G] :
    let hL := isComplexLieSubgroup_complexLinearizer (E := E) (G := G)
    let hM := isComplexLieSubgroup_morimotoSubgroup (E := E) (G := G)
    let _ := hL.chartedSpace
    let _ := hM.chartedSpace
    ∃ k : ℕ, Nonempty
      (ComplexLieEquiv hL.modelSubmodule (complexLinearizer E G)
        (hM.modelSubmodule × (Fin k → ℂ))
        (morimotoSubgroup E G × (Fin k → ℂˣ))) := by
  let Λ := complexLinearizer E G
  let hΛ := isComplexLieSubgroup_complexLinearizer (E := E) (G := G)
  let hM := isComplexLieSubgroup_morimotoSubgroup (E := E) (G := G)
  let _ := hΛ.chartedSpace
  let _ := hΛ.lieGroup
  let _ := hM.chartedSpace
  let _ : ConnectedSpace Λ := prop6_connectedSpace_complexLinearizer
  have hΛ_cent : Λ ≤ Subgroup.center G := complexLinearizer_le_center
  let _ : IsMulCommutative Λ :=
    ⟨⟨fun a b ↦ Subtype.ext (by
      rw [Subgroup.coe_mul, Subgroup.coe_mul]
      exact Subgroup.mem_center_iff.mp (hΛ_cent b.2) a.1)⟩⟩
  let hM₁ := isComplexLieSubgroup_morimotoSubgroup (E := hΛ.modelSubmodule) (G := Λ)
  let _ := hM₁.chartedSpace
  obtain ⟨k, m, ⟨e₀⟩⟩ := morimoto_abelian_decomposition (E := hΛ.modelSubmodule) (A := Λ)
  rcases m with _ | m'
  · refine ⟨k, ⟨?_⟩⟩
    let eDrop := complexLieEquivProdSubsingletonRight
      (E := hM₁.modelSubmodule × (Fin k → ℂ))
      (G := morimotoSubgroup hΛ.modelSubmodule Λ × (Fin k → ℂˣ))
      (E' := Fin 0 → ℂ) (G' := Multiplicative (Fin 0 → ℂ))
    let eSwapM := (complexLieEquiv_morimotoSubgroup_linearizer (E := E) (G := G)).symm.prodCongr
      (ComplexLieEquiv.refl (E := Fin k → ℂ) (G := Fin k → ℂˣ))
    exact (e₀.trans eDrop).trans eSwapM
  · exfalso
    -- Reduce to solvable radical `R` via Theorem 4 (`main.tex` line 163).
    let R := complexSolvableRadical E G
    let hR_spec := hilgert_neeb_isComplexLieSubgroup_complexSolvableRadical (E := E) (G := G)
    let hR := hR_spec.choose
    let _ := hR.chartedSpace
    let _ := hR.lieGroup
    let _ : ConnectedSpace R := connectedSpace_complexSolvableRadical
    have hR_solv : LieAlgebra.IsSolvable (GroupLieAlgebra 𝓘(ℂ, hR.modelSubmodule) R) := by
      let dι := complexLieHomOfHolomorphic R.subtype hR.mdifferentiable_subtypeVal
      have hdι_apply (Z : GroupLieAlgebra 𝓘(ℂ, hR.modelSubmodule) R) :
          dι Z = tangentSpaceCast 𝓘(ℂ, E) (R.subtype 1) 1
            (mfderiv 𝓘(ℂ, hR.modelSubmodule) 𝓘(ℂ, E) R.subtype 1 Z) :=
        complexLieHomOfHolomorphic_apply _ _ Z
      have hdι_mem (X : GroupLieAlgebra 𝓘(ℂ, hR.modelSubmodule) R) :
          dι X ∈ LieAlgebra.radical ℂ (GroupLieAlgebra 𝓘(ℂ, E) G) := by
        rw [← LieIdeal.mem_toLieSubalgebra, ← hR_spec.choose_spec, mem_complexLieSubalgebra_iff]
        intro z
        rw [← map_smul, ← map_complexLieExp_hom R.subtype hR.mdifferentiable_subtypeVal]
        exact (complexLieExp (z • X)).2
      let φ : GroupLieAlgebra 𝓘(ℂ, hR.modelSubmodule) R →ₗ⁅ℂ⁆
          LieAlgebra.radical ℂ (GroupLieAlgebra 𝓘(ℂ, E) G) :=
        { toFun := fun X ↦ ⟨dι X, hdι_mem X⟩
          map_add' := fun X Y ↦ Subtype.ext (map_add dι X Y)
          map_smul' := fun c X ↦ Subtype.ext (map_smul dι c X)
          map_lie' := fun {X Y} ↦ Subtype.ext (dι.map_lie X Y) }
      have hφ_inj : Function.Injective φ := fun X Y hXY ↦ by
        have hd : dι X = dι Y := congrArg Subtype.val hXY
        rw [hdι_apply, hdι_apply] at hd
        exact hR.injective_mfderiv_subtypeVal 1
          ((tangentSpaceCast 𝓘(ℂ, E) (R.subtype 1) 1).injective hd)
      let _ : IsNoetherian ℂ (GroupLieAlgebra 𝓘(ℂ, E) G) := inferInstanceAs (IsNoetherian ℂ E)
      exact hφ_inj.lieAlgebra_isSolvable
    let hLR := isComplexLieSubgroup_complexLinearizer (E := hR.modelSubmodule) (G := R)
    let _ := hLR.chartedSpace
    let _ := hLR.lieGroup
    let _ := hM₁.lieGroup
    let eThm4 := theorem4_complexLieEquiv_linearizer_solvableRadical (E := E) (G := G)
    let eSucc := (ComplexLieEquiv.refl
        (E := hM₁.modelSubmodule × (Fin k → ℂ))
        (G := morimotoSubgroup hΛ.modelSubmodule Λ × (Fin k → ℂˣ))).prodCongr
      (complexLieEquivMultiplicativeFinSucc m')
    let E_N₀ := (hM₁.modelSubmodule × (Fin k → ℂ)) × (Fin m' → ℂ)
    let G_N₀ := (morimotoSubgroup hΛ.modelSubmodule Λ × (Fin k → ℂˣ)) ×
      Multiplicative (Fin m' → ℂ)
    let eAssoc : ComplexLieEquiv
        ((hM₁.modelSubmodule × (Fin k → ℂ)) × ((Fin m' → ℂ) × ℂ))
        ((morimotoSubgroup hΛ.modelSubmodule Λ × (Fin k → ℂˣ)) ×
          (Multiplicative (Fin m' → ℂ) × Multiplicative ℂ))
        (E_N₀ × ℂ) (G_N₀ × Multiplicative ℂ) :=
      { toMulEquiv := MulEquiv.prodAssoc.symm
        mdifferentiable_toFun := mdifferentiable_prodMk_prodModel
          (mdifferentiable_prodMk_prodModel mdifferentiable_fst_prodModel
            (mdifferentiable_fst_prodModel.comp mdifferentiable_snd_prodModel))
          (mdifferentiable_snd_prodModel.comp mdifferentiable_snd_prodModel)
        mdifferentiable_invFun := mdifferentiable_prodMk_prodModel
          (mdifferentiable_fst_prodModel.comp mdifferentiable_fst_prodModel)
          (mdifferentiable_prodMk_prodModel
            (mdifferentiable_snd_prodModel.comp mdifferentiable_fst_prodModel)
            mdifferentiable_snd_prodModel) }
    let eSplit : ComplexLieEquiv hLR.modelSubmodule (complexLinearizer hR.modelSubmodule R)
        (E_N₀ × ℂ) (G_N₀ × Multiplicative ℂ) :=
      ((eThm4.trans e₀).trans eSucc).trans eAssoc
    -- Quotient `R` by `N` (`main.tex` lines 163--165) so `Lin_ℂ(R ⧸ N) ≃ Multiplicative ℂ`.
    let π₂ : complexLinearizer hR.modelSubmodule R →* Multiplicative ℂ :=
      (MonoidHom.snd G_N₀ (Multiplicative ℂ)).comp eSplit.toMulEquiv.toMonoidHom
    have hπ₂ : MDifferentiable 𝓘(ℂ, hLR.modelSubmodule) 𝓘(ℂ, ℂ) π₂ :=
      mdifferentiable_snd_prodModel.comp eSplit.mdifferentiable
    let N_LR : Subgroup (complexLinearizer hR.modelSubmodule R) := π₂.ker
    let hN_LR : IsComplexLieSubgroup hLR.modelSubmodule N_LR := isComplexLieSubgroup_ker π₂ hπ₂
    let N : Subgroup R := N_LR.map (complexLinearizer hR.modelSubmodule R).subtype
    have hN_le : N ≤ complexLinearizer hR.modelSubmodule R := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2
    let _ : N.Normal := Subgroup.normal_of_le_center (hN_le.trans complexLinearizer_le_center)
    let hN : IsComplexLieSubgroup hR.modelSubmodule N := hLR.of_subgroup_map_subtype hN_LR
    let _ := hN.quotientChartedSpace
    let _ := hN.quotientLieGroup
    let _ : ConnectedSpace (R ⧸ N) :=
      (QuotientGroup.mk'_surjective N).connectedSpace hN.mdifferentiable_quotientMk.continuous
    have _ : LieAlgebra.IsSolvable
        (GroupLieAlgebra 𝓘(ℂ, hR.modelSubmodule) R ⧸ hN.complexLieIdeal) :=
      hN.complexLieIdeal.surjective_mkQ.lieAlgebra_isSolvable
    let _ : LieAlgebra.IsSolvable
        (GroupLieAlgebra 𝓘(ℂ, hR.modelSubmodule ⧸ hN.modelSubmodule) (R ⧸ N)) :=
      (LieAlgebra.solvable_iff_equiv_solvable hN.quotientLieAlgebraEquiv).mp inferInstance
    have hsub_eq : N.subgroupOf (complexLinearizer hR.modelSubmodule R) = N_LR := by
      ext x
      simp [N, Subgroup.mem_subgroupOf, Subgroup.mem_map]
    let hN_sub : IsComplexLieSubgroup hLR.modelSubmodule
        (N.subgroupOf (complexLinearizer hR.modelSubmodule R)) :=
      hN.comap (complexLinearizer hR.modelSubmodule R).subtype hLR.mdifferentiable_subtypeVal
    let _ := hN_sub.quotientChartedSpace
    let _ := hN_LR.quotientChartedSpace
    let hLQ := isComplexLieSubgroup_complexLinearizer
      (E := hR.modelSubmodule ⧸ hN.modelSubmodule) (G := R ⧸ N)
    let _ := hLQ.chartedSpace
    let eLQ : ComplexLieEquiv (hLR.modelSubmodule ⧸ hN_sub.modelSubmodule)
        (complexLinearizer hR.modelSubmodule R ⧸
          N.subgroupOf (complexLinearizer hR.modelSubmodule R))
        hLQ.modelSubmodule
        (complexLinearizer (hR.modelSubmodule ⧸ hN.modelSubmodule) (R ⧸ N)) :=
      complexLieEquivLinearizerQuotient hN hN_le
    let eLinQ := eLQ.symm.trans
      ((complexLieEquivQuotientOfEq hN_sub hN_LR hsub_eq).trans
        (complexLieEquivQuotientProdFst eSplit))
    exact not_nonempty_complexLieEquiv_linearizer_multiplicative_complex
      (E := hR.modelSubmodule ⧸ hN.modelSubmodule) (G := R ⧸ N) ⟨eLinQ⟩

/-- **Corollary 2** (`main.tex` lines 77--79): for every connected Stein
finite-dimensional complex analytic Lie group `G`, there exists `k : ℕ` such that
`complexLinearizer E G` is biholomorphically isomorphic to `(Fin k → ℂˣ)`. -/
theorem corollary2_complexLinearizer_stein (E G : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [ConnectedSpace G] [AlgebraicGeometry.IsSteinManifold E G] :
    let hL := isComplexLieSubgroup_complexLinearizer (E := E) (G := G)
    let _ := hL.chartedSpace
    ∃ k : ℕ, Nonempty
      (ComplexLieEquiv hL.modelSubmodule (complexLinearizer E G) (Fin k → ℂ) (Fin k → ℂˣ)) := by
  let hL := isComplexLieSubgroup_complexLinearizer (E := E) (G := G)
  let hM := isComplexLieSubgroup_morimotoSubgroup (E := E) (G := G)
  let _ := hL.chartedSpace
  let _ := hM.chartedSpace
  obtain ⟨k, ⟨e₁⟩⟩ := theorem1_complexLinearizer_structure (E := E) (G := G)
  have hbot : morimotoSubgroup E G = ⊥ := morimotoSubgroup_eq_bot_of_isSteinManifold E G
  let _ : Subsingleton (morimotoSubgroup E G) :=
    ⟨fun x y ↦ Subtype.ext <| by
      have hx : x.1 ∈ (⊥ : Subgroup G) := hbot ▸ x.2
      have hy : y.1 ∈ (⊥ : Subgroup G) := hbot ▸ y.2
      rw [Subgroup.mem_bot] at hx hy; exact hx.trans hy.symm⟩
  exact ⟨k, ⟨e₁.trans (complexLieEquivProdSubsingletonLeft
    (E' := hM.modelSubmodule) (G' := morimotoSubgroup E G)
    (E := Fin k → ℂ) (G := Fin k → ℂˣ))⟩⟩

end MainTheoremAndCorollary

/-! ### 5. Intended-domain instantiations -/

section IntendedDomainBenchmarks

/-- Concrete intended-domain instantiation on `GaussianComplexTorus × (Fin k → ℂˣ)`: the group is
connected and non-compact (for `k ≥ 1`) with nontrivial Morimoto subgroup, and both
`morimotoSubgroup` and `complexLinearizer` equal the compact torus factor
`GaussianComplexTorus × {1}`. -/
theorem complexLinearizer_gaussianTorus_prod_pi_units (k : ℕ) :
    complexLinearizer (ℂ × (Fin k → ℂ)) (GaussianComplexTorus × (Fin k → ℂˣ)) =
      (MonoidHom.inl GaussianComplexTorus (Fin k → ℂˣ)).range ∧
    morimotoSubgroup (ℂ × (Fin k → ℂ)) (GaussianComplexTorus × (Fin k → ℂˣ)) =
      (MonoidHom.inl GaussianComplexTorus (Fin k → ℂˣ)).range := by
  let G := GaussianComplexTorus × (Fin k → ℂˣ)
  let E := ℂ × (Fin k → ℂ)
  let inlH := MonoidHom.inl GaussianComplexTorus (Fin k → ℂˣ)
  let sndH := MonoidHom.snd GaussianComplexTorus (Fin k → ℂˣ)
  have hinl_holo : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, E) inlH :=
    mdifferentiable_prodMk_prodModel mdifferentiable_id mdifferentiable_const
  have hsnd_holo : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, Fin k → ℂ) sndH := mdifferentiable_snd_prodModel
  have hrange_eq_ker : inlH.range = sndH.ker := by
    ext ⟨t, u⟩
    simp only [inlH, sndH, MonoidHom.mem_range, MonoidHom.inl_apply, Prod.mk.injEq,
      MonoidHom.mem_ker, MonoidHom.coe_snd]
    exact ⟨fun ⟨_, _, hu⟩ ↦ hu.symm, fun hu ↦ ⟨t, rfl, hu.symm⟩⟩
  have hlin_eq : complexLinearizer E G = inlH.range := by
    refine le_antisymm ?_ ?_
    · rw [hrange_eq_ker]
      obtain ⟨n, ρ, hρ, hinj⟩ :=
        isComplexLinearLieGroup_iff.mp (isComplexLinearLieGroup_pi_units_complex k)
      intro g hg
      rw [MonoidHom.mem_ker]
      exact hinj ((mem_complexLinearizer_iff.mp hg n (ρ.comp sndH) (hρ.comp hsnd_holo)).trans
        (map_one ρ).symm)
    · rintro _ ⟨t, rfl⟩
      have ht : t ∈ complexLinearizer ℂ GaussianComplexTorus := by
        rw [complexLinearizer_eq_top_of_compact_preconnected]; trivial
      exact map_complexLinearizer_le inlH hinl_holo ⟨t, ht, rfl⟩
  refine ⟨hlin_eq, ?_⟩
  let _ : ConnectedSpace ℂˣ :=
    Function.Surjective.connectedSpace (α := ℂ)
      (f := fun z ↦ Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z))
      (fun u ↦ ⟨Complex.log (u : ℂ), Units.ext (Complex.exp_log u.ne_zero)⟩)
      (Units.isEmbedding_val₀.isInducing.continuous_iff.mpr Complex.continuous_exp)
  let _ : ConnectedSpace G :=
    inferInstanceAs (ConnectedSpace (GaussianComplexTorus × (Fin k → ℂˣ)))
  refine le_antisymm ?_ ?_
  · exact (morimotoSubgroup_le_complexLinearizer (E := E) (G := G)).trans (le_of_eq hlin_eq)
  · have hKer : IsComplexLieSubgroup E sndH.ker := isComplexLieSubgroup_ker sndH hsnd_holo
    rw [hrange_eq_ker]
    refine le_morimotoSubgroup_of_forall_mdifferentiable_const hKer ?_
    dsimp only
    let _ := hKer.chartedSpace
    intro f hf x
    let liftT : GaussianComplexTorus → sndH.ker := fun t ↦ ⟨(t, 1), rfl⟩
    have hlift_holo : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, hKer.modelSubmodule) liftT :=
      hKer.mdifferentiable_into_iff.mpr hinl_holo
    have hconst := eq_const_of_mdifferentiable_compact_preconnected (hf.comp hlift_holo) x.1.1
    have hx_eq : liftT x.1.1 = x := Subtype.ext (Prod.ext rfl (show (1 : Fin k → ℂˣ) = x.1.2 from
      x.2.symm))
    have h1_eq : liftT 1 = 1 := rfl
    rw [← hx_eq, ← h1_eq]
    exact hconst

/-- Concrete intended-domain Stein instantiation on `Multiplicative (Fin m → ℂ)` (`ℂ^m`): Corollary
2 applies to the connected pure vector Stein group `ℂ^m`, and its complex linearizer is trivial
(biholomorphic to `(ℂˣ)^0`). -/
theorem complexLinearizer_multiplicative_fin_complex_stein (m : ℕ) :
    let hL := isComplexLieSubgroup_complexLinearizer
      (E := Fin m → ℂ) (G := Multiplicative (Fin m → ℂ))
    let _ := hL.chartedSpace
    AlgebraicGeometry.IsSteinManifold (Fin m → ℂ) (Multiplicative (Fin m → ℂ)) ∧
      Nonempty (ComplexLieEquiv hL.modelSubmodule
        (complexLinearizer (Fin m → ℂ) (Multiplicative (Fin m → ℂ)))
        (Fin 0 → ℂ) (Fin 0 → ℂˣ)) := by
  let eVec : ComplexLieEquiv (Fin m → ℂ) (Multiplicative (Fin m → ℂ))
      (Fin m → ℂ) (Fin m → Multiplicative ℂ) :=
    { toFun := fun x i ↦ Multiplicative.ofAdd (Multiplicative.toAdd x i)
      invFun := fun f ↦ Multiplicative.ofAdd (fun i ↦ Multiplicative.toAdd (f i))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      mdifferentiable_toFun := mdifferentiable_pi_piFin fun i ↦ by
        have happ : Differentiable ℂ (fun g : Fin m → ℂ ↦ g i) := differentiable_apply i
        exact mdifferentiable_ofAdd.comp (happ.mdifferentiable.comp mdifferentiable_toAdd)
      mdifferentiable_invFun := mdifferentiable_ofAdd.comp
        (mdifferentiable_pi_space_iff.mpr fun i ↦
          mdifferentiable_toAdd.comp (mdifferentiable_apply_piFin i)) }
  let _ : AlgebraicGeometry.IsSteinManifold (Fin m → ℂ) (Fin m → ℂ) :=
    AlgebraicGeometry.isSteinManifold_pi_complex m
  have hStein1 : AlgebraicGeometry.IsSteinManifold ℂ (Multiplicative ℂ) := by
    let _ : AlgebraicGeometry.IsSteinManifold (Fin 1 → ℂ) (Fin 1 → ℂ) :=
      AlgebraicGeometry.isSteinManifold_pi_complex 1
    let ι : Multiplicative ℂ → (Fin 1 → ℂ) := fun z _ ↦ Multiplicative.toAdd z
    have hι_holo : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 1 → ℂ) ι :=
      mdifferentiable_pi_space_iff.mpr fun _ ↦ mdifferentiable_toAdd
    let h : Multiplicative ℂ ≃ₜ (Fin 1 → ℂ) :=
      { toFun := ι
        invFun := fun f ↦ Multiplicative.ofAdd (f 0)
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ funext fun i ↦ Subsingleton.elim (0 : Fin 1) i ▸ rfl
        continuous_toFun := continuous_pi fun _ ↦ continuous_toAdd
        continuous_invFun := continuous_ofAdd.comp (continuous_apply 0) }
    let invHom : ComplexLieEquiv ℂ (Multiplicative ℂ) (Fin 1 → ℂ) (Multiplicative (Fin 1 → ℂ)) :=
      { toFun := fun z ↦ Multiplicative.ofAdd (fun _ ↦ Multiplicative.toAdd z)
        invFun := fun f ↦ Multiplicative.ofAdd (Multiplicative.toAdd f 0)
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ Multiplicative.toAdd.injective
          (funext fun i ↦ Subsingleton.elim (0 : Fin 1) i ▸ rfl)
        map_mul' := fun _ _ ↦ rfl
        mdifferentiable_toFun := mdifferentiable_ofAdd.comp hι_holo
        mdifferentiable_invFun := by
          have happ : Differentiable ℂ (fun g : Fin 1 → ℂ ↦ g 0) := differentiable_apply 0
          exact mdifferentiable_ofAdd.comp (happ.mdifferentiable.comp mdifferentiable_toAdd) }
    exact AlgebraicGeometry.isSteinManifold_closed_holomorphic_immersion hι_holo
      h.isClosedEmbedding fun x v w hvw ↦ by
        exact invHom.injective_mfderiv x <| by
          have hm := mfderiv_comp x (mdifferentiable_ofAdd (ι x)) (hι_holo x)
          exact DFunLike.congr_fun hm v |>.trans ((congrArg _ hvw).trans
            (DFunLike.congr_fun hm w).symm)
  have hSteinVec : AlgebraicGeometry.IsSteinManifold (Fin m → ℂ) (Multiplicative (Fin m → ℂ)) := by
    have _ : AlgebraicGeometry.IsSteinManifold (Fin m → ℂ) (Fin m → Multiplicative ℂ) :=
      AlgebraicGeometry.isSteinManifold_pi fun _ ↦ hStein1
    exact AlgebraicGeometry.isSteinManifold_of_complexLieEquiv eVec
  have hlinVec : ∀ n : ℕ, IsComplexLinearLieGroup (Fin n → ℂ) (Multiplicative (Fin n → ℂ)) := by
    intro n
    induction n with
    | zero =>
      exact isComplexLinearLieGroup_iff.mpr
        ⟨0, 1, mdifferentiable_const, fun x y _ ↦ Subsingleton.elim x y⟩
    | succ n ih =>
      exact (complexLieEquivMultiplicativeFinSucc n).isComplexLinearLieGroup_iff.mpr
        (isComplexLinearLieGroup_prod ih isComplexLinearLieGroup_multiplicative_complex)
  have hbot : complexLinearizer (Fin m → ℂ) (Multiplicative (Fin m → ℂ)) = ⊥ :=
    complexLinearizer_eq_bot_of_isComplexLinearLieGroup (hlinVec m)
  let hL := isComplexLieSubgroup_complexLinearizer
    (E := Fin m → ℂ) (G := Multiplicative (Fin m → ℂ))
  let _ := hL.chartedSpace
  let _ : Subsingleton (complexLinearizer (Fin m → ℂ) (Multiplicative (Fin m → ℂ))) :=
    ⟨fun x y ↦ Subtype.ext <| by
      have hx : x.1 ∈ (⊥ : Subgroup (Multiplicative (Fin m → ℂ))) := hbot ▸ x.2
      have hy : y.1 ∈ (⊥ : Subgroup (Multiplicative (Fin m → ℂ))) := hbot ▸ y.2
      rw [Subgroup.mem_bot] at hx hy; exact hx.trans hy.symm⟩
  exact ⟨hSteinVec, ⟨complexLieEquivOfSubsingleton⟩⟩

end IntendedDomainBenchmarks

end

end Papers.arxiv_2203_04145
