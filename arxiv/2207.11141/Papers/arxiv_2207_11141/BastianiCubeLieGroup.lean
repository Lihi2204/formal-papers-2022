module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Celledoni, Helge Glöckner, Jørgen
   Riseth, Alexander Schmeding, "Deep neural networks on diffeomorphism groups for optimal shape
   reparameterization", arXiv:2207.11141 (v2), https://arxiv.org/abs/2207.11141, DOI:
   https://doi.org/10.1007/s10543-023-00989-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11141.BastianiLieGroup
public import Papers.arxiv_2207_11141.CubeDiffeos

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.StdBasis
import TauCeti.Topology.Algebra.Group.Connected

/-!
# Bastiani Fréchet Lie Group Structures on Cube Diffeomorphisms and Infinite-Dimensionality

This module formalizes the Michal–Bastiani Fréchet manifold and Fréchet Lie group structures on
cube diffeomorphism groups (`Diff([0, 1]^d)_0` and `Diff([0, 1]^d)`), the smooth Lie-subgroup
inclusions of Lemma 3.3, and infinite-dimensionality witnesses for the model Fréchet spaces.

## Main declarations

* `cubeComponentChart`, `cubeComponentChartedSpace`,
  `isSmoothFrechetManifold_cubeConnectedComponent`, `isFrechetLieGroup_cubeConnectedComponent`.
* `cubeDiffeoChart`, `cubeDiffeoChartedSpace`, `cubeDiffeoChart_one_mem_atlas`,
  `isSmoothFrechetManifold_cubeDiffeomorph`, `isFrechetLieGroup_cubeDiffeomorph`.
* `isSmooth_subtypeVal_cubeConnectedComponent`, `isSmooth_subtypeVal_boundaryFixing_cubeDiffeo`:
  Lemma 3.3 smooth Lie-subgroup inclusions into `Diff([0, 1]^d)`.
* `not_moduleFinite_boundaryVanishing_unitInterval`, `not_moduleFinite_boundaryVanishing_cube`,
  `not_moduleFinite_cubeStratifiedSmooth`: explicit infinite-dimensionality witnesses.

## Source correspondence

* `main.tex` (`arXiv:2207.11141v2`): Section 3.1 (lines 432–449) and Section 3.2 (lines 551–564,
  including Lemma 3.3 on lines 561–563).

## Formalization notes

None.
-/

public noncomputable section

open Filter Function LocallyConvex OpenPartialHomeomorph Real Set Topology UniformSpace
open scoped ContDiff Manifold NNReal Uniformity

namespace Papers.arxiv_2207_11141

universe u

section LocalHelpers

private def openPartialHomeomorphOfIsOpenEmbedding {M S : Type*} [Nonempty M]
    [TopologicalSpace M] [TopologicalSpace S] (κ : M → S) (hκ : Topology.IsOpenEmbedding κ) :
    OpenPartialHomeomorph M S where
  toFun := κ
  invFun := Function.invFun κ
  source := Set.univ
  target := Set.range κ
  map_source' _ _ := Set.mem_range_self _
  map_target' _ _ := trivial
  left_inv' x _ := Function.leftInverse_invFun hκ.injective x
  right_inv' _ hy := Function.invFun_eq hy
  open_source := isOpen_univ
  open_target := hκ.isOpen_range
  continuousOn_toFun := hκ.continuous.continuousOn
  continuousOn_invFun := by
    rw [continuousOn_iff]
    intro y hy U hU hyU
    refine ⟨κ '' U, hκ.isOpenMap U hU,
      ⟨Function.invFun κ y, hyU, Function.invFun_eq hy⟩, ?_⟩
    rintro z ⟨⟨x, hxU, rfl⟩, _⟩
    simpa [Function.leftInverse_invFun hκ.injective x] using hxU

private def compShiftLeftCLM {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E} (hΩ : IsCompact Ω)
    (hΩu : UniqueDiffOn ℝ Ω) (w : CompactSmoothMap Ω E) :
    let _ : TopologicalSpace (CompactSmoothMap Ω F) := CompactContDiffMap.topology hΩ hΩu
    CompactSmoothMap Ω F →L[ℝ] CompactSmoothMap Ω F := by
  let _ : TopologicalSpace (CompactSmoothMap Ω F) := CompactContDiffMap.topology hΩ hΩu
  let _ : TopologicalSpace (CompactSmoothMap Ω E) := CompactContDiffMap.topology hΩ hΩu
  classical
  refine
    { toFun f := compShiftTotal F Ω (f, w)
      map_add' f₁ f₂ := by
        by_cases hw : MapsTo (fun x ↦ x + w.extend x) Ω Ω
        · simp only [compShiftTotal_eq_compShift _ _ hw]; ext x; simp
        · simp only [compShiftTotal_eq_zero _ _ hw, add_zero]
      map_smul' c f := by
        by_cases hw : MapsTo (fun x ↦ x + w.extend x) Ω Ω
        · simp only [compShiftTotal_eq_compShift _ _ hw]; ext x; simp
        · simp only [compShiftTotal_eq_zero _ _ hw, smul_zero]
      cont := ?_ }
  by_cases hw : MapsTo (fun x ↦ x + w.extend x) Ω Ω
  · exact (continuousOn_compShiftTotal hΩ hΩu).comp_continuous
      ((continuous_id (X := CompactSmoothMap Ω F)).prodMk continuous_const)
      fun _ ↦ ⟨trivial, hw⟩
  · have hzero : (fun f : CompactSmoothMap Ω F ↦ compShiftTotal F Ω (f, w)) = fun _ ↦ 0 := by
      ext1 f; exact compShiftTotal_eq_zero f w hw
    rw [hzero]; exact continuous_const

private theorem compShiftLeftCLM_apply {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E} (hΩ : IsCompact Ω)
    (hΩu : UniqueDiffOn ℝ Ω) (w : CompactSmoothMap Ω E) (f : CompactSmoothMap Ω F) :
    compShiftLeftCLM hΩ hΩu w f = compShiftTotal F Ω (f, w) :=
  rfl

end LocalHelpers

/-! ### 1. Fréchet Lie Group Structures on `Diff([0, 1]^d)_0` and `Diff([0, 1]^d)` (Lemma 3.3) -/

section CubeLieGroup

/-- Global displacement chart `OpenPartialHomeomorph` on `cubeConnectedComponent e` modeled
on the Fréchet space `cubeStratifiedSmooth e`. -/
def cubeComponentChart {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) :
    let _ : TopologicalSpace (CompactSmoothDiffeomorph (cubeSet e)) := cubeDiffeoTopology ⊤ e
    let _ : TopologicalSpace (CompactSmoothMap (cubeSet e) E) :=
      CompactContDiffMap.topology (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e)
    OpenPartialHomeomorph (cubeConnectedComponent e) (cubeStratifiedSmooth e) :=
  let _ : TopologicalSpace (CompactSmoothDiffeomorph (cubeSet e)) := cubeDiffeoTopology ⊤ e
  let _ : TopologicalSpace (CompactSmoothMap (cubeSet e) E) :=
    CompactContDiffMap.topology (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e)
  openPartialHomeomorphOfIsOpenEmbedding (cubeSmoothGlobalChart e)
    (isOpenEmbedding_cubeGlobalChart e le_top)

/-- Smooth Fréchet charted-space structure on `cubeConnectedComponent e`. -/
@[instance_reducible]
def cubeComponentChartedSpace {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) :
    let _ : TopologicalSpace (CompactSmoothDiffeomorph (cubeSet e)) := cubeDiffeoTopology ⊤ e
    let _ : TopologicalSpace (CompactSmoothMap (cubeSet e) E) :=
      CompactContDiffMap.topology (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e)
    ChartedSpace (cubeStratifiedSmooth e) (cubeConnectedComponent e) :=
  let _ : TopologicalSpace (CompactSmoothDiffeomorph (cubeSet e)) := cubeDiffeoTopology ⊤ e
  let _ : TopologicalSpace (CompactSmoothMap (cubeSet e) E) :=
    CompactContDiffMap.topology (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e)
  (cubeComponentChart e).singletonChartedSpace rfl

/-- `cubeConnectedComponent e` (`Diff([0, 1]^d)_0`) is a smooth Fréchet manifold modeled on
`cubeStratifiedSmooth e`. -/
theorem isSmoothFrechetManifold_cubeConnectedComponent {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    let _ : TopologicalSpace (CompactSmoothDiffeomorph (cubeSet e)) := cubeDiffeoTopology ⊤ e
    let _ : UniformSpace (CompactSmoothMap (cubeSet e) E) :=
      compactContDiffUniformSpace (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e)
    @FrechetLie.IsSmoothFrechetManifold (cubeStratifiedSmooth e) _ _ _
      (isFrechetSpace_cubeStratifiedSubmodule e) (cubeConnectedComponent e) _
      (cubeComponentChartedSpace e) := by
  intro _ _
  have _ := completeSpace_of_equiv_fin e
  let _ := isFrechetSpace_cubeStratifiedSubmodule (m := ⊤) e
  exact isSmoothFrechetManifold_of_singletonChart (cubeComponentChart e) rfl

private theorem cubeConnectedComponent_hU_maps {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    let _ := completeSpace_of_equiv_fin e
    ∀ g ∈ Set.range (cubeSmoothGlobalChart e),
      MapsTo (fun x ↦ x + g.1.extend x) (cubeSet e) (cubeSet e) ∧
        MapsTo (fun x ↦ x + g.1.extend x) (interior (cubeSet e)) (interior (cubeSet e)) := by
  rintro _ g ⟨φ, rfl⟩
  have hφ_ext : EqOn (fun x ↦ x + (cubeSmoothGlobalChart e φ).1.extend x)
      φ.1.toCompactContDiffMap.extend (cubeSet e) := fun x hx ↦ by
    dsimp only
    rw [(cubeSmoothGlobalChart e φ).1.extend_apply_of_mem hx,
      φ.1.toCompactContDiffMap.extend_apply_of_mem hx, coe_cubeGlobalChart,
      CompactDiffeomorph.kappa_apply]; abel
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hφ_ext hx, φ.1.toCompactContDiffMap.extend_apply_of_mem hx]; exact (φ.1 ⟨x, hx⟩).2
  · rw [hφ_ext (interior_subset hx)]
    exact mapsTo_interior_of_compactDiffeomorph le_top (uniqueDiffOn_cubeSet e) φ.1 hx

private theorem cubeConnectedComponent_div_contDiffOn {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    let _ := completeSpace_of_equiv_fin e
    let _ : TopologicalSpace (CompactSmoothDiffeomorph (cubeSet e)) := cubeDiffeoTopology ⊤ e
    let _ : UniformSpace (CompactSmoothMap (cubeSet e) E) :=
      compactContDiffUniformSpace (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e)
    BastianiDiff.ContDiffOn ⊤
      (fun p : cubeStratifiedSmooth e × cubeStratifiedSmooth e ↦
        cubeSmoothGlobalChart e
          ((cubeComponentChart e).symm p.1 * ((cubeComponentChart e).symm p.2)⁻¹))
      (Set.range (cubeSmoothGlobalChart e) ×ˢ Set.range (cubeSmoothGlobalChart e)) := by
  classical
  intro _ _ _
  let Ω := cubeSet e
  have hΩ := isCompact_cubeSet e; have hΩv := convex_cubeSet e
  have hΩi := interior_cubeSet_nonempty e; have hΩu := uniqueDiffOn_cubeSet e
  have _ := isFrechetSpace_cubeStratifiedSubmodule (m := ⊤) e
  let hFS := isFrechetSpace_compactContDiffMap (m := ⊤) (F := E) hΩ hΩv hΩi
  have _ := hFS; have _ := hFS.polynormableSpace; have _ := hFS.isUniformAddGroup
  have _ : ContinuousSMul ℝ (CompactSmoothMap Ω E) := CompactContDiffMap.continuousSMul hΩ hΩu
  have _ : IsTopologicalGroup (CompactSmoothDiffeomorph Ω) := isTopologicalGroup_cubeDiffeo ⊤ e
  let S := cubeStratifiedSmooth e
  have hS : IsClosed (S : Set (CompactSmoothMap Ω E)) := isClosed_cubeStratifiedSubmodule ⊤ e
  let c := cubeComponentChart e
  let U : Set S := Set.range (cubeSmoothGlobalChart e)
  have hU_open : IsOpen U := isOpen_range_cubeGlobalChart e le_top
  have hκ_emb := isOpenEmbedding_cubeGlobalChart e le_top
  have hU_maps := cubeConnectedComponent_hU_maps e
  have hcr : ∀ y ∈ U, (cubeSmoothGlobalChart e (c.symm y)).1 = y.1 := fun y hy ↦
    congrArg Subtype.val (c.right_inv hy)
  let invMap : S → S := fun g ↦ cubeSmoothGlobalChart e (c.symm g)⁻¹
  have hinv_maps : MapsTo invMap U U := fun g _ ↦ Set.mem_range_self _
  have hinv_cont : ContinuousOn invMap U :=
    hκ_emb.continuous.comp_continuousOn (continuous_inv.comp_continuousOn c.continuousOn_invFun)
  have hinv_right : ∀ g ∈ U, ∀ x ∈ Ω,
      x + (invMap g).1.extend x + g.1.extend (x + (invMap g).1.extend x) = x := by
    rintro g hg x hxΩ
    have hx_inv : x + (invMap g).1.extend x = ((c.symm g)⁻¹.1 ⟨x, hxΩ⟩ : E) := by
      rw [(invMap g).1.extend_apply_of_mem hxΩ, coe_cubeGlobalChart,
        CompactDiffeomorph.kappa_apply]; abel
    rw [hx_inv, g.1.extend_apply_of_mem ((c.symm g)⁻¹.1 ⟨x, hxΩ⟩).2, ← hcr g hg,
      coe_cubeGlobalChart, CompactDiffeomorph.kappa_apply]; simp
  have hinv_left : ∀ g ∈ U, ∀ x ∈ Ω,
      x + g.1.extend x + (invMap g).1.extend (x + g.1.extend x) = x := by
    rintro g hg x hxΩ
    have hx_g : x + g.1.extend x = ((c.symm g).1 ⟨x, hxΩ⟩ : E) := by
      rw [g.1.extend_apply_of_mem hxΩ, ← hcr g hg, coe_cubeGlobalChart,
        CompactDiffeomorph.kappa_apply]; abel
    rw [hx_g, (invMap g).1.extend_apply_of_mem ((c.symm g).1 ⟨x, hxΩ⟩).2, coe_cubeGlobalChart,
      CompactDiffeomorph.kappa_apply]; simp [CompactDiffeomorph.inv_apply]
  have hinv_cd : BastianiDiff.ContDiffOn ⊤ invMap U :=
    bastiani_contDiffOn_inv_submodule hΩ hΩv hΩi S hS hU_open hU_maps hinv_maps hinv_cont
      hinv_right hinv_left
  have hmul_val : ∀ p ∈ U ×ˢ U,
      (cubeSmoothGlobalChart e (c.symm p.1 * (c.symm p.2)⁻¹)).1 =
        compShiftTotal E Ω (p.1.1, (invMap p.2).1) + (invMap p.2).1 := by
    intro ⟨g₁, g₂⟩ ⟨hg₁, hg₂⟩
    have hm2 := (hU_maps (invMap g₂) (hinv_maps hg₂)).1
    ext x; rw [cubeGlobalChart_mul_extend_apply, hcr g₁ hg₁]; simp only [add_apply]
    rw [compShiftTotal_eq_compShift g₁.1 (invMap g₂).1 hm2, compShift_apply]
    change (invMap g₂).1 x + g₁.1.extend (x.1 + (invMap g₂).1 x) =
      g₁.1 ⟨x.1 + (invMap g₂).1 x, _⟩ + (invMap g₂).1 x
    rw [← g₁.1.extend_coe]; abel
  have hp1 : BastianiDiff.ContDiffOn ⊤ (fun p : S × S ↦ p.1.1) (U ×ˢ U) :=
    BastianiDiff.ContDiffOn.clm
      ⟨S.subtype.comp (LinearMap.fst ℝ S S), continuous_subtype_val.comp continuous_fst⟩
  have hp2 : BastianiDiff.ContDiffOn ⊤ (fun p : S × S ↦ invMap p.2) (U ×ˢ U) :=
    hinv_cd.comp_clm (ContinuousLinearMap.snd ℝ S S) fun _ h ↦ h.2
  have hcomp := (contDiffOn_compShiftTotal_submodule hΩ hΩv hΩi S hU_open hU_maps).comp
    (hp1.prodMk hp2) (hU_open.prod hU_open) (isOpen_univ.prod hU_open)
    fun p hp ↦ ⟨trivial, hinv_maps hp.2⟩
  exact (BastianiDiff.contDiffOn_subtypeVal_iff hS (hU_open.prod hU_open)).mp
    ((hcomp.add hp2.subtypeVal).congr (hU_open.prod hU_open) hmul_val)

/-- `cubeConnectedComponent e` (`Diff([0, 1]^d)_0`) is a **Fréchet Lie group** modeled on
the closed Fréchet subspace `cubeStratifiedSmooth e` (`main.tex`, Section 3.2, Lemma 3.3). -/
theorem isFrechetLieGroup_cubeConnectedComponent {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    let _ : TopologicalSpace (CompactSmoothDiffeomorph (cubeSet e)) := cubeDiffeoTopology ⊤ e
    let _ : UniformSpace (CompactSmoothMap (cubeSet e) E) :=
      compactContDiffUniformSpace (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e)
    @FrechetLie.IsFrechetLieGroup (cubeStratifiedSmooth e) _ _ _
      (isFrechetSpace_cubeStratifiedSubmodule e) (cubeConnectedComponent e) _ _
      (cubeComponentChartedSpace e) := by
  intro _ _
  have _ := completeSpace_of_equiv_fin e
  let hCS := isFrechetSpace_cubeStratifiedSubmodule (m := ⊤) (E := E) e
  have _ : IsFrechetSpace ℝ (cubeStratifiedSmooth e) := hCS
  have _ := hCS.isUniformAddGroup
  have _ : IsTopologicalGroup (CompactSmoothDiffeomorph (cubeSet e)) :=
    isTopologicalGroup_cubeDiffeo ⊤ e
  let S := cubeStratifiedSmooth e; let c := cubeComponentChart e
  let U : Set S := Set.range (cubeSmoothGlobalChart e)
  have hU_open : IsOpen U := isOpen_range_cubeGlobalChart e le_top
  have hdiv_cd := cubeConnectedComponent_div_contDiffOn e
  let cs := cubeComponentChartedSpace e
  let csProd := FrechetLie.prodChartedSpaceDirect (E := S) (F := S)
    (cubeConnectedComponent e) (cubeConnectedComponent e)
  have hchart : ∀ a : cubeConnectedComponent e,
      @chartAt S _ (cubeConnectedComponent e) _ (cubeComponentChartedSpace e) a = c :=
    fun _ ↦ rfl
  have hcsrc : c.source = Set.univ := rfl
  refine { toIsSmoothFrechetManifold := isSmoothFrechetManifold_cubeConnectedComponent e
           isSmooth_div := FrechetLie.isSmooth_iff.mpr fun p ↦ ?_ }
  refine ⟨(continuous_fst.mul continuous_snd.inv).continuousAt, Set.univ, isOpen_univ, trivial,
    ?_, ?_⟩
  · rw [FrechetLie.prodChartedSpaceDirect_chartAt]
    simp only [OpenPartialHomeomorph.prod_source, hchart, hcsrc, Set.univ_prod_univ,
      Set.preimage_univ, Set.inter_self]
    exact subset_rfl
  rw [show (@chartAt (S × S) _ _ _ csProd p '' Set.univ) = U ×ˢ U by
    rw [FrechetLie.prodChartedSpaceDirect_chartAt]; exact singletonChart_prod_image c rfl]
  refine hdiv_cd.congr (hU_open.prod hU_open) fun q _ ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, FrechetLie.prodChartedSpaceDirect_chartAt,
    OpenPartialHomeomorph.prod_symm, OpenPartialHomeomorph.prod_apply, hchart, hchart, hchart]
  rfl

/-- Left-coset local chart at `φ₀ : CompactSmoothDiffeomorph (cubeSet e)` mapping the open
coset `φ₀ • cubeConnectedComponent e` onto `Set.range (cubeSmoothGlobalChart e)`. -/
def cubeDiffeoChart {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) (φ₀ : CompactSmoothDiffeomorph (cubeSet e)) :
    let _ : TopologicalSpace (CompactSmoothDiffeomorph (cubeSet e)) := cubeDiffeoTopology ⊤ e
    let _ : TopologicalSpace (CompactSmoothMap (cubeSet e) E) :=
      CompactContDiffMap.topology (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e)
    OpenPartialHomeomorph (CompactSmoothDiffeomorph (cubeSet e)) (cubeStratifiedSmooth e) :=
  let _ : TopologicalSpace (CompactSmoothDiffeomorph (cubeSet e)) := cubeDiffeoTopology ⊤ e
  let _ : TopologicalSpace (CompactSmoothMap (cubeSet e) E) :=
    CompactContDiffMap.topology (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e)
  let _ : IsTopologicalGroup (CompactSmoothDiffeomorph (cubeSet e)) :=
    isTopologicalGroup_cubeDiffeo ⊤ e
  let H := cubeConnectedComponent e
  let c₀ := cubeComponentChart e
  { toFun φ := @dite _ (φ₀⁻¹ * φ ∈ H) (Classical.propDecidable _)
      (fun h ↦ cubeSmoothGlobalChart e ⟨φ₀⁻¹ * φ, h⟩) (fun _ ↦ 0)
    invFun g := φ₀ * (c₀.symm g).1
    source := {φ | φ₀⁻¹ * φ ∈ H}
    target := Set.range (cubeSmoothGlobalChart e)
    map_source' φ hφ := by
      simp only [Set.mem_ofPred_eq] at hφ
      rw [@dite_eq_left _ (Classical.propDecidable _) hφ]; exact Set.mem_range_self _
    map_target' g _ := by
      simp only [Set.mem_ofPred_eq, inv_mul_cancel_left]; exact (c₀.symm g).2
    left_inv' φ hφ := by
      simp only [Set.mem_ofPred_eq] at hφ
      have hc : c₀.symm (cubeSmoothGlobalChart e ⟨φ₀⁻¹ * φ, hφ⟩) =
          ⟨φ₀⁻¹ * φ, hφ⟩ := c₀.left_inv trivial
      rw [@dite_eq_left _ (Classical.propDecidable _) hφ, hc]; exact mul_inv_cancel_left φ₀ φ
    right_inv' g hg := by
      have hc : cubeSmoothGlobalChart e (c₀.symm g) = g := c₀.right_inv hg
      have hmem : φ₀⁻¹ * (φ₀ * (c₀.symm g).1) ∈ H := by
        rw [inv_mul_cancel_left]; exact (c₀.symm g).2
      rw [@dite_eq_left _ (Classical.propDecidable _) hmem]
      convert hc using 2; apply Subtype.ext; exact inv_mul_cancel_left _ _
    open_source := (isOpen_cubeConnectedComponentOfOne ⊤ e le_top).preimage
      (continuous_const.mul continuous_id)
    open_target := isOpen_range_cubeGlobalChart e le_top
    continuousOn_toFun := by
      refine continuousOn_iff_continuous_domRestrict.mpr ?_
      have hsub : {φ | φ₀⁻¹ * φ ∈ H}.domRestrict
          (fun φ ↦ @dite _ (φ₀⁻¹ * φ ∈ H) (Classical.propDecidable _)
            (fun h ↦ cubeSmoothGlobalChart e ⟨φ₀⁻¹ * φ, h⟩) (fun _ ↦ 0)) =
          fun φ : {φ | φ₀⁻¹ * φ ∈ H} ↦
            cubeSmoothGlobalChart e ⟨φ₀⁻¹ * φ.1, φ.2⟩ := by
        ext1 φ; exact @dite_eq_left _ (Classical.propDecidable _) φ.2 _ _ _
      rw [hsub]
      exact (isOpenEmbedding_cubeGlobalChart e le_top).continuous.comp
        (Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _)
    continuousOn_invFun := (continuousOn_const.mul
      (continuous_subtype_val.comp_continuousOn c₀.continuousOn_invFun)).congr fun _ _ ↦ rfl }

private lemma cubeDiffeoChart_apply_mem {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (φ₀ φ : CompactSmoothDiffeomorph (cubeSet e))
    (h : φ₀⁻¹ * φ ∈ cubeConnectedComponent e) :
    let _ : TopologicalSpace (CompactSmoothDiffeomorph (cubeSet e)) := cubeDiffeoTopology ⊤ e
    let _ : TopologicalSpace (CompactSmoothMap (cubeSet e) E) :=
      CompactContDiffMap.topology (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e)
    cubeDiffeoChart e φ₀ φ = cubeSmoothGlobalChart e ⟨φ₀⁻¹ * φ, h⟩ := by
  intro _ _
  change @dite _ (φ₀⁻¹ * φ ∈ cubeConnectedComponent e) (Classical.propDecidable _) _ _ = _
  exact @dite_eq_left _ (Classical.propDecidable _) h _ _ _

/-- Smooth Fréchet charted-space structure on `CompactSmoothDiffeomorph (cubeSet e)` given by
the left-coset atlas of `cubeDiffeoChart e φ₀`. -/
@[instance_reducible]
def cubeDiffeoChartedSpace {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) :
    let _ : TopologicalSpace (CompactSmoothDiffeomorph (cubeSet e)) := cubeDiffeoTopology ⊤ e
    let _ : TopologicalSpace (CompactSmoothMap (cubeSet e) E) :=
      CompactContDiffMap.topology (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e)
    ChartedSpace (cubeStratifiedSmooth e) (CompactSmoothDiffeomorph (cubeSet e)) :=
  let _ : TopologicalSpace (CompactSmoothDiffeomorph (cubeSet e)) := cubeDiffeoTopology ⊤ e
  let _ : TopologicalSpace (CompactSmoothMap (cubeSet e) E) :=
    CompactContDiffMap.topology (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e)
  { atlas := Set.range (cubeDiffeoChart e)
    chartAt := cubeDiffeoChart e
    mem_chart_source φ₀ := by
      dsimp only [cubeDiffeoChart]; simp only [Set.mem_ofPred_eq, inv_mul_cancel]
      exact (cubeConnectedComponent e).one_mem
    chart_mem_atlas φ₀ := ⟨φ₀, rfl⟩ }

/-- `cubeDiffeoChart e 1` belongs to the atlas of `cubeDiffeoChartedSpace e` and agrees with
`cubeSmoothGlobalChart e` on `cubeConnectedComponent e` (`main.tex`, Lemma 3.3). -/
theorem cubeDiffeoChart_one_mem_atlas {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    let _ : TopologicalSpace (CompactSmoothDiffeomorph (cubeSet e)) := cubeDiffeoTopology ⊤ e
    let _ : TopologicalSpace (CompactSmoothMap (cubeSet e) E) :=
      CompactContDiffMap.topology (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e)
    cubeDiffeoChart e 1 ∈ @atlas (cubeStratifiedSmooth e) _
      (CompactSmoothDiffeomorph (cubeSet e)) _ (cubeDiffeoChartedSpace e) ∧
    (cubeDiffeoChart e 1).source = (cubeConnectedComponent e : Set _) ∧
    ∀ (φ : CompactSmoothDiffeomorph (cubeSet e)) (hφ : φ ∈ cubeConnectedComponent e),
      cubeDiffeoChart e 1 φ = cubeSmoothGlobalChart e ⟨φ, hφ⟩ := by
  refine ⟨⟨1, rfl⟩, by ext φ; simp [cubeDiffeoChart], fun φ hφ ↦ ?_⟩
  have h1 : (1 : CompactSmoothDiffeomorph (cubeSet e))⁻¹ * φ ∈ cubeConnectedComponent e := by
    simpa using hφ
  exact (cubeDiffeoChart_apply_mem e 1 φ h1).trans
    (congrArg (cubeSmoothGlobalChart e) (Subtype.ext (by simp)))

private theorem contDiffOn_leftMul_chart {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (a : cubeConnectedComponent e) :
    let _ := completeSpace_of_equiv_fin e
    let _ : TopologicalSpace (CompactSmoothDiffeomorph (cubeSet e)) := cubeDiffeoTopology ⊤ e
    let _ : UniformSpace (CompactSmoothMap (cubeSet e) E) :=
      compactContDiffUniformSpace (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e)
    BastianiDiff.ContDiffOn ⊤
      (fun g : cubeStratifiedSmooth e ↦
        cubeSmoothGlobalChart e (a * (cubeComponentChart e).symm g))
      (Set.range (cubeSmoothGlobalChart e)) := by
  intro _ _ _
  have _ := isFrechetSpace_cubeStratifiedSubmodule (m := ⊤) e
  let hFS := isFrechetSpace_compactContDiffMap (m := ⊤) (F := E) (isCompact_cubeSet e)
    (convex_cubeSet e) (interior_cubeSet_nonempty e)
  have _ := hFS; have _ := hFS.polynormableSpace; have _ := hFS.isUniformAddGroup
  have _ : ContinuousSMul ℝ (CompactSmoothMap (cubeSet e) E) :=
    CompactContDiffMap.continuousSMul (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e)
  let c₀ := cubeComponentChart e
  let U := Set.range (cubeSmoothGlobalChart e)
  have hU_open : IsOpen U := isOpen_range_cubeGlobalChart e le_top
  have hU_maps := cubeConnectedComponent_hU_maps e
  have hcr : ∀ y ∈ U, (cubeSmoothGlobalChart e (c₀.symm y)).1 = y.1 := fun y hy ↦
    congrArg Subtype.val (c₀.right_inv hy)
  have hval : ∀ g ∈ U,
      (cubeSmoothGlobalChart e (a * c₀.symm g)).1 =
        compShiftTotal E (cubeSet e) ((cubeSmoothGlobalChart e a).1, g.1) + g.1 := by
    intro g hg; have hm := (hU_maps g hg).1
    ext x
    rw [cubeGlobalChart_mul_extend_apply, hcr g hg]
    simp only [add_apply]
    rw [compShiftTotal_eq_compShift (cubeSmoothGlobalChart e a).1 g.1 hm, compShift_apply]
    change g.1 x + (cubeSmoothGlobalChart e a).1.extend (x.1 + g.1 x) =
      (cubeSmoothGlobalChart e a).1 ⟨x.1 + g.1 x, _⟩ + g.1 x
    rw [← (cubeSmoothGlobalChart e a).1.extend_coe]; abel
  have hpair : BastianiDiff.ContDiffOn ⊤
      (fun g : cubeStratifiedSmooth e ↦ ((cubeSmoothGlobalChart e a).1, g)) U :=
    (BastianiDiff.ContDiffOn.const (cubeSmoothGlobalChart e a).1).prodMk
      BastianiDiff.ContDiff.id.contDiffOn
  have hcomp : BastianiDiff.ContDiffOn ⊤
      (fun g : cubeStratifiedSmooth e ↦
        compShiftTotal E (cubeSet e) ((cubeSmoothGlobalChart e a).1, g.1)) U :=
    (contDiffOn_compShiftTotal_submodule (isCompact_cubeSet e) (convex_cubeSet e)
      (interior_cubeSet_nonempty e) (cubeStratifiedSmooth e) hU_open hU_maps).comp hpair hU_open
      (isOpen_univ.prod hU_open) fun g hg ↦ ⟨trivial, hg⟩
  exact (BastianiDiff.contDiffOn_subtypeVal_iff
    (isClosed_cubeStratifiedSubmodule ⊤ e) hU_open).mp
    ((hcomp.add BastianiDiff.ContDiff.id.contDiffOn.subtypeVal).congr hU_open hval)

/-- `CompactSmoothDiffeomorph (cubeSet e)` (`Diff([0, 1]^d)`) is a smooth Fréchet manifold
modeled on `cubeStratifiedSmooth e` (`main.tex`, Section 3.2, Lemma 3.3). -/
theorem isSmoothFrechetManifold_cubeDiffeomorph {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    let _ : TopologicalSpace (CompactSmoothDiffeomorph (cubeSet e)) := cubeDiffeoTopology ⊤ e
    let _ : UniformSpace (CompactSmoothMap (cubeSet e) E) :=
      compactContDiffUniformSpace (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e)
    @FrechetLie.IsSmoothFrechetManifold (cubeStratifiedSmooth e) _ _ _
      (isFrechetSpace_cubeStratifiedSubmodule e) (CompactSmoothDiffeomorph (cubeSet e)) _
      (cubeDiffeoChartedSpace e) := by
  classical
  intro _ _
  have _ := completeSpace_of_equiv_fin e
  let hCS := isFrechetSpace_cubeStratifiedSubmodule (m := ⊤) (E := E) e
  have _ := hCS; have _ := hCS.isUniformAddGroup
  let _ : ChartedSpace (cubeStratifiedSmooth e) (CompactSmoothDiffeomorph (cubeSet e)) :=
    cubeDiffeoChartedSpace e
  refine ⟨⟨fun {e₁ e₂} he₁ he₂ ↦ ?_⟩⟩
  rcases he₁ with ⟨φ₁, rfl⟩; rcases he₂ with ⟨φ₂, rfl⟩
  rw [FrechetLie.mem_bastianiSmoothGroupoid_iff]
  let H := cubeConnectedComponent e
  let c₀ := cubeComponentChart e
  have htrans : ∀ (ψ₁ ψ₂ : CompactSmoothDiffeomorph (cubeSet e)),
      BastianiDiff.ContDiffOn ⊤ ((cubeDiffeoChart e ψ₁).symm ≫ₕ cubeDiffeoChart e ψ₂)
        ((cubeDiffeoChart e ψ₁).symm ≫ₕ cubeDiffeoChart e ψ₂).source := by
    intro ψ₁ ψ₂
    set S_src := ((cubeDiffeoChart e ψ₁).symm ≫ₕ cubeDiffeoChart e ψ₂).source
    have hS_open : IsOpen S_src :=
      ((cubeDiffeoChart e ψ₁).symm ≫ₕ cubeDiffeoChart e ψ₂).open_source
    by_cases hne : S_src.Nonempty
    · obtain ⟨g₀, hg₀⟩ := hne
      let a₀ : CompactSmoothDiffeomorph (cubeSet e) := (c₀.symm g₀).1
      have ha₀ : a₀ ∈ H := (c₀.symm g₀).2
      have hψ₀ : ψ₂⁻¹ * (ψ₁ * a₀) ∈ H := hg₀.2
      have ha : ψ₂⁻¹ * ψ₁ ∈ H := by
        have hm := H.mul_mem hψ₀ (H.inv_mem ha₀)
        rwa [mul_assoc, mul_assoc, mul_inv_cancel, mul_one] at hm
      refine ((contDiffOn_leftMul_chart e ⟨ψ₂⁻¹ * ψ₁, ha⟩).mono
        (show S_src ⊆ Set.range (cubeSmoothGlobalChart e) from fun g hg ↦ hg.1)).congr
        hS_open fun g hg ↦ ?_
      have hmem : ψ₂⁻¹ * (ψ₁ * (c₀.symm g).1) ∈ H := hg.2
      change cubeDiffeoChart e ψ₂ (ψ₁ * (c₀.symm g).1) =
        cubeSmoothGlobalChart e (⟨ψ₂⁻¹ * ψ₁, ha⟩ * c₀.symm g)
      rw [cubeDiffeoChart_apply_mem e ψ₂ _ hmem]
      exact congrArg (cubeSmoothGlobalChart e) (Subtype.ext (mul_assoc _ _ _).symm)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      have h0 : BastianiDiff.ContDiffOn ⊤
          (fun _ : cubeStratifiedSmooth e ↦ (0 : cubeStratifiedSmooth e)) ∅ :=
        BastianiDiff.ContDiffOn.const 0
      exact h0.congr isOpen_empty fun _ hx ↦ False.elim hx
  exact ⟨htrans φ₁ φ₂, htrans φ₂ φ₁⟩

/-- `CompactSmoothDiffeomorph (cubeSet e)` (`Diff([0, 1]^d)`) is a **Fréchet Lie group** modeled
on `cubeStratifiedSmooth e` (`main.tex`, Section 3.2, Lemma 3.3). -/
theorem isFrechetLieGroup_cubeDiffeomorph {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    let _ : TopologicalSpace (CompactSmoothDiffeomorph (cubeSet e)) := cubeDiffeoTopology ⊤ e
    let _ : UniformSpace (CompactSmoothMap (cubeSet e) E) :=
      compactContDiffUniformSpace (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e)
    @FrechetLie.IsFrechetLieGroup (cubeStratifiedSmooth e) _ _ _
      (isFrechetSpace_cubeStratifiedSubmodule e) (CompactSmoothDiffeomorph (cubeSet e)) _ _
      (cubeDiffeoChartedSpace e) := by
  classical
  intro _ _
  have _ := completeSpace_of_equiv_fin e
  let Ω := cubeSet e
  have hΩ := isCompact_cubeSet e; have hΩv := convex_cubeSet e
  have hΩi := interior_cubeSet_nonempty e; have hΩu := uniqueDiffOn_cubeSet e
  have _ := isFrechetSpace_cubeStratifiedSubmodule (m := ⊤) e
  let hFS := isFrechetSpace_compactContDiffMap (m := ⊤) (F := E) hΩ hΩv hΩi
  have _ := hFS; have _ := hFS.polynormableSpace; have _ := hFS.isUniformAddGroup
  have _ : ContinuousSMul ℝ (CompactSmoothMap Ω E) := CompactContDiffMap.continuousSMul hΩ hΩu
  have _ : IsTopologicalGroup (CompactSmoothDiffeomorph Ω) := isTopologicalGroup_cubeDiffeo ⊤ e
  have hH_norm : (cubeConnectedComponent e).Normal := ⟨fun φ hφ g ↦ by
    rw [mem_cubeConnectedComponentOfOne_iff,
      ← Subgroup.mem_connectedComponentOfOne_iff] at hφ ⊢
    exact Subgroup.normal_connectedComponentOfOne.conj_mem _ hφ g⟩
  let S := cubeStratifiedSmooth e
  have hS : IsClosed (S : Set (CompactSmoothMap Ω E)) := isClosed_cubeStratifiedSubmodule ⊤ e
  let c₀ := cubeComponentChart e
  let U₀ : Set S := Set.range (cubeSmoothGlobalChart e)
  have hU₀_open : IsOpen U₀ := isOpen_range_cubeGlobalChart e le_top
  have hU₀_maps := cubeConnectedComponent_hU_maps e
  let G := CompactSmoothDiffeomorph Ω
  let _ : ChartedSpace S G := cubeDiffeoChartedSpace e
  let csProdG := FrechetLie.prodChartedSpaceDirect (E := S) (F := S) G G
  refine { toIsSmoothFrechetManifold := isSmoothFrechetManifold_cubeDiffeomorph e
           isSmooth_div := FrechetLie.isSmooth_iff.mpr fun ⟨p₁, p₂⟩ ↦ ?_ }
  let c₁ := cubeDiffeoChart e p₁; let c₂ := cubeDiffeoChart e p₂
  let c₃ := cubeDiffeoChart e (p₁ * p₂⁻¹)
  let V : Set (G × G) := c₁.source ×ˢ c₂.source
  have hV_sub :
      V ⊆ (c₁.prod c₂).source ∩ (fun q : G × G ↦ q.1 * q.2⁻¹) ⁻¹' c₃.source := by
    intro ⟨a, b⟩ ⟨ha, hb⟩; refine ⟨⟨ha, hb⟩, ?_⟩
    have ha' : p₁⁻¹ * a ∈ cubeConnectedComponent e := ha
    have hb' : p₂⁻¹ * b ∈ cubeConnectedComponent e := hb
    have hconj := hH_norm.conj_mem (p₁⁻¹ * a * (p₂⁻¹ * b)⁻¹)
      ((cubeConnectedComponent e).mul_mem ha' ((cubeConnectedComponent e).inv_mem hb')) p₂
    have heq : (p₁ * p₂⁻¹)⁻¹ * (a * b⁻¹) = p₂ * (p₁⁻¹ * a * (p₂⁻¹ * b)⁻¹) * p₂⁻¹ := by
      rw [mul_inv_rev, inv_inv, mul_inv_rev, inv_inv]
      simp only [mul_assoc]
      rw [mul_inv_cancel, mul_one]
    change (p₁ * p₂⁻¹)⁻¹ * (a * b⁻¹) ∈ cubeConnectedComponent e
    rw [heq]; exact hconj
  have hV_sub' : V ⊆ (@chartAt (S × S) _ _ _ csProdG (p₁, p₂)).source ∩
      (fun q : G × G ↦ q.1 * q.2⁻¹) ⁻¹'
        (@chartAt S _ G _ (cubeDiffeoChartedSpace e) (p₁ * p₂⁻¹)).source := by
    rw [FrechetLie.prodChartedSpaceDirect_chartAt]; exact hV_sub
  let divMap : S × S → S :=
    fun g ↦ cubeSmoothGlobalChart e (c₀.symm g.1 * (c₀.symm g.2)⁻¹)
  have hdivH : BastianiDiff.ContDiffOn ⊤ divMap (U₀ ×ˢ U₀) :=
    cubeConnectedComponent_div_contDiffOn e
  refine ⟨(continuous_fst.mul continuous_snd.inv).continuousAt, V,
    c₁.open_source.prod c₂.open_source,
    ⟨mem_chart_source S p₁, mem_chart_source S p₂⟩, hV_sub', ?_⟩
  have himg : (@chartAt (S × S) _ _ _ csProdG (p₁, p₂) '' V) = U₀ ×ˢ U₀ := by
    rw [FrechetLie.prodChartedSpaceDirect_chartAt]
    change (c₁.prod c₂) '' (c₁.source ×ˢ c₂.source) = U₀ ×ˢ U₀
    ext ⟨g₁, g₂⟩; constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, h⟩; simp only [OpenPartialHomeomorph.prod_apply] at h
      rw [← h]; exact ⟨c₁.map_source ha, c₂.map_source hb⟩
    · rintro ⟨hg₁, hg₂⟩
      exact ⟨(c₁.symm g₁, c₂.symm g₂), ⟨c₁.map_target hg₁, c₂.map_target hg₂⟩,
        by simp [c₁.right_inv hg₁, c₂.right_inv hg₂]⟩
  rw [himg]
  let conjMap : CompactSmoothMap Ω E →L[ℝ] CompactSmoothMap Ω E :=
    compShiftLeftCLM hΩ hΩu (CompactDiffeomorph.kappa p₂⁻¹)
  let idMap : CompactSmoothMap Ω E := CompactContDiffMap.ofContDiff id contDiff_id
  let conjCoord : S → CompactSmoothMap Ω E :=
    fun g ↦ conjMap (compShiftTotal E Ω (p₂.toCompactContDiffMap, g.1)) - idMap
  have hconj_coord : BastianiDiff.ContDiffOn ⊤ conjCoord U₀ := by
    have hpair : BastianiDiff.ContDiffOn ⊤
        (fun g : S ↦ (p₂.toCompactContDiffMap, g)) U₀ :=
      (BastianiDiff.ContDiffOn.const p₂.toCompactContDiffMap).prodMk
        BastianiDiff.ContDiff.id.contDiffOn
    have hcomp := (contDiffOn_compShiftTotal_submodule hΩ hΩv hΩi S hU₀_open hU₀_maps).comp
      hpair hU₀_open (isOpen_univ.prod hU₀_open) fun g hg ↦ ⟨trivial, hg⟩
    exact (hcomp.clm_comp conjMap).sub (BastianiDiff.ContDiffOn.const idMap)
  have hfull : BastianiDiff.ContDiffOn ⊤
      (fun q : S × S ↦ conjCoord (divMap q)) (U₀ ×ˢ U₀) :=
    hconj_coord.comp hdivH (hU₀_open.prod hU₀_open) hU₀_open fun _ _ ↦ Set.mem_range_self _
  have hconj_val : ∀ g ∈ U₀,
      ∀ hmem : p₂ * (c₀.symm g).1 * p₂⁻¹ ∈ cubeConnectedComponent e,
      (cubeSmoothGlobalChart e ⟨p₂ * (c₀.symm g).1 * p₂⁻¹, hmem⟩).1 = conjCoord g := by
    intro g hg hmem; have hm := (hU₀_maps g hg).1
    have hmp2 : MapsTo (fun x ↦ x + (CompactDiffeomorph.kappa p₂⁻¹).extend x) Ω Ω :=
      fun x hx ↦ by
        dsimp only
        rw [(CompactDiffeomorph.kappa p₂⁻¹).extend_apply_of_mem hx,
          CompactDiffeomorph.kappa_apply]
        simp
    have hcr0 : (cubeSmoothGlobalChart e (c₀.symm g)).1 = g.1 :=
      congrArg Subtype.val (c₀.right_inv hg)
    ext x
    simp only [coe_cubeGlobalChart, CompactDiffeomorph.kappa_apply, conjCoord, sub_apply, conjMap,
      compShiftLeftCLM_apply, compShiftTotal_eq_compShift _ _ hmp2, compShift_apply]
    have hy_eq : ∀ hp, (⟨x.1 + ((p₂⁻¹ x : Ω) - x.1), hp⟩ : Ω) = p₂⁻¹ x := fun _ ↦ by
      apply Subtype.ext; dsimp only; abel
    have hwy : ∀ hp, (⟨(p₂⁻¹ x).1 + g.1 (p₂⁻¹ x), hp⟩ : Ω) =
        (c₀.symm g).1.1 (p₂⁻¹ x) := fun _ ↦ by
      apply Subtype.ext; dsimp only
      rw [← hcr0, coe_cubeGlobalChart, CompactDiffeomorph.kappa_apply]; abel
    rw [hy_eq, compShiftTotal_eq_compShift _ _ hm, compShift_apply]
    have hp2_arg : ∀ hp, p₂.toCompactContDiffMap ⟨(p₂⁻¹ x).1 + g.1 (p₂⁻¹ x), hp⟩ =
        (p₂ ((c₀.symm g).1.1 (p₂⁻¹ x))).1 := fun hp ↦
      congrArg (fun z : Ω ↦ (p₂ z).1) (hwy hp)
    rw [hp2_arg]; simp [CompactDiffeomorph.mul_apply, idMap]; rfl
  have hcoord_eq : ∀ q ∈ U₀ ×ˢ U₀,
      (((@chartAt S _ G _ (cubeDiffeoChartedSpace e) (p₁ * p₂⁻¹) ∘
        (fun a : G × G ↦ a.1 * a.2⁻¹) ∘
        (@chartAt (S × S) _ (G × G) _ csProdG (p₁, p₂)).symm) q).1) =
        conjCoord (divMap q) := by
    intro ⟨g₁, g₂⟩ _
    simp only [Function.comp_apply, csProdG, FrechetLie.prodChartedSpaceDirect_chartAt]
    change (c₃ (c₁.symm g₁ * (c₂.symm g₂)⁻¹)).1 = conjCoord (divMap (g₁, g₂))
    have hprod_eq : (p₁ * p₂⁻¹)⁻¹ * (c₁.symm g₁ * (c₂.symm g₂)⁻¹) =
        p₂ * (c₀.symm g₁ * (c₀.symm g₂)⁻¹).1 * p₂⁻¹ := by
      change (p₁ * p₂⁻¹)⁻¹ *
        (p₁ * (c₀.symm g₁).1 * (p₂ * (c₀.symm g₂).1)⁻¹) = _
      rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv, mul_inv_rev]
      simp only [mul_assoc]
      rw [inv_mul_cancel_left]
    have hc0_div : c₀.symm (divMap (g₁, g₂)) = c₀.symm g₁ * (c₀.symm g₂)⁻¹ :=
      c₀.left_inv trivial
    have hmem : (p₁ * p₂⁻¹)⁻¹ * (c₁.symm g₁ * (c₂.symm g₂)⁻¹) ∈
        cubeConnectedComponent e := by
      rw [hprod_eq]; exact hH_norm.conj_mem _ (c₀.symm g₁ * (c₀.symm g₂)⁻¹).2 p₂
    have hc3 : c₃ (c₁.symm g₁ * (c₂.symm g₂)⁻¹) =
        cubeSmoothGlobalChart e
          ⟨(p₁ * p₂⁻¹)⁻¹ * (c₁.symm g₁ * (c₂.symm g₂)⁻¹), hmem⟩ :=
      cubeDiffeoChart_apply_mem e (p₁ * p₂⁻¹) _ hmem
    have hmem' :
        p₂ * (c₀.symm (divMap (g₁, g₂))).1 * p₂⁻¹ ∈ cubeConnectedComponent e := by
      rw [hc0_div]; exact hH_norm.conj_mem _ (c₀.symm g₁ * (c₀.symm g₂)⁻¹).2 p₂
    rw [hc3, show (⟨(p₁ * p₂⁻¹)⁻¹ * (c₁.symm g₁ * (c₂.symm g₂)⁻¹), hmem⟩ :
          cubeConnectedComponent e) =
        ⟨p₂ * (c₀.symm (divMap (g₁, g₂))).1 * p₂⁻¹, hmem'⟩ from
      Subtype.ext (by dsimp only; rw [hprod_eq, hc0_div])]
    exact hconj_val (divMap (g₁, g₂)) (Set.mem_range_self _) hmem'
  exact (BastianiDiff.contDiffOn_subtypeVal_iff hS (hU₀_open.prod hU₀_open)).mp
    (hfull.congr (hU₀_open.prod hU₀_open) hcoord_eq)

/-- Lemma 3.3 (first inclusion): the canonical inclusion `cubeConnectedComponent e →
CompactSmoothDiffeomorph (cubeSet e)` is Bastiani-smooth (`FrechetLie.IsSmooth`). -/
theorem isSmooth_subtypeVal_cubeConnectedComponent {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    let _ := completeSpace_of_equiv_fin e
    let _ : TopologicalSpace (CompactSmoothDiffeomorph (cubeSet e)) := cubeDiffeoTopology ⊤ e
    let _ : UniformSpace (CompactSmoothMap (cubeSet e) E) :=
      compactContDiffUniformSpace (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e)
    let _ := isFrechetSpace_cubeStratifiedSubmodule (m := ⊤) e
    @FrechetLie.IsSmooth (cubeStratifiedSmooth e) _ _ _ (cubeStratifiedSmooth e) _ _ _ _
      (cubeConnectedComponent e) (CompactSmoothDiffeomorph (cubeSet e)) _
      (cubeComponentChartedSpace e) _ (cubeDiffeoChartedSpace e) Subtype.val := by
  intro _ _ _ _
  let _ : ChartedSpace (cubeStratifiedSmooth e) (cubeConnectedComponent e) :=
    cubeComponentChartedSpace e
  let _ : ChartedSpace (cubeStratifiedSmooth e) (CompactSmoothDiffeomorph (cubeSet e)) :=
    cubeDiffeoChartedSpace e
  refine FrechetLie.isSmooth_iff.mpr fun φ₀ ↦ ?_
  let hCS := isFrechetSpace_cubeStratifiedSubmodule (m := ⊤) (E := E) e
  have _ := hCS; have _ := hCS.isUniformAddGroup
  have _ : IsTopologicalGroup (CompactSmoothDiffeomorph (cubeSet e)) :=
    isTopologicalGroup_cubeDiffeo ⊤ e
  let c₀ := cubeComponentChart e
  let U₀ : Set (cubeStratifiedSmooth e) := Set.range (cubeSmoothGlobalChart e)
  refine ⟨continuous_subtype_val.continuousAt, Set.univ, isOpen_univ, trivial, fun ψ _ ↦
    ⟨trivial, (cubeConnectedComponent e).mul_mem
      ((cubeConnectedComponent e).inv_mem φ₀.2) ψ.2⟩, ?_⟩
  have himg : c₀ '' Set.univ = U₀ := by
    ext g
    exact ⟨fun ⟨ψ, _, h⟩ ↦ h ▸ Set.mem_range_self ψ,
      fun hg ↦ ⟨c₀.symm g, trivial, c₀.right_inv hg⟩⟩
  change BastianiDiff.ContDiffOn ⊤
    (cubeDiffeoChart e φ₀.1 ∘ Subtype.val ∘ c₀.symm) (c₀ '' Set.univ)
  rw [himg]
  refine (contDiffOn_leftMul_chart e φ₀⁻¹).congr (isOpen_range_cubeGlobalChart e le_top)
    fun g _ ↦ ?_
  have hmem : φ₀.1⁻¹ * (c₀.symm g).1 ∈ cubeConnectedComponent e :=
    (cubeConnectedComponent e).mul_mem ((cubeConnectedComponent e).inv_mem φ₀.2) (c₀.symm g).2
  simp only [Function.comp_apply]
  exact (cubeDiffeoChart_apply_mem e φ₀.1 (c₀.symm g).1 hmem).trans rfl

/-- Lemma 3.3 (second inclusion): the canonical inclusion `CompactBoundaryFixingDiff ⊤ (cubeSet e)
→ CompactSmoothDiffeomorph (cubeSet e)` is Bastiani-smooth (`FrechetLie.IsSmooth`). -/
theorem isSmooth_subtypeVal_boundaryFixing_cubeDiffeo {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    let _ := completeSpace_of_equiv_fin e
    let hΩne : (cubeSet e).Nonempty :=
      let ⟨x, hx⟩ := interior_cubeSet_nonempty e; ⟨x, interior_subset hx⟩
    let hΩd : closure (interior (cubeSet e)) = cubeSet e :=
      Set.closure_interior_eq_of_isCompact_convex (isCompact_cubeSet e) (convex_cubeSet e)
        (interior_cubeSet_nonempty e)
    let _ : TopologicalSpace (CompactSmoothDiffeomorph (cubeSet e)) := cubeDiffeoTopology ⊤ e
    let _ : UniformSpace (CompactSmoothMap (cubeSet e) E) :=
      compactContDiffUniformSpace (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e)
    let _ := isFrechetSpace_cubeStratifiedSubmodule (m := ⊤) e
    @FrechetLie.IsSmooth
      (CompactContDiffMap.boundaryVanishingSubmodule ⊤ (cubeSet e) E) _ _ _
      (cubeStratifiedSmooth e) _ _ _ _
      (CompactBoundaryFixingDiff ⊤ (cubeSet e)) (CompactSmoothDiffeomorph (cubeSet e)) _
      (boundaryChartedSpace (isCompact_cubeSet e) (convex_cubeSet e) hΩne hΩd)
      _ (cubeDiffeoChartedSpace e) Subtype.val := by
  classical
  intro _ hΩne hΩd _ _ _
  let Ω := cubeSet e
  have hΩ := isCompact_cubeSet e; have hΩv := convex_cubeSet e
  have hΩi := interior_cubeSet_nonempty e; have hΩu := uniqueDiffOn_cubeSet e
  let S_bdry := CompactContDiffMap.boundaryVanishingSubmodule ⊤ Ω E
  let S_cube := cubeStratifiedSmooth e
  let _ : ChartedSpace S_bdry (CompactBoundaryFixingDiff ⊤ Ω) :=
    boundaryChartedSpace hΩ hΩv hΩne hΩd
  let _ : ChartedSpace S_cube (CompactSmoothDiffeomorph Ω) := cubeDiffeoChartedSpace e
  refine FrechetLie.isSmooth_iff.mpr fun φ₀ ↦ ?_
  let hBS := isFrechetSpace_boundaryVanishingSubmodule (m := ⊤) (E := E) hΩ hΩv hΩi
  have _ := hBS; have _ := hBS.isUniformAddGroup
  let hCS := isFrechetSpace_cubeStratifiedSubmodule (m := ⊤) (E := E) e
  have _ := hCS; have _ := hCS.isUniformAddGroup
  let hFS := isFrechetSpace_compactContDiffMap (m := ⊤) (F := E) hΩ hΩv hΩi
  have _ := hFS; have _ := hFS.polynormableSpace; have _ := hFS.isUniformAddGroup
  have _ : ContinuousSMul ℝ (CompactSmoothMap Ω E) := CompactContDiffMap.continuousSMul hΩ hΩu
  have hS_cube : IsClosed (S_cube : Set (CompactSmoothMap Ω E)) :=
    isClosed_cubeStratifiedSubmodule ⊤ e
  let c_bdry := boundaryChart hΩ hΩv hΩne hΩd
  let c_G := cubeDiffeoChart e φ₀.1
  let W : Set (CompactBoundaryFixingDiff ⊤ Ω) := Subtype.val ⁻¹' c_G.source
  have hW_open : IsOpen W := c_G.open_source.preimage continuous_subtype_val
  have hκ_bdry := (isOpenEmbedding_boundaryGlobalChart hΩ hΩv hΩne hΩd).2.2
  have hU_bdry_open : IsOpen (Set.range (boundaryGlobalChart Ω)) :=
    (isOpenEmbedding_boundaryGlobalChart hΩ hΩv hΩne hΩd).1
  have himg_bdry : c_bdry '' W = boundaryGlobalChart Ω '' W :=
    Set.image_congr fun φ _ ↦ boundaryChart_apply hΩ hΩv hΩne hΩd φ
  have hV_open : IsOpen (c_bdry '' W) := himg_bdry ▸ hκ_bdry.isOpenMap W hW_open
  have hV_sub : c_bdry '' W ⊆ Set.range (boundaryGlobalChart Ω) := by
    rintro g ⟨φ, _, rfl⟩; rw [boundaryChart_apply]; exact Set.mem_range_self φ
  have hU_bdry_maps := boundaryGlobalChart_hU_maps hΩ hΩv hΩne hΩd
  refine ⟨continuous_subtype_val.continuousAt, W, hW_open, ?_, fun _ h ↦ ?_, ?_⟩
  · change φ₀.1⁻¹ * φ₀.1 ∈ cubeConnectedComponent e
    rw [inv_mul_cancel]; exact (cubeConnectedComponent e).one_mem
  · rw [boundaryChartedSpace_chartAt, boundaryChart_source]; exact ⟨trivial, h⟩
  let idMap : CompactSmoothMap Ω E := CompactContDiffMap.ofContDiff id contDiff_id
  have hpair : BastianiDiff.ContDiffOn ⊤
      (fun g : S_bdry ↦ (φ₀.1⁻¹.toCompactContDiffMap, g)) (c_bdry '' W) :=
    (BastianiDiff.ContDiffOn.const φ₀.1⁻¹.toCompactContDiffMap).prodMk
      BastianiDiff.ContDiff.id.contDiffOn
  have hcomp : BastianiDiff.ContDiffOn ⊤
      (fun g : S_bdry ↦
        compShiftTotal E Ω (φ₀.1⁻¹.toCompactContDiffMap, g.1) - idMap) (c_bdry '' W) :=
    ((contDiffOn_compShiftTotal_submodule hΩ hΩv hΩi S_bdry hU_bdry_open hU_bdry_maps).comp
      hpair hV_open (isOpen_univ.prod hU_bdry_open) fun g hg ↦ ⟨trivial, hV_sub hg⟩).sub
      (BastianiDiff.ContDiffOn.const idMap)
  have hval : ∀ g ∈ c_bdry '' W,
      ((c_G (c_bdry.symm g).1).1) =
        compShiftTotal E Ω (φ₀.1⁻¹.toCompactContDiffMap, g.1) - idMap := by
    rintro g ⟨φ, hφW, rfl⟩
    have hmem : φ₀.1⁻¹ * φ.1 ∈ cubeConnectedComponent e := hφW
    have hcg : c_G φ.1 = cubeSmoothGlobalChart e ⟨φ₀.1⁻¹ * φ.1, hmem⟩ :=
      cubeDiffeoChart_apply_mem e φ₀.1 φ.1 hmem
    rw [c_bdry.left_inv (boundaryChart_source hΩ hΩv hΩne hΩd ▸ trivial), hcg]
    have hm := (hU_bdry_maps (c_bdry φ)
      (by rw [boundaryChart_apply]; exact Set.mem_range_self φ)).1
    ext x; simp only [coe_cubeGlobalChart, CompactDiffeomorph.kappa_apply, sub_apply, idMap]
    rw [compShiftTotal_eq_compShift _ _ hm, compShift_apply]
    have harg : (⟨x.1 + (c_bdry φ).1 x,
        by rw [← (c_bdry φ).1.extend_coe]; exact hm x.2⟩ : Ω) = φ.1 x := by
      apply Subtype.ext; change x.1 + (c_bdry φ).1 x = (φ.1 x).1
      rw [boundaryChart_apply, boundaryGlobalChartCm_apply]; abel
    have hp : φ₀.1⁻¹.toCompactContDiffMap
        ⟨x.1 + (c_bdry φ).1 x, by rw [← (c_bdry φ).1.extend_coe]; exact hm x.2⟩ =
        (φ₀.1⁻¹ (φ.1 x)).1 :=
      congrArg (fun z : Ω ↦ (φ₀.1⁻¹ z).1) harg
    rw [hp]; simp [CompactDiffeomorph.mul_apply]
  rw [boundaryChartedSpace_chartAt]
  change BastianiDiff.ContDiffOn ⊤ (c_G ∘ Subtype.val ∘ c_bdry.symm) (c_bdry '' W)
  exact (BastianiDiff.contDiffOn_subtypeVal_iff hS_cube hV_open).mp (hcomp.congr hV_open hval)

end CubeLieGroup

/-! ### 2. Infinite-Dimensionality Witnesses -/

section InfiniteDimensionality

private theorem exists_Ioo_poly_eval_ne_zero (s : Finset ℕ) (c : ℕ → ℝ)
    {n : ℕ} (hn : n ∈ s) (hcn : c n ≠ 0) :
    ∃ t ∈ Ioo (0 : ℝ) 1,
      (∑ k ∈ s, Polynomial.C (c k) * Polynomial.X ^ k).eval t ≠ 0 := by
  let P : Polynomial ℝ := ∑ k ∈ s, Polynomial.C (c k) * Polynomial.X ^ k
  have hP0 : P ≠ 0 := fun hzero ↦ hcn <| by
    have hcoeff : (Polynomial.lcoeff ℝ n) P = 0 := by rw [hzero]; simp
    simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcoeff
    rwa [Finset.sum_eq_single n (fun k _ hkn ↦ by simp [hkn.symm]) fun hn' ↦ absurd hn hn',
      ite_eq_left rfl] at hcoeff
  obtain ⟨t, htIoo, htnroot⟩ :=
    (Set.Ioo_infinite (zero_lt_one (α := ℝ))).exists_notMem_finset P.roots.toFinset
  exact ⟨t, htIoo, fun heval ↦
    htnroot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr heval))⟩

/-- The model Fréchet space `boundaryVanishingSubmodule ⊤ unitIntervalSet ℝ` of
$\mathrm{Diff}_\partial([0, 1])$ is infinite-dimensional. -/
theorem not_moduleFinite_boundaryVanishing_unitInterval :
    ¬ Module.Finite ℝ
      (CompactContDiffMap.boundaryVanishingSubmodule ⊤ unitIntervalSet ℝ) := by
  let p : ℕ → CompactContDiffMap.boundaryVanishingSubmodule ⊤ unitIntervalSet ℝ := fun n ↦
    ⟨CompactContDiffMap.ofContDiff (fun x : ℝ ↦ x * (1 - x) * x ^ n) (by fun_prop),
      fun x hx ↦ by
        rw [frontier_unitIntervalSet] at hx
        rcases hx with h0 | h1
        · change x.1 * (1 - x.1) * x.1 ^ n = 0; simp [h0]
        · change x.1 * (1 - x.1) * x.1 ^ n = 0; simp [mem_singleton_iff.mp h1]⟩
  intro _; refine Module.Finite.not_linearIndependent_of_infinite p
    ((linearIndependent_iff'.mpr fun s c hc n hn ↦ ?_ : LinearIndependent ℝ p))
  by_contra hcn; obtain ⟨x, hxIoo, hne⟩ := exists_Ioo_poly_eval_ne_zero s c hn hcn
  have hxΩ : x ∈ unitIntervalSet := unitIntervalSet_def ▸ Ioo_subset_Icc_self hxIoo
  have hsum : (∑ k ∈ s, c k • p k).1 ⟨x, hxΩ⟩ = 0 := by rw [hc]; rfl
  have heval_sum : ∀ s' : Finset ℕ,
      (∑ k ∈ s', (c k • p k).1) ⟨x, hxΩ⟩ = ∑ k ∈ s', c k * (p k).1 ⟨x, hxΩ⟩ := by
    intro s'; induction s' using Finset.induction with
    | empty => rfl
    | @insert a s' has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has, add_apply, ih, SetLike.val_smul,
        smul_apply, smul_eq_mul]
  rw [Submodule.coe_sum, heval_sum] at hsum
  simp only [p, CompactContDiffMap.ofContDiff_apply] at hsum
  have hx_fac : x * (1 - x) ≠ 0 := mul_ne_zero hxIoo.1.ne' (sub_ne_zero.mpr hxIoo.2.ne')
  have hpoly_eval : ∀ s' : Finset ℕ,
      (∑ k ∈ s', Polynomial.C (c k) * Polynomial.X ^ k).eval x = ∑ k ∈ s', c k * x ^ k := by
    intro s'; induction s' using Finset.induction with
    | empty => simp
    | @insert a s' has ih => simp [Finset.sum_insert has, ih]
  have hsum' : x * (1 - x) *
      (∑ k ∈ s, Polynomial.C (c k) * Polynomial.X ^ k).eval x = 0 := by
    rw [hpoly_eval, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) hsum
    ring
  exact hne ((mul_eq_zero.mp hsum').resolve_left hx_fac)

/-- For `1 ≤ d`, the model Fréchet space `boundaryVanishingSubmodule ⊤ (cubeSet e) E` of
$\mathrm{Diff}_\partial([0, 1]^d)$ is infinite-dimensional. -/
theorem not_moduleFinite_boundaryVanishing_cube {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d : ℕ} (hd : 1 ≤ d) (e : E ≃L[ℝ] (Fin d → ℝ)) :
    ¬ Module.Finite ℝ (CompactContDiffMap.boundaryVanishingSubmodule ⊤ (cubeSet e) E) := by
  let j : Fin d := ⟨0, hd⟩; let v₀ : E := e.symm (Pi.single j (1 : ℝ))
  have hprod_cd : ContDiff ℝ ⊤ (fun x : E ↦ ∏ i : Fin d, e x i * (1 - e x i)) := by
    classical
    suffices ∀ s : Finset (Fin d),
        ContDiff ℝ ⊤ (fun x : E ↦ ∏ i ∈ s, e x i * (1 - e x i)) from this Finset.univ
    intro s; induction s using Finset.induction with
    | empty => simpa using contDiff_const
    | @insert a s has ih =>
      simp_rw [Finset.prod_insert has]
      have ha : ContDiff ℝ ⊤ (fun x : E ↦ e x a * (1 - e x a)) :=
        ((ContinuousLinearMap.proj a).comp e.toContinuousLinearMap).contDiff.mul
          (contDiff_const.sub
            ((ContinuousLinearMap.proj a).comp e.toContinuousLinearMap).contDiff)
      exact ha.mul ih
  let q : ℕ → CompactContDiffMap.boundaryVanishingSubmodule ⊤ (cubeSet e) E := fun n ↦
    ⟨CompactContDiffMap.ofContDiff
        (fun x : E ↦ ((∏ i : Fin d, e x i * (1 - e x i)) * (e x j) ^ n) • v₀)
        ((ContDiff.smul (hprod_cd.mul
          (((ContinuousLinearMap.proj j).comp e.toContinuousLinearMap).contDiff.pow n))
          contDiff_const).of_le le_top),
      fun x hx ↦ by
        rw [frontier_cubeSet] at hx
        obtain ⟨i₀, ⟨_, h0⟩ | ⟨_, h1⟩⟩ := mem_iUnion.mp hx
        · change ((∏ i : Fin d, e x.1 i * (1 - e x.1 i)) * (e x.1 j) ^ n) • v₀ = 0
          rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [h0]), zero_mul, zero_smul]
        · change ((∏ i : Fin d, e x.1 i * (1 - e x.1 i)) * (e x.1 j) ^ n) • v₀ = 0
          rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [h1]), zero_mul, zero_smul]⟩
  intro _; refine Module.Finite.not_linearIndependent_of_infinite q
    ((linearIndependent_iff'.mpr fun s c hc n hn ↦ ?_ : LinearIndependent ℝ q))
  by_contra hcn; obtain ⟨t, htIoo, hne⟩ := exists_Ioo_poly_eval_ne_zero s c hn hcn
  let x : E := e.symm (fun i ↦ if i = j then t else (1 / 2 : ℝ))
  have hxΩ : x ∈ cubeSet e := (mem_cubeSet_iff e).mpr fun i ↦ by
    simp only [x, e.apply_symm_apply]; split_ifs <;> constructor <;> linarith [htIoo.1, htIoo.2]
  have hsum : e ((∑ k ∈ s, c k • q k).1 ⟨x, hxΩ⟩) j = 0 := by rw [hc]; simp
  have heval_sum : ∀ s' : Finset ℕ,
      (∑ k ∈ s', (c k • q k).1) ⟨x, hxΩ⟩ = ∑ k ∈ s', c k • (q k).1 ⟨x, hxΩ⟩ := by
    intro s'; induction s' using Finset.induction with
    | empty => rfl
    | @insert a s' has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has, add_apply, ih, SetLike.val_smul,
        smul_apply]
  rw [Submodule.coe_sum, heval_sum, map_sum, Finset.sum_apply] at hsum
  have hev₀ : e v₀ j = 1 := by simp [v₀]
  have hxj : e x j = t := by simp [x]
  have hprod_ne : (∏ i : Fin d, e x i * (1 - e x i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
      simp only [x, e.apply_symm_apply]; split_ifs
      · exact mul_ne_zero htIoo.1.ne' (sub_ne_zero.mpr htIoo.2.ne')
      · norm_num
  have hq_eval : ∀ k : ℕ,
      e ((q k).1 ⟨x, hxΩ⟩) j = (∏ i : Fin d, e x i * (1 - e x i)) * t ^ k := fun k ↦ by
    change e (((∏ i : Fin d, e x i * (1 - e x i)) * (e x j) ^ k) • v₀) j = _
    rw [map_smul, Pi.smul_apply, smul_eq_mul, hev₀, hxj, mul_one]
  have hpoly_eval : ∀ s' : Finset ℕ,
      (∑ k ∈ s', Polynomial.C (c k) * Polynomial.X ^ k).eval t = ∑ k ∈ s', c k * t ^ k := by
    intro s'; induction s' using Finset.induction with
    | empty => simp
    | @insert a s' has ih => simp [Finset.sum_insert has, ih]
  have hsum' : (∏ i : Fin d, e x i * (1 - e x i)) *
      (∑ k ∈ s, Polynomial.C (c k) * Polynomial.X ^ k).eval t = 0 := by
    rw [hpoly_eval, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) hsum
    rw [map_smul, Pi.smul_apply, smul_eq_mul, hq_eval]
    ring
  exact hne ((mul_eq_zero.mp hsum').resolve_left hprod_ne)

/-- For `1 ≤ d`, the model Fréchet space `cubeStratifiedSmooth e` of $\mathrm{Diff}([0, 1]^d)$
is infinite-dimensional. -/
theorem not_moduleFinite_cubeStratifiedSmooth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d : ℕ} (hd : 1 ≤ d) (e : E ≃L[ℝ] (Fin d → ℝ)) :
    ¬ Module.Finite ℝ (cubeStratifiedSmooth e) := fun _ ↦
  not_moduleFinite_boundaryVanishing_cube hd e
    (Module.Finite.of_injective
      (Submodule.inclusion (boundaryVanishing_le_cubeStratifiedSubmodule ⊤ e))
      (Submodule.inclusion_injective _))

end InfiniteDimensionality

end Papers.arxiv_2207_11141
