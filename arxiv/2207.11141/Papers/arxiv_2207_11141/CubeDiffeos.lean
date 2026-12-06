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

public import Papers.arxiv_2207_11141.CubeChart
public import Papers.arxiv_2207_11141.BoundaryDiffeos
public import Papers.arxiv_2207_11141.SurfaceProjection
public import Papers.arxiv_2207_11141.SurfaceShapeSpace

import TauCeti.Topology.Algebra.Group.Connected
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Instances.Matrix

/-!
# Cube Diffeomorphism Inclusion Diagram, Generation, and 2D Surface Bridge

Complete formalization of Section 3.2 and Section 5.2 of Celledoni, Glöckner, Riseth, and
Schmeding (`arXiv:2207.11141v2`), proved under standard Lean axioms:

* Exact dimensional analysis of the inclusion diagram on $\Omega = [0, 1]^d$ relating
  $\mathcal{U}_1$, $\mathcal{V}_1$, $\kappa(\mathrm{Diff}_\partial(\Omega)_0)$,
  $\kappa(\mathrm{Diff}_\partial(\Omega) \cap \mathrm{Diff}(\Omega)_0)$,
  $\kappa(\mathrm{Diff}_\partial(\Omega))$, $\kappa(\mathrm{Diff}(\Omega)_0)$,
  $\kappa(\mathrm{Diff}(\Omega))$, $C^\infty_{\mathrm{str}}(\Omega, E)$, and $C^\infty(\Omega, E)$
  for every norm `e : E ≃L[ℝ] (Fin d → ℝ)` (both $d = 1$ equalities and $1 \le d$ / $2 \le d$
  strict inclusions).
* Subgroup generation of `cubeConnectedComponentOfOne m e` (`1 ≤ m`) by $\kappa^{-1}(\mathcal{V}_1)$
  and of `cubeBoundaryFixingConnectedComponent e` by $\kappa^{-1}(\mathcal{U}_1)$.
* Orientation preservation ($\det D\varphi > 0$) on `cubeConnectedComponent`, canonical injective
  monoid homomorphism `cubeConnectedComponentEuclid 2 →* SurfaceDiffPlus`, projected single- and
  multi-layer 2D surface residual networks in `SurfaceDiffPlus` with `L²` SRNF / $Q$-transform
  isometric invariance, and a concrete boundary-moving `eta11` witness.

## Main declarations

* Inclusion diagram & generation: `cubeBoundaryUnitLip`, `cubeUnitLipPi`, `cubeUnitLipEuclid`,
  `cubeUnitLip_eq_lipschitz`, `cubeBoundaryFixingConnectedComponent`,
  `cubeBoundaryUnitLip_ssubset_kappa_boundaryFixingConnectedComponent`,
  `cubeUnitLip_ssubset_kappa_connectedComponent`, `boundaryFixing_eq_cubeConnectedComponent_of_one`,
  `subgroupClosure_cubeUnitLipDiffeo_eq_connectedComponentOfOne`,
  `subgroupClosure_cubeBoundaryUnitLip_eq_boundaryFixingConnectedComponent`.
* 2D surface bridge & `eta11` witness: `det_fderivWithin_pos_of_mem_cubeConnectedComponent`,
  `cubeConnectedComponentToSurfaceDiffPlusHom`, `surfaceResidualCubeSmooth`,
  `surfaceProjectedLayerDiffeo`, `surfaceProjectedLayerDiffPlus`, `surfaceDeepProjectedDiffeo`,
  `surfaceDeepProjectedDiffPlus`, `surfaceL2Dist_srnf_reparam_deepProjected`,
  `surfaceL2Dist_surfaceQTransform_reparam_deepProjected`,
  `eta11SurfaceLayer_boundary_moving_witness`.

## Source correspondence

* `main.tex` (`arXiv:2207.11141v2`):
  Section 3.2 (inclusion diagram, lines 598–633; Footnote 1, line 625) and
  Section 5.2 (2D surface residual diffeomorphisms, lines 1018–1058).

## Formalization notes

* On `main.tex` line 1051 (`arXiv:2207.11141v2`, eq. (5.9)), the printed constants
  $\sqrt{k^2 + 2 l^2} / (k l)$ are replaced here by the sharp Lipschitz constants
  `surfaceBasisLip` ($\max(1 / l, 2 / k)$) from `SurfaceProjection.lean`. See
  `Papers/arxiv_2207_11141/README.md`.
-/

public noncomputable section

open Filter Function LocallyConvex Real Set Topology
open scoped ContDiff NNReal

namespace Papers.arxiv_2207_11141

/-! ### 1. Inclusion Diagram and Dimensional Strictness -/

section InclusionDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Open unit-Lipschitz ball `𝒰₁` of boundary-vanishing smooth vector fields on `cubeSet e`. -/
def cubeBoundaryUnitLip {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    Set (CompactSmoothMap (cubeSet e) E) :=
  {f | f ∈ CompactContDiffMap.boundaryVanishingSubmodule (⊤ : ℕ∞) (cubeSet e) E ∧
    CompactContDiffMap.derivNorm 1 f < 1}

theorem cubeBoundaryUnitLip_def {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    cubeBoundaryUnitLip e =
      {f | f ∈ CompactContDiffMap.boundaryVanishingSubmodule (⊤ : ℕ∞) (cubeSet e) E ∧
        CompactContDiffMap.derivNorm 1 f < 1} := by rfl

@[simp, grind =] theorem mem_cubeBoundaryUnitLip_iff {d : ℕ} {e : E ≃L[ℝ] (Fin d → ℝ)}
    {f : CompactSmoothMap (cubeSet e) E} :
    f ∈ cubeBoundaryUnitLip e ↔
      f ∈ CompactContDiffMap.boundaryVanishingSubmodule (⊤ : ℕ∞) (cubeSet e) E ∧
        CompactContDiffMap.derivNorm 1 f < 1 := Iff.rfl

/-- Smooth open unit-Lipschitz ball `𝒱₁` on `unitCubePi d`. -/
abbrev cubeUnitLipPi (d : ℕ) : Set (CompactSmoothMap (unitCubePi d) (Fin d → ℝ)) :=
  cubeUnitLipSmooth (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ))

/-- Smooth open unit-Lipschitz ball `𝒱₁` on `unitCubeEuclid d`. -/
abbrev cubeUnitLipEuclid (d : ℕ) :
    Set (CompactSmoothMap (unitCubeEuclid d) (EuclideanSpace ℝ (Fin d))) :=
  cubeUnitLipSmooth (EuclideanSpace.equiv (Fin d) ℝ)

/-- Lipschitz characterization `cubeUnitLipSmooth e = {f ∈ C^∞_str | ∃ K < 1, LipOn K f}`. -/
theorem cubeUnitLip_eq_lipschitz {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    cubeUnitLipSmooth e = {f | f ∈ cubeStratifiedSmooth e ∧
      ∃ K : ℝ≥0, K < 1 ∧ LipschitzOnWith K f.extend (cubeSet e)} := by
  ext f
  simp [mem_cubeUnitLip_iff,
    CompactContDiffMap.derivNorm_one_lt_one_iff_exists_lipschitzOnWith
      (isCompact_cubeSet e) (convex_cubeSet e) (interior_cubeSet_nonempty e) le_top f]

/-- Every boundary-vanishing sub-unit Lipschitz field on the cube is stratified: `𝒰₁ ⊆ 𝒱₁`. -/
theorem cubeBoundaryUnitLip_subset_cubeUnitLip {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    cubeBoundaryUnitLip e ⊆ cubeUnitLipSmooth e := fun _ hf ↦
  (mem_cubeUnitLip_iff).mpr ⟨boundaryVanishing_le_cubeStratifiedSubmodule ⊤ e hf.1, hf.2⟩

/-- In dimension `d = 1`, `cubeBoundaryUnitLip e` and `cubeUnitLipSmooth e` coincide. -/
theorem cubeBoundaryUnitLip_eq_cubeUnitLip_of_one (e : E ≃L[ℝ] (Fin 1 → ℝ)) :
    cubeBoundaryUnitLip e = cubeUnitLipSmooth e := by
  ext f; simp [mem_cubeBoundaryUnitLip_iff, mem_cubeUnitLip_iff,
    boundaryVanishing_eq_cubeStratifiedSubmodule_of_one ⊤ e]

/-- In dimension `2 ≤ d`, `cubeBoundaryUnitLip e` is strictly contained in `cubeUnitLipSmooth e`. -/
theorem cubeBoundaryUnitLip_ssubset_cubeUnitLip {d : ℕ} (hd : 2 ≤ d) (e : E ≃L[ℝ] (Fin d → ℝ)) :
    cubeBoundaryUnitLip e ⊂ cubeUnitLipSmooth e := by
  refine ssubset_iff_subset_ne.mpr ⟨cubeBoundaryUnitLip_subset_cubeUnitLip e, fun hEq ↦ ?_⟩
  obtain ⟨f, hf_str, hf_nbdry, hf_norm⟩ :=
    exists_cubeStratified_not_boundaryVanishing_derivNorm_lt_one ⊤ hd e
  have hf_in : f ∈ cubeUnitLipSmooth e := (mem_cubeUnitLip_iff).mpr ⟨hf_str, hf_norm⟩
  rw [← hEq] at hf_in; exact hf_nbdry hf_in.1

/-- Identity connected component `Diff_∂(Ω)_0` of `CompactBoundaryFixingDiff ⊤ (cubeSet e)`. -/
def cubeBoundaryFixingConnectedComponent {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    Subgroup (CompactBoundaryFixingDiff (⊤ : ℕ∞) (cubeSet e)) :=
  let _ := completeSpace_of_equiv_fin e
  @Subgroup.connectedComponentOfOne (CompactBoundaryFixingDiff (⊤ : ℕ∞) (cubeSet e))
    (@instTopologicalSpaceSubtype _ _ (cubeDiffeoTopology (⊤ : ℕ∞) e)) _
    (CompactDiffeomorph.isTopologicalGroup_boundaryFixingSubgroup
      (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e))

theorem cubeBoundaryFixingConnectedComponent_def {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    (cubeBoundaryFixingConnectedComponent e :
        Set (CompactBoundaryFixingDiff (⊤ : ℕ∞) (cubeSet e))) =
      @connectedComponent (CompactBoundaryFixingDiff (⊤ : ℕ∞) (cubeSet e))
        (@instTopologicalSpaceSubtype _ _ (cubeDiffeoTopology (⊤ : ℕ∞) e)) 1 := by rfl

@[simp, grind =] theorem mem_cubeBoundaryFixingConnectedComponent_iff {d : ℕ}
    {e : E ≃L[ℝ] (Fin d → ℝ)} {φ : CompactBoundaryFixingDiff (⊤ : ℕ∞) (cubeSet e)} :
    φ ∈ cubeBoundaryFixingConnectedComponent e ↔
      φ ∈ @connectedComponent (CompactBoundaryFixingDiff (⊤ : ℕ∞) (cubeSet e))
        (@instTopologicalSpaceSubtype _ _ (cubeDiffeoTopology (⊤ : ℕ∞) e)) 1 := Iff.rfl

/-- Inclusion of `Diff_∂(Ω)_0` into `Diff(Ω)_0` via subgroup subtype coercion. -/
theorem cubeBoundaryFixingConnectedComponent_mapsTo_cubeConnectedComponent {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) :
    MapsTo (Subtype.val : CompactBoundaryFixingDiff (⊤ : ℕ∞) (cubeSet e) →
        CompactSmoothDiffeomorph (cubeSet e))
      (cubeBoundaryFixingConnectedComponent e) (cubeConnectedComponent e) := by
  let _ := cubeDiffeoTopology (⊤ : ℕ∞) e
  have _ := isTopologicalGroup_cubeDiffeo (⊤ : ℕ∞) e
  have _ := completeSpace_of_equiv_fin e
  have _ := CompactDiffeomorph.isTopologicalGroup_boundaryFixingSubgroup (m := ⊤)
    (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e)
  intro φ hφ
  rw [SetLike.mem_coe, mem_cubeConnectedComponentOfOne_iff,
    ← Subgroup.mem_connectedComponentOfOne_iff]
  exact (Subgroup.map_connectedComponentOfOne_le (G := CompactBoundaryFixingDiff ⊤ (cubeSet e))
    (G' := CompactSmoothDiffeomorph (cubeSet e))
    (f := (CompactDiffeomorph.boundaryFixingSubgroup ⊤ (cubeSet e)).subtype)
    continuous_subtype_val) ⟨φ, hφ, rfl⟩

/-- `cubeBoundaryUnitLip e ⊆ κ(Diff_∂(Ω)_0)` (viewed in `CompactSmoothMap (cubeSet e) E`). -/
theorem cubeBoundaryUnitLip_subset_kappa_boundaryFixingConnectedComponent {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) :
    cubeBoundaryUnitLip e ⊆ CompactDiffeomorph.kappa ''
      (Subtype.val '' (cubeBoundaryFixingConnectedComponent e :
        Set (CompactBoundaryFixingDiff (⊤ : ℕ∞) (cubeSet e)))) := by
  have _ := completeSpace_of_equiv_fin e
  have hΩc := isCompact_cubeSet e; have hΩv := convex_cubeSet e
  have hΩi := interior_cubeSet_nonempty e
  intro f hf
  let f' : CompactContDiffMap.boundaryVanishingSubmodule ⊤ (cubeSet e) E := ⟨f, hf.1⟩
  let φ : CompactBoundaryFixingDiff (⊤ : ℕ∞) (cubeSet e) :=
    ⟨ofBoundaryVanishingDerivNormLtOne hΩc hΩv hΩi le_top f'.2 hf.2,
      ofBoundaryVanishingDerivNormLtOne_mem_boundaryFixing hΩc hΩv hΩi le_top f'.2 hf.2⟩
  have hφ_mem : φ ∈ cubeBoundaryFixingConnectedComponent e :=
    unitLipBallBoundaryFixing_subset_connectedComponentOfOne hΩc hΩv hΩi le_top (by
      rw [mem_unitLipBallBoundaryFixing_iff]
      simpa [φ, kappa_ofBoundaryVanishingDerivNormLtOne] using hf.2)
  exact ⟨φ.1, ⟨φ, hφ_mem, rfl⟩,
    kappa_ofBoundaryVanishingDerivNormLtOne hΩc hΩv hΩi le_top f'.2 hf.2⟩

/-- `cubeBoundaryUnitLip e ⊆ κ(Diff_∂(Ω) ∩ Diff(Ω)_0)`. -/
theorem cubeBoundaryUnitLip_subset_kappa_boundaryFixing_inter_connectedComponent {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) :
    cubeBoundaryUnitLip e ⊆ CompactDiffeomorph.kappa ''
      ((CompactDiffeomorph.boundaryFixingSubgroup (⊤ : ℕ∞) (cubeSet e) :
          Set (CompactSmoothDiffeomorph (cubeSet e))) ∩
        (cubeConnectedComponent e : Set (CompactSmoothDiffeomorph (cubeSet e)))) := by
  refine (cubeBoundaryUnitLip_subset_kappa_boundaryFixingConnectedComponent e).trans ?_
  refine Set.image_mono ?_; rintro _ ⟨φ, hφ, rfl⟩
  exact ⟨φ.2, cubeBoundaryFixingConnectedComponent_mapsTo_cubeConnectedComponent e hφ⟩

/-- `cubeBoundaryUnitLip e ⊆ κ(Diff_∂(Ω))`. -/
theorem cubeBoundaryUnitLip_subset_kappa_boundaryFixing {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    cubeBoundaryUnitLip e ⊆ CompactDiffeomorph.kappa ''
      (CompactDiffeomorph.boundaryFixingSubgroup (⊤ : ℕ∞) (cubeSet e) :
        Set (CompactSmoothDiffeomorph (cubeSet e))) :=
  (cubeBoundaryUnitLip_subset_kappa_boundaryFixing_inter_connectedComponent e).trans
    (Set.image_mono Set.inter_subset_left)

/-- `κ(Diff_∂(Ω)_0) ⊆ κ(Diff(Ω)_0)`. -/
theorem kappa_boundaryFixingConnectedComponent_subset_kappa_connectedComponent {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) :
    CompactDiffeomorph.kappa '' (Subtype.val '' (cubeBoundaryFixingConnectedComponent e :
        Set (CompactBoundaryFixingDiff (⊤ : ℕ∞) (cubeSet e)))) ⊆
      CompactDiffeomorph.kappa ''
        (cubeConnectedComponent e : Set (CompactSmoothDiffeomorph (cubeSet e))) := by
  refine Set.image_mono ?_; rintro _ ⟨φ, hφ, rfl⟩
  exact cubeBoundaryFixingConnectedComponent_mapsTo_cubeConnectedComponent e hφ

/-- For `2 ≤ d`, `κ(Diff_∂(Ω) ∩ Diff(Ω)_0) ⊂ κ(Diff(Ω)_0)`. -/
theorem kappa_boundaryFixing_inter_ssubset_kappa_connectedComponent {d : ℕ} (hd : 2 ≤ d)
    (e : E ≃L[ℝ] (Fin d → ℝ)) :
    CompactDiffeomorph.kappa ''
        ((CompactDiffeomorph.boundaryFixingSubgroup (⊤ : ℕ∞) (cubeSet e) :
            Set (CompactSmoothDiffeomorph (cubeSet e))) ∩
          (cubeConnectedComponent e : Set (CompactSmoothDiffeomorph (cubeSet e)))) ⊂
      CompactDiffeomorph.kappa ''
        (cubeConnectedComponent e : Set (CompactSmoothDiffeomorph (cubeSet e))) := by
  refine ssubset_iff_subset_ne.mpr ⟨Set.image_mono Set.inter_subset_right, fun hEq ↦ ?_⟩
  obtain ⟨f, hf_str, hf_nbdry, hf_norm⟩ :=
    exists_cubeStratified_not_boundaryVanishing_derivNorm_lt_one ⊤ hd e
  have hf_in : f ∈ CompactDiffeomorph.kappa ''
      (cubeConnectedComponent e : Set (CompactSmoothDiffeomorph (cubeSet e))) :=
    cubeUnitLipSmooth_subset_image_kappa e ((mem_cubeUnitLip_iff).mpr ⟨hf_str, hf_norm⟩)
  rw [← hEq, image_kappa_boundaryFixing_inter_connectedComponentOfOne] at hf_in
  exact hf_nbdry hf_in.2

/-- For `2 ≤ d`, `κ(Diff_∂(Ω)_0) ⊂ κ(Diff(Ω)_0)`. -/
theorem kappa_boundaryFixingConnectedComponent_ssubset_kappa_connectedComponent {d : ℕ} (hd : 2 ≤ d)
    (e : E ≃L[ℝ] (Fin d → ℝ)) :
    CompactDiffeomorph.kappa '' (Subtype.val '' (cubeBoundaryFixingConnectedComponent e :
        Set (CompactBoundaryFixingDiff (⊤ : ℕ∞) (cubeSet e)))) ⊂
      CompactDiffeomorph.kappa ''
        (cubeConnectedComponent e : Set (CompactSmoothDiffeomorph (cubeSet e))) := by
  refine ssubset_of_subset_of_ssubset (Set.image_mono ?_)
    (kappa_boundaryFixing_inter_ssubset_kappa_connectedComponent hd e)
  rintro _ ⟨φ, hφ, rfl⟩
  exact ⟨φ.2, cubeBoundaryFixingConnectedComponent_mapsTo_cubeConnectedComponent e hφ⟩

private def conjDiffeo {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {Ω₁ : Set E₁} {Ω₂ : Set E₂}
    (L : E₁ ≃L[ℝ] E₂) (h₁₂ : ∀ x, x ∈ Ω₁ → L x ∈ Ω₂) (h₂₁ : ∀ y, y ∈ Ω₂ → L.symm y ∈ Ω₁)
    (φ : CompactSmoothDiffeomorph Ω₁) : CompactSmoothDiffeomorph Ω₂ where
  toFun y := ⟨L (φ ⟨L.symm y.1, h₂₁ y.1 y.2⟩).1, h₁₂ _ (φ ⟨L.symm y.1, h₂₁ y.1 y.2⟩).2⟩
  invFun y := ⟨L (φ⁻¹ ⟨L.symm y.1, h₂₁ y.1 y.2⟩).1, h₁₂ _ (φ⁻¹ ⟨L.symm y.1, h₂₁ y.1 y.2⟩).2⟩
  left_inv y := Subtype.ext <| by
    simp only [CompactDiffeomorph.inv_apply, Subtype.coe_eta, L.symm_apply_apply,
      CompactDiffeomorph.symm_apply_apply, L.apply_symm_apply]
  right_inv y := Subtype.ext <| by
    simp only [CompactDiffeomorph.inv_apply, Subtype.coe_eta, L.symm_apply_apply,
      CompactDiffeomorph.apply_symm_apply, L.apply_symm_apply]
  contDiffOn_toFun' := CompactContDiffMap.contDiffOn_extend_of_eqOn
    (L.contDiff.comp_contDiffOn (φ.contDiffOn_extend_toFun.comp L.symm.contDiff.contDiffOn h₂₁))
    fun y ↦ by
      dsimp only [Function.comp_apply]
      rw [φ.toCompactContDiffMap.extend_apply_of_mem (h₂₁ y.1 y.2),
        CompactDiffeomorph.toCompactContDiffMap_apply]
  contDiffOn_invFun' := CompactContDiffMap.contDiffOn_extend_of_eqOn
    (L.contDiff.comp_contDiffOn (φ⁻¹.contDiffOn_extend_toFun.comp L.symm.contDiff.contDiffOn h₂₁))
    fun y ↦ by
      dsimp only [Function.comp_apply]
      rw [φ⁻¹.toCompactContDiffMap.extend_apply_of_mem (h₂₁ y.1 y.2),
        CompactDiffeomorph.toCompactContDiffMap_apply]

/-- In dimension `d = 1`, `Diff_∂([0, 1]) = Diff([0, 1])_0`. -/
theorem boundaryFixing_eq_cubeConnectedComponent_of_one (e : E ≃L[ℝ] (Fin 1 → ℝ)) :
    CompactDiffeomorph.boundaryFixingSubgroup (⊤ : ℕ∞) (cubeSet e) = cubeConnectedComponent e := by
  ext φ; constructor
  · intro hφ
    have _ := completeSpace_of_equiv_fin e
    let e₁ : E ≃L[ℝ] ℝ := e.trans realFinOneEquiv.symm
    have he₁_mem : ∀ x : E, x ∈ cubeSet e ↔ e₁ x ∈ Icc (0 : ℝ) 1 := fun x ↦ by
      rw [mem_cubeSet_iff, Fin.forall_fin_one]; rfl
    have he₁_symm : ∀ s ∈ Icc (0 : ℝ) 1, e₁.symm s ∈ cubeSet e := fun s hs ↦
      (he₁_mem _).mpr (by simpa using hs)
    let ψ : CompactSmoothDiffeomorph (Icc (0 : ℝ) 1) :=
      conjDiffeo e₁ (fun x hx ↦ (he₁_mem x).mp hx) he₁_symm φ
    have hψ_bdry : ψ ∈ CompactBoundaryFixingDiff (⊤ : ℕ∞) (Icc (0 : ℝ) 1) := fun s hs_fr ↦ by
      rw [frontier_Icc zero_le_one] at hs_fr
      have hsx_fr : e₁.symm s.1 ∈ frontier (cubeSet e) := by
        rw [frontier_cubeSet]; refine mem_iUnion.mpr ⟨0, ?_⟩
        rcases hs_fr with h0 | h1
        · exact Or.inl ⟨he₁_symm s.1 s.2, by simpa [e₁] using h0⟩
        · exact Or.inr ⟨he₁_symm s.1 s.2, by simpa [e₁] using mem_singleton_iff.mp h1⟩
      have hfix := congrArg (fun u : cubeSet e ↦ e₁ u.1)
        (hφ ⟨e₁.symm s.1, he₁_symm s.1 s.2⟩ hsx_fr)
      simp only [e₁.apply_symm_apply] at hfix
      exact Subtype.ext hfix
    let g := CompactDiffeomorph.kappa ψ
    have hg_bdry : g ∈ CompactContDiffMap.boundaryVanishingSubmodule ⊤ (Icc (0 : ℝ) 1) ℝ :=
      CompactDiffeomorph.kappa_mem_boundaryVanishing_iff.mpr hψ_bdry
    have hg_deriv : ∀ s ∈ Icc (0 : ℝ) 1, -1 < derivWithin g.extend (Icc (0 : ℝ) 1) s :=
      (mem_range_boundaryGlobalChart_Icc_iff zero_lt_one (f := ⟨g, hg_bdry⟩)).mp
        ⟨⟨ψ, hψ_bdry⟩, Subtype.ext (by rw [coe_boundaryGlobalChartCm])⟩
    have htg_bdry : ∀ t : unitInterval, (t : ℝ) • g ∈
        CompactContDiffMap.boundaryVanishingSubmodule ⊤ (Icc (0 : ℝ) 1) ℝ :=
      fun t ↦ (CompactContDiffMap.boundaryVanishingSubmodule ⊤ (Icc (0 : ℝ) 1) ℝ).smul_mem _ hg_bdry
    have htg_deriv : ∀ t : unitInterval, ∀ s ∈ Icc (0 : ℝ) 1,
        -1 < derivWithin ((t : ℝ) • g).extend (Icc (0 : ℝ) 1) s := fun t s hs ↦ by
      have hdiff := (g.contDiffOn_extend.differentiableOn (by simp) s hs).hasDerivWithinAt
      rw [CompactContDiffMap.extend_smul, (hdiff.const_smul (t : ℝ)).derivWithin
        (uniqueDiffOn_Icc zero_lt_one s hs), smul_eq_mul]
      have hg_s := hg_deriv s hs
      by_cases hneg : derivWithin g.extend (Icc (0 : ℝ) 1) s < 0 <;> nlinarith [t.2.1, t.2.2]
    let θ (t : unitInterval) : CompactSmoothDiffeomorph (Icc (0 : ℝ) 1) :=
      ofIntervalDerivGtNegOne zero_lt_one (htg_bdry t) (htg_deriv t)
    let γ : unitInterval → CompactSmoothDiffeomorph (cubeSet e) := fun t ↦
      conjDiffeo e₁.symm he₁_symm (fun x hx ↦ by simpa using (he₁_mem x).mp hx) (θ t)
    have hγ_kappa : ∀ t : unitInterval,
        CompactDiffeomorph.kappa (γ t) = (t : ℝ) • CompactDiffeomorph.kappa φ := fun t ↦ by
      ext x
      have hψ_val : (ψ ⟨e₁ x.1, (he₁_mem x.1).mp x.2⟩ : ℝ) = e₁ (φ x).1 :=
        congrArg (fun u : cubeSet e ↦ e₁ (φ u).1) (Subtype.ext (e₁.symm_apply_apply x.1))
      have hθ : (θ t ⟨e₁ x.1, (he₁_mem x.1).mp x.2⟩ : ℝ) =
          e₁ x.1 + (t : ℝ) * (e₁ (φ x).1 - e₁ x.1) := by simp [θ, g, hψ_val]
      rw [CompactDiffeomorph.kappa_apply]
      change e₁.symm (θ t ⟨e₁ x.1, (he₁_mem x.1).mp x.2⟩).1 - x.1 = (t : ℝ) • ((φ x).1 - x.1)
      rw [hθ, ← smul_eq_mul (t : ℝ), map_add, map_smul, map_sub, e₁.symm_apply_apply,
        e₁.symm_apply_apply]
      abel
    have hΩc := isCompact_cubeSet e; have hΩu := uniqueDiffOn_cubeSet e
    let _ := CompactContDiffMap.topology (m := ⊤) (F := E) hΩc hΩu
    let _ := cubeDiffeoTopology ⊤ e; have _ := isTopologicalGroup_cubeDiffeo ⊤ e
    have _ : ContinuousSMul ℝ (CompactSmoothMap (cubeSet e) E) :=
      CompactContDiffMap.continuousSMul hΩc hΩu
    have hγ0 : γ 0 = 1 := CompactDiffeomorph.kappa_injective (by simp [hγ_kappa])
    have hγ1 : γ 1 = φ := CompactDiffeomorph.kappa_injective (by simpa using hγ_kappa 1)
    exact (mem_cubeConnectedComponentOfOne_iff).mpr <|
      pathComponent_subset_component (1 : CompactSmoothDiffeomorph (cubeSet e))
        ⟨{ toFun := γ
           continuous_toFun := (CompactDiffeomorph.isEmbedding_kappa hΩc hΩu).continuous_iff.mpr <|
             (continuous_subtype_val.smul continuous_const).congr fun t ↦ (hγ_kappa t).symm
           source' := hγ0, target' := hγ1 }⟩
  · intro hφ
    rw [← CompactDiffeomorph.kappa_mem_boundaryVanishing_iff,
      boundaryVanishing_eq_cubeStratifiedSubmodule_of_one ⊤ e]
    exact kappa_mem_cubeStratifiedSubmodule_of_mem_connectedComponentOfOne e le_top hφ

/-- In dimension `d = 1`, `κ(Diff_∂([0, 1])) = κ(Diff([0, 1])_0)`. -/
theorem kappa_boundaryFixing_eq_kappa_connectedComponent_of_one (e : E ≃L[ℝ] (Fin 1 → ℝ)) :
    CompactDiffeomorph.kappa ''
        (CompactDiffeomorph.boundaryFixingSubgroup (⊤ : ℕ∞) (cubeSet e) :
          Set (CompactSmoothDiffeomorph (cubeSet e))) =
      CompactDiffeomorph.kappa ''
        (cubeConnectedComponent e : Set (CompactSmoothDiffeomorph (cubeSet e))) :=
  congrArg (CompactDiffeomorph.kappa '' ·)
    (congrArg SetLike.coe (boundaryFixing_eq_cubeConnectedComponent_of_one e))

private lemma cubeBoundaryBumpWitness {d : ℕ} (hd : 1 ≤ d) (e : E ≃L[ℝ] (Fin d → ℝ)) :
    ∃ f : CompactSmoothMap (cubeSet e) E,
      f ∈ CompactDiffeomorph.kappa '' (Subtype.val '' (cubeBoundaryFixingConnectedComponent e :
        Set (CompactBoundaryFixingDiff (⊤ : ℕ∞) (cubeSet e)))) ∧
      ¬ CompactContDiffMap.derivNorm 1 f < 1 := by
  have _ := completeSpace_of_equiv_fin e
  let j0 : Fin d := ⟨0, hd⟩
  let v0 : E := e.symm (Pi.single j0 1)
  have hv0_ne : v0 ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun u : E ↦ e u j0) h0; simp [v0] at h
  let L : Fin d → (E →L[ℝ] ℝ) := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) i).comp e.toContinuousLinearMap
  let g : ℝ → ℝ := fun u ↦ 2 * u * (1 - u) ^ 2
  let b : E → ℝ := fun x ↦ ∏ i ∈ Finset.univ.erase j0, 4 * L i x * (1 - L i x)
  let h : E → ℝ := fun x ↦ g (L j0 x) * b x
  have hg_cd : ContDiff ℝ ∞ g := by fun_prop
  have hb_cd : ContDiff ℝ ∞ b := contDiff_prod fun i _ ↦
    (contDiff_const.mul (L i).contDiff).mul (contDiff_const.sub (L i).contDiff)
  have hh_cd : ContDiff ℝ ∞ h := (hg_cd.comp (L j0).contDiff).mul hb_cd
  have hb_bounds : ∀ x ∈ cubeSet e, 0 ≤ b x ∧ b x ≤ 1 := fun x hx ↦ by
    have hx' := (mem_cubeSet_iff e).mp hx
    refine ⟨Finset.prod_nonneg fun i _ ↦ ?_, Finset.prod_le_one₀ (fun i _ ↦ ?_) fun i _ ↦ ?_⟩
    · have hi := hx' i; change L i x ∈ Icc 0 1 at hi; nlinarith [hi.1, hi.2]
    · have hi := hx' i; change L i x ∈ Icc 0 1 at hi; nlinarith [hi.1, hi.2]
    · nlinarith [sq_nonneg (1 - 2 * L i x)]
  have hb_const : ∀ (x : E) (r : ℝ), b (x + r • v0) = b x := fun x r ↦
    Finset.prod_congr rfl fun i hi ↦ by
      have hLi : L i (x + r • v0) = L i x := by
        simp [L, v0, Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1]
      rw [hLi]
  have hb_update : ∀ (y : E) (u : ℝ), b (e.symm (Function.update (e y) j0 u)) = b y := fun y u ↦
    Finset.prod_congr rfl fun i hi ↦ by
      have hLi : L i (e.symm (Function.update (e y) j0 u)) = L i y := by
        simp [L, Function.update_of_ne (Finset.mem_erase.mp hi).1]
      rw [hLi]
  have hh_bdry : ∀ x ∈ frontier (cubeSet e), h x = 0 := fun x hx_fr ↦ by
    rw [frontier_cubeSet] at hx_fr; obtain ⟨i, hi⟩ := mem_iUnion.mp hx_fr
    have hi01 : L i x = 0 ∨ L i x = 1 := hi.imp And.right And.right
    by_cases hij : i = j0
    · subst hij; rcases hi01 with h0 | h0 <;> simp [h, g, h0]
    · have hb0 : b x = 0 := Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
        (by rcases hi01 with h0 | h0 <;> simp [h0])
      simp [h, hb0]
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (2 * (1 - u) * (1 - 3 * u)) u := fun u ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (↑(2 : ℕ) * (1 - u) ^ (2 - 1) * (-1)) u :=
      ((hasDerivAt_id u).const_sub 1).pow 2
    convert h1.mul h2 using 1; ring
  have hg_deriv_ge : ∀ u ∈ Icc (0 : ℝ) 1, -(2 / 3 : ℝ) ≤ 2 * (1 - u) * (1 - 3 * u) := fun u _ ↦ by
    nlinarith [sq_nonneg (u - 2 / 3)]
  have hψ_mono : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      StrictMonoOn (fun u : ℝ ↦ u + s * g u) (Icc (0 : ℝ) 1) := fun {s} hs0 hs1 ↦
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) (continuous_id.add (continuous_const.mul
      (hg_cd.continuous))).continuousOn fun u hu ↦ by
      rw [interior_Icc] at hu
      have hd : HasDerivAt (fun t : ℝ ↦ t + s * g t) (1 + s * (2 * (1 - u) * (1 - 3 * u))) u :=
        (hasDerivAt_id u).add ((hg_deriv u).const_mul s)
      rw [hd.deriv]; have hge := hg_deriv_ge u (Ioo_subset_Icc_self hu); nlinarith
  let f : CompactSmoothMap (cubeSet e) E :=
    CompactContDiffMap.ofContDiff (fun x ↦ h x • v0) (hh_cd.smul contDiff_const)
  have hf_bdry : f ∈ CompactContDiffMap.boundaryVanishingSubmodule ⊤ (cubeSet e) E := fun x hx ↦ by
    change h x.1 • v0 = 0; rw [hh_bdry x.1 hx, zero_smul]
  have hΩc := isCompact_cubeSet e; have hΩu := uniqueDiffOn_cubeSet e
  have hpath : ∀ t : unitInterval, ∃ φ : CompactBoundaryFixingDiff (⊤ : ℕ∞) (cubeSet e),
      ∀ x : cubeSet e, (φ.1 x : E) = x.1 + (t : ℝ) • f x := fun t ↦ by
    let F : E → E := fun x ↦ x + ((t : ℝ) * h x) • v0
    have hF_cd : ContDiff ℝ ∞ F := contDiff_id.add ((contDiff_const.mul hh_cd).smul contDiff_const)
    have hF_coord_ne : ∀ (x : E) {i : Fin d}, i ≠ j0 → e (F x) i = e x i := fun x i hij ↦ by
      simp [F, v0, Pi.single_eq_of_ne hij]
    have hF_coord_j0 : ∀ x : E, e (F x) j0 = e x j0 + ((t : ℝ) * b x) * g (e x j0) := fun x ↦ by
      simp only [F, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, v0,
        ContinuousLinearEquiv.apply_symm_apply, Pi.single_eq_same, mul_one, h, L,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearEquiv.coe_coe]
      ring
    have hF_inj : InjOn F (cubeSet e) := fun x hx y hy hxy ↦ by
      have hx' := (mem_cubeSet_iff e).mp hx; have hy' := (mem_cubeSet_iff e).mp hy
      have hne : ∀ {i : Fin d}, i ≠ j0 → e x i = e y i := fun {i} hij ↦ by
        have h1 := congrArg (fun u : E ↦ e u i) hxy
        rwa [hF_coord_ne x hij, hF_coord_ne y hij] at h1
      have hbx : b x = b y := Finset.prod_congr rfl fun i hi ↦ by
        change 4 * e x i * (1 - e x i) = 4 * e y i * (1 - e y i)
        rw [hne (Finset.mem_erase.mp hi).1]
      have h0 : (fun u : ℝ ↦ u + ((t : ℝ) * b x) * g u) (e x j0) =
          (fun u : ℝ ↦ u + ((t : ℝ) * b x) * g u) (e y j0) := by
        have h1 := congrArg (fun u : E ↦ e u j0) hxy
        simpa [hF_coord_j0, hbx] using h1
      have hj0 := (hψ_mono (mul_nonneg t.2.1 (hb_bounds x hx).1)
        (by nlinarith [t.2.1, t.2.2, (hb_bounds x hx).1, (hb_bounds x hx).2])).injOn
        (hx' j0) (hy' j0) h0
      exact e.injective <| funext fun i ↦ by
        by_cases hij : i = j0 <;> [exact hij ▸ hj0; exact hne hij]
    have hF_im : F '' cubeSet e = cubeSet e := by
      refine Subset.antisymm (image_subset_iff.mpr fun x hx ↦ (mem_cubeSet_iff e).mpr fun i ↦ ?_)
        fun y hy ↦ ?_
      · have hx' := (mem_cubeSet_iff e).mp hx
        by_cases hij : i = j0
        · subst hij; rw [hF_coord_j0]
          have hm := (hψ_mono (mul_nonneg t.2.1 (hb_bounds x hx).1)
            (by nlinarith [t.2.1, t.2.2, (hb_bounds x hx).1, (hb_bounds x hx).2])).monotoneOn
          exact ⟨by simpa [g] using hm (left_mem_Icc.mpr zero_le_one) (hx' j0) (hx' j0).1,
            by simpa [g] using hm (hx' j0) (right_mem_Icc.mpr zero_le_one) (hx' j0).2⟩
        · rw [hF_coord_ne x hij]; exact hx' i
      · have hy' := (mem_cubeSet_iff e).mp hy
        let s : ℝ := (t : ℝ) * b y
        have hmem_iv : e y j0 ∈ Icc ((fun u ↦ u + s * g u) 0) ((fun u ↦ u + s * g u) 1) := by
          simpa [g] using hy' j0
        obtain ⟨u, hu, hFu⟩ := intermediate_value_Icc (zero_le_one' ℝ)
          (continuous_id.add (continuous_const.mul hg_cd.continuous)).continuousOn hmem_iv
        have hFu' : u + s * g u = e y j0 := hFu
        let x := e.symm (Function.update (e y) j0 u)
        have hx : x ∈ cubeSet e := (mem_cubeSet_iff e).mpr fun i ↦ by
          by_cases hij : i = j0 <;> [simp [x, hij, hu]; simp [x, Function.update_of_ne hij, hy' i]]
        refine ⟨x, hx, e.injective <| funext fun i ↦ ?_⟩
        by_cases hij : i = j0
        · subst hij; rw [hF_coord_j0]; simp only [x, ContinuousLinearEquiv.apply_symm_apply,
            Function.update_self, hb_update]; exact hFu'
        · rw [hF_coord_ne x hij]; simp [x, Function.update_of_ne hij]
    have hF_unit : ∀ x ∈ cubeSet e, IsUnit (fderivWithin ℝ F (cubeSet e) x) := fun x hx ↦ by
      have hx' := (mem_cubeSet_iff e).mp hx
      have hdiff := (hF_cd.differentiable (by simp) x).hasFDerivAt
      let α : E →L[ℝ] ℝ := (t : ℝ) • fderiv ℝ h x
      have hα_at : HasFDerivAt (fun z : E ↦ (t : ℝ) * h z) α x :=
        (hh_cd.differentiable (by simp) x).hasFDerivAt.const_mul (t : ℝ)
      have hfd : fderivWithin ℝ F (cubeSet e) x = ContinuousLinearMap.id ℝ E + α.smulRight v0 := by
        rw [(hdiff.hasFDerivWithinAt).fderivWithin (hΩu x hx)]
        exact ((hasFDerivAt_id x).add (hα_at.smul_const v0)).fderiv
      rw [hfd]
      have hline : HasDerivAt (fun r : ℝ ↦ (t : ℝ) * h (x + r • v0)) (α v0) 0 := by
        have hγ : HasDerivAt (fun r : ℝ ↦ x + r • v0) v0 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v0).const_add x
        have hα0 : HasFDerivAt (fun z : E ↦ (t : ℝ) * h z) α (x + (0 : ℝ) • v0) := by
          simpa using hα_at
        exact hα0.comp_hasDerivAt 0 hγ
      have hline2 : HasDerivAt (fun r : ℝ ↦ (t : ℝ) * (g (L j0 x + r) * b x))
          ((t : ℝ) * (b x * (2 * (1 - L j0 x) * (1 - 3 * L j0 x)))) 0 := by
        have harg : HasDerivAt (fun r : ℝ ↦ L j0 x + r) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (L j0 x)
        have hg0 : HasDerivAt g (2 * (1 - L j0 x) * (1 - 3 * L j0 x)) (L j0 x + 0) := by
          simpa using hg_deriv (L j0 x)
        exact (((hg0.comp 0 harg).mul_const (b x)).const_mul (t : ℝ)).congr_deriv (by ring)
      have heq_line : (fun r : ℝ ↦ (t : ℝ) * h (x + r • v0)) =
          fun r ↦ (t : ℝ) * (g (L j0 x + r) * b x) := funext fun r ↦ by
        have hLj : L j0 (x + r • v0) = L j0 x + r := by simp [L, v0]
        change (t : ℝ) * (g (L j0 (x + r • v0)) * b (x + r • v0)) = _
        rw [hLj, hb_const]
      have hαv : α v0 = (t : ℝ) * (b x * (2 * (1 - L j0 x) * (1 - 3 * L j0 x))) :=
        hline.unique (heq_line ▸ hline2)
      have h1α_pos : 0 < 1 + α v0 := by
        rw [hαv]; have hge := hg_deriv_ge (L j0 x) (hx' j0); have hbx := hb_bounds x hx
        have htb0 : 0 ≤ (t : ℝ) * b x := mul_nonneg t.2.1 hbx.1
        have htb1 : (t : ℝ) * b x ≤ 1 := (mul_le_of_le_one_right t.2.1 hbx.2).trans t.2.2
        by_cases hneg : 2 * (1 - L j0 x) * (1 - 3 * L j0 x) < 0 <;> nlinarith
      let c : ℝ := -(1 + α v0)⁻¹
      have hsm : ∀ a b' : ℝ, a + b' + a * b' * α v0 = 0 →
          (ContinuousLinearMap.id ℝ E + (a • α).smulRight v0) *
            (ContinuousLinearMap.id ℝ E + (b' • α).smulRight v0) = 1 := fun a b' hab ↦ by
        ext w; change (w + (b' * α w) • v0) + (a * α (w + (b' * α w) • v0)) • v0 = w
        simp only [map_add, map_smul, smul_eq_mul, add_assoc, ← add_smul]
        rw [show b' * α w + a * (α w + b' * α w * α v0) = α w * (a + b' + a * b' * α v0) by ring,
          hab, mul_zero, zero_smul, add_zero]
      have h1c : 1 + c + 1 * c * α v0 = 0 := by dsimp [c]; field_simp [h1α_pos.ne']; ring
      exact ⟨⟨ContinuousLinearMap.id ℝ E + α.smulRight v0,
        ContinuousLinearMap.id ℝ E + (c • α).smulRight v0,
        by simpa using hsm 1 c h1c, by simpa using hsm c 1 (by linarith)⟩, rfl⟩
    let e0 : cubeSet e ≃ cubeSet e := Equiv.ofBijective
      (fun x ↦ ⟨F x.1, hF_im.subset ⟨x.1, x.2, rfl⟩⟩)
      ⟨fun x y hxy ↦ Subtype.ext (hF_inj x.2 y.2 (congrArg Subtype.val hxy)),
       fun y ↦ let ⟨x, hx, hFx⟩ := hF_im.symm.subset y.2; ⟨⟨x, hx⟩, Subtype.ext hFx⟩⟩
    have _ : CompactSpace (cubeSet e) := isCompact_iff_compactSpace.mp hΩc
    have he0_cont : Continuous e0 := Topology.IsInducing.subtypeVal.continuous_iff.mpr <|
      (hF_cd.continuous.continuousOn.comp_continuous continuous_subtype_val fun x ↦ x.2).congr
        fun _ ↦ rfl
    let φ := CompactDiffeomorph.ofHomeomorphFDerivWithinIsUnit hΩu le_top
      he0_cont.homeoOfEquivCompactToT2 (CompactContDiffMap.contDiffOn_extend_of_eqOn
        hF_cd.contDiffOn fun _ ↦ rfl) fun x hx ↦ by
      rw [fderivWithin_congr (f := F)
        (fun y hy ↦ by rw [Subtype.val_injective.extend_apply _ (0 : E → E) ⟨y, hy⟩]; rfl)
        (by rw [Subtype.val_injective.extend_apply _ (0 : E → E) ⟨x, hx⟩]; rfl)]
      exact hF_unit x hx
    have hφ_apply : ∀ x : cubeSet e, (φ x : E) = x.1 + (t : ℝ) • f x := fun x ↦ by
      change F x.1 = _; simp [F, f, mul_smul]
    exact ⟨⟨φ, fun x hx ↦ Subtype.ext (by rw [hφ_apply x, hf_bdry x hx, smul_zero, add_zero])⟩,
      hφ_apply⟩
  let γ : unitInterval → CompactBoundaryFixingDiff (⊤ : ℕ∞) (cubeSet e) := fun t ↦ (hpath t).choose
  have hγ_kappa : ∀ t : unitInterval, CompactDiffeomorph.kappa (γ t).1 = (t : ℝ) • f := fun t ↦ by
    ext x; rw [CompactDiffeomorph.kappa_apply, (hpath t).choose_spec x]; abel
  let _ := CompactContDiffMap.topology (m := ⊤) (F := E) hΩc hΩu
  let _ := cubeDiffeoTopology ⊤ e
  have _ := CompactDiffeomorph.isTopologicalGroup_boundaryFixingSubgroup (m := ⊤) hΩc hΩu
  have _ := CompactContDiffMap.continuousSMul (𝕜 := ℝ) (m := ⊤) (F := E) hΩc hΩu
  have hγ_cont : Continuous γ := Topology.IsInducing.subtypeVal.continuous_iff.mpr <|
    (CompactDiffeomorph.isEmbedding_kappa hΩc hΩu).continuous_iff.mpr <|
      (continuous_subtype_val.smul continuous_const).congr fun t ↦ (hγ_kappa t).symm
  have h1_mem : γ 1 ∈ cubeBoundaryFixingConnectedComponent e :=
    pathComponent_subset_component (1 : CompactBoundaryFixingDiff (⊤ : ℕ∞) (cubeSet e))
      ⟨{ toFun := γ, continuous_toFun := hγ_cont,
         source' := Subtype.ext <| CompactDiffeomorph.kappa_injective (by simp [hγ_kappa]),
         target' := rfl }⟩
  refine ⟨f, ⟨(γ 1).1, ⟨γ 1, h1_mem, rfl⟩, by simpa using hγ_kappa 1⟩, fun hlt ↦ ?_⟩
  let p0 : E := e.symm (Function.update (fun _ : Fin d ↦ (1 / 2 : ℝ)) j0 0)
  have hp0 : p0 ∈ cubeSet e := (mem_cubeSet_iff e).mpr fun i ↦ by
    by_cases hij : i = j0 <;> [simp [p0, hij]; (simp [p0, Function.update_of_ne hij]; norm_num)]
  have hbp0 : b p0 = 1 := Finset.prod_eq_one fun i hi ↦ by
    have hLi : L i p0 = 1 / 2 := by
      simp [L, p0, Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [hLi]; norm_num
  have hpath_mem : MapsTo (fun r : ℝ ↦ p0 + r • v0) (Icc (0 : ℝ) 1) (cubeSet e) := fun r hr ↦
    (mem_cubeSet_iff e).mpr fun i ↦ by
      by_cases hij : i = j0
      · subst hij; simpa [p0, v0] using hr
      · simpa [p0, v0, Function.update_of_ne hij, Pi.single_eq_of_ne hij] using
          (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)
  have hcomp_deriv : HasDerivWithinAt (f.extend ∘ fun r : ℝ ↦ p0 + r • v0)
      ((fderivWithin ℝ f.extend (cubeSet e) p0) v0) (Icc (0 : ℝ) 1) 0 := by
    have h1 := (f.contDiffOn_extend.differentiableOn (by simp) p0 hp0).hasFDerivWithinAt
    have h2 : HasDerivWithinAt (fun r : ℝ ↦ p0 + r • v0) v0 (Icc (0 : ℝ) 1) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v0).const_add p0).hasDerivWithinAt
    exact (by simpa using h1 :
      HasFDerivWithinAt f.extend _ (cubeSet e) (p0 + (0 : ℝ) • v0)).comp_hasDerivWithinAt
      0 h2 hpath_mem
  have hcomp_eq : EqOn (f.extend ∘ fun r : ℝ ↦ p0 + r • v0) (fun r : ℝ ↦ g r • v0) (Icc 0 1) :=
    fun r hr ↦ by
      dsimp only [Function.comp_apply]; rw [f.extend_apply_of_mem (hpath_mem hr)]
      have hLj : L j0 (p0 + r • v0) = r := by simp [L, p0, v0]
      change (g (L j0 (p0 + r • v0)) * b (p0 + r • v0)) • v0 = _
      rw [hLj, hb_const, hbp0, mul_one]
  have hcomp_deriv2 : HasDerivWithinAt (f.extend ∘ fun r : ℝ ↦ p0 + r • v0)
      ((2 : ℝ) • v0) (Icc (0 : ℝ) 1) 0 := by
    have hg0 : HasDerivAt g 2 0 := by simpa using hg_deriv 0
    exact (hg0.smul_const v0).hasDerivWithinAt.congr hcomp_eq
      (hcomp_eq (left_mem_Icc.mpr zero_le_one))
  have hval : (fderivWithin ℝ f.extend (cubeSet e) p0) v0 = (2 : ℝ) • v0 := by
    have hu := uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one)
    rw [← hcomp_deriv.derivWithin hu, hcomp_deriv2.derivWithin hu]
  have hle : ‖(2 : ℝ) • v0‖ ≤ CompactContDiffMap.derivNorm 1 f * ‖v0‖ := by
    rw [← hval]
    exact ((fderivWithin ℝ f.extend (cubeSet e) p0).le_opNorm v0).trans
      (mul_le_mul_of_nonneg_right
        (CompactContDiffMap.norm_fderivWithin_le_derivNorm_one hΩc hΩu le_top f hp0)
        (norm_nonneg v0))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hle
  nlinarith [norm_pos_iff.mpr hv0_ne]

/-- For `1 ≤ d`, `𝒰₁ ⊂ κ(Diff_∂(Ω)_0)`. -/
theorem cubeBoundaryUnitLip_ssubset_kappa_boundaryFixingConnectedComponent {d : ℕ} (hd : 1 ≤ d)
    (e : E ≃L[ℝ] (Fin d → ℝ)) :
    cubeBoundaryUnitLip e ⊂ CompactDiffeomorph.kappa ''
      (Subtype.val '' (cubeBoundaryFixingConnectedComponent e :
        Set (CompactBoundaryFixingDiff (⊤ : ℕ∞) (cubeSet e)))) := by
  refine ssubset_iff_subset_ne.mpr
    ⟨cubeBoundaryUnitLip_subset_kappa_boundaryFixingConnectedComponent e, fun hEq ↦ ?_⟩
  obtain ⟨f, hf_mem, hf_not⟩ := cubeBoundaryBumpWitness hd e
  rw [← hEq] at hf_mem; exact hf_not hf_mem.2

/-- For `1 ≤ d`, `𝒰₁ ⊂ κ(Diff_∂(Ω))`. -/
theorem cubeBoundaryUnitLip_ssubset_kappa_boundaryFixing {d : ℕ} (hd : 1 ≤ d)
    (e : E ≃L[ℝ] (Fin d → ℝ)) :
    cubeBoundaryUnitLip e ⊂ CompactDiffeomorph.kappa ''
      (CompactDiffeomorph.boundaryFixingSubgroup (⊤ : ℕ∞) (cubeSet e) :
        Set (CompactSmoothDiffeomorph (cubeSet e))) := by
  refine ssubset_iff_subset_ne.mpr ⟨cubeBoundaryUnitLip_subset_kappa_boundaryFixing e, fun hEq ↦ ?_⟩
  obtain ⟨f, hf_mem, hf_not⟩ := cubeBoundaryBumpWitness hd e
  have hf_bf : f ∈ CompactDiffeomorph.kappa ''
      (CompactDiffeomorph.boundaryFixingSubgroup (⊤ : ℕ∞) (cubeSet e) :
        Set (CompactSmoothDiffeomorph (cubeSet e))) := by
    obtain ⟨φ, ⟨ψ, _, rfl⟩, rfl⟩ := hf_mem; exact ⟨ψ.1, ψ.2, rfl⟩
  rw [← hEq] at hf_bf; exact hf_not hf_bf.2

/-- For `1 ≤ d`, `𝒱₁ ⊂ κ(Diff(Ω)_0)`. -/
theorem cubeUnitLip_ssubset_kappa_connectedComponent {d : ℕ} (hd : 1 ≤ d)
    (e : E ≃L[ℝ] (Fin d → ℝ)) :
    cubeUnitLipSmooth e ⊂ CompactDiffeomorph.kappa ''
      (cubeConnectedComponent e : Set (CompactSmoothDiffeomorph (cubeSet e))) := by
  refine ssubset_iff_subset_ne.mpr ⟨cubeUnitLipSmooth_subset_image_kappa e, fun hEq ↦ ?_⟩
  obtain ⟨f, hf_mem, hf_not⟩ := cubeBoundaryBumpWitness hd e
  have hf_cc := kappa_boundaryFixingConnectedComponent_subset_kappa_connectedComponent e hf_mem
  rw [← hEq] at hf_cc; exact hf_not ((mem_cubeUnitLip_iff).mp hf_cc).2

/-- For `1 ≤ d`, `κ(Diff_∂(Ω)) ⊂ κ(Diff(Ω))`. -/
theorem kappa_boundaryFixing_ssubset_range_kappa {d : ℕ} (hd : 1 ≤ d) (e : E ≃L[ℝ] (Fin d → ℝ)) :
    CompactDiffeomorph.kappa ''
        (CompactDiffeomorph.boundaryFixingSubgroup (⊤ : ℕ∞) (cubeSet e) :
          Set (CompactSmoothDiffeomorph (cubeSet e))) ⊂
      Set.range (CompactDiffeomorph.kappa (m := ⊤) (Ω := cubeSet e)) := by
  refine ssubset_iff_subset_ne.mpr ⟨Set.image_subset_range _ _, fun hEq ↦ ?_⟩
  let R : E → E := fun x ↦ e.symm (fun i ↦ 1 - e x i)
  have hR_cd : ContDiff ℝ ∞ R :=
    e.symm.contDiff.comp (contDiff_pi.mpr fun i ↦
      contDiff_const.sub ((ContinuousLinearMap.proj (R := ℝ) i).contDiff.comp e.contDiff))
  have hR_mem : ∀ x : cubeSet e, R x.1 ∈ cubeSet e := fun x ↦ (mem_cubeSet_iff e).mpr fun i ↦ by
    have hxi := (mem_cubeSet_iff e).mp x.2 i
    simp only [R, ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨sub_nonneg.mpr hxi.2, sub_le_self 1 hxi.1⟩
  let φ : CompactSmoothDiffeomorph (cubeSet e) :=
    { toFun := fun x ↦ ⟨R x.1, hR_mem x⟩
      invFun := fun x ↦ ⟨R x.1, hR_mem x⟩
      left_inv := fun x ↦ Subtype.ext <| e.injective <| funext fun i ↦ by simp [R]
      right_inv := fun x ↦ Subtype.ext <| e.injective <| funext fun i ↦ by simp [R]
      contDiffOn_toFun' := CompactContDiffMap.contDiffOn_extend_of_eqOn hR_cd.contDiffOn
        fun _ ↦ rfl
      contDiffOn_invFun' := CompactContDiffMap.contDiffOn_extend_of_eqOn hR_cd.contDiffOn
        fun _ ↦ rfl }
  have hk_in : CompactDiffeomorph.kappa φ ∈ Set.range (CompactDiffeomorph.kappa (m := ⊤)
      (Ω := cubeSet e)) := ⟨φ, rfl⟩
  rw [← hEq] at hk_in; obtain ⟨ψ, hψ_bdry, hψ_eq⟩ := hk_in
  have hφ_bdry := (CompactDiffeomorph.kappa_injective hψ_eq) ▸ hψ_bdry
  let j0 : Fin d := ⟨0, hd⟩
  have h0_fr : (0 : E) ∈ frontier (cubeSet e) := by
    rw [frontier_cubeSet]; exact mem_iUnion.mpr ⟨j0, Or.inl ⟨zero_mem_cubeSet e, by simp⟩⟩
  have hfix : e (R 0) j0 = e (0 : E) j0 :=
    congrArg (fun u : cubeSet e ↦ e u.1 j0) (hφ_bdry ⟨0, zero_mem_cubeSet e⟩ h0_fr)
  simp [R] at hfix

/-- For `1 ≤ d`, `κ(Diff(Ω)_0) ⊂ C^∞_str(Ω, E)`. -/
theorem kappa_connectedComponent_ssubset_stratified {d : ℕ} (hd : 1 ≤ d)
    (e : E ≃L[ℝ] (Fin d → ℝ)) :
    CompactDiffeomorph.kappa ''
        (cubeConnectedComponent e : Set (CompactSmoothDiffeomorph (cubeSet e))) ⊂
      (cubeStratifiedSmooth e : Set (CompactSmoothMap (cubeSet e) E)) := by
  refine ssubset_iff_subset_ne.mpr ⟨fun f ⟨φ, hφ, hf⟩ ↦
    hf ▸ kappa_mem_cubeStratifiedSubmodule_of_mem_connectedComponentOfOne e le_top hφ, fun hEq ↦ ?_⟩
  let j0 : Fin d := ⟨0, hd⟩
  let v0 : E := e.symm (Pi.single j0 1)
  let L0 : E →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) j0).comp e.toContinuousLinearMap
  let f : CompactSmoothMap (cubeSet e) E := CompactContDiffMap.ofContDiff
    (fun x ↦ (-2 * L0 x * (1 - L0 x)) • v0)
    (((contDiff_const.mul L0.contDiff).mul (contDiff_const.sub L0.contDiff)).smul contDiff_const)
  have hf_str : f ∈ (cubeStratifiedSmooth e : Set (CompactSmoothMap (cubeSet e) E)) :=
    (mem_cubeStratifiedSubmodule_iff).mpr fun x j hj ↦ by
      simp only [f, CompactContDiffMap.ofContDiff_apply, map_smul, Pi.smul_apply, smul_eq_mul, v0,
        ContinuousLinearEquiv.apply_symm_apply]
      by_cases h0 : j = j0
      · subst h0; rcases hj with h | h <;> simp [L0, h]
      · simp [Pi.single_eq_of_ne h0]
  rw [← hEq] at hf_str; obtain ⟨φ, _, hφ_eq⟩ := hf_str
  let xhalf : E := e.symm (Pi.single j0 (1 / 2 : ℝ))
  have hxhalf : xhalf ∈ cubeSet e := (mem_cubeSet_iff e).mpr fun i ↦ by
    by_cases hi : i = j0
    · simp only [xhalf, ContinuousLinearEquiv.apply_symm_apply, hi, Pi.single_eq_same]
      constructor <;> norm_num
    · simp [xhalf, Pi.single_eq_of_ne hi, zero_le_one]
  have h0_eq : (φ ⟨0, zero_mem_cubeSet e⟩ : E) = 0 := by
    have := congrArg (fun u : CompactSmoothMap (cubeSet e) E ↦ u ⟨0, zero_mem_cubeSet e⟩) hφ_eq
    simpa [f, L0, CompactDiffeomorph.kappa_apply] using this
  have hhalf_eq : (φ ⟨xhalf, hxhalf⟩ : E) = 0 := by
    have h1 := congrArg (fun u : CompactSmoothMap (cubeSet e) E ↦ u ⟨xhalf, hxhalf⟩) hφ_eq
    have hLhalf : L0 xhalf = 1 / 2 := by simp [L0, xhalf]
    have hdiff : (φ ⟨xhalf, hxhalf⟩ : E) - xhalf = (-1 / 2 : ℝ) • v0 := by
      have h2 : (φ ⟨xhalf, hxhalf⟩ : E) - xhalf = (-2 * L0 xhalf * (1 - L0 xhalf)) • v0 := h1
      rw [h2, hLhalf]; congr 1; norm_num
    have hxhalf_v0 : xhalf = (1 / 2 : ℝ) • v0 := e.injective <| funext fun i ↦ by
      by_cases hi : i = j0 <;> simp [xhalf, v0, hi]
    rw [← sub_add_cancel (φ ⟨xhalf, hxhalf⟩ : E) xhalf, hdiff, hxhalf_v0]; module
  have hcoord := congrArg (fun u : cubeSet e ↦ e u.1 j0)
    (φ.injective (Subtype.ext (h0_eq.trans hhalf_eq.symm)))
  simp [xhalf] at hcoord

/-- For `1 ≤ d`, `κ(Diff(Ω)_0) ⊂ C^∞(Ω, E)`. -/
theorem kappa_connectedComponent_ssubset_univ {d : ℕ} (hd : 1 ≤ d) (e : E ≃L[ℝ] (Fin d → ℝ)) :
    CompactDiffeomorph.kappa ''
        (cubeConnectedComponent e : Set (CompactSmoothDiffeomorph (cubeSet e))) ⊂
      (Set.univ : Set (CompactSmoothMap (cubeSet e) E)) := by
  refine ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun hEq ↦ ?_⟩
  let j0 : Fin d := ⟨0, hd⟩
  let v0 : E := e.symm (Pi.single j0 1)
  have hf_mem : CompactContDiffMap.const v0 ∈ CompactDiffeomorph.kappa ''
      (cubeConnectedComponent e : Set (CompactSmoothDiffeomorph (cubeSet e))) := by
    rw [hEq]; trivial
  obtain ⟨φ, hφ, hφ_eq⟩ := hf_mem
  have hstr := (mem_cubeStratifiedSubmodule_iff).mp
    (kappa_mem_cubeStratifiedSubmodule_of_mem_connectedComponentOfOne e le_top hφ)
  rw [hφ_eq] at hstr
  have h0 := hstr ⟨0, zero_mem_cubeSet e⟩ j0 (Or.inl (by simp))
  simp [v0] at h0

end InclusionDiagram

/-! ### 2. Subgroup Generation of Identity Connected Components -/

section SubgroupGeneration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `κ⁻¹(𝒱₁^{C^m}(Ω))` generates `cubeConnectedComponentOfOne m e` (`1 ≤ m`). -/
theorem subgroupClosure_cubeUnitLipDiffeo_eq_connectedComponentOfOne {m : ℕ∞} {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) (h1m : (1 : ℕ∞) ≤ m) :
    Subgroup.closure (CompactDiffeomorph.kappa ⁻¹' cubeUnitLip m e) =
      cubeConnectedComponentOfOne m e := by
  let _ := cubeDiffeoTopology m e
  have _ := isTopologicalGroup_cubeDiffeo m e
  have hsub : CompactDiffeomorph.kappa ⁻¹' cubeUnitLip m e ⊆
      (cubeConnectedComponentOfOne m e : Set (CompactDiffeomorph m (cubeSet e))) := by
    intro φ hφ; rw [Set.mem_preimage] at hφ
    rw [show φ = ofCubeStratifiedDerivNormLtOne e h1m hφ from
      CompactDiffeomorph.kappa_injective (kappa_ofCubeStratifiedDerivNormLtOne e h1m hφ).symm]
    exact ofCubeStratifiedDerivNormLtOne_mem_connectedComponentOfOne e h1m hφ
  have hnhds : CompactDiffeomorph.kappa ⁻¹' cubeUnitLip m e ∈
      @nhds (CompactDiffeomorph m (cubeSet e)) (cubeDiffeoTopology m e) 1 := by
    have heq : CompactDiffeomorph.kappa ⁻¹' cubeUnitLip m e = cubeUnitLipDiffeo m e := by
      ext φ; simp [mem_cubeUnitLipDiffeo_iff]
    rw [heq]
    exact cubeUnitLipDiffeo_mem_nhds_one m e h1m
  have hcl := @Subgroup.closure_eq_connectedComponentOfOne_of_mem_nhds_one_of_subset
    (CompactDiffeomorph m (cubeSet e)) _ (cubeDiffeoTopology m e)
    (isTopologicalGroup_cubeDiffeo m e)
    (CompactDiffeomorph.kappa ⁻¹' cubeUnitLip m e) hnhds fun φ hφ ↦ by
      rw [SetLike.mem_coe, Subgroup.mem_connectedComponentOfOne_iff,
        ← mem_cubeConnectedComponentOfOne_iff]
      exact hsub hφ
  refine hcl.trans ?_; ext φ
  rw [Subgroup.mem_connectedComponentOfOne_iff, mem_cubeConnectedComponentOfOne_iff]

/-- `κ⁻¹(𝒱₁)` generates `cubeConnectedComponent e`. -/
theorem subgroupClosure_cubeUnitLip_eq_connectedComponent {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    Subgroup.closure (CompactDiffeomorph.kappa ⁻¹' cubeUnitLipSmooth e) =
      cubeConnectedComponent e :=
  subgroupClosure_cubeUnitLipDiffeo_eq_connectedComponentOfOne e le_top

/-- `κ⁻¹(𝒱₁)` generates `cubeConnectedComponentPi d`. -/
theorem subgroupClosure_cubeUnitLipPi_eq_connectedComponent (d : ℕ) :
    Subgroup.closure (CompactDiffeomorph.kappa ⁻¹' cubeUnitLipPi d) =
      cubeConnectedComponentPi d :=
  subgroupClosure_cubeUnitLip_eq_connectedComponent (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ))

/-- `κ⁻¹(𝒱₁)` generates `cubeConnectedComponentEuclid d`. -/
theorem subgroupClosure_cubeUnitLipEuclid_eq_connectedComponent (d : ℕ) :
    Subgroup.closure (CompactDiffeomorph.kappa ⁻¹' cubeUnitLipEuclid d) =
      cubeConnectedComponentEuclid d :=
  subgroupClosure_cubeUnitLip_eq_connectedComponent (EuclideanSpace.equiv (Fin d) ℝ)

/-- `κ⁻¹(𝒰₁)` generates `cubeBoundaryFixingConnectedComponent e`. -/
theorem subgroupClosure_cubeBoundaryUnitLip_eq_boundaryFixingConnectedComponent {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) :
    Subgroup.closure ((CompactDiffeomorph.kappa ∘ Subtype.val :
        CompactBoundaryFixingDiff (⊤ : ℕ∞) (cubeSet e) → CompactSmoothMap (cubeSet e) E) ⁻¹'
      cubeBoundaryUnitLip e) = cubeBoundaryFixingConnectedComponent e := by
  have _ := completeSpace_of_equiv_fin e
  have hdense := (denseInterior_iff_interior_nonempty (isCompact_cubeSet e)
    (convex_cubeSet e)).mpr (interior_cubeSet_nonempty e)
  have heq : (CompactDiffeomorph.kappa ∘ Subtype.val :
      CompactBoundaryFixingDiff (⊤ : ℕ∞) (cubeSet e) → CompactSmoothMap (cubeSet e) E) ⁻¹'
      cubeBoundaryUnitLip e = boundaryGlobalChart (cubeSet e) ⁻¹' boundaryUnitLip (cubeSet e) := by
    ext φ
    simp [mem_cubeBoundaryUnitLip_iff, CompactDiffeomorph.kappa_mem_boundaryVanishing_iff.mpr φ.2,
      coe_boundaryGlobalChartCm]
  rw [heq]
  exact subgroupClosure_invKappa_boundaryUnitLip_eq_connectedComponent (isCompact_cubeSet e)
    (convex_cubeSet e) hdense.1 hdense.2

end SubgroupGeneration

/-! ### 3. Orientation Preservation and 2D Surface Bridge -/

section SurfaceBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every `φ ∈ κ⁻¹(𝒱₁^{C^m})` (`1 ≤ m`) has positive Jacobian determinant on `cubeSet e`. -/
theorem det_fderivWithin_pos_of_mem_cubeUnitLipOfOne {m : ℕ∞} {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) (h1m : (1 : ℕ∞) ≤ m) {φ : CompactDiffeomorph m (cubeSet e)}
    (hφ : CompactDiffeomorph.kappa φ ∈ cubeUnitLip m e) {x : E} (hx : x ∈ cubeSet e) :
    0 < (fderivWithin ℝ φ.toCompactContDiffMap.extend (cubeSet e) x).det := by
  have _ := completeSpace_of_equiv_fin e
  have hΩc := isCompact_cubeSet e; have hΩu := uniqueDiffOn_cubeSet e
  let A : E →L[ℝ] E := fderivWithin ℝ (CompactDiffeomorph.kappa φ).extend (cubeSet e) x
  have hfd_φ : fderivWithin ℝ φ.toCompactContDiffMap.extend (cubeSet e) x =
      ContinuousLinearMap.id ℝ E + A := by
    have hEq : EqOn φ.toCompactContDiffMap.extend
        (fun z ↦ z + (CompactDiffeomorph.kappa φ).extend z) (cubeSet e) := fun z hz ↦ by
      rw [φ.toCompactContDiffMap.extend_apply_of_mem hz,
        CompactDiffeomorph.toCompactContDiffMap_apply]
      dsimp only
      rw [(CompactDiffeomorph.kappa φ).extend_apply_of_mem hz, CompactDiffeomorph.kappa_apply]
      abel
    have hm_ne : ((m : ℕ∞ω)) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (by simp) (mod_cast h1m : (1 : ℕ∞ω) ≤ m))
    have hd := (hasFDerivWithinAt_id x (cubeSet e)).add
      (((CompactDiffeomorph.kappa φ).contDiffOn_extend.differentiableOn hm_ne x
        hx).hasFDerivWithinAt)
    exact (hd.congr hEq (hEq hx)).fderivWithin (hΩu x hx)
  rw [hfd_φ]
  have hA_lt : ‖A‖ < 1 := (CompactContDiffMap.norm_fderivWithin_le_derivNorm_one hΩc hΩu h1m
    (CompactDiffeomorph.kappa φ) hx).trans_lt ((mem_cubeUnitLip_iff).mp hφ).2
  let detFn : ℝ → ℝ := fun t ↦ (ContinuousLinearMap.id ℝ E + t • A).det
  have hdet_cont : Continuous detFn := by
    let b := (Pi.basisFun ℝ (Fin d)).map e.symm.toLinearEquiv
    have hEq : detFn = fun t ↦
        (LinearMap.toMatrix b b (ContinuousLinearMap.id ℝ E + t • A).toLinearMap).det :=
      funext fun t ↦ (LinearMap.det_toMatrix b _).symm
    rw [hEq]
    refine Continuous.matrix_det (continuous_pi_iff.mpr fun i ↦ continuous_pi_iff.mpr fun j ↦ ?_)
    have hmat : ∀ t : ℝ, LinearMap.toMatrix b b
        (ContinuousLinearMap.id ℝ E + t • A).toLinearMap i j =
        b.repr (b j) i + t * b.repr (A (b j)) i := fun t ↦ by
      simp [LinearMap.toMatrix_apply]
    simp_rw [hmat]
    exact continuous_const.add (continuous_id.mul continuous_const)
  have hdet_ne : ∀ t ∈ Icc (0 : ℝ) 1, detFn t ≠ 0 := fun t ht h0 ↦ by
    have hlt : ‖-(t • A)‖ < 1 := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hA_lt
    let u := Units.oneSub (-(t • A)) hlt
    have hu_eq : (u : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E + t • A := by
      rw [Units.val_oneSub, sub_neg_eq_add]; rfl
    have h1 : (u : E →L[ℝ] E).det * ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E).det = 1 := by
      rw [← LinearMap.det_comp, ← ContinuousLinearMap.toLinearMap_comp,
        ← ContinuousLinearMap.mul_def, Units.mul_inv]
      simp
    change (ContinuousLinearMap.id ℝ E + t • A).det = 0 at h0
    rw [hu_eq, h0, zero_mul] at h1
    exact zero_ne_one h1
  by_contra hle; push Not at hle
  have h0_pos : detFn 0 = 1 := by simp [detFn, ContinuousLinearMap.det, LinearMap.det_id]
  have h1_le : detFn 1 ≤ 0 := by simpa [detFn] using hle
  have h0_ge : (0 : ℝ) ≤ detFn 0 := by rw [h0_pos]; exact zero_le_one
  obtain ⟨t, ht, ht0⟩ := (convex_Icc (0 : ℝ) 1).isPreconnected.intermediate_value
    (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one) hdet_cont.continuousOn
    (show (0 : ℝ) ∈ Icc (detFn 1) (detFn 0) from ⟨h1_le, h0_ge⟩)
  exact hdet_ne t ht ht0

/-- Every smooth `φ ∈ κ⁻¹(𝒱₁)` has positive Jacobian determinant on `cubeSet e`. -/
theorem det_fderivWithin_pos_of_mem_cubeUnitLip {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    {φ : CompactSmoothDiffeomorph (cubeSet e)}
    (hφ : CompactDiffeomorph.kappa φ ∈ cubeUnitLipSmooth e)
    {x : E} (hx : x ∈ cubeSet e) :
    0 < (fderivWithin ℝ φ.toCompactContDiffMap.extend (cubeSet e) x).det :=
  det_fderivWithin_pos_of_mem_cubeUnitLipOfOne e le_top hφ hx

/-- Every `φ ∈ cubeConnectedComponentOfOne m e` (`1 ≤ m`) has positive Jacobian determinant on
`cubeSet e`. -/
theorem det_fderivWithin_pos_of_mem_cubeConnectedComponentOfOne {m : ℕ∞} {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) (h1m : (1 : ℕ∞) ≤ m) {φ : CompactDiffeomorph m (cubeSet e)}
    (hφ : φ ∈ cubeConnectedComponentOfOne m e) {x : E} (hx : x ∈ cubeSet e) :
    0 < (fderivWithin ℝ φ.toCompactContDiffMap.extend (cubeSet e) x).det := by
  have hΩu := uniqueDiffOn_cubeSet e
  have hm_ne : ((m : ℕ∞ω)) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by simp) (mod_cast h1m : (1 : ℕ∞ω) ≤ m))
  have hmaps : ∀ ψ : CompactDiffeomorph m (cubeSet e),
      MapsTo ψ.toCompactContDiffMap.extend (cubeSet e) (cubeSet e) := fun ψ z hz ↦ by
    rw [ψ.toCompactContDiffMap.extend_apply_of_mem hz]; exact (ψ ⟨z, hz⟩).2
  let H : Subgroup (CompactDiffeomorph m (cubeSet e)) :=
    { carrier := {ψ | ∀ x ∈ cubeSet e,
        0 < (fderivWithin ℝ ψ.toCompactContDiffMap.extend (cubeSet e) x).det}
      one_mem' := fun x hx ↦ by
        have hEq : EqOn (1 : CompactDiffeomorph m (cubeSet e)).toCompactContDiffMap.extend
            id (cubeSet e) := fun z hz ↦ by
          rw [CompactContDiffMap.extend_apply_of_mem _ hz,
            CompactDiffeomorph.toCompactContDiffMap_apply, CompactDiffeomorph.one_apply, id_eq]
        rw [((hasFDerivWithinAt_id x (cubeSet e)).congr hEq (hEq hx)).fderivWithin (hΩu x hx),
          ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]
        exact zero_lt_one
      mul_mem' := fun {ψ χ} hψ hχ x hx ↦ by
        have hEq : EqOn (ψ * χ).toCompactContDiffMap.extend
            (ψ.toCompactContDiffMap.extend ∘ χ.toCompactContDiffMap.extend) (cubeSet e) :=
          fun z hz ↦ by
            rw [CompactContDiffMap.extend_apply_of_mem _ hz,
              CompactDiffeomorph.toCompactContDiffMap_apply, CompactDiffeomorph.mul_apply,
              Function.comp_apply, χ.toCompactContDiffMap.extend_apply_of_mem hz,
              CompactDiffeomorph.toCompactContDiffMap_apply,
              ψ.toCompactContDiffMap.extend_coe, CompactDiffeomorph.toCompactContDiffMap_apply]
        have hcomp :=
          ((ψ.contDiffOn_extend_toFun.differentiableOn hm_ne _ (hmaps χ hx)).hasFDerivWithinAt).comp
            x (χ.contDiffOn_extend_toFun.differentiableOn hm_ne x hx).hasFDerivWithinAt (hmaps χ)
        rw [(hcomp.congr hEq (hEq hx)).fderivWithin (hΩu x hx), ContinuousLinearMap.det,
          ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
        exact mul_pos (hψ _ (hmaps χ hx)) (hχ x hx)
      inv_mem' := fun {ψ} hψ y hy ↦ by
        have hEq : EqOn (ψ.toCompactContDiffMap.extend ∘ ψ⁻¹.toCompactContDiffMap.extend)
            id (cubeSet e) := fun z hz ↦ by
          rw [Function.comp_apply, id_eq, ψ⁻¹.toCompactContDiffMap.extend_apply_of_mem hz,
            CompactDiffeomorph.toCompactContDiffMap_apply, ψ.toCompactContDiffMap.extend_coe,
            CompactDiffeomorph.toCompactContDiffMap_apply, CompactDiffeomorph.inv_apply,
            ψ.apply_symm_apply]
        have hcomp :=
          ((ψ.contDiffOn_extend_toFun.differentiableOn hm_ne _
              (hmaps ψ⁻¹ hy)).hasFDerivWithinAt).comp
            y (ψ⁻¹.contDiffOn_extend_toFun.differentiableOn hm_ne y hy).hasFDerivWithinAt
            (hmaps ψ⁻¹)
        have hfd := (hcomp.congr hEq.symm (hEq hy).symm).fderivWithin (hΩu y hy)
        rw [fderivWithin_id (hΩu y hy)] at hfd
        have hdet : (fderivWithin ℝ ψ.toCompactContDiffMap.extend (cubeSet e)
              (ψ⁻¹.toCompactContDiffMap.extend y)).det *
            (fderivWithin ℝ ψ⁻¹.toCompactContDiffMap.extend (cubeSet e) y).det = 1 := by
          simpa [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
            ContinuousLinearMap.coe_id, LinearMap.det_id] using
              (congrArg ContinuousLinearMap.det hfd).symm
        nlinarith [hψ _ (hmaps ψ⁻¹ hy)] }
  have hle : cubeConnectedComponentOfOne m e ≤ H := by
    rw [← subgroupClosure_cubeUnitLipDiffeo_eq_connectedComponentOfOne e h1m, Subgroup.closure_le]
    exact fun ψ hψ x hx ↦ det_fderivWithin_pos_of_mem_cubeUnitLipOfOne e h1m hψ hx
  exact hle hφ x hx

/-- Every `φ ∈ cubeConnectedComponent e` has positive Jacobian determinant on `cubeSet e`. -/
theorem det_fderivWithin_pos_of_mem_cubeConnectedComponent {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    {φ : CompactSmoothDiffeomorph (cubeSet e)} (hφ : φ ∈ cubeConnectedComponent e)
    {x : E} (hx : x ∈ cubeSet e) :
    0 < (fderivWithin ℝ φ.toCompactContDiffMap.extend (cubeSet e) x).det :=
  det_fderivWithin_pos_of_mem_cubeConnectedComponentOfOne e le_top hφ hx

private def euclidTwoToSquareDiffeomorph
    (φ : CompactSmoothDiffeomorph (unitCubeEuclid 2)) :
    CompactSmoothDiffeomorph unitSquareSet where
  toFun x := ⟨(φ ⟨x.1, unitCubeEuclid_two_eq_unitSquareSet.symm.subset x.2⟩).1,
    unitCubeEuclid_two_eq_unitSquareSet.subset
      (φ ⟨x.1, unitCubeEuclid_two_eq_unitSquareSet.symm.subset x.2⟩).2⟩
  invFun x := ⟨(φ⁻¹ ⟨x.1, unitCubeEuclid_two_eq_unitSquareSet.symm.subset x.2⟩).1,
    unitCubeEuclid_two_eq_unitSquareSet.subset
      (φ⁻¹ ⟨x.1, unitCubeEuclid_two_eq_unitSquareSet.symm.subset x.2⟩).2⟩
  left_inv x := Subtype.ext <| by
    simp only [CompactDiffeomorph.inv_apply, Subtype.coe_eta, CompactDiffeomorph.symm_apply_apply]
  right_inv x := Subtype.ext <| by
    simp only [CompactDiffeomorph.inv_apply, Subtype.coe_eta, CompactDiffeomorph.apply_symm_apply]
  contDiffOn_toFun' := CompactContDiffMap.contDiffOn_extend_of_eqOn
    (by rw [← unitCubeEuclid_two_eq_unitSquareSet]; exact φ.contDiffOn_extend_toFun) fun x ↦ by
      symm
      rw [φ.toCompactContDiffMap.extend_apply_of_mem
        (unitCubeEuclid_two_eq_unitSquareSet.symm.subset x.2),
        CompactDiffeomorph.toCompactContDiffMap_apply]
  contDiffOn_invFun' := CompactContDiffMap.contDiffOn_extend_of_eqOn
    (by rw [← unitCubeEuclid_two_eq_unitSquareSet]; exact φ⁻¹.contDiffOn_extend_toFun) fun x ↦ by
      symm
      rw [φ⁻¹.toCompactContDiffMap.extend_apply_of_mem
        (unitCubeEuclid_two_eq_unitSquareSet.symm.subset x.2),
        CompactDiffeomorph.toCompactContDiffMap_apply]

/-- Canonical injective monoid homomorphism embedding `Diff([0, 1]^2)_0` into `SurfaceDiffPlus`. -/
def cubeConnectedComponentToSurfaceDiffPlusHom :
    cubeConnectedComponentEuclid 2 →* SurfaceDiffPlus where
  toFun φ := SurfaceDiffPlus.ofJacDetPos (euclidTwoToSquareDiffeomorph φ.1) fun x hx ↦ by
    have hEq : EqOn (euclidTwoToSquareDiffeomorph φ.1).toCompactContDiffMap.extend
        φ.1.toCompactContDiffMap.extend unitSquareSet := fun z hz ↦ by
      rw [CompactContDiffMap.extend_apply_of_mem _ hz,
        CompactDiffeomorph.toCompactContDiffMap_apply,
        φ.1.toCompactContDiffMap.extend_apply_of_mem
          (unitCubeEuclid_two_eq_unitSquareSet.symm.subset hz),
        CompactDiffeomorph.toCompactContDiffMap_apply]
      rfl
    rw [jacDet_def, fderivWithin_congr hEq (hEq hx), ← unitCubeEuclid_two_eq_unitSquareSet]
    exact det_fderivWithin_pos_of_mem_cubeConnectedComponent (EuclideanSpace.equiv (Fin 2) ℝ)
      φ.2 (unitCubeEuclid_two_eq_unitSquareSet.symm.subset hx)
  map_one' := SurfaceDiffPlus.ext fun _ ↦ Subtype.ext <| by
    simp only [SurfaceDiffPlus.ofJacDetPos_toCompactDiffeomorph,
      SurfaceDiffPlus.toCompactDiffeomorph_one]
    rfl
  map_mul' _ _ := SurfaceDiffPlus.ext fun _ ↦ Subtype.ext <| by
    simp only [SurfaceDiffPlus.ofJacDetPos_toCompactDiffeomorph,
      SurfaceDiffPlus.toCompactDiffeomorph_mul]
    rfl

@[simp, grind =] theorem cubeConnectedComponentToSurfaceDiffPlusHom_eval
    (φ : cubeConnectedComponentEuclid 2) (x : unitSquareSet) :
    ((cubeConnectedComponentToSurfaceDiffPlusHom φ).eval x : EuclideanSpace ℝ (Fin 2)) =
      (φ.1 ⟨x.1, unitCubeEuclid_two_eq_unitSquareSet.symm.subset x.2⟩ :
        EuclideanSpace ℝ (Fin 2)) := by
  rw [cubeConnectedComponentToSurfaceDiffPlusHom, MonoidHom.coe_mk, OneHom.coe_mk,
    SurfaceDiffPlus.eval_def, SurfaceDiffPlus.ofJacDetPos_toCompactDiffeomorph]
  rfl

/-- `cubeConnectedComponentToSurfaceDiffPlusHom` is injective. -/
theorem cubeConnectedComponentToSurfaceDiffPlusHom_injective :
    Function.Injective cubeConnectedComponentToSurfaceDiffPlusHom := fun φ ψ h ↦ by
  refine Subtype.ext (CompactDiffeomorph.ext fun x ↦ Subtype.ext ?_)
  have hval := congrArg (fun χ : SurfaceDiffPlus ↦
    (χ.eval ⟨x.1, unitCubeEuclid_two_eq_unitSquareSet.subset x.2⟩ : EuclideanSpace ℝ (Fin 2))) h
  simpa only [cubeConnectedComponentToSurfaceDiffPlusHom_eval] using hval

/-- Bundled `CompactSmoothMap` on `unitCubeEuclid 2` for `surfaceResidual N w`. -/
def surfaceResidualCubeSmooth (N : ℕ) (w : SurfaceBasisIndex N → ℝ) :
    CompactSmoothMap (unitCubeEuclid 2) (EuclideanSpace ℝ (Fin 2)) :=
  CompactContDiffMap.ofContDiff (surfaceResidual N w) (contDiff_surfaceResidual N w)

theorem surfaceResidualCubeSmooth_def (N : ℕ) (w : SurfaceBasisIndex N → ℝ) :
    surfaceResidualCubeSmooth N w =
      CompactContDiffMap.ofContDiff (surfaceResidual N w) (contDiff_surfaceResidual N w) := by rfl

@[simp, grind =] theorem surfaceResidualCubeSmooth_apply (N : ℕ) (w : SurfaceBasisIndex N → ℝ)
    (x : unitCubeEuclid 2) :
    surfaceResidualCubeSmooth N w x = surfaceResidual N w x.1 := by rfl

/-- Every 2D surface residual vector field lies in `cubeStratifiedSmooth`. -/
theorem surfaceResidualCubeSmooth_mem_cubeStratified (N : ℕ) (w : SurfaceBasisIndex N → ℝ) :
    surfaceResidualCubeSmooth N w ∈ cubeStratifiedSmooth (EuclideanSpace.equiv (Fin 2) ℝ) := by
  rw [mem_cubeStratifiedSubmodule_iff]; intro x j hj
  rw [surfaceResidualCubeSmooth_apply]
  have htan := isTangentToUnitSquareBoundary_iff.mp
    (isTangentToUnitSquareBoundary_surfaceResidual N w) x.1
    (unitCubeEuclid_two_eq_unitSquareSet.subset x.2)
  fin_cases j <;> [exact htan.1 hj; exact htan.2 hj]

/-- Projected 2D surface residual fields belong to `cubeUnitLipEuclid 2` when `0 < ε ≤ 1`. -/
theorem surfaceResidualCubeSmooth_project_mem_cubeUnitLip (N : ℕ) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε ≤ 1) (w : SurfaceBasisIndex N → ℝ) :
    surfaceResidualCubeSmooth N (surfaceProject N ε w) ∈ cubeUnitLipEuclid 2 := by
  refine (mem_cubeUnitLip_iff).mpr ⟨surfaceResidualCubeSmooth_mem_cubeStratified N _, ?_⟩
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  rw [CompactContDiffMap.derivNorm_one_lt_one_iff_exists_lipschitzOnWith
    (isCompact_cubeSet e) (convex_cubeSet e) (interior_cubeSet_nonempty e) le_top]
  refine ⟨Real.toNNReal (1 - ε), ?_, fun x hx y hy ↦ ?_⟩
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (sub_nonneg.mpr hε₁), NNReal.coe_one]; linarith
  · rw [(surfaceResidualCubeSmooth N _).extend_apply_of_mem hx,
      (surfaceResidualCubeSmooth N _).extend_apply_of_mem hy, surfaceResidualCubeSmooth_apply,
      surfaceResidualCubeSmooth_apply]
    exact lipschitzWith_surfaceResidual_project N hε₁ w x y

/-- Projected 2D surface residual layer diffeomorphism on `unitCubeEuclid 2`. -/
def surfaceProjectedLayerDiffeo (N : ℕ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (w : SurfaceBasisIndex N → ℝ) : CompactSmoothDiffeomorph (unitCubeEuclid 2) :=
  ofCubeUnitLipSmooth (EuclideanSpace.equiv (Fin 2) ℝ)
    (surfaceResidualCubeSmooth_project_mem_cubeUnitLip N hε₀ hε₁ w)

theorem surfaceProjectedLayerDiffeo_def (N : ℕ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (w : SurfaceBasisIndex N → ℝ) :
    surfaceProjectedLayerDiffeo N hε₀ hε₁ w = ofCubeUnitLipSmooth (EuclideanSpace.equiv (Fin 2) ℝ)
      (surfaceResidualCubeSmooth_project_mem_cubeUnitLip N hε₀ hε₁ w) := by rfl

@[simp, grind =] theorem surfaceProjectedLayerDiffeo_apply (N : ℕ) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε ≤ 1) (w : SurfaceBasisIndex N → ℝ) (x : unitCubeEuclid 2) :
    (surfaceProjectedLayerDiffeo N hε₀ hε₁ w x : EuclideanSpace ℝ (Fin 2)) =
      x.1 + surfaceResidual N (surfaceProject N ε w) x.1 :=
  ofCubeStratifiedDerivNormLtOne_apply (EuclideanSpace.equiv (Fin 2) ℝ) le_top
    (surfaceResidualCubeSmooth_project_mem_cubeUnitLip N hε₀ hε₁ w) x

/-- Every projected 2D surface residual layer belongs to `cubeConnectedComponentEuclid 2`. -/
theorem surfaceProjectedLayerDiffeo_mem_connectedComponent (N : ℕ) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε ≤ 1) (w : SurfaceBasisIndex N → ℝ) :
    surfaceProjectedLayerDiffeo N hε₀ hε₁ w ∈ cubeConnectedComponentEuclid 2 :=
  ofCubeStratifiedDerivNormLtOne_mem_connectedComponentOfOne (EuclideanSpace.equiv (Fin 2) ℝ) le_top
    (surfaceResidualCubeSmooth_project_mem_cubeUnitLip N hε₀ hε₁ w)

/-- Projected 2D surface residual layer viewed in `SurfaceDiffPlus`. -/
def surfaceProjectedLayerDiffPlus (N : ℕ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (w : SurfaceBasisIndex N → ℝ) : SurfaceDiffPlus :=
  cubeConnectedComponentToSurfaceDiffPlusHom ⟨surfaceProjectedLayerDiffeo N hε₀ hε₁ w,
    surfaceProjectedLayerDiffeo_mem_connectedComponent N hε₀ hε₁ w⟩

theorem surfaceProjectedLayerDiffPlus_def (N : ℕ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (w : SurfaceBasisIndex N → ℝ) :
    surfaceProjectedLayerDiffPlus N hε₀ hε₁ w = cubeConnectedComponentToSurfaceDiffPlusHom
      ⟨surfaceProjectedLayerDiffeo N hε₀ hε₁ w,
        surfaceProjectedLayerDiffeo_mem_connectedComponent N hε₀ hε₁ w⟩ := by rfl

@[simp, grind =] theorem surfaceProjectedLayerDiffPlus_eval (N : ℕ) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε ≤ 1) (w : SurfaceBasisIndex N → ℝ) (x : unitSquareSet) :
    ((surfaceProjectedLayerDiffPlus N hε₀ hε₁ w).eval x : EuclideanSpace ℝ (Fin 2)) =
      x.1 + surfaceResidual N (surfaceProject N ε w) x.1 := by
  rw [surfaceProjectedLayerDiffPlus_def, cubeConnectedComponentToSurfaceDiffPlusHom_eval,
    surfaceProjectedLayerDiffeo_apply]

/-- Every projected 2D surface residual layer has positive Jacobian determinant on `unitSquareSet`.
-/
theorem surfaceProjectedLayerDiffPlus_jacDet_pos (N : ℕ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (w : SurfaceBasisIndex N → ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquareSet) :
    0 < jacDet (surfaceProjectedLayerDiffPlus N hε₀ hε₁ w).extend x :=
  (surfaceProjectedLayerDiffPlus N hε₀ hε₁ w).extend_jacDet_pos hx

/-- Deep `L`-layer projected 2D surface residual diffeomorphism on `unitCubeEuclid 2`. -/
def surfaceDeepProjectedDiffeo {L : ℕ} (N : ℕ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (W : Fin L → SurfaceBasisIndex N → ℝ) : CompactSmoothDiffeomorph (unitCubeEuclid 2) :=
  (List.ofFn fun ℓ : Fin L ↦ surfaceProjectedLayerDiffeo N hε₀ hε₁ (W ℓ)).reverse.prod

theorem surfaceDeepProjectedDiffeo_def {L : ℕ} (N : ℕ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (W : Fin L → SurfaceBasisIndex N → ℝ) :
    surfaceDeepProjectedDiffeo N hε₀ hε₁ W =
      (List.ofFn fun ℓ : Fin L ↦ surfaceProjectedLayerDiffeo N hε₀ hε₁ (W ℓ)).reverse.prod := by rfl

@[simp, grind =] theorem surfaceDeepProjectedDiffeo_zero (N : ℕ) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε ≤ 1) (W : Fin 0 → SurfaceBasisIndex N → ℝ) :
    surfaceDeepProjectedDiffeo N hε₀ hε₁ W = 1 := by
  rw [surfaceDeepProjectedDiffeo_def]; rfl

/-- Layer-by-layer residual recurrence for `surfaceDeepProjectedDiffeo`. -/
theorem surfaceDeepProjectedDiffeo_succ_apply {L : ℕ} (N : ℕ) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε ≤ 1) (W : Fin (L + 1) → SurfaceBasisIndex N → ℝ) (x : unitCubeEuclid 2) :
    (surfaceDeepProjectedDiffeo N hε₀ hε₁ W x : EuclideanSpace ℝ (Fin 2)) =
      (surfaceDeepProjectedDiffeo N hε₀ hε₁ (fun ℓ : Fin L ↦ W ℓ.castSucc) x :
          EuclideanSpace ℝ (Fin 2)) +
        surfaceResidual N (surfaceProject N ε (W (Fin.last L)))
          (surfaceDeepProjectedDiffeo N hε₀ hε₁ (fun ℓ : Fin L ↦ W ℓ.castSucc) x).1 := by
  have hprod : surfaceDeepProjectedDiffeo N hε₀ hε₁ W =
      surfaceProjectedLayerDiffeo N hε₀ hε₁ (W (Fin.last L)) *
        surfaceDeepProjectedDiffeo N hε₀ hε₁ (fun ℓ : Fin L ↦ W ℓ.castSucc) := by
    simp only [surfaceDeepProjectedDiffeo_def, List.ofFn_succ', List.concat_eq_append,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.prod_cons]
  rw [hprod]
  exact surfaceProjectedLayerDiffeo_apply N hε₀ hε₁ (W (Fin.last L)) _

/-- Every deep `L`-layer projected 2D surface network belongs to
`cubeConnectedComponentEuclid 2`. -/
theorem surfaceDeepProjectedDiffeo_mem_connectedComponent {L : ℕ} (N : ℕ) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε ≤ 1) (W : Fin L → SurfaceBasisIndex N → ℝ) :
    surfaceDeepProjectedDiffeo N hε₀ hε₁ W ∈ cubeConnectedComponentEuclid 2 := by
  rw [surfaceDeepProjectedDiffeo_def]
  refine Subgroup.list_prod_mem _ fun φ hφ ↦ ?_
  rw [List.mem_reverse, List.mem_ofFn] at hφ; obtain ⟨ℓ, rfl⟩ := hφ
  exact surfaceProjectedLayerDiffeo_mem_connectedComponent N hε₀ hε₁ (W ℓ)

/-- Deep `L`-layer projected 2D surface residual network in `SurfaceDiffPlus`. -/
def surfaceDeepProjectedDiffPlus {L : ℕ} (N : ℕ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (W : Fin L → SurfaceBasisIndex N → ℝ) : SurfaceDiffPlus :=
  (List.ofFn fun ℓ : Fin L ↦ surfaceProjectedLayerDiffPlus N hε₀ hε₁ (W ℓ)).reverse.prod

theorem surfaceDeepProjectedDiffPlus_def {L : ℕ} (N : ℕ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (W : Fin L → SurfaceBasisIndex N → ℝ) :
    surfaceDeepProjectedDiffPlus N hε₀ hε₁ W =
      (List.ofFn fun ℓ : Fin L ↦ surfaceProjectedLayerDiffPlus N hε₀ hε₁ (W ℓ)).reverse.prod := by
  rfl

/-- `cubeConnectedComponentToSurfaceDiffPlusHom` sends `surfaceDeepProjectedDiffeo` to
`surfaceDeepProjectedDiffPlus`. -/
theorem cubeConnectedComponentToSurfaceDiffPlusHom_surfaceDeepProjectedDiffeo {L : ℕ} (N : ℕ)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (W : Fin L → SurfaceBasisIndex N → ℝ) :
    cubeConnectedComponentToSurfaceDiffPlusHom ⟨surfaceDeepProjectedDiffeo N hε₀ hε₁ W,
      surfaceDeepProjectedDiffeo_mem_connectedComponent N hε₀ hε₁ W⟩ =
      surfaceDeepProjectedDiffPlus N hε₀ hε₁ W := by
  apply SurfaceDiffPlus.ext; intro x; apply Subtype.ext
  rw [← SurfaceDiffPlus.eval_def, ← SurfaceDiffPlus.eval_def,
    cubeConnectedComponentToSurfaceDiffPlusHom_eval]
  induction L with
  | zero =>
    change (surfaceDeepProjectedDiffeo N hε₀ hε₁ W ⟨x.1, _⟩ : EuclideanSpace ℝ (Fin 2)) =
      ((surfaceDeepProjectedDiffPlus N hε₀ hε₁ W).eval x : EuclideanSpace ℝ (Fin 2))
    simp [surfaceDeepProjectedDiffeo_zero, surfaceDeepProjectedDiffPlus_def]
  | succ L ih =>
    have hprodD : surfaceDeepProjectedDiffeo N hε₀ hε₁ W =
        surfaceProjectedLayerDiffeo N hε₀ hε₁ (W (Fin.last L)) *
          surfaceDeepProjectedDiffeo N hε₀ hε₁ (fun ℓ : Fin L ↦ W ℓ.castSucc) := by
      simp only [surfaceDeepProjectedDiffeo_def, List.ofFn_succ', List.concat_eq_append,
        List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, List.prod_cons]
    have hprodS : surfaceDeepProjectedDiffPlus N hε₀ hε₁ W =
        surfaceProjectedLayerDiffPlus N hε₀ hε₁ (W (Fin.last L)) *
          surfaceDeepProjectedDiffPlus N hε₀ hε₁ (fun ℓ : Fin L ↦ W ℓ.castSucc) := by
      simp only [surfaceDeepProjectedDiffPlus_def, List.ofFn_succ', List.concat_eq_append,
        List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, List.prod_cons]
    rw [hprodS, SurfaceDiffPlus.mul_eval, surfaceProjectedLayerDiffPlus_eval]
    change (surfaceDeepProjectedDiffeo N hε₀ hε₁ W
        ⟨x.1, unitCubeEuclid_two_eq_unitSquareSet.symm.subset x.2⟩ : EuclideanSpace ℝ (Fin 2)) = _
    rw [hprodD, CompactDiffeomorph.mul_apply, surfaceProjectedLayerDiffeo_apply]
    have hsub := ih (fun ℓ : Fin L ↦ W ℓ.castSucc)
    change (surfaceDeepProjectedDiffeo N hε₀ hε₁ (fun ℓ : Fin L ↦ W ℓ.castSucc)
        ⟨x.1, unitCubeEuclid_two_eq_unitSquareSet.symm.subset x.2⟩ :
        EuclideanSpace ℝ (Fin 2)) =
      ((surfaceDeepProjectedDiffPlus N hε₀ hε₁ (fun ℓ : Fin L ↦ W ℓ.castSucc)).eval x :
        EuclideanSpace ℝ (Fin 2)) at hsub
    rw [← hsub]

/-- Evaluation agreement between `surfaceDeepProjectedDiffPlus` and `surfaceDeepProjectedDiffeo`. -/
theorem surfaceDeepProjectedDiffPlus_eval_eq {L : ℕ} (N : ℕ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (W : Fin L → SurfaceBasisIndex N → ℝ) (x : unitSquareSet) :
    ((surfaceDeepProjectedDiffPlus N hε₀ hε₁ W).eval x : EuclideanSpace ℝ (Fin 2)) =
      (surfaceDeepProjectedDiffeo N hε₀ hε₁ W
        ⟨x.1, unitCubeEuclid_two_eq_unitSquareSet.symm.subset x.2⟩ :
          EuclideanSpace ℝ (Fin 2)) := by
  rw [← cubeConnectedComponentToSurfaceDiffPlusHom_surfaceDeepProjectedDiffeo,
    cubeConnectedComponentToSurfaceDiffPlusHom_eval]

/-- Every deep `L`-layer projected 2D surface network has positive Jacobian determinant on
`unitSquareSet`. -/
theorem surfaceDeepProjectedDiffPlus_jacDet_pos {L : ℕ} (N : ℕ) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε ≤ 1) (W : Fin L → SurfaceBasisIndex N → ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitSquareSet) :
    0 < jacDet (surfaceDeepProjectedDiffPlus N hε₀ hε₁ W).extend x :=
  (surfaceDeepProjectedDiffPlus N hε₀ hε₁ W).extend_jacDet_pos hx

/-- Invariance of the SRNF `L²` distance under `surfaceDeepProjectedDiffPlus`. -/
theorem surfaceL2Dist_srnf_reparam_deepProjected {L : ℕ} (N : ℕ) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε ≤ 1) (W : Fin L → SurfaceBasisIndex N → ℝ) (f₁ f₂ : SurfaceImmersion) :
    surfaceL2Dist (srnf (f₁.reparam (surfaceDeepProjectedDiffPlus N hε₀ hε₁ W)))
        (srnf (f₂.reparam (surfaceDeepProjectedDiffPlus N hε₀ hε₁ W))) =
      surfaceL2Dist (srnf f₁) (srnf f₂) :=
  surfaceL2Dist_srnf_reparam f₁ f₂ (surfaceDeepProjectedDiffPlus N hε₀ hε₁ W)

/-- Invariance of the surface `Q`-transform `L²` distance under `surfaceDeepProjectedDiffPlus`. -/
theorem surfaceL2Dist_surfaceQTransform_reparam_deepProjected {L : ℕ} (N : ℕ) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (W : Fin L → SurfaceBasisIndex N → ℝ)
    (f₁ f₂ : SurfaceImmersion) :
    surfaceL2Dist (surfaceQTransform (f₁.reparam (surfaceDeepProjectedDiffPlus N hε₀ hε₁ W)))
        (surfaceQTransform (f₂.reparam (surfaceDeepProjectedDiffPlus N hε₀ hε₁ W))) =
      surfaceL2Dist (surfaceQTransform f₁) (surfaceQTransform f₂) :=
  surfaceL2Dist_surfaceQTransform_reparam f₁ f₂ (surfaceDeepProjectedDiffPlus N hε₀ hε₁ W)

end SurfaceBridge

/-! ### 4. Concrete Boundary-Moving `eta11` Witness -/

section Eta11Witness

/-- Index of the fundamental `η_{1,1}` basis vector field at cutoff `N = 1`. -/
def eta11Index : SurfaceBasisIndex 1 := SurfaceBasisIndex.eta₁ (N := 1) 0 0

theorem eta11Index_def : eta11Index = SurfaceBasisIndex.eta₁ (N := 1) 0 0 := by rfl

/-- Raw unit-weight vector concentrated on `eta11Index`. -/
def eta11RawWeight : SurfaceBasisIndex 1 → ℝ := fun idx ↦ if idx = eta11Index then 1 else 0

theorem eta11RawWeight_def :
    eta11RawWeight = fun idx ↦ if idx = eta11Index then 1 else 0 := by rfl

@[simp, grind =] theorem eta11RawWeight_apply (idx : SurfaceBasisIndex 1) :
    eta11RawWeight idx = if idx = eta11Index then 1 else 0 := by rfl

/-- Projecting `eta11RawWeight` with `ε = 1 / 2` rescales the `eta11Index` weight to `1 / 4`. -/
theorem eta11ProjectedWeight_eq :
    surfaceProject 1 (1 / 2) eta11RawWeight =
      fun idx ↦ if idx = eta11Index then (1 / 4 : ℝ) else 0 := by
  ext idx
  have hsum : ∑ j : SurfaceBasisIndex 1, |eta11RawWeight j| * surfaceBasisLip 1 j = 2 := by
    have hrew : (fun j : SurfaceBasisIndex 1 ↦ |eta11RawWeight j| * surfaceBasisLip 1 j) =
        fun j ↦ if j = eta11Index then (2 : ℝ) else 0 := funext fun j ↦ by
      by_cases hj : j = eta11Index
      · subst hj; simp [eta11RawWeight_apply, eta11Index_def]
      · simp [eta11RawWeight_apply, hj]
    rw [hrew, Finset.sum_ite_eq']
    simp
  rw [surfaceProject_apply, hsum]
  by_cases hidx : idx = eta11Index <;>
    [simp [hidx, eta11RawWeight_apply]; simp [hidx, eta11RawWeight_apply]]
  norm_num

/-- Projected single-layer `η_{1,1}` diffeomorphism on `unitCubeEuclid 2` (`ε = 1 / 2`). -/
def eta11LayerDiffeo : CompactSmoothDiffeomorph (unitCubeEuclid 2) :=
  surfaceProjectedLayerDiffeo 1 (ε := 1 / 2) (by norm_num) (by norm_num) eta11RawWeight

theorem eta11LayerDiffeo_def :
    eta11LayerDiffeo =
      surfaceProjectedLayerDiffeo 1 (ε := 1 / 2) (by norm_num) (by norm_num) eta11RawWeight := by
  rfl

@[simp, grind =] theorem eta11LayerDiffeo_apply (x : unitCubeEuclid 2) :
    (eta11LayerDiffeo x : EuclideanSpace ℝ (Fin 2)) =
      x.1 + surfaceResidual 1 (surfaceProject 1 (1 / 2) eta11RawWeight) x.1 :=
  surfaceProjectedLayerDiffeo_apply 1 (ε := 1 / 2) (by norm_num) (by norm_num) eta11RawWeight x

/-- Projected single-layer `η_{1,1}` diffeomorphism in `SurfaceDiffPlus`. -/
def eta11LayerDiffPlus : SurfaceDiffPlus :=
  surfaceProjectedLayerDiffPlus 1 (ε := 1 / 2) (by norm_num) (by norm_num) eta11RawWeight

theorem eta11LayerDiffPlus_def :
    eta11LayerDiffPlus =
      surfaceProjectedLayerDiffPlus 1 (ε := 1 / 2) (by norm_num) (by norm_num) eta11RawWeight := by
  rfl

@[simp, grind =] theorem eta11LayerDiffPlus_eval (x : unitSquareSet) :
    (eta11LayerDiffPlus.eval x : EuclideanSpace ℝ (Fin 2)) =
      x.1 + surfaceResidual 1 (surfaceProject 1 (1 / 2) eta11RawWeight) x.1 :=
  surfaceProjectedLayerDiffPlus_eval 1 (ε := 1 / 2) (by norm_num) (by norm_num) eta11RawWeight x

/-- Boundary point `(1 / 2, 0)` on the bottom edge of `[0, 1]²`. -/
def eta11BoundaryPoint : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]

theorem eta11BoundaryPoint_def :
    eta11BoundaryPoint = WithLp.toLp 2 ![(1 / 2 : ℝ), 0] := by rfl

@[simp, grind =] theorem eta11BoundaryPoint_apply (i : Fin 2) :
    eta11BoundaryPoint i = ![(1 / 2 : ℝ), 0] i := by rfl

/-- `eta11BoundaryPoint` lies in `unitCubeEuclid 2`. -/
theorem eta11BoundaryPoint_mem_unitCubeEuclid : eta11BoundaryPoint ∈ unitCubeEuclid 2 :=
  (mem_cubeSet_iff _).mpr <| Fin.forall_fin_two.mpr
    ⟨by change eta11BoundaryPoint 0 ∈ Icc 0 1
        rw [eta11BoundaryPoint_apply, Matrix.cons_val_zero, mem_Icc]; norm_num,
     by change eta11BoundaryPoint 1 ∈ Icc 0 1
        rw [eta11BoundaryPoint_apply, Matrix.cons_val_one, mem_Icc]; norm_num⟩

/-- `eta11BoundaryPoint` lies on `frontier (unitCubeEuclid 2)`. -/
theorem eta11BoundaryPoint_mem_frontier : eta11BoundaryPoint ∈ frontier (unitCubeEuclid 2) := by
  rw [frontier_cubeSet]
  exact mem_iUnion.mpr ⟨1, Or.inl ⟨eta11BoundaryPoint_mem_unitCubeEuclid, by simp⟩⟩

/-- Concrete witness separating `Diff([0, 1]²)_0` and `SurfaceDiffPlus` from `Diff_∂([0, 1]²)`:
`eta11LayerDiffeo` lies in `cubeConnectedComponentEuclid 2`, moves `eta11BoundaryPoint ∈ ∂[0, 1]²`
to `(1 / 2 + 1 / (4 * π), 0)`, and yields `eta11LayerDiffPlus ≠ 1` with positive Jacobian
determinant everywhere on `unitSquareSet`. -/
theorem eta11SurfaceLayer_boundary_moving_witness :
    eta11BoundaryPoint ∈ frontier (unitCubeEuclid 2) ∧
      eta11LayerDiffeo ∈ cubeConnectedComponentEuclid 2 ∧
      eta11LayerDiffeo ∉
        CompactDiffeomorph.boundaryFixingSubgroup (⊤ : ℕ∞) (unitCubeEuclid 2) ∧
      (eta11LayerDiffeo ⟨eta11BoundaryPoint, eta11BoundaryPoint_mem_unitCubeEuclid⟩ :
          EuclideanSpace ℝ (Fin 2)) =
        WithLp.toLp 2 ![(1 / 2 + 1 / (4 * Real.pi) : ℝ), 0] ∧
      eta11LayerDiffPlus ≠ 1 ∧
      ∀ p ∈ unitSquareSet, 0 < jacDet eta11LayerDiffPlus.extend p := by
  have himg : (eta11LayerDiffeo ⟨eta11BoundaryPoint, eta11BoundaryPoint_mem_unitCubeEuclid⟩ :
      EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![(1 / 2 + 1 / (4 * Real.pi) : ℝ), 0] := by
    rw [eta11LayerDiffeo_apply, surfaceResidual_apply, eta11ProjectedWeight_eq]
    have hsum : ∑ idx : SurfaceBasisIndex 1,
        (if idx = eta11Index then (1 / 4 : ℝ) else 0) •
          surfaceBasisField 1 idx eta11BoundaryPoint =
        (1 / 4 : ℝ) • surfaceBasisField 1 eta11Index eta11BoundaryPoint := by
      rw [show (fun idx : SurfaceBasisIndex 1 ↦
          (if idx = eta11Index then (1 / 4 : ℝ) else 0) •
            surfaceBasisField 1 idx eta11BoundaryPoint) =
          fun idx ↦ if idx = eta11Index then
            (1 / 4 : ℝ) • surfaceBasisField 1 eta11Index eta11BoundaryPoint else 0 from
        funext fun idx ↦ by split_ifs with h <;> simp [h]]
      simp
    rw [hsum, eta11Index_def, surfaceBasisField_eta₁]
    ext i; fin_cases i
    · dsimp only
      change eta11BoundaryPoint 0 + 1 / 4 * surfEtaField₁ 1 1 eta11BoundaryPoint 0 =
        1 / 2 + 1 / (4 * Real.pi)
      rw [eta11BoundaryPoint_apply, Matrix.cons_val_zero, surfEtaField₁_apply_zero, surfEta_def]
      simp only [Fin.isValue, one_div, Nat.cast_one, mul_one, eta11BoundaryPoint_apply,
        Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_zero, cos_zero, mul_inv_rev, add_right_inj]
      rw [← div_eq_mul_inv, Real.sin_pi_div_two]
      ring
    · dsimp only
      change eta11BoundaryPoint 1 + 1 / 4 * surfEtaField₁ 1 1 eta11BoundaryPoint 1 = 0
      rw [eta11BoundaryPoint_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        surfEtaField₁_apply_one, mul_zero, add_zero]
  have hnot_bdry : eta11LayerDiffeo ∉
      CompactDiffeomorph.boundaryFixingSubgroup (⊤ : ℕ∞) (unitCubeEuclid 2) := fun hmem ↦ by
    have hfix := congrArg (fun u : unitCubeEuclid 2 ↦ u.1 0)
      (hmem ⟨eta11BoundaryPoint, eta11BoundaryPoint_mem_unitCubeEuclid⟩
        eta11BoundaryPoint_mem_frontier)
    have h0 : (eta11LayerDiffeo ⟨eta11BoundaryPoint, eta11BoundaryPoint_mem_unitCubeEuclid⟩ :
        EuclideanSpace ℝ (Fin 2)) 0 = 1 / 2 + 1 / (4 * Real.pi) := by rw [himg]; rfl
    change _ = eta11BoundaryPoint 0 at hfix
    rw [h0, eta11BoundaryPoint_apply, Matrix.cons_val_zero] at hfix
    have hpi : (1 / (4 * Real.pi) : ℝ) ≠ 0 := one_div_ne_zero (by positivity)
    apply hpi; linarith
  have hne_one : eta11LayerDiffPlus ≠ 1 := fun h1 ↦ by
    have hpt := congrArg (fun φ : SurfaceDiffPlus ↦
      (φ.eval ⟨eta11BoundaryPoint,
        unitCubeEuclid_two_eq_unitSquareSet.subset eta11BoundaryPoint_mem_unitCubeEuclid⟩ :
        EuclideanSpace ℝ (Fin 2)) 0) h1
    have hlhs : ((eta11LayerDiffPlus.eval ⟨eta11BoundaryPoint,
        unitCubeEuclid_two_eq_unitSquareSet.subset eta11BoundaryPoint_mem_unitCubeEuclid⟩ :
        EuclideanSpace ℝ (Fin 2)) 0) = 1 / 2 + 1 / (4 * Real.pi) := by
      rw [eta11LayerDiffPlus_def, surfaceProjectedLayerDiffPlus_eval]
      have heq := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) himg
      simpa [eta11LayerDiffeo_def] using heq
    have hrhs : (((1 : SurfaceDiffPlus).eval ⟨eta11BoundaryPoint,
        unitCubeEuclid_two_eq_unitSquareSet.subset eta11BoundaryPoint_mem_unitCubeEuclid⟩ :
        EuclideanSpace ℝ (Fin 2)) 0) = 1 / 2 := by
      simp
    rw [hlhs, hrhs] at hpt
    have hpi : (1 / (4 * Real.pi) : ℝ) ≠ 0 := one_div_ne_zero (by positivity)
    apply hpi; linarith
  exact ⟨eta11BoundaryPoint_mem_frontier,
    surfaceProjectedLayerDiffeo_mem_connectedComponent 1 (ε := 1 / 2) (by norm_num) (by norm_num)
      eta11RawWeight,
    hnot_bdry, himg, hne_one, fun _ hp ↦
      surfaceProjectedLayerDiffPlus_jacDet_pos 1 (ε := 1 / 2) (by norm_num) (by norm_num)
        eta11RawWeight hp⟩

end Eta11Witness

end Papers.arxiv_2207_11141
