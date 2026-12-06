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

public import Papers.arxiv_2207_11141.CubeStratified

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Cube Diffeomorphism Identity Component and Global Chart

Topological-group structure on `CompactDiffeomorph m (cubeSet e)`, identity connected component
`cubeConnectedComponentOfOne`, facet invariance,
$\mathcal{V}_1 \subseteq \kappa(\mathrm{Diff}(\Omega)_0)$, and the global open-embedding chart
$\kappa : \mathrm{Diff}(\Omega)_0 \to C^m_{\mathrm{str}}(\Omega, E)$
with the boundary-fixing slice property, proved under standard Lean axioms:
`cubeDiffeoTopology`, `cubeConnectedComponentOfOne`, `isOpen_cubeConnectedComponentOfOne`,
`cubeUnitLip_subset_image_kappa_connectedComponentOfOne`,
`mapsTo_openCubeFacet_of_mem_connectedComponentOfOne`, `cubeGlobalChart`,
`isOpenEmbedding_cubeGlobalChart`, and `image_kappa_boundaryFixing_inter_connectedComponentOfOne`.

## Source correspondence
* `main.tex` (`arXiv:2207.11141v2`, Section 3.2,
  lines 549–593, including Lemma 3.3 on lines 561–563 and Proposition 3.4 on lines 568–570).

## Formalization notes
None.
-/

public noncomputable section

open Filter Function LocallyConvex Real Set Topology
open scoped ContDiff NNReal

namespace Papers.arxiv_2207_11141

/-! ### 1. Cube Diffeomorphism Topology, Identity Component, and Straight-Line Homotopy -/

section CubeComponent
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `C^m` topology on `CompactDiffeomorph m (cubeSet e)`. -/
@[expose, instance_reducible] def cubeDiffeoTopology (m : ℕ∞) {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) : TopologicalSpace (CompactDiffeomorph m (cubeSet e)) :=
  CompactDiffeomorph.topology (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e)
theorem cubeDiffeoTopology_def (m : ℕ∞) {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    cubeDiffeoTopology m e =
      CompactDiffeomorph.topology (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e) := by rfl
/-- `CompactDiffeomorph m (cubeSet e)` is a topological group under `cubeDiffeoTopology m e`. -/
theorem isTopologicalGroup_cubeDiffeo (m : ℕ∞) {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    @IsTopologicalGroup (CompactDiffeomorph m (cubeSet e)) (cubeDiffeoTopology m e) _ :=
  let _ := completeSpace_of_equiv_fin e
  CompactDiffeomorph.isTopologicalGroup (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e)
/-- Identity connected component `Diff^{C^m}(Ω)_0` of `CompactDiffeomorph m (cubeSet e)`. -/
def cubeConnectedComponentOfOne (m : ℕ∞) {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    Subgroup (CompactDiffeomorph m (cubeSet e)) :=
  @Subgroup.connectedComponentOfOne (CompactDiffeomorph m (cubeSet e))
    (cubeDiffeoTopology m e) _ (isTopologicalGroup_cubeDiffeo m e)
theorem cubeConnectedComponentOfOne_def (m : ℕ∞) {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    (cubeConnectedComponentOfOne m e : Set (CompactDiffeomorph m (cubeSet e))) =
      @connectedComponent (CompactDiffeomorph m (cubeSet e)) (cubeDiffeoTopology m e) 1 := by rfl
@[simp, grind =] theorem mem_cubeConnectedComponentOfOne_iff {m : ℕ∞} {d : ℕ}
    {e : E ≃L[ℝ] (Fin d → ℝ)} {φ : CompactDiffeomorph m (cubeSet e)} :
    φ ∈ cubeConnectedComponentOfOne m e ↔
      φ ∈ @connectedComponent (CompactDiffeomorph m (cubeSet e)) (cubeDiffeoTopology m e) 1 :=
  Iff.rfl
/-- Smooth identity connected component `Diff(Ω)_0` on `cubeSet e`. -/
abbrev cubeConnectedComponent {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    Subgroup (CompactSmoothDiffeomorph (cubeSet e)) := cubeConnectedComponentOfOne ⊤ e
/-- Smooth identity connected component `Diff([0, 1]^d)_0` on `unitCubePi d`. -/
abbrev cubeConnectedComponentPi (d : ℕ) : Subgroup (CompactSmoothDiffeomorph (unitCubePi d)) :=
  cubeConnectedComponent (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ))
/-- Smooth identity connected component `Diff([0, 1]^d)_0` on `unitCubeEuclid d`. -/
abbrev cubeConnectedComponentEuclid (d : ℕ) :
    Subgroup (CompactSmoothDiffeomorph (unitCubeEuclid d)) :=
  cubeConnectedComponent (EuclideanSpace.equiv (Fin d) ℝ)
/-- Straight-line homotopy `t ↦ id + t • f` puts `ofCubeStratifiedDerivNormLtOne` in
`cubeConnectedComponentOfOne m e`. -/
theorem ofCubeStratifiedDerivNormLtOne_mem_connectedComponentOfOne {m : ℕ∞} {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) (h1m : (1 : ℕ∞) ≤ m) {f : CompactContDiffMap m (cubeSet e) E}
    (hf : f ∈ cubeUnitLip m e) :
    ofCubeStratifiedDerivNormLtOne e h1m hf ∈ cubeConnectedComponentOfOne m e := by
  rw [mem_cubeUnitLip_iff] at hf
  have hΩc := isCompact_cubeSet e; have hΩu := uniqueDiffOn_cubeSet e
  let _ : TopologicalSpace (CompactContDiffMap m (cubeSet e) E) :=
    CompactContDiffMap.topology hΩc hΩu
  let _ := cubeDiffeoTopology m e; have _ := isTopologicalGroup_cubeDiffeo m e
  have _ : ContinuousSMul ℝ (CompactContDiffMap m (cubeSet e) E) :=
    CompactContDiffMap.continuousSMul hΩc hΩu
  have htf : ∀ t : unitInterval, (t : ℝ) • f ∈ cubeUnitLip m e := fun t ↦ by
    rw [mem_cubeUnitLip_iff]; refine ⟨(cubeStratifiedSubmodule m e).smul_mem (t : ℝ) hf.1, ?_⟩
    have hle := CompactContDiffMap.derivNorm_smul_le hΩc hΩu
      (by simpa using h1m : ((1 : ℕ) : ℕ∞) ≤ m) (t : ℝ) f
    have ht : ‖(t : ℝ)‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_nonneg t.2.1]; exact t.2.2
    linarith [hf.2, mul_le_mul_of_nonneg_right ht (CompactContDiffMap.derivNorm_nonneg 1 f)]
  let γ : unitInterval → CompactDiffeomorph m (cubeSet e) :=
    fun t ↦ ofCubeStratifiedDerivNormLtOne e h1m (htf t)
  exact pathComponent_subset_component (1 : CompactDiffeomorph m (cubeSet e))
    ⟨{ toFun := γ
       continuous_toFun := (CompactDiffeomorph.isEmbedding_kappa hΩc hΩu).continuous_iff.mpr <|
         (continuous_subtype_val.smul continuous_const).congr fun t ↦
           (kappa_ofCubeStratifiedDerivNormLtOne e h1m (htf t)).symm
       source' := CompactDiffeomorph.kappa_injective (by simp [γ])
       target' := CompactDiffeomorph.kappa_injective (by simp [γ]) }⟩
/-- Second clause of the cube perturbation theorem: `V₁ ⊆ κ(Diff^{C^m}(Ω)_0)` for `1 ≤ m`. -/
theorem cubeUnitLip_subset_image_kappa_connectedComponentOfOne {m : ℕ∞} {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) (h1m : (1 : ℕ∞) ≤ m) :
    cubeUnitLip m e ⊆ CompactDiffeomorph.kappa ''
      (cubeConnectedComponentOfOne m e : Set (CompactDiffeomorph m (cubeSet e))) :=
  fun _ hf ↦ ⟨ofCubeStratifiedDerivNormLtOne e h1m hf,
    ofCubeStratifiedDerivNormLtOne_mem_connectedComponentOfOne e h1m hf,
    kappa_ofCubeStratifiedDerivNormLtOne e h1m hf⟩
/-- Smooth specialization: `cubeUnitLipSmooth e ⊆ κ(Diff(Ω)_0)`. -/
theorem cubeUnitLipSmooth_subset_image_kappa {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    cubeUnitLipSmooth e ⊆ CompactDiffeomorph.kappa ''
      (cubeConnectedComponent e : Set (CompactSmoothDiffeomorph (cubeSet e))) :=
  cubeUnitLip_subset_image_kappa_connectedComponentOfOne e le_top
/-- Coordinate-space specialization: `V₁ ⊆ κ(Diff([0, 1]^d)_0)` on `unitCubePi d`. -/
theorem cubeUnitLipPi_subset_image_kappa (d : ℕ) :
    cubeUnitLip (⊤ : ℕ∞) (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ)) ⊆ CompactDiffeomorph.kappa ''
      (cubeConnectedComponentPi d : Set (CompactSmoothDiffeomorph (unitCubePi d))) :=
  cubeUnitLipSmooth_subset_image_kappa (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ))
/-- Euclidean specialization: `V₁ ⊆ κ(Diff([0, 1]^d)_0)` on `unitCubeEuclid d`. -/
theorem cubeUnitLipEuclid_subset_image_kappa (d : ℕ) :
    cubeUnitLip (⊤ : ℕ∞) (EuclideanSpace.equiv (Fin d) ℝ) ⊆ CompactDiffeomorph.kappa ''
      (cubeConnectedComponentEuclid d : Set (CompactSmoothDiffeomorph (unitCubeEuclid d))) :=
  cubeUnitLipSmooth_subset_image_kappa (EuclideanSpace.equiv (Fin d) ℝ)
/-- Complete perturbation package on `cubeSet e`: unique `φ ∈ Diff^{C^m}(Ω)_0` with `κ φ = f`,
together with facet, frontier, and interior invariance of `id + f`. -/
theorem id_add_mem_cubeConnectedComponent {m : ℕ∞} {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    (h1m : (1 : ℕ∞) ≤ m) {f : CompactContDiffMap m (cubeSet e) E} (hf : f ∈ cubeUnitLip m e) :
    (∃! φ : CompactDiffeomorph m (cubeSet e),
        φ ∈ cubeConnectedComponentOfOne m e ∧ CompactDiffeomorph.kappa φ = f) ∧
      (∀ (j : Fin d) (b : Bool), (fun x ↦ x + f.extend x) '' cubeFacet e j b = cubeFacet e j b) ∧
      (fun x ↦ x + f.extend x) '' frontier (cubeSet e) = frontier (cubeSet e) ∧
      (fun x ↦ x + f.extend x) '' interior (cubeSet e) = interior (cubeSet e) :=
  ⟨⟨ofCubeStratifiedDerivNormLtOne e h1m hf,
      ⟨ofCubeStratifiedDerivNormLtOne_mem_connectedComponentOfOne e h1m hf,
        kappa_ofCubeStratifiedDerivNormLtOne e h1m hf⟩, fun _ ⟨_, hψ⟩ ↦
      CompactDiffeomorph.kappa_injective
        (hψ.trans (kappa_ofCubeStratifiedDerivNormLtOne e h1m hf).symm)⟩,
    image_id_add_cubeFacet e h1m hf, image_id_add_frontier_cubeSet e h1m hf,
    image_id_add_interior_cubeSet e h1m hf⟩
end CubeComponent

/-! ### 2. Open-Facet Invariance, Stratified Targets, and Openness of `Diff(Ω)_0` -/

section FacetInvariance
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem cubeDiffeo_extend_inv {m : ℕ∞} {d : ℕ} {e : E ≃L[ℝ] (Fin d → ℝ)}
    (φ : CompactDiffeomorph m (cubeSet e)) {y : E} (hy : y ∈ cubeSet e) :
    φ.toCompactContDiffMap.extend (φ⁻¹.toCompactContDiffMap.extend y) = y := by
  rw [φ⁻¹.toCompactContDiffMap.extend_apply_of_mem hy,
    CompactDiffeomorph.toCompactContDiffMap_apply, φ.toCompactContDiffMap.extend_coe,
    CompactDiffeomorph.toCompactContDiffMap_apply]
  exact congrArg Subtype.val (φ.apply_symm_apply ⟨y, hy⟩)
private theorem image_eq_self_of_mapsTo_inv {m : ℕ∞} {d : ℕ} {e : E ≃L[ℝ] (Fin d → ℝ)}
    {S : Set E} (hS : S ⊆ cubeSet e) (φ : CompactDiffeomorph m (cubeSet e))
    (hfwd : MapsTo φ.toCompactContDiffMap.extend S S)
    (hbwd : MapsTo φ⁻¹.toCompactContDiffMap.extend S S) :
    φ.toCompactContDiffMap.extend '' S = S :=
  Subset.antisymm (image_subset_iff.mpr hfwd) fun y hy ↦
    ⟨φ⁻¹.toCompactContDiffMap.extend y, hbwd hy, cubeDiffeo_extend_inv φ (hS hy)⟩
private def openFacetNbhd {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (k : Fin d) (c : Bool) : Set E :=
  (⋂ i : {i : Fin d // i ≠ k}, {z : E | e z i.1 ∈ Ioo (0 : ℝ) 1}) ∩
    {z : E | if c then (1 / 2 : ℝ) < e z k else e z k < 1 / 2}
private theorem isOpen_openFacetNbhd {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (k : Fin d) (c : Bool) :
    IsOpen (openFacetNbhd e k c) :=
  (isOpen_iInter_of_finite fun i : {i : Fin d // i ≠ k} ↦ isOpen_Ioo.preimage
    ((ContinuousLinearMap.proj (R := ℝ) i.1).continuous.comp e.continuous)).inter <| by
    have hp := (ContinuousLinearMap.proj (R := ℝ) k).continuous.comp e.continuous
    cases c <;> [exact isOpen_Iio.preimage hp; exact isOpen_Ioi.preimage hp]
private theorem openCubeFacet_subset_openFacetNbhd {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    (k : Fin d) (c : Bool) : openCubeFacet e k c ⊆ openFacetNbhd e k c := fun z hz ↦ by
  have hzm := (mem_openCubeFacet_iff e k c).mp hz
  refine ⟨mem_iInter.mpr fun i ↦ hzm.2.2 i.1 i.2, ?_⟩
  cases c <;> [simp [hzm.2.1]; norm_num [hzm.2.1]]
private theorem eq_of_mem_openCubeFacet_mem_openFacetNbhd {d : ℕ} {e : E ≃L[ℝ] (Fin d → ℝ)}
    {k k' : Fin d} {c c' : Bool} {z : E}
    (hz1 : z ∈ openCubeFacet e k c) (hz2 : z ∈ openFacetNbhd e k' c') : k = k' ∧ c = c' := by
  have h1 := (mem_openCubeFacet_iff e k c).mp hz1
  have hk : k = k' := by
    by_contra hne; have hlt := mem_iInter.mp hz2.1 ⟨k, hne⟩; cases c <;> simp [h1.2.1] at hlt
  subst hk; refine ⟨rfl, ?_⟩
  have h01 := h1.2.1; have hz_half := hz2.2; simp only [Set.mem_ofPred_eq] at hz_half
  cases c <;> cases c' <;> first | rfl | (simp at h01 hz_half; linarith)
private theorem mapsTo_openCubeFacet_of_isPreconnected {α : Type*} [TopologicalSpace α] {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) {T : Set α} (hT : IsPreconnected T) {g : α → E}
    (hg_cont : ContinuousOn g T)
    (hg_S : ∀ a ∈ T, g a ∈ ⋃ (k : Fin d) (c : Bool), openCubeFacet e k c)
    {a₀ : α} (ha₀ : a₀ ∈ T) {j : Fin d} {b : Bool} (hga₀ : g a₀ ∈ openCubeFacet e j b) :
    MapsTo g T (openCubeFacet e j b) := by
  classical
  set S : Set E := ⋃ (k : Fin d) (c : Bool), openCubeFacet e k c
  let U : Set E := openFacetNbhd e j b
  let V : Set E := ⋃ (k : Fin d) (c : Bool) (_ : (k, c) ≠ (j, b)), openFacetNbhd e k c
  have hdisj : Disjoint (Subtype.val ⁻¹' U : Set S) (Subtype.val ⁻¹' V : Set S) :=
    Set.disjoint_left.mpr fun ⟨z, hzS⟩ hzU hzV ↦ by
      obtain ⟨k₀, c₀, hz0⟩ := by simpa only [S, mem_iUnion] using hzS
      simp only [V, Set.mem_preimage, mem_iUnion] at hzV; rcases hzV with ⟨k, c, hne, hzV'⟩
      obtain ⟨rfl, rfl⟩ := eq_of_mem_openCubeFacet_mem_openFacetNbhd hz0 hzU
      obtain ⟨rfl, rfl⟩ := eq_of_mem_openCubeFacet_mem_openFacetNbhd hz0 hzV'; exact hne rfl
  let gS : α → S := fun a ↦ if h : a ∈ T then ⟨g a, hg_S a h⟩ else
    ⟨cubeFacetCenter e j b, mem_iUnion.mpr ⟨j, mem_iUnion.mpr
      ⟨b, cubeFacetCenter_mem_openCubeFacet e j b⟩⟩⟩
  have hgS_val : ∀ a ∈ T, (gS a : E) = g a := fun a ha ↦ by simp [gS, ha]
  have hne_S : (gS '' T ∩ (Subtype.val ⁻¹' U : Set S)).Nonempty :=
    ⟨gS a₀, ⟨a₀, ha₀, rfl⟩, by
      change (gS a₀ : E) ∈ U; rw [hgS_val a₀ ha₀]
      exact openCubeFacet_subset_openFacetNbhd e j b hga₀⟩
  have hsub := (hT.image gS (Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    (hg_cont.congr hgS_val))).subset_left_of_subset_union
      ((isOpen_openFacetNbhd e j b).preimage continuous_subtype_val)
      ((isOpen_iUnion fun k ↦ isOpen_iUnion fun c ↦ isOpen_iUnion fun _ ↦
        isOpen_openFacetNbhd e k c).preimage continuous_subtype_val) hdisj
      (fun ⟨z, hzS⟩ _ ↦ by
        obtain ⟨k, c, hzkc⟩ := by simpa only [S, mem_iUnion] using hzS
        by_cases hkc : (k, c) = (j, b)
        · cases hkc; exact Or.inl (openCubeFacet_subset_openFacetNbhd e j b hzkc)
        · exact Or.inr <| mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨c, mem_iUnion.mpr
            ⟨hkc, openCubeFacet_subset_openFacetNbhd e k c hzkc⟩⟩⟩) hne_S
  intro a ha; have haU : (gS a : E) ∈ U := hsub ⟨a, ha, rfl⟩; rw [hgS_val a ha] at haU
  obtain ⟨k, c, hgk⟩ := by simpa only [S, mem_iUnion] using hg_S a ha
  obtain ⟨rfl, rfl⟩ := eq_of_mem_openCubeFacet_mem_openFacetNbhd hgk haU; exact hgk
private theorem fderivWithin_inv_comp_cubeDiffeo {m : ℕ∞} {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    (h1m : (1 : ℕ∞) ≤ m) (φ : CompactDiffeomorph m (cubeSet e)) {x : E} (hx : x ∈ cubeSet e) :
    (fderivWithin ℝ φ⁻¹.toCompactContDiffMap.extend (cubeSet e) (φ ⟨x, hx⟩).1).comp
      (fderivWithin ℝ φ.toCompactContDiffMap.extend (cubeSet e) x) =
      ContinuousLinearMap.id ℝ E := by
  have hm_ne : ((m : ℕ∞ω)) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by simp) (mod_cast h1m : (1 : ℕ∞ω) ≤ m))
  have hmaps : MapsTo φ.toCompactContDiffMap.extend (cubeSet e) (cubeSet e) := fun y hy ↦ by
    rw [φ.toCompactContDiffMap.extend_apply_of_mem hy]; exact (φ ⟨y, hy⟩).2
  have h1 := (φ.contDiffOn_extend_toFun.differentiableOn hm_ne x hx).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt φ⁻¹.toCompactContDiffMap.extend
      (fderivWithin ℝ φ⁻¹.toCompactContDiffMap.extend (cubeSet e) (φ ⟨x, hx⟩).1) (cubeSet e)
      (φ.toCompactContDiffMap.extend x) := by
    simpa only [φ.toCompactContDiffMap.extend_apply_of_mem hx,
      CompactDiffeomorph.toCompactContDiffMap_apply] using
      (φ⁻¹.contDiffOn_extend_toFun.differentiableOn hm_ne _ (φ ⟨x, hx⟩).2).hasFDerivWithinAt
  have hid : EqOn (φ⁻¹.toCompactContDiffMap.extend ∘ φ.toCompactContDiffMap.extend)
      id (cubeSet e) := fun z hz ↦ by simpa using cubeDiffeo_extend_inv φ⁻¹ hz
  have hD := (h2.comp x h1 hmaps).fderivWithin (uniqueDiffOn_cubeSet e x hx)
  rw [fderivWithin_congr hid (hid hx), fderivWithin_id (uniqueDiffOn_cubeSet e x hx)] at hD
  exact hD.symm
/-- Every `C^m` self-diffeomorphism (`1 ≤ m`) of `cubeSet e` has invertible `fderivWithin`
everywhere on `cubeSet e`. -/
theorem fderivWithin_isUnit_of_cubeDiffeo {m : ℕ∞} {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    (h1m : (1 : ℕ∞) ≤ m) (ψ : CompactDiffeomorph m (cubeSet e)) {x : E} (hx : x ∈ cubeSet e) :
    IsUnit (fderivWithin ℝ ψ.toCompactContDiffMap.extend (cubeSet e) x) := by
  let y : cubeSet e := ψ ⟨x, hx⟩
  have hright : (fderivWithin ℝ ψ.toCompactContDiffMap.extend (cubeSet e) x).comp
      (fderivWithin ℝ ψ⁻¹.toCompactContDiffMap.extend (cubeSet e) y.1) =
      ContinuousLinearMap.id ℝ E := by
    have hy : (ψ⁻¹ ⟨y.1, y.2⟩).1 = x := congrArg Subtype.val (ψ.symm_apply_apply ⟨x, hx⟩)
    simpa only [inv_inv, hy] using fderivWithin_inv_comp_cubeDiffeo e h1m ψ⁻¹ y.2
  exact ⟨⟨fderivWithin ℝ ψ.toCompactContDiffMap.extend (cubeSet e) x,
    fderivWithin ℝ ψ⁻¹.toCompactContDiffMap.extend (cubeSet e) y.1,
    hright, fderivWithin_inv_comp_cubeDiffeo e h1m ψ hx⟩, rfl⟩
/-- Every `C^m` self-diffeomorphism (`1 ≤ m`) of `cubeSet e` maps `interior (cubeSet e)` onto
itself. -/
theorem image_interior_eq_interior_of_cubeDiffeo {m : ℕ∞} {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    (h1m : (1 : ℕ∞) ≤ m) (ψ : CompactDiffeomorph m (cubeSet e)) :
    ψ.toCompactContDiffMap.extend '' interior (cubeSet e) = interior (cubeSet e) := by
  have _ := completeSpace_of_equiv_fin e
  have hsub : ∀ φ : CompactDiffeomorph m (cubeSet e),
      φ.toCompactContDiffMap.extend '' interior (cubeSet e) ⊆ interior (cubeSet e) := fun φ ↦
    interior_maximal
      (by rintro y ⟨x, hx, rfl⟩; rw [φ.toCompactContDiffMap.extend_apply_of_mem
          (interior_subset hx)]; exact (φ ⟨x, interior_subset hx⟩).2)
      (isOpen_image_interior_of_isUnit_fderivWithin
        (φ.contDiffOn_extend_toFun.of_le (mod_cast h1m))
        fun x hx ↦ fderivWithin_isUnit_of_cubeDiffeo e h1m φ (interior_subset hx))
  exact image_eq_self_of_mapsTo_inv interior_subset ψ
    (image_subset_iff.mp (hsub ψ)) (image_subset_iff.mp (hsub ψ⁻¹))
/-- Every `C^m` self-diffeomorphism (`1 ≤ m`) of `cubeSet e` maps every open facet into the union
of all open facets. -/
theorem mem_iUnion_openCubeFacet_of_cubeDiffeo {m : ℕ∞} {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    (h1m : (1 : ℕ∞) ≤ m) (ψ : CompactDiffeomorph m (cubeSet e)) (j : Fin d) (b : Bool)
    {x : E} (hx : x ∈ openCubeFacet e j b) :
    (ψ ⟨x, ((mem_openCubeFacet_iff e j b).mp hx).1⟩ : E) ∈
      ⋃ (k : Fin d) (c : Bool), openCubeFacet e k c := by
  have hxm := (mem_openCubeFacet_iff e j b).mp hx
  have _ : FiniteDimensional ℝ E := Module.Finite.equiv e.symm.toLinearEquiv
  have hm_ne : ((m : ℕ∞ω)) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by simp) (mod_cast h1m : (1 : ℕ∞ω) ≤ m))
  set y : E := (ψ ⟨x, hxm.1⟩ : E); have hy_cube : y ∈ cubeSet e := (ψ ⟨x, hxm.1⟩).2
  have hy_not_int : y ∉ interior (cubeSet e) := fun hyi ↦ by
    rw [← image_interior_eq_interior_of_cubeDiffeo e h1m ψ] at hyi; obtain ⟨z, hz_int, hzy⟩ := hyi
    have hzeq : ψ ⟨z, interior_subset hz_int⟩ = ψ ⟨x, hxm.1⟩ := Subtype.ext <| by
      simpa only [y, ψ.toCompactContDiffMap.extend_apply_of_mem (interior_subset hz_int),
        CompactDiffeomorph.toCompactContDiffMap_apply] using hzy
    have hzx : z = x := congrArg Subtype.val (ψ.injective hzeq)
    subst hzx; rw [interior_cubeSet] at hz_int; have hxj := hz_int j
    cases b <;> simp [hxm.2.1] at hxj
  have hy_fr : y ∈ frontier (cubeSet e) := ⟨subset_closure hy_cube, hy_not_int⟩
  rw [frontier_cubeSet] at hy_fr; obtain ⟨k₀, hkb₀⟩ := mem_iUnion.mp hy_fr
  have hk₀ : e y k₀ = 0 ∨ e y k₀ = 1 := hkb₀.imp And.right And.right
  set D := fderivWithin ℝ ψ.toCompactContDiffMap.extend (cubeSet e) x
  have hvanish : ∀ k, (e y k = 0 ∨ e y k = 1) →
      ∀ i ≠ j, e (D (e.symm (Pi.single i 1))) k = 0 := fun k hk i hij ↦ by
    let v : E := e.symm (Pi.single i 1); let γ : ℝ → E := fun t ↦ x + t • v
    have hγ_deriv : HasDerivAt γ v 0 := by
      simpa [γ, Pi.add_def] using
        (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id 0).smul_const v)
    have hxi := hxm.2.2 i hij
    have hγ_mem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ cubeSet e := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hxi.1 (sub_pos.mpr hxi.2))] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht; rw [mem_cubeSet_iff]; intro l
      simp only [γ, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, v,
        ContinuousLinearEquiv.apply_symm_apply]
      by_cases hli : l = i
      · subst hli; simp only [Pi.single_eq_same, mul_one]
        have h1 := abs_lt.mp (lt_of_lt_of_le ht (min_le_left (e x l) (1 - e x l)))
        have h2 := abs_lt.mp (lt_of_lt_of_le ht (min_le_right (e x l) (1 - e x l)))
        constructor <;> linarith
      · simp only [Pi.single_eq_of_ne hli, mul_zero, add_zero]
        exact (mem_cubeSet_iff e).mp hxm.1 l
    have hγ0 : γ 0 = x := by simp [γ]
    have hD_at : HasFDerivWithinAt ψ.toCompactContDiffMap.extend D (cubeSet e) (γ 0) := by
      rw [hγ0]; exact (ψ.contDiffOn_extend_toFun.differentiableOn hm_ne x hxm.1).hasFDerivWithinAt
    let Lk : E →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) k).comp e.toContinuousLinearMap
    have hcomp2 := Lk.hasFDerivAt.comp_hasDerivAt 0 (hD_at.comp_hasDerivAt 0 hγ_deriv hγ_mem)
    have hval_t : ∀ t (ht : γ t ∈ cubeSet e),
        (Lk ∘ ψ.toCompactContDiffMap.extend ∘ γ) t = e (ψ ⟨γ t, ht⟩ : E) k := fun t ht ↦ by
      simp [Lk, ψ.toCompactContDiffMap.extend_apply_of_mem ht]
    rcases hk with hk0 | hk1
    · refine IsLocalMin.hasDerivAt_eq_zero ?_ hcomp2; filter_upwards [hγ_mem] with t ht
      rw [hval_t 0 (hγ0 ▸ hxm.1), hval_t t ht, show e (ψ ⟨γ 0, hγ0 ▸ hxm.1⟩ : E) k = 0 by
        simpa [hγ0, y] using hk0]; exact ((mem_cubeSet_iff e).mp (ψ ⟨γ t, ht⟩).2 k).1
    · refine IsLocalMax.hasDerivAt_eq_zero ?_ hcomp2; filter_upwards [hγ_mem] with t ht
      rw [hval_t 0 (hγ0 ▸ hxm.1), hval_t t ht, show e (ψ ⟨γ 0, hγ0 ▸ hxm.1⟩ : E) k = 1 by
        simpa [hγ0, y] using hk1]; exact ((mem_cubeSet_iff e).mp (ψ ⟨γ t, ht⟩).2 k).2
  have huniq : ∀ k : Fin d, k ≠ k₀ → e y k ∈ Ioo (0 : ℝ) 1 := fun k₁ hk₁_ne ↦ by
    by_contra hnot
    have hk₁ : e y k₁ = 0 ∨ e y k₁ = 1 := by
      have hmem := (mem_cubeSet_iff e).mp hy_cube k₁; by_contra hne; push Not at hne
      exact hnot ⟨lt_of_le_of_ne hmem.1 (Ne.symm hne.1), lt_of_le_of_ne hmem.2 hne.2⟩
    obtain ⟨u, hu⟩ := fderivWithin_isUnit_of_cubeDiffeo e h1m ψ hxm.1
    let L : E ≃L[ℝ] E := ContinuousLinearEquiv.unitsEquiv ℝ E u
    let Q := ((ContinuousLinearMap.proj (R := ℝ) j).comp e.toContinuousLinearMap).toLinearMap
    let P : E →ₗ[ℝ] ℝ × ℝ :=
      { toFun := fun z ↦ (e (D z) k₀, e (D z) k₁)
        map_add' := fun z w ↦ by simp [Prod.mk_add_mk]
        map_smul' := fun c z ↦ by simp [Prod.smul_mk] }
    have hH_le_ker : LinearMap.ker Q ≤ LinearMap.ker P := fun z hz ↦ by
      have hzj : e z j = 0 := hz
      have hz_sum : z = ∑ i : Fin d, (e z i) • e.symm (Pi.single i 1) :=
        e.injective (by ext l; simp [map_sum, map_smul, Finset.sum_apply, Pi.single_apply])
      have hcoord : ∀ k : Fin d, (e y k = 0 ∨ e y k = 1) → e (D z) k = 0 := fun k hk ↦ by
        rw [hz_sum, map_sum, map_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_; simp only [map_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hij : i = j <;> [simp [hij, hzj]; simp [hvanish k hk i hij]]
      exact LinearMap.mem_ker.mpr (Prod.ext (hcoord k₀ hk₀) (hcoord k₁ hk₁))
    have hP_surj : Function.Surjective P := fun ⟨a, b'⟩ ↦ by
      let w : Fin d → ℝ := Function.update (Function.update 0 k₀ a) k₁ b'
      have hDz : D (L.symm (e.symm w)) = e.symm w := by
        have hL : (L : E →L[ℝ] E) = D := hu; rw [← hL]; simp
      refine ⟨L.symm (e.symm w), ?_⟩
      simp only [P, LinearMap.coe_mk, AddHom.coe_mk, hDz, ContinuousLinearEquiv.apply_symm_apply]
      exact Prod.ext (by simp [w, hk₁_ne.symm]) (by simp [w])
    have hrange_P : Module.finrank ℝ (LinearMap.range P) = 2 := by
      rw [LinearMap.range_eq_top.mpr hP_surj, finrank_top]; simp [Module.finrank_prod]
    have hrange_Q : Module.finrank ℝ (LinearMap.range Q) = 1 := by
      rw [LinearMap.range_eq_top.mpr (fun a ↦ ⟨e.symm (Pi.single j a), by simp [Q]⟩),
        finrank_top, Module.finrank_self]
    have hker_P := LinearMap.finrank_range_add_finrank_ker P
    have hker_Q : Module.finrank ℝ (LinearMap.range Q) + Module.finrank ℝ (LinearMap.ker Q) =
      Module.finrank ℝ E := LinearMap.finrank_range_add_finrank_ker Q
    have hle := Submodule.finrank_mono hH_le_ker; omega
  obtain ⟨c, hc⟩ : ∃ c : Bool, e y k₀ = if c then 1 else 0 :=
    hk₀.elim (fun h ↦ ⟨false, by simp [h]⟩) (fun h ↦ ⟨true, by simp [h]⟩)
  exact mem_iUnion.mpr ⟨k₀, mem_iUnion.mpr
    ⟨c, (mem_openCubeFacet_iff e k₀ c).mpr ⟨hy_cube, hc, huniq⟩⟩⟩
private theorem mapsTo_openCubeFacet_of_center_mem {m : ℕ∞} {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    (h1m : (1 : ℕ∞) ≤ m) {φ : CompactDiffeomorph m (cubeSet e)} {j : Fin d} {b : Bool}
    (hc : (φ ⟨cubeFacetCenter e j b,
        ((mem_openCubeFacet_iff e j b).mp (cubeFacetCenter_mem_openCubeFacet e j b)).1⟩ : E) ∈
      openCubeFacet e j b) :
    MapsTo φ.toCompactContDiffMap.extend (openCubeFacet e j b) (openCubeFacet e j b) := by
  refine mapsTo_openCubeFacet_of_isPreconnected e (isConnected_openCubeFacet e j b).isPreconnected
    (φ.contDiffOn_extend_toFun.continuousOn.mono
      fun z hz ↦ ((mem_openCubeFacet_iff e j b).mp hz).1)
    (fun z hz ↦ ?_) (cubeFacetCenter_mem_openCubeFacet e j b) ?_
  · rw [φ.toCompactContDiffMap.extend_apply_of_mem ((mem_openCubeFacet_iff e j b).mp hz).1]
    exact mem_iUnion_openCubeFacet_of_cubeDiffeo e h1m φ j b hz
  · rwa [φ.toCompactContDiffMap.extend_apply_of_mem
      ((mem_openCubeFacet_iff e j b).mp (cubeFacetCenter_mem_openCubeFacet e j b)).1]
private theorem mapsTo_cubeFacet_of_facetCenter_mem {m : ℕ∞} {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    (h1m : (1 : ℕ∞) ≤ m) {φ : CompactDiffeomorph m (cubeSet e)} {j : Fin d} {b : Bool}
    (hc : (φ ⟨cubeFacetCenter e j b,
        ((mem_openCubeFacet_iff e j b).mp (cubeFacetCenter_mem_openCubeFacet e j b)).1⟩ : E) ∈
      openCubeFacet e j b) :
    MapsTo φ.toCompactContDiffMap.extend (cubeFacet e j b) (cubeFacet e j b) := by
  have hmaps_open := mapsTo_openCubeFacet_of_center_mem e h1m hc; intro x hx
  have hneBot : (𝓝[openCubeFacet e j b] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp ((closure_openCubeFacet e j b).symm ▸ hx)
  exact (isClosed_cubeFacet e j b).mem_of_tendsto
    ((φ.contDiffOn_extend_toFun.continuousOn x ((mem_cubeFacet_iff e j b).mp hx).1).mono_left
      (nhdsWithin_mono x fun z hz ↦ ((mem_openCubeFacet_iff e j b).mp hz).1))
    (eventually_nhdsWithin_of_forall fun z hz ↦
      openCubeFacet_subset_cubeFacet e j b (hmaps_open hz))
private theorem kappa_mem_stratified_of_mapsTo_cubeFacet {m : ℕ∞} {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) {φ : CompactDiffeomorph m (cubeSet e)}
    (hfac : ∀ j b, MapsTo φ.toCompactContDiffMap.extend (cubeFacet e j b) (cubeFacet e j b)) :
    CompactDiffeomorph.kappa φ ∈ cubeStratifiedSubmodule m e := by
  rw [mem_cubeStratifiedSubmodule_iff]; intro x j hj
  obtain ⟨b, hb⟩ : ∃ b : Bool, e x.1 j = if b then 1 else 0 :=
    hj.elim (fun h ↦ ⟨false, by simp [h]⟩) (fun h ↦ ⟨true, by simp [h]⟩)
  have hφx := hfac j b ((mem_cubeFacet_iff e j b).mpr ⟨x.2, hb⟩)
  rw [φ.toCompactContDiffMap.extend_coe, CompactDiffeomorph.toCompactContDiffMap_apply,
    mem_cubeFacet_iff] at hφx
  simp [CompactDiffeomorph.kappa_apply, map_sub, hφx.2, hb]
/-- Every `φ ∈ cubeConnectedComponentOfOne m e` (`1 ≤ m`) maps `openCubeFacet e j b` to itself. -/
theorem mapsTo_openCubeFacet_of_mem_connectedComponentOfOne {m : ℕ∞} {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) (h1m : (1 : ℕ∞) ≤ m) {φ : CompactDiffeomorph m (cubeSet e)}
    (hφ : φ ∈ cubeConnectedComponentOfOne m e) (j : Fin d) (b : Bool) :
    MapsTo φ.toCompactContDiffMap.extend (openCubeFacet e j b) (openCubeFacet e j b) := by
  have hΩc := isCompact_cubeSet e; have hΩu := uniqueDiffOn_cubeSet e
  let _ := CompactContDiffMap.topology (m := m) (F := E) hΩc hΩu
  let _ := cubeDiffeoTopology m e; have _ := isTopologicalGroup_cubeDiffeo m e
  let x₀ : cubeSet e := ⟨cubeFacetCenter e j b,
    ((mem_openCubeFacet_iff e j b).mp (cubeFacetCenter_mem_openCubeFacet e j b)).1⟩
  exact mapsTo_openCubeFacet_of_center_mem e h1m <| mapsTo_openCubeFacet_of_isPreconnected e
    (isPreconnected_connectedComponent (x := (1 : CompactDiffeomorph m (cubeSet e))))
    (((CompactContDiffMap.continuous_eval hΩc hΩu x₀).comp
      (CompactDiffeomorph.continuous_toCompactContDiffMap hΩc hΩu)).continuousOn)
    (fun ψ _ ↦ mem_iUnion_openCubeFacet_of_cubeDiffeo e h1m ψ j b
      (cubeFacetCenter_mem_openCubeFacet e j b))
    mem_connectedComponent (by simpa [x₀] using cubeFacetCenter_mem_openCubeFacet e j b) hφ
/-- Every `φ ∈ cubeConnectedComponentOfOne m e` (`1 ≤ m`) maps `openCubeFacet e j b` onto
itself. -/
theorem image_openCubeFacet_of_mem_connectedComponentOfOne {m : ℕ∞} {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) (h1m : (1 : ℕ∞) ≤ m) {φ : CompactDiffeomorph m (cubeSet e)}
    (hφ : φ ∈ cubeConnectedComponentOfOne m e) (j : Fin d) (b : Bool) :
    φ.toCompactContDiffMap.extend '' openCubeFacet e j b = openCubeFacet e j b :=
  image_eq_self_of_mapsTo_inv (fun _ hx ↦ ((mem_openCubeFacet_iff e j b).mp hx).1) φ
    (mapsTo_openCubeFacet_of_mem_connectedComponentOfOne e h1m hφ j b)
    (mapsTo_openCubeFacet_of_mem_connectedComponentOfOne e h1m
      ((cubeConnectedComponentOfOne m e).inv_mem hφ) j b)
/-- Every `φ ∈ cubeConnectedComponentOfOne m e` (`1 ≤ m`) maps `cubeFacet e j b` into itself. -/
theorem mapsTo_cubeFacet_of_mem_connectedComponentOfOne {m : ℕ∞} {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) (h1m : (1 : ℕ∞) ≤ m) {φ : CompactDiffeomorph m (cubeSet e)}
    (hφ : φ ∈ cubeConnectedComponentOfOne m e) (j : Fin d) (b : Bool) :
    MapsTo φ.toCompactContDiffMap.extend (cubeFacet e j b) (cubeFacet e j b) := by
  have hc := mapsTo_openCubeFacet_of_mem_connectedComponentOfOne e h1m hφ j b
    (cubeFacetCenter_mem_openCubeFacet e j b)
  rw [φ.toCompactContDiffMap.extend_apply_of_mem
    ((mem_openCubeFacet_iff e j b).mp (cubeFacetCenter_mem_openCubeFacet e j b)).1] at hc
  exact mapsTo_cubeFacet_of_facetCenter_mem e h1m hc
/-- Every `φ ∈ cubeConnectedComponentOfOne m e` (`1 ≤ m`) maps `cubeFacet e j b` onto itself. -/
theorem image_cubeFacet_of_mem_connectedComponentOfOne {m : ℕ∞} {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) (h1m : (1 : ℕ∞) ≤ m) {φ : CompactDiffeomorph m (cubeSet e)}
    (hφ : φ ∈ cubeConnectedComponentOfOne m e) (j : Fin d) (b : Bool) :
    φ.toCompactContDiffMap.extend '' cubeFacet e j b = cubeFacet e j b :=
  image_eq_self_of_mapsTo_inv (fun _ hx ↦ ((mem_cubeFacet_iff e j b).mp hx).1) φ
    (mapsTo_cubeFacet_of_mem_connectedComponentOfOne e h1m hφ j b)
    (mapsTo_cubeFacet_of_mem_connectedComponentOfOne e h1m
      ((cubeConnectedComponentOfOne m e).inv_mem hφ) j b)
/-- Every `φ ∈ cubeConnectedComponentOfOne m e` (`1 ≤ m`) satisfies
`κ φ ∈ cubeStratifiedSubmodule m e`. -/
theorem kappa_mem_cubeStratifiedSubmodule_of_mem_connectedComponentOfOne {m : ℕ∞} {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) (h1m : (1 : ℕ∞) ≤ m) {φ : CompactDiffeomorph m (cubeSet e)}
    (hφ : φ ∈ cubeConnectedComponentOfOne m e) :
    CompactDiffeomorph.kappa φ ∈ cubeStratifiedSubmodule m e :=
  kappa_mem_stratified_of_mapsTo_cubeFacet e fun j b ↦
    mapsTo_cubeFacet_of_mem_connectedComponentOfOne e h1m hφ j b
/-- Preimage `κ⁻¹(V₁)` in `CompactDiffeomorph m (cubeSet e)`. -/
def cubeUnitLipDiffeo (m : ℕ∞) {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    Set (CompactDiffeomorph m (cubeSet e)) := {φ | CompactDiffeomorph.kappa φ ∈ cubeUnitLip m e}
theorem cubeUnitLipDiffeo_def (m : ℕ∞) {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    cubeUnitLipDiffeo m e = {φ | CompactDiffeomorph.kappa φ ∈ cubeUnitLip m e} := by rfl
@[simp, grind =] theorem mem_cubeUnitLipDiffeo_iff {m : ℕ∞} {d : ℕ} {e : E ≃L[ℝ] (Fin d → ℝ)}
    {φ : CompactDiffeomorph m (cubeSet e)} :
    φ ∈ cubeUnitLipDiffeo m e ↔ CompactDiffeomorph.kappa φ ∈ cubeUnitLip m e := Iff.rfl
/-- For `1 ≤ m`, `cubeUnitLipDiffeo m e` is a `1`-neighborhood in `cubeDiffeoTopology m e`. -/
theorem cubeUnitLipDiffeo_mem_nhds_one (m : ℕ∞) {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    (h1m : (1 : ℕ∞) ≤ m) : cubeUnitLipDiffeo m e ∈
      @nhds (CompactDiffeomorph m (cubeSet e)) (cubeDiffeoTopology m e) 1 := by
  have hΩc := isCompact_cubeSet e; have hΩu := uniqueDiffOn_cubeSet e
  let _ := CompactContDiffMap.topology (m := m) (F := E) hΩc hΩu; let _ := cubeDiffeoTopology m e
  set δ := 1 / (2 * (‖e.toContinuousLinearMap‖ + 1)); have hδ_pos : 0 < δ := by positivity
  have hW_open : IsOpen {φ : CompactDiffeomorph m (cubeSet e) |
      CompactContDiffMap.derivNorm 1 (CompactDiffeomorph.kappa φ) < 1 ∧
        CompactContDiffMap.derivNorm 0 (CompactDiffeomorph.kappa φ) < δ} :=
    ((CompactContDiffMap.isOpen_derivNorm_one_lt_one (F := E) hΩc hΩu h1m).1.preimage
      (CompactDiffeomorph.continuous_kappa hΩc hΩu)).inter <| isOpen_Iio.preimage
        ((CompactContDiffMap.continuous_derivNorm hΩc hΩu (by simp)).comp
          (CompactDiffeomorph.continuous_kappa hΩc hΩu))
  refine Filter.mem_of_superset (hW_open.mem_nhds (by simp [hδ_pos])) fun φ ⟨hφ1, hφ0⟩ ↦ ?_
  rw [mem_cubeUnitLipDiffeo_iff, mem_cubeUnitLip_iff]
  refine ⟨kappa_mem_stratified_of_mapsTo_cubeFacet e fun j b ↦ ?_, hφ1⟩
  have hmove : ∀ (x : cubeSet e) (k : Fin d), |e (φ x : E) k - e x.1 k| < 1 / 2 := fun x k ↦ by
    have h1 : |e (CompactDiffeomorph.kappa φ x) k| ≤ ‖e (CompactDiffeomorph.kappa φ x)‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (e (CompactDiffeomorph.kappa φ x)) k
    have h2 : ‖e (CompactDiffeomorph.kappa φ x)‖ ≤
        ‖e.toContinuousLinearMap‖ * CompactContDiffMap.derivNorm 0 (CompactDiffeomorph.kappa φ) :=
      (e.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (CompactContDiffMap.norm_apply_le_derivNorm_zero hΩc hΩu (CompactDiffeomorph.kappa φ) x)
        (norm_nonneg _))
    have h3 := mul_le_mul_of_nonneg_right (by linarith :
      ‖e.toContinuousLinearMap‖ ≤ ‖e.toContinuousLinearMap‖ + 1)
      (CompactContDiffMap.derivNorm_nonneg 0 (CompactDiffeomorph.kappa φ))
    have h4 := mul_lt_mul_of_pos_left hφ0 (by positivity : 0 < ‖e.toContinuousLinearMap‖ + 1)
    have h5 : (‖e.toContinuousLinearMap‖ + 1) * δ = 1 / 2 := by
      simp only [δ]; field_simp [show ‖e.toContinuousLinearMap‖ + 1 ≠ 0 by positivity]
    rw [show e (φ x : E) k - e x.1 k = e (CompactDiffeomorph.kappa φ x) k by
      simp [CompactDiffeomorph.kappa_apply, map_sub]]; linarith
  refine mapsTo_cubeFacet_of_facetCenter_mem e h1m ?_
  have hc_open := cubeFacetCenter_mem_openCubeFacet e j b
  have hc_mem := (mem_openCubeFacet_iff e j b).mp hc_open
  obtain ⟨k, c, hφc_kc⟩ := by
    simpa only [mem_iUnion] using mem_iUnion_openCubeFacet_of_cubeDiffeo e h1m φ j b hc_open
  have hφc_mem := (mem_openCubeFacet_iff e k c).mp hφc_kc
  obtain rfl : k = j := by
    by_contra hne; have hm := hmove ⟨cubeFacetCenter e j b, hc_mem.1⟩ k
    have hlhs : e (cubeFacetCenter e j b) k = 1 / 2 := by
      rw [e_cubeFacetCenter, Function.update_of_ne hne]
    have hrhs : e (φ ⟨cubeFacetCenter e j b, hc_mem.1⟩ : E) k = if c then 1 else 0 :=
      hφc_mem.2.1
    change |e (φ ⟨cubeFacetCenter e j b, hc_mem.1⟩ : E) k - e (cubeFacetCenter e j b) k| <
      1 / 2 at hm
    rw [hlhs, hrhs] at hm; cases c <;> norm_num at hm
  obtain rfl : c = b := by
    have hm := hmove ⟨cubeFacetCenter e k b, hc_mem.1⟩ k
    have hlhs : e (cubeFacetCenter e k b) k = if b then 1 else 0 := hc_mem.2.1
    have hrhs : e (φ ⟨cubeFacetCenter e k b, hc_mem.1⟩ : E) k = if c then 1 else 0 :=
      hφc_mem.2.1
    change |e (φ ⟨cubeFacetCenter e k b, hc_mem.1⟩ : E) k - e (cubeFacetCenter e k b) k| <
      1 / 2 at hm
    rw [hrhs] at hm; have hlt := abs_lt.mp hm; cases b <;> cases c <;>
      first | rfl | (simp only [Bool.false_eq_true, ↓reduceIte] at hlhs hlt; linarith)
  exact hφc_kc
/-- The identity connected component `cubeConnectedComponentOfOne m e` (`1 ≤ m`) is an open
subgroup of `CompactDiffeomorph m (cubeSet e)`. -/
theorem isOpen_cubeConnectedComponentOfOne (m : ℕ∞) {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    (h1m : (1 : ℕ∞) ≤ m) :
    @IsOpen (CompactDiffeomorph m (cubeSet e)) (cubeDiffeoTopology m e)
      (cubeConnectedComponentOfOne m e : Set (CompactDiffeomorph m (cubeSet e))) := by
  let _ := cubeDiffeoTopology m e; have _ := isTopologicalGroup_cubeDiffeo m e
  have hnhds1 : (cubeConnectedComponentOfOne m e : Set (CompactDiffeomorph m (cubeSet e))) ∈
      𝓝 (1 : CompactDiffeomorph m (cubeSet e)) :=
    Filter.mem_of_superset (cubeUnitLipDiffeo_mem_nhds_one m e h1m) fun φ hφ ↦ by
      rw [mem_cubeUnitLipDiffeo_iff] at hφ
      rw [show φ = ofCubeStratifiedDerivNormLtOne e h1m hφ from
        CompactDiffeomorph.kappa_injective (kappa_ofCubeStratifiedDerivNormLtOne e h1m hφ).symm]
      exact ofCubeStratifiedDerivNormLtOne_mem_connectedComponentOfOne e h1m hφ
  rw [isOpen_iff_mem_nhds]; intro φ hφ
  exact Filter.mem_of_superset
    ((continuous_const_mul φ⁻¹).continuousAt.preimage_mem_nhds (by simpa using hnhds1))
    fun ψ hψ ↦ by simpa using (cubeConnectedComponentOfOne m e).mul_mem hφ hψ
end FacetInvariance

/-! ### 3. Global Open-Embedding Chart on `Diff(Ω)_0` and Boundary-Fixing Slice -/

section GlobalCubeChart
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bundled global displacement chart `κ : Diff^{C^m}(Ω)_0 → C^m_str(Ω, E)` (`1 ≤ m`). -/
def cubeGlobalChart (m : ℕ∞) {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (h1m : (1 : ℕ∞) ≤ m)
    (φ : cubeConnectedComponentOfOne m e) : cubeStratifiedSubmodule m e :=
  ⟨CompactDiffeomorph.kappa φ.1,
    kappa_mem_cubeStratifiedSubmodule_of_mem_connectedComponentOfOne e h1m φ.2⟩
theorem cubeGlobalChart_def (m : ℕ∞) {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (h1m : (1 : ℕ∞) ≤ m)
    (φ : cubeConnectedComponentOfOne m e) : cubeGlobalChart m e h1m φ =
      ⟨CompactDiffeomorph.kappa φ.1,
        kappa_mem_cubeStratifiedSubmodule_of_mem_connectedComponentOfOne e h1m φ.2⟩ := by rfl
@[simp, grind =] theorem coe_cubeGlobalChart {m : ℕ∞} {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    (h1m : (1 : ℕ∞) ≤ m) (φ : cubeConnectedComponentOfOne m e) :
    (cubeGlobalChart m e h1m φ : CompactContDiffMap m (cubeSet e) E) =
      CompactDiffeomorph.kappa φ.1 := by rfl
@[simp, grind =] theorem cubeGlobalChart_one (m : ℕ∞) {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    (h1m : (1 : ℕ∞) ≤ m) : cubeGlobalChart m e h1m 1 = 0 :=
  Subtype.ext CompactDiffeomorph.kappa_one
/-- Injectivity of `cubeGlobalChart m e h1m`. -/
theorem cubeGlobalChart_injective (m : ℕ∞) {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    (h1m : (1 : ℕ∞) ≤ m) : Function.Injective (cubeGlobalChart m e h1m) :=
  fun _ _ h ↦ Subtype.ext (CompactDiffeomorph.kappa_injective (congrArg Subtype.val h))
/-- Multiplication law in global chart coordinates on `Diff^{C^m}(Ω)_0`. -/
theorem cubeGlobalChart_mul_extend_apply {m : ℕ∞} {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    (h1m : (1 : ℕ∞) ≤ m) (φ ψ : cubeConnectedComponentOfOne m e) (x : cubeSet e) :
    (cubeGlobalChart m e h1m (φ * ψ) : CompactContDiffMap m (cubeSet e) E) x =
      (cubeGlobalChart m e h1m ψ : CompactContDiffMap m (cubeSet e) E) x +
        (cubeGlobalChart m e h1m φ : CompactContDiffMap m (cubeSet e) E).extend
          (x.1 + (cubeGlobalChart m e h1m ψ : CompactContDiffMap m (cubeSet e) E) x) := by
  change CompactDiffeomorph.kappa (φ.1 * ψ.1) x = _; rw [CompactDiffeomorph.kappa_mul_formula]
  have hψ : x.1 + (cubeGlobalChart m e h1m ψ : CompactContDiffMap m (cubeSet e) E) x =
      (ψ.1 x : E) := by rw [coe_cubeGlobalChart, CompactDiffeomorph.kappa_apply]; abel
  rw [hψ, coe_cubeGlobalChart, CompactContDiffMap.extend_coe]; rfl
/-- Smooth global displacement chart `κ : Diff(Ω)_0 → C^∞_str(Ω, E)`. -/
abbrev cubeSmoothGlobalChart {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    cubeConnectedComponent e → cubeStratifiedSmooth e := cubeGlobalChart ⊤ e le_top

/-- The image `κ(Diff^{C^m}(Ω)_0)` is open in `cubeStratifiedSubmodule m e` for `1 ≤ m`. -/
theorem isOpen_image_kappa_connectedComponentOfOne {m : ℕ∞} {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    (h1m : (1 : ℕ∞) ≤ m) :
    let _ : TopologicalSpace (CompactContDiffMap m (cubeSet e) E) :=
      CompactContDiffMap.topology (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e)
    IsOpen ((Subtype.val : cubeStratifiedSubmodule m e → CompactContDiffMap m (cubeSet e) E) ⁻¹'
      (CompactDiffeomorph.kappa ''
        (cubeConnectedComponentOfOne m e : Set (CompactDiffeomorph m (cubeSet e))))) := by
  have hΩc := isCompact_cubeSet e; have hΩu := uniqueDiffOn_cubeSet e
  let _ : TopologicalSpace (CompactContDiffMap m (cubeSet e) E) :=
    CompactContDiffMap.topology hΩc hΩu
  have _ := CompactContDiffMap.isTopologicalAddGroup (m := m) (F := E) hΩc hΩu
  have hm_ne : ((m : ℕ∞ω)) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by simp) (mod_cast h1m : (1 : ℕ∞ω) ≤ m))
  rw [isOpen_iff_mem_nhds]; rintro ⟨f₀, hf₀_str⟩ ⟨φ₀, hφ₀, hf₀_eq⟩
  have hf₀_eq' : CompactDiffeomorph.kappa φ₀ = f₀ := hf₀_eq
  set C := CompactContDiffMap.derivNorm 1 φ₀⁻¹.toCompactContDiffMap
  have hC0 : 0 ≤ C := CompactContDiffMap.derivNorm_nonneg 1 φ₀⁻¹.toCompactContDiffMap
  set r := 1 / (C + 1); have hr_pos : 0 < r := by positivity
  have hU_open : IsOpen {f : cubeStratifiedSubmodule m e |
      CompactContDiffMap.derivNorm 1 (f.1 - f₀) < r} :=
    isOpen_Iio.preimage <| (CompactContDiffMap.continuous_derivNorm hΩc hΩu (by simpa using h1m :
      ((1 : ℕ) : ℕ∞) ≤ m)).comp (continuous_subtype_val.sub continuous_const)
  refine Filter.mem_of_superset (hU_open.mem_nhds (by simp [hr_pos])) fun ⟨f, hf_str⟩ hf_U ↦ ?_
  change f ∈ CompactDiffeomorph.kappa '' _
  have hmaps_inv : MapsTo φ₀⁻¹.toCompactContDiffMap.extend (cubeSet e) (cubeSet e) :=
    fun x hx ↦ by rw [φ₀⁻¹.toCompactContDiffMap.extend_apply_of_mem hx]; exact (φ₀⁻¹ ⟨x, hx⟩).2
  let gFun : E → E := (f - f₀).extend ∘ φ₀⁻¹.toCompactContDiffMap.extend
  let g : CompactContDiffMap m (cubeSet e) E := CompactContDiffMap.ofContDiffOn gFun
    ((f - f₀).contDiffOn_extend.comp φ₀⁻¹.contDiffOn_extend_toFun hmaps_inv)
  have hg_apply : ∀ x : cubeSet e, g x = (f - f₀) (φ₀⁻¹ x) := fun x ↦ by
    change (f - f₀).extend (φ₀⁻¹.toCompactContDiffMap.extend x.1) = _
    rw [φ₀⁻¹.toCompactContDiffMap.extend_coe, CompactDiffeomorph.toCompactContDiffMap_apply,
      (f - f₀).extend_coe]
  have hg_str : g ∈ cubeStratifiedSubmodule m e := by
    rw [mem_cubeStratifiedSubmodule_iff]; intro x j hj; rw [hg_apply x]
    have hdiff := (mem_cubeStratifiedSubmodule_iff).mp
      ((cubeStratifiedSubmodule m e).sub_mem hf_str hf₀_str) (φ₀⁻¹ x) j
    obtain ⟨b, hb⟩ : ∃ b : Bool, e x.1 j = if b then 1 else 0 :=
      hj.elim (fun h ↦ ⟨false, by simp [h]⟩) (fun h ↦ ⟨true, by simp [h]⟩)
    have hy := mapsTo_cubeFacet_of_mem_connectedComponentOfOne e h1m
      ((cubeConnectedComponentOfOne m e).inv_mem hφ₀) j b
      ((mem_cubeFacet_iff e j b).mpr ⟨x.2, hb⟩)
    rw [φ₀⁻¹.toCompactContDiffMap.extend_coe, CompactDiffeomorph.toCompactContDiffMap_apply,
      mem_cubeFacet_iff] at hy
    exact hdiff (by
      cases b <;> [exact Or.inl (by simpa using hy.2); exact Or.inr (by simpa using hy.2)])
  have hg_norm : CompactContDiffMap.derivNorm 1 g < 1 := by
    have hle : CompactContDiffMap.derivNorm 1 g ≤ CompactContDiffMap.derivNorm 1 (f - f₀) * C :=
      CompactContDiffMap.derivNorm_le_of_forall_le g
        (mul_nonneg (CompactContDiffMap.derivNorm_nonneg 1 _) hC0) fun x hx ↦ by
      rw [norm_iteratedFDerivWithin_one g.extend (hΩu x hx),
        CompactContDiffMap.fderivWithin_extend_eq_of_eqOn (g := gFun) g (fun _ ↦ rfl) hx]
      have h1 :=
        ((f - f₀).contDiffOn_extend.differentiableOn hm_ne _ (hmaps_inv hx)).hasFDerivWithinAt
      have h2 := (φ₀⁻¹.contDiffOn_extend_toFun.differentiableOn hm_ne x hx).hasFDerivWithinAt
      rw [(h1.comp x h2 hmaps_inv).fderivWithin (hΩu x hx)]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
        (CompactContDiffMap.norm_fderivWithin_le_derivNorm_one hΩc hΩu h1m (f - f₀)
          (hmaps_inv hx))
        (CompactContDiffMap.norm_fderivWithin_le_derivNorm_one hΩc hΩu h1m
          φ₀⁻¹.toCompactContDiffMap hx) (norm_nonneg _) (CompactContDiffMap.derivNorm_nonneg 1 _))
    have h1 := mul_le_mul_of_nonneg_left (by linarith : C ≤ C + 1)
      (CompactContDiffMap.derivNorm_nonneg 1 (f - f₀))
    have h2 : CompactContDiffMap.derivNorm 1 (f - f₀) * (C + 1) < r * (C + 1) :=
      mul_lt_mul_of_pos_right hf_U (by linarith)
    have h3 : r * (C + 1) = 1 := by simp only [r]; field_simp [show C + 1 ≠ 0 by linarith]
    linarith
  have hg_mem : g ∈ cubeUnitLip m e := (mem_cubeUnitLip_iff).mpr ⟨hg_str, hg_norm⟩
  let ψ := ofCubeStratifiedDerivNormLtOne e h1m hg_mem
  refine ⟨ψ * φ₀, (cubeConnectedComponentOfOne m e).mul_mem
    (ofCubeStratifiedDerivNormLtOne_mem_connectedComponentOfOne e h1m hg_mem) hφ₀, ?_⟩
  ext x; rw [CompactDiffeomorph.kappa_mul_formula, hf₀_eq',
    show CompactDiffeomorph.kappa ψ = g from kappa_ofCubeStratifiedDerivNormLtOne e h1m hg_mem,
    hg_apply]; simp
/-- `Set.range (cubeGlobalChart m e h1m)` is open in `cubeStratifiedSubmodule m e` for `1 ≤ m`. -/
theorem isOpen_range_cubeGlobalChart {m : ℕ∞} {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    (h1m : (1 : ℕ∞) ≤ m) :
    let _ : TopologicalSpace (CompactContDiffMap m (cubeSet e) E) :=
      CompactContDiffMap.topology (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e)
    IsOpen (Set.range (cubeGlobalChart m e h1m)) := by
  let _ := CompactContDiffMap.topology (m := m) (F := E) (isCompact_cubeSet e)
    (uniqueDiffOn_cubeSet e)
  rw [show Set.range (cubeGlobalChart m e h1m) =
      (Subtype.val : cubeStratifiedSubmodule m e → CompactContDiffMap m (cubeSet e) E) ⁻¹'
        (CompactDiffeomorph.kappa '' (cubeConnectedComponentOfOne m e :
          Set (CompactDiffeomorph m (cubeSet e)))) by ext ⟨f, hf⟩; simp [Subtype.ext_iff]]
  exact isOpen_image_kappa_connectedComponentOfOne e h1m
/-- `cubeGlobalChart m e h1m` is an open embedding into `cubeStratifiedSubmodule m e` (`1 ≤ m`).
-/
theorem isOpenEmbedding_cubeGlobalChart {m : ℕ∞} {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    (h1m : (1 : ℕ∞) ≤ m) :
    let _ : TopologicalSpace (CompactContDiffMap m (cubeSet e) E) :=
      CompactContDiffMap.topology (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e)
    let _ : TopologicalSpace (CompactDiffeomorph m (cubeSet e)) := cubeDiffeoTopology m e
    Topology.IsOpenEmbedding (cubeGlobalChart m e h1m) := by
  have hΩc := isCompact_cubeSet e; have hΩu := uniqueDiffOn_cubeSet e
  let _ := CompactContDiffMap.topology (m := m) (F := E) hΩc hΩu; let _ := cubeDiffeoTopology m e
  rw [Topology.isOpenEmbedding_iff]
  refine ⟨((CompactDiffeomorph.isEmbedding_kappa hΩc hΩu).comp
      Topology.IsEmbedding.subtypeVal).codRestrict _
    (fun φ ↦ kappa_mem_cubeStratifiedSubmodule_of_mem_connectedComponentOfOne e h1m φ.2),
    isOpen_range_cubeGlobalChart e h1m⟩
/-- Smooth open-embedding chart on `unitCubePi d`. -/
theorem isOpenEmbedding_cubeSmoothGlobalChart_pi (d : ℕ) :
    let e := ContinuousLinearEquiv.refl ℝ (Fin d → ℝ)
    let _ : TopologicalSpace (CompactSmoothMap (unitCubePi d) (Fin d → ℝ)) :=
      CompactContDiffMap.topology (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e)
    let _ : TopologicalSpace (CompactSmoothDiffeomorph (unitCubePi d)) := cubeDiffeoTopology ⊤ e
    Topology.IsOpenEmbedding (cubeSmoothGlobalChart e) :=
  isOpenEmbedding_cubeGlobalChart (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ)) le_top
/-- Smooth open-embedding chart on `unitCubeEuclid d`. -/
theorem isOpenEmbedding_cubeSmoothGlobalChart_euclid (d : ℕ) :
    let e := EuclideanSpace.equiv (Fin d) ℝ
    let _ : TopologicalSpace (CompactSmoothMap (unitCubeEuclid d) (EuclideanSpace ℝ (Fin d))) :=
      CompactContDiffMap.topology (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e)
    let _ : TopologicalSpace (CompactSmoothDiffeomorph (unitCubeEuclid d)) :=
      cubeDiffeoTopology ⊤ e
    Topology.IsOpenEmbedding (cubeSmoothGlobalChart e) :=
  isOpenEmbedding_cubeGlobalChart (EuclideanSpace.equiv (Fin d) ℝ) le_top
/-- Submanifold slice identity in `CompactContDiffMap m (cubeSet e) E`:
`κ(Diff_∂(Ω) ∩ Diff(Ω)_0) = κ(Diff(Ω)_0) ∩ C^m_∂(Ω, E)`. -/
theorem image_kappa_boundaryFixing_inter_connectedComponentOfOne {m : ℕ∞} {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) : CompactDiffeomorph.kappa ''
        ((CompactDiffeomorph.boundaryFixingSubgroup m (cubeSet e) :
            Set (CompactDiffeomorph m (cubeSet e))) ∩
          (cubeConnectedComponentOfOne m e : Set (CompactDiffeomorph m (cubeSet e)))) =
      (CompactDiffeomorph.kappa ''
          (cubeConnectedComponentOfOne m e : Set (CompactDiffeomorph m (cubeSet e)))) ∩
        (CompactContDiffMap.boundaryVanishingSubmodule m (cubeSet e) E :
          Set (CompactContDiffMap m (cubeSet e) E)) := by
  ext f; simp only [mem_image, mem_inter_iff, SetLike.mem_coe]
  exact ⟨fun ⟨φ, ⟨hb, hc⟩, h⟩ ↦ ⟨⟨φ, hc, h⟩,
      h ▸ CompactDiffeomorph.kappa_mem_boundaryVanishing_iff.mpr hb⟩,
    fun ⟨⟨φ, hc, h⟩, hbv⟩ ↦
      ⟨φ, ⟨CompactDiffeomorph.kappa_mem_boundaryVanishing_iff.mp (h.symm ▸ hbv), hc⟩, h⟩⟩
/-- Submanifold slice identity in chart coordinates `cubeStratifiedSubmodule m e`. -/
theorem image_cubeGlobalChart_boundaryFixing {m : ℕ∞} {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    (h1m : (1 : ℕ∞) ≤ m) :
    cubeGlobalChart m e h1m '' {φ : cubeConnectedComponentOfOne m e |
          φ.1 ∈ CompactDiffeomorph.boundaryFixingSubgroup m (cubeSet e)} =
      Set.range (cubeGlobalChart m e h1m) ∩ {f : cubeStratifiedSubmodule m e |
          f.1 ∈ CompactContDiffMap.boundaryVanishingSubmodule m (cubeSet e) E} := by
  ext ⟨f, hf⟩; simp only [mem_image, mem_ofPred_eq, Subtype.exists, mem_inter_iff, mem_range]
  refine ⟨fun ⟨φ, hφ_conn, hφ_bdry, hφ_eq⟩ ↦ ⟨⟨φ, hφ_conn, hφ_eq⟩, ?_⟩,
    fun ⟨⟨φ, hφ_conn, hφ_eq⟩, hbv⟩ ↦ ⟨φ, hφ_conn, ?_, hφ_eq⟩⟩
  · have hk := CompactDiffeomorph.kappa_mem_boundaryVanishing_iff.mpr hφ_bdry
    rwa [← coe_cubeGlobalChart (e := e) h1m ⟨φ, hφ_conn⟩, hφ_eq] at hk
  · have hk : CompactDiffeomorph.kappa φ = f := by
      simpa [coe_cubeGlobalChart] using congrArg Subtype.val hφ_eq
    exact CompactDiffeomorph.kappa_mem_boundaryVanishing_iff.mp (hk.symm ▸ hbv)
/-- `boundaryFixingSubgroup m (cubeSet e)` is closed in `cubeDiffeoTopology m e`. -/
theorem isClosed_boundaryFixingSubgroup_cube (m : ℕ∞) {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    @IsClosed (CompactDiffeomorph m (cubeSet e)) (cubeDiffeoTopology m e)
      (CompactDiffeomorph.boundaryFixingSubgroup m (cubeSet e) :
        Set (CompactDiffeomorph m (cubeSet e))) := by
  have hΩc := isCompact_cubeSet e; have hΩu := uniqueDiffOn_cubeSet e
  let _ := CompactContDiffMap.topology (m := m) (F := E) hΩc hΩu; let _ := cubeDiffeoTopology m e
  rw [show (CompactDiffeomorph.boundaryFixingSubgroup m (cubeSet e) :
      Set (CompactDiffeomorph m (cubeSet e))) = CompactDiffeomorph.kappa ⁻¹'
        (CompactContDiffMap.boundaryVanishingSubmodule m (cubeSet e) E :
          Set (CompactContDiffMap m (cubeSet e) E)) by
    ext φ; exact CompactDiffeomorph.kappa_mem_boundaryVanishing_iff.symm]
  exact (CompactContDiffMap.isClosed_boundaryVanishingSubmodule hΩc hΩu).preimage
    (CompactDiffeomorph.continuous_kappa hΩc hΩu)
end GlobalCubeChart
end Papers.arxiv_2207_11141
