module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriele Bianchi, Richard J. Gardner, Paolo
   Gronchi, "Full rotational symmetry from reflections or rotational symmetries in finitely many
   subspaces", arXiv:2202.04004, https://arxiv.org/abs/2202.04004, DOI:
   https://doi.org/10.1512/iumj.2022.71.9818. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.OrthogonalGroup
public import PaperLib.Geometry.Sphere.LinearIsometry
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Preliminaries: Stabilizers, Orbits, and Reflection Identities (`arXiv:2202.04004`)

Core orthogonal and special orthogonal stabilizer definitions, orbit characterizations, subspace
partition predicates, and reflection-complement identities for Gabriele Bianchi, Richard J.
Gardner, and Paolo Gronchi, *Full rotational symmetry from reflections or rotational symmetries in
finitely many subspaces* (`arXiv:2202.04004`).

## Main declarations

- **Orthogonal and special orthogonal stabilizers**: `specialOrthogonalGroup`,
  `orthogonalStabilizer`, `specialOrthogonalStabilizer`, `extendOnOrthogonal`,
  `orbit_orthogonalStabilizer`, and `forall_sphere_inter_add_subset_iff_isGroupInvariantSet`.
- **Orthogonal partition predicate**: `HasOrthogonalPartition`.
- **Reflection complement identities**: `reflection_orthogonal_eq_neg_mul`,
  `reflection_orthogonal_eq_mul_neg`, and `reflection_orthogonal_mul_reflection_orthogonal`.

## Source correspondence

- Section 2 (`Reflections9.tex`, lines 130–150): `specialOrthogonalGroup`, `orthogonalStabilizer`,
  `specialOrthogonalStabilizer`, `HasOrthogonalPartition`.
- Section 3 (`Reflections9.tex`, lines 221–227, 283–286): `\eqref{reflection_wrt_perp}`
  (`reflection_orthogonal_eq_neg_mul`, `reflection_orthogonal_eq_mul_neg`) and `\eqref{oct15eq}`
  (`reflection_orthogonal_mul_reflection_orthogonal`).
-/

public section

namespace Papers.arxiv_2202_04004

open scoped Pointwise RealInnerProductSpace
open Convex Metric Module Submodule

/-! ### Orthogonal and special orthogonal stabilizers -/

section StabilizerDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (E) in
/-- The special orthogonal group `SO(E)` of linear isometry equivalences of determinant `1`. -/
def specialOrthogonalGroup : Subgroup (E ≃ₗᵢ[ℝ] E) where
  carrier := {g | LinearMap.det g.toLinearMap = 1}
  one_mem' := by
    change LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) = 1
    exact LinearMap.det_id
  mul_mem' {a b} ha hb := by
    change LinearMap.det (a.toLinearMap ∘ₗ b.toLinearMap) = 1
    rw [LinearMap.det_comp, ha, hb, mul_one]
  inv_mem' {a} ha := by
    have hmul :
        LinearMap.det (a⁻¹ : E ≃ₗᵢ[ℝ] E).toLinearMap * LinearMap.det a.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      change LinearMap.det (a⁻¹ * a : E ≃ₗᵢ[ℝ] E).toLinearMap = 1
      rw [inv_mul_cancel]
      exact LinearMap.det_id
    rwa [ha, mul_one] at hmul

/-- Characterization of membership in `specialOrthogonalGroup`. -/
@[simp, grind =]
theorem mem_specialOrthogonalGroup_iff {g : E ≃ₗᵢ[ℝ] E} :
    g ∈ specialOrthogonalGroup E ↔ LinearMap.det g.toLinearMap = 1 := by
  rfl

/-- The pointwise stabilizer `O(E)_H` of a subspace `H` in `E ≃ₗᵢ[ℝ] E`. -/
def orthogonalStabilizer (H : Submodule ℝ E) : Subgroup (E ≃ₗᵢ[ℝ] E) where
  carrier := {g | ∀ x ∈ H, g x = x}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb x hx := by
    change a (b x) = x
    rw [hb x hx, ha x hx]
  inv_mem' {a} ha x hx := by
    change a.symm x = x
    exact a.symm_apply_eq.mpr (ha x hx).symm

/-- Characterization of membership in `orthogonalStabilizer`. -/
@[simp, grind =]
theorem mem_orthogonalStabilizer_iff {H : Submodule ℝ E} {g : E ≃ₗᵢ[ℝ] E} :
    g ∈ orthogonalStabilizer H ↔ ∀ x ∈ H, g x = x := by
  rfl

/-- The pointwise stabilizer `orthogonalStabilizer H` is closed in `E ≃ₗᵢ[ℝ] E`. -/
theorem isClosedOrthogonalSubgroup_orthogonalStabilizer (H : Submodule ℝ E) :
    IsClosedOrthogonalSubgroup (orthogonalStabilizer H) := by
  rw [isClosedOrthogonalSubgroup_iff]
  have heq : (orthogonalStabilizer H : Set (E ≃ₗᵢ[ℝ] E)) =
      ⋂ x : H, {g : E ≃ₗᵢ[ℝ] E | g (x : E) = x} := by
    ext g
    simp
  rw [heq]
  refine isClosed_iInter fun x ↦ isClosed_eq ?_ continuous_const
  exact continuous_linearIsometryEquiv_apply_prod.comp (continuous_id.prodMk continuous_const)

/-- Conjugating `orthogonalStabilizer K` by a linear isometry `r` yields `orthogonalStabilizer` of
the image subspace `K.map r.toLinearMap`. -/
theorem mem_orthogonalStabilizer_map_iff {K : Submodule ℝ E} (r g : E ≃ₗᵢ[ℝ] E) :
    r * g * r⁻¹ ∈ orthogonalStabilizer (K.map r.toLinearMap) ↔ g ∈ orthogonalStabilizer K := by
  simp only [mem_orthogonalStabilizer_iff, Submodule.mem_map]
  constructor
  · intro h x hx
    have h1 := h (r x) ⟨x, hx, rfl⟩
    change r (g (r.symm (r x))) = r x at h1
    rw [r.symm_apply_apply] at h1
    exact r.injective h1
  · rintro h _ ⟨x, hx, rfl⟩
    change r (g (r.symm (r x))) = r x
    rw [r.symm_apply_apply, h x hx]

/-- A subgroup element in `orthogonalStabilizer H` maps `Hᗮ` into itself. -/
theorem orthogonalStabilizer.map_orthogonal_mem {H : Submodule ℝ E} {g : E ≃ₗᵢ[ℝ] E}
    (hg : g ∈ orthogonalStabilizer H) {x : E} (hx : x ∈ Hᗮ) : g x ∈ Hᗮ := by
  intro y hy
  have hgy : g y = y := mem_orthogonalStabilizer_iff.mp hg y hy
  rw [← hgy, g.inner_map_map]
  exact hx y hy

/-- The special orthogonal pointwise stabilizer `SO(E)_H`. -/
def specialOrthogonalStabilizer (H : Submodule ℝ E) : Subgroup (E ≃ₗᵢ[ℝ] E) :=
  specialOrthogonalGroup E ⊓ orthogonalStabilizer H

/-- Definitional unfolding of `specialOrthogonalStabilizer`. -/
theorem specialOrthogonalStabilizer_def (H : Submodule ℝ E) :
    specialOrthogonalStabilizer H = specialOrthogonalGroup E ⊓ orthogonalStabilizer H := by
  rfl

/-- Characterization of membership in `specialOrthogonalStabilizer`. -/
@[simp, grind =]
theorem mem_specialOrthogonalStabilizer_iff {H : Submodule ℝ E} {g : E ≃ₗᵢ[ℝ] E} :
    g ∈ specialOrthogonalStabilizer H ↔
      LinearMap.det g.toLinearMap = 1 ∧ ∀ x ∈ H, g x = x := by
  rfl

/-- `specialOrthogonalStabilizer H` is contained in `orthogonalStabilizer H`. -/
theorem specialOrthogonalStabilizer_le_orthogonalStabilizer (H : Submodule ℝ E) :
    specialOrthogonalStabilizer H ≤ orthogonalStabilizer H :=
  inf_le_right

/-- The special orthogonal group is closed in `E ≃ₗᵢ[ℝ] E`. -/
theorem isClosedOrthogonalSubgroup_specialOrthogonalGroup :
    IsClosedOrthogonalSubgroup (specialOrthogonalGroup E) := by
  rw [isClosedOrthogonalSubgroup_iff]
  have hcont : Continuous (fun g : E ≃ₗᵢ[ℝ] E ↦ (g : E →L[ℝ] E).det) :=
    ContinuousLinearMap.continuous_det.comp (continuous_iff_le_induced.mpr le_rfl)
  change IsClosed ((fun g : E ≃ₗᵢ[ℝ] E ↦ (g : E →L[ℝ] E).det) ⁻¹' {1})
  exact isClosed_singleton.preimage hcont

/-- `specialOrthogonalStabilizer H` is closed in `E ≃ₗᵢ[ℝ] E`. -/
theorem isClosedOrthogonalSubgroup_specialOrthogonalStabilizer (H : Submodule ℝ E) :
    IsClosedOrthogonalSubgroup (specialOrthogonalStabilizer H) := by
  rw [isClosedOrthogonalSubgroup_iff, specialOrthogonalStabilizer_def, Subgroup.coe_inf]
  exact isClosedOrthogonalSubgroup_specialOrthogonalGroup.inter
    (isClosedOrthogonalSubgroup_orthogonalStabilizer H)

/-- Reflection across a subspace `H` belongs to `orthogonalStabilizer H`. -/
theorem reflection_mem_orthogonalStabilizer (H : Submodule ℝ E) [H.HasOrthogonalProjection] :
    H.reflection ∈ orthogonalStabilizer H :=
  fun _ hx ↦ Submodule.reflection_mem_subspace_eq_self hx

/-- Extend a linear isometry equivalence `ψ` of `Hᗮ` to all of `E` by acting as the identity on
`H`. -/
noncomputable def extendOnOrthogonal (H : Submodule ℝ E) [H.HasOrthogonalProjection]
    [Hᗮ.HasOrthogonalProjection] (ψ : Hᗮ ≃ₗᵢ[ℝ] Hᗮ) : E ≃ₗᵢ[ℝ] E where
  toFun x := H.starProjection x + (ψ (Hᗮ.orthogonalProjectionOnto x) : E)
  invFun x := H.starProjection x + (ψ.symm (Hᗮ.orthogonalProjectionOnto x) : E)
  map_add' x y := by
    simp only [map_add, Submodule.coe_add]
    abel
  map_smul' r x := by
    simp only [map_smul, RingHom.id_apply, Submodule.coe_smul]
    module
  left_inv x := by
    dsimp only
    have hmem : H.starProjection x ∈ H := H.starProjection_apply_mem x
    have hmem_orth : (ψ (Hᗮ.orthogonalProjectionOnto x) : E) ∈ Hᗮ := Submodule.coe_mem _
    have hp1 : H.starProjection (H.starProjection x + (ψ (Hᗮ.orthogonalProjectionOnto x) : E)) =
        H.starProjection x :=
      H.eq_starProjection_of_mem_orthogonal' hmem hmem_orth rfl
    have hp2 : Hᗮ.orthogonalProjectionOnto
        (H.starProjection x + (ψ (Hᗮ.orthogonalProjectionOnto x) : E)) =
        ψ (Hᗮ.orthogonalProjectionOnto x) := by
      apply Subtype.ext
      rw [← Hᗮ.starProjection_apply]
      refine Hᗮ.eq_starProjection_of_mem_orthogonal' hmem_orth ?_ (add_comm _ _)
      rwa [H.orthogonal_orthogonal]
    rw [hp1, hp2, ψ.symm_apply_apply, ← Hᗮ.starProjection_apply,
      H.starProjection_add_starProjection_orthogonal]
  right_inv x := by
    dsimp only
    have hmem : H.starProjection x ∈ H := H.starProjection_apply_mem x
    have hmem_orth : (ψ.symm (Hᗮ.orthogonalProjectionOnto x) : E) ∈ Hᗮ := Submodule.coe_mem _
    have hp1 :
        H.starProjection (H.starProjection x + (ψ.symm (Hᗮ.orthogonalProjectionOnto x) : E)) =
          H.starProjection x :=
      H.eq_starProjection_of_mem_orthogonal' hmem hmem_orth rfl
    have hp2 : Hᗮ.orthogonalProjectionOnto
        (H.starProjection x + (ψ.symm (Hᗮ.orthogonalProjectionOnto x) : E)) =
        ψ.symm (Hᗮ.orthogonalProjectionOnto x) := by
      apply Subtype.ext
      rw [← Hᗮ.starProjection_apply]
      refine Hᗮ.eq_starProjection_of_mem_orthogonal' hmem_orth ?_ (add_comm _ _)
      rwa [H.orthogonal_orthogonal]
    rw [hp1, hp2, ψ.apply_symm_apply, ← Hᗮ.starProjection_apply,
      H.starProjection_add_starProjection_orthogonal]
  norm_map' x := by
    change ‖H.starProjection x + (ψ (Hᗮ.orthogonalProjectionOnto x) : E)‖ = ‖x‖
    have h1 : ⟪H.starProjection x, (ψ (Hᗮ.orthogonalProjectionOnto x) : E)⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (H.starProjection_apply_mem x) (Submodule.coe_mem _)
    have h2 : ⟪H.starProjection x, (Hᗮ.orthogonalProjectionOnto x : E)⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (H.starProjection_apply_mem x) (Submodule.coe_mem _)
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h1]
    have hnorm :
        ‖(ψ (Hᗮ.orthogonalProjectionOnto x) : E)‖ = ‖(Hᗮ.orthogonalProjectionOnto x : E)‖ :=
      ψ.norm_map _
    rw [hnorm, ← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h2,
      ← Hᗮ.starProjection_apply, H.starProjection_add_starProjection_orthogonal]

/-- Evaluation formula for `extendOnOrthogonal`. -/
theorem extendOnOrthogonal_apply (H : Submodule ℝ E) [H.HasOrthogonalProjection]
    [Hᗮ.HasOrthogonalProjection] (ψ : Hᗮ ≃ₗᵢ[ℝ] Hᗮ) (x : E) :
    extendOnOrthogonal H ψ x = H.starProjection x + (ψ (Hᗮ.orthogonalProjectionOnto x) : E) := by
  rfl

/-- `extendOnOrthogonal H ψ` fixes `H` pointwise. -/
theorem extendOnOrthogonal_mem_orthogonalStabilizer (H : Submodule ℝ E)
    [H.HasOrthogonalProjection] [Hᗮ.HasOrthogonalProjection] (ψ : Hᗮ ≃ₗᵢ[ℝ] Hᗮ) :
    extendOnOrthogonal H ψ ∈ orthogonalStabilizer H := by
  intro x hx
  have hx0 : Hᗮ.orthogonalProjectionOnto x = 0 := by
    apply Subtype.ext
    rw [← Hᗮ.starProjection_apply, Submodule.coe_zero, Submodule.starProjection_apply_eq_zero_iff]
    rwa [H.orthogonal_orthogonal]
  simp [extendOnOrthogonal_apply, H.starProjection_eq_self_iff.mpr hx, hx0]

/-- Action of `extendOnOrthogonal H ψ` on vectors of `Hᗮ`. -/
@[simp, grind =]
theorem extendOnOrthogonal_coe_orthogonal (H : Submodule ℝ E) [H.HasOrthogonalProjection]
    [Hᗮ.HasOrthogonalProjection] (ψ : Hᗮ ≃ₗᵢ[ℝ] Hᗮ) (y : Hᗮ) :
    extendOnOrthogonal H ψ (y : E) = (ψ y : E) := by
  have hy0 : H.starProjection (y : E) = 0 := by
    rw [H.starProjection_apply_eq_zero_iff]
    exact y.2
  have hy1 : Hᗮ.orthogonalProjectionOnto (y : E) = y := by
    apply Subtype.ext
    rw [← Hᗮ.starProjection_apply, Hᗮ.starProjection_eq_self_iff.mpr y.2]
  simp [extendOnOrthogonal_apply, hy0, hy1]

end StabilizerDefs

section StabilizerFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every linear isometry equivalence of a finite-dimensional real inner product space has
determinant squared equal to `1`. -/
theorem det_linearIsometryEquiv_sq_eq_one (g : E ≃ₗᵢ[ℝ] E) :
    LinearMap.det g.toLinearMap ^ 2 = 1 := by
  let b := stdOrthonormalBasis ℝ E
  have hmem := g.toMatrix_mem_unitaryGroup b b
  have hunit := Matrix.det_of_mem_unitary hmem
  have hdet : LinearMap.det g.toLinearMap =
      (LinearMap.toMatrix b.toBasis b.toBasis g.toLinearMap).det :=
    (LinearMap.det_toMatrix b.toBasis g.toLinearMap).symm
  have hstar : star (LinearMap.toMatrix b.toBasis b.toBasis g.toLinearMap).det =
      (LinearMap.toMatrix b.toBasis b.toBasis g.toLinearMap).det := rfl
  have hsq : (LinearMap.toMatrix b.toBasis b.toBasis g.toLinearMap).det ^ 2 = 1 := by
    have h2 := hunit.2
    change star (LinearMap.toMatrix b.toBasis b.toBasis g.toLinearMap).det *
        (LinearMap.toMatrix b.toBasis b.toBasis g.toLinearMap).det = 1 at h2
    rw [hstar, ← sq] at h2
    exact h2
  rwa [← hdet] at hsq

/-- Every linear isometry equivalence of a finite-dimensional real inner product space has
determinant `1` or `-1`. -/
theorem det_linearIsometryEquiv_eq_one_or_neg_one (g : E ≃ₗᵢ[ℝ] E) :
    LinearMap.det g.toLinearMap = 1 ∨ LinearMap.det g.toLinearMap = -1 :=
  sq_eq_one_iff.mp (det_linearIsometryEquiv_sq_eq_one g)

/-- The determinant of `extendOnOrthogonal H ψ` equals the determinant of `ψ`. -/
theorem det_extendOnOrthogonal (H : Submodule ℝ E) (ψ : Hᗮ ≃ₗᵢ[ℝ] Hᗮ) :
    LinearMap.det (extendOnOrthogonal H ψ).toLinearMap = LinearMap.det ψ.toLinearMap := by
  let e := H.prodEquivOfIsCompl Hᗮ H.isCompl_orthogonal
  have hconj : e.symm.toLinearMap ∘ₗ (extendOnOrthogonal H ψ).toLinearMap ∘ₗ e.toLinearMap =
      LinearMap.prodMap (LinearMap.id : H →ₗ[ℝ] H) ψ.toLinearMap := by
    refine LinearMap.ext fun p ↦ ?_
    rcases p with ⟨h, k⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.prodMap_apply,
      LinearMap.id_apply]
    apply e.injective
    rw [e.apply_symm_apply]
    change (extendOnOrthogonal H ψ) ((h : E) + (k : E)) = (h : E) + (ψ k : E)
    rw [map_add, extendOnOrthogonal_mem_orthogonalStabilizer H ψ h h.2,
      extendOnOrthogonal_coe_orthogonal]
  rw [← LinearMap.det_conj (extendOnOrthogonal H ψ).toLinearMap e.symm]
  change LinearMap.det (e.symm.toLinearMap ∘ₗ (extendOnOrthogonal H ψ).toLinearMap ∘ₗ
    e.toLinearMap) = _
  rw [hconj, LinearMap.det_prodMap, LinearMap.det_id, one_mul]

/-- For `u, v ∈ Hᗮ` of equal norm, there exists `g ∈ orthogonalStabilizer H` sending `u` to `v`. -/
theorem exists_orthogonalStabilizer_apply_eq {H : Submodule ℝ E} {u v : E}
    (hu : u ∈ Hᗮ) (hv : v ∈ Hᗮ) (hnorm : ‖u‖ = ‖v‖) :
    ∃ g ∈ orthogonalStabilizer H, g u = v := by
  have hu_sp : (⟨u, hu⟩ : Hᗮ) ∈ sphere (0 : Hᗮ) ‖u‖ := mem_sphere_zero_iff_norm.mpr rfl
  have hv_sp : (⟨v, hv⟩ : Hᗮ) ∈ sphere (0 : Hᗮ) ‖u‖ := mem_sphere_zero_iff_norm.mpr hnorm.symm
  obtain ⟨ψ, hψ⟩ :=
    LinearIsometryEquiv.exists_linearIsometryEquiv_sphere_apply_eq (𝕜 := ℝ) hu_sp hv_sp
  refine ⟨extendOnOrthogonal H ψ, extendOnOrthogonal_mem_orthogonalStabilizer H ψ, ?_⟩
  have h1 := extendOnOrthogonal_coe_orthogonal H ψ ⟨u, hu⟩
  simpa using h1.trans (congrArg Subtype.val hψ)

/-- For `u, v ∈ Hᗮ` of equal norm and `2 ≤ finrank ℝ Hᗮ`, there exists
`g ∈ specialOrthogonalStabilizer H` sending `u` to `v`. -/
theorem exists_specialOrthogonalStabilizer_apply_eq {H : Submodule ℝ E}
    (hdim : 2 ≤ Module.finrank ℝ Hᗮ) {u v : E}
    (hu : u ∈ Hᗮ) (hv : v ∈ Hᗮ) (hnorm : ‖u‖ = ‖v‖) :
    ∃ g ∈ specialOrthogonalStabilizer H, g u = v := by
  have hu_sp : (⟨u, hu⟩ : Hᗮ) ∈ sphere (0 : Hᗮ) ‖u‖ := mem_sphere_zero_iff_norm.mpr rfl
  have hv_sp : (⟨v, hv⟩ : Hᗮ) ∈ sphere (0 : Hᗮ) ‖u‖ := mem_sphere_zero_iff_norm.mpr hnorm.symm
  obtain ⟨ψ, hψ⟩ :=
    LinearIsometryEquiv.exists_linearIsometryEquiv_sphere_apply_eq (𝕜 := ℝ) hu_sp hv_sp
  rcases det_linearIsometryEquiv_eq_one_or_neg_one ψ with hdet | hdet
  · have hmem : extendOnOrthogonal H ψ ∈ specialOrthogonalStabilizer H := by
      rw [mem_specialOrthogonalStabilizer_iff, det_extendOnOrthogonal, hdet]
      exact ⟨rfl, extendOnOrthogonal_mem_orthogonalStabilizer H ψ⟩
    refine ⟨extendOnOrthogonal H ψ, hmem, ?_⟩
    exact (extendOnOrthogonal_coe_orthogonal H ψ ⟨u, hu⟩).trans (congrArg Subtype.val hψ)
  · have hlt : Module.finrank ℝ (ℝ ∙ (⟨v, hv⟩ : Hᗮ)) < Module.finrank ℝ Hᗮ := by
      have h1 : Module.finrank ℝ (ℝ ∙ (⟨v, hv⟩ : Hᗮ)) ≤ 1 := by
        by_cases hv0 : (⟨v, hv⟩ : Hᗮ) = 0
        · rw [hv0, Submodule.span_zero_singleton, finrank_bot]
          norm_num
        · simp [finrank_span_singleton hv0]
      omega
    have hne_top : (ℝ ∙ (⟨v, hv⟩ : Hᗮ)) ≠ ⊤ := fun htop ↦ by
      rw [htop, finrank_top] at hlt
      exact lt_irrefl _ hlt
    have horth_ne : (ℝ ∙ (⟨v, hv⟩ : Hᗮ))ᗮ ≠ ⊥ := fun hbot ↦ hne_top <| by
      have hsup := Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := ℝ ∙ (⟨v, hv⟩ : Hᗮ))
      rwa [hbot, sup_bot_eq] at hsup
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
    let r : Hᗮ ≃ₗᵢ[ℝ] Hᗮ := (ℝ ∙ w)ᗮ.reflection
    have hψ'_eq : (r * ψ) ⟨u, hu⟩ = ⟨v, hv⟩ := by
      change r (ψ ⟨u, hu⟩) = ⟨v, hv⟩
      rw [hψ]
      apply Submodule.reflection_mem_subspace_eq_self
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp hw
    have hdet' : LinearMap.det (r * ψ).toLinearMap = 1 := by
      change LinearMap.det (r.toLinearMap ∘ₗ ψ.toLinearMap) = 1
      rw [LinearMap.det_comp]
      have hdr : LinearMap.det r.toLinearMap = -1 := by
        dsimp [r]
        rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hw0,
          pow_one]
      rw [hdr, hdet]
      norm_num
    have hmem : extendOnOrthogonal H (r * ψ) ∈ specialOrthogonalStabilizer H := by
      rw [mem_specialOrthogonalStabilizer_iff, det_extendOnOrthogonal, hdet']
      exact ⟨rfl, extendOnOrthogonal_mem_orthogonalStabilizer H (r * ψ)⟩
    refine ⟨extendOnOrthogonal H (r * ψ), hmem, ?_⟩
    exact (extendOnOrthogonal_coe_orthogonal H (r * ψ) ⟨u, hu⟩).trans (congrArg Subtype.val hψ'_eq)

/-- For a unit vector `x ∈ S(E)` and a subspace `L ≤ E`, the orbit of `x` under `O(E)_{Lᗮ}`
coincides with the spherical slice `S(E) ∩ (L + {x})`. -/
theorem orbit_orthogonalStabilizer (L : Submodule ℝ E) {x : E} (hx : x ∈ sphere (0 : E) 1) :
    (fun g : E ≃ₗᵢ[ℝ] E ↦ g x) '' (orthogonalStabilizer Lᗮ : Set (E ≃ₗᵢ[ℝ] E)) =
      sphere (0 : E) 1 ∩ ((L : Set E) + {x}) := by
  ext y
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨by simpa using hx, ?_⟩
    have hxL : x - L.starProjection x ∈ Lᗮ := L.sub_starProjection_mem_orthogonal x
    have hfix : g (x - L.starProjection x) = x - L.starProjection x :=
      mem_orthogonalStabilizer_iff.mp hg _ hxL
    have hsub : g x - x = g (L.starProjection x) - L.starProjection x :=
      sub_eq_sub_iff_sub_eq_sub.mpr (by rw [← map_sub, hfix])
    have hg_mem : g (L.starProjection x) ∈ L := by
      have hproj : L.starProjection x ∈ Lᗮᗮ := by
        rw [L.orthogonal_orthogonal]
        exact L.starProjection_apply_mem x
      have hg_orth := orthogonalStabilizer.map_orthogonal_mem hg hproj
      rwa [L.orthogonal_orthogonal] at hg_orth
    refine ⟨g x - x, ?_, x, rfl, sub_add_cancel (g x) x⟩
    rw [hsub]
    exact L.sub_mem hg_mem (L.starProjection_apply_mem x)
  · rintro ⟨hy, l, hl, x', hx', hadd⟩
    rw [Set.mem_singleton_iff] at hx'
    rw [hx'] at hadd
    have hyx : y = L.starProjection y + Lᗮ.starProjection x := by
      have hsub : y - x ∈ L := by
        rw [← hadd]
        simpa using hl
      have hdiff : y - x ∈ Lᗮᗮ := by
        rw [L.orthogonal_orthogonal]
        exact hsub
      have hperp : Lᗮ.starProjection (y - x) = 0 :=
        Lᗮ.starProjection_apply_eq_zero_iff.mpr hdiff
      rw [map_sub, sub_eq_zero] at hperp
      rw [← hperp]
      exact (L.starProjection_add_starProjection_orthogonal y).symm
    have hxL : x = L.starProjection x + Lᗮ.starProjection x :=
      (L.starProjection_add_starProjection_orthogonal x).symm
    have h1 : ⟪L.starProjection x, Lᗮ.starProjection x⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (L.starProjection_apply_mem x)
        (Lᗮ.starProjection_apply_mem x)
    have h2 : ⟪L.starProjection y, Lᗮ.starProjection x⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (L.starProjection_apply_mem y)
        (Lᗮ.starProjection_apply_mem x)
    have hnorm : ‖L.starProjection x‖ = ‖L.starProjection y‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
      have hxnorm : ‖x‖ ^ 2 = 1 := by simp [mem_sphere_zero_iff_norm.mp hx]
      have hynorm : ‖y‖ ^ 2 = 1 := by simp [mem_sphere_zero_iff_norm.mp hy]
      have hxsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h1
      have hysq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h2
      simp only [← sq] at hxsq hysq
      rw [← hxL, hxnorm] at hxsq
      rw [← hyx, hynorm] at hysq
      linarith
    have hu_mem : L.starProjection x ∈ Lᗮᗮ := by
      rw [L.orthogonal_orthogonal]
      exact L.starProjection_apply_mem x
    have hv_mem : L.starProjection y ∈ Lᗮᗮ := by
      rw [L.orthogonal_orthogonal]
      exact L.starProjection_apply_mem y
    obtain ⟨g, hg, hgx⟩ := exists_orthogonalStabilizer_apply_eq hu_mem hv_mem hnorm
    refine ⟨g, hg, ?_⟩
    calc g x = g (L.starProjection x + Lᗮ.starProjection x) := congrArg g hxL
      _ = g (L.starProjection x) + g (Lᗮ.starProjection x) := map_add g _ _
      _ = L.starProjection y + Lᗮ.starProjection x := by
          rw [hgx, mem_orthogonalStabilizer_iff.mp hg _ (Lᗮ.starProjection_apply_mem x)]
      _ = y := hyx.symm

/-- A subset `S ⊆ sphere 0 1` contains `sphere 0 1 ∩ (L + {x})` for all `x ∈ S` if and only if
`S` is invariant under `orthogonalStabilizer Lᗮ`. -/
theorem forall_sphere_inter_add_subset_iff_isGroupInvariantSet (L : Submodule ℝ E)
    {S : Set E} (hS : S ⊆ sphere (0 : E) 1) :
    (∀ x ∈ S, sphere (0 : E) 1 ∩ ((L : Set E) + {x}) ⊆ S) ↔
      IsGroupInvariantSet (orthogonalStabilizer Lᗮ) S := by
  rw [isGroupInvariantSet_iff_mapsTo]
  constructor
  · intro h g hg x hx
    refine h x hx ?_
    rw [← orbit_orthogonalStabilizer L (hS hx)]
    exact ⟨g, hg, rfl⟩
  · intro h x hx y hy
    rw [← orbit_orthogonalStabilizer L (hS hx)] at hy
    obtain ⟨g, hg, rfl⟩ := hy
    exact h g hg x hx

end StabilizerFiniteDim

/-! ### Orthogonal partition predicate -/

section OrthogonalPartition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A finite family of subspaces `V : Fin k → Submodule ℝ E` can be partitioned into two mutually
orthogonal nonempty subfamilies. -/
def HasOrthogonalPartition {k : ℕ} (V : Fin k → Submodule ℝ E) : Prop :=
  ∃ S : Finset (Fin k), S.Nonempty ∧ Sᶜ.Nonempty ∧
    ∀ j ∈ S, ∀ l ∈ Sᶜ, ∀ u ∈ V j, ∀ v ∈ V l, ⟪u, v⟫ = 0

/-- Definitional unfolding of `HasOrthogonalPartition`. -/
theorem hasOrthogonalPartition_def {k : ℕ} (V : Fin k → Submodule ℝ E) :
    HasOrthogonalPartition V ↔
      ∃ S : Finset (Fin k), S.Nonempty ∧ Sᶜ.Nonempty ∧
        ∀ j ∈ S, ∀ l ∈ Sᶜ, ∀ u ∈ V j, ∀ v ∈ V l, ⟪u, v⟫ = 0 := by
  rfl

/-- Characterization of `HasOrthogonalPartition` in terms of `V j ≤ (V l)ᗮ`. -/
theorem hasOrthogonalPartition_iff_le_orthogonal {k : ℕ} (V : Fin k → Submodule ℝ E) :
    HasOrthogonalPartition V ↔
      ∃ S : Finset (Fin k), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ j ∈ S, ∀ l ∈ Sᶜ, V j ≤ (V l)ᗮ := by
  refine exists_congr fun S ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h j hj l hl u hu
    rw [Submodule.mem_orthogonal]
    intro v hv
    exact (real_inner_comm u v).trans (h j hj l hl u hu v hv)
  · intro h j hj l hl u hu v hv
    exact (real_inner_comm v u).trans ((Submodule.mem_orthogonal (V l) u).mp (h j hj l hl hu) v hv)

/-- `HasOrthogonalPartition` is preserved under permuting the index family. -/
theorem hasOrthogonalPartition_comp_equiv_iff {k : ℕ} (V : Fin k → Submodule ℝ E)
    (σ : Equiv.Perm (Fin k)) :
    HasOrthogonalPartition (V ∘ σ) ↔ HasOrthogonalPartition V := by
  constructor
  · rintro ⟨S, hS, hSc, horth⟩
    refine ⟨S.map σ.toEmbedding, hS.map, ?_, ?_⟩
    · obtain ⟨l, hl⟩ := hSc
      refine ⟨σ l, Finset.mem_compl.mpr ?_⟩
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, not_exists, not_and]
      intro a ha heq
      exact Finset.mem_compl.mp hl (σ.injective heq ▸ ha)
    · intro j hj l hl u hu v hv
      rw [Finset.mem_map] at hj
      obtain ⟨a, ha, rfl⟩ := hj
      have hb : σ.symm l ∈ Sᶜ := by
        rw [Finset.mem_compl]
        intro hmem
        exact Finset.mem_compl.mp hl (Finset.mem_map.mpr ⟨σ.symm l, hmem, σ.apply_symm_apply l⟩)
      have hres := horth a ha (σ.symm l) hb u hu v (by simpa using hv)
      exact hres
  · rintro ⟨S, hS, hSc, horth⟩
    refine ⟨S.map σ.symm.toEmbedding, hS.map, ?_, ?_⟩
    · obtain ⟨l, hl⟩ := hSc
      refine ⟨σ.symm l, Finset.mem_compl.mpr ?_⟩
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, not_exists, not_and]
      intro a ha heq
      exact Finset.mem_compl.mp hl (σ.symm.injective heq ▸ ha)
    · intro j hj l hl u hu v hv
      rw [Finset.mem_map] at hj
      obtain ⟨a, ha, rfl⟩ := hj
      have hb : σ l ∈ Sᶜ := by
        rw [Finset.mem_compl]
        intro hmem
        exact Finset.mem_compl.mp hl (Finset.mem_map.mpr ⟨σ l, hmem, σ.symm_apply_apply l⟩)
      exact horth a ha (σ l) hb u (by simpa using hu) v hv

end OrthogonalPartition

/-! ### Reflection complement identities (`\eqref{reflection_wrt_perp}`, `\eqref{oct15eq}`) -/

section ReflectionIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Equation `\eqref{reflection_wrt_perp}`: `R_{Hᗮ} = (-Id) ∘ R_H`. -/
theorem reflection_orthogonal_eq_neg_mul (H : Submodule ℝ E) [H.HasOrthogonalProjection] :
    Hᗮ.reflection = LinearIsometryEquiv.neg ℝ * H.reflection := by
  ext x
  simp [Submodule.reflection_orthogonal_apply]

/-- Equation `\eqref{reflection_wrt_perp}` (reverse order): `R_{Hᗮ} = R_H ∘ (-Id)`. -/
theorem reflection_orthogonal_eq_mul_neg (H : Submodule ℝ E) [H.HasOrthogonalProjection] :
    Hᗮ.reflection = H.reflection * LinearIsometryEquiv.neg ℝ := by
  ext x
  simp [Submodule.reflection_orthogonal_apply, map_neg]

/-- Equation `\eqref{oct15eq}`: `R_{H₂ᗮ} ∘ R_{H₁ᗮ} = R_{H₂} ∘ R_{H₁}`. -/
theorem reflection_orthogonal_mul_reflection_orthogonal (H₁ H₂ : Submodule ℝ E)
    [H₁.HasOrthogonalProjection] [H₂.HasOrthogonalProjection] :
    H₂ᗮ.reflection * H₁ᗮ.reflection = H₂.reflection * H₁.reflection := by
  rw [reflection_orthogonal_eq_mul_neg H₂, reflection_orthogonal_eq_neg_mul H₁]
  ext x
  simp

end ReflectionIdentities

end Papers.arxiv_2202_04004
