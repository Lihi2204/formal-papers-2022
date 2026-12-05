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

public import Papers.arxiv_2202_04004.Defs
public import Mathlib.Analysis.Convex.Body

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Rotational Symmetry, Origin-Centered Spheres, and Balls (`arXiv:2202.04004`)

Section 2 definitions and characterizations of rotational symmetry with respect to a subspace,
unions of origin-centered spheres, origin-centered balls, radial slices, and the codimension-1
discrepancy witness for Gabriele Bianchi, Richard J. Gardner, and Paolo Gronchi, *Full rotational
symmetry from reflections or rotational symmetries in finitely many subspaces* (`arXiv:2202.04004`).

## Main declarations

- **Rotational symmetry and codimension-1 discrepancy**: `IsRotationallySymmetric`,
  `isRotationallySymmetric_iff_isGroupInvariantSet_orthogonalStabilizer`,
  `isRotationallySymmetric_iff_isGroupInvariantSet_specialOrthogonalStabilizer`,
  `isRotationallySymmetric_iff_reflection_invariant_of_finrank_eq_sub_one`, and
  `not_isRotationallySymmetric_of_invariant_specialOrthogonalStabilizer_fin_two`.
- **Spheres, radial slices, and origin-centered balls**: `IsUnionOfOriginSpheres`, `IsOriginBall`,
  `radialSlice`, `isUnionOfOriginSpheres_of_radialSlice_eq`,
  `isUnionOfOriginSpheres_iff_isGroupInvariantSet_top`, and
  `isOriginBall_of_convexBody_of_isUnionOfOriginSpheres`.

## Source correspondence

- Section 2 (`Reflections9.tex`, lines 145–150): `IsRotationallySymmetric`,
  `IsUnionOfOriginSpheres`, `IsOriginBall`.
- Section 3 (`Reflections9.tex`, line 453) and Section 4 (`Reflections9.tex`, line 480): radial
  slice reduction `isUnionOfOriginSpheres_of_radialSlice_eq` and convex-body reduction
  `isOriginBall_of_convexBody_of_isUnionOfOriginSpheres`.

## Formalization Notes

- Section 2 (`Reflections9.tex`, line 145) asserts that rotational symmetry with respect to a
  subspace $H$ is equivalent to invariance under every element of $O(n)_H$ or of $SO(n)_H$,
  followed by the observation for $\dim H = n - 1$. When $\dim H = n - 1$,
  $SO(n)_H = \{\mathrm{Id}\}$ fixes every subset of $\mathbb{R}^n$, so $SO(n)_H$-invariance fails
  to imply $H$-symmetry or rotational symmetry
  (`not_isRotationallySymmetric_of_invariant_specialOrthogonalStabilizer_fin_two`). Equivalence with
  $SO(n)_H$-invariance holds for $\dim H \le n - 2$
  (`isRotationallySymmetric_iff_isGroupInvariantSet_specialOrthogonalStabilizer`).
-/

public section

namespace Papers.arxiv_2202_04004

open scoped Pointwise RealInnerProductSpace
open Convex Metric Module Submodule

/-! ### Rotational symmetry and the codimension-1 discrepancy -/

section RotationalSymmetryDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A subset `X ⊆ E` is rotationally symmetric with respect to a subspace `H` if for every
`x ∈ H`, the section `X ∩ (Hᗮ + {x})` is a union of spheres in `Hᗮ + {x}` centered at `x`. -/
def IsRotationallySymmetric (H : Submodule ℝ E) (X : Set E) : Prop :=
  ∀ x ∈ H, ∃ R : Set ℝ, (∀ r ∈ R, 0 ≤ r) ∧
    X ∩ ((Hᗮ : Set E) + {x}) = ⋃ r ∈ R, ((Hᗮ : Set E) + {x}) ∩ sphere x r

/-- Definitional unfolding of `IsRotationallySymmetric`. -/
theorem isRotationallySymmetric_def (H : Submodule ℝ E) (X : Set E) :
    IsRotationallySymmetric H X ↔
      ∀ x ∈ H, ∃ R : Set ℝ, (∀ r ∈ R, 0 ≤ r) ∧
        X ∩ ((Hᗮ : Set E) + {x}) = ⋃ r ∈ R, ((Hᗮ : Set E) + {x}) ∩ sphere x r := by
  rfl

/-- Rotational symmetry with respect to `H` holds if and only if every section `X ∩ (Hᗮ + {x})`
(`x ∈ H`) is closed under replacing any vector by another vector in `Hᗮ + {x}` at the same
distance from `x`. -/
theorem isRotationallySymmetric_iff_sphere_mem (H : Submodule ℝ E) (X : Set E) :
    IsRotationallySymmetric H X ↔
      ∀ x ∈ H, ∀ y ∈ X ∩ ((Hᗮ : Set E) + {x}), ∀ z ∈ (Hᗮ : Set E) + {x},
        dist z x = dist y x → z ∈ X := by
  constructor
  · rintro h x hx y ⟨hyX, hyA⟩ z hzA hdist
    obtain ⟨R, _, hR⟩ := h x hx
    have hy_mem : y ∈ ⋃ r ∈ R, ((Hᗮ : Set E) + {x}) ∩ sphere x r := by
      rw [← hR]
      exact ⟨hyX, hyA⟩
    rw [Set.mem_iUnion₂] at hy_mem
    obtain ⟨r, hr, _, hy_sp⟩ := hy_mem
    have hz_sp : z ∈ sphere x r := by
      rw [mem_sphere] at hy_sp ⊢
      exact hdist.trans hy_sp
    have hz_mem : z ∈ ⋃ r ∈ R, ((Hᗮ : Set E) + {x}) ∩ sphere x r :=
      Set.mem_iUnion₂.mpr ⟨r, hr, hzA, hz_sp⟩
    rw [← hR] at hz_mem
    exact hz_mem.1
  · intro h x hx
    refine ⟨{r : ℝ | ∃ y ∈ X ∩ ((Hᗮ : Set E) + {x}), dist y x = r}, ?_, ?_⟩
    · rintro r ⟨y, _, rfl⟩
      exact dist_nonneg
    · ext z
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      constructor
      · rintro ⟨hzX, hzA⟩
        exact ⟨dist z x, ⟨z, ⟨hzX, hzA⟩, rfl⟩, hzA, mem_sphere.mpr rfl⟩
      · rintro ⟨r, ⟨y, hy, rfl⟩, hzA, hz_sp⟩
        exact ⟨h x hx y hy z hzA (mem_sphere.mp hz_sp), hzA⟩

end RotationalSymmetryDefs

section RotationalSymmetryFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A subset `X ⊆ E` is rotationally symmetric with respect to `H` if and only if it is invariant
under every element of `orthogonalStabilizer H`. -/
theorem isRotationallySymmetric_iff_isGroupInvariantSet_orthogonalStabilizer
    (H : Submodule ℝ E) (X : Set E) :
    IsRotationallySymmetric H X ↔ IsGroupInvariantSet (orthogonalStabilizer H) X := by
  rw [isRotationallySymmetric_iff_sphere_mem, isGroupInvariantSet_iff_mapsTo]
  constructor
  · intro h g hg y hy
    let x := H.starProjection y
    have hx : x ∈ H := H.starProjection_apply_mem y
    have hyx : y - x ∈ Hᗮ := H.sub_starProjection_mem_orthogonal y
    have hgy_mem : g y ∈ (Hᗮ : Set E) + {x} := by
      refine ⟨g (y - x), orthogonalStabilizer.map_orthogonal_mem hg hyx, x, rfl, ?_⟩
      change g (y - x) + x = g y
      rw [map_sub, mem_orthogonalStabilizer_iff.mp hg x hx, sub_add_cancel]
    have hdist : dist (g y) x = dist y x := by
      rw [dist_eq_norm, dist_eq_norm, ← mem_orthogonalStabilizer_iff.mp hg x hx, ← map_sub,
        g.norm_map, mem_orthogonalStabilizer_iff.mp hg x hx]
    exact h x hx y ⟨hy, ⟨y - x, hyx, x, rfl, by simp⟩⟩ (g y) hgy_mem hdist
  · rintro h x hx y ⟨hyX, u, hu, x', hx', huv⟩ z ⟨v, hv, x'', hx'', hzx⟩ hdist
    rw [Set.mem_singleton_iff] at hx' hx''
    rw [hx'] at huv
    rw [hx''] at hzx
    change u + x = y at huv
    change v + x = z at hzx
    have hyu : y - x = u := (eq_sub_of_add_eq huv).symm
    have hzv : z - x = v := (eq_sub_of_add_eq hzx).symm
    have hnorm : ‖u‖ = ‖v‖ := by
      rw [← hyu, ← hzv, ← dist_eq_norm, ← dist_eq_norm]
      exact hdist.symm
    obtain ⟨g, hg, hguv⟩ := exists_orthogonalStabilizer_apply_eq hu hv hnorm
    have hgy : g y = z := by
      rw [← huv, map_add, hguv, mem_orthogonalStabilizer_iff.mp hg x hx]
      exact hzx
    rw [← hgy]
    exact h g hg y hyX

/-- When `dim H + 2 ≤ dim E`, rotational symmetry with respect to `H` is equivalent to invariance
under every element of `specialOrthogonalStabilizer H`. -/
theorem isRotationallySymmetric_iff_isGroupInvariantSet_specialOrthogonalStabilizer
    {H : Submodule ℝ E} (hdim : Module.finrank ℝ H + 2 ≤ Module.finrank ℝ E) (X : Set E) :
    IsRotationallySymmetric H X ↔ IsGroupInvariantSet (specialOrthogonalStabilizer H) X := by
  rw [isRotationallySymmetric_iff_isGroupInvariantSet_orthogonalStabilizer]
  have hperp : 2 ≤ Module.finrank ℝ Hᗮ := by
    have hsum := H.finrank_add_finrank_orthogonal
    omega
  constructor
  · intro h
    exact h.mono (specialOrthogonalStabilizer_le_orthogonalStabilizer H)
  · intro h
    have hso : IsRotationallySymmetric H X := by
      rw [isRotationallySymmetric_iff_sphere_mem]
      rintro x hx y ⟨hyX, u, hu, x', hx', huv⟩ z ⟨v, hv, x'', hx'', hzx⟩ hdist
      rw [Set.mem_singleton_iff] at hx' hx''
      rw [hx'] at huv
      rw [hx''] at hzx
      change u + x = y at huv
      change v + x = z at hzx
      have hyu : y - x = u := (eq_sub_of_add_eq huv).symm
      have hzv : z - x = v := (eq_sub_of_add_eq hzx).symm
      have hnorm : ‖u‖ = ‖v‖ := by
        rw [← hyu, ← hzv, ← dist_eq_norm, ← dist_eq_norm]
        exact hdist.symm
      obtain ⟨g, hg, hguv⟩ := exists_specialOrthogonalStabilizer_apply_eq hperp hu hv hnorm
      have hgy : g y = z := by
        rw [← huv, map_add, hguv, (mem_specialOrthogonalStabilizer_iff.mp hg).2 x hx]
        exact hzx
      rw [← hgy]
      exact h.apply_mem hg hyX
    exact (isRotationallySymmetric_iff_isGroupInvariantSet_orthogonalStabilizer H X).mp hso

/-- When `dim H = dim E - 1`, rotational symmetry with respect to `H` is equivalent to
`H`-reflection symmetry. -/
theorem isRotationallySymmetric_iff_reflection_invariant_of_finrank_eq_sub_one
    {H : Submodule ℝ E} (hdim : Module.finrank ℝ H + 1 = Module.finrank ℝ E) (X : Set E) :
    IsRotationallySymmetric H X ↔ H.reflection '' X = X := by
  rw [isRotationallySymmetric_iff_isGroupInvariantSet_orthogonalStabilizer,
    isGroupInvariantSet_iff]
  constructor
  · intro h
    exact h H.reflection (reflection_mem_orthogonalStabilizer H)
  · intro h g hg
    have hfin1 : Module.finrank ℝ Hᗮ = 1 := by
      have hsum := H.finrank_add_finrank_orthogonal
      omega
    have hpos : 0 < Module.finrank ℝ Hᗮ := by omega
    have hnt : Nontrivial Hᗮ := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : Hᗮ)
    have hgv₀_mem : g (v₀ : E) ∈ Hᗮ := orthogonalStabilizer.map_orthogonal_mem hg v₀.2
    have hspan : Hᗮ = ℝ ∙ (v₀ : E) :=
      eq_span_singleton_of_mem_of_finrank_eq_one hfin1 v₀.2 (fun h0 ↦ hv₀ (Subtype.ext h0))
    have hmem_span : g (v₀ : E) ∈ ℝ ∙ (v₀ : E) := by rwa [← hspan]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem_span
    have hnorm : ‖c • (v₀ : E)‖ = ‖(v₀ : E)‖ := by
      rw [hc]
      exact g.norm_map _
    rw [norm_smul, Real.norm_eq_abs] at hnorm
    have hv0_norm : ‖(v₀ : E)‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 ↦ hv₀ (Subtype.ext h0)
    have hc_abs : |c| = 1 := by
      calc |c| = |c| * ‖(v₀ : E)‖ / ‖(v₀ : E)‖ := by rw [mul_div_cancel_right₀ _ hv0_norm]
        _ = ‖(v₀ : E)‖ / ‖(v₀ : E)‖ := by rw [hnorm]
        _ = 1 := div_self hv0_norm
    rcases abs_eq zero_le_one |>.mp hc_abs with rfl | rfl
    · have hgid : g = 1 := by
        ext x
        rw [← H.starProjection_add_starProjection_orthogonal x, map_add,
          mem_orthogonalStabilizer_iff.mp hg _ (H.starProjection_apply_mem x)]
        have hpx : Hᗮ.starProjection x ∈ ℝ ∙ (v₀ : E) := by
          rw [← hspan]
          exact Hᗮ.starProjection_apply_mem x
        obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hpx
        rw [← ht, map_smul, ← hc, one_smul]
        simp
      rw [hgid]
      simp
    · have hgref : g = H.reflection := by
        ext x
        rw [← H.starProjection_add_starProjection_orthogonal x, map_add, map_add,
          mem_orthogonalStabilizer_iff.mp hg _ (H.starProjection_apply_mem x),
          H.reflection_mem_subspace_eq_self (H.starProjection_apply_mem x)]
        have hpx : Hᗮ.starProjection x ∈ ℝ ∙ (v₀ : E) := by
          rw [← hspan]
          exact Hᗮ.starProjection_apply_mem x
        obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hpx
        rw [← ht, map_smul, map_smul, ← hc, neg_one_smul,
          H.reflection_mem_subspace_orthogonalComplement_eq_neg v₀.2]
      rw [hgref]
      exact h

/-- When `dim H = dim E - 1`, `specialOrthogonalStabilizer H` is trivial. -/
theorem specialOrthogonalStabilizer_eq_bot_of_finrank_eq_sub_one
    {H : Submodule ℝ E} (hdim : Module.finrank ℝ H + 1 = Module.finrank ℝ E) :
    specialOrthogonalStabilizer H = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  have hfin1 : Module.finrank ℝ Hᗮ = 1 := by
    have hsum := H.finrank_add_finrank_orthogonal
    omega
  have hpos : 0 < Module.finrank ℝ Hᗮ := by omega
  have hnt : Nontrivial Hᗮ := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : Hᗮ)
  have hspan : Hᗮ = ℝ ∙ (v₀ : E) :=
    eq_span_singleton_of_mem_of_finrank_eq_one hfin1 v₀.2 (fun h0 ↦ hv₀ (Subtype.ext h0))
  have hgv₀ : g (v₀ : E) ∈ ℝ ∙ (v₀ : E) := by
    rw [← hspan]
    exact orthogonalStabilizer.map_orthogonal_mem
      (specialOrthogonalStabilizer_le_orthogonalStabilizer H hg) v₀.2
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hgv₀
  have hnorm : |c| * ‖(v₀ : E)‖ = ‖(v₀ : E)‖ := by
    rw [← Real.norm_eq_abs, ← norm_smul, hc]
    exact g.norm_map _
  have hv0_norm : ‖(v₀ : E)‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 ↦ hv₀ (Subtype.ext h0)
  have hc_abs : |c| = 1 := (mul_eq_right₀ hv0_norm).mp hnorm
  rcases abs_eq zero_le_one |>.mp hc_abs with rfl | rfl
  · ext x
    rw [← H.starProjection_add_starProjection_orthogonal x, map_add,
      (mem_specialOrthogonalStabilizer_iff.mp hg).2 _ (H.starProjection_apply_mem x)]
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
      (hspan ▸ Hᗮ.starProjection_apply_mem x : Hᗮ.starProjection x ∈ ℝ ∙ (v₀ : E))
    rw [← ht, map_smul, ← hc, one_smul]
    simp
  · exfalso
    have hgref : g = H.reflection := by
      ext x
      rw [← H.starProjection_add_starProjection_orthogonal x, map_add, map_add,
        (mem_specialOrthogonalStabilizer_iff.mp hg).2 _ (H.starProjection_apply_mem x),
        H.reflection_mem_subspace_eq_self (H.starProjection_apply_mem x)]
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
        (hspan ▸ Hᗮ.starProjection_apply_mem x : Hᗮ.starProjection x ∈ ℝ ∙ (v₀ : E))
      rw [← ht, map_smul, map_smul, ← hc, neg_one_smul,
        H.reflection_mem_subspace_orthogonalComplement_eq_neg v₀.2]
    have hdet1 : LinearMap.det g.toLinearMap = 1 := (mem_specialOrthogonalStabilizer_iff.mp hg).1
    have hdet2 : LinearMap.det g.toLinearMap = -1 := by
      rw [hgref, H.det_reflection, hfin1, pow_one]
    linarith

/-- Discrepancy witness for Section 2 (`Reflections9.tex`, line 145): in `ℝ²` (`n = 2`), for the
1-dimensional subspace `H = ℝ ∙ e₀` (`dim H = n - 1`), the closed upper half-disk
`K = closedBall 0 1 ∩ {x | 0 ≤ x 1}` (a convex body in `K₂²`) is invariant under every element of
`SO(2)_H`, yet `K` is neither `H`-symmetric nor rotationally symmetric with respect to `H`. -/
theorem not_isRotationallySymmetric_of_invariant_specialOrthogonalStabilizer_fin_two :
    ∃ (H : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (K : ConvexBody (EuclideanSpace ℝ (Fin 2))),
      Module.finrank ℝ H = 1 ∧
      (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ∧
      IsGroupInvariantSet (specialOrthogonalStabilizer H) (K : Set (EuclideanSpace ℝ (Fin 2))) ∧
      H.reflection '' (K : Set (EuclideanSpace ℝ (Fin 2))) ≠ (K : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ IsRotationallySymmetric H (K : Set (EuclideanSpace ℝ (Fin 2))) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e0
  let S : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1 ∩ {x | 0 ≤ x 1}
  have hS_conv : Convex ℝ S := by
    refine (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).inter ?_
    intro x hx y hy a b ha hb _
    change 0 ≤ (a • x + b • y) 1
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hS_comp : IsCompact S :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).inter_right
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1))
  have hS_ne : S.Nonempty := ⟨0, by simp [S]⟩
  let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) := ⟨S, hS_conv, hS_comp, hS_ne⟩
  have hH_dim : Module.finrank ℝ H = 1 := finrank_span_singleton (by simp [e0])
  have hdim_sub : Module.finrank ℝ H + 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [hH_dim, finrank_euclideanSpace_fin]
  have hSO_bot : specialOrthogonalStabilizer H = ⊥ :=
    specialOrthogonalStabilizer_eq_bot_of_finrank_eq_sub_one hdim_sub
  have hint : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
    let p : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e1
    refine ⟨p, mem_interior.mpr ⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {x | 0 < x 1}, ?_, ?_, ?_⟩⟩
    · intro x ⟨hx1, hx2⟩
      change 0 < x 1 at hx2
      exact ⟨ball_subset_closedBall hx1, le_of_lt hx2⟩
    · exact isOpen_ball.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1))
    · refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
        simp [e1]; norm_num
      · change 0 < p 1
        simp [p, e1]
  have hinv_SO : IsGroupInvariantSet (specialOrthogonalStabilizer H) (K : Set _) := by
    rw [hSO_bot, isGroupInvariantSet_iff]
    intro g hg
    rw [Subgroup.mem_bot.mp hg]
    simp
  have hnot_refl : H.reflection '' (K : Set (EuclideanSpace ℝ (Fin 2))) ≠ (K : Set _) := by
    intro heq
    have he1_mem : e1 ∈ (K : Set (EuclideanSpace ℝ (Fin 2))) := ⟨by simp [e1], by simp [e1]⟩
    have hre1 : H.reflection e1 = -e1 := by
      apply H.reflection_mem_subspace_orthogonalComplement_eq_neg
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp [e0, e1, EuclideanSpace.inner_single_left]
    have hmem_neg : -e1 ∈ (K : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [← heq, ← hre1]
      exact ⟨e1, he1_mem, rfl⟩
    have hneg_ge : (0 : ℝ) ≤ (-e1) 1 := hmem_neg.2
    simp [e1] at hneg_ge
    linarith
  refine ⟨H, K, hH_dim, hint, hinv_SO, hnot_refl, fun hrot ↦ hnot_refl ?_⟩
  exact (isRotationallySymmetric_iff_reflection_invariant_of_finrank_eq_sub_one hdim_sub _).mp hrot

end RotationalSymmetryFiniteDim

/-! ### Unions of origin-centered spheres and origin-centered balls -/

section SpheresAndBallsBase

variable {E : Type*} [NormedAddCommGroup E]

/-- A subset `F ⊆ E` is a union of origin-centered spheres if whenever `x ∈ F` and `‖y‖ = ‖x‖`,
we have `y ∈ F`. -/
def IsUnionOfOriginSpheres (F : Set E) : Prop :=
  ∀ x ∈ F, ∀ y : E, ‖y‖ = ‖x‖ → y ∈ F

/-- Definitional unfolding of `IsUnionOfOriginSpheres`. -/
theorem isUnionOfOriginSpheres_def (F : Set E) :
    IsUnionOfOriginSpheres F ↔ ∀ x ∈ F, ∀ y : E, ‖y‖ = ‖x‖ → y ∈ F := by
  rfl

/-- Characterization of `IsUnionOfOriginSpheres` as an explicit union of spheres `sphere 0 r` with
`0 ≤ r`. -/
theorem isUnionOfOriginSpheres_iff_exists_iUnion (F : Set E) :
    IsUnionOfOriginSpheres F ↔
      ∃ R : Set ℝ, (∀ r ∈ R, 0 ≤ r) ∧ F = ⋃ r ∈ R, sphere (0 : E) r := by
  constructor
  · intro h
    refine ⟨{r : ℝ | ∃ x ∈ F, ‖x‖ = r}, ?_, ?_⟩
    · rintro r ⟨x, _, rfl⟩
      exact norm_nonneg x
    · ext y
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, mem_sphere_zero_iff_norm]
      constructor
      · intro hy
        exact ⟨‖y‖, ⟨y, hy, rfl⟩, rfl⟩
      · rintro ⟨r, ⟨x, hx, rfl⟩, hyx⟩
        exact h x hx y hyx
  · rintro ⟨R, _, rfl⟩ x hx y hnorm
    rw [Set.mem_iUnion₂] at hx ⊢
    obtain ⟨r, hr, hxs⟩ := hx
    refine ⟨r, hr, ?_⟩
    rw [mem_sphere_zero_iff_norm] at hxs ⊢
    exact hnorm.trans hxs

/-- A subset `K ⊆ E` is an origin-centered ball of positive radius if `K = closedBall 0 r` for
some `r > 0`. -/
def IsOriginBall (K : Set E) : Prop :=
  ∃ r : ℝ, 0 < r ∧ K = closedBall (0 : E) r

/-- Definitional unfolding of `IsOriginBall`. -/
theorem isOriginBall_def (K : Set E) :
    IsOriginBall K ↔ ∃ r : ℝ, 0 < r ∧ K = closedBall (0 : E) r := by
  rfl

end SpheresAndBallsBase

section SpheresAndBallsNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial slice `{u ∈ sphere 0 1 | r • u ∈ F}` of a set `F` at radius `r > 0`. -/
def radialSlice (F : Set E) (r : ℝ) : Set E :=
  sphere (0 : E) 1 ∩ {u : E | r • u ∈ F}

/-- Definitional unfolding of `radialSlice`. -/
@[simp, grind =]
theorem mem_radialSlice_iff {F : Set E} {r : ℝ} {u : E} :
    u ∈ radialSlice F r ↔ u ∈ sphere (0 : E) 1 ∧ r • u ∈ F := by
  rfl

/-- The radial slice of a closed set is closed. -/
theorem isClosed_radialSlice {F : Set E} (hF : IsClosed F) (r : ℝ) :
    IsClosed (radialSlice F r) :=
  isClosed_sphere.inter (hF.preimage (continuous_const.smul continuous_id))

/-- Every linear isometry `g` fixing `F` also fixes `radialSlice F r`. -/
theorem radialSlice_image_of_image_eq {F : Set E} {g : E ≃ₗᵢ[ℝ] E} (hg : g '' F = F) (r : ℝ) :
    g '' radialSlice F r = radialSlice F r := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨by simpa using hu.1, ?_⟩
    change r • g u ∈ F
    rw [← g.map_smul, ← hg]
    exact Set.mem_image_of_mem g hu.2
  · intro hv
    refine ⟨g.symm v, ⟨by simpa using hv.1, ?_⟩, g.apply_symm_apply v⟩
    change r • g.symm v ∈ F
    have hmem : g (r • g.symm v) ∈ F := by
      rw [g.map_smul, g.apply_symm_apply]
      exact hv.2
    rw [← hg] at hmem
    obtain ⟨z, hz, hz_eq⟩ := hmem
    rwa [g.injective hz_eq] at hz

/-- If every nonempty radial slice of `F` at positive radius equals the entire unit sphere, then
`F` is a union of origin-centered spheres. -/
theorem isUnionOfOriginSpheres_of_radialSlice_eq {F : Set E}
    (hslice : ∀ r : ℝ, 0 < r → (radialSlice F r).Nonempty → radialSlice F r = sphere (0 : E) 1) :
    IsUnionOfOriginSpheres F := by
  intro x hx y hnorm
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [norm_zero, norm_eq_zero] at hnorm
    rwa [hnorm]
  · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let u := ‖x‖⁻¹ • x
    let v := ‖x‖⁻¹ • y
    have hu : u ∈ radialSlice F ‖x‖ := by
      refine ⟨?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
          inv_mul_cancel₀ hr.ne']
      · simpa [u, smul_smul, mul_inv_cancel₀ hr.ne'] using hx
    have hv_sp : v ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, hnorm,
        inv_mul_cancel₀ hr.ne']
    have hfull := hslice ‖x‖ hr ⟨u, hu⟩
    rw [← hfull] at hv_sp
    simpa [v, smul_smul, mul_inv_cancel₀ hr.ne'] using hv_sp.2

end SpheresAndBallsNormed

section SpheresAndBallsInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A subset `F ⊆ E` is a union of origin-centered spheres if and only if it is `O(E)`-invariant. -/
theorem isUnionOfOriginSpheres_iff_isGroupInvariantSet_top (F : Set E) :
    IsUnionOfOriginSpheres F ↔ IsGroupInvariantSet (⊤ : Subgroup (E ≃ₗᵢ[ℝ] E)) F := by
  rw [isUnionOfOriginSpheres_def, isGroupInvariantSet_iff_mapsTo]
  constructor
  · intro h g _ x hx
    exact h x hx (g x) (g.norm_map x)
  · intro h x hx y hnorm
    have hx_sp : x ∈ sphere (0 : E) ‖x‖ := mem_sphere_zero_iff_norm.mpr rfl
    have hy_sp : y ∈ sphere (0 : E) ‖x‖ := mem_sphere_zero_iff_norm.mpr hnorm
    obtain ⟨g, hg⟩ :=
      LinearIsometryEquiv.exists_linearIsometryEquiv_sphere_apply_eq (𝕜 := ℝ) hx_sp hy_sp
    rw [← hg]
    exact h g (Subgroup.mem_top g) x hx

/-- Every convex body `K` with nonempty interior that is a union of origin-centered spheres is an
origin-centered ball of positive radius. -/
theorem isOriginBall_of_convexBody_of_isUnionOfOriginSpheres (hE : 1 ≤ Module.finrank ℝ E)
    (K : ConvexBody E) (hK_int : (interior (K : Set E)).Nonempty)
    (hK_sp : IsUnionOfOriginSpheres (K : Set E)) :
    IsOriginBall (K : Set E) := by
  have hnorm_cont : ContinuousOn (fun x : E ↦ ‖x‖) (K : Set E) := continuous_norm.continuousOn
  obtain ⟨x₀, hx₀K, hx₀max⟩ := K.isCompact.exists_isMaxOn K.nonempty hnorm_cont
  let r := ‖x₀‖
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) hE
  have hr_pos : 0 < r := by
    obtain ⟨p, hp⟩ := hK_int
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    obtain ⟨u, hu⟩ := exists_ne (0 : E)
    let v : E := p + ((ε / 2) / ‖u‖) • u
    have hv_ball : v ∈ ball p ε := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
        (div_nonneg (half_pos hε).le (norm_nonneg u)), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)]
      linarith
    have hvK : v ∈ (K : Set E) := interior_subset (hball hv_ball)
    by_cases hp0 : p = 0
    · have hv_norm : ‖v‖ = ε / 2 := by
        dsimp [v]
        rw [hp0, zero_add, norm_smul, Real.norm_of_nonneg
          (div_nonneg (half_pos hε).le (norm_nonneg u)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)]
      have hvp : 0 < ‖v‖ := by linarith
      exact lt_of_lt_of_le hvp (hx₀max hvK)
    · exact lt_of_lt_of_le (norm_pos_iff.mpr hp0) (hx₀max (interior_subset hp))
  refine ⟨r, hr_pos, Set.Subset.antisymm ?_ ?_⟩
  · intro y hy
    rw [mem_closedBall_zero_iff]
    exact hx₀max hy
  · intro y hy
    rw [mem_closedBall_zero_iff] at hy
    by_cases hy0 : y = 0
    · rw [hy0]
      have hx₀_neg : -x₀ ∈ (K : Set E) := hK_sp x₀ hx₀K (-x₀) (norm_neg x₀)
      have hmid : (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • (-x₀) ∈ (K : Set E) :=
        K.convex hx₀K hx₀_neg (by norm_num) (by norm_num) (by norm_num)
      simpa using hmid
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let u : E := (r / ‖y‖) • y
      have hu_norm : ‖u‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg (div_pos hr_pos hy_pos).le,
          div_mul_cancel₀ _ hy_pos.ne']
      have huK : u ∈ (K : Set E) := hK_sp x₀ hx₀K u hu_norm
      have huK_neg : -u ∈ (K : Set E) := hK_sp x₀ hx₀K (-u) (by rw [norm_neg, hu_norm])
      let a : ℝ := (1 + ‖y‖ / r) / 2
      let b : ℝ := (1 - ‖y‖ / r) / 2
      have ha : 0 ≤ a := by positivity
      have hb : 0 ≤ b := by
        have hle : ‖y‖ / r ≤ 1 := (div_le_one hr_pos).mpr hy
        dsimp [b]
        linarith
      have hab : a + b = 1 := by ring
      have hy_comb : a • u + b • (-u) = y := by
        dsimp [a, b, u]
        rw [smul_neg, ← sub_eq_add_neg, smul_smul, smul_smul, ← sub_smul]
        have hcoeff : ((1 + ‖y‖ / r) / 2 * (r / ‖y‖) - (1 - ‖y‖ / r) / 2 * (r / ‖y‖)) = 1 := by
          field_simp [hr_pos.ne', hy_pos.ne']
          ring
        rw [hcoeff, one_smul]
      rw [← hy_comb]
      exact K.convex huK huK_neg ha hb hab

end SpheresAndBallsInner

end Papers.arxiv_2202_04004
