module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Friedberg, "Rodrigues, Olinde: "Des
   lois g\'{e}om\'{e}triques qui r\'{e}gissent les d\'{e}placements d'un syst\`{e}me solide...",
   translation and commentary", arXiv:2211.07787 (v1), https://arxiv.org/abs/2211.07787. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Papers.arxiv_2211_07787.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Composition of Rotations, Couples, and Skew Axes in Rodrigues (1840)

This module formalizes Rodrigues's geometric laws for composing rotations about intersecting,
parallel, and skew axes, couples of parallel rotations, the decomposition of any proper rigid
motion into two rotations, Rodrigues's conjugate-axis and tetrahedral-volume invariant, and
infinitesimal composition laws from `RF.tex`
(`arXiv:2211.07787v1`), under standard Lean axioms.

## Main declarations

* `planeReflection`, `rotLinear_eq_comp_planeReflections`, `rodrigues_dihedral_plane_composition`:
  hyperplane reflection factorization of 3D rotations and Rodrigues's dihedral-plane construction.
* `compHalfCos`, `compHalfVec`, `composition_half_angle_formula`,
  `composition_reverse_order_reflects_axis`, `trace_cyclic_invariant`,
  `trace_reverse_inv_invariant`, `spherical_law_of_sines_rotations`: Euler–Rodrigues half-angle
  composition, order reversal reflection, trace invariants, and the spherical law of sines.
* `hasDerivAt_comp_rotMatrix`, `hasDerivAt_comp_rotLinear_apply`: first-order additive and
  order-independent composition of infinitesimal rotations.
* `comp_parallel_axisRotation_of_sum_ne`, `rotation_couple_eq_translation`,
  `rotation_couple_length_and_angle`, `rotation_couple_angle_eq_half`,
  `rotation_couple_reverse_order_reflects`, `rotation_couple_infinitesimal_deriv`,
  `exists_rotation_couple_eq_translation`, `rotation_couple_comm`: parallel-axis composition and
  finite rotation couples.
* `exists_two_rotation_decomposition_family`, `exists_two_rotation_decomposition`: infinite-family
  decomposition of every proper rigid motion into two pure rotations.
* `axisRotation_comp_translation_eq`, `comp_list_axisRotation_decomp`,
  `comp_list_axisRotation_insert_couple`: composition of finitely many nonintersecting rotations.
* `skew_comp_eq_rel_rot_trans`, `skew_comp_isosceles_equal_inclination`,
  `skew_comp_altitude_formula`, `rodrigues_conjugate_axes_invariant`,
  `tetrahedron_volume_conjugate_invariant`: skew-axis composition, equal-inclination projection,
  and the conjugate-axis / tetrahedron-volume invariant.
* `rigidOfMatrix_mul_decomp`, `hasDerivAt_comp_rigid_curve`: general rigid-motion composition and
  infinitesimal displacement additivity.

## Source correspondence

From `RF.tex` (`arXiv:2211.07787v1`):
* Section 7 (`\eqref{comp}`): two-rotation decomposition statement and tetrahedral volume.
* Section 8: dihedral-plane composition, order reversal, trace invariants, spherical law of sines.
* Section 9: infinitesimal rotation composition.
* Sections 10 and 10.1: parallel axes and couples of parallel rotations.
* Section 11: proof of the general two-rotation decomposition theorem.
* Section 12: arbitrary finite sequences of nonintersecting rotation axes.
* Section 13 (`\eqref{ABeqCprTpr}`, `\eqref{TDS}`, `\eqref{SAB/C}`, `\eqref{Rodprop}`,
  `\eqref{Rodbig}`): two skew axes and derivation of the conjugate invariant.
* Sections 14 and 14.1: composition of general finite and infinitesimal displacements.

## Formalization Notes

The valid parts of the trace invariance commentary in Section 8 (cyclic permutations and full
reversal with inverted angles) are proved here; the counterexample to uninverted reversal of three
rotations and the origin-dependence note for Section 12 are recorded separately in
`README.md#formalization-notes`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2211_07787

/-! ### 1. Plane reflections and dihedral composition of intersecting rotations -/

private theorem cos_eq_two_cos_half_sq_sub_one (θ : ℝ) :
    Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
  have h := Real.cos_two_mul (θ / 2)
  rwa [mul_div_cancel₀ θ two_ne_zero] at h

private theorem one_sub_cos_eq_two_sin_half_sq (θ : ℝ) :
    1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  have h1 := cos_eq_two_cos_half_sq_sub_one θ
  have h2 := Real.sin_sq_add_cos_sq (θ / 2)
  linarith

private theorem sin_eq_two_sin_half_cos_half (θ : ℝ) :
    Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
  have h := Real.sin_two_mul (θ / 2)
  rwa [mul_div_cancel₀ θ two_ne_zero] at h

/-- Orthogonal reflection across the plane `(ℝ ∙ n)ᗮ` normal to `n`. -/
noncomputable def planeReflection (n : E3) : E3 ≃ₗᵢ[ℝ] E3 :=
  (ℝ ∙ n)ᗮ.reflection

/-- Definitional unfolding of `planeReflection`. -/
theorem planeReflection_def (n : E3) : planeReflection n = (ℝ ∙ n)ᗮ.reflection := rfl

/-- Householder formula for reflection across the plane orthogonal to a unit vector `n`. -/
theorem planeReflection_apply {n : E3} (hn : ‖n‖ = 1) (x : E3) :
    planeReflection n x = x - (2 * ⟪n, x⟫_ℝ) • n := by
  have hproj : (ℝ ∙ n).starProjection x = ⟪n, x⟫_ℝ • n := by
    have hmem : ⟪n, x⟫_ℝ • n ∈ (ℝ ∙ n) :=
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self n)
    have horth : x - ⟪n, x⟫_ℝ • n ∈ (ℝ ∙ n)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
      rw [inner_sub_right, inner_smul_right, inner_smul_left, inner_smul_left,
        real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
      simp [mul_comm]
    have hzero : (ℝ ∙ n).starProjection (x - ⟪n, x⟫_ℝ • n) = 0 := by
      have hker : x - ⟪n, x⟫_ℝ • n ∈ (ℝ ∙ n).starProjection.ker := by
        rw [Submodule.ker_starProjection]; exact horth
      exact LinearMap.mem_ker.mp hker
    have hsplit : x = ⟪n, x⟫_ℝ • n + (x - ⟪n, x⟫_ℝ • n) := by abel
    conv_lhs => rw [hsplit]
    rw [map_add, Submodule.starProjection_eq_self_iff.mpr hmem, hzero, add_zero]
  rw [planeReflection_def, Submodule.reflection_orthogonal, LinearIsometryEquiv.trans_apply]
  change -((ℝ ∙ n).reflection x) = x - (2 * ⟪n, x⟫_ℝ) • n
  rw [Submodule.reflection_apply, hproj]
  module

theorem planeReflection_involutive (n : E3) : Function.Involutive (planeReflection n) :=
  Submodule.reflection_involutive (ℝ ∙ n)ᗮ

theorem planeReflection_trans_self (n : E3) :
    (planeReflection n).trans (planeReflection n) = LinearIsometryEquiv.refl ℝ E3 := by
  apply LinearIsometryEquiv.ext; intro x
  exact planeReflection_involutive n x

theorem planeReflection_self (n : E3) : planeReflection n n = -n :=
  Submodule.reflection_orthogonalComplement_singleton_eq_neg n

theorem planeReflection_of_inner_zero {n x : E3} (h : ⟪n, x⟫_ℝ = 0) :
    planeReflection n x = x := by
  rw [planeReflection_def]
  apply Submodule.reflection_mem_subspace_eq_self
  rw [Submodule.mem_orthogonal]
  intro y hy
  rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
  rw [inner_smul_left, RCLike.conj_to_real, h, mul_zero]

private theorem decomp_on_orthonormal_frame {u n : E3} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1)
    (hun : ⟪n, u⟫_ℝ = 0) (x : E3) :
    x = ⟪u, x⟫_ℝ • u + ⟪n, x⟫_ℝ • n + ⟪crossE u n, x⟫_ℝ • crossE u n := by
  have hun' : ⟪u, n⟫_ℝ = 0 := by rwa [real_inner_comm]
  have hw_norm : ‖crossE u n‖ ^ 2 = 1 := by
    rw [norm_crossE_sq, hu, hn, hun']; norm_num
  set v : E3 := x - (⟪u, x⟫_ℝ • u + ⟪n, x⟫_ℝ • n + ⟪crossE u n, x⟫_ℝ • crossE u n)
  have hvu : ⟪u, v⟫_ℝ = 0 := by
    simp only [v, inner_sub_right, inner_add_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hu, hun', inner_self_crossE]; ring
  have hvn : ⟪n, v⟫_ℝ = 0 := by
    simp only [v, inner_sub_right, inner_add_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hn, hun, inner_crossE_self]; ring
  have hvw : ⟪crossE u n, v⟫_ℝ = 0 := by
    simp only [v, inner_sub_right, inner_add_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hw_norm, inner_crossE_left, inner_crossE_right]; ring
  have hcross0 : crossE (crossE u n) v = 0 := by
    rw [crossE_crossE_left, hvu, hvn, zero_smul, zero_smul, sub_zero]
  have hvsq : ‖v‖ ^ 2 = 0 := by
    have h := norm_crossE_sq (crossE u n) v
    rw [hcross0, norm_zero, zero_pow two_ne_zero, hw_norm, one_mul, hvw,
      zero_pow two_ne_zero, sub_zero] at h
    exact h.symm
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hvsq))

/-- Every spatial rotation about a unit axis `u` factors as the composition of two plane
reflections whose normal planes meet along `u` at dihedral angle `θ / 2`. -/
theorem rotLinear_eq_comp_planeReflections {u n : E3} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1)
    (hun : ⟪n, u⟫_ℝ = 0) (θ : ℝ) :
    rotLinear u θ = (planeReflection n).trans (planeReflection (rotLinear u (θ / 2) n)) := by
  have hun' : ⟪u, n⟫_ℝ = 0 := by rwa [real_inner_comm]
  set n' : E3 := rotLinear u (θ / 2) n
  have hn' : ‖n'‖ = 1 := by simpa [n'] using (rotLinear u (θ / 2)).norm_map n |>.trans hn
  have hn'_eq : n' = Real.cos (θ / 2) • n + Real.sin (θ / 2) • crossE u n := by
    simp [n', rotLinear_apply hu, hun']
  have hn'u : ⟪n', u⟫_ℝ = 0 := by rw [rotLinear_inner_axis hu, hun]
  have hw_norm : ‖crossE u n‖ ^ 2 = 1 := by rw [norm_crossE_sq, hu, hn, hun']; norm_num
  have huw : crossE u (crossE u n) = -n := by
    rw [crossE_crossE, hun', real_inner_self_eq_norm_sq, hu]; simp
  have h_on_u : rotLinear u θ u = planeReflection n' (planeReflection n u) := by
    rw [rotLinear_self hu, planeReflection_of_inner_zero hun, planeReflection_of_inner_zero hn'u]
  have h_on_n : rotLinear u θ n = planeReflection n' (planeReflection n n) := by
    rw [rotLinear_apply hu, hun', mul_zero, zero_smul, add_zero, planeReflection_self,
      planeReflection_apply hn', inner_neg_right, hn'_eq]
    have hinner : ⟪Real.cos (θ / 2) • n + Real.sin (θ / 2) • crossE u n, n⟫_ℝ =
        Real.cos (θ / 2) := by
      simp [inner_add_left, inner_smul_left, hn, inner_crossE_right]
    rw [hinner, cos_eq_two_cos_half_sq_sub_one θ, sin_eq_two_sin_half_cos_half θ]
    module
  have h_on_w :
      rotLinear u θ (crossE u n) = planeReflection n' (planeReflection n (crossE u n)) := by
    rw [rotLinear_apply hu, inner_self_crossE, mul_zero, zero_smul, add_zero, huw,
      planeReflection_of_inner_zero (inner_crossE_self u n), planeReflection_apply hn', hn'_eq]
    have hinner : ⟪Real.cos (θ / 2) • n + Real.sin (θ / 2) • crossE u n, crossE u n⟫_ℝ =
        Real.sin (θ / 2) := by
      simp [inner_add_left, inner_smul_left, hw_norm, inner_crossE_self]
    have hcos' : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      linarith [one_sub_cos_eq_two_sin_half_sq θ]
    rw [hinner, hcos', sin_eq_two_sin_half_cos_half θ]
    module
  apply LinearIsometryEquiv.ext; intro x
  rw [decomp_on_orthonormal_frame hu hn hun x]
  simp only [LinearIsometryEquiv.trans_apply, map_add, map_smul, h_on_u, h_on_n, h_on_w]

/-- Half-angle cosine parameter `cos(θ_A/2) cos(θ_B/2) - sin(θ_A/2) sin(θ_B/2) ⟪u_A, u_B⟫` for
the composition of rotation `(u_A, θ_A)` followed by `(u_B, θ_B)`. -/
noncomputable def compHalfCos (u_A u_B : E3) (θ_A θ_B : ℝ) : ℝ :=
  Real.cos (θ_A / 2) * Real.cos (θ_B / 2) -
    Real.sin (θ_A / 2) * Real.sin (θ_B / 2) * ⟪u_A, u_B⟫_ℝ

/-- Definitional unfolding of `compHalfCos`. -/
theorem compHalfCos_def (u_A u_B : E3) (θ_A θ_B : ℝ) :
    compHalfCos u_A u_B θ_A θ_B =
      Real.cos (θ_A / 2) * Real.cos (θ_B / 2) -
        Real.sin (θ_A / 2) * Real.sin (θ_B / 2) * ⟪u_A, u_B⟫_ℝ := rfl

/-- Half-angle Euler–Rodrigues vector for composing `(u_A, θ_A)` followed by `(u_B, θ_B)`. -/
noncomputable def compHalfVec (u_A u_B : E3) (θ_A θ_B : ℝ) : E3 :=
  (Real.sin (θ_A / 2) * Real.cos (θ_B / 2)) • u_A +
    (Real.cos (θ_A / 2) * Real.sin (θ_B / 2)) • u_B +
    (Real.sin (θ_A / 2) * Real.sin (θ_B / 2)) • crossE u_B u_A

/-- Definitional unfolding of `compHalfVec`. -/
theorem compHalfVec_def (u_A u_B : E3) (θ_A θ_B : ℝ) :
    compHalfVec u_A u_B θ_A θ_B =
      (Real.sin (θ_A / 2) * Real.cos (θ_B / 2)) • u_A +
        (Real.cos (θ_A / 2) * Real.sin (θ_B / 2)) • u_B +
        (Real.sin (θ_A / 2) * Real.sin (θ_B / 2)) • crossE u_B u_A := rfl

/-- Rodrigues's dihedral-plane composition of two intersecting rotations: factoring each rotation
through the common plane `P_AB` cancels the middle reflection, determines the fixed axis as the
intersection of the tilted planes `P_AC` and `P_BC`, and equates the dihedral angle between `P_AC`
and `P_BC` to half the resultant rotation angle. -/
theorem rodrigues_dihedral_plane_composition {u_A u_B : E3} (huA : ‖u_A‖ = 1) (huB : ‖u_B‖ = 1)
    (hAB : crossE u_A u_B ≠ 0) (θ_A θ_B : ℝ) :
    let n_AB : E3 := ‖crossE u_A u_B‖⁻¹ • crossE u_A u_B
    let n_AC : E3 := rotLinear u_A (-θ_A / 2) n_AB
    let n_BC : E3 := rotLinear u_B (θ_B / 2) n_AB
    rotLinear u_A θ_A = (planeReflection n_AC).trans (planeReflection n_AB) ∧
    rotLinear u_B θ_B = (planeReflection n_AB).trans (planeReflection n_BC) ∧
    (rotLinear u_A θ_A).trans (rotLinear u_B θ_B) =
      (planeReflection n_AC).trans (planeReflection n_BC) ∧
    (∀ v : E3, ⟪n_AC, v⟫_ℝ = 0 → ⟪n_BC, v⟫_ℝ = 0 →
      rotLinear u_A θ_A v = planeReflection n_AB v ∧
      rotLinear u_B θ_B (rotLinear u_A θ_A v) = v) ∧
    ⟪n_AC, n_BC⟫_ℝ = compHalfCos u_A u_B θ_A θ_B ∧
    crossE n_AC n_BC = compHalfVec u_A u_B θ_A θ_B ∧
    rotLinear u_B θ_B (rotLinear u_A θ_A u_A) = planeReflection n_BC u_A := by
  intro n_AB n_AC n_BC
  have hnorm_pos : 0 < ‖crossE u_A u_B‖ := norm_pos_iff.mpr hAB
  have hnAB : ‖n_AB‖ = 1 := by
    simp only [n_AB, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hnorm_pos.ne'
  have hnAB_uA : ⟪n_AB, u_A⟫_ℝ = 0 := by simp [n_AB, inner_smul_left, inner_crossE_left]
  have hnAB_uB : ⟪n_AB, u_B⟫_ℝ = 0 := by simp [n_AB, inner_smul_left, inner_crossE_right]
  have huA_nAB : ⟪u_A, n_AB⟫_ℝ = 0 := by rwa [real_inner_comm]
  have huB_nAB : ⟪u_B, n_AB⟫_ℝ = 0 := by rwa [real_inner_comm]
  have hnAC : ‖n_AC‖ = 1 := by
    simpa [n_AC] using (rotLinear u_A (-θ_A / 2)).norm_map n_AB |>.trans hnAB
  have hnAC_uA : ⟪n_AC, u_A⟫_ℝ = 0 := by rw [rotLinear_inner_axis huA, hnAB_uA]
  have hrot_nAC : rotLinear u_A (θ_A / 2) n_AC = n_AB := by
    change ((rotLinear u_A (-θ_A / 2)).trans (rotLinear u_A (θ_A / 2))) n_AB = n_AB
    rw [← rotLinear_add, show θ_A / 2 + -θ_A / 2 = 0 by ring, rotLinear_zero]; rfl
  have hA : rotLinear u_A θ_A = (planeReflection n_AC).trans (planeReflection n_AB) := by
    have h := rotLinear_eq_comp_planeReflections huA hnAC hnAC_uA θ_A; rwa [hrot_nAC] at h
  have hB : rotLinear u_B θ_B = (planeReflection n_AB).trans (planeReflection n_BC) :=
    rotLinear_eq_comp_planeReflections huB hnAB hnAB_uB θ_B
  have hcomp : (rotLinear u_A θ_A).trans (rotLinear u_B θ_B) =
      (planeReflection n_AC).trans (planeReflection n_BC) := by
    apply LinearIsometryEquiv.ext; intro x
    rw [hA, hB]
    exact congrArg (planeReflection n_BC)
      (planeReflection_involutive n_AB (planeReflection n_AC x))
  have hfix : ∀ v : E3, ⟪n_AC, v⟫_ℝ = 0 → ⟪n_BC, v⟫_ℝ = 0 →
      rotLinear u_A θ_A v = planeReflection n_AB v ∧
      rotLinear u_B θ_B (rotLinear u_A θ_A v) = v := by
    intro v hvAC hvBC
    refine ⟨by rw [hA, LinearIsometryEquiv.trans_apply, planeReflection_of_inner_zero hvAC], ?_⟩
    have hc := congrArg (fun L : E3 ≃ₗᵢ[ℝ] E3 ↦ L v) hcomp
    simpa [LinearIsometryEquiv.trans_apply, planeReflection_of_inner_zero hvAC,
      planeReflection_of_inner_zero hvBC] using hc
  have hnAC_eq : n_AC = Real.cos (θ_A / 2) • n_AB - Real.sin (θ_A / 2) • crossE u_A n_AB := by
    have harg : n_AC = rotLinear u_A (-(θ_A / 2)) n_AB :=
      congrArg (fun t ↦ rotLinear u_A t n_AB) (by ring)
    rw [harg, rotLinear_apply huA, Real.cos_neg, Real.sin_neg, huA_nAB, mul_zero, zero_smul,
      add_zero, neg_smul, sub_eq_add_neg]
  have hnBC_eq : n_BC = Real.cos (θ_B / 2) • n_AB + Real.sin (θ_B / 2) • crossE u_B n_AB := by
    rw [show n_BC = rotLinear u_B (θ_B / 2) n_AB from rfl, rotLinear_apply huB, huB_nAB,
      mul_zero, zero_smul, add_zero]
  have hinner_nAC_nBC : ⟪n_AC, n_BC⟫_ℝ = compHalfCos u_A u_B θ_A θ_B := by
    rw [hnAC_eq, hnBC_eq, compHalfCos_def]
    simp only [inner_sub_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hnAB, one_pow, inner_crossE_self,
      inner_crossE_right, inner_crossE_crossE, huA_nAB, hnAB_uB]
    ring
  have hcross_nAC_nBC : crossE n_AC n_BC = compHalfVec u_A u_B θ_A θ_B := by
    have hc1 : crossE n_AB (crossE u_B n_AB) = u_B := by
      rw [crossE_crossE, real_inner_self_eq_norm_sq, hnAB, one_pow, one_smul, hnAB_uB, zero_smul,
        sub_zero]
    have hc2 : crossE (crossE u_A n_AB) n_AB = -u_A := by
      rw [crossE_crossE_left, huA_nAB, zero_smul, real_inner_self_eq_norm_sq, hnAB, one_pow,
        one_smul, zero_sub]
    have htri : ⟪crossE u_A n_AB, u_B⟫_ℝ = -‖crossE u_A u_B‖ := by
      rw [real_inner_comm, triple_product_crossE, triple_product_crossE, crossE_anticomm u_B u_A,
        inner_neg_right]
      simp only [n_AB, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      field_simp [hnorm_pos.ne']
    have hc3 : crossE (crossE u_A n_AB) (crossE u_B n_AB) = crossE u_A u_B := by
      rw [crossE_crossE, inner_crossE_right, zero_smul, zero_sub, htri, neg_smul, neg_neg]
      simp only [n_AB, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
    rw [hnAC_eq, hnBC_eq, compHalfVec_def, crossE_sub_left, crossE_add_right, crossE_add_right,
      crossE_smul_left, crossE_smul_right, crossE_self, smul_zero, smul_zero, zero_add,
      crossE_smul_left, crossE_smul_right, hc1, crossE_smul_left, crossE_smul_right, hc2,
      crossE_smul_left, crossE_smul_right, hc3, crossE_anticomm u_B u_A]
    module
  have huA_img : rotLinear u_B θ_B (rotLinear u_A θ_A u_A) = planeReflection n_BC u_A := by
    have hc := congrArg (fun L : E3 ≃ₗᵢ[ℝ] E3 ↦ L u_A) hcomp
    simpa [LinearIsometryEquiv.trans_apply, planeReflection_of_inner_zero hnAC_uA] using hc
  exact ⟨hA, hB, hcomp, hfix, hinner_nAC_nBC, hcross_nAC_nBC, huA_img⟩

/-! ### 2. Euler–Rodrigues half-angle composition, trace invariants, and spherical law of sines -/

private noncomputable def rotQuat (u : E3) (θ : ℝ) : Quaternion ℝ :=
  ⟨Real.cos (θ / 2), -Real.sin (θ / 2) * u 0, -Real.sin (θ / 2) * u 1, -Real.sin (θ / 2) * u 2⟩

private theorem rotQuat_normSq {u : E3} (hu : ‖u‖ = 1) (θ : ℝ) : (rotQuat u θ).normSq = 1 := by
  have hu' : ofE3 u ⬝ᵥ ofE3 u = 1 := norm_eq_one_iff_dotProduct_self.mp hu
  rw [Quaternion.normSq_eq_re_sq_add_dotProduct_imVec]
  simp only [rotQuat, Quaternion.imVec_def, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  simp only [dotProduct, Fin.sum_univ_three, ofE3_apply] at hu'
  have hsc := Real.sin_sq_add_cos_sq (θ / 2)
  nlinarith

private theorem toSO3_rotQuat {u : E3} (hu : ‖u‖ = 1) (θ : ℝ) :
    (rotQuat u θ).toSO3 = rotMatrix (ofE3 u) θ := by
  have hu' : ofE3 u ⬝ᵥ ofE3 u = 1 := norm_eq_one_iff_dotProduct_self.mp hu
  have hq : rotQuat u θ =
      ⟨Real.cos (-θ / 2), Real.sin (-θ / 2) * ofE3 u 0,
        Real.sin (-θ / 2) * ofE3 u 1, Real.sin (-θ / 2) * ofE3 u 2⟩ := by
    have hneg : -θ / 2 = -(θ / 2) := by ring
    ext <;> simp [rotQuat, hneg]
  rw [hq, Quaternion.toSO3_cos_sin_half hu' (-θ), rotMatrix_def]
  simp [neg_smul]

private theorem rotQuat_mul (u_A u_B : E3) (θ_A θ_B : ℝ) :
    rotQuat u_A θ_A * rotQuat u_B θ_B =
      ⟨compHalfCos u_A u_B θ_A θ_B,
        -(compHalfVec u_A u_B θ_A θ_B) 0,
        -(compHalfVec u_A u_B θ_A θ_B) 1,
        -(compHalfVec u_A u_B θ_A θ_B) 2⟩ := by
  ext
  · simp only [Quaternion.re_mul, rotQuat, compHalfCos_def, inner_eq_dotProduct, dotProduct,
      Fin.sum_univ_three, ofE3_apply]; ring
  · simp only [Quaternion.imI_mul, rotQuat, compHalfVec_def, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, crossE_def, toE3_apply, ofE3_apply, crossProduct, LinearMap.mk₂_apply,
      Matrix.cons_val_zero]; ring
  · simp only [Quaternion.imJ_mul, rotQuat, compHalfVec_def, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, crossE_def, toE3_apply, ofE3_apply, crossProduct, LinearMap.mk₂_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  · simp only [Quaternion.imK_mul, rotQuat, compHalfVec_def, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, crossE_def, toE3_apply, ofE3_apply, crossProduct, LinearMap.mk₂_apply,
      Matrix.cons_val]; ring

/-- Normalization identity `c_C² + ‖v_C‖² = 1` for the Euler–Rodrigues composition parameters. -/
theorem compHalfCos_sq_add_norm_sq_compHalfVec {u_A u_B : E3} (huA : ‖u_A‖ = 1) (huB : ‖u_B‖ = 1)
    (θ_A θ_B : ℝ) :
    compHalfCos u_A u_B θ_A θ_B ^ 2 + ‖compHalfVec u_A u_B θ_A θ_B‖ ^ 2 = 1 := by
  have h1 : (rotQuat u_A θ_A * rotQuat u_B θ_B).normSq = 1 := by
    rw [map_mul, rotQuat_normSq huA, rotQuat_normSq huB, mul_one]
  rw [rotQuat_mul, Quaternion.normSq_eq_re_sq_add_dotProduct_imVec] at h1
  rw [norm_sq_eq_dotProduct_self]
  simp only [Quaternion.imVec_def, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, ofE3_apply] at h1 ⊢
  linarith

/-- Euler–Rodrigues half-angle composition formula for `SO(3)` rotation matrices. -/
theorem composition_half_angle_formula {u_A u_B : E3} (huA : ‖u_A‖ = 1) (huB : ‖u_B‖ = 1)
    (θ_A θ_B θ_C : ℝ) (hv : compHalfVec u_A u_B θ_A θ_B ≠ 0)
    (hcos : Real.cos (θ_C / 2) = compHalfCos u_A u_B θ_A θ_B)
    (hsin : Real.sin (θ_C / 2) = ‖compHalfVec u_A u_B θ_A θ_B‖) :
    rotMatrix (ofE3 u_B) θ_B * rotMatrix (ofE3 u_A) θ_A =
      rotMatrix (ofE3 (‖compHalfVec u_A u_B θ_A θ_B‖⁻¹ • compHalfVec u_A u_B θ_A θ_B)) θ_C := by
  set v_C := compHalfVec u_A u_B θ_A θ_B
  set u_C := ‖v_C‖⁻¹ • v_C
  have hnorm_pos : 0 < ‖v_C‖ := norm_pos_iff.mpr hv
  have huC : ‖u_C‖ = 1 := by
    simp only [u_C, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hnorm_pos.ne'
  have hqC : rotQuat u_C θ_C = rotQuat u_A θ_A * rotQuat u_B θ_B := by
    rw [rotQuat_mul]
    ext
    · simp [rotQuat, hcos]
    · simp only [rotQuat, u_C, PiLp.smul_apply, smul_eq_mul, hsin]
      field_simp [hnorm_pos.ne']; rfl
    · simp only [rotQuat, u_C, PiLp.smul_apply, smul_eq_mul, hsin]
      field_simp [hnorm_pos.ne']; rfl
    · simp only [rotQuat, u_C, PiLp.smul_apply, smul_eq_mul, hsin]
      field_simp [hnorm_pos.ne']; rfl
  rw [← toSO3_rotQuat huA, ← toSO3_rotQuat huB, ← toSO3_rotQuat huC, hqC,
    Quaternion.toSO3_mul_of_normSq_eq_one (rotQuat_normSq huA θ_A) (rotQuat_normSq huB θ_B)]

/-- Linear-isometry form of the Euler–Rodrigues half-angle composition formula. -/
theorem composition_half_angle_rotLinear {u_A u_B : E3} (huA : ‖u_A‖ = 1) (huB : ‖u_B‖ = 1)
    (θ_A θ_B θ_C : ℝ) (hv : compHalfVec u_A u_B θ_A θ_B ≠ 0)
    (hcos : Real.cos (θ_C / 2) = compHalfCos u_A u_B θ_A θ_B)
    (hsin : Real.sin (θ_C / 2) = ‖compHalfVec u_A u_B θ_A θ_B‖) :
    (rotLinear u_A θ_A).trans (rotLinear u_B θ_B) =
      rotLinear (‖compHalfVec u_A u_B θ_A θ_B‖⁻¹ • compHalfVec u_A u_B θ_A θ_B) θ_C := by
  apply LinearIsometryEquiv.ext; intro x
  apply ofE3.injective
  simp only [LinearIsometryEquiv.trans_apply, rotLinear_def, ofE3_matrixToLinear,
    Matrix.mulVec_mulVec, composition_half_angle_formula huA huB θ_A θ_B θ_C hv hcos hsin]

/-- When the Euler–Rodrigues composition vector vanishes, the composite rotation is `1`. -/
theorem composition_eq_one_of_compHalfVec_eq_zero {u_A u_B : E3} (huA : ‖u_A‖ = 1)
    (huB : ‖u_B‖ = 1) (θ_A θ_B : ℝ) (hv : compHalfVec u_A u_B θ_A θ_B = 0) :
    rotMatrix (ofE3 u_B) θ_B * rotMatrix (ofE3 u_A) θ_A = 1 := by
  rw [← toSO3_rotQuat huA, ← toSO3_rotQuat huB,
    ← Quaternion.toSO3_mul_of_normSq_eq_one (rotQuat_normSq huA θ_A) (rotQuat_normSq huB θ_B),
    rotQuat_mul, hv]
  have hcoe : (⟨compHalfCos u_A u_B θ_A θ_B, -(0 : E3) 0, -(0 : E3) 1, -(0 : E3) 2⟩ :
      Quaternion ℝ) = (compHalfCos u_A u_B θ_A θ_B : Quaternion ℝ) := by
    ext <;> simp
  rw [hcoe, Quaternion.toSO3_coe]

/-- Reversing the order of two rotations preserves trace and half-angle cosine while reflecting
the resultant axis vector across the plane spanned by the two axes. -/
theorem composition_reverse_order_reflects_axis {u_A u_B : E3} (hAB : crossE u_A u_B ≠ 0)
    (θ_A θ_B : ℝ) :
    let n_AB : E3 := ‖crossE u_A u_B‖⁻¹ • crossE u_A u_B
    (rotMatrix (ofE3 u_A) θ_A * rotMatrix (ofE3 u_B) θ_B).trace =
      (rotMatrix (ofE3 u_B) θ_B * rotMatrix (ofE3 u_A) θ_A).trace ∧
    compHalfCos u_B u_A θ_B θ_A = compHalfCos u_A u_B θ_A θ_B ∧
    planeReflection n_AB (compHalfVec u_A u_B θ_A θ_B) = compHalfVec u_B u_A θ_B θ_A := by
  intro n_AB
  have htr : (rotMatrix (ofE3 u_A) θ_A * rotMatrix (ofE3 u_B) θ_B).trace =
      (rotMatrix (ofE3 u_B) θ_B * rotMatrix (ofE3 u_A) θ_A).trace :=
    Matrix.trace_mul_comm _ _
  have hcos : compHalfCos u_B u_A θ_B θ_A = compHalfCos u_A u_B θ_A θ_B := by
    rw [compHalfCos_def, compHalfCos_def, real_inner_comm u_B u_A]; ring
  have hnorm_pos : 0 < ‖crossE u_A u_B‖ := norm_pos_iff.mpr hAB
  have huA_orth : ⟪n_AB, u_A⟫_ℝ = 0 := by simp [n_AB, inner_smul_left, inner_crossE_left]
  have huB_orth : ⟪n_AB, u_B⟫_ℝ = 0 := by simp [n_AB, inner_smul_left, inner_crossE_right]
  have hcross_eq : crossE u_B u_A = (-‖crossE u_A u_B‖) • n_AB := by
    rw [crossE_anticomm]
    simp only [n_AB, smul_smul, neg_mul, mul_inv_cancel₀ hnorm_pos.ne', neg_smul, one_smul]
  have hrefl : planeReflection n_AB (compHalfVec u_A u_B θ_A θ_B) =
      compHalfVec u_B u_A θ_B θ_A := by
    rw [compHalfVec_def, compHalfVec_def, map_add, map_add, map_smul, map_smul, map_smul,
      planeReflection_of_inner_zero huA_orth, planeReflection_of_inner_zero huB_orth,
      hcross_eq, map_smul, planeReflection_self, smul_neg, neg_smul, neg_neg]
    have hpos : ‖crossE u_A u_B‖ • n_AB = crossE u_A u_B := by
      simp only [n_AB, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
    rw [hpos]
    module
  exact ⟨htr, hcos, hrefl⟩

/-- Cyclic permutations of a product of `3 × 3` matrices preserve the trace. -/
theorem trace_cyclic_invariant (l₁ l₂ : List (Matrix (Fin 3) (Fin 3) ℝ)) :
    (l₁ ++ l₂).prod.trace = (l₂ ++ l₁).prod.trace := by
  rw [List.prod_append, List.prod_append, Matrix.trace_mul_comm]

/-- Reversing a product of `3 × 3` matrices while transposing each factor (inverting rotation
angles in `SO(3)`) preserves the trace. -/
theorem trace_reverse_inv_invariant (l : List (Matrix (Fin 3) (Fin 3) ℝ)) :
    (l.reverse.map Matrix.transpose).prod.trace = l.prod.trace := by
  have hprod : ∀ m : List (Matrix (Fin 3) (Fin 3) ℝ),
      (m.reverse.map Matrix.transpose).prod = m.prodᵀ := by
    intro m
    induction m with
    | nil => simp
    | cons a t ih =>
      rw [List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, ih, List.prod_cons, Matrix.transpose_mul]
  rw [hprod, Matrix.trace_transpose]

/-- Norm of the cross product of two unit vectors equals the sine of the angle between them. -/
theorem norm_crossE_eq_sin_angle {x y : E3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖crossE x y‖ = Real.sin (InnerProductGeometry.angle x y) := by
  have hcos : Real.cos (InnerProductGeometry.angle x y) = ⟪x, y⟫_ℝ := by
    rw [InnerProductGeometry.cos_angle, hx, hy, mul_one, div_one]
  have hsin_nn : 0 ≤ Real.sin (InnerProductGeometry.angle x y) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (InnerProductGeometry.angle_nonneg x y) (InnerProductGeometry.angle_le_pi x y)
  have hsq : ‖crossE x y‖ ^ 2 = Real.sin (InnerProductGeometry.angle x y) ^ 2 := by
    rw [norm_crossE_sq, hx, hy, one_pow, mul_one, ← hcos, Real.sin_sq]
  have hnn : 0 ≤ ‖crossE x y‖ := norm_nonneg _
  nlinarith

/-- Spherical law of sines for composing two rotations: cross-product form. -/
theorem spherical_law_of_sines_rotations {u_A u_B : E3} (huA : ‖u_A‖ = 1) (huB : ‖u_B‖ = 1)
    (θ_A θ_B : ℝ) (hv : compHalfVec u_A u_B θ_A θ_B ≠ 0) :
    let v_C := compHalfVec u_A u_B θ_A θ_B
    let u_C := ‖v_C‖⁻¹ • v_C
    ‖crossE u_B u_C‖ * ‖v_C‖ = |Real.sin (θ_A / 2)| * ‖crossE u_A u_B‖ ∧
    ‖crossE u_A u_C‖ * ‖v_C‖ = |Real.sin (θ_B / 2)| * ‖crossE u_A u_B‖ := by
  intro v_C u_C
  have hnorm_pos : 0 < ‖v_C‖ := norm_pos_iff.mpr hv
  have h1 : crossE u_B v_C = Real.sin (θ_A / 2) • rotLinear u_B (θ_B / 2) (crossE u_B u_A) := by
    rw [rotLinear_apply huB, inner_self_crossE, mul_zero, zero_smul, add_zero]
    simp only [v_C, compHalfVec_def, crossE_add_right, crossE_smul_right, crossE_self,
      smul_zero, add_zero]
    module
  have h2 : crossE u_A v_C = Real.sin (θ_B / 2) • rotLinear u_A (-θ_A / 2) (crossE u_A u_B) := by
    rw [show -θ_A / 2 = -(θ_A / 2) by ring, rotLinear_apply huA, inner_self_crossE, mul_zero,
      zero_smul, add_zero, Real.cos_neg, Real.sin_neg]
    simp only [v_C, compHalfVec_def, crossE_add_right, crossE_smul_right, crossE_self,
      smul_zero, zero_add, crossE_anticomm u_B u_A, crossE_neg_right]
    module
  refine ⟨?_, ?_⟩
  · have hnorm : ‖crossE u_B v_C‖ = |Real.sin (θ_A / 2)| * ‖crossE u_A u_B‖ := by
      rw [h1, norm_smul, Real.norm_eq_abs, (rotLinear u_B (θ_B / 2)).norm_map,
        crossE_anticomm u_B u_A, norm_neg]
    calc
      ‖crossE u_B u_C‖ * ‖v_C‖ = (‖v_C‖⁻¹ * ‖crossE u_B v_C‖) * ‖v_C‖ := by
        simp [u_C, crossE_smul_right, norm_smul]
      _ = ‖crossE u_B v_C‖ := by field_simp [hnorm_pos.ne']
      _ = |Real.sin (θ_A / 2)| * ‖crossE u_A u_B‖ := hnorm
  · have hnorm : ‖crossE u_A v_C‖ = |Real.sin (θ_B / 2)| * ‖crossE u_A u_B‖ := by
      rw [h2, norm_smul, Real.norm_eq_abs, (rotLinear u_A (-θ_A / 2)).norm_map]
    calc
      ‖crossE u_A u_C‖ * ‖v_C‖ = (‖v_C‖⁻¹ * ‖crossE u_A v_C‖) * ‖v_C‖ := by
        simp [u_C, crossE_smul_right, norm_smul]
      _ = ‖crossE u_A v_C‖ := by field_simp [hnorm_pos.ne']
      _ = |Real.sin (θ_B / 2)| * ‖crossE u_A u_B‖ := hnorm

/-- Spherical law of sines for composing two rotations using unoriented axis angles. -/
theorem spherical_law_of_sines_angle_form {u_A u_B : E3} (huA : ‖u_A‖ = 1) (huB : ‖u_B‖ = 1)
    (θ_A θ_B : ℝ) (hv : compHalfVec u_A u_B θ_A θ_B ≠ 0) :
    let v_C := compHalfVec u_A u_B θ_A θ_B
    let u_C := ‖v_C‖⁻¹ • v_C
    Real.sin (InnerProductGeometry.angle u_B u_C) * ‖v_C‖ =
      |Real.sin (θ_A / 2)| * Real.sin (InnerProductGeometry.angle u_A u_B) ∧
    Real.sin (InnerProductGeometry.angle u_A u_C) * ‖v_C‖ =
      |Real.sin (θ_B / 2)| * Real.sin (InnerProductGeometry.angle u_A u_B) := by
  intro v_C u_C
  have huC : ‖u_C‖ = 1 := by
    simp only [u_C, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  have h := spherical_law_of_sines_rotations huA huB θ_A θ_B hv
  dsimp only at h
  rwa [norm_crossE_eq_sin_angle huB huC, norm_crossE_eq_sin_angle huA huC,
    norm_crossE_eq_sin_angle huA huB] at h

/-! ### 3. Infinitesimal rotation composition -/

private theorem hasDerivAt_E3_of_coord {f : ℝ → E3} {f' : E3} {t : ℝ}
    (hf : ∀ i : Fin 3, HasDerivAt (fun ε ↦ f ε i) (f' i) t) :
    HasDerivAt f f' t := by
  have h := toE3.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr hf)
  have hfun : (toE3.toContinuousLinearMap ∘ fun ε i ↦ f ε i) = f := by
    ext ε i; rfl
  have hval : toE3.toContinuousLinearMap (fun i ↦ f' i) = f' := by
    ext i; rfl
  rwa [hfun, hval] at h

/-- Derivative at `0` of the one-parameter rotation-matrix curve `rotMatrix u (ε * θ)`. -/
theorem hasDerivAt_rotMatrix (u : Fin 3 → ℝ) (θ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ rotMatrix u (ε * θ))
      (TauCeti.crossProductMatrix ℝ (θ • u)) 0 := by
  by_cases hu : u = 0
  · subst hu
    refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    have hfun : (fun ε : ℝ ↦ rotMatrix 0 (ε * θ) i j) =
        fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      ext ε; simp [rotMatrix_def]
    rw [hfun, smul_zero, map_zero, Matrix.zero_apply]
    exact hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
  · set r : ℝ := ‖toE3 u‖
    have hr : 0 < r := norm_pos_iff.mpr fun h0 ↦ hu (by simpa using congrArg ofE3 h0)
    set n : Fin 3 → ℝ := r⁻¹ • u
    have hn : n ⬝ᵥ n = 1 := by
      have hsq : u ⬝ᵥ u = r ^ 2 := by simpa [r] using (norm_sq_eq_dotProduct_self (toE3 u)).symm
      simp only [n, dotProduct, Pi.smul_apply, smul_eq_mul]
      have hfac : ∑ i : Fin 3, r⁻¹ * u i * (r⁻¹ * u i) = (r⁻¹) ^ 2 * (u ⬝ᵥ u) := by
        simp only [dotProduct, Fin.sum_univ_three]; ring
      rw [hfac, hsq]; field_simp [hr.ne']
    have hu_eq : r • n = u := by simp [n, smul_smul, mul_inv_cancel₀ hr.ne']
    set K : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.crossProductMatrix ℝ n
    have hrot : ∀ ε : ℝ, rotMatrix u (ε * θ) =
        1 + Real.sin (ε * (θ * r)) • K + (1 - Real.cos (ε * (θ * r))) • K ^ 2 := by
      intro ε
      rw [rotMatrix_def, ← hu_eq, map_smul, smul_smul, show ε * θ * r = ε * (θ * r) by ring]
      exact Matrix.exp_smul_crossProductMatrix_of_unit hn (ε * (θ * r))
    refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    have hfun : (fun ε : ℝ ↦ rotMatrix u (ε * θ) i j) = fun ε : ℝ ↦
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + Real.sin (ε * (θ * r)) * K i j +
          (1 - Real.cos (ε * (θ * r))) * (K ^ 2) i j := by
      ext ε; simp [hrot ε]
    rw [hfun]
    have hlin : HasDerivAt (fun ε : ℝ ↦ ε * (θ * r)) (θ * r) 0 := hasDerivAt_mul_const (θ * r)
    have hdsin : HasDerivAt (fun ε : ℝ ↦ Real.sin (ε * (θ * r))) (θ * r) 0 := by
      have h := (Real.hasDerivAt_sin (0 * (θ * r))).comp (0 : ℝ) hlin
      have hval_sin : Real.cos (0 * (θ * r)) * (θ * r) = θ * r := by simp
      rwa [hval_sin] at h
    have hdcos : HasDerivAt (fun ε : ℝ ↦ 1 - Real.cos (ε * (θ * r))) 0 0 := by
      have h := ((Real.hasDerivAt_cos (0 * (θ * r))).comp (0 : ℝ) hlin).const_sub (1 : ℝ)
      have hval_cos : -(-Real.sin (0 * (θ * r)) * (θ * r)) = 0 := by simp
      rwa [hval_cos] at h
    have hsum := ((hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)).fun_add
      (hdsin.mul_const (K i j))).fun_add (hdcos.mul_const ((K ^ 2) i j))
    have hval : 0 + θ * r * K i j + 0 * (K ^ 2) i j =
        TauCeti.crossProductMatrix ℝ (θ • u) i j := by
      rw [← hu_eq, smul_smul, map_smul]; simp [K]
    rwa [hval] at hsum

/-- Infinitesimal composition of two rotations is additive and order-independent. -/
theorem hasDerivAt_comp_rotMatrix (u_A u_B : Fin 3 → ℝ) (θ_A θ_B : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ rotMatrix u_B (ε * θ_B) * rotMatrix u_A (ε * θ_A))
      (TauCeti.crossProductMatrix ℝ (θ_A • u_A + θ_B • u_B)) 0 := by
  have hdB := hasDerivAt_rotMatrix u_B θ_B
  have hdA := hasDerivAt_rotMatrix u_A θ_A
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  have hfun : (fun ε : ℝ ↦ (rotMatrix u_B (ε * θ_B) * rotMatrix u_A (ε * θ_A)) i j) =
      fun ε : ℝ ↦ ∑ k : Fin 3, rotMatrix u_B (ε * θ_B) i k * rotMatrix u_A (ε * θ_A) k j := by
    ext ε; rfl
  rw [hfun]
  have hsum : HasDerivAt
      (fun ε : ℝ ↦ ∑ k : Fin 3, rotMatrix u_B (ε * θ_B) i k * rotMatrix u_A (ε * θ_A) k j)
      (∑ k : Fin 3,
        (TauCeti.crossProductMatrix ℝ (θ_B • u_B) i k * rotMatrix u_A (0 * θ_A) k j +
          rotMatrix u_B (0 * θ_B) i k * TauCeti.crossProductMatrix ℝ (θ_A • u_A) k j)) 0 := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    exact ((hasDerivAt_pi.mp ((hasDerivAt_pi.mp hdB) i)) k).fun_mul
      ((hasDerivAt_pi.mp ((hasDerivAt_pi.mp hdA) k)) j)
  have hval : ∑ k : Fin 3,
      (TauCeti.crossProductMatrix ℝ (θ_B • u_B) i k * rotMatrix u_A (0 * θ_A) k j +
        rotMatrix u_B (0 * θ_B) i k * TauCeti.crossProductMatrix ℝ (θ_A • u_A) k j) =
      TauCeti.crossProductMatrix ℝ (θ_A • u_A + θ_B • u_B) i j := by
    simp only [zero_mul, rotMatrix_zero, Finset.sum_add_distrib]
    change (TauCeti.crossProductMatrix ℝ (θ_B • u_B) * (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j +
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) * TauCeti.crossProductMatrix ℝ (θ_A • u_A)) i j = _
    rw [Matrix.mul_one, Matrix.one_mul, map_add, Matrix.add_apply, add_comm]
  rwa [hval] at hsum

/-- First-order velocity field of composing two infinitesimal rotations on `E3`. -/
theorem hasDerivAt_comp_rotLinear_apply (u_A u_B x : E3) (θ_A θ_B : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ rotLinear u_B (ε * θ_B) (rotLinear u_A (ε * θ_A) x))
      (crossE (θ_A • u_A + θ_B • u_B) x) 0 := by
  have hdM := hasDerivAt_comp_rotMatrix (ofE3 u_A) (ofE3 u_B) θ_A θ_B
  refine hasDerivAt_E3_of_coord fun i ↦ ?_
  have hfun : (fun ε : ℝ ↦ (rotLinear u_B (ε * θ_B) (rotLinear u_A (ε * θ_A) x)) i) =
      fun ε : ℝ ↦ ∑ k : Fin 3,
        (rotMatrix (ofE3 u_B) (ε * θ_B) * rotMatrix (ofE3 u_A) (ε * θ_A)) i k * ofE3 x k := by
    ext ε
    change ofE3 (rotLinear u_B (ε * θ_B) (rotLinear u_A (ε * θ_A) x)) i = _
    simp [rotLinear_def, Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
  rw [hfun]
  have hsum : HasDerivAt
      (fun ε : ℝ ↦ ∑ k : Fin 3,
        (rotMatrix (ofE3 u_B) (ε * θ_B) * rotMatrix (ofE3 u_A) (ε * θ_A)) i k * ofE3 x k)
      (∑ k : Fin 3,
        TauCeti.crossProductMatrix ℝ (θ_A • ofE3 u_A + θ_B • ofE3 u_B) i k * ofE3 x k) 0 := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    exact ((hasDerivAt_pi.mp ((hasDerivAt_pi.mp hdM) i)) k).mul_const (ofE3 x k)
  have hval : ∑ k : Fin 3,
      TauCeti.crossProductMatrix ℝ (θ_A • ofE3 u_A + θ_B • ofE3 u_B) i k * ofE3 x k =
      crossE (θ_A • u_A + θ_B • u_B) x i := by
    change (TauCeti.crossProductMatrix ℝ (θ_A • ofE3 u_A + θ_B • ofE3 u_B) *ᵥ ofE3 x) i = _
    rw [TauCeti.crossProductMatrix_mulVec]
    simp [crossE_def, map_add, map_smul]
  rwa [hval] at hsum

/-! ### 4. Parallel axes and couples of parallel rotations -/

private theorem sub_rotLinear_inv {u w : E3} (hu : ‖u‖ = 1) (hwu : ⟪w, u⟫_ℝ = 0)
    {φ : ℝ} (hsin : Real.sin (φ / 2) ≠ 0) :
    let z : E3 := (1 / 2 : ℝ) • w +
      (Real.cos (φ / 2) / (2 * Real.sin (φ / 2))) • crossE u w
    ⟪z, u⟫_ℝ = 0 ∧ z - rotLinear u φ z = w := by
  intro z
  have huw : ⟪u, w⟫_ℝ = 0 := by rwa [real_inner_comm]
  have hzu : ⟪z, u⟫_ℝ = 0 := by
    simp [z, inner_add_left, inner_smul_left, hwu, inner_crossE_left]
  have huz : ⟪u, z⟫_ℝ = 0 := by rwa [real_inner_comm]
  have hcross : crossE u z =
      (1 / 2 : ℝ) • crossE u w - (Real.cos (φ / 2) / (2 * Real.sin (φ / 2))) • w := by
    simp only [z, crossE_add_right, crossE_smul_right, crossE_crossE, huw, zero_smul,
      real_inner_self_eq_norm_sq, hu, one_pow, one_smul]
    module
  have hdiff : z - rotLinear u φ z = w := by
    rw [rotLinear_apply hu, huz, mul_zero, zero_smul, add_zero, hcross]
    have hc1 : 2 * Real.sin (φ / 2) ^ 2 * (1 / 2 : ℝ) +
        2 * Real.sin (φ / 2) * Real.cos (φ / 2) *
          (Real.cos (φ / 2) / (2 * Real.sin (φ / 2))) = 1 := by
      have hsc := Real.sin_sq_add_cos_sq (φ / 2)
      field_simp [hsin]; nlinarith
    have hc2 : 2 * Real.sin (φ / 2) ^ 2 * (Real.cos (φ / 2) / (2 * Real.sin (φ / 2))) -
        2 * Real.sin (φ / 2) * Real.cos (φ / 2) * (1 / 2 : ℝ) = 0 := by
      field_simp [hsin]; ring
    have hexp : z - (Real.cos φ • z + Real.sin φ •
        ((1 / 2 : ℝ) • crossE u w - (Real.cos (φ / 2) / (2 * Real.sin (φ / 2))) • w)) =
        ((1 - Real.cos φ) * (1 / 2 : ℝ) +
          Real.sin φ * (Real.cos (φ / 2) / (2 * Real.sin (φ / 2)))) • w +
        ((1 - Real.cos φ) * (Real.cos (φ / 2) / (2 * Real.sin (φ / 2))) -
          Real.sin φ * (1 / 2 : ℝ)) • crossE u w := by
      simp only [z]; module
    rw [hexp, one_sub_cos_eq_two_sin_half_sq φ, sin_eq_two_sin_half_cos_half φ, hc1, hc2,
      one_smul, zero_smul, add_zero]
  exact ⟨hzu, hdiff⟩

/-- Composition of two rotations about parallel axes whose angle sum is not a multiple of `2π`
reduces to a single rotation about a parallel axis through the sum of angles. -/
theorem comp_parallel_axisRotation_of_sum_ne (p_A p_B : E3) {u : E3} (hu : ‖u‖ = 1)
    {θ_A θ_B : ℝ} (hsin : Real.sin ((θ_A + θ_B) / 2) ≠ 0) :
    ∃ p_C : E3, axisRotation p_B u θ_B * axisRotation p_A u θ_A =
      axisRotation p_C u (θ_A + θ_B) := by
  set w : E3 := rotLinear u θ_B (p_A - p_B) - (p_A - p_B)
  have hwu : ⟪w, u⟫_ℝ = 0 := by simp [w, inner_sub_left, rotLinear_inner_axis hu]
  obtain ⟨_, hz⟩ := sub_rotLinear_inv hu hwu hsin
  set z := (1 / 2 : ℝ) • w +
    (Real.cos ((θ_A + θ_B) / 2) / (2 * Real.sin ((θ_A + θ_B) / 2))) • crossE u w
  refine ⟨p_A + z, ?_⟩
  apply AffineIsometryEquiv.ext; intro x
  simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, axisRotation_apply]
  have h1 : rotLinear u θ_A (x - p_A) + p_A - p_B = rotLinear u θ_A (x - p_A) + (p_A - p_B) := by
    abel
  have h2 : rotLinear u θ_B (rotLinear u θ_A (x - p_A)) = rotLinear u (θ_A + θ_B) (x - p_A) := by
    have h := congrArg (fun L : E3 ≃ₗᵢ[ℝ] E3 ↦ L (x - p_A)) (rotLinear_add u θ_B θ_A)
    rw [add_comm] at h; exact h.symm
  have h3 : x - (p_A + z) = (x - p_A) - z := by abel
  have hw_def : rotLinear u θ_B (p_A - p_B) = w + (p_A - p_B) := by simp [w]
  rw [h1, map_add, h2, h3, hw_def, ← hz]
  simp only [map_sub]
  abel

/-- A couple of equal and opposite rotations about parallel axes is a pure translation determined
by the perpendicular separation `d` between the axes. -/
theorem rotation_couple_eq_translation (p_A p_B : E3) {u : E3} (hu : ‖u‖ = 1) (θ : ℝ) :
    let d : E3 := (p_B - p_A) - ⟪p_B - p_A, u⟫_ℝ • u
    axisRotation p_B u (-θ) * axisRotation p_A u θ =
      translation ((1 - Real.cos θ) • d + Real.sin θ • crossE u d) := by
  intro d
  have hdu : ⟪u, d⟫_ℝ = 0 := by
    simp [d, inner_sub_right, inner_smul_right, hu, real_inner_comm]
  have hdecomp : p_B - p_A = d + ⟪p_B - p_A, u⟫_ℝ • u := by simp [d]
  have hrot_d : rotLinear u (-θ) d = Real.cos θ • d - Real.sin θ • crossE u d := by
    rw [rotLinear_apply hu, hdu, mul_zero, zero_smul, add_zero, Real.cos_neg, Real.sin_neg,
      neg_smul, sub_eq_add_neg]
  have hrot_diff : rotLinear u (-θ) (p_A - p_B) =
      -(Real.cos θ • d - Real.sin θ • crossE u d) - ⟪p_B - p_A, u⟫_ℝ • u := by
    rw [show p_A - p_B = -(p_B - p_A) by abel, map_neg]
    conv_lhs => rw [hdecomp]
    rw [map_add, hrot_d, map_smul, rotLinear_self hu]
    abel
  apply AffineIsometryEquiv.ext; intro x
  simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, axisRotation_apply,
    translation_apply]
  have h1 : rotLinear u θ (x - p_A) + p_A - p_B = rotLinear u θ (x - p_A) + (p_A - p_B) := by abel
  have hcancel : rotLinear u (-θ) (rotLinear u θ (x - p_A)) = x - p_A := by
    have h := congrArg (fun L : E3 ≃ₗᵢ[ℝ] E3 ↦ L (x - p_A)) (rotLinear_add u (-θ) θ)
    rw [neg_add_cancel, rotLinear_zero] at h; exact h.symm
  rw [h1, map_add, hcancel, hrot_diff]
  have hsub : x - p_A + (-(Real.cos θ • d - Real.sin θ • crossE u d) - ⟪p_B - p_A, u⟫_ℝ • u) +
      p_B = x + (d - (Real.cos θ • d - Real.sin θ • crossE u d)) := by
    simp only [d]; abel
  rw [hsub]
  module

/-- Length, orthogonality, and projections of the translation of a rotation couple. -/
theorem rotation_couple_length_and_angle {u d : E3} (hu : ‖u‖ = 1) (hdu : ⟪d, u⟫_ℝ = 0) (θ : ℝ) :
    let w : E3 := (1 - Real.cos θ) • d + Real.sin θ • crossE u d
    ‖w‖ = 2 * ‖d‖ * |Real.sin (θ / 2)| ∧
    ⟪w, u⟫_ℝ = 0 ∧
    ⟪w, crossE u d⟫_ℝ = 2 * ‖d‖ ^ 2 * Real.sin (θ / 2) * Real.cos (θ / 2) ∧
    ⟪w, d⟫_ℝ = 2 * ‖d‖ ^ 2 * Real.sin (θ / 2) ^ 2 := by
  intro w
  have hud : ⟪u, d⟫_ℝ = 0 := by rwa [real_inner_comm]
  have hcross_sq : ‖crossE u d‖ ^ 2 = ‖d‖ ^ 2 := by
    rw [norm_crossE_sq, hu, one_pow, one_mul, hud, zero_pow two_ne_zero, sub_zero]
  have hw_sq : ‖w‖ ^ 2 = (2 * ‖d‖ * |Real.sin (θ / 2)|) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [w, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, inner_crossE_self, inner_crossE_right,
      hcross_sq]
    rw [one_sub_cos_eq_two_sin_half_sq θ, sin_eq_two_sin_half_cos_half θ]
    calc
      _ = 4 * ‖d‖ ^ 2 * Real.sin (θ / 2) ^ 2 *
          (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) := by ring
      _ = (2 * ‖d‖ * |Real.sin (θ / 2)|) ^ 2 := by
        rw [Real.sin_sq_add_cos_sq, mul_pow, sq_abs]; ring
  have hnorm : ‖w‖ = 2 * ‖d‖ * |Real.sin (θ / 2)| := by
    have h1 : 0 ≤ ‖w‖ := norm_nonneg w
    have h2 : 0 ≤ 2 * ‖d‖ * |Real.sin (θ / 2)| := by positivity
    nlinarith
  have hwu : ⟪w, u⟫_ℝ = 0 := by
    simp [w, inner_add_left, inner_smul_left, hdu, inner_crossE_left]
  have hwc : ⟪w, crossE u d⟫_ℝ = 2 * ‖d‖ ^ 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simp only [w, inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_crossE_self,
      real_inner_self_eq_norm_sq, hcross_sq, sin_eq_two_sin_half_cos_half θ]
    ring
  have hwd : ⟪w, d⟫_ℝ = 2 * ‖d‖ ^ 2 * Real.sin (θ / 2) ^ 2 := by
    simp only [w, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, inner_crossE_right, one_sub_cos_eq_two_sin_half_sq θ]
    ring
  exact ⟨hnorm, hwu, hwc, hwd⟩

/-- For `0 < θ < 2 * π` and nonzero separation `d`, the translation of a rotation couple makes
angle `θ / 2` with the plane normal `u × d`. -/
theorem rotation_couple_angle_eq_half {u d : E3} (hu : ‖u‖ = 1) (hdu : ⟪d, u⟫_ℝ = 0)
    (hd : d ≠ 0) {θ : ℝ} (hθ0 : 0 < θ) (hθ2π : θ < 2 * Real.pi) :
    InnerProductGeometry.angle ((1 - Real.cos θ) • d + Real.sin θ • crossE u d) (crossE u d) =
      θ / 2 := by
  obtain ⟨hnorm, _, hwc, _⟩ := rotation_couple_length_and_angle hu hdu θ
  have hud : ⟪u, d⟫_ℝ = 0 := by rwa [real_inner_comm]
  have hcross_norm : ‖crossE u d‖ = ‖d‖ := by
    have hsq : ‖crossE u d‖ ^ 2 = ‖d‖ ^ 2 := by
      rw [norm_crossE_sq, hu, one_pow, one_mul, hud, zero_pow two_ne_zero, sub_zero]
    have h1 : 0 ≤ ‖crossE u d‖ := norm_nonneg _
    have h2 : 0 ≤ ‖d‖ := norm_nonneg _
    nlinarith
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  rw [InnerProductGeometry.angle, hwc, hnorm, hcross_norm, abs_of_pos hsin_pos]
  have hratio : 2 * ‖d‖ ^ 2 * Real.sin (θ / 2) * Real.cos (θ / 2) /
      (2 * ‖d‖ * Real.sin (θ / 2) * ‖d‖) = Real.cos (θ / 2) := by
    field_simp [hd_pos.ne', hsin_pos.ne']
  rw [hratio, Real.arccos_cos (by linarith) (by linarith)]

/-- Reversing the order of a rotation couple reflects its translation vector across the normal
`u × d` to the plane of the two axes. -/
theorem rotation_couple_reverse_order_reflects (p_A p_B : E3) {u : E3} (hu : ‖u‖ = 1) (θ : ℝ) :
    let d : E3 := (p_B - p_A) - ⟪p_B - p_A, u⟫_ℝ • u
    let w : E3 := (1 - Real.cos θ) • d + Real.sin θ • crossE u d
    let w' : E3 := -(1 - Real.cos θ) • d + Real.sin θ • crossE u d
    axisRotation p_A u θ * axisRotation p_B u (-θ) = translation w' ∧
    w' + w = (2 * Real.sin θ) • crossE u d ∧
    ⟪w', d⟫_ℝ = -⟪w, d⟫_ℝ ∧
    ⟪w', crossE u d⟫_ℝ = ⟪w, crossE u d⟫_ℝ := by
  intro d w w'
  have hrev := rotation_couple_eq_translation p_B p_A hu (-θ)
  dsimp only at hrev
  have hd_neg : (p_A - p_B) - ⟪p_A - p_B, u⟫_ℝ • u = -d := by
    have hsub : p_A - p_B = -(p_B - p_A) := by abel
    simp only [d, hsub, inner_neg_left, neg_smul]; abel
  rw [neg_neg, hd_neg, Real.cos_neg, Real.sin_neg, smul_neg, crossE_neg_right, neg_smul,
    smul_neg, neg_neg] at hrev
  have htrans : axisRotation p_A u θ * axisRotation p_B u (-θ) = translation w' := by
    have hw' : w' = -((1 - Real.cos θ) • d) + Real.sin θ • crossE u d := by
      simp only [w', neg_smul]
    rw [hw']
    exact hrev
  have hsum : w' + w = (2 * Real.sin θ) • crossE u d := by simp only [w, w']; module
  have hd_inner : ⟪w', d⟫_ℝ = -⟪w, d⟫_ℝ := by
    simp only [w, w', inner_add_left, inner_smul_left, RCLike.conj_to_real,
      inner_crossE_right]; ring
  have hc_inner : ⟪w', crossE u d⟫_ℝ = ⟪w, crossE u d⟫_ℝ := by
    simp only [w, w', inner_add_left, inner_smul_left, RCLike.conj_to_real,
      inner_crossE_self]; ring
  exact ⟨htrans, hsum, hd_inner, hc_inner⟩

/-- Infinitesimal rotation couples translate along the normal `u × d` independently of order. -/
theorem rotation_couple_infinitesimal_deriv (p_A p_B x : E3) {u : E3} (hu : ‖u‖ = 1) :
    let d : E3 := (p_B - p_A) - ⟪p_B - p_A, u⟫_ℝ • u
    HasDerivAt (fun θ : ℝ ↦ (axisRotation p_B u (-θ) * axisRotation p_A u θ) x - x)
      (crossE u d) 0 ∧
    HasDerivAt (fun θ : ℝ ↦ (axisRotation p_A u θ * axisRotation p_B u (-θ)) x - x)
      (crossE u d) 0 := by
  intro d
  have hd_cos : HasDerivAt (fun θ : ℝ ↦ 1 - Real.cos θ) 0 0 := by
    have h := (Real.hasDerivAt_cos 0).const_sub (1 : ℝ)
    simpa [Real.sin_zero] using h
  have hd_sin : HasDerivAt Real.sin 1 0 := by simpa [Real.cos_zero] using Real.hasDerivAt_sin 0
  refine ⟨hasDerivAt_E3_of_coord fun i ↦ ?_, hasDerivAt_E3_of_coord fun i ↦ ?_⟩
  · have hf : (fun θ : ℝ ↦ ((axisRotation p_B u (-θ) * axisRotation p_A u θ) x - x) i) =
        fun θ : ℝ ↦ (1 - Real.cos θ) * d i + Real.sin θ * crossE u d i := by
      ext θ
      rw [rotation_couple_eq_translation p_A p_B hu θ, translation_apply, add_sub_cancel_left]
      rfl
    rw [hf]
    have h := (hd_cos.mul_const (d i)).fun_add (hd_sin.mul_const (crossE u d i))
    have hval : 0 * d i + 1 * crossE u d i = crossE u d i := by ring
    rwa [hval] at h
  · have hf : (fun θ : ℝ ↦ ((axisRotation p_A u θ * axisRotation p_B u (-θ)) x - x) i) =
        fun θ : ℝ ↦ -((1 - Real.cos θ) * d i) + Real.sin θ * crossE u d i := by
      ext θ
      rw [(rotation_couple_reverse_order_reflects p_A p_B hu θ).1, translation_apply,
        add_sub_cancel_left]
      change -(1 - Real.cos θ) * d i + Real.sin θ * crossE u d i = _
      ring
    rw [hf]
    have h := ((hd_cos.mul_const (d i)).fun_neg).fun_add (hd_sin.mul_const (crossE u d i))
    have hval : -(0 * d i) + 1 * crossE u d i = crossE u d i := by ring
    rwa [hval] at h

/-- Any translation orthogonal to a unit direction `u` can be realized by a rotation couple with
arbitrary first axis point `p_A` and arbitrary angle `θ` satisfying `sin(θ / 2) ≠ 0`. -/
theorem exists_rotation_couple_eq_translation (v p_A : E3) {u : E3} (hu : ‖u‖ = 1)
    (hvu : ⟪v, u⟫_ℝ = 0) {θ : ℝ} (hsin : Real.sin (θ / 2) ≠ 0) :
    ∃ p_B : E3, axisRotation p_B u (-θ) * axisRotation p_A u θ = translation v := by
  have hsin' : Real.sin (-θ / 2) ≠ 0 := by
    rw [show -θ / 2 = -(θ / 2) by ring, Real.sin_neg]
    exact neg_ne_zero.mpr hsin
  obtain ⟨hzu, hz⟩ := sub_rotLinear_inv hu hvu hsin'
  set d : E3 := (1 / 2 : ℝ) • v +
    (Real.cos (-θ / 2) / (2 * Real.sin (-θ / 2))) • crossE u v
  refine ⟨p_A + d, ?_⟩
  rw [rotation_couple_eq_translation p_A (p_A + d) hu θ]
  have hd_eq : (p_A + d - p_A) - ⟪p_A + d - p_A, u⟫_ℝ • u = d := by simp [hzu]
  rw [hd_eq]
  have hud : ⟪u, d⟫_ℝ = 0 := by rwa [real_inner_comm]
  have hw : (1 - Real.cos θ) • d + Real.sin θ • crossE u d = d - rotLinear u (-θ) d := by
    rw [rotLinear_apply hu, hud, mul_zero, zero_smul, add_zero, Real.cos_neg, Real.sin_neg]
    module
  rw [hw, hz]

/-- Any two rotation couples commute because each reduces to a pure translation. -/
theorem rotation_couple_comm (p_A₁ p_B₁ p_A₂ p_B₂ : E3) {u₁ u₂ : E3}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (θ₁ θ₂ : ℝ) :
    (axisRotation p_B₁ u₁ (-θ₁) * axisRotation p_A₁ u₁ θ₁) *
      (axisRotation p_B₂ u₂ (-θ₂) * axisRotation p_A₂ u₂ θ₂) =
    (axisRotation p_B₂ u₂ (-θ₂) * axisRotation p_A₂ u₂ θ₂) *
      (axisRotation p_B₁ u₁ (-θ₁) * axisRotation p_A₁ u₁ θ₁) := by
  rw [rotation_couple_eq_translation p_A₁ p_B₁ hu₁ θ₁,
    rotation_couple_eq_translation p_A₂ p_B₂ hu₂ θ₂, translation_comm]

/-! ### 5. General decomposition of a rigid motion into two pure rotations -/

private theorem exists_unit_orthogonal {u : E3} (hu : ‖u‖ = 1) :
    ∃ v : E3, ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 := by
  let e₀ : E3 := toE3 ![1, 0, 0]
  let e₁ : E3 := toE3 ![0, 1, 0]
  by_cases h0 : crossE u e₀ ≠ 0
  · refine ⟨‖crossE u e₀‖⁻¹ • crossE u e₀, ?_, ?_⟩
    · simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
    · simp [inner_smul_right, inner_self_crossE]
  · push Not at h0
    have h1 : crossE u e₁ ≠ 0 := by
      intro hc
      have h0' : ofE3 u ⨯₃ ![1, 0, 0] = 0 := by simpa [e₀] using congrArg ofE3 h0
      have hc' : ofE3 u ⨯₃ ![0, 1, 0] = 0 := by simpa [e₁] using congrArg ofE3 hc
      have hu1 : u 1 = 0 := by
        have h := congrFun h0' 2
        simp [crossProduct, ofE3_apply] at h; linarith
      have hu2 : u 2 = 0 := by
        have h := congrFun h0' 1
        simp [crossProduct, ofE3_apply] at h; linarith
      have hu0 : u 0 = 0 := by
        have h := congrFun hc' 2
        simp [crossProduct, ofE3_apply] at h; linarith
      have hsq : ‖u‖ ^ 2 = 0 := by
        rw [norm_sq_eq_dotProduct_self, dotProduct, Fin.sum_univ_three]
        simp [hu0, hu1, hu2]
      rw [hu, one_pow] at hsq
      norm_num at hsq
    refine ⟨‖crossE u e₁‖⁻¹ • crossE u e₁, ?_, ?_⟩
    · simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h1)]
    · simp [inner_smul_right, inner_self_crossE]

private theorem exists_screw_decomp {f : E3 ≃ᵃⁱ[ℝ] E3} (hf : IsProperRigidMotion f) :
    ∃ (p_C u : E3) (θ_C t : ℝ),
      ‖u‖ = 1 ∧ f = translation (t • u) * axisRotation p_C u θ_C := by
  have hSO : linearToMatrix f.linearIsometryEquiv ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    (linearToMatrix_mem_specialOrthogonalGroup_iff _).mpr hf
  obtain ⟨n, θ_C, hn, _, _, hexp⟩ :=
    Matrix.exists_exp_crossProductMatrix_eq_of_mem_specialOrthogonalGroup hSO
  set u : E3 := toE3 n
  have hu : ‖u‖ = 1 := norm_eq_one_iff_dotProduct_self.mpr hn
  have hlin : f.linearIsometryEquiv = rotLinear u θ_C := by
    apply LinearIsometryEquiv.ext; intro x
    apply ofE3.injective
    rw [ofE3_linear_apply, rotLinear_def, ofE3_matrixToLinear, rotMatrix_def, ofE3_toE3, hexp]
  set δ : E3 := f 0
  by_cases hsin : Real.sin (θ_C / 2) ≠ 0
  · set t : ℝ := ⟪δ, u⟫_ℝ
    set δ_perp : E3 := δ - t • u
    have hdu : ⟪δ_perp, u⟫_ℝ = 0 := by
      simp [δ_perp, t, inner_sub_left, inner_smul_left, hu]
    obtain ⟨_, hpC⟩ := sub_rotLinear_inv hu hdu hsin
    set p_C : E3 := (1 / 2 : ℝ) • δ_perp +
      (Real.cos (θ_C / 2) / (2 * Real.sin (θ_C / 2))) • crossE u δ_perp
    refine ⟨p_C, u, θ_C, t, hu, ?_⟩
    apply AffineIsometryEquiv.ext; intro x
    have hfx : f x = f.linearIsometryEquiv x + f 0 := by simpa using f.map_vadd (0 : E3) x
    rw [hfx, hlin]
    simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, translation_apply,
      axisRotation_apply, map_sub]
    have hδ : δ = δ_perp + t • u := by simp [δ_perp]
    change rotLinear u θ_C x + δ = rotLinear u θ_C x - rotLinear u θ_C p_C + p_C + t • u
    rw [hδ, ← hpC]
    abel
  · push Not at hsin
    have hrot_id : rotLinear u θ_C = LinearIsometryEquiv.refl ℝ E3 := by
      have h1cos : 1 - Real.cos θ_C = 0 := by
        rw [one_sub_cos_eq_two_sin_half_sq θ_C, hsin]; ring
      have hsin0 : Real.sin θ_C = 0 := by
        rw [sin_eq_two_sin_half_cos_half θ_C, hsin]; ring
      apply LinearIsometryEquiv.ext; intro x
      rw [rotLinear_apply hu, h1cos, hsin0, show Real.cos θ_C = 1 by linarith]
      simp
    have hf_trans : f = translation δ := by
      apply AffineIsometryEquiv.ext; intro x
      have hfx : f x = f.linearIsometryEquiv x + f 0 := by simpa using f.map_vadd (0 : E3) x
      rw [hfx, hlin, hrot_id, translation_apply]; rfl
    by_cases hδ : δ = 0
    · refine ⟨0, u, 0, 0, hu, ?_⟩
      rw [hf_trans, hδ, zero_smul, axisRotation_zero, mul_one]
    · refine ⟨0, ‖δ‖⁻¹ • δ, 0, ‖δ‖, ?_, ?_⟩
      · simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hδ)]
      · rw [hf_trans, axisRotation_zero, mul_one, smul_smul,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hδ), one_smul]

/-- Infinite-family two-rotation decomposition: replacing the screw translation along the central
axis by a couple whose first axis meets the central axis at `p_C + s • u` and composing the two
intersecting rotations yields distinct conjugate pairs for every shift `s : ℝ` and angle `φ` with
`sin(φ / 2) ≠ 0`. -/
theorem exists_two_rotation_decomposition_family {f : E3 ≃ᵃⁱ[ℝ] E3}
    (hf : IsProperRigidMotion f) :
    ∃ (p_C u u_B : E3) (θ_C t : ℝ),
      ‖u‖ = 1 ∧ ‖u_B‖ = 1 ∧ ⟪u, u_B⟫_ℝ = 0 ∧
      f = translation (t • u) * axisRotation p_C u θ_C ∧
      ∀ (s φ : ℝ), Real.sin (φ / 2) ≠ 0 →
        ∃ (p_B u_A : E3) (θ_A : ℝ),
          ‖u_A‖ = 1 ∧
          ⟪p_B, u⟫_ℝ = ⟪p_C, u⟫_ℝ + s + t / 2 ∧
          f = axisRotation p_B u_B (-φ) * axisRotation (p_C + s • u) u_A θ_A := by
  obtain ⟨p_C, u, θ_C, t, hu, hf_screw⟩ := exists_screw_decomp hf
  obtain ⟨u_B, huB, huuB⟩ := exists_unit_orthogonal hu
  refine ⟨p_C, u, u_B, θ_C, t, hu, huB, huuB, hf_screw, ?_⟩
  intro s φ hsin
  have htu : ⟪t • u, u_B⟫_ℝ = 0 := by rw [inner_smul_left, RCLike.conj_to_real, huuB, mul_zero]
  have hsin' : Real.sin (-φ / 2) ≠ 0 := by
    rw [show -φ / 2 = -(φ / 2) by ring, Real.sin_neg]
    exact neg_ne_zero.mpr hsin
  obtain ⟨hzu, hz⟩ := sub_rotLinear_inv huB htu hsin'
  set d : E3 := (1 / 2 : ℝ) • (t • u) +
    (Real.cos (-φ / 2) / (2 * Real.sin (-φ / 2))) • crossE u_B (t • u)
  set p₀ : E3 := p_C + s • u
  set p_B : E3 := p₀ + d
  have hcouple : axisRotation p_B u_B (-φ) * axisRotation p₀ u_B φ = translation (t • u) := by
    rw [rotation_couple_eq_translation p₀ p_B huB φ]
    have hd_eq : (p_B - p₀) - ⟪p_B - p₀, u_B⟫_ℝ • u_B = d := by simp [p_B, hzu]
    rw [hd_eq]
    have hud : ⟪u_B, d⟫_ℝ = 0 := by rwa [real_inner_comm]
    have hw : (1 - Real.cos φ) • d + Real.sin φ • crossE u_B d = d - rotLinear u_B (-φ) d := by
      rw [rotLinear_apply huB, hud, mul_zero, zero_smul, add_zero, Real.cos_neg, Real.sin_neg]
      module
    rw [hw, hz]
  have hSO : (rotMatrix (ofE3 u_B) φ * rotMatrix (ofE3 u) θ_C) ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _ (rotMatrix_mem_SO3 _ _) (rotMatrix_mem_SO3 _ _)
  obtain ⟨n_A, θ_A, hnA, _, _, hexp⟩ :=
    Matrix.exists_exp_crossProductMatrix_eq_of_mem_specialOrthogonalGroup hSO
  set u_A : E3 := toE3 n_A
  have huA : ‖u_A‖ = 1 := norm_eq_one_iff_dotProduct_self.mpr hnA
  have hrot_inter : axisRotation p₀ u_B φ * axisRotation p₀ u θ_C =
      axisRotation p₀ u_A θ_A := by
    apply AffineIsometryEquiv.ext; intro x
    simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, axisRotation_apply,
      add_sub_cancel_right]
    congr 1
    apply ofE3.injective
    simp only [rotLinear_def, ofE3_matrixToLinear, Matrix.mulVec_mulVec, u_A, ofE3_toE3,
      rotMatrix_def, hexp]
  have hpB_proj : ⟪p_B, u⟫_ℝ = ⟪p_C, u⟫_ℝ + s + t / 2 := by
    simp only [p_B, p₀, d, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one, crossE_smul_right, inner_crossE_right]
    ring
  refine ⟨p_B, u_A, θ_A, huA, hpB_proj, ?_⟩
  rw [hf_screw, ← hcouple, ← axisRotation_shift_origin p_C hu θ_C s, mul_assoc, hrot_inter]

/-- Every proper rigid motion of Euclidean 3-space decomposes as the composition of two pure axis
rotations. -/
theorem exists_two_rotation_decomposition {f : E3 ≃ᵃⁱ[ℝ] E3} (hf : IsProperRigidMotion f) :
    ∃ (p_A p_B u_A u_B : E3) (θ_A θ_B : ℝ),
      ‖u_A‖ = 1 ∧ ‖u_B‖ = 1 ∧
      f = axisRotation p_B u_B θ_B * axisRotation p_A u_A θ_A := by
  obtain ⟨p_C, u, u_B, _, _, _, huB, _, _, hfam⟩ := exists_two_rotation_decomposition_family hf
  have hsin : Real.sin (Real.pi / 2) ≠ 0 := by rw [Real.sin_pi_div_two]; exact one_ne_zero
  obtain ⟨p_B, u_A, θ_A, huA, _, heq⟩ := hfam 0 Real.pi hsin
  exact ⟨p_C + (0 : ℝ) • u, p_B, u_A, u_B, θ_A, -Real.pi, huA, huB, heq⟩

/-! ### 6. Arbitrary finite sequences of nonintersecting rotation axes -/

/-- Moving a translation past a rotation shifts the rotation axis by the translation vector. -/
theorem axisRotation_comp_translation_eq (p v u : E3) (θ : ℝ) :
    axisRotation (p + v) u θ * translation v = translation v * axisRotation p u θ := by
  apply AffineIsometryEquiv.ext; intro x
  simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, axisRotation_apply,
    translation_apply, show x + v - (p + v) = x - p by abel]
  abel

/-- Any finite product of rotations about nonintersecting axes has linear part independent of the
axis positions and equals the parallel rotations through a common origin `O` followed by the
translation `F O - O`. -/
theorem comp_list_axisRotation_decomp (L : List (E3 × E3 × ℝ)) (O : E3) :
    let F : E3 ≃ᵃⁱ[ℝ] E3 := (L.map (fun a ↦ axisRotation a.1 a.2.1 a.2.2)).prod
    let G : E3 ≃ᵃⁱ[ℝ] E3 := (L.map (fun a ↦ axisRotation O a.2.1 a.2.2)).prod
    linearToMatrix F.linearIsometryEquiv =
      (L.map (fun a ↦ rotMatrix (ofE3 a.2.1) a.2.2)).prod ∧
    F.linearIsometryEquiv = G.linearIsometryEquiv ∧
    F = translation (F O - O) * G := by
  intro F G
  have hmat : ∀ M : List (E3 × E3 × ℝ),
      linearToMatrix ((M.map (fun a ↦ axisRotation a.1 a.2.1 a.2.2)).prod).linearIsometryEquiv =
        (M.map (fun a ↦ rotMatrix (ofE3 a.2.1) a.2.2)).prod := by
    intro M
    induction M with
    | nil => exact linearToMatrix_one
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons]
      have hlin : (axisRotation a.1 a.2.1 a.2.2 *
          (t.map (fun b ↦ axisRotation b.1 b.2.1 b.2.2)).prod).linearIsometryEquiv =
          ((t.map (fun b ↦ axisRotation b.1 b.2.1 b.2.2)).prod).linearIsometryEquiv.trans
            (axisRotation a.1 a.2.1 a.2.2).linearIsometryEquiv :=
        LinearIsometryEquiv.ext fun _ ↦ rfl
      rw [hlin, linearToMatrix_trans, axisRotation_linear, linearToMatrix_rotLinear, ih]
  have hFmat : linearToMatrix F.linearIsometryEquiv =
      (L.map (fun a ↦ rotMatrix (ofE3 a.2.1) a.2.2)).prod := hmat L
  have hGmat : linearToMatrix G.linearIsometryEquiv =
      (L.map (fun a ↦ rotMatrix (ofE3 a.2.1) a.2.2)).prod := by
    simpa [G, Function.comp_def] using hmat (L.map (fun a ↦ (O, a.2.1, a.2.2)))
  have hlin_eq : F.linearIsometryEquiv = G.linearIsometryEquiv := by
    apply LinearIsometryEquiv.ext; intro x
    apply ofE3.injective
    rw [ofE3_linear_apply, ofE3_linear_apply, hFmat, hGmat]
  have hGO : G O = O := by
    have hfix : ∀ M : List (E3 × E3 × ℝ),
        (M.map (fun a ↦ axisRotation O a.2.1 a.2.2)).prod O = O := by
      intro M
      induction M with
      | nil => rfl
      | cons a t ih => simp [List.map_cons, List.prod_cons, ih]
    exact hfix L
  have hdecomp : F = translation (F O - O) * G := by
    apply AffineIsometryEquiv.ext; intro x
    simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, translation_apply]
    have hFx : F x - F O = F.linearIsometryEquiv (x - O) := by
      simpa [vsub_eq_sub] using (F.map_vsub x O).symm
    have hGx : G x - G O = G.linearIsometryEquiv (x - O) := by
      simpa [vsub_eq_sub] using (G.map_vsub x O).symm
    rw [hGO, ← hlin_eq, ← hFx] at hGx
    rw [eq_add_of_sub_eq hGx]
    abel
  exact ⟨hFmat, hlin_eq, hdecomp⟩

/-- Inserting a rotation couple into a sequence of axis rotations leaves the resultant linear
rotation unchanged. -/
theorem comp_list_axisRotation_insert_couple (L₁ L₂ : List (E3 × E3 × ℝ))
    (p_A p_B u : E3) (θ : ℝ) :
    (((L₁ ++ [(p_B, u, -θ), (p_A, u, θ)] ++ L₂).map
      (fun a ↦ axisRotation a.1 a.2.1 a.2.2)).prod).linearIsometryEquiv =
    (((L₁ ++ L₂).map (fun a ↦ axisRotation a.1 a.2.1 a.2.2)).prod).linearIsometryEquiv := by
  have h1 := (comp_list_axisRotation_decomp (L₁ ++ [(p_B, u, -θ), (p_A, u, θ)] ++ L₂) 0).1
  have h2 := (comp_list_axisRotation_decomp (L₁ ++ L₂) 0).1
  have hmat : linearToMatrix (((L₁ ++ [(p_B, u, -θ), (p_A, u, θ)] ++ L₂).map
      (fun a ↦ axisRotation a.1 a.2.1 a.2.2)).prod).linearIsometryEquiv =
      linearToMatrix (((L₁ ++ L₂).map
      (fun a ↦ axisRotation a.1 a.2.1 a.2.2)).prod).linearIsometryEquiv := by
    rw [h1, h2]
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, ← rotMatrix_add, neg_add_cancel, rotMatrix_zero]
  apply LinearIsometryEquiv.ext; intro x
  apply ofE3.injective
  rw [ofE3_linear_apply, ofE3_linear_apply, hmat]

/-! ### 7. Skew axes and Rodrigues's conjugate-axis / tetrahedron-volume invariant -/

/-- The second rotation carries the reversed-order Euler–Rodrigues axis vector `v_C*` onto the
forward-order axis vector `v_C`. -/
theorem rotLinear_compHalfVec_swap {u_A u_B : E3} (huB : ‖u_B‖ = 1) (θ_A θ_B : ℝ) :
    rotLinear u_B θ_B (compHalfVec u_B u_A θ_B θ_A) = compHalfVec u_A u_B θ_A θ_B := by
  have hhalf :
      rotLinear u_B θ_B (Real.cos (θ_B / 2) • u_A + Real.sin (θ_B / 2) • crossE u_A u_B) =
        Real.cos (θ_B / 2) • u_A + Real.sin (θ_B / 2) • crossE u_B u_A := by
    have h1 : Real.cos (θ_B / 2) • u_A + Real.sin (θ_B / 2) • crossE u_A u_B =
        rotLinear u_B (-θ_B / 2) u_A - ((1 - Real.cos (θ_B / 2)) * ⟪u_B, u_A⟫_ℝ) • u_B := by
      rw [show -θ_B / 2 = -(θ_B / 2) by ring, rotLinear_apply huB, Real.cos_neg, Real.sin_neg,
        crossE_anticomm u_A u_B]
      module
    have h2 : rotLinear u_B θ_B (rotLinear u_B (-θ_B / 2) u_A) = rotLinear u_B (θ_B / 2) u_A := by
      have h := congrArg (fun L : E3 ≃ₗᵢ[ℝ] E3 ↦ L u_A) (rotLinear_add u_B θ_B (-θ_B / 2))
      rw [show θ_B + -θ_B / 2 = θ_B / 2 by ring] at h
      exact h.symm
    rw [h1, map_sub, h2, map_smul, rotLinear_self huB, rotLinear_apply huB]
    module
  have hsplit : compHalfVec u_B u_A θ_B θ_A =
      Real.sin (θ_A / 2) • (Real.cos (θ_B / 2) • u_A + Real.sin (θ_B / 2) • crossE u_A u_B) +
        (Real.cos (θ_A / 2) * Real.sin (θ_B / 2)) • u_B := by
    rw [compHalfVec_def]; module
  rw [hsplit, map_add, map_smul, hhalf, map_smul, rotLinear_self huB, compHalfVec_def]
  module

/-- Composition of two skew-axis rotations factored into a rotation through the first basepoint
followed by the chord translation `T' = (f_B * f_A) p_A - p_A`. -/
theorem skew_comp_eq_rel_rot_trans (p_A p_B : E3) {u_A u_B : E3} (huA : ‖u_A‖ = 1)
    (huB : ‖u_B‖ = 1) (θ_A θ_B θ_C : ℝ) (hv : compHalfVec u_A u_B θ_A θ_B ≠ 0)
    (hcos : Real.cos (θ_C / 2) = compHalfCos u_A u_B θ_A θ_B)
    (hsin : Real.sin (θ_C / 2) = ‖compHalfVec u_A u_B θ_A θ_B‖) :
    let f_A := axisRotation p_A u_A θ_A
    let f_B := axisRotation p_B u_B θ_B
    let v_C := compHalfVec u_A u_B θ_A θ_B
    let T' := (f_B * f_A) p_A - p_A
    f_B * f_A = translation T' * axisRotation p_A (‖v_C‖⁻¹ • v_C) θ_C := by
  intro f_A f_B v_C T'
  have hlin : (f_B * f_A).linearIsometryEquiv = rotLinear (‖v_C‖⁻¹ • v_C) θ_C := by
    rw [← composition_half_angle_rotLinear huA huB θ_A θ_B θ_C hv hcos hsin]
    apply LinearIsometryEquiv.ext; intro x
    have h := (f_B * f_A).map_vsub x 0
    simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, vsub_eq_sub, sub_zero,
      LinearIsometryEquiv.trans_apply, f_A, f_B, axisRotation_apply] at h ⊢
    rw [h]
    have h1 : rotLinear u_A θ_A (x - p_A) + p_A - p_B =
        rotLinear u_A θ_A x + (rotLinear u_A θ_A (-p_A) + p_A - p_B) := by
      rw [map_sub, map_neg]; abel
    have h2 : rotLinear u_A θ_A (0 - p_A) + p_A - p_B = rotLinear u_A θ_A (-p_A) + p_A - p_B := by
      simp
    rw [h1, h2, map_add]; abel
  apply AffineIsometryEquiv.ext; intro x
  have hfx : (f_B * f_A) x - (f_B * f_A) p_A = (f_B * f_A).linearIsometryEquiv (x - p_A) := by
    simpa [vsub_eq_sub] using ((f_B * f_A).map_vsub x p_A).symm
  rw [hlin] at hfx
  have h1 : (f_B * f_A) x = rotLinear (‖v_C‖⁻¹ • v_C) θ_C (x - p_A) + (f_B * f_A) p_A :=
    eq_add_of_sub_eq hfx
  rw [h1]
  simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, translation_apply,
    axisRotation_apply, T']
  abel

/-- Rodrigues's isosceles equal-inclination theorem for two skew rotations: the two legs `AB` and
`BA_f` of the chord isosceles triangle project equally onto the resultant axis `u_C`, so the
absolute translation equals `2 ⟪d, u_C⟫`. -/
theorem skew_comp_isosceles_equal_inclination (p_A p_B : E3) {u_A u_B : E3}
    (huB : ‖u_B‖ = 1)
    (hdA : ⟪p_B - p_A, u_A⟫_ℝ = 0) (hdB : ⟪p_B - p_A, u_B⟫_ℝ = 0) (θ_A θ_B : ℝ) :
    let f_A := axisRotation p_A u_A θ_A
    let f_B := axisRotation p_B u_B θ_B
    let d := p_B - p_A
    let v_C := compHalfVec u_A u_B θ_A θ_B
    let T' := (f_B * f_A) p_A - p_A
    ‖f_B p_A - p_B‖ = ‖d‖ ∧
    ⟪f_B p_A - p_B, v_C⟫_ℝ = ⟪d, v_C⟫_ℝ ∧
    ⟪T', v_C⟫_ℝ = 2 * ⟪d, v_C⟫_ℝ ∧
    (v_C ≠ 0 →
      ⟪f_B p_A - p_B, ‖v_C‖⁻¹ • v_C⟫_ℝ = ⟪d, ‖v_C‖⁻¹ • v_C⟫_ℝ ∧
      ⟪T', ‖v_C‖⁻¹ • v_C⟫_ℝ = 2 * ⟪d, ‖v_C‖⁻¹ • v_C⟫_ℝ) := by
  intro f_A f_B d v_C T'
  have hBAf : f_B p_A - p_B = -rotLinear u_B θ_B d := by
    simp only [f_B, axisRotation_apply, add_sub_cancel_right, d]
    rw [show p_A - p_B = -(p_B - p_A) by abel, map_neg]
  have hisosc : ‖f_B p_A - p_B‖ = ‖d‖ := by
    rw [hBAf, norm_neg, (rotLinear u_B θ_B).norm_map]
  have hdv_swap : ⟪d, compHalfVec u_B u_A θ_B θ_A⟫_ℝ = -⟪d, v_C⟫_ℝ := by
    simp only [d, v_C, compHalfVec_def, inner_add_right, inner_smul_right, hdA, hdB,
      crossE_anticomm u_A u_B, inner_neg_right]
    ring
  have heq_vC : ⟪f_B p_A - p_B, v_C⟫_ℝ = ⟪d, v_C⟫_ℝ := by
    rw [hBAf]
    change ⟪-rotLinear u_B θ_B d, compHalfVec u_A u_B θ_A θ_B⟫_ℝ = ⟪d, v_C⟫_ℝ
    rw [← rotLinear_compHalfVec_swap huB θ_A θ_B, inner_neg_left,
      (rotLinear u_B θ_B).inner_map_map, hdv_swap, neg_neg]
  have hT'_eq : T' = d + (f_B p_A - p_B) := by
    have hfA : f_A p_A = p_A := by simp [f_A]
    simp only [T', AffineIsometryEquiv.coe_mul, Function.comp_apply, hfA, d]; abel
  have hT'_vC : ⟪T', v_C⟫_ℝ = 2 * ⟪d, v_C⟫_ℝ := by rw [hT'_eq, inner_add_left, heq_vC]; ring
  have hunit : v_C ≠ 0 →
      ⟪f_B p_A - p_B, ‖v_C‖⁻¹ • v_C⟫_ℝ = ⟪d, ‖v_C‖⁻¹ • v_C⟫_ℝ ∧
      ⟪T', ‖v_C‖⁻¹ • v_C⟫_ℝ = 2 * ⟪d, ‖v_C‖⁻¹ • v_C⟫_ℝ := fun _ ↦
    ⟨by simp [inner_smul_right, heq_vC], by simp [inner_smul_right, hT'_vC]; ring⟩
  exact ⟨hisosc, heq_vC, hT'_vC, hunit⟩

/-- Altitude projection of the common perpendicular `d` onto the Euler–Rodrigues vector `v_C`. -/
theorem skew_comp_altitude_formula {d u_A u_B : E3} (hdA : ⟪d, u_A⟫_ℝ = 0)
    (hdB : ⟪d, u_B⟫_ℝ = 0) (θ_A θ_B : ℝ) :
    ⟪d, compHalfVec u_A u_B θ_A θ_B⟫_ℝ =
      Real.sin (θ_A / 2) * Real.sin (θ_B / 2) * ⟪d, crossE u_B u_A⟫_ℝ := by
  simp only [compHalfVec_def, inner_add_right, inner_smul_right, hdA, hdB]
  ring

/-- Rodrigues's conjugate-axes invariant in signed vector form and unsigned distance-angle form
`|T| * ‖v_C‖ = 2 * D * sin ν * |sin(θ_A / 2)| * |sin(θ_B / 2)|`. -/
theorem rodrigues_conjugate_axes_invariant (p_A p_B : E3) {u_A u_B : E3}
    (huA : ‖u_A‖ = 1) (huB : ‖u_B‖ = 1)
    (hdA : ⟪p_B - p_A, u_A⟫_ℝ = 0) (hdB : ⟪p_B - p_A, u_B⟫_ℝ = 0) (θ_A θ_B : ℝ) :
    let f_A := axisRotation p_A u_A θ_A
    let f_B := axisRotation p_B u_B θ_B
    let d := p_B - p_A
    let v_C := compHalfVec u_A u_B θ_A θ_B
    let T' := (f_B * f_A) p_A - p_A
    ⟪T', v_C⟫_ℝ = 2 * Real.sin (θ_A / 2) * Real.sin (θ_B / 2) * ⟪d, crossE u_B u_A⟫_ℝ ∧
    |⟪T', v_C⟫_ℝ| = 2 * ‖d‖ * Real.sin (InnerProductGeometry.angle u_A u_B) *
      |Real.sin (θ_A / 2)| * |Real.sin (θ_B / 2)| ∧
    (v_C ≠ 0 →
      |⟪T', ‖v_C‖⁻¹ • v_C⟫_ℝ| * ‖v_C‖ =
        2 * ‖d‖ * Real.sin (InnerProductGeometry.angle u_A u_B) *
          |Real.sin (θ_A / 2)| * |Real.sin (θ_B / 2)|) := by
  intro f_A f_B d v_C T'
  have hproj := (skew_comp_isosceles_equal_inclination p_A p_B huB hdA hdB θ_A θ_B).2.2.1
  have halt := skew_comp_altitude_formula hdA hdB θ_A θ_B
  have hvec : ⟪T', v_C⟫_ℝ =
      2 * Real.sin (θ_A / 2) * Real.sin (θ_B / 2) * ⟪d, crossE u_B u_A⟫_ℝ := by
    rw [hproj, halt]; ring
  have hd_cross : |⟪d, crossE u_B u_A⟫_ℝ| =
      ‖d‖ * Real.sin (InnerProductGeometry.angle u_A u_B) := by
    have hc0 : crossE (crossE u_B u_A) d = 0 := by
      rw [crossE_crossE_left, real_inner_comm d u_B, hdB, real_inner_comm d u_A, hdA]; simp
    have hsq : |⟪d, crossE u_B u_A⟫_ℝ| ^ 2 = (‖d‖ * ‖crossE u_A u_B‖) ^ 2 := by
      have h := norm_crossE_sq (crossE u_B u_A) d
      have hnorm : ‖crossE u_B u_A‖ = ‖crossE u_A u_B‖ := by rw [crossE_anticomm, norm_neg]
      rw [hc0, norm_zero, zero_pow two_ne_zero, real_inner_comm d (crossE u_B u_A), hnorm] at h
      rw [sq_abs]
      nlinarith
    have hnn1 : 0 ≤ |⟪d, crossE u_B u_A⟫_ℝ| := abs_nonneg _
    have hnn2 : 0 ≤ ‖d‖ * ‖crossE u_A u_B‖ := by positivity
    rw [← norm_crossE_eq_sin_angle huA huB]
    nlinarith
  have habs : |⟪T', v_C⟫_ℝ| = 2 * ‖d‖ * Real.sin (InnerProductGeometry.angle u_A u_B) *
      |Real.sin (θ_A / 2)| * |Real.sin (θ_B / 2)| := by
    rw [hvec, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hd_cross]; ring
  have hunit : v_C ≠ 0 →
      |⟪T', ‖v_C‖⁻¹ • v_C⟫_ℝ| * ‖v_C‖ =
        2 * ‖d‖ * Real.sin (InnerProductGeometry.angle u_A u_B) *
          |Real.sin (θ_A / 2)| * |Real.sin (θ_B / 2)| := by
    intro hv
    have hpos : 0 < ‖v_C‖ := norm_pos_iff.mpr hv
    rw [inner_smul_right, abs_mul, abs_inv, abs_of_pos hpos, mul_comm ‖v_C‖⁻¹, mul_assoc,
      inv_mul_cancel₀ hpos.ne', mul_one, habs]
  exact ⟨hvec, habs, hunit⟩

/-- Tetrahedral-volume formulation of Rodrigues's conjugate invariant: opposite edges along the
conjugate axes with lengths proportional to `sin(θ_A / 2)` and `sin(θ_B / 2)` span a tetrahedron
of volume `(1 / 12) * k² * |T| * ‖v_C‖`. -/
theorem tetrahedron_volume_conjugate_invariant (p_A p_B a₁ a₂ b₁ b₂ : E3) {u_A u_B : E3}
    (huA : ‖u_A‖ = 1) (huB : ‖u_B‖ = 1)
    (hdA : ⟪p_B - p_A, u_A⟫_ℝ = 0) (hdB : ⟪p_B - p_A, u_B⟫_ℝ = 0) (θ_A θ_B k : ℝ)
    (ha₁ : ∃ s_A : ℝ, a₁ = p_A + s_A • u_A) (ha₂ : a₂ - a₁ = (k * Real.sin (θ_A / 2)) • u_A)
    (hb₁ : ∃ s_B : ℝ, b₁ = p_B + s_B • u_B) (hb₂ : b₂ - b₁ = (k * Real.sin (θ_B / 2)) • u_B)
    (hv : compHalfVec u_A u_B θ_A θ_B ≠ 0) :
    let f_A := axisRotation p_A u_A θ_A
    let f_B := axisRotation p_B u_B θ_B
    let v_C := compHalfVec u_A u_B θ_A θ_B
    let T := ⟪(f_B * f_A) p_A - p_A, ‖v_C‖⁻¹ • v_C⟫_ℝ
    (1 / 6 : ℝ) * |⟪b₁ - a₁, crossE (a₂ - a₁) (b₂ - b₁)⟫_ℝ| =
      (1 / 12 : ℝ) * k ^ 2 * |T| * ‖v_C‖ := by
  intro f_A f_B v_C T
  rcases ha₁ with ⟨s_A, rfl⟩
  rcases hb₁ with ⟨s_B, rfl⟩
  have hdiff : (p_B + s_B • u_B) - (p_A + s_A • u_A) = (p_B - p_A) + s_B • u_B - s_A • u_A := by
    abel
  have hcross : crossE (a₂ - (p_A + s_A • u_A)) (b₂ - (p_B + s_B • u_B)) =
      (-(k ^ 2 * Real.sin (θ_A / 2) * Real.sin (θ_B / 2))) • crossE u_B u_A := by
    rw [ha₂, hb₂, crossE_smul_left, crossE_smul_right, crossE_anticomm u_A u_B]
    module
  have htriple : ⟪(p_B + s_B • u_B) - (p_A + s_A • u_A),
      crossE (a₂ - (p_A + s_A • u_A)) (b₂ - (p_B + s_B • u_B))⟫_ℝ =
      -(1 / 2 : ℝ) * k ^ 2 * ⟪(f_B * f_A) p_A - p_A, v_C⟫_ℝ := by
    have hinv := (rodrigues_conjugate_axes_invariant p_A p_B huA huB hdA hdB θ_A θ_B).1
    rw [hdiff, hcross, inner_smul_right, inner_sub_left, inner_add_left, inner_smul_left,
      inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real, inner_self_crossE,
      inner_crossE_self]
    simp only [mul_zero, add_zero, sub_zero]
    rw [hinv]; ring
  have hpos : 0 < ‖v_C‖ := norm_pos_iff.mpr hv
  have hT_scale : |⟪(f_B * f_A) p_A - p_A, v_C⟫_ℝ| = |T| * ‖v_C‖ := by
    simp only [T, inner_smul_right, abs_mul, abs_inv, abs_of_pos hpos]
    field_simp [hpos.ne']
  rw [htriple, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_nonneg (sq_nonneg k), hT_scale]
  ring

/-! ### 8. Composition of general and infinitesimal displacements -/

/-- Matrix-vector composition law `(R₂, δ₂) ∘ (R₁, δ₁) = (R₂ R₁, R₂ δ₁ + δ₂)` for affine
isometries of `E3`. -/
theorem rigidOfMatrix_mul_decomp (R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ)
    (hR₁ : R₁ ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hR₂ : R₂ ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (δ₁ δ₂ : E3) :
    rigidOfMatrix R₂ hR₂ δ₂ * rigidOfMatrix R₁ hR₁ δ₁ =
      rigidOfMatrix (R₂ * R₁) (Submonoid.mul_mem _ hR₂ hR₁) (toE3 (R₂ *ᵥ ofE3 δ₁) + δ₂) := by
  apply AffineIsometryEquiv.ext; intro x
  simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, rigidOfMatrix_apply, map_add,
    ofE3_toE3, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  abel

/-- First-order composition of two smooth rigid-motion curves is additive in both translations and
rotations and independent of the order of succession. -/
theorem hasDerivAt_comp_rigid_curve (u₁ u₂ v₁ v₂ x : E3) (θ₁ θ₂ : ℝ) :
    let f₁ : ℝ → E3 ≃ᵃⁱ[ℝ] E3 :=
      fun ε ↦ translation (ε • v₁) * (rotLinear u₁ (ε * θ₁)).toAffineIsometryEquiv
    let f₂ : ℝ → E3 ≃ᵃⁱ[ℝ] E3 :=
      fun ε ↦ translation (ε • v₂) * (rotLinear u₂ (ε * θ₂)).toAffineIsometryEquiv
    HasDerivAt (fun ε : ℝ ↦ (f₂ ε * f₁ ε) x)
      ((v₁ + v₂) + crossE (θ₁ • u₁ + θ₂ • u₂) x) 0 := by
  intro f₁ f₂
  have hd_rot := hasDerivAt_comp_rotLinear_apply u₁ u₂ x θ₁ θ₂
  have hd_v₁ := hasDerivAt_comp_rotLinear_apply 0 u₂ v₁ 0 θ₂
  refine hasDerivAt_E3_of_coord fun i ↦ ?_
  have hfun : (fun ε : ℝ ↦ ((f₂ ε * f₁ ε) x) i) =
      fun ε : ℝ ↦ (rotLinear u₂ (ε * θ₂) (rotLinear u₁ (ε * θ₁) x)) i +
        ε * (rotLinear u₂ (ε * θ₂) v₁) i + ε * v₂ i := by
    ext ε
    have hpt : (f₂ ε * f₁ ε) x =
        rotLinear u₂ (ε * θ₂) (rotLinear u₁ (ε * θ₁) x) +
          ε • rotLinear u₂ (ε * θ₂) v₁ + ε • v₂ := by
      simp [f₁, f₂, map_add, map_smul, add_assoc]
    rw [hpt]; rfl
  rw [hfun]
  have hcoord : ∀ (g : ℝ → E3) (g' : E3), HasDerivAt g g' 0 →
      HasDerivAt (fun ε : ℝ ↦ g ε i) (g' i) 0 := fun g g' hg ↦ by
    have h := (ofE3.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hg)
    exact (hasDerivAt_pi.mp h) i
  have h1 := hcoord _ _ hd_rot
  have h2 : HasDerivAt (fun ε : ℝ ↦ (rotLinear u₂ (ε * θ₂) v₁) i)
      (crossE (θ₂ • u₂) v₁ i) 0 := by
    have h := hcoord _ _ hd_v₁
    have hfun2 : (fun ε : ℝ ↦ (rotLinear u₂ (ε * θ₂) (rotLinear 0 (ε * 0) v₁)) i) =
        fun ε : ℝ ↦ (rotLinear u₂ (ε * θ₂) v₁) i := by
      ext ε; simp [rotLinear_zero]
    have hval2 : crossE ((0 : ℝ) • (0 : E3) + θ₂ • u₂) v₁ i = crossE (θ₂ • u₂) v₁ i := by
      simp
    rwa [hfun2, hval2] at h
  have h3 : HasDerivAt (fun ε : ℝ ↦ ε * (rotLinear u₂ (ε * θ₂) v₁) i) (v₁ i) 0 := by
    have h := (hasDerivAt_id' (0 : ℝ)).fun_mul h2
    have hval3 : 1 * (rotLinear u₂ (0 * θ₂) v₁) i + 0 * crossE (θ₂ • u₂) v₁ i = v₁ i := by
      simp [rotLinear_zero]
    rwa [hval3] at h
  have h4 : HasDerivAt (fun ε : ℝ ↦ ε * v₂ i) (v₂ i) 0 := hasDerivAt_mul_const (v₂ i)
  have hsum := (h1.fun_add h3).fun_add h4
  have hval : crossE (θ₁ • u₁ + θ₂ • u₂) x i + v₁ i + v₂ i =
      ((v₁ + v₂) + crossE (θ₁ • u₁ + θ₂ • u₂) x) i := by
    change _ = (v₁ i + v₂ i) + crossE (θ₁ • u₁ + θ₂ • u₂) x i; ring
  rwa [hval] at hsum

end Papers.arxiv_2211_07787
