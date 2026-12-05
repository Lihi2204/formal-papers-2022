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

public import PaperLib.Analysis.CalculusOfVariations.IdentityPerturbation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2211_07787.Defs

import PaperLib.Dynamics.RigidBody.FrameMotion
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Instances.Matrix
import Papers.arxiv_2211_07787.RotationComposition
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.LinearAlgebra.Matrix.CrossProduct

/-!
# Infinitesimal Displacements, Equilibrium, Statics, and Virtual Work (Rodrigues 1840)

Formalization of Sections 22–26 and 33–33.1 of Olinde Rodrigues's 1840 memoir as translated and
annotated by Richard Friedberg (`arXiv:2211.07787v1`), proved under standard Lean axioms.

## Main declarations

* **Section 22**: `isInfinitesimalRigidMotion_iff_existsUnique_cross`,
  `infinitesimal_composition_additive`, `isInfinitesimalRigidMotion_sum_cross`,
  `hasDerivAt_prod_finite_displacements`, `hasDerivAt_prod_finite_displacements_perm`.
* **Section 23**: `crossE_basis0`, `crossE_basis1`, `crossE_basis2`,
  `elementary_rotations_coords`, `elementary_rotations_decomp`.
* **Section 24**: `infinitesimal_central_axis_decomp`, `infinitesimal_line_moment_eq`,
  `line_moment_invariant_along_axes`, `abs_line_moment_eq_dist_mul_sin_angle`,
  `exists_common_perpendicular_of_crossE_ne_zero`, `infinitesimal_screw_composition`.
* **Section 25**: `infinitesimal_equilibrium_iff`, `infinitesimal_pure_rotations_equilibrium_iff`.
* **Section 26**: `wrench_poinsot_central_axis`, `parallel_rotations_center_of_gravity`,
  `parallel_equal_rotations_centroid`.
* **Section 33**: `static_equilibrium_iff_moments_zero`, `single_point_equilibrium_iff`,
  `action_reaction_zero_force_and_torque`, `internal_central_forces_cancel`.
* **Subsection 33.1**: `virtual_work_rotation_eq_torque`, `principle_of_virtual_work`,
  `lagrange_multipliers_linear_constraints`, `trace_fderiv_eq_fderivDivergence`,
  `variational_multiple_integral_formula`, `variational_multiple_integral_formula_of_hasDerivAt`,
  `variational_multiple_integral_unit_ball_scaling`.

## Source correspondence

From `RF.tex` (`arXiv:2211.07787v1`):
Sections 22 (`\eqref{deltainftesorig}`–`\eqref{deltainftesxyz}`), 23 (`\eqref{delprg}`–
`\eqref{delghl}`), 24 (`\eqref{delrinftesmod}`–`\eqref{delSrot}`, repaired `\eqref{compinftes}`),
25 (`\eqref{delS0}`–`\eqref{SumthDnu0}`), 26 (`\eqref{centaxcomp0}`–`\eqref{xyzSig}`),
33 (`\eqref{SigthD}`–`\eqref{SigPDnu}`), and 33.1 (`\eqref{PDdp}`, `\eqref{SigPdp}`,
`\eqref{SiglamdelL}`–`\eqref{SigPp+Rr}`, `\eqref{nonlin}`, `\eqref{nonlinmod}`).

## Formalization Notes

Equations `\eqref{compinftes}` (lines 3021–3023) and `\eqref{TThetc0}` (lines 3151–3153) of
`RF.tex` contain transcription slips in the cyclic direction-cosine indices; the vector theorems
`infinitesimal_screw_composition` and `parallel_rotations_center_of_gravity` formalize the exact
cross-product identities.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2211_07787

/-! ### 1. Section 22: Infinitesimal rigid motions and additive composition -/

private lemma crossE_eq_zero_of_forall {w : E3} (h : ∀ r : E3, crossE w r = 0) : w = 0 := by
  have h0 : ofE3 w 0 = 0 := by
    have := congrArg (fun x ↦ ofE3 x 2) (h (toE3 ![0, 1, 0]))
    rw [ofE3_crossE, ofE3_toE3, map_zero] at this
    simpa [crossProduct] using this
  have h1 : ofE3 w 1 = 0 := by
    have := congrArg (fun x ↦ ofE3 x 0) (h (toE3 ![0, 0, 1]))
    rw [ofE3_crossE, ofE3_toE3, map_zero] at this
    simpa [crossProduct] using this
  have h2 : ofE3 w 2 = 0 := by
    have := congrArg (fun x ↦ ofE3 x 1) (h (toE3 ![1, 0, 0]))
    rw [ofE3_crossE, ofE3_toE3, map_zero] at this
    simpa [crossProduct] using this
  apply ofE3.injective
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Uniqueness of the translation and angular-velocity pair `(δ, q)` determining an affine
cross-product field `r ↦ δ + q × r`. -/
theorem eq_of_add_crossE_eq {δ₁ δ₂ q₁ q₂ : E3}
    (h : ∀ r : E3, δ₁ + crossE q₁ r = δ₂ + crossE q₂ r) :
    δ₁ = δ₂ ∧ q₁ = q₂ := by
  have hδ : δ₁ = δ₂ := by simpa using h 0
  refine ⟨hδ, sub_eq_zero.mp (crossE_eq_zero_of_forall fun r ↦ ?_)⟩
  have hr := h r
  rw [hδ] at hr
  rw [crossE_sub_left, sub_eq_zero]
  exact add_left_cancel hr

/-- Classification of infinitesimal rigid motions on `E3` (`\eqref{deltainftesorig}`): a map
`v : E3 → E3` is an infinitesimal rigid motion if and only if there exists a unique pair
`(δ, q) : E3 × E3` such that `v r = δ + crossE q r` for all `r : E3`. -/
theorem isInfinitesimalRigidMotion_iff_existsUnique_cross {v : E3 → E3} :
    EuclideanGeometry.IsInfinitesimalRigidMotion v ↔
      ∃! p : E3 × E3, ∀ r : E3, v r = p.1 + crossE p.2 r := by
  constructor
  · intro hv
    obtain ⟨⟨A, δ⟩, hA, -⟩ :=
      EuclideanGeometry.isInfinitesimalRigidMotion_iff_existsUnique.mp hv
    let M : skewAdjoint (Matrix (Fin 3) (Fin 3) ℝ) :=
      EuclideanGeometry.skewSymmetricLinearEquivSkewAdjointMatrix 3 A
    let q : E3 := toE3 (Matrix.skewAdjointLinearEquivFin3 M)
    have hM_eq : (M : Matrix (Fin 3) (Fin 3) ℝ) = TauCeti.crossProductMatrix ℝ (ofE3 q) := by
      have hsymm : Matrix.skewAdjointLinearEquivFin3.symm (ofE3 q) = M := by
        rw [show ofE3 q = Matrix.skewAdjointLinearEquivFin3 M from ofE3_toE3 _,
          LinearEquiv.symm_apply_apply]
      rw [← hsymm, Matrix.skewAdjointLinearEquivFin3_symm_apply]
    have hAq : ∀ r : E3, A.1 r = crossE q r := fun r ↦ by
      apply ofE3.injective
      have hrepr : ∀ y : E3,
          ⇑((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.repr y) = ofE3 y := fun y ↦ by
        ext i; simp [EuclideanSpace.basisFun_repr]
      have hmul := LinearMap.toMatrix_mulVec_repr
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis A.1 r
      rw [hrepr (A.1 r), hrepr r] at hmul
      change (M : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ofE3 r = ofE3 (A.1 r) at hmul
      rw [← hmul, hM_eq, TauCeti.crossProductMatrix_mulVec, ofE3_crossE]
    refine ⟨(δ, q), fun r ↦ ?_, fun p hp ↦ ?_⟩
    · rw [hA r, hAq r, add_comm]
    · have heq := eq_of_add_crossE_eq fun r ↦ (hp r).symm.trans (by rw [hA r, hAq r, add_comm])
      exact Prod.ext heq.1 heq.2
  · rintro ⟨⟨δ, q⟩, h, -⟩ x y
    rw [h x, h y, add_sub_add_left_eq_sub, ← crossE_sub_right, inner_crossE_right]

private lemma sum_crossE_left {ι : Type*} (s : Finset ι) (q : ι → E3) (r : E3) :
    ∑ i ∈ s, crossE (q i) r = crossE (∑ i ∈ s, q i) r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, crossE_add_left]

private lemma sum_crossE_right {ι : Type*} (s : Finset ι) (u : E3) (v : ι → E3) :
    ∑ i ∈ s, crossE u (v i) = crossE u (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, crossE_add_right]

/-- Additive composition of infinitesimal rigid motions (`\eqref{delqsucc}`–
`\eqref{deltainftesxyz}`): summing infinitesimal fields `δ i + q i × r` adds their translation
and rotation elements componentwise, independently of summation order. -/
theorem infinitesimal_composition_additive {ι : Type*} (s : Finset ι)
    (δ q : ι → E3) (r : E3) :
    ∑ i ∈ s, (δ i + crossE (q i) r) = (∑ i ∈ s, δ i) + crossE (∑ i ∈ s, q i) r := by
  rw [Finset.sum_add_distrib, sum_crossE_left]

/-- Any finite sum of infinitesimal rigid motions `δ i + q i × r` is an infinitesimal rigid
motion. -/
theorem isInfinitesimalRigidMotion_sum_cross {ι : Type*} (s : Finset ι) (δ q : ι → E3) :
    EuclideanGeometry.IsInfinitesimalRigidMotion (fun r ↦ ∑ i ∈ s, (δ i + crossE (q i) r)) := by
  rw [isInfinitesimalRigidMotion_iff_existsUnique_cross]
  refine ⟨(∑ i ∈ s, δ i, ∑ i ∈ s, q i),
    fun r ↦ infinitesimal_composition_additive s δ q r, fun p hp ↦ ?_⟩
  have heq := eq_of_add_crossE_eq fun r ↦
    (hp r).symm.trans (infinitesimal_composition_additive s δ q r)
  exact Prod.ext heq.1 heq.2

private lemma prod_finite_displacements_zero (l : List (E3 × E3)) (r : E3) :
    (l.map fun p ↦ translation ((0 : ℝ) • p.1) * axisRotation 0 p.2 0).prod r = r := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [List.map_cons, List.prod_cons, AffineIsometryEquiv.coe_mul, Function.comp_apply, ih,
      zero_smul, translation_zero, axisRotation_zero, mul_one]
    rfl

/-- First-order derivative at `ε = 0` of composing a finite sequence of finite displacements
`ε ↦ ∏ (translation (ε • δ_i) * axisRotation 0 q_i ε)` equals the additive infinitesimal motion
`(∑ δ_i) + (∑ q_i) × r` (Section 22). -/
theorem hasDerivAt_prod_finite_displacements (l : List (E3 × E3)) (r : E3) :
    HasDerivAt
      (fun ε : ℝ ↦
        (l.map fun p ↦ translation (ε • p.1) * axisRotation 0 p.2 ε).prod r)
      ((l.map Prod.fst).sum + crossE (l.map Prod.snd).sum r) 0 := by
  induction l with
  | nil =>
    have hfun : (fun ε : ℝ ↦
        (([] : List (E3 × E3)).map fun p ↦ translation (ε • p.1) * axisRotation 0 p.2 ε).prod r) =
        fun _ ↦ r := by ext ε; rfl
    rw [hfun, List.map_nil, List.map_nil, List.sum_nil, crossE_zero_left, add_zero]
    exact hasDerivAt_const (0 : ℝ) r
  | cons a rest ih =>
    rcases a with ⟨δ, q⟩
    let g : ℝ → E3 := fun ε ↦
      (rest.map fun p ↦ translation (ε • p.1) * axisRotation 0 p.2 ε).prod r
    let g' : E3 := (rest.map Prod.fst).sum + crossE (rest.map Prod.snd).sum r
    have hg0 : g 0 = r := prod_finite_displacements_zero rest r
    have hof_g : HasDerivAt (fun ε ↦ ofE3 (g ε)) (ofE3 g') 0 :=
      ofE3.hasFDerivAt.comp_hasDerivAt 0 ih
    have hR : ∀ i j : Fin 3,
        HasDerivAt (fun ε : ℝ ↦ rotMatrix (ofE3 q) ε i j)
          ((rotMatrix (ofE3 q) 0 * TauCeti.crossProductMatrix ℝ (ofE3 q)) i j) 0 := fun i j ↦ by
      simpa only [rotMatrix_def] using
        Dynamics.hasDerivAt_exp_smul_entry (TauCeti.crossProductMatrix ℝ (ofE3 q)) 0 i j
    have hmv := Dynamics.hasDerivAt_mulVec_frame hR hof_g
    rw [rotMatrix_zero, Matrix.one_mul, Matrix.one_mulVec, hg0,
      TauCeti.crossProductMatrix_mulVec] at hmv
    have hto := toE3.hasFDerivAt.comp_hasDerivAt 0 hmv
    have htr : HasDerivAt (fun ε : ℝ ↦ ε • δ) δ 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).smul_const δ
      rw [one_smul] at h
      exact h
    have hsum := hto.add htr
    have hfun : (fun ε : ℝ ↦
        ((⟨δ, q⟩ :: rest).map fun p ↦ translation (ε • p.1) * axisRotation 0 p.2 ε).prod r) =
        fun ε : ℝ ↦ toE3 (rotMatrix (ofE3 q) ε *ᵥ ofE3 (g ε)) + ε • δ := by
      ext ε
      simp only [List.map_cons, List.prod_cons, AffineIsometryEquiv.coe_mul, Function.comp_apply,
        translation_apply, axisRotation_apply, sub_zero, add_zero, rotLinear_def,
        matrixToLinear_apply, g]
    rw [hfun]
    refine hsum.congr_deriv ?_
    simp only [List.map_cons, List.sum_cons, ContinuousLinearEquiv.coe_coe, map_add, toE3_ofE3,
      ← crossE_def, crossE_add_left, g']
    abel

/-- Order-independence of composing successive infinitesimal displacements: any permutation of
the displacement list yields the same first-order derivative at `ε = 0`. -/
theorem hasDerivAt_prod_finite_displacements_perm {l₁ l₂ : List (E3 × E3)} (h : l₁.Perm l₂)
    (r : E3) :
    HasDerivAt
      (fun ε : ℝ ↦
        (l₁.map fun p ↦ translation (ε • p.1) * axisRotation 0 p.2 ε).prod r)
      ((l₂.map Prod.fst).sum + crossE (l₂.map Prod.snd).sum r) 0 := by
  rw [← (h.map Prod.fst).sum_eq, ← (h.map Prod.snd).sum_eq]
  exact hasDerivAt_prod_finite_displacements l₁ r

/-! ### 2. Section 23: Elementary rotations about coordinate axes -/

/-- Elementary rotation field about the `x`-axis (`toE3 ![1, 0, 0]`). -/
theorem crossE_basis0 (r : E3) : crossE (toE3 ![1, 0, 0]) r = toE3 ![0, -r 2, r 1] := by
  apply ofE3.injective
  rw [ofE3_crossE, ofE3_toE3, ofE3_toE3]
  ext i
  fin_cases i <;> simp [crossProduct]

/-- Elementary rotation field about the `y`-axis (`toE3 ![0, 1, 0]`). -/
theorem crossE_basis1 (r : E3) : crossE (toE3 ![0, 1, 0]) r = toE3 ![r 2, 0, -r 0] := by
  apply ofE3.injective
  rw [ofE3_crossE, ofE3_toE3, ofE3_toE3]
  ext i
  fin_cases i <;> simp [crossProduct]

/-- Elementary rotation field about the `z`-axis (`toE3 ![0, 0, 1]`). -/
theorem crossE_basis2 (r : E3) : crossE (toE3 ![0, 0, 1]) r = toE3 ![-r 1, r 0, 0] := by
  apply ofE3.injective
  rw [ofE3_crossE, ofE3_toE3, ofE3_toE3]
  ext i
  fin_cases i <;> simp [crossProduct]

/-- Explicit coordinate expressions for elementary axis rotations (`\eqref{delprg}`–
`\eqref{delghl}`): `(θ • t) × r` and its opposite-sign counterpart `r × (θ • t)` matching
Rodrigues's sign convention. -/
theorem elementary_rotations_coords (θ : ℝ) (t r : E3) :
    crossE (θ • t) r =
        toE3 ![θ * (t 1 * r 2 - t 2 * r 1), θ * (t 2 * r 0 - t 0 * r 2),
          θ * (t 0 * r 1 - t 1 * r 0)] ∧
      crossE r (θ • t) =
        toE3 ![θ * (r 1 * t 2 - r 2 * t 1), θ * (r 2 * t 0 - r 0 * t 2),
          θ * (r 0 * t 1 - r 1 * t 0)] := by
  constructor <;>
  · apply ofE3.injective
    rw [ofE3_crossE, ofE3_toE3, map_smul]
    ext i
    fin_cases i <;> simp [crossProduct]

/-- Decomposition of an infinitesimal rotation `θ • t` into three elementary rotations about the
coordinate axes (`\eqref{delprg}`–`\eqref{delghl}`). -/
theorem elementary_rotations_decomp (θ : ℝ) (t r : E3) :
    crossE (θ • t) r =
      (θ * t 0) • crossE (toE3 ![1, 0, 0]) r +
      (θ * t 1) • crossE (toE3 ![0, 1, 0]) r +
      (θ * t 2) • crossE (toE3 ![0, 0, 1]) r := by
  apply ofE3.injective
  simp only [crossE_basis0, crossE_basis1, crossE_basis2, map_add, map_smul, ofE3_crossE,
    ofE3_toE3]
  ext i
  fin_cases i <;> simp [crossProduct] <;> ring

/-! ### 3. Section 24: Infinitesimal screw form, line moments, and composition -/

/-- Central-axis decomposition of an infinitesimal rigid motion (`\eqref{delrinftesmod}`,
`\eqref{deldecomp}`): for `q = θ • u` with `‖u‖ = 1` and `θ ≠ 0`, setting `t = ⟪δ, u⟫_ℝ` and
`W = θ⁻¹ • (u × δ)` gives a point `W ⊥ u` on the central axis such that
`δ + (θ • u) × r = t • u + (θ • u) × (r - W)` for all `r : E3`. -/
theorem infinitesimal_central_axis_decomp (δ : E3) {u : E3} (hu : ‖u‖ = 1)
    {θ : ℝ} (hθ : θ ≠ 0) :
    let t : ℝ := ⟪δ, u⟫_ℝ
    let W : E3 := θ⁻¹ • crossE u δ
    ⟪W, u⟫_ℝ = 0 ∧
      (∀ s : ℝ, δ + crossE (θ • u) (W + s • u) = t • u) ∧
      ∀ r : E3, δ + crossE (θ • u) r = t • u + crossE (θ • u) (r - W) := by
  intro t W
  have hWu : ⟪W, u⟫_ℝ = 0 := by
    simp only [W, real_inner_smul_left, inner_crossE_left, mul_zero]
  have hdecomp : ∀ r : E3, δ + crossE (θ • u) r = t • u + crossE (θ • u) (r - W) := fun r ↦ by
    have hWcross : crossE (θ • u) W = t • u - δ := by
      rw [show W = θ⁻¹ • crossE u δ from rfl, crossE_smul_left, crossE_smul_right, smul_smul,
        mul_inv_cancel₀ hθ, one_smul, crossE_crossE, real_inner_self_eq_norm_sq, hu, one_pow,
        one_smul, real_inner_comm δ u]
    rw [crossE_sub_right, hWcross]
    abel
  refine ⟨hWu, fun s ↦ ?_, hdecomp⟩
  rw [hdecomp (W + s • u), add_sub_cancel_left, crossE_smul_left, crossE_smul_right,
    crossE_self, smul_zero, smul_zero, add_zero]

/-- Projection of an infinitesimal screw motion onto a line through `r` in direction `s`
(`\eqref{delsmod}`, `\eqref{Dseqs}`):
`⟪t • u + (θ • u) × (r - W), s⟫_ℝ = t ⟪u, s⟫_ℝ + θ ⟪r - W, s × u⟫_ℝ`. -/
theorem infinitesimal_line_moment_eq (W u r s : E3) (t θ : ℝ) :
    ⟪t • u + crossE (θ • u) (r - W), s⟫_ℝ =
      t * ⟪u, s⟫_ℝ + θ * ⟪r - W, crossE s u⟫_ℝ := by
  rw [inner_add_left, real_inner_smul_left, crossE_smul_left, real_inner_smul_left,
    real_inner_comm s (crossE u (r - W)), triple_product_crossE, triple_product_crossE]

/-- Invariance of the reciprocal moment `⟪r - W, s × u⟫_ℝ` under sliding `r` along `L_s = r + ℝ s`
and sliding `W` along `L_c = W + ℝ u` (Section 24). -/
theorem line_moment_invariant_along_axes (W u r s : E3) (lam mu : ℝ) :
    ⟪(r + lam • s) - (W + mu • u), crossE s u⟫_ℝ = ⟪r - W, crossE s u⟫_ℝ := by
  have hsplit : (r + lam • s) - (W + mu • u) = (r - W) + lam • s - mu • u := by abel
  rw [hsplit, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_self_crossE, inner_crossE_self, mul_zero, mul_zero, add_zero, sub_zero]

/-- Common-perpendicular geometric formula (`\eqref{Dseqs}`): if `r₀ ∈ r + ℝ s` and `W₀ ∈ W + ℝ u`
are the feet of the common perpendicular (`⟪r₀ - W₀, s⟫_ℝ = 0`, `⟪r₀ - W₀, u⟫_ℝ = 0`) between
unit-directed lines `L_s` and `L_c`, then `|⟪r - W, s × u⟫_ℝ| = ‖r₀ - W₀‖ * sin (angle s u)`. -/
theorem abs_line_moment_eq_dist_mul_sin_angle {W u r s r₀ W₀ : E3}
    (hs : ‖s‖ = 1) (hu : ‖u‖ = 1)
    (hr₀ : ∃ lam : ℝ, r₀ = r + lam • s) (hW₀ : ∃ mu : ℝ, W₀ = W + mu • u)
    (hperp_s : ⟪r₀ - W₀, s⟫_ℝ = 0) (hperp_u : ⟪r₀ - W₀, u⟫_ℝ = 0) :
    |⟪r - W, crossE s u⟫_ℝ| = ‖r₀ - W₀‖ * Real.sin (InnerProductGeometry.angle s u) := by
  rcases hr₀ with ⟨lam, rfl⟩
  rcases hW₀ with ⟨mu, rfl⟩
  rw [← line_moment_invariant_along_axes W u r s lam mu, ← norm_crossE_eq_sin_angle hs hu]
  set d : E3 := (r + lam • s) - (W + mu • u)
  have hcross0 : crossE d (crossE s u) = 0 := by
    rw [crossE_crossE, hperp_u, hperp_s, zero_smul, zero_smul, sub_self]
  have hsq : |⟪d, crossE s u⟫_ℝ| ^ 2 = (‖d‖ * ‖crossE s u‖) ^ 2 := by
    have hnorm := norm_crossE_sq d (crossE s u)
    rw [hcross0, norm_zero, zero_pow two_ne_zero] at hnorm
    rw [sq_abs]
    nlinarith
  have h1 : 0 ≤ |⟪d, crossE s u⟫_ℝ| := abs_nonneg _
  have h2 : 0 ≤ ‖d‖ * ‖crossE s u‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith

/-- Existence of common-perpendicular feet for any two non-parallel unit-directed lines in `E3`. -/
theorem exists_common_perpendicular_of_crossE_ne_zero {W u r s : E3}
    (hs : ‖s‖ = 1) (hu : ‖u‖ = 1) (hnp : crossE s u ≠ 0) :
    ∃ lam mu : ℝ,
      ⟪(r + lam • s) - (W + mu • u), s⟫_ℝ = 0 ∧
      ⟪(r + lam • s) - (W + mu • u), u⟫_ℝ = 0 := by
  set c : ℝ := ⟪s, u⟫_ℝ
  set a : ℝ := ⟪r - W, s⟫_ℝ
  set b : ℝ := ⟪r - W, u⟫_ℝ
  have hdet : 1 - c ^ 2 ≠ 0 := by
    have hpos : 0 < ‖crossE s u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hnp)
    rw [norm_crossE_sq, hs, hu, one_pow, one_mul] at hpos
    exact ne_of_gt hpos
  set lam : ℝ := (c * b - a) / (1 - c ^ 2)
  set mu : ℝ := (b - c * a) / (1 - c ^ 2)
  have hsplit : (r + lam • s) - (W + mu • u) = (r - W) + lam • s - mu • u := by abel
  refine ⟨lam, mu, ?_, ?_⟩
  · rw [hsplit, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hs, one_pow, real_inner_comm s u]
    change a + lam * 1 - mu * c = 0
    simp only [lam, mu]; field_simp [hdet]; ring
  · rw [hsplit, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu, one_pow]
    change b + lam * c - mu * 1 = 0
    simp only [lam, mu]; field_simp [hdet]; ring

private lemma screw_vec_expand (W u r : E3) (θ t : ℝ) :
    t • u + crossE (θ • u) (r - W) =
      (t • u + crossE W (θ • u)) + crossE (θ • u) r := by
  rw [crossE_sub_right, crossE_anticomm (θ • u) W]
  abel

private lemma forall_inner_eq_iff (a b : E3) : (∀ s : E3, ⟪a, s⟫_ℝ = ⟪b, s⟫_ℝ) ↔ a = b := by
  constructor
  · intro h
    have hsub : ⟪a - b, a - b⟫_ℝ = 0 := by rw [inner_sub_left, h (a - b), sub_self]
    rw [real_inner_self_eq_norm_sq] at hsub
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub))
  · rintro rfl s; rfl

/-- Composition of infinitesimal screws (`\eqref{delS}`–`\eqref{delSrot}`, repaired
`\eqref{compinftes}`): a finite system of infinitesimal screws `(W_i, u_i, θ_i, t_i)` has the same
line-projection moment as `(W_C, U_C, Θ, T)` for all lines `(r, s)` if and only if the six
resultant equations hold. -/
theorem infinitesimal_screw_composition {ι : Type*} (I : Finset ι)
    (W u : ι → E3) (θ t : ι → ℝ) (W_C U_C : E3) (Θ T : ℝ) :
    (∀ r s : E3,
      ∑ i ∈ I, (t i * ⟪u i, s⟫_ℝ + θ i * ⟪r - W i, crossE s (u i)⟫_ℝ) =
        T * ⟪U_C, s⟫_ℝ + Θ * ⟪r - W_C, crossE s U_C⟫_ℝ) ↔
    (∑ i ∈ I, (t i • u i + crossE (W i) (θ i • u i)) =
        T • U_C + crossE W_C (Θ • U_C) ∧
      ∑ i ∈ I, θ i • u i = Θ • U_C) := by
  have hrewrite : ∀ r s : E3,
      ∑ i ∈ I, (t i * ⟪u i, s⟫_ℝ + θ i * ⟪r - W i, crossE s (u i)⟫_ℝ) =
        ⟪(∑ i ∈ I, (t i • u i + crossE (W i) (θ i • u i))) +
          crossE (∑ i ∈ I, θ i • u i) r, s⟫_ℝ := fun r s ↦ by
    calc
      ∑ i ∈ I, (t i * ⟪u i, s⟫_ℝ + θ i * ⟪r - W i, crossE s (u i)⟫_ℝ)
          = ∑ i ∈ I, ⟪(t i • u i + crossE (W i) (θ i • u i)) + crossE (θ i • u i) r, s⟫_ℝ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← infinitesimal_line_moment_eq, screw_vec_expand]
      _ = ⟪∑ i ∈ I, ((t i • u i + crossE (W i) (θ i • u i)) + crossE (θ i • u i) r), s⟫_ℝ :=
            (sum_inner _ _ _).symm
      _ = ⟪(∑ i ∈ I, (t i • u i + crossE (W i) (θ i • u i))) +
            crossE (∑ i ∈ I, θ i • u i) r, s⟫_ℝ := by
            rw [infinitesimal_composition_additive]
  have hrhs : ∀ r s : E3,
      T * ⟪U_C, s⟫_ℝ + Θ * ⟪r - W_C, crossE s U_C⟫_ℝ =
        ⟪(T • U_C + crossE W_C (Θ • U_C)) + crossE (Θ • U_C) r, s⟫_ℝ := fun r s ↦ by
    rw [← infinitesimal_line_moment_eq, screw_vec_expand]
  simp_rw [hrewrite, hrhs, forall_inner_eq_iff]
  exact ⟨eq_of_add_crossE_eq, fun ⟨h1, h2⟩ r ↦ by rw [h1, h2]⟩

/-! ### 4. Section 25: Conditions for equilibrium of infinitesimal displacements -/

/-- Six-equation equilibrium condition for a finite system of infinitesimal displacements
(`\eqref{delS0}`–`\eqref{6S0}`): the resultant projection onto every line vanishes if and only if
both the resultant origin translation and the resultant rotation vanish. -/
theorem infinitesimal_equilibrium_iff {ι : Type*} (I : Finset ι) (δ q : ι → E3) :
    (∀ r s : E3, ⟪∑ i ∈ I, (δ i + crossE (q i) r), s⟫_ℝ = 0) ↔
      (∑ i ∈ I, δ i = 0 ∧ ∑ i ∈ I, q i = 0) := by
  simp_rw [infinitesimal_composition_additive]
  have hzero : ∀ a : E3, (∀ s : E3, ⟪a, s⟫_ℝ = 0) ↔ a = 0 := fun a ↦ by
    simpa only [inner_zero_left] using forall_inner_eq_iff a 0
  simp_rw [hzero]
  exact ⟨fun h ↦ eq_of_add_crossE_eq fun r ↦ (h r).trans (by simp),
    fun ⟨hδ, hq⟩ r ↦ by rw [hδ, hq, crossE_zero_left, add_zero]⟩

/-- Six-equation equilibrium condition for pure infinitesimal rotations (`\eqref{SumthDnu0}`):
`∑ θ_i D_i sin ν_i = 0` for all lines `(r, s)` if and only if the resultant rotation vector and
resultant rotation moment both vanish. -/
theorem infinitesimal_pure_rotations_equilibrium_iff {ι : Type*} (I : Finset ι)
    (W u : ι → E3) (θ : ι → ℝ) :
    (∀ r s : E3, ∑ i ∈ I, θ i * ⟪r - W i, crossE s (u i)⟫_ℝ = 0) ↔
      (∑ i ∈ I, θ i • u i = 0 ∧ ∑ i ∈ I, θ i • crossE (W i) (u i) = 0) := by
  have hspec := infinitesimal_screw_composition I W u θ (fun _ ↦ 0) 0 0 0 0
  simp only [zero_mul, zero_add, zero_smul, crossE_zero_left, crossE_smul_right] at hspec
  rw [hspec, and_comm]

/-! ### 5. Section 26: Analogy with statics and center of parallel rotations -/

/-- Poinsot's central axis of a wrench (Section 26): for a finite force system `(r_i, F_i)` with
nonzero resultant `F_tot = ∑ F_i`, at every point `W = W_0 + s • U_F` on the central axis the
total torque equals the parallel component `M_par • U_F`, which has minimum norm among all points
of `E3`. -/
theorem wrench_poinsot_central_axis {ι : Type*} (I : Finset ι) (r F : ι → E3)
    (hF : ∑ i ∈ I, F i ≠ 0) :
    let F_tot : E3 := ∑ i ∈ I, F i
    let M_0 : E3 := ∑ i ∈ I, crossE (r i) (F i)
    let U_F : E3 := ‖F_tot‖⁻¹ • F_tot
    let M_par : ℝ := ⟪M_0, U_F⟫_ℝ
    let W_0 : E3 := (‖F_tot‖ ^ 2)⁻¹ • crossE F_tot M_0
    ⟪W_0, U_F⟫_ℝ = 0 ∧
      (∀ s : ℝ, ∑ i ∈ I, crossE (r i - (W_0 + s • U_F)) (F i) = M_par • U_F) ∧
      (∀ W : E3, ‖M_par • U_F‖ ≤ ‖∑ i ∈ I, crossE (r i - W) (F i)‖) := by
  intro F_tot M_0 U_F M_par W_0
  have hnorm_ne : ‖F_tot‖ ≠ 0 := norm_ne_zero_iff.mpr hF
  have hnorm_sq_ne : ‖F_tot‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm_ne
  have hU_norm : ‖U_F‖ = 1 := by
    simp only [U_F, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm_ne]
  have htorque : ∀ W : E3, ∑ i ∈ I, crossE (r i - W) (F i) = M_0 - crossE W F_tot := fun W ↦ by
    simp_rw [crossE_sub_left, Finset.sum_sub_distrib, sum_crossE_right]
    rfl
  have hW0U : ⟪W_0, U_F⟫_ℝ = 0 := by
    simp only [W_0, U_F, real_inner_smul_left, real_inner_smul_right, inner_crossE_left, mul_zero]
  refine ⟨hW0U, fun s ↦ ?_, fun W ↦ ?_⟩
  · have hUcross : crossE U_F F_tot = 0 := by
      simp only [U_F, crossE_smul_left, crossE_self, smul_zero]
    have hW0cross : crossE W_0 F_tot = M_0 - M_par • U_F := by
      simp only [W_0, crossE_smul_left, crossE_crossE_left, real_inner_self_eq_norm_sq, smul_sub,
        smul_smul, inv_mul_cancel₀ hnorm_sq_ne, one_smul]
      congr 1
      simp only [M_par, U_F, real_inner_smul_right, smul_smul]
      congr 1
      ring
    rw [htorque, crossE_add_left, hW0cross, crossE_smul_left, hUcross, smul_zero, add_zero]
    abel
  · have hproj : ⟪∑ i ∈ I, crossE (r i - W) (F i), U_F⟫_ℝ = M_par := by
      rw [htorque, inner_sub_left]
      have hperp : ⟪crossE W F_tot, U_F⟫_ℝ = 0 := by
        simp only [U_F, real_inner_smul_right, inner_crossE_right, mul_zero]
      rw [hperp, sub_zero]
    calc
      ‖M_par • U_F‖ = |M_par| := by rw [norm_smul, Real.norm_eq_abs, hU_norm, mul_one]
      _ = |⟪∑ i ∈ I, crossE (r i - W) (F i), U_F⟫_ℝ| := by rw [hproj]
      _ ≤ ‖∑ i ∈ I, crossE (r i - W) (F i)‖ * ‖U_F‖ := abs_real_inner_le_norm _ _
      _ = ‖∑ i ∈ I, crossE (r i - W) (F i)‖ := by rw [hU_norm, mul_one]

/-- Composition of parallel infinitesimal rotations (`\eqref{centaxcomp0}`–`\eqref{xyzSig}`):
if a finite family of pure infinitesimal rotations shares a common axis direction `u` with nonzero
total angle `Θ = ∑ θ_i`, then the resultant absolute translation vanishes (`T = 0`) and the
resultant is a pure infinitesimal rotation of angle `Θ` about the axis through the weighted
barycenter `W_C = Θ⁻¹ • ∑ θ_i • W_i`, independent of the direction `u`. -/
theorem parallel_rotations_center_of_gravity {ι : Type*} (I : Finset ι)
    (W : ι → E3) (u : E3) (θ : ι → ℝ) (hΘ : ∑ i ∈ I, θ i ≠ 0) :
    let Θ : ℝ := ∑ i ∈ I, θ i
    let W_C : E3 := Θ⁻¹ • ∑ i ∈ I, θ i • W i
    ⟪∑ i ∈ I, crossE (W i) (θ i • u), u⟫_ℝ = 0 ∧
      ∀ r : E3, ∑ i ∈ I, crossE (θ i • u) (r - W i) = crossE (Θ • u) (r - W_C) := by
  intro Θ W_C
  have hsumW : ∑ i ∈ I, crossE (W i) (θ i • u) = crossE (∑ i ∈ I, θ i • W i) u := by
    calc
      ∑ i ∈ I, crossE (W i) (θ i • u) = ∑ i ∈ I, crossE (θ i • W i) u :=
        Finset.sum_congr rfl fun i _ ↦ by rw [crossE_smul_right, crossE_smul_left]
      _ = crossE (∑ i ∈ I, θ i • W i) u := sum_crossE_left I (fun i ↦ θ i • W i) u
  have hWC : crossE (Θ • u) W_C = crossE u (∑ i ∈ I, θ i • W i) := by
    have hΘ' : Θ ≠ 0 := hΘ
    simp only [W_C, crossE_smul_left, crossE_smul_right, smul_smul, inv_mul_cancel₀ hΘ', one_smul]
  refine ⟨by rw [hsumW, inner_crossE_right], fun r ↦ ?_⟩
  calc
    ∑ i ∈ I, crossE (θ i • u) (r - W i)
        = (∑ i ∈ I, crossE (θ i • u) r) - ∑ i ∈ I, crossE u (θ i • W i) := by
            simp_rw [crossE_sub_right, Finset.sum_sub_distrib]
            congr 1
            exact Finset.sum_congr rfl fun i _ ↦ by rw [crossE_smul_left, crossE_smul_right]
    _ = crossE (∑ i ∈ I, θ i • u) r - crossE u (∑ i ∈ I, θ i • W i) := by
          rw [sum_crossE_left, sum_crossE_right]
    _ = crossE (Θ • u) r - crossE (Θ • u) W_C := by rw [← Finset.sum_smul, hWC]
    _ = crossE (Θ • u) (r - W_C) := (crossE_sub_right _ _ _).symm

/-- Equal-rotation centroid specialization (`\eqref{xyzSig}`): when all parallel rotations have the
same nonzero magnitude `c`, the weighted barycenter reduces to the centroid of the axis points. -/
theorem parallel_equal_rotations_centroid {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    (W : ι → E3) (θ : ι → ℝ) {c : ℝ} (hc : c ≠ 0) (heq : ∀ i ∈ I, θ i = c) :
    (∑ i ∈ I, θ i)⁻¹ • ∑ i ∈ I, θ i • W i = (I.card : ℝ)⁻¹ • ∑ i ∈ I, W i := by
  have hcard : (I.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hI).ne'
  have hsumθ : ∑ i ∈ I, θ i = (I.card : ℝ) * c := by
    rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
  have hsumW : ∑ i ∈ I, θ i • W i = c • ∑ i ∈ I, W i := by
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [heq i hi], ← Finset.smul_sum]
  rw [hsumθ, hsumW, smul_smul]
  congr 1
  field_simp [hcard, hc]

/-! ### 6. Section 33: General law of statics -/

/-- General law of statics (`\eqref{SigPDnu}`): the sum of static moments of forces `(r_i, F_i)`
vanishes about every line `(p, s)` if and only if both the resultant force and the resultant torque
about the origin vanish. -/
theorem static_equilibrium_iff_moments_zero {ι : Type*} (I : Finset ι) (r F : ι → E3) :
    (∀ p s : E3, ∑ i ∈ I, ⟪crossE (r i - p) (F i), s⟫_ℝ = 0) ↔
      (∑ i ∈ I, F i = 0 ∧ ∑ i ∈ I, crossE (r i) (F i) = 0) := by
  have hrew : ∀ p s : E3,
      ∑ i ∈ I, ⟪crossE (r i - p) (F i), s⟫_ℝ =
        ⟪∑ i ∈ I, (crossE (r i) (F i) + crossE (F i) p), s⟫_ℝ := fun p s ↦ by
    rw [← sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [crossE_sub_left, crossE_anticomm p (F i), sub_neg_eq_add]
  simp_rw [hrew]
  rw [infinitesimal_equilibrium_iff, and_comm]

/-- Single-point reduction of static equilibrium (Section 33): when all forces act at a single
point `r₀`, the six moment equations reduce to the three force equations `∑ F_i = 0`. -/
theorem single_point_equilibrium_iff {ι : Type*} (I : Finset ι) (r₀ : E3) (F : ι → E3) :
    (∀ p s : E3, ∑ i ∈ I, ⟪crossE (r₀ - p) (F i), s⟫_ℝ = 0) ↔ ∑ i ∈ I, F i = 0 := by
  rw [static_equilibrium_iff_moments_zero]
  exact ⟨And.left, fun hF ↦ ⟨hF, by rw [sum_crossE_right, hF, crossE_zero_right]⟩⟩

/-- Action–reaction cancellation (Section 33): two equal and opposite forces `F` at `r₁` and `-F`
at `r₂` directed along the line joining `r₁` and `r₂` contribute zero net force and zero net
torque about every reference point `p`. -/
theorem action_reaction_zero_force_and_torque {r₁ r₂ F : E3}
    (halign : crossE (r₁ - r₂) F = 0) :
    F + (-F) = 0 ∧ ∀ p : E3, crossE (r₁ - p) F + crossE (r₂ - p) (-F) = 0 := by
  refine ⟨add_neg_cancel F, fun p ↦ ?_⟩
  rw [crossE_neg_right, ← sub_eq_add_neg, ← crossE_sub_left, sub_sub_sub_cancel_right, halign]

/-- System-level cancellation of pairwise equal-and-opposite central internal forces (Section 33):
any antisymmetric array of central forces `f i j` (`f j i = -f i j`, `(r_i - r_j) × f_{ij} = 0`)
produces zero net force and zero net torque about every point `p`. -/
theorem internal_central_forces_cancel {ι : Type*} (I : Finset ι) (r : ι → E3)
    (f : ι → ι → E3) (hskew : ∀ i ∈ I, ∀ j ∈ I, f j i = -f i j)
    (hcentral : ∀ i ∈ I, ∀ j ∈ I, crossE (r i - r j) (f i j) = 0) :
    (∑ i ∈ I, ∑ j ∈ I, f i j = 0) ∧
      ∀ p : E3, ∑ i ∈ I, ∑ j ∈ I, crossE (r i - p) (f i j) = 0 := by
  constructor
  · set S : E3 := ∑ i ∈ I, ∑ j ∈ I, f i j
    have hneg : S = -S := by
      calc
        S = ∑ j ∈ I, ∑ i ∈ I, f i j := Finset.sum_comm
        _ = ∑ j ∈ I, ∑ i ∈ I, (-f j i) :=
              Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i hi ↦ hskew j hj i hi
        _ = -S := by simp only [Finset.sum_neg_distrib, S]
    have hsmul : (2 : ℝ) • S = 0 := by rw [two_smul]; nth_rw 2 [hneg]; exact add_neg_cancel S
    exact (smul_eq_zero.mp hsmul).resolve_left two_ne_zero
  · intro p
    set T : E3 := ∑ i ∈ I, ∑ j ∈ I, crossE (r i - p) (f i j)
    have hswap : T = ∑ i ∈ I, ∑ j ∈ I, crossE (r j - p) (-f i j) := by
      calc
        T = ∑ j ∈ I, ∑ i ∈ I, crossE (r i - p) (f i j) := Finset.sum_comm
        _ = ∑ i ∈ I, ∑ j ∈ I, crossE (r j - p) (-f i j) :=
              Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ by
                rw [hskew i hi j hj]
    have h2 : T + T = 0 := by
      nth_rw 2 [hswap]
      rw [show T = ∑ i ∈ I, ∑ j ∈ I, crossE (r i - p) (f i j) from rfl]
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦
        (action_reaction_zero_force_and_torque (hcentral i hi j hj)).2 p
    have hsmul : (2 : ℝ) • T = 0 := by rw [two_smul, h2]
    exact (smul_eq_zero.mp hsmul).resolve_left two_ne_zero

/-! ### 7. Subsection 33.1: Virtual speeds, Lagrange multipliers, and variational integral -/

/-- Virtual work of a force `F` applied at `r` under an infinitesimal rotation `(θ • u)` about `p`
equals `θ` times the torque component about `u` (`\eqref{PDdp}`). -/
theorem virtual_work_rotation_eq_torque (F u r p : E3) (θ : ℝ) :
    ⟪F, crossE (θ • u) (r - p)⟫_ℝ = θ * ⟪crossE (r - p) F, u⟫_ℝ := by
  rw [crossE_smul_left, real_inner_smul_right, triple_product_crossE, real_inner_comm]

/-- Principle of virtual speeds / virtual work (`\eqref{SigPdp}`): a finite force system
`(r_i, F_i)` on a rigid body is in static equilibrium if and only if its virtual work vanishes on
every infinitesimal rigid motion. -/
theorem principle_of_virtual_work {ι : Type*} (I : Finset ι) (r F : ι → E3) :
    (∑ i ∈ I, F i = 0 ∧ ∑ i ∈ I, crossE (r i) (F i) = 0) ↔
      (∀ v : E3 → E3, EuclideanGeometry.IsInfinitesimalRigidMotion v →
        ∑ i ∈ I, ⟪F i, v (r i)⟫_ℝ = 0) := by
  constructor
  · rintro ⟨hF, hM⟩ v hv
    obtain ⟨⟨δ, q⟩, hrep, -⟩ := isInfinitesimalRigidMotion_iff_existsUnique_cross.mp hv
    calc
      ∑ i ∈ I, ⟪F i, v (r i)⟫_ℝ
          = ∑ i ∈ I, (⟪F i, δ⟫_ℝ + ⟪crossE (r i) (F i), q⟫_ℝ) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hrep (r i), inner_add_right]
              have hrot := virtual_work_rotation_eq_torque (F i) q (r i) 0 1
              simp only [one_smul, sub_zero, one_mul] at hrot
              rw [hrot]
      _ = ⟪∑ i ∈ I, F i, δ⟫_ℝ + ⟪∑ i ∈ I, crossE (r i) (F i), q⟫_ℝ := by
            rw [Finset.sum_add_distrib, ← sum_inner, ← sum_inner]
      _ = 0 := by rw [hF, hM, inner_zero_left, inner_zero_left, add_zero]
  · intro hvw
    have hconst : ∀ δ : E3, EuclideanGeometry.IsInfinitesimalRigidMotion (fun _ ↦ δ) :=
      fun δ x y ↦ by simp
    have hrot : ∀ q : E3, EuclideanGeometry.IsInfinitesimalRigidMotion (fun x ↦ crossE q x) :=
      fun q x y ↦ by rw [← crossE_sub_right, inner_crossE_right]
    constructor
    · refine (forall_inner_eq_iff _ 0).mp fun δ ↦ ?_
      rw [inner_zero_left, sum_inner]
      exact hvw (fun _ ↦ δ) (hconst δ)
    · refine (forall_inner_eq_iff _ 0).mp fun q ↦ ?_
      rw [inner_zero_left, sum_inner]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm.trans (hvw (fun x ↦ crossE q x) (hrot q))
      have ht := virtual_work_rotation_eq_torque (F i) q (r i) 0 1
      simp only [one_smul, sub_zero, one_mul] at ht
      exact ht

/-- Lagrange multipliers for linear constraints (`\eqref{SiglamdelL}`, `\eqref{SigPp+Rr}`): on any
finite-dimensional real inner product space `V`, a force vector `F` does zero virtual work on every
virtual displacement satisfying `L k δr = 0` (`k : Fin m`) if and only if there exist multipliers
`lam : Fin m → ℝ` such that `⟪F, δr⟫_ℝ + ∑ k, lam k * L k δr = 0` for all unconstrained `δr : V`. -/
theorem lagrange_multipliers_linear_constraints {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {m : ℕ} (L : Fin m → (V →ₗ[ℝ] ℝ)) (F : V) :
    (∀ δr : V, (∀ k : Fin m, L k δr = 0) → ⟪F, δr⟫_ℝ = 0) ↔
      ∃ lam : Fin m → ℝ, ∀ δr : V, ⟪F, δr⟫_ℝ + ∑ k : Fin m, lam k * L k δr = 0 := by
  constructor
  · intro h
    let g : Fin m → V := fun k ↦
      (InnerProductSpace.toDual ℝ V).symm (L k).toContinuousLinearMap
    have hg : ∀ k : Fin m, ∀ δr : V, ⟪g k, δr⟫_ℝ = L k δr := fun k δr ↦ by
      simp [g, InnerProductSpace.toDual_symm_apply]
    let S : Submodule ℝ V := Submodule.span ℝ (Set.range g)
    have hF_mem : F ∈ Sᗮᗮ := by
      rw [Submodule.mem_orthogonal]
      intro δr hδr
      rw [real_inner_comm]
      refine h δr fun k ↦ ?_
      rw [← hg k δr]
      exact Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self k)) hδr
    rw [Submodule.orthogonal_orthogonal S] at hF_mem
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hF_mem
    refine ⟨fun k ↦ -c k, fun δr ↦ ?_⟩
    rw [← hc, sum_inner]
    simp_rw [real_inner_smul_left, ← hg, neg_mul, Finset.sum_neg_distrib, add_neg_cancel]
  · rintro ⟨lam, hlam⟩ δr hL
    have h := hlam δr
    have hsum : ∑ k : Fin m, lam k * L k δr = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hL k, mul_zero]
    rw [hsum, add_zero] at h
    exact h

/-- Bridge between operator trace and coordinate divergence on `EuclideanSpace ℝ (Fin n)`. -/
theorem trace_fderiv_eq_fderivDivergence {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hV : DifferentiableAt ℝ V x) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ V x).toLinearMap =
      MeasureTheory.fderivDivergence V x := by
  let A := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ V x)
  have hA : fderiv ℝ V x = Matrix.toEuclideanCLM (𝕜 := ℝ) A :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply _).symm
  rw [← Calculus.trace_toEuclideanCLM_symm_fderiv_eq_fderivDivergence hV]
  conv_lhs => rw [hA]
  rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.trace_toLin_eq]

open scoped Matrix.Norms.Operator in
private lemma hasDerivAt_det_one_add_smul_at {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 + t • A).det) (((1 + ε • A).adjugate * A).trace) ε := by
  have hcurve := ((hasDerivAt_id ε).smul_const A).const_add (1 : Matrix (Fin n) (Fin n) ℝ)
  rw [one_smul] at hcurve
  have hdet := (Matrix.differentiable_det (1 + ε • A)).hasFDerivAt.comp_hasDerivAt ε hcurve
  exact hdet.congr_deriv (Matrix.fderiv_det_apply_adjugate (1 + ε • A) A)

/-- Variational differentiation of an $n$-dimensional multiple integral (`\eqref{nonlin}`,
`\eqref{nonlinmod}`): for any bounded measurable domain `S ⊆ ℝ^n`, `C¹` vector field `V` with
bounded Fréchet derivative, and `C¹` integrand `U(ε, y)`, the derivative at `ε = 0` of
`∫ y in (x ↦ x + ε • V x) '' S, U ε y` equals `∫ x in S, (δU x + U 0 x * tr(DV x))`. -/
theorem variational_multiple_integral_formula {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_meas : MeasurableSet S) (hS_bdd : Bornology.IsBounded S)
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hV : ContDiff ℝ 1 V) (hV_bdd : ∃ M : ℝ, ∀ x, ‖fderiv ℝ V x‖ ≤ M)
    {U : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : ContDiff ℝ 1 (Function.uncurry U)) :
    HasDerivAt
      (fun ε : ℝ ↦ ∫ y in (fun x ↦ x + ε • V x) '' S, U ε y)
      (∫ x in S, (deriv (fun t ↦ U t (x + t • V x)) 0 +
        U 0 x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ V x).toLinearMap))
      0 := by
  let En := EuclideanSpace ℝ (Fin n)
  rcases hV_bdd with ⟨M₀, hM₀⟩
  set M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hM_bound : ∀ x : En, ‖fderiv ℝ V x‖ ≤ M := fun x ↦ (hM₀ x).trans (le_max_left M₀ 0)
  have hV_diff : Differentiable ℝ V := hV.differentiable one_ne_zero
  have hV_lip : ∀ x y : En, ‖V x - V y‖ ≤ M * ‖x - y‖ :=
    Calculus.norm_sub_le_of_norm_fderiv_le hM_nonneg hV_diff hM_bound
  have hU_diff : Differentiable ℝ (Function.uncurry U) := hU.differentiable one_ne_zero
  set r₀ : ℝ := (4 * (M + 1))⁻¹
  have hr₀_pos : 0 < r₀ := by positivity
  have hεM_lt : ∀ ε ∈ Metric.closedBall (0 : ℝ) r₀, |ε| * M < 1 := fun ε hε ↦ by
    have habs : |ε| ≤ r₀ := by simpa [Metric.mem_closedBall, Real.dist_eq] using hε
    have h2 : r₀ * M < 1 := by
      rw [show r₀ * M = M / (4 * (M + 1)) by simp [r₀, div_eq_inv_mul],
        div_lt_one (by positivity : 0 < 4 * (M + 1))]
      linarith
    exact (mul_le_mul_of_nonneg_right habs hM_nonneg).trans_lt h2
  let A : En → Matrix (Fin n) (Fin n) ℝ := fun x ↦
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ V x)
  have hA_cont : Continuous A := by
    let e : (En →L[ℝ] En) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm.toAlgEquiv.toLinearMap
    exact e.continuous_of_finiteDimensional.comp (hV.continuous_fderiv one_ne_zero)
  let J : ℝ → En → ℝ := fun ε x ↦ (1 + ε • A x).det
  let J' : ℝ → En → ℝ := fun ε x ↦ ((1 + ε • A x).adjugate * A x).trace
  let G : ℝ → En → ℝ := fun ε x ↦ U ε (x + ε • V x)
  let G' : ℝ → En → ℝ := fun ε x ↦ fderiv ℝ (Function.uncurry U) (ε, x + ε • V x) (1, V x)
  let F : ℝ → En → ℝ := fun ε x ↦ J ε x * G ε x
  let F' : ℝ → En → ℝ := fun ε x ↦ J' ε x * G ε x + J ε x * G' ε x
  have hJ_eq_det : ∀ ε x, J ε x = (fderiv ℝ (Calculus.identityPerturb V ε) x).det := fun ε x ↦ by
    rw [Calculus.clm_det_eq_matrix_det, Calculus.fderiv_identityPerturb (hV_diff x) ε,
      map_add, map_smul]
    have h1 : (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (ContinuousLinearMap.id ℝ En) = 1 :=
      map_one _
    rw [h1]
  have hcov : ∀ ε ∈ Metric.ball (0 : ℝ) r₀,
      (∫ y in (fun x ↦ x + ε • V x) '' S, U ε y) = ∫ x in S, F ε x := fun ε hε ↦ by
    have hlt := hεM_lt ε (Metric.ball_subset_closedBall hε)
    have hinj : Set.InjOn (Calculus.identityPerturb V ε) S :=
      (Calculus.bijective_identityPerturb hM_nonneg hV_lip hlt).1.injOn
    have hf' : ∀ x ∈ S, HasFDerivWithinAt (Calculus.identityPerturb V ε)
        (fderiv ℝ (Calculus.identityPerturb V ε) x) S x := fun x _ ↦ by
      have hfd := (Calculus.hasFDerivAt_identityPerturb (hV_diff x).hasFDerivAt ε).hasFDerivWithinAt
        (s := S)
      exact hfd.congr_fderiv (Calculus.fderiv_identityPerturb (hV_diff x) ε).symm
    have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      (μ := MeasureTheory.volume) hS_meas hf' hinj (U ε)
    have hphi : (fun x : En ↦ x + ε • V x) = Calculus.identityPerturb V ε := rfl
    rw [hphi, hchg]
    refine MeasureTheory.setIntegral_congr_fun hS_meas fun x _ ↦ ?_
    have hJpos : 0 < J ε x := by
      rw [hJ_eq_det]
      exact (pow_pos (sub_pos.mpr hlt) n).trans_le
        (Calculus.det_fderiv_identityPerturb_ge_pow (hV_diff x) (hM_bound x) hlt)
    rw [← hJ_eq_det ε x, abs_of_pos hJpos, smul_eq_mul]
    rfl
  have hG_deriv : ∀ ε x, HasDerivAt (fun t ↦ G t x) (G' ε x) ε := fun ε x ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ x + t • V x) (V x) ε := by
      have h := ((hasDerivAt_id ε).smul_const (V x)).const_add x
      rw [one_smul] at h
      exact h
    exact (hU_diff (ε, x + ε • V x)).hasFDerivAt.comp_hasDerivAt ε ((hasDerivAt_id ε).prodMk h2)
  have hF_deriv : ∀ ε x, HasDerivAt (fun t ↦ F t x) (F' ε x) ε := fun ε x ↦
    (hasDerivAt_det_one_add_smul_at (A x) ε).mul (hG_deriv ε x)
  have hM_cont : Continuous (fun p : ℝ × En ↦ (1 : Matrix (Fin n) (Fin n) ℝ) + p.1 • A p.2) :=
    continuous_const.add (continuous_fst.smul (hA_cont.comp continuous_snd))
  have hJ_cont : Continuous (fun p : ℝ × En ↦ J p.1 p.2) := hM_cont.matrix_det
  have hJ'_cont : Continuous (fun p : ℝ × En ↦ J' p.1 p.2) :=
    (hM_cont.matrix_adjugate.matrix_mul (hA_cont.comp continuous_snd)).matrix_trace
  have hmap_cont : Continuous (fun p : ℝ × En ↦ (p.1, p.2 + p.1 • V p.2)) :=
    continuous_fst.prodMk
      (continuous_snd.add (continuous_fst.smul (hV.continuous.comp continuous_snd)))
  have hG_cont : Continuous (fun p : ℝ × En ↦ G p.1 p.2) := hU.continuous.comp hmap_cont
  have hG'_cont : Continuous (fun p : ℝ × En ↦ G' p.1 p.2) :=
    ((hU.continuous_fderiv one_ne_zero).comp hmap_cont).clm_apply
      (continuous_const.prodMk (hV.continuous.comp continuous_snd))
  have hF_cont : Continuous (fun p : ℝ × En ↦ F p.1 p.2) := hJ_cont.mul hG_cont
  have hF'_cont : Continuous (fun p : ℝ × En ↦ F' p.1 p.2) :=
    (hJ'_cont.mul hG_cont).add (hJ_cont.mul hG'_cont)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) r₀).prod
    hS_bdd.isCompact_closure).exists_bound_of_continuousOn hF'_cont.continuousOn
  have hμ_fin : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict S) :=
    ⟨by simpa only [MeasureTheory.Measure.restrict_apply_univ] using hS_bdd.measure_lt_top⟩
  have hF_meas : ∀ᶠ ε in nhds (0 : ℝ),
      MeasureTheory.AEStronglyMeasurable (F ε) (MeasureTheory.volume.restrict S) :=
    Filter.Eventually.of_forall fun ε ↦
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hF0_int : MeasureTheory.Integrable (F 0) (MeasureTheory.volume.restrict S) := by
    obtain ⟨C₀, hC₀⟩ := hS_bdd.isCompact_closure.exists_bound_of_continuousOn
      (hF_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    refine MeasureTheory.Integrable.mono' (MeasureTheory.integrable_const C₀)
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem hS_meas] with x hx
    exact hC₀ x (subset_closure hx)
  have hF'0_meas : MeasureTheory.AEStronglyMeasurable (F' 0) (MeasureTheory.volume.restrict S) :=
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂(MeasureTheory.volume.restrict S),
      ∀ ε ∈ Metric.ball (0 : ℝ) r₀, ‖F' ε x‖ ≤ C := by
    filter_upwards [MeasureTheory.ae_restrict_mem hS_meas] with x hx ε hε
    exact hC (ε, x) ⟨Metric.ball_subset_closedBall hε, subset_closure hx⟩
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 0 hr₀_pos) hF_meas hF0_int hF'0_meas hbound
    (MeasureTheory.integrable_const C)
    (Filter.Eventually.of_forall fun x ε _ ↦ hF_deriv ε x)).2
  have hcongr := hparam.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr₀_pos) hcov)
  refine hcongr.congr_deriv ?_
  refine MeasureTheory.setIntegral_congr_fun hS_meas fun x _ ↦ ?_
  have htr : (A x).trace = LinearMap.trace ℝ En (fderiv ℝ V x).toLinearMap := by
    rw [trace_fderiv_eq_fderivDivergence (hV_diff x)]
    exact Calculus.trace_toEuclideanCLM_symm_fderiv_eq_fderivDivergence (hV_diff x)
  have hJ0 : J 0 x = 1 := by simp [J]
  have hJ'0 : J' 0 x = LinearMap.trace ℝ En (fderiv ℝ V x).toLinearMap := by
    simp [J', Matrix.adjugate_one, htr]
  have hG0 : G 0 x = U 0 x := by simp [G]
  have hG'0 : G' 0 x = deriv (fun t ↦ U t (x + t • V x)) 0 := (hG_deriv 0 x).deriv.symm
  simp only [F', hJ0, hJ'0, hG0, hG'0, one_mul]
  ring

/-- Variational multiple-integral formula with an explicitly supplied total variation `δU`
(`\eqref{nonlin}`, `\eqref{nonlinmod}`). -/
theorem variational_multiple_integral_formula_of_hasDerivAt {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_meas : MeasurableSet S) (hS_bdd : Bornology.IsBounded S)
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hV : ContDiff ℝ 1 V) (hV_bdd : ∃ M : ℝ, ∀ x, ‖fderiv ℝ V x‖ ≤ M)
    {U : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : ContDiff ℝ 1 (Function.uncurry U))
    {δU : EuclideanSpace ℝ (Fin n) → ℝ}
    (hδU : ∀ x ∈ S, HasDerivAt (fun t ↦ U t (x + t • V x)) (δU x) 0) :
    HasDerivAt
      (fun ε : ℝ ↦ ∫ y in (fun x ↦ x + ε • V x) '' S, U ε y)
      (∫ x in S, (δU x +
        U 0 x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ V x).toLinearMap))
      0 := by
  refine (variational_multiple_integral_formula hS_meas hS_bdd hV hV_bdd hU).congr_deriv ?_
  refine MeasureTheory.setIntegral_congr_fun hS_meas fun x hx ↦ ?_
  rw [(hδU x hx).deriv]

/-- Non-vacuity witness for `variational_multiple_integral_formula`: under radial dilation
`x ↦ (1 + ε) • x` of the unit closed ball with constant density `U ≡ 1`, the volume variation
derivative at `ε = 0` equals `n * volume (closedBall 0 1)`. -/
theorem variational_multiple_integral_unit_ball_scaling (n : ℕ) :
    HasDerivAt
      (fun ε : ℝ ↦
        ∫ _ in (fun x : EuclideanSpace ℝ (Fin n) ↦ x + ε • x) '' Metric.closedBall 0 1,
          (1 : ℝ))
      ((n : ℝ) * (MeasureTheory.volume
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal)
      0 := by
  have hV : ContDiff ℝ 1 (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := contDiff_id
  have hV_bdd : ∃ M : ℝ,
      ∀ x : EuclideanSpace ℝ (Fin n),
        ‖fderiv ℝ (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖ ≤ M :=
    ⟨1, fun x ↦ by rw [fderiv_id]; exact ContinuousLinearMap.norm_id_le⟩
  have hU : ContDiff ℝ 1
      (Function.uncurry fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin n)) ↦ (1 : ℝ)) := contDiff_const
  have h := variational_multiple_integral_formula_of_hasDerivAt
    (S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    Metric.isClosed_closedBall.measurableSet Metric.isBounded_closedBall hV hV_bdd hU
    (δU := fun _ ↦ 0) (fun x _ ↦ hasDerivAt_const 0 (1 : ℝ))
  refine h.congr_deriv ?_
  have htr : ∀ x : EuclideanSpace ℝ (Fin n),
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (fderiv ℝ (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x).toLinearMap =
        (n : ℝ) := fun x ↦ by
    rw [fderiv_id, ContinuousLinearMap.coe_id, LinearMap.trace_id, finrank_euclideanSpace_fin]
  simp only [htr, zero_add, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, mul_comm,
    MeasureTheory.measureReal_def]

end Papers.arxiv_2211_07787
