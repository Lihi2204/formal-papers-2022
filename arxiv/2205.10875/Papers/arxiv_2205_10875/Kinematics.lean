module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. R. Rajagopal, Casey Rodriguez, "On an
   elastic strain-limiting special Cosserat rod model", arXiv:2205.10875 (v2),
   https://arxiv.org/abs/2205.10875. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Kinematics, Strains, and Balance Laws of Special Cosserat Rods

This module formalizes Section 2 ("Preliminaries") of K. R. Rajagopal and Casey Rodriguez,
*"On an elastic strain-limiting special Cosserat rod model"* (`arXiv:2205.10875v2`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_10875.Vec3` and `Papers.arxiv_2205_10875.cross3`: three-dimensional
  Euclidean space `EuclideanSpace ℝ (Fin 3)` and its vector cross product, together with
  bilinearity, anticommutativity, orthogonality, BAC-CAB triple products, determinant formula,
  and Leibniz derivative rule.
- `Papers.arxiv_2205_10875.IsRightHandedOrthonormalFrame` and
  `Papers.arxiv_2205_10875.stdBasis3`: positively oriented orthonormal frames in `Vec3`,
  cyclic cross products, orthonormal expansion, and Parseval identities.
- `Papers.arxiv_2205_10875.RodConfiguration`: differentiable Cosserat rod configurations
  `(r, d₁, d₂)` on `[0, L]`, third director `d3`, director frame `frame`, Darboux vector field
  `darbouxVec`, existence and uniqueness of the Darboux vector (`deriv_frame_eq_cross3`,
  `eq_darbouxVec_of_deriv_frame_eq_cross3`), flexural/torsional strains `strainU`,
  shear/dilatation strains `strainV`, and `IsOrientationPreserving` (`v₃(s) > 0`).
- `Papers.arxiv_2205_10875.RodEquilibrium`: static linear and angular momentum balance laws,
  frame components `forceComp` and `coupleComp`, conservation of resultant force and couple on
  `[a, b] ⊆ [0, L]` under zero body loads, and the stress-free reference rod `straightRod` /
  `unstressedStraightRod`.

## Source correspondence

- Section 2.1 (`Strain_Limited_SCRod.tex`, lines 469–510): rod configuration `(r, d₁, d₂)` and
  `d₃ = d₁ × d₂`, Darboux equations and explicit formula , strain expansions,
  and orientation condition  (`v₃(s) > 0` implies `‖r'(s)‖ > 0`).
- Section 2.2 (`Strain_Limited_SCRod.tex`, lines 512–532): resultant contact force and contact
  couple on `[a, b] ⊆ [0, L]`, equilibrium equations  and , and
  director-frame components `n_k, m_k`.

## Formalization Notes

None in Section 2.
-/

public section

namespace Papers.arxiv_2205_10875

open Matrix Real InnerProductSpace
open scoped RealInnerProductSpace

/-! ## Euclidean 3-Space and Cross Product -/

/-- Three-dimensional Euclidean space `ℝ³` equipped with the standard inner product. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- The Euclidean cross product `u × v` on `Vec3`. -/
noncomputable def cross3 (u v : Vec3) : Vec3 :=
  WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)

/-- Definitional unfolding of `cross3`. -/
theorem cross3_def (u v : Vec3) :
    cross3 u v = WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) := by rfl

/-- Explicit coordinate vector formula for `cross3 u v`. -/
theorem cross3_eq_toLp (u v : Vec3) :
    cross3 u v =
      WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] := by
  rfl

@[simp, grind =]
theorem cross3_apply_zero (u v : Vec3) : cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := by rfl

@[simp, grind =]
theorem cross3_apply_one (u v : Vec3) : cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := by rfl

@[simp, grind =]
theorem cross3_apply_two (u v : Vec3) : cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := by rfl

@[simp]
theorem cross3_zero_left (v : Vec3) : cross3 0 v = 0 := by
  ext i; fin_cases i <;> simp

@[simp]
theorem cross3_zero_right (u : Vec3) : cross3 u 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Left additivity of the Euclidean cross product. -/
theorem cross3_add_left (u₁ u₂ v : Vec3) : cross3 (u₁ + u₂) v = cross3 u₁ v + cross3 u₂ v := by
  ext i; fin_cases i <;> simp <;> ring

/-- Right additivity of the Euclidean cross product. -/
theorem cross3_add_right (u v₁ v₂ : Vec3) : cross3 u (v₁ + v₂) = cross3 u v₁ + cross3 u v₂ := by
  ext i; fin_cases i <;> simp <;> ring

/-- Left scalar-multiplication homogeneity of the Euclidean cross product. -/
theorem cross3_smul_left (c : ℝ) (u v : Vec3) : cross3 (c • u) v = c • cross3 u v := by
  ext i; fin_cases i <;> simp <;> ring

/-- Right scalar-multiplication homogeneity of the Euclidean cross product. -/
theorem cross3_smul_right (c : ℝ) (u v : Vec3) : cross3 u (c • v) = c • cross3 u v := by
  ext i; fin_cases i <;> simp <;> ring

/-- Anticommutativity of the cross product: `u × v = -(v × u)`. -/
theorem cross3_anticomm (u v : Vec3) : cross3 u v = -cross3 v u := by
  ext i; fin_cases i <;> simp <;> ring

@[simp]
theorem neg_cross3 (u v : Vec3) : -cross3 u v = cross3 v u := by
  rw [cross3_anticomm, neg_neg]

/-- Self cross product vanishes: `u × u = 0`. -/
@[simp]
theorem cross3_self (u : Vec3) : cross3 u u = 0 := by
  ext i; fin_cases i <;> simp <;> ring

/-- `u × v` is orthogonal to `u`. -/
@[simp]
theorem inner_cross3_self_left (u v : Vec3) : ⟪u, cross3 u v⟫ = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- `u × v` is orthogonal to `v`. -/
@[simp]
theorem inner_cross3_self_right (u v : Vec3) : ⟪v, cross3 u v⟫ = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- Vector triple product identity (BAC-CAB): `u × (v × w) = ⟪u, w⟫ • v - ⟪u, v⟫ • w`. -/
theorem cross3_cross3 (u v w : Vec3) :
    cross3 u (cross3 v w) = ⟪u, w⟫ • v - ⟪u, v⟫ • w := by
  ext i
  fin_cases i <;> simp [PiLp.inner_apply, Fin.sum_univ_three] <;> ring

/-- Right-associated vector triple product identity: `(u × v) × w = ⟪u, w⟫ • v - ⟪v, w⟫ • u`. -/
theorem cross3_cross3_right (u v w : Vec3) :
    cross3 (cross3 u v) w = ⟪u, w⟫ • v - ⟪v, w⟫ • u := by
  ext i
  fin_cases i <;> simp [PiLp.inner_apply, Fin.sum_univ_three] <;> ring

/-- Scalar triple product equals the `3 × 3` determinant with rows `u`, `v`, `w`. -/
theorem inner_cross3_eq_det (u v w : Vec3) :
    ⟪u, cross3 v w⟫ = Matrix.det ![WithLp.ofLp u, WithLp.ofLp v, WithLp.ofLp w] := by
  rw [← triple_product_eq_det, cross3_def, PiLp.inner_apply]
  simp [dotProduct, mul_comm]

private theorem hasDerivAt_vec3_iff {f : ℝ → Vec3} {f' : Vec3} {s : ℝ} :
    HasDerivAt f f' s ↔ ∀ i : Fin 3, HasDerivAt (fun t ↦ f t i) (f' i) s := by
  let e : Vec3 ≃L[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ
  constructor
  · intro hf
    have hcomp : HasDerivAt (fun t ↦ e (f t)) (e f') s :=
      e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hf
    exact hasDerivAt_pi.mp hcomp
  · intro h
    have hcomp : HasDerivAt (fun t ↦ e (f t)) (e f') s := hasDerivAt_pi.mpr h
    have hback : HasDerivAt (fun t ↦ e.symm (e (f t))) (e.symm (e f')) s :=
      e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hcomp
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hback

/-- Leibniz product rule for the derivative of `t ↦ cross3 (u t) (v t)`. -/
theorem hasDerivAt_cross3 {u v : ℝ → Vec3} {u' v' : Vec3} {s : ℝ}
    (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun t ↦ cross3 (u t) (v t)) (cross3 u' (v s) + cross3 (u s) v') s := by
  rw [hasDerivAt_vec3_iff] at hu hv ⊢
  intro i
  fin_cases i
  · exact (((hu 1).mul (hv 2)).sub ((hu 2).mul (hv 1))).congr_deriv (by simp; ring)
  · exact (((hu 2).mul (hv 0)).sub ((hu 0).mul (hv 2))).congr_deriv (by simp; ring)
  · exact (((hu 0).mul (hv 1)).sub ((hu 1).mul (hv 0))).congr_deriv (by simp; ring)

/-- Differentiability of `t ↦ cross3 (u t) (v t)` at `s`. -/
theorem differentiableAt_cross3 {u v : ℝ → Vec3} {s : ℝ}
    (hu : DifferentiableAt ℝ u s) (hv : DifferentiableAt ℝ v s) :
    DifferentiableAt ℝ (fun t ↦ cross3 (u t) (v t)) s :=
  (hasDerivAt_cross3 hu.hasDerivAt hv.hasDerivAt).differentiableAt

/-- Global differentiability of `t ↦ cross3 (u t) (v t)`. -/
theorem differentiable_cross3 {u v : ℝ → Vec3}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    Differentiable ℝ (fun t ↦ cross3 (u t) (v t)) :=
  fun s ↦ differentiableAt_cross3 (hu s) (hv s)

/-- Derivative formula for the cross product of two differentiable vector-valued functions. -/
theorem deriv_cross3 {u v : ℝ → Vec3} {s : ℝ}
    (hu : DifferentiableAt ℝ u s) (hv : DifferentiableAt ℝ v s) :
    deriv (fun t ↦ cross3 (u t) (v t)) s = cross3 (deriv u s) (v s) + cross3 (u s) (deriv v s) :=
  (hasDerivAt_cross3 hu.hasDerivAt hv.hasDerivAt).deriv

private theorem hasDerivAt_inner_vec3 {u v : ℝ → Vec3} {u' v' : Vec3} {s : ℝ}
    (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun t ↦ ⟪u t, v t⟫) (⟪u', v s⟫ + ⟪u s, v'⟫) s := by
  rw [hasDerivAt_vec3_iff] at hu hv
  have hsum := (((hu 0).mul (hv 0)).add ((hu 1).mul (hv 1))).add ((hu 2).mul (hv 2))
  refine hsum.congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · refine Filter.Eventually.of_forall fun t ↦ ?_
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm, add_assoc]
  · simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
    ring

private theorem deriv_inner_vec3 {u v : ℝ → Vec3} {s : ℝ}
    (hu : DifferentiableAt ℝ u s) (hv : DifferentiableAt ℝ v s) :
    deriv (fun t ↦ ⟪u t, v t⟫) s = ⟪deriv u s, v s⟫ + ⟪u s, deriv v s⟫ :=
  (hasDerivAt_inner_vec3 hu.hasDerivAt hv.hasDerivAt).deriv

/-! ## Right-Handed Orthonormal Frames in `Vec3` -/

/-- A triple `d : Fin 3 → Vec3` is a right-handed orthonormal frame in `ℝ³` if it is orthonormal
and satisfies `d 0 × d 1 = d 2`. -/
def IsRightHandedOrthonormalFrame (d : Fin 3 → Vec3) : Prop :=
  Orthonormal ℝ d ∧ cross3 (d 0) (d 1) = d 2

@[simp]
theorem isRightHandedOrthonormalFrame_iff (d : Fin 3 → Vec3) :
    IsRightHandedOrthonormalFrame d ↔ Orthonormal ℝ d ∧ cross3 (d 0) (d 1) = d 2 := by
  rfl

namespace IsRightHandedOrthonormalFrame

/-- Orthonormality projection from `IsRightHandedOrthonormalFrame`. -/
theorem orthonormal {d : Fin 3 → Vec3} (hd : IsRightHandedOrthonormalFrame d) :
    Orthonormal ℝ d := hd.1

/-- Each vector in a right-handed orthonormal frame has unit norm. -/
theorem norm_eq_one {d : Fin 3 → Vec3} (hd : IsRightHandedOrthonormalFrame d) (i : Fin 3) :
    ‖d i‖ = 1 := hd.1.1 i

/-- Self inner product of each vector in a right-handed orthonormal frame equals `1`. -/
theorem inner_self {d : Fin 3 → Vec3} (hd : IsRightHandedOrthonormalFrame d) (i : Fin 3) :
    ⟪d i, d i⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hd.norm_eq_one i, one_pow]

/-- Distinct vectors in a right-handed orthonormal frame are orthogonal. -/
theorem inner_eq_zero {d : Fin 3 → Vec3} (hd : IsRightHandedOrthonormalFrame d)
    {i j : Fin 3} (hij : i ≠ j) : ⟪d i, d j⟫ = 0 :=
  hd.1.2 hij

/-- Kronecker-delta inner-product formula for a right-handed orthonormal frame. -/
theorem inner_eq_ite {d : Fin 3 → Vec3} (hd : IsRightHandedOrthonormalFrame d) (i j : Fin 3) :
    ⟪d i, d j⟫ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp hd.1 i j

/-- Cyclic cross product identity `d₀ × d₁ = d₂`. -/
theorem cross3_zero_one {d : Fin 3 → Vec3} (hd : IsRightHandedOrthonormalFrame d) :
    cross3 (d 0) (d 1) = d 2 := hd.2

/-- Cyclic cross product identity `d₁ × d₂ = d₀`. -/
theorem cross3_one_two {d : Fin 3 → Vec3} (hd : IsRightHandedOrthonormalFrame d) :
    cross3 (d 1) (d 2) = d 0 := by
  rw [← hd.2, cross3_cross3, hd.inner_self 1, hd.inner_eq_zero (by decide : (1 : Fin 3) ≠ 0)]
  simp

/-- Cyclic cross product identity `d₂ × d₀ = d₁`. -/
theorem cross3_two_zero {d : Fin 3 → Vec3} (hd : IsRightHandedOrthonormalFrame d) :
    cross3 (d 2) (d 0) = d 1 := by
  rw [← hd.2, cross3_cross3_right, hd.inner_self 0, hd.inner_eq_zero (by decide : (1 : Fin 3) ≠ 0)]
  simp

/-- Expansion of any vector `x : Vec3` in a right-handed orthonormal frame `d`. -/
theorem eq_sum_inner_smul {d : Fin 3 → Vec3} (hd : IsRightHandedOrthonormalFrame d) (x : Vec3) :
    x = ∑ k : Fin 3, ⟪x, d k⟫ • d k := by
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ Vec3 := by simp
  let b₀ := basisOfLinearIndependentOfCardEqFinrank hd.1.linearIndependent hcard
  have hb₀ : (⇑b₀) = d :=
    coe_basisOfLinearIndependentOfCardEqFinrank hd.1.linearIndependent hcard
  have hortho : Orthonormal ℝ b₀ := by
    rw [hb₀]
    exact hd.1
  let b : OrthonormalBasis (Fin 3) ℝ Vec3 := b₀.toOrthonormalBasis hortho
  have hb : ∀ k : Fin 3, b k = d k := fun k ↦ by
    rw [Module.Basis.coe_toOrthonormalBasis, hb₀]
  conv_lhs => rw [← b.sum_repr x]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [b.repr_apply_apply, real_inner_comm, hb k]

/-- Parseval inner-product identity in a right-handed orthonormal frame. -/
theorem inner_eq_sum {d : Fin 3 → Vec3} (hd : IsRightHandedOrthonormalFrame d) (x y : Vec3) :
    ⟪x, y⟫ = ∑ k : Fin 3, ⟪x, d k⟫ * ⟪y, d k⟫ := by
  conv_lhs => rw [hd.eq_sum_inner_smul x]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_smul_left, real_inner_comm (d k) y]

/-- Squared Euclidean norm in a right-handed orthonormal frame. -/
theorem norm_sq_eq_sum {d : Fin 3 → Vec3} (hd : IsRightHandedOrthonormalFrame d) (x : Vec3) :
    ‖x‖ ^ 2 = ∑ k : Fin 3, ⟪x, d k⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hd.inner_eq_sum x x]
  refine Finset.sum_congr rfl fun k _ ↦ (sq ⟪x, d k⟫).symm

end IsRightHandedOrthonormalFrame

/-- The standard right-handed orthonormal basis `{e₁, e₂, e₃}` of `Vec3`. -/
noncomputable def stdBasis3 (i : Fin 3) : Vec3 :=
  EuclideanSpace.single i 1

/-- Definitional unfolding of `stdBasis3`. -/
theorem stdBasis3_def (i : Fin 3) : stdBasis3 i = EuclideanSpace.single i 1 := by rfl

@[simp]
theorem stdBasis3_apply (i j : Fin 3) : stdBasis3 i j = if j = i then 1 else 0 := by
  simp [stdBasis3]

/-- The standard basis `stdBasis3` is a right-handed orthonormal frame. -/
theorem isRightHandedOrthonormalFrame_stdBasis3 :
    IsRightHandedOrthonormalFrame stdBasis3 := by
  refine ⟨orthonormal_iff_ite.mpr fun i j ↦ ?_, ?_⟩
  · simp [stdBasis3, EuclideanSpace.inner_single_left]
  · ext i
    fin_cases i <;> simp [stdBasis3]

/-! ## Special Cosserat Rod Kinematics and Strains -/

/-- A differentiable configuration `(r, d₁, d₂)` of a special Cosserat rod of reference length
`L > 0` on `[0, L]`. -/
structure RodConfiguration where
  /-- Reference length `L > 0` of the straight reference rod. -/
  L : ℝ
  /-- Positivity of the reference length `L`. -/
  hL : 0 < L
  /-- Center line curve `r : ℝ → Vec3`. -/
  r : ℝ → Vec3
  /-- First director field `d₁ : ℝ → Vec3`. -/
  d1 : ℝ → Vec3
  /-- Second director field `d₂ : ℝ → Vec3`. -/
  d2 : ℝ → Vec3
  /-- Differentiability of the center line `r`. -/
  differentiable_r : Differentiable ℝ r
  /-- Differentiability of the first director `d₁`. -/
  differentiable_d1 : Differentiable ℝ d1
  /-- Differentiability of the second director `d₂`. -/
  differentiable_d2 : Differentiable ℝ d2
  /-- Right-handed orthonormality of `(d₁(s), d₂(s), d₁(s) × d₂(s))` for all `s ∈ [0, L]`. -/
  orthonormal_frame :
    ∀ s ∈ Set.Icc 0 L, IsRightHandedOrthonormalFrame ![d1 s, d2 s, cross3 (d1 s) (d2 s)]

namespace RodConfiguration

/-- The third director `d₃(s) = d₁(s) × d₂(s)`. -/
noncomputable def d3 (cfg : RodConfiguration) (s : ℝ) : Vec3 :=
  cross3 (cfg.d1 s) (cfg.d2 s)

@[simp]
theorem d3_apply (cfg : RodConfiguration) (s : ℝ) :
    cfg.d3 s = cross3 (cfg.d1 s) (cfg.d2 s) := by rfl

/-- The right-handed orthonormal director frame `{d₁(s), d₂(s), d₃(s)}` at `s`. -/
noncomputable def frame (cfg : RodConfiguration) (s : ℝ) : Fin 3 → Vec3 :=
  ![cfg.d1 s, cfg.d2 s, cfg.d3 s]

@[simp]
theorem frame_zero (cfg : RodConfiguration) (s : ℝ) : cfg.frame s 0 = cfg.d1 s := by rfl

@[simp]
theorem frame_one (cfg : RodConfiguration) (s : ℝ) : cfg.frame s 1 = cfg.d2 s := by rfl

@[simp]
theorem frame_two (cfg : RodConfiguration) (s : ℝ) : cfg.frame s 2 = cfg.d3 s := by rfl

/-- At each `s ∈ [0, L]`, `cfg.frame s` is a right-handed orthonormal frame. -/
theorem frame_isRightHandedOrthonormal (cfg : RodConfiguration) {s : ℝ}
    (hs : s ∈ Set.Icc 0 cfg.L) : IsRightHandedOrthonormalFrame (cfg.frame s) :=
  cfg.orthonormal_frame s hs

/-- Differentiability of the third director `d₃`. -/
theorem differentiable_d3 (cfg : RodConfiguration) : Differentiable ℝ cfg.d3 :=
  differentiable_cross3 cfg.differentiable_d1 cfg.differentiable_d2

/-- Differentiability of each director `s ↦ cfg.frame s k`. -/
theorem differentiable_frame (cfg : RodConfiguration) (k : Fin 3) :
    Differentiable ℝ (fun t ↦ cfg.frame t k) := by
  fin_cases k
  · exact cfg.differentiable_d1
  · exact cfg.differentiable_d2
  · exact cfg.differentiable_d3

/-- The Darboux vector field `u(s) = (1 / 2) ∑ k, d_k(s) × d_k'(s)`. -/
noncomputable def darbouxVec (cfg : RodConfiguration) (s : ℝ) : Vec3 :=
  (1 / 2 : ℝ) • ∑ k : Fin 3, cross3 (cfg.frame s k) (deriv (fun t ↦ cfg.frame t k) s)

/-- Definitional formula for `darbouxVec`. -/
theorem darbouxVec_def (cfg : RodConfiguration) (s : ℝ) :
    cfg.darbouxVec s =
      (1 / 2 : ℝ) • ∑ k : Fin 3, cross3 (cfg.frame s k) (deriv (fun t ↦ cfg.frame t k) s) := by
  rfl

private theorem inner_deriv_frame_skew (cfg : RodConfiguration) {s : ℝ}
    (hs : s ∈ Set.Icc 0 cfg.L) (i j : Fin 3) :
    ⟪deriv (fun t ↦ cfg.frame t j) s, cfg.frame s i⟫ =
      -⟪deriv (fun t ↦ cfg.frame t i) s, cfg.frame s j⟫ := by
  let g : ℝ → ℝ := fun t ↦ ⟪cfg.frame t i, cfg.frame t j⟫
  let c : ℝ := if i = j then 1 else 0
  have heq : Set.EqOn g (fun _ ↦ c) (Set.Icc 0 cfg.L) := fun t ht ↦
    (cfg.frame_isRightHandedOrthonormal ht).inner_eq_ite i j
  have huniq := uniqueDiffOn_Icc cfg.hL s hs
  have hconst : derivWithin (fun _ : ℝ ↦ c) (Set.Icc 0 cfg.L) s = 0 :=
    (hasDerivAt_const s c).hasDerivWithinAt.derivWithin huniq
  have hg_at : HasDerivAt g
      (⟪deriv (fun t ↦ cfg.frame t i) s, cfg.frame s j⟫ +
        ⟪cfg.frame s i, deriv (fun t ↦ cfg.frame t j) s⟫) s :=
    hasDerivAt_inner_vec3 (cfg.differentiable_frame i s).hasDerivAt
      (cfg.differentiable_frame j s).hasDerivAt
  have h1 : derivWithin g (Set.Icc 0 cfg.L) s =
      ⟪deriv (fun t ↦ cfg.frame t i) s, cfg.frame s j⟫ +
        ⟪cfg.frame s i, deriv (fun t ↦ cfg.frame t j) s⟫ :=
    hg_at.hasDerivWithinAt.derivWithin huniq
  have h2 : derivWithin g (Set.Icc 0 cfg.L) s = 0 := by
    rw [derivWithin_congr heq (heq hs), hconst]
  have hg_eq := h1.symm.trans h2
  rw [real_inner_comm (deriv (fun t ↦ cfg.frame t j) s) (cfg.frame s i)] at hg_eq
  linarith

/-- The Darboux kinematic equations `d_k'(s) = u(s) × d_k(s)` for `s ∈ [0, L]` and `k : Fin 3`. -/
theorem deriv_frame_eq_cross3 (cfg : RodConfiguration) {s : ℝ}
    (hs : s ∈ Set.Icc 0 cfg.L) (k : Fin 3) :
    deriv (fun t ↦ cfg.frame t k) s = cross3 (cfg.darbouxVec s) (cfg.frame s k) := by
  let d' : Fin 3 → Vec3 := fun j ↦ deriv (fun t ↦ cfg.frame t j) s
  have hd := cfg.frame_isRightHandedOrthonormal hs
  have hcross_sum :
      cross3 (∑ j : Fin 3, cross3 (cfg.frame s j) (d' j)) (cfg.frame s k) =
        ∑ j : Fin 3, cross3 (cross3 (cfg.frame s j) (d' j)) (cfg.frame s k) := by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_three] <;> ring
  have hterm : ∀ j : Fin 3,
      cross3 (cross3 (cfg.frame s j) (d' j)) (cfg.frame s k) =
        (if j = k then (1 : ℝ) else 0) • d' j + ⟪d' k, cfg.frame s j⟫ • cfg.frame s j := by
    intro j
    rw [cross3_cross3_right, hd.inner_eq_ite j k, cfg.inner_deriv_frame_skew hs k j,
      neg_smul, sub_neg_eq_add]
  symm
  calc
    cross3 (cfg.darbouxVec s) (cfg.frame s k)
        = (1 / 2 : ℝ) • cross3 (∑ j : Fin 3, cross3 (cfg.frame s j) (d' j)) (cfg.frame s k) := by
          rw [darbouxVec, cross3_smul_left]
    _ = (1 / 2 : ℝ) •
          ∑ j : Fin 3,
            ((if j = k then (1 : ℝ) else 0) • d' j + ⟪d' k, cfg.frame s j⟫ • cfg.frame s j) := by
          rw [hcross_sum]
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = (1 / 2 : ℝ) •
          ((∑ j : Fin 3, (if j = k then (1 : ℝ) else 0) • d' j) +
            ∑ j : Fin 3, ⟪d' k, cfg.frame s j⟫ • cfg.frame s j) := by
          rw [Finset.sum_add_distrib]
    _ = (1 / 2 : ℝ) • (d' k + d' k) := by
          rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
            (fun hk ↦ absurd (Finset.mem_univ k) hk)]
          simp [← hd.eq_sum_inner_smul (d' k)]
    _ = d' k := by
          rw [← two_smul ℝ (d' k), smul_smul]
          norm_num

/-- Uniqueness of the Darboux vector field at each `s ∈ [0, L]`. -/
theorem eq_darbouxVec_of_deriv_frame_eq_cross3 (cfg : RodConfiguration) {s : ℝ}
    (hs : s ∈ Set.Icc 0 cfg.L) {u : Vec3}
    (hu : ∀ k : Fin 3, deriv (fun t ↦ cfg.frame t k) s = cross3 u (cfg.frame s k)) :
    u = cfg.darbouxVec s := by
  have hd := cfg.frame_isRightHandedOrthonormal hs
  have hsum :
      ∑ k : Fin 3, cross3 (cfg.frame s k) (deriv (fun t ↦ cfg.frame t k) s) =
        (3 : ℝ) • u - ∑ k : Fin 3, ⟪cfg.frame s k, u⟫ • cfg.frame s k := by
    have hterm : ∀ k : Fin 3,
        cross3 (cfg.frame s k) (deriv (fun t ↦ cfg.frame t k) s) =
          u - ⟪cfg.frame s k, u⟫ • cfg.frame s k := by
      intro k
      rw [hu k, cross3_cross3, hd.inner_self k, one_smul]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    exact (Nat.cast_smul_eq_nsmul ℝ 3 u).symm
  have hexp : ∑ k : Fin 3, ⟪cfg.frame s k, u⟫ • cfg.frame s k = u := by
    simp_rw [real_inner_comm]
    exact (hd.eq_sum_inner_smul u).symm
  have htwo : (3 : ℝ) • u - u = (2 : ℝ) • u := by
    ext i
    change (3 : ℝ) * u i - u i = (2 : ℝ) * u i
    ring
  rw [darbouxVec, hsum, hexp, htwo, smul_smul]
  norm_num

/-- Flexural (`k = 0, 1`) and torsional (`k = 2`) strains `u_k(s) = ⟪u(s), d_k(s)⟫`. -/
noncomputable def strainU (cfg : RodConfiguration) (s : ℝ) : Fin 3 → ℝ :=
  fun k ↦ ⟪cfg.darbouxVec s, cfg.frame s k⟫

@[simp]
theorem strainU_apply (cfg : RodConfiguration) (s : ℝ) (k : Fin 3) :
    cfg.strainU s k = ⟪cfg.darbouxVec s, cfg.frame s k⟫ := by rfl

/-- Shear (`k = 0, 1`) and dilatation (`k = 2`) strains `v_k(s) = ⟪r'(s), d_k(s)⟫`. -/
noncomputable def strainV (cfg : RodConfiguration) (s : ℝ) : Fin 3 → ℝ :=
  fun k ↦ ⟪deriv cfg.r s, cfg.frame s k⟫

@[simp]
theorem strainV_apply (cfg : RodConfiguration) (s : ℝ) (k : Fin 3) :
    cfg.strainV s k = ⟪deriv cfg.r s, cfg.frame s k⟫ := by rfl

/-- Expansion of the Darboux vector field in the director frame: `u(s) = ∑ k, u_k(s) d_k(s)`. -/
theorem darbouxVec_eq_sum_strainU (cfg : RodConfiguration) {s : ℝ}
    (hs : s ∈ Set.Icc 0 cfg.L) :
    cfg.darbouxVec s = ∑ k : Fin 3, cfg.strainU s k • cfg.frame s k :=
  (cfg.frame_isRightHandedOrthonormal hs).eq_sum_inner_smul (cfg.darbouxVec s)

/-- Expansion of the center-line tangent in the director frame: `r'(s) = ∑ k, v_k(s) d_k(s)`. -/
theorem deriv_r_eq_sum_strainV (cfg : RodConfiguration) {s : ℝ}
    (hs : s ∈ Set.Icc 0 cfg.L) :
    deriv cfg.r s = ∑ k : Fin 3, cfg.strainV s k • cfg.frame s k :=
  (cfg.frame_isRightHandedOrthonormal hs).eq_sum_inner_smul (deriv cfg.r s)

/-- Orientation preservation of `d₃(s)` relative to the center line: `v₃(s) > 0` for all
`s ∈ [0, L]`. -/
def IsOrientationPreserving (cfg : RodConfiguration) : Prop :=
  ∀ s ∈ Set.Icc 0 cfg.L, 0 < cfg.strainV s 2

@[simp]
theorem isOrientationPreserving_iff (cfg : RodConfiguration) :
    cfg.IsOrientationPreserving ↔ ∀ s ∈ Set.Icc 0 cfg.L, 0 < cfg.strainV s 2 := by rfl

/-- Orientation preservation `v₃(s) > 0` implies nonvanishing stretch `‖r'(s)‖ > 0` on `[0, L]`. -/
theorem norm_deriv_r_pos_of_isOrientationPreserving (cfg : RodConfiguration)
    (horient : cfg.IsOrientationPreserving) {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    0 < ‖deriv cfg.r s‖ := by
  have hsq : ‖deriv cfg.r s‖ ^ 2 =
      cfg.strainV s 0 ^ 2 + cfg.strainV s 1 ^ 2 + cfg.strainV s 2 ^ 2 := by
    rw [(cfg.frame_isRightHandedOrthonormal hs).norm_sq_eq_sum (deriv cfg.r s),
      Fin.sum_univ_three]
    rfl
  have hv2 : 0 < cfg.strainV s 2 ^ 2 := sq_pos_of_pos (horient s hs)
  have hpos_sq : 0 < ‖deriv cfg.r s‖ ^ 2 := by
    have h0 : 0 ≤ cfg.strainV s 0 ^ 2 := sq_nonneg _
    have h1 : 0 ≤ cfg.strainV s 1 ^ 2 := sq_nonneg _
    linarith
  nlinarith [norm_nonneg (deriv cfg.r s)]

end RodConfiguration

/-! ## Balance Laws and Resultant Conservation -/

/-- Equilibrium state `(n, m, f, l)` of a special Cosserat rod configuration `cfg`, satisfying the
classical linear and angular momentum balance laws on `[0, cfg.L]`. -/
structure RodEquilibrium (cfg : RodConfiguration) where
  /-- Contact force `n : ℝ → Vec3`. -/
  n : ℝ → Vec3
  /-- Contact couple `m : ℝ → Vec3`. -/
  m : ℝ → Vec3
  /-- External body force per unit reference length `f : ℝ → Vec3`. -/
  f : ℝ → Vec3
  /-- External body couple per unit reference length `l : ℝ → Vec3`. -/
  l : ℝ → Vec3
  /-- Differentiability of the contact force `n`. -/
  differentiable_n : Differentiable ℝ n
  /-- Differentiability of the contact couple `m`. -/
  differentiable_m : Differentiable ℝ m
  /-- Balance of linear momentum `n'(s) + f(s) = 0` on `[0, cfg.L]`. -/
  linear_momentum : ∀ s ∈ Set.Icc 0 cfg.L, deriv n s + f s = 0
  /-- Balance of angular momentum `m'(s) + r'(s) × n(s) + l(s) = 0` on `[0, cfg.L]`. -/
  angular_momentum : ∀ s ∈ Set.Icc 0 cfg.L, deriv m s + cross3 (deriv cfg.r s) (n s) + l s = 0

namespace RodEquilibrium

/-- Shear forces (`k = 0, 1`) and tension (`k = 2`) `n_k(s) = ⟪n(s), d_k(s)⟫`. -/
noncomputable def forceComp {cfg : RodConfiguration} (eq : RodEquilibrium cfg) (s : ℝ) :
    Fin 3 → ℝ :=
  fun k ↦ ⟪eq.n s, cfg.frame s k⟫

@[simp]
theorem forceComp_apply {cfg : RodConfiguration} (eq : RodEquilibrium cfg) (s : ℝ) (k : Fin 3) :
    eq.forceComp s k = ⟪eq.n s, cfg.frame s k⟫ := by rfl

/-- Bending couples (`k = 0, 1`) and twisting couple (`k = 2`) `m_k(s) = ⟪m(s), d_k(s)⟫`. -/
noncomputable def coupleComp {cfg : RodConfiguration} (eq : RodEquilibrium cfg) (s : ℝ) :
    Fin 3 → ℝ :=
  fun k ↦ ⟪eq.m s, cfg.frame s k⟫

@[simp]
theorem coupleComp_apply {cfg : RodConfiguration} (eq : RodEquilibrium cfg) (s : ℝ) (k : Fin 3) :
    eq.coupleComp s k = ⟪eq.m s, cfg.frame s k⟫ := by rfl

/-- Expansion of the contact force in the director frame: `n(s) = ∑ k, n_k(s) d_k(s)`. -/
theorem n_eq_sum_forceComp {cfg : RodConfiguration} (eq : RodEquilibrium cfg) {s : ℝ}
    (hs : s ∈ Set.Icc 0 cfg.L) :
    eq.n s = ∑ k : Fin 3, eq.forceComp s k • cfg.frame s k :=
  (cfg.frame_isRightHandedOrthonormal hs).eq_sum_inner_smul (eq.n s)

/-- Expansion of the contact couple in the director frame: `m(s) = ∑ k, m_k(s) d_k(s)`. -/
theorem m_eq_sum_coupleComp {cfg : RodConfiguration} (eq : RodEquilibrium cfg) {s : ℝ}
    (hs : s ∈ Set.Icc 0 cfg.L) :
    eq.m s = ∑ k : Fin 3, eq.coupleComp s k • cfg.frame s k :=
  (cfg.frame_isRightHandedOrthonormal hs).eq_sum_inner_smul (eq.m s)

/-- Conservation of resultant contact force `n(b) - n(a) = 0` on `[a, b] ⊆ [0, L]` when the
external body force vanishes (`f = 0` on `[0, L]`). -/
theorem resultant_force_eq_zero {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    (hf : ∀ s ∈ Set.Icc 0 cfg.L, eq.f s = 0) {a b : ℝ}
    (ha : a ∈ Set.Icc 0 cfg.L) (hb : b ∈ Set.Icc 0 cfg.L) :
    eq.n b - eq.n a = 0 := by
  have hderiv_zero : ∀ s ∈ Set.Icc 0 cfg.L, deriv eq.n s = 0 := by
    intro s hs
    have hlin := eq.linear_momentum s hs
    rw [hf s hs, add_zero] at hlin
    exact hlin
  have hle := (convex_Icc 0 cfg.L).norm_image_sub_le_of_norm_deriv_le (C := 0)
    (fun s _ ↦ eq.differentiable_n s) (fun s hs ↦ by simp [hderiv_zero s hs]) ha hb
  rw [zero_mul] at hle
  exact norm_le_zero_iff.mp hle

/-- Conservation of resultant contact couple about `o : Vec3` on `[a, b] ⊆ [0, L]` when both
external body force and body couple vanish (`f = 0` and `l = 0` on `[0, L]`). -/
theorem resultant_couple_eq_zero {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    (hf : ∀ s ∈ Set.Icc 0 cfg.L, eq.f s = 0)
    (hl : ∀ s ∈ Set.Icc 0 cfg.L, eq.l s = 0)
    (o : Vec3) {a b : ℝ}
    (ha : a ∈ Set.Icc 0 cfg.L) (hb : b ∈ Set.Icc 0 cfg.L) :
    (eq.m b + cross3 (cfg.r b - o) (eq.n b)) - (eq.m a + cross3 (cfg.r a - o) (eq.n a)) = 0 := by
  let M : ℝ → Vec3 := fun s ↦ eq.m s + cross3 (cfg.r s - o) (eq.n s)
  have hdiff_ro : Differentiable ℝ (fun s ↦ cfg.r s - o) :=
    cfg.differentiable_r.sub_const o
  have hdiff_M : Differentiable ℝ M :=
    eq.differentiable_m.add (differentiable_cross3 hdiff_ro eq.differentiable_n)
  have hderiv_zero : ∀ s ∈ Set.Icc 0 cfg.L, deriv M s = 0 := by
    intro s hs
    have hdn : deriv eq.n s = 0 := by
      have hlin := eq.linear_momentum s hs
      rw [hf s hs, add_zero] at hlin
      exact hlin
    have hdro : deriv (fun t ↦ cfg.r t - o) s = deriv cfg.r s :=
      deriv_sub_const o
    have hang := eq.angular_momentum s hs
    rw [hl s hs, add_zero] at hang
    calc
      deriv M s
          = deriv eq.m s + deriv (fun t ↦ cross3 (cfg.r t - o) (eq.n t)) s :=
            deriv_add (eq.differentiable_m s)
              (differentiableAt_cross3 (hdiff_ro s) (eq.differentiable_n s))
      _ = deriv eq.m s +
            (cross3 (deriv (fun t ↦ cfg.r t - o) s) (eq.n s) +
              cross3 (cfg.r s - o) (deriv eq.n s)) := by
            rw [deriv_cross3 (hdiff_ro s) (eq.differentiable_n s)]
      _ = (deriv eq.m s + cross3 (deriv cfg.r s) (eq.n s)) + cross3 (cfg.r s - o) 0 := by
            rw [hdro, hdn, add_assoc]
      _ = 0 := by
            rw [hang, cross3_zero_right, add_zero]
  have hle := (convex_Icc 0 cfg.L).norm_image_sub_le_of_norm_deriv_le (C := 0)
    (fun s _ ↦ hdiff_M s) (fun s hs ↦ by simp [hderiv_zero s hs]) ha hb
  rw [zero_mul] at hle
  exact norm_le_zero_iff.mp hle

end RodEquilibrium

/-! ## Reference Straight Rod Configuration -/

/-- Derivative of `t ↦ t • v` for a constant vector `v : Vec3`. -/
theorem hasDerivAt_smul_const_vec3 (v : Vec3) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t • v) v s := by
  rw [hasDerivAt_vec3_iff]
  intro i
  simpa using (hasDerivAt_id s).mul_const (v i)

/-- The straight reference configuration `r(s) = s e₃`, `d₁(s) = e₁`, `d₂(s) = e₂` of length
`L > 0`. -/
noncomputable def straightRod (L : ℝ) (hL : 0 < L) : RodConfiguration where
  L := L
  hL := hL
  r := fun s ↦ s • stdBasis3 2
  d1 := fun _ ↦ stdBasis3 0
  d2 := fun _ ↦ stdBasis3 1
  differentiable_r := fun s ↦ (hasDerivAt_smul_const_vec3 (stdBasis3 2) s).differentiableAt
  differentiable_d1 := differentiable_const _
  differentiable_d2 := differentiable_const _
  orthonormal_frame := by
    intro _ _
    have heq : ![stdBasis3 0, stdBasis3 1, cross3 (stdBasis3 0) (stdBasis3 1)] = stdBasis3 := by
      funext k
      fin_cases k
      · rfl
      · rfl
      · exact isRightHandedOrthonormalFrame_stdBasis3.2
    rw [heq]
    exact isRightHandedOrthonormalFrame_stdBasis3

@[simp]
theorem straightRod_L (L : ℝ) (hL : 0 < L) : (straightRod L hL).L = L := by rfl

@[simp]
theorem straightRod_r (L : ℝ) (hL : 0 < L) (s : ℝ) :
    (straightRod L hL).r s = s • stdBasis3 2 := by rfl

@[simp]
theorem straightRod_d1 (L : ℝ) (hL : 0 < L) (s : ℝ) :
    (straightRod L hL).d1 s = stdBasis3 0 := by rfl

@[simp]
theorem straightRod_d2 (L : ℝ) (hL : 0 < L) (s : ℝ) :
    (straightRod L hL).d2 s = stdBasis3 1 := by rfl

@[simp]
theorem straightRod_strainU (L : ℝ) (hL : 0 < L) (s : ℝ) :
    (straightRod L hL).strainU s = 0 := by
  have hd3 : ∀ t, (straightRod L hL).frame t 2 = stdBasis3 2 :=
    fun _ ↦ isRightHandedOrthonormalFrame_stdBasis3.cross3_zero_one
  have hdarb : (straightRod L hL).darbouxVec s = 0 := by
    rw [RodConfiguration.darbouxVec_def]
    have h0 : deriv (fun t ↦ (straightRod L hL).frame t 0) s = 0 := deriv_const s (stdBasis3 0)
    have h1 : deriv (fun t ↦ (straightRod L hL).frame t 1) s = 0 := deriv_const s (stdBasis3 1)
    have h2 : deriv (fun t ↦ (straightRod L hL).frame t 2) s = 0 := by
      simpa only [hd3] using deriv_const s (stdBasis3 2)
    rw [Fin.sum_univ_three, h0, h1, h2]
    simp
  funext k
  simp [hdarb]

@[simp]
theorem straightRod_strainV (L : ℝ) (hL : 0 < L) (s : ℝ) :
    (straightRod L hL).strainV s = ![0, 0, 1] := by
  have hderiv : deriv (straightRod L hL).r s = stdBasis3 2 :=
    (hasDerivAt_smul_const_vec3 (stdBasis3 2) s).deriv
  have hd3 : (straightRod L hL).frame s 2 = stdBasis3 2 :=
    isRightHandedOrthonormalFrame_stdBasis3.cross3_zero_one
  funext k
  fin_cases k
  · simp [RodConfiguration.strainV, hderiv,
      isRightHandedOrthonormalFrame_stdBasis3.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0)]
  · simp [RodConfiguration.strainV, hderiv,
      isRightHandedOrthonormalFrame_stdBasis3.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1)]
  · simpa [RodConfiguration.strainV, hderiv, hd3] using
      isRightHandedOrthonormalFrame_stdBasis3.inner_self 2

/-- The straight reference configuration is orientation-preserving with `v₃(s) = 1 > 0`. -/
theorem straightRod_isOrientationPreserving (L : ℝ) (hL : 0 < L) :
    (straightRod L hL).IsOrientationPreserving := by
  intro s _
  rw [straightRod_strainV]
  norm_num

/-- The stress-free equilibrium state (`n = 0`, `m = 0`, `f = 0`, `l = 0`) of the straight
reference rod. -/
noncomputable def unstressedStraightRod (L : ℝ) (hL : 0 < L) :
    RodEquilibrium (straightRod L hL) where
  n := 0
  m := 0
  f := 0
  l := 0
  differentiable_n := differentiable_const 0
  differentiable_m := differentiable_const 0
  linear_momentum := fun _ _ ↦ by simp
  angular_momentum := fun _ _ ↦ by simp

@[simp]
theorem unstressedStraightRod_n (L : ℝ) (hL : 0 < L) :
    (unstressedStraightRod L hL).n = 0 := by rfl

@[simp]
theorem unstressedStraightRod_m (L : ℝ) (hL : 0 < L) :
    (unstressedStraightRod L hL).m = 0 := by rfl

@[simp]
theorem unstressedStraightRod_f (L : ℝ) (hL : 0 < L) :
    (unstressedStraightRod L hL).f = 0 := by rfl

@[simp]
theorem unstressedStraightRod_l (L : ℝ) (hL : 0 < L) :
    (unstressedStraightRod L hL).l = 0 := by rfl

end Papers.arxiv_2205_10875
