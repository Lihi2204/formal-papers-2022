module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Karjoun, A. Beljadid, "A numerical model
   preserving nontrivial steady-state solutions for predicting waves run-up on coastal areas",
   arXiv:2210.01499 (v1), https://arxiv.org/abs/2210.01499. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01499.GoverningEquations
public import Papers.arxiv_2210_01499.LinearReconstruction

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Central-Upwind Finite-Volume Scheme and Semi-Implicit Source Discretization

This module formalizes the semi-discrete and forward-Euler central-upwind finite-volume scheme on
planar triangular meshes for the two-dimensional shallow water equations with bottom topography and
Manning bed friction.

## Main declarations

* Velocity desingularization: `desingVelocity`, `desingVelocity_def`, `desingVelocity_of_ge`,
  `desingVelocity_of_lt`, `desingVelocity_eq_div_of_pow_ge`, `desingVelocity_zero`,
  `desingVelocity_zero_discharge`.
* Projected normal velocity and one-sided local wave speeds: `normalVelocity`,
  `normalVelocity_def`, `normalVelocity_zero`, `localSpeedIn`, `localSpeedOut`,
  `localSpeedIn_def`, `localSpeedOut_def`, `localSpeedIn_nonneg`, `localSpeedOut_nonneg`,
  `two_sqrt_le_localSpeedIn_add_localSpeedOut_left`,
  `two_sqrt_le_localSpeedIn_add_localSpeedOut_right`, `localSpeedIn_add_localSpeedOut_pos_of_left`,
  `localSpeedIn_add_localSpeedOut_pos_of_right`, `edgeWaveSpeeds`, `edgeWaveSpeeds_def`,
  `edgeWaveSpeeds_fst`, `edgeWaveSpeeds_snd`, `edgeWaveSpeeds_fst_nonneg`,
  `edgeWaveSpeeds_snd_nonneg`, `edgeWaveSpeeds_fst_add_snd_pos`,
  `edgeWaveSpeeds_fst_add_snd_pos_of_right`.
* Central-upwind numerical interface and cell fluxes: `cuEdgeFlux`, `cuEdgeFlux_def`,
  `cuEdgeFlux_apply`, `cuEdgeFlux_of_eq`, `cuCellFlux`, `cuCellFlux_def`, `cuCellFlux_apply`,
  `cuCellFlux_eq_neg_sum_of_eq`, `cuCellFlux_eq_zero_of_const`.
* Well-balanced topography source discretization: `wbTopoSource`, `wbTopoSource_def`,
  `wbTopoSource_zero`, `wbTopoSource_one`, `wbTopoSource_two`, `wbTopoSource_of_const_depth`.
* Semi-implicit Manning bed friction discretization: `frictionFactor`, `frictionFactor_def`,
  `desingFrictionFactor`, `desingFrictionFactor_def`, `semiImplicitFriction`,
  `semiImplicitFriction_def`, `semiImplicitFriction_zero`, `semiImplicitFriction_one`,
  `semiImplicitFriction_two`, `semiImplicitFriction_zero_factor`, `frictionFactor_nonneg`,
  `one_add_dt_mul_frictionFactor_pos`, `frictionFactor_zero_discharge`,
  `desingFrictionFactor_nonneg`, `one_add_dt_mul_desingFrictionFactor_pos`,
  `desingFrictionFactor_zero_discharge`, `desingFrictionFactor_eq_half_frictionFactor`.
* Semi-discrete right-hand side and semi-implicit Euler update: `semiDiscreteRhs`,
  `semiDiscreteRhs_def`, `semiDiscreteRhs_apply`, `eulerStep`, `eulerStep_def`, `eulerStep_zero`,
  `eulerStep_one`, `eulerStep_two`, `eulerStep_iff_implicit_eq`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2210_01499

public section

/-! ### 1. Velocity Desingularization -/

section VelocityDesingularization

/-- Desingularized flow velocity `(u, v)` recovered from water depth `h` and discharges `(qx, qy)`
with switching threshold `η` and dry-bed regularization parameter `ε`. -/
noncomputable def desingVelocity (η ε h qx qy : ℝ) : ℝ × ℝ := by
  classical
  exact if η ≤ h then (qx / h, qy / h)
    else
      let s := Real.sqrt 2 * h / Real.sqrt (h ^ 4 + max (h ^ 4) ε)
      (s * qx, s * qy)

/-- Definitional unfolding of `desingVelocity`. -/
theorem desingVelocity_def (η ε h qx qy : ℝ) :
    desingVelocity η ε h qx qy =
      (by
        classical
        exact if η ≤ h then (qx / h, qy / h)
          else
            let s := Real.sqrt 2 * h / Real.sqrt (h ^ 4 + max (h ^ 4) ε)
            (s * qx, s * qy)) := by
  rfl

/-- Above or at the threshold `η`, `desingVelocity` reduces to direct division `(qx / h, qy / h)`.
-/
@[simp]
theorem desingVelocity_of_ge {η ε h qx qy : ℝ} (hη : η ≤ h) :
    desingVelocity η ε h qx qy = (qx / h, qy / h) := by
  classical
  rw [desingVelocity_def]
  exact ite_eq_left_iff.mpr fun h' ↦ absurd hη h'

/-- Below the threshold `η`, `desingVelocity` uses the regularized scaling factor
`√2 * h / √(h ^ 4 + max (h ^ 4) ε)`. -/
theorem desingVelocity_of_lt {η ε h qx qy : ℝ} (hη : h < η) :
    desingVelocity η ε h qx qy =
      (Real.sqrt 2 * h / Real.sqrt (h ^ 4 + max (h ^ 4) ε) * qx,
       Real.sqrt 2 * h / Real.sqrt (h ^ 4 + max (h ^ 4) ε) * qy) := by
  classical
  rw [desingVelocity_def]
  exact ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_le.mpr hη)

/-- When `0 < h` and `ε ≤ h ^ 4`, both branches of `desingVelocity` coincide with
`(qx / h, qy / h)`. -/
theorem desingVelocity_eq_div_of_pow_ge {η ε h qx qy : ℝ} (hh : 0 < h) (hε : ε ≤ h ^ 4) :
    desingVelocity η ε h qx qy = (qx / h, qy / h) := by
  by_cases hη : η ≤ h
  · exact desingVelocity_of_ge hη
  · rw [desingVelocity_of_lt (not_le.mp hη)]
    have hmax : max (h ^ 4) ε = h ^ 4 := max_eq_left hε
    have hrad : Real.sqrt (h ^ 4 + max (h ^ 4) ε) = Real.sqrt 2 * h ^ 2 := by
      rw [hmax]
      have hrewrite : h ^ 4 + h ^ 4 = 2 * (h ^ 2) ^ 2 := by ring
      rw [hrewrite, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (sq_nonneg h)]
    have hscale : Real.sqrt 2 * h / Real.sqrt (h ^ 4 + max (h ^ 4) ε) = 1 / h := by
      rw [hrad]
      have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
      have hh0 : h ≠ 0 := hh.ne'
      field_simp [hsq2, hh0]
    rw [hscale]
    ext <;> ring

/-- At zero water depth with positive threshold `η`, `desingVelocity` vanishes identically. -/
theorem desingVelocity_zero {η ε qx qy : ℝ} (hη : 0 < η) :
    desingVelocity η ε 0 qx qy = (0, 0) := by
  rw [desingVelocity_of_lt hη]
  simp

/-- At zero discharge `(0, 0)`, `desingVelocity` vanishes regardless of depth and tolerances. -/
@[simp]
theorem desingVelocity_zero_discharge (η ε h : ℝ) :
    desingVelocity η ε h 0 0 = (0, 0) := by
  by_cases hη : η ≤ h
  · rw [desingVelocity_of_ge hη]
    simp
  · rw [desingVelocity_of_lt (not_le.mp hη)]
    simp

end VelocityDesingularization

/-! ### 2. Projected Normal Velocity and One-Sided Local Wave Speeds -/

section LocalWaveSpeeds

/-- Projection `n 0 * u + n 1 * v` of a velocity vector `(u, v)` onto a planar direction `n`. -/
def normalVelocity (n : EuclideanSpace ℝ (Fin 2)) (u v : ℝ) : ℝ :=
  n 0 * u + n 1 * v

/-- Definitional unfolding of `normalVelocity`. -/
theorem normalVelocity_def (n : EuclideanSpace ℝ (Fin 2)) (u v : ℝ) :
    normalVelocity n u v = n 0 * u + n 1 * v := by rfl

/-- The normal projection of zero velocity is zero. -/
@[simp]
theorem normalVelocity_zero (n : EuclideanSpace ℝ (Fin 2)) :
    normalVelocity n 0 0 = 0 := by
  rw [normalVelocity_def]
  ring

/-- Inward one-sided local wave propagation speed across an interface with outward normal `n`. -/
noncomputable def localSpeedIn (g : ℝ) (n : EuclideanSpace ℝ (Fin 2))
    (hL uL vL hR uR vR : ℝ) : ℝ :=
  -min (normalVelocity n uL vL - Real.sqrt (g * hL))
    (min (normalVelocity n uR vR - Real.sqrt (g * hR)) 0)

/-- Definitional unfolding of `localSpeedIn`. -/
theorem localSpeedIn_def (g : ℝ) (n : EuclideanSpace ℝ (Fin 2))
    (hL uL vL hR uR vR : ℝ) :
    localSpeedIn g n hL uL vL hR uR vR =
      -min (normalVelocity n uL vL - Real.sqrt (g * hL))
        (min (normalVelocity n uR vR - Real.sqrt (g * hR)) 0) := by
  rfl

/-- Outward one-sided local wave propagation speed across an interface with outward normal `n`. -/
noncomputable def localSpeedOut (g : ℝ) (n : EuclideanSpace ℝ (Fin 2))
    (hL uL vL hR uR vR : ℝ) : ℝ :=
  max (normalVelocity n uL vL + Real.sqrt (g * hL))
    (max (normalVelocity n uR vR + Real.sqrt (g * hR)) 0)

/-- Definitional unfolding of `localSpeedOut`. -/
theorem localSpeedOut_def (g : ℝ) (n : EuclideanSpace ℝ (Fin 2))
    (hL uL vL hR uR vR : ℝ) :
    localSpeedOut g n hL uL vL hR uR vR =
      max (normalVelocity n uL vL + Real.sqrt (g * hL))
        (max (normalVelocity n uR vR + Real.sqrt (g * hR)) 0) := by
  rfl

/-- The inward one-sided local wave speed is always nonnegative. -/
theorem localSpeedIn_nonneg (g : ℝ) (n : EuclideanSpace ℝ (Fin 2))
    (hL uL vL hR uR vR : ℝ) :
    0 ≤ localSpeedIn g n hL uL vL hR uR vR := by
  rw [localSpeedIn_def, neg_nonneg]
  exact le_trans (min_le_right _ _) (min_le_right _ _)

/-- The outward one-sided local wave speed is always nonnegative. -/
theorem localSpeedOut_nonneg (g : ℝ) (n : EuclideanSpace ℝ (Fin 2))
    (hL uL vL hR uR vR : ℝ) :
    0 ≤ localSpeedOut g n hL uL vL hR uR vR := by
  rw [localSpeedOut_def]
  exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- Lower bound on the sum of one-sided local wave speeds from the left state's gravity wave speed.
-/
theorem two_sqrt_le_localSpeedIn_add_localSpeedOut_left (g : ℝ) (n : EuclideanSpace ℝ (Fin 2))
    (hL uL vL hR uR vR : ℝ) :
    2 * Real.sqrt (g * hL) ≤
      localSpeedIn g n hL uL vL hR uR vR + localSpeedOut g n hL uL vL hR uR vR := by
  rw [localSpeedIn_def, localSpeedOut_def]
  have h1 : min (normalVelocity n uL vL - Real.sqrt (g * hL))
      (min (normalVelocity n uR vR - Real.sqrt (g * hR)) 0) ≤
      normalVelocity n uL vL - Real.sqrt (g * hL) := min_le_left _ _
  have h2 : normalVelocity n uL vL + Real.sqrt (g * hL) ≤
      max (normalVelocity n uL vL + Real.sqrt (g * hL))
        (max (normalVelocity n uR vR + Real.sqrt (g * hR)) 0) := le_max_left _ _
  linarith

/-- Lower bound on the sum of one-sided local wave speeds from the right state's gravity wave
speed. -/
theorem two_sqrt_le_localSpeedIn_add_localSpeedOut_right (g : ℝ) (n : EuclideanSpace ℝ (Fin 2))
    (hL uL vL hR uR vR : ℝ) :
    2 * Real.sqrt (g * hR) ≤
      localSpeedIn g n hL uL vL hR uR vR + localSpeedOut g n hL uL vL hR uR vR := by
  rw [localSpeedIn_def, localSpeedOut_def]
  have h1 : min (normalVelocity n uL vL - Real.sqrt (g * hL))
      (min (normalVelocity n uR vR - Real.sqrt (g * hR)) 0) ≤
      normalVelocity n uR vR - Real.sqrt (g * hR) :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have h2 : normalVelocity n uR vR + Real.sqrt (g * hR) ≤
      max (normalVelocity n uL vL + Real.sqrt (g * hL))
        (max (normalVelocity n uR vR + Real.sqrt (g * hR)) 0) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  linarith

/-- The sum of one-sided local wave speeds is strictly positive when `0 < g` and `0 < hL`. -/
theorem localSpeedIn_add_localSpeedOut_pos_of_left {g : ℝ} {n : EuclideanSpace ℝ (Fin 2)}
    {hL uL vL hR uR vR : ℝ} (hg : 0 < g) (hh : 0 < hL) :
    0 < localSpeedIn g n hL uL vL hR uR vR + localSpeedOut g n hL uL vL hR uR vR := by
  have hsqrt : 0 < Real.sqrt (g * hL) := Real.sqrt_pos.mpr (mul_pos hg hh)
  have hle := two_sqrt_le_localSpeedIn_add_localSpeedOut_left g n hL uL vL hR uR vR
  linarith

/-- The sum of one-sided local wave speeds is strictly positive when `0 < g` and `0 < hR`. -/
theorem localSpeedIn_add_localSpeedOut_pos_of_right {g : ℝ} {n : EuclideanSpace ℝ (Fin 2)}
    {hL uL vL hR uR vR : ℝ} (hg : 0 < g) (hh : 0 < hR) :
    0 < localSpeedIn g n hL uL vL hR uR vR + localSpeedOut g n hL uL vL hR uR vR := by
  have hsqrt : 0 < Real.sqrt (g * hR) := Real.sqrt_pos.mpr (mul_pos hg hh)
  have hle := two_sqrt_le_localSpeedIn_add_localSpeedOut_right g n hL uL vL hR uR vR
  linarith

/-- Pair `(bIn, bOut)` of one-sided local wave propagation speeds across the `k`-th edge of
triangle `T`, computed from desingularized left and right conservative interface states. -/
noncomputable def edgeWaveSpeeds (g η ε : ℝ)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : Fin 3)
    (uL uR : Fin 3 → ℝ) (bMid : ℝ) : ℝ × ℝ :=
  let n := FiniteElement.oppositeUnitOutwardNormal T k
  let uvL := desingVelocity η ε (uL 0 - bMid) (uL 1) (uL 2)
  let uvR := desingVelocity η ε (uR 0 - bMid) (uR 1) (uR 2)
  (localSpeedIn g n (uL 0 - bMid) uvL.1 uvL.2 (uR 0 - bMid) uvR.1 uvR.2,
   localSpeedOut g n (uL 0 - bMid) uvL.1 uvL.2 (uR 0 - bMid) uvR.1 uvR.2)

/-- Definitional unfolding of `edgeWaveSpeeds`. -/
theorem edgeWaveSpeeds_def (g η ε : ℝ)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : Fin 3)
    (uL uR : Fin 3 → ℝ) (bMid : ℝ) :
    edgeWaveSpeeds g η ε T k uL uR bMid =
      let n := FiniteElement.oppositeUnitOutwardNormal T k
      let uvL := desingVelocity η ε (uL 0 - bMid) (uL 1) (uL 2)
      let uvR := desingVelocity η ε (uR 0 - bMid) (uR 1) (uR 2)
      (localSpeedIn g n (uL 0 - bMid) uvL.1 uvL.2 (uR 0 - bMid) uvR.1 uvR.2,
       localSpeedOut g n (uL 0 - bMid) uvL.1 uvL.2 (uR 0 - bMid) uvR.1 uvR.2) := by
  rfl

/-- First projection (`bIn`) of `edgeWaveSpeeds`. -/
@[simp]
theorem edgeWaveSpeeds_fst (g η ε : ℝ)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : Fin 3)
    (uL uR : Fin 3 → ℝ) (bMid : ℝ) :
    (edgeWaveSpeeds g η ε T k uL uR bMid).1 =
      localSpeedIn g (FiniteElement.oppositeUnitOutwardNormal T k)
        (uL 0 - bMid)
        (desingVelocity η ε (uL 0 - bMid) (uL 1) (uL 2)).1
        (desingVelocity η ε (uL 0 - bMid) (uL 1) (uL 2)).2
        (uR 0 - bMid)
        (desingVelocity η ε (uR 0 - bMid) (uR 1) (uR 2)).1
        (desingVelocity η ε (uR 0 - bMid) (uR 1) (uR 2)).2 := by
  rfl

/-- Second projection (`bOut`) of `edgeWaveSpeeds`. -/
@[simp]
theorem edgeWaveSpeeds_snd (g η ε : ℝ)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : Fin 3)
    (uL uR : Fin 3 → ℝ) (bMid : ℝ) :
    (edgeWaveSpeeds g η ε T k uL uR bMid).2 =
      localSpeedOut g (FiniteElement.oppositeUnitOutwardNormal T k)
        (uL 0 - bMid)
        (desingVelocity η ε (uL 0 - bMid) (uL 1) (uL 2)).1
        (desingVelocity η ε (uL 0 - bMid) (uL 1) (uL 2)).2
        (uR 0 - bMid)
        (desingVelocity η ε (uR 0 - bMid) (uR 1) (uR 2)).1
        (desingVelocity η ε (uR 0 - bMid) (uR 1) (uR 2)).2 := by
  rfl

/-- The inward edge wave speed `(edgeWaveSpeeds ...).1` is nonnegative. -/
theorem edgeWaveSpeeds_fst_nonneg (g η ε : ℝ)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : Fin 3)
    (uL uR : Fin 3 → ℝ) (bMid : ℝ) :
    0 ≤ (edgeWaveSpeeds g η ε T k uL uR bMid).1 :=
  localSpeedIn_nonneg _ _ _ _ _ _ _ _

/-- The outward edge wave speed `(edgeWaveSpeeds ...).2` is nonnegative. -/
theorem edgeWaveSpeeds_snd_nonneg (g η ε : ℝ)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : Fin 3)
    (uL uR : Fin 3 → ℝ) (bMid : ℝ) :
    0 ≤ (edgeWaveSpeeds g η ε T k uL uR bMid).2 :=
  localSpeedOut_nonneg _ _ _ _ _ _ _ _

/-- The sum of inward and outward edge wave speeds is strictly positive when `0 < g` and the left
reconstructed water depth `uL 0 - bMid` is strictly positive. -/
theorem edgeWaveSpeeds_fst_add_snd_pos {g η ε : ℝ}
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {k : Fin 3}
    {uL uR : Fin 3 → ℝ} {bMid : ℝ} (hg : 0 < g) (hh : 0 < uL 0 - bMid) :
    0 < (edgeWaveSpeeds g η ε T k uL uR bMid).1 + (edgeWaveSpeeds g η ε T k uL uR bMid).2 :=
  localSpeedIn_add_localSpeedOut_pos_of_left hg hh

/-- The sum of inward and outward edge wave speeds is strictly positive when `0 < g` and the right
reconstructed water depth `uR 0 - bMid` is strictly positive. -/
theorem edgeWaveSpeeds_fst_add_snd_pos_of_right {g η ε : ℝ}
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {k : Fin 3}
    {uL uR : Fin 3 → ℝ} {bMid : ℝ} (hg : 0 < g) (hh : 0 < uR 0 - bMid) :
    0 < (edgeWaveSpeeds g η ε T k uL uR bMid).1 + (edgeWaveSpeeds g η ε T k uL uR bMid).2 :=
  localSpeedIn_add_localSpeedOut_pos_of_right hg hh

end LocalWaveSpeeds

/-! ### 3. Central-Upwind Numerical Interface and Cell Fluxes -/

section CentralUpwindFlux

/-- Central-upwind numerical flux contribution across a single cell interface with unit outward
normal `n`, one-sided speeds `bIn` and `bOut`, left and right reconstructed states `uL` and `uR`,
and midpoint topography `bMid`. -/
noncomputable def cuEdgeFlux (g : ℝ) (n : EuclideanSpace ℝ (Fin 2)) (bIn bOut : ℝ)
    (uL uR : Fin 3 → ℝ) (bMid : ℝ) : Fin 3 → ℝ :=
  fun i ↦
    -(n 0 / (bIn + bOut)) * (bIn * swFluxF g uR bMid i + bOut * swFluxF g uL bMid i) -
      (n 1 / (bIn + bOut)) * (bIn * swFluxG g uR bMid i + bOut * swFluxG g uL bMid i) +
      (bIn * bOut / (bIn + bOut)) * (uR i - uL i)

/-- Definitional unfolding of `cuEdgeFlux`. -/
theorem cuEdgeFlux_def (g : ℝ) (n : EuclideanSpace ℝ (Fin 2)) (bIn bOut : ℝ)
    (uL uR : Fin 3 → ℝ) (bMid : ℝ) :
    cuEdgeFlux g n bIn bOut uL uR bMid =
      fun i ↦
        -(n 0 / (bIn + bOut)) * (bIn * swFluxF g uR bMid i + bOut * swFluxF g uL bMid i) -
          (n 1 / (bIn + bOut)) * (bIn * swFluxG g uR bMid i + bOut * swFluxG g uL bMid i) +
          (bIn * bOut / (bIn + bOut)) * (uR i - uL i) := by
  rfl

/-- Component evaluation of `cuEdgeFlux`. -/
@[simp]
theorem cuEdgeFlux_apply (g : ℝ) (n : EuclideanSpace ℝ (Fin 2)) (bIn bOut : ℝ)
    (uL uR : Fin 3 → ℝ) (bMid : ℝ) (i : Fin 3) :
    cuEdgeFlux g n bIn bOut uL uR bMid i =
      -(n 0 / (bIn + bOut)) * (bIn * swFluxF g uR bMid i + bOut * swFluxF g uL bMid i) -
        (n 1 / (bIn + bOut)) * (bIn * swFluxG g uR bMid i + bOut * swFluxG g uL bMid i) +
        (bIn * bOut / (bIn + bOut)) * (uR i - uL i) := by
  rfl

/-- Consistency of `cuEdgeFlux`: when left and right interface states agree (`uR = uL`) and
`bIn + bOut ≠ 0`, the numerical flux reduces to the negative physical normal flux. -/
theorem cuEdgeFlux_of_eq {g : ℝ} {n : EuclideanSpace ℝ (Fin 2)} {bIn bOut : ℝ}
    {uL : Fin 3 → ℝ} {bMid : ℝ} (hb : bIn + bOut ≠ 0) (i : Fin 3) :
    cuEdgeFlux g n bIn bOut uL uL bMid i =
      -(n 0 * swFluxF g uL bMid i + n 1 * swFluxG g uL bMid i) := by
  rw [cuEdgeFlux_apply]
  field_simp [hb]
  ring

/-- Cell-averaged central-upwind numerical flux divergence operator over a triangular cell `T`. -/
noncomputable def cuCellFlux (g : ℝ) (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (bIn bOut : Fin 3 → ℝ) (uL uR : Fin 3 → Fin 3 → ℝ) (bMid : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦
    (FiniteElement.triangleArea T)⁻¹ *
      ∑ k : Fin 3,
        FiniteElement.oppositeEdgeLength T k *
          cuEdgeFlux g (FiniteElement.oppositeUnitOutwardNormal T k) (bIn k) (bOut k)
            (uL k) (uR k) (bMid k) i

/-- Definitional unfolding of `cuCellFlux`. -/
theorem cuCellFlux_def (g : ℝ) (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (bIn bOut : Fin 3 → ℝ) (uL uR : Fin 3 → Fin 3 → ℝ) (bMid : Fin 3 → ℝ) :
    cuCellFlux g T bIn bOut uL uR bMid =
      fun i ↦
        (FiniteElement.triangleArea T)⁻¹ *
          ∑ k : Fin 3,
            FiniteElement.oppositeEdgeLength T k *
              cuEdgeFlux g (FiniteElement.oppositeUnitOutwardNormal T k) (bIn k) (bOut k)
                (uL k) (uR k) (bMid k) i := by
  rfl

/-- Component evaluation of `cuCellFlux`. -/
@[simp]
theorem cuCellFlux_apply (g : ℝ) (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (bIn bOut : Fin 3 → ℝ) (uL uR : Fin 3 → Fin 3 → ℝ) (bMid : Fin 3 → ℝ) (i : Fin 3) :
    cuCellFlux g T bIn bOut uL uR bMid i =
      (FiniteElement.triangleArea T)⁻¹ *
        ∑ k : Fin 3,
          FiniteElement.oppositeEdgeLength T k *
            cuEdgeFlux g (FiniteElement.oppositeUnitOutwardNormal T k) (bIn k) (bOut k)
              (uL k) (uR k) (bMid k) i := by
  rfl

/-- When the reconstructed states are continuous across all three edges (`uR k = uL k`) and
`bIn k + bOut k ≠ 0`, `cuCellFlux` reduces to the negative boundary sum of physical normal fluxes.
-/
theorem cuCellFlux_eq_neg_sum_of_eq {g : ℝ}
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {bIn bOut : Fin 3 → ℝ} {uL uR : Fin 3 → Fin 3 → ℝ} {bMid : Fin 3 → ℝ}
    (hu : ∀ k : Fin 3, uR k = uL k) (hb : ∀ k : Fin 3, bIn k + bOut k ≠ 0) (i : Fin 3) :
    cuCellFlux g T bIn bOut uL uR bMid i =
      -(FiniteElement.triangleArea T)⁻¹ *
        ∑ k : Fin 3,
          FiniteElement.oppositeEdgeLength T k *
            (FiniteElement.oppositeUnitOutwardNormal T k 0 * swFluxF g (uL k) (bMid k) i +
              FiniteElement.oppositeUnitOutwardNormal T k 1 * swFluxG g (uL k) (bMid k) i) := by
  rw [cuCellFlux_apply]
  have hterm :
      ∀ k : Fin 3,
        FiniteElement.oppositeEdgeLength T k *
            cuEdgeFlux g (FiniteElement.oppositeUnitOutwardNormal T k) (bIn k) (bOut k)
              (uL k) (uR k) (bMid k) i =
          -(FiniteElement.oppositeEdgeLength T k *
            (FiniteElement.oppositeUnitOutwardNormal T k 0 * swFluxF g (uL k) (bMid k) i +
              FiniteElement.oppositeUnitOutwardNormal T k 1 * swFluxG g (uL k) (bMid k) i)) := by
    intro k
    rw [hu k, cuEdgeFlux_of_eq (hb k) i, mul_neg]
  simp_rw [hterm, Finset.sum_neg_distrib, mul_neg, neg_mul]

/-- Free-stream preservation for `cuCellFlux`: if interface states are continuous across all three
edges, `bIn k + bOut k ≠ 0`, and the `i`-th components of the physical fluxes `F` and `G` are
constant across the three edges, then the `i`-th component of `cuCellFlux` vanishes. -/
theorem cuCellFlux_eq_zero_of_const {g : ℝ}
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {bIn bOut : Fin 3 → ℝ} {uL uR : Fin 3 → Fin 3 → ℝ} {bMid : Fin 3 → ℝ}
    {i : Fin 3} {cF cG : ℝ}
    (hu : ∀ k : Fin 3, uR k = uL k) (hb : ∀ k : Fin 3, bIn k + bOut k ≠ 0)
    (hF : ∀ k : Fin 3, swFluxF g (uL k) (bMid k) i = cF)
    (hG : ∀ k : Fin 3, swFluxG g (uL k) (bMid k) i = cG) :
    cuCellFlux g T bIn bOut uL uR bMid i = 0 := by
  rw [cuCellFlux_eq_neg_sum_of_eq hu hb i]
  have hsum :
      ∑ k : Fin 3,
        FiniteElement.oppositeEdgeLength T k *
          (FiniteElement.oppositeUnitOutwardNormal T k 0 * swFluxF g (uL k) (bMid k) i +
            FiniteElement.oppositeUnitOutwardNormal T k 1 * swFluxG g (uL k) (bMid k) i) = 0 := by
    have hrewrite :
        ∀ k : Fin 3,
          FiniteElement.oppositeEdgeLength T k *
            (FiniteElement.oppositeUnitOutwardNormal T k 0 * swFluxF g (uL k) (bMid k) i +
              FiniteElement.oppositeUnitOutwardNormal T k 1 * swFluxG g (uL k) (bMid k) i) =
            (FiniteElement.oppositeEdgeLength T k *
              FiniteElement.oppositeUnitOutwardNormal T k 0) * cF +
            (FiniteElement.oppositeEdgeLength T k *
              FiniteElement.oppositeUnitOutwardNormal T k 1) * cG := by
      intro k
      rw [hF k, hG k]
      ring
    simp_rw [hrewrite, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_edgeLength_mul_normal_x T, sum_edgeLength_mul_normal_y T]
    ring
  rw [hsum, mul_zero]

end CentralUpwindFlux

/-! ### 4. Well-Balanced Topography Source Discretization -/

section TopographySource

/-- Well-balanced cell-averaged discretization of the bottom topography source term on triangle `T`
using midpoint elevations `wMid` and `bMid`, cell averages `wBar` and `bBar`, and reconstructed
free-surface gradient components `(wx, wy)`. -/
noncomputable def wbTopoSource (g : ℝ) (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (wMid bMid : Fin 3 → ℝ) (wBar bBar wx wy : ℝ) : Fin 3 → ℝ :=
  ![0,
    (2 * FiniteElement.triangleArea T)⁻¹ *
      (∑ k : Fin 3,
        g * FiniteElement.oppositeEdgeLength T k * (bMid k - wMid k) ^ 2 *
          FiniteElement.oppositeUnitOutwardNormal T k 0) +
      g * wx * (bBar - wBar),
    (2 * FiniteElement.triangleArea T)⁻¹ *
      (∑ k : Fin 3,
        g * FiniteElement.oppositeEdgeLength T k * (bMid k - wMid k) ^ 2 *
          FiniteElement.oppositeUnitOutwardNormal T k 1) +
      g * wy * (bBar - wBar)]

/-- Definitional unfolding of `wbTopoSource`. -/
theorem wbTopoSource_def (g : ℝ) (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (wMid bMid : Fin 3 → ℝ) (wBar bBar wx wy : ℝ) :
    wbTopoSource g T wMid bMid wBar bBar wx wy =
      ![0,
        (2 * FiniteElement.triangleArea T)⁻¹ *
          (∑ k : Fin 3,
            g * FiniteElement.oppositeEdgeLength T k * (bMid k - wMid k) ^ 2 *
              FiniteElement.oppositeUnitOutwardNormal T k 0) +
          g * wx * (bBar - wBar),
        (2 * FiniteElement.triangleArea T)⁻¹ *
          (∑ k : Fin 3,
            g * FiniteElement.oppositeEdgeLength T k * (bMid k - wMid k) ^ 2 *
              FiniteElement.oppositeUnitOutwardNormal T k 1) +
          g * wy * (bBar - wBar)] := by
  rfl

/-- First (mass) component of `wbTopoSource`. -/
@[simp]
theorem wbTopoSource_zero (g : ℝ) (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (wMid bMid : Fin 3 → ℝ) (wBar bBar wx wy : ℝ) :
    wbTopoSource g T wMid bMid wBar bBar wx wy 0 = 0 := by rfl

/-- Second (`x`-momentum) component of `wbTopoSource`. -/
@[simp]
theorem wbTopoSource_one (g : ℝ) (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (wMid bMid : Fin 3 → ℝ) (wBar bBar wx wy : ℝ) :
    wbTopoSource g T wMid bMid wBar bBar wx wy 1 =
      (2 * FiniteElement.triangleArea T)⁻¹ *
        (∑ k : Fin 3,
          g * FiniteElement.oppositeEdgeLength T k * (bMid k - wMid k) ^ 2 *
            FiniteElement.oppositeUnitOutwardNormal T k 0) +
        g * wx * (bBar - wBar) := by
  rfl

/-- Third (`y`-momentum) component of `wbTopoSource`. -/
@[simp]
theorem wbTopoSource_two (g : ℝ) (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (wMid bMid : Fin 3 → ℝ) (wBar bBar wx wy : ℝ) :
    wbTopoSource g T wMid bMid wBar bBar wx wy 2 =
      (2 * FiniteElement.triangleArea T)⁻¹ *
        (∑ k : Fin 3,
          g * FiniteElement.oppositeEdgeLength T k * (bMid k - wMid k) ^ 2 *
            FiniteElement.oppositeUnitOutwardNormal T k 1) +
        g * wy * (bBar - wBar) := by
  rfl

/-- For a constant water depth `h₀` at all three edge midpoints and at the cell average, the
boundary quadrature sums in `wbTopoSource` cancel by outward-normal closure, leaving
`![0, -g * wx * h₀, -g * wy * h₀]`. -/
theorem wbTopoSource_of_const_depth {g : ℝ}
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {wMid bMid : Fin 3 → ℝ} {wBar bBar wx wy h₀ : ℝ}
    (hMid : ∀ k : Fin 3, wMid k - bMid k = h₀) (hBar : wBar - bBar = h₀) :
    wbTopoSource g T wMid bMid wBar bBar wx wy = ![0, -g * wx * h₀, -g * wy * h₀] := by
  have hsq : ∀ k : Fin 3, (bMid k - wMid k) ^ 2 = h₀ ^ 2 := by
    intro k
    have hk : bMid k - wMid k = -h₀ := by linarith [hMid k]
    rw [hk, neg_sq]
  have hbw : bBar - wBar = -h₀ := by linarith
  have hsumX :
      ∑ k : Fin 3,
        g * FiniteElement.oppositeEdgeLength T k * (bMid k - wMid k) ^ 2 *
          FiniteElement.oppositeUnitOutwardNormal T k 0 = 0 := by
    have hrw :
        ∀ k : Fin 3,
          g * FiniteElement.oppositeEdgeLength T k * (bMid k - wMid k) ^ 2 *
            FiniteElement.oppositeUnitOutwardNormal T k 0 =
          (g * h₀ ^ 2) *
            (FiniteElement.oppositeEdgeLength T k *
              FiniteElement.oppositeUnitOutwardNormal T k 0) := by
      intro k
      rw [hsq k]
      ring
    simp_rw [hrw, ← Finset.mul_sum, sum_edgeLength_mul_normal_x T, mul_zero]
  have hsumY :
      ∑ k : Fin 3,
        g * FiniteElement.oppositeEdgeLength T k * (bMid k - wMid k) ^ 2 *
          FiniteElement.oppositeUnitOutwardNormal T k 1 = 0 := by
    have hrw :
        ∀ k : Fin 3,
          g * FiniteElement.oppositeEdgeLength T k * (bMid k - wMid k) ^ 2 *
            FiniteElement.oppositeUnitOutwardNormal T k 1 =
          (g * h₀ ^ 2) *
            (FiniteElement.oppositeEdgeLength T k *
              FiniteElement.oppositeUnitOutwardNormal T k 1) := by
      intro k
      rw [hsq k]
      ring
    simp_rw [hrw, ← Finset.mul_sum, sum_edgeLength_mul_normal_y T, mul_zero]
  ext i
  match i with
  | 0 => simp
  | 1 =>
    simp only [wbTopoSource_one, Matrix.cons_val_one, Matrix.cons_val_zero, hsumX, hbw, mul_zero,
      zero_add]
    ring
  | 2 =>
    simp only [wbTopoSource_two, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hsumY,
      hbw, mul_zero, zero_add]
    ring

end TopographySource

/-! ### 5. Semi-Implicit Manning Bed Friction Discretization -/

section SemiImplicitFriction

/-- Undesingularized semi-implicit Manning bed friction factor
`(g * n_f ^ 2 / 2) * (√(qxBar ^ 2 + qyBar ^ 2) / hBar ^ (7 / 3))`. -/
noncomputable def frictionFactor (g n_f hBar qxBar qyBar : ℝ) : ℝ :=
  (g * n_f ^ 2 / 2) * (Real.sqrt (qxBar ^ 2 + qyBar ^ 2) / hBar ^ ((7 : ℝ) / 3))

/-- Definitional unfolding of `frictionFactor`. -/
theorem frictionFactor_def (g n_f hBar qxBar qyBar : ℝ) :
    frictionFactor g n_f hBar qxBar qyBar =
      (g * n_f ^ 2 / 2) * (Real.sqrt (qxBar ^ 2 + qyBar ^ 2) / hBar ^ ((7 : ℝ) / 3)) := by
  rfl

/-- Desingularized semi-implicit Manning bed friction factor
`(g * n_f ^ 2 / 2) * (hBar ^ (5 / 3) * √(qxBar ^ 2 + qyBar ^ 2) / (hBar ^ 4 + max (hBar ^ 4) ε))`.
-/
noncomputable def desingFrictionFactor (g n_f ε hBar qxBar qyBar : ℝ) : ℝ :=
  (g * n_f ^ 2 / 2) *
    (hBar ^ ((5 : ℝ) / 3) * Real.sqrt (qxBar ^ 2 + qyBar ^ 2) /
      (hBar ^ 4 + max (hBar ^ 4) ε))

/-- Definitional unfolding of `desingFrictionFactor`. -/
theorem desingFrictionFactor_def (g n_f ε hBar qxBar qyBar : ℝ) :
    desingFrictionFactor g n_f ε hBar qxBar qyBar =
      (g * n_f ^ 2 / 2) *
        (hBar ^ ((5 : ℝ) / 3) * Real.sqrt (qxBar ^ 2 + qyBar ^ 2) /
          (hBar ^ 4 + max (hBar ^ 4) ε)) := by
  rfl

/-- Semi-implicit bed friction source vector `![0, -Φ * (uOld 1 + uNew 1), -Φ * (uOld 2 + uNew 2)]`.
-/
def semiImplicitFriction (Φ : ℝ) (uOld uNew : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![0, -Φ * (uOld 1 + uNew 1), -Φ * (uOld 2 + uNew 2)]

/-- Definitional unfolding of `semiImplicitFriction`. -/
theorem semiImplicitFriction_def (Φ : ℝ) (uOld uNew : Fin 3 → ℝ) :
    semiImplicitFriction Φ uOld uNew =
      ![0, -Φ * (uOld 1 + uNew 1), -Φ * (uOld 2 + uNew 2)] := by
  rfl

/-- First (mass) component of `semiImplicitFriction`. -/
@[simp]
theorem semiImplicitFriction_zero (Φ : ℝ) (uOld uNew : Fin 3 → ℝ) :
    semiImplicitFriction Φ uOld uNew 0 = 0 := by rfl

/-- Second (`x`-momentum) component of `semiImplicitFriction`. -/
@[simp]
theorem semiImplicitFriction_one (Φ : ℝ) (uOld uNew : Fin 3 → ℝ) :
    semiImplicitFriction Φ uOld uNew 1 = -Φ * (uOld 1 + uNew 1) := by rfl

/-- Third (`y`-momentum) component of `semiImplicitFriction`. -/
@[simp]
theorem semiImplicitFriction_two (Φ : ℝ) (uOld uNew : Fin 3 → ℝ) :
    semiImplicitFriction Φ uOld uNew 2 = -Φ * (uOld 2 + uNew 2) := by rfl

/-- When the friction factor is zero, `semiImplicitFriction` vanishes identically. -/
@[simp]
theorem semiImplicitFriction_zero_factor (uOld uNew : Fin 3 → ℝ) :
    semiImplicitFriction 0 uOld uNew = 0 := by
  ext i
  match i with
  | 0 => simp
  | 1 => simp
  | 2 => simp

/-- `frictionFactor` is nonnegative for nonnegative gravity and water depth. -/
theorem frictionFactor_nonneg {g n_f hBar qxBar qyBar : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ hBar) :
    0 ≤ frictionFactor g n_f hBar qxBar qyBar := by
  rw [frictionFactor_def]
  exact mul_nonneg (by positivity)
    (div_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hh _))

/-- The semi-implicit Euler denominator `1 + dt * frictionFactor ...` is strictly positive for
nonnegative gravity, time step, and water depth. -/
theorem one_add_dt_mul_frictionFactor_pos {g n_f dt hBar qxBar qyBar : ℝ}
    (hg : 0 ≤ g) (hdt : 0 ≤ dt) (hh : 0 ≤ hBar) :
    0 < 1 + dt * frictionFactor g n_f hBar qxBar qyBar := by
  have hmul : 0 ≤ dt * frictionFactor g n_f hBar qxBar qyBar :=
    mul_nonneg hdt (frictionFactor_nonneg hg hh)
  linarith

/-- At zero discharge `(0, 0)`, `frictionFactor` vanishes. -/
@[simp]
theorem frictionFactor_zero_discharge (g n_f hBar : ℝ) :
    frictionFactor g n_f hBar 0 0 = 0 := by
  rw [frictionFactor_def]
  simp

/-- `desingFrictionFactor` is nonnegative for nonnegative gravity and water depth. -/
theorem desingFrictionFactor_nonneg {g n_f ε hBar qxBar qyBar : ℝ}
    (hg : 0 ≤ g) (hh : 0 ≤ hBar) :
    0 ≤ desingFrictionFactor g n_f ε hBar qxBar qyBar := by
  rw [desingFrictionFactor_def]
  have hden : 0 ≤ hBar ^ 4 + max (hBar ^ 4) ε :=
    add_nonneg (by positivity) (le_trans (by positivity) (le_max_left _ _))
  exact mul_nonneg (by positivity)
    (div_nonneg (mul_nonneg (Real.rpow_nonneg hh _) (Real.sqrt_nonneg _)) hden)

/-- The semi-implicit Euler denominator `1 + dt * desingFrictionFactor ...` is strictly positive for
nonnegative gravity, time step, and water depth. -/
theorem one_add_dt_mul_desingFrictionFactor_pos {g n_f ε dt hBar qxBar qyBar : ℝ}
    (hg : 0 ≤ g) (hdt : 0 ≤ dt) (hh : 0 ≤ hBar) :
    0 < 1 + dt * desingFrictionFactor g n_f ε hBar qxBar qyBar := by
  have hmul : 0 ≤ dt * desingFrictionFactor g n_f ε hBar qxBar qyBar :=
    mul_nonneg hdt (desingFrictionFactor_nonneg hg hh)
  linarith

/-- At zero discharge `(0, 0)`, `desingFrictionFactor` vanishes. -/
@[simp]
theorem desingFrictionFactor_zero_discharge (g n_f ε hBar : ℝ) :
    desingFrictionFactor g n_f ε hBar 0 0 = 0 := by
  rw [desingFrictionFactor_def]
  simp

/-- In the wet regime `0 < hBar` with `ε ≤ hBar ^ 4`, the desingularized friction factor equals
exactly half of the undesingularized friction factor. -/
theorem desingFrictionFactor_eq_half_frictionFactor {g n_f ε hBar qxBar qyBar : ℝ}
    (hh : 0 < hBar) (hε : ε ≤ hBar ^ 4) :
    desingFrictionFactor g n_f ε hBar qxBar qyBar =
      (1 / 2) * frictionFactor g n_f hBar qxBar qyBar := by
  rw [desingFrictionFactor_def, frictionFactor_def, max_eq_left hε]
  have hrpow : hBar ^ ((5 : ℝ) / 3) * hBar ^ ((7 : ℝ) / 3) = hBar ^ (4 : ℕ) := by
    rw [← Real.rpow_add hh]
    norm_num
  have h5 : hBar ^ ((5 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
  have h7 : hBar ^ ((7 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
  have h4 : hBar ^ (4 : ℕ) + hBar ^ (4 : ℕ) =
      2 * (hBar ^ ((5 : ℝ) / 3) * hBar ^ ((7 : ℝ) / 3)) := by
    rw [hrpow]
    ring
  rw [h4]
  field_simp [h5, h7]

end SemiImplicitFriction

/-! ### 6. Semi-Discrete Right-Hand Side and Semi-Implicit Euler Update -/

section TimeDiscretization

/-- Semi-discrete right-hand side `flux + topoSrc + fricSrc` of the central-upwind finite-volume
scheme. -/
def semiDiscreteRhs (flux topoSrc fricSrc : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ flux i + topoSrc i + fricSrc i

/-- Definitional unfolding of `semiDiscreteRhs`. -/
theorem semiDiscreteRhs_def (flux topoSrc fricSrc : Fin 3 → ℝ) :
    semiDiscreteRhs flux topoSrc fricSrc = fun i ↦ flux i + topoSrc i + fricSrc i := by
  rfl

/-- Component evaluation of `semiDiscreteRhs`. -/
@[simp]
theorem semiDiscreteRhs_apply (flux topoSrc fricSrc : Fin 3 → ℝ) (i : Fin 3) :
    semiDiscreteRhs flux topoSrc fricSrc i = flux i + topoSrc i + fricSrc i := by
  rfl

/-- Explicit closed-form semi-implicit forward Euler update for a single cell with time step `dt`,
friction factor `Φ`, previous cell average `uOld`, cell flux `flux`, and topography source
`topoSrc`. -/
noncomputable def eulerStep (dt Φ : ℝ) (uOld flux topoSrc : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![uOld 0 + dt * (flux 0 + topoSrc 0),
    (uOld 1 * (1 - dt * Φ) + dt * flux 1 + dt * topoSrc 1) / (1 + dt * Φ),
    (uOld 2 * (1 - dt * Φ) + dt * flux 2 + dt * topoSrc 2) / (1 + dt * Φ)]

/-- Definitional unfolding of `eulerStep`. -/
theorem eulerStep_def (dt Φ : ℝ) (uOld flux topoSrc : Fin 3 → ℝ) :
    eulerStep dt Φ uOld flux topoSrc =
      ![uOld 0 + dt * (flux 0 + topoSrc 0),
        (uOld 1 * (1 - dt * Φ) + dt * flux 1 + dt * topoSrc 1) / (1 + dt * Φ),
        (uOld 2 * (1 - dt * Φ) + dt * flux 2 + dt * topoSrc 2) / (1 + dt * Φ)] := by
  rfl

/-- First (free-surface elevation) component of `eulerStep`. -/
@[simp]
theorem eulerStep_zero (dt Φ : ℝ) (uOld flux topoSrc : Fin 3 → ℝ) :
    eulerStep dt Φ uOld flux topoSrc 0 = uOld 0 + dt * (flux 0 + topoSrc 0) := by
  rfl

/-- Second (`x`-discharge) component of `eulerStep`. -/
@[simp]
theorem eulerStep_one (dt Φ : ℝ) (uOld flux topoSrc : Fin 3 → ℝ) :
    eulerStep dt Φ uOld flux topoSrc 1 =
      (uOld 1 * (1 - dt * Φ) + dt * flux 1 + dt * topoSrc 1) / (1 + dt * Φ) := by
  rfl

/-- Third (`y`-discharge) component of `eulerStep`. -/
@[simp]
theorem eulerStep_two (dt Φ : ℝ) (uOld flux topoSrc : Fin 3 → ℝ) :
    eulerStep dt Φ uOld flux topoSrc 2 =
      (uOld 2 * (1 - dt * Φ) + dt * flux 2 + dt * topoSrc 2) / (1 + dt * Φ) := by
  rfl

/-- Equivalence between the closed-form update `eulerStep` and the semi-implicit forward Euler
discretization of the semi-discrete scheme whenever `1 + dt * Φ ≠ 0`. -/
theorem eulerStep_iff_implicit_eq {dt Φ : ℝ} {uOld uNew flux topoSrc : Fin 3 → ℝ}
    (hden : 1 + dt * Φ ≠ 0) :
    uNew = eulerStep dt Φ uOld flux topoSrc ↔
      ∀ i : Fin 3,
        uNew i =
          uOld i + dt * semiDiscreteRhs flux topoSrc (semiImplicitFriction Φ uOld uNew) i := by
  constructor
  · rintro rfl i
    match i with
    | 0 => simp
    | 1 =>
      simp only [eulerStep_one, semiDiscreteRhs_apply, semiImplicitFriction_one]
      field_simp [hden]
      ring
    | 2 =>
      simp only [eulerStep_two, semiDiscreteRhs_apply, semiImplicitFriction_two]
      field_simp [hden]
      ring
  · intro h
    ext i
    match i with
    | 0 =>
      have h0 := h 0
      simpa using h0
    | 1 =>
      have h1 := h 1
      simp only [semiDiscreteRhs_apply, semiImplicitFriction_one] at h1
      rw [eulerStep_one, eq_div_iff hden]
      linear_combination h1
    | 2 =>
      have h2 := h 2
      simp only [semiDiscreteRhs_apply, semiImplicitFriction_two] at h2
      rw [eulerStep_two, eq_div_iff hden]
      linear_combination h2

end TimeDiscretization

end

end Papers.arxiv_2210_01499
