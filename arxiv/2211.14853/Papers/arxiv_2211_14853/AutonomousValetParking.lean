module

/- Source paper attribution (adapted work):
   Creators: Jean Pierre Allamaa, Panagiotis Patrinos, Herman Van der Auweraer, Tong Duy Son.
   Title: Safety Envelope for Orthogonal Collocation Methods in Embedded Optimal Control.
   Source: arXiv:2211.14853 (v2) (https://arxiv.org/abs/2211.14853).
   Copyright: Copyright (c) 2022 Jean Pierre Allamaa, Panagiotis Patrinos,
     Herman Van der Auweraer, Tong Duy Son.
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
     legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
   Warranty disclaimer: The source is provided as-is without warranties (CC BY 4.0 Section 5).
   Modifications: This Lean 4 module is an AI-generated formalization adapted from the source.
   Non-endorsement: No endorsement by the original authors or arXiv is implied. -/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2211_14853.SafetyEnvelope

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Autonomous Valet Parking NMPC and Curvilinear Single-Track SOCSE Formulation

Formalization of Section 5.1 of Allamaa, Patrinos, Van der Auweraer, and Son,
*Safety Envelope for Orthogonal Collocation Methods in Embedded Optimal Control*
(`arXiv:2211.14853v2`):

1. **Curvilinear error-frame transformation and Frenet–Serret kinematics**: error coordinates
   `curvilinearW`, `curvilinearTheta` and exact derivation of the
   curvilinear ODEs `ẇ`, `ṡ`, `θ̇` from Cartesian vehicle kinematics along an arc-length
   parameterized reference curve (`hasDerivAt_curvilinearError_of_cartesian`).
2. **3-DoF dynamic single-track vehicle model and dynamic–kinematic blending**: 10-state dynamics
   `avpDynamicRHS` augmented with input rates `u = [ṫ_r, δ̇]`,
   velocity-dependent blended dynamics `avpFusedRHS`, and track-limit singularity-freeness
   (`avp_curvilinear_singularity_free_of_box`).
3. **NMPC quadratic and parking-blended stage costs**: time-varying-reference
   `avpQuadraticStageCost`, exponential parking-distance blending `avpParkingWeight` and
   `avpParkingCost`, `avpFullStageCost`, `avpSOCSENLPCost`, nonnegativity, strict positivity under
   `R.PosDef`, and convexity under `Q.PosSemidef` and `R.PosSemidef`
   (`avpQuadraticStageCost_convex`).
4. **AVP SOCSE continuous-time track safety and intended-domain witness**: specialization of
   `isSOCSEFeasible_continuous_safety` to the AVP OCP (`avp_socse_track_safety_and_cost_nonneg`)
   and a concrete non-degenerate 10-state vehicle maneuver witness
   (`exists_avp_socse_feasible_witness`).

## Main declarations

- `avpVx`, `avpVy`, `avpR`, `avpS`, `avpW`, `avpTheta`, `avpWp`, `avpThetap`, `avpDelta`, `avpTr`,
  `avpTrDot`, `avpDeltaDot`.
- `curvilinearW`, `curvilinearTheta`, `hasDerivAt_curvilinearError_of_cartesian`,
  `exists_curvilinearError_curved_track_witness`.
- `avpDynamicRHS`, `avpFusedRHS`, `avpFusedRHS_one`, `avpFusedRHS_zero`, `avpFusedRHS_eq_of_eq`,
  `avp_curvilinear_singularity_free_of_box`.
- `avpQuadraticStageCost`, `avpParkingWeight`, `avpParkingCost`, `avpFullStageCost`,
  `avpSOCSENLPCost`, `avpSOCSENLPCost_eq_lglQuadrature`,
  `avpSOCSENLPCost_eq_socseNLPCost_of_const`, `avpQuadraticStageCost_nonneg`,
  `avpQuadraticStageCost_pos_of_control_ne_zero`, `avpQuadraticStageCost_convex`,
  `avpParkingWeight_mem_Icc`, `avpParkingCost_nonneg`, `avpFullStageCost_nonneg`.
- `avp_socse_track_safety_and_cost_nonneg`, `exists_avp_socse_feasible_witness`.

## Source correspondence

From `ecc23_safetyenvelopecollocation.tex` (`arXiv:2211.14853v2`, Section 5.1):
- Section 5.1 prose (`ecc23_safetyenvelopecollocation.tex:382`): `curvilinearW`,
  `curvilinearTheta`, `hasDerivAt_curvilinearError_of_cartesian`,
  `exists_curvilinearError_curved_track_witness`.
- Eq. (15) (`ecc23_safetyenvelopecollocation.tex:370-380`): `avpVx`–`avpTr`, `avpTrDot`,
  `avpDeltaDot`, `avpDynamicRHS`, `avp_curvilinear_singularity_free_of_box`.
- Eq. (16) (`ecc23_safetyenvelopecollocation.tex:400-403`): `avpFusedRHS`, `avpFusedRHS_one`,
  `avpFusedRHS_zero`, `avpFusedRHS_eq_of_eq`.
- Eq. (17) (`ecc23_safetyenvelopecollocation.tex:415-418`) and Section 5.1 parking cost:
  `avpQuadraticStageCost`, `avpParkingWeight`, `avpParkingCost`, `avpFullStageCost`,
  `avpSOCSENLPCost`, `avpQuadraticStageCost_nonneg`,
  `avpQuadraticStageCost_pos_of_control_ne_zero`, `avpQuadraticStageCost_convex`,
  `avpParkingWeight_mem_Icc`, `avpParkingCost_nonneg`, `avpFullStageCost_nonneg`.
- Section 5.1 SOCSE AVP OCP: `avp_socse_track_safety_and_cost_nonneg`,
  `exists_avp_socse_feasible_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2211_14853

noncomputable section

open Matrix NumericalAnalysis.DiscontinuousGalerkin NumericalAnalysis.SummationByParts Set

/-! ### 1. State and Control Coordinate Accessors -/

section Coordinates

/-- Longitudinal velocity `v_x` (component `0` of the 10-state AVP vector). -/
def avpVx (x : Fin 10 → ℝ) : ℝ := x 0
lemma avpVx_def (x : Fin 10 → ℝ) : avpVx x = x 0 := by rfl
@[simp, grind =] lemma avpVx_apply (x : Fin 10 → ℝ) : avpVx x = x 0 := by rfl

/-- Lateral velocity `v_y` (component `1` of the 10-state AVP vector). -/
def avpVy (x : Fin 10 → ℝ) : ℝ := x 1
lemma avpVy_def (x : Fin 10 → ℝ) : avpVy x = x 1 := by rfl
@[simp, grind =] lemma avpVy_apply (x : Fin 10 → ℝ) : avpVy x = x 1 := by rfl

/-- Yaw rate `r = ψ̇` (component `2` of the 10-state AVP vector). -/
def avpR (x : Fin 10 → ℝ) : ℝ := x 2
lemma avpR_def (x : Fin 10 → ℝ) : avpR x = x 2 := by rfl
@[simp, grind =] lemma avpR_apply (x : Fin 10 → ℝ) : avpR x = x 2 := by rfl

/-- Arc-length progress `s` along the reference centerline (component `3`). -/
def avpS (x : Fin 10 → ℝ) : ℝ := x 3
lemma avpS_def (x : Fin 10 → ℝ) : avpS x = x 3 := by rfl
@[simp, grind =] lemma avpS_apply (x : Fin 10 → ℝ) : avpS x = x 3 := by rfl

/-- Lateral deviation `w` from the reference centerline (component `4`). -/
def avpW (x : Fin 10 → ℝ) : ℝ := x 4
lemma avpW_def (x : Fin 10 → ℝ) : avpW x = x 4 := by rfl
@[simp, grind =] lemma avpW_apply (x : Fin 10 → ℝ) : avpW x = x 4 := by rfl

/-- Heading error `θ = ψ - ψ_c` relative to the reference centerline (component `5`). -/
def avpTheta (x : Fin 10 → ℝ) : ℝ := x 5
lemma avpTheta_def (x : Fin 10 → ℝ) : avpTheta x = x 5 := by rfl
@[simp, grind =] lemma avpTheta_apply (x : Fin 10 → ℝ) : avpTheta x = x 5 := by rfl

/-- Parking-spot lateral tracking error `w_p` (component `6`). -/
def avpWp (x : Fin 10 → ℝ) : ℝ := x 6
lemma avpWp_def (x : Fin 10 → ℝ) : avpWp x = x 6 := by rfl
@[simp, grind =] lemma avpWp_apply (x : Fin 10 → ℝ) : avpWp x = x 6 := by rfl

/-- Parking-spot heading tracking error `θ_p` (component `7`). -/
def avpThetap (x : Fin 10 → ℝ) : ℝ := x 7
lemma avpThetap_def (x : Fin 10 → ℝ) : avpThetap x = x 7 := by rfl
@[simp, grind =] lemma avpThetap_apply (x : Fin 10 → ℝ) : avpThetap x = x 7 := by rfl

/-- Steering angle `δ` (component `8` of the 10-state AVP vector). -/
def avpDelta (x : Fin 10 → ℝ) : ℝ := x 8
lemma avpDelta_def (x : Fin 10 → ℝ) : avpDelta x = x 8 := by rfl
@[simp, grind =] lemma avpDelta_apply (x : Fin 10 → ℝ) : avpDelta x = x 8 := by rfl

/-- Normalized throttle/brake acceleration `t_r` (component `9` of the 10-state AVP vector). -/
def avpTr (x : Fin 10 → ℝ) : ℝ := x 9
lemma avpTr_def (x : Fin 10 → ℝ) : avpTr x = x 9 := by rfl
@[simp, grind =] lemma avpTr_apply (x : Fin 10 → ℝ) : avpTr x = x 9 := by rfl

/-- Normalized throttle/brake rate input `ṫ_r` (component `0` of `u : Fin 2 → ℝ`). -/
def avpTrDot (u : Fin 2 → ℝ) : ℝ := u 0
lemma avpTrDot_def (u : Fin 2 → ℝ) : avpTrDot u = u 0 := by rfl
@[simp, grind =] lemma avpTrDot_apply (u : Fin 2 → ℝ) : avpTrDot u = u 0 := by rfl

/-- Steering rate input `δ̇` (component `1` of `u : Fin 2 → ℝ`). -/
def avpDeltaDot (u : Fin 2 → ℝ) : ℝ := u 1
lemma avpDeltaDot_def (u : Fin 2 → ℝ) : avpDeltaDot u = u 1 := by rfl
@[simp, grind =] lemma avpDeltaDot_apply (u : Fin 2 → ℝ) : avpDeltaDot u = u 1 := by rfl

end Coordinates

/-! ### 2. Curvilinear Error-Frame Kinematics -/

section CurvilinearKinematics

/-- Lateral deviation `w = (Y - Y_c) cos ψ_c - (X - X_c) sin ψ_c` in the curvilinear
reference frame. -/
def curvilinearW (X_c Y_c ψ_c X Y : ℝ) : ℝ :=
  (Y - Y_c) * Real.cos ψ_c - (X - X_c) * Real.sin ψ_c

lemma curvilinearW_def (X_c Y_c ψ_c X Y : ℝ) :
    curvilinearW X_c Y_c ψ_c X Y =
      (Y - Y_c) * Real.cos ψ_c - (X - X_c) * Real.sin ψ_c := by rfl

@[simp, grind =] lemma curvilinearW_apply (X_c Y_c ψ_c X Y : ℝ) :
    curvilinearW X_c Y_c ψ_c X Y =
      (Y - Y_c) * Real.cos ψ_c - (X - X_c) * Real.sin ψ_c := by rfl

/-- Heading error `θ = ψ - ψ_c` in the curvilinear reference frame. -/
def curvilinearTheta (ψ ψ_c : ℝ) : ℝ := ψ - ψ_c

lemma curvilinearTheta_def (ψ ψ_c : ℝ) : curvilinearTheta ψ ψ_c = ψ - ψ_c := by rfl

@[simp, grind =] lemma curvilinearTheta_apply (ψ ψ_c : ℝ) :
    curvilinearTheta ψ ψ_c = ψ - ψ_c := by rfl

/-- **Exact Frenet–Serret derivation of the curvilinear error-frame kinematics**:
if `(X(t), Y(t), ψ(t))` moves with body-frame velocities `(v_x, v_y)` and yaw rate `r`, and
projects orthogonally onto an arc-length parameterized reference path `(X_c(s), Y_c(s), ψ_c(s))`
with unit tangent `(cos ψ_c, sin ψ_c)` and curvature `dψ_c/ds = κ_c(s)`, then whenever
`1 - κ_c(s(t)) * w(t) ≠ 0`, the curvilinear coordinates `(s, w, θ)` satisfy:
1. `ẇ = v_x sin θ + v_y cos θ`,
2. `ṡ = (v_x cos θ - v_y sin θ) / (1 - κ_c(s) w)`,
3. `θ̇ = r - κ_c(s) ṡ`. -/
theorem hasDerivAt_curvilinearError_of_cartesian
    {X Y ψ X_c Y_c ψ_c s : ℝ → ℝ} {κ_c : ℝ → ℝ}
    {v_x v_y r sdot : ℝ} {t : ℝ}
    (hX : HasDerivAt X (v_x * Real.cos (ψ t) - v_y * Real.sin (ψ t)) t)
    (hY : HasDerivAt Y (v_x * Real.sin (ψ t) + v_y * Real.cos (ψ t)) t)
    (hψ : HasDerivAt ψ r t)
    (hs : HasDerivAt s sdot t)
    (hXc : HasDerivAt X_c (Real.cos (ψ_c (s t))) (s t))
    (hYc : HasDerivAt Y_c (Real.sin (ψ_c (s t))) (s t))
    (hψc : HasDerivAt ψ_c (κ_c (s t)) (s t))
    (horth : ∀ τ : ℝ, (X τ - X_c (s τ)) * Real.cos (ψ_c (s τ)) +
      (Y τ - Y_c (s τ)) * Real.sin (ψ_c (s τ)) = 0)
    (hns : 1 - κ_c (s t) * curvilinearW (X_c (s t)) (Y_c (s t)) (ψ_c (s t)) (X t) (Y t) ≠ 0) :
    let w : ℝ → ℝ := fun τ ↦ curvilinearW (X_c (s τ)) (Y_c (s τ)) (ψ_c (s τ)) (X τ) (Y τ)
    let θ : ℝ → ℝ := fun τ ↦ curvilinearTheta (ψ τ) (ψ_c (s τ))
    HasDerivAt w (v_x * Real.sin (θ t) + v_y * Real.cos (θ t)) t ∧
      sdot = (v_x * Real.cos (θ t) - v_y * Real.sin (θ t)) /
        (1 - κ_c (s t) * w t) ∧
      HasDerivAt θ (r - κ_c (s t) * sdot) t := by
  intro w θ
  have hXc_t : HasDerivAt (fun τ ↦ X_c (s τ)) (Real.cos (ψ_c (s t)) * sdot) t :=
    hXc.comp t hs
  have hYc_t : HasDerivAt (fun τ ↦ Y_c (s τ)) (Real.sin (ψ_c (s t)) * sdot) t :=
    hYc.comp t hs
  have hψc_t : HasDerivAt (fun τ ↦ ψ_c (s τ)) (κ_c (s t) * sdot) t :=
    hψc.comp t hs
  have hcos_t : HasDerivAt (fun τ ↦ Real.cos (ψ_c (s τ)))
      (-Real.sin (ψ_c (s t)) * (κ_c (s t) * sdot)) t :=
    hψc_t.cos
  have hsin_t : HasDerivAt (fun τ ↦ Real.sin (ψ_c (s τ)))
      (Real.cos (ψ_c (s t)) * (κ_c (s t) * sdot)) t :=
    hψc_t.sin
  have horth_t := horth t
  have hproj_deriv : HasDerivAt (fun τ ↦
      (X τ - X_c (s τ)) * Real.cos (ψ_c (s τ)) +
        (Y τ - Y_c (s τ)) * Real.sin (ψ_c (s τ))) 0 t := by
    have hconst : (fun τ ↦ (X τ - X_c (s τ)) * Real.cos (ψ_c (s τ)) +
        (Y τ - Y_c (s τ)) * Real.sin (ψ_c (s τ))) = fun _ ↦ (0 : ℝ) := funext horth
    rw [hconst]
    exact hasDerivAt_const t 0
  have hproj_calc := ((hX.fun_sub hXc_t).fun_mul hcos_t).fun_add ((hY.fun_sub hYc_t).fun_mul hsin_t)
  have hproj_zero := hproj_calc.unique hproj_deriv
  have hw_calc : HasDerivAt w
      ((v_x * Real.sin (ψ t) + v_y * Real.cos (ψ t) - Real.sin (ψ_c (s t)) * sdot) *
          Real.cos (ψ_c (s t)) +
        (Y t - Y_c (s t)) * (-Real.sin (ψ_c (s t)) * (κ_c (s t) * sdot)) -
        ((v_x * Real.cos (ψ t) - v_y * Real.sin (ψ t) - Real.cos (ψ_c (s t)) * sdot) *
            Real.sin (ψ_c (s t)) +
          (X t - X_c (s t)) * (Real.cos (ψ_c (s t)) * (κ_c (s t) * sdot)))) t := by
    simpa only [w, curvilinearW_def] using
      ((hY.fun_sub hYc_t).fun_mul hcos_t).fun_sub ((hX.fun_sub hXc_t).fun_mul hsin_t)
  have hsin_diff : Real.sin (θ t) =
      Real.sin (ψ t) * Real.cos (ψ_c (s t)) - Real.cos (ψ t) * Real.sin (ψ_c (s t)) := by
    simpa only [θ, curvilinearTheta_apply] using Real.sin_sub (ψ t) (ψ_c (s t))
  have hcos_diff : Real.cos (θ t) =
      Real.cos (ψ t) * Real.cos (ψ_c (s t)) + Real.sin (ψ t) * Real.sin (ψ_c (s t)) := by
    simpa only [θ, curvilinearTheta_apply] using Real.cos_sub (ψ t) (ψ_c (s t))
  have htrig_id : Real.cos (ψ_c (s t)) ^ 2 + Real.sin (ψ_c (s t)) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (ψ_c (s t))
  have hw_deriv : HasDerivAt w (v_x * Real.sin (θ t) + v_y * Real.cos (θ t)) t := by
    refine hw_calc.congr_deriv ?_
    rw [hsin_diff, hcos_diff]
    linear_combination -κ_c (s t) * sdot * horth_t
  have hsdot_mul : sdot * (1 - κ_c (s t) * w t) =
      v_x * Real.cos (θ t) - v_y * Real.sin (θ t) := by
    dsimp only [w]
    rw [curvilinearW_apply, hcos_diff, hsin_diff]
    linear_combination -hproj_zero - sdot * htrig_id
  refine ⟨hw_deriv, eq_div_of_mul_eq hns hsdot_mul, ?_⟩
  simpa only [θ, curvilinearTheta_def] using hψ.fun_sub hψc_t

/-- **Non-degenerate curved-track witness for `hasDerivAt_curvilinearError_of_cartesian`**:
on a circular reference centerline of radius $R = 10$ ($\kappa_c \equiv 1 / 10 \ne 0$,
$X_c(s) = 10 \sin(s / 10)$, $Y_c(s) = -10 \cos(s / 10)$, $\psi_c(s) = s / 10$) and a concentric
vehicle trajectory at constant lateral offset $w = 1$ ($X(t) = 9 \sin t$, $Y(t) = -9 \cos t$,
$\psi(t) = t$, $s(t) = 10 t$, $v_x = 9$, $v_y = 0$, $r = 1$, $\dot{s} = 10$), all hypotheses of
`hasDerivAt_curvilinearError_of_cartesian` hold at $t = 0$ with $1 - \kappa_c(s(0)) w(0) = 9 / 10
\ne 0$, $w(0) = 1$, $\theta(0) = 0$, yielding $\dot{w}(0) = 0$, $10 = 9 / (1 - (1 / 10) \cdot 1)$,
and $\dot{\theta}(0) = 0$. -/
theorem exists_curvilinearError_curved_track_witness :
    let X : ℝ → ℝ := fun t ↦ 9 * Real.sin t
    let Y : ℝ → ℝ := fun t ↦ -9 * Real.cos t
    let ψ : ℝ → ℝ := fun t ↦ t
    let X_c : ℝ → ℝ := fun s ↦ 10 * Real.sin (s / 10)
    let Y_c : ℝ → ℝ := fun s ↦ -10 * Real.cos (s / 10)
    let ψ_c : ℝ → ℝ := fun s ↦ s / 10
    let s : ℝ → ℝ := fun t ↦ 10 * t
    let κ_c : ℝ → ℝ := fun _ ↦ 1 / 10
    let w : ℝ → ℝ := fun τ ↦ curvilinearW (X_c (s τ)) (Y_c (s τ)) (ψ_c (s τ)) (X τ) (Y τ)
    let θ : ℝ → ℝ := fun τ ↦ curvilinearTheta (ψ τ) (ψ_c (s τ))
    κ_c (s 0) ≠ 0 ∧
      1 - κ_c (s 0) * w 0 = 9 / 10 ∧
      1 - κ_c (s 0) * w 0 ≠ 0 ∧
      w 0 = 1 ∧
      θ 0 = 0 ∧
      HasDerivAt w 0 0 ∧
      (10 : ℝ) = 9 / (1 - (1 / 10) * 1) ∧
      HasDerivAt θ 0 0 := by
  intro X Y ψ X_c Y_c ψ_c s κ_c w θ
  have hw0 : w 0 = 1 := by simp [w, curvilinearW_apply, X, Y, X_c, Y_c, ψ_c, s]; norm_num
  have hθ0 : θ 0 = 0 := by simp [θ, curvilinearTheta_apply, ψ, ψ_c, s]
  have hdenom : 1 - κ_c (s 0) * w 0 = 9 / 10 := by rw [hw0]; simp [κ_c]; norm_num
  have hns : 1 - κ_c (s 0) * curvilinearW (X_c (s 0)) (Y_c (s 0)) (ψ_c (s 0)) (X 0) (Y 0) ≠ 0 := by
    change 1 - κ_c (s 0) * w 0 ≠ 0; rw [hdenom]; norm_num
  have hXc : HasDerivAt X_c (Real.cos (ψ_c (s 0))) (s 0) := by
    refine (((Real.hasDerivAt_sin (s 0 / 10)).comp (s 0)
      ((hasDerivAt_id (s 0)).div_const 10)).const_mul 10).congr_deriv ?_
    simp only [ψ_c]; ring
  have hYc : HasDerivAt Y_c (Real.sin (ψ_c (s 0))) (s 0) := by
    refine (((Real.hasDerivAt_cos (s 0 / 10)).comp (s 0)
      ((hasDerivAt_id (s 0)).div_const 10)).const_mul (-10)).congr_deriv ?_
    simp only [ψ_c]; ring
  have horth : ∀ τ : ℝ, (X τ - X_c (s τ)) * Real.cos (ψ_c (s τ)) +
      (Y τ - Y_c (s τ)) * Real.sin (ψ_c (s τ)) = 0 := fun τ ↦ by
    have hdiv : (10 * τ) / 10 = τ := by ring
    simp only [X, Y, X_c, Y_c, ψ_c, s, hdiv]; ring
  obtain ⟨hw_deriv, hsdot_eq, hθ_deriv⟩ := hasDerivAt_curvilinearError_of_cartesian
    (by simpa [X, ψ] using (Real.hasDerivAt_sin 0).const_mul 9)
    (by simpa [Y, ψ] using (Real.hasDerivAt_cos 0).const_mul (-9))
    (hasDerivAt_id 0) (by simpa [s] using (hasDerivAt_id (0 : ℝ)).const_mul 10)
    hXc hYc (by simpa [ψ_c, κ_c] using (hasDerivAt_id (s 0)).div_const 10) horth hns
  refine ⟨by simp [κ_c], hdenom, hns, hw0, hθ0, ?_, ?_, ?_⟩
  · change HasDerivAt w (9 * Real.sin (θ 0) + 0 * Real.cos (θ 0)) 0 at hw_deriv
    simpa [hθ0] using hw_deriv
  · change (10 : ℝ) =
      (9 * Real.cos (θ 0) - 0 * Real.sin (θ 0)) / (1 - κ_c (s 0) * w 0) at hsdot_eq
    simpa [hθ0, hw0, κ_c] using hsdot_eq
  · change HasDerivAt θ (1 - κ_c (s 0) * 10) 0 at hθ_deriv
    exact hθ_deriv.congr_deriv (by simp [κ_c])

end CurvilinearKinematics

/-! ### 3. 3-DoF Dynamic Single-Track Model and Blended Dynamics -/

section SingleTrackDynamics

/-- 10-state 3-DoF dynamic single-track ODE right-hand side in the curvilinear error frame,
augmented with input rates `u = [ṫ_r, δ̇]` for states
`x = [v_x, v_y, r, s, w, θ, w_p, θ_p, δ, t_r]`. -/
def avpDynamicRHS (M I_z L_f L_r : ℝ) (κ_c : ℝ → ℝ)
    (F_xf F_xr F_yf F_yr F_res : (Fin 10 → ℝ) → ℝ)
    (x : Fin 10 → ℝ) (u : Fin 2 → ℝ) : Fin 10 → ℝ :=
  let v_x := avpVx x
  let v_y := avpVy x
  let r := avpR x
  let s := avpS x
  let w := avpW x
  let θ := avpTheta x
  let θ_p := avpThetap x
  let δ := avpDelta x
  let sdot := (v_x * Real.cos θ - v_y * Real.sin θ) / (1 - κ_c s * w)
  ![ (F_xf x * Real.cos δ + F_xr x - F_yf x * Real.sin δ - F_res x + M * r * v_y) / M,
     (F_xf x * Real.sin δ + F_yr x + F_yf x * Real.cos δ - M * r * v_x) / M,
     (L_f * (F_yf x * Real.cos δ + F_xf x * Real.sin δ) - L_r * F_yr x) / I_z,
     sdot,
     v_x * Real.sin θ + v_y * Real.cos θ,
     r - κ_c s * sdot,
     v_x * Real.sin θ_p + v_y * Real.cos θ_p,
     r,
     avpDeltaDot u,
     avpTrDot u ]

lemma avpDynamicRHS_def (M I_z L_f L_r : ℝ) (κ_c : ℝ → ℝ)
    (F_xf F_xr F_yf F_yr F_res : (Fin 10 → ℝ) → ℝ) :
    avpDynamicRHS M I_z L_f L_r κ_c F_xf F_xr F_yf F_yr F_res =
      fun x u ↦
        let v_x := avpVx x
        let v_y := avpVy x
        let r := avpR x
        let s := avpS x
        let w := avpW x
        let θ := avpTheta x
        let θ_p := avpThetap x
        let δ := avpDelta x
        let sdot := (v_x * Real.cos θ - v_y * Real.sin θ) / (1 - κ_c s * w)
        ![ (F_xf x * Real.cos δ + F_xr x - F_yf x * Real.sin δ - F_res x + M * r * v_y) / M,
           (F_xf x * Real.sin δ + F_yr x + F_yf x * Real.cos δ - M * r * v_x) / M,
           (L_f * (F_yf x * Real.cos δ + F_xf x * Real.sin δ) - L_r * F_yr x) / I_z,
           sdot,
           v_x * Real.sin θ + v_y * Real.cos θ,
           r - κ_c s * sdot,
           v_x * Real.sin θ_p + v_y * Real.cos θ_p,
           r,
           avpDeltaDot u,
           avpTrDot u ] := by rfl

@[simp, grind =] lemma avpDynamicRHS_apply (M I_z L_f L_r : ℝ) (κ_c : ℝ → ℝ)
    (F_xf F_xr F_yf F_yr F_res : (Fin 10 → ℝ) → ℝ) (x : Fin 10 → ℝ) (u : Fin 2 → ℝ) :
    avpDynamicRHS M I_z L_f L_r κ_c F_xf F_xr F_yf F_yr F_res x u =
      let v_x := avpVx x
      let v_y := avpVy x
      let r := avpR x
      let s := avpS x
      let w := avpW x
      let θ := avpTheta x
      let θ_p := avpThetap x
      let δ := avpDelta x
      let sdot := (v_x * Real.cos θ - v_y * Real.sin θ) / (1 - κ_c s * w)
      ![ (F_xf x * Real.cos δ + F_xr x - F_yf x * Real.sin δ - F_res x + M * r * v_y) / M,
         (F_xf x * Real.sin δ + F_yr x + F_yf x * Real.cos δ - M * r * v_x) / M,
         (L_f * (F_yf x * Real.cos δ + F_xf x * Real.sin δ) - L_r * F_yr x) / I_z,
         sdot,
         v_x * Real.sin θ + v_y * Real.cos θ,
         r - κ_c s * sdot,
         v_x * Real.sin θ_p + v_y * Real.cos θ_p,
         r,
         avpDeltaDot u,
         avpTrDot u ] := by rfl

/-- Fused dynamic–kinematic single-track model
`f(x, u) = λ(v_x) f_dyn(x, u) + (1 - λ(v_x)) f_kin(x, u)` with velocity-dependent
blending weight `lam : ℝ → ℝ` evaluated at `v_x = avpVx x` (switching between `0` and `1` m/s).
-/
def avpFusedRHS (lam : ℝ → ℝ)
    (f_dyn f_kin : (Fin 10 → ℝ) → (Fin 2 → ℝ) → (Fin 10 → ℝ))
    (x : Fin 10 → ℝ) (u : Fin 2 → ℝ) : Fin 10 → ℝ :=
  lam (avpVx x) • f_dyn x u + (1 - lam (avpVx x)) • f_kin x u

lemma avpFusedRHS_def (lam : ℝ → ℝ)
    (f_dyn f_kin : (Fin 10 → ℝ) → (Fin 2 → ℝ) → (Fin 10 → ℝ)) :
    avpFusedRHS lam f_dyn f_kin =
      fun x u ↦ lam (avpVx x) • f_dyn x u + (1 - lam (avpVx x)) • f_kin x u := by rfl

@[simp, grind =] lemma avpFusedRHS_apply (lam : ℝ → ℝ)
    (f_dyn f_kin : (Fin 10 → ℝ) → (Fin 2 → ℝ) → (Fin 10 → ℝ))
    (x : Fin 10 → ℝ) (u : Fin 2 → ℝ) :
    avpFusedRHS lam f_dyn f_kin x u =
      lam (avpVx x) • f_dyn x u + (1 - lam (avpVx x)) • f_kin x u := by rfl

/-- Wherever `λ(v_x) = 1` (high-speed dynamic regime), `avpFusedRHS` reduces to `f_dyn`. -/
theorem avpFusedRHS_one {lam : ℝ → ℝ}
    (f_dyn f_kin : (Fin 10 → ℝ) → (Fin 2 → ℝ) → (Fin 10 → ℝ))
    {x : Fin 10 → ℝ} (u : Fin 2 → ℝ) (hlam : lam (avpVx x) = 1) :
    avpFusedRHS lam f_dyn f_kin x u = f_dyn x u := by
  rw [avpFusedRHS_apply, hlam]
  simp

/-- Wherever `λ(v_x) = 0` (low-speed kinematic regime), `avpFusedRHS` reduces to `f_kin`. -/
theorem avpFusedRHS_zero {lam : ℝ → ℝ}
    (f_dyn f_kin : (Fin 10 → ℝ) → (Fin 2 → ℝ) → (Fin 10 → ℝ))
    {x : Fin 10 → ℝ} (u : Fin 2 → ℝ) (hlam : lam (avpVx x) = 0) :
    avpFusedRHS lam f_dyn f_kin x u = f_kin x u := by
  rw [avpFusedRHS_apply, hlam]
  simp

/-- Wherever `f_dyn` and `f_kin` agree, `avpFusedRHS lam f_dyn f_kin` is independent of `lam`. -/
theorem avpFusedRHS_eq_of_eq (lam : ℝ → ℝ)
    {f_dyn f_kin : (Fin 10 → ℝ) → (Fin 2 → ℝ) → (Fin 10 → ℝ)}
    {x : Fin 10 → ℝ} {u : Fin 2 → ℝ} (heq : f_dyn x u = f_kin x u) :
    avpFusedRHS lam f_dyn f_kin x u = f_dyn x u := by
  rw [avpFusedRHS_apply, ← heq, ← add_smul, add_sub_cancel, one_smul]

/-- **Track-limit singularity avoidance**: if `w ∈ [w_l, w_r]` and `|κ_c s| * max |w_l| |w_r| < 1`,
then `0 < 1 - κ_c s * w`, guarding the denominator in `avpDynamicRHS` and `ṡ`. -/
theorem avp_curvilinear_singularity_free_of_box {κ_s w w_l w_r : ℝ}
    (hw : w ∈ Set.Icc w_l w_r) (hbound : |κ_s| * max |w_l| |w_r| < 1) :
    0 < 1 - κ_s * w := by
  have hw_abs : |w| ≤ max |w_l| |w_r| := abs_le.mpr
    ⟨by linarith [neg_abs_le w_l, le_max_left |w_l| |w_r|, hw.1],
     by linarith [le_abs_self w_r, le_max_right |w_l| |w_r|, hw.2]⟩
  have hprod : |κ_s * w| < 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hw_abs (abs_nonneg κ_s)).trans_lt hbound
  linarith [(abs_lt.mp hprod).2]

end SingleTrackDynamics

/-! ### 4. NMPC Stage Cost and Parking Blending Objective -/

section StageCost

/-- Quadratic path-following NMPC stage cost at collocation time `τ` along time-varying reference
trajectory `x_ref : ℝ → Fin 10 → ℝ`:
`l_Q(τ, x, u) = (x - x_ref τ)ᵀ Q (x - x_ref τ) + uᵀ R u`. -/
def avpQuadraticStageCost (Q : Matrix (Fin 10) (Fin 10) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (x_ref : ℝ → Fin 10 → ℝ) (τ : ℝ) (x : Fin 10 → ℝ) (u : Fin 2 → ℝ) : ℝ :=
  dotProduct (x - x_ref τ) (Q *ᵥ (x - x_ref τ)) + dotProduct u (R *ᵥ u)

lemma avpQuadraticStageCost_def (Q : Matrix (Fin 10) (Fin 10) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (x_ref : ℝ → Fin 10 → ℝ) (τ : ℝ) (x : Fin 10 → ℝ) (u : Fin 2 → ℝ) :
    avpQuadraticStageCost Q R x_ref τ x u =
      dotProduct (x - x_ref τ) (Q *ᵥ (x - x_ref τ)) + dotProduct u (R *ᵥ u) := by rfl

@[simp, grind =] lemma avpQuadraticStageCost_apply (Q : Matrix (Fin 10) (Fin 10) ℝ)
    (R : Matrix (Fin 2) (Fin 2) ℝ) (x_ref : ℝ → Fin 10 → ℝ) (τ : ℝ) (x : Fin 10 → ℝ)
    (u : Fin 2 → ℝ) :
    avpQuadraticStageCost Q R x_ref τ x u =
      dotProduct (x - x_ref τ) (Q *ᵥ (x - x_ref τ)) + dotProduct u (R *ᵥ u) := by rfl

/-- Nonnegativity of `avpQuadraticStageCost` when `Q ⪰ 0` and `R ⪰ 0`. -/
theorem avpQuadraticStageCost_nonneg {Q : Matrix (Fin 10) (Fin 10) ℝ}
    {R : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (x_ref : ℝ → Fin 10 → ℝ) (τ : ℝ) (x : Fin 10 → ℝ) (u : Fin 2 → ℝ) :
    0 ≤ avpQuadraticStageCost Q R x_ref τ x u := by
  have h1 : 0 ≤ dotProduct (x - x_ref τ) (Q *ᵥ (x - x_ref τ)) := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (x - x_ref τ)
  have h2 : 0 ≤ dotProduct u (R *ᵥ u) := by
    simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg u
  rw [avpQuadraticStageCost_apply]
  exact add_nonneg h1 h2

/-- Strict positivity of `avpQuadraticStageCost` under `Q ⪰ 0`, `R ≻ 0`, and `u ≠ 0`. -/
theorem avpQuadraticStageCost_pos_of_control_ne_zero {Q : Matrix (Fin 10) (Fin 10) ℝ}
    {R : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (x_ref : ℝ → Fin 10 → ℝ) (τ : ℝ) (x : Fin 10 → ℝ) {u : Fin 2 → ℝ} (hu : u ≠ 0) :
    0 < avpQuadraticStageCost Q R x_ref τ x u := by
  have h1 : 0 ≤ dotProduct (x - x_ref τ) (Q *ᵥ (x - x_ref τ)) := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (x - x_ref τ)
  have h2 : 0 < dotProduct u (R *ᵥ u) := by
    simpa only [star_trivial] using hR.dotProduct_mulVec_pos hu
  rw [avpQuadraticStageCost_apply]
  linarith

/-- **Joint convexity of `avpQuadraticStageCost`** on `ℝ¹⁰ × ℝ²` when `Q ⪰ 0` and `R ⪰ 0`. -/
theorem avpQuadraticStageCost_convex {Q : Matrix (Fin 10) (Fin 10) ℝ}
    {R : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (x_ref : ℝ → Fin 10 → ℝ) (τ : ℝ) :
    ConvexOn ℝ Set.univ (fun p : (Fin 10 → ℝ) × (Fin 2 → ℝ) ↦
      avpQuadraticStageCost Q R x_ref τ p.1 p.2) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  have hx_diff : a • p₁.1 + b • p₂.1 - x_ref τ =
      a • (p₁.1 - x_ref τ) + b • (p₂.1 - x_ref τ) := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination x_ref τ i * hab
  have hquad_le : ∀ {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
      (v₁ v₂ : Fin n → ℝ),
      dotProduct (a • v₁ + b • v₂) (M *ᵥ (a • v₁ + b • v₂)) ≤
        a * dotProduct v₁ (M *ᵥ v₁) + b * dotProduct v₂ (M *ᵥ v₂) := by
    intro n M hM v₁ v₂
    have hdiff_nn : 0 ≤ dotProduct (v₁ - v₂) (M *ᵥ (v₁ - v₂)) := by
      simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg (v₁ - v₂)
    have hH : Mᵀ = M := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.1.eq
    have hsym : dotProduct v₁ (M *ᵥ v₂) = dotProduct v₂ (M *ᵥ v₁) := calc
      dotProduct v₁ (M *ᵥ v₂) = dotProduct v₁ (Mᵀ *ᵥ v₂) := by rw [hH]
      _ = dotProduct v₂ (M *ᵥ v₁) := Matrix.dotProduct_transpose_mulVec M v₁ v₂
    have hexpand : a * dotProduct v₁ (M *ᵥ v₁) + b * dotProduct v₂ (M *ᵥ v₂) -
        dotProduct (a • v₁ + b • v₂) (M *ᵥ (a • v₁ + b • v₂)) =
        (a * b) * dotProduct (v₁ - v₂) (M *ᵥ (v₁ - v₂)) := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub,
        dotProduct_add, dotProduct_smul, dotProduct_sub,
        add_dotProduct, smul_dotProduct, sub_dotProduct, smul_eq_mul]
      rw [hsym]
      have ha_eq : a - a ^ 2 = a * b := by linear_combination -a * hab
      have hb_eq : b - b ^ 2 = a * b := by linear_combination -b * hab
      linear_combination (dotProduct v₁ (M *ᵥ v₁)) * ha_eq + (dotProduct v₂ (M *ᵥ v₂)) * hb_eq
    have hnonneg : 0 ≤ (a * b) * dotProduct (v₁ - v₂) (M *ᵥ (v₁ - v₂)) :=
      mul_nonneg (mul_nonneg ha hb) hdiff_nn
    linarith
  have hq := hquad_le hQ (p₁.1 - x_ref τ) (p₂.1 - x_ref τ)
  have hr := hquad_le hR p₁.2 p₂.2
  simp only [avpQuadraticStageCost_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, hx_diff, smul_eq_mul]
  linarith

/-- Exponential parking-distance weight `1 - exp(-A * (s - s_p)^2)` from Section 5.1. -/
def avpParkingWeight (A s_p s : ℝ) : ℝ := 1 - Real.exp (-A * (s - s_p) ^ 2)

lemma avpParkingWeight_def (A s_p s : ℝ) :
    avpParkingWeight A s_p s = 1 - Real.exp (-A * (s - s_p) ^ 2) := by rfl

@[simp, grind =] lemma avpParkingWeight_apply (A s_p s : ℝ) :
    avpParkingWeight A s_p s = 1 - Real.exp (-A * (s - s_p) ^ 2) := by rfl

/-- At the target parking coordinate `s = s_p`, `avpParkingWeight A s_p s_p = 0`. -/
theorem avpParkingWeight_self (A s_p : ℝ) : avpParkingWeight A s_p s_p = 0 := by
  simp [avpParkingWeight_apply]

/-- For `0 ≤ A`, the parking weight `1 - exp(-A * (s - s_p)^2)` takes values in `[0, 1]`. -/
theorem avpParkingWeight_mem_Icc {A : ℝ} (hA : 0 ≤ A) (s_p s : ℝ) :
    avpParkingWeight A s_p s ∈ Set.Icc (0 : ℝ) 1 := by
  have hexp_le : Real.exp (-A * (s - s_p) ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA) (sq_nonneg _)
  rw [avpParkingWeight_apply]
  exact ⟨by linarith, by linarith [Real.exp_pos (-A * (s - s_p) ^ 2)]⟩

/-- Parking position and heading tracking cost `(1 - φ) (Q_wp * w_p^2 + Q_tp * θ_p^2)`. -/
def avpParkingCost (A s_p Q_wp Q_tp : ℝ) (x : Fin 10 → ℝ) : ℝ :=
  avpParkingWeight A s_p (avpS x) * (Q_wp * (avpWp x) ^ 2 + Q_tp * (avpThetap x) ^ 2)

lemma avpParkingCost_def (A s_p Q_wp Q_tp : ℝ) (x : Fin 10 → ℝ) :
    avpParkingCost A s_p Q_wp Q_tp x =
      avpParkingWeight A s_p (avpS x) *
        (Q_wp * (avpWp x) ^ 2 + Q_tp * (avpThetap x) ^ 2) := by rfl

@[simp, grind =] lemma avpParkingCost_apply (A s_p Q_wp Q_tp : ℝ) (x : Fin 10 → ℝ) :
    avpParkingCost A s_p Q_wp Q_tp x =
      avpParkingWeight A s_p (avpS x) *
        (Q_wp * (avpWp x) ^ 2 + Q_tp * (avpThetap x) ^ 2) := by rfl

/-- Nonnegativity of `avpParkingCost` for `0 ≤ A`, `0 ≤ Q_wp`, and `0 ≤ Q_tp`. -/
theorem avpParkingCost_nonneg {A Q_wp Q_tp : ℝ} (hA : 0 ≤ A) (hQwp : 0 ≤ Q_wp)
    (hQtp : 0 ≤ Q_tp) (s_p : ℝ) (x : Fin 10 → ℝ) :
    0 ≤ avpParkingCost A s_p Q_wp Q_tp x := by
  rw [avpParkingCost_apply]
  exact mul_nonneg (avpParkingWeight_mem_Icc hA s_p (avpS x)).1
    (add_nonneg (mul_nonneg hQwp (sq_nonneg _)) (mul_nonneg hQtp (sq_nonneg _)))

/-- Combined AVP NMPC stage cost at collocation time `τ` along time-varying reference trajectory
`x_ref : ℝ → Fin 10 → ℝ`, summing `avpQuadraticStageCost` and `avpParkingCost`. -/
def avpFullStageCost (Q : Matrix (Fin 10) (Fin 10) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (x_ref : ℝ → Fin 10 → ℝ) (A s_p Q_wp Q_tp : ℝ) (τ : ℝ) (x : Fin 10 → ℝ)
    (u : Fin 2 → ℝ) : ℝ :=
  avpQuadraticStageCost Q R x_ref τ x u + avpParkingCost A s_p Q_wp Q_tp x

lemma avpFullStageCost_def (Q : Matrix (Fin 10) (Fin 10) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (x_ref : ℝ → Fin 10 → ℝ) (A s_p Q_wp Q_tp : ℝ) (τ : ℝ) (x : Fin 10 → ℝ)
    (u : Fin 2 → ℝ) :
    avpFullStageCost Q R x_ref A s_p Q_wp Q_tp τ x u =
      avpQuadraticStageCost Q R x_ref τ x u + avpParkingCost A s_p Q_wp Q_tp x := by rfl

@[simp, grind =] lemma avpFullStageCost_apply (Q : Matrix (Fin 10) (Fin 10) ℝ)
    (R : Matrix (Fin 2) (Fin 2) ℝ) (x_ref : ℝ → Fin 10 → ℝ) (A s_p Q_wp Q_tp : ℝ) (τ : ℝ)
    (x : Fin 10 → ℝ) (u : Fin 2 → ℝ) :
    avpFullStageCost Q R x_ref A s_p Q_wp Q_tp τ x u =
      avpQuadraticStageCost Q R x_ref τ x u + avpParkingCost A s_p Q_wp Q_tp x := by rfl

/-- Nonnegativity of `avpFullStageCost` under `Q ⪰ 0`, `R ⪰ 0`, `0 ≤ A`, `0 ≤ Q_wp`, `0 ≤ Q_tp`.
-/
theorem avpFullStageCost_nonneg {Q : Matrix (Fin 10) (Fin 10) ℝ}
    {R : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    {A Q_wp Q_tp : ℝ} (hA : 0 ≤ A) (hQwp : 0 ≤ Q_wp) (hQtp : 0 ≤ Q_tp)
    (x_ref : ℝ → Fin 10 → ℝ) (s_p τ : ℝ) (x : Fin 10 → ℝ) (u : Fin 2 → ℝ) :
    0 ≤ avpFullStageCost Q R x_ref A s_p Q_wp Q_tp τ x u := by
  rw [avpFullStageCost_apply]
  exact add_nonneg (avpQuadraticStageCost_nonneg hQ hR x_ref τ x u)
    (avpParkingCost_nonneg hA hQwp hQtp s_p x)

/-- AVP SOCSE NLP Bolza objective combining terminal cost `φ(x̃(1))` with `(P + 1)`-point LGL
quadrature of the time-varying AVP stage cost `avpFullStageCost` over `[t₀, t_f]`. -/
def avpSOCSENLPCost (M P : ℕ) (φ : (Fin 10 → ℝ) → ℝ)
    (Q : Matrix (Fin 10) (Fin 10) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (x_ref : ℝ → Fin 10 → ℝ) (A s_p Q_wp Q_tp : ℝ) (t₀ t_f : ℝ)
    (α_x : Matrix (Fin (M + 1)) (Fin 10) ℝ) (α_u : Matrix (Fin (M + 1)) (Fin 2) ℝ) : ℝ :=
  φ (legendreSpline M 10 α_x 1) +
    ((t_f - t₀) / 2) * ∑ i : Fin (P + 1),
      gllRefWeights P i *
        avpFullStageCost Q R x_ref A s_p Q_wp Q_tp (gllRefNodes P i)
          (legendreSpline M 10 α_x (gllRefNodes P i))
          (legendreSpline M 2 α_u (gllRefNodes P i))

lemma avpSOCSENLPCost_def (M P : ℕ) (φ : (Fin 10 → ℝ) → ℝ)
    (Q : Matrix (Fin 10) (Fin 10) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (x_ref : ℝ → Fin 10 → ℝ) (A s_p Q_wp Q_tp : ℝ) (t₀ t_f : ℝ)
    (α_x : Matrix (Fin (M + 1)) (Fin 10) ℝ) (α_u : Matrix (Fin (M + 1)) (Fin 2) ℝ) :
    avpSOCSENLPCost M P φ Q R x_ref A s_p Q_wp Q_tp t₀ t_f α_x α_u =
      φ (legendreSpline M 10 α_x 1) +
        ((t_f - t₀) / 2) * ∑ i : Fin (P + 1),
          gllRefWeights P i *
            avpFullStageCost Q R x_ref A s_p Q_wp Q_tp (gllRefNodes P i)
              (legendreSpline M 10 α_x (gllRefNodes P i))
              (legendreSpline M 2 α_u (gllRefNodes P i)) := by rfl

@[simp, grind =] lemma avpSOCSENLPCost_apply (M P : ℕ) (φ : (Fin 10 → ℝ) → ℝ)
    (Q : Matrix (Fin 10) (Fin 10) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (x_ref : ℝ → Fin 10 → ℝ) (A s_p Q_wp Q_tp : ℝ) (t₀ t_f : ℝ)
    (α_x : Matrix (Fin (M + 1)) (Fin 10) ℝ) (α_u : Matrix (Fin (M + 1)) (Fin 2) ℝ) :
    avpSOCSENLPCost M P φ Q R x_ref A s_p Q_wp Q_tp t₀ t_f α_x α_u =
      φ (legendreSpline M 10 α_x 1) +
        ((t_f - t₀) / 2) * ∑ i : Fin (P + 1),
          gllRefWeights P i *
            avpFullStageCost Q R x_ref A s_p Q_wp Q_tp (gllRefNodes P i)
              (legendreSpline M 10 α_x (gllRefNodes P i))
              (legendreSpline M 2 α_u (gllRefNodes P i)) := by rfl

/-- Expression of `avpSOCSENLPCost` in terms of `lglQuadrature`. -/
theorem avpSOCSENLPCost_eq_lglQuadrature (M P : ℕ) (φ : (Fin 10 → ℝ) → ℝ)
    (Q : Matrix (Fin 10) (Fin 10) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (x_ref : ℝ → Fin 10 → ℝ) (A s_p Q_wp Q_tp : ℝ) (t₀ t_f : ℝ)
    (α_x : Matrix (Fin (M + 1)) (Fin 10) ℝ) (α_u : Matrix (Fin (M + 1)) (Fin 2) ℝ) :
    avpSOCSENLPCost M P φ Q R x_ref A s_p Q_wp Q_tp t₀ t_f α_x α_u =
      φ (legendreSpline M 10 α_x 1) +
        ((t_f - t₀) / 2) * lglQuadrature P (fun τ ↦
          avpFullStageCost Q R x_ref A s_p Q_wp Q_tp τ
            (legendreSpline M 10 α_x τ) (legendreSpline M 2 α_u τ)) := by
  simp only [avpSOCSENLPCost_apply, lglQuadrature_apply]

/-- When the reference trajectory is constant `fun _ ↦ x_r`, `avpSOCSENLPCost` reduces to
`socseNLPCost`. -/
theorem avpSOCSENLPCost_eq_socseNLPCost_of_const (M P : ℕ) (φ : (Fin 10 → ℝ) → ℝ)
    (Q : Matrix (Fin 10) (Fin 10) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (x_r : Fin 10 → ℝ) (A s_p Q_wp Q_tp : ℝ) (t₀ t_f : ℝ)
    (α_x : Matrix (Fin (M + 1)) (Fin 10) ℝ) (α_u : Matrix (Fin (M + 1)) (Fin 2) ℝ) :
    avpSOCSENLPCost M P φ Q R (fun _ ↦ x_r) A s_p Q_wp Q_tp t₀ t_f α_x α_u =
      socseNLPCost M P 10 2 φ
        (avpFullStageCost Q R (fun _ ↦ x_r) A s_p Q_wp Q_tp 0) t₀ t_f α_x α_u := by
  simp only [avpSOCSENLPCost_apply, socseNLPCost_apply, avpFullStageCost_apply,
    avpQuadraticStageCost_apply]

end StageCost

/-! ### 5. AVP SOCSE Safety Theorem and Non-Degenerate Vehicle Witness -/

section AVPSOCSE

/-- **Continuous-time track-limit safety and cost nonnegativity for AVP SOCSE**:
every SOCSE-feasible AVP spline `(α_x, α_u)` for the velocity-dependent fused dynamics
`avpFusedRHS lam f_dyn f_kin` on `[t₀, t_f]` (`t₀ < t_f`, `1 ≤ P`) produces `C^∞` trajectories
`(x_phys, u_phys)` satisfying:
1. the initial condition `x_phys t₀ = x_bar` and terminal constraints `g_f (x_phys t_f) ≤ 0`,
2. exact collocation of `avpFusedRHS lam f_dyn f_kin` at all `P + 1` physical LGL nodes,
3. continuous track-limit safety `w_l ≤ avpW (x_phys t) ≤ w_r` (`x_lo 4 = w_l`, `x_hi 4 = w_r`)
   and full state/control-rate box safety at every `t ∈ [t₀, t_f]`,
4. non-singular curvilinear progress `0 < 1 - κ_c (avpS (x_phys t)) * avpW (x_phys t)` when
   `|κ_c (avpS (x_phys t))| * max |w_l| |w_r| < 1`, and
5. nonnegative AVP SOCSE NLP objective `avpSOCSENLPCost` along the time-varying reference `x_ref`
   under `Q ⪰ 0`, `R ⪰ 0`, `A, Q_wp, Q_tp ≥ 0`, and nonnegative terminal cost `φ`. -/
theorem avp_socse_track_safety_and_cost_nonneg {M P N_f : ℕ} (hP : 1 ≤ P)
    (lam : ℝ → ℝ) (f_dyn f_kin : (Fin 10 → ℝ) → (Fin 2 → ℝ) → (Fin 10 → ℝ))
    (g_f : (Fin 10 → ℝ) → (Fin N_f → ℝ))
    (φ : (Fin 10 → ℝ) → ℝ) (hφ : ∀ x, 0 ≤ φ x)
    (Q : Matrix (Fin 10) (Fin 10) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (x_ref : ℝ → Fin 10 → ℝ) {A Q_wp Q_tp : ℝ} (hA : 0 ≤ A) (hQwp : 0 ≤ Q_wp) (hQtp : 0 ≤ Q_tp)
    (s_p : ℝ) (κ_c : ℝ → ℝ)
    {t₀ t_f : ℝ} (ht₀f : t₀ < t_f)
    (x_bar x_lo x_hi : Fin 10 → ℝ) (u_lo u_hi : Fin 2 → ℝ)
    (α_x : Matrix (Fin (M + 1)) (Fin 10) ℝ) (α_u : Matrix (Fin (M + 1)) (Fin 2) ℝ)
    (hfeas : IsSOCSEFeasible M P 10 2 N_f (avpFusedRHS lam f_dyn f_kin) g_f
      t₀ t_f x_bar x_lo x_hi u_lo u_hi α_x α_u) :
    let x_phys : ℝ → Fin 10 → ℝ :=
      fun t ↦ legendreSpline M 10 α_x (invAffineTime t₀ t_f t)
    let u_phys : ℝ → Fin 2 → ℝ :=
      fun t ↦ legendreSpline M 2 α_u (invAffineTime t₀ t_f t)
    ContDiff ℝ (⊤ : ℕ∞) x_phys ∧
      ContDiff ℝ (⊤ : ℕ∞) u_phys ∧
      x_phys t₀ = x_bar ∧
      (∀ q : Fin N_f, g_f (x_phys t_f) q ≤ 0) ∧
      (∀ i : Fin (P + 1),
        let t_i : ℝ := affineTime t₀ t_f (gllRefNodes P i)
        t_i ∈ Set.Icc t₀ t_f ∧
          HasDerivAt x_phys (avpFusedRHS lam f_dyn f_kin (x_phys t_i) (u_phys t_i)) t_i) ∧
      (∀ t ∈ Set.Icc t₀ t_f,
        avpW (x_phys t) ∈ Set.Icc (x_lo 4) (x_hi 4) ∧
        (∀ r : Fin 10, x_lo r ≤ x_phys t r ∧ x_phys t r ≤ x_hi r) ∧
        (∀ r : Fin 2, u_lo r ≤ u_phys t r ∧ u_phys t r ≤ u_hi r) ∧
        (|κ_c (avpS (x_phys t))| * max |x_lo 4| |x_hi 4| < 1 →
          0 < 1 - κ_c (avpS (x_phys t)) * avpW (x_phys t))) ∧
      0 ≤ avpSOCSENLPCost M P φ Q R x_ref A s_p Q_wp Q_tp t₀ t_f α_x α_u := by
  obtain ⟨hx_cd, hu_cd, hx0, hterm, hcoll, hbox⟩ :=
    isSOCSEFeasible_continuous_safety ht₀f hfeas
  refine ⟨hx_cd, hu_cd, hx0, hterm, hcoll, fun t ht ↦ ?_, ?_⟩
  · have htx := (hbox t ht).1
    have htu := (hbox t ht).2
    have hw : avpW (legendreSpline M 10 α_x (invAffineTime t₀ t_f t)) ∈
        Set.Icc (x_lo 4) (x_hi 4) := by
      rw [avpW_apply]
      exact htx 4
    exact ⟨hw, htx, htu, fun hbd ↦ avp_curvilinear_singularity_free_of_box hw hbd⟩
  · rw [avpSOCSENLPCost_apply]
    refine add_nonneg (hφ _) (mul_nonneg (div_nonneg (sub_nonneg.mpr ht₀f.le) (by norm_num))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (gllRefWeights_pos hP i).le ?_))
    exact avpFullStageCost_nonneg hQ hR hA hQwp hQtp x_ref s_p _ _ _

/-- **Non-degenerate intended-domain AVP SOCSE feasibility witness**: on `[0, 2]` with `P = 1`
LGL nodes, degree-`1` Legendre splines (`M = 1`), physical vehicle constants (`M_veh = 1500`,
`I_z = 2500`, `L_f = 1.2`, `L_r = 1.6`), straight centerline (`κ_c = 0`), positive-definite diagonal
`Q = I`, `R = I`, initial forward speed `v_x = 5` and lateral offset `w = 1` inside track limits
`[-3, 3]`, there exists a SOCSE-feasible pair `(α_x, α_u)` solving the fused dynamic–kinematic
single-track collocation equations identically for every velocity-dependent blending function
`lam : ℝ → ℝ` with strictly positive `avpSOCSENLPCost` along the time-varying velocity reference
`x_ref τ = ![3 + τ, 0, ..., 0]`. -/
theorem exists_avp_socse_feasible_witness :
    let M_veh : ℝ := 1500
    let I_z : ℝ := 2500
    let L_f : ℝ := 6 / 5
    let L_r : ℝ := 8 / 5
    let κ_c : ℝ → ℝ := fun _ ↦ 0
    let zeroForce : (Fin 10 → ℝ) → ℝ := fun _ ↦ 0
    let f_dyn := avpDynamicRHS M_veh I_z L_f L_r κ_c
      zeroForce zeroForce zeroForce zeroForce zeroForce
    let f_kin : (Fin 10 → ℝ) → (Fin 2 → ℝ) → (Fin 10 → ℝ) := fun _ _ ↦ 0
    let lam_switch : ℝ → ℝ := fun v ↦ min 1 (max 0 v)
    let x_bar : Fin 10 → ℝ := ![5, 0, 0, 0, 1, 0, 1, 0, 0, 0]
    let x_lo : Fin 10 → ℝ := ![0, -1, -1, 0, -3, -1, -5, -1, -1, -1]
    let x_hi : Fin 10 → ℝ := ![10, 1, 1, 10, 3, 1, 5, 1, 1, 1]
    let u_lo : Fin 2 → ℝ := ![-1, -1]
    let u_hi : Fin 2 → ℝ := ![1, 1]
    let Q : Matrix (Fin 10) (Fin 10) ℝ := 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let x_ref : ℝ → Fin 10 → ℝ := fun τ ↦ ![3 + τ, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    Q.PosSemidef ∧ R.PosDef ∧ f_dyn ≠ f_kin ∧
      ∃ (α_x : Matrix (Fin 2) (Fin 10) ℝ) (α_u : Matrix (Fin 2) (Fin 2) ℝ),
        (∀ lam : ℝ → ℝ, IsSOCSEFeasible 1 1 10 2 0
          (avpFusedRHS lam f_dyn f_dyn) (fun _ ↦ Fin.elim0)
          0 2 x_bar x_lo x_hi u_lo u_hi α_x α_u) ∧
        IsSOCSEFeasible 1 1 10 2 0
          (avpFusedRHS lam_switch f_dyn f_kin) (fun _ ↦ Fin.elim0)
          0 2 x_bar x_lo x_hi u_lo u_hi α_x α_u ∧
        0 < avpSOCSENLPCost 1 1 (fun _ ↦ 0) Q R x_ref 1 10 1 1 0 2 α_x α_u := by
  intro M_veh I_z L_f L_r κ_c zeroForce f_dyn f_kin lam_switch x_bar x_lo x_hi u_lo u_hi Q R
    x_ref
  have hQ : Q.PosSemidef := Matrix.PosSemidef.one
  have hR : R.PosDef := Matrix.PosDef.one
  have hne_dyn_kin : f_dyn ≠ f_kin := by
    intro heq
    have h3 := congr_fun (congr_fun (congr_fun heq x_bar) 0) 3
    simp [f_dyn, f_kin, avpDynamicRHS_apply, avpVx_apply, avpVy_apply, avpTheta_apply,
      avpW_apply, x_bar, κ_c] at h3
  let x₀ : Fin 10 → ℝ := ![5, 0, 0, 5, 1, 0, 1, 0, 0, 0]
  let x₁ : Fin 10 → ℝ := ![0, 0, 0, 5, 0, 0, 0, 0, 0, 0]
  let α_x : Matrix (Fin 2) (Fin 10) ℝ := Matrix.of fun j r ↦ if (j : ℕ) = 0 then x₀ r else x₁ r
  let α_u : Matrix (Fin 2) (Fin 2) ℝ := 0
  have hx_eval : ∀ τ : ℝ, legendreSpline 1 10 α_x τ =
      ![5, 0, 0, 5 + 5 * τ, 1, 0, 1, 0, 0, 0] := fun τ ↦ by
    ext r
    rw [legendreSpline_apply, Fin.sum_univ_two]
    change α_x 0 r * (Polynomial.legendre 0).eval τ +
      α_x 1 r * (Polynomial.legendre 1).eval τ = _
    rw [Polynomial.legendre_zero, Polynomial.legendre_one, Polynomial.eval_one, Polynomial.eval_X]
    fin_cases r <;> simp [α_x, x₀, x₁]
  have hx_deriv : ∀ τ : ℝ, legendreSplineDeriv 1 10 α_x τ =
      ![0, 0, 0, 5, 0, 0, 0, 0, 0, 0] := fun τ ↦ by
    ext r
    rw [legendreSplineDeriv_eq_sum_derivative, Fin.sum_univ_two]
    change α_x 0 r * (Polynomial.legendre 0).derivative.eval τ +
      α_x 1 r * (Polynomial.legendre 1).derivative.eval τ = _
    rw [Polynomial.legendre_zero, Polynomial.legendre_one, Polynomial.derivative_one,
      Polynomial.derivative_X, Polynomial.eval_zero, Polynomial.eval_one]
    fin_cases r <;> simp [α_x, x₀, x₁]
  have hu_eval : ∀ τ : ℝ, legendreSpline 1 2 α_u τ = 0 := fun τ ↦ by
    ext r; simp [legendreSpline_apply, α_u]
  have hfeas_all : ∀ lam : ℝ → ℝ, IsSOCSEFeasible 1 1 10 2 0
      (avpFusedRHS lam f_dyn f_dyn) (fun _ ↦ Fin.elim0)
      0 2 x_bar x_lo x_hi u_lo u_hi α_x α_u := fun lam ↦ by
    rw [isSOCSEFeasible_iff, satisfiesEnvelopeBox_iff, satisfiesEnvelopeBox_iff]
    refine ⟨?_, ?_, ?_, ?_, fun q ↦ Fin.elim0 q⟩
    · rw [hx_eval]; ext r; fin_cases r <;> simp [x_bar]
    · intro i
      rw [avpFusedRHS_eq_of_eq lam rfl, hx_deriv, hx_eval, hu_eval]
      have hdyn : f_dyn ![5, 0, 0, 5 + 5 * gllRefNodes 1 i, 1, 0, 1, 0, 0, 0] 0 =
          ![0, 0, 0, 5, 0, 0, 0, 0, 0, 0] := by
        ext r
        fin_cases r <;>
          simp [f_dyn, avpDynamicRHS_apply, zeroForce, κ_c, M_veh, I_z, L_f, L_r,
            avpVx_apply, avpVy_apply, avpR_apply, avpW_apply, avpTheta_apply,
            avpThetap_apply, avpDelta_apply, avpDeltaDot_apply, avpTrDot_apply,
            Real.cos_zero, Real.sin_zero]
      rw [hdyn]; norm_num
    · intro j r
      have hcol : (fun k ↦ α_x k r) = ![x₀ r, x₁ r] := by
        ext k; fin_cases k <;> simp [α_x]
      have h0 : (Polynomial.legendreToBernsteinMatrix 1 *ᵥ ![x₀ r, x₁ r]) 0 = x₀ r - x₁ r := by
        rw [Polynomial.legendreToBernsteinMatrix_mulVec_zero, Fin.sum_univ_two]
        simp [pow_zero, pow_one]; ring
      have h1 : (Polynomial.legendreToBernsteinMatrix 1 *ᵥ ![x₀ r, x₁ r]) 1 = x₀ r + x₁ r := by
        change (Polynomial.legendreToBernsteinMatrix 1 *ᵥ ![x₀ r, x₁ r]) (Fin.last 1) = _
        rw [Polynomial.legendreToBernsteinMatrix_mulVec_last, Fin.sum_univ_two]
        rfl
      rw [safetyEnvelopeCoeffs_apply, hcol]
      fin_cases j
      · change x_lo r ≤ (Polynomial.legendreToBernsteinMatrix 1 *ᵥ ![x₀ r, x₁ r]) 0 ∧
          (Polynomial.legendreToBernsteinMatrix 1 *ᵥ ![x₀ r, x₁ r]) 0 ≤ x_hi r
        rw [h0]; fin_cases r <;> simp [x₀, x₁, x_lo, x_hi] <;> norm_num
      · change x_lo r ≤ (Polynomial.legendreToBernsteinMatrix 1 *ᵥ ![x₀ r, x₁ r]) 1 ∧
          (Polynomial.legendreToBernsteinMatrix 1 *ᵥ ![x₀ r, x₁ r]) 1 ≤ x_hi r
        rw [h1]; fin_cases r <;> simp [x₀, x₁, x_lo, x_hi] <;> norm_num
    · intro j r
      have hcol : (fun k ↦ α_u k r) = 0 := by ext k; simp [α_u]
      rw [safetyEnvelopeCoeffs_apply, hcol, Matrix.mulVec_zero, Pi.zero_apply]
      fin_cases r <;> simp [u_lo, u_hi]
  refine ⟨hQ, hR, hne_dyn_kin, α_x, α_u, hfeas_all, ?_, ?_⟩
  · have h_sw := hfeas_all lam_switch
    rw [isSOCSEFeasible_iff] at h_sw ⊢
    refine ⟨h_sw.1, fun i ↦ ?_, h_sw.2.2⟩
    have hlam1 : lam_switch (avpVx (legendreSpline 1 10 α_x (gllRefNodes 1 i))) = 1 := by
      rw [hx_eval, avpVx_apply]
      norm_num [lam_switch]
    rw [avpFusedRHS_one f_dyn f_kin _ hlam1]
    simpa [avpFusedRHS_eq_of_eq lam_switch rfl] using h_sw.2.1 i
  · rw [avpSOCSENLPCost_apply]
    simp only [sub_zero, div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul, zero_add]
    refine Finset.sum_pos (fun i _ ↦ mul_pos (gllRefWeights_pos le_rfl i) ?_) Finset.univ_nonempty
    have hnonneg : 0 ≤ avpParkingCost 1 10 1 1
        (legendreSpline 1 10 α_x (gllRefNodes 1 i)) :=
      avpParkingCost_nonneg zero_le_one zero_le_one zero_le_one 10 _
    have hq_pos : 0 < avpQuadraticStageCost Q R x_ref (gllRefNodes 1 i)
        (legendreSpline 1 10 α_x (gllRefNodes 1 i))
        (legendreSpline 1 2 α_u (gllRefNodes 1 i)) := by
      rw [hx_eval, hu_eval, avpQuadraticStageCost_apply]
      have hdiff : ![5, 0, 0, 5 + 5 * gllRefNodes 1 i, 1, 0, 1, 0, 0, 0] -
          x_ref (gllRefNodes 1 i) =
          ![2 - gllRefNodes 1 i, 0, 0, 5 + 5 * gllRefNodes 1 i, 1, 0, 1, 0, 0, 0] := by
        ext r
        fin_cases r <;> simp [x_ref]
        ring
      have hdot : dotProduct
          (![5, 0, 0, 5 + 5 * gllRefNodes 1 i, 1, 0, 1, 0, 0, 0] - x_ref (gllRefNodes 1 i))
          (Q *ᵥ (![5, 0, 0, 5 + 5 * gllRefNodes 1 i, 1, 0, 1, 0, 0, 0] -
            x_ref (gllRefNodes 1 i))) =
          (2 - gllRefNodes 1 i) ^ 2 + (5 + 5 * gllRefNodes 1 i) ^ 2 + 1 + 1 := by
        rw [hdiff]
        simp [Q, dotProduct, Matrix.one_mulVec, Fin.sum_univ_succ]; ring
      rw [hdot, Matrix.mulVec_zero, dotProduct_zero, add_zero]
      positivity
    rw [avpFullStageCost_apply]
    linarith

end AVPSOCSE

end

end Papers.arxiv_2211_14853
