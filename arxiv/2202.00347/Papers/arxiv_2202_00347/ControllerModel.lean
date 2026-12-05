module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Zhang, "Finite-time enclosing control
   for multiple moving targets: a continuous estimator approach", arXiv:2202.00347,
   https://arxiv.org/abs/2202.00347. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.ArgumentLift
public import PaperLib.Analysis.PlanarHamiltonian.Basic
public import Papers.arxiv_2202_00347.AngleConsensus
public import Papers.arxiv_2202_00347.Estimator
public import Papers.arxiv_2202_00347.SystemModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Estimated Polar Enclosing Controller, Smooth Angle Lifting, and Closed-Loop Dynamics

Formalizes Equations (11)–(18) of Section V.A in Liang Zhang, *"Finite-time enclosing control for
multiple moving targets: a continuous estimator approach"* (`arXiv:2202.00347`,
`contineous_main.tex:454–528`), together with smooth planar angle lifting and exact polar error
differentiation:

1. **Estimated polar coordinates and controller (eqs. 11–18)**: `estRelPos`, `estRadius`,
   `estRelAngle`, `estIncludedAngle`, `estRadiusErr`, `estAngleErr`, `unitRadial`,
   `unitTangential`, `enclosingRadialCtrl`, `enclosingAngularCtrl`, `enclosingCtrl`,
   `IsEnclosingClosedLoop`, and `isEnclosingClosedLoop_of_estimator`.
2. **Smooth angle lifting and polar ODEs**: `IsAngleLiftOn`, `exists_isAngleLift_Ici`,
   `hasDerivAt_norm_vec2`, `hasDerivAt_isAngleLift`, `exists_int_eq_add_of_cos_sin_eq`, and
   `includedAngle_eq_lift_diff_of_mem_Ioo`.
3. **Closed-loop polar error dynamics and eq. (16)/(20) counterexample**:
   `hasDerivAt_estRadius`, `hasDerivAt_estRadiusErr`, `hasDerivAt_angleLift_of_closedLoop`,
   `exactAngleErrDeriv`, `hasDerivAt_estAngleErr`,
   `exactAngleErrDeriv_eq_angleConsensusField_of_uniform_radii`, and
   `eq16_eq20_heterogeneous_radii_counterexample`.

## Source correspondence

* `contineous_main.tex` (`arXiv:2202.00347`, Section V.A):
  - Equations (11)–(12) (`contineous_main.tex:456–473`): `estRelPos`, `estRadius`, `estRelAngle`,
    `estIncludedAngle`, `estRadiusErr`, `estAngleErr`, `hasDerivAt_estRadiusErr`.
  - Equation (13) (`contineous_main.tex:479–486`): `hasDerivAt_isAngleLift`,
    `hasDerivAt_angleLift_of_closedLoop`.
  - Equations (14)–(15): `enclosingRadialCtrl`, `enclosingAngularCtrl`,
    `enclosingCtrl`.
  - Equations (16) and (20) (, `contineous_main.tex:491–528`):
    `exactAngleErrDeriv`, `eq16_eq20_heterogeneous_radii_counterexample`.
-/

public section

namespace Papers.arxiv_2202_00347

open Filter Set Topology
open scoped InnerProductSpace

/-! ### 1. Estimated Polar Coordinates and Enclosing Controller (eqs. 11–18) -/

/-- Estimated relative position $\Delta \mathbf{p}'_i = \mathbf{p}_i - \mathbf{r}_i$ between
follower `i` and its LAP estimate. -/
noncomputable def estRelPos {n : ℕ} (pF r : Fin n → Vec2) (i : Fin n) : Vec2 :=
  pF i - r i

theorem estRelPos_def {n : ℕ} (pF r : Fin n → Vec2) :
    estRelPos pF r = fun i ↦ pF i - r i := by rfl

@[simp]
theorem estRelPos_apply {n : ℕ} (pF r : Fin n → Vec2) (i : Fin n) :
    estRelPos pF r i = pF i - r i := by rfl

/-- Estimated relative distance $\rho'_i = \lVert \Delta \mathbf{p}'_i \rVert_2$. -/
noncomputable def estRadius {n : ℕ} (pF r : Fin n → Vec2) (i : Fin n) : ℝ :=
  ‖estRelPos pF r i‖

theorem estRadius_def {n : ℕ} (pF r : Fin n → Vec2) :
    estRadius pF r = fun i ↦ ‖estRelPos pF r i‖ := by rfl

@[simp]
theorem estRadius_apply {n : ℕ} (pF r : Fin n → Vec2) (i : Fin n) :
    estRadius pF r i = ‖estRelPos pF r i‖ := by rfl

theorem estRadius_nonneg {n : ℕ} (pF r : Fin n → Vec2) (i : Fin n) :
    0 ≤ estRadius pF r i :=
  norm_nonneg _

theorem estRadius_pos_iff {n : ℕ} (pF r : Fin n → Vec2) (i : Fin n) :
    0 < estRadius pF r i ↔ estRelPos pF r i ≠ 0 := by
  rw [estRadius_apply, norm_pos_iff]

/-- Estimated polar angle $\theta'_i = \mathrm{atan2}(\Delta p_i'^{y}, \Delta p_i'^{x}) \in
(-\pi, \pi]$. -/
noncomputable def estRelAngle {n : ℕ} (pF r : Fin n → Vec2) (i : Fin n) : ℝ :=
  planarAngle (estRelPos pF r i)

theorem estRelAngle_def {n : ℕ} (pF r : Fin n → Vec2) :
    estRelAngle pF r = fun i ↦ planarAngle (estRelPos pF r i) := by rfl

@[simp]
theorem estRelAngle_apply {n : ℕ} (pF r : Fin n → Vec2) (i : Fin n) :
    estRelAngle pF r i = planarAngle (estRelPos pF r i) := by rfl

theorem neg_pi_lt_estRelAngle {n : ℕ} (pF r : Fin n → Vec2) (i : Fin n) :
    -Real.pi < estRelAngle pF r i :=
  neg_pi_lt_planarAngle _

theorem estRelAngle_le_pi {n : ℕ} (pF r : Fin n → Vec2) (i : Fin n) :
    estRelAngle pF r i ≤ Real.pi :=
  planarAngle_le_pi _

/-- Estimated wrapped included angle $\bar{\theta}'_i$ from follower `i` to `cyclicNext i`. -/
noncomputable def estIncludedAngle {n : ℕ} [NeZero n] (pF r : Fin n → Vec2) (i : Fin n) : ℝ :=
  includedAngle (fun j ↦ estRelAngle pF r j) i

theorem estIncludedAngle_def {n : ℕ} [NeZero n] (pF r : Fin n → Vec2) :
    estIncludedAngle pF r = fun i ↦ includedAngle (estRelAngle pF r) i := by rfl

@[simp]
theorem estIncludedAngle_apply {n : ℕ} [NeZero n] (pF r : Fin n → Vec2) (i : Fin n) :
    estIncludedAngle pF r i = includedAngle (estRelAngle pF r) i := by rfl

/-- Estimated radial error $z_i = \rho'_i - \rho_d$ (eq. 11). -/
noncomputable def estRadiusErr {n : ℕ} (P : SpacingPattern n) (pF r : Fin n → Vec2)
    (i : Fin n) : ℝ :=
  estRadius pF r i - P.desiredRadius

theorem estRadiusErr_def {n : ℕ} (P : SpacingPattern n) (pF r : Fin n → Vec2) :
    estRadiusErr P pF r = fun i ↦ estRadius pF r i - P.desiredRadius := by rfl

@[simp]
theorem estRadiusErr_apply {n : ℕ} (P : SpacingPattern n) (pF r : Fin n → Vec2) (i : Fin n) :
    estRadiusErr P pF r i = estRadius pF r i - P.desiredRadius := by rfl

/-- Estimated included-angle error $\delta_i = \bar{\theta}'_i / a_i - 1$ (eq. 12). -/
noncomputable def estAngleErr {n : ℕ} [NeZero n] (P : SpacingPattern n) (pF r : Fin n → Vec2)
    (i : Fin n) : ℝ :=
  estIncludedAngle pF r i / P.desiredAngles i - 1

theorem estAngleErr_def {n : ℕ} [NeZero n] (P : SpacingPattern n) (pF r : Fin n → Vec2) :
    estAngleErr P pF r = fun i ↦ estIncludedAngle pF r i / P.desiredAngles i - 1 := by rfl

@[simp]
theorem estAngleErr_apply {n : ℕ} [NeZero n] (P : SpacingPattern n) (pF r : Fin n → Vec2)
    (i : Fin n) :
    estAngleErr P pF r i = estIncludedAngle pF r i / P.desiredAngles i - 1 := by rfl

/-- Unit radial vector $\boldsymbol{\varphi}(v) = \lVert v \rVert_2^{-1} v$ in $\mathbb{R}^2$. -/
noncomputable def unitRadial (v : Vec2) : Vec2 :=
  ‖v‖⁻¹ • v

theorem unitRadial_def : unitRadial = fun v : Vec2 ↦ ‖v‖⁻¹ • v := by rfl

@[simp]
theorem unitRadial_apply (v : Vec2) : unitRadial v = ‖v‖⁻¹ • v := by rfl

theorem norm_unitRadial_of_ne_zero {v : Vec2} (hv : v ≠ 0) : ‖unitRadial v‖ = 1 := by
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [unitRadial_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ hnorm]

theorem unitRadial_eq_mkVec2_cos_sin {v : Vec2} (hv : v ≠ 0) :
    unitRadial v = mkVec2 (Real.cos (planarAngle v)) (Real.sin (planarAngle v)) := by
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  calc unitRadial v
      = ‖v‖⁻¹ • (‖v‖ • mkVec2 (Real.cos (planarAngle v)) (Real.sin (planarAngle v))) := by
        rw [unitRadial_apply, ← vec2_eq_norm_smul_cos_sin v]
    _ = mkVec2 (Real.cos (planarAngle v)) (Real.sin (planarAngle v)) := by
        rw [smul_smul, inv_mul_cancel₀ hnorm, one_smul]

/-- Unit tangential vector $\boldsymbol{\varphi}_\perp(v) = \lVert v \rVert_2^{-1} [-v_y, v_x]^T$
orthogonal to `unitRadial v`. -/
noncomputable def unitTangential (v : Vec2) : Vec2 :=
  ‖v‖⁻¹ • mkVec2 (-v 1) (v 0)

theorem unitTangential_def : unitTangential = fun v : Vec2 ↦ ‖v‖⁻¹ • mkVec2 (-v 1) (v 0) := by
  rfl

@[simp]
theorem unitTangential_apply (v : Vec2) :
    unitTangential v = ‖v‖⁻¹ • mkVec2 (-v 1) (v 0) := by rfl

theorem norm_unitTangential_of_ne_zero {v : Vec2} (hv : v ≠ 0) : ‖unitTangential v‖ = 1 := by
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hrot : ‖mkVec2 (-v 1) (v 0)‖ = ‖v‖ := by
    rw [norm_vec2_eq_sqrt, norm_vec2_eq_sqrt, mkVec2_apply_zero, mkVec2_apply_one, neg_sq,
      add_comm]
  rw [unitTangential_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    hrot, inv_mul_cancel₀ hnorm]

theorem inner_unitRadial_unitTangential (v : Vec2) :
    ⟪unitRadial v, unitTangential v⟫_ℝ = 0 := by
  rw [unitRadial_apply, unitTangential_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, PiLp.smul_apply, smul_eq_mul,
    mkVec2_apply_zero, mkVec2_apply_one]
  ring

theorem unitTangential_eq_mkVec2_neg_sin_cos {v : Vec2} (hv : v ≠ 0) :
    unitTangential v = mkVec2 (-Real.sin (planarAngle v)) (Real.cos (planarAngle v)) := by
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have h0 : v 0 = ‖v‖ * Real.cos (planarAngle v) := by
    simpa [mkVec2_apply_zero] using congrArg (fun w : Vec2 ↦ w 0) (vec2_eq_norm_smul_cos_sin v)
  have h1 : v 1 = ‖v‖ * Real.sin (planarAngle v) := by
    simpa [mkVec2_apply_one] using congrArg (fun w : Vec2 ↦ w 1) (vec2_eq_norm_smul_cos_sin v)
  ext k
  fin_cases k <;> simp [h0, h1, hnorm]

/-- Radial control law $w_{z,i} = -k_z z_i^{1/\alpha_2}$ (eq. 14). -/
noncomputable def enclosingRadialCtrl (k_z α₂ z : ℝ) : ℝ :=
  -k_z * ODE.signedPow (1 / α₂) z

theorem enclosingRadialCtrl_def (k_z α₂ : ℝ) :
    enclosingRadialCtrl k_z α₂ = fun z ↦ -k_z * ODE.signedPow (1 / α₂) z := by rfl

@[simp]
theorem enclosingRadialCtrl_apply (k_z α₂ z : ℝ) :
    enclosingRadialCtrl k_z α₂ z = -k_z * ODE.signedPow (1 / α₂) z := by rfl

/-- Angular control law $w_{\delta,i} = k_\delta \delta_i^{1/\alpha_3} + w_d$ (eq. 14). -/
noncomputable def enclosingAngularCtrl (k_δ α₃ w_d δ : ℝ) : ℝ :=
  k_δ * ODE.signedPow (1 / α₃) δ + w_d

theorem enclosingAngularCtrl_def (k_δ α₃ w_d : ℝ) :
    enclosingAngularCtrl k_δ α₃ w_d = fun δ ↦ k_δ * ODE.signedPow (1 / α₃) δ + w_d := by rfl

@[simp]
theorem enclosingAngularCtrl_apply (k_δ α₃ w_d δ : ℝ) :
    enclosingAngularCtrl k_δ α₃ w_d δ = k_δ * ODE.signedPow (1 / α₃) δ + w_d := by rfl

/-- Distributed finite-time enclosing control law (eq. 14):
$\mathbf{u}_i = w_{z,i} \boldsymbol{\varphi}_i + w_{\delta,i} \boldsymbol{\varphi}_{i,\perp} +
\dot{\mathbf{r}}_i$. -/
noncomputable def enclosingCtrl {n : ℕ} [NeZero n] (P : SpacingPattern n) (k_z α₂ k_δ α₃ : ℝ)
    (pF r rDot : Fin n → Vec2) (i : Fin n) : Vec2 :=
  enclosingRadialCtrl k_z α₂ (estRadiusErr P pF r i) • unitRadial (estRelPos pF r i) +
    enclosingAngularCtrl k_δ α₃ P.desiredAngularVel (estAngleErr P pF r i) •
      unitTangential (estRelPos pF r i) +
    rDot i

theorem enclosingCtrl_def {n : ℕ} [NeZero n] (P : SpacingPattern n) (k_z α₂ k_δ α₃ : ℝ)
    (pF r rDot : Fin n → Vec2) :
    enclosingCtrl P k_z α₂ k_δ α₃ pF r rDot = fun i ↦
      enclosingRadialCtrl k_z α₂ (estRadiusErr P pF r i) • unitRadial (estRelPos pF r i) +
        enclosingAngularCtrl k_δ α₃ P.desiredAngularVel (estAngleErr P pF r i) •
          unitTangential (estRelPos pF r i) +
        rDot i := by rfl

@[simp]
theorem enclosingCtrl_apply {n : ℕ} [NeZero n] (P : SpacingPattern n) (k_z α₂ k_δ α₃ : ℝ)
    (pF r rDot : Fin n → Vec2) (i : Fin n) :
    enclosingCtrl P k_z α₂ k_δ α₃ pF r rDot i =
      enclosingRadialCtrl k_z α₂ (estRadiusErr P pF r i) • unitRadial (estRelPos pF r i) +
        enclosingAngularCtrl k_δ α₃ P.desiredAngularVel (estAngleErr P pF r i) •
          unitTangential (estRelPos pF r i) +
        rDot i := by rfl

/-- Closed-loop enclosing system driven by `enclosingCtrl` with non-vanishing estimated relative
positions $\Delta \mathbf{p}'_i(t) \ne 0$ for all $t \ge 0$. -/
def IsEnclosingClosedLoop {n : ℕ} [NeZero n] (P : SpacingPattern n) (k_z α₂ k_δ α₃ : ℝ)
    (pF r rDot : ℝ → Fin n → Vec2) : Prop :=
  (∀ i : Fin n, ∀ t ≥ 0, estRelPos (pF t) (r t) i ≠ 0) ∧
    (∀ i : Fin n, ContinuousOn (fun s ↦ r s i) (Ici 0)) ∧
    (∀ i : Fin n, ∀ t > 0, HasDerivAt (fun s ↦ r s i) (rDot t i) t) ∧
    (∀ i : Fin n, ∀ t ≥ 0,
      HasDerivAt (fun s ↦ pF s i) (enclosingCtrl P k_z α₂ k_δ α₃ (pF t) (r t) (rDot t) i) t)

theorem isEnclosingClosedLoop_def {n : ℕ} [NeZero n] (P : SpacingPattern n) (k_z α₂ k_δ α₃ : ℝ)
    (pF r rDot : ℝ → Fin n → Vec2) :
    IsEnclosingClosedLoop P k_z α₂ k_δ α₃ pF r rDot =
      ((∀ i : Fin n, ∀ t ≥ 0, estRelPos (pF t) (r t) i ≠ 0) ∧
        (∀ i : Fin n, ContinuousOn (fun s ↦ r s i) (Ici 0)) ∧
        (∀ i : Fin n, ∀ t > 0, HasDerivAt (fun s ↦ r s i) (rDot t i) t) ∧
        (∀ i : Fin n, ∀ t ≥ 0, HasDerivAt (fun s ↦ pF s i)
          (enclosingCtrl P k_z α₂ k_δ α₃ (pF t) (r t) (rDot t) i) t)) := by rfl

@[simp, grind =]
theorem isEnclosingClosedLoop_iff {n : ℕ} [NeZero n] {P : SpacingPattern n}
    {k_z α₂ k_δ α₃ : ℝ} {pF r rDot : ℝ → Fin n → Vec2} :
    IsEnclosingClosedLoop P k_z α₂ k_δ α₃ pF r rDot ↔
      (∀ i : Fin n, ∀ t ≥ 0, estRelPos (pF t) (r t) i ≠ 0) ∧
        (∀ i : Fin n, ContinuousOn (fun s ↦ r s i) (Ici 0)) ∧
        (∀ i : Fin n, ∀ t > 0, HasDerivAt (fun s ↦ r s i) (rDot t i) t) ∧
        (∀ i : Fin n, ∀ t ≥ 0, HasDerivAt (fun s ↦ pF s i)
          (enclosingCtrl P k_z α₂ k_δ α₃ (pF t) (r t) (rDot t) i) t) := by rfl

theorem IsEnclosingClosedLoop.estRelPos_ne_zero {n : ℕ} [NeZero n] {P : SpacingPattern n}
    {k_z α₂ k_δ α₃ : ℝ} {pF r rDot : ℝ → Fin n → Vec2}
    (hcl : IsEnclosingClosedLoop P k_z α₂ k_δ α₃ pF r rDot) (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    estRelPos (pF t) (r t) i ≠ 0 :=
  (isEnclosingClosedLoop_iff.mp hcl).1 i t ht

theorem IsEnclosingClosedLoop.continuousOn_pF {n : ℕ} [NeZero n] {P : SpacingPattern n}
    {k_z α₂ k_δ α₃ : ℝ} {pF r rDot : ℝ → Fin n → Vec2}
    (hcl : IsEnclosingClosedLoop P k_z α₂ k_δ α₃ pF r rDot) (i : Fin n) :
    ContinuousOn (fun s ↦ pF s i) (Ici 0) := fun t ht ↦
  ((isEnclosingClosedLoop_iff.mp hcl).2.2.2 i t ht).continuousAt.continuousWithinAt

theorem IsEnclosingClosedLoop.continuousOn_estRelPos {n : ℕ} [NeZero n] {P : SpacingPattern n}
    {k_z α₂ k_δ α₃ : ℝ} {pF r rDot : ℝ → Fin n → Vec2}
    (hcl : IsEnclosingClosedLoop P k_z α₂ k_δ α₃ pF r rDot) (i : Fin n) :
    ContinuousOn (fun s ↦ estRelPos (pF s) (r s) i) (Ici 0) := by
  simp_rw [estRelPos_apply]
  exact (hcl.continuousOn_pF i).sub ((isEnclosingClosedLoop_iff.mp hcl).2.1 i)

theorem IsEnclosingClosedLoop.hasDerivAt_estRelPos {n : ℕ} [NeZero n] {P : SpacingPattern n}
    {k_z α₂ k_δ α₃ : ℝ} {pF r rDot : ℝ → Fin n → Vec2}
    (hcl : IsEnclosingClosedLoop P k_z α₂ k_δ α₃ pF r rDot) (i : Fin n) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ estRelPos (pF s) (r s) i)
      (enclosingRadialCtrl k_z α₂ (estRadiusErr P (pF t) (r t) i) •
          unitRadial (estRelPos (pF t) (r t) i) +
        enclosingAngularCtrl k_δ α₃ P.desiredAngularVel (estAngleErr P (pF t) (r t) i) •
          unitTangential (estRelPos (pF t) (r t) i)) t := by
  have hsub := ((isEnclosingClosedLoop_iff.mp hcl).2.2.2 i t ht.le).sub
    ((isEnclosingClosedLoop_iff.mp hcl).2.2.1 i t ht)
  have hfun : ((fun s ↦ pF s i) - fun s ↦ r s i) = fun s ↦ estRelPos (pF s) (r s) i := by
    ext s k
    simp [estRelPos_apply]
  rw [hfun] at hsub
  exact hsub.congr_deriv (by rw [enclosingCtrl_apply, add_sub_cancel_right])

/-- Build an `IsEnclosingClosedLoop` instance from a continuous estimator trajectory
`IsContinuousEstimatorTraj` and a follower trajectory driven by `enclosingCtrl` with
`estimatorStateDeriv`. -/
theorem isEnclosingClosedLoop_of_estimator {n m : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {obs : Fin n → Fin m → Prop} [DecidableRel obs]
    {pL vL : ℝ → Fin m → Vec2} {k_e α₁ : ℝ} {Φ r : ℝ → Fin n → Vec2}
    (htraj : IsContinuousEstimatorTraj G obs pL k_e α₁ Φ r)
    (hp : IsLeaderTrajectory m pL vL) {P : SpacingPattern n} {k_z α₂ k_δ α₃ : ℝ}
    {pF : ℝ → Fin n → Vec2}
    (hfol : IsFollowerTrajectory n pF
      (fun t ↦ enclosingCtrl P k_z α₂ k_δ α₃ (pF t) (r t)
        (estimatorStateDeriv G obs vL k_e α₁ r t)))
    (hne : ∀ i : Fin n, ∀ t ≥ 0, estRelPos (pF t) (r t) i ≠ 0) :
    IsEnclosingClosedLoop P k_z α₂ k_δ α₃ pF r (estimatorStateDeriv G obs vL k_e α₁ r) :=
  isEnclosingClosedLoop_iff.mpr ⟨hne, fun i ↦ htraj.continuousOn_r hp i,
    fun i _ ht ↦ htraj.hasDerivAt_r hp i ht,
    fun i t ht ↦ (isFollowerTrajectory_iff _ _ _).mp hfol i t ht⟩

/-! ### 2. Smooth Angle Lifting and Polar Coordinate Derivatives -/

/-- Continuous angle lift `θ : ℝ → ℝ` of a planar curve `γ : ℝ → Vec2` on `S : Set ℝ`. -/
def IsAngleLiftOn (γ : ℝ → Vec2) (S : Set ℝ) (θ : ℝ → ℝ) : Prop :=
  ContinuousOn θ S ∧ ∀ t ∈ S, γ t = ‖γ t‖ • mkVec2 (Real.cos (θ t)) (Real.sin (θ t))

theorem isAngleLiftOn_def (γ : ℝ → Vec2) (S : Set ℝ) (θ : ℝ → ℝ) :
    IsAngleLiftOn γ S θ =
      (ContinuousOn θ S ∧ ∀ t ∈ S, γ t = ‖γ t‖ • mkVec2 (Real.cos (θ t)) (Real.sin (θ t))) := by
  rfl

@[simp, grind =]
theorem isAngleLiftOn_iff {γ : ℝ → Vec2} {S : Set ℝ} {θ : ℝ → ℝ} :
    IsAngleLiftOn γ S θ ↔
      ContinuousOn θ S ∧ ∀ t ∈ S, γ t = ‖γ t‖ • mkVec2 (Real.cos (θ t)) (Real.sin (θ t)) := by
  rfl

private noncomputable def vec2ToComplexCLM : Vec2 →L[ℝ] ℂ :=
  ({ toFun := fun v ↦ ⟨v 0, v 1⟩
     map_add' := fun _ _ ↦ Complex.ext (by simp) (by simp)
     map_smul' := fun _ _ ↦ Complex.ext (by simp) (by simp) } :
    Vec2 →ₗ[ℝ] ℂ).toContinuousLinearMap

private noncomputable def coordCLM (k : Fin 2) : Vec2 →L[ℝ] ℝ :=
  ({ toFun := fun v ↦ v k
     map_add' := fun _ _ ↦ by simp
     map_smul' := fun _ _ ↦ by simp } : Vec2 →ₗ[ℝ] ℝ).toContinuousLinearMap

private lemma exists_int_of_exp_mul_I_eq {a b : ℝ}
    (h : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I)) :
    ∃ k : ℤ, a = b + (k : ℝ) * (2 * Real.pi) := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  refine ⟨k, ?_⟩
  have hre := congrArg (fun z : ℂ ↦ (z / Complex.I).re) hk
  have hterm : ((k : ℂ) * (2 * ↑Real.pi * Complex.I) / Complex.I).re =
      (k : ℝ) * (2 * Real.pi) := by
    rw [mul_div_assoc, mul_div_cancel_right₀ _ Complex.I_ne_zero]
    norm_cast
  simp only [mul_div_cancel_right₀ _ Complex.I_ne_zero, Complex.ofReal_re] at hre
  simpa [hterm] using hre

/-- Every continuous nowhere-vanishing planar curve on `[0, ∞)` admits a global continuous angle
lift `θ` on `[0, ∞)`. -/
theorem exists_isAngleLift_Ici {γ : ℝ → Vec2} (hcont : ContinuousOn γ (Ici 0))
    (hne : ∀ t ≥ 0, γ t ≠ 0) :
    ∃ θ : ℝ → ℝ, IsAngleLiftOn γ (Ici 0) θ := by
  let f : ℝ → ℂ := fun t ↦ vec2ToComplexCLM (γ t)
  have hnorm_eq : ∀ t : ℝ, ‖f t‖ = ‖γ t‖ := fun t ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, norm_sq_vec2]
    dsimp [f, vec2ToComplexCLM]
    ring
  have hf_cont : ContinuousOn f (Ici 0) := vec2ToComplexCLM.continuous.comp_continuousOn hcont
  have hf_ne : ∀ t ≥ 0, f t ≠ 0 := fun t ht h0 ↦
    hne t ht (norm_eq_zero.mp (by rw [← hnorm_eq t, h0, norm_zero]))
  have hpiece : ∀ n : ℕ, ∃ g : ℝ → ℝ, Complex.IsArgLift f 0 ((n : ℝ) + 1) g := fun n ↦
    Complex.exists_isArgLift (by positivity) (hf_cont.mono fun _ ht ↦ ht.1)
      fun t ht ↦ hf_ne t ht.1
  let ψ₀ : ℕ → ℝ → ℝ := fun n ↦ Classical.choose (hpiece n)
  have hψ₀ : ∀ n : ℕ, Complex.IsArgLift f 0 ((n : ℝ) + 1) (ψ₀ n) :=
    fun n ↦ Classical.choose_spec (hpiece n)
  have hex_shift : ∀ n : ℕ, ∃ m : ℤ, ψ₀ 0 0 = ψ₀ n 0 + (m : ℝ) * (2 * Real.pi) := fun n ↦ by
    have hn0 := (hψ₀ n).2 0 ⟨le_rfl, by positivity⟩
    have h00 := (hψ₀ 0).2 0 ⟨le_rfl, by norm_num⟩
    have hfn : (‖f 0‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hf_ne 0 le_rfl))
    exact exists_int_of_exp_mul_I_eq (mul_left_cancel₀ hfn (h00.symm.trans hn0))
  let shift : ℕ → ℤ := fun n ↦ Classical.choose (hex_shift n)
  let θn : ℕ → ℝ → ℝ := fun n t ↦ ψ₀ n t + (shift n : ℝ) * (2 * Real.pi)
  have hθn_lift : ∀ n : ℕ, Complex.IsArgLift f 0 ((n : ℝ) + 1) (θn n) := fun n ↦ by
    refine ⟨(hψ₀ n).1.add continuousOn_const, fun t ht ↦ ?_⟩
    have hexp :
        Complex.exp ((θn n t : ℂ) * Complex.I) = Complex.exp ((ψ₀ n t : ℂ) * Complex.I) := by
      rw [show (θn n t : ℂ) * Complex.I =
          (ψ₀ n t : ℂ) * Complex.I + (shift n : ℂ) * (2 * ↑Real.pi * Complex.I) by
        dsimp [θn]; push_cast; ring]
      rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp]
    exact (hψ₀ n).2 t ht
  have hθn_zero : ∀ n : ℕ, θn n 0 = ψ₀ 0 0 := fun n ↦ (Classical.choose_spec (hex_shift n)).symm
  have hagree : ∀ m n : ℕ, ∀ t ∈ Icc (0 : ℝ) ((min m n : ℝ) + 1), θn m t = θn n t := by
    intro m n t ht
    have hm_sub : Icc (0 : ℝ) ((min m n : ℝ) + 1) ⊆ Icc 0 ((m : ℝ) + 1) :=
      Icc_subset_Icc_right (by exact_mod_cast Nat.add_le_add_right (min_le_left m n) 1)
    have hn_sub : Icc (0 : ℝ) ((min m n : ℝ) + 1) ⊆ Icc 0 ((n : ℝ) + 1) :=
      Icc_subset_Icc_right (by exact_mod_cast Nat.add_le_add_right (min_le_right m n) 1)
    have hm_lift : Complex.IsArgLift f 0 ((min m n : ℝ) + 1) (θn m) :=
      ⟨(hθn_lift m).1.mono hm_sub, fun s hs ↦ (hθn_lift m).2 s (hm_sub hs)⟩
    have hn_lift : Complex.IsArgLift f 0 ((min m n : ℝ) + 1) (θn n) :=
      ⟨(hθn_lift n).1.mono hn_sub, fun s hs ↦ (hθn_lift n).2 s (hn_sub hs)⟩
    obtain ⟨c, hc⟩ := Complex.exists_int_forall_eq_add_of_isArgLift (by positivity)
      (fun s hs ↦ hf_ne s hs.1) hm_lift hn_lift
    have hc0 : (c : ℝ) * (2 * Real.pi) = 0 := by
      have h0 := hc 0 ⟨le_rfl, by positivity⟩
      rw [hθn_zero m, hθn_zero n] at h0
      linarith
    rw [hc t ht, hc0, add_zero]
  let θ : ℝ → ℝ := fun t ↦ θn ⌊t⌋₊ t
  refine ⟨θ, fun t₀ (ht₀ : 0 ≤ t₀) ↦ ?_, fun t (ht : 0 ≤ t) ↦ ?_⟩
  · let N : ℕ := ⌊t₀⌋₊
    have ht₀_lt : t₀ < (N : ℝ) + 1 := Nat.lt_floor_add_one t₀
    have heq_on : Set.EqOn θ (θn N) (Ico 0 ((N : ℝ) + 1)) := fun s hs ↦ by
      refine hagree ⌊s⌋₊ N s ⟨hs.1, ?_⟩
      rw [← min_add_add_right]
      exact le_min (Nat.lt_floor_add_one s).le hs.2.le
    have hc_Ico : ContinuousWithinAt θ (Ico 0 ((N : ℝ) + 1)) t₀ :=
      ((hθn_lift N).1 t₀ ⟨ht₀, ht₀_lt.le⟩ |>.mono Ico_subset_Icc_self).congr
        heq_on (heq_on ⟨ht₀, ht₀_lt⟩)
    have hmem : Ico (0 : ℝ) ((N : ℝ) + 1) ∈ 𝓝[Ici (0 : ℝ)] t₀ :=
      inter_mem_nhdsWithin _ (Iio_mem_nhds ht₀_lt)
    exact hc_Ico.mono_of_mem_nhdsWithin hmem
  · have hmem : t ∈ Icc (0 : ℝ) ((⌊t⌋₊ : ℝ) + 1) := ⟨ht, (Nat.lt_floor_add_one t).le⟩
    have hrep := (hθn_lift ⌊t⌋₊).2 t hmem
    have hre := congrArg Complex.re hrep
    have him := congrArg Complex.im hrep
    have hf0 : (f t).re = γ t 0 := rfl
    have hf1 : (f t).im = γ t 1 := rfl
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re, hnorm_eq t, hf0] at hre
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im, hnorm_eq t, hf1] at him
    ext j
    fin_cases j
    · simpa [θ, mkVec2_apply_zero] using hre
    · simpa [θ, mkVec2_apply_one] using him

/-- Time derivative of `‖γ s‖` in `Vec2`: `d/dt ‖γ t‖ = ⟪unitRadial (γ t), γ' t⟫_ℝ`. -/
theorem hasDerivAt_norm_vec2 {γ : ℝ → Vec2} {v : Vec2} {t : ℝ} (hγ : HasDerivAt γ v t)
    (hne : γ t ≠ 0) :
    HasDerivAt (fun s ↦ ‖γ s‖) ⟪unitRadial (γ t), v⟫_ℝ t := by
  have hnorm_pos : 0 < ‖γ t‖ := norm_pos_iff.mpr hne
  have hsqrt := hγ.norm_sq.sqrt (sq_pos_of_pos hnorm_pos).ne'
  have heq : (fun s ↦ Real.sqrt (‖γ s‖ ^ 2)) = (fun s ↦ ‖γ s‖) :=
    funext fun s ↦ Real.sqrt_sq (norm_nonneg _)
  rw [heq] at hsqrt
  refine hsqrt.congr_deriv ?_
  rw [Real.sqrt_sq hnorm_pos.le, unitRadial_apply, real_inner_smul_left]
  field_simp [hnorm_pos.ne']

/-- Time derivative of a continuous angle lift `θ` on `[0, ∞)` at any `t > 0` where `γ` is
differentiable and non-vanishing: `θ' t = ⟪unitTangential (γ t), γ' t⟫_ℝ / ‖γ t‖`. -/
theorem hasDerivAt_isAngleLift {γ : ℝ → Vec2} {θ : ℝ → ℝ} {v : Vec2} {t : ℝ}
    (hlift : IsAngleLiftOn γ (Ici 0) θ) (ht : 0 < t) (hne : γ t ≠ 0) (hγ : HasDerivAt γ v t) :
    HasDerivAt θ (⟪unitTangential (γ t), v⟫_ℝ / ‖γ t‖) t := by
  have hnorm_pos : 0 < ‖γ t‖ := norm_pos_iff.mpr hne
  have hθ_cont : ContinuousAt θ t :=
    (isAngleLiftOn_iff.mp hlift).1.continuousAt (Ici_mem_nhds ht)
  let w₁ : ℝ → ℝ := fun s ↦ -Real.sin (θ t) * γ s 0 + Real.cos (θ t) * γ s 1
  have hev_ne : ∀ᶠ s in 𝓝 t, γ s ≠ 0 :=
    (hγ.continuousAt.norm.eventually (Ioi_mem_nhds hnorm_pos)).mono fun _ hs ↦ norm_pos_iff.mp hs
  have hev_ang : ∀ᶠ s in 𝓝 t, |θ s - θ t| < Real.pi / 2 := by
    have hdiff : ContinuousAt (fun s ↦ |θ s - θ t|) t := (hθ_cont.sub continuousAt_const).abs
    have hlim : Tendsto (fun s ↦ |θ s - θ t|) (𝓝 t) (𝓝 0) := by
      simpa only [sub_self, abs_zero] using hdiff.tendsto
    exact hlim (Iio_mem_nhds (by positivity))
  have hev_eq : (fun s ↦ θ t + Real.arcsin (w₁ s / ‖γ s‖)) =ᶠ[𝓝 t] θ := by
    filter_upwards [Ici_mem_nhds ht, hev_ne, hev_ang] with s hs hs_ne hs_ang
    have hrep := (isAngleLiftOn_iff.mp hlift).2 s hs
    have hs0 : γ s 0 = ‖γ s‖ * Real.cos (θ s) := by
      simpa [mkVec2_apply_zero] using congrArg (fun w : Vec2 ↦ w 0) hrep
    have hs1 : γ s 1 = ‖γ s‖ * Real.sin (θ s) := by
      simpa [mkVec2_apply_one] using congrArg (fun w : Vec2 ↦ w 1) hrep
    have hw_div : w₁ s / ‖γ s‖ = Real.sin (θ s - θ t) := by
      dsimp [w₁]
      rw [hs0, hs1, Real.sin_sub]
      field_simp [norm_ne_zero_iff.mpr hs_ne]
      ring
    rw [hw_div, Real.arcsin_sin (by linarith [(abs_lt.mp hs_ang).1])
      (by linarith [(abs_lt.mp hs_ang).2])]
    ring
  have hw₁_deriv : HasDerivAt w₁ (-Real.sin (θ t) * v 0 + Real.cos (θ t) * v 1) t :=
    (((coordCLM 0).hasFDerivAt.comp_hasDerivAt t hγ).const_mul (-Real.sin (θ t))).add
      (((coordCLM 1).hasFDerivAt.comp_hasDerivAt t hγ).const_mul (Real.cos (θ t)))
  have hrep_t := (isAngleLiftOn_iff.mp hlift).2 t ht.le
  have ht0 : γ t 0 = ‖γ t‖ * Real.cos (θ t) := by
    simpa [mkVec2_apply_zero] using congrArg (fun w : Vec2 ↦ w 0) hrep_t
  have ht1 : γ t 1 = ‖γ t‖ * Real.sin (θ t) := by
    simpa [mkVec2_apply_one] using congrArg (fun w : Vec2 ↦ w 1) hrep_t
  have hw₁_t : w₁ t = 0 := by dsimp [w₁]; rw [ht0, ht1]; ring
  have harcsin : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - (w₁ t / ‖γ t‖) ^ 2))
      (w₁ t / ‖γ t‖) := by
    rw [hw₁_t, zero_div]
    exact Real.hasDerivAt_arcsin (by norm_num) (by norm_num)
  have hfull := (harcsin.comp t
    (hw₁_deriv.div (hasDerivAt_norm_vec2 hγ hne) hnorm_pos.ne')).const_add (θ t)
  refine (hfull.congr_of_eventuallyEq hev_eq.symm).congr_deriv ?_
  have htang : ⟪unitTangential (γ t), v⟫_ℝ = -Real.sin (θ t) * v 0 + Real.cos (θ t) * v 1 := by
    rw [unitTangential_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.smul_apply, smul_eq_mul,
      mkVec2_apply_zero, mkVec2_apply_one, ht0, ht1]
    field_simp [hnorm_pos.ne']
  rw [hw₁_t, zero_div, zero_mul, sub_zero, zero_pow two_ne_zero, sub_zero, Real.sqrt_one,
    div_one, one_mul, htang]
  field_simp [hnorm_pos.ne']

/-- Any angle `θ` satisfying `v = ‖v‖ • mkVec2 (cos θ) (sin θ)` (`v ≠ 0`) differs from
`planarAngle v` by an integer multiple of `2 * π`. -/
theorem exists_int_eq_add_of_cos_sin_eq {v : Vec2} (hv : v ≠ 0) {θ : ℝ}
    (hθ : v = ‖v‖ • mkVec2 (Real.cos θ) (Real.sin θ)) :
    ∃ k : ℤ, θ = planarAngle v + (k : ℝ) * (2 * Real.pi) := by
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hcan := vec2_eq_norm_smul_cos_sin v
  have hcos : Real.cos θ = Real.cos (planarAngle v) :=
    mul_left_cancel₀ hnorm <| by
      simpa [mkVec2_apply_zero] using congrArg (fun w : Vec2 ↦ w 0) (hθ.symm.trans hcan)
  have hsin : Real.sin θ = Real.sin (planarAngle v) :=
    mul_left_cancel₀ hnorm <| by
      simpa [mkVec2_apply_one] using congrArg (fun w : Vec2 ↦ w 1) (hθ.symm.trans hcan)
  apply exists_int_of_exp_mul_I_eq
  apply Complex.ext
  · simp [Complex.exp_ofReal_mul_I_re, hcos]
  · simp [Complex.exp_ofReal_mul_I_im, hsin]

/-- Range bound: `includedAngle (fun j ↦ planarAngle (v j)) i` always lies in `[0, 2 * π)`. -/
theorem includedAngle_planarAngle_mem_Ico {n : ℕ} [NeZero n] (v : Fin n → Vec2) (i : Fin n) :
    includedAngle (fun j ↦ planarAngle (v j)) i ∈ Set.Ico 0 (2 * Real.pi) := by
  have hi_lo : -Real.pi < planarAngle (v i) := neg_pi_lt_planarAngle _
  have hi_hi : planarAngle (v i) ≤ Real.pi := planarAngle_le_pi _
  have hn_lo : -Real.pi < planarAngle (v (cyclicNext i)) := neg_pi_lt_planarAngle _
  have hn_hi : planarAngle (v (cyclicNext i)) ≤ Real.pi := planarAngle_le_pi _
  rw [includedAngle_def, angleWrapOffset_def]
  split_ifs with h
  · simp only [add_zero]; exact ⟨h, by linarith⟩
  · exact ⟨by linarith, by linarith [not_le.mp h]⟩

/-- Uniqueness on `[0, 2 * π)`: if `θ_i, θ_{i_+}` lift `v_i, v_{i_+} ≠ 0` and
`θ_{i_+} - θ_i + k * (2 * π) ∈ [0, 2 * π)`, then it equals
`includedAngle (fun j ↦ planarAngle (v j)) i`. -/
theorem includedAngle_eq_lift_diff_of_mem_Ico {n : ℕ} [NeZero n] (v : Fin n → Vec2) (i : Fin n)
    (hvi : v i ≠ 0) (hvn : v (cyclicNext i) ≠ 0) {θi θn : ℝ}
    (hi : v i = ‖v i‖ • mkVec2 (Real.cos θi) (Real.sin θi))
    (hn : v (cyclicNext i) = ‖v (cyclicNext i)‖ • mkVec2 (Real.cos θn) (Real.sin θn))
    {k : ℤ} (hmem : θn - θi + (k : ℝ) * (2 * Real.pi) ∈ Set.Ico 0 (2 * Real.pi)) :
    includedAngle (fun j ↦ planarAngle (v j)) i = θn - θi + (k : ℝ) * (2 * Real.pi) := by
  obtain ⟨mi, hmi⟩ := exists_int_eq_add_of_cos_sin_eq hvi hi
  obtain ⟨mn, hmn⟩ := exists_int_eq_add_of_cos_sin_eq hvn hn
  have hmem_inc := includedAngle_planarAngle_mem_Ico v i
  have hpi : 0 < Real.pi := Real.pi_pos
  have hex_m : ∃ m : ℤ, includedAngle (fun j ↦ planarAngle (v j)) i =
      (θn - θi + (k : ℝ) * (2 * Real.pi)) + (m : ℝ) * (2 * Real.pi) := by
    rw [includedAngle_def, angleWrapOffset_def]
    split_ifs
    · refine ⟨mi - mn - k, ?_⟩; push_cast; linarith
    · refine ⟨mi - mn - k + 1, ?_⟩; push_cast; linarith
  obtain ⟨m, hm⟩ := hex_m
  have hm_lt : m < 1 := by exact_mod_cast (by nlinarith [hmem.1, hmem_inc.2] : (m : ℝ) < 1)
  have hm_gt : -1 < m := by exact_mod_cast (by nlinarith [hmem.2, hmem_inc.1] : (-1 : ℝ) < m)
  have hm_zero : m = 0 := by omega
  rw [hm, hm_zero, Int.cast_zero, zero_mul, add_zero]

/-- Open-interval version of `includedAngle_eq_lift_diff_of_mem_Ico` for `(0, 2 * π)`. -/
theorem includedAngle_eq_lift_diff_of_mem_Ioo {n : ℕ} [NeZero n] (v : Fin n → Vec2) (i : Fin n)
    (hvi : v i ≠ 0) (hvn : v (cyclicNext i) ≠ 0) {θi θn : ℝ}
    (hi : v i = ‖v i‖ • mkVec2 (Real.cos θi) (Real.sin θi))
    (hn : v (cyclicNext i) = ‖v (cyclicNext i)‖ • mkVec2 (Real.cos θn) (Real.sin θn))
    {k : ℤ} (hmem : θn - θi + (k : ℝ) * (2 * Real.pi) ∈ Set.Ioo 0 (2 * Real.pi)) :
    includedAngle (fun j ↦ planarAngle (v j)) i = θn - θi + (k : ℝ) * (2 * Real.pi) :=
  includedAngle_eq_lift_diff_of_mem_Ico v i hvi hvn hi hn (Ioo_subset_Ico_self hmem)

/-! ### 3. Closed-Loop Polar Error Dynamics and Eq. (16)/(20) Counterexample -/

/-- Exact closed-loop derivative of the estimated radius `estRadius (pF s) (r s) i` for `t > 0`:
$\dot{\rho}'_i = -k_z z_i^{1/\alpha_2}$ (correcting the printed $1/2$ typo in eqs. 12 and 19). -/
theorem hasDerivAt_estRadius {n : ℕ} [NeZero n] {P : SpacingPattern n} {k_z α₂ k_δ α₃ : ℝ}
    {pF r rDot : ℝ → Fin n → Vec2} (hcl : IsEnclosingClosedLoop P k_z α₂ k_δ α₃ pF r rDot)
    (i : Fin n) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ estRadius (pF s) (r s) i)
      (enclosingRadialCtrl k_z α₂ (estRadiusErr P (pF t) (r t) i)) t := by
  have hne : estRelPos (pF t) (r t) i ≠ 0 := hcl.estRelPos_ne_zero i ht.le
  have hder := hasDerivAt_norm_vec2 (hcl.hasDerivAt_estRelPos i ht) hne
  simp_rw [← estRadius_apply] at hder
  refine hder.congr_deriv ?_
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_unitRadial_of_ne_zero hne, inner_unitRadial_unitTangential, one_pow, mul_one, mul_zero,
    add_zero]

/-- Exact closed-loop derivative of the estimated radial error `estRadiusErr P (pF s) (r s) i`
for `t > 0`: $\dot{z}_i = -k_z z_i^{1/\alpha_2}$. -/
theorem hasDerivAt_estRadiusErr {n : ℕ} [NeZero n] {P : SpacingPattern n} {k_z α₂ k_δ α₃ : ℝ}
    {pF r rDot : ℝ → Fin n → Vec2} (hcl : IsEnclosingClosedLoop P k_z α₂ k_δ α₃ pF r rDot)
    (i : Fin n) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ estRadiusErr P (pF s) (r s) i)
      (enclosingRadialCtrl k_z α₂ (estRadiusErr P (pF t) (r t) i)) t := by
  simpa only [estRadiusErr_apply] using (hasDerivAt_estRadius hcl i ht).sub_const P.desiredRadius

/-- Closed-loop derivative of any continuous angle lift `θ i` for `t > 0`:
$\dot{\theta}'_i = (k_\delta \delta_i^{1/\alpha_3} + w_d) / \rho'_i$ (eq. 13). -/
theorem hasDerivAt_angleLift_of_closedLoop {n : ℕ} [NeZero n] {P : SpacingPattern n}
    {k_z α₂ k_δ α₃ : ℝ} {pF r rDot : ℝ → Fin n → Vec2}
    (hcl : IsEnclosingClosedLoop P k_z α₂ k_δ α₃ pF r rDot) {θ : Fin n → ℝ → ℝ}
    (hlift : ∀ j : Fin n, IsAngleLiftOn (fun s ↦ estRelPos (pF s) (r s) j) (Ici 0) (θ j))
    (i : Fin n) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (θ i)
      (enclosingAngularCtrl k_δ α₃ P.desiredAngularVel (estAngleErr P (pF t) (r t) i) /
        estRadius (pF t) (r t) i) t := by
  have hne : estRelPos (pF t) (r t) i ≠ 0 := hcl.estRelPos_ne_zero i ht.le
  have hder := hasDerivAt_isAngleLift (hlift i) ht hne (hcl.hasDerivAt_estRelPos i ht)
  have hperp : ⟪unitTangential (estRelPos (pF t) (r t) i),
      unitRadial (estRelPos (pF t) (r t) i)⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_unitRadial_unitTangential]
  refine hder.congr_deriv ?_
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hperp,
    real_inner_self_eq_norm_sq, norm_unitTangential_of_ne_zero hne, one_pow, mul_zero, mul_one,
    zero_add, estRadius_apply]

/-- Exact time-derivative formula for `estAngleErr`:
$\dot{\delta}_i = a_i^{-1} \bigl((k_\delta \delta_{i_+}^{1/\alpha_3} + w_d) / \rho'_{i_+} -
(k_\delta \delta_i^{1/\alpha_3} + w_d) / \rho'_i\bigr)$. -/
noncomputable def exactAngleErrDeriv {n : ℕ} [NeZero n] (P : SpacingPattern n) (k_δ α₃ : ℝ)
    (ρ δ : Fin n → ℝ) (i : Fin n) : ℝ :=
  (enclosingAngularCtrl k_δ α₃ P.desiredAngularVel (δ (cyclicNext i)) / ρ (cyclicNext i) -
      enclosingAngularCtrl k_δ α₃ P.desiredAngularVel (δ i) / ρ i) /
    P.desiredAngles i

theorem exactAngleErrDeriv_def {n : ℕ} [NeZero n] (P : SpacingPattern n) (k_δ α₃ : ℝ)
    (ρ δ : Fin n → ℝ) :
    exactAngleErrDeriv P k_δ α₃ ρ δ = fun i ↦
      (enclosingAngularCtrl k_δ α₃ P.desiredAngularVel (δ (cyclicNext i)) / ρ (cyclicNext i) -
          enclosingAngularCtrl k_δ α₃ P.desiredAngularVel (δ i) / ρ i) /
        P.desiredAngles i := by rfl

@[simp]
theorem exactAngleErrDeriv_apply {n : ℕ} [NeZero n] (P : SpacingPattern n) (k_δ α₃ : ℝ)
    (ρ δ : Fin n → ℝ) (i : Fin n) :
    exactAngleErrDeriv P k_δ α₃ ρ δ i =
      (enclosingAngularCtrl k_δ α₃ P.desiredAngularVel (δ (cyclicNext i)) / ρ (cyclicNext i) -
          enclosingAngularCtrl k_δ α₃ P.desiredAngularVel (δ i) / ρ i) /
        P.desiredAngles i := by rfl

/-- Exact closed-loop derivative of `estAngleErr P (pF s) (r s) i` at any `t > 0` where
`0 < estIncludedAngle (pF t) (r t) i`. -/
theorem hasDerivAt_estAngleErr {n : ℕ} [NeZero n] {P : SpacingPattern n} {k_z α₂ k_δ α₃ : ℝ}
    {pF r rDot : ℝ → Fin n → Vec2} (hcl : IsEnclosingClosedLoop P k_z α₂ k_δ α₃ pF r rDot)
    (i : Fin n) {t : ℝ} (ht : 0 < t) (hpos : 0 < estIncludedAngle (pF t) (r t) i) :
    HasDerivAt (fun s ↦ estAngleErr P (pF s) (r s) i)
      (exactAngleErrDeriv P k_δ α₃ (estRadius (pF t) (r t))
        (estAngleErr P (pF t) (r t)) i) t := by
  have hlift_ex : ∀ j : Fin n, ∃ θj : ℝ → ℝ,
      IsAngleLiftOn (fun s ↦ estRelPos (pF s) (r s) j) (Ici 0) θj := fun j ↦
    exists_isAngleLift_Ici (hcl.continuousOn_estRelPos j) fun s hs ↦ hcl.estRelPos_ne_zero j hs
  let θ : Fin n → ℝ → ℝ := fun j ↦ Classical.choose (hlift_ex j)
  have hlift : ∀ j : Fin n, IsAngleLiftOn (fun s ↦ estRelPos (pF s) (r s) j) (Ici 0) (θ j) :=
    fun j ↦ Classical.choose_spec (hlift_ex j)
  obtain ⟨mi, hmi⟩ := exists_int_eq_add_of_cos_sin_eq (hcl.estRelPos_ne_zero i ht.le)
    ((isAngleLiftOn_iff.mp (hlift i)).2 t ht.le)
  obtain ⟨mn, hmn⟩ := exists_int_eq_add_of_cos_sin_eq (hcl.estRelPos_ne_zero (cyclicNext i) ht.le)
    ((isAngleLiftOn_iff.mp (hlift (cyclicNext i))).2 t ht.le)
  have hex_k : ∃ k : ℤ, estIncludedAngle (pF t) (r t) i =
      θ (cyclicNext i) t - θ i t + (k : ℝ) * (2 * Real.pi) := by
    rw [estIncludedAngle_apply, includedAngle_def, angleWrapOffset_def]
    split_ifs
    · refine ⟨mi - mn, ?_⟩; simp only [estRelAngle_apply]; push_cast; linarith
    · refine ⟨mi - mn + 1, ?_⟩; simp only [estRelAngle_apply]; push_cast; linarith
  obtain ⟨k, hk⟩ := hex_k
  have hmem_t : θ (cyclicNext i) t - θ i t + (k : ℝ) * (2 * Real.pi) ∈ Set.Ioo 0 (2 * Real.pi) :=
    ⟨hk ▸ hpos, hk ▸ (includedAngle_planarAngle_mem_Ico (estRelPos (pF t) (r t)) i).2⟩
  have hc_diff : ContinuousAt (fun s ↦ θ (cyclicNext i) s - θ i s + (k : ℝ) * (2 * Real.pi)) t :=
    (((isAngleLiftOn_iff.mp (hlift (cyclicNext i))).1.continuousAt (Ici_mem_nhds ht)).sub
      ((isAngleLiftOn_iff.mp (hlift i)).1.continuousAt (Ici_mem_nhds ht))).add continuousAt_const
  have hev_eq : (fun s ↦ estAngleErr P (pF s) (r s) i) =ᶠ[𝓝 t] fun s ↦
      (θ (cyclicNext i) s - θ i s + (k : ℝ) * (2 * Real.pi)) / P.desiredAngles i - 1 := by
    filter_upwards [Ici_mem_nhds ht, hc_diff.eventually (isOpen_Ioo.mem_nhds hmem_t)]
      with s hs hs_mem
    have hs_inc := includedAngle_eq_lift_diff_of_mem_Ioo (estRelPos (pF s) (r s)) i
      (hcl.estRelPos_ne_zero i hs) (hcl.estRelPos_ne_zero (cyclicNext i) hs)
      ((isAngleLiftOn_iff.mp (hlift i)).2 s hs)
      ((isAngleLiftOn_iff.mp (hlift (cyclicNext i))).2 s hs) hs_mem
    rw [estAngleErr_apply, estIncludedAngle_apply, estRelAngle_def, hs_inc]
  have hdn := hasDerivAt_angleLift_of_closedLoop hcl hlift (cyclicNext i) ht
  have hdi := hasDerivAt_angleLift_of_closedLoop hcl hlift i ht
  exact (((hdn.sub hdi).add_const _).div_const (P.desiredAngles i)).sub_const 1
    |>.congr_of_eventuallyEq hev_eq

/-- When all estimated radii coincide (`∀ j, ρ j = ρ₀`), `exactAngleErrDeriv` agrees with
`angleConsensusField`. -/
theorem exactAngleErrDeriv_eq_angleConsensusField_of_uniform_radii {n : ℕ} [NeZero n]
    (P : SpacingPattern n) (k_δ α₃ ρ₀ : ℝ) (hρ : ρ₀ ≠ 0)
    (ha : ∀ i : Fin n, P.desiredAngles i ≠ 0) (δ : Fin n → ℝ) (i : Fin n) :
    exactAngleErrDeriv P k_δ α₃ (fun _ ↦ ρ₀) δ i =
      angleConsensusField k_δ α₃ P.desiredAngles (fun _ ↦ ρ₀) δ i := by
  rw [exactAngleErrDeriv_apply, angleConsensusField_apply, enclosingAngularCtrl_apply,
    enclosingAngularCtrl_apply]
  have hai : P.desiredAngles i ≠ 0 := ha i
  field_simp [hρ, hai]
  ring

/-- **Counterexample to eqs. (16) and (20) under heterogeneous radii**: whenever `2 ≤ n`,
`w_d > 0`, and `ρ 0 ≠ ρ 1`, `angleConsensusField` vanishes at `δ = 0` while `exactAngleErrDeriv`
is strictly nonzero (because $\mathbf{L}_\theta$ and $\mathbf{D}^{-1}$ do not commute). -/
theorem eq16_eq20_heterogeneous_radii_counterexample {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {P : SpacingPattern n} (hw : 0 < P.desiredAngularVel) (ha : P.desiredAngles 0 ≠ 0)
    (k_δ α₃ : ℝ) {ρ : Fin n → ℝ} (hρ0 : 0 < ρ 0) (hρ1 : 0 < ρ 1) (hne : ρ 0 ≠ ρ 1) :
    exactAngleErrDeriv P k_δ α₃ ρ 0 0 ≠ 0 ∧
      angleConsensusField k_δ α₃ P.desiredAngles ρ 0 0 = 0 ∧
      exactAngleErrDeriv P k_δ α₃ ρ 0 0 ≠
        angleConsensusField k_δ α₃ P.desiredAngles ρ 0 0 := by
  have hc0 : cyclicNext (0 : Fin n) = ⟨1, by omega⟩ := by
    ext
    simp [cyclicNext_apply, Nat.mod_eq_of_lt (by omega : 1 < n)]
  have h1_eq : (⟨1, by omega⟩ : Fin n) = 1 := by
    ext
    simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  have h_exact : exactAngleErrDeriv P k_δ α₃ ρ 0 0 =
      P.desiredAngularVel * (ρ 0 - ρ 1) / (ρ 1 * ρ 0 * P.desiredAngles 0) := by
    rw [exactAngleErrDeriv_apply, hc0, h1_eq]
    simp only [Pi.zero_apply, enclosingAngularCtrl_apply, ODE.signedPow_zero, mul_zero, zero_add]
    field_simp [hρ0.ne', hρ1.ne', ha]
  have h_ne0 : exactAngleErrDeriv P k_δ α₃ ρ 0 0 ≠ 0 := by
    rw [h_exact]
    exact div_ne_zero (mul_ne_zero hw.ne' (sub_ne_zero.mpr hne))
      (mul_ne_zero (mul_ne_zero hρ1.ne' hρ0.ne') ha)
  have h_acf : angleConsensusField k_δ α₃ P.desiredAngles ρ 0 0 = 0 := by
    rw [angleConsensusField_zero, Pi.zero_apply]
  exact ⟨h_ne0, h_acf, by rw [h_acf]; exact h_ne0⟩

end Papers.arxiv_2202_00347
