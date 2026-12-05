module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iasson Karafyllis, Dionysis Theodosis,
   Markos Papageorgiou, "Constructing Artificial Traffic Fluids by Designing Cruise
   Controllers", arXiv:2203.02788 (v1), https://arxiv.org/abs/2203.02788. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Vehicular Model, State Space, Potentials, and Control Lyapunov Functions (`arXiv:2203.02788`)

Formalizes the lane-free multi-vehicle state space, bicycle steering input transformation, road
geometry, elliptical distance, open state space, admissible repulsive potentials and viscosity
kernels, inviscid regime predicate, and Newtonian and Pseudo-Relativistic Control Lyapunov
Functions (NCC and PRCC) under standard Lean axioms.

## Main declarations

In `namespace Papers.arxiv_2203_02788`:
* `TrafficState`, `posX`, `posY`, `heading`, `speed`, `mkTrafficState`, `trafficState_ext`,
  `contDiff_mkTrafficState`, `contDiffOn_mkTrafficState`, `hasDerivWithinAt_trafficState_iff`,
  `hasDerivAt_trafficState_iff`: $4n$-dimensional state space, coordinate API, smoothness, and
  derivative criteria.
* `steeringAngle`, `bicycle_angular_rate_eq`: front-wheel steering angle transformation
  $\delta_i = \arctan(\sigma_i v_i^{-1} u_i)$ and kinematic angular-rate equivalence.
* `RoadGeometry`, `IsAdmissibleRoad`, `stateBox`, `ellipticalDistSq`, `ellipticalDist`,
  `roadDomain`, `nonempty_roadDomain`: road geometry, elliptical distance, and open state space
  $\Omega$.
* `CruisePotentials`, `IsAdmissiblePotentials`, `IsInviscid`: potentials $V_{i,j}$, $U_i$,
  viscosity kernels $\kappa_{i,j}$, cutoff $\lambda$, derivative vanishing above $\lambda$, and
  inviscid controller predicate.
* `newtonianCLF`, `relativisticCLF`, `potentialBarrierSum`: Newtonian and Pseudo-Relativistic
  CLFs $H$ and $H_R$, with nonnegativity and $C^1$ regularity on $\Omega$.

## Source correspondence

From `2-D_ACC_SCL.tex` (`arXiv:2203.02788v1`, 2022):
* `\eqref{GrindEQ__2_1_}`–`\eqref{GrindEQ__2_7_}`: `steeringAngle`, `bicycle_angular_rate_eq`,
  `stateBox`, `IsAdmissibleRoad`, `ellipticalDist`, `TrafficState`, `roadDomain`.
* Section 3.1 (`\eqref{GrindEQ__3_1_}`–`\eqref{GrindEQ__3_9_}`, line 164) and
  `\eqref{GrindEQ__3_18_}`: `CruisePotentials`, `IsAdmissiblePotentials`, `IsInviscid`,
  `newtonianCLF`, `relativisticCLF`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_02788

open Filter Set Topology
open scoped BigOperators

/-! ### 1. State Space, Coordinate Calculus, and Bicycle Steering Transformation -/

section StateSpace

/-- The $4n$-dimensional Euclidean state space of $n$ vehicles storing longitudinal position $x$,
lateral position $y$, heading angle $\theta$, and speed $v$. -/
abbrev TrafficState (n : ℕ) := EuclideanSpace ℝ (Fin 4 × Fin n)

/-- Longitudinal position `x_i` of vehicle `i`. -/
def posX {n : ℕ} (w : TrafficState n) (i : Fin n) : ℝ := w (0, i)
/-- Lateral position `y_i` of vehicle `i`. -/
def posY {n : ℕ} (w : TrafficState n) (i : Fin n) : ℝ := w (1, i)
/-- Heading angle `θ_i` of vehicle `i`. -/
def heading {n : ℕ} (w : TrafficState n) (i : Fin n) : ℝ := w (2, i)
/-- Speed `v_i` of vehicle `i`. -/
def speed {n : ℕ} (w : TrafficState n) (i : Fin n) : ℝ := w (3, i)
/-- Constructs a `TrafficState n` from component vectors `x y θ v : Fin n → ℝ`. -/
def mkTrafficState {n : ℕ} (x y θ v : Fin n → ℝ) : TrafficState n :=
  (WithLp.equiv 2 (Fin 4 × Fin n → ℝ)).symm fun p ↦
    match p.1 with | ⟨0, _⟩ => x p.2 | ⟨1, _⟩ => y p.2 | ⟨2, _⟩ => θ p.2 | ⟨3, _⟩ => v p.2

lemma posX_def {n : ℕ} (w : TrafficState n) (i : Fin n) : posX w i = w (0, i) := by rfl
lemma posY_def {n : ℕ} (w : TrafficState n) (i : Fin n) : posY w i = w (1, i) := by rfl
lemma heading_def {n : ℕ} (w : TrafficState n) (i : Fin n) : heading w i = w (2, i) := by rfl
lemma speed_def {n : ℕ} (w : TrafficState n) (i : Fin n) : speed w i = w (3, i) := by rfl
lemma mkTrafficState_def {n : ℕ} (x y θ v : Fin n → ℝ) :
    mkTrafficState x y θ v = (WithLp.equiv 2 (Fin 4 × Fin n → ℝ)).symm fun p ↦
      match p.1 with | ⟨0, _⟩ => x p.2 | ⟨1, _⟩ => y p.2 | ⟨2, _⟩ => θ p.2 | ⟨3, _⟩ => v p.2 := by
  rfl

@[simp, grind =] theorem posX_mkTrafficState {n : ℕ} (x y θ v : Fin n → ℝ) (i : Fin n) :
    posX (mkTrafficState x y θ v) i = x i := by rfl
@[simp, grind =] theorem posY_mkTrafficState {n : ℕ} (x y θ v : Fin n → ℝ) (i : Fin n) :
    posY (mkTrafficState x y θ v) i = y i := by rfl
@[simp, grind =] theorem heading_mkTrafficState {n : ℕ} (x y θ v : Fin n → ℝ) (i : Fin n) :
    heading (mkTrafficState x y θ v) i = θ i := by rfl
@[simp, grind =] theorem speed_mkTrafficState {n : ℕ} (x y θ v : Fin n → ℝ) (i : Fin n) :
    speed (mkTrafficState x y θ v) i = v i := by rfl
@[simp, grind =] theorem mkTrafficState_eta {n : ℕ} (w : TrafficState n) :
    mkTrafficState (posX w) (posY w) (heading w) (speed w) = w := by
  ext ⟨k, i⟩; fin_cases k <;> rfl

/-- Extensionality for `TrafficState n` via its four vehicle coordinate families. -/
theorem trafficState_ext {n : ℕ} {w₁ w₂ : TrafficState n}
    (hx : ∀ i, posX w₁ i = posX w₂ i) (hy : ∀ i, posY w₁ i = posY w₂ i)
    (hθ : ∀ i, heading w₁ i = heading w₂ i) (hv : ∀ i, speed w₁ i = speed w₂ i) : w₁ = w₂ := by
  ext ⟨k, i⟩; fin_cases k <;> [exact hx i; exact hy i; exact hθ i; exact hv i]

@[simp, grind =] theorem posX_zero {n : ℕ} (i : Fin n) : posX (0 : TrafficState n) i = 0 := by rfl
@[simp, grind =] theorem posY_zero {n : ℕ} (i : Fin n) : posY (0 : TrafficState n) i = 0 := by rfl
@[simp, grind =] theorem heading_zero {n : ℕ} (i : Fin n) :
    heading (0 : TrafficState n) i = 0 := by rfl
@[simp, grind =] theorem speed_zero {n : ℕ} (i : Fin n) :
    speed (0 : TrafficState n) i = 0 := by rfl
@[simp, grind =] theorem posX_add {n : ℕ} (u w : TrafficState n) (i : Fin n) :
    posX (u + w) i = posX u i + posX w i := by rfl
@[simp, grind =] theorem posY_add {n : ℕ} (u w : TrafficState n) (i : Fin n) :
    posY (u + w) i = posY u i + posY w i := by rfl
@[simp, grind =] theorem heading_add {n : ℕ} (u w : TrafficState n) (i : Fin n) :
    heading (u + w) i = heading u i + heading w i := by rfl
@[simp, grind =] theorem speed_add {n : ℕ} (u w : TrafficState n) (i : Fin n) :
    speed (u + w) i = speed u i + speed w i := by rfl
@[simp, grind =] theorem posX_sub {n : ℕ} (u w : TrafficState n) (i : Fin n) :
    posX (u - w) i = posX u i - posX w i := by rfl
@[simp, grind =] theorem posY_sub {n : ℕ} (u w : TrafficState n) (i : Fin n) :
    posY (u - w) i = posY u i - posY w i := by rfl
@[simp, grind =] theorem heading_sub {n : ℕ} (u w : TrafficState n) (i : Fin n) :
    heading (u - w) i = heading u i - heading w i := by rfl
@[simp, grind =] theorem speed_sub {n : ℕ} (u w : TrafficState n) (i : Fin n) :
    speed (u - w) i = speed u i - speed w i := by rfl
@[simp, grind =] theorem posX_neg {n : ℕ} (w : TrafficState n) (i : Fin n) :
    posX (-w) i = -posX w i := by rfl
@[simp, grind =] theorem posY_neg {n : ℕ} (w : TrafficState n) (i : Fin n) :
    posY (-w) i = -posY w i := by rfl
@[simp, grind =] theorem heading_neg {n : ℕ} (w : TrafficState n) (i : Fin n) :
    heading (-w) i = -heading w i := by rfl
@[simp, grind =] theorem speed_neg {n : ℕ} (w : TrafficState n) (i : Fin n) :
    speed (-w) i = -speed w i := by rfl
@[simp, grind =] theorem posX_smul {n : ℕ} (c : ℝ) (w : TrafficState n) (i : Fin n) :
    posX (c • w) i = c * posX w i := by rfl
@[simp, grind =] theorem posY_smul {n : ℕ} (c : ℝ) (w : TrafficState n) (i : Fin n) :
    posY (c • w) i = c * posY w i := by rfl
@[simp, grind =] theorem heading_smul {n : ℕ} (c : ℝ) (w : TrafficState n) (i : Fin n) :
    heading (c • w) i = c * heading w i := by rfl
@[simp, grind =] theorem speed_smul {n : ℕ} (c : ℝ) (w : TrafficState n) (i : Fin n) :
    speed (c • w) i = c * speed w i := by rfl

/-- Longitudinal position projection `posX · i` is smooth of class `ContDiff ℝ ⊤`. -/
@[fun_prop] theorem contDiff_posX {n : ℕ} (i : Fin n) :
    ContDiff ℝ ⊤ (fun w : TrafficState n ↦ posX w i) := contDiff_piLp_apply 2
/-- Lateral position projection `posY · i` is smooth of class `ContDiff ℝ ⊤`. -/
@[fun_prop] theorem contDiff_posY {n : ℕ} (i : Fin n) :
    ContDiff ℝ ⊤ (fun w : TrafficState n ↦ posY w i) := contDiff_piLp_apply 2
/-- Heading angle projection `heading · i` is smooth of class `ContDiff ℝ ⊤`. -/
@[fun_prop] theorem contDiff_heading {n : ℕ} (i : Fin n) :
    ContDiff ℝ ⊤ (fun w : TrafficState n ↦ heading w i) := contDiff_piLp_apply 2
/-- Speed projection `speed · i` is smooth of class `ContDiff ℝ ⊤`. -/
@[fun_prop] theorem contDiff_speed {n : ℕ} (i : Fin n) :
    ContDiff ℝ ⊤ (fun w : TrafficState n ↦ speed w i) := contDiff_piLp_apply 2

/-- Assembling a `TrafficState n` from `C^m` coordinate families is `C^m`. -/
@[fun_prop] theorem contDiff_mkTrafficState {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} {n : ℕ} {x y θ v : E → Fin n → ℝ}
    (hx : ∀ i, ContDiff ℝ m (fun e ↦ x e i)) (hy : ∀ i, ContDiff ℝ m (fun e ↦ y e i))
    (hθ : ∀ i, ContDiff ℝ m (fun e ↦ θ e i)) (hv : ∀ i, ContDiff ℝ m (fun e ↦ v e i)) :
    ContDiff ℝ m (fun e ↦ mkTrafficState (x e) (y e) (θ e) (v e)) := by
  refine contDiff_piLp' 2 fun ⟨k, i⟩ ↦ ?_
  fin_cases k <;> [exact hx i; exact hy i; exact hθ i; exact hv i]

/-- Assembling a `TrafficState n` from `C^m` coordinate families on `s` is `C^m` on `s`. -/
theorem contDiffOn_mkTrafficState {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} {n : ℕ} {s : Set E} {x y θ v : E → Fin n → ℝ}
    (hx : ∀ i, ContDiffOn ℝ m (fun e ↦ x e i) s) (hy : ∀ i, ContDiffOn ℝ m (fun e ↦ y e i) s)
    (hθ : ∀ i, ContDiffOn ℝ m (fun e ↦ θ e i) s) (hv : ∀ i, ContDiffOn ℝ m (fun e ↦ v e i) s) :
    ContDiffOn ℝ m (fun e ↦ mkTrafficState (x e) (y e) (θ e) (v e)) s := by
  refine contDiffOn_piLp' 2 fun ⟨k, i⟩ ↦ ?_
  fin_cases k <;> [exact hx i; exact hy i; exact hθ i; exact hv i]

/-- Componentwise characterization of `HasDerivWithinAt` for trajectories in `TrafficState n`. -/
theorem hasDerivWithinAt_trafficState_iff {n : ℕ} {w : ℝ → TrafficState n}
    {w' : TrafficState n} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt w w' s t ↔
      (∀ i, HasDerivWithinAt (fun τ ↦ posX (w τ) i) (posX w' i) s t) ∧
      (∀ i, HasDerivWithinAt (fun τ ↦ posY (w τ) i) (posY w' i) s t) ∧
      (∀ i, HasDerivWithinAt (fun τ ↦ heading (w τ) i) (heading w' i) s t) ∧
      (∀ i, HasDerivWithinAt (fun τ ↦ speed (w τ) i) (speed w' i) s t) := by
  change HasFDerivWithinAt w (ContinuousLinearMap.toSpanSingleton ℝ w') s t ↔ _
  rw [hasFDerivWithinAt_piLp 2]
  have hcomp : ∀ p : Fin 4 × Fin n,
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 × Fin n ↦ ℝ) p ∘L
        ContinuousLinearMap.toSpanSingleton ℝ w') =
      ContinuousLinearMap.toSpanSingleton ℝ (w' p) := fun p ↦ by ext1; simp
  simp_rw [hcomp]
  change (∀ p : Fin 4 × Fin n, HasDerivWithinAt (fun τ ↦ w τ p) (w' p) s t) ↔ _
  refine ⟨fun h ↦ ⟨fun i ↦ h (0, i), fun i ↦ h (1, i), fun i ↦ h (2, i), fun i ↦ h (3, i)⟩, ?_⟩
  rintro ⟨hx, hy, hθ, hv⟩ ⟨k, i⟩; fin_cases k <;> [exact hx i; exact hy i; exact hθ i; exact hv i]

/-- Componentwise characterization of `HasDerivAt` for trajectories in `TrafficState n`. -/
theorem hasDerivAt_trafficState_iff {n : ℕ} {w : ℝ → TrafficState n} {w' : TrafficState n}
    {t : ℝ} :
    HasDerivAt w w' t ↔
      (∀ i, HasDerivAt (fun τ ↦ posX (w τ) i) (posX w' i) t) ∧
      (∀ i, HasDerivAt (fun τ ↦ posY (w τ) i) (posY w' i) t) ∧
      (∀ i, HasDerivAt (fun τ ↦ heading (w τ) i) (heading w' i) t) ∧
      (∀ i, HasDerivAt (fun τ ↦ speed (w τ) i) (speed w' i) t) := by
  simp only [← hasDerivWithinAt_univ, hasDerivWithinAt_trafficState_iff]

/-- Front-wheel steering angle `δ = arctan(σ v⁻¹ u)` transforming the kinematic bicycle angular
rate `σ⁻¹ v tan(δ)` for vehicle length `σ > 0` and speed `v > 0` into angular rate input `u`. -/
def steeringAngle (σ v u : ℝ) : ℝ := Real.arctan (σ * v⁻¹ * u)

lemma steeringAngle_def (σ v u : ℝ) : steeringAngle σ v u = Real.arctan (σ * v⁻¹ * u) := by rfl

@[simp, grind =] theorem steeringAngle_zero_right (σ v : ℝ) : steeringAngle σ v 0 = 0 := by
  simp [steeringAngle_def]

/-- The front-wheel steering angle `steeringAngle σ v u` lies strictly in `(-π / 2, π / 2)`. -/
theorem steeringAngle_mem_Ioo (σ v u : ℝ) :
    steeringAngle σ v u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  Real.arctan_mem_Ioo _

/-- Under the input transformation `δ = steeringAngle σ v u`, the bicycle angular rate
`σ⁻¹ v tan(δ)` equals `u` whenever `σ > 0` and `v > 0`. -/
theorem bicycle_angular_rate_eq {σ v : ℝ} (hσ : 0 < σ) (hv : 0 < v) (u : ℝ) :
    σ⁻¹ * v * Real.tan (steeringAngle σ v u) = u := by
  rw [steeringAngle_def, Real.tan_arctan]; field_simp [hσ.ne', hv.ne']

end StateSpace

/-! ### 2. Road Geometry, Elliptical Distance, and Open State Space -/

section RoadGeometry

/-- Road geometry and vehicle separation parameters for `n` vehicles on a lane-free road. -/
@[ext] structure RoadGeometry (n : ℕ) where
  /-- Half-width `a` of the road `ℝ × (-a, a)`. -/
  roadHalfWidth : ℝ
  /-- Road speed limit `v_max`. -/
  vMax : ℝ
  /-- Longitudinal speed set-point `v*`. -/
  vStar : ℝ
  /-- Safety bound `φ` on heading angles `(-φ, φ)`. -/
  phi : ℝ
  /-- Symmetric elliptical lateral weighting factors `p_{i,j} ≥ 1`. -/
  p : Fin n → Fin n → ℝ
  /-- Symmetric minimum safety distances `L_{i,j} > 0` for distinct vehicles `i ≠ j`. -/
  L : Fin n → Fin n → ℝ

/-- Admissibility conditions on `G : RoadGeometry n`. -/
def IsAdmissibleRoad {n : ℕ} (G : RoadGeometry n) : Prop :=
  0 < G.roadHalfWidth ∧ 0 < G.vMax ∧ 0 < G.vStar ∧ G.vStar < G.vMax ∧
  0 < G.phi ∧ G.phi < Real.pi / 2 ∧ G.vStar / G.vMax < Real.cos G.phi ∧
  (∀ i j, 1 ≤ G.p i j ∧ G.p i j = G.p j i) ∧
  (∀ i j, i ≠ j → 0 < G.L i j ∧ G.L i j = G.L j i)

lemma isAdmissibleRoad_def {n : ℕ} (G : RoadGeometry n) :
    IsAdmissibleRoad G ↔
      0 < G.roadHalfWidth ∧ 0 < G.vMax ∧ 0 < G.vStar ∧ G.vStar < G.vMax ∧
      0 < G.phi ∧ G.phi < Real.pi / 2 ∧ G.vStar / G.vMax < Real.cos G.phi ∧
      (∀ i j, 1 ≤ G.p i j ∧ G.p i j = G.p j i) ∧
      (∀ i j, i ≠ j → 0 < G.L i j ∧ G.L i j = G.L j i) := by rfl

namespace IsAdmissibleRoad
variable {n : ℕ} {G : RoadGeometry n}
lemma roadHalfWidth_pos (h : IsAdmissibleRoad G) : 0 < G.roadHalfWidth := h.1
lemma vMax_pos (h : IsAdmissibleRoad G) : 0 < G.vMax := h.2.1
lemma vStar_pos (h : IsAdmissibleRoad G) : 0 < G.vStar := h.2.2.1
lemma vStar_lt_vMax (h : IsAdmissibleRoad G) : G.vStar < G.vMax := h.2.2.2.1
lemma phi_pos (h : IsAdmissibleRoad G) : 0 < G.phi := h.2.2.2.2.1
lemma phi_lt_pi_div_two (h : IsAdmissibleRoad G) : G.phi < Real.pi / 2 := h.2.2.2.2.2.1
lemma vStar_div_vMax_lt_cos_phi (h : IsAdmissibleRoad G) :
    G.vStar / G.vMax < Real.cos G.phi := h.2.2.2.2.2.2.1
lemma one_le_p (h : IsAdmissibleRoad G) (i j : Fin n) : 1 ≤ G.p i j := (h.2.2.2.2.2.2.2.1 i j).1
lemma p_symm (h : IsAdmissibleRoad G) (i j : Fin n) :
    G.p i j = G.p j i := (h.2.2.2.2.2.2.2.1 i j).2
lemma L_pos (h : IsAdmissibleRoad G) {i j : Fin n} (hij : i ≠ j) :
    0 < G.L i j := (h.2.2.2.2.2.2.2.2 i j hij).1
lemma L_symm (h : IsAdmissibleRoad G) {i j : Fin n} (hij : i ≠ j) :
    G.L i j = G.L j i := (h.2.2.2.2.2.2.2.2 i j hij).2
lemma cos_phi_lt_one (h : IsAdmissibleRoad G) : Real.cos G.phi < 1 := by
  rw [← Real.cos_zero]
  exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_nonneg⟩
    ⟨h.phi_pos.le, by linarith [h.phi_lt_pi_div_two, Real.pi_pos]⟩ h.phi_pos
lemma one_sub_cos_phi_pos (h : IsAdmissibleRoad G) :
    0 < 1 - Real.cos G.phi := sub_pos.mpr h.cos_phi_lt_one
lemma one_sub_vStar_div_vMax_pos (h : IsAdmissibleRoad G) :
    0 < 1 - G.vStar / G.vMax := sub_pos.mpr ((div_lt_one h.vMax_pos).mpr h.vStar_lt_vMax)
lemma cos_phi_lt_cos_of_abs_lt (h : IsAdmissibleRoad G) {θ : ℝ} (hθ : |θ| < G.phi) :
    Real.cos G.phi < Real.cos θ := by
  rw [← Real.cos_abs θ]
  exact Real.strictAntiOn_cos ⟨abs_nonneg θ,
    (hθ.trans (by linarith [h.phi_lt_pi_div_two, Real.pi_pos])).le⟩
    ⟨h.phi_pos.le, by linarith [h.phi_lt_pi_div_two, Real.pi_pos]⟩ hθ
end IsAdmissibleRoad

/-- Open box of states `ℝⁿ × (-a, a)ⁿ × (-φ, φ)ⁿ × (0, v_max)ⁿ`. -/
def stateBox {n : ℕ} (G : RoadGeometry n) : Set (TrafficState n) :=
  {w | ∀ i, posY w i ∈ Ioo (-G.roadHalfWidth) G.roadHalfWidth ∧
    heading w i ∈ Ioo (-G.phi) G.phi ∧ speed w i ∈ Ioo 0 G.vMax}

lemma stateBox_def {n : ℕ} (G : RoadGeometry n) :
    stateBox G = {w | ∀ i, posY w i ∈ Ioo (-G.roadHalfWidth) G.roadHalfWidth ∧
      heading w i ∈ Ioo (-G.phi) G.phi ∧ speed w i ∈ Ioo 0 G.vMax} := by rfl

@[simp, grind =] theorem mem_stateBox_iff {n : ℕ} (G : RoadGeometry n) (w : TrafficState n) :
    w ∈ stateBox G ↔ ∀ i, -G.roadHalfWidth < posY w i ∧ posY w i < G.roadHalfWidth ∧
      -G.phi < heading w i ∧ heading w i < G.phi ∧ 0 < speed w i ∧ speed w i < G.vMax := by
  simp only [stateBox, mem_ofPred, mem_Ioo, and_assoc]

/-- The open state box `stateBox G` is open in `TrafficState n`. -/
theorem isOpen_stateBox {n : ℕ} (G : RoadGeometry n) : IsOpen (stateBox G) := by
  have heq : stateBox G = ⋂ i : Fin n,
      ((fun w : TrafficState n ↦ posY w i) ⁻¹' Ioo (-G.roadHalfWidth) G.roadHalfWidth ∩
        (fun w : TrafficState n ↦ heading w i) ⁻¹' Ioo (-G.phi) G.phi ∩
        (fun w : TrafficState n ↦ speed w i) ⁻¹' Ioo 0 G.vMax) := by
    ext w; simp [stateBox, and_assoc]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ ((isOpen_Ioo.preimage (contDiff_posY i).continuous).inter
    (isOpen_Ioo.preimage (contDiff_heading i).continuous)).inter
    (isOpen_Ioo.preimage (contDiff_speed i).continuous)

/-- Squared elliptical inter-vehicle distance `(x_i - x_j)^2 + p_{i,j} (y_i - y_j)^2`. -/
def ellipticalDistSq {n : ℕ} (G : RoadGeometry n) (w : TrafficState n) (i j : Fin n) : ℝ :=
  (posX w i - posX w j) ^ 2 + G.p i j * (posY w i - posY w j) ^ 2

/-- Elliptical inter-vehicle distance `√((x_i - x_j)^2 + p_{i,j} (y_i - y_j)^2)`. -/
def ellipticalDist {n : ℕ} (G : RoadGeometry n) (w : TrafficState n) (i j : Fin n) : ℝ :=
  Real.sqrt (ellipticalDistSq G w i j)

lemma ellipticalDistSq_def {n : ℕ} (G : RoadGeometry n) (w : TrafficState n) (i j : Fin n) :
    ellipticalDistSq G w i j =
      (posX w i - posX w j) ^ 2 + G.p i j * (posY w i - posY w j) ^ 2 := by rfl
lemma ellipticalDist_def {n : ℕ} (G : RoadGeometry n) (w : TrafficState n) (i j : Fin n) :
    ellipticalDist G w i j = Real.sqrt (ellipticalDistSq G w i j) := by rfl

/-- Nonnegativity of `ellipticalDistSq` under admissible road weights. -/
theorem ellipticalDistSq_nonneg {n : ℕ} {G : RoadGeometry n} (hG : IsAdmissibleRoad G)
    (w : TrafficState n) (i j : Fin n) : 0 ≤ ellipticalDistSq G w i j := by
  have hp : 0 ≤ G.p i j := zero_le_one.trans (hG.one_le_p i j)
  rw [ellipticalDistSq_def]; positivity

/-- Nonnegativity of `ellipticalDist`. -/
theorem ellipticalDist_nonneg {n : ℕ} (G : RoadGeometry n) (w : TrafficState n) (i j : Fin n) :
    0 ≤ ellipticalDist G w i j := Real.sqrt_nonneg _

/-- Squaring `ellipticalDist` recovers `ellipticalDistSq` under admissible road weights. -/
theorem ellipticalDist_sq {n : ℕ} {G : RoadGeometry n} (hG : IsAdmissibleRoad G)
    (w : TrafficState n) (i j : Fin n) :
    ellipticalDist G w i j ^ 2 = ellipticalDistSq G w i j :=
  Real.sq_sqrt (ellipticalDistSq_nonneg hG w i j)

/-- Symmetry of `ellipticalDist` under admissible road weights. -/
theorem ellipticalDist_symm {n : ℕ} {G : RoadGeometry n} (hG : IsAdmissibleRoad G)
    (w : TrafficState n) (i j : Fin n) :
    ellipticalDist G w i j = ellipticalDist G w j i := by
  have hsq : ellipticalDistSq G w i j = ellipticalDistSq G w j i := by
    simp only [ellipticalDistSq_def, hG.p_symm i j]; ring
  rw [ellipticalDist_def, ellipticalDist_def, hsq]

@[simp, grind =] theorem ellipticalDist_self {n : ℕ} (G : RoadGeometry n) (w : TrafficState n)
    (i : Fin n) : ellipticalDist G w i i = 0 := by simp [ellipticalDist_def, ellipticalDistSq_def]

/-- Longitudinal separation is bounded above by `ellipticalDist`. -/
theorem abs_posX_sub_le_ellipticalDist {n : ℕ} {G : RoadGeometry n} (hG : IsAdmissibleRoad G)
    (w : TrafficState n) (i j : Fin n) : |posX w i - posX w j| ≤ ellipticalDist G w i j := by
  have hp : 0 ≤ G.p i j := zero_le_one.trans (hG.one_le_p i j)
  rw [ellipticalDist_def, ellipticalDistSq_def]
  exact (Real.sqrt_sq_eq_abs _).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg hp (sq_nonneg _))))

/-- Weighted lateral separation `√p_{i,j} |y_i - y_j|` is bounded above by `ellipticalDist`. -/
theorem sqrt_p_mul_abs_posY_sub_le_ellipticalDist {n : ℕ} {G : RoadGeometry n}
    (hG : IsAdmissibleRoad G) (w : TrafficState n) (i j : Fin n) :
    Real.sqrt (G.p i j) * |posY w i - posY w j| ≤ ellipticalDist G w i j := by
  have hp : 0 ≤ G.p i j := zero_le_one.trans (hG.one_le_p i j)
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, Real.sq_sqrt hp, sq_abs, ellipticalDistSq_def]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Smoothness (`ContDiff ℝ ⊤`) of `ellipticalDistSq G · i j`. -/
@[fun_prop] theorem contDiff_ellipticalDistSq {n : ℕ} (G : RoadGeometry n) (i j : Fin n) :
    ContDiff ℝ ⊤ (fun w : TrafficState n ↦ ellipticalDistSq G w i j) := by
  simp_rw [ellipticalDistSq_def]; fun_prop

/-- Continuity of `ellipticalDist G · i j`. -/
@[fun_prop] theorem continuous_ellipticalDist {n : ℕ} (G : RoadGeometry n) (i j : Fin n) :
    Continuous (fun w : TrafficState n ↦ ellipticalDist G w i j) :=
  (contDiff_ellipticalDistSq G i j).continuous.sqrt

/-- The open invariant state space `Ω = {w ∈ S : ∀ i ≠ j, L_{i,j} < d_{i,j}}`. -/
def roadDomain {n : ℕ} (G : RoadGeometry n) : Set (TrafficState n) :=
  {w ∈ stateBox G | ∀ i j, i ≠ j → G.L i j < ellipticalDist G w i j}

lemma roadDomain_def {n : ℕ} (G : RoadGeometry n) :
    roadDomain G = {w ∈ stateBox G | ∀ i j, i ≠ j → G.L i j < ellipticalDist G w i j} := by rfl

@[simp, grind =] theorem mem_roadDomain_iff {n : ℕ} (G : RoadGeometry n) (w : TrafficState n) :
    w ∈ roadDomain G ↔ w ∈ stateBox G ∧ ∀ i j, i ≠ j → G.L i j < ellipticalDist G w i j := by rfl

/-- The state space `roadDomain G` is an open subset of `TrafficState n`. -/
theorem isOpen_roadDomain {n : ℕ} (G : RoadGeometry n) : IsOpen (roadDomain G) := by
  have heq : roadDomain G = stateBox G ∩ ⋂ p : {p : Fin n × Fin n // p.1 ≠ p.2},
      (fun w : TrafficState n ↦ ellipticalDist G w p.1.1 p.1.2) ⁻¹' Ioi (G.L p.1.1 p.1.2) := by
    ext w; simp [roadDomain]
  rw [heq]
  exact (isOpen_stateBox G).inter (isOpen_iInter_of_finite fun p ↦
    isOpen_Ioi.preimage (continuous_ellipticalDist G p.1.1 p.1.2))

/-- Pairwise elliptical distances are strictly positive on `roadDomain G` for `i ≠ j`. -/
theorem ellipticalDist_pos_of_mem_roadDomain {n : ℕ} {G : RoadGeometry n} (hG : IsAdmissibleRoad G)
    {w : TrafficState n} (hw : w ∈ roadDomain G) {i j : Fin n} (hij : i ≠ j) :
    0 < ellipticalDist G w i j := (hG.L_pos hij).trans (((mem_roadDomain_iff G w).mp hw).2 i j hij)

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `ellipticalDist G · i j` on `roadDomain G` for `i ≠ j`. -/
theorem contDiffOn_ellipticalDist {n : ℕ} {G : RoadGeometry n} (hG : IsAdmissibleRoad G)
    {i j : Fin n} (hij : i ≠ j) :
    ContDiffOn ℝ ⊤ (fun w : TrafficState n ↦ ellipticalDist G w i j) (roadDomain G) := by
  refine (contDiff_ellipticalDistSq G i j).contDiffOn.sqrt fun w hw ↦ ?_
  rw [← ellipticalDist_sq hG w i j]
  exact ne_of_gt (sq_pos_of_pos (ellipticalDist_pos_of_mem_roadDomain hG hw hij))

/-- Every admissible road geometry admits a valid state in `roadDomain G` for any `n : ℕ`. -/
theorem nonempty_roadDomain {n : ℕ} {G : RoadGeometry n} (hG : IsAdmissibleRoad G) :
    (roadDomain G).Nonempty := by
  let M : ℝ := 1 + ∑ a : Fin n, ∑ b : Fin n, |G.L a b|
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ a : Fin n, ∑ b : Fin n, |G.L a b| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let w : TrafficState n :=
    mkTrafficState (fun i ↦ (i : ℝ) * M) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ G.vStar)
  refine ⟨w, (mem_roadDomain_iff G w).mpr ⟨(mem_stateBox_iff G w).mpr fun _ ↦
    ⟨neg_lt_zero.mpr hG.roadHalfWidth_pos, hG.roadHalfWidth_pos,
      neg_lt_zero.mpr hG.phi_pos, hG.phi_pos, hG.vStar_pos, hG.vStar_lt_vMax⟩, fun i j hij ↦ ?_⟩⟩
  have hnat_gap : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
    have hne : ((i : ℤ) - (j : ℤ)) ≠ 0 := by intro h; apply hij; ext; omega
    exact_mod_cast Int.one_le_abs hne
  have hL_le : G.L i j ≤ ∑ a : Fin n, ∑ b : Fin n, |G.L a b| :=
    (le_abs_self (G.L i j)).trans ((Finset.single_le_sum (f := fun b ↦ |G.L i b|)
      (fun b _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans (Finset.single_le_sum
      (f := fun a ↦ ∑ b : Fin n, |G.L a b|)
      (fun a _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)))
  have hx : |posX w i - posX w j| = |(i : ℝ) - (j : ℝ)| * M := by
    simp only [w, posX_mkTrafficState, ← sub_mul, abs_mul, abs_of_pos hM_pos]
  have hM_le : M ≤ |(i : ℝ) - (j : ℝ)| * M := by
    simpa using mul_le_mul_of_nonneg_right hnat_gap hM_pos.le
  exact (show G.L i j < |posX w i - posX w j| by linarith).trans_le
    (abs_posX_sub_le_ellipticalDist hG w i j)

end RoadGeometry

/-! ### 3. Potential Functions, Viscosity Kernels, and Inviscid Regime -/

section CruisePotentials

/-- Potential and viscosity data for the cruise controllers. -/
@[ext] structure CruisePotentials (n : ℕ) where
  /-- Interaction cutoff distance `λ > max_{i ≠ j} L_{i,j}`. -/
  lam : ℝ
  /-- Pairwise inter-vehicle repulsive potentials `V_{i,j} : (L_{i,j}, ∞) → ℝ₊`. -/
  V : Fin n → Fin n → ℝ → ℝ
  /-- Road boundary repulsive potentials `U_i : (-a, a) → ℝ₊`. -/
  U : Fin n → ℝ → ℝ
  /-- Pairwise viscous interaction kernels `κ_{i,j} : (L_{i,j}, ∞) → ℝ₊`. -/
  kappa : Fin n → Fin n → ℝ → ℝ

/-- Admissibility conditions on `CruisePotentials n` relative to `G : RoadGeometry n`. -/
def IsAdmissiblePotentials {n : ℕ} (G : RoadGeometry n) (P : CruisePotentials n) : Prop :=
  0 < P.lam ∧ (∀ i j, i ≠ j → G.L i j < P.lam) ∧
  (∀ i j, i ≠ j → Tendsto (P.V i j) (𝓝[>] (G.L i j)) atTop) ∧
  (∀ i j, i ≠ j → ∀ d ≥ P.lam, P.V i j d = 0) ∧
  (∀ i j, i ≠ j → ∀ d > G.L i j, P.V i j d = P.V j i d) ∧
  (∀ i j, i ≠ j → ∀ d > G.L i j, 0 ≤ P.V i j d) ∧
  (∀ i j, i ≠ j → ContDiffOn ℝ 2 (P.V i j) (Ioi (G.L i j))) ∧
  (∀ i, Tendsto (P.U i) (𝓝[>] (-G.roadHalfWidth)) atTop) ∧
  (∀ i, Tendsto (P.U i) (𝓝[<] G.roadHalfWidth) atTop) ∧ (∀ i, P.U i 0 = 0) ∧
  (∀ i, ∀ y ∈ Ioo (-G.roadHalfWidth) G.roadHalfWidth, 0 ≤ P.U i y) ∧
  (∀ i, ContDiffOn ℝ 2 (P.U i) (Ioo (-G.roadHalfWidth) G.roadHalfWidth)) ∧
  (∀ i j, i ≠ j → ∀ d ≥ P.lam, P.kappa i j d = 0) ∧
  (∀ i j, i ≠ j → ∀ d > G.L i j, P.kappa i j d = P.kappa j i d) ∧
  (∀ i j, i ≠ j → ∀ d > G.L i j, 0 ≤ P.kappa i j d) ∧
  (∀ i j, i ≠ j → ContDiffOn ℝ 1 (P.kappa i j) (Ioi (G.L i j)))

lemma isAdmissiblePotentials_def {n : ℕ} (G : RoadGeometry n) (P : CruisePotentials n) :
    IsAdmissiblePotentials G P ↔ 0 < P.lam ∧ (∀ i j, i ≠ j → G.L i j < P.lam) ∧
      (∀ i j, i ≠ j → Tendsto (P.V i j) (𝓝[>] (G.L i j)) atTop) ∧
      (∀ i j, i ≠ j → ∀ d ≥ P.lam, P.V i j d = 0) ∧
      (∀ i j, i ≠ j → ∀ d > G.L i j, P.V i j d = P.V j i d) ∧
      (∀ i j, i ≠ j → ∀ d > G.L i j, 0 ≤ P.V i j d) ∧
      (∀ i j, i ≠ j → ContDiffOn ℝ 2 (P.V i j) (Ioi (G.L i j))) ∧
      (∀ i, Tendsto (P.U i) (𝓝[>] (-G.roadHalfWidth)) atTop) ∧
      (∀ i, Tendsto (P.U i) (𝓝[<] G.roadHalfWidth) atTop) ∧ (∀ i, P.U i 0 = 0) ∧
      (∀ i, ∀ y ∈ Ioo (-G.roadHalfWidth) G.roadHalfWidth, 0 ≤ P.U i y) ∧
      (∀ i, ContDiffOn ℝ 2 (P.U i) (Ioo (-G.roadHalfWidth) G.roadHalfWidth)) ∧
      (∀ i j, i ≠ j → ∀ d ≥ P.lam, P.kappa i j d = 0) ∧
      (∀ i j, i ≠ j → ∀ d > G.L i j, P.kappa i j d = P.kappa j i d) ∧
      (∀ i j, i ≠ j → ∀ d > G.L i j, 0 ≤ P.kappa i j d) ∧
      (∀ i j, i ≠ j → ContDiffOn ℝ 1 (P.kappa i j) (Ioi (G.L i j))) := by rfl

/-- Predicate characterizing inviscid cruise controllers (`κ_{i,j} ≡ 0` on `(L_{i,j}, ∞)`). -/
def IsInviscid {n : ℕ} (G : RoadGeometry n) (P : CruisePotentials n) : Prop :=
  ∀ i j, i ≠ j → ∀ d > G.L i j, P.kappa i j d = 0

lemma isInviscid_def {n : ℕ} (G : RoadGeometry n) (P : CruisePotentials n) :
    IsInviscid G P ↔ ∀ i j, i ≠ j → ∀ d > G.L i j, P.kappa i j d = 0 := by rfl
@[simp, grind =] theorem isInviscid_iff {n : ℕ} (G : RoadGeometry n) (P : CruisePotentials n) :
    IsInviscid G P ↔ ∀ i j, i ≠ j → ∀ d > G.L i j, P.kappa i j d = 0 := by rfl

namespace IsAdmissiblePotentials
variable {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
lemma lam_pos (h : IsAdmissiblePotentials G P) : 0 < P.lam := h.1
lemma L_lt_lam (h : IsAdmissiblePotentials G P) {i j : Fin n} (hij : i ≠ j) :
    G.L i j < P.lam := h.2.1 i j hij
lemma V_tendsto_top (h : IsAdmissiblePotentials G P) {i j : Fin n} (hij : i ≠ j) :
    Tendsto (P.V i j) (𝓝[>] (G.L i j)) atTop := h.2.2.1 i j hij
lemma V_eq_zero_of_lam_le (h : IsAdmissiblePotentials G P) {i j : Fin n} (hij : i ≠ j)
    {d : ℝ} (hd : P.lam ≤ d) : P.V i j d = 0 := h.2.2.2.1 i j hij d hd
lemma V_symm (h : IsAdmissiblePotentials G P) {i j : Fin n} (hij : i ≠ j)
    {d : ℝ} (hd : G.L i j < d) : P.V i j d = P.V j i d := h.2.2.2.2.1 i j hij d hd
lemma V_nonneg (h : IsAdmissiblePotentials G P) {i j : Fin n} (hij : i ≠ j)
    {d : ℝ} (hd : G.L i j < d) : 0 ≤ P.V i j d := h.2.2.2.2.2.1 i j hij d hd
lemma V_contDiffOn (h : IsAdmissiblePotentials G P) {i j : Fin n} (hij : i ≠ j) :
    ContDiffOn ℝ 2 (P.V i j) (Ioi (G.L i j)) := h.2.2.2.2.2.2.1 i j hij
lemma U_tendsto_bot (h : IsAdmissiblePotentials G P) (i : Fin n) :
    Tendsto (P.U i) (𝓝[>] (-G.roadHalfWidth)) atTop := h.2.2.2.2.2.2.2.1 i
lemma U_tendsto_top (h : IsAdmissiblePotentials G P) (i : Fin n) :
    Tendsto (P.U i) (𝓝[<] G.roadHalfWidth) atTop := h.2.2.2.2.2.2.2.2.1 i
lemma U_zero (h : IsAdmissiblePotentials G P) (i : Fin n) : P.U i 0 = 0 := h.2.2.2.2.2.2.2.2.2.1 i
lemma U_nonneg (h : IsAdmissiblePotentials G P) (i : Fin n) {y : ℝ}
    (hy : y ∈ Ioo (-G.roadHalfWidth) G.roadHalfWidth) :
    0 ≤ P.U i y := h.2.2.2.2.2.2.2.2.2.2.1 i y hy
lemma U_contDiffOn (h : IsAdmissiblePotentials G P) (i : Fin n) :
    ContDiffOn ℝ 2 (P.U i) (Ioo (-G.roadHalfWidth) G.roadHalfWidth) := h.2.2.2.2.2.2.2.2.2.2.2.1 i
lemma kappa_eq_zero_of_lam_le (h : IsAdmissiblePotentials G P) {i j : Fin n} (hij : i ≠ j)
    {d : ℝ} (hd : P.lam ≤ d) : P.kappa i j d = 0 := h.2.2.2.2.2.2.2.2.2.2.2.2.1 i j hij d hd
lemma kappa_symm (h : IsAdmissiblePotentials G P) {i j : Fin n} (hij : i ≠ j)
    {d : ℝ} (hd : G.L i j < d) : P.kappa i j d = P.kappa j i d :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j hij d hd
lemma kappa_nonneg (h : IsAdmissiblePotentials G P) {i j : Fin n} (hij : i ≠ j)
    {d : ℝ} (hd : G.L i j < d) : 0 ≤ P.kappa i j d := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j hij d hd
lemma kappa_contDiffOn (h : IsAdmissiblePotentials G P) {i j : Fin n} (hij : i ≠ j) :
    ContDiffOn ℝ 1 (P.kappa i j) (Ioi (G.L i j)) := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i j hij

/-- First derivative of `P.V i j` vanishes for `P.lam ≤ d`. -/
theorem deriv_V_eq_zero_of_lam_le (hP : IsAdmissiblePotentials G P) {i j : Fin n} (hij : i ≠ j)
    {d : ℝ} (hd : P.lam ≤ d) : deriv (P.V i j) d = 0 :=
  ((hasDerivWithinAt_const d (Ioi d) (0 : ℝ)).congr
    (fun _ hx ↦ hP.V_eq_zero_of_lam_le hij (hd.trans hx.le))
    (hP.V_eq_zero_of_lam_le hij hd)).deriv_eq_zero (uniqueDiffWithinAt_Ioi d)
/-- Second derivative of `P.V i j` vanishes for `P.lam ≤ d`. -/
theorem deriv_deriv_V_eq_zero_of_lam_le (hP : IsAdmissiblePotentials G P) {i j : Fin n}
    (hij : i ≠ j) {d : ℝ} (hd : P.lam ≤ d) : deriv (deriv (P.V i j)) d = 0 :=
  ((hasDerivWithinAt_const d (Ioi d) (0 : ℝ)).congr
    (fun _ hx ↦ hP.deriv_V_eq_zero_of_lam_le hij (hd.trans hx.le))
    (hP.deriv_V_eq_zero_of_lam_le hij hd)).deriv_eq_zero (uniqueDiffWithinAt_Ioi d)
/-- First derivative of `P.kappa i j` vanishes for `P.lam ≤ d`. -/
theorem deriv_kappa_eq_zero_of_lam_le (hP : IsAdmissiblePotentials G P) {i j : Fin n}
    (hij : i ≠ j) {d : ℝ} (hd : P.lam ≤ d) : deriv (P.kappa i j) d = 0 :=
  ((hasDerivWithinAt_const d (Ioi d) (0 : ℝ)).congr
    (fun _ hx ↦ hP.kappa_eq_zero_of_lam_le hij (hd.trans hx.le))
    (hP.kappa_eq_zero_of_lam_le hij hd)).deriv_eq_zero (uniqueDiffWithinAt_Ioi d)
/-- Symmetry of `deriv (P.V i j)` for `d > G.L i j`. -/
theorem deriv_V_symm (hP : IsAdmissiblePotentials G P) {i j : Fin n} (hij : i ≠ j)
    {d : ℝ} (hd : G.L i j < d) : deriv (P.V i j) d = deriv (P.V j i) d :=
  (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hd) fun _ hx ↦ hP.V_symm hij hx).deriv_eq
/-- Symmetry of `deriv (P.kappa i j)` for `d > G.L i j`. -/
theorem deriv_kappa_symm (hP : IsAdmissiblePotentials G P) {i j : Fin n} (hij : i ≠ j)
    {d : ℝ} (hd : G.L i j < d) : deriv (P.kappa i j) d = deriv (P.kappa j i) d :=
  (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hd) fun _ hx ↦ hP.kappa_symm hij hx).deriv_eq
end IsAdmissiblePotentials
end CruisePotentials

/-! ### 4. Control Lyapunov Functions -/

section ControlLyapunovFunctions

/-- Newtonian Control Lyapunov Function `H(w)`. -/
def newtonianCLF {n : ℕ} (G : RoadGeometry n) (P : CruisePotentials n) (A b : ℝ)
    (w : TrafficState n) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, (speed w i * Real.cos (heading w i) - G.vStar) ^ 2 +
    (b / 2) * ∑ i, speed w i ^ 2 * Real.sin (heading w i) ^ 2 + ∑ i, P.U i (posY w i) +
    (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, P.V i j (ellipticalDist G w i j) +
    A * ∑ i, (1 / (Real.cos (heading w i) - Real.cos G.phi) - 1 / (1 - Real.cos G.phi))

/-- Pseudo-Relativistic Control Lyapunov Function `H_R(w)`. -/
def relativisticCLF {n : ℕ} (G : RoadGeometry n) (P : CruisePotentials n) (A b : ℝ)
    (w : TrafficState n) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ((speed w i * Real.cos (heading w i) - G.vStar) ^ 2 +
      b * speed w i ^ 2 * Real.sin (heading w i) ^ 2) / ((G.vMax - speed w i) * speed w i) +
    ∑ i, P.U i (posY w i) +
    (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, P.V i j (ellipticalDist G w i j) +
    A * ∑ i, (1 / (Real.cos (heading w i) - Real.cos G.phi) - 1 / (1 - Real.cos G.phi))

lemma newtonianCLF_def {n : ℕ} (G : RoadGeometry n) (P : CruisePotentials n) (A b : ℝ)
    (w : TrafficState n) : newtonianCLF G P A b w =
      (1 / 2 : ℝ) * ∑ i, (speed w i * Real.cos (heading w i) - G.vStar) ^ 2 +
        (b / 2) * ∑ i, speed w i ^ 2 * Real.sin (heading w i) ^ 2 + ∑ i, P.U i (posY w i) +
        (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, P.V i j (ellipticalDist G w i j) +
        A * ∑ i, (1 / (Real.cos (heading w i) - Real.cos G.phi) - 1 / (1 - Real.cos G.phi)) := by
  rfl

lemma relativisticCLF_def {n : ℕ} (G : RoadGeometry n) (P : CruisePotentials n) (A b : ℝ)
    (w : TrafficState n) : relativisticCLF G P A b w =
      (1 / 2 : ℝ) * ∑ i, ((speed w i * Real.cos (heading w i) - G.vStar) ^ 2 +
          b * speed w i ^ 2 * Real.sin (heading w i) ^ 2) / ((G.vMax - speed w i) * speed w i) +
        ∑ i, P.U i (posY w i) +
        (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, P.V i j (ellipticalDist G w i j) +
        A * ∑ i, (1 / (Real.cos (heading w i) - Real.cos G.phi) - 1 / (1 - Real.cos G.phi)) := by
  rfl

/-- Shared potential-and-angle-barrier energy common to `newtonianCLF` and `relativisticCLF`. -/
def potentialBarrierSum {n : ℕ} (G : RoadGeometry n) (P : CruisePotentials n) (A : ℝ)
    (w : TrafficState n) : ℝ :=
  ∑ i, P.U i (posY w i) +
    (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, P.V i j (ellipticalDist G w i j) +
    A * ∑ i, (1 / (Real.cos (heading w i) - Real.cos G.phi) - 1 / (1 - Real.cos G.phi))

lemma potentialBarrierSum_def {n : ℕ} (G : RoadGeometry n) (P : CruisePotentials n) (A : ℝ)
    (w : TrafficState n) : potentialBarrierSum G P A w =
      ∑ i, P.U i (posY w i) +
        (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, P.V i j (ellipticalDist G w i j) +
        A * ∑ i, (1 / (Real.cos (heading w i) - Real.cos G.phi) - 1 / (1 - Real.cos G.phi)) := by
  rfl

/-- Decomposition of `newtonianCLF` into kinetic energy plus `potentialBarrierSum`. -/
theorem newtonianCLF_eq_add_potential {n : ℕ} (G : RoadGeometry n) (P : CruisePotentials n)
    (A b : ℝ) (w : TrafficState n) :
    newtonianCLF G P A b w =
      ((1 / 2 : ℝ) * ∑ i, (speed w i * Real.cos (heading w i) - G.vStar) ^ 2 +
        (b / 2) * ∑ i, speed w i ^ 2 * Real.sin (heading w i) ^ 2) +
      potentialBarrierSum G P A w := by
  simp only [newtonianCLF_def, potentialBarrierSum_def]; ring

/-- Decomposition of `relativisticCLF` into kinetic energy plus `potentialBarrierSum`. -/
theorem relativisticCLF_eq_add_potential {n : ℕ} (G : RoadGeometry n) (P : CruisePotentials n)
    (A b : ℝ) (w : TrafficState n) :
    relativisticCLF G P A b w =
      (1 / 2 : ℝ) * ∑ i, ((speed w i * Real.cos (heading w i) - G.vStar) ^ 2 +
        b * speed w i ^ 2 * Real.sin (heading w i) ^ 2) / ((G.vMax - speed w i) * speed w i) +
      potentialBarrierSum G P A w := by
  simp only [relativisticCLF_def, potentialBarrierSum_def]; ring

/-- Nonnegativity of each vehicle's heading-angle barrier penalty on `roadDomain G`. -/
theorem angleBarrierTerm_nonneg {n : ℕ} {G : RoadGeometry n} (hG : IsAdmissibleRoad G)
    {w : TrafficState n} (hw : w ∈ roadDomain G) (i : Fin n) :
    0 ≤ 1 / (Real.cos (heading w i) - Real.cos G.phi) - 1 / (1 - Real.cos G.phi) := by
  have hmem := (mem_stateBox_iff G w).mp ((mem_roadDomain_iff G w).mp hw).1 i
  exact sub_nonneg.mpr (one_div_le_one_div_of_le
    (sub_pos.mpr (hG.cos_phi_lt_cos_of_abs_lt (abs_lt.mpr ⟨hmem.2.2.1, hmem.2.2.2.1⟩)))
    (sub_le_sub_right (Real.cos_le_one _) _))

/-- Nonnegativity of `potentialBarrierSum G P A` on `roadDomain G`. -/
theorem potentialBarrierSum_nonneg {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    {A : ℝ} (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P) (hA : 0 < A)
    {w : TrafficState n} (hw : w ∈ roadDomain G) : 0 ≤ potentialBarrierSum G P A w := by
  have hw' := (mem_roadDomain_iff G w).mp hw
  have hbox := (mem_stateBox_iff G w).mp hw'.1
  have hU : 0 ≤ ∑ i, P.U i (posY w i) :=
    Finset.sum_nonneg fun i _ ↦ hP.U_nonneg i ⟨(hbox i).1, (hbox i).2.1⟩
  have hV : 0 ≤ (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, P.V i j (ellipticalDist G w i j) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun j hj ↦
      hP.V_nonneg (Finset.ne_of_mem_erase hj).symm (hw'.2 _ j (Finset.ne_of_mem_erase hj).symm))
  have hAng : 0 ≤ A * ∑ i, (1 / (Real.cos (heading w i) - Real.cos G.phi) -
      1 / (1 - Real.cos G.phi)) :=
    mul_nonneg hA.le (Finset.sum_nonneg fun i _ ↦ angleBarrierTerm_nonneg hG hw i)
  rw [potentialBarrierSum_def]; linarith

private lemma contDiffOn_potentialBarrierSum {n : ℕ} {G : RoadGeometry n}
    {P : CruisePotentials n} {A : ℝ} (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P) :
    ContDiffOn ℝ 1 (potentialBarrierSum G P A) (roadDomain G) := by
  rw [show potentialBarrierSum G P A = fun w ↦ _ from funext (potentialBarrierSum_def G P A)]
  have hU : ContDiffOn ℝ 1 (fun w ↦ ∑ i, P.U i (posY w i)) (roadDomain G) :=
    ContDiffOn.sum fun i _ ↦ ((hP.U_contDiffOn i).of_le (by norm_num)).comp
      ((contDiff_posY i).of_le le_top).contDiffOn fun w hw ↦ by
        have hbox := (mem_stateBox_iff G w).mp ((mem_roadDomain_iff G w).mp hw).1 i
        exact ⟨hbox.1, hbox.2.1⟩
  have hV : ContDiffOn ℝ 1 (fun w ↦ (1 / 2 : ℝ) *
      ∑ i, ∑ j ∈ Finset.univ.erase i, P.V i j (ellipticalDist G w i j)) (roadDomain G) :=
    contDiffOn_const.mul (ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j hj ↦
      ((hP.V_contDiffOn (Finset.ne_of_mem_erase hj).symm).of_le (by norm_num)).comp
        ((contDiffOn_ellipticalDist hG (Finset.ne_of_mem_erase hj).symm).of_le le_top)
        fun w hw ↦ ((mem_roadDomain_iff G w).mp hw).2 i j (Finset.ne_of_mem_erase hj).symm)
  have hAng : ContDiffOn ℝ 1 (fun w ↦ A * ∑ i, (1 / (Real.cos (heading w i) - Real.cos G.phi) -
      1 / (1 - Real.cos G.phi))) (roadDomain G) :=
    contDiffOn_const.mul (ContDiffOn.sum fun i _ ↦
      (contDiffOn_const.div (((Real.contDiff_cos.comp (contDiff_heading i)).sub
        (contDiff_const (c := Real.cos G.phi))).of_le le_top).contDiffOn fun w hw ↦ by
        have hbox := (mem_stateBox_iff G w).mp ((mem_roadDomain_iff G w).mp hw).1 i
        exact (sub_pos.mpr (hG.cos_phi_lt_cos_of_abs_lt
          (abs_lt.mpr ⟨hbox.2.2.1, hbox.2.2.2.1⟩))).ne').sub contDiffOn_const)
  exact (hU.add hV).add hAng

/-- `potentialBarrierSum G P A w` is bounded above by `newtonianCLF G P A b w`. -/
theorem potentialBarrierSum_le_newtonianCLF {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    {A b : ℝ} (hG : IsAdmissibleRoad G) (hb : 1 - G.vStar / G.vMax < b) {w : TrafficState n} :
    potentialBarrierSum G P A w ≤ newtonianCLF G P A b w := by
  have hb_pos : 0 < b := hG.one_sub_vStar_div_vMax_pos.trans hb
  have h1 : 0 ≤ (1 / 2 : ℝ) * ∑ i, (speed w i * Real.cos (heading w i) - G.vStar) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2 : 0 ≤ (b / 2) * ∑ i, speed w i ^ 2 * Real.sin (heading w i) ^ 2 :=
    mul_nonneg (half_pos hb_pos).le
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [newtonianCLF_eq_add_potential]; linarith

/-- Nonnegativity of `newtonianCLF G P A b` on `roadDomain G`. -/
theorem newtonianCLF_nonneg {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n} {A b : ℝ}
    (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P) (hA : 0 < A)
    (hb : 1 - G.vStar / G.vMax < b) {w : TrafficState n} (hw : w ∈ roadDomain G) :
    0 ≤ newtonianCLF G P A b w :=
  (potentialBarrierSum_nonneg hG hP hA hw).trans (potentialBarrierSum_le_newtonianCLF hG hb)

/-- Nonnegativity of each vehicle's relativistic kinetic summand on `roadDomain G`. -/
theorem relKinTerm_nonneg {n : ℕ} {G : RoadGeometry n} {b : ℝ} (hb : 0 < b)
    {w : TrafficState n} (hw : w ∈ roadDomain G) (k : Fin n) :
    0 ≤ ((speed w k * Real.cos (heading w k) - G.vStar) ^ 2 +
      b * speed w k ^ 2 * Real.sin (heading w k) ^ 2) / ((G.vMax - speed w k) * speed w k) := by
  have hbox := (mem_stateBox_iff G w).mp ((mem_roadDomain_iff G w).mp hw).1 k
  refine div_nonneg (add_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg hb.le (sq_nonneg _)) (sq_nonneg _)))
    (mul_nonneg (sub_pos.mpr hbox.2.2.2.2.2).le hbox.2.2.2.2.1.le)

/-- `potentialBarrierSum G P A w` is bounded above by `relativisticCLF G P A b w` on
`roadDomain G`. -/
theorem potentialBarrierSum_le_relativisticCLF {n : ℕ} {G : RoadGeometry n}
    {P : CruisePotentials n} {A b : ℝ} (hG : IsAdmissibleRoad G) (hb : 1 - G.vStar / G.vMax < b)
    {w : TrafficState n} (hw : w ∈ roadDomain G) :
    potentialBarrierSum G P A w ≤ relativisticCLF G P A b w := by
  have hb_pos : 0 < b := hG.one_sub_vStar_div_vMax_pos.trans hb
  have hkin : 0 ≤ (1 / 2 : ℝ) * ∑ k, ((speed w k * Real.cos (heading w k) - G.vStar) ^ 2 +
      b * speed w k ^ 2 * Real.sin (heading w k) ^ 2) / ((G.vMax - speed w k) * speed w k) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ relKinTerm_nonneg hb_pos hw k)
  rw [relativisticCLF_eq_add_potential]; linarith

/-- Nonnegativity of `relativisticCLF G P A b` on `roadDomain G`. -/
theorem relativisticCLF_nonneg {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n} {A b : ℝ}
    (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P) (hA : 0 < A)
    (hb : 1 - G.vStar / G.vMax < b) {w : TrafficState n} (hw : w ∈ roadDomain G) :
    0 ≤ relativisticCLF G P A b w :=
  (potentialBarrierSum_nonneg hG hP hA hw).trans (potentialBarrierSum_le_relativisticCLF hG hb hw)

/-- `newtonianCLF G P A b` is `C^1` on the open state space `roadDomain G`. -/
theorem contDiffOn_newtonianCLF {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n} (A b : ℝ)
    (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P) :
    ContDiffOn ℝ 1 (newtonianCLF G P A b) (roadDomain G) := by
  rw [show newtonianCLF G P A b = fun w ↦ _ from funext (newtonianCLF_eq_add_potential G P A b)]
  have hkin1 : ContDiffOn ℝ 1
      (fun w ↦ (1 / 2 : ℝ) * ∑ i, (speed w i * Real.cos (heading w i) - G.vStar) ^ 2)
      (roadDomain G) := contDiffOn_const.mul (ContDiffOn.sum fun i _ ↦
    (((((contDiff_speed i).mul (Real.contDiff_cos.comp (contDiff_heading i))).sub
      contDiff_const).pow 2).of_le le_top).contDiffOn)
  have hkin2 : ContDiffOn ℝ 1
      (fun w ↦ (b / 2) * ∑ i, speed w i ^ 2 * Real.sin (heading w i) ^ 2) (roadDomain G) :=
    contDiffOn_const.mul (ContDiffOn.sum fun i _ ↦
      ((((contDiff_speed i).pow 2).mul ((Real.contDiff_sin.comp (contDiff_heading i)).pow 2)).of_le
        le_top).contDiffOn)
  exact (hkin1.add hkin2).add (contDiffOn_potentialBarrierSum hG hP)

/-- `relativisticCLF G P A b` is `C^1` on the open state space `roadDomain G`. -/
theorem contDiffOn_relativisticCLF {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    (A b : ℝ) (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P) :
    ContDiffOn ℝ 1 (relativisticCLF G P A b) (roadDomain G) := by
  rw [show relativisticCLF G P A b = fun w ↦ _ from
    funext (relativisticCLF_eq_add_potential G P A b)]
  have hkin : ContDiffOn ℝ 1
      (fun w ↦ (1 / 2 : ℝ) * ∑ i, ((speed w i * Real.cos (heading w i) - G.vStar) ^ 2 +
        b * speed w i ^ 2 * Real.sin (heading w i) ^ 2) / ((G.vMax - speed w i) * speed w i))
      (roadDomain G) :=
    contDiffOn_const.mul (ContDiffOn.sum fun i _ ↦ ContDiffOn.div
      ((((((contDiff_speed i).mul (Real.contDiff_cos.comp (contDiff_heading i))).sub
        contDiff_const).pow 2).add (((contDiff_const (c := b)).mul ((contDiff_speed i).pow 2)).mul
          ((Real.contDiff_sin.comp (contDiff_heading i)).pow 2))).of_le le_top).contDiffOn
      ((((contDiff_const (c := G.vMax)).sub (contDiff_speed i)).mul
        (contDiff_speed i)).of_le le_top).contDiffOn fun w hw ↦ by
        have hbox := (mem_stateBox_iff G w).mp ((mem_roadDomain_iff G w).mp hw).1 i
        exact mul_ne_zero (sub_pos.mpr hbox.2.2.2.2.2).ne' hbox.2.2.2.2.1.ne')
  exact hkin.add (contDiffOn_potentialBarrierSum hG hP)

end ControlLyapunovFunctions

end Papers.arxiv_2203_02788
