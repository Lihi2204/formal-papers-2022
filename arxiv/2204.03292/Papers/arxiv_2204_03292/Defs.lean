module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thavamani Govindaraj, Jukka-Pekka Humaloja,
   Lassi Paunonen, "Robust Controllers for a Flexible Satellite Model", arXiv:2204.03292,
   https://arxiv.org/abs/2204.03292, DOI: https://doi.org/10.3934/mcrf.2023007. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.Complexification

/-!
# Physical Constants, Input/Output Spaces, and Center Rigid Body State Space

This module defines the standing physical constants of the flexible satellite PDE-ODE model of
Govindaraj, Humaloja, and Paunonen (`arXiv:2204.03292`) under standard Lean axioms, together
with the Euclidean control, observation, and disturbance spaces, their canonical
Hilbert complexifications, and the finite-dimensional energy state space `(X_c, A_c, B_c, C_c)`
of the center rigid body.

## Main declarations

* `Papers.arxiv_2204_03292.SatelliteConstants` — positive physical constants
  `(ρ, a, E, I, γ, m, I_m)` of the two Euler–Bernoulli solar panels and center rigid body, plus
  the concrete simulation instance `simSatelliteConstants`.
* `Papers.arxiv_2204_03292.ControlSpace`, `Papers.arxiv_2204_03292.DisturbanceSpace`,
  `Papers.arxiv_2204_03292.ComplexControlSpace`, `Papers.arxiv_2204_03292.complexControlEquiv`
  — Euclidean input/output space `ℝ²`, disturbance space `ℝ⁴`, and the complex-linear isometric
  identification `(ℝ²)_ℂ ≃ₗᵢ[ℂ] ℂ²`.
* `Papers.arxiv_2204_03292.RigidBodySpace` — the center rigid-body Hilbert state space `X_c`
  equipped with the kinetic-energy inner product `⟪x, y⟫ = m x₁ y₁ + I_m x₂ y₂`.
* `Papers.arxiv_2204_03292.rigidBodyA`, `Papers.arxiv_2204_03292.rigidBodyB`,
  `Papers.arxiv_2204_03292.rigidBodyC`, `Papers.arxiv_2204_03292.adjoint_rigidBodyB`,
  `Papers.arxiv_2204_03292.rigidBody_inner_dissipation`,
  `Papers.arxiv_2204_03292.rigidBodyTransferCLM` — the rigid-body operators `(A_c, B_c, C_c)`,
  collocated adjointness `B_c† = C_c`, trajectory power balance, and imaginary-axis transfer
  operator `P_c(iω)`.

## Source correspondence

* `GovHum22-updated.tex`:
  - Section 1 — `SatelliteConstants`, `ControlSpace`,
    `DisturbanceSpace`.
  - Section 2.2 — `RigidBodySpace`, `rigidBodyA`,
    `rigidBodyB`, `rigidBodyC`, `adjoint_rigidBodyB`, `rigidBody_inner_dissipation`.
  - Section 3 — `rigidBodyTransferMatrix`, `rigidBodyTransferCLM`,
    `rigidBodyTransferCLM_re_inner_zero`.
  - Section 4.3 (Simulations) — `simSatelliteConstants`.

## Formalization Notes

None.
-/

public section

noncomputable section

open TauCeti WithLp
open scoped InnerProductSpace

namespace Papers.arxiv_2204_03292

/-! ### 1. Standing Physical Constants -/

/-- Standing positive physical constants of the flexible satellite model: beam linear mass density
`ρ`, cross-sectional area `a`, Young's modulus `E`, second moment of area `I`, viscous damping
coefficient `γ`, center rigid-body mass `m`, and center rigid-body moment of inertia `inertia`
(`I_m`). -/
structure SatelliteConstants where
  /-- Linear mass density of each solar panel beam. -/
  ρ : ℝ
  /-- Cross-sectional area of each solar panel beam. -/
  a : ℝ
  /-- Young's modulus of elasticity of each solar panel beam. -/
  E : ℝ
  /-- Second moment of area of the beam cross section. -/
  I : ℝ
  /-- Viscous damping coefficient of each solar panel beam. -/
  γ : ℝ
  /-- Mass of the center rigid body. -/
  m : ℝ
  /-- Mass moment of inertia `I_m` of the center rigid body. -/
  inertia : ℝ
  /-- Positivity of linear density `ρ`. -/
  ρ_pos : 0 < ρ
  /-- Positivity of cross-sectional area `a`. -/
  a_pos : 0 < a
  /-- Positivity of Young's modulus `E`. -/
  E_pos : 0 < E
  /-- Positivity of second moment of area `I`. -/
  I_pos : 0 < I
  /-- Positivity of viscous damping `γ`. -/
  γ_pos : 0 < γ
  /-- Positivity of center rigid-body mass `m`. -/
  m_pos : 0 < m
  /-- Positivity of center rigid-body moment of inertia `I_m`. -/
  inertia_pos : 0 < inertia

namespace SatelliteConstants

variable (p : SatelliteConstants)

/-- Mass per unit length `ρ a` of each solar panel beam. -/
def ρa : ℝ := p.ρ * p.a

/-- Flexural rigidity `E I` of each solar panel beam. -/
def EI : ℝ := p.E * p.I

@[simp]
theorem ρa_def : p.ρa = p.ρ * p.a := by rfl

@[simp]
theorem EI_def : p.EI = p.E * p.I := by rfl

/-- Positivity of `ρ a`. -/
theorem ρa_pos : 0 < p.ρa := mul_pos p.ρ_pos p.a_pos

/-- Positivity of `E I`. -/
theorem EI_pos : 0 < p.EI := mul_pos p.E_pos p.I_pos

/-- Nonvanishing of `ρ a`. -/
theorem ρa_ne_zero : p.ρa ≠ 0 := p.ρa_pos.ne'

/-- Nonvanishing of `E I`. -/
theorem EI_ne_zero : p.EI ≠ 0 := p.EI_pos.ne'

/-- Nonvanishing of `γ`. -/
theorem γ_ne_zero : p.γ ≠ 0 := p.γ_pos.ne'

/-- Nonvanishing of `m`. -/
theorem m_ne_zero : p.m ≠ 0 := p.m_pos.ne'

/-- Nonvanishing of `inertia` (`I_m`). -/
theorem inertia_ne_zero : p.inertia ≠ 0 := p.inertia_pos.ne'

end SatelliteConstants

/-- Concrete physical constants used in the satellite tracking simulations (`m = I_m = E = I = ρ =
a = 1` and `γ = 5`). -/
def simSatelliteConstants : SatelliteConstants where
  ρ := 1
  a := 1
  E := 1
  I := 1
  γ := 5
  m := 1
  inertia := 1
  ρ_pos := by norm_num
  a_pos := by norm_num
  E_pos := by norm_num
  I_pos := by norm_num
  γ_pos := by norm_num
  m_pos := by norm_num
  inertia_pos := by norm_num

@[simp] theorem simSatelliteConstants_ρ : simSatelliteConstants.ρ = 1 := by rfl
@[simp] theorem simSatelliteConstants_a : simSatelliteConstants.a = 1 := by rfl
@[simp] theorem simSatelliteConstants_E : simSatelliteConstants.E = 1 := by rfl
@[simp] theorem simSatelliteConstants_I : simSatelliteConstants.I = 1 := by rfl
@[simp] theorem simSatelliteConstants_γ : simSatelliteConstants.γ = 5 := by rfl
@[simp] theorem simSatelliteConstants_m : simSatelliteConstants.m = 1 := by rfl
@[simp] theorem simSatelliteConstants_inertia : simSatelliteConstants.inertia = 1 := by rfl

/-! ### 2. Input, Output, and Disturbance Euclidean Spaces -/

/-- Two-dimensional real Euclidean space `ℝ²` serving as the input and output space of the beams,
center rigid body, and coupled satellite system. -/
abbrev ControlSpace : Type := EuclideanSpace ℝ (Fin 2)

/-- Four-dimensional real Euclidean space `ℝ⁴` serving as the external disturbance input space. -/
abbrev DisturbanceSpace : Type := EuclideanSpace ℝ (Fin 4)

/-- Two-dimensional complex Euclidean space `ℂ²` used for frequency-domain transfer operators. -/
abbrev ComplexControlSpace : Type := EuclideanSpace ℂ (Fin 2)

/-- Constructor for a vector `(u₀, u₁)` in `ControlSpace`. -/
def mkControl (u₀ u₁ : ℝ) : ControlSpace :=
  toLp 2 ![u₀, u₁]

theorem mkControl_def (u₀ u₁ : ℝ) : mkControl u₀ u₁ = toLp 2 ![u₀, u₁] := by rfl

@[simp]
theorem mkControl_zero (u₀ u₁ : ℝ) : (mkControl u₀ u₁).ofLp 0 = u₀ := by rfl

@[simp]
theorem mkControl_one (u₀ u₁ : ℝ) : (mkControl u₀ u₁).ofLp 1 = u₁ := by rfl

@[simp]
theorem mkControl_eta (u : ControlSpace) : mkControl (u.ofLp 0) (u.ofLp 1) = u := by
  apply ofLp_injective 2
  ext i
  fin_cases i <;> rfl

/-- Constructor for a four-component disturbance vector `(w₀, w₁, w₂, w₃)` in
`DisturbanceSpace`. -/
def mkDisturbance (w₀ w₁ w₂ w₃ : ℝ) : DisturbanceSpace :=
  toLp 2 ![w₀, w₁, w₂, w₃]

@[simp]
theorem mkDisturbance_zero (w₀ w₁ w₂ w₃ : ℝ) : (mkDisturbance w₀ w₁ w₂ w₃).ofLp 0 = w₀ := by rfl

@[simp]
theorem mkDisturbance_one (w₀ w₁ w₂ w₃ : ℝ) : (mkDisturbance w₀ w₁ w₂ w₃).ofLp 1 = w₁ := by rfl

@[simp]
theorem mkDisturbance_two (w₀ w₁ w₂ w₃ : ℝ) : (mkDisturbance w₀ w₁ w₂ w₃).ofLp 2 = w₂ := by rfl

@[simp]
theorem mkDisturbance_three (w₀ w₁ w₂ w₃ : ℝ) : (mkDisturbance w₀ w₁ w₂ w₃).ofLp 3 = w₃ := by rfl

/-- Constructor for a vector `(u₀, u₁)` in `ComplexControlSpace`. -/
def mkComplexControl (u₀ u₁ : ℂ) : ComplexControlSpace :=
  toLp 2 ![u₀, u₁]

theorem mkComplexControl_def (u₀ u₁ : ℂ) : mkComplexControl u₀ u₁ = toLp 2 ![u₀, u₁] := by rfl

@[simp]
theorem mkComplexControl_zero (u₀ u₁ : ℂ) : (mkComplexControl u₀ u₁).ofLp 0 = u₀ := by rfl

@[simp]
theorem mkComplexControl_one (u₀ u₁ : ℂ) : (mkComplexControl u₀ u₁).ofLp 1 = u₁ := by rfl

@[simp]
theorem mkComplexControl_eta (u : ComplexControlSpace) :
    mkComplexControl (u.ofLp 0) (u.ofLp 1) = u := by
  apply ofLp_injective 2
  ext i
  fin_cases i <;> rfl

/-- Norm-squared expansion on `ControlSpace`: `‖u‖² = u₀² + u₁²`. -/
theorem controlSpace_norm_sq (u : ControlSpace) :
    ‖u‖ ^ 2 = (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Real inner-product expansion on `ControlSpace`: `⟪u, v⟫_ℝ = u₀ v₀ + u₁ v₁`. -/
theorem controlSpace_inner (u v : ControlSpace) :
    ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- Norm-squared expansion on `ComplexControlSpace`: `‖u‖² = ‖u₀‖² + ‖u₁‖²`. -/
theorem complexControlSpace_norm_sq (u : ComplexControlSpace) :
    ‖u‖ ^ 2 = ‖u.ofLp 0‖ ^ 2 + ‖u.ofLp 1‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]

/-- Complex inner-product expansion on `ComplexControlSpace`. -/
theorem complexControlSpace_inner (u v : ComplexControlSpace) :
    ⟪u, v⟫_ℂ = starRingEnd ℂ (u.ofLp 0) * v.ofLp 0 + starRingEnd ℂ (u.ofLp 1) * v.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- Canonical complex-linear isometric equivalence between the Hilbert complexification
`WithLp 2 (Complexification ControlSpace)` and `ComplexControlSpace` (`ℂ²`). -/
def complexControlEquiv :
    WithLp 2 (Complexification ControlSpace) ≃ₗᵢ[ℂ] ComplexControlSpace where
  toFun z := mkComplexControl ⟨z.ofLp.re.ofLp 0, z.ofLp.im.ofLp 0⟩
    ⟨z.ofLp.re.ofLp 1, z.ofLp.im.ofLp 1⟩
  invFun w := toLp 2 ⟨mkControl (w.ofLp 0).re (w.ofLp 1).re,
    mkControl (w.ofLp 0).im (w.ofLp 1).im⟩
  map_add' z₁ z₂ := by
    apply ofLp_injective 2
    ext i
    fin_cases i <;> apply Complex.ext <;> rfl
  map_smul' c z := by
    apply ofLp_injective 2
    ext i
    fin_cases i <;> apply Complex.ext <;>
      simp [mkComplexControl, Complexification.smul_re, Complexification.smul_im] <;> ring
  left_inv z := by
    apply ofLp_injective 2
    apply Complexification.ext <;> apply ofLp_injective 2 <;> ext i <;> fin_cases i <;> rfl
  right_inv w := by
    apply ofLp_injective 2
    ext i
    fin_cases i <;> apply Complex.ext <;> rfl
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), complexControlSpace_norm_sq,
      WithLp.complexification_norm_sq_eq, controlSpace_norm_sq, controlSpace_norm_sq]
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, mkComplexControl_zero,
      mkComplexControl_one, Complex.sq_norm, Complex.normSq_apply, ← sq]
    ring

@[simp]
theorem complexControlEquiv_apply_zero (z : WithLp 2 (Complexification ControlSpace)) :
    (complexControlEquiv z).ofLp 0 = ⟨z.ofLp.re.ofLp 0, z.ofLp.im.ofLp 0⟩ := by rfl

@[simp]
theorem complexControlEquiv_apply_one (z : WithLp 2 (Complexification ControlSpace)) :
    (complexControlEquiv z).ofLp 1 = ⟨z.ofLp.re.ofLp 1, z.ofLp.im.ofLp 1⟩ := by rfl

@[simp]
theorem complexControlEquiv_symm_re (w : ComplexControlSpace) :
    (complexControlEquiv.symm w).ofLp.re = mkControl (w.ofLp 0).re (w.ofLp 1).re := by rfl

@[simp]
theorem complexControlEquiv_symm_im (w : ComplexControlSpace) :
    (complexControlEquiv.symm w).ofLp.im = mkControl (w.ofLp 0).im (w.ofLp 1).im := by rfl

/-- Spatial reflection involution `J = \mathrm{diag}(1, -1)` on `ControlSpace`, relating left-beam
and right-beam boundary traces and forces at the junction `ξ = 0`. -/
def paritySignCLM : ControlSpace →L[ℝ] ControlSpace :=
  LinearIsometry.toContinuousLinearMap
    { toFun := fun u ↦ mkControl (u.ofLp 0) (-(u.ofLp 1))
      map_add' := fun u v ↦ by
        apply ofLp_injective 2
        ext i
        fin_cases i <;> simp [mkControl, neg_add_rev, add_comm]
      map_smul' := fun c u ↦ by
        apply ofLp_injective 2
        ext i
        fin_cases i <;> simp [mkControl]
      norm_map' := fun u ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), controlSpace_norm_sq,
          controlSpace_norm_sq]
        simp }

@[simp]
theorem paritySignCLM_zero (u : ControlSpace) : (paritySignCLM u).ofLp 0 = u.ofLp 0 := by rfl

@[simp]
theorem paritySignCLM_one (u : ControlSpace) : (paritySignCLM u).ofLp 1 = -(u.ofLp 1) := by rfl

@[simp]
theorem paritySignCLM_idem (u : ControlSpace) : paritySignCLM (paritySignCLM u) = u := by
  apply ofLp_injective 2
  ext i
  fin_cases i <;> simp

/-- Constructor for a diagonal continuous linear operator `\mathrm{diag}(d₀, d₁)` on
`ComplexControlSpace`. -/
def diagComplexControlCLM (d₀ d₁ : ℂ) : ComplexControlSpace →L[ℂ] ComplexControlSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ mkComplexControl (d₀ * u.ofLp 0) (d₁ * u.ofLp 1)
      map_add' := fun u v ↦ by
        apply ofLp_injective 2
        ext i
        fin_cases i <;> simp [mkComplexControl, mul_add]
      map_smul' := fun c u ↦ by
        apply ofLp_injective 2
        ext i
        fin_cases i <;> simp [mkComplexControl, mul_left_comm] }

@[simp]
theorem diagComplexControlCLM_zero (d₀ d₁ : ℂ) (u : ComplexControlSpace) :
    (diagComplexControlCLM d₀ d₁ u).ofLp 0 = d₀ * u.ofLp 0 := by rfl

@[simp]
theorem diagComplexControlCLM_one (d₀ d₁ : ℂ) (u : ComplexControlSpace) :
    (diagComplexControlCLM d₀ d₁ u).ofLp 1 = d₁ * u.ofLp 1 := by rfl

/-- Operator norm bound `‖\mathrm{diag}(d₀, d₁)‖ ≤ \max(‖d₀‖, ‖d₁‖)` on `ComplexControlSpace`. -/
theorem norm_diagComplexControlCLM_le (d₀ d₁ : ℂ) :
    ‖diagComplexControlCLM d₀ d₁‖ ≤ max ‖d₀‖ ‖d₁‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun u ↦ ?_)
  have hM : 0 ≤ max ‖d₀‖ ‖d₁‖ := by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _)), mul_pow,
    complexControlSpace_norm_sq, complexControlSpace_norm_sq]
  simp only [diagComplexControlCLM_zero, diagComplexControlCLM_one, norm_mul, mul_pow]
  have h0 : ‖d₀‖ ^ 2 ≤ (max ‖d₀‖ ‖d₁‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
  have h1 : ‖d₁‖ ^ 2 ≤ (max ‖d₀‖ ‖d₁‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
  nlinarith [sq_nonneg ‖u.ofLp 0‖, sq_nonneg ‖u.ofLp 1‖]

/-! ### 3. Center Rigid Body Energy State Space -/

/-- State space `X_c` of the center rigid body, recording the linear velocity `linVel = ẇ_c` and
angular velocity `angVel = θ̇_c`, equipped with the kinetic-energy inner product
`⟪x, y⟫ = m x₁ y₁ + I_m x₂ y₂`. -/
@[ext]
structure RigidBodySpace (p : SatelliteConstants) where
  /-- Linear velocity `ẇ_c(t)` of the center rigid body. -/
  linVel : ℝ
  /-- Angular velocity `θ̇_c(t)` of the center rigid body. -/
  angVel : ℝ

namespace RigidBodySpace

variable {p : SatelliteConstants}

/-- Zero state of the center rigid body. -/
instance instZero : Zero (RigidBodySpace p) := ⟨⟨0, 0⟩⟩

/-- Componentwise state addition on `RigidBodySpace p`. -/
instance instAdd : Add (RigidBodySpace p) := ⟨fun x y ↦ ⟨x.linVel + y.linVel, x.angVel + y.angVel⟩⟩

/-- Componentwise state negation on `RigidBodySpace p`. -/
instance instNeg : Neg (RigidBodySpace p) := ⟨fun x ↦ ⟨-x.linVel, -x.angVel⟩⟩

/-- Componentwise state subtraction on `RigidBodySpace p`. -/
instance instSub : Sub (RigidBodySpace p) := ⟨fun x y ↦ ⟨x.linVel - y.linVel, x.angVel - y.angVel⟩⟩

/-- Real scalar multiplication on `RigidBodySpace p`. -/
instance instSMul : SMul ℝ (RigidBodySpace p) := ⟨fun c x ↦ ⟨c * x.linVel, c * x.angVel⟩⟩

@[simp] theorem zero_linVel : (0 : RigidBodySpace p).linVel = 0 := rfl
@[simp] theorem zero_angVel : (0 : RigidBodySpace p).angVel = 0 := rfl
@[simp] theorem add_linVel (x y : RigidBodySpace p) : (x + y).linVel = x.linVel + y.linVel := rfl
@[simp] theorem add_angVel (x y : RigidBodySpace p) : (x + y).angVel = x.angVel + y.angVel := rfl
@[simp] theorem neg_linVel (x : RigidBodySpace p) : (-x).linVel = -x.linVel := rfl
@[simp] theorem neg_angVel (x : RigidBodySpace p) : (-x).angVel = -x.angVel := rfl
@[simp] theorem sub_linVel (x y : RigidBodySpace p) : (x - y).linVel = x.linVel - y.linVel := rfl
@[simp] theorem sub_angVel (x y : RigidBodySpace p) : (x - y).angVel = x.angVel - y.angVel := rfl
@[simp] theorem smul_linVel (c : ℝ) (x : RigidBodySpace p) : (c • x).linVel = c * x.linVel := rfl
@[simp] theorem smul_angVel (c : ℝ) (x : RigidBodySpace p) : (c • x).angVel = c * x.angVel := rfl

/-- Additive abelian group structure on `RigidBodySpace p`. -/
instance instAddCommGroup : AddCommGroup (RigidBodySpace p) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Real vector-space structure on `RigidBodySpace p`. -/
instance instModule : Module ℝ (RigidBodySpace p) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

/-- Linear equivalence scaling `(ẇ_c, θ̇_c)` by `(√m, √I_m)` into `ControlSpace`. -/
def weightLinearEquiv (p : SatelliteConstants) : RigidBodySpace p ≃ₗ[ℝ] ControlSpace where
  toFun x := mkControl (Real.sqrt p.m * x.linVel) (Real.sqrt p.inertia * x.angVel)
  invFun u := ⟨(Real.sqrt p.m)⁻¹ * u.ofLp 0, (Real.sqrt p.inertia)⁻¹ * u.ofLp 1⟩
  map_add' x y := by
    apply ofLp_injective 2
    ext i
    fin_cases i <;> simp [mkControl, mul_add]
  map_smul' c x := by
    apply ofLp_injective 2
    ext i
    fin_cases i <;> simp [mkControl] <;> ring
  left_inv x := by
    have hm : Real.sqrt p.m ≠ 0 := (Real.sqrt_pos.mpr p.m_pos).ne'
    have hIm : Real.sqrt p.inertia ≠ 0 := (Real.sqrt_pos.mpr p.inertia_pos).ne'
    ext <;> simp [hm, hIm]
  right_inv u := by
    have hm : Real.sqrt p.m ≠ 0 := (Real.sqrt_pos.mpr p.m_pos).ne'
    have hIm : Real.sqrt p.inertia ≠ 0 := (Real.sqrt_pos.mpr p.inertia_pos).ne'
    apply ofLp_injective 2
    ext i
    fin_cases i <;> simp [mkControl, hm, hIm]

/-- Induced energy norm structure on `RigidBodySpace p`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (RigidBodySpace p) :=
  NormedAddCommGroup.induced (RigidBodySpace p) ControlSpace (weightLinearEquiv p).toAddMonoidHom
    (weightLinearEquiv p).injective

/-- Energy norm-squared formula `‖x‖² = m x₁² + I_m x₂² = xᵀ ℋ_c x`. -/
theorem norm_sq_eq (x : RigidBodySpace p) :
    ‖x‖ ^ 2 = p.m * x.linVel ^ 2 + p.inertia * x.angVel ^ 2 := by
  change ‖weightLinearEquiv p x‖ ^ 2 = _
  rw [controlSpace_norm_sq]
  simp only [weightLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    mkControl_zero, mkControl_one, mul_pow, Real.sq_sqrt p.m_pos.le, Real.sq_sqrt p.inertia_pos.le]

/-- Scalar-multiplication norm homogeneity on `RigidBodySpace p`. -/
theorem norm_smul_eq (c : ℝ) (x : RigidBodySpace p) : ‖c • x‖ = ‖c‖ * ‖x‖ := by
  change ‖weightLinearEquiv p (c • x)‖ = ‖c‖ * ‖weightLinearEquiv p x‖
  rw [(weightLinearEquiv p).map_smul, norm_smul]

/-- Kinetic-energy real inner product space structure on `RigidBodySpace p`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (RigidBodySpace p) where
  norm_smul_le c x := (norm_smul_eq c x).le
  inner x y := p.m * x.linVel * y.linVel + p.inertia * x.angVel * y.angVel
  norm_sq_eq_re_inner x := by
    rw [norm_sq_eq]
    simp only [RCLike.re_to_real]
    ring
  conj_inner_symm x y := by
    simp only [starRingEnd_apply, star_trivial]
    ring
  add_left x y z := by
    simp only [add_linVel, add_angVel]
    ring
  smul_left x y c := by
    simp only [smul_linVel, smul_angVel, starRingEnd_apply, star_trivial]
    ring

/-- Energy inner-product formula `⟪x, y⟫_ℝ = m x₁ y₁ + I_m x₂ y₂` on `RigidBodySpace p`. -/
@[simp]
theorem inner_eq (x y : RigidBodySpace p) :
    ⟪x, y⟫_ℝ = p.m * x.linVel * y.linVel + p.inertia * x.angVel * y.angVel := rfl

/-- Canonical linear isometry equivalence `RigidBodySpace p ≃ₗᵢ[ℝ] ControlSpace`. -/
def weightIsometryEquiv (p : SatelliteConstants) : RigidBodySpace p ≃ₗᵢ[ℝ] ControlSpace :=
  { weightLinearEquiv p with
    norm_map' := fun _ ↦ rfl }

/-- Completeness of `RigidBodySpace p`. -/
instance instCompleteSpace : CompleteSpace (RigidBodySpace p) :=
  (weightIsometryEquiv p).toIsometryEquiv.completeSpace

/-- Finite-dimensionality of `RigidBodySpace p`. -/
instance instFiniteDimensional : FiniteDimensional ℝ (RigidBodySpace p) :=
  LinearEquiv.finiteDimensional (weightLinearEquiv p).symm

end RigidBodySpace

/-! ### 4. Rigid-Body Operators `(A_c, B_c, C_c)` and Transfer Operator -/

section RigidBodyOps

variable (p : SatelliteConstants)

/-- Internal rigid-body state operator `A_c = 0 : X_c →L[ℝ] X_c`. -/
def rigidBodyA : RigidBodySpace p →L[ℝ] RigidBodySpace p := 0

theorem rigidBodyA_def : rigidBodyA p = 0 := by rfl

@[simp]
theorem rigidBodyA_apply (x : RigidBodySpace p) : rigidBodyA p x = 0 := by rfl

/-- Rigid-body input operator `B_c = \mathrm{diag}(1/m, 1/I_m) : U_c →L[ℝ] X_c`. -/
def rigidBodyB : ControlSpace →L[ℝ] RigidBodySpace p :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ ⟨u.ofLp 0 / p.m, u.ofLp 1 / p.inertia⟩
      map_add' := fun u v ↦ by ext <;> simp [add_div]
      map_smul' := fun c u ↦ by ext <;> simp [mul_div_assoc] }

@[simp]
theorem rigidBodyB_linVel (u : ControlSpace) : (rigidBodyB p u).linVel = u.ofLp 0 / p.m := by rfl

@[simp]
theorem rigidBodyB_angVel (u : ControlSpace) :
    (rigidBodyB p u).angVel = u.ofLp 1 / p.inertia := by rfl

/-- Rigid-body velocity observation operator `C_c = I₂ : X_c →L[ℝ] Y_c`. -/
def rigidBodyC : RigidBodySpace p →L[ℝ] ControlSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ mkControl x.linVel x.angVel
      map_add' := fun x y ↦ by
        apply ofLp_injective 2
        ext i
        fin_cases i <;> rfl
      map_smul' := fun c x ↦ by
        apply ofLp_injective 2
        ext i
        fin_cases i <;> rfl }

@[simp]
theorem rigidBodyC_zero (x : RigidBodySpace p) : (rigidBodyC p x).ofLp 0 = x.linVel := by rfl

@[simp]
theorem rigidBodyC_one (x : RigidBodySpace p) : (rigidBodyC p x).ofLp 1 = x.angVel := by rfl

/-- Power-balance duality `⟪x_c, B_c u_c⟫_{X_c} = ⟪C_c x_c, u_c⟫_{U_c}` with respect to the
kinetic-energy inner product `ℋ_c = \mathrm{diag}(m, I_m)`. -/
theorem rigidBody_inner_B_eq_C (x : RigidBodySpace p) (u : ControlSpace) :
    ⟪x, rigidBodyB p u⟫_ℝ = ⟪rigidBodyC p x, u⟫_ℝ := by
  rw [RigidBodySpace.inner_eq, controlSpace_inner]
  simp only [rigidBodyB_linVel, rigidBodyB_angVel, rigidBodyC_zero, rigidBodyC_one]
  field_simp [p.m_ne_zero, p.inertia_ne_zero]

/-- Hilbert-space adjoint identity `B_c† = C_c` for the center rigid body. -/
@[simp]
theorem adjoint_rigidBodyB : ContinuousLinearMap.adjoint (rigidBodyB p) = rigidBodyC p := by
  ext x i
  have h : ∀ u : ControlSpace,
      ⟪(ContinuousLinearMap.adjoint (rigidBodyB p)) x, u⟫_ℝ = ⟪rigidBodyC p x, u⟫_ℝ := fun u ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, rigidBody_inner_B_eq_C]
  have heq : ContinuousLinearMap.adjoint (rigidBodyB p) x = rigidBodyC p x :=
    ext_inner_right ℝ h
  rw [heq]

/-- Instantaneous lossless power balance `⟪x_c, A_c x_c + B_c u_c⟫ = ⟪u_c, C_c x_c⟫` for the
center rigid body `(A_c, B_c, C_c)`. -/
theorem rigidBody_inner_dissipation (x : RigidBodySpace p) (u : ControlSpace) :
    ⟪x, rigidBodyA p x + rigidBodyB p u⟫_ℝ = ⟪u, rigidBodyC p x⟫_ℝ := by
  rw [rigidBodyA_apply, zero_add, rigidBody_inner_B_eq_C, real_inner_comm]

/-- Continuous linear equivalence realizing `B_c : ControlSpace ≃L[ℝ] RigidBodySpace p`. -/
def rigidBodyBEquiv : ControlSpace ≃L[ℝ] RigidBodySpace p :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := rigidBodyB p
      invFun := fun x ↦ mkControl (p.m * x.linVel) (p.inertia * x.angVel)
      map_add' := (rigidBodyB p).map_add
      map_smul' := (rigidBodyB p).map_smul
      left_inv := fun u ↦ by
        apply ofLp_injective 2
        ext i
        fin_cases i
        · simp [mul_div_cancel₀ _ p.m_ne_zero]
        · simp [mul_div_cancel₀ _ p.inertia_ne_zero]
      right_inv := fun x ↦ by
        ext
        · simp [mul_div_cancel_left₀ _ p.m_ne_zero]
        · simp [mul_div_cancel_left₀ _ p.inertia_ne_zero] }

@[simp]
theorem rigidBodyBEquiv_apply (u : ControlSpace) : rigidBodyBEquiv p u = rigidBodyB p u := by rfl

/-- Bijectivity of `rigidBodyB p`. -/
theorem rigidBodyB_bijective : Function.Bijective (rigidBodyB p) :=
  (rigidBodyBEquiv p).bijective

/-- Continuous linear equivalence realizing `C_c : RigidBodySpace p ≃L[ℝ] ControlSpace`. -/
def rigidBodyCEquiv : RigidBodySpace p ≃L[ℝ] ControlSpace :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := rigidBodyC p
      invFun := fun u ↦ ⟨u.ofLp 0, u.ofLp 1⟩
      map_add' := (rigidBodyC p).map_add
      map_smul' := (rigidBodyC p).map_smul
      left_inv := fun _ ↦ by ext <;> rfl
      right_inv := fun u ↦ by
        apply ofLp_injective 2
        ext i
        fin_cases i <;> rfl }

@[simp]
theorem rigidBodyCEquiv_apply (x : RigidBodySpace p) :
    rigidBodyCEquiv p x = rigidBodyC p x := by rfl

@[simp]
theorem rigidBodyCEquiv_symm_linVel (u : ControlSpace) :
    ((rigidBodyCEquiv p).symm u).linVel = u.ofLp 0 := by rfl

@[simp]
theorem rigidBodyCEquiv_symm_angVel (u : ControlSpace) :
    ((rigidBodyCEquiv p).symm u).angVel = u.ofLp 1 := by rfl

/-- Bijectivity of `rigidBodyC p`. -/
theorem rigidBodyC_bijective : Function.Bijective (rigidBodyC p) :=
  (rigidBodyCEquiv p).bijective

/-- Explicit `2 × 2` complex transfer matrix `P_c(iω) = (1 / (iω)) \mathrm{diag}(1/m, 1/I_m)` of
the center rigid body on the punctured imaginary axis `ω ≠ 0`. -/
def rigidBodyTransferMatrix (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(1 / ((ω : ℂ) * Complex.I)) * (1 / (p.m : ℂ)),
    (1 / ((ω : ℂ) * Complex.I)) * (1 / (p.inertia : ℂ))]

@[simp]
theorem rigidBodyTransferMatrix_zero_zero (ω : ℝ) :
    rigidBodyTransferMatrix p ω 0 0 = (1 / ((ω : ℂ) * Complex.I)) * (1 / (p.m : ℂ)) := by rfl

@[simp]
theorem rigidBodyTransferMatrix_one_one (ω : ℝ) :
    rigidBodyTransferMatrix p ω 1 1 = (1 / ((ω : ℂ) * Complex.I)) * (1 / (p.inertia : ℂ)) := by rfl

@[simp]
theorem rigidBodyTransferMatrix_zero_one (ω : ℝ) : rigidBodyTransferMatrix p ω 0 1 = 0 := by rfl

@[simp]
theorem rigidBodyTransferMatrix_one_zero (ω : ℝ) : rigidBodyTransferMatrix p ω 1 0 = 0 := by rfl

/-- Continuous linear transfer operator `P_c(iω) : ℂ² →L[ℂ] ℂ²` of the center rigid body on the
punctured imaginary axis `ω ≠ 0`. -/
def rigidBodyTransferCLM (ω : ℝ) : ComplexControlSpace →L[ℂ] ComplexControlSpace :=
  diagComplexControlCLM
    ((1 / ((ω : ℂ) * Complex.I)) * (1 / (p.m : ℂ)))
    ((1 / ((ω : ℂ) * Complex.I)) * (1 / (p.inertia : ℂ)))

@[simp]
theorem rigidBodyTransferCLM_zero (ω : ℝ) (u : ComplexControlSpace) :
    (rigidBodyTransferCLM p ω u).ofLp 0 =
      ((1 / ((ω : ℂ) * Complex.I)) * (1 / (p.m : ℂ))) * u.ofLp 0 := by rfl

@[simp]
theorem rigidBodyTransferCLM_one (ω : ℝ) (u : ComplexControlSpace) :
    (rigidBodyTransferCLM p ω u).ofLp 1 =
      ((1 / ((ω : ℂ) * Complex.I)) * (1 / (p.inertia : ℂ))) * u.ofLp 1 := by rfl

/-- Skew-Hermitian lossless identity `\mathrm{Re} ⟪u, P_c(iω) u⟫_ℂ = 0` for the rigid-body
transfer operator at every real frequency `ω`. -/
theorem rigidBodyTransferCLM_re_inner_zero (ω : ℝ) (u : ComplexControlSpace) :
    (⟪u, rigidBodyTransferCLM p ω u⟫_ℂ).re = 0 := by
  rw [complexControlSpace_inner]
  simp only [rigidBodyTransferCLM_zero, rigidBodyTransferCLM_one]
  have h1 : ∀ (c : ℝ) (z : ℂ),
      (starRingEnd ℂ z * (((1 / ((ω : ℂ) * Complex.I)) * (1 / (c : ℂ))) * z)).re = 0 := fun c z ↦ by
    have hmul : starRingEnd ℂ z * (((1 / ((ω : ℂ) * Complex.I)) * (1 / (c : ℂ))) * z) =
        ((1 / ((ω : ℂ) * Complex.I)) * (1 / (c : ℂ))) * (z * starRingEnd ℂ z) := by ring
    rw [hmul, Complex.mul_conj]
    have him : ((1 / ((ω : ℂ) * Complex.I)) * (1 / (c : ℂ))).re = 0 := by
      by_cases hω : ω = 0
      · simp [hω]
      · have hI : (1 : ℂ) / ((ω : ℂ) * Complex.I) = -(Complex.I / (ω : ℂ)) := by
          field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hω]
          rw [Complex.I_sq]
          ring
        rw [hI]
        simp [div_eq_mul_inv]
    rw [mul_comm _ (Complex.normSq z : ℂ), Complex.re_ofReal_mul, him, mul_zero]
  rw [Complex.add_re, h1 p.m (u.ofLp 0), h1 p.inertia (u.ofLp 1), add_zero]

/-- Skew-Hermitian lossless identity for the matrix entries of `rigidBodyTransferMatrix`. -/
theorem rigidBodyTransferMatrix_re_inner_zero (ω : ℝ) (u : ComplexControlSpace) :
    (starRingEnd ℂ (u.ofLp 0) * (rigidBodyTransferMatrix p ω 0 0 * u.ofLp 0) +
      starRingEnd ℂ (u.ofLp 1) * (rigidBodyTransferMatrix p ω 1 1 * u.ofLp 1)).re = 0 := by
  have h := rigidBodyTransferCLM_re_inner_zero p ω u
  rw [complexControlSpace_inner] at h
  exact h

/-- Bijectivity of `rigidBodyTransferCLM p ω` for every nonzero frequency `ω ≠ 0`. -/
theorem rigidBodyTransferCLM_bijective {ω : ℝ} (hω : ω ≠ 0) :
    Function.Bijective (rigidBodyTransferCLM p ω) := by
  have hiω : ((ω : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hω) Complex.I_ne_zero
  have hm : (p.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.m_ne_zero
  have hIm : (p.inertia : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.inertia_ne_zero
  have hd0 : ((1 / ((ω : ℂ) * Complex.I)) * (1 / (p.m : ℂ))) ≠ 0 :=
    mul_ne_zero (one_div_ne_zero hiω) (one_div_ne_zero hm)
  have hd1 : ((1 / ((ω : ℂ) * Complex.I)) * (1 / (p.inertia : ℂ))) ≠ 0 :=
    mul_ne_zero (one_div_ne_zero hiω) (one_div_ne_zero hIm)
  refine ⟨fun u v h ↦ ?_, fun w ↦ ⟨diagComplexControlCLM
    (((ω : ℂ) * Complex.I) * (p.m : ℂ)) (((ω : ℂ) * Complex.I) * (p.inertia : ℂ)) w, ?_⟩⟩
  · have h0 := congrArg (fun z : ComplexControlSpace ↦ z.ofLp 0) h
    have h1 := congrArg (fun z : ComplexControlSpace ↦ z.ofLp 1) h
    simp only [rigidBodyTransferCLM_zero, rigidBodyTransferCLM_one, mul_eq_mul_left_iff,
      hd0, hd1, or_false] at h0 h1
    apply ofLp_injective 2
    ext i
    fin_cases i <;> assumption
  · have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    apply ofLp_injective 2
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, rigidBodyTransferCLM_zero, diagComplexControlCLM_zero]
      field_simp [hωc, Complex.I_ne_zero, hm]
    · simp only [Fin.mk_one, rigidBodyTransferCLM_one, diagComplexControlCLM_one]
      field_simp [hωc, Complex.I_ne_zero, hIm]

end RigidBodyOps

end Papers.arxiv_2204_03292
