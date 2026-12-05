module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Maciel, Inocencio Ortiz, Christian E.
   Schaerer, "A Herglotz-based integrator for nonholonomic mechanical systems",
   arXiv:2210.07388 (arXiv:2210.07388v1), https://arxiv.org/abs/2210.07388. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Papers.arxiv_2210_07388.ContinuousVariational
public import Papers.arxiv_2210_07388.DiscreteDiscretization

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
/-!
# Foucault Pendulum with Rayleigh Dissipation: Lagrange–d'Alembert and Herglotz Integrators
Formalization of the Foucault pendulum (`\eqref{energy-Foucault}`, `\eqref{nonhol-restriction}`),
continuous LA (`\eqref{eq:LD-Foucault}`) vs. Herglotz (`\eqref{eq:H-Foucault}`) residual and
variational equivalence bridged to `ContinuousVariational`, discrete LA and Herglotz Contact
integrators (`↔` bridges, identical constraint discretization, `∃!` 1-step solvers), and the 1851
Paris Observatory Experiment 2 benchmark (`arXiv:2210.07388v1`, Sections 4.1 and 4.3, lines
319–539) under standard Lean axioms. Source discrepancies: None.
-/
@[expose] public section
namespace Papers.arxiv_2210_07388
open Filter VariationalIntegrator
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
/-! ### Calculus, Coordinate, and Linear-Step Helpers -/
private lemma hasDerivAt_sq_const_mul (c x : ℝ) :
    HasDerivAt (fun w : ℝ ↦ c * w ^ 2) (2 * c * x) x := by
  convert (hasDerivAt_pow 2 x).const_mul c using 1; ring
private lemma deriv_const_sub_mul (b α z₀ : ℝ) : deriv (fun w ↦ b - α * w) z₀ = -α := by
  have h : HasDerivAt (fun w ↦ b - α * w) (-α) z₀ := by
    convert (hasDerivAt_const z₀ b).sub ((hasDerivAt_id z₀).const_mul α) using 1
    · ext w; simp
    · ring
  exact h.deriv
private lemma deriv_sub_sq_right_sub_sq (c₁ c₂ a b y : ℝ) :
    deriv (fun w ↦ c₁ * (w - a) ^ 2 - c₂ * w ^ 2 + b) y = 2 * c₁ * (y - a) - 2 * c₂ * y := by
  have h1 : HasDerivAt (fun w : ℝ ↦ c₁ * (w - a) ^ 2) (2 * c₁ * (y - a)) y := by
    convert (((hasDerivAt_id y).sub (hasDerivAt_const y a)).pow 2).const_mul c₁ using 1
    · ext w; simp
    · simp; ring
  exact ((h1.sub (hasDerivAt_sq_const_mul c₂ y)).add_const b).deriv
private lemma deriv_sub_sq_left_sub_sq (c₁ c₂ a b x : ℝ) :
    deriv (fun w ↦ c₁ * (a - w) ^ 2 - c₂ * w ^ 2 + b) x = -2 * c₁ * (a - x) - 2 * c₂ * x := by
  rw [show (fun w ↦ c₁ * (a - w) ^ 2 - c₂ * w ^ 2 + b) =
    fun w ↦ c₁ * (w - a) ^ 2 - c₂ * w ^ 2 + b by funext w; ring, deriv_sub_sq_right_sub_sq]; ring
private lemma deriv_coord_eq {n : ℕ} {q : ℝ → Fin n → ℝ} (hq : Differentiable ℝ q)
    (i : Fin n) (s : ℝ) : deriv q s i = deriv (fun τ ↦ q τ i) s :=
  (((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivAt s
    (hq s).hasDerivAt).deriv).symm
private lemma fin_two_forall_iff {P : Fin 2 → Prop} : (∀ i : Fin 2, P i) ↔ P 0 ∧ P 1 :=
  ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩
private lemma sum_sq_update_fin2 (q : Fin 2 → ℝ) (i : Fin 2) (x : ℝ) :
    Function.update q i x 0 ^ 2 + Function.update q i x 1 ^ 2 =
      x ^ 2 + (q 0 ^ 2 + q 1 ^ 2 - q i ^ 2) := by
  revert i; exact fin_two_forall_iff.mpr ⟨by simp, by simp; ring⟩
private lemma diff_sq_update_right_fin2 (q₀ q₁ : Fin 2 → ℝ) (i : Fin 2) (y : ℝ) :
    (Function.update q₁ i y 0 - q₀ 0) ^ 2 + (Function.update q₁ i y 1 - q₀ 1) ^ 2 =
      (y - q₀ i) ^ 2 + ((q₁ 0 - q₀ 0) ^ 2 + (q₁ 1 - q₀ 1) ^ 2 - (q₁ i - q₀ i) ^ 2) := by
  revert i; exact fin_two_forall_iff.mpr ⟨by simp, by simp; ring⟩
private lemma diff_sq_update_left_fin2 (q₀ q₁ : Fin 2 → ℝ) (i : Fin 2) (x : ℝ) :
    (q₁ 0 - Function.update q₀ i x 0) ^ 2 + (q₁ 1 - Function.update q₀ i x 1) ^ 2 =
      (q₁ i - x) ^ 2 + ((q₁ 0 - q₀ 0) ^ 2 + (q₁ 1 - q₀ 1) ^ 2 - (q₁ i - q₀ i) ^ 2) := by
  have h := diff_sq_update_right_fin2 q₁ q₀ i x; linarith
/-! ### 1. Rotating Frame, Energies, and Planar Nonholonomic Constraint -/
section RotatingFrameAndConstraint
/-- Angular velocity `![Ω * cos β, 0, -Ω * sin β]` of Earth in the local frame at latitude `β`. -/
noncomputable def foucaultAngularVelocity (Ω β : ℝ) : Fin 3 → ℝ :=
  ![Ω * Real.cos β, 0, -Ω * Real.sin β]
@[simp, grind =] lemma foucaultAngularVelocity_zero (Ω β : ℝ) :
    foucaultAngularVelocity Ω β 0 = Ω * Real.cos β := rfl
@[simp] lemma foucaultAngularVelocity_one (Ω β : ℝ) : foucaultAngularVelocity Ω β 1 = 0 := rfl
@[simp, grind =] lemma foucaultAngularVelocity_two (Ω β : ℝ) :
    foucaultAngularVelocity Ω β 2 = -Ω * Real.sin β := rfl
/-- Small-angle planar kinetic energy `(1 / 2) * m * (v₀² + v₁²)` of the Foucault pendulum. -/
noncomputable def foucaultKineticEnergy (m : ℝ) (v : Fin 2 → ℝ) : ℝ :=
  (1 / 2) * m * (v 0 ^ 2 + v 1 ^ 2)
lemma foucaultKineticEnergy_def (m : ℝ) (v : Fin 2 → ℝ) :
    foucaultKineticEnergy m v = (1 / 2) * m * (v 0 ^ 2 + v 1 ^ 2) := rfl
/-- Nonnegativity of `foucaultKineticEnergy` when `0 ≤ m`. -/
theorem foucaultKineticEnergy_nonneg {m : ℝ} (hm : 0 ≤ m) (v : Fin 2 → ℝ) :
    0 ≤ foucaultKineticEnergy m v := by rw [foucaultKineticEnergy_def]; positivity
/-- Small-angle planar potential energy `(1 / 2) * m * (g / l) * (q₀² + q₁²)` of the pendulum. -/
noncomputable def foucaultPotentialEnergy (m g l : ℝ) (q : Fin 2 → ℝ) : ℝ :=
  (1 / 2) * m * (g / l) * (q 0 ^ 2 + q 1 ^ 2)
lemma foucaultPotentialEnergy_def (m g l : ℝ) (q : Fin 2 → ℝ) :
    foucaultPotentialEnergy m g l q = (1 / 2) * m * (g / l) * (q 0 ^ 2 + q 1 ^ 2) := rfl
/-- Strict positivity of `foucaultPotentialEnergy` away from the origin when `m, g, l > 0`. -/
theorem foucaultPotentialEnergy_pos {m g l : ℝ} (hm : 0 < m) (hg : 0 < g) (hl : 0 < l)
    {q : Fin 2 → ℝ} (hq : q 0 ^ 2 + q 1 ^ 2 ≠ 0) : 0 < foucaultPotentialEnergy m g l q := by
  have hq_pos : 0 < q 0 ^ 2 + q 1 ^ 2 := lt_of_le_of_ne (by positivity) hq.symm
  rw [foucaultPotentialEnergy_def]; positivity
private lemma foucaultCrossProduct_two (x y vx vy : ℝ) :
    (![x, y, (0 : ℝ)] ⨯₃ ![vx, vy, 0]) 2 = x * vy - y * vx := by simp [cross_apply]
/-- Planar reduction of `(r ⨯₃ r')_z / ‖r‖² = ω_z` on `{z = 0}` for `x² + y² ≠ 0`. -/
theorem foucaultPlanarCross_div_eq_iff {Ω β x y vx vy : ℝ} (hr : x ^ 2 + y ^ 2 ≠ 0) :
    (x * vy - y * vx) / (x ^ 2 + y ^ 2) = foucaultAngularVelocity Ω β 2 ↔
      -y * vx + x * vy + Ω * Real.sin β * (x ^ 2 + y ^ 2) = 0 := by
  rw [foucaultAngularVelocity_two, div_eq_iff hr]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- 3D cross-product form of the planar Foucault nonholonomic constraint for `x² + y² ≠ 0`. -/
theorem foucaultCrossProduct_div_normSq_iff {Ω β x y vx vy : ℝ} (hr : x ^ 2 + y ^ 2 ≠ 0) :
    (![x, y, (0 : ℝ)] ⨯₃ ![vx, vy, 0]) 2 / (x ^ 2 + y ^ 2) = foucaultAngularVelocity Ω β 2 ↔
      -y * vx + x * vy + Ω * Real.sin β * (x ^ 2 + y ^ 2) = 0 := by
  rw [foucaultCrossProduct_two]; exact foucaultPlanarCross_div_eq_iff hr
/-- Constraint 1-form row matrix `[-y, x]` (`1 × 2`) of the planar Foucault pendulum. -/
def foucaultConstraintMatrix (q : Fin 2 → ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ i ↦ ![-q 1, q 0] i
@[simp] lemma foucaultConstraintMatrix_zero (q : Fin 2 → ℝ) :
    foucaultConstraintMatrix q 0 0 = -q 1 := rfl
@[simp] lemma foucaultConstraintMatrix_one (q : Fin 2 → ℝ) :
    foucaultConstraintMatrix q 0 1 = q 0 := rfl
/-- Affine velocity-constraint drift `Ω * sin β * (x² + y²)` of the planar Foucault pendulum. -/
noncomputable def foucaultConstraintDrift (Ω β : ℝ) (q : Fin 2 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ Ω * Real.sin β * (q 0 ^ 2 + q 1 ^ 2)
@[simp, grind =] lemma foucaultConstraintDrift_apply (Ω β : ℝ) (q : Fin 2 → ℝ) (r : Fin 1) :
    foucaultConstraintDrift Ω β q r = Ω * Real.sin β * (q 0 ^ 2 + q 1 ^ 2) := rfl
/-- Continuous affine constraint equivalence `A(q) v + b(q) = 0`. -/
@[simp, grind =] theorem foucaultAffineConstraint_eq_zero_iff (Ω β : ℝ) (q v : Fin 2 → ℝ) :
    (foucaultConstraintMatrix q).mulVec v + foucaultConstraintDrift Ω β q = 0 ↔
      -q 1 * v 0 + q 0 * v 1 + Ω * Real.sin β * (q 0 ^ 2 + q 1 ^ 2) = 0 := by
  rw [funext_iff, Unique.forall_iff]
  simp only [default, Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    foucaultConstraintMatrix_zero, foucaultConstraintMatrix_one, foucaultConstraintDrift_apply]
/-- Full-row-rank criterion: `IsUnit (det (A(q) A(q)ᵀ)) ↔ q₀² + q₁² ≠ 0`. -/
theorem isUnit_det_foucaultConstraintMatrix_mul_transpose_iff (q : Fin 2 → ℝ) :
    IsUnit (foucaultConstraintMatrix q * (foucaultConstraintMatrix q)ᵀ).det ↔
      q 0 ^ 2 + q 1 ^ 2 ≠ 0 := by
  rw [Matrix.det_unique, isUnit_iff_ne_zero]
  rw [show (foucaultConstraintMatrix q * (foucaultConstraintMatrix q)ᵀ) default default =
    q 0 ^ 2 + q 1 ^ 2 by simp [Matrix.mul_apply, Fin.sum_univ_two]; ring]
end RotatingFrameAndConstraint
/-! ### 2. Continuous Lagrange–d'Alembert vs. Herglotz Formulations -/
section ContinuousFormulations
/-- Mechanical Lagrangian `L(q, v) = K(v) - V(q)` of the planar Foucault pendulum. -/
noncomputable def foucaultLagrangian (m g l : ℝ) (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  foucaultKineticEnergy m p.2 - foucaultPotentialEnergy m g l p.1
@[simp, grind =] lemma foucaultLagrangian_mk (m g l : ℝ) (q v : Fin 2 → ℝ) :
    foucaultLagrangian m g l (q, v) =
      foucaultKineticEnergy m v - foucaultPotentialEnergy m g l q := rfl
/-- Linear Rayleigh damping force `F(v)_i = -α * m * v_i` on `Fin 2 → ℝ`. -/
def foucaultRayleighForce (α m : ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ := fun i ↦ -α * m * v i
@[simp, grind =] lemma foucaultRayleighForce_apply (α m : ℝ) (v : Fin 2 → ℝ) (i : Fin 2) :
    foucaultRayleighForce α m v i = -α * m * v i := rfl
/-- Contact-type Herglotz Lagrangian `L_H((q, v), z) = L(q, v) - α * z` of the Foucault pendulum. -/
noncomputable def foucaultHerglotzLagrangian (m g l α : ℝ)
    (p : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ) : ℝ := foucaultLagrangian m g l p.1 - α * p.2
@[simp, grind =] lemma foucaultHerglotzLagrangian_mk (m g l α : ℝ) (q v : Fin 2 → ℝ) (z : ℝ) :
    foucaultHerglotzLagrangian m g l α ((q, v), z) = foucaultLagrangian m g l (q, v) - α * z := rfl
private lemma contDiff_foucaultLagrangian (m g l : ℝ) :
    ContDiff ℝ ∞ (foucaultLagrangian m g l) := by
  unfold foucaultLagrangian foucaultKineticEnergy foucaultPotentialEnergy; fun_prop
private lemma contDiff_foucaultHerglotzLagrangian (m g l α : ℝ) :
    ContDiff ℝ ∞ (foucaultHerglotzLagrangian m g l α) :=
  ((contDiff_foucaultLagrangian m g l).comp contDiff_fst).sub (contDiff_const.mul contDiff_snd)
private def mat12Equiv : Matrix (Fin 1) (Fin 2) ℝ ≃ₗᵢ[ℝ] (Fin 1 → Fin 2 → ℝ) :=
  { toFun := fun M i j ↦ M i j, invFun := Matrix.of, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    norm_map' := fun _ ↦ rfl }
private lemma contDiff_foucaultConstraintMatrix : ContDiff ℝ 1 foucaultConstraintMatrix :=
  mat12Equiv.toContinuousLinearEquiv.comp_contDiff_iff.mp <| contDiff_pi.mpr fun i ↦
    contDiff_pi.mpr fun j ↦ by
      fin_cases i; fin_cases j
      · exact (contDiff_pi.mp contDiff_id 1).neg
      · exact contDiff_pi.mp contDiff_id 0
private lemma lagrangianDv_foucaultLagrangian (m g l : ℝ) (q v : Fin 2 → ℝ) (i : Fin 2) :
    lagrangianDv (foucaultLagrangian m g l) q v i = m * v i := by
  rw [lagrangianDv_eq_deriv_update i
    ((contDiff_foucaultLagrangian m g l).differentiable (by simp) (q, v)),
    show (fun w ↦ foucaultLagrangian m g l (q, Function.update v i w)) = fun w ↦
      (1 / 2 * m) * w ^ 2 + ((1 / 2 * m) * (v 0 ^ 2 + v 1 ^ 2 - v i ^ 2) -
        foucaultPotentialEnergy m g l q) by
    funext w; rw [foucaultLagrangian_mk, foucaultKineticEnergy_def, sum_sq_update_fin2]; ring,
    ((hasDerivAt_sq_const_mul (1 / 2 * m) (v i)).add_const _).deriv]; ring
private lemma lagrangianDq_foucaultLagrangian (m g l : ℝ) (q v : Fin 2 → ℝ) (i : Fin 2) :
    lagrangianDq (foucaultLagrangian m g l) q v i = -(m * (g / l) * q i) := by
  rw [lagrangianDq_eq_deriv_update i
    ((contDiff_foucaultLagrangian m g l).differentiable (by simp) (q, v)),
    show (fun x ↦ foucaultLagrangian m g l (Function.update q i x, v)) = fun x ↦
      (-((1 / 2) * m * (g / l))) * x ^ 2 + (foucaultKineticEnergy m v -
        (1 / 2) * m * (g / l) * (q 0 ^ 2 + q 1 ^ 2 - q i ^ 2)) by
    funext x; rw [foucaultLagrangian_mk, foucaultPotentialEnergy_def, sum_sq_update_fin2]; ring,
    ((hasDerivAt_sq_const_mul (-((1 / 2) * m * (g / l))) (q i)).add_const _).deriv]; ring
private lemma contactDv_foucaultHerglotzLagrangian (m g l α : ℝ) (q v : Fin 2 → ℝ)
    (z : ℝ) (i : Fin 2) :
    contactDv (foucaultHerglotzLagrangian m g l α) q v z i = m * v i := by
  rw [contactDv_eq_deriv_update i
    ((contDiff_foucaultHerglotzLagrangian m g l α).differentiable (by simp) ((q, v), z))]
  simp only [foucaultHerglotzLagrangian_mk, deriv_sub_const]
  rw [← lagrangianDv_eq_deriv_update i
    ((contDiff_foucaultLagrangian m g l).differentiable (by simp) (q, v)),
    lagrangianDv_foucaultLagrangian]
private lemma contactDq_foucaultHerglotzLagrangian (m g l α : ℝ) (q v : Fin 2 → ℝ)
    (z : ℝ) (i : Fin 2) :
    contactDq (foucaultHerglotzLagrangian m g l α) q v z i = -(m * (g / l) * q i) := by
  rw [contactDq_eq_deriv_update i
    ((contDiff_foucaultHerglotzLagrangian m g l α).differentiable (by simp) ((q, v), z))]
  simp only [foucaultHerglotzLagrangian_mk, deriv_sub_const]
  rw [← lagrangianDq_eq_deriv_update i
    ((contDiff_foucaultLagrangian m g l).differentiable (by simp) (q, v)),
    lagrangianDq_foucaultLagrangian]
private lemma contactDz_foucaultHerglotzLagrangian (m g l α : ℝ) (q v : Fin 2 → ℝ) (z : ℝ) :
    contactDz (foucaultHerglotzLagrangian m g l α) q v z = -α := by
  rw [contactDz_def]; simp only [foucaultHerglotzLagrangian_mk, deriv_const_sub_mul]
/-- Coincidence of the continuous Herglotz residual and forced LA residual for the Foucault
pendulum (`\eqref{eq:LD-Foucault}` and `\eqref{eq:H-Foucault}`). -/
theorem continuousHerglotzELResidual_foucault_eq_forcedELResidual (m g l α : ℝ)
    (q : ℝ → Fin 2 → ℝ) (z : ℝ → ℝ) (t : ℝ) (i : Fin 2) :
    continuousHerglotzELResidual (foucaultHerglotzLagrangian m g l α) q z t i =
      continuousForcedELResidual (foucaultLagrangian m g l)
        (fun p ↦ foucaultRayleighForce α m p.2) q t i := by
  simp only [continuousHerglotzELResidual_def, continuousForcedELResidual_def,
    contactDv_foucaultHerglotzLagrangian, contactDq_foucaultHerglotzLagrangian,
    contactDz_foucaultHerglotzLagrangian, lagrangianDv_foucaultLagrangian,
    lagrangianDq_foucaultLagrangian, foucaultRayleighForce_apply]; ring
/-- Forced Euler–Lagrange residual of `(foucaultLagrangian, foucaultRayleighForce)` on $C^2$. -/
theorem continuousForcedELResidual_foucault_eq (m g l α : ℝ) {q : ℝ → Fin 2 → ℝ}
    (hq : ContDiff ℝ 2 q) (t : ℝ) (i : Fin 2) :
    continuousForcedELResidual (foucaultLagrangian m g l)
        (fun p ↦ foucaultRayleighForce α m p.2) q t i =
      m * deriv (deriv (fun s ↦ q s i)) t + m * (g / l) * q t i +
        α * m * deriv (fun s ↦ q s i) t := by
  have hqd : Differentiable ℝ q := hq.differentiable (by decide)
  have hqi : ContDiff ℝ 2 (fun s ↦ q s i) := contDiff_pi.mp hq i
  have hd1 : DifferentiableAt ℝ (deriv (fun s ↦ q s i)) t := hqi.differentiable_deriv_two t
  simp only [continuousForcedELResidual_def, lagrangianDv_foucaultLagrangian,
    lagrangianDq_foucaultLagrangian, foucaultRayleighForce_apply]
  rw [show (fun τ ↦ m * deriv q τ i) = fun s ↦ m * deriv (fun τ ↦ q τ i) s by
    funext s; rw [deriv_coord_eq hqd i s],
    (hd1.hasDerivAt.const_mul m).deriv, deriv_coord_eq hqd i t]; ring
/-- Continuous Herglotz residual of `foucaultHerglotzLagrangian` along any $C^2$ curve `q`. -/
theorem continuousHerglotzELResidual_foucault_eq (m g l α : ℝ) {q : ℝ → Fin 2 → ℝ}
    (hq : ContDiff ℝ 2 q) (z : ℝ → ℝ) (t : ℝ) (i : Fin 2) :
    continuousHerglotzELResidual (foucaultHerglotzLagrangian m g l α) q z t i =
      m * deriv (deriv (fun s ↦ q s i)) t + m * (g / l) * q t i +
        α * m * deriv (fun s ↦ q s i) t := by
  rw [continuousHerglotzELResidual_foucault_eq_forcedELResidual,
    continuousForcedELResidual_foucault_eq m g l α hq]
/-- Equivalence of the continuous nonholonomic Herglotz (`\eqref{eq:H-Foucault}`) and forced
Lagrange–d'Alembert (`\eqref{eq:LD-Foucault}`) Euler–Lagrange equations for the Foucault pendulum
under `\eqref{nonhol-restriction}`. -/
theorem isNonholonomicHerglotzEL_foucault_iff_continuousNonholonomicEL
    (m g l α Ω β t₀ tf : ℝ) (q : ℝ → Fin 2 → ℝ) (z : ℝ → ℝ) :
    IsNonholonomicHerglotzEL (foucaultHerglotzLagrangian m g l α) foucaultConstraintMatrix
        (foucaultConstraintDrift Ω β) t₀ tf q z ↔
      IsContinuousNonholonomicEL (foucaultLagrangian m g l)
        (fun p ↦ foucaultRayleighForce α m p.2) foucaultConstraintMatrix
        (foucaultConstraintDrift Ω β) t₀ tf q := by
  rw [isNonholonomicHerglotzEL_iff, isContinuousNonholonomicEL_iff]
  exact and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ exists_congr fun lam ↦
    forall_congr' fun i ↦ by rw [continuousHerglotzELResidual_foucault_eq_forcedELResidual]
/-- Equivalence of continuous nonholonomic Herglotz stationarity and continuous forced
Lagrange–d'Alembert stationarity for the Foucault pendulum on `[t₀, tf]` away from the origin. -/
theorem isStationary_foucaultContinuousHerglotz_iff_lagrangeDAlembert
    (m g l α Ω β : ℝ) {t₀ tf z₀ : ℝ} {q : ℝ → Fin 2 → ℝ} {z : ℝ → ℝ}
    (ht : t₀ < tf) (hq : ContDiff ℝ 2 q) (hz_cd : ContDiff ℝ 1 z)
    (hz : IsContinuousHerglotzAction (foucaultHerglotzLagrangian m g l α) t₀ tf z₀ q z)
    (hr : ∀ t ∈ Set.Icc t₀ tf, q t 0 ^ 2 + q t 1 ^ 2 ≠ 0) :
    IsNonholonomicHerglotzStationary (foucaultHerglotzLagrangian m g l α)
        foucaultConstraintMatrix (foucaultConstraintDrift Ω β) t₀ tf z₀ q z ↔
      IsContinuousLagrangeDAlembertStationary (foucaultLagrangian m g l)
        (fun p ↦ foucaultRayleighForce α m p.2) foucaultConstraintMatrix
        (foucaultConstraintDrift Ω β) t₀ tf q := by
  have hrank : ∀ t ∈ Set.Icc t₀ tf,
      IsUnit (foucaultConstraintMatrix (q t) * (foucaultConstraintMatrix (q t))ᵀ).det :=
    fun t ht_mem ↦ (isUnit_det_foucaultConstraintMatrix_mul_transpose_iff (q t)).mpr (hr t ht_mem)
  have hFe : Continuous (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ foucaultRayleighForce α m p.2) :=
    continuous_pi fun i ↦ by dsimp [foucaultRayleighForce]; fun_prop
  rw [isStationary_nonholonomicHerglotz_iff ht
      ((contDiff_foucaultHerglotzLagrangian m g l α).of_le (by simp)) hq hz_cd hz
      contDiff_foucaultConstraintMatrix hrank,
    isStationary_lagrangeDAlembert_iff ht ((contDiff_foucaultLagrangian m g l).of_le (by simp))
      hFe contDiff_foucaultConstraintMatrix hq hrank,
    isNonholonomicHerglotzEL_foucault_iff_continuousNonholonomicEL]
end ContinuousFormulations
/-! ### Shared Multiplier-Scaling and Linear One-Step Solver Infrastructure -/
private lemma exists_foucaultMultiplier_iff {m : ℝ} (hm : m ≠ 0) (q E LHS : Fin 2 → ℝ)
    (hLHS : ∀ i, LHS i = m * E i) :
    (∃ lam : Fin 1 → ℝ, ∀ i : Fin 2, LHS i = ∑ r : Fin 1, lam r * foucaultConstraintMatrix q r i) ↔
      ∃ lam₁ : ℝ, E 0 + lam₁ * (q 1 / m) = 0 ∧ E 1 - lam₁ * (q 0 / m) = 0 := by
  refine ⟨fun ⟨lam, hlam⟩ ↦ ⟨lam 0, ?_, ?_⟩, fun ⟨lam₁, hx, hy⟩ ↦
    ⟨fun _ ↦ lam₁, fin_two_forall_iff.mpr ⟨?_, ?_⟩⟩⟩
  · have h0 := hlam 0; rw [hLHS 0, Fin.sum_univ_one, foucaultConstraintMatrix_zero] at h0
    field_simp [hm]; linear_combination h0
  · have h1 := hlam 1; rw [hLHS 1, Fin.sum_univ_one, foucaultConstraintMatrix_one] at h1
    field_simp [hm]; linear_combination h1
  · rw [hLHS 0, Fin.sum_univ_one, foucaultConstraintMatrix_zero]; field_simp [hm] at hx
    linear_combination hx
  · rw [hLHS 1, Fin.sum_univ_one, foucaultConstraintMatrix_one]; field_simp [hm] at hy
    linear_combination hy
private def IsFoucaultLinearStep (m Ω β h c rx ry : ℝ) (qCurr : Fin 2 → ℝ)
    (p : (Fin 2 → ℝ) × ℝ) : Prop :=
  -c * p.1 0 + rx + p.2 * (qCurr 1 / m) = 0 ∧ -c * p.1 1 + ry - p.2 * (qCurr 0 / m) = 0 ∧
    -qCurr 1 * ((p.1 0 - qCurr 0) / h) + qCurr 0 * ((p.1 1 - qCurr 1) / h) +
      Ω * Real.sin β * (qCurr 0 ^ 2 + qCurr 1 ^ 2) = 0
private noncomputable def foucaultLinearStepSol (m Ω β h c rx ry : ℝ) (qCurr : Fin 2 → ℝ) :
    (Fin 2 → ℝ) × ℝ :=
  let rSq := qCurr 0 ^ 2 + qCurr 1 ^ 2
  let lam₁ := m * (-qCurr 1 * rx + qCurr 0 * ry + c * h * Ω * Real.sin β * rSq) / rSq
  (![(rx + lam₁ * (qCurr 1 / m)) / c, (ry - lam₁ * (qCurr 0 / m)) / c], lam₁)
private lemma foucaultLinearStepSol_spec {m Ω β h c rx ry : ℝ} {qCurr : Fin 2 → ℝ}
    (hq : qCurr 0 ^ 2 + qCurr 1 ^ 2 ≠ 0) (hm : m ≠ 0) (hh : h ≠ 0) (hc : c ≠ 0) :
    IsFoucaultLinearStep m Ω β h c rx ry qCurr (foucaultLinearStepSol m Ω β h c rx ry qCurr) := by
  dsimp only [IsFoucaultLinearStep, foucaultLinearStepSol, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  exact ⟨by field_simp [hq, hm, hc]; ring, by field_simp [hq, hm, hc]; ring,
    by field_simp [hq, hm, hh, hc]; ring⟩
private lemma existsUnique_foucaultLinearStep {m Ω β h c rx ry : ℝ} {qCurr : Fin 2 → ℝ}
    (hq : qCurr 0 ^ 2 + qCurr 1 ^ 2 ≠ 0) (hm : m ≠ 0) (hh : h ≠ 0) (hc : c ≠ 0) :
    ∃! p : (Fin 2 → ℝ) × ℝ, IsFoucaultLinearStep m Ω β h c rx ry qCurr p := by
  refine ⟨foucaultLinearStepSol m Ω β h c rx ry qCurr,
    foucaultLinearStepSol_spec hq hm hh hc, fun ⟨qNext, lam₁⟩ ⟨hx, hy, hcon⟩ ↦ ?_⟩
  dsimp only at hx hy hcon
  have hqx : qNext 0 = (rx + lam₁ * (qCurr 1 / m)) / c := by
    field_simp [hc, hm] at hx ⊢; linear_combination -hx
  have hqy : qNext 1 = (ry - lam₁ * (qCurr 0 / m)) / c := by
    field_simp [hc, hm] at hy ⊢; linear_combination -hy
  rw [hqx, hqy] at hcon
  have hlam : lam₁ = (foucaultLinearStepSol m Ω β h c rx ry qCurr).2 := by
    dsimp only [foucaultLinearStepSol]; field_simp [hc, hm, hh] at hcon; field_simp [hq]
    linear_combination -hcon
  exact Prod.ext (funext (fin_two_forall_iff.mpr
    ⟨by dsimp only; rw [hqx, hlam]; rfl, by dsimp only; rw [hqy, hlam]; rfl⟩)) hlam
/-! ### 3. Discrete Lagrange–d'Alembert Foucault Integrator -/
section DiscreteLAIntegrator
/-- First-order left-point discrete Lagrangian for the Foucault LA integrator. -/
noncomputable def foucaultLADiscreteLagrangian (m g l h : ℝ) (q₀ q₁ : Fin 2 → ℝ) : ℝ :=
  h * foucaultLagrangian m g l (leftPointDiscretization h q₀ q₁)
lemma foucaultLADiscreteLagrangian_def (m g l h : ℝ) (q₀ q₁ : Fin 2 → ℝ) :
    foucaultLADiscreteLagrangian m g l h q₀ q₁ =
      h * foucaultLagrangian m g l (leftPointDiscretization h q₀ q₁) := rfl
/-- Explicit finite-difference formula for `foucaultLADiscreteLagrangian` when `h ≠ 0`. -/
theorem foucaultLADiscreteLagrangian_eq {m g l h : ℝ} (hh : h ≠ 0) (q₀ q₁ : Fin 2 → ℝ) :
    foucaultLADiscreteLagrangian m g l h q₀ q₁ =
      (m / (2 * h)) * ((q₁ 0 - q₀ 0) ^ 2 + (q₁ 1 - q₀ 1) ^ 2) -
        (h * m * g / (2 * l)) * (q₀ 0 ^ 2 + q₀ 1 ^ 2) := by
  simp only [foucaultLADiscreteLagrangian_def, leftPointDiscretization_def, foucaultLagrangian_mk,
    foucaultKineticEnergy_def, foucaultPotentialEnergy_def, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul]
  have hinv : h * h⁻¹ ^ 2 = h⁻¹ := by field_simp [hh]
  rw [div_eq_mul_inv m (2 * h), div_eq_mul_inv (h * m * g) (2 * l), div_eq_mul_inv g l,
    mul_inv (2 : ℝ) h, mul_inv (2 : ℝ) l]
  linear_combination (1 / 2 * m * ((q₁ 0 - q₀ 0) ^ 2 + (q₁ 1 - q₀ 1) ^ 2)) * hinv
/-- Left-point discrete Rayleigh force covector `-α * m * ((q₁ - q₀) · v)`. -/
noncomputable def foucaultFdMinus (α m : ℝ) (q₀ q₁ : Fin 2 → ℝ) : StrongDual ℝ (Fin 2 → ℝ) :=
  (-α * m * (q₁ 0 - q₀ 0)) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
    (-α * m * (q₁ 1 - q₀ 1)) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
@[simp, grind =] lemma foucaultFdMinus_apply (α m : ℝ) (q₀ q₁ v : Fin 2 → ℝ) :
    foucaultFdMinus α m q₀ q₁ v = -α * m * ((q₁ 0 - q₀ 0) * v 0 + (q₁ 1 - q₀ 1) * v 1) := by
  simp only [foucaultFdMinus, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring
/-- Right-point discrete Rayleigh force covector `0` for the left-point quadrature. -/
def foucaultFdPlus : (Fin 2 → ℝ) → (Fin 2 → ℝ) → StrongDual ℝ (Fin 2 → ℝ) := 0
@[simp, grind =] lemma foucaultFdPlus_apply (q₀ q₁ : Fin 2 → ℝ) : foucaultFdPlus q₀ q₁ = 0 := rfl
/-- Discrete Foucault Lagrange–d'Alembert integrator equations on `q : Fin (N + 1) → Fin 2 → ℝ`. -/
def IsFoucaultLAIntegratorEqs (m g l α Ω β h : ℝ) {N : ℕ} (q : Fin (N + 1) → Fin 2 → ℝ) : Prop :=
  (∀ j : Fin N, -(q j.castSucc 1) * ((q j.succ 0 - q j.castSucc 0) / h) +
      (q j.castSucc 0) * ((q j.succ 1 - q j.castSucc 1) / h) +
      Ω * Real.sin β * (q j.castSucc 0 ^ 2 + q j.castSucc 1 ^ 2) = 0) ∧
    ∀ (j : Fin N) (hj : j.1 + 1 < N), ∃ lam₁ : ℝ,
      (-(q ⟨j.1 + 2, by omega⟩ 0) + 2 * q j.succ 0 - q j.castSucc 0) / h - h * (g / l) * q j.succ 0
          - α * (q ⟨j.1 + 2, by omega⟩ 0 - q j.succ 0) + lam₁ * (q j.succ 1 / m) = 0 ∧
        (-(q ⟨j.1 + 2, by omega⟩ 1) + 2 * q j.succ 1 - q j.castSucc 1) / h -
          h * (g / l) * q j.succ 1 - α * (q ⟨j.1 + 2, by omega⟩ 1 - q j.succ 1) -
          lam₁ * (q j.succ 0 / m) = 0
private lemma differentiableAt_foucaultLA (m g l h : ℝ) (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    DifferentiableAt ℝ (Function.uncurry (foucaultLADiscreteLagrangian m g l h)) p := by
  rw [show Function.uncurry (foucaultLADiscreteLagrangian m g l h) = fun p ↦
      h * ((1 / 2) * m * ((h⁻¹ * (p.2 0 - p.1 0)) ^ 2 + (h⁻¹ * (p.2 1 - p.1 1)) ^ 2) -
        (1 / 2) * m * (g * l⁻¹) * (p.1 0 ^ 2 + p.1 1 ^ 2)) by
    funext ⟨q₀, q₁⟩; simp [foucaultLADiscreteLagrangian_def, foucaultKineticEnergy_def,
      foucaultPotentialEnergy_def, leftPointDiscretization_def, div_eq_mul_inv]]; fun_prop
private lemma deriv_foucaultLA_D2 {m g l h : ℝ} (hh : h ≠ 0) (q₀ q₁ : Fin 2 → ℝ) (i : Fin 2) :
    deriv (fun y ↦ foucaultLADiscreteLagrangian m g l h q₀ (Function.update q₁ i y)) (q₁ i) =
      m * ((q₁ i - q₀ i) / h) := by
  rw [show (fun y ↦ foucaultLADiscreteLagrangian m g l h q₀ (Function.update q₁ i y)) = fun y ↦
      (m / (2 * h)) * (y - q₀ i) ^ 2 - 0 * y ^ 2 +
        ((m / (2 * h)) * ((q₁ 0 - q₀ 0) ^ 2 + (q₁ 1 - q₀ 1) ^ 2 - (q₁ i - q₀ i) ^ 2) -
          (h * m * g / (2 * l)) * (q₀ 0 ^ 2 + q₀ 1 ^ 2)) by
    funext y; rw [foucaultLADiscreteLagrangian_eq hh, diff_sq_update_right_fin2]; ring,
    deriv_sub_sq_right_sub_sq]; field_simp [hh]; ring
private lemma deriv_foucaultLA_D1 {m g l h : ℝ} (hh : h ≠ 0) (q₀ q₁ : Fin 2 → ℝ) (i : Fin 2) :
    deriv (fun x ↦ foucaultLADiscreteLagrangian m g l h (Function.update q₀ i x) q₁) (q₀ i) =
      -m * ((q₁ i - q₀ i) / h) - h * m * (g / l) * q₀ i := by
  rw [show (fun x ↦ foucaultLADiscreteLagrangian m g l h (Function.update q₀ i x) q₁) = fun x ↦
      (m / (2 * h)) * (q₁ i - x) ^ 2 - (h * m * (g / l) / 2) * x ^ 2 +
        ((m / (2 * h)) * ((q₁ 0 - q₀ 0) ^ 2 + (q₁ 1 - q₀ 1) ^ 2 - (q₁ i - q₀ i) ^ 2) -
          (h * m * (g / l) / 2) * (q₀ 0 ^ 2 + q₀ 1 ^ 2 - q₀ i ^ 2)) by
    funext x; rw [foucaultLADiscreteLagrangian_eq hh, diff_sq_update_left_fin2, sum_sq_update_fin2,
      div_eq_mul_inv (h * m * g) (2 * l), div_eq_mul_inv g l, mul_inv (2 : ℝ) l]; ring,
    deriv_sub_sq_left_sub_sq]; field_simp [hh]
/-- Discrete Foucault constraint equivalence for `leftPointDiscretization`. -/
@[simp, grind =] theorem foucaultDiscreteConstraint_eq_iff (Ω β h : ℝ) (q₀ q₁ : Fin 2 → ℝ) :
    discreteConstraintMap foucaultConstraintMatrix (foucaultConstraintDrift Ω β)
        (leftPointDiscretization h) q₀ q₁ = 0 ↔
      -q₀ 1 * ((q₁ 0 - q₀ 0) / h) + q₀ 0 * ((q₁ 1 - q₀ 1) / h) +
        Ω * Real.sin β * (q₀ 0 ^ 2 + q₀ 1 ^ 2) = 0 := by
  rw [discreteConstraintMap_def, leftPointDiscretization_fst, leftPointDiscretization_snd,
    foucaultAffineConstraint_eq_zero_iff]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, inv_mul_eq_div]
/-- Equivalence of `IsNonholonomicForcedDiscreteEL` and `IsFoucaultLAIntegratorEqs` (`m, h ≠ 0`). -/
theorem isNonholonomicForcedDiscreteEL_foucault_iff {m g l α Ω β h : ℝ} (hm : m ≠ 0) (hh : h ≠ 0)
    {N : ℕ} (q : Fin (N + 1) → Fin 2 → ℝ) :
    IsNonholonomicForcedDiscreteEL (foucaultLADiscreteLagrangian m g l h) (foucaultFdMinus α m) 0
        foucaultConstraintMatrix (foucaultConstraintDrift Ω β) (leftPointDiscretization h) q ↔
      IsFoucaultLAIntegratorEqs m g l α Ω β h q := by
  rw [isNonholonomicForcedDiscreteEL_iff_coord fun _ ↦ differentiableAt_foucaultLA m g l h _]
  dsimp only [IsFoucaultLAIntegratorEqs]
  refine and_congr (forall_congr' fun _ ↦ foucaultDiscreteConstraint_eq_iff Ω β h _ _)
    (forall₂_congr fun j hj ↦ exists_foucaultMultiplier_iff hm (q j.succ)
      (fun i ↦ (-(q ⟨j.1 + 2, by omega⟩ i) + 2 * q j.succ i - q j.castSucc i) / h -
        h * (g / l) * q j.succ i - α * (q ⟨j.1 + 2, by omega⟩ i - q j.succ i)) _
      (fin_two_forall_iff.mpr ⟨?_, ?_⟩)) <;>
    (rw [deriv_foucaultLA_D2 hh, deriv_foucaultLA_D1 hh]; simp [foucaultFdMinus_apply];
      field_simp [hh]; ring)
/-- Variational equivalence for the Foucault discrete LA integrator (`m ≠ 0`, `h ≠ 0`). -/
theorem isStationary_foucaultLA_iff {m g l α Ω β h : ℝ} (hm : m ≠ 0) (hh : h ≠ 0)
    {N : ℕ} (q : Fin (N + 1) → Fin 2 → ℝ) :
    ((∀ j : Fin N, discreteConstraintMap foucaultConstraintMatrix (foucaultConstraintDrift Ω β)
        (leftPointDiscretization h) (q j.castSucc) (q j.succ) = 0) ∧
      ∀ δq : Fin (N + 1) → Fin 2 → ℝ, IsAdmissibleVariation foucaultConstraintMatrix q δq →
        HasDerivAt (fun ε : ℝ ↦
            discreteActionSum (foucaultLADiscreteLagrangian m g l h) (fun i ↦ q i + ε • δq i))
          (-(∑ j : Fin N, foucaultFdMinus α m (q j.castSucc) (q j.succ) (δq j.castSucc))) 0) ↔
      IsFoucaultLAIntegratorEqs m g l α Ω β h q := by
  simpa only [Pi.zero_apply, zero_apply, add_zero] using
    (isStationary_nonholonomicForcedDiscreteLA_iff (FdPlus := 0)
      fun _ ↦ differentiableAt_foucaultLA m g l h _).trans
      (isNonholonomicForcedDiscreteEL_foucault_iff hm hh q)
/-- Single-step Foucault LA equations advancing `(qPrev, qCurr)` to `(qNext, lam₁)`. -/
def IsFoucaultLAStepEqs (m g l α Ω β h : ℝ) (qPrev qCurr qNext : Fin 2 → ℝ) (lam₁ : ℝ) : Prop :=
  (-qNext 0 + 2 * qCurr 0 - qPrev 0) / h - h * (g / l) * qCurr 0 -
      α * (qNext 0 - qCurr 0) + lam₁ * (qCurr 1 / m) = 0 ∧
    (-qNext 1 + 2 * qCurr 1 - qPrev 1) / h - h * (g / l) * qCurr 1 -
      α * (qNext 1 - qCurr 1) - lam₁ * (qCurr 0 / m) = 0 ∧
    -qCurr 1 * ((qNext 0 - qCurr 0) / h) + qCurr 0 * ((qNext 1 - qCurr 1) / h) +
      Ω * Real.sin β * (qCurr 0 ^ 2 + qCurr 1 ^ 2) = 0
/-- Explicit closed-form one-step solver `(qNext, lam₁)` for the Foucault LA integrator. -/
noncomputable def foucaultLAStep (m g l α Ω β h : ℝ) (qPrev qCurr : Fin 2 → ℝ) :
    (Fin 2 → ℝ) × ℝ :=
  let c := (1 + α * h) / h; let rSq := qCurr 0 ^ 2 + qCurr 1 ^ 2
  let rx := (2 * qCurr 0 - qPrev 0) / h - h * (g / l) * qCurr 0 + α * qCurr 0
  let ry := (2 * qCurr 1 - qPrev 1) / h - h * (g / l) * qCurr 1 + α * qCurr 1
  let lam₁ := m * (-qCurr 1 * rx + qCurr 0 * ry + c * h * Ω * Real.sin β * rSq) / rSq
  (![(rx + lam₁ * (qCurr 1 / m)) / c, (ry - lam₁ * (qCurr 0 / m)) / c], lam₁)
private lemma isFoucaultLAStepEqs_iff_linear {m g l α Ω β h : ℝ} (hh : h ≠ 0)
    (qPrev qCurr : Fin 2 → ℝ) (p : (Fin 2 → ℝ) × ℝ) :
    IsFoucaultLAStepEqs m g l α Ω β h qPrev qCurr p.1 p.2 ↔
      IsFoucaultLinearStep m Ω β h ((1 + α * h) / h)
        ((2 * qCurr 0 - qPrev 0) / h - h * (g / l) * qCurr 0 + α * qCurr 0)
        ((2 * qCurr 1 - qPrev 1) / h - h * (g / l) * qCurr 1 + α * qCurr 1) qCurr p := by
  dsimp only [IsFoucaultLAStepEqs, IsFoucaultLinearStep]
  refine and_congr ?_ (and_congr ?_ Iff.rfl) <;>
    exact eq_iff_eq_cancel_right.mpr (by field_simp [hh]; ring)
/-- Correctness of the explicit Foucault LA one-step solver `foucaultLAStep`. -/
theorem isFoucaultLAStepEqs_foucaultLAStep {m g l α Ω β h : ℝ} {qPrev qCurr : Fin 2 → ℝ}
    (hq : qCurr 0 ^ 2 + qCurr 1 ^ 2 ≠ 0) (hm : m ≠ 0) (hh : h ≠ 0) (hαh : 1 + α * h ≠ 0) :
    IsFoucaultLAStepEqs m g l α Ω β h qPrev qCurr
      (foucaultLAStep m g l α Ω β h qPrev qCurr).1 (foucaultLAStep m g l α Ω β h qPrev qCurr).2 :=
  (isFoucaultLAStepEqs_iff_linear hh qPrev qCurr _).mpr
    (foucaultLinearStepSol_spec hq hm hh (div_ne_zero hαh hh))
/-- Unique one-step solvability of the Foucault LA integrator (`qCurr ≠ 0`, `1 + α * h ≠ 0`). -/
theorem existsUnique_foucaultLAStep {m g l α Ω β h : ℝ} {qPrev qCurr : Fin 2 → ℝ}
    (hq : qCurr 0 ^ 2 + qCurr 1 ^ 2 ≠ 0) (hm : m ≠ 0) (hh : h ≠ 0) (hαh : 1 + α * h ≠ 0) :
    ∃! p : (Fin 2 → ℝ) × ℝ, IsFoucaultLAStepEqs m g l α Ω β h qPrev qCurr p.1 p.2 := by
  simp_rw [isFoucaultLAStepEqs_iff_linear hh]
  exact existsUnique_foucaultLinearStep hq hm hh (div_ne_zero hαh hh)
end DiscreteLAIntegrator
/-! ### 4. Discrete Herglotz Contact Foucault Integrator -/
section DiscreteContactIntegrator
private noncomputable def foucaultContactL0 (m g l α h : ℝ) (q₀ q₁ : Fin 2 → ℝ) (z₀ : ℝ) : ℝ :=
  (m / 2) * (((q₁ 0 - q₀ 0) / h) ^ 2 + ((q₁ 1 - q₀ 1) / h) ^ 2) -
    (m * g / (2 * l)) * ((q₀ 0 ^ 2 + q₀ 1 ^ 2 + q₁ 0 ^ 2 + q₁ 1 ^ 2) / 2) - α * z₀
/-- Trapezoidal-potential discrete Herglotz Lagrangian for the Foucault Contact integrator. -/
noncomputable def foucaultContactLd (m g l α h : ℝ) (q₀ q₁ : Fin 2 → ℝ) (z₀ _z₁ : ℝ) : ℝ :=
  (m / 2) * (((q₁ 0 - q₀ 0) / h) ^ 2 + ((q₁ 1 - q₀ 1) / h) ^ 2) -
    (m * g / (2 * l)) * ((q₀ 0 ^ 2 + q₀ 1 ^ 2 + q₁ 0 ^ 2 + q₁ 1 ^ 2) / 2) - α * z₀
lemma foucaultContactLd_def (m g l α h : ℝ) (q₀ q₁ : Fin 2 → ℝ) (z₀ z₁ : ℝ) :
    foucaultContactLd m g l α h q₀ q₁ z₀ z₁ =
      (m / 2) * (((q₁ 0 - q₀ 0) / h) ^ 2 + ((q₁ 1 - q₀ 1) / h) ^ 2) -
        (m * g / (2 * l)) * ((q₀ 0 ^ 2 + q₀ 1 ^ 2 + q₁ 0 ^ 2 + q₁ 1 ^ 2) / 2) - α * z₀ := rfl
private lemma foucaultContactLd_eq_L0 (m g l α h : ℝ) :
    foucaultContactLd m g l α h = fun q₀ q₁ z₀ _ ↦ foucaultContactL0 m g l α h q₀ q₁ z₀ := rfl
/-- Trapezoidal-average derivation of `foucaultContactLd` from `foucaultHerglotzLagrangian`. -/
theorem foucaultContactLd_eq_trapezoidal_average (m g l α h : ℝ) (q₀ q₁ : Fin 2 → ℝ) (z₀ z₁ : ℝ) :
    foucaultContactLd m g l α h q₀ q₁ z₀ z₁ =
      (inducedDiscreteContactLagrangian (foucaultHerglotzLagrangian m g l α)
          (leftPointDiscretization h) leftPointActionDiscretization q₀ q₁ z₀ z₁ +
        inducedDiscreteContactLagrangian (foucaultHerglotzLagrangian m g l α)
          (fun q q' ↦ (q', h⁻¹ • (q' - q))) leftPointActionDiscretization q₀ q₁ z₀ z₁) / 2 := by
  simp only [foucaultContactLd_def, inducedDiscreteContactLagrangian_apply,
    leftPointActionDiscretization_apply, leftPointDiscretization_def, foucaultHerglotzLagrangian_mk,
    foucaultLagrangian_mk, foucaultKineticEnergy_def, foucaultPotentialEnergy_def, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, inv_mul_eq_div]
  rw [div_eq_mul_inv (m * g) (2 * l), div_eq_mul_inv g l, mul_inv (2 : ℝ) l]; ring
/-- Discrete Foucault Herglotz Contact integrator equations on `q : Fin (N + 1) → Fin 2 → ℝ`. -/
def IsFoucaultContactIntegratorEqs (m g l α Ω β h : ℝ) {N : ℕ}
    (q : Fin (N + 1) → Fin 2 → ℝ) : Prop :=
  (∀ j : Fin N, -(q j.castSucc 1) * ((q j.succ 0 - q j.castSucc 0) / h) +
      (q j.castSucc 0) * ((q j.succ 1 - q j.castSucc 1) / h) +
      Ω * Real.sin β * (q j.castSucc 0 ^ 2 + q j.castSucc 1 ^ 2) = 0) ∧
    ∀ (j : Fin N) (hj : j.1 + 1 < N), ∃ lam₁ : ℝ,
      (-(q ⟨j.1 + 2, by omega⟩ 0) + 2 * q j.succ 0 - q j.castSucc 0) / h ^ 2 - (g / l) * q j.succ 0
          - α * ((q j.succ 0 - q j.castSucc 0) / h - (h / 2) * (g / l) * q j.succ 0) +
          lam₁ * (q j.succ 1 / m) = 0 ∧
        (-(q ⟨j.1 + 2, by omega⟩ 1) + 2 * q j.succ 1 - q j.castSucc 1) / h ^ 2 -
          (g / l) * q j.succ 1 -
          α * ((q j.succ 1 - q j.castSucc 1) / h - (h / 2) * (g / l) * q j.succ 1) -
          lam₁ * (q j.succ 0 / m) = 0
/-- Identical panel constraint discretization across the Foucault LA and Contact integrators. -/
theorem foucaultLA_and_contact_same_discreteConstraint (Ω β h : ℝ) {N : ℕ}
    (q : Fin (N + 1) → Fin 2 → ℝ) :
    (∀ j : Fin N, (q j.castSucc, q j.succ) ∈ discreteConstraintSet foucaultConstraintMatrix
        (foucaultConstraintDrift Ω β) (leftPointDiscretization h)) ↔
      ∀ j : Fin N, -(q j.castSucc 1) * ((q j.succ 0 - q j.castSucc 0) / h) +
          (q j.castSucc 0) * ((q j.succ 1 - q j.castSucc 1) / h) +
          Ω * Real.sin β * (q j.castSucc 0 ^ 2 + q j.castSucc 1 ^ 2) = 0 :=
  forall_congr' fun _ ↦
    mem_discreteConstraintSet_iff.trans (foucaultDiscreteConstraint_eq_iff Ω β h _ _)
private lemma contDiff_foucaultContactL0 (m g l α h : ℝ) :
    ContDiff ℝ ∞ (fun t : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ ↦
      foucaultContactL0 m g l α h t.1 t.2.1 t.2.2) := by
  rw [show (fun t : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ ↦
        foucaultContactL0 m g l α h t.1 t.2.1 t.2.2) = fun t ↦
      (m * (2 : ℝ)⁻¹) * (((t.2.1 0 - t.1 0) * h⁻¹) ^ 2 + ((t.2.1 1 - t.1 1) * h⁻¹) ^ 2) -
        (m * g * (2 * l)⁻¹) * ((t.1 0 ^ 2 + t.1 1 ^ 2 + t.2.1 0 ^ 2 + t.2.1 1 ^ 2) * (2 : ℝ)⁻¹) -
        α * t.2.2 by funext t; simp [foucaultContactL0, div_eq_mul_inv]]; fun_prop
private lemma deriv_foucaultContactL0_D1 {m g l α h : ℝ} (hh : h ≠ 0)
    (q₀ q₁ : Fin 2 → ℝ) (z₀ : ℝ) (i : Fin 2) :
    deriv (fun x ↦ foucaultContactL0 m g l α h (Function.update q₀ i x) q₁ z₀) (q₀ i) =
      -m * ((q₁ i - q₀ i) / h ^ 2) - (m / 2) * (g / l) * q₀ i := by
  rw [show (fun x ↦ foucaultContactL0 m g l α h (Function.update q₀ i x) q₁ z₀) = fun x ↦
      (m / (2 * h ^ 2)) * (q₁ i - x) ^ 2 - (m * (g / l) / 4) * x ^ 2 +
        ((m / (2 * h ^ 2)) * ((q₁ 0 - q₀ 0) ^ 2 + (q₁ 1 - q₀ 1) ^ 2 - (q₁ i - q₀ i) ^ 2) -
          (m * (g / l) / 4) * (q₀ 0 ^ 2 + q₀ 1 ^ 2 - q₀ i ^ 2 + q₁ 0 ^ 2 + q₁ 1 ^ 2) - α * z₀) by
    funext x; simp only [foucaultContactL0]
    rw [div_pow, div_pow, ← add_div, diff_sq_update_left_fin2 q₀ q₁ i x,
      show Function.update q₀ i x 0 ^ 2 + Function.update q₀ i x 1 ^ 2 + q₁ 0 ^ 2 + q₁ 1 ^ 2 =
        (Function.update q₀ i x 0 ^ 2 + Function.update q₀ i x 1 ^ 2) + (q₁ 0 ^ 2 + q₁ 1 ^ 2) by
          ring, sum_sq_update_fin2 q₀ i x,
      div_eq_mul_inv (m * g) (2 * l), div_eq_mul_inv g l, mul_inv (2 : ℝ) l]
    field_simp [hh]; ring, deriv_sub_sq_left_sub_sq]; field_simp [hh]; ring
private lemma deriv_foucaultContactL0_D2 {m g l α h : ℝ} (hh : h ≠ 0)
    (q₀ q₁ : Fin 2 → ℝ) (z₀ : ℝ) (i : Fin 2) :
    deriv (fun y ↦ foucaultContactL0 m g l α h q₀ (Function.update q₁ i y) z₀) (q₁ i) =
      m * ((q₁ i - q₀ i) / h ^ 2) - (m / 2) * (g / l) * q₁ i := by
  rw [show (fun y ↦ foucaultContactL0 m g l α h q₀ (Function.update q₁ i y) z₀) =
    fun y ↦ foucaultContactL0 m g l α h (Function.update q₁ i y) q₀ z₀ by
      funext y; simp only [foucaultContactL0]; ring,
    deriv_foucaultContactL0_D1 hh q₁ q₀ z₀ i]; ring
/-- Equivalence of `IsConstrainedDiscreteHerglotzEL` and `IsFoucaultContactIntegratorEqs`. -/
theorem isConstrainedDiscreteHerglotzEL_foucault_iff {m g l α Ω β h : ℝ} (hm : m ≠ 0) (hh : h ≠ 0)
    {N : ℕ} (q : Fin (N + 1) → Fin 2 → ℝ) (z : Fin (N + 1) → ℝ) :
    IsConstrainedDiscreteHerglotzEL (foucaultContactLd m g l α h) h foucaultConstraintMatrix
        (foucaultConstraintDrift Ω β) (leftPointDiscretization h) q z ↔
      IsFoucaultContactIntegratorEqs m g l α Ω β h q := by
  have hL0 : ∀ j : Fin N, DifferentiableAt ℝ (fun t : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ ↦
      foucaultContactL0 m g l α h t.1 t.2.1 t.2.2) (q j.castSucc, q j.succ, z j.castSucc) :=
    fun _ ↦ ((contDiff_foucaultContactL0 m g l α h).differentiable (by simp)) _
  rw [foucaultContactLd_eq_L0, isConstrainedDiscreteHerglotzEL_of_indep_sndAction_iff_coord hL0]
  dsimp only [IsFoucaultContactIntegratorEqs]
  refine and_congr (forall_congr' fun _ ↦ foucaultDiscreteConstraint_eq_iff Ω β h _ _)
    (forall₂_congr fun j hj ↦ exists_foucaultMultiplier_iff hm (q j.succ)
      (fun i ↦ (-(q ⟨j.1 + 2, by omega⟩ i) + 2 * q j.succ i - q j.castSucc i) / h ^ 2 -
        (g / l) * q j.succ i -
        α * ((q j.succ i - q j.castSucc i) / h - (h / 2) * (g / l) * q j.succ i)) _ fun i ↦ ?_)
  rw [deriv_foucaultContactL0_D1 hh, deriv_foucaultContactL0_D2 hh]
  simp only [foucaultContactL0, deriv_const_sub_mul]; field_simp [hh]; ring
/-- Terminal constrained discrete Herglotz stationarity for the Foucault Contact integrator. -/
theorem isConstrainedDiscreteHerglotzStationary_foucault_iff {m g l α Ω β h : ℝ}
    (hm : m ≠ 0) (hh : h ≠ 0) (hαh : 1 - h * α ≠ 0)
    {N : ℕ} {q : Fin (N + 1) → Fin 2 → ℝ} {z : Fin (N + 1) → ℝ}
    (hact : IsDiscreteHerglotzAction (foucaultContactLd m g l α h) h q z) :
    ((∀ j : Fin N, discreteConstraintMap foucaultConstraintMatrix (foucaultConstraintDrift Ω β)
        (leftPointDiscretization h) (q j.castSucc) (q j.succ) = 0) ∧
      ∀ (δq : Fin (N + 1) → Fin 2 → ℝ), IsAdmissibleVariation foucaultConstraintMatrix q δq →
        ∀ (zFam : ℝ → Fin (N + 1) → ℝ), zFam 0 = z → (∀ ε, zFam ε 0 = z 0) →
          (∀ᶠ ε in 𝓝 0, IsDiscreteHerglotzAction (foucaultContactLd m g l α h) h
            (fun i ↦ q i + ε • δq i) (zFam ε)) →
          (∀ i, DifferentiableAt ℝ (fun ε ↦ zFam ε i) 0) →
          HasDerivAt (fun ε ↦ zFam ε (Fin.last N)) 0 0) ↔
      IsFoucaultContactIntegratorEqs m g l α Ω β h q := by
  have hstrict : ∀ j : Fin N, ∃ L' : ((Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) →L[ℝ] ℝ, HasStrictFDerivAt
      (fun t : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ ↦ foucaultContactL0 m g l α h t.1 t.2.1 t.2.2) L'
      (q j.castSucc, q j.succ, z j.castSucc) :=
    fun _ ↦ ⟨_, (contDiff_foucaultContactL0 m g l α h).hasStrictFDerivAt (by simp)⟩
  have hD3 : ∀ j : Fin N, 1 + h * deriv (fun w ↦ foucaultContactL0 m g l α h
      (q j.castSucc) (q j.succ) w) (z j.castSucc) ≠ 0 := by
    intro _; simp only [foucaultContactL0, deriv_const_sub_mul]; intro h0; apply hαh; linarith
  have hiff := isConstrainedDiscreteHerglotzEL_foucault_iff (g := g) (l := l) (α := α)
    (Ω := Ω) (β := β) hm hh q z
  rw [foucaultContactLd_eq_L0] at hact hiff ⊢
  exact (isConstrainedDiscreteHerglotzStationary_of_indep_sndAction_iff_coord
    hh hact hstrict hD3).trans ((isConstrainedDiscreteHerglotzEL_of_indep_sndAction_iff_coord
    fun j ↦ (hstrict j).choose_spec.hasFDerivAt.differentiableAt).symm.trans hiff)
/-- Single-step Foucault Contact equations advancing `(qPrev, qCurr)` to `(qNext, lam₁)`. -/
def IsFoucaultContactStepEqs (m g l α Ω β h : ℝ)
    (qPrev qCurr qNext : Fin 2 → ℝ) (lam₁ : ℝ) : Prop :=
  (-qNext 0 + 2 * qCurr 0 - qPrev 0) / h ^ 2 - (g / l) * qCurr 0 -
      α * ((qCurr 0 - qPrev 0) / h - (h / 2) * (g / l) * qCurr 0) + lam₁ * (qCurr 1 / m) = 0 ∧
    (-qNext 1 + 2 * qCurr 1 - qPrev 1) / h ^ 2 - (g / l) * qCurr 1 -
      α * ((qCurr 1 - qPrev 1) / h - (h / 2) * (g / l) * qCurr 1) - lam₁ * (qCurr 0 / m) = 0 ∧
    -qCurr 1 * ((qNext 0 - qCurr 0) / h) + qCurr 0 * ((qNext 1 - qCurr 1) / h) +
      Ω * Real.sin β * (qCurr 0 ^ 2 + qCurr 1 ^ 2) = 0
/-- Explicit closed-form one-step solver `(qNext, lam₁)` for the Foucault Contact integrator. -/
noncomputable def foucaultContactStep (m g l α Ω β h : ℝ) (qPrev qCurr : Fin 2 → ℝ) :
    (Fin 2 → ℝ) × ℝ :=
  let c := 1 / h ^ 2; let rSq := qCurr 0 ^ 2 + qCurr 1 ^ 2
  let rx := (2 * qCurr 0 - qPrev 0) / h ^ 2 - (g / l) * qCurr 0 -
      α * ((qCurr 0 - qPrev 0) / h - (h / 2) * (g / l) * qCurr 0)
  let ry := (2 * qCurr 1 - qPrev 1) / h ^ 2 - (g / l) * qCurr 1 -
      α * ((qCurr 1 - qPrev 1) / h - (h / 2) * (g / l) * qCurr 1)
  let lam₁ := m * (-qCurr 1 * rx + qCurr 0 * ry + c * h * Ω * Real.sin β * rSq) / rSq
  (![(rx + lam₁ * (qCurr 1 / m)) / c, (ry - lam₁ * (qCurr 0 / m)) / c], lam₁)
private lemma isFoucaultContactStepEqs_iff_linear {m g l α Ω β h : ℝ}
    (qPrev qCurr : Fin 2 → ℝ) (p : (Fin 2 → ℝ) × ℝ) :
    IsFoucaultContactStepEqs m g l α Ω β h qPrev qCurr p.1 p.2 ↔
      IsFoucaultLinearStep m Ω β h (1 / h ^ 2)
        ((2 * qCurr 0 - qPrev 0) / h ^ 2 - (g / l) * qCurr 0 -
          α * ((qCurr 0 - qPrev 0) / h - (h / 2) * (g / l) * qCurr 0))
        ((2 * qCurr 1 - qPrev 1) / h ^ 2 - (g / l) * qCurr 1 -
          α * ((qCurr 1 - qPrev 1) / h - (h / 2) * (g / l) * qCurr 1)) qCurr p := by
  dsimp only [IsFoucaultContactStepEqs, IsFoucaultLinearStep]
  exact and_congr (eq_iff_eq_cancel_right.mpr (by ring))
    (and_congr (eq_iff_eq_cancel_right.mpr (by ring)) Iff.rfl)
/-- Correctness of the explicit Foucault Contact one-step solver `foucaultContactStep`. -/
theorem isFoucaultContactStepEqs_foucaultContactStep {m g l α Ω β h : ℝ}
    {qPrev qCurr : Fin 2 → ℝ} (hq : qCurr 0 ^ 2 + qCurr 1 ^ 2 ≠ 0) (hm : m ≠ 0) (hh : h ≠ 0) :
    IsFoucaultContactStepEqs m g l α Ω β h qPrev qCurr (foucaultContactStep m g l α Ω β h qPrev
      qCurr).1 (foucaultContactStep m g l α Ω β h qPrev qCurr).2 :=
  (isFoucaultContactStepEqs_iff_linear qPrev qCurr _).mpr
    (foucaultLinearStepSol_spec hq hm hh (one_div_ne_zero (pow_ne_zero 2 hh)))
/-- Unique one-step solvability of the Foucault Contact integrator (`qCurr ≠ 0`, `m, h ≠ 0`). -/
theorem existsUnique_foucaultContactStep {m g l α Ω β h : ℝ} {qPrev qCurr : Fin 2 → ℝ}
    (hq : qCurr 0 ^ 2 + qCurr 1 ^ 2 ≠ 0) (hm : m ≠ 0) (hh : h ≠ 0) :
    ∃! p : (Fin 2 → ℝ) × ℝ, IsFoucaultContactStepEqs m g l α Ω β h qPrev qCurr p.1 p.2 := by
  simp_rw [isFoucaultContactStepEqs_iff_linear]
  exact existsUnique_foucaultLinearStep hq hm hh (one_div_ne_zero (pow_ne_zero 2 hh))
end DiscreteContactIntegrator
/-! ### 5. 1851 Paris Observatory Benchmark (Section 4.3, Experiment 2) -/
section ParisObservatoryBenchmark
/-- Pendulum mass `28` kg in the 1851 Paris Observatory Foucault experiment. -/
def parisMass : ℝ := 28
/-- Pendulum wire length `67` m in the 1851 Paris Observatory Foucault experiment. -/
def parisLength : ℝ := 67
/-- Gravitational acceleration `981 / 100` m/s² for the Paris Observatory benchmark. -/
noncomputable def parisGravity : ℝ := 981 / 100
/-- Latitude `49 * π / 180` rad (`49°`) of the Observatory of Paris. -/
noncomputable def parisLatitude : ℝ := 49 * Real.pi / 180
/-- Air-friction Rayleigh dissipation parameter `α = 1 / 10000` (`10⁻⁴`). -/
noncomputable def parisDissipationExp2 : ℝ := 1 / 10000
/-- Earth rotation rate `2π / 86400` rad/s for the Paris Observatory benchmark. -/
noncomputable def parisEarthOmega : ℝ := 2 * Real.pi / 86400
/-- Time-step `h = 1 / 10` s (`0.1` s) for the discrete Paris Observatory benchmark. -/
noncomputable def parisTimeStep : ℝ := 1 / 10
/-- Initial displacement `q(0) = ![0, 67 / 100]` (`(0, l / 100)` m). -/
noncomputable def parisInitialConfig : Fin 2 → ℝ := ![0, 67 / 100]
/-- First-step configuration `q(h)` satisfying the initial discrete Foucault constraint. -/
noncomputable def parisFirstStep : Fin 2 → ℝ :=
  ![parisTimeStep * parisEarthOmega * Real.sin parisLatitude * (67 / 100), 67 / 100]
/-- Concrete 3-node (`N = 2`) discrete Contact trajectory for the Paris Observatory benchmark. -/
noncomputable def parisTrajectory : Fin 3 → Fin 2 → ℝ :=
  ![parisInitialConfig, parisFirstStep,
    (foucaultContactStep parisMass parisGravity parisLength parisDissipationExp2
      parisEarthOmega parisLatitude parisTimeStep parisInitialConfig parisFirstStep).1]
/-- Discrete Herglotz action sequence `z : Fin 3 → ℝ` initialized at `z₀ = 0`. -/
noncomputable def parisAction : Fin 3 → ℝ :=
  let Ld := foucaultContactLd parisMass parisGravity parisLength parisDissipationExp2 parisTimeStep
  let z₁ := parisTimeStep * Ld (parisTrajectory 0) (parisTrajectory 1) 0 0
  ![0, z₁, z₁ + parisTimeStep * Ld (parisTrajectory 1) (parisTrajectory 2) z₁ 0]
/-- Non-degenerate 3-node 1851 Paris Observatory Foucault pendulum benchmark satisfying
`IsDiscreteHerglotzAction`, `IsFoucaultContactIntegratorEqs`, `IsConstrainedDiscreteHerglotzEL`,
and terminal Herglotz stationarity with `q₀ = ![0, 67 / 100]` and `0 < q₁ 0`. -/
theorem parisObservatoryBenchmark_contactIntegrator :
    let Ld := foucaultContactLd parisMass parisGravity parisLength parisDissipationExp2
      parisTimeStep;
    parisTrajectory 0 = ![0, 67 / 100] ∧ parisTrajectory 0 = ![0, parisLength / 100] ∧
      0 < parisTrajectory 1 0 ∧ 0 < parisTrajectory 1 0 ^ 2 + parisTrajectory 1 1 ^ 2 ∧
      IsDiscreteHerglotzAction Ld parisTimeStep parisTrajectory parisAction ∧
      IsFoucaultContactIntegratorEqs parisMass parisGravity parisLength parisDissipationExp2
        parisEarthOmega parisLatitude parisTimeStep parisTrajectory ∧
      IsConstrainedDiscreteHerglotzEL Ld parisTimeStep foucaultConstraintMatrix
        (foucaultConstraintDrift parisEarthOmega parisLatitude)
        (leftPointDiscretization parisTimeStep) parisTrajectory parisAction ∧
      ((∀ j : Fin 2, discreteConstraintMap foucaultConstraintMatrix
          (foucaultConstraintDrift parisEarthOmega parisLatitude)
          (leftPointDiscretization parisTimeStep)
          (parisTrajectory j.castSucc) (parisTrajectory j.succ) = 0) ∧
        ∀ (δq : Fin 3 → Fin 2 → ℝ),
          IsAdmissibleVariation foucaultConstraintMatrix parisTrajectory δq →
          ∀ (zFam : ℝ → Fin 3 → ℝ), zFam 0 = parisAction → (∀ ε, zFam ε 0 = parisAction 0) →
            (∀ᶠ ε in 𝓝 0, IsDiscreteHerglotzAction Ld parisTimeStep
              (fun i ↦ parisTrajectory i + ε • δq i) (zFam ε)) →
            (∀ i, DifferentiableAt ℝ (fun ε ↦ zFam ε i) 0) →
            HasDerivAt (fun ε ↦ zFam ε (Fin.last 2)) 0 0) := by
  dsimp only; have hm : parisMass ≠ 0 := by norm_num [parisMass]
  have hh : parisTimeStep ≠ 0 := by norm_num [parisTimeStep]
  have hpi := Real.pi_pos; have hsin : 0 < Real.sin parisLatitude := Real.sin_pos_of_pos_of_lt_pi
    (by simp only [parisLatitude]; positivity) (by simp only [parisLatitude]; linarith)
  have hq0 : parisTrajectory 0 = parisInitialConfig := by simp [parisTrajectory]
  have hq1 : parisTrajectory 1 = parisFirstStep := by simp [parisTrajectory]
  have hq2 : parisTrajectory 2 = (foucaultContactStep parisMass parisGravity parisLength
    parisDissipationExp2 parisEarthOmega parisLatitude parisTimeStep parisInitialConfig
    parisFirstStep).1 := by simp [parisTrajectory]
  have hq1_x : 0 < parisFirstStep 0 := by
    simp only [parisFirstStep, parisTimeStep, parisEarthOmega, Matrix.cons_val_zero]; positivity
  have hq1_r : 0 < parisFirstStep 0 ^ 2 + parisFirstStep 1 ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hq1_x) (sq_nonneg _)
  have hact : IsDiscreteHerglotzAction (foucaultContactLd parisMass parisGravity parisLength
      parisDissipationExp2 parisTimeStep) parisTimeStep parisTrajectory parisAction :=
    isDiscreteHerglotzAction_iff.mpr (fin_two_forall_iff.mpr
      ⟨by simp [parisAction, foucaultContactLd_def], by simp [parisAction, foucaultContactLd_def]⟩)
  have hstep := isFoucaultContactStepEqs_foucaultContactStep (qPrev := parisInitialConfig)
    (qCurr := parisFirstStep) (m := parisMass) (g := parisGravity) (l := parisLength)
    (α := parisDissipationExp2) (Ω := parisEarthOmega) (β := parisLatitude) (h := parisTimeStep)
    (ne_of_gt hq1_r) hm hh
  have heqs : IsFoucaultContactIntegratorEqs parisMass parisGravity parisLength
      parisDissipationExp2 parisEarthOmega parisLatitude parisTimeStep parisTrajectory := by
    refine ⟨fin_two_forall_iff.mpr ⟨?_, ?_⟩, fun j hj ↦ ?_⟩
    · rw [show (0 : Fin 2).castSucc = 0 from rfl, show (0 : Fin 2).succ = 1 from rfl, hq0, hq1]
      simp only [parisInitialConfig, parisFirstStep, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hh]; ring
    · rw [show (1 : Fin 2).castSucc = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl, hq1, hq2]
      exact hstep.2.2
    · obtain rfl : j = 0 := Fin.ext (by omega); rw [show (0 : Fin 2).castSucc = 0 from rfl,
        show (0 : Fin 2).succ = 1 from rfl, show (⟨(0 : Fin 2).1 + 2, by omega⟩ : Fin 3) = 2 from
        rfl, hq0, hq1, hq2]; exact ⟨_, hstep.1, hstep.2.1⟩
  exact ⟨hq0, by simp [hq0, parisInitialConfig, parisLength], hq1 ▸ hq1_x, hq1 ▸ hq1_r, hact, heqs,
    (isConstrainedDiscreteHerglotzEL_foucault_iff hm hh parisTrajectory parisAction).mpr heqs,
    (isConstrainedDiscreteHerglotzStationary_foucault_iff hm hh
      (by norm_num [parisTimeStep, parisDissipationExp2]) hact).mpr heqs⟩
end ParisObservatoryBenchmark
end Papers.arxiv_2210_07388
