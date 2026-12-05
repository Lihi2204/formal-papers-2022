module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guang Lin, Christian Moya, and Zecheng Zhang, "Learning the Dynamical Response of Nonlinear
Non-Autonomous Dynamical Systems with Deep Operator Learning Neural Networks" (arXiv title:
"On Learning the Dynamical Response of Nonlinear Control Systems with Deep Operator Networks"),
arXiv:2206.06536, https://arxiv.org/abs/2206.06536. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Concrete Nonlinear Control Benchmark Systems and Trajectory Error Metrics

Formalization of the concrete nonlinear dynamical systems and trajectory-evaluation metrics used
in the numerical benchmarks of arXiv:2206.06536 on canonical `EuclideanSpace ℝ (Fin d)` state
spaces, together with their smoothness (`ContDiff ℝ ⊤`), explicit local or global Lipschitz
bounds, equilibrium and energy-dissipation properties, and componentwise relative $\ell^2$
trajectory error bounds.

## Main declarations

* **Lorenz 63 autonomous system**: `Papers.arxiv_2206_06536.lorenzField`,
  `Papers.arxiv_2206_06536.lorenzClassicField`,
  `Papers.arxiv_2206_06536.lorenzLipschitzConst`,
  `Papers.arxiv_2206_06536.contDiff_lorenzField`, `Papers.arxiv_2206_06536.lorenzField_zero`,
  `Papers.arxiv_2206_06536.norm_lorenzField_sub_le_on_ball`,
  `Papers.arxiv_2206_06536.not_globally_lipschitz_lorenzField`.
* **Lotka-Volterra predator-prey control system**: `Papers.arxiv_2206_06536.predatorPreyField`,
  `Papers.arxiv_2206_06536.predatorPreyInput`,
  `Papers.arxiv_2206_06536.predatorPreyLipschitzConst`,
  `Papers.arxiv_2206_06536.contDiff_predatorPreyField`,
  `Papers.arxiv_2206_06536.predatorPreyField_lipschitz_input`,
  `Papers.arxiv_2206_06536.norm_predatorPreyField_sub_le_on_box`,
  `Papers.arxiv_2206_06536.norm_predatorPreyField_sub_le_on_ball`,
  `Papers.arxiv_2206_06536.norm_predatorPreyField_sub_le_on_paper_domain`,
  `Papers.arxiv_2206_06536.predatorPreyField_zero`,
  `Papers.arxiv_2206_06536.predatorPreyField_coexistence`,
  `Papers.arxiv_2206_06536.contDiff_predatorPreyInput`,
  `Papers.arxiv_2206_06536.predatorPreyInput_bounds`,
  `Papers.arxiv_2206_06536.predatorPreyInput_mem_paper_domain`.
* **Pendulum swing-up control system**: `Papers.arxiv_2206_06536.pendulumInertia`,
  `Papers.arxiv_2206_06536.pendulumField`,
  `Papers.arxiv_2206_06536.pendulumStateLipschitzConst`,
  `Papers.arxiv_2206_06536.pendulumInputLipschitzConst`,
  `Papers.arxiv_2206_06536.pendulumDampedField`, `Papers.arxiv_2206_06536.pendulumEnergy`,
  `Papers.arxiv_2206_06536.pendulumOscInput`, `Papers.arxiv_2206_06536.pendulumInertia_rod`,
  `Papers.arxiv_2206_06536.pendulumInertia_paper`,
  `Papers.arxiv_2206_06536.contDiff_pendulumField`,
  `Papers.arxiv_2206_06536.norm_pendulumField_sub_state_le`,
  `Papers.arxiv_2206_06536.norm_pendulumField_sub_input_eq`,
  `Papers.arxiv_2206_06536.norm_pendulumField_sub_input_le`,
  `Papers.arxiv_2206_06536.norm_pendulumField_sub_le`,
  `Papers.arxiv_2206_06536.pendulumField_zero`,
  `Papers.arxiv_2206_06536.pendulumDampedField_zero`,
  `Papers.arxiv_2206_06536.hasDerivAt_pendulumEnergy_damped`,
  `Papers.arxiv_2206_06536.pendulumEnergy_antitone_damped`,
  `Papers.arxiv_2206_06536.contDiff_pendulumOscInput`,
  `Papers.arxiv_2206_06536.abs_pendulumOscInput_le`,
  `Papers.arxiv_2206_06536.pendulumOscInput_mem_paper_domain`.
* **Cart-pole control system**: `Papers.arxiv_2206_06536.cartPoleDenom`,
  `Papers.arxiv_2206_06536.cartPoleThetaDDot`, `Papers.arxiv_2206_06536.cartPolePosDDot`,
  `Papers.arxiv_2206_06536.cartPoleField`, `Papers.arxiv_2206_06536.cartPoleInput`,
  `Papers.arxiv_2206_06536.cartPoleDenom_gt`, `Papers.arxiv_2206_06536.cartPoleDenom_pos`,
  `Papers.arxiv_2206_06536.cartPoleDenom_paper_ge`,
  `Papers.arxiv_2206_06536.contDiff_cartPoleField`,
  `Papers.arxiv_2206_06536.cartPoleField_zero`,
  `Papers.arxiv_2206_06536.cartPoleInput_mem_paper_domain`.
* **Componentwise relative $\ell^2$ trajectory error**:
  `Papers.arxiv_2206_06536.trajectoryCoordRelL2Error`,
  `Papers.arxiv_2206_06536.trajectoryCoordRelL2Error_nonneg`,
  `Papers.arxiv_2206_06536.trajectoryCoordRelL2Error_self`,
  `Papers.arxiv_2206_06536.trajectoryCoordRelL2Error_eq_zero_iff`,
  `Papers.arxiv_2206_06536.trajectoryCoordRelL2Error_le_of_uniform_bound`,
  `Papers.arxiv_2206_06536.trajectoryCoordRelL2Error_le_sup_pointwise_error`.

## Source correspondence

`main.tex` (`arXiv:2206.06536`, ):
* , : `lorenzField`, `lorenzClassicField`,
  `contDiff_lorenzField`, `lorenzField_zero`, `norm_lorenzField_sub_le_on_ball`,
  `not_globally_lipschitz_lorenzField`.
* , : `predatorPreyField`,
  `predatorPreyInput`, `contDiff_predatorPreyField`, `predatorPreyField_lipschitz_input`,
  `norm_predatorPreyField_sub_le_on_ball`, `norm_predatorPreyField_sub_le_on_paper_domain`,
  `predatorPreyField_zero`, `predatorPreyField_coexistence`, `predatorPreyInput_bounds`.
* , : `pendulumInertia`, `pendulumField`,
  `pendulumDampedField`, `pendulumEnergy`, `pendulumOscInput`, `contDiff_pendulumField`,
  `norm_pendulumField_sub_state_le`, `norm_pendulumField_sub_input_le`,
  `hasDerivAt_pendulumEnergy_damped`, `pendulumEnergy_antitone_damped`,
  `pendulumOscInput_mem_paper_domain`.
* , : `cartPoleDenom`, `cartPoleThetaDDot`,
  `cartPolePosDDot`, `cartPoleField`, `cartPoleInput`, `cartPoleDenom_gt`,
  `cartPoleDenom_paper_ge`, `contDiff_cartPoleField`, `cartPoleField_zero`.
* , ,
  , :
  `trajectoryCoordRelL2Error`, `trajectoryCoordRelL2Error_nonneg`,
  `trajectoryCoordRelL2Error_self`, `trajectoryCoordRelL2Error_le_of_uniform_bound`,
  `trajectoryCoordRelL2Error_le_sup_pointwise_error`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_06536

section Helpers

private lemma abs_ofLp_le_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x.ofLp i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private lemma norm_le_sum_abs_fin2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ≤ |v.ofLp 0| + |v.ofLp 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_left (by positivity) |>.mpr ?_
  have h0 : 0 ≤ |v.ofLp 0| := abs_nonneg _
  have h1 : 0 ≤ |v.ofLp 1| := abs_nonneg _
  simp only [Real.norm_eq_abs]
  nlinarith

private lemma norm_le_sum_abs_fin3 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ≤ |v.ofLp 0| + |v.ofLp 1| + |v.ofLp 2| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  refine Real.sqrt_le_left (by positivity) |>.mpr ?_
  have h0 : 0 ≤ |v.ofLp 0| := abs_nonneg _
  have h1 : 0 ≤ |v.ofLp 1| := abs_nonneg _
  have h2 : 0 ≤ |v.ofLp 2| := abs_nonneg _
  simp only [Real.norm_eq_abs]
  nlinarith

private lemma contDiff_ofLp_coord {d : ℕ} (i : Fin d) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma contDiff_toLp_of_coords {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {d : ℕ} {f : α → Fin d → ℝ} (hf : ∀ i, ContDiff ℝ ⊤ (fun a ↦ f a i)) :
    ContDiff ℝ ⊤ (fun a ↦ (WithLp.toLp 2 (f a) : EuclideanSpace ℝ (Fin d))) := by
  have hpi : ContDiff ℝ ⊤ f := contDiff_pi.mpr hf
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp hpi

end Helpers

/-! ### Section 1: Autonomous Lorenz 63 System -/

section Lorenz63

/-- Vector field of the autonomous Lorenz 63 system
`(\dot{x}, \dot{y}, \dot{z}) = (\sigma(y - x), x(\rho - z) - y, xy - \beta z)` on
`EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def lorenzField (σ ρ β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![σ * (x.ofLp 1 - x.ofLp 0),
    x.ofLp 0 * (ρ - x.ofLp 2) - x.ofLp 1,
    x.ofLp 0 * x.ofLp 1 - β * x.ofLp 2]

/-- Classic chaotic parameter specialization `(\sigma, \rho, \beta) = (10, 28, 8/3)` of the
Lorenz 63 vector field. -/
@[expose] noncomputable def lorenzClassicField :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  lorenzField 10 28 (8 / 3)

/-- Explicit Lipschitz constant `2|\sigma| + |\rho| + |\beta| + 1 + 4R` for `lorenzField σ ρ β`
on the closed Euclidean ball of radius `R ≥ 0` centered at the origin. -/
@[expose] def lorenzLipschitzConst (σ ρ β R : ℝ) : ℝ :=
  2 * |σ| + |ρ| + |β| + 1 + 4 * R

@[simp, grind =]
theorem lorenzField_apply_zero (σ ρ β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (lorenzField σ ρ β x).ofLp 0 = σ * (x.ofLp 1 - x.ofLp 0) := rfl

@[simp, grind =]
theorem lorenzField_apply_one (σ ρ β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (lorenzField σ ρ β x).ofLp 1 = x.ofLp 0 * (ρ - x.ofLp 2) - x.ofLp 1 := rfl

@[simp, grind =]
theorem lorenzField_apply_two (σ ρ β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (lorenzField σ ρ β x).ofLp 2 = x.ofLp 0 * x.ofLp 1 - β * x.ofLp 2 := rfl

/-- The Lorenz 63 vector field is $C^\infty$ smooth on all of `EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_lorenzField (σ ρ β : ℝ) : ContDiff ℝ ⊤ (lorenzField σ ρ β) := by
  refine contDiff_toLp_of_coords fun i ↦ ?_
  have h0 := contDiff_ofLp_coord (d := 3) 0
  have h1 := contDiff_ofLp_coord (d := 3) 1
  have h2 := contDiff_ofLp_coord (d := 3) 2
  fin_cases i
  · exact contDiff_const.mul (h1.sub h0)
  · exact (h0.mul (contDiff_const.sub h2)).sub h1
  · exact (h0.mul h1).sub (contDiff_const.mul h2)

/-- The origin is an equilibrium point of the Lorenz 63 system for all parameters `σ, ρ, β`. -/
theorem lorenzField_zero (σ ρ β : ℝ) : lorenzField σ ρ β 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- Nonnegativity of `lorenzLipschitzConst σ ρ β R` whenever `0 ≤ R`. -/
theorem lorenzLipschitzConst_nonneg (σ ρ β : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ lorenzLipschitzConst σ ρ β R := by
  unfold lorenzLipschitzConst
  positivity

/-- Explicit Lipschitz bound for the Lorenz 63 vector field on `Metric.closedBall 0 R`. -/
theorem norm_lorenzField_sub_le_on_ball (σ ρ β : ℝ) {R : ℝ} (hR : 0 ≤ R)
    {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) :
    ‖lorenzField σ ρ β x - lorenzField σ ρ β y‖ ≤
      lorenzLipschitzConst σ ρ β R * ‖x - y‖ := by
  have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hx1 : |x.ofLp 1| ≤ R := (abs_ofLp_le_norm x 1).trans hxR
  have hx2 : |x.ofLp 2| ≤ R := (abs_ofLp_le_norm x 2).trans hxR
  have hy0 : |y.ofLp 0| ≤ R := (abs_ofLp_le_norm y 0).trans hyR
  have hd0 : |x.ofLp 0 - y.ofLp 0| ≤ ‖x - y‖ := abs_ofLp_le_norm (x - y) 0
  have hd1 : |x.ofLp 1 - y.ofLp 1| ≤ ‖x - y‖ := abs_ofLp_le_norm (x - y) 1
  have hd2 : |x.ofLp 2 - y.ofLp 2| ≤ ‖x - y‖ := abs_ofLp_le_norm (x - y) 2
  have hc0 : |(lorenzField σ ρ β x - lorenzField σ ρ β y).ofLp 0| ≤ 2 * |σ| * ‖x - y‖ := by
    have heq : (lorenzField σ ρ β x - lorenzField σ ρ β y).ofLp 0 =
        σ * ((x.ofLp 1 - y.ofLp 1) - (x.ofLp 0 - y.ofLp 0)) := by
      simp only [PiLp.sub_apply, lorenzField_apply_zero]; ring
    rw [heq, abs_mul]
    calc |σ| * |(x.ofLp 1 - y.ofLp 1) - (x.ofLp 0 - y.ofLp 0)|
        ≤ |σ| * (|x.ofLp 1 - y.ofLp 1| + |x.ofLp 0 - y.ofLp 0|) := by
          gcongr; exact abs_sub _ _
      _ ≤ |σ| * (‖x - y‖ + ‖x - y‖) := by gcongr
      _ = 2 * |σ| * ‖x - y‖ := by ring
  have hc1 : |(lorenzField σ ρ β x - lorenzField σ ρ β y).ofLp 1| ≤
      (|ρ| + 1 + 2 * R) * ‖x - y‖ := by
    have heq : (lorenzField σ ρ β x - lorenzField σ ρ β y).ofLp 1 =
        ρ * (x.ofLp 0 - y.ofLp 0) - (x.ofLp 1 - y.ofLp 1) -
          (x.ofLp 0 - y.ofLp 0) * x.ofLp 2 - y.ofLp 0 * (x.ofLp 2 - y.ofLp 2) := by
      simp only [PiLp.sub_apply, lorenzField_apply_one]; ring
    rw [heq]
    have h1 := abs_sub (ρ * (x.ofLp 0 - y.ofLp 0) - (x.ofLp 1 - y.ofLp 1) -
        (x.ofLp 0 - y.ofLp 0) * x.ofLp 2) (y.ofLp 0 * (x.ofLp 2 - y.ofLp 2))
    have h2 := abs_sub (ρ * (x.ofLp 0 - y.ofLp 0) - (x.ofLp 1 - y.ofLp 1))
        ((x.ofLp 0 - y.ofLp 0) * x.ofLp 2)
    have h3 := abs_sub (ρ * (x.ofLp 0 - y.ofLp 0)) (x.ofLp 1 - y.ofLp 1)
    have hmul1 : |ρ * (x.ofLp 0 - y.ofLp 0)| ≤ |ρ| * ‖x - y‖ := by
      rw [abs_mul]; gcongr
    have hmul2 : |(x.ofLp 0 - y.ofLp 0) * x.ofLp 2| ≤ ‖x - y‖ * R := by
      rw [abs_mul]; gcongr
    have hmul3 : |y.ofLp 0 * (x.ofLp 2 - y.ofLp 2)| ≤ R * ‖x - y‖ := by
      rw [abs_mul]; gcongr
    linarith
  have hc2 : |(lorenzField σ ρ β x - lorenzField σ ρ β y).ofLp 2| ≤
      (|β| + 2 * R) * ‖x - y‖ := by
    have heq : (lorenzField σ ρ β x - lorenzField σ ρ β y).ofLp 2 =
        (x.ofLp 0 - y.ofLp 0) * x.ofLp 1 + y.ofLp 0 * (x.ofLp 1 - y.ofLp 1) -
          β * (x.ofLp 2 - y.ofLp 2) := by
      simp only [PiLp.sub_apply, lorenzField_apply_two]; ring
    rw [heq]
    have h1 := abs_sub ((x.ofLp 0 - y.ofLp 0) * x.ofLp 1 + y.ofLp 0 * (x.ofLp 1 - y.ofLp 1))
        (β * (x.ofLp 2 - y.ofLp 2))
    have h2 := abs_add_le ((x.ofLp 0 - y.ofLp 0) * x.ofLp 1) (y.ofLp 0 * (x.ofLp 1 - y.ofLp 1))
    have hmul1 : |(x.ofLp 0 - y.ofLp 0) * x.ofLp 1| ≤ ‖x - y‖ * R := by
      rw [abs_mul]; gcongr
    have hmul2 : |y.ofLp 0 * (x.ofLp 1 - y.ofLp 1)| ≤ R * ‖x - y‖ := by
      rw [abs_mul]; gcongr
    have hmul3 : |β * (x.ofLp 2 - y.ofLp 2)| ≤ |β| * ‖x - y‖ := by
      rw [abs_mul]; gcongr
    linarith
  have hsum := norm_le_sum_abs_fin3 (lorenzField σ ρ β x - lorenzField σ ρ β y)
  unfold lorenzLipschitzConst
  linarith

/-- Sharpness of the local Lipschitz property: because of the quadratic coupling terms `x y` and
`x z`, `lorenzField σ ρ β` is never globally Lipschitz on all of `EuclideanSpace ℝ (Fin 3)`. -/
theorem not_globally_lipschitz_lorenzField (σ ρ β : ℝ) :
    ¬ ∃ L : ℝ, ∀ x y : EuclideanSpace ℝ (Fin 3),
      ‖lorenzField σ ρ β x - lorenzField σ ρ β y‖ ≤ L * ‖x - y‖ := by
  rintro ⟨L, hL⟩
  let M : ℝ := max L 0 + 1
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![M, 1, 0]
  let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![M, 0, 0]
  have hxy : ‖x - y‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [x, y]
  have h2 : |(lorenzField σ ρ β x - lorenzField σ ρ β y).ofLp 2| = M := by
    have hM0 : 0 ≤ M := by
      dsimp only [M]
      linarith [le_max_right L 0]
    have hdiff : (lorenzField σ ρ β x - lorenzField σ ρ β y).ofLp 2 = M := by
      simp [x, y]
    rw [hdiff, abs_of_nonneg hM0]
  have hle : M ≤ L := by
    calc M = |(lorenzField σ ρ β x - lorenzField σ ρ β y).ofLp 2| := h2.symm
      _ ≤ ‖lorenzField σ ρ β x - lorenzField σ ρ β y‖ :=
          abs_ofLp_le_norm (lorenzField σ ρ β x - lorenzField σ ρ β y) 2
      _ ≤ L * ‖x - y‖ := hL x y
      _ = L := by rw [hxy, mul_one]
  dsimp only [M] at hle
  linarith [le_max_left L 0]

end Lorenz63

/-! ### Section 2: Lotka-Volterra Predator-Prey Control System -/

section PredatorPrey

/-- Vector field of the Lotka-Volterra predator-prey control system
`(\dot{x}_1, \dot{x}_2) = (x_1 - x_1 x_2 + u, -x_2 + x_1 x_2)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def predatorPreyField (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x.ofLp 0 - x.ofLp 0 * x.ofLp 1 + u,
    -x.ofLp 1 + x.ofLp 0 * x.ofLp 1]

/-- Benchmark oscillatory control signal `u(t) = \sin(t/3) + \cos(t) + 2` for the predator-prey
experiment. -/
@[expose] noncomputable def predatorPreyInput (t : ℝ) : ℝ :=
  Real.sin (t / 3) + Real.cos t + 2

lemma predatorPreyInput_def (t : ℝ) :
    predatorPreyInput t = Real.sin (t / 3) + Real.cos t + 2 := rfl

/-- Explicit state Lipschitz constant `2 + 4R` for `predatorPreyField` on any box `[-R, R]^2`
(and hence on `Metric.closedBall 0 R`) with `R ≥ 0`. -/
@[expose] def predatorPreyLipschitzConst (R : ℝ) : ℝ :=
  2 + 4 * R

lemma predatorPreyLipschitzConst_def (R : ℝ) :
    predatorPreyLipschitzConst R = 2 + 4 * R := rfl

@[simp, grind =]
theorem predatorPreyField_apply_zero (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    (predatorPreyField x u).ofLp 0 = x.ofLp 0 - x.ofLp 0 * x.ofLp 1 + u := rfl

@[simp, grind =]
theorem predatorPreyField_apply_one (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    (predatorPreyField x u).ofLp 1 = -x.ofLp 1 + x.ofLp 0 * x.ofLp 1 := rfl

/-- The predator-prey control vector field is jointly $C^\infty$ smooth in `(x, u)`. -/
theorem contDiff_predatorPreyField :
    ContDiff ℝ ⊤ (Function.uncurry predatorPreyField) := by
  refine contDiff_toLp_of_coords fun i ↦ ?_
  have hx0 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1.ofLp 0) :=
    (contDiff_ofLp_coord (d := 2) 0).comp contDiff_fst
  have hx1 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1.ofLp 1) :=
    (contDiff_ofLp_coord (d := 2) 1).comp contDiff_fst
  have hu : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.2) := contDiff_snd
  fin_cases i
  · exact (hx0.sub (hx0.mul hx1)).add hu
  · exact hx1.neg.add (hx0.mul hx1)

/-- Exact $1$-Lipschitz dependence of `predatorPreyField` on the scalar control input `u`. -/
theorem predatorPreyField_lipschitz_input (x : EuclideanSpace ℝ (Fin 2)) (u₁ u₂ : ℝ) :
    ‖predatorPreyField x u₁ - predatorPreyField x u₂‖ = |u₁ - u₂| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 : (predatorPreyField x u₁ - predatorPreyField x u₂).ofLp 0 = u₁ - u₂ := by
    simp only [PiLp.sub_apply, predatorPreyField_apply_zero]; ring
  have h1 : (predatorPreyField x u₁ - predatorPreyField x u₂).ofLp 1 = 0 := by
    simp only [PiLp.sub_apply, predatorPreyField_apply_one]; ring
  simp [h0, h1, Real.sqrt_sq_eq_abs]

/-- Explicit state Lipschitz bound for `predatorPreyField` on any coordinate box `[-R, R]^2`. -/
theorem norm_predatorPreyField_sub_le_on_box {R : ℝ} (hR : 0 ≤ R)
    {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ i, |x.ofLp i| ≤ R) (hy : ∀ i, |y.ofLp i| ≤ R) (u : ℝ) :
    ‖predatorPreyField x u - predatorPreyField y u‖ ≤
      predatorPreyLipschitzConst R * ‖x - y‖ := by
  have hx1 : |x.ofLp 1| ≤ R := hx 1
  have hy0 : |y.ofLp 0| ≤ R := hy 0
  have hd0 : |x.ofLp 0 - y.ofLp 0| ≤ ‖x - y‖ := abs_ofLp_le_norm (x - y) 0
  have hd1 : |x.ofLp 1 - y.ofLp 1| ≤ ‖x - y‖ := abs_ofLp_le_norm (x - y) 1
  have hprod : |x.ofLp 0 * x.ofLp 1 - y.ofLp 0 * y.ofLp 1| ≤ 2 * R * ‖x - y‖ := by
    have heq : x.ofLp 0 * x.ofLp 1 - y.ofLp 0 * y.ofLp 1 =
        (x.ofLp 0 - y.ofLp 0) * x.ofLp 1 + y.ofLp 0 * (x.ofLp 1 - y.ofLp 1) := by ring
    rw [heq]
    have h1 := abs_add_le ((x.ofLp 0 - y.ofLp 0) * x.ofLp 1) (y.ofLp 0 * (x.ofLp 1 - y.ofLp 1))
    have hmul1 : |(x.ofLp 0 - y.ofLp 0) * x.ofLp 1| ≤ ‖x - y‖ * R := by
      rw [abs_mul]; gcongr
    have hmul2 : |y.ofLp 0 * (x.ofLp 1 - y.ofLp 1)| ≤ R * ‖x - y‖ := by
      rw [abs_mul]; gcongr
    linarith
  have hc0 : |(predatorPreyField x u - predatorPreyField y u).ofLp 0| ≤
      (1 + 2 * R) * ‖x - y‖ := by
    have heq : (predatorPreyField x u - predatorPreyField y u).ofLp 0 =
        (x.ofLp 0 - y.ofLp 0) - (x.ofLp 0 * x.ofLp 1 - y.ofLp 0 * y.ofLp 1) := by
      simp only [PiLp.sub_apply, predatorPreyField_apply_zero]; ring
    rw [heq]
    have htri := abs_sub (x.ofLp 0 - y.ofLp 0) (x.ofLp 0 * x.ofLp 1 - y.ofLp 0 * y.ofLp 1)
    linarith
  have hc1 : |(predatorPreyField x u - predatorPreyField y u).ofLp 1| ≤
      (1 + 2 * R) * ‖x - y‖ := by
    have heq : (predatorPreyField x u - predatorPreyField y u).ofLp 1 =
        -(x.ofLp 1 - y.ofLp 1) + (x.ofLp 0 * x.ofLp 1 - y.ofLp 0 * y.ofLp 1) := by
      simp only [PiLp.sub_apply, predatorPreyField_apply_one]; ring
    rw [heq]
    have htri := abs_add_le (-(x.ofLp 1 - y.ofLp 1)) (x.ofLp 0 * x.ofLp 1 - y.ofLp 0 * y.ofLp 1)
    rw [abs_neg] at htri
    linarith
  have hsum := norm_le_sum_abs_fin2 (predatorPreyField x u - predatorPreyField y u)
  rw [predatorPreyLipschitzConst_def]
  linarith

/-- Explicit state Lipschitz bound for `predatorPreyField` on `Metric.closedBall 0 R`. -/
theorem norm_predatorPreyField_sub_le_on_ball {R : ℝ} (hR : 0 ≤ R)
    {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) (u : ℝ) :
    ‖predatorPreyField x u - predatorPreyField y u‖ ≤
      predatorPreyLipschitzConst R * ‖x - y‖ := by
  have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  exact norm_predatorPreyField_sub_le_on_box hR
    (fun i ↦ (abs_ofLp_le_norm x i).trans hxR)
    (fun i ↦ (abs_ofLp_le_norm y i).trans hyR) u

/-- Specialization of the state Lipschitz bound for `predatorPreyField` to the benchmark training
state domain `[0, 5]^2`, yielding the explicit constant `22`. -/
theorem norm_predatorPreyField_sub_le_on_paper_domain
    {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ i, x.ofLp i ∈ Set.Icc (0 : ℝ) 5)
    (hy : ∀ i, y.ofLp i ∈ Set.Icc (0 : ℝ) 5) (u : ℝ) :
    ‖predatorPreyField x u - predatorPreyField y u‖ ≤ 22 * ‖x - y‖ := by
  have hbox := norm_predatorPreyField_sub_le_on_box (R := 5) (by norm_num)
    (fun i ↦ abs_le.mpr ⟨by linarith [(hx i).1], (hx i).2⟩)
    (fun i ↦ abs_le.mpr ⟨by linarith [(hy i).1], (hy i).2⟩) u
  simpa [predatorPreyLipschitzConst, show (2 : ℝ) + 4 * 5 = 22 by norm_num] using hbox

/-- The origin `(0, 0)` is an equilibrium of the unforced predator-prey system (`u = 0`). -/
theorem predatorPreyField_zero : predatorPreyField 0 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- The coexistence state `(1, 1)` is an equilibrium of the unforced predator-prey system
(`u = 0`). -/
theorem predatorPreyField_coexistence :
    predatorPreyField (WithLp.toLp 2 ![1, 1]) 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- Smoothness (`ContDiff ℝ ⊤`) of the benchmark predator-prey control signal. -/
theorem contDiff_predatorPreyInput : ContDiff ℝ ⊤ predatorPreyInput := by
  rw [funext predatorPreyInput_def]
  exact ((Real.contDiff_sin.comp (contDiff_id.div_const 3)).add Real.contDiff_cos).add
    contDiff_const

/-- Continuity of the benchmark predator-prey control signal. -/
theorem continuous_predatorPreyInput : Continuous predatorPreyInput :=
  contDiff_predatorPreyInput.continuous

/-- Global range bounds `0 ≤ predatorPreyInput t ≤ 4` for all `t : ℝ`. -/
theorem predatorPreyInput_bounds (t : ℝ) :
    0 ≤ predatorPreyInput t ∧ predatorPreyInput t ≤ 4 := by
  rw [predatorPreyInput_def]
  have hs1 := Real.neg_one_le_sin (t / 3)
  have hs2 := Real.sin_le_one (t / 3)
  have hc1 := Real.neg_one_le_cos t
  have hc2 := Real.cos_le_one t
  constructor <;> linarith

/-- The benchmark predator-prey input signal stays inside the training input domain `[0, 5]` for
all `t : ℝ`. -/
theorem predatorPreyInput_mem_paper_domain (t : ℝ) :
    predatorPreyInput t ∈ Set.Icc (0 : ℝ) 5 := by
  have ⟨hlo, hhi⟩ := predatorPreyInput_bounds t
  exact ⟨hlo, by linarith⟩

end PredatorPrey

/-! ### Section 3: Pendulum Swing-Up Control System -/

section PendulumSwingUp

/-- Effective rotational inertia `J = (1/4) m l^2 + I` of the pendulum about its pivot. -/
@[expose] noncomputable def pendulumInertia (m l I : ℝ) : ℝ :=
  m * l ^ 2 / 4 + I

lemma pendulumInertia_def (m l I : ℝ) :
    pendulumInertia m l I = m * l ^ 2 / 4 + I := rfl

/-- First-order state-space vector field of the pendulum swing-up control system
`\dot{\theta} = \omega`,
`\dot{\omega} = (u - b\omega - \frac{1}{2} m l g \sin\theta) / (\frac{1}{4} m l^2 + I)` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def pendulumField (m l I g b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x.ofLp 1,
    (u - b * x.ofLp 1 - m * l * g * Real.sin (x.ofLp 0) / 2) / pendulumInertia m l I]

/-- Explicit global state Lipschitz constant `1 + (|b| + |m l g| / 2) / J` for `pendulumField`
when `J = pendulumInertia m l I > 0`. -/
@[expose] noncomputable def pendulumStateLipschitzConst (m l I g b : ℝ) : ℝ :=
  1 + (|b| + |m * l * g| / 2) / pendulumInertia m l I

lemma pendulumStateLipschitzConst_def (m l I g b : ℝ) :
    pendulumStateLipschitzConst m l I g b =
      1 + (|b| + |m * l * g| / 2) / pendulumInertia m l I := rfl

/-- Explicit global input Lipschitz constant `J⁻¹` for `pendulumField` when
`J = pendulumInertia m l I > 0`. -/
@[expose] noncomputable def pendulumInputLipschitzConst (m l I : ℝ) : ℝ :=
  (pendulumInertia m l I)⁻¹

lemma pendulumInputLipschitzConst_def (m l I : ℝ) :
    pendulumInputLipschitzConst m l I = (pendulumInertia m l I)⁻¹ := rfl

/-- Closed-loop linearly damped pendulum vector field obtained from velocity feedback
`u = -k \dot{\theta}` (in the benchmark, `k = 0.8`). -/
@[expose] noncomputable def pendulumDampedField (m l I g b k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  pendulumField m l I g b x (-k * x.ofLp 1)

lemma pendulumDampedField_def (m l I g b k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumDampedField m l I g b k x = pendulumField m l I g b x (-k * x.ofLp 1) := rfl

/-- Total mechanical energy
`E(\theta, \omega) = \frac{1}{2} J \omega^2 + \frac{1}{2} m l g (1 - \cos\theta)`
of the pendulum system. -/
@[expose] noncomputable def pendulumEnergy (m l I g : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  pendulumInertia m l I * (x.ofLp 1) ^ 2 / 2 + m * l * g * (1 - Real.cos (x.ofLp 0)) / 2

/-- Benchmark oscillatory control torque `u_2(t) = \sin(t/2)` for the pendulum swing-up task. -/
@[expose] noncomputable def pendulumOscInput (t : ℝ) : ℝ :=
  Real.sin (t / 2)

lemma pendulumOscInput_def (t : ℝ) : pendulumOscInput t = Real.sin (t / 2) := rfl

@[simp, grind =]
theorem pendulumField_apply_zero (m l I g b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    (pendulumField m l I g b x u).ofLp 0 = x.ofLp 1 := rfl

@[simp, grind =]
theorem pendulumField_apply_one (m l I g b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    (pendulumField m l I g b x u).ofLp 1 =
      (u - b * x.ofLp 1 - m * l * g * Real.sin (x.ofLp 0) / 2) / pendulumInertia m l I := rfl

/-- For a uniform rod with midpoint inertia `I = (1/12) m l^2`, the effective pivot inertia is
`J = (1/3) m l^2`. -/
theorem pendulumInertia_rod (m l : ℝ) :
    pendulumInertia m l (m * l ^ 2 / 12) = m * l ^ 2 / 3 := by
  rw [pendulumInertia_def]
  ring

/-- Benchmark pendulum inertia specialization `m = 1, l = 1, I = 1/12`, giving `J = 1/3`. -/
theorem pendulumInertia_paper : pendulumInertia 1 1 (1 / 12) = 1 / 3 := by
  rw [pendulumInertia_def]
  norm_num

/-- The pendulum swing-up vector field is jointly $C^\infty$ smooth in `(x, u)` on all of
`EuclideanSpace ℝ (Fin 2) × ℝ`. -/
theorem contDiff_pendulumField (m l I g b : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (pendulumField m l I g b)) := by
  refine contDiff_toLp_of_coords fun i ↦ ?_
  have hx0 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1.ofLp 0) :=
    (contDiff_ofLp_coord (d := 2) 0).comp contDiff_fst
  have hx1 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1.ofLp 1) :=
    (contDiff_ofLp_coord (d := 2) 1).comp contDiff_fst
  have hu : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.2) := contDiff_snd
  fin_cases i
  · exact hx1
  · exact ((hu.sub (contDiff_const.mul hx1)).sub
      ((contDiff_const.mul (Real.contDiff_sin.comp hx0)).div_const 2)).div_const
      (pendulumInertia m l I)

/-- Global Lipschitz bound in the state variable for `pendulumField` on all of
`EuclideanSpace ℝ (Fin 2)` whenever `pendulumInertia m l I > 0`. -/
theorem norm_pendulumField_sub_state_le {m l I g b : ℝ} (hJ : 0 < pendulumInertia m l I)
    (x y : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    ‖pendulumField m l I g b x u - pendulumField m l I g b y u‖ ≤
      pendulumStateLipschitzConst m l I g b * ‖x - y‖ := by
  have hd0 : |x.ofLp 0 - y.ofLp 0| ≤ ‖x - y‖ := abs_ofLp_le_norm (x - y) 0
  have hd1 : |x.ofLp 1 - y.ofLp 1| ≤ ‖x - y‖ := abs_ofLp_le_norm (x - y) 1
  have hsin : |Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0)| ≤ |x.ofLp 0 - y.ofLp 0| :=
    Real.abs_sin_sub_sin_le (x.ofLp 0) (y.ofLp 0)
  have hc0 : |(pendulumField m l I g b x u - pendulumField m l I g b y u).ofLp 0| ≤ ‖x - y‖ := by
    simpa [PiLp.sub_apply] using hd1
  have hc1 : |(pendulumField m l I g b x u - pendulumField m l I g b y u).ofLp 1| ≤
      ((|b| + |m * l * g| / 2) / pendulumInertia m l I) * ‖x - y‖ := by
    have heq : (pendulumField m l I g b x u - pendulumField m l I g b y u).ofLp 1 =
        (-b * (x.ofLp 1 - y.ofLp 1) -
          (m * l * g / 2) * (Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0))) /
          pendulumInertia m l I := by
      simp only [PiLp.sub_apply, pendulumField_apply_one]; ring
    rw [heq, abs_div, abs_of_pos hJ,
      show ((|b| + |m * l * g| / 2) / pendulumInertia m l I) * ‖x - y‖ =
        ((|b| + |m * l * g| / 2) * ‖x - y‖) / pendulumInertia m l I by ring]
    refine div_le_div_of_nonneg_right ?_ hJ.le
    have htri := abs_sub (-b * (x.ofLp 1 - y.ofLp 1))
      ((m * l * g / 2) * (Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0)))
    have h1 : |-b * (x.ofLp 1 - y.ofLp 1)| ≤ |b| * ‖x - y‖ := by
      rw [abs_mul, abs_neg]; gcongr
    have h2 : |(m * l * g / 2) * (Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0))| ≤
        (|m * l * g| / 2) * ‖x - y‖ := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      gcongr
      exact hsin.trans hd0
    linarith
  have hsum := norm_le_sum_abs_fin2 (pendulumField m l I g b x u - pendulumField m l I g b y u)
  rw [pendulumStateLipschitzConst_def]
  linarith

/-- Exact global input-Lipschitz identity for `pendulumField` when `pendulumInertia m l I > 0`. -/
theorem norm_pendulumField_sub_input_eq {m l I g b : ℝ} (hJ : 0 < pendulumInertia m l I)
    (x : EuclideanSpace ℝ (Fin 2)) (u₁ u₂ : ℝ) :
    ‖pendulumField m l I g b x u₁ - pendulumField m l I g b x u₂‖ =
      pendulumInputLipschitzConst m l I * |u₁ - u₂| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 : (pendulumField m l I g b x u₁ - pendulumField m l I g b x u₂).ofLp 0 = 0 := by
    simp
  have h1 : (pendulumField m l I g b x u₁ - pendulumField m l I g b x u₂).ofLp 1 =
      (u₁ - u₂) / pendulumInertia m l I := by
    simp only [PiLp.sub_apply, pendulumField_apply_one]; ring
  rw [h0, h1]
  simp only [Real.norm_eq_abs, abs_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add,
    pendulumInputLipschitzConst, div_eq_inv_mul, abs_mul, abs_of_pos (inv_pos.mpr hJ)]
  exact Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr hJ.le) (abs_nonneg _))

/-- Global Lipschitz bound in the control input for `pendulumField` whenever
`pendulumInertia m l I > 0`. -/
theorem norm_pendulumField_sub_input_le {m l I g b : ℝ} (hJ : 0 < pendulumInertia m l I)
    (x : EuclideanSpace ℝ (Fin 2)) (u₁ u₂ : ℝ) :
    ‖pendulumField m l I g b x u₁ - pendulumField m l I g b x u₂‖ ≤
      pendulumInputLipschitzConst m l I * |u₁ - u₂| :=
  (norm_pendulumField_sub_input_eq hJ x u₁ u₂).le

/-- Combined global Lipschitz bound in `(x, u)` for `pendulumField` on all of
`EuclideanSpace ℝ (Fin 2) × ℝ` whenever `pendulumInertia m l I > 0`. -/
theorem norm_pendulumField_sub_le {m l I g b : ℝ} (hJ : 0 < pendulumInertia m l I)
    (x y : EuclideanSpace ℝ (Fin 2)) (u₁ u₂ : ℝ) :
    ‖pendulumField m l I g b x u₁ - pendulumField m l I g b y u₂‖ ≤
      pendulumStateLipschitzConst m l I g b * ‖x - y‖ +
        pendulumInputLipschitzConst m l I * |u₁ - u₂| := by
  calc ‖pendulumField m l I g b x u₁ - pendulumField m l I g b y u₂‖
      = ‖(pendulumField m l I g b x u₁ - pendulumField m l I g b y u₁) +
          (pendulumField m l I g b y u₁ - pendulumField m l I g b y u₂)‖ := by
        congr 1; abel
    _ ≤ ‖pendulumField m l I g b x u₁ - pendulumField m l I g b y u₁‖ +
          ‖pendulumField m l I g b y u₁ - pendulumField m l I g b y u₂‖ := norm_add_le _ _
    _ ≤ pendulumStateLipschitzConst m l I g b * ‖x - y‖ +
          pendulumInputLipschitzConst m l I * |u₁ - u₂| :=
        add_le_add (norm_pendulumField_sub_state_le hJ x y u₁)
          (norm_pendulumField_sub_input_le hJ y u₁ u₂)

/-- The downward resting state `(0, 0)` is an equilibrium of the unforced pendulum system. -/
theorem pendulumField_zero (m l I g b : ℝ) : pendulumField m l I g b 0 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- The downward resting state `(0, 0)` is an equilibrium of the velocity-damped closed-loop
pendulum system for every feedback gain `k`. -/
theorem pendulumDampedField_zero (m l I g b k : ℝ) : pendulumDampedField m l I g b k 0 = 0 := by
  rw [pendulumDampedField_def]
  simpa using pendulumField_zero m l I g b

/-- Exact mechanical energy dissipation rate along any differentiable trajectory `(θ, ω)` of the
velocity-damped pendulum ODE `pendulumDampedField m l I g b k`:
`\frac{d}{dt} E(\theta(t), \omega(t)) = -(b + k) \omega(t)^2`. -/
theorem hasDerivAt_pendulumEnergy_damped {m l I g b k : ℝ} (hJ : pendulumInertia m l I ≠ 0)
    {θ ω : ℝ → ℝ} {t : ℝ}
    (hθ : HasDerivAt θ (ω t) t)
    (hω : HasDerivAt ω ((pendulumDampedField m l I g b k (WithLp.toLp 2 ![θ t, ω t])).ofLp 1) t) :
    HasDerivAt (fun s ↦ pendulumEnergy m l I g (WithLp.toLp 2 ![θ s, ω s]))
      (-(b + k) * (ω t) ^ 2) t := by
  have hωsq : HasDerivAt (fun s ↦ (ω s) ^ 2)
      (2 * (ω t) * (pendulumDampedField m l I g b k (WithLp.toLp 2 ![θ t, ω t])).ofLp 1) t := by
    convert hω.mul hω using 1
    · ext s; exact sq (ω s)
    · ring
  have hkin : HasDerivAt (fun s ↦ pendulumInertia m l I * (ω s) ^ 2 / 2)
      (pendulumInertia m l I *
        (2 * (ω t) * (pendulumDampedField m l I g b k (WithLp.toLp 2 ![θ t, ω t])).ofLp 1) / 2)
      t :=
    (hωsq.const_mul (pendulumInertia m l I)).div_const 2
  have hcos : HasDerivAt (fun s ↦ Real.cos (θ s)) (-Real.sin (θ t) * ω t) t :=
    (Real.hasDerivAt_cos (θ t)).comp t hθ
  have hpot : HasDerivAt (fun s ↦ m * l * g * (1 - Real.cos (θ s)) / 2)
      (m * l * g * (0 - (-Real.sin (θ t) * ω t)) / 2) t :=
    (((hasDerivAt_const t (1 : ℝ)).sub hcos).const_mul (m * l * g)).div_const 2
  have hsum := hkin.add hpot
  convert hsum using 1
  · ext s
    simp [pendulumEnergy]
  · simp only [pendulumDampedField, pendulumField_apply_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hJ]
    ring

/-- Non-increase of mechanical energy along a velocity-damped pendulum trajectory on `[t₀, t₁]`
whenever total damping `b + k ≥ 0`. -/
theorem pendulumEnergy_antitone_damped {m l I g b k : ℝ}
    (hJ : pendulumInertia m l I ≠ 0) (hdamp : 0 ≤ b + k)
    {θ ω : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hθ : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt θ (ω t) t)
    (hω : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt ω ((pendulumDampedField m l I g b k (WithLp.toLp 2 ![θ t, ω t])).ofLp 1) t) :
    AntitoneOn (fun s ↦ pendulumEnergy m l I g (WithLp.toLp 2 ![θ s, ω s])) (Set.Icc t₀ t₁) := by
  have hd : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt (fun s ↦ pendulumEnergy m l I g (WithLp.toLp 2 ![θ s, ω s]))
        (-(b + k) * (ω t) ^ 2) t :=
    fun t ht ↦ hasDerivAt_pendulumEnergy_damped hJ (hθ t ht) (hω t ht)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦ -(b + k) * (ω t) ^ 2)
    (convex_Icc t₀ t₁) ?_ ?_ ?_
  · exact fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt
  · exact fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt
  · intro t _
    nlinarith [sq_nonneg (ω t)]

/-- Smoothness (`ContDiff ℝ ⊤`) of the benchmark oscillatory pendulum control torque. -/
theorem contDiff_pendulumOscInput : ContDiff ℝ ⊤ pendulumOscInput :=
  Real.contDiff_sin.comp (contDiff_id.div_const 2)

/-- Uniform bound `|pendulumOscInput t| ≤ 1` for all `t : ℝ`. -/
theorem abs_pendulumOscInput_le (t : ℝ) : |pendulumOscInput t| ≤ 1 :=
  Real.abs_sin_le_one (t / 2)

/-- The benchmark oscillatory pendulum input stays inside the training input domain `[-2, 2]`
for all `t : ℝ`. -/
theorem pendulumOscInput_mem_paper_domain (t : ℝ) :
    pendulumOscInput t ∈ Set.Icc (-2 : ℝ) 2 := by
  have h := abs_le.mp (abs_pendulumOscInput_le t)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

end PendulumSwingUp

/-! ### Section 4: Cart-Pole Control System -/

section CartPole

/-- Effective angular inertia denominator `l (4/3 - m_p \cos^2 \theta / (m_c + m_p))` appearing
in the cart-pole angular acceleration equation. -/
@[expose] noncomputable def cartPoleDenom (m_c m_p l θ : ℝ) : ℝ :=
  l * (4 / 3 - m_p * (Real.cos θ) ^ 2 / (m_c + m_p))

lemma cartPoleDenom_def (m_c m_p l θ : ℝ) :
    cartPoleDenom m_c m_p l θ = l * (4 / 3 - m_p * (Real.cos θ) ^ 2 / (m_c + m_p)) := rfl

/-- Angular acceleration `\ddot{\theta}` of the cart-pole system as a function of state
`x = (\theta, \dot{\theta}, p, \dot{p})` and horizontal force input `u`. -/
@[expose] noncomputable def cartPoleThetaDDot (m_c m_p l g : ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (u : ℝ) : ℝ :=
  (g * Real.sin (x.ofLp 0) +
    Real.cos (x.ofLp 0) *
      ((-u - m_p * l * (x.ofLp 1) ^ 2 * Real.sin (x.ofLp 0)) / (m_c + m_p))) /
    cartPoleDenom m_c m_p l (x.ofLp 0)

lemma cartPoleThetaDDot_def (m_c m_p l g : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (u : ℝ) :
    cartPoleThetaDDot m_c m_p l g x u =
      (g * Real.sin (x.ofLp 0) +
        Real.cos (x.ofLp 0) *
          ((-u - m_p * l * (x.ofLp 1) ^ 2 * Real.sin (x.ofLp 0)) / (m_c + m_p))) /
        cartPoleDenom m_c m_p l (x.ofLp 0) := rfl

/-- Cart linear acceleration `\ddot{p}` of the cart-pole system as a function of state
`x = (\theta, \dot{\theta}, p, \dot{p})` and horizontal force input `u`. -/
@[expose] noncomputable def cartPolePosDDot (m_c m_p l g b : ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (u : ℝ) : ℝ :=
  (u - b * x.ofLp 3 +
    m_p * l *
      ((x.ofLp 1) ^ 2 * Real.sin (x.ofLp 0) -
        cartPoleThetaDDot m_c m_p l g x u * Real.cos (x.ofLp 0))) /
    (m_c + m_p)

lemma cartPolePosDDot_def (m_c m_p l g b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (u : ℝ) :
    cartPolePosDDot m_c m_p l g b x u =
      (u - b * x.ofLp 3 +
        m_p * l *
          ((x.ofLp 1) ^ 2 * Real.sin (x.ofLp 0) -
            cartPoleThetaDDot m_c m_p l g x u * Real.cos (x.ofLp 0))) /
        (m_c + m_p) := rfl

/-- First-order state-space vector field of the cart-pole control system on
`EuclideanSpace ℝ (Fin 4)` with state ordering `(\theta, \dot{\theta}, p, \dot{p})`. -/
@[expose] noncomputable def cartPoleField (m_c m_p l g b : ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (u : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![x.ofLp 1,
    cartPoleThetaDDot m_c m_p l g x u,
    x.ofLp 3,
    cartPolePosDDot m_c m_p l g b x u]

/-- Benchmark ramp force input `u(t) = t / 100` for the cart-pole experiment. -/
@[expose] noncomputable def cartPoleInput (t : ℝ) : ℝ :=
  t / 100

lemma cartPoleInput_def (t : ℝ) : cartPoleInput t = t / 100 := rfl

@[simp, grind =]
theorem cartPoleField_apply_zero (m_c m_p l g b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (u : ℝ) :
    (cartPoleField m_c m_p l g b x u).ofLp 0 = x.ofLp 1 := rfl

@[simp, grind =]
theorem cartPoleField_apply_one (m_c m_p l g b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (u : ℝ) :
    (cartPoleField m_c m_p l g b x u).ofLp 1 = cartPoleThetaDDot m_c m_p l g x u := rfl

@[simp, grind =]
theorem cartPoleField_apply_two (m_c m_p l g b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (u : ℝ) :
    (cartPoleField m_c m_p l g b x u).ofLp 2 = x.ofLp 3 := rfl

@[simp, grind =]
theorem cartPoleField_apply_three (m_c m_p l g b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (u : ℝ) :
    (cartPoleField m_c m_p l g b x u).ofLp 3 = cartPolePosDDot m_c m_p l g b x u := rfl

/-- Uniform strict lower bound `l / 3 < cartPoleDenom m_c m_p l θ` for all angles `θ : ℝ`
whenever `0 < m_c`, `0 < m_p`, and `0 < l`. -/
theorem cartPoleDenom_gt {m_c m_p l : ℝ} (hmc : 0 < m_c) (hmp : 0 < m_p) (hl : 0 < l) (θ : ℝ) :
    l / 3 < cartPoleDenom m_c m_p l θ := by
  rw [cartPoleDenom_def]
  have hcos : (Real.cos θ) ^ 2 ≤ 1 := Real.cos_sq_le_one θ
  have hfrac : m_p * (Real.cos θ) ^ 2 / (m_c + m_p) < 1 := by
    rw [div_lt_one (by linarith)]
    nlinarith
  nlinarith

/-- Strict positivity of `cartPoleDenom m_c m_p l θ` for all `θ : ℝ` under physical positivity
`0 < m_c`, `0 < m_p`, `0 < l`. -/
theorem cartPoleDenom_pos {m_c m_p l : ℝ} (hmc : 0 < m_c) (hmp : 0 < m_p) (hl : 0 < l) (θ : ℝ) :
    0 < cartPoleDenom m_c m_p l θ :=
  lt_trans (by positivity) (cartPoleDenom_gt hmc hmp hl θ)

/-- Explicit uniform lower bound `5 / 12 ≤ cartPoleDenom (1/2) (1/2) (1/2) θ` for the benchmark
cart-pole parameters `m_c = 1/2`, `m_p = 1/2`, `l = 1/2`. -/
theorem cartPoleDenom_paper_ge (θ : ℝ) :
    5 / 12 ≤ cartPoleDenom (1 / 2) (1 / 2) (1 / 2) θ := by
  rw [cartPoleDenom_def]
  have hcos : (Real.cos θ) ^ 2 ≤ 1 := Real.cos_sq_le_one θ
  linarith

/-- The cart-pole control vector field is jointly $C^\infty$ smooth on all of
`EuclideanSpace ℝ (Fin 4) × ℝ` whenever `0 < m_c`, `0 < m_p`, and `0 < l`. -/
theorem contDiff_cartPoleField {m_c m_p l : ℝ} (hmc : 0 < m_c) (hmp : 0 < m_p) (hl : 0 < l)
    (g b : ℝ) : ContDiff ℝ ⊤ (Function.uncurry (cartPoleField m_c m_p l g b)) := by
  have hx0 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦ p.1.ofLp 0) :=
    (contDiff_ofLp_coord (d := 4) 0).comp contDiff_fst
  have hx1 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦ p.1.ofLp 1) :=
    (contDiff_ofLp_coord (d := 4) 1).comp contDiff_fst
  have hx3 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦ p.1.ofLp 3) :=
    (contDiff_ofLp_coord (d := 4) 3).comp contDiff_fst
  have hu : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦ p.2) := contDiff_snd
  have hsin : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦ Real.sin (p.1.ofLp 0)) :=
    Real.contDiff_sin.comp hx0
  have hcos : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦ Real.cos (p.1.ofLp 0)) :=
    Real.contDiff_cos.comp hx0
  have hdenom : ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦ cartPoleDenom m_c m_p l (p.1.ofLp 0)) := by
    rw [show (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦ cartPoleDenom m_c m_p l (p.1.ofLp 0)) =
      fun p ↦ l * (4 / 3 - m_p * (Real.cos (p.1.ofLp 0)) ^ 2 / (m_c + m_p)) from
      funext fun p ↦ cartPoleDenom_def m_c m_p l (p.1.ofLp 0)]
    exact contDiff_const.mul
      (contDiff_const.sub ((contDiff_const.mul (hcos.pow 2)).div_const (m_c + m_p)))
  have hthetaDDot : ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦ cartPoleThetaDDot m_c m_p l g p.1 p.2) := by
    rw [show (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦ cartPoleThetaDDot m_c m_p l g p.1 p.2) =
      fun p ↦ (g * Real.sin (p.1.ofLp 0) +
        Real.cos (p.1.ofLp 0) *
          ((-p.2 - m_p * l * (p.1.ofLp 1) ^ 2 * Real.sin (p.1.ofLp 0)) / (m_c + m_p))) /
        cartPoleDenom m_c m_p l (p.1.ofLp 0) from
      funext fun p ↦ cartPoleThetaDDot_def m_c m_p l g p.1 p.2]
    have hnum : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦
        g * Real.sin (p.1.ofLp 0) +
          Real.cos (p.1.ofLp 0) *
            ((-p.2 - m_p * l * (p.1.ofLp 1) ^ 2 * Real.sin (p.1.ofLp 0)) / (m_c + m_p))) :=
      (contDiff_const.mul hsin).add
        (hcos.mul
          ((hu.neg.sub ((contDiff_const.mul (hx1.pow 2)).mul hsin)).div_const (m_c + m_p)))
    exact hnum.div hdenom fun p ↦ (cartPoleDenom_pos hmc hmp hl (p.1.ofLp 0)).ne'
  have hposDDot : ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦ cartPolePosDDot m_c m_p l g b p.1 p.2) := by
    rw [show (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦ cartPolePosDDot m_c m_p l g b p.1 p.2) =
      fun p ↦ (p.2 - b * p.1.ofLp 3 +
        m_p * l *
          ((p.1.ofLp 1) ^ 2 * Real.sin (p.1.ofLp 0) -
            cartPoleThetaDDot m_c m_p l g p.1 p.2 * Real.cos (p.1.ofLp 0))) /
        (m_c + m_p) from funext fun p ↦ cartPolePosDDot_def m_c m_p l g b p.1 p.2]
    exact ((hu.sub (contDiff_const.mul hx3)).add
      (contDiff_const.mul (((hx1.pow 2).mul hsin).sub (hthetaDDot.mul hcos)))).div_const
      (m_c + m_p)
  refine contDiff_toLp_of_coords fun i ↦ ?_
  fin_cases i
  · exact hx1
  · exact hthetaDDot
  · exact hx3
  · exact hposDDot

/-- The upright stationary origin `x = 0` is an equilibrium of the unforced cart-pole system
(`u = 0`). -/
theorem cartPoleField_zero (m_c m_p l g b : ℝ) : cartPoleField m_c m_p l g b 0 0 = 0 := by
  ext i
  fin_cases i <;> simp [cartPoleThetaDDot, cartPolePosDDot]

/-- On the test horizon `[0, 10]`, the benchmark cart-pole ramp input `u(t) = t / 100` stays
inside the training input domain `[-5, 5]`. -/
theorem cartPoleInput_mem_paper_domain {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 10) :
    cartPoleInput t ∈ Set.Icc (-5 : ℝ) 5 := by
  rw [cartPoleInput_def]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

end CartPole

/-! ### Section 5: Componentwise Relative $\ell^2$ Trajectory Error Metric -/

section TrajectoryError

/-- Componentwise discrete relative $\ell^2$ error between a true trajectory `xTrue` and a
predicted trajectory `xPred` on coordinate `j : Fin d`, bridging directly to
`NumericalAnalysis.relativeL2Error` (with `xTrue` as the reference profile in the denominator). -/
@[expose] noncomputable def trajectoryCoordRelL2Error {M d : ℕ}
    (xTrue xPred : Fin (M + 1) → EuclideanSpace ℝ (Fin d)) (j : Fin d) : ℝ :=
  NumericalAnalysis.relativeL2Error (fun i ↦ (xTrue i).ofLp j) (fun i ↦ (xPred i).ofLp j)

/-- The componentwise relative $\ell^2$ trajectory error is always nonnegative. -/
theorem trajectoryCoordRelL2Error_nonneg {M d : ℕ}
    (xTrue xPred : Fin (M + 1) → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    0 ≤ trajectoryCoordRelL2Error xTrue xPred j :=
  NumericalAnalysis.relativeL2Error_nonneg _ _

/-- Reflexivity: comparing a trajectory against itself yields zero relative $\ell^2$ error on
every coordinate. -/
@[simp, grind =]
theorem trajectoryCoordRelL2Error_self {M d : ℕ}
    (xTrue : Fin (M + 1) → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    trajectoryCoordRelL2Error xTrue xTrue j = 0 :=
  NumericalAnalysis.relativeL2Error_self _

/-- On any coordinate where the true trajectory does not vanish identically, the componentwise
relative $\ell^2$ error vanishes if and only if the predicted trajectory matches the true
trajectory at every grid point in that coordinate. -/
theorem trajectoryCoordRelL2Error_eq_zero_iff {M d : ℕ}
    {xTrue xPred : Fin (M + 1) → EuclideanSpace ℝ (Fin d)} {j : Fin d}
    (htrue : (fun i ↦ (xTrue i).ofLp j) ≠ 0) :
    trajectoryCoordRelL2Error xTrue xPred j = 0 ↔
      ∀ i : Fin (M + 1), (xPred i).ofLp j = (xTrue i).ofLp j := by
  rw [trajectoryCoordRelL2Error, NumericalAnalysis.relativeL2Error_eq_zero_iff htrue, funext_iff]

/-- Upper bound on the componentwise relative $\ell^2$ trajectory error in terms of any uniform
pointwise Euclidean error bound `∀ i, ‖xPred i - xTrue i‖ ≤ ε`. -/
theorem trajectoryCoordRelL2Error_le_of_uniform_bound {M d : ℕ}
    {xTrue xPred : Fin (M + 1) → EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hε : 0 ≤ ε) (hb : ∀ i : Fin (M + 1), ‖xPred i - xTrue i‖ ≤ ε) (j : Fin d) :
    trajectoryCoordRelL2Error xTrue xPred j ≤
      Real.sqrt (M + 1 : ℝ) * ε /
        NumericalAnalysis.l2GridNorm (fun i ↦ (xTrue i).ofLp j) := by
  rw [trajectoryCoordRelL2Error, NumericalAnalysis.relativeL2Error_def]
  refine div_le_div_of_nonneg_right ?_ (NumericalAnalysis.l2GridNorm_nonneg _)
  rw [NumericalAnalysis.l2GridNorm_def]
  have hsq : ∑ i : Fin (M + 1), ((xTrue i).ofLp j - (xPred i).ofLp j) ^ 2 ≤
      ((M + 1 : ℝ) * ε ^ 2) := by
    calc ∑ i : Fin (M + 1), ((xTrue i).ofLp j - (xPred i).ofLp j) ^ 2
        ≤ ∑ _i : Fin (M + 1), ε ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hcoord : |(xTrue i).ofLp j - (xPred i).ofLp j| ≤ ε := by
            calc |(xTrue i).ofLp j - (xPred i).ofLp j|
                = |(xPred i - xTrue i).ofLp j| := by
                  simp only [PiLp.sub_apply]
                  exact abs_sub_comm _ _
              _ ≤ ‖xPred i - xTrue i‖ := abs_ofLp_le_norm (xPred i - xTrue i) j
              _ ≤ ε := hb i
          have hsq' : |(xTrue i).ofLp j - (xPred i).ofLp j| ^ 2 ≤ ε ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hcoord 2
          simpa [sq_abs] using hsq'
      _ = (M + 1 : ℝ) * ε ^ 2 := by
          simp [Finset.sum_const, Fintype.card_fin]
  calc Real.sqrt (∑ i : Fin (M + 1), ((fun k ↦ (xTrue k).ofLp j) -
          (fun k ↦ (xPred k).ofLp j)) i ^ 2)
      ≤ Real.sqrt ((M + 1 : ℝ) * ε ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (M + 1 : ℝ) * ε := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hε]

/-- Upper bound on the componentwise relative $\ell^2$ trajectory error directly in terms of the
maximum pointwise Euclidean error `\max_i ‖xPred i - xTrue i‖` over the grid `Fin (M + 1)`. -/
theorem trajectoryCoordRelL2Error_le_sup_pointwise_error {M d : ℕ}
    (xTrue xPred : Fin (M + 1) → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    trajectoryCoordRelL2Error xTrue xPred j ≤
      Real.sqrt (M + 1 : ℝ) *
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖xPred i - xTrue i‖) /
        NumericalAnalysis.l2GridNorm (fun i ↦ (xTrue i).ofLp j) := by
  refine trajectoryCoordRelL2Error_le_of_uniform_bound ?_ ?_ j
  · exact le_trans (norm_nonneg (xPred 0 - xTrue 0))
      (Finset.le_sup' (fun i ↦ ‖xPred i - xTrue i‖) (Finset.mem_univ (0 : Fin (M + 1))))
  · intro i
    exact Finset.le_sup' (fun k ↦ ‖xPred k - xTrue k‖) (Finset.mem_univ i)

end TrajectoryError

end Papers.arxiv_2206_06536
