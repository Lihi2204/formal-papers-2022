module

/- Source paper attribution (adapted work):
Authors/Creators: Hailiang Liu, Xuping Tian
Title: An Adaptive Gradient Method with Energy and Momentum
Source: arXiv:2203.12191 (2022-03-23), https://arxiv.org/abs/2203.12191
Journal: Ann. Appl. Math. 38(2022)1-40, DOI: 10.4208/aam.OA-2021-0095
Copyright © 2022 Hailiang Liu and Xuping Tian
License: CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Warranty disclaimer: provided without warranties (CC BY 4.0 Section 5).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: no endorsement by the original authors or publisher is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import PaperLib.Optimization.TrustRegion.ProjectedGradient

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# AEGDM Algorithm, Energy Monotonicity, Continuous-Time ODE, and Comparison Framework

This module formalizes the element-wise Adaptive Gradient Method with Energy and Momentum (AEGDM),
its zero-momentum specialization AEGD, the general closed-convex projected variant and its
coordinate-box specialization, and exact algebraic, stability, and continuous-time ODE invariants
from Hailiang Liu and Xuping Tian, *An Adaptive Gradient Method with Energy and Momentum*
(`arXiv:2203.12191`, Sections 2, 3, 4.1, 6, and Appendix H).

## Main declarations

- **Hyperparameters & state**: `AEGDMParams`, `AEGDMParams.IsAdmissible`,
  `aegdmDefaultParams`, `aegdDefaultParams`, `AEGDMState`,
  `AEGDMState.init`.
- **Element-wise operations & transformed gradient**: `hadamardMul`,
  `hadamardDiv`, `gradient_apply_eq_fderiv_single`,
  `transformedGrad`.
- **Algorithms**: `aegdmStep`, `aegdmTraj`, `aegdStep`,
  `aegdTraj`, `aegdTraj_eq_aegdmTraj_zero`, `projectedAegdmStep`,
  `projectedAegdmTraj`, `projectedAegdmTraj_mem`, `boxSet`,
  `boxClamp`, `boxProjectedAegdmStep`, `boxProjectedAegdmTraj`,
  `metricProj_boxSet_eq_boxClamp`, `projectedAegdmTraj_boxSet_eq_boxProjectedAegdmTraj`.
- **Exact identities & stability**: `aegd_energy_sq_identity`,
  `aegdm_momentum_sum_eq`, `aegdm_momentum_sum_eq_reverse`,
  `aegdm_energy_pos`, `aegdm_energy_succ_le`,
  `aegdm_energy_antitone`, `aegdm_energy_succ_lt_iff`,
  `aegdm_energy_tendsto`, `aegdm_energy_prod_eq`,
  `aegdm_classical_momentum_reformulation`,
  `aegdm_effective_momentum_le`.
- **Continuous-time ODE & generic comparison**:
  `energy_power_linear_discretization_iff`,
  `aegdm_ode_lyapunov_deriv_zero`, `aegdm_ode_energy_eq`,
  `aegdm_ode_energy_ge`, `genericDiagStep`,
  `aegdmStep_theta_eq_genericDiagStep`, `aegdmStep_nontrivial_fin2`.

## Source correspondence

Anchored to `AEGDM.tex`:
- Section 2 (AEGD algorithm and energy identity, lines 252–291):
  `energy_power_linear_discretization_iff`, `aegdStep`,
  `aegdTraj`, `aegd_energy_sq_identity`.
- Section 3 (AEGDM algorithm, lines 334–386):
  `AEGDMParams`, `AEGDMState`, `transformedGrad`,
  `aegdmStep`, `aegdmTraj`, `aegdm_momentum_sum_eq`,
  `aegdm_classical_momentum_reformulation`, `aegdm_effective_momentum_le`.
- Section 4.1 (Theorem 4.1 & Remark 4.4(ii), lines 394–401, 489–491):
  `aegdm_energy_pos`, `aegdm_energy_antitone`,
  `aegdm_energy_succ_lt_iff`, `aegdm_energy_tendsto`,
  `boxSet`, `boxClamp`, `boxProjectedAegdmTraj`,
  `projectedAegdmStep`, `projectedAegdmTraj`.
- Section 6 (ODE Lyapunov law, lines 1071–1094):
  `aegdm_ode_lyapunov_deriv_zero`, `aegdm_ode_energy_eq`,
  `aegdm_ode_energy_ge`.
- Appendix H (Generic diagonal framework, lines 1909–1972):
  `aegdm_momentum_sum_eq_reverse`, `aegdm_energy_prod_eq`,
  `genericDiagStep`, `aegdmStep_theta_eq_genericDiagStep`.

## Formalization notes

See `README.md#formalization-notes` for full details on strict vs. non-strict monotonicity
of `r_{t,i}` in Theorem 4.1 (captured here as `aegdm_energy_antitone` and the
`iff` condition `aegdm_energy_succ_lt_iff`) and on the factor-of-2 difference between
Eq. (H.1) and Table 2.
-/

public section

open Filter Set Topology
open scoped Gradient RealInnerProductSpace

namespace Papers.arxiv_2203_12191

/-! ### Hyperparameters and admissibility -/

/-- Hyperparameters of the AEGDM optimizer: base learning rate `lr` (`η`), momentum decay
factor `momentum` (`μ`), and positive energy shift `shift` (`c`). -/
@[ext]
structure AEGDMParams where
  /-- Base step size (learning rate) `η`. -/
  lr : ℝ
  /-- Momentum exponential decay parameter `μ`. -/
  momentum : ℝ
  /-- Energy shift `c` ensuring `f(θ) + c > 0`. -/
  shift : ℝ

attribute [nolint defsWithUnderscore] AEGDMParams.lr AEGDMParams.momentum AEGDMParams.shift

/-- Admissibility condition for AEGDM hyperparameters: `0 < η` and `0 ≤ μ < 1`. -/
@[nolint defsWithUnderscore]
def AEGDMParams.IsAdmissible (cfg : AEGDMParams) : Prop :=
  0 < cfg.lr ∧ 0 ≤ cfg.momentum ∧ cfg.momentum < 1

@[grind =]
theorem AEGDMParams.isAdmissible_iff (cfg : AEGDMParams) :
    cfg.IsAdmissible ↔ 0 < cfg.lr ∧ 0 ≤ cfg.momentum ∧ cfg.momentum < 1 := by rfl

/-- Strict positivity of `lr` for admissible AEGDM parameters. -/
theorem AEGDMParams.IsAdmissible.lr_pos {cfg : AEGDMParams} (h : cfg.IsAdmissible) :
    0 < cfg.lr := h.1

/-- Nonnegativity of `momentum` for admissible AEGDM parameters. -/
theorem AEGDMParams.IsAdmissible.momentum_nonneg {cfg : AEGDMParams} (h : cfg.IsAdmissible) :
    0 ≤ cfg.momentum := h.2.1

/-- Strict upper bound `momentum < 1` for admissible AEGDM parameters. -/
theorem AEGDMParams.IsAdmissible.momentum_lt_one {cfg : AEGDMParams} (h : cfg.IsAdmissible) :
    cfg.momentum < 1 := h.2.2

/-- Default AEGDM hyperparameters from Algorithm 2 (`η = 0.01`, `μ = 0.9`, `c = 1`). -/
@[nolint defsWithUnderscore]
noncomputable def aegdmDefaultParams : AEGDMParams where
  lr := 1 / 100
  momentum := 9 / 10
  shift := 1

/-- Definitional unfolding of `aegdmDefaultParams`. -/
theorem aegdmDefaultParams_def :
    aegdmDefaultParams = { lr := 1 / 100, momentum := 9 / 10, shift := 1 } := by rfl

@[simp, grind =] theorem aegdmDefaultParams_lr : aegdmDefaultParams.lr = 1 / 100 := by rfl
@[simp, grind =] theorem aegdmDefaultParams_momentum :
    aegdmDefaultParams.momentum = 9 / 10 := by rfl
@[simp, grind =] theorem aegdmDefaultParams_shift : aegdmDefaultParams.shift = 1 := by rfl

/-- The default AEGDM hyperparameters from Algorithm 2 are admissible. -/
theorem aegdmDefaultParams_isAdmissible : aegdmDefaultParams.IsAdmissible := by
  rw [AEGDMParams.isAdmissible_iff]
  norm_num

/-- Default AEGD hyperparameters from Algorithm 1 (`η = 0.1`, `μ = 0`, `c = 1`). -/
@[nolint defsWithUnderscore]
noncomputable def aegdDefaultParams : AEGDMParams where
  lr := 1 / 10
  momentum := 0
  shift := 1

/-- Definitional unfolding of `aegdDefaultParams`. -/
theorem aegdDefaultParams_def :
    aegdDefaultParams = { lr := 1 / 10, momentum := 0, shift := 1 } := by rfl

@[simp, grind =] theorem aegdDefaultParams_lr : aegdDefaultParams.lr = 1 / 10 := by rfl
@[simp, grind =] theorem aegdDefaultParams_momentum : aegdDefaultParams.momentum = 0 := by rfl
@[simp, grind =] theorem aegdDefaultParams_shift : aegdDefaultParams.shift = 1 := by rfl

/-- The default AEGD hyperparameters from Algorithm 1 are admissible. -/
theorem aegdDefaultParams_isAdmissible : aegdDefaultParams.IsAdmissible := by
  rw [AEGDMParams.isAdmissible_iff]
  norm_num

/-! ### Optimizer state and element-wise Euclidean operations -/

/-- State of the element-wise AEGDM optimizer on `EuclideanSpace ℝ (Fin n)`, tracking
the current parameter vector `theta`, momentum accumulator `momentum`, and coordinate-wise
auxiliary energy vector `energy`. -/
@[ext]
structure AEGDMState (n : ℕ) where
  /-- Current parameter vector `θ_t ∈ EuclideanSpace ℝ (Fin n)`. -/
  theta : EuclideanSpace ℝ (Fin n)
  /-- Momentum accumulator `m_t ∈ EuclideanSpace ℝ (Fin n)`. -/
  momentum : EuclideanSpace ℝ (Fin n)
  /-- Coordinate-wise energy variable `r_t ∈ EuclideanSpace ℝ (Fin n)`. -/
  energy : EuclideanSpace ℝ (Fin n)

attribute [nolint defsWithUnderscore] AEGDMState.theta AEGDMState.momentum AEGDMState.energy

/-- Initial AEGDM state from initial parameters `θ₀` and scalar initial energy `r₀`, with
`m₀ = 0` and `r₀ i = r₀` in every coordinate. -/
@[expose, nolint defsWithUnderscore]
noncomputable def AEGDMState.init {n : ℕ} (θ₀ : EuclideanSpace ℝ (Fin n)) (r₀ : ℝ) :
    AEGDMState n where
  theta := θ₀
  momentum := 0
  energy := WithLp.toLp 2 (fun _ ↦ r₀)

/-- Definitional unfolding of `AEGDMState.init`. -/
theorem AEGDMState.init_def {n : ℕ} (θ₀ : EuclideanSpace ℝ (Fin n)) (r₀ : ℝ) :
    AEGDMState.init θ₀ r₀ =
      { theta := θ₀, momentum := 0, energy := WithLp.toLp 2 (fun _ ↦ r₀) } := by rfl

@[simp, grind =] theorem AEGDMState.init_theta {n : ℕ} (θ₀ : EuclideanSpace ℝ (Fin n))
    (r₀ : ℝ) : (AEGDMState.init θ₀ r₀).theta = θ₀ := by rfl

@[simp, grind =] theorem AEGDMState.init_momentum {n : ℕ} (θ₀ : EuclideanSpace ℝ (Fin n))
    (r₀ : ℝ) : (AEGDMState.init θ₀ r₀).momentum = 0 := by rfl

@[simp, grind =] theorem AEGDMState.init_energy {n : ℕ} (θ₀ : EuclideanSpace ℝ (Fin n))
    (r₀ : ℝ) (i : Fin n) : (AEGDMState.init θ₀ r₀).energy i = r₀ := by rfl

section CoordinateOps

variable {n : ℕ}

/-- Element-wise (Hadamard) product `x ⊙ y` on `EuclideanSpace ℝ (Fin n)`. -/
@[nolint defsWithUnderscore]
noncomputable def hadamardMul (x y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ x i * y i)

/-- Definitional unfolding of `hadamardMul`. -/
theorem hadamardMul_def (x y : EuclideanSpace ℝ (Fin n)) :
    hadamardMul x y = WithLp.toLp 2 (fun i ↦ x i * y i) := by rfl

@[simp, grind =]
theorem hadamardMul_apply (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    hadamardMul x y i = x i * y i := by rfl

/-- Element-wise division `x / y` on `EuclideanSpace ℝ (Fin n)`. -/
@[nolint defsWithUnderscore]
noncomputable def hadamardDiv (x y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ x i / y i)

/-- Definitional unfolding of `hadamardDiv`. -/
theorem hadamardDiv_def (x y : EuclideanSpace ℝ (Fin n)) :
    hadamardDiv x y = WithLp.toLp 2 (fun i ↦ x i / y i) := by rfl

@[simp, grind =]
theorem hadamardDiv_apply (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    hadamardDiv x y i = x i / y i := by rfl

/-- Coordinate `i` of `gradient f x` on `EuclideanSpace ℝ (Fin n)` equals the `i`-th partial
derivative `fderiv ℝ f x (EuclideanSpace.single i 1)` without requiring differentiability. -/
theorem gradient_apply_eq_fderiv_single (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  have h : inner ℝ (gradient f x) (EuclideanSpace.single i (1 : ℝ)) =
      fderiv ℝ f x (EuclideanSpace.single i 1) := by
    rw [← toDual_gradient (𝕜 := ℝ) (f := f) (x := x)]
    rfl
  rw [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial] at h
  exact h

/-- Transformed gradient `v = ∇f(θ) / (2 √(f(θ) + c))` used in AEGD and AEGDM.
When `f θ + c ≤ 0`, Lean's totalized `Real.sqrt` and division return `0`; analytical lemmas
explicitly guard `0 < f θ + c`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def transformedGrad (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (2 * Real.sqrt (f θ + c))⁻¹ • gradient f θ

/-- Definitional unfolding of `transformedGrad`. -/
theorem transformedGrad_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    transformedGrad f c θ = (2 * Real.sqrt (f θ + c))⁻¹ • gradient f θ := by rfl

@[simp, grind =]
theorem transformedGrad_apply (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    transformedGrad f c θ i = gradient f θ i / (2 * Real.sqrt (f θ + c)) := by
  simp [transformedGrad_def, div_eq_inv_mul]

end CoordinateOps

/-! ### AEGDM, AEGD, and box-projected trajectories -/

section Algorithms

variable {n : ℕ}

/-- Single element-wise AEGDM update step for objective `f`, step size `η`, momentum `μ`,
and shift `c` from state `st`:
- `v = ∇f(θ) / (2 √(f(θ) + c))`
- `m' = μ • m + v`
- `r'_i = r_i / (1 + 2 η v_i^2)`
- `θ'_i = θ_i - 2 η r'_i m'_i`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def aegdmStep (f : EuclideanSpace ℝ (Fin n) → ℝ) (η μ c : ℝ)
    (st : AEGDMState n) : AEGDMState n :=
  let v := transformedGrad f c st.theta
  let mNext := μ • st.momentum + v
  let rNext := WithLp.toLp 2 (fun i ↦ st.energy i / (1 + 2 * η * (v i) ^ 2))
  let θNext := WithLp.toLp 2 (fun i ↦ st.theta i - 2 * η * rNext i * mNext i)
  { theta := θNext, momentum := mNext, energy := rNext }

/-- Definitional unfolding of `aegdmStep`. -/
theorem aegdmStep_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (η μ c : ℝ) (st : AEGDMState n) :
    aegdmStep f η μ c st =
      { theta := WithLp.toLp 2 (fun i ↦ st.theta i -
          2 * η * (st.energy i / (1 + 2 * η * (transformedGrad f c st.theta i) ^ 2)) *
            (μ * st.momentum i + transformedGrad f c st.theta i))
        momentum := μ • st.momentum + transformedGrad f c st.theta
        energy := WithLp.toLp 2 (fun i ↦
          st.energy i / (1 + 2 * η * (transformedGrad f c st.theta i) ^ 2)) } := by
  rfl

@[simp, grind =]
theorem aegdmStep_momentum (f : EuclideanSpace ℝ (Fin n) → ℝ) (η μ c : ℝ) (st : AEGDMState n)
    (i : Fin n) :
    (aegdmStep f η μ c st).momentum i =
      μ * st.momentum i + transformedGrad f c st.theta i := by rfl

@[simp, grind =]
theorem aegdmStep_energy (f : EuclideanSpace ℝ (Fin n) → ℝ) (η μ c : ℝ) (st : AEGDMState n)
    (i : Fin n) :
    (aegdmStep f η μ c st).energy i =
      st.energy i / (1 + 2 * η * (transformedGrad f c st.theta i) ^ 2) := by rfl

@[simp, grind =]
theorem aegdmStep_theta (f : EuclideanSpace ℝ (Fin n) → ℝ) (η μ c : ℝ) (st : AEGDMState n)
    (i : Fin n) :
    (aegdmStep f η μ c st).theta i =
      st.theta i - 2 * η * (aegdmStep f η μ c st).energy i *
        (aegdmStep f η μ c st).momentum i := by rfl

/-- Trajectory of AEGDM iterates `(θ_t, m_t, r_t)` generated by a sequence of objectives
`f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ` starting from `θ₀` with `m₀ = 0` and
`r₀ = √(f 0 θ₀ + c) · 1`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def aegdmTraj (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (η μ c : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) : ℕ → AEGDMState n
  | 0 => AEGDMState.init θ₀ (Real.sqrt (f 0 θ₀ + c))
  | t + 1 => aegdmStep (f t) η μ c (aegdmTraj f η μ c θ₀ t)

@[simp, grind =]
theorem aegdmTraj_zero (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (η μ c : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) :
    aegdmTraj f η μ c θ₀ 0 = AEGDMState.init θ₀ (Real.sqrt (f 0 θ₀ + c)) := by rfl

@[simp, grind =]
theorem aegdmTraj_succ (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (η μ c : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    aegdmTraj f η μ c θ₀ (t + 1) = aegdmStep (f t) η μ c (aegdmTraj f η μ c θ₀ t) := by rfl

/-- Single element-wise AEGD update step (Algorithm 1), without momentum. -/
@[nolint defsWithUnderscore]
noncomputable def aegdStep (f : EuclideanSpace ℝ (Fin n) → ℝ) (η c : ℝ)
    (st : AEGDMState n) : AEGDMState n :=
  let v := transformedGrad f c st.theta
  let rNext := WithLp.toLp 2 (fun i ↦ st.energy i / (1 + 2 * η * (v i) ^ 2))
  let θNext := WithLp.toLp 2 (fun i ↦ st.theta i - 2 * η * rNext i * v i)
  { theta := θNext, momentum := v, energy := rNext }

/-- Definitional unfolding of `aegdStep`. -/
theorem aegdStep_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (η c : ℝ) (st : AEGDMState n) :
    aegdStep f η c st = aegdmStep f η 0 c st := by
  rcases st with ⟨θ, m, r⟩
  ext i <;> simp [aegdStep, aegdmStep]

/-- AEGD trajectory (Algorithm 1) generated by objectives `f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ`
starting from `θ₀` with `r₀ = √(f 0 θ₀ + c) · 1`. -/
@[nolint defsWithUnderscore]
noncomputable def aegdTraj (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (η c : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) : ℕ → AEGDMState n
  | 0 => AEGDMState.init θ₀ (Real.sqrt (f 0 θ₀ + c))
  | t + 1 => aegdStep (f t) η c (aegdTraj f η c θ₀ t)

@[simp, grind =]
theorem aegdTraj_zero (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (η c : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) :
    aegdTraj f η c θ₀ 0 = AEGDMState.init θ₀ (Real.sqrt (f 0 θ₀ + c)) := by rfl

@[simp, grind =]
theorem aegdTraj_succ (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (η c : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    aegdTraj f η c θ₀ (t + 1) = aegdStep (f t) η c (aegdTraj f η c θ₀ t) := by rfl

/-- AEGD coincides at every iteration with AEGDM at momentum parameter `μ = 0`. -/
theorem aegdTraj_eq_aegdmTraj_zero (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (η c : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    aegdTraj f η c θ₀ t = aegdmTraj f η 0 c θ₀ t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [aegdTraj_succ, aegdmTraj_succ, aegdStep_def, ih]

/-- Axis-aligned coordinate box `∏ i, [lo i, hi i]` in `EuclideanSpace ℝ (Fin n)`. -/
@[nolint defsWithUnderscore]
def boxSet (lo hi : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {θ | ∀ i, θ i ∈ Icc (lo i) (hi i)}

/-- Definitional unfolding of `boxSet`. -/
theorem boxSet_def (lo hi : Fin n → ℝ) :
    boxSet lo hi = {θ | ∀ i, θ i ∈ Icc (lo i) (hi i)} := by rfl

@[simp, grind =]
theorem mem_boxSet_iff {lo hi : Fin n → ℝ} {θ : EuclideanSpace ℝ (Fin n)} :
    θ ∈ boxSet lo hi ↔ ∀ i, lo i ≤ θ i ∧ θ i ≤ hi i :=
  Iff.rfl

/-- Every coordinate box `boxSet lo hi` is convex. -/
theorem convex_boxSet (lo hi : Fin n → ℝ) : Convex ℝ (boxSet lo hi) := by
  intro x hx y hy a b ha hb hab i
  rw [mem_boxSet_iff] at hx hy
  obtain ⟨hx1, hx2⟩ := hx i
  obtain ⟨hy1, hy2⟩ := hy i
  change lo i ≤ a * x i + b * y i ∧ a * x i + b * y i ≤ hi i
  constructor
  · calc lo i = (a + b) * lo i := by rw [hab, one_mul]
      _ = a * lo i + b * lo i := by ring
      _ ≤ a * x i + b * y i := add_le_add (mul_le_mul_of_nonneg_left hx1 ha)
          (mul_le_mul_of_nonneg_left hy1 hb)
  · calc a * x i + b * y i ≤ a * hi i + b * hi i :=
          add_le_add (mul_le_mul_of_nonneg_left hx2 ha) (mul_le_mul_of_nonneg_left hy2 hb)
      _ = (a + b) * hi i := by ring
      _ = hi i := by rw [hab, one_mul]

/-- Coordinatewise metric projection (clamping) onto the box `boxSet lo hi`. -/
@[nolint defsWithUnderscore]
noncomputable def boxClamp (lo hi : Fin n → ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ max (lo i) (min (hi i) (θ i)))

/-- Definitional unfolding of `boxClamp`. -/
theorem boxClamp_def (lo hi : Fin n → ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    boxClamp lo hi θ = WithLp.toLp 2 (fun i ↦ max (lo i) (min (hi i) (θ i))) := by rfl

@[simp, grind =]
theorem boxClamp_apply (lo hi : Fin n → ℝ) (θ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    boxClamp lo hi θ i = max (lo i) (min (hi i) (θ i)) := by rfl

/-- When `lo ≤ hi`, `boxClamp lo hi θ` lies inside `boxSet lo hi`. -/
theorem boxClamp_mem {lo hi : Fin n → ℝ} (hlo : ∀ i, lo i ≤ hi i)
    (θ : EuclideanSpace ℝ (Fin n)) : boxClamp lo hi θ ∈ boxSet lo hi := by
  rw [mem_boxSet_iff]
  intro i
  simp [hlo i]

/-- Coordinatewise contraction property of box clamping toward any `θStar ∈ boxSet lo hi`:
`|boxClamp lo hi u i - θStar i| ≤ |u i - θStar i|`. -/
theorem abs_boxClamp_sub_le {lo hi : Fin n → ℝ} {u θStar : EuclideanSpace ℝ (Fin n)}
    (hθ : θStar ∈ boxSet lo hi) (i : Fin n) :
    |boxClamp lo hi u i - θStar i| ≤ |u i - θStar i| := by
  obtain ⟨hlo, hhi⟩ := hθ i
  simp only [boxClamp_apply]
  rcases le_or_gt (u i) (lo i) with hu_lo | hlo_u
  · have hmin : min (hi i) (u i) = u i := min_eq_right (hu_lo.trans (hlo.trans hhi))
    rw [hmin, max_eq_left hu_lo]
    rw [abs_of_nonpos (sub_nonpos.mpr hlo), abs_of_nonpos (sub_nonpos.mpr (hu_lo.trans hlo))]
    linarith
  · rcases le_or_gt (hi i) (u i) with hhi_u | hu_hi
    · have hmin : min (hi i) (u i) = hi i := min_eq_left hhi_u
      rw [hmin, max_eq_right (hlo.trans hhi)]
      rw [abs_of_nonneg (sub_nonneg.mpr hhi), abs_of_nonneg (sub_nonneg.mpr (hhi.trans hhi_u))]
      linarith
    · have hmin : min (hi i) (u i) = u i := min_eq_right hu_hi.le
      rw [hmin, max_eq_right hlo_u.le]

/-- Single box-projected AEGDM step onto `boxSet lo hi`, clamping the parameter update while
preserving the energy and momentum updates. -/
@[nolint defsWithUnderscore]
noncomputable def boxProjectedAegdmStep (lo hi : Fin n → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (η μ c : ℝ) (st : AEGDMState n) : AEGDMState n :=
  let next := aegdmStep f η μ c st
  { next with theta := boxClamp lo hi next.theta }

@[simp, grind =]
theorem boxProjectedAegdmStep_momentum (lo hi : Fin n → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (η μ c : ℝ) (st : AEGDMState n) (i : Fin n) :
    (boxProjectedAegdmStep lo hi f η μ c st).momentum i =
      μ * st.momentum i + transformedGrad f c st.theta i := by rfl

@[simp, grind =]
theorem boxProjectedAegdmStep_energy (lo hi : Fin n → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (η μ c : ℝ) (st : AEGDMState n) (i : Fin n) :
    (boxProjectedAegdmStep lo hi f η μ c st).energy i =
      st.energy i / (1 + 2 * η * (transformedGrad f c st.theta i) ^ 2) := by rfl

@[simp, grind =]
theorem boxProjectedAegdmStep_theta (lo hi : Fin n → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (η μ c : ℝ) (st : AEGDMState n) (i : Fin n) :
    (boxProjectedAegdmStep lo hi f η μ c st).theta i =
      boxClamp lo hi (aegdmStep f η μ c st).theta i := by rfl

/-- Box-projected AEGDM trajectory onto `boxSet lo hi`. -/
@[nolint defsWithUnderscore]
noncomputable def boxProjectedAegdmTraj (lo hi : Fin n → ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (η μ c : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) : ℕ → AEGDMState n
  | 0 => AEGDMState.init θ₀ (Real.sqrt (f 0 θ₀ + c))
  | t + 1 => boxProjectedAegdmStep lo hi (f t) η μ c (boxProjectedAegdmTraj lo hi f η μ c θ₀ t)

@[simp, grind =]
theorem boxProjectedAegdmTraj_zero (lo hi : Fin n → ℝ) (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (η μ c : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) :
    boxProjectedAegdmTraj lo hi f η μ c θ₀ 0 =
      AEGDMState.init θ₀ (Real.sqrt (f 0 θ₀ + c)) := by rfl

@[simp, grind =]
theorem boxProjectedAegdmTraj_succ (lo hi : Fin n → ℝ) (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (η μ c : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    boxProjectedAegdmTraj lo hi f η μ c θ₀ (t + 1) =
      boxProjectedAegdmStep lo hi (f t) η μ c (boxProjectedAegdmTraj lo hi f η μ c θ₀ t) := by rfl

/-- When `lo ≤ hi` and `θ₀ ∈ boxSet lo hi`, every iterate of `boxProjectedAegdmTraj` stays in
`boxSet lo hi`. -/
theorem boxProjectedAegdmTraj_mem {lo hi : Fin n → ℝ} (hlo : ∀ i, lo i ≤ hi i)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (η μ c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)}
    (hθ₀ : θ₀ ∈ boxSet lo hi) (t : ℕ) :
    (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta ∈ boxSet lo hi := by
  cases t with
  | zero => exact hθ₀
  | succ t => exact boxClamp_mem hlo _

/-- Every coordinate box `boxSet lo hi` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_boxSet (lo hi : Fin n → ℝ) : IsClosed (boxSet lo hi) := by
  have heq : boxSet lo hi =
      ⋂ i : Fin n, (fun θ : EuclideanSpace ℝ (Fin n) ↦ θ i) ⁻¹' Icc (lo i) (hi i) := by
    ext θ; simp [boxSet_def]
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)

/-- On a nonempty coordinate box `boxSet lo hi` (`∀ i, lo i ≤ hi i`), the Euclidean metric
projection `Optimization.metricProj (boxSet lo hi)` coincides with `boxClamp lo hi`. -/
theorem metricProj_boxSet_eq_boxClamp {lo hi : Fin n → ℝ} (hlo : ∀ i, lo i ≤ hi i)
    (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.metricProj (boxSet lo hi) x = boxClamp lo hi x := by
  refine ((Optimization.eq_metricProj_iff ⟨boxClamp lo hi x, boxClamp_mem hlo x⟩
    (isClosed_boxSet lo hi) (convex_boxSet lo hi)).mpr ⟨boxClamp_mem hlo x, fun y hy ↦ ?_⟩).symm
  rw [PiLp.inner_apply]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, boxClamp_apply]
  obtain ⟨hylo, hyhi⟩ := hy i
  rcases le_or_gt (x i) (lo i) with hxlo | hlo_x
  · have hmin : min (hi i) (x i) = x i := min_eq_right (hxlo.trans (hlo i))
    rw [hmin, max_eq_left hxlo]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hylo) (sub_nonpos.mpr hxlo)
  · rcases le_or_gt (hi i) (x i) with hhi_x | hxhi
    · have hmin : min (hi i) (x i) = hi i := min_eq_left hhi_x
      rw [hmin, max_eq_right (hlo i)]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hyhi) (sub_nonneg.mpr hhi_x)
    · have hmin : min (hi i) (x i) = x i := min_eq_right hxhi.le
      rw [hmin, max_eq_right hlo_x.le, sub_self, mul_zero]

/-- Single projected AEGDM step onto an arbitrary subset `Θ`, applying Euclidean metric
projection `Optimization.metricProj Θ` to the parameter update while preserving the energy and
momentum updates (Remark 4.4(ii)). -/
@[nolint defsWithUnderscore]
noncomputable def projectedAegdmStep (Θ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (η μ c : ℝ) (st : AEGDMState n) : AEGDMState n :=
  let next := aegdmStep f η μ c st
  { next with theta := Optimization.metricProj Θ next.theta }

@[simp, grind =]
theorem projectedAegdmStep_momentum (Θ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (η μ c : ℝ) (st : AEGDMState n) (i : Fin n) :
    (projectedAegdmStep Θ f η μ c st).momentum i =
      μ * st.momentum i + transformedGrad f c st.theta i := by rfl

@[simp, grind =]
theorem projectedAegdmStep_energy (Θ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (η μ c : ℝ) (st : AEGDMState n) (i : Fin n) :
    (projectedAegdmStep Θ f η μ c st).energy i =
      st.energy i / (1 + 2 * η * (transformedGrad f c st.theta i) ^ 2) := by rfl

@[simp, grind =]
theorem projectedAegdmStep_theta (Θ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (η μ c : ℝ) (st : AEGDMState n) :
    (projectedAegdmStep Θ f η μ c st).theta =
      Optimization.metricProj Θ (aegdmStep f η μ c st).theta := by rfl

/-- Projected AEGDM trajectory onto an arbitrary subset `Θ` via `Optimization.metricProj Θ`
(Remark 4.4(ii)). -/
@[nolint defsWithUnderscore]
noncomputable def projectedAegdmTraj (Θ : Set (EuclideanSpace ℝ (Fin n)))
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (η μ c : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) : ℕ → AEGDMState n
  | 0 => AEGDMState.init θ₀ (Real.sqrt (f 0 θ₀ + c))
  | t + 1 => projectedAegdmStep Θ (f t) η μ c (projectedAegdmTraj Θ f η μ c θ₀ t)

@[simp, grind =]
theorem projectedAegdmTraj_zero (Θ : Set (EuclideanSpace ℝ (Fin n)))
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (η μ c : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) :
    projectedAegdmTraj Θ f η μ c θ₀ 0 =
      AEGDMState.init θ₀ (Real.sqrt (f 0 θ₀ + c)) := by rfl

@[simp, grind =]
theorem projectedAegdmTraj_succ (Θ : Set (EuclideanSpace ℝ (Fin n)))
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (η μ c : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n))
    (t : ℕ) :
    projectedAegdmTraj Θ f η μ c θ₀ (t + 1) =
      projectedAegdmStep Θ (f t) η μ c (projectedAegdmTraj Θ f η μ c θ₀ t) := by rfl

/-- When `Θ` is closed and convex and `θ₀ ∈ Θ`, every iterate of `projectedAegdmTraj` stays in
`Θ`. -/
theorem projectedAegdmTraj_mem {Θ : Set (EuclideanSpace ℝ (Fin n))} (hclosed : IsClosed Θ)
    (hconv : Convex ℝ Θ) (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (η μ c : ℝ)
    {θ₀ : EuclideanSpace ℝ (Fin n)} (hθ₀ : θ₀ ∈ Θ) (t : ℕ) :
    (projectedAegdmTraj Θ f η μ c θ₀ t).theta ∈ Θ := by
  cases t with
  | zero => exact hθ₀
  | succ t => exact Optimization.metricProj_mem ⟨θ₀, hθ₀⟩ hclosed hconv _

/-- On a nonempty coordinate box `boxSet lo hi`, `projectedAegdmTraj (boxSet lo hi)` coincides
identically with `boxProjectedAegdmTraj lo hi`. -/
theorem projectedAegdmTraj_boxSet_eq_boxProjectedAegdmTraj {lo hi : Fin n → ℝ}
    (hlo : ∀ i, lo i ≤ hi i) (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (η μ c : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    projectedAegdmTraj (boxSet lo hi) f η μ c θ₀ t =
      boxProjectedAegdmTraj lo hi f η μ c θ₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [projectedAegdmTraj_succ, boxProjectedAegdmTraj_succ, ih]
    ext i
    · rw [projectedAegdmStep_theta, metricProj_boxSet_eq_boxClamp hlo, boxProjectedAegdmStep_theta]
    · simp
    · simp

end Algorithms

/-! ### Exact identities and unconditional energy stability -/

section IdentitiesAndStability

variable {n : ℕ}

/-- Pathwise AEGD squared-energy identity (Eq. (2.2)): for `0 < η`,
`r_{t+1, i}^2 = r_{t, i}^2 - (r_{t+1, i} - r_{t, i})^2 - η⁻¹ * (θ_{t+1, i} - θ_{t, i})^2`. -/
theorem aegd_energy_sq_identity (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η : ℝ} (hη : 0 < η)
    (c : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) (i : Fin n) :
    ((aegdTraj f η c θ₀ (t + 1)).energy i) ^ 2 =
      ((aegdTraj f η c θ₀ t).energy i) ^ 2 -
        ((aegdTraj f η c θ₀ (t + 1)).energy i - (aegdTraj f η c θ₀ t).energy i) ^ 2 -
        η⁻¹ * ((aegdTraj f η c θ₀ (t + 1)).theta i - (aegdTraj f η c θ₀ t).theta i) ^ 2 := by
  set st := aegdTraj f η c θ₀ t
  set v := transformedGrad (f t) c st.theta i
  set r := st.energy i
  set r1 := r / (1 + 2 * η * v ^ 2)
  have hden : 1 + 2 * η * v ^ 2 ≠ 0 := by positivity
  have hdiff : r = r1 * (1 + 2 * η * v ^ 2) := (div_eq_iff hden).mp rfl
  have hnext_r : (aegdTraj f η c θ₀ (t + 1)).energy i = r1 := by rfl
  have hnext_θ : (aegdTraj f η c θ₀ (t + 1)).theta i = st.theta i - 2 * η * r1 * v := by rfl
  rw [hnext_r, hnext_θ]
  change r1 ^ 2 = r ^ 2 - (r1 - r) ^ 2 - η⁻¹ * (st.theta i - 2 * η * r1 * v - st.theta i) ^ 2
  rw [hdiff]
  field_simp [hη.ne']
  ring

/-- Closed-form running sum representation of AEGDM momentum:
`m_{t+1, i} = ∑ k ∈ Finset.range (t + 1), μ ^ k * v_{t - k, i}`. -/
theorem aegdm_momentum_sum_eq (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (η μ c : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) (i : Fin n) :
    (aegdmTraj f η μ c θ₀ (t + 1)).momentum i =
      ∑ k ∈ Finset.range (t + 1),
        μ ^ k * transformedGrad (f (t - k)) c (aegdmTraj f η μ c θ₀ (t - k)).theta i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [aegdmTraj_succ, aegdmStep_momentum, ih]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, pow_zero, one_mul]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsub : t + 1 - (k + 1) = t - k := by omega
    rw [hsub, pow_succ', mul_assoc]

/-- Forward-indexed running sum representation of AEGDM momentum (Appendix H, Table 2):
`m_{t+1, i} = ∑ j ∈ Finset.range (t + 1), μ ^ (t - j) * v_{j, i}`. -/
theorem aegdm_momentum_sum_eq_reverse (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (η μ c : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) (i : Fin n) :
    (aegdmTraj f η μ c θ₀ (t + 1)).momentum i =
      ∑ j ∈ Finset.range (t + 1),
        μ ^ (t - j) * transformedGrad (f j) c (aegdmTraj f η μ c θ₀ j).theta i := by
  rw [aegdm_momentum_sum_eq, ← Finset.sum_range_reflect (fun j ↦
    μ ^ (t - j) * transformedGrad (f j) c (aegdmTraj f η μ c θ₀ j).theta i) (t + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : t + 1 - 1 - k = t - k := by omega
  have h2 : t - (t - k) = k := Nat.sub_sub_self hk_le
  rw [h1, h2]

/-- Strict positivity of the AEGDM energy variable `r_{t, i}` whenever `0 < f 0 θ₀ + c` and
`0 ≤ η`. -/
theorem aegdm_energy_pos (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (μ c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} (h0 : 0 < f 0 θ₀ + c) (t : ℕ) (i : Fin n) :
    0 < (aegdmTraj f η μ c θ₀ t).energy i := by
  induction t with
  | zero => exact Real.sqrt_pos.mpr h0
  | succ t ih =>
    rw [aegdmTraj_succ, aegdmStep_energy]
    exact div_pos ih (by positivity)

/-- One-step energy decrease `r_{t+1, i} ≤ r_{t, i}` whenever `0 < f 0 θ₀ + c` and `0 ≤ η`. -/
theorem aegdm_energy_succ_le (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (μ c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} (h0 : 0 < f 0 θ₀ + c) (t : ℕ) (i : Fin n) :
    (aegdmTraj f η μ c θ₀ (t + 1)).energy i ≤ (aegdmTraj f η μ c θ₀ t).energy i := by
  rw [aegdmTraj_succ, aegdmStep_energy]
  have hpos := aegdm_energy_pos f hη μ c h0 t i
  have hden : 1 ≤ 1 + 2 * η * (transformedGrad (f t) c (aegdmTraj f η μ c θ₀ t).theta i) ^ 2 := by
    linarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2) hη)
      (sq_nonneg (transformedGrad (f t) c (aegdmTraj f η μ c θ₀ t).theta i))]
  exact div_le_self hpos.le hden

/-- Monotone nonincreasing property of `t ↦ r_{t, i}` whenever `0 < f 0 θ₀ + c` and `0 ≤ η`. -/
theorem aegdm_energy_antitone (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (μ c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} (h0 : 0 < f 0 θ₀ + c) (i : Fin n) :
    Antitone (fun t ↦ (aegdmTraj f η μ c θ₀ t).energy i) :=
  antitone_nat_of_succ_le fun t ↦ aegdm_energy_succ_le f hη μ c h0 t i

/-- Exact characterization of strict energy decrease at step `t`:
`r_{t+1, i} < r_{t, i} ↔ v_{t, i} ≠ 0` when `0 < η` and `0 < f 0 θ₀ + c`. -/
theorem aegdm_energy_succ_lt_iff (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η : ℝ} (hη : 0 < η)
    (μ c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} (h0 : 0 < f 0 θ₀ + c) (t : ℕ) (i : Fin n) :
    (aegdmTraj f η μ c θ₀ (t + 1)).energy i < (aegdmTraj f η μ c θ₀ t).energy i ↔
      transformedGrad (f t) c (aegdmTraj f η μ c θ₀ t).theta i ≠ 0 := by
  rw [aegdmTraj_succ, aegdmStep_energy]
  set r := (aegdmTraj f η μ c θ₀ t).energy i
  set v := transformedGrad (f t) c (aegdmTraj f η μ c θ₀ t).theta i
  have hr : 0 < r := aegdm_energy_pos f hη.le μ c h0 t i
  have hden_pos : 0 < 1 + 2 * η * v ^ 2 := by positivity
  rw [div_lt_iff₀ hden_pos]
  constructor
  · intro hlt hv0
    rw [hv0] at hlt
    linarith
  · intro hv0
    have hvsq : 0 < 2 * η * v ^ 2 := mul_pos (mul_pos two_pos hη) (sq_pos_of_ne_zero hv0)
    nlinarith

/-- Unconditional energy convergence: for any `0 ≤ η` and `0 < f 0 θ₀ + c`, each coordinate
energy sequence `t ↦ r_{t, i}` converges to `r^*_i := ⨅ t, r_{t, i} ≥ 0`. -/
theorem aegdm_energy_tendsto (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (μ c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} (h0 : 0 < f 0 θ₀ + c) (i : Fin n) :
    Tendsto (fun t ↦ (aegdmTraj f η μ c θ₀ t).energy i) atTop
        (𝓝 (⨅ t, (aegdmTraj f η μ c θ₀ t).energy i)) ∧
      0 ≤ ⨅ t, (aegdmTraj f η μ c θ₀ t).energy i := by
  have hanti := aegdm_energy_antitone f hη μ c h0 i
  have hbdd : BddBelow (range (fun t ↦ (aegdmTraj f η μ c θ₀ t).energy i)) :=
    ⟨0, forall_mem_range.mpr fun t ↦ (aegdm_energy_pos f hη μ c h0 t i).le⟩
  exact ⟨tendsto_atTop_ciInf hanti hbdd,
    le_ciInf fun t ↦ (aegdm_energy_pos f hη μ c h0 t i).le⟩

/-- Explicit cumulative-product formula for the AEGDM energy variable (Appendix H, Table 2):
`r_{t+1, i} = √(f 0 θ₀ + c) / ∏ j ∈ Finset.range (t + 1), (1 + 2 * η * v_{j, i}^2)`. -/
theorem aegdm_energy_prod_eq (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (η μ c : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) (i : Fin n) :
    (aegdmTraj f η μ c θ₀ (t + 1)).energy i =
      Real.sqrt (f 0 θ₀ + c) /
        ∏ j ∈ Finset.range (t + 1),
          (1 + 2 * η * (transformedGrad (f j) c (aegdmTraj f η μ c θ₀ j).theta i) ^ 2) := by
  induction t with
  | zero => simp [div_eq_mul_inv]
  | succ t ih =>
    rw [aegdmTraj_succ, aegdmStep_energy, ih, Finset.prod_range_succ (n := t + 1), div_div]

/-- Classical-momentum reformulation of AEGDM for `t ≥ 1` (Section 3, line 356):
`θ_{t+1,i} = θ_{t,i} - 2 η r_{t+1,i} v_{t,i} + μ (r_{t+1,i} / r_{t,i}) (θ_{t,i} - θ_{t-1,i})`. -/
theorem aegdm_classical_momentum_reformulation (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    {η : ℝ} (hη : 0 ≤ η) (μ c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} (h0 : 0 < f 0 θ₀ + c)
    {t : ℕ} (ht : 1 ≤ t) (i : Fin n) :
    (aegdmTraj f η μ c θ₀ (t + 1)).theta i =
      (aegdmTraj f η μ c θ₀ t).theta i -
        2 * η * (aegdmTraj f η μ c θ₀ (t + 1)).energy i *
          transformedGrad (f t) c (aegdmTraj f η μ c θ₀ t).theta i +
        μ * ((aegdmTraj f η μ c θ₀ (t + 1)).energy i / (aegdmTraj f η μ c θ₀ t).energy i) *
          ((aegdmTraj f η μ c θ₀ t).theta i - (aegdmTraj f η μ c θ₀ (t - 1)).theta i) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [hk, Nat.succ_eq_add_one]
  have hr : (aegdmTraj f η μ c θ₀ (k + 1)).energy i ≠ 0 :=
    (aegdm_energy_pos f hη μ c h0 (k + 1) i).ne'
  simp only [Nat.add_sub_cancel, aegdmTraj_succ, aegdmStep_theta, aegdmStep_momentum] at hr ⊢
  field_simp [hr]
  ring

/-- Effective momentum factor bound `μ * (r_{t+1, i} / r_{t, i}) ≤ μ` for `0 ≤ μ`, `0 ≤ η`,
and `0 < f 0 θ₀ + c`. -/
theorem aegdm_effective_momentum_le (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    {η μ : ℝ} (hη : 0 ≤ η) (hμ : 0 ≤ μ) (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)}
    (h0 : 0 < f 0 θ₀ + c) (t : ℕ) (i : Fin n) :
    μ * ((aegdmTraj f η μ c θ₀ (t + 1)).energy i / (aegdmTraj f η μ c θ₀ t).energy i) ≤ μ := by
  have hpos := aegdm_energy_pos f hη μ c h0 t i
  have hle := aegdm_energy_succ_le f hη μ c h0 t i
  have hdiv : (aegdmTraj f η μ c θ₀ (t + 1)).energy i / (aegdmTraj f η μ c θ₀ t).energy i ≤ 1 :=
    (div_le_one hpos).mpr hle
  exact mul_le_of_le_one_right hμ hdiv

end IdentitiesAndStability

/-! ### Continuous-time ODE Lyapunov invariant and generic comparison -/

section ContinuousODEAndFramework

/-- Generalized energy exponent remark (Section 2): for `r = (f + c)^α` with `α ∈ (0, 1)`,
the exponent `1 / α - 1` in the implicit-explicit `r`-update is linear (`= 1`) if and only
if `α = 1 / 2`. -/
theorem energy_power_linear_discretization_iff {α : ℝ} (hα : α ∈ Ioo 0 1) :
    1 / α - 1 = 1 ↔ α = 1 / 2 := by
  have hpos : α ≠ 0 := hα.1.ne'
  constructor
  · intro h
    have h1 : 1 / α = 2 := by linarith
    field_simp [hpos] at h1
    linarith
  · intro h
    rw [h]
    norm_num

/-- Continuous-time AEGDM ODE Lyapunov conservation (Section 6): along a trajectory
`θ : ℝ → H`, `r : ℝ → ℝ`, `m : ℝ → H` satisfying `θ̇ = -2 r m`, `ṙ = -2 r ‖∇F(θ)‖^2`, and
`(1 - μ) • m = ∇F(θ)` where `F(θ) = √(f(θ) + c)`, the invariant `r(s) - (1 - μ) F(θ(s))` has
zero derivative. -/
theorem aegdm_ode_lyapunov_deriv_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {c μ s : ℝ} {θ : ℝ → H} {r : ℝ → ℝ} {m : ℝ → H}
    (hf : DifferentiableAt ℝ f (θ s)) (hpos : 0 < f (θ s) + c)
    (hθ : HasDerivAt θ (-(2 * r s) • m s) s)
    (hm : (1 - μ) • m s = (2 * Real.sqrt (f (θ s) + c))⁻¹ • gradient f (θ s))
    (hr : HasDerivAt r (-2 * r s * ‖(2 * Real.sqrt (f (θ s) + c))⁻¹ • gradient f (θ s)‖ ^ 2) s) :
    HasDerivAt (fun t ↦ r t - (1 - μ) * Real.sqrt (f (θ t) + c)) 0 s := by
  set F_val := Real.sqrt (f (θ s) + c)
  set v := (2 * F_val)⁻¹ • gradient f (θ s)
  have hsqrt : HasDerivAt Real.sqrt (2 * F_val)⁻¹ (f (θ s) + c) := by
    simpa only [one_div] using Real.hasDerivAt_sqrt hpos.ne'
  have hF_fderiv : HasFDerivAt (fun x ↦ Real.sqrt (f x + c)) (innerSL ℝ v) (θ s) := by
    have hcomp := hsqrt.comp_hasFDerivAt (θ s) (hf.hasFDerivAt.add_const c)
    refine hcomp.congr_fderiv ?_
    ext w
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, v, real_inner_smul_left]
    have hgrad : inner ℝ (gradient f (θ s)) w = fderiv ℝ f (θ s) w := by
      rw [← toDual_gradient (𝕜 := ℝ) (f := f) (x := θ s)]
      rfl
    rw [hgrad]
  have hF_deriv : HasDerivAt (fun t ↦ Real.sqrt (f (θ t) + c))
      (inner ℝ v (-(2 * r s) • m s)) s := by
    have hcomp := hF_fderiv.comp_hasDerivAt s hθ
    simpa only [Function.comp_def, innerSL_apply_apply] using hcomp
  have htot := hr.sub (hF_deriv.const_mul (1 - μ))
  convert htot using 1
  have hin : (1 - μ) * inner ℝ v (-(2 * r s) • m s) = -2 * r s * ‖v‖ ^ 2 := by
    calc
      (1 - μ) * inner ℝ v (-(2 * r s) • m s)
        = -(2 * r s) * inner ℝ v ((1 - μ) • m s) := by
          rw [real_inner_smul_right, real_inner_smul_right]; ring
      _ = -(2 * r s) * inner ℝ v v := by rw [hm]
      _ = -2 * r s * ‖v‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]; ring
  linarith

/-- Continuous-time AEGDM ODE closed-form energy invariant (Section 6): if
`t ↦ r t - (1 - μ) * √(f (θ t) + c)` has zero derivative on `[0, s]` and `r 0 = √(f (θ 0) + c)`,
then `r s = (1 - μ) * √(f (θ s) + c) + μ * √(f (θ 0) + c)` for all `s ≥ 0`. -/
theorem aegdm_ode_energy_eq {H : Type*} {f : H → ℝ} {c μ s : ℝ} (hs : 0 ≤ s) {θ : ℝ → H}
    {r : ℝ → ℝ} (hr0 : r 0 = Real.sqrt (f (θ 0) + c))
    (hderiv : ∀ t ∈ Icc (0 : ℝ) s,
      HasDerivAt (fun u ↦ r u - (1 - μ) * Real.sqrt (f (θ u) + c)) 0 t) :
    r s = (1 - μ) * Real.sqrt (f (θ s) + c) + μ * Real.sqrt (f (θ 0) + c) := by
  let φ : ℝ → ℝ := fun u ↦ r u - (1 - μ) * Real.sqrt (f (θ u) + c)
  have hbound := (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := φ) (f' := fun _ ↦ (0 : ℝ →L[ℝ] ℝ)) (φ := (0 : ℝ →L[ℝ] ℝ)) (C := 0)
    (fun t ht ↦ ((hderiv t ht).hasFDerivAt.hasFDerivWithinAt.congr_fderiv (by ext; simp)))
    (fun _ _ ↦ by simp) (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs)
  simp only [zero_apply, sub_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at hbound
  change r s - (1 - μ) * Real.sqrt (f (θ s) + c) =
      r 0 - (1 - μ) * Real.sqrt (f (θ 0) + c) at hbound
  linarith

/-- Positive lower bound on `r(s)` for the continuous-time AEGDM ODE (Section 6, line 1093):
if `0 ≤ μ ≤ 1` and `∀ y, F_min ≤ √(f y + c)`, then `F_min ≤ r s`. -/
theorem aegdm_ode_energy_ge {H : Type*} {f : H → ℝ} {c μ s F_min : ℝ} (hs : 0 ≤ s)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {θ : ℝ → H} {r : ℝ → ℝ} (hr0 : r 0 = Real.sqrt (f (θ 0) + c))
    (hderiv : ∀ t ∈ Icc (0 : ℝ) s,
      HasDerivAt (fun u ↦ r u - (1 - μ) * Real.sqrt (f (θ u) + c)) 0 t)
    (hF_min : ∀ y, F_min ≤ Real.sqrt (f y + c)) :
    F_min ≤ r s := by
  rw [aegdm_ode_energy_eq hs hr0 hderiv]
  nlinarith [hF_min (θ s), hF_min (θ 0)]

/-- Generic diagonal-preconditioned optimization step Eq. (H.1) (Appendix H):
`θ_{t+1} = θ_t - η (A_t^{-1} ⊙ m_{t+1})`. -/
@[nolint defsWithUnderscore]
noncomputable def genericDiagStep {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (diagInvA mNext : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  θ - η • hadamardMul diagInvA mNext

/-- Definitional unfolding of `genericDiagStep`. -/
theorem genericDiagStep_def {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (diagInvA mNext : EuclideanSpace ℝ (Fin n)) :
    genericDiagStep θ η diagInvA mNext = θ - η • hadamardMul diagInvA mNext := by rfl

@[simp, grind =]
theorem genericDiagStep_apply {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (diagInvA mNext : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    genericDiagStep θ η diagInvA mNext i = θ i - η * (diagInvA i * mNext i) := by rfl

/-- Alignment between `aegdmStep` (Eq. (3.3)) and `genericDiagStep` (Eq. (H.1)):
`aegdmStep` realizes `genericDiagStep` with diagonal inverse metric `A_t^{-1} = 2 r_{t+1}`
(noting the factor-of-2 convention compared with Table 2). -/
theorem aegdmStep_theta_eq_genericDiagStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (η μ c : ℝ) (st : AEGDMState n) :
    (aegdmStep f η μ c st).theta =
      genericDiagStep st.theta η ((2 : ℝ) • (aegdmStep f η μ c st).energy)
        (aegdmStep f η μ c st).momentum := by
  ext i
  simp only [aegdmStep_theta, genericDiagStep_apply, PiLp.smul_apply, smul_eq_mul]
  ring

end ContinuousODEAndFramework

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Non-vacuity witness: a single AEGDM step from `!₂[1, -2]` on `f(θ) = ‖θ‖^2` with
`aegdmDefaultParams` decreases energy strictly in both coordinates and gives nonzero motion. -/
theorem aegdmStep_nontrivial_fin2 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ ‖θ‖ ^ 2
    let θ₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, -2]
    let st₀ := AEGDMState.init θ₀ (Real.sqrt (f θ₀ + aegdmDefaultParams.shift))
    let st₁ := aegdmStep f aegdmDefaultParams.lr aegdmDefaultParams.momentum
      aegdmDefaultParams.shift st₀
    0 < st₁.energy 0 ∧ st₁.energy 0 < st₀.energy 0 ∧
      0 < st₁.energy 1 ∧ st₁.energy 1 < st₀.energy 1 ∧
      st₁.theta ≠ θ₀ := by
  intro f θ₀ st₀ st₁
  have hf_grad : ∀ θ : EuclideanSpace ℝ (Fin 2), gradient f θ = (2 : ℝ) • θ := fun θ ↦ by
    have hg : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) ((2 : ℝ) • θ) θ := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (hasStrictFDerivAt_norm_sq θ).hasFDerivAt.congr_fderiv ?_
      ext v
      simp
    exact hg.gradient
  have hθ₀_norm : ‖θ₀‖ ^ 2 = 5 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [θ₀]
  have hf0 : f θ₀ + aegdmDefaultParams.shift = 6 := by
    dsimp [f]; rw [hθ₀_norm]; norm_num
  have hgrad0 : gradient f θ₀ 0 = 2 ∧ gradient f θ₀ 1 = -4 := by
    rw [hf_grad θ₀]
    norm_num [θ₀]
  have hv0 : transformedGrad f aegdmDefaultParams.shift θ₀ 0 ≠ 0 := by
    rw [transformedGrad_apply, hf0, hgrad0.1]
    positivity
  have hv1 : transformedGrad f aegdmDefaultParams.shift θ₀ 1 ≠ 0 := by
    rw [transformedGrad_apply, hf0, hgrad0.2]
    norm_num
  have hpos0 : 0 < st₁.energy 0 := by
    simpa [st₁, st₀] using
      aegdm_energy_pos (fun _ ↦ f) aegdmDefaultParams_isAdmissible.lr_pos.le
        aegdmDefaultParams.momentum aegdmDefaultParams.shift (by rw [hf0]; norm_num) 1 0
  have hpos1 : 0 < st₁.energy 1 := by
    simpa [st₁, st₀] using
      aegdm_energy_pos (fun _ ↦ f) aegdmDefaultParams_isAdmissible.lr_pos.le
        aegdmDefaultParams.momentum aegdmDefaultParams.shift (by rw [hf0]; norm_num) 1 1
  have hlt0 : st₁.energy 0 < st₀.energy 0 := by
    simpa [st₁, st₀] using
      (aegdm_energy_succ_lt_iff (fun _ ↦ f) aegdmDefaultParams_isAdmissible.lr_pos
        aegdmDefaultParams.momentum aegdmDefaultParams.shift (by rw [hf0]; norm_num) 0 0).mpr hv0
  have hlt1 : st₁.energy 1 < st₀.energy 1 := by
    simpa [st₁, st₀] using
      (aegdm_energy_succ_lt_iff (fun _ ↦ f) aegdmDefaultParams_isAdmissible.lr_pos
        aegdmDefaultParams.momentum aegdmDefaultParams.shift (by rw [hf0]; norm_num) 0 1).mpr hv1
  have hne : st₁.theta ≠ θ₀ := by
    intro heq
    have hc : st₁.theta 0 = θ₀ 0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq
    have hstep0 : st₁.theta 0 = θ₀ 0 - 2 * aegdmDefaultParams.lr * st₁.energy 0 *
        transformedGrad f aegdmDefaultParams.shift θ₀ 0 := by
      simp [st₁, st₀]
    rw [hstep0, sub_eq_self] at hc
    have hmul : 2 * aegdmDefaultParams.lr * st₁.energy 0 *
        transformedGrad f aegdmDefaultParams.shift θ₀ 0 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero aegdmDefaultParams_isAdmissible.lr_pos.ne')
        hpos0.ne') hv0
    exact hmul hc
  exact ⟨hpos0, hlt0, hpos1, hlt1, hne⟩

end Witness

end Papers.arxiv_2203_12191
