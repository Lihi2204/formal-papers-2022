module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armand Jordana, Bilal Hammoud, Justin
   Carpentier, Ludovic Righetti, "Stagewise Newton Method for Dynamic Game Control with
   Imperfect State Observation", arXiv:2206.11341 (v1), https://arxiv.org/abs/2206.11341v1, DOI:
   https://doi.org/10.1109/LCSYS.2022.3184657. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11341.StagewiseNewton
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Planar Quadrotor Benchmark and Errata Counterexamples

Provides the concrete planar quadrotor domain instantiation (`experiments.tex:5-54`) and
compiling counterexamples for `README.md#formalization-notes` Items 1–3 of Armand Jordana, Bilal
Hammoud, Justin
Carpentier, and Ludovic Righetti, *Stagewise Newton Method for Dynamic Game Control with
Imperfect State Observation* (`arXiv:2206.11341v1`) (the linear-quadratic and cooperative
dynamic game witnesses are formalized in `GameWitnesses.lean`):

1. **Planar Quadrotor Model (`experiments.tex:5-54`)**: exact continuous-time 6-state planar
   quadrotor ODE, 4th-order Runge-Kutta discretization (`dt = 0.05`), position-and-angle
   measurement projection, exponential obstacle plus quadratic tracking stage/terminal costs,
   `C^2` smoothness (under nonzero mass/inertia guards `m ≠ 0`, `J ≠ 0`), vanishing dynamics defect
   at hover equilibrium `(x_⋆, \bar{u})`, and positive definiteness of `P_0, Q, R`.
2. **Compiling Counterexamples for `README.md#formalization-notes` Items 1–3**:
   - Item 1 (`method.tex:42-51`): sign discrepancy in Equation `(6)` (`∇² J p = ∇ J` vs
     `∇² J p = -∇ J`), exhibiting a 1D quadratic game where the misprinted equation produces
     an ascent direction on both `J` and the merit function `f_M`.
   - Item 2 (`method.tex:89`): terminal Hessian `V_T = ℓ_T^{xx}` vs `termHessXXAug` when
     `t = T = 1` and `h_1` is nonlinear, exhibiting a full `T = 1, t = 1` game satisfying
     `StagewiseNonsingular` where `stagewiseNewtonStep` yields `px_1 = ![-1]` solving
     `IsNewtonLinearSystemSolution`, whereas the unaugmented `V_T = termHessXX = 0` in
     `couplingStateStep` yields `px_1^{mis} = ![1]` failing `IsNewtonLinearSystemSolution`.
   - Item 3 (`method.tex:99`): past-state row count `(t - 1) n_x` vs `t n_x` when `t = 1`.

## Source correspondence

- `experiments.tex:5-54`:
  `quadrotorContDynamics`, `quadrotorStepRK4`, `quadrotorMeas`, `quadrotorStageCost`,
  `quadrotorTermCost`, `quadrotor_stateDefect_hover_eq_zero`.
- `method.tex:42-51, 89, 99` (`README.md#formalization-notes` counterexamples):
  `err1_misprint_counterexample`, `err2_terminal_hessian_counterexample`,
  `err3_past_state_row_count_counterexample`.
-/

public section

open Filter Finset Matrix
open scoped Matrix Topology ContDiff

namespace Papers.arxiv_2206_11341

section Helpers

private lemma posDef_diagonal_pos {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp), fun x hx ↦ ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal]
  have hex : ∃ i, x i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hterm : ∀ i : Fin n, x i * (d i * x i) = d i * (x i) ^ 2 := fun i ↦ by ring
  simp_rw [hterm]
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hd i).le (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hd i₀) (sq_pos_of_ne_zero hi₀)⟩

private noncomputable def matCLM {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap A.mulVecLin

@[simp]
private lemma matCLM_apply {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    matCLM A x = A *ᵥ x := rfl

private lemma contDiff_mulVec_add {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    ContDiff ℝ 2 (fun x : Fin n → ℝ ↦ A *ᵥ x + b) :=
  ((matCLM A).contDiff.of_le le_top).add contDiff_const

private lemma hasFDerivAt_mulVec_add {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ A *ᵥ y + b) (matCLM A) x :=
  (matCLM A).hasFDerivAt.add_const b

private lemma vecJac_mulVec_add {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) :
    vecJac (fun y : Fin n → ℝ ↦ A *ᵥ y + b) x = A := by
  ext i j
  rw [vecJac_def, stdMatrix_def, Matrix.of_apply, (hasFDerivAt_mulVec_add A b x).fderiv]
  simp [mulVec, dotProduct, Pi.single_apply]

private lemma sndFDeriv_mulVec_add_eq_zero {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) (v w : Fin n → ℝ) :
    fderiv ℝ (fun y₁ ↦ fderiv ℝ (fun y₂ : Fin n → ℝ ↦ A *ᵥ y₂ + b) y₁ w) x v = 0 := by
  have hconst : (fun y₁ : Fin n → ℝ ↦ fderiv ℝ (fun y₂ : Fin n → ℝ ↦ A *ᵥ y₂ + b) y₁ w) =
      fun _ ↦ A *ᵥ w := by
    ext y₁; rw [(hasFDerivAt_mulVec_add A b y₁).fderiv]; rfl
  rw [hconst, fderiv_const_apply]; simp

private noncomputable def rowDotCLM {n : ℕ} (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ v ⬝ᵥ w
      map_add' := fun w₁ w₂ ↦ dotProduct_add v w₁ w₂
      map_smul' := fun c w ↦ by simp [dotProduct_smul] }

@[simp]
private lemma rowDotCLM_apply {n : ℕ} (v w : Fin n → ℝ) :
    rowDotCLM v w = v ⬝ᵥ w := rfl

private lemma contDiff_halfQuadForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ 2 (fun x : Fin n → ℝ ↦ (1 / 2 : ℝ) * (x ⬝ᵥ (M *ᵥ x))) := by
  have hform : (fun x : Fin n → ℝ ↦ (1 / 2 : ℝ) * (x ⬝ᵥ (M *ᵥ x))) =
      fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin n, x i * ∑ j : Fin n, M i j * x j := rfl
  rw [hform]
  refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_)
  refine (contDiff_pi.mp contDiff_id i).mul (ContDiff.sum fun j _ ↦ ?_)
  exact contDiff_const.mul (contDiff_pi.mp contDiff_id j)

private lemma hasFDerivAt_halfQuadForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm)
    (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (M *ᵥ y)))
      (rowDotCLM (M *ᵥ x)) x := by
  have hcoord : ∀ i : Fin n, HasFDerivAt (fun y : Fin n → ℝ ↦ y i)
      (rowDotCLM (Pi.single i 1)) x := fun i ↦ by
    have heq : (fun y : Fin n → ℝ ↦ y i) = fun y ↦ rowDotCLM (Pi.single i 1) y := by
      ext y; simp [dotProduct, Pi.single_apply]
    rw [heq]
    exact (rowDotCLM (Pi.single i 1)).hasFDerivAt
  have hrow : ∀ i : Fin n, HasFDerivAt (fun y : Fin n → ℝ ↦ (M *ᵥ y) i)
      (rowDotCLM (M.row i)) x := fun i ↦ by
    have heq : (fun y : Fin n → ℝ ↦ (M *ᵥ y) i) = fun y ↦ rowDotCLM (M.row i) y := rfl
    rw [heq]
    exact (rowDotCLM (M.row i)).hasFDerivAt
  have hsum : HasFDerivAt (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i * (M *ᵥ y) i)
      (∑ i : Fin n, (x i • rowDotCLM (M.row i) + (M *ᵥ x) i • rowDotCLM (Pi.single i 1))) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (hcoord i).mul (hrow i)
  have hscaled := hsum.const_mul (1 / 2 : ℝ)
  have hfun : (fun y : Fin n → ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin n, y i * (M *ᵥ y) i) =
      fun y : Fin n → ℝ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (M *ᵥ y)) := rfl
  rw [hfun] at hscaled
  refine hscaled.congr_fderiv ?_
  ext v
  simp only [smul_apply, sum_apply, add_apply, rowDotCLM_apply, smul_eq_mul,
    dotProduct, mulVec, Matrix.row_apply, Pi.single_apply, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_add_distrib]
  have hsym : ∑ i : Fin n, x i * ∑ j : Fin n, M i j * v j =
      ∑ i : Fin n, (∑ j : Fin n, M i j * x j) * v i := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hM.apply j i]
    ring
  rw [hsym]
  ring

private lemma vecGrad_halfQuadForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm)
    (x : Fin n → ℝ) :
    vecGrad (fun y : Fin n → ℝ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (M *ᵥ y))) x = M *ᵥ x := by
  ext i
  rw [vecGrad_def, (hasFDerivAt_halfQuadForm M hM x).fderiv]
  simp [dotProduct, Pi.single_apply]

private lemma selfHess_halfQuadForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm)
    (x : Fin n → ℝ) :
    selfHess (fun y : Fin n → ℝ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (M *ᵥ y))) x = M := by
  ext a b
  rw [selfHess_def, Matrix.of_apply]
  have h1 : (fun y : Fin n → ℝ ↦
      fderiv ℝ (fun z : Fin n → ℝ ↦ (1 / 2 : ℝ) * (z ⬝ᵥ (M *ᵥ z))) y (Pi.single b 1)) =
      fun y ↦ rowDotCLM (M.row b) y := by
    ext y
    rw [(hasFDerivAt_halfQuadForm M hM y).fderiv]
    simp [dotProduct, mulVec, Pi.single_apply, mul_comm]
  rw [h1, (rowDotCLM (M.row b)).hasFDerivAt.fderiv]
  simp only [rowDotCLM_apply, dotProduct, Matrix.row_apply, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact (hM.apply b a).symm

private lemma crossHess_separable_eq_zero {n p : ℕ}
    (g₁ : (Fin n → ℝ) → ℝ) (g₂ : (Fin p → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin p → ℝ) :
    crossHess (fun y z ↦ g₁ y + g₂ z) x u = 0 := by
  ext a b
  rw [crossHess_def, Matrix.of_apply]
  have h1 : (fun y : Fin n → ℝ ↦ fderiv ℝ (fun z : Fin p → ℝ ↦ g₁ y + g₂ z) u (Pi.single b 1)) =
      fun _ ↦ fderiv ℝ g₂ u (Pi.single b 1) := by
    ext y
    rw [fderiv_const_add]
  rw [h1, fderiv_const_apply]; simp

private lemma contDiff_fin6_of_coords {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f0 f1 f2 f3 f4 f5 : E → ℝ)
    (h0 : ContDiff ℝ 2 f0) (h1 : ContDiff ℝ 2 f1) (h2 : ContDiff ℝ 2 f2)
    (h3 : ContDiff ℝ 2 f3) (h4 : ContDiff ℝ 2 f4) (h5 : ContDiff ℝ 2 f5) :
    ContDiff ℝ 2 (fun p : E ↦ ![f0 p, f1 p, f2 p, f3 p, f4 p, f5 p]) := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> assumption

end Helpers

section PlanarQuadrotorModel

/-- Integration time step `dt = 0.05` (`experiments.tex:21`). -/
noncomputable def quadrotorDt : ℝ := 1 / 20

/-- Total discrete horizon `T = 60` (`experiments.tex:21`). -/
def quadrotorHorizon : ℕ := 60

/-- Continuous-time planar quadrotor dynamics (`experiments.tex:8-12`) on state
`x = (p_x, p_y, θ, \dot{p}_x, \dot{p}_y, \dot{θ})^T ∈ ℝ^6` and rotor thrusts `u = (u_1, u_2)^T`. -/
noncomputable def quadrotorContDynamics (m J r g : ℝ)
    (x : Fin 6 → ℝ) (u : Fin 2 → ℝ) : Fin 6 → ℝ :=
  ![x 3, x 4, x 5,
    -(u 0 + u 1) * Real.sin (x 2) / m,
    (u 0 + u 1) * Real.cos (x 2) / m - g,
    r * (u 0 - u 1) / J]

/-- Fourth-order Runge-Kutta discrete step (`experiments.tex:21`) for the planar quadrotor. -/
noncomputable def quadrotorStepRK4 (m J r g dt : ℝ)
    (x : Fin 6 → ℝ) (u : Fin 2 → ℝ) : Fin 6 → ℝ :=
  let fc := quadrotorContDynamics m J r g
  let k1 := fc x u
  let k2 := fc (x + (dt / 2) • k1) u
  let k3 := fc (x + (dt / 2) • k2) u
  let k4 := fc (x + dt • k3) u
  x + (dt / 6) • (k1 + (2 : ℝ) • k2 + (2 : ℝ) • k3 + k4)

/-- Discrete-time dynamics sequence `f_k(x, u)` for the planar quadrotor. -/
noncomputable def quadrotorDynamics (m J r g dt : ℝ) :
    ℕ → (Fin 6 → ℝ) → (Fin 2 → ℝ) → (Fin 6 → ℝ) :=
  fun _ x u ↦ quadrotorStepRK4 m J r g dt x u

/-- Position and orientation measurement map `h(x) = (p_x, p_y, θ)^T` (`experiments.tex:21`). -/
def quadrotorMeas (x : Fin 6 → ℝ) : Fin 3 → ℝ :=
  ![x 0, x 1, x 2]

/-- Time-invariant measurement sequence `h_k(x) = h(x)` for the planar quadrotor. -/
def quadrotorMeasSeq : ℕ → (Fin 6 → ℝ) → (Fin 3 → ℝ) :=
  fun _ ↦ quadrotorMeas

/-- Hover rotor thrust control `\bar{u} = (mg / 2, mg / 2)^T` (`experiments.tex:21`). -/
noncomputable def quadrotorHoverControl (m g : ℝ) : Fin 2 → ℝ :=
  ![m * g / 2, m * g / 2]

/-- Target equilibrium state `x_⋆ = (2, 0, 0, 0, 0, 0)^T` (`experiments.tex:21`). -/
def quadrotorTargetState : Fin 6 → ℝ :=
  ![2, 0, 0, 0, 0, 0]

/-- Initial prior state estimate `\hat{x}_0 = 0` (`experiments.tex:22`). -/
def quadrotorInitialState : Fin 6 → ℝ := 0

/-- Diagonal state cost weight `L = diag(100, 100, 100, 1, 1, 1)` (`experiments.tex:21`). -/
def quadrotorCostStateWeight : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal ![100, 100, 100, 1, 1, 1]

/-- Stage cost `ℓ_k(x_k, u_k)` with exponential obstacle penalty and quadratic tracking
(`experiments.tex:16-17`). -/
noncomputable def quadrotorStageCost (m g : ℝ) (_k : ℕ)
    (x : Fin 6 → ℝ) (u : Fin 2 → ℝ) : ℝ :=
  (3 / 10 : ℝ) * Real.exp (-10 * (x 0 - 1) ^ 2 - (1 / 2 : ℝ) * (x 1 + 1 / 10 : ℝ) ^ 2) +
    (1 / 200 : ℝ) * ((u - quadrotorHoverControl m g) ⬝ᵥ (u - quadrotorHoverControl m g)) +
    (1 / 20 : ℝ) *
      ((x - quadrotorTargetState) ⬝ᵥ (quadrotorCostStateWeight *ᵥ (x - quadrotorTargetState)))

/-- Terminal cost `ℓ_T(x_T) = (x_T - x_⋆)^T L (x_T - x_⋆)` (`experiments.tex:18`). -/
noncomputable def quadrotorTermCost (x : Fin 6 → ℝ) : ℝ :=
  (x - quadrotorTargetState) ⬝ᵥ (quadrotorCostStateWeight *ᵥ (x - quadrotorTargetState))

/-- Initial state covariance `P_0 = 10^{-5} I_6` (`experiments.tex:22`). -/
noncomputable def quadrotorP0 : Matrix (Fin 6) (Fin 6) ℝ :=
  (1 / 100000 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ)

/-- Process noise covariance `Q_k = 10^{-5} I_6` (`experiments.tex:22`). -/
noncomputable def quadrotorQ : ℕ → Matrix (Fin 6) (Fin 6) ℝ :=
  fun _ ↦ (1 / 100000 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ)

/-- Measurement noise covariance `R_k = 10^{-4} diag(1, 1, 0.01)` (`experiments.tex:22`). -/
noncomputable def quadrotorR : ℕ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun _ ↦ (1 / 10000 : ℝ) • Matrix.diagonal ![1, 1, 1 / 100]

/-- `quadrotorContDynamics` is `C^2` smooth on `(Fin 6 → ℝ) × (Fin 2 → ℝ)`. -/
theorem quadrotorContDynamics_contDiff (m J r g : ℝ) (_hm : m ≠ 0) (_hJ : J ≠ 0) :
    ContDiff ℝ 2 (fun p : (Fin 6 → ℝ) × (Fin 2 → ℝ) ↦ quadrotorContDynamics m J r g p.1 p.2) := by
  have hx : ∀ i : Fin 6, ContDiff ℝ 2 (fun p : (Fin 6 → ℝ) × (Fin 2 → ℝ) ↦ p.1 i) :=
    fun i ↦ (contDiff_pi.mp contDiff_id i).comp contDiff_fst
  have hu : ∀ i : Fin 2, ContDiff ℝ 2 (fun p : (Fin 6 → ℝ) × (Fin 2 → ℝ) ↦ p.2 i) :=
    fun i ↦ (contDiff_pi.mp contDiff_id i).comp contDiff_snd
  refine contDiff_fin6_of_coords _ _ _ _ _ _ (hx 3) (hx 4) (hx 5) ?_ ?_ ?_
  · have hsin : ContDiff ℝ 2 (fun p : (Fin 6 → ℝ) × (Fin 2 → ℝ) ↦ Real.sin (p.1 2)) :=
      (Real.contDiff_sin.of_le le_top).comp (hx 2)
    exact ((((hu 0).add (hu 1)).neg.mul hsin).div_const m)
  · have hcos : ContDiff ℝ 2 (fun p : (Fin 6 → ℝ) × (Fin 2 → ℝ) ↦ Real.cos (p.1 2)) :=
      (Real.contDiff_cos.of_le le_top).comp (hx 2)
    exact ((((hu 0).add (hu 1)).mul hcos).div_const m).sub contDiff_const
  · exact (contDiff_const.mul ((hu 0).sub (hu 1))).div_const J

/-- `quadrotorStepRK4` is `C^2` smooth on `(Fin 6 → ℝ) × (Fin 2 → ℝ)`. -/
theorem quadrotorStepRK4_contDiff (m J r g dt : ℝ) (hm : m ≠ 0) (hJ : J ≠ 0) :
    ContDiff ℝ 2 (fun p : (Fin 6 → ℝ) × (Fin 2 → ℝ) ↦ quadrotorStepRK4 m J r g dt p.1 p.2) := by
  have hfc := quadrotorContDynamics_contDiff m J r g hm hJ
  have hk1 : ContDiff ℝ 2 (fun p : (Fin 6 → ℝ) × (Fin 2 → ℝ) ↦
      quadrotorContDynamics m J r g p.1 p.2) := hfc
  have hk2 : ContDiff ℝ 2 (fun p : (Fin 6 → ℝ) × (Fin 2 → ℝ) ↦
      quadrotorContDynamics m J r g (p.1 + (dt / 2) • quadrotorContDynamics m J r g p.1 p.2)
        p.2) :=
    hfc.comp ((contDiff_fst.add ((contDiff_const (c := dt / 2)).smul hk1)).prodMk contDiff_snd)
  have hk3 : ContDiff ℝ 2 (fun p : (Fin 6 → ℝ) × (Fin 2 → ℝ) ↦
      quadrotorContDynamics m J r g
        (p.1 + (dt / 2) • quadrotorContDynamics m J r g
          (p.1 + (dt / 2) • quadrotorContDynamics m J r g p.1 p.2) p.2) p.2) :=
    hfc.comp ((contDiff_fst.add ((contDiff_const (c := dt / 2)).smul hk2)).prodMk contDiff_snd)
  have hk4 : ContDiff ℝ 2 (fun p : (Fin 6 → ℝ) × (Fin 2 → ℝ) ↦
      quadrotorContDynamics m J r g
        (p.1 + dt • quadrotorContDynamics m J r g
          (p.1 + (dt / 2) • quadrotorContDynamics m J r g
            (p.1 + (dt / 2) • quadrotorContDynamics m J r g p.1 p.2) p.2) p.2) p.2) :=
    hfc.comp ((contDiff_fst.add ((contDiff_const (c := dt)).smul hk3)).prodMk contDiff_snd)
  exact contDiff_fst.add
    ((contDiff_const (c := dt / 6)).smul
      (((hk1.add ((contDiff_const (c := (2 : ℝ))).smul hk2)).add
        ((contDiff_const (c := (2 : ℝ))).smul hk3)).add hk4))

/-- `quadrotorDynamics` is `C^2` smooth at every stage `k`. -/
theorem quadrotorDynamics_contDiff (m J r g dt : ℝ) (hm : m ≠ 0) (hJ : J ≠ 0) (k : ℕ) :
    ContDiff ℝ 2 (fun p : (Fin 6 → ℝ) × (Fin 2 → ℝ) ↦ quadrotorDynamics m J r g dt k p.1 p.2) :=
  quadrotorStepRK4_contDiff m J r g dt hm hJ

/-- `quadrotorMeas` is `C^2` smooth on `Fin 6 → ℝ`. -/
theorem quadrotorMeas_contDiff : ContDiff ℝ 2 quadrotorMeas := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_pi.mp contDiff_id 0
  · exact contDiff_pi.mp contDiff_id 1
  · exact contDiff_pi.mp contDiff_id 2

/-- `quadrotorStageCost` is `C^2` smooth on `(Fin 6 → ℝ) × (Fin 2 → ℝ)`. -/
theorem quadrotorStageCost_contDiff (m g : ℝ) (k : ℕ) :
    ContDiff ℝ 2 (fun p : (Fin 6 → ℝ) × (Fin 2 → ℝ) ↦ quadrotorStageCost m g k p.1 p.2) := by
  have hx : ∀ i : Fin 6, ContDiff ℝ 2 (fun p : (Fin 6 → ℝ) × (Fin 2 → ℝ) ↦ p.1 i) :=
    fun i ↦ (contDiff_pi.mp contDiff_id i).comp contDiff_fst
  have hu : ∀ i : Fin 2, ContDiff ℝ 2 (fun p : (Fin 6 → ℝ) × (Fin 2 → ℝ) ↦ p.2 i) :=
    fun i ↦ (contDiff_pi.mp contDiff_id i).comp contDiff_snd
  have hexp : ContDiff ℝ 2 (fun p : (Fin 6 → ℝ) × (Fin 2 → ℝ) ↦
      (3 / 10 : ℝ) *
        Real.exp (-10 * (p.1 0 - 1) ^ 2 - (1 / 2 : ℝ) * (p.1 1 + 1 / 10 : ℝ) ^ 2)) := by
    refine contDiff_const.mul ((Real.contDiff_exp.of_le le_top).comp ?_)
    exact (contDiff_const.mul ((hx 0).sub contDiff_const |>.pow 2)).sub
      (contDiff_const.mul ((hx 1).add contDiff_const |>.pow 2))
  have hctrl : ContDiff ℝ 2 (fun p : (Fin 6 → ℝ) × (Fin 2 → ℝ) ↦
      (1 / 200 : ℝ) *
        ((p.2 - quadrotorHoverControl m g) ⬝ᵥ (p.2 - quadrotorHoverControl m g))) := by
    refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_)
    exact ((hu i).sub contDiff_const).mul ((hu i).sub contDiff_const)
  have hstate : ContDiff ℝ 2 (fun p : (Fin 6 → ℝ) × (Fin 2 → ℝ) ↦
      (1 / 20 : ℝ) *
        ((p.1 - quadrotorTargetState) ⬝ᵥ
          (quadrotorCostStateWeight *ᵥ (p.1 - quadrotorTargetState)))) := by
    refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_)
    refine ((hx i).sub contDiff_const).mul ?_
    change ContDiff ℝ 2 (fun p : (Fin 6 → ℝ) × (Fin 2 → ℝ) ↦
      ∑ j : Fin 6, quadrotorCostStateWeight i j * (p.1 j - quadrotorTargetState j))
    exact ContDiff.sum fun j _ ↦ contDiff_const.mul ((hx j).sub contDiff_const)
  exact (hexp.add hctrl).add hstate

/-- `quadrotorTermCost` is `C^2` smooth on `Fin 6 → ℝ`. -/
theorem quadrotorTermCost_contDiff : ContDiff ℝ 2 quadrotorTermCost := by
  have hx : ∀ i : Fin 6, ContDiff ℝ 2 (fun x : Fin 6 → ℝ ↦ x i) :=
    fun i ↦ contDiff_pi.mp contDiff_id i
  have hterm : ∀ i j : Fin 6, ContDiff ℝ 2 (fun x : Fin 6 → ℝ ↦
      (x i - quadrotorTargetState i) *
        (quadrotorCostStateWeight i j * (x j - quadrotorTargetState j))) := fun i j ↦
    ((hx i).sub contDiff_const).mul (contDiff_const.mul ((hx j).sub contDiff_const))
  have hsum : ContDiff ℝ 2 (fun x : Fin 6 → ℝ ↦ ∑ i : Fin 6, ∑ j : Fin 6,
      (x i - quadrotorTargetState i) *
        (quadrotorCostStateWeight i j * (x j - quadrotorTargetState j))) :=
    ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ hterm i j
  convert hsum using 1; ext x
  simp [quadrotorTermCost, dotProduct, mulVec, Finset.mul_sum]

/-- Continuous-time vector field vanishes at hover equilibrium `(x_⋆, \bar{u})`. -/
theorem quadrotorContDynamics_hover_eq_zero {m J r g : ℝ} (hm : m ≠ 0) (_hJ : J ≠ 0) :
    quadrotorContDynamics m J r g quadrotorTargetState (quadrotorHoverControl m g) = 0 := by
  ext i
  fin_cases i
  · simp [quadrotorContDynamics, quadrotorTargetState]
  · simp [quadrotorContDynamics, quadrotorTargetState]
  · simp [quadrotorContDynamics, quadrotorTargetState]
  · simp [quadrotorContDynamics, quadrotorTargetState]
  · simp [quadrotorContDynamics, quadrotorTargetState, quadrotorHoverControl, Fin.isValue]
    field_simp
    linarith
  · simp [quadrotorContDynamics, quadrotorTargetState, quadrotorHoverControl, Fin.isValue]

/-- RK4 discrete step fixes the hover equilibrium `(x_⋆, \bar{u})`. -/
theorem quadrotorStepRK4_hover_eq {m J r g dt : ℝ} (hm : m ≠ 0) (hJ : J ≠ 0) :
    quadrotorStepRK4 m J r g dt quadrotorTargetState (quadrotorHoverControl m g) =
      quadrotorTargetState := by
  have hk0 := quadrotorContDynamics_hover_eq_zero (r := r) (g := g) hm hJ
  simp [quadrotorStepRK4, hk0]

/-- Discrete-time dynamics defect vanishes along the stationary hover trajectory
`(x_⋆, \bar{u})`. -/
theorem quadrotor_stateDefect_hover_eq_zero {m J r g dt : ℝ} (hm : m ≠ 0) (hJ : J ≠ 0) (k : ℕ) :
    stateDefect (quadrotorDynamics m J r g dt)
      (fun _ ↦ quadrotorTargetState) (fun _ ↦ quadrotorHoverControl m g) k = 0 := by
  rw [stateDefect_def]
  simp [quadrotorDynamics, quadrotorStepRK4_hover_eq (dt := dt) hm hJ]

/-- `quadrotorP0 = 10^{-5} I_6` is symmetric positive definite (`Matrix.PosDef`). -/
theorem quadrotorP0_posDef : quadrotorP0.PosDef := by
  have hdiag : quadrotorP0 = Matrix.diagonal (fun _ : Fin 6 ↦ (1 / 100000 : ℝ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [quadrotorP0]
  rw [hdiag]
  exact posDef_diagonal_pos _ fun _ ↦ by norm_num

/-- `quadrotorQ j = 10^{-5} I_6` is symmetric positive definite (`Matrix.PosDef`). -/
theorem quadrotorQ_posDef (j : ℕ) : (quadrotorQ j).PosDef :=
  quadrotorP0_posDef

/-- `quadrotorR j = 10^{-4} diag(1, 1, 0.01)` is symmetric positive definite (`Matrix.PosDef`). -/
theorem quadrotorR_posDef (j : ℕ) : (quadrotorR j).PosDef := by
  have hdiag : quadrotorR j =
      Matrix.diagonal ![(1 / 10000 : ℝ), 1 / 10000, 1 / 1000000] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [quadrotorR]; norm_num
  rw [hdiag]
  refine posDef_diagonal_pos _ fun i ↦ ?_
  fin_cases i <;> norm_num

end PlanarQuadrotorModel

section ErrataCounterexamples

/-- Zero dynamics `f_k(x, u) = 0` for the Erratum 1 counterexample (`T = 1, t = 0`). -/
def err1_f : ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ _ ↦ 0

/-- Zero measurement map `h_k(x) = 0` for the Erratum 1 counterexample. -/
def err1_h : ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ ↦ 0

/-- Quadratic control cost `ℓ_k(x, u) = (1 / 2) u_0^2` for the Erratum 1 counterexample. -/
noncomputable def err1_ℓ : ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun _ _ u ↦ (1 / 2 : ℝ) * (u 0) ^ 2

/-- Zero terminal cost `ℓ_T(x) = 0` for the Erratum 1 counterexample. -/
def err1_ℓT : (Fin 1 → ℝ) → ℝ := fun _ ↦ 0

/-- Prior mean `\hat{x}_0 = (1)` for the Erratum 1 counterexample. -/
def err1_xHat0 : Fin 1 → ℝ := ![1]

/-- Past control sequence `u_{past} = 0` for the Erratum 1 counterexample. -/
def err1_uPast : ℕ → (Fin 1 → ℝ) := fun _ ↦ 0

/-- Measurement sequence `y_{meas} = 0` for the Erratum 1 counterexample. -/
def err1_yMeas : ℕ → (Fin 1 → ℝ) := fun _ ↦ 0

/-- Initial covariance `P = I_1` for the Erratum 1 counterexample. -/
def err1_P : Matrix (Fin 1) (Fin 1) ℝ := !![1]

/-- Process noise covariance `Q_k = I_1` for the Erratum 1 counterexample. -/
def err1_Q : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ !![1]

/-- Measurement noise covariance `R_k = I_1` for the Erratum 1 counterexample. -/
def err1_R : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ !![1]

/-- Non-stationary nominal trajectory `z_0 = (x_0 = 0, x_1 = 1, u_0 = 2)` for Erratum 1. -/
noncomputable def err1_z0 : TrajectoryVec 1 0 1 1 :=
  packTraj ![0, ![1]] ![![2]]

/-- True Newton step `p_{true} = (1, -1, -2)` solving `∇² J(z_0) p = -∇ J(z_0)`. -/
noncomputable def err1_pTrue : TrajectoryVec 1 0 1 1 :=
  packTraj ![![1], ![-1]] ![![-2]]

/-- Misprinted step `p_{err} = (-1, 1, 2)` solving Equation `(6)` `∇² J(z_0) p = +∇ J(z_0)`. -/
noncomputable def err1_pMisprint : TrajectoryVec 1 0 1 1 :=
  packTraj ![![-1], ![1]] ![![2]]

/-- Merit function `f_M(z) = (1 / 2) ‖∇ J(z)‖^2` (`method.tex:190`) for the Erratum 1 instance. -/
noncomputable def err1_merit (z : TrajectoryVec 1 0 1 1) : ℝ :=
  let x : ℕ → Fin 1 → ℝ := fun k ↦ if hk : k < 2 then unpackState z ⟨k, hk⟩ else 0
  let u : ℕ → Fin 1 → ℝ :=
    combineControl 0 err1_uPast (fun j ↦ if hj : j < 1 then unpackControl z ⟨j, hj⟩ else 0)
  (1 / 2 : ℝ) *
      (∑ k : Fin 2,
        blockGradX 1 0 1 err1_f err1_h err1_ℓ err1_ℓT err1_xHat0 err1_yMeas err1_P err1_Q err1_R
          x u k.val ⬝ᵥ
        blockGradX 1 0 1 err1_f err1_h err1_ℓ err1_ℓT err1_xHat0 err1_yMeas err1_P err1_Q err1_R
          x u k.val) +
    (1 / 2 : ℝ) *
      (∑ m : Fin 1,
        blockGradU 1 err1_f err1_ℓ err1_Q x u m.val ⬝ᵥ
        blockGradU 1 err1_f err1_ℓ err1_Q x u m.val)

private lemma err1_P_inv : err1_P⁻¹ = !![1] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i; fin_cases j; simp [err1_P, Matrix.mul_apply]
private lemma err1_Q_inv (j : ℕ) : (err1_Q j)⁻¹ = !![1] := err1_P_inv
private lemma err1_R_inv (j : ℕ) : (err1_R j)⁻¹ = !![1] := err1_P_inv

private lemma err1_f_contDiff (j : ℕ) :
    ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ err1_f j p.1 p.2) := contDiff_const
private lemma err1_h_contDiff (j : ℕ) : ContDiff ℝ 2 (err1_h j) := contDiff_const

private lemma err1_ℓ_contDiff (j : ℕ) :
    ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ err1_ℓ j p.1 p.2) :=
  contDiff_const.mul (((contDiff_pi.mp contDiff_id 0).comp contDiff_snd).pow 2)
private lemma err1_ℓT_contDiff : ContDiff ℝ 2 err1_ℓT := contDiff_const

private lemma err1_costGradX (x : ℕ → Fin 1 → ℝ) (u : ℕ → Fin 1 → ℝ) (k : ℕ) :
    costGradX err1_ℓ x u k = 0 := by
  rw [costGradX_def]
  ext i
  rw [vecGrad_def, show (fun z ↦ err1_ℓ k z (u k)) = fun _ ↦ (1 / 2 : ℝ) * (u k 0) ^ 2 from rfl,
    fderiv_const_apply]; simp

private lemma err1_costGradU (x : ℕ → Fin 1 → ℝ) (u : ℕ → Fin 1 → ℝ) (k : ℕ) :
    costGradU err1_ℓ x u k = u k := by
  rw [costGradU_def]
  rw [show (fun v : Fin 1 → ℝ ↦ err1_ℓ k (x k) v) =
    fun v ↦ (1 / 2 : ℝ) * (v ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v)) by
      ext v; simp [err1_ℓ, dotProduct, mulVec]; ring,
    vecGrad_halfQuadForm 1 isSymm_one (u k)]
  simp

private lemma err1_termGradX (xT : Fin 1 → ℝ) : termGradX err1_ℓT xT = 0 := by
  rw [termGradX_def]; ext i
  rw [vecGrad_def, show err1_ℓT = fun _ ↦ (0 : ℝ) from rfl, fderiv_const_apply]; simp

private lemma err1_dynJacX (x : ℕ → Fin 1 → ℝ) (u : ℕ → Fin 1 → ℝ) (k : ℕ) :
    dynJacX err1_f x u k = 0 := by
  rw [dynJacX_def]; ext i j
  rw [vecJac_def, stdMatrix_def, Matrix.of_apply,
    show (fun z ↦ err1_f k z (u k)) = fun _ ↦ (0 : Fin 1 → ℝ) from rfl, fderiv_const_apply]
  simp [Matrix.zero_apply]

private lemma err1_dynJacU (x : ℕ → Fin 1 → ℝ) (u : ℕ → Fin 1 → ℝ) (k : ℕ) :
    dynJacU err1_f x u k = 0 := by
  rw [dynJacU_def]; ext i j
  rw [vecJac_def, stdMatrix_def, Matrix.of_apply,
    show (fun v ↦ err1_f k (x k) v) = fun _ ↦ (0 : Fin 1 → ℝ) from rfl, fderiv_const_apply]
  simp [Matrix.zero_apply]

private lemma err1_augCostHessXX (x : ℕ → Fin 1 → ℝ) (u : ℕ → Fin 1 → ℝ) (k : ℕ) :
    augCostHessXX 0 1 err1_f err1_h err1_ℓ err1_yMeas err1_Q err1_R x u k = 0 := by
  rw [augCostHessXX_def]
  have hlxx : selfHess (fun z ↦ err1_ℓ k z (u k)) (x k) = 0 := by
    ext a b; rw [selfHess_def, Matrix.of_apply]
    have h1 : (fun z₁ ↦ fderiv ℝ (fun z ↦ err1_ℓ k z (u k)) z₁ (Pi.single b 1)) =
        fun _ ↦ (0 : ℝ) := by
      ext z₁; rw [show (fun z ↦ err1_ℓ k z (u k)) =
        fun _ ↦ (1 / 2 : ℝ) * (u k 0) ^ 2 from rfl, fderiv_const_apply]; simp
    rw [h1, fderiv_const_apply]; simp [Matrix.zero_apply]
  have hfxx : (Matrix.of fun a b : Fin 1 ↦
      (1 : ℝ)⁻¹ * (stateDefect err1_f x u k ⬝ᵥ ((err1_Q (k + 1))⁻¹ *ᵥ
        fderiv ℝ (fun z₁ ↦ fderiv ℝ (fun z₂ ↦ err1_f k z₂ (u k)) z₁ (Pi.single b 1)) (x k)
          (Pi.single a 1)))) = 0 := by
    ext a b; rw [Matrix.of_apply]
    have h1 : (fun z₁ ↦ fderiv ℝ (fun z₂ ↦ err1_f k z₂ (u k)) z₁ (Pi.single b 1)) =
        fun _ ↦ (0 : Fin 1 → ℝ) := by
      ext z₁; rw [show (fun z₂ ↦ err1_f k z₂ (u k)) = fun _ ↦ (0 : Fin 1 → ℝ) from rfl,
        fderiv_const_apply]; simp
    rw [h1, fderiv_const_apply]; simp [Matrix.zero_apply]
  have hite : (if 1 ≤ k ∧ k ≤ 0 then
      Matrix.of fun a b : Fin 1 ↦
        (1 : ℝ)⁻¹ * (measDefect err1_h err1_yMeas x k ⬝ᵥ ((err1_R k)⁻¹ *ᵥ
          fderiv ℝ (fun z₁ ↦ fderiv ℝ (err1_h k) z₁ (Pi.single b 1)) (x k) (Pi.single a 1)))
      else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  rw [hlxx, hfxx, hite, add_zero, add_zero]

private lemma err1_augCostHessXU (x : ℕ → Fin 1 → ℝ) (u : ℕ → Fin 1 → ℝ) (k : ℕ) :
    augCostHessXU 1 err1_f err1_ℓ err1_Q x u k = 0 := by
  rw [augCostHessXU_def]
  rw [show crossHess (err1_ℓ k) (x k) (u k) =
    crossHess (fun (_ : Fin 1 → ℝ) v ↦ (0 : ℝ) + (1 / 2 : ℝ) * (v 0) ^ 2) (x k) (u k) by
      congr 1; ext y v; simp [err1_ℓ], crossHess_separable_eq_zero]
  have hfxu : (Matrix.of fun a b : Fin 1 ↦
      (1 : ℝ)⁻¹ * (stateDefect err1_f x u k ⬝ᵥ ((err1_Q (k + 1))⁻¹ *ᵥ
        vecTensor2 (err1_f k) (x k) (u k) a b))) = 0 := by
    ext a b; rw [Matrix.of_apply, vecTensor2_def]
    have h1 : (fun y ↦ fderiv ℝ (fun z ↦ err1_f k y z) (u k) (Pi.single b 1)) =
        fun _ ↦ (0 : Fin 1 → ℝ) := by
      ext y; rw [show (fun z ↦ err1_f k y z) = fun _ ↦ (0 : Fin 1 → ℝ) from rfl,
        fderiv_const_apply]; simp
    rw [h1, fderiv_const_apply]; simp [Matrix.zero_apply]
  rw [hfxu, add_zero]

private lemma err1_augCostHessUU (x : ℕ → Fin 1 → ℝ) (u : ℕ → Fin 1 → ℝ) (k : ℕ) :
    augCostHessUU 1 err1_f err1_ℓ err1_Q x u k = 1 := by
  rw [augCostHessUU_def]
  have hluu : selfHess (fun v ↦ err1_ℓ k (x k) v) (u k) = 1 := by
    rw [show (fun v : Fin 1 → ℝ ↦ err1_ℓ k (x k) v) =
      fun v ↦ (1 / 2 : ℝ) * (v ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v)) by
        ext v; simp [err1_ℓ, dotProduct, mulVec]; ring]
    exact selfHess_halfQuadForm 1 isSymm_one (u k)
  have hfuu : (Matrix.of fun a b : Fin 1 ↦
      (1 : ℝ)⁻¹ * (stateDefect err1_f x u k ⬝ᵥ ((err1_Q (k + 1))⁻¹ *ᵥ
        fderiv ℝ (fun v₁ ↦ fderiv ℝ (fun v₂ ↦ err1_f k (x k) v₂) v₁ (Pi.single b 1)) (u k)
          (Pi.single a 1)))) = 0 := by
    ext a b; rw [Matrix.of_apply]
    have h1 : (fun v₁ ↦ fderiv ℝ (fun v₂ ↦ err1_f k (x k) v₂) v₁ (Pi.single b 1)) =
        fun _ ↦ (0 : Fin 1 → ℝ) := by
      ext v₁; rw [show (fun v₂ ↦ err1_f k (x k) v₂) = fun _ ↦ (0 : Fin 1 → ℝ) from rfl,
        fderiv_const_apply]; simp
    rw [h1, fderiv_const_apply]; simp [Matrix.zero_apply]
  rw [hluu, hfuu, add_zero]

private lemma err1_termHessXXAug (xT : Fin 1 → ℝ) :
    termHessXXAug 1 0 1 err1_h err1_ℓT err1_yMeas err1_R xT = 0 := by
  rw [termHessXXAug_def, termHessXX_def]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), add_zero]
  ext a b; rw [selfHess_def, Matrix.of_apply]
  have h2 : (fun z₁ ↦ fderiv ℝ err1_ℓT z₁ (Pi.single b 1)) = fun _ ↦ (0 : ℝ) := by
    ext z₁; rw [show err1_ℓT = fun _ ↦ (0 : ℝ) from rfl, fderiv_const_apply]; simp
  rw [h2, fderiv_const_apply]; simp [Matrix.zero_apply]

private lemma err1_fderiv_eval (z w : TrajectoryVec 1 0 1 1) :
    fderiv ℝ (trajObjective 1 0 1 err1_f err1_h err1_ℓ err1_ℓT
      err1_xHat0 err1_uPast err1_yMeas err1_P err1_Q err1_R) z w =
    (1 - unpackState z 0 0) * unpackState w 0 0 +
      (-unpackState z 1 0) * unpackState w 1 0 +
      unpackControl z 0 0 * unpackControl w 0 0 := by
  let x : ℕ → Fin 1 → ℝ := fun k ↦ if hk : k < 2 then unpackState z ⟨k, hk⟩ else 0
  let u : ℕ → Fin 1 → ℝ :=
    combineControl 0 err1_uPast (fun j ↦ if hj : j < 1 then unpackControl z ⟨j, hj⟩ else 0)
  have hsym1 : (!![(1 : ℝ)]).IsSymm := by ext i j; fin_cases i; fin_cases j; rfl
  have hgrad := (hasFDerivAt_trajObjective_eq_blockGrad (by norm_num : 0 ≤ 1) 1
    (by norm_num : (1 : ℝ) ≠ 0)
    err1_f err1_h err1_ℓ err1_ℓT err1_xHat0 err1_uPast err1_yMeas
    err1_P hsym1 err1_Q (fun _ _ ↦ hsym1) err1_R (fun _ _ ↦ hsym1)
    z x (fun k hk ↦ by
      dsimp [x]
      split_ifs with h
      · rfl
      · exact absurd hk h) u
    (fun j hjt ↦ by dsimp [u]; exact combineControl_of_lt hjt _ _)
    (fun j hjt _ ↦ by dsimp [u]; rw [combineControl_of_le hjt]; split_ifs; rfl)
    (fun j _ ↦ (err1_f_contDiff j).contDiffAt.differentiableAt two_ne_zero)
    (fun j _ ↦ (err1_h_contDiff j).contDiffAt.differentiableAt two_ne_zero)
    (fun j _ ↦ (err1_ℓ_contDiff j).contDiffAt.differentiableAt two_ne_zero)
    (err1_ℓT_contDiff.contDiffAt.differentiableAt two_ne_zero)).fderiv
  rw [hgrad]
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fin.sum_univ_two, Fin.sum_univ_one]
  have hx0 : x 0 = unpackState z 0 := by simp [x]
  have hx1 : x 1 = unpackState z 1 := by simp [x]
  have hu0 : u 0 = unpackControl z 0 := by
    dsimp [u]; rw [combineControl_of_le (by omega : 0 ≤ 0)]; simp
  rw [blockGradX_def, blockGradX_def, blockGradU_def, err1_costGradX, err1_dynJacX,
    err1_termGradX, err1_costGradU, err1_dynJacU, err1_P_inv, err1_Q_inv]
  simp [hx0, hx1, hu0, err1_f, err1_xHat0, err1_Q, inv_one, dotProduct, Matrix.vecHead]

private noncomputable def err1CoordX0 : TrajectoryVec 1 0 1 1 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ unpackState v 0 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp] private lemma err1CoordX0_apply (v : TrajectoryVec 1 0 1 1) :
    err1CoordX0 v = unpackState v 0 0 := rfl

private noncomputable def err1CoordX1 : TrajectoryVec 1 0 1 1 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ unpackState v 1 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp] private lemma err1CoordX1_apply (v : TrajectoryVec 1 0 1 1) :
    err1CoordX1 v = unpackState v 1 0 := rfl

private noncomputable def err1CoordU0 : TrajectoryVec 1 0 1 1 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ unpackControl v 0 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp] private lemma err1CoordU0_apply (v : TrajectoryVec 1 0 1 1) :
    err1CoordU0 v = unpackControl v 0 0 := rfl

private lemma err1_sndFDeriv_eval (z p w : TrajectoryVec 1 0 1 1) :
    fderiv ℝ (fderiv ℝ (trajObjective 1 0 1 err1_f err1_h err1_ℓ err1_ℓT
      err1_xHat0 err1_uPast err1_yMeas err1_P err1_Q err1_R)) z p w =
    (-unpackState p 0 0) * unpackState w 0 0 +
      (-unpackState p 1 0) * unpackState w 1 0 +
      unpackControl p 0 0 * unpackControl w 0 0 := by
  let H : TrajectoryVec 1 0 1 1 →L[ℝ] (TrajectoryVec 1 0 1 1 →L[ℝ] ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun q ↦
          (-err1CoordX0 q) • err1CoordX0 + (-err1CoordX1 q) • err1CoordX1 +
            (err1CoordU0 q) • err1CoordU0
        map_add' := fun q₁ q₂ ↦ by
          ext v
          simp only [add_apply, smul_apply, smul_eq_mul, err1CoordX0_apply, err1CoordX1_apply,
            err1CoordU0_apply]
          change (-(unpackState q₁ 0 0 + unpackState q₂ 0 0)) * unpackState v 0 0 +
            (-(unpackState q₁ 1 0 + unpackState q₂ 1 0)) * unpackState v 1 0 +
            (unpackControl q₁ 0 0 + unpackControl q₂ 0 0) * unpackControl v 0 0 = _
          ring
        map_smul' := fun c q ↦ by
          ext v
          simp [err1CoordX0_apply, err1CoordX1_apply, err1CoordU0_apply]
          ring }
  have hgrad_eq : fderiv ℝ (trajObjective 1 0 1 err1_f err1_h err1_ℓ err1_ℓT
      err1_xHat0 err1_uPast err1_yMeas err1_P err1_Q err1_R) = fun y ↦ err1CoordX0 + H y := by
    ext y v
    rw [err1_fderiv_eval]
    simp [H]
    ring
  rw [hgrad_eq, (H.hasFDerivAt.const_add err1CoordX0).fderiv]
  simp [H]

private lemma err1_merit_eq (z : TrajectoryVec 1 0 1 1) :
    err1_merit z =
      (1 / 2 : ℝ) * ((1 - unpackState z 0 0) ^ 2 + (-unpackState z 1 0) ^ 2 +
        (unpackControl z 0 0) ^ 2) := by
  dsimp [err1_merit]
  rw [Fin.sum_univ_two, Fin.sum_univ_one]
  rw [blockGradX_def, blockGradX_def, blockGradU_def, err1_costGradX, err1_dynJacX,
    err1_termGradX, err1_costGradU, err1_dynJacU, err1_P_inv, err1_Q_inv]
  have hu0 : combineControl 0 err1_uPast
      (fun j ↦ if hj : j < 1 then unpackControl z ⟨j, hj⟩ else 0) 0 = unpackControl z 0 := by
    rw [combineControl_of_le (by omega : 0 ≤ 0)]; simp
  simp only [Fin.val_zero, Fin.val_one, zero_add, zero_sub]
  rw [hu0]
  simp [err1_f, err1_xHat0, err1_Q, inv_one, dotProduct, Matrix.vecHead]
  ring

private lemma err1_merit_fderiv_eval (z w : TrajectoryVec 1 0 1 1) :
    fderiv ℝ err1_merit z w =
    -(1 - unpackState z 0 0) * unpackState w 0 0 +
      (-unpackState z 1 0) * (-unpackState w 1 0) +
      unpackControl z 0 0 * unpackControl w 0 0 := by
  have hd0 : HasFDerivAt (fun v ↦ 1 - unpackState v 0 0) (-err1CoordX0) z :=
    err1CoordX0.hasFDerivAt.const_sub 1
  have hd1 : HasFDerivAt (fun v ↦ -unpackState v 1 0) (-err1CoordX1) z :=
    err1CoordX1.hasFDerivAt.neg
  have hd2 : HasFDerivAt (fun v ↦ unpackControl v 0 0) err1CoordU0 z :=
    err1CoordU0.hasFDerivAt
  have hsq0 : HasFDerivAt (fun v ↦ (1 - unpackState v 0 0) ^ 2)
      ((2 * (1 - unpackState z 0 0)) • (-err1CoordX0)) z := by
    convert hd0.mul hd0 using 1
    · ext v; simp [pow_two]
    · ext v; simp; ring
  have hsq1 : HasFDerivAt (fun v ↦ (-unpackState v 1 0) ^ 2)
      ((2 * (-unpackState z 1 0)) • (-err1CoordX1)) z := by
    convert hd1.mul hd1 using 1
    · ext v; simp [pow_two]
    · ext v; simp; ring
  have hsq2 : HasFDerivAt (fun v ↦ (unpackControl v 0 0) ^ 2)
      ((2 * unpackControl z 0 0) • err1CoordU0) z := by
    convert hd2.mul hd2 using 1
    · ext v; simp [pow_two]
    · ext v; simp; ring
  have htot : HasFDerivAt err1_merit
      ((1 / 2 : ℝ) •
        (((2 * (1 - unpackState z 0 0)) • (-err1CoordX0) +
          (2 * (-unpackState z 1 0)) • (-err1CoordX1)) +
          (2 * unpackControl z 0 0) • err1CoordU0)) z := by
    convert ((hsq0.add hsq1).add hsq2).const_mul (1 / 2 : ℝ) using 1
    ext v
    exact err1_merit_eq v
  rw [htot.fderiv]
  simp
  ring

/-- Erratum 1 (`method.tex:42-51`): `err1_z0` is strictly non-stationary (`∇ J(z_0) ≠ 0`). -/
theorem err1_grad_nonzero :
    fderiv ℝ (trajObjective 1 0 1 err1_f err1_h err1_ℓ err1_ℓT
      err1_xHat0 err1_uPast err1_yMeas err1_P err1_Q err1_R) err1_z0 ≠ 0 := by
  intro h0
  have heval := DFunLike.congr_fun h0 err1_pMisprint
  rw [err1_fderiv_eval] at heval
  simp [err1_z0, err1_pMisprint] at heval
  norm_num at heval

/-- Erratum 1 (`method.tex:42-51`): the Hessian `∇² J(z_0)` is invertible (injective linear map
on finite-dimensional `TrajectoryVec 1 0 1 1`). -/
theorem err1_hess_injective :
    Function.Injective (fderiv ℝ (fderiv ℝ (trajObjective 1 0 1 err1_f err1_h err1_ℓ err1_ℓT
      err1_xHat0 err1_uPast err1_yMeas err1_P err1_Q err1_R)) err1_z0) := by
  intro p₁ p₂ hp
  have h0 := DFunLike.congr_fun hp (packTraj ![![1], 0] 0)
  have h1 := DFunLike.congr_fun hp (packTraj ![0, ![1]] 0)
  have h2 := DFunLike.congr_fun hp (packTraj 0 ![![1]])
  rw [err1_sndFDeriv_eval, err1_sndFDeriv_eval] at h0 h1 h2
  simp [unpackState_packTraj, unpackControl_packTraj] at h0 h1 h2
  rw [← packTraj_unpack p₁, ← packTraj_unpack p₂]
  congr 1
  · ext k i; fin_cases k <;> fin_cases i <;> simp [h0, h1]
  · ext m i; fin_cases m; fin_cases i; simp [h2]

/-- Erratum 1 (`method.tex:42-51`): the true Newton step `err1_pTrue` satisfies
`IsNewtonLinearSystemSolution` (`∇² J(z_0) p = -∇ J(z_0)`) and strictly decreases `J`
(`fderiv ℝ J z_0 p_{true} < 0`). -/
theorem err1_pTrue_descent :
    fderiv ℝ (fderiv ℝ (trajObjective 1 0 1 err1_f err1_h err1_ℓ err1_ℓT
      err1_xHat0 err1_uPast err1_yMeas err1_P err1_Q err1_R)) err1_z0 err1_pTrue =
    -fderiv ℝ (trajObjective 1 0 1 err1_f err1_h err1_ℓ err1_ℓT
      err1_xHat0 err1_uPast err1_yMeas err1_P err1_Q err1_R) err1_z0 ∧
    fderiv ℝ (trajObjective 1 0 1 err1_f err1_h err1_ℓ err1_ℓT
      err1_xHat0 err1_uPast err1_yMeas err1_P err1_Q err1_R) err1_z0 err1_pTrue < 0 ∧
    fderiv ℝ err1_merit err1_z0 err1_pTrue < 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext w
    rw [err1_sndFDeriv_eval, neg_apply, err1_fderiv_eval]
    simp [err1_z0, err1_pTrue]; ring
  · rw [err1_fderiv_eval]; simp [err1_z0, err1_pTrue]; norm_num
  · rw [err1_merit_fderiv_eval]; simp [err1_z0, err1_pTrue]; norm_num

/-- Erratum 1 counterexample (`method.tex:42-51`, Eq. `(6)` sign error): any solution `p` to
the misprinted equation `∇² J(z_0) p = +∇ J(z_0)` equals `err1_pMisprint ≠ err1_pTrue` and is a
strict ascent direction for both `J` (`0 < fderiv ℝ J z_0 p`) and the merit function `f_M`
(`0 < fderiv ℝ f_M z_0 p`). -/
theorem err1_misprint_counterexample (p : TrajectoryVec 1 0 1 1)
    (hmis : fderiv ℝ (fderiv ℝ (trajObjective 1 0 1 err1_f err1_h err1_ℓ err1_ℓT
      err1_xHat0 err1_uPast err1_yMeas err1_P err1_Q err1_R)) err1_z0 p =
    fderiv ℝ (trajObjective 1 0 1 err1_f err1_h err1_ℓ err1_ℓT
      err1_xHat0 err1_uPast err1_yMeas err1_P err1_Q err1_R) err1_z0) :
    p = err1_pMisprint ∧
    p ≠ err1_pTrue ∧
    0 < fderiv ℝ (trajObjective 1 0 1 err1_f err1_h err1_ℓ err1_ℓT
      err1_xHat0 err1_uPast err1_yMeas err1_P err1_Q err1_R) err1_z0 p ∧
    0 < fderiv ℝ err1_merit err1_z0 p := by
  have hp_eq : p = err1_pMisprint := by
    apply err1_hess_injective
    rw [hmis]
    ext w
    rw [err1_sndFDeriv_eval, err1_fderiv_eval]
    simp [err1_z0, err1_pMisprint]
  refine ⟨hp_eq, ?_, ?_, ?_⟩
  · rw [hp_eq]
    intro heq
    have h0 := congr_arg (fun z : TrajectoryVec 1 0 1 1 ↦ unpackState z 0 0) heq
    simp [err1_pMisprint, err1_pTrue] at h0
    norm_num at h0
  · rw [hp_eq, err1_fderiv_eval]; simp [err1_z0, err1_pMisprint]; norm_num
  · rw [hp_eq, err1_merit_fderiv_eval]; simp [err1_z0, err1_pMisprint]; norm_num

/-- Zero dynamics `f_k(x, u) = 0` for the Erratum 2 counterexample (`T = t = 1`). -/
def err2_f : ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ _ ↦ 0

/-- Nonlinear quadratic observation map `h_k(x) = (x_0^2)` for the Erratum 2 counterexample. -/
def err2_h : ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
  fun _ x ↦ ![(x 0) ^ 2]

/-- Zero stage cost `ℓ_k(x, u) = 0` for the Erratum 2 counterexample (`T = t = 1`). -/
def err2_ℓ : ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun _ _ _ ↦ 0

/-- Linear terminal cost `ℓ_T(x) = x_0` (`ℓ_T^{xx} = 0`, `ℓ_T^x = 1`) for Erratum 2. -/
def err2_ℓT : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0

/-- Prior mean `\hat{x}_0 = 0` for the Erratum 2 counterexample. -/
def err2_xHat0 : Fin 1 → ℝ := ![0]

/-- Past control sequence `u_{past} = 0` for the Erratum 2 counterexample. -/
def err2_uPast : ℕ → (Fin 1 → ℝ) := fun _ ↦ 0

/-- Measurement `y_1 = (1)` for the Erratum 2 counterexample. -/
def err2_yMeas : ℕ → (Fin 1 → ℝ) := fun _ ↦ ![1]

/-- Initial covariance `P = I_1` for the Erratum 2 counterexample. -/
def err2_P : Matrix (Fin 1) (Fin 1) ℝ := !![1]

/-- Process noise covariance `Q_1 = I_1` for the Erratum 2 counterexample. -/
def err2_Q : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ !![1]

/-- Measurement noise covariance `R_1 = I_1` for the Erratum 2 counterexample. -/
def err2_R : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ !![1]

/-- Nominal state sequence `x_k = (0)` for the Erratum 2 counterexample. -/
def err2_x : ℕ → (Fin 1 → ℝ) := fun _ ↦ ![0]

/-- Zero nominal trajectory `z_0 ∈ TrajectoryVec 1 1 1 1` for the Erratum 2 counterexample. -/
noncomputable def err2_z0 : TrajectoryVec 1 1 1 1 := packTraj 0 0

private lemma err2_P_eq_one : err2_P = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j; rfl

private lemma err2_Q_eq_one (j : ℕ) : err2_Q j = (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  err2_P_eq_one

private lemma err2_R_eq_one (j : ℕ) : err2_R j = (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  err2_P_eq_one

private noncomputable def err2_c0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ v 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma err2_termGradX (xT : Fin 1 → ℝ) : termGradX err2_ℓT xT = ![1] := by
  rw [termGradX_def]
  have hf : HasFDerivAt err2_ℓT err2_c0 xT := err2_c0.hasFDerivAt
  rw [vecGrad_def, hf.fderiv]
  ext i; fin_cases i; simp [err2_c0]

private lemma err2_termHessXX (xT : Fin 1 → ℝ) : termHessXX err2_ℓT xT = 0 := by
  rw [termHessXX_def]; ext a b; rw [selfHess_def, Matrix.of_apply]
  have hf : ∀ z₁, HasFDerivAt err2_ℓT err2_c0 z₁ := fun z₁ ↦ err2_c0.hasFDerivAt
  have h1 : (fun z₁ ↦ fderiv ℝ err2_ℓT z₁ (Pi.single b 1)) = fun _ ↦ err2_c0 (Pi.single b 1) :=
    funext fun z₁ ↦ by rw [(hf z₁).fderiv]
  rw [h1, fderiv_const_apply]; simp [Matrix.zero_apply]

private lemma err2_costGradX (x u : ℕ → Fin 1 → ℝ) (k : ℕ) : costGradX err2_ℓ x u k = 0 := by
  rw [costGradX_def]; ext i; rw [vecGrad_def,
    show (fun z ↦ err2_ℓ k z (u k)) = fun _ ↦ (0 : ℝ) from rfl, fderiv_const_apply]; simp

private lemma err2_dynJacX (x u : ℕ → Fin 1 → ℝ) (k : ℕ) : dynJacX err2_f x u k = 0 := by
  rw [dynJacX_def]; ext i j; rw [vecJac_def, stdMatrix_def, Matrix.of_apply,
    show (fun z ↦ err2_f k z (u k)) = fun _ ↦ (0 : Fin 1 → ℝ) from rfl, fderiv_const_apply]
  simp [Matrix.zero_apply]

private lemma err2_h_fderiv (k : ℕ) (z₁ : Fin 1 → ℝ) :
    fderiv ℝ (err2_h k) z₁ (Pi.single 0 1) = ![2 * z₁ 0] := by
  have hsq : HasFDerivAt (fun z : Fin 1 → ℝ ↦ (z 0) ^ 2) ((2 * z₁ 0) • err2_c0) z₁ := by
    have hmul : HasFDerivAt (fun z : Fin 1 → ℝ ↦ z 0 * z 0)
        (z₁ 0 • err2_c0 + z₁ 0 • err2_c0) z₁ :=
      err2_c0.hasFDerivAt.mul err2_c0.hasFDerivAt
    simpa only [pow_two, ← add_smul, ← two_mul] using hmul
  have hvec : HasFDerivAt (err2_h k)
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ (2 * z₁ 0) • err2_c0) z₁ :=
    hasFDerivAt_pi'' fun i ↦ by fin_cases i; exact hsq
  rw [hvec.fderiv]; ext i; fin_cases i; simp [err2_c0]

private lemma err2_measJacX_at_zero (x : ℕ → Fin 1 → ℝ) (k : ℕ) (hx : x k = 0) :
    measJacX err2_h x k = 0 := by
  rw [measJacX_def]; ext i j; fin_cases i; fin_cases j
  rw [vecJac_def, stdMatrix_def, Matrix.of_apply]
  change (fderiv ℝ (err2_h k) (x k) (Pi.single 0 1)) 0 = 0
  rw [err2_h_fderiv, hx]
  simp

private lemma err2_augCostHessXX_zero (x u : ℕ → Fin 1 → ℝ) :
    augCostHessXX 1 1 err2_f err2_h err2_ℓ err2_yMeas err2_Q err2_R x u 0 = 0 := by
  rw [augCostHessXX_def]
  have hlxx : selfHess (fun z ↦ err2_ℓ 0 z (u 0)) (x 0) = 0 := by
    ext a b; rw [selfHess_def, Matrix.of_apply]
    have h1 : (fun z₁ ↦ fderiv ℝ (fun z ↦ err2_ℓ 0 z (u 0)) z₁ (Pi.single b 1)) =
        fun _ ↦ (0 : ℝ) := by
      ext z₁; rw [show (fun z ↦ err2_ℓ 0 z (u 0)) = fun _ ↦ (0 : ℝ) from rfl,
        fderiv_const_apply]; simp
    rw [h1, fderiv_const_apply]; simp [Matrix.zero_apply]
  have hfxx : (Matrix.of fun a b : Fin 1 ↦
      (1 : ℝ)⁻¹ * (stateDefect err2_f x u 0 ⬝ᵥ ((err2_Q 1)⁻¹ *ᵥ
        fderiv ℝ (fun z₁ ↦ fderiv ℝ (fun z₂ ↦ err2_f 0 z₂ (u 0)) z₁ (Pi.single b 1)) (x 0)
          (Pi.single a 1)))) = 0 := by
    ext a b; rw [Matrix.of_apply]
    have h1 : (fun z₁ ↦ fderiv ℝ (fun z₂ ↦ err2_f 0 z₂ (u 0)) z₁ (Pi.single b 1)) =
        fun _ ↦ (0 : Fin 1 → ℝ) := by
      ext z₁; rw [show (fun z₂ ↦ err2_f 0 z₂ (u 0)) = fun _ ↦ (0 : Fin 1 → ℝ) from rfl,
        fderiv_const_apply]; simp
    rw [h1, fderiv_const_apply]; simp [Matrix.zero_apply]
  have hite : (if 1 ≤ (0 : ℕ) ∧ (0 : ℕ) ≤ 1 then
      Matrix.of fun a b : Fin 1 ↦
        (1 : ℝ)⁻¹ * (measDefect err2_h err2_yMeas x 0 ⬝ᵥ ((err2_R 0)⁻¹ *ᵥ
          fderiv ℝ (fun z₁ ↦ fderiv ℝ (err2_h 0) z₁ (Pi.single b 1)) (x 0) (Pi.single a 1)))
      else 0) = 0 := by
    simp
  rw [hlxx, hfxx, hite, add_zero, add_zero]

private lemma err2_termHessXXAug_val :
    termHessXXAug 1 1 1 err2_h err2_ℓT err2_yMeas err2_R (err2_x 1) = !![2] := by
  have hγ : measDefect err2_h err2_yMeas err2_x 1 = ![1] := by
    rw [measDefect_def]; ext i; fin_cases i; simp [err2_h, err2_yMeas, err2_x]
  rw [termHessXXAug_def, err2_termHessXX, zero_add]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨le_rfl, le_rfl⟩ h]
  have hγT : measDefect err2_h err2_yMeas (fun _ ↦ err2_x 1) 1 = ![1] := hγ
  rw [hγT, err2_R_eq_one 1, inv_one]
  have hderiv2 : fderiv ℝ (fun z₁ ↦ fderiv ℝ (err2_h 1) z₁ (Pi.single 0 1)) (err2_x 1)
      (Pi.single 0 1) = ![2] := by
    rw [funext (err2_h_fderiv 1)]
    have hd : HasFDerivAt (fun z₁ : Fin 1 → ℝ ↦ ![2 * z₁ 0])
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦ (2 : ℝ) • err2_c0) (err2_x 1) :=
      hasFDerivAt_pi'' fun i ↦ by fin_cases i; exact err2_c0.hasFDerivAt.const_mul 2
    rw [hd.fderiv]; ext i; fin_cases i; simp [err2_c0]
  ext a b; fin_cases a; fin_cases b; simp [hderiv2, dotProduct, one_mulVec]

/-- Erratum 2 counterexample (`method.tex:89`): on the full `T = 1, t = 1, nx = ny = nu = 1, μ = 1`
game with `h_1(x) = x^2`, `y_1 = 1`, `ℓ_T(x) = x_0`, and `z_0 = 0`, the unaugmented terminal
Hessian `termHessXX = 0` differs from `termHessXXAug = !![2]`, `StagewiseNonsingular` holds,
Algorithm 1 (`stagewiseNewtonStep`) yields `px_1 = ![-1]` solving `IsNewtonLinearSystemSolution`,
whereas using unaugmented `V_T = termHessXX = 0` in `couplingStateStep` yields `px_1^{mis} = ![1]`
which fails `IsNewtonLinearSystemSolution`. -/
theorem err2_terminal_hessian_counterexample :
    let x0 : ℕ → Fin 1 → ℝ := fun k ↦ if hk : k < 2 then unpackState err2_z0 ⟨k, hk⟩ else 0
    let u0 : ℕ → Fin 1 → ℝ := combineControl 1 err2_uPast
      (fun j ↦ if hj : j - 1 < 0 then unpackControl err2_z0 ⟨j - 1, hj⟩ else 0)
    let p := stagewiseNewtonStep 1 1 1 err2_f err2_h err2_ℓ err2_ℓT err2_xHat0 err2_uPast
      err2_yMeas err2_P err2_Q err2_R err2_z0
    let fwd1 := pastStressForward 1 1 err2_f err2_h err2_ℓ err2_xHat0 err2_yMeas
      err2_P err2_Q err2_R x0 u0 1
    let px1Mis := couplingStateStep 1 fwd1.1 (termHessXX err2_ℓT (x0 1)) fwd1.2
      (termGradX err2_ℓT (x0 1))
    measDefect err2_h err2_yMeas err2_x 1 = ![1] ∧
    termHessXX err2_ℓT (err2_x 1) = 0 ∧
    termHessXXAug 1 1 1 err2_h err2_ℓT err2_yMeas err2_R (err2_x 1) = !![2] ∧
    termHessXXAug 1 1 1 err2_h err2_ℓT err2_yMeas err2_R (err2_x 1) ≠
      termHessXX err2_ℓT (err2_x 1) ∧
    StagewiseNonsingular 1 1 1 err2_f err2_h err2_ℓ err2_ℓT err2_xHat0 err2_yMeas
      err2_P err2_Q err2_R x0 u0 ∧
    unpackState p 1 = ![-1] ∧
    IsNewtonLinearSystemSolution 1 1 1 err2_f err2_h err2_ℓ err2_ℓT err2_xHat0 err2_yMeas
      err2_P err2_Q err2_R x0 u0
      (fun j ↦ if hj : j < 2 then unpackState p ⟨j, hj⟩ else 0)
      (fun j ↦ if hj : j - 1 < 0 then unpackControl p ⟨j - 1, hj⟩ else 0) ∧
    px1Mis = ![1] ∧
    ∀ (px : ℕ → Fin 1 → ℝ) (pu : ℕ → Fin 1 → ℝ), px 1 = px1Mis →
      ¬ IsNewtonLinearSystemSolution 1 1 1 err2_f err2_h err2_ℓ err2_ℓT err2_xHat0 err2_yMeas
        err2_P err2_Q err2_R x0 u0 px pu := by
  dsimp only
  set x0 : ℕ → Fin 1 → ℝ := fun k ↦ if hk : k < 2 then unpackState err2_z0 ⟨k, hk⟩ else 0
  set u0 : ℕ → Fin 1 → ℝ := combineControl 1 err2_uPast
    (fun j ↦ if hj : j - 1 < 0 then unpackControl err2_z0 ⟨j - 1, hj⟩ else 0)
  have hx0_zero : ∀ k, x0 k = 0 := fun k ↦ by
    dsimp [x0]; split_ifs with hk
    · ext i; simp [err2_z0]
    · rfl
  have hx0_eq : ∀ k, x0 k = err2_x k := fun k ↦ by
    rw [hx0_zero k]; ext i; fin_cases i; simp [err2_x]
  have hγ : measDefect err2_h err2_yMeas err2_x 1 = ![1] := by
    rw [measDefect_def]; ext i; fin_cases i; simp [err2_h, err2_yMeas, err2_x]
  have hlT : termHessXX err2_ℓT (err2_x 1) = 0 := err2_termHessXX (err2_x 1)
  have haug : termHessXXAug 1 1 1 err2_h err2_ℓT err2_yMeas err2_R (err2_x 1) = !![2] :=
    err2_termHessXXAug_val
  have hne : termHessXXAug 1 1 1 err2_h err2_ℓT err2_yMeas err2_R (err2_x 1) ≠
      termHessXX err2_ℓT (err2_x 1) := by
    rw [haug, hlT]
    intro heq
    have h00 := congr_fun (congr_fun heq 0) 0
    simp at h00
  have hfwd0 : pastStressForward 1 1 err2_f err2_h err2_ℓ err2_xHat0 err2_yMeas
      err2_P err2_Q err2_R x0 u0 0 = ((1 : Matrix (Fin 1) (Fin 1) ℝ), 0) := by
    simp only [pastStressForward_zero, err2_P_eq_one, hx0_zero 0, sub_zero]
    ext1 <;> [rfl; (ext i; fin_cases i; simp [err2_xHat0])]
  have hst0 : pastStressStepCompute 1 1 err2_f err2_h err2_ℓ err2_yMeas err2_Q err2_R x0 u0 0
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 =
      { E := 1, PBar := 1, K := 0, PNext := 1, μHatNext := 0 } := by
    rw [pastStressStepCompute_def]
    simp only [err2_dynJacX, err2_measJacX_at_zero x0 1 (hx0_zero 1), err2_augCostHessXX_zero,
      err2_costGradX, err2_Q_eq_one, err2_R_eq_one, inv_one, smul_zero, mul_zero, zero_mul,
      transpose_zero, add_zero, sub_zero, zero_add, mulVec_zero, one_mul, one_mulVec]
    have hw : stateDefect err2_f x0 u0 0 = 0 := by
      rw [stateDefect_def, hx0_zero 1]; simp [err2_f]
    simp [hw]
  have hfwd1 : pastStressForward 1 1 err2_f err2_h err2_ℓ err2_xHat0 err2_yMeas
      err2_P err2_Q err2_R x0 u0 1 = ((1 : Matrix (Fin 1) (Fin 1) ℝ), 0) := by
    rw [pastStressForward_succ]
    dsimp only
    rw [hfwd0, hst0]
  have hVT : termHessXXAug 1 1 1 err2_h err2_ℓT err2_yMeas err2_R (x0 1) = !![2] := by
    rw [hx0_eq 1]; exact haug
  have hvT : termGradX err2_ℓT (x0 1) = ![1] := err2_termGradX (x0 1)
  have hval1 : futureStressValue 1 1 1 err2_f err2_h err2_ℓ err2_yMeas err2_Q err2_R x0 u0
      (termHessXXAug 1 1 1 err2_h err2_ℓT err2_yMeas err2_R (x0 1))
      (termGradX err2_ℓT (x0 1)) 1 = (!![2], ![1]) := by
    rw [futureStressValue_at_T, hVT, hvT]
  have hcoup_mat : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ - (1 : ℝ) • !![(2 : ℝ)] = !![(-1 : ℝ)] := by
    rw [inv_one, one_smul]
    ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hneg1_inv : (!![(-1 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![-1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hns : StagewiseNonsingular 1 1 1 err2_f err2_h err2_ℓ err2_ℓT err2_xHat0 err2_yMeas
      err2_P err2_Q err2_R x0 u0 := by
    rw [stagewiseNonsingular_iff]
    refine ⟨one_ne_zero, err2_P_eq_one ▸ isUnit_one,
      fun k _ ↦ ⟨err2_Q_eq_one (k + 1) ▸ isUnit_one, err2_Q_eq_one (k + 1) ▸ isSymm_one⟩,
      fun k _ ↦ err2_R_eq_one (k + 1) ▸ isUnit_one, ?_,
      fun k h1 h2 ↦ absurd h2 (not_lt.mpr h1),
      fun k h1 h2 ↦ absurd h2 (not_lt.mpr h1),
      fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_,
      fun k h1 h2 ↦ absurd h2 (not_lt.mpr h1),
      fun k h1 h2 ↦ absurd h2 (not_lt.mpr h1), ?_⟩
    · rw [hVT]; ext a b; fin_cases a; fin_cases b; rfl
    · obtain rfl := Nat.lt_one_iff.mp hk
      rw [hfwd0, err2_augCostHessXX_zero]; simp [isUnit_one]
    · obtain rfl := Nat.lt_one_iff.mp hk
      dsimp only
      rw [hfwd0, hst0]; exact isUnit_one
    · obtain rfl := Nat.lt_one_iff.mp hk
      dsimp only
      rw [hfwd0, hst0, err2_R_eq_one 1, err2_measJacX_at_zero x0 1 (hx0_zero 1)]
      simp [isUnit_one]
    · rw [hfwd1, hval1, hcoup_mat, isUnit_iff_isUnit_det, Matrix.det_fin_one]
      norm_num
  have hpx1_alg :
      unpackState (stagewiseNewtonStep 1 1 1 err2_f err2_h err2_ℓ err2_ℓT err2_xHat0 err2_uPast
        err2_yMeas err2_P err2_Q err2_R err2_z0) 1 = ![-1] := by
    rw [stagewiseNewtonStep_def, unpackState_packTraj]
    change (stagewiseNewtonBlocks 1 1 1 err2_f err2_h err2_ℓ err2_ℓT err2_xHat0 err2_yMeas
      err2_P err2_Q err2_R x0 u0).1 1 = ![-1]
    rw [stagewiseNewtonBlocks_def]
    dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), pastStressBackward_at_t,
      couplingStateStep_def, hfwd1, hval1, hcoup_mat, hneg1_inv, inv_one, one_smul,
      one_mulVec, zero_add]
    ext i; fin_cases i; simp [mulVec, dotProduct]
  have hsol := stagewiseNewtonStep_satisfies_newtonLinearSystem le_rfl 1 err2_f err2_h err2_ℓ
    err2_ℓT err2_xHat0 err2_uPast err2_yMeas err2_P err2_Q err2_R err2_z0 hns
  have hpx1Mis_eq : couplingStateStep 1
      (pastStressForward 1 1 err2_f err2_h err2_ℓ err2_xHat0 err2_yMeas
        err2_P err2_Q err2_R x0 u0 1).1
      (termHessXX err2_ℓT (x0 1))
      (pastStressForward 1 1 err2_f err2_h err2_ℓ err2_xHat0 err2_yMeas
        err2_P err2_Q err2_R x0 u0 1).2
      (termGradX err2_ℓT (x0 1)) = ![1] := by
    rw [couplingStateStep_def, hfwd1, err2_termHessXX, hvT]
    simp [inv_one, one_mulVec, smul_zero, sub_zero]
  refine ⟨hγ, hlT, haug, hne, hns, hpx1_alg, hsol, hpx1Mis_eq, fun px pu hpx1 hmis ↦ ?_⟩
  have hAt1 := hmis.1 1 le_rfl
  rw [blockHessActionX_def, blockGradX_def] at hAt1
  simp only [Nat.one_ne_zero, ite_true, ite_false, le_refl, and_self, Nat.sub_self] at hAt1
  rw [hVT, hvT, err2_Q_eq_one, err2_R_eq_one, inv_one, err2_dynJacX,
    err2_measJacX_at_zero x0 1 (hx0_zero 1), hpx1, hpx1Mis_eq, hx0_zero 1, hx0_zero 0] at hAt1
  have hw0 : err2_f 0 0 (u0 0) = 0 := rfl
  have h0 := congr_fun hAt1 0
  simp only [hw0, sub_zero, zero_mulVec, zero_add, add_zero, transpose_zero, mulVec_zero,
    smul_zero, inv_one, one_smul, one_mulVec, Pi.neg_apply, Pi.add_apply, Pi.sub_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_one] at h0
  norm_num at h0

/-- Erratum 3 counterexample (`method.tex:99`, Proposition 2): for `t = 1` and `n_x = 2`,
the past-state block comprises `t = 1` stage (`k = 0`) and `t * n_x = 2` scalar rows,
whereas the paper's formula `(t - 1) * n_x` evaluates to `0 ≠ 2`. -/
theorem err3_past_state_row_count_counterexample :
    ∃ (t nx : ℕ),
      1 ≤ t ∧
      0 < nx ∧
      (Finset.range t).card = t ∧
      Module.finrank ℝ (Fin t → (Fin nx → ℝ)) = t * nx ∧
      (t - 1) * nx ≠ t * nx := by
  refine ⟨1, 2, le_rfl, by norm_num, Finset.card_range 1, ?_, by norm_num⟩
  rw [Module.finrank_pi_fintype]
  simp

end ErrataCounterexamples

end Papers.arxiv_2206_11341
