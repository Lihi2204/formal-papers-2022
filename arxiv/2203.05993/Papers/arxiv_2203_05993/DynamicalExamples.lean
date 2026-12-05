module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Niklas Wulkow, "Measuring dependencies between
variables of a dynamical system using fuzzy affiliations", arXiv:2203.05993v1,
https://arxiv.org/abs/2203.05993v1. Original paper copyright (c) 2022 Niklas Wulkow, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2203_05993.BarycentricCoordinates

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Dynamical Benchmark Systems and Basketball Half-Court Geometry

This module formalizes the dynamical benchmark models and real-world basketball tracking geometry
from Section 4 of Niklas Wulkow, *Measuring dependencies between variables of a dynamical system
using fuzzy affiliations* (`arXiv:2203.05993v1`), covering:

1. **Coupled two-species logistic map**: the scalar logistic map `Matrix.logisticMap` with its
   fixed points and `[0, 1]`-invariance on `r ∈ [0, 4]`, the coupled Sugihara two-species step
   `Matrix.sugiharaLogisticStep` and initial state `Matrix.sugiharaInit`, the `5 : 1` cross-coupling
   Jacobian magnitude ratio between `X → Y` and `Y → X`, and its induced barycentric evolution via
   `Matrix.coupledBarycentricStep`.
2. **Hierarchical bistable stochastic diffusions**: the bistable potential drift
   `Matrix.bistableDriftG` (with equilibrium locus `{x | x₁ ∈ {-1, 0, 1}}` and restoring slope
   `-20` at `±1`), the metastable drift `Matrix.metastableDriftH`, the hierarchical drifts
   `Matrix.hierarchicalDriftB` and `Matrix.hierarchicalDriftA`, the Euler–Maruyama discretization
   `Matrix.eulerMaruyamaHierarchyStep` / `Matrix.eulerMaruyamaHierarchyTraj`, and inductive
   invariance theorems proving the directional hierarchy `C → B → A`.
3. **Unidirectional multidimensional `AR(q)` process**: the block-upper-triangular lag coefficient
   matrix `Matrix.coupledARCoeff`, the order-`q` autoregressive trajectory `Matrix.coupledARTraj`,
   and strong-induction autonomy of the `Y_t` block from `(φXX, φYX)` and all `X`-history/noise.
4. **Basketball half-court landmark geometry and multi-event SPA II**: half-court reflection
   `Matrix.foldCourtPoint`, the `2 × 7` landmark configuration `Matrix.basketballLandmarks`,
   explicit bilinear corner coordinates `Matrix.basketballCornerWeights`, lossless representation on
   the padded half-court and regulation `94 × 50` ft court, interior-landmark convex-hull
   containment, non-uniqueness vs. reference-coordinate projection recovery at `(40, 0)`, and the
   multi-event horizontally concatenated SPA II squared-loss decomposition
   `Matrix.spaTwoLoss_concatEventMatrices_sq`.

## Main declarations

* `Matrix.logisticMap`, `Matrix.logisticMap_fixedPoint`, `Matrix.logisticMap_mem_Icc`,
  `Matrix.sugiharaLogisticX`, `Matrix.sugiharaLogisticY`, `Matrix.sugiharaLogisticStep`,
  `Matrix.sugiharaInit`, `Matrix.deriv_sugiharaLogisticX_right`,
  `Matrix.deriv_sugiharaLogisticY_left`, `Matrix.abs_deriv_sugiharaLogisticY_eq_five_mul`,
  `Matrix.barycentricProj_sugiharaLogisticStep_snd`.
* `Matrix.bistableDriftG`, `Matrix.bistableDriftG_eq_zero_iff`,
  `Matrix.deriv_bistablePotentialForce_one`, `Matrix.deriv_bistablePotentialForce_neg_one`,
  `Matrix.metastableDriftH`, `Matrix.hierarchicalDriftB`, `Matrix.hierarchicalDriftA`,
  `Matrix.eulerMaruyamaHierarchyStep`, `Matrix.eulerMaruyamaHierarchyTraj`,
  `Matrix.eulerMaruyamaHierarchyTraj_fst_congr`,
  `Matrix.eulerMaruyamaHierarchyTraj_fst_snd_congr`.
* `Matrix.coupledARCoeff`, `Matrix.coupledARTraj`, `Matrix.coupledARTraj_inr_congr`,
  `Matrix.coupledARTraj_fin4_inr_congr`.
* `Matrix.foldCourtPoint`, `Matrix.basketballLandmarks`, `Matrix.basketballCornerWeights`,
  `Matrix.foldCourtPoint_mem_convexHull_basketballLandmarks`,
  `Matrix.exists_probVecSet_basketballLandmarks_foldCourtPoint_of_court`,
  `Matrix.basketballLandmarks_interior_mem_convexHull_corners`,
  `Matrix.exists_ne_probVecSet_basketballLandmarks_forty_zero`,
  `Matrix.barycentricProj_basketballLandmarks_forty_zero`,
  `Matrix.concatEventMatrices`, `Matrix.concatEventMatrices_mem_colStochasticSet`,
  `Matrix.spaTwoLoss_concatEventMatrices_sq`.

## Source correspondence

Read against `NumericalExamples.tex` (`\label{sec:examples}`,
lines 1–386) and `BasketballExample.tex` (lines 1–75):

* `\label{eq:logisticmap}`: `Matrix.logisticMap`, `Matrix.logisticMap_fixedPoint`,
  `Matrix.logisticMap_mem_Icc`.
* `\label{eq:sugihara}`: `Matrix.sugiharaLogisticX`, `Matrix.sugiharaLogisticY`,
  `Matrix.sugiharaLogisticStep`, `Matrix.sugiharaInit`, `Matrix.deriv_sugiharaLogisticX_right`,
  `Matrix.deriv_sugiharaLogisticY_left`, `Matrix.abs_deriv_sugiharaLogisticY_eq_five_mul`,
  `Matrix.barycentricProj_sugiharaLogisticStep_snd`.
* `\label{sec:SDEexample}` and `\label{eq:synthModel2}`: `Matrix.bistableDriftG`,
  `Matrix.bistableDriftG_eq_zero_iff`, `Matrix.deriv_bistablePotentialForce_one`,
  `Matrix.deriv_bistablePotentialForce_neg_one`, `Matrix.metastableDriftH`,
  `Matrix.hierarchicalDriftB`, `Matrix.hierarchicalDriftA`, `Matrix.eulerMaruyamaHierarchyStep`,
  `Matrix.eulerMaruyamaHierarchyTraj`, `Matrix.eulerMaruyamaHierarchyTraj_fst_congr`,
  `Matrix.eulerMaruyamaHierarchyTraj_fst_snd_congr`.
* `\label{eq:arprocess}`: `Matrix.coupledARCoeff`, `Matrix.coupledARTraj`,
  `Matrix.coupledARTraj_inr_congr`, `Matrix.coupledARTraj_fin4_inr_congr`.
* `\label{fig:basketballLandmarks}` and multi-event SPA II (`BasketballExample.tex` lines 20–47):
  `Matrix.foldCourtPoint`, `Matrix.basketballLandmarks`, `Matrix.basketballCornerWeights`,
  `Matrix.foldCourtPoint_mem_convexHull_basketballLandmarks`,
  `Matrix.exists_probVecSet_basketballLandmarks_foldCourtPoint_of_court`,
  `Matrix.basketballLandmarks_interior_mem_convexHull_corners`,
  `Matrix.exists_ne_probVecSet_basketballLandmarks_forty_zero`,
  `Matrix.barycentricProj_basketballLandmarks_forty_zero`, `Matrix.concatEventMatrices`,
  `Matrix.concatEventMatrices_mem_colStochasticSet`, `Matrix.spaTwoLoss_concatEventMatrices_sq`.

-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.Frobenius

namespace Papers.arxiv_2203_05993

/-! ### 1. Coupled two-species logistic map -/

section CoupledLogisticMap

/-- One-dimensional logistic map `x ↦ r * x * (1 - x)` with growth parameter `r`. -/
def logisticMap (r x : ℝ) : ℝ := r * x * (1 - x)

/-- Definitional expansion of `Matrix.logisticMap`. -/
theorem logisticMap_def (r x : ℝ) : logisticMap r x = r * x * (1 - x) := rfl

@[simp, grind =]
theorem logisticMap_zero_right (r : ℝ) : logisticMap r 0 = 0 := by simp [logisticMap_def]

@[simp, grind =]
theorem logisticMap_one_right (r : ℝ) : logisticMap r 1 = 0 := by simp [logisticMap_def]

/-- For any nonzero parameter `r ≠ 0`, `(r - 1) / r` is a fixed point of `Matrix.logisticMap r`. -/
theorem logisticMap_fixedPoint {r : ℝ} (hr : r ≠ 0) :
    logisticMap r ((r - 1) / r) = (r - 1) / r := by
  rw [logisticMap_def]; field_simp; ring

/-- When `r ∈ [0, 4]`, `Matrix.logisticMap r` maps the unit interval `[0, 1]` into `[0, 1]`. -/
theorem logisticMap_mem_Icc {r x : ℝ} (hr : r ∈ Set.Icc 0 4) (hx : x ∈ Set.Icc 0 1) :
    logisticMap r x ∈ Set.Icc 0 1 := by
  rcases hr with ⟨hr0, hr4⟩
  rcases hx with ⟨hx0, hx1⟩
  rw [logisticMap_def]
  refine ⟨mul_nonneg (mul_nonneg hr0 hx0) (sub_nonneg.mpr hx1), ?_⟩
  have hprod_nonneg : 0 ≤ x * (1 - x) := mul_nonneg hx0 (sub_nonneg.mpr hx1)
  have hquarter : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * x - 1)]
  nlinarith

/-- First-species update `(x, y) ↦ 3.8 * x * (1 - x) - 0.02 * y * x` in the coupled two-species
logistic system. -/
noncomputable def sugiharaLogisticX (x y : ℝ) : ℝ := 3.8 * x * (1 - x) - 0.02 * y * x

/-- Definitional expansion of `Matrix.sugiharaLogisticX`. -/
theorem sugiharaLogisticX_def (x y : ℝ) :
    sugiharaLogisticX x y = 3.8 * x * (1 - x) - 0.02 * y * x := rfl

/-- Second-species update `(x, y) ↦ 3.5 * y * (1 - y) - 0.1 * x * y` in the coupled two-species
logistic system. -/
noncomputable def sugiharaLogisticY (x y : ℝ) : ℝ := 3.5 * y * (1 - y) - 0.1 * x * y

/-- Definitional expansion of `Matrix.sugiharaLogisticY`. -/
theorem sugiharaLogisticY_def (x y : ℝ) :
    sugiharaLogisticY x y = 3.5 * y * (1 - y) - 0.1 * x * y := rfl

/-- Coupled two-species logistic map `(x, y) ↦ (sugiharaLogisticX x y, sugiharaLogisticY x y)`. -/
noncomputable def sugiharaLogisticStep (p : ℝ × ℝ) : ℝ × ℝ :=
  (sugiharaLogisticX p.1 p.2, sugiharaLogisticY p.1 p.2)

/-- Definitional expansion of `Matrix.sugiharaLogisticStep`. -/
theorem sugiharaLogisticStep_def (p : ℝ × ℝ) :
    sugiharaLogisticStep p = (sugiharaLogisticX p.1 p.2, sugiharaLogisticY p.1 p.2) := rfl

@[simp, grind =]
theorem sugiharaLogisticStep_fst (p : ℝ × ℝ) :
    (sugiharaLogisticStep p).1 = sugiharaLogisticX p.1 p.2 := rfl

@[simp, grind =]
theorem sugiharaLogisticStep_snd (p : ℝ × ℝ) :
    (sugiharaLogisticStep p).2 = sugiharaLogisticY p.1 p.2 := rfl

/-- Initial condition `(0.8, 0.8)` for the coupled two-species logistic system. -/
noncomputable def sugiharaInit : ℝ × ℝ := (0.8, 0.8)

/-- Definitional expansion of `Matrix.sugiharaInit`. -/
theorem sugiharaInit_def : sugiharaInit = (0.8, 0.8) := rfl

/-- Cross-partial derivative `∂(sugiharaLogisticX x y)/∂y = -0.02 * x` measuring the instantaneous
sensitivity of `X_t` to `Y_{t-1}`. -/
theorem deriv_sugiharaLogisticX_right (x y : ℝ) :
    deriv (fun y' ↦ sugiharaLogisticX x y') y = -0.02 * x := by
  have hd : HasDerivAt (fun y' ↦ 3.8 * x * (1 - x) - 0.02 * y' * x)
      (0 - (0.02 * 1) * x) y :=
    (hasDerivAt_const y (3.8 * x * (1 - x))).sub
      (((hasDerivAt_id' y).const_mul (0.02 : ℝ)).mul_const x)
  have hfun : (fun y' ↦ sugiharaLogisticX x y') =
      fun y' ↦ 3.8 * x * (1 - x) - 0.02 * y' * x := rfl
  rw [hfun, hd.deriv]; ring

/-- Cross-partial derivative `∂(sugiharaLogisticY x y)/∂x = -0.1 * y` measuring the instantaneous
sensitivity of `Y_t` to `X_{t-1}`. -/
theorem deriv_sugiharaLogisticY_left (x y : ℝ) :
    deriv (fun x' ↦ sugiharaLogisticY x' y) x = -0.1 * y := by
  have hd : HasDerivAt (fun x' ↦ 3.5 * y * (1 - y) - 0.1 * x' * y)
      (0 - (0.1 * 1) * y) x :=
    (hasDerivAt_const x (3.5 * y * (1 - y))).sub
      (((hasDerivAt_id' x).const_mul (0.1 : ℝ)).mul_const y)
  have hfun : (fun x' ↦ sugiharaLogisticY x' y) =
      fun x' ↦ 3.5 * y * (1 - y) - 0.1 * x' * y := rfl
  rw [hfun, hd.deriv]; ring

/-- At any symmetric state `(x, x)`, the magnitude of the `X → Y` cross-partial derivative is
five times the magnitude of the `Y → X` cross-partial derivative, and strictly positive whenever
`x ≠ 0` (in particular at `sugiharaInit = (0.8, 0.8)`). -/
theorem abs_deriv_sugiharaLogisticY_eq_five_mul (x : ℝ) :
    |deriv (fun x' ↦ sugiharaLogisticY x' x) x| =
      5 * |deriv (fun y' ↦ sugiharaLogisticX x y') x| := by
  rw [deriv_sugiharaLogisticY_left, deriv_sugiharaLogisticX_right, abs_mul, abs_mul]
  norm_num
  ring

/-- At `sugiharaInit = (0.8, 0.8)`, the `Y → X` sensitivity magnitude is strictly positive and
strictly smaller than the `X → Y` sensitivity magnitude. -/
theorem abs_deriv_sugiharaInit_lt :
    0 < |deriv (fun y' ↦ sugiharaLogisticX sugiharaInit.1 y') sugiharaInit.2| ∧
      |deriv (fun y' ↦ sugiharaLogisticX sugiharaInit.1 y') sugiharaInit.2| <
        |deriv (fun x' ↦ sugiharaLogisticY x' sugiharaInit.2) sugiharaInit.1| := by
  rw [sugiharaInit_def, deriv_sugiharaLogisticX_right, deriv_sugiharaLogisticY_left]
  norm_num

/-- Under lossless 1D landmark representations `![p.1] = LX *ᵥ γX` and `![p.2] = LY *ᵥ γY`, the
barycentric update of the `Y`-species under `Matrix.sugiharaLogisticStep` coincides with
`Matrix.coupledBarycentricStep`. -/
theorem barycentricProj_sugiharaLogisticStep_snd {KX KY : ℕ}
    (LX : Matrix (Fin 1) (Fin KX) ℝ) (LY : Matrix (Fin 1) (Fin KY) ℝ) [NeZero KY]
    {p : ℝ × ℝ} {γX : Fin KX → ℝ} {γY : Fin KY → ℝ}
    (hx : (![p.1] : Fin 1 → ℝ) = LX *ᵥ γX) (hy : (![p.2] : Fin 1 → ℝ) = LY *ᵥ γY) :
    barycentricProj LY ![(sugiharaLogisticStep p).2] γY =
      coupledBarycentricStep LX LY
        (fun yVec xVec ↦ ![sugiharaLogisticY (xVec 0) (yVec 0)]) γX γY :=
  barycentricProj_coupled_eq_coupledBarycentricStep LX LY
    (fun yVec xVec ↦ ![sugiharaLogisticY (xVec 0) (yVec 0)]) hx hy rfl

end CoupledLogisticMap

/-! ### 2. Hierarchical bistable diffusion drift and Euler–Maruyama scheme -/

section HierarchicalDiffusion

/-- Autonomous bistable drift `G(x) = (0, -10 * (x₁³ - x₁))` governing the top-level diffusion
process `C_t` in `ℝ²`. -/
def bistableDriftG (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![0, -10 * (x 1 ^ 3 - x 1)]

/-- Definitional expansion of `Matrix.bistableDriftG`. -/
theorem bistableDriftG_def (x : Fin 2 → ℝ) :
    bistableDriftG x = ![0, -10 * (x 1 ^ 3 - x 1)] :=
  rfl

/-- `Matrix.bistableDriftG x` vanishes if and only if `x 1 ∈ {-1, 0, 1}`. -/
theorem bistableDriftG_eq_zero_iff (x : Fin 2 → ℝ) :
    bistableDriftG x = 0 ↔ x 1 = -1 ∨ x 1 = 0 ∨ x 1 = 1 := by
  constructor
  · intro h
    have h1 : -10 * (x 1 ^ 3 - x 1) = 0 := by
      simpa [bistableDriftG_def] using congr_fun h 1
    have hfac : (x 1 + 1) * (x 1 * (x 1 - 1)) = 0 := by linarith [show
      -10 * (x 1 ^ 3 - x 1) = -10 * ((x 1 + 1) * (x 1 * (x 1 - 1))) by ring]
    rcases mul_eq_zero.mp hfac with h_neg | h_rest
    · exact Or.inl (by linarith)
    · rcases mul_eq_zero.mp h_rest with h_zero | h_pos
      · exact Or.inr (Or.inl h_zero)
      · exact Or.inr (Or.inr (by linarith))
  · intro h
    ext i
    fin_cases i
    · simp [bistableDriftG_def]
    · rcases h with h1 | h0 | h1
      · simp [bistableDriftG_def, h1]; ring
      · simp [bistableDriftG_def, h0]
      · simp [bistableDriftG_def, h1]

private lemma deriv_bistablePotentialForce (u : ℝ) :
    deriv (fun v : ℝ ↦ -10 * (v ^ 3 - v)) u = -10 * (3 * u ^ 2 - 1) := by
  have hfun : (fun v : ℝ ↦ -10 * (v ^ 3 - v)) = fun v : ℝ ↦ -10 * (v * v * v - v) := by
    ext v
    ring
  have hd : HasDerivAt (fun v : ℝ ↦ -10 * (v * v * v - v))
      ((-10 : ℝ) * (((1 * u + u * 1) * u + (u * u) * 1) - 1)) u :=
    (((((hasDerivAt_id' u).mul (hasDerivAt_id' u)).mul (hasDerivAt_id' u)).sub
      (hasDerivAt_id' u)).const_mul (-10 : ℝ))
  rw [hfun, hd.deriv]
  ring

/-- Linearized restoring derivative `-20 < 0` of the second coordinate of `Matrix.bistableDriftG`
at the metastable equilibrium `x₁ = 1`. -/
theorem deriv_bistablePotentialForce_one :
    deriv (fun u : ℝ ↦ -10 * (u ^ 3 - u)) 1 = -20 := by
  rw [deriv_bistablePotentialForce]
  norm_num

/-- Linearized restoring derivative `-20 < 0` of the second coordinate of `Matrix.bistableDriftG`
at the metastable equilibrium `x₁ = -1`. -/
theorem deriv_bistablePotentialForce_neg_one :
    deriv (fun u : ℝ ↦ -10 * (u ^ 3 - u)) (-1) = -20 := by
  rw [deriv_bistablePotentialForce]
  norm_num

/-- Auxiliary metastable drift `H(x) = (-(x₀³ - x₀), -1)` appearing in the subordinate processes
`B_t` and `A_t`. -/
def metastableDriftH (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![-(x 0 ^ 3 - x 0), -1]

/-- Definitional expansion of `Matrix.metastableDriftH`. -/
theorem metastableDriftH_def (x : Fin 2 → ℝ) : metastableDriftH x = ![-(x 0 ^ 3 - x 0), -1] := rfl

/-- Drift `α • H(b) - 10 • (b - c)` of the intermediate process `B_t` driven by `C_t`. -/
def hierarchicalDriftB (α : ℝ) (b c : Fin 2 → ℝ) : Fin 2 → ℝ :=
  α • metastableDriftH b - (10 : ℝ) • (b - c)

/-- Definitional expansion of `Matrix.hierarchicalDriftB`. -/
theorem hierarchicalDriftB_def (α : ℝ) (b c : Fin 2 → ℝ) :
    hierarchicalDriftB α b c = α • metastableDriftH b - (10 : ℝ) • (b - c) := rfl

/-- Drift `α • H(a) - 5 • (a - b) - 5 • (a - c)` of the bottom process `A_t` driven equally by
`B_t` and `C_t`. -/
def hierarchicalDriftA (α : ℝ) (a b c : Fin 2 → ℝ) : Fin 2 → ℝ :=
  α • metastableDriftH a - (5 : ℝ) • (a - b) - (5 : ℝ) • (a - c)

/-- Definitional expansion of `Matrix.hierarchicalDriftA`. -/
theorem hierarchicalDriftA_def (α : ℝ) (a b c : Fin 2 → ℝ) :
    hierarchicalDriftA α a b c =
      α • metastableDriftH a - (5 : ℝ) • (a - b) - (5 : ℝ) • (a - c) := rfl

/-- One Euler–Maruyama discretization step for the hierarchical triple `(C, B, A)` in
`(ℝ²) × (ℝ²) × (ℝ²)` with step size `Δt`, autonomy parameter `α`, diffusion matrix `σC` on `C`,
isotropic diffusion scales `σB, σA` on `B, A`, and Brownian increment `w = (dW_C, dW_B, dW_A)`. -/
def eulerMaruyamaHierarchyStep (α Δt : ℝ) (σC : Matrix (Fin 2) (Fin 2) ℝ) (σB σA : ℝ)
    (s w : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (s.1 + Δt • bistableDriftG s.1 + σC *ᵥ w.1,
   s.2.1 + Δt • hierarchicalDriftB α s.2.1 s.1 + σB • w.2.1,
   s.2.2 + Δt • hierarchicalDriftA α s.2.2 s.2.1 s.1 + σA • w.2.2)

/-- Definitional expansion of `Matrix.eulerMaruyamaHierarchyStep`. -/
theorem eulerMaruyamaHierarchyStep_def (α Δt : ℝ) (σC : Matrix (Fin 2) (Fin 2) ℝ) (σB σA : ℝ)
    (s w : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    eulerMaruyamaHierarchyStep α Δt σC σB σA s w =
      (s.1 + Δt • bistableDriftG s.1 + σC *ᵥ w.1,
       s.2.1 + Δt • hierarchicalDriftB α s.2.1 s.1 + σB • w.2.1,
       s.2.2 + Δt • hierarchicalDriftA α s.2.2 s.2.1 s.1 + σA • w.2.2) :=
  rfl

/-- Iterated Euler–Maruyama trajectory `t ↦ (C_t, B_t, A_t)` starting from `init = (c₀, b₀, a₀)`
under Brownian increment sequence `dW`. -/
def eulerMaruyamaHierarchyTraj (α Δt : ℝ) (σC : Matrix (Fin 2) (Fin 2) ℝ) (σB σA : ℝ)
    (init : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ))
    (dW : ℕ → (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    ℕ → (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)
  | 0 => init
  | t + 1 =>
      eulerMaruyamaHierarchyStep α Δt σC σB σA
        (eulerMaruyamaHierarchyTraj α Δt σC σB σA init dW t) (dW t)

@[simp, grind =]
theorem eulerMaruyamaHierarchyTraj_zero (α Δt : ℝ) (σC : Matrix (Fin 2) (Fin 2) ℝ) (σB σA : ℝ)
    (init : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ))
    (dW : ℕ → (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    eulerMaruyamaHierarchyTraj α Δt σC σB σA init dW 0 = init :=
  rfl

@[simp, grind =]
theorem eulerMaruyamaHierarchyTraj_succ (α Δt : ℝ) (σC : Matrix (Fin 2) (Fin 2) ℝ) (σB σA : ℝ)
    (init : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ))
    (dW : ℕ → (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : ℕ) :
    eulerMaruyamaHierarchyTraj α Δt σC σB σA init dW (t + 1) =
      eulerMaruyamaHierarchyStep α Δt σC σB σA
        (eulerMaruyamaHierarchyTraj α Δt σC σB σA init dW t) (dW t) :=
  rfl

/-- Autonomy of `C_t` in the `C → B → A` Euler–Maruyama hierarchy: the `C_t` trajectory depends
only on `(Δt, σC)`, the initial value `c₀ = init.1`, and the `dW_C` noise increments, remaining
completely invariant under changes to `(α, σB, σA)`, `(b₀, a₀)`, and `(dW_B, dW_A)`. -/
theorem eulerMaruyamaHierarchyTraj_fst_congr {α₁ α₂ Δt : ℝ} {σC : Matrix (Fin 2) (Fin 2) ℝ}
    {σB₁ σB₂ σA₁ σA₂ : ℝ}
    {init₁ init₂ : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    {dW₁ dW₂ : ℕ → (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)} {t : ℕ}
    (h_init : init₁.1 = init₂.1)
    (h_dW : ∀ s < t, (dW₁ s).1 = (dW₂ s).1) :
    (eulerMaruyamaHierarchyTraj α₁ Δt σC σB₁ σA₁ init₁ dW₁ t).1 =
      (eulerMaruyamaHierarchyTraj α₂ Δt σC σB₂ σA₂ init₂ dW₂ t).1 := by
  induction t with
  | zero => exact h_init
  | succ t ih =>
      have h_prev := ih fun s hs ↦ h_dW s (Nat.lt_succ_of_lt hs)
      have h_curr := h_dW t (Nat.lt_succ_self t)
      simp [eulerMaruyamaHierarchyStep_def, h_prev, h_curr]

/-- Autonomy of `(C_t, B_t)` from `A` in the `C → B → A` Euler–Maruyama hierarchy: both `C_t` and
`B_t` are completely invariant under changes to `σA`, the initial state `a₀ = init.2.2`, and the
`dW_A` noise increments. -/
theorem eulerMaruyamaHierarchyTraj_fst_snd_congr {α Δt : ℝ} {σC : Matrix (Fin 2) (Fin 2) ℝ}
    {σB σA₁ σA₂ : ℝ}
    {init₁ init₂ : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    {dW₁ dW₂ : ℕ → (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)} {t : ℕ}
    (h_init_c : init₁.1 = init₂.1) (h_init_b : init₁.2.1 = init₂.2.1)
    (h_dW : ∀ s < t, (dW₁ s).1 = (dW₂ s).1 ∧ (dW₁ s).2.1 = (dW₂ s).2.1) :
    (eulerMaruyamaHierarchyTraj α Δt σC σB σA₁ init₁ dW₁ t).1 =
        (eulerMaruyamaHierarchyTraj α Δt σC σB σA₂ init₂ dW₂ t).1 ∧
      (eulerMaruyamaHierarchyTraj α Δt σC σB σA₁ init₁ dW₁ t).2.1 =
        (eulerMaruyamaHierarchyTraj α Δt σC σB σA₂ init₂ dW₂ t).2.1 := by
  induction t with
  | zero => exact ⟨h_init_c, h_init_b⟩
  | succ t ih =>
      obtain ⟨hc, hb⟩ := ih fun s hs ↦ h_dW s (Nat.lt_succ_of_lt hs)
      obtain ⟨hwc, hwb⟩ := h_dW t (Nat.lt_succ_self t)
      simp [eulerMaruyamaHierarchyStep_def, hc, hb, hwc, hwb]

end HierarchicalDiffusion

/-! ### 3. Unidirectional multidimensional autoregressive `AR(q)` process -/

section CoupledAutoregressive

/-- Block-upper-triangular `(d + d) × (d + d)` autoregressive lag matrix
`[[φXX, φYX], [0, φYY]]` coupling `Y` into `X` while keeping `Y` uninfluenced by `X`. -/
def coupledARCoeff {d : ℕ} (φXX φYX φYY : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks φXX φYX 0 φYY

/-- Definitional expansion of `Matrix.coupledARCoeff`. -/
theorem coupledARCoeff_def {d : ℕ} (φXX φYX φYY : Matrix (Fin d) (Fin d) ℝ) :
    coupledARCoeff φXX φYX φYY = Matrix.fromBlocks φXX φYX 0 φYY := rfl

@[simp, grind =]
theorem coupledARCoeff_mulVec_inl {d : ℕ} (φXX φYX φYY : Matrix (Fin d) (Fin d) ℝ)
    (z : Fin d ⊕ Fin d → ℝ) (k : Fin d) :
    (coupledARCoeff φXX φYX φYY *ᵥ z) (Sum.inl k) =
      (φXX *ᵥ (z ∘ Sum.inl) + φYX *ᵥ (z ∘ Sum.inr)) k := by
  rw [coupledARCoeff_def, fromBlocks_mulVec]; simp

@[simp, grind =]
theorem coupledARCoeff_mulVec_inr {d : ℕ} (φXX φYX φYY : Matrix (Fin d) (Fin d) ℝ)
    (z : Fin d ⊕ Fin d → ℝ) (k : Fin d) :
    (coupledARCoeff φXX φYX φYY *ᵥ z) (Sum.inr k) = (φYY *ᵥ (z ∘ Sum.inr)) k := by
  rw [coupledARCoeff_def, fromBlocks_mulVec]; simp

/-- Order-`q` coupled multidimensional autoregressive trajectory `(X_t, Y_t) : Fin d ⊕ Fin d → ℝ`
with initial history `init` on `0 ≤ t < q` and innovation sequence `ε` for `t ≥ q`. -/
def coupledARTraj {d q : ℕ} (φXX φYX φYY : Fin q → Matrix (Fin d) (Fin d) ℝ)
    (init : Fin q → Fin d ⊕ Fin d → ℝ) (ε : ℕ → Fin d ⊕ Fin d → ℝ) :
    ℕ → Fin d ⊕ Fin d → ℝ
  | t =>
      if ht : t < q then init ⟨t, ht⟩
      else
        (∑ i : Fin q,
          coupledARCoeff (φXX i) (φYX i) (φYY i) *ᵥ
            coupledARTraj φXX φYX φYY init ε (t - 1 - i.1)) + ε t
termination_by t => t
decreasing_by
  have := i.isLt
  omega

/-- On the initial window `t < q`, `Matrix.coupledARTraj` returns `init ⟨t, ht⟩`. -/
theorem coupledARTraj_of_lt {d q : ℕ} (φXX φYX φYY : Fin q → Matrix (Fin d) (Fin d) ℝ)
    (init : Fin q → Fin d ⊕ Fin d → ℝ) (ε : ℕ → Fin d ⊕ Fin d → ℝ) {t : ℕ} (ht : t < q) :
    coupledARTraj φXX φYX φYY init ε t = init ⟨t, ht⟩ := by
  rw [coupledARTraj]
  simp [ht]

/-- For `q ≤ t`, `Matrix.coupledARTraj` satisfies the order-`q` autoregressive recurrence. -/
theorem coupledARTraj_of_ge {d q : ℕ} (φXX φYX φYY : Fin q → Matrix (Fin d) (Fin d) ℝ)
    (init : Fin q → Fin d ⊕ Fin d → ℝ) (ε : ℕ → Fin d ⊕ Fin d → ℝ) {t : ℕ} (ht : q ≤ t) :
    coupledARTraj φXX φYX φYY init ε t =
      (∑ i : Fin q,
        coupledARCoeff (φXX i) (φYX i) (φYY i) *ᵥ
          coupledARTraj φXX φYX φYY init ε (t - 1 - i.1)) + ε t := by
  rw [coupledARTraj]
  simp [not_lt.mpr ht]

/-- Unidirectional autonomy of the `Y_t` block in `Matrix.coupledARTraj`: at every time `t : ℕ`,
`fun k ↦ coupledARTraj ... t (Sum.inr k)` depends solely on `φYY`, the initial `Y`-history, and
the `Y`-innovations up to time `t`, invariant under arbitrary changes to `(φXX, φYX)` and all
`X`-components of `init` and `ε`. -/
theorem coupledARTraj_inr_congr {d q : ℕ}
    (φXX₁ φYX₁ φXX₂ φYX₂ φYY : Fin q → Matrix (Fin d) (Fin d) ℝ)
    {init₁ init₂ : Fin q → Fin d ⊕ Fin d → ℝ}
    {ε₁ ε₂ : ℕ → Fin d ⊕ Fin d → ℝ} {t : ℕ}
    (h_init : ∀ (i : Fin q) (k : Fin d), init₁ i (Sum.inr k) = init₂ i (Sum.inr k))
    (h_ε : ∀ s ≤ t, ∀ k : Fin d, ε₁ s (Sum.inr k) = ε₂ s (Sum.inr k)) :
    (fun k : Fin d ↦ coupledARTraj φXX₁ φYX₁ φYY init₁ ε₁ t (Sum.inr k)) =
      (fun k : Fin d ↦ coupledARTraj φXX₂ φYX₂ φYY init₂ ε₂ t (Sum.inr k)) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
      by_cases ht : t < q
      · ext k
        simp [coupledARTraj_of_lt _ _ _ _ _ ht, h_init ⟨t, ht⟩ k]
      · have hge : q ≤ t := not_lt.mp ht
        ext k
        rw [coupledARTraj_of_ge _ _ _ _ _ hge, coupledARTraj_of_ge _ _ _ _ _ hge]
        simp only [Pi.add_apply, Finset.sum_apply, coupledARCoeff_mulVec_inr]
        have h_sum :
            ∑ i : Fin q,
                (φYY i *ᵥ (coupledARTraj φXX₁ φYX₁ φYY init₁ ε₁ (t - 1 - i.1) ∘ Sum.inr)) k =
              ∑ i : Fin q,
                (φYY i *ᵥ (coupledARTraj φXX₂ φYX₂ φYY init₂ ε₂ (t - 1 - i.1) ∘ Sum.inr)) k := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hlt : t - 1 - i.1 < t := by
            have := i.isLt
            omega
          have h_sub := ih (t - 1 - i.1) hlt fun s hs ↦ h_ε s (by omega)
          exact congr_fun (congr_arg (φYY i *ᵥ ·) h_sub) k
        rw [h_sum, h_ε t le_rfl k]

/-- Four-dimensional (`d = 4`) specialization of `Matrix.coupledARTraj_inr_congr` matching the
coupled `(ℝ⁴, ℝ⁴)` `AR(q)` benchmark system. -/
theorem coupledARTraj_fin4_inr_congr {q : ℕ}
    (φXX₁ φYX₁ φXX₂ φYX₂ φYY : Fin q → Matrix (Fin 4) (Fin 4) ℝ)
    {init₁ init₂ : Fin q → Fin 4 ⊕ Fin 4 → ℝ}
    {ε₁ ε₂ : ℕ → Fin 4 ⊕ Fin 4 → ℝ} {t : ℕ}
    (h_init : ∀ (i : Fin q) (k : Fin 4), init₁ i (Sum.inr k) = init₂ i (Sum.inr k))
    (h_ε : ∀ s ≤ t, ∀ k : Fin 4, ε₁ s (Sum.inr k) = ε₂ s (Sum.inr k)) :
    (fun k : Fin 4 ↦ coupledARTraj φXX₁ φYX₁ φYY init₁ ε₁ t (Sum.inr k)) =
      (fun k : Fin 4 ↦ coupledARTraj φXX₂ φYX₂ φYY init₂ ε₂ t (Sum.inr k)) :=
  coupledARTraj_inr_congr φXX₁ φYX₁ φXX₂ φYX₂ φYY h_init h_ε

end CoupledAutoregressive

/-! ### 4. Basketball half-court landmark geometry and multi-event SPA II -/

section BasketballGeometry

/-- Half-court reflection `p ↦ (|p 0|, p 1)` folding court coordinates across the center line
`x = 0` onto the right half-court. -/
def foldCourtPoint (p : Fin 2 → ℝ) : Fin 2 → ℝ := ![|p 0|, p 1]

/-- Definitional expansion of `Matrix.foldCourtPoint`. -/
theorem foldCourtPoint_def (p : Fin 2 → ℝ) : foldCourtPoint p = ![|p 0|, p 1] := rfl

@[simp, grind =]
theorem foldCourtPoint_zero (p : Fin 2 → ℝ) : foldCourtPoint p 0 = |p 0| := rfl

@[simp, grind =]
theorem foldCourtPoint_one (p : Fin 2 → ℝ) : foldCourtPoint p 1 = p 1 := rfl

/-- The seven right-half-court landmark vectors in `ℝ²` (in feet): four boundary corners
`(48.5, -27.5)`, `(48.5, 27.5)`, `(0, -27.5)`, `(0, 27.5)` and three interior landmarks
`(20, 15)`, `(20, -15)`, `(40, 0)`. -/
noncomputable def basketballLandmarkCol : Fin 7 → Fin 2 → ℝ
  | 0 => ![48.5, -27.5]
  | 1 => ![48.5, 27.5]
  | 2 => ![0, -27.5]
  | 3 => ![0, 27.5]
  | 4 => ![20, 15]
  | 5 => ![20, -15]
  | 6 => ![40, 0]

/-- The `2 × 7` basketball landmark matrix `Σ` whose columns are `Matrix.basketballLandmarkCol`. -/
noncomputable def basketballLandmarks : Matrix (Fin 2) (Fin 7) ℝ :=
  Matrix.of fun d k ↦ basketballLandmarkCol k d

/-- Definitional expansion of `Matrix.basketballLandmarks`. -/
theorem basketballLandmarks_def :
    basketballLandmarks = Matrix.of fun d k ↦ basketballLandmarkCol k d := rfl

@[simp, grind =]
theorem basketballLandmarks_col (k : Fin 7) :
    basketballLandmarks.col k = basketballLandmarkCol k := rfl

/-- Explicit bilinear barycentric weights in `Fin 7 → ℝ` supported on the four corner landmarks
`0..3` for a point `q : Fin 2 → ℝ`. -/
noncomputable def basketballCornerWeights (q : Fin 2 → ℝ) : Fin 7 → ℝ :=
  let u := q 0 / 48.5
  let v := (q 1 + 27.5) / 55
  ![u * (1 - v), u * v, (1 - u) * (1 - v), (1 - u) * v, 0, 0, 0]

/-- Definitional expansion of `Matrix.basketballCornerWeights`. -/
theorem basketballCornerWeights_def (q : Fin 2 → ℝ) :
    basketballCornerWeights q =
      let u := q 0 / 48.5
      let v := (q 1 + 27.5) / 55
      ![u * (1 - v), u * v, (1 - u) * (1 - v), (1 - u) * v, 0, 0, 0] :=
  rfl

/-- `Matrix.basketballCornerWeights q` reconstructs any vector `q : Fin 2 → ℝ` linearly via
`Matrix.basketballLandmarks`. -/
@[simp, grind =]
theorem basketballLandmarks_mulVec_cornerWeights (q : Fin 2 → ℝ) :
    basketballLandmarks *ᵥ basketballCornerWeights q = q := by
  ext d
  fin_cases d <;>
    simp [mulVec, dotProduct, Fin.sum_univ_seven, basketballLandmarks_def,
      basketballLandmarkCol, basketballCornerWeights_def] <;>
    ring

/-- For any point `q` in the right-half-court rectangle `[0, 48.5] × [-27.5, 27.5]`,
`Matrix.basketballCornerWeights q` belongs to `TauCeti.probVecSet 7`. -/
theorem basketballCornerWeights_mem_probVecSet {q : Fin 2 → ℝ}
    (hq0 : q 0 ∈ Set.Icc 0 48.5) (hq1 : q 1 ∈ Set.Icc (-27.5) 27.5) :
    basketballCornerWeights q ∈ TauCeti.probVecSet 7 := by
  rcases hq0 with ⟨hq0_lo, hq0_hi⟩
  rcases hq1 with ⟨hq1_lo, hq1_hi⟩
  have hu0 : 0 ≤ q 0 / 48.5 := div_nonneg hq0_lo (by norm_num)
  have hu1 : q 0 / 48.5 ≤ 1 := (div_le_one (by norm_num)).mpr hq0_hi
  have hv0 : 0 ≤ (q 1 + 27.5) / 55 := div_nonneg (by norm_num; linarith) (by norm_num)
  have hv1 : (q 1 + 27.5) / 55 ≤ 1 := (div_le_one (by norm_num)).mpr (by norm_num; linarith)
  rw [TauCeti.mem_probVecSet_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp only [basketballCornerWeights_def]
    · exact mul_nonneg hu0 (sub_nonneg.mpr hv1)
    · exact mul_nonneg hu0 hv0
    · exact mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hv1)
    · exact mul_nonneg (sub_nonneg.mpr hu1) hv0
    · simp
    · simp
    · simp
  · simp [Fin.sum_univ_seven, basketballCornerWeights_def]
    ring

/-- Every court position `p : Fin 2 → ℝ` within the padded court bounds `|p 0| ≤ 48.5` and
`|p 1| ≤ 27.5` folds into the convex hull of the columns of `Matrix.basketballLandmarks` and
admits lossless barycentric coordinates in `TauCeti.probVecSet 7`. -/
theorem foldCourtPoint_mem_convexHull_basketballLandmarks {p : Fin 2 → ℝ}
    (hx : |p 0| ≤ 48.5) (hy : |p 1| ≤ 27.5) :
    foldCourtPoint p ∈ convexHull ℝ (Set.range basketballLandmarks.col) := by
  rw [mem_convexHull_range_col_iff_exists_probVecSet]
  refine ⟨basketballCornerWeights (foldCourtPoint p),
    basketballCornerWeights_mem_probVecSet ⟨abs_nonneg (p 0), hx⟩ (abs_le.mp hy),
    basketballLandmarks_mulVec_cornerWeights (foldCourtPoint p)⟩

/-- Every player position `p : Fin 2 → ℝ` on the `94 × 50` ft regulation basketball court
(`|p 0| ≤ 47` and `|p 1| ≤ 25`) admits lossless barycentric coordinates in `TauCeti.probVecSet 7`
for `Matrix.foldCourtPoint p`. -/
theorem exists_probVecSet_basketballLandmarks_foldCourtPoint_of_court {p : Fin 2 → ℝ}
    (hx : |p 0| ≤ 47) (hy : |p 1| ≤ 25) :
    ∃ γ ∈ TauCeti.probVecSet 7, basketballLandmarks *ᵥ γ = foldCourtPoint p :=
  (mem_convexHull_range_col_iff_exists_probVecSet basketballLandmarks (foldCourtPoint p)).mp
    (foldCourtPoint_mem_convexHull_basketballLandmarks (by linarith) (by linarith))

/-- Each of the three interior landmarks `(20, 15)`, `(20, -15)`, and `(40, 0)` (columns `4`, `5`,
`6` of `Matrix.basketballLandmarks`) lies in the convex hull of the four boundary corner columns
`{0, 1, 2, 3}`. -/
theorem basketballLandmarks_interior_mem_convexHull_corners {k : Fin 7}
    (hk : k = 4 ∨ k = 5 ∨ k = 6) :
    basketballLandmarks.col k ∈
      convexHull ℝ (basketballLandmarks.col '' ({0, 1, 2, 3} : Set (Fin 7))) := by
  let q : Fin 2 → ℝ := basketballLandmarks.col k
  let s : Finset (Fin 7) := {0, 1, 2, 3}
  let w : Fin 7 → ℝ := basketballCornerWeights q
  have hq : q 0 ∈ Set.Icc 0 48.5 ∧ q 1 ∈ Set.Icc (-27.5) 27.5 := by
    rcases hk with rfl | rfl | rfl <;>
      simp [q, basketballLandmarkCol, Set.mem_Icc] <;> norm_num
  have hw_prob := basketballCornerWeights_mem_probVecSet hq.1 hq.2
  rw [TauCeti.mem_probVecSet_iff] at hw_prob
  have hw_sum : ∑ i ∈ s, w i = 1 := by
    have h7 := hw_prob.2
    simp only [Fin.sum_univ_seven, basketballCornerWeights_def] at h7
    simpa [s, w, basketballCornerWeights_def, add_assoc] using h7
  have h_lin : ∑ i ∈ s, w i • basketballLandmarks.col i = q := by
    have hmul := basketballLandmarks_mulVec_cornerWeights q
    rw [mulVec_eq_sum_col_smul, Fin.sum_univ_seven] at hmul
    simpa [s, w, basketballCornerWeights_def, add_assoc] using hmul
  have h_cm : s.centerMass w basketballLandmarks.col = q := by
    rw [← affineCombination_eq_centerMass hw_sum,
      Finset.affineCombination_eq_linear_combination s basketballLandmarks.col w hw_sum, h_lin]
  change q ∈ _
  rw [← h_cm]
  refine s.centerMass_mem_convexHull (fun i _ ↦ hw_prob.1 i) (by linarith) (fun i hi ↦ ?_)
  exact ⟨i, by simpa [s] using hi, rfl⟩

/-- The interior landmark `![40, 0]` admits distinct exact barycentric coordinate vectors in
`TauCeti.probVecSet 7` (`Pi.single 6 1` vs. the four-corner bilinear weights). -/
theorem exists_ne_probVecSet_basketballLandmarks_forty_zero :
    ∃ γ₁ ∈ TauCeti.probVecSet 7, ∃ γ₂ ∈ TauCeti.probVecSet 7,
      γ₁ ≠ γ₂ ∧ basketballLandmarks *ᵥ γ₁ = ![40, 0] ∧ basketballLandmarks *ᵥ γ₂ = ![40, 0] := by
  let γ₁ : Fin 7 → ℝ := Pi.single 6 1
  let γ₂ : Fin 7 → ℝ := basketballCornerWeights ![40, 0]
  have hγ₁ : γ₁ ∈ TauCeti.probVecSet 7 := TauCeti.pi_single_one_mem_probVecSet 6
  have hγ₂ : γ₂ ∈ TauCeti.probVecSet 7 :=
    basketballCornerWeights_mem_probVecSet (by simp; norm_num) (by simp; norm_num)
  have hmul₁ : basketballLandmarks *ᵥ γ₁ = ![40, 0] := by
    ext d
    fin_cases d <;>
      simp [γ₁, mulVec, dotProduct, Fin.sum_univ_seven, basketballLandmarks_def,
        basketballLandmarkCol]
  have hmul₂ : basketballLandmarks *ᵥ γ₂ = ![40, 0] :=
    basketballLandmarks_mulVec_cornerWeights ![40, 0]
  have hne : γ₁ ≠ γ₂ := by
    intro h
    have h6 := congr_fun h 6
    simp [γ₁, γ₂, basketballCornerWeights_def] at h6
  exact ⟨γ₁, hγ₁, γ₂, hγ₂, hne, hmul₁, hmul₂⟩

/-- With reference coordinate `Pi.single 6 1`, `Matrix.barycentricProj` at `![40, 0]` uniquely
selects `Pi.single 6 1`. -/
theorem barycentricProj_basketballLandmarks_forty_zero :
    barycentricProj basketballLandmarks ![40, 0] (Pi.single 6 1) = Pi.single 6 1 := by
  refine barycentricProj_self_of_mulVec_eq (TauCeti.pi_single_one_mem_probVecSet 6) ?_
  ext d
  fin_cases d <;>
    simp [mulVec, dotProduct, Fin.sum_univ_seven, basketballLandmarks_def, basketballLandmarkCol]

/-- Horizontal concatenation `[Γ_0 | ⋯ | Γ_{L - 1}]` of `L` multi-event coordinate trajectory
matrices `Γ k : Matrix (Fin K) (Fin (m k)) ℝ` indexed over `Σ k : Fin L, Fin (m k)`. -/
def concatEventMatrices {K L : ℕ} {m : Fin L → ℕ}
    (Γ : ∀ k : Fin L, Matrix (Fin K) (Fin (m k)) ℝ) :
    Matrix (Fin K) (Σ k : Fin L, Fin (m k)) ℝ :=
  Matrix.of fun i p ↦ Γ p.1 i p.2

/-- Definitional expansion of `Matrix.concatEventMatrices`. -/
theorem concatEventMatrices_def {K L : ℕ} {m : Fin L → ℕ}
    (Γ : ∀ k : Fin L, Matrix (Fin K) (Fin (m k)) ℝ) :
    concatEventMatrices Γ = Matrix.of fun i p ↦ Γ p.1 i p.2 := rfl

@[simp, grind =]
theorem concatEventMatrices_apply {K L : ℕ} {m : Fin L → ℕ}
    (Γ : ∀ k : Fin L, Matrix (Fin K) (Fin (m k)) ℝ)
    (i : Fin K) (p : Σ k : Fin L, Fin (m k)) :
    concatEventMatrices Γ i p = Γ p.1 i p.2 := rfl

/-- Horizontal concatenation of column-stochastic event matrices is column-stochastic. -/
theorem concatEventMatrices_mem_colStochasticSet {K L : ℕ} {m : Fin L → ℕ}
    {Γ : ∀ k : Fin L, Matrix (Fin K) (Fin (m k)) ℝ}
    (hΓ : ∀ k : Fin L, Γ k ∈ colStochasticSet (Fin K) (Fin (m k))) :
    concatEventMatrices Γ ∈ colStochasticSet (Fin K) (Σ k : Fin L, Fin (m k)) := by
  rw [mem_colStochasticSet_iff]
  exact ⟨fun i p ↦ (mem_colStochasticSet_iff.mp (hΓ p.1)).1 i p.2,
    fun p ↦ (mem_colStochasticSet_iff.mp (hΓ p.1)).2 p.2⟩

private lemma frobenius_norm_sq_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    ‖A‖ ^ 2 = ∑ i : ι, ∑ j : κ, A i j ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp

/-- Multi-event SPA II squared Frobenius loss splits additively across the `L` individual game
events: `‖[ΓY_0, …, ΓY_{L-1}] - Λ [ΓX_0, …, ΓX_{L-1}]‖_F² = ∑ k, ‖ΓY_k - Λ ΓX_k‖_F²`. -/
theorem spaTwoLoss_concatEventMatrices_sq {KX KY L : ℕ} {m : Fin L → ℕ}
    (ΓY : ∀ k : Fin L, Matrix (Fin KY) (Fin (m k)) ℝ)
    (ΓX : ∀ k : Fin L, Matrix (Fin KX) (Fin (m k)) ℝ)
    (Λ : Matrix (Fin KY) (Fin KX) ℝ) :
    spaTwoLoss (concatEventMatrices ΓY) (concatEventMatrices ΓX) Λ ^ 2 =
      ∑ k : Fin L, spaTwoLoss (ΓY k) (ΓX k) Λ ^ 2 := by
  simp_rw [spaTwoLoss_def, frobenius_norm_sq_eq]
  calc ∑ i : Fin KY, ∑ p : (Σ k : Fin L, Fin (m k)),
          ((concatEventMatrices ΓY - Λ * concatEventMatrices ΓX) i p) ^ 2
      = ∑ i : Fin KY, ∑ k : Fin L, ∑ s : Fin (m k), ((ΓY k - Λ * ΓX k) i s) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        simp [Matrix.mul_apply]
    _ = ∑ k : Fin L, ∑ i : Fin KY, ∑ s : Fin (m k),
          ((ΓY k - Λ * ΓX k) i s) ^ 2 := Finset.sum_comm

end BasketballGeometry

end Papers.arxiv_2203_05993
