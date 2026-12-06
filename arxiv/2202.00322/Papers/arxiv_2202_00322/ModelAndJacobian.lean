module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Götz, "Analysis of an SIR--model
   with global and local infections", arXiv:2202.00322 (v1), https://arxiv.org/abs/2202.00322.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pair-Approximation SIR Model with Global and Local Infections: Vector Field and Jacobian

This module formalizes the four-dimensional pair-approximation SIR ordinary differential equation
system with global transmission probability $p \in [0, 1]$ and local transmission probability
$q = 1 - p$, its $4 \times 4$ Jacobian matrix, Fréchet differentiability on $\{S \neq 0\}$,
the stationary equilibrium reduction to functions of $S$, the factorization
$F_p(S) = \mu(1 - S) G_p(S)$, and the disease-free equilibrium $(1, 0, 2, 0)$.

## Main declarations

- `Papers.arxiv_2202_00322.pairModelRHS`: right-hand side vector field of the 4D ODE system for
  $(S, I, X, Y)$ with transmission rate $\beta$, recovery rate $\gamma$, demographic rate $\mu$,
  and global transmission probability $p$.
- `Papers.arxiv_2202_00322.jacobianMatrix`: explicit $4 \times 4$ Jacobian matrix $J_p(S,I,X,Y)$.
- `Papers.arxiv_2202_00322.hasFDerivAt_pairModelRHS`: proof that `pairModelRHS` is Fréchet
  differentiable at every state with $S \neq 0$ with derivative given by `jacobianMatrix`.
- `Papers.arxiv_2202_00322.pairModelRHS_diseaseFree`: verification that $(1, 0, 2, 0)$ is a
  disease-free equilibrium for all parameters.
- `Papers.arxiv_2202_00322.eqInfected`, `Papers.arxiv_2202_00322.eqActivePairs`,
  `Papers.arxiv_2202_00322.eqSusceptiblePairs`: stationary parametrization of $(I, Y, X)$ in
  terms of $S$ for $q = 1 - p \neq 0$.
- `Papers.arxiv_2202_00322.eqResidualF`, `Papers.arxiv_2202_00322.eqFactorG`,
  `Papers.arxiv_2202_00322.eqResidualF_eq_mul_eqFactorG`,
  `Papers.arxiv_2202_00322.pairModelRHS_eq_zero_iff`: equilibrium reduction and factorization.

## Source correspondence

- `goetz_sir_globallocal.tex` (`arXiv:2202.00322v1`), Section 2
  (lines 59–85, Eq. (1) and Eq. (2)) and Section 3 (lines 91–122,
  stationary parametrization `X(S)` and equilibrium functions `F_p(S)`, `G_p(S)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_00322

/-! ### Four-dimensional pair-approximation ODE vector field -/

/-- Right-hand side of the four-dimensional pair-approximation SIR ODE system
for state vector `x = (S, I, X, Y)` with transmission rate `β`, recovery rate `γ`,
birth/death rate `μ`, and global transmission probability `p` (`q = 1 - p`). -/
noncomputable def pairModelRHS (β γ μ p : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![μ * (1 - x 0) - p * β * x 0 * x 1 - (1 - p) * β / 4 * x 3,
    p * β * x 0 * x 1 + (1 - p) * β / 4 * x 3 - (γ + μ) * x 1,
    μ * (4 * x 0 - 2 * x 2) - 2 * p * β * x 2 * x 1 -
      3 / 8 * (1 - p) * β * (x 2 * x 3 / x 0),
    μ * (4 * x 1 - x 3) + p * β * (2 * x 2 - x 3) * x 1 +
      3 / 8 * (1 - p) * β * (x 2 * x 3 / x 0) -
      (1 - p) * β / 4 * x 3 * (3 / 4 * (x 3 / x 0) + 1) - (γ + μ) * x 3]

/-- Unfolding lemma for `pairModelRHS`. -/
theorem pairModelRHS_def (β γ μ p : ℝ) (x : Fin 4 → ℝ) :
    pairModelRHS β γ μ p x =
      ![μ * (1 - x 0) - p * β * x 0 * x 1 - (1 - p) * β / 4 * x 3,
        p * β * x 0 * x 1 + (1 - p) * β / 4 * x 3 - (γ + μ) * x 1,
        μ * (4 * x 0 - 2 * x 2) - 2 * p * β * x 2 * x 1 -
          3 / 8 * (1 - p) * β * (x 2 * x 3 / x 0),
        μ * (4 * x 1 - x 3) + p * β * (2 * x 2 - x 3) * x 1 +
          3 / 8 * (1 - p) * β * (x 2 * x 3 / x 0) -
          (1 - p) * β / 4 * x 3 * (3 / 4 * (x 3 / x 0) + 1) - (γ + μ) * x 3] := by
  unfold pairModelRHS
  rfl

@[simp]
theorem pairModelRHS_zero (β γ μ p : ℝ) (x : Fin 4 → ℝ) :
    pairModelRHS β γ μ p x 0 =
      μ * (1 - x 0) - p * β * x 0 * x 1 - (1 - p) * β / 4 * x 3 := by
  unfold pairModelRHS
  rfl

@[simp]
theorem pairModelRHS_one (β γ μ p : ℝ) (x : Fin 4 → ℝ) :
    pairModelRHS β γ μ p x 1 =
      p * β * x 0 * x 1 + (1 - p) * β / 4 * x 3 - (γ + μ) * x 1 := by
  unfold pairModelRHS
  rfl

@[simp]
theorem pairModelRHS_two (β γ μ p : ℝ) (x : Fin 4 → ℝ) :
    pairModelRHS β γ μ p x 2 =
      μ * (4 * x 0 - 2 * x 2) - 2 * p * β * x 2 * x 1 -
        3 / 8 * (1 - p) * β * (x 2 * x 3 / x 0) := by
  unfold pairModelRHS
  rfl

@[simp]
theorem pairModelRHS_three (β γ μ p : ℝ) (x : Fin 4 → ℝ) :
    pairModelRHS β γ μ p x 3 =
      μ * (4 * x 1 - x 3) + p * β * (2 * x 2 - x 3) * x 1 +
        3 / 8 * (1 - p) * β * (x 2 * x 3 / x 0) -
        (1 - p) * β / 4 * x 3 * (3 / 4 * (x 3 / x 0) + 1) - (γ + μ) * x 3 := by
  unfold pairModelRHS
  rfl

/-- Recovered compartment density `R = 1 - S - I` under constant normalized population `N = 1`. -/
noncomputable def recoveredCompartment (x : Fin 4 → ℝ) : ℝ :=
  1 - x 0 - x 1

/-- Unfolding lemma for `recoveredCompartment`. -/
theorem recoveredCompartment_def (x : Fin 4 → ℝ) :
    recoveredCompartment x = 1 - x 0 - x 1 := by
  unfold recoveredCompartment
  rfl

/-- Sum of the decoupled pair densities `Z_SR + Z_II + Z_IR + Z_RR = 2 - X - Y`. -/
noncomputable def remainingPairsSum (x : Fin 4 → ℝ) : ℝ :=
  2 - x 2 - x 3

/-- Unfolding lemma for `remainingPairsSum`. -/
theorem remainingPairsSum_def (x : Fin 4 → ℝ) :
    remainingPairsSum x = 2 - x 2 - x 3 := by
  unfold remainingPairsSum
  rfl

/-- Sum of the `S'` and `I'` components cancels all transmission terms. -/
theorem pairModelRHS_zero_add_one (β γ μ p : ℝ) (x : Fin 4 → ℝ) :
    pairModelRHS β γ μ p x 0 + pairModelRHS β γ μ p x 1 =
      μ * (1 - x 0) - (γ + μ) * x 1 := by
  simp only [pairModelRHS_zero, pairModelRHS_one]
  ring

private lemma vec4_eq_zero_iff (v : Fin 4 → ℝ) :
    v = 0 ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2, h3⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3

private lemma vec4_apply_zero (S I X Y : ℝ) : (![S, I, X, Y] : Fin 4 → ℝ) 0 = S := rfl
private lemma vec4_apply_one (S I X Y : ℝ) : (![S, I, X, Y] : Fin 4 → ℝ) 1 = I := rfl
private lemma vec4_apply_two (S I X Y : ℝ) : (![S, I, X, Y] : Fin 4 → ℝ) 2 = X := rfl
private lemma vec4_apply_three (S I X Y : ℝ) : (![S, I, X, Y] : Fin 4 → ℝ) 3 = Y := rfl

/-- The disease-free state `(S⁰, I⁰, X⁰, Y⁰) = (1, 0, 2, 0)` is an equilibrium
for all parameter values `(β, γ, μ, p)`. -/
theorem pairModelRHS_diseaseFree (β γ μ p : ℝ) :
    pairModelRHS β γ μ p ![1, 0, 2, 0] = 0 := by
  rw [vec4_eq_zero_iff]
  simp only [pairModelRHS_zero, pairModelRHS_one, pairModelRHS_two, pairModelRHS_three,
    vec4_apply_zero, vec4_apply_one, vec4_apply_two, vec4_apply_three]
  refine ⟨by ring, by ring, ?_, ?_⟩ <;> norm_num

/-! ### Explicit Jacobian matrix and Fréchet differentiability -/

/-- Explicit `4 × 4` Jacobian matrix `J_p(S, I, X, Y)` of `pairModelRHS β γ μ p`
at state `x = (S, I, X, Y)`. -/
noncomputable def jacobianMatrix (β γ μ p : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![-μ - p * β * x 1, -p * β * x 0, 0, -(1 - p) * β / 4],
    ![p * β * x 1, p * β * x 0 - (γ + μ), 0, (1 - p) * β / 4],
    ![4 * μ + 3 * (1 - p) * β * x 2 * x 3 / (8 * x 0 ^ 2), -2 * p * β * x 2,
      -2 * μ - 2 * p * β * x 1 - 3 * (1 - p) * β * x 3 / (8 * x 0),
      -3 * (1 - p) * β * x 2 / (8 * x 0)],
    ![-3 * (1 - p) * β * x 3 / (16 * x 0 ^ 2) * (2 * x 2 - x 3),
      4 * μ + p * β * (2 * x 2 - x 3),
      2 * p * β * x 1 + 3 * (1 - p) * β * x 3 / (8 * x 0),
      -(γ + 2 * μ + (1 - p) * β / 4) - p * β * x 1 +
        3 * (1 - p) * β * (x 2 - x 3) / (8 * x 0)]]

/-- Unfolding lemma for `jacobianMatrix`. -/
theorem jacobianMatrix_def (β γ μ p : ℝ) (x : Fin 4 → ℝ) :
    jacobianMatrix β γ μ p x =
      ![![-μ - p * β * x 1, -p * β * x 0, 0, -(1 - p) * β / 4],
        ![p * β * x 1, p * β * x 0 - (γ + μ), 0, (1 - p) * β / 4],
        ![4 * μ + 3 * (1 - p) * β * x 2 * x 3 / (8 * x 0 ^ 2), -2 * p * β * x 2,
          -2 * μ - 2 * p * β * x 1 - 3 * (1 - p) * β * x 3 / (8 * x 0),
          -3 * (1 - p) * β * x 2 / (8 * x 0)],
        ![-3 * (1 - p) * β * x 3 / (16 * x 0 ^ 2) * (2 * x 2 - x 3),
          4 * μ + p * β * (2 * x 2 - x 3),
          2 * p * β * x 1 + 3 * (1 - p) * β * x 3 / (8 * x 0),
          -(γ + 2 * μ + (1 - p) * β / 4) - p * β * x 1 +
            3 * (1 - p) * β * (x 2 - x 3) / (8 * x 0)]] := by
  unfold jacobianMatrix
  rfl

@[simp]
theorem jacobianMatrix_0_0 (β γ μ p : ℝ) (x : Fin 4 → ℝ) :
    jacobianMatrix β γ μ p x 0 0 = -μ - p * β * x 1 := by
  unfold jacobianMatrix; rfl

@[simp]
theorem jacobianMatrix_0_1 (β γ μ p : ℝ) (x : Fin 4 → ℝ) :
    jacobianMatrix β γ μ p x 0 1 = -p * β * x 0 := by
  unfold jacobianMatrix; rfl

@[simp]
theorem jacobianMatrix_0_2 (β γ μ p : ℝ) (x : Fin 4 → ℝ) :
    jacobianMatrix β γ μ p x 0 2 = 0 := by
  unfold jacobianMatrix; rfl

@[simp]
theorem jacobianMatrix_0_3 (β γ μ p : ℝ) (x : Fin 4 → ℝ) :
    jacobianMatrix β γ μ p x 0 3 = -(1 - p) * β / 4 := by
  unfold jacobianMatrix; rfl

@[simp]
theorem jacobianMatrix_1_0 (β γ μ p : ℝ) (x : Fin 4 → ℝ) :
    jacobianMatrix β γ μ p x 1 0 = p * β * x 1 := by
  unfold jacobianMatrix; rfl

@[simp]
theorem jacobianMatrix_1_1 (β γ μ p : ℝ) (x : Fin 4 → ℝ) :
    jacobianMatrix β γ μ p x 1 1 = p * β * x 0 - (γ + μ) := by
  unfold jacobianMatrix; rfl

@[simp]
theorem jacobianMatrix_1_2 (β γ μ p : ℝ) (x : Fin 4 → ℝ) :
    jacobianMatrix β γ μ p x 1 2 = 0 := by
  unfold jacobianMatrix; rfl

@[simp]
theorem jacobianMatrix_1_3 (β γ μ p : ℝ) (x : Fin 4 → ℝ) :
    jacobianMatrix β γ μ p x 1 3 = (1 - p) * β / 4 := by
  unfold jacobianMatrix; rfl

@[simp]
theorem jacobianMatrix_2_0 (β γ μ p : ℝ) (x : Fin 4 → ℝ) :
    jacobianMatrix β γ μ p x 2 0 = 4 * μ + 3 * (1 - p) * β * x 2 * x 3 / (8 * x 0 ^ 2) := by
  unfold jacobianMatrix; rfl

@[simp]
theorem jacobianMatrix_2_1 (β γ μ p : ℝ) (x : Fin 4 → ℝ) :
    jacobianMatrix β γ μ p x 2 1 = -2 * p * β * x 2 := by
  unfold jacobianMatrix; rfl

@[simp]
theorem jacobianMatrix_2_2 (β γ μ p : ℝ) (x : Fin 4 → ℝ) :
    jacobianMatrix β γ μ p x 2 2 =
      -2 * μ - 2 * p * β * x 1 - 3 * (1 - p) * β * x 3 / (8 * x 0) := by
  unfold jacobianMatrix; rfl

@[simp]
theorem jacobianMatrix_2_3 (β γ μ p : ℝ) (x : Fin 4 → ℝ) :
    jacobianMatrix β γ μ p x 2 3 = -3 * (1 - p) * β * x 2 / (8 * x 0) := by
  unfold jacobianMatrix; rfl

@[simp]
theorem jacobianMatrix_3_0 (β γ μ p : ℝ) (x : Fin 4 → ℝ) :
    jacobianMatrix β γ μ p x 3 0 =
      -3 * (1 - p) * β * x 3 / (16 * x 0 ^ 2) * (2 * x 2 - x 3) := by
  unfold jacobianMatrix; rfl

@[simp]
theorem jacobianMatrix_3_1 (β γ μ p : ℝ) (x : Fin 4 → ℝ) :
    jacobianMatrix β γ μ p x 3 1 = 4 * μ + p * β * (2 * x 2 - x 3) := by
  unfold jacobianMatrix; rfl

@[simp]
theorem jacobianMatrix_3_2 (β γ μ p : ℝ) (x : Fin 4 → ℝ) :
    jacobianMatrix β γ μ p x 3 2 =
      2 * p * β * x 1 + 3 * (1 - p) * β * x 3 / (8 * x 0) := by
  unfold jacobianMatrix; rfl

@[simp]
theorem jacobianMatrix_3_3 (β γ μ p : ℝ) (x : Fin 4 → ℝ) :
    jacobianMatrix β γ μ p x 3 3 =
      -(γ + 2 * μ + (1 - p) * β / 4) - p * β * x 1 +
        3 * (1 - p) * β * (x 2 - x 3) / (8 * x 0) := by
  unfold jacobianMatrix; rfl

private lemma hasFDerivAt_coord (i : Fin 4) (x : Fin 4 → ℝ) :
    HasFDerivAt (fun y : Fin 4 → ℝ ↦ y i) (ContinuousLinearMap.proj (R := ℝ) i) x :=
  hasFDerivAt_apply i x

private lemma hasFDerivAt_div_zero {f : (Fin 4 → ℝ) → ℝ} {f' : (Fin 4 → ℝ) →L[ℝ] ℝ}
    {x : Fin 4 → ℝ} (hf : HasFDerivAt f f' x) (hx0 : x 0 ≠ 0) :
    HasFDerivAt (fun y : Fin 4 → ℝ ↦ f y / y 0)
      ((x 0 ^ 2)⁻¹ • ((x 0) • f' - (f x) • ContinuousLinearMap.proj (R := ℝ) 0)) x := by
  have h0 := hasFDerivAt_coord 0 x
  have hinv := (hasDerivAt_inv hx0).comp_hasFDerivAt x h0
  have hmul := hf.mul hinv
  convert hmul using 1
  · ext v
    simp [div_eq_mul_inv]
  · ext v
    simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.proj_apply,
      Function.comp_apply, smul_eq_mul]
    field_simp [hx0]
    ring

/-- `jacobianMatrix β γ μ p x` is the exact Fréchet derivative of `pairModelRHS β γ μ p`
at every state `x` with `x 0 ≠ 0`. -/
theorem hasFDerivAt_pairModelRHS (β γ μ p : ℝ) {x : Fin 4 → ℝ} (hx0 : x 0 ≠ 0) :
    HasFDerivAt (pairModelRHS β γ μ p)
      (Matrix.toLin' (jacobianMatrix β γ μ p x)).toContinuousLinearMap x := by
  have h0 := hasFDerivAt_coord 0 x
  have h1 := hasFDerivAt_coord 1 x
  have h2 := hasFDerivAt_coord 2 x
  have h3 := hasFDerivAt_coord 3 x
  have h01 := h0.mul h1
  have h21 := h2.mul h1
  have h31 := h3.mul h1
  have h23 := h2.mul h3
  have h33 := h3.mul h3
  have h23_div := hasFDerivAt_div_zero h23 hx0
  have h33_div := hasFDerivAt_div_zero h33 hx0
  have hc0 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ pairModelRHS β γ μ p y 0) _ x :=
    ((((hasFDerivAt_const (1 : ℝ) x).sub h0).const_mul μ).sub
      ((h01.const_mul (p * β)).add (h3.const_mul ((1 - p) * β / 4)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        simp only [pairModelRHS_zero, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]; ring)
  have hc1 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ pairModelRHS β γ μ p y 1) _ x :=
    ((((h01.const_mul (p * β)).add (h3.const_mul ((1 - p) * β / 4)))).sub
      (h1.const_mul (γ + μ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        simp only [pairModelRHS_one, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]; ring)
  have hc2 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ pairModelRHS β γ μ p y 2) _ x :=
    ((((h0.const_mul 4).sub (h2.const_mul 2)).const_mul μ).sub
      ((h21.const_mul (2 * p * β)).add
        (h23_div.const_mul (3 / 8 * (1 - p) * β)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        simp only [pairModelRHS_two, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]; ring)
  have hc3 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ pairModelRHS β γ μ p y 3) _ x :=
    ((((((h1.const_mul 4).sub h3).const_mul μ).add
      (((h21.const_mul 2).sub h31).const_mul (p * β))).add
      (h23_div.const_mul (3 / 8 * (1 - p) * β))).sub
      (((h33_div.const_mul (3 * (1 - p) * β / 16)).add
        (h3.const_mul ((1 - p) * β / 4))).add
        (h3.const_mul (γ + μ)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        simp only [pairModelRHS_three, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]; ring)
  have hpi : HasFDerivAt (fun y i ↦ pairModelRHS β γ μ p y i)
      (ContinuousLinearMap.pi fun i : Fin 4 ↦
        match i with
        | 0 => _
        | 1 => _
        | 2 => _
        | 3 => _) x :=
    hasFDerivAt_pi.mpr fun i : Fin 4 ↦
      match i with
      | 0 => hc0
      | 1 => hc1
      | 2 => hc2
      | 3 => hc3
  convert hpi using 1
  ext v i
  fin_cases i <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    simp [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four, jacobianMatrix_0_0, jacobianMatrix_0_1,
      jacobianMatrix_0_2, jacobianMatrix_0_3, jacobianMatrix_1_0, jacobianMatrix_1_1,
      jacobianMatrix_1_2, jacobianMatrix_1_3, jacobianMatrix_2_0, jacobianMatrix_2_1,
      jacobianMatrix_2_2, jacobianMatrix_2_3, jacobianMatrix_3_0, jacobianMatrix_3_1,
      jacobianMatrix_3_2, jacobianMatrix_3_3] <;>
    field_simp [hx0] <;> ring

/-! ### Stationary state reduction and factorization -/

/-- Stationary infected compartment `I(S) = μ / (γ + μ) * (1 - S)`. -/
noncomputable def eqInfected (γ μ S : ℝ) : ℝ :=
  μ / (γ + μ) * (1 - S)

/-- Unfolding lemma for `eqInfected`. -/
theorem eqInfected_def (γ μ S : ℝ) :
    eqInfected γ μ S = μ / (γ + μ) * (1 - S) := by
  unfold eqInfected; rfl

@[simp]
theorem eqInfected_one (γ μ : ℝ) : eqInfected γ μ 1 = 0 := by
  simp [eqInfected_def]

/-- Stationary `SI`-pair density `Y(S)` for `q = 1 - p ≠ 0`. -/
noncomputable def eqActivePairs (β γ μ p S : ℝ) : ℝ :=
  4 * μ / ((1 - p) * β) * (1 - p * β / (γ + μ) * S) * (1 - S)

/-- Unfolding lemma for `eqActivePairs`. -/
theorem eqActivePairs_def (β γ μ p S : ℝ) :
    eqActivePairs β γ μ p S =
      4 * μ / ((1 - p) * β) * (1 - p * β / (γ + μ) * S) * (1 - S) := by
  unfold eqActivePairs; rfl

@[simp]
theorem eqActivePairs_one (β γ μ p : ℝ) : eqActivePairs β γ μ p 1 = 0 := by
  simp [eqActivePairs_def]

/-- Denominator polynomial `Q(S) = S + 3 + p * β / (γ + μ) * S * (1 - S)` appearing in `X(S)`. -/
noncomputable def eqSusceptibleDenom (β γ μ p S : ℝ) : ℝ :=
  S + 3 + p * β / (γ + μ) * S * (1 - S)

/-- Unfolding lemma for `eqSusceptibleDenom`. -/
theorem eqSusceptibleDenom_def (β γ μ p S : ℝ) :
    eqSusceptibleDenom β γ μ p S = S + 3 + p * β / (γ + μ) * S * (1 - S) := by
  unfold eqSusceptibleDenom; rfl

@[simp]
theorem eqSusceptibleDenom_zero (β γ μ p : ℝ) : eqSusceptibleDenom β γ μ p 0 = 3 := by
  simp [eqSusceptibleDenom_def]

@[simp]
theorem eqSusceptibleDenom_one (β γ μ p : ℝ) : eqSusceptibleDenom β γ μ p 1 = 4 := by
  simp only [eqSusceptibleDenom_def]
  ring

/-- Stationary `SS`-pair density `X(S) = 8 * S ^ 2 / Q(S)`. -/
noncomputable def eqSusceptiblePairs (β γ μ p S : ℝ) : ℝ :=
  8 * S ^ 2 / eqSusceptibleDenom β γ μ p S

/-- Unfolding lemma for `eqSusceptiblePairs`. -/
theorem eqSusceptiblePairs_def (β γ μ p S : ℝ) :
    eqSusceptiblePairs β γ μ p S = 8 * S ^ 2 / eqSusceptibleDenom β γ μ p S := by
  unfold eqSusceptiblePairs; rfl

@[simp]
theorem eqSusceptiblePairs_one (β γ μ p : ℝ) : eqSusceptiblePairs β γ μ p 1 = 2 := by
  simp only [eqSusceptiblePairs_def, eqSusceptibleDenom_one]
  norm_num

/-- Equilibrium residual function `F_p(S)` obtained from the `Y'` stationary equation. -/
noncomputable def eqResidualF (β γ μ p S : ℝ) : ℝ :=
  μ * (4 * eqInfected γ μ S - 2 * eqActivePairs β γ μ p S) +
    p * β * (2 * eqSusceptiblePairs β γ μ p S - eqActivePairs β γ μ p S) * eqInfected γ μ S +
    3 * (1 - p) * β / 16 *
      ((2 * eqSusceptiblePairs β γ μ p S - eqActivePairs β γ μ p S) / S) *
      eqActivePairs β γ μ p S -
    ((1 - p) * β / 4 + γ) * eqActivePairs β γ μ p S

/-- Unfolding lemma for `eqResidualF`. -/
theorem eqResidualF_def (β γ μ p S : ℝ) :
    eqResidualF β γ μ p S =
      μ * (4 * eqInfected γ μ S - 2 * eqActivePairs β γ μ p S) +
        p * β * (2 * eqSusceptiblePairs β γ μ p S - eqActivePairs β γ μ p S) * eqInfected γ μ S +
        3 * (1 - p) * β / 16 *
          ((2 * eqSusceptiblePairs β γ μ p S - eqActivePairs β γ μ p S) / S) *
          eqActivePairs β γ μ p S -
        ((1 - p) * β / 4 + γ) * eqActivePairs β γ μ p S := by
  unfold eqResidualF; rfl

/-- Factored equilibrium function `G_p(S)` satisfying `F_p(S) = μ * (1 - S) * G_p(S)`. -/
noncomputable def eqFactorG (β γ μ p S : ℝ) : ℝ :=
  4 * μ / (γ + μ) -
    (1 + (8 * μ + 4 * γ) / ((1 - p) * β)) * (1 - p * β / (γ + μ) * S) +
    (1 / 4 * (p * β / (γ + μ)) + 3 / (4 * S)) *
      (2 * eqSusceptiblePairs β γ μ p S - eqActivePairs β γ μ p S)

/-- Unfolding lemma for `eqFactorG`. -/
theorem eqFactorG_def (β γ μ p S : ℝ) :
    eqFactorG β γ μ p S =
      4 * μ / (γ + μ) -
        (1 + (8 * μ + 4 * γ) / ((1 - p) * β)) * (1 - p * β / (γ + μ) * S) +
        (1 / 4 * (p * β / (γ + μ)) + 3 / (4 * S)) *
          (2 * eqSusceptiblePairs β γ μ p S - eqActivePairs β γ μ p S) := by
  unfold eqFactorG; rfl

/-- Factorization `F_p(S) = μ * (1 - S) * G_p(S)` for `q = 1 - p ≠ 0`, `β ≠ 0`, `γ + μ ≠ 0`,
and `S ≠ 0`. -/
theorem eqResidualF_eq_mul_eqFactorG {β γ μ p S : ℝ}
    (hβ : β ≠ 0) (hγμ : γ + μ ≠ 0) (hq : 1 - p ≠ 0) (hS : S ≠ 0) :
    eqResidualF β γ μ p S = μ * (1 - S) * eqFactorG β γ μ p S := by
  simp only [eqResidualF_def, eqFactorG_def, eqInfected_def, eqActivePairs_def]
  field_simp [hβ, hγμ, hq, hS]
  ring

/-- Complete characterization of equilibria `(S, I, X, Y)` with `S ≠ 0` and `Q(S) ≠ 0`
in the case `q = 1 - p ≠ 0`. -/
theorem pairModelRHS_eq_zero_iff {β γ μ p S I X Y : ℝ}
    (hβ : β ≠ 0) (hμ : μ ≠ 0) (hγμ : γ + μ ≠ 0) (hq : 1 - p ≠ 0)
    (hS : S ≠ 0) (hQ : eqSusceptibleDenom β γ μ p S ≠ 0) :
    pairModelRHS β γ μ p ![S, I, X, Y] = 0 ↔
      I = eqInfected γ μ S ∧ Y = eqActivePairs β γ μ p S ∧
      X = eqSusceptiblePairs β γ μ p S ∧ eqResidualF β γ μ p S = 0 := by
  rw [vec4_eq_zero_iff]
  simp only [pairModelRHS_zero, pairModelRHS_one, pairModelRHS_two, pairModelRHS_three,
    vec4_apply_zero, vec4_apply_one, vec4_apply_two, vec4_apply_three]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    have hI : I = eqInfected γ μ S := by
      simp only [eqInfected_def]
      have hsum : μ * (1 - S) - (γ + μ) * I = 0 := by linarith
      field_simp [hγμ]
      linarith
    have hY : Y = eqActivePairs β γ μ p S := by
      rw [hI] at h1
      simp only [eqActivePairs_def, eqInfected_def] at h1 ⊢
      field_simp [hγμ, hq, hβ] at h1 ⊢
      linarith
    have hX : X = eqSusceptiblePairs β γ μ p S := by
      rw [hI, hY] at h2
      set D := (S + 3) * (γ + μ) + S * (p * β * (1 - S))
      have hD : D ≠ 0 := by
        intro hzeroD
        apply hQ
        simp only [eqSusceptibleDenom_def]
        field_simp [hγμ]
        linarith
      simp only [eqSusceptiblePairs_def, eqSusceptibleDenom_def, eqInfected_def,
        eqActivePairs_def] at h2 ⊢
      field_simp [hγμ, hq, hβ, hS] at h2
      have hlin : X * D = 8 * S ^ 2 * (γ + μ) := by
        apply mul_left_cancel₀ hμ
        dsimp [D]
        linarith
      have hXdiv : X = 8 * S ^ 2 * (γ + μ) / D := eq_div_of_mul_eq hD hlin
      rw [hXdiv, div_eq_div_iff hD (by simpa only [eqSusceptibleDenom_def] using hQ)]
      dsimp [D]
      field_simp [hγμ]
    refine ⟨hI, hY, hX, ?_⟩
    rw [hI, hY, hX] at h3
    simp only [eqResidualF_def]
    field_simp [hS] at h3 ⊢
    linarith
  · rintro ⟨rfl, rfl, rfl, hF⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [eqInfected_def, eqActivePairs_def]
      field_simp [hγμ, hq, hβ]
      ring
    · simp only [eqInfected_def, eqActivePairs_def]
      field_simp [hγμ, hq, hβ]
      ring
    · simp only [eqInfected_def, eqActivePairs_def, eqSusceptiblePairs_def]
      have hQ' : eqSusceptibleDenom β γ μ p S ≠ 0 := hQ
      field_simp [hγμ, hq, hβ, hS, hQ']
      simp only [eqSusceptibleDenom_def]
      field_simp [hγμ]
      ring
    · simp only [eqResidualF_def] at hF
      field_simp [hS] at hF ⊢
      linarith

end Papers.arxiv_2202_00322
