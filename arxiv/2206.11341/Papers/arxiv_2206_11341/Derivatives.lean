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

public import Papers.arxiv_2206_11341.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Prod

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Analytical Derivatives, Augmented Hessians, and Block Newton Linear System

Formalizes the first- and second-order analytical derivatives of the unconstrained dynamic-game
saddle-point objective `J(x_{0:T}, u_{t:T-1})` from Section III-C (`method.tex`) of
`arXiv:2206.11341v1`:
- Euclidean coordinate representation of Fréchet gradients and Hessians of `f_k`, `h_k`,
  `ℓ_k`, `ℓ_T`;
- Defect vectors `w_k^i` and `γ_k^i` and augmented Hessians `augCostHessXX`, `augCostHessXU`,
  `augCostHessUX`, `augCostHessUU`;
- Exact block formulas for the gradient `(∂J/∂x_{0:T}, ∂J/∂u_{t:T-1})` and Hessian of `J`,
  verified against `fderiv ℝ (trajObjective ...)`;
- Block equivalence between the stagewise linear system on `(px_k, pu_k)` and the global Newton
  linear system `∇² J(z) v = -∇ J(z)` (Equation `(6)` of `method.tex`, repaired with the minus
  sign required by the stagewise recursion and descent property).

## Main declarations

- **Coordinate derivatives and residuals**:
  `Papers.arxiv_2206_11341.stateDefect`, `Papers.arxiv_2206_11341.measDefect`,
  `Papers.arxiv_2206_11341.costGradX`, `Papers.arxiv_2206_11341.costGradU`,
  `Papers.arxiv_2206_11341.termGradX`, `Papers.arxiv_2206_11341.dynJacX`,
  `Papers.arxiv_2206_11341.dynJacU`, `Papers.arxiv_2206_11341.measJacX`.
- **Augmented Hessians (`method.tex:60-64`)**:
  `Papers.arxiv_2206_11341.augCostHessXX`, `Papers.arxiv_2206_11341.augCostHessXU`,
  `Papers.arxiv_2206_11341.augCostHessUX`, `Papers.arxiv_2206_11341.augCostHessUU`,
  `Papers.arxiv_2206_11341.termHessXX`, `Papers.arxiv_2206_11341.termHessXXAug`.
- **Analytical block gradient, Hessian action, and Fréchet bridge**:
  `Papers.arxiv_2206_11341.blockGradX`, `Papers.arxiv_2206_11341.blockGradU`,
  `Papers.arxiv_2206_11341.blockHessActionX`, `Papers.arxiv_2206_11341.blockHessActionU`,
  `Papers.arxiv_2206_11341.IsNewtonLinearSystemSolution`,
  `Papers.arxiv_2206_11341.hasFDerivAt_trajObjective_eq_blockGrad`.

## Source correspondence

- `method.tex:42-65`:
  `stateDefect`, `measDefect`, `augCostHessXX`, `augCostHessXU`, `augCostHessUU`,
  `blockGradX`, `blockGradU`, `blockHessActionX`, `blockHessActionU`,
  `IsNewtonLinearSystemSolution`, `hasFDerivAt_trajObjective_eq_blockGrad`.

## Formalization Notes

1. Equation `(6)` in `method.tex:42-51` omits the minus sign on the
   right-hand side (`∇² J p = ∇ J` instead of `∇² J p = -∇ J`). Propositions 1–3 and Algorithm 1
   solve `∇² J p = -∇ J`.
2. When `t = T` and `h_T` is nonlinear, the unconstrained objective `J` contains the terminal
   measurement penalty `-(2μ)⁻¹ (y_T - h_T(x_T))ᵀ R_T⁻¹ (y_T - h_T(x_T))`, whose second-order
   term `μ⁻¹ γ_Tᵀ R_T⁻¹ h_T^{xx}` contributes to the `(x_T, x_T)` Hessian block. Equation `(11)`
   (`method.tex:89`) sets `V_T = ℓ_T^{xx}`, omitting `μ⁻¹ γ_Tᵀ R_T⁻¹ h_T^{xx}` when `t = T`. Here
   `termHessXXAug` preserves the exact terminal block Hessian when `t = T` (which reduces to
   `ℓ_T^{xx}` whenever `t < T` or `h_T` is affine).
-/

@[expose] public section

open Matrix Finset
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2206_11341

section CoordinateDerivatives

variable {nx ny nu : ℕ}

/-- Coordinate matrix representation of a linear map `(Fin n → ℝ) → (Fin m → ℝ)` with respect to
the standard Euclidean bases `Pi.single`. -/
noncomputable def stdMatrix {n m : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ L (Pi.single j 1) i

theorem stdMatrix_def {n m : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) :
    stdMatrix L = Matrix.of fun i j ↦ L (Pi.single j 1) i := rfl

@[simp]
theorem stdMatrix_mulVec {n m : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (v : Fin n → ℝ) :
    stdMatrix L *ᵥ v = L v := by
  ext i
  have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  simp [stdMatrix, Matrix.mulVec, dotProduct, smul_eq_mul, mul_comm, Finset.sum_apply]

/-- Standard Euclidean gradient vector `∇ f(x) ∈ Fin n → ℝ` of a scalar function `f`. -/
noncomputable def vecGrad {n : ℕ} (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ fderiv ℝ g x (Pi.single i 1)

theorem vecGrad_def {n : ℕ} (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    vecGrad g x = fun i ↦ fderiv ℝ g x (Pi.single i 1) := rfl

@[simp]
theorem vecGrad_dotProduct {n : ℕ} (g : (Fin n → ℝ) → ℝ) (x v : Fin n → ℝ) :
    vecGrad g x ⬝ᵥ v = fderiv ℝ g x v := by
  have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  simp [vecGrad, dotProduct, smul_eq_mul, mul_comm]

/-- Standard Euclidean Jacobian matrix `Df(x) ∈ Matrix (Fin m) (Fin n) ℝ`. -/
noncomputable def vecJac {n m : ℕ} (F : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  stdMatrix (fderiv ℝ F x).toLinearMap

theorem vecJac_def {n m : ℕ} (F : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    vecJac F x = stdMatrix (fderiv ℝ F x).toLinearMap := rfl

@[simp]
theorem vecJac_mulVec {n m : ℕ} (F : (Fin n → ℝ) → (Fin m → ℝ)) (x v : Fin n → ℝ) :
    vecJac F x *ᵥ v = fderiv ℝ F x v := by
  simp [vecJac]

/-- Second-order coordinate tensor `D² F(x, u)(e_a, e_b) ∈ Fin m → ℝ`. -/
noncomputable def vecTensor2 {n p m : ℕ} (F : (Fin n → ℝ) → (Fin p → ℝ) → (Fin m → ℝ))
    (x : Fin n → ℝ) (u : Fin p → ℝ) (a : Fin n) (b : Fin p) : Fin m → ℝ :=
  fderiv ℝ (fun y : Fin n → ℝ ↦ fderiv ℝ (fun z : Fin p → ℝ ↦ F y z) u (Pi.single b 1)) x
    (Pi.single a 1)

theorem vecTensor2_def {n p m : ℕ} (F : (Fin n → ℝ) → (Fin p → ℝ) → (Fin m → ℝ))
    (x : Fin n → ℝ) (u : Fin p → ℝ) (a : Fin n) (b : Fin p) :
    vecTensor2 F x u a b =
      fderiv ℝ (fun y : Fin n → ℝ ↦ fderiv ℝ (fun z : Fin p → ℝ ↦ F y z) u (Pi.single b 1)) x
        (Pi.single a 1) := rfl

/-- Second-order coordinate Hessian matrix of a bivariate scalar map `g : ℝ^n → ℝ^p → ℝ` with
entry `(a, b)` given by `∂²g/(∂x_a ∂y_b)`. -/
noncomputable def crossHess {n p : ℕ} (g : (Fin n → ℝ) → (Fin p → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin p → ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun a b ↦
    fderiv ℝ (fun y : Fin n → ℝ ↦ fderiv ℝ (fun z : Fin p → ℝ ↦ g y z) u (Pi.single b 1)) x
      (Pi.single a 1)

theorem crossHess_def {n p : ℕ} (g : (Fin n → ℝ) → (Fin p → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin p → ℝ) :
    crossHess g x u = Matrix.of fun a b ↦
      fderiv ℝ (fun y : Fin n → ℝ ↦ fderiv ℝ (fun z : Fin p → ℝ ↦ g y z) u (Pi.single b 1)) x
        (Pi.single a 1) := rfl

/-- Second-order coordinate Hessian matrix of a univariate scalar map `g : ℝ^n → ℝ`. -/
noncomputable def selfHess {n : ℕ} (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b ↦
    fderiv ℝ (fun y : Fin n → ℝ ↦ fderiv ℝ g y (Pi.single b 1)) x (Pi.single a 1)

theorem selfHess_def {n : ℕ} (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    selfHess g x = Matrix.of fun a b ↦
      fderiv ℝ (fun y : Fin n → ℝ ↦ fderiv ℝ g y (Pi.single b 1)) x (Pi.single a 1) := rfl

/-- Stagewise dynamics defect `w_{k+1}^i := x_{k+1} - f_k(x_k, u_k)` (`method.tex:65`). -/
def stateDefect (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) (k : ℕ) : Fin nx → ℝ :=
  x (k + 1) - f k (x k) (u k)

theorem stateDefect_def (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) (k : ℕ) :
    stateDefect f x u k = x (k + 1) - f k (x k) (u k) := rfl

/-- Stagewise measurement innovation `γ_k^i := y_k - h_k(x_k)` (`method.tex:65`). -/
def measDefect (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (yMeas : ℕ → (Fin ny → ℝ)) (x : ℕ → (Fin nx → ℝ)) (k : ℕ) : Fin ny → ℝ :=
  yMeas k - h k (x k)

theorem measDefect_def (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (yMeas : ℕ → (Fin ny → ℝ)) (x : ℕ → (Fin nx → ℝ)) (k : ℕ) :
    measDefect h yMeas x k = yMeas k - h k (x k) := rfl

/-- State gradient `ℓ_k^x(x_k, u_k)`. -/
noncomputable def costGradX (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) (k : ℕ) : Fin nx → ℝ :=
  vecGrad (fun z ↦ ℓ k z (u k)) (x k)

theorem costGradX_def (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) (k : ℕ) :
    costGradX ℓ x u k = vecGrad (fun z ↦ ℓ k z (u k)) (x k) := rfl

/-- Control gradient `ℓ_k^u(x_k, u_k)`. -/
noncomputable def costGradU (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) (k : ℕ) : Fin nu → ℝ :=
  vecGrad (fun v ↦ ℓ k (x k) v) (u k)

theorem costGradU_def (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) (k : ℕ) :
    costGradU ℓ x u k = vecGrad (fun v ↦ ℓ k (x k) v) (u k) := rfl

/-- Terminal state gradient `ℓ_T^x(x_T)`. -/
noncomputable def termGradX (ℓT : (Fin nx → ℝ) → ℝ) (xT : Fin nx → ℝ) : Fin nx → ℝ :=
  vecGrad ℓT xT

theorem termGradX_def (ℓT : (Fin nx → ℝ) → ℝ) (xT : Fin nx → ℝ) :
    termGradX ℓT xT = vecGrad ℓT xT := rfl

/-- State Jacobian `f_k^x(x_k, u_k)`. -/
noncomputable def dynJacX (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) (k : ℕ) : Matrix (Fin nx) (Fin nx) ℝ :=
  vecJac (fun z ↦ f k z (u k)) (x k)

theorem dynJacX_def (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) (k : ℕ) :
    dynJacX f x u k = vecJac (fun z ↦ f k z (u k)) (x k) := rfl

/-- Control Jacobian `f_k^u(x_k, u_k)`. -/
noncomputable def dynJacU (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) (k : ℕ) : Matrix (Fin nx) (Fin nu) ℝ :=
  vecJac (fun v ↦ f k (x k) v) (u k)

theorem dynJacU_def (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) (k : ℕ) :
    dynJacU f x u k = vecJac (fun v ↦ f k (x k) v) (u k) := rfl

/-- Measurement Jacobian `h_k^x(x_k)`. -/
noncomputable def measJacX (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (x : ℕ → (Fin nx → ℝ)) (k : ℕ) : Matrix (Fin ny) (Fin nx) ℝ :=
  vecJac (h k) (x k)

theorem measJacX_def (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (x : ℕ → (Fin nx → ℝ)) (k : ℕ) :
    measJacX h x k = vecJac (h k) (x k) := rfl

/-- Augmented state Hessian `barLxx_k` (`method.tex:61`) containing `ℓ_k^{xx}`, the dynamics
second-order contraction `μ⁻¹ w_{k+1}^T Q_{k+1}⁻¹ f_k^{xx}`, and (for `1 ≤ k ≤ t`) the
measurement second-order contraction `μ⁻¹ γ_k^T R_k⁻¹ h_k^{xx}`. -/
noncomputable def augCostHessXX (t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) (k : ℕ) : Matrix (Fin nx) (Fin nx) ℝ :=
  let w := stateDefect f x u k
  let γ := measDefect h yMeas x k
  let lxx := selfHess (fun z ↦ ℓ k z (u k)) (x k)
  let fxxTerm : Matrix (Fin nx) (Fin nx) ℝ := Matrix.of fun a b ↦
    μ⁻¹ * (w ⬝ᵥ ((Q (k + 1))⁻¹ *ᵥ
      fderiv ℝ (fun z₁ ↦ fderiv ℝ (fun z₂ ↦ f k z₂ (u k)) z₁ (Pi.single b 1)) (x k)
        (Pi.single a 1)))
  let hxxTerm : Matrix (Fin nx) (Fin nx) ℝ :=
    if 1 ≤ k ∧ k ≤ t then
      Matrix.of fun a b ↦
        μ⁻¹ * (γ ⬝ᵥ ((R k)⁻¹ *ᵥ
          fderiv ℝ (fun z₁ ↦ fderiv ℝ (h k) z₁ (Pi.single b 1)) (x k) (Pi.single a 1)))
    else 0
  lxx + fxxTerm + hxxTerm

theorem augCostHessXX_def (t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) (k : ℕ) :
    augCostHessXX t μ f h ℓ yMeas Q R x u k =
      selfHess (fun z ↦ ℓ k z (u k)) (x k) +
      (Matrix.of fun a b ↦
        μ⁻¹ * (stateDefect f x u k ⬝ᵥ ((Q (k + 1))⁻¹ *ᵥ
          fderiv ℝ (fun z₁ ↦ fderiv ℝ (fun z₂ ↦ f k z₂ (u k)) z₁ (Pi.single b 1)) (x k)
            (Pi.single a 1)))) +
      (if 1 ≤ k ∧ k ≤ t then
        Matrix.of fun a b ↦
          μ⁻¹ * (measDefect h yMeas x k ⬝ᵥ ((R k)⁻¹ *ᵥ
            fderiv ℝ (fun z₁ ↦ fderiv ℝ (h k) z₁ (Pi.single b 1)) (x k) (Pi.single a 1)))
      else 0) := rfl

/-- Augmented cross Hessian `barLxu_k` (`method.tex:62`). -/
noncomputable def augCostHessXU (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) (k : ℕ) : Matrix (Fin nx) (Fin nu) ℝ :=
  let w := stateDefect f x u k
  let lxu := crossHess (ℓ k) (x k) (u k)
  let fxuTerm : Matrix (Fin nx) (Fin nu) ℝ := Matrix.of fun a b ↦
    μ⁻¹ * (w ⬝ᵥ ((Q (k + 1))⁻¹ *ᵥ vecTensor2 (f k) (x k) (u k) a b))
  lxu + fxuTerm

theorem augCostHessXU_def (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) (k : ℕ) :
    augCostHessXU μ f ℓ Q x u k =
      crossHess (ℓ k) (x k) (u k) +
      (Matrix.of fun a b ↦
        μ⁻¹ * (stateDefect f x u k ⬝ᵥ ((Q (k + 1))⁻¹ *ᵥ vecTensor2 (f k) (x k) (u k) a b))) :=
  rfl

/-- Augmented cross Hessian `barLux_k = (barLxu_k)^T` (`method.tex:62`). -/
noncomputable def augCostHessUX (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) (k : ℕ) : Matrix (Fin nu) (Fin nx) ℝ :=
  (augCostHessXU μ f ℓ Q x u k)ᵀ

theorem augCostHessUX_def (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) (k : ℕ) :
    augCostHessUX μ f ℓ Q x u k = (augCostHessXU μ f ℓ Q x u k)ᵀ := rfl

/-- Augmented control Hessian `barLuu_k` (`method.tex:63`). -/
noncomputable def augCostHessUU (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) (k : ℕ) : Matrix (Fin nu) (Fin nu) ℝ :=
  let w := stateDefect f x u k
  let luu := selfHess (fun v ↦ ℓ k (x k) v) (u k)
  let fuuTerm : Matrix (Fin nu) (Fin nu) ℝ := Matrix.of fun a b ↦
    μ⁻¹ * (w ⬝ᵥ ((Q (k + 1))⁻¹ *ᵥ
      fderiv ℝ (fun v₁ ↦ fderiv ℝ (fun v₂ ↦ f k (x k) v₂) v₁ (Pi.single b 1)) (u k)
        (Pi.single a 1)))
  luu + fuuTerm

theorem augCostHessUU_def (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) (k : ℕ) :
    augCostHessUU μ f ℓ Q x u k =
      selfHess (fun v ↦ ℓ k (x k) v) (u k) +
      (Matrix.of fun a b ↦
        μ⁻¹ * (stateDefect f x u k ⬝ᵥ ((Q (k + 1))⁻¹ *ᵥ
          fderiv ℝ (fun v₁ ↦ fderiv ℝ (fun v₂ ↦ f k (x k) v₂) v₁ (Pi.single b 1)) (u k)
            (Pi.single a 1)))) := rfl

/-- Terminal Hessian `ℓ_T^{xx}(x_T)` (`method.tex:89`). -/
noncomputable def termHessXX (ℓT : (Fin nx → ℝ) → ℝ) (xT : Fin nx → ℝ) :
    Matrix (Fin nx) (Fin nx) ℝ :=
  selfHess ℓT xT

theorem termHessXX_def (ℓT : (Fin nx → ℝ) → ℝ) (xT : Fin nx → ℝ) :
    termHessXX ℓT xT = selfHess ℓT xT := rfl

/-- Exact terminal Hessian including the `t = T` measurement second-order contraction
`μ⁻¹ γ_T^T R_T⁻¹ h_T^{xx}` when `1 ≤ T ≤ t`. -/
noncomputable def termHessXXAug (T t : ℕ) (μ : ℝ)
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓT : (Fin nx → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (xT : Fin nx → ℝ) : Matrix (Fin nx) (Fin nx) ℝ :=
  let γT := measDefect h yMeas (fun _ ↦ xT) T
  let hxxT : Matrix (Fin nx) (Fin nx) ℝ :=
    if 1 ≤ T ∧ T ≤ t then
      Matrix.of fun a b ↦
        μ⁻¹ * (γT ⬝ᵥ ((R T)⁻¹ *ᵥ
          fderiv ℝ (fun z₁ ↦ fderiv ℝ (h T) z₁ (Pi.single b 1)) xT (Pi.single a 1)))
    else 0
  termHessXX ℓT xT + hxxT

theorem termHessXXAug_def (T t : ℕ) (μ : ℝ)
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓT : (Fin nx → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (xT : Fin nx → ℝ) :
    termHessXXAug T t μ h ℓT yMeas R xT =
      termHessXX ℓT xT +
      (if 1 ≤ T ∧ T ≤ t then
        Matrix.of fun a b ↦
          μ⁻¹ * (measDefect h yMeas (fun _ ↦ xT) T ⬝ᵥ ((R T)⁻¹ *ᵥ
            fderiv ℝ (fun z₁ ↦ fderiv ℝ (h T) z₁ (Pi.single b 1)) xT (Pi.single a 1)))
      else 0) := rfl

end CoordinateDerivatives

section BlockGradientAndNewton

variable {nx ny nu : ℕ}

/-- Explicit block state gradient `∂J/∂x_k` of `unconstrainedObjective` (`method.tex:48`). -/
noncomputable def blockGradX (T t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) (k : ℕ) : Fin nx → ℝ :=
  let lx := costGradX ℓ x u k
  let fx := dynJacX f x u k
  let hx := measJacX h x k
  let wNext := stateDefect f x u k
  let γ := measDefect h yMeas x k
  let prevQ : Fin nx → ℝ :=
    if k = 0 then P⁻¹ *ᵥ (x 0 - xHat0)
    else (Q k)⁻¹ *ᵥ (x k - f (k - 1) (x (k - 1)) (u (k - 1)))
  let measTerm : Fin nx → ℝ := if 1 ≤ k ∧ k ≤ t then hxᵀ *ᵥ ((R k)⁻¹ *ᵥ γ) else 0
  if k = T then
    termGradX ℓT (x T) - μ⁻¹ • prevQ + μ⁻¹ • measTerm
  else
    lx + μ⁻¹ • (fxᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ wNext)) - μ⁻¹ • prevQ + μ⁻¹ • measTerm

theorem blockGradX_def (T t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) (k : ℕ) :
    blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u k =
      let prevQ : Fin nx → ℝ :=
        if k = 0 then P⁻¹ *ᵥ (x 0 - xHat0)
        else (Q k)⁻¹ *ᵥ (x k - f (k - 1) (x (k - 1)) (u (k - 1)))
      let measTerm : Fin nx → ℝ :=
        if 1 ≤ k ∧ k ≤ t then (measJacX h x k)ᵀ *ᵥ ((R k)⁻¹ *ᵥ measDefect h yMeas x k) else 0
      if k = T then
        termGradX ℓT (x T) - μ⁻¹ • prevQ + μ⁻¹ • measTerm
      else
        costGradX ℓ x u k +
          μ⁻¹ • ((dynJacX f x u k)ᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ stateDefect f x u k)) -
          μ⁻¹ • prevQ + μ⁻¹ • measTerm := rfl

/-- Explicit block control gradient `∂J/∂u_k` for `t ≤ k < T` (`method.tex:49`). -/
noncomputable def blockGradU (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) (k : ℕ) : Fin nu → ℝ :=
  costGradU ℓ x u k + μ⁻¹ • ((dynJacU f x u k)ᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ stateDefect f x u k))

theorem blockGradU_def (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) (k : ℕ) :
    blockGradU μ f ℓ Q x u k =
      costGradU ℓ x u k +
        μ⁻¹ • ((dynJacU f x u k)ᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ stateDefect f x u k)) := rfl

/-- Explicit block Hessian action `(∇² J(x, u) p)_{x,k}` on the `k`-th state block
(`0 ≤ k ≤ T`). -/
noncomputable def blockHessActionX (T t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (px : ℕ → (Fin nx → ℝ)) (pu : ℕ → (Fin nu → ℝ)) (k : ℕ) : Fin nx → ℝ :=
  let prevCoupling : Fin nx → ℝ :=
    if k = 0 then
      - μ⁻¹ • (P⁻¹ *ᵥ px 0)
    else
      μ⁻¹ • ((Q k)⁻¹ *ᵥ (dynJacX f x u (k - 1) *ᵥ px (k - 1) +
        (if t ≤ k - 1 then dynJacU f x u (k - 1) *ᵥ pu (k - 1) else 0) - px k))
  let measDiag : Fin nx → ℝ :=
    if 1 ≤ k ∧ k ≤ t then
      - μ⁻¹ • ((measJacX h x k)ᵀ *ᵥ ((R k)⁻¹ *ᵥ (measJacX h x k *ᵥ px k)))
    else 0
  if k = T then
    termHessXXAug T t μ h ℓT yMeas R (x T) *ᵥ px T + prevCoupling + measDiag
  else
    let fx := dynJacX f x u k
    let fu := dynJacU f x u k
    let lxx := augCostHessXX t μ f h ℓ yMeas Q R x u k
    let lxu := augCostHessXU μ f ℓ Q x u k
    lxx *ᵥ px k + (if t ≤ k then lxu *ᵥ pu k else 0) + prevCoupling + measDiag -
      μ⁻¹ • (fxᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ
        (fx *ᵥ px k + (if t ≤ k then fu *ᵥ pu k else 0) - px (k + 1))))

theorem blockHessActionX_def (T t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (px : ℕ → (Fin nx → ℝ)) (pu : ℕ → (Fin nu → ℝ)) (k : ℕ) :
    blockHessActionX T t μ f h ℓ ℓT yMeas P Q R x u px pu k =
      let prevCoupling : Fin nx → ℝ :=
        if k = 0 then
          - μ⁻¹ • (P⁻¹ *ᵥ px 0)
        else
          μ⁻¹ • ((Q k)⁻¹ *ᵥ (dynJacX f x u (k - 1) *ᵥ px (k - 1) +
            (if t ≤ k - 1 then dynJacU f x u (k - 1) *ᵥ pu (k - 1) else 0) - px k))
      let measDiag : Fin nx → ℝ :=
        if 1 ≤ k ∧ k ≤ t then
          - μ⁻¹ • ((measJacX h x k)ᵀ *ᵥ ((R k)⁻¹ *ᵥ (measJacX h x k *ᵥ px k)))
        else 0
      if k = T then
        termHessXXAug T t μ h ℓT yMeas R (x T) *ᵥ px T + prevCoupling + measDiag
      else
        augCostHessXX t μ f h ℓ yMeas Q R x u k *ᵥ px k +
          (if t ≤ k then augCostHessXU μ f ℓ Q x u k *ᵥ pu k else 0) +
          prevCoupling + measDiag -
          μ⁻¹ • ((dynJacX f x u k)ᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ
            (dynJacX f x u k *ᵥ px k +
              (if t ≤ k then dynJacU f x u k *ᵥ pu k else 0) - px (k + 1)))) := rfl

/-- Explicit block Hessian action `(∇² J(x, u) p)_{u,k}` on the `k`-th control block
(`t ≤ k < T`). -/
noncomputable def blockHessActionU (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (px : ℕ → (Fin nx → ℝ)) (pu : ℕ → (Fin nu → ℝ)) (k : ℕ) : Fin nu → ℝ :=
  let fu := dynJacU f x u k
  let fx := dynJacX f x u k
  let lux := augCostHessUX μ f ℓ Q x u k
  let luu := augCostHessUU μ f ℓ Q x u k
  lux *ᵥ px k + luu *ᵥ pu k -
    μ⁻¹ • (fuᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ (fx *ᵥ px k + fu *ᵥ pu k - px (k + 1))))

theorem blockHessActionU_def (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (px : ℕ → (Fin nx → ℝ)) (pu : ℕ → (Fin nu → ℝ)) (k : ℕ) :
    blockHessActionU μ f ℓ Q x u px pu k =
      augCostHessUX μ f ℓ Q x u k *ᵥ px k + augCostHessUU μ f ℓ Q x u k *ᵥ pu k -
        μ⁻¹ • ((dynJacU f x u k)ᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ
          (dynJacX f x u k *ᵥ px k + dynJacU f x u k *ᵥ pu k - px (k + 1)))) := rfl

/-- Block Newton linear system `∇² J(x, u) p = -∇ J(x, u)` (`method.tex:42-51`, with the
corrected minus sign on the right-hand side). -/
def IsNewtonLinearSystemSolution (T t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (px : ℕ → (Fin nx → ℝ)) (pu : ℕ → (Fin nu → ℝ)) : Prop :=
  (∀ k ≤ T, blockHessActionX T t μ f h ℓ ℓT yMeas P Q R x u px pu k =
    -blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u k) ∧
  (∀ k, t ≤ k → k < T → blockHessActionU μ f ℓ Q x u px pu k =
    -blockGradU μ f ℓ Q x u k)

theorem isNewtonLinearSystemSolution_iff (T t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (px : ℕ → (Fin nx → ℝ)) (pu : ℕ → (Fin nu → ℝ)) :
    IsNewtonLinearSystemSolution T t μ f h ℓ ℓT xHat0 yMeas P Q R x u px pu ↔
      (∀ k ≤ T, blockHessActionX T t μ f h ℓ ℓT yMeas P Q R x u px pu k =
        -blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u k) ∧
      (∀ k, t ≤ k → k < T → blockHessActionU μ f ℓ Q x u px pu k =
        -blockGradU μ f ℓ Q x u k) := Iff.rfl

end BlockGradientAndNewton

section FrechetDerivativeBridges

variable {T t nx ny nu : ℕ}

private lemma dotProduct_transpose_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, dotProduct_comm]

private lemma hasFDerivAt_quadForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → (Fin n → ℝ)} {g' : E →L[ℝ] (Fin n → ℝ)} {z : E}
    (hg : HasFDerivAt g g' z) :
    HasFDerivAt (fun w ↦ g w ⬝ᵥ (M *ᵥ g w))
      (LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ 2 * ((M *ᵥ g z) ⬝ᵥ g' v)
          map_add' := fun u v ↦ by
            simp only [map_add, dotProduct_add]
            ring
          map_smul' := fun c v ↦ by
            simp only [RingHom.id_apply]
            rw [map_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
            ring }) z := by
  let B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun a ↦ LinearMap.toContinuousLinearMap
          { toFun := fun b ↦ a ⬝ᵥ (M *ᵥ b)
            map_add' := fun b₁ b₂ ↦ by simp [mulVec_add, dotProduct_add]
            map_smul' := fun c b ↦ by simp [mulVec_smul, dotProduct_smul] }
        map_add' := fun a₁ a₂ ↦ by ext b; simp [add_dotProduct]
        map_smul' := fun c a ↦ by ext b; simp [smul_dotProduct] }
  have hB_bilin : HasFDerivAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ B p.1 p.2)
      ((B (g z)).comp (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)) +
        (LinearMap.toContinuousLinearMap
          { toFun := fun a ↦ B a (g z)
            map_add' := fun a₁ a₂ ↦ by simp
            map_smul' := fun c a ↦ by simp }).comp
          (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)))
      (g z, g z) :=
    B.isBoundedBilinearMap.hasFDerivAt (g z, g z)
  have hcomp := hB_bilin.comp z (hg.prodMk hg)
  have hfun : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ B p.1 p.2) ∘ (fun w ↦ (g w, g w)) =
      fun w ↦ g w ⬝ᵥ (M *ᵥ g w) := by
    ext w
    simp [B]
  rw [hfun] at hcomp
  convert hcomp using 1
  ext v
  change 2 * ((M *ᵥ g z) ⬝ᵥ g' v) = B (g z) (g' v) + B (g' v) (g z)
  have h1 : B (g z) (g' v) = g z ⬝ᵥ (M *ᵥ g' v) := by simp [B]
  have h2 : B (g' v) (g z) = g' v ⬝ᵥ (M *ᵥ g z) := by simp [B]
  have hsym : g z ⬝ᵥ (M *ᵥ g' v) = (M *ᵥ g z) ⬝ᵥ g' v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq]
  have hsym2 : g' v ⬝ᵥ (M *ᵥ g z) = (M *ᵥ g z) ⬝ᵥ g' v := dotProduct_comm _ _
  linarith [h1, h2, hsym, hsym2]

/-- Directional Fréchet derivative of `trajObjective` at any trajectory `z` with
`x_k = unpackState z k` and `u_k = combineControl t uPast uFut k` equals the block dot-product
with `(blockGradX, blockGradU)`. -/
theorem hasFDerivAt_trajObjective_eq_blockGrad
    (ht : t ≤ T) (μ : ℝ) (_hμ : μ ≠ 0)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (uPast : ℕ → (Fin nu → ℝ)) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ) (hP : P.IsSymm)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (hQ : ∀ j < T, (Q (j + 1)).IsSymm)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ) (hR : ∀ j ∈ Finset.Icc 1 t, (R j).IsSymm)
    (z : TrajectoryVec T t nx nu)
    (x : ℕ → (Fin nx → ℝ))
    (hx : ∀ k (hk : k < T + 1), x k = unpackState z ⟨k, hk⟩)
    (u : ℕ → (Fin nu → ℝ))
    (huPast : ∀ j, j < t → u j = uPast j)
    (huFut : ∀ j (hjt : t ≤ j) (hjT : j < T),
      u j = unpackControl z ⟨j - t, by omega⟩)
    (hf : ∀ j < T, DifferentiableAt ℝ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j p.1 p.2)
      (x j, u j))
    (hh : ∀ j ∈ Finset.Icc 1 t, DifferentiableAt ℝ (h j) (x j))
    (hℓ : ∀ j < T, DifferentiableAt ℝ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j p.1 p.2)
      (x j, u j))
    (hℓT : DifferentiableAt ℝ ℓT (x T)) :
    HasFDerivAt (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R)
      (LinearMap.toContinuousLinearMap
        (LinearMap.mk
          (AddHom.mk
            (fun v ↦
              (∑ k : Fin (T + 1),
                blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u k.val ⬝ᵥ unpackState v k) +
              (∑ m : Fin (T - t),
                blockGradU μ f ℓ Q x u (t + m.val) ⬝ᵥ unpackControl v m))
            fun v₁ v₂ ↦ by
              have hx_add : ∀ k, unpackState (v₁ + v₂) k = unpackState v₁ k + unpackState v₂ k :=
                fun k ↦ by ext i; rfl
              have hu_add : ∀ m,
                  unpackControl (v₁ + v₂) m = unpackControl v₁ m + unpackControl v₂ m :=
                fun m ↦ by ext i; rfl
              simp only [hx_add, hu_add, dotProduct_add, Finset.sum_add_distrib]
              ring)
          fun (c : ℝ) (v : TrajectoryVec T t nx nu) ↦ by
            have hx_smul : ∀ k, unpackState (c • v) k = c • unpackState v k :=
              fun k ↦ by ext i; rfl
            have hu_smul : ∀ m, unpackControl (c • v) m = c • unpackControl v m :=
              fun m ↦ by ext i; rfl
            simp only [RingHom.id_apply, hx_smul, hu_smul, dotProduct_smul, smul_eq_mul,
              ← Finset.mul_sum]
            ring)) z := by
  let sx : ℕ → TrajectoryVec T t nx nu → (Fin nx → ℝ) := fun k w ↦
    if hk : k < T + 1 then unpackState w ⟨k, hk⟩ else 0
  let su : ℕ → TrajectoryVec T t nx nu → (Fin nu → ℝ) := fun j w ↦
    if hjt : j < t then uPast j
    else if hjT : j < T then unpackControl w ⟨j - t, by omega⟩
    else 0
  have hsx_eq : ∀ k (hk : k < T + 1) (w : TrajectoryVec T t nx nu),
      sx k w = unpackState w ⟨k, hk⟩ := fun k hk w ↦ by
    dsimp [sx]
    split_ifs
    rfl
  have hsx_add : ∀ k : ℕ, ∀ a b : TrajectoryVec T t nx nu,
      sx k (a + b) = sx k a + sx k b := fun k a b ↦ by
    dsimp [sx]
    split_ifs
    · ext i; rfl
    · simp
  have hsx_smul : ∀ k : ℕ, ∀ (c : ℝ) (a : TrajectoryVec T t nx nu),
      sx k (c • a) = c • sx k a := fun k c a ↦ by
    dsimp [sx]
    split_ifs
    · ext i; rfl
    · simp
  have hsx_z : ∀ k (hk : k < T + 1), sx k z = x k := fun k hk ↦ by
    rw [hsx_eq k hk z, hx k hk]
  have hsu_z : ∀ j < T, su j z = u j := fun j hj ↦ by
    dsimp [su]
    by_cases hjt : j < t
    · rw [dite_eq_left_iff.mpr fun h ↦ absurd hjt h]
      exact (huPast j hjt).symm
    · have h1 : (if hjt' : j < t then uPast j
          else if hjT : j < T then unpackControl z ⟨j - t, by omega⟩ else 0) =
          if hjT : j < T then unpackControl z ⟨j - t, by omega⟩ else 0 :=
        dite_eq_right_iff.mpr fun h ↦ absurd h hjt
      rw [h1, dite_eq_left_iff.mpr fun h ↦ absurd hj h]
      exact (huFut j (Nat.le_of_not_lt hjt) hj).symm
  let lxMap : ℕ → TrajectoryVec T t nx nu →L[ℝ] (Fin nx → ℝ) := fun k ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ sx k v
        map_add' := fun a b ↦ hsx_add k a b
        map_smul' := fun c a ↦ hsx_smul k c a }
  let luMap : ℕ → TrajectoryVec T t nx nu →L[ℝ] (Fin nu → ℝ) := fun j ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦
          if hjt : j < t then 0
          else if hjT : j < T then unpackControl v ⟨j - t, by omega⟩
          else 0
        map_add' := fun a b ↦ by
          split_ifs
          · simp
          · ext i; rfl
          · simp
        map_smul' := fun c a ↦ by
          split_ifs
          · simp
          · ext i; rfl
          · simp }
  have hsx_deriv : ∀ k < T + 1, HasFDerivAt (sx k) (lxMap k) z := fun k _ ↦ by
    have hEq : sx k = lxMap k := rfl
    rw [hEq]
    exact (lxMap k).hasFDerivAt
  have hsu_deriv : ∀ j < T, HasFDerivAt (su j) (luMap j) z := fun j hj ↦ by
    by_cases hjt : j < t
    · have hconst : su j = fun _ ↦ uPast j := by ext1 v; simp [su, hjt]
      have h0 : luMap j = 0 := by ext v i; simp [luMap, hjt]
      rw [hconst, h0]
      exact hasFDerivAt_const (uPast j) z
    · have hEq : su j = luMap j := by
        ext1 v; simp [su, luMap, hjt, hj]
      rw [hEq]
      exact (luMap j).hasFDerivAt
  have hobj_eq : trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R =
      fun w ↦
        (∑ j ∈ Finset.range T, ℓ j (sx j w) (su j w)) + ℓT (sx T w) -
          (1 / (2 * μ)) * ((sx 0 w - xHat0) ⬝ᵥ (P⁻¹ *ᵥ (sx 0 w - xHat0))) -
          (1 / (2 * μ)) *
            (∑ j ∈ Finset.Icc 1 t,
              (yMeas j - h j (sx j w)) ⬝ᵥ ((R j)⁻¹ *ᵥ (yMeas j - h j (sx j w)))) -
          (1 / (2 * μ)) *
            (∑ j ∈ Finset.range T,
              (sx (j + 1) w - f j (sx j w) (su j w)) ⬝ᵥ
                ((Q (j + 1))⁻¹ *ᵥ (sx (j + 1) w - f j (sx j w) (su j w)))) := by
    ext w
    rw [show trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R w =
        unconstrainedObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R
          (fun k ↦ if hk : k < T + 1 then unpackState w ⟨k, hk⟩ else 0)
          (fun j ↦ if hj : j - t < T - t then unpackControl w ⟨j - t, hj⟩ else 0) from rfl,
      unconstrainedObjective_def]
    have hcu : ∀ j < T, combineControl t uPast
        (fun m ↦ if hm : m - t < T - t then unpackControl w ⟨m - t, hm⟩ else 0) j = su j w := by
      intro j hj
      by_cases hjt : j < t
      · rw [combineControl_of_lt hjt]
        dsimp [su]
        rw [dite_eq_left_iff.mpr fun h ↦ absurd hjt h]
      · have hle : t ≤ j := Nat.le_of_not_lt hjt
        have hmt : j - t < T - t := by omega
        rw [combineControl_of_le hle]
        dsimp [su]
        have h1 : (if h : j < t then uPast j
            else if hjT : j < T then unpackControl w ⟨j - t, by omega⟩ else 0) =
            unpackControl w ⟨j - t, hmt⟩ := by
          have h1a : (if h : j < t then uPast j
              else if hjT : j < T then unpackControl w ⟨j - t, by omega⟩ else 0) =
              if hjT : j < T then unpackControl w ⟨j - t, by omega⟩ else 0 :=
            dite_eq_right_iff.mpr fun h ↦ absurd h hjt
          rw [h1a]
          exact dite_eq_left_iff.mpr fun h ↦ absurd hj h
        have h2 : (if hm : j - t < T - t then unpackControl w ⟨j - t, hm⟩ else 0) =
            unpackControl w ⟨j - t, hmt⟩ :=
          dite_eq_left hmt
        rw [h1, h2]
    have hsum1 : ∑ j ∈ Finset.range T, ℓ j
        (if hk : j < T + 1 then unpackState w ⟨j, hk⟩ else 0)
        (combineControl t uPast
          (fun m ↦ if hm : m - t < T - t then unpackControl w ⟨m - t, hm⟩ else 0) j) =
        ∑ j ∈ Finset.range T, ℓ j (sx j w) (su j w) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [hcu j (Finset.mem_range.mp hj)]
    have hterm2 : ℓT (if hk : T < T + 1 then unpackState w ⟨T, hk⟩ else 0) = ℓT (sx T w) := rfl
    have hprior : (if hk : 0 < T + 1 then unpackState w ⟨0, hk⟩ else 0) - xHat0 = sx 0 w - xHat0 :=
      rfl
    have hsumR : ∑ j ∈ Finset.Icc 1 t,
        (yMeas j - h j (if hk : j < T + 1 then unpackState w ⟨j, hk⟩ else 0)) ⬝ᵥ
          ((R j)⁻¹ *ᵥ (yMeas j - h j (if hk : j < T + 1 then unpackState w ⟨j, hk⟩ else 0))) =
        ∑ j ∈ Finset.Icc 1 t,
          (yMeas j - h j (sx j w)) ⬝ᵥ ((R j)⁻¹ *ᵥ (yMeas j - h j (sx j w))) := rfl
    have hsumQ : ∑ j ∈ Finset.range T,
        ((if hk : j + 1 < T + 1 then unpackState w ⟨j + 1, hk⟩ else 0) -
          f j (if hk : j < T + 1 then unpackState w ⟨j, hk⟩ else 0)
            (combineControl t uPast
              (fun m ↦ if hm : m - t < T - t then unpackControl w ⟨m - t, hm⟩ else 0) j)) ⬝ᵥ
          ((Q (j + 1))⁻¹ *ᵥ
            ((if hk : j + 1 < T + 1 then unpackState w ⟨j + 1, hk⟩ else 0) -
              f j (if hk : j < T + 1 then unpackState w ⟨j, hk⟩ else 0)
                (combineControl t uPast
                  (fun m ↦ if hm : m - t < T - t then unpackControl w ⟨m - t, hm⟩ else 0) j))) =
        ∑ j ∈ Finset.range T,
          (sx (j + 1) w - f j (sx j w) (su j w)) ⬝ᵥ
            ((Q (j + 1))⁻¹ *ᵥ (sx (j + 1) w - f j (sx j w) (su j w))) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [hcu j (Finset.mem_range.mp hj)]
    change _ + _ - _ - _ - _ = _ + _ - _ - _ - _
    rw [hsum1, hterm2, hprior, hsumR, hsumQ]
  rw [hobj_eq]
  -- Derivative of term 1: ∑ j ∈ range T, ℓ_j(x_j, u_j)
  have hd_ℓ : ∀ j ∈ Finset.range T,
      HasFDerivAt (fun w ↦ ℓ j (sx j w) (su j w))
        ((fderiv ℝ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j p.1 p.2) (x j, u j)).comp
          ((lxMap j).prod (luMap j))) z := by
    intro j hj
    have hjT := Finset.mem_range.mp hj
    have hℓj : HasFDerivAt (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j p.1 p.2)
        (fderiv ℝ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j p.1 p.2) (x j, u j))
        (sx j z, su j z) := by
      rw [hsx_z j (Nat.lt_succ_of_lt hjT), hsu_z j hjT]
      exact (hℓ j hjT).hasFDerivAt
    exact hℓj.comp z ((hsx_deriv j (Nat.lt_succ_of_lt hjT)).prodMk (hsu_deriv j hjT))
  have hd_term1 : HasFDerivAt (fun w ↦ ∑ j ∈ Finset.range T, ℓ j (sx j w) (su j w))
      (∑ j ∈ Finset.range T,
        (fderiv ℝ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j p.1 p.2) (x j, u j)).comp
          ((lxMap j).prod (luMap j))) z := by
    convert HasFDerivAt.sum fun j hj ↦ hd_ℓ j hj using 1
    ext w; simp
  -- Derivative of term 2: ℓT(x_T)
  have hd_term2 : HasFDerivAt (fun w ↦ ℓT (sx T w))
      ((fderiv ℝ ℓT (x T)).comp (lxMap T)) z := by
    have hℓT' : HasFDerivAt ℓT (fderiv ℝ ℓT (x T)) (sx T z) := by
      rw [hsx_z T (Nat.lt_succ_self T)]
      exact hℓT.hasFDerivAt
    exact hℓT'.comp z (hsx_deriv T (Nat.lt_succ_self T))
  -- Derivative of term 3: prior penalty (1/(2μ)) (x_0 - xHat0)ᵀ P⁻¹ (x_0 - xHat0)
  have hd_prior : HasFDerivAt
      (fun w ↦ (1 / (2 * μ)) * ((sx 0 w - xHat0) ⬝ᵥ (P⁻¹ *ᵥ (sx 0 w - xHat0))))
      ((1 / (2 * μ)) • LinearMap.toContinuousLinearMap
        (LinearMap.mk
          (AddHom.mk (fun v ↦ 2 * ((P⁻¹ *ᵥ (x 0 - xHat0)) ⬝ᵥ lxMap 0 v))
            fun a b ↦ by simp [map_add, dotProduct_add]; ring)
          fun (c : ℝ) (a : TrajectoryVec T t nx nu) ↦ by
            simp only [RingHom.id_apply]
            rw [map_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
            ring)) z := by
    have hg : HasFDerivAt (fun w ↦ sx 0 w - xHat0) (lxMap 0) z :=
      (hsx_deriv 0 (Nat.zero_lt_succ T)).sub_const xHat0
    have hq := hasFDerivAt_quadForm P⁻¹ hP.inv hg
    rw [hsx_z 0 (Nat.zero_lt_succ T)] at hq
    exact hq.const_mul (1 / (2 * μ))
  -- Derivative of term 4: measurement penalties
  have hd_meas_j : ∀ j ∈ Finset.Icc 1 t,
      HasFDerivAt
        (fun w ↦ (yMeas j - h j (sx j w)) ⬝ᵥ ((R j)⁻¹ *ᵥ (yMeas j - h j (sx j w))))
        (LinearMap.toContinuousLinearMap
          (LinearMap.mk
            (AddHom.mk
              (fun v ↦ 2 * (((R j)⁻¹ *ᵥ (yMeas j - h j (x j))) ⬝ᵥ
                (-(fderiv ℝ (h j) (x j) (lxMap j v)))))
              fun a b ↦ by simp [map_add, dotProduct_add]; ring)
            fun (c : ℝ) (a : TrajectoryVec T t nx nu) ↦ by
              simp only [RingHom.id_apply]
              rw [map_smul, map_smul, dotProduct_neg, dotProduct_neg, dotProduct_smul,
                smul_eq_mul, smul_eq_mul]
              ring)) z := by
    intro j hj
    have hjIcc := Finset.mem_Icc.mp hj
    have hjT : j < T + 1 := by omega
    have hhj : HasFDerivAt (h j) (fderiv ℝ (h j) (x j)) (sx j z) := by
      rw [hsx_z j hjT]
      exact (hh j hj).hasFDerivAt
    have hcomp := (hhj.comp z (hsx_deriv j hjT)).const_sub (yMeas j)
    have hq := hasFDerivAt_quadForm (R j)⁻¹ (hR j hj).inv hcomp
    refine hq.congr_fderiv ?_
    ext v
    change 2 * (((R j)⁻¹ *ᵥ (yMeas j - h j (sx j z))) ⬝ᵥ -(fderiv ℝ (h j) (x j) (lxMap j v))) =
      2 * (((R j)⁻¹ *ᵥ (yMeas j - h j (x j))) ⬝ᵥ -(fderiv ℝ (h j) (x j) (lxMap j v)))
    rw [hsx_z j hjT]
  have hd_term4 : HasFDerivAt
      (fun w ↦ (1 / (2 * μ)) *
        ∑ j ∈ Finset.Icc 1 t, (yMeas j - h j (sx j w)) ⬝ᵥ ((R j)⁻¹ *ᵥ (yMeas j - h j (sx j w))))
      ((1 / (2 * μ)) • ∑ j ∈ Finset.Icc 1 t,
        LinearMap.toContinuousLinearMap
          (LinearMap.mk
            (AddHom.mk
              (fun v ↦ 2 * (((R j)⁻¹ *ᵥ (yMeas j - h j (x j))) ⬝ᵥ
                (-(fderiv ℝ (h j) (x j) (lxMap j v)))))
              fun a b ↦ by simp [map_add, dotProduct_add]; ring)
            fun (c : ℝ) (a : TrajectoryVec T t nx nu) ↦ by
              simp only [RingHom.id_apply]
              rw [map_smul, map_smul, dotProduct_neg, dotProduct_neg, dotProduct_smul,
                smul_eq_mul, smul_eq_mul]
              ring)) z := by
    convert (HasFDerivAt.sum fun j hj ↦ hd_meas_j j hj).const_mul (1 / (2 * μ)) using 1
    ext w; simp
  -- Derivative of term 5: process penalties
  have hd_proc_j : ∀ j ∈ Finset.range T,
      HasFDerivAt
        (fun w ↦ (sx (j + 1) w - f j (sx j w) (su j w)) ⬝ᵥ
          ((Q (j + 1))⁻¹ *ᵥ (sx (j + 1) w - f j (sx j w) (su j w))))
        (LinearMap.toContinuousLinearMap
          (LinearMap.mk
            (AddHom.mk
              (fun v ↦
                2 * (((Q (j + 1))⁻¹ *ᵥ stateDefect f x u j) ⬝ᵥ
                  (lxMap (j + 1) v -
                    fderiv ℝ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j p.1 p.2) (x j, u j)
                      (lxMap j v, luMap j v))))
              fun a b ↦ by
                have hadd : (lxMap j (a + b), luMap j (a + b)) =
                    (lxMap j a, luMap j a) + (lxMap j b, luMap j b) := by
                  ext <;> simp [map_add]
                rw [map_add, hadd, map_add]
                simp only [dotProduct_sub, dotProduct_add]
                ring)
            fun (c : ℝ) (a : TrajectoryVec T t nx nu) ↦ by
              simp only [RingHom.id_apply]
              rw [map_smul, show (lxMap j (c • a), luMap j (c • a)) =
                  c • (lxMap j a, luMap j a) from by
                ext <;> simp [map_smul], map_smul, ← smul_sub, dotProduct_smul,
                smul_eq_mul, smul_eq_mul]
              ring)) z := by
    intro j hj
    have hjT := Finset.mem_range.mp hj
    have hfj : HasFDerivAt (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j p.1 p.2)
        (fderiv ℝ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j p.1 p.2) (x j, u j))
        (sx j z, su j z) := by
      rw [hsx_z j (Nat.lt_succ_of_lt hjT), hsu_z j hjT]
      exact (hf j hjT).hasFDerivAt
    have hpair := (hsx_deriv j (Nat.lt_succ_of_lt hjT)).prodMk (hsu_deriv j hjT)
    have hsub := (hsx_deriv (j + 1) (Nat.succ_lt_succ hjT)).sub (hfj.comp z hpair)
    have hq := hasFDerivAt_quadForm (Q (j + 1))⁻¹ (hQ j hjT).inv hsub
    refine hq.congr_fderiv ?_
    ext v
    change 2 * (((Q (j + 1))⁻¹ *ᵥ (sx (j + 1) z - f j (sx j z) (su j z))) ⬝ᵥ
        (lxMap (j + 1) v -
          fderiv ℝ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j p.1 p.2) (x j, u j)
            (lxMap j v, luMap j v))) =
      2 * (((Q (j + 1))⁻¹ *ᵥ stateDefect f x u j) ⬝ᵥ
        (lxMap (j + 1) v -
          fderiv ℝ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j p.1 p.2) (x j, u j)
            (lxMap j v, luMap j v)))
    rw [hsx_z (j + 1) (Nat.succ_lt_succ hjT), hsx_z j (Nat.lt_succ_of_lt hjT), hsu_z j hjT]
    rfl
  have hd_term5 : HasFDerivAt
      (fun w ↦ (1 / (2 * μ)) *
        ∑ j ∈ Finset.range T,
          (sx (j + 1) w - f j (sx j w) (su j w)) ⬝ᵥ
            ((Q (j + 1))⁻¹ *ᵥ (sx (j + 1) w - f j (sx j w) (su j w))))
      ((1 / (2 * μ)) • ∑ j ∈ Finset.range T,
        LinearMap.toContinuousLinearMap
          (LinearMap.mk
            (AddHom.mk
              (fun v ↦
                2 * (((Q (j + 1))⁻¹ *ᵥ stateDefect f x u j) ⬝ᵥ
                  (lxMap (j + 1) v -
                    fderiv ℝ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j p.1 p.2) (x j, u j)
                      (lxMap j v, luMap j v))))
              fun a b ↦ by
                have hadd : (lxMap j (a + b), luMap j (a + b)) =
                    (lxMap j a, luMap j a) + (lxMap j b, luMap j b) := by
                  ext <;> simp [map_add]
                rw [map_add, hadd, map_add]
                simp only [dotProduct_sub, dotProduct_add]
                ring)
            fun (c : ℝ) (a : TrajectoryVec T t nx nu) ↦ by
              simp only [RingHom.id_apply]
              rw [map_smul, show (lxMap j (c • a), luMap j (c • a)) =
                  c • (lxMap j a, luMap j a) from by
                ext <;> simp [map_smul], map_smul, ← smul_sub, dotProduct_smul,
                smul_eq_mul, smul_eq_mul]
              ring)) z := by
    convert (HasFDerivAt.sum fun j hj ↦ hd_proc_j j hj).const_mul (1 / (2 * μ)) using 1
    ext w; simp
  have hd_total := (((hd_term1.add hd_term2).sub hd_prior).sub hd_term4).sub hd_term5
  refine hd_total.congr_fderiv ?_
  -- Match the assembled Fréchet derivative with `blockGradX` and `blockGradU` on arbitrary `v`.
  ext v
  simp only [sub_apply, add_apply, smul_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_eq_mul,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  -- Helper rewrites on `lxMap`, `luMap`, and partial derivatives of `ℓ`, `f`, `h`.
  have hlx_val : ∀ k (hk : k < T + 1), lxMap k v = unpackState v ⟨k, hk⟩ := fun k hk ↦ by
    exact hsx_eq k hk v
  have hlu_val : ∀ j (hj : j < T),
      luMap j v = if hjt : t ≤ j then unpackControl v ⟨j - t, by omega⟩ else 0 := fun j hj ↦ by
    by_cases hjt : j < t
    · simp [luMap, hjt, Nat.not_le.mpr hjt]
    · have hle : t ≤ j := Nat.le_of_not_lt hjt
      simp [luMap, hjt, hj, hle]
  have hℓ_split : ∀ j (hj : j < T),
      fderiv ℝ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j p.1 p.2) (x j, u j)
          (lxMap j v, luMap j v) =
        costGradX ℓ x u j ⬝ᵥ lxMap j v + costGradU ℓ x u j ⬝ᵥ luMap j v := by
    intro j hj
    have hsplit : (lxMap j v, luMap j v) = (lxMap j v, 0) + (0, luMap j v) := by
      ext <;> simp
    rw [hsplit, map_add]
    have h1 : HasFDerivAt (fun z' : Fin nx → ℝ ↦ (z', u j))
        (ContinuousLinearMap.inl ℝ (Fin nx → ℝ) (Fin nu → ℝ)) (x j) :=
      (hasFDerivAt_id (x j)).prodMk (hasFDerivAt_const (u j) (x j))
    have h2 : HasFDerivAt (fun v' : Fin nu → ℝ ↦ (x j, v'))
        (ContinuousLinearMap.inr ℝ (Fin nx → ℝ) (Fin nu → ℝ)) (u j) :=
      (hasFDerivAt_const (x j) (u j)).prodMk (hasFDerivAt_id (u j))
    have hdx : fderiv ℝ (fun z' ↦ ℓ j z' (u j)) (x j) =
        (fderiv ℝ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j p.1 p.2) (x j, u j)).comp
          (ContinuousLinearMap.inl ℝ (Fin nx → ℝ) (Fin nu → ℝ)) := by
      have hp := (hℓ j hj).hasFDerivAt
      have hc : HasFDerivAt
          ((fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j p.1 p.2) ∘ fun z' ↦ (z', u j))
          ((fderiv ℝ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j p.1 p.2) (x j, u j)).comp
            (ContinuousLinearMap.inl ℝ (Fin nx → ℝ) (Fin nu → ℝ))) (x j) :=
        hp.comp (x j) h1
      exact hc.fderiv
    have hdu : fderiv ℝ (fun v' ↦ ℓ j (x j) v') (u j) =
        (fderiv ℝ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j p.1 p.2) (x j, u j)).comp
          (ContinuousLinearMap.inr ℝ (Fin nx → ℝ) (Fin nu → ℝ)) := by
      have hp := (hℓ j hj).hasFDerivAt
      have hc : HasFDerivAt
          ((fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j p.1 p.2) ∘ fun v' ↦ (x j, v'))
          ((fderiv ℝ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j p.1 p.2) (x j, u j)).comp
            (ContinuousLinearMap.inr ℝ (Fin nx → ℝ) (Fin nu → ℝ))) (u j) :=
        hp.comp (u j) h2
      exact hc.fderiv
    have hgx : costGradX ℓ x u j ⬝ᵥ lxMap j v =
        fderiv ℝ (fun z' ↦ ℓ j z' (u j)) (x j) (lxMap j v) := by simp [costGradX]
    have hgu : costGradU ℓ x u j ⬝ᵥ luMap j v =
        fderiv ℝ (fun v' ↦ ℓ j (x j) v') (u j) (luMap j v) := by simp [costGradU]
    rw [hgx, hgu, hdx, hdu]
    simp [ContinuousLinearMap.inl, ContinuousLinearMap.inr]
  have hf_split : ∀ j (hj : j < T),
      fderiv ℝ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j p.1 p.2) (x j, u j)
          (lxMap j v, luMap j v) =
        dynJacX f x u j *ᵥ lxMap j v + dynJacU f x u j *ᵥ luMap j v := by
    intro j hj
    have hsplit : (lxMap j v, luMap j v) = (lxMap j v, 0) + (0, luMap j v) := by
      ext <;> simp
    rw [hsplit, map_add]
    have h1 : HasFDerivAt (fun z' : Fin nx → ℝ ↦ (z', u j))
        (ContinuousLinearMap.inl ℝ (Fin nx → ℝ) (Fin nu → ℝ)) (x j) :=
      (hasFDerivAt_id (x j)).prodMk (hasFDerivAt_const (u j) (x j))
    have h2 : HasFDerivAt (fun v' : Fin nu → ℝ ↦ (x j, v'))
        (ContinuousLinearMap.inr ℝ (Fin nx → ℝ) (Fin nu → ℝ)) (u j) :=
      (hasFDerivAt_const (x j) (u j)).prodMk (hasFDerivAt_id (u j))
    have hdx : fderiv ℝ (fun z' ↦ f j z' (u j)) (x j) =
        (fderiv ℝ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j p.1 p.2) (x j, u j)).comp
          (ContinuousLinearMap.inl ℝ (Fin nx → ℝ) (Fin nu → ℝ)) := by
      have hp := (hf j hj).hasFDerivAt
      have hc : HasFDerivAt
          ((fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j p.1 p.2) ∘ fun z' ↦ (z', u j))
          ((fderiv ℝ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j p.1 p.2) (x j, u j)).comp
            (ContinuousLinearMap.inl ℝ (Fin nx → ℝ) (Fin nu → ℝ))) (x j) :=
        hp.comp (x j) h1
      exact hc.fderiv
    have hdu : fderiv ℝ (fun v' ↦ f j (x j) v') (u j) =
        (fderiv ℝ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j p.1 p.2) (x j, u j)).comp
          (ContinuousLinearMap.inr ℝ (Fin nx → ℝ) (Fin nu → ℝ)) := by
      have hp := (hf j hj).hasFDerivAt
      have hc : HasFDerivAt
          ((fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j p.1 p.2) ∘ fun v' ↦ (x j, v'))
          ((fderiv ℝ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j p.1 p.2) (x j, u j)).comp
            (ContinuousLinearMap.inr ℝ (Fin nx → ℝ) (Fin nu → ℝ))) (u j) :=
        hp.comp (u j) h2
      exact hc.fderiv
    have hgx : dynJacX f x u j *ᵥ lxMap j v =
        fderiv ℝ (fun z' ↦ f j z' (u j)) (x j) (lxMap j v) := by simp [dynJacX]
    have hgu : dynJacU f x u j *ᵥ luMap j v =
        fderiv ℝ (fun v' ↦ f j (x j) v') (u j) (luMap j v) := by simp [dynJacU]
    rw [hgx, hgu, hdx, hdu]
    simp [ContinuousLinearMap.inl, ContinuousLinearMap.inr]
  -- Cancel `1/(2μ) * (2 * ...)` to `μ⁻¹ * ...` and regroup sums over `Fin (T+1)` and `Fin (T-t)`.
  have hhalf : ∀ r : ℝ, (1 / (2 * μ)) * (2 * r) = μ⁻¹ * r := fun r ↦ by
    by_cases hμ : μ = 0
    · simp [hμ]
    · field_simp [hμ]
  have hℓT_term : fderiv ℝ ℓT (x T) (lxMap T v) = termGradX ℓT (x T) ⬝ᵥ lxMap T v := by
    simp [termGradX]
  -- Simplify each RHS piece
  rw [hℓT_term]
  have hr1 : ∑ j ∈ Finset.range T,
      fderiv ℝ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j p.1 p.2) (x j, u j)
        (lxMap j v, luMap j v) =
      (∑ j ∈ Finset.range T, costGradX ℓ x u j ⬝ᵥ lxMap j v) +
      (∑ j ∈ Finset.range T, costGradU ℓ x u j ⬝ᵥ luMap j v) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact hℓ_split j (Finset.mem_range.mp hj)
  have hr4 : (1 / (2 * μ)) * ∑ j ∈ Finset.Icc 1 t,
      2 * (((R j)⁻¹ *ᵥ (yMeas j - h j (x j))) ⬝ᵥ -(fderiv ℝ (h j) (x j) (lxMap j v))) =
      - ∑ j ∈ Finset.Icc 1 t,
        (μ⁻¹ • ((measJacX h x j)ᵀ *ᵥ ((R j)⁻¹ *ᵥ measDefect h yMeas x j))) ⬝ᵥ lxMap j v := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hhalf, ← vecJac_mulVec (h j) (x j) (lxMap j v)]
    change _ = - ((μ⁻¹ • ((measJacX h x j)ᵀ *ᵥ ((R j)⁻¹ *ᵥ (yMeas j - h j (x j))))) ⬝ᵥ lxMap j v)
    rw [smul_dotProduct, smul_eq_mul, ← dotProduct_transpose_mulVec]
    simp [measJacX, dotProduct_neg]
  have hr5 : (1 / (2 * μ)) * ∑ j ∈ Finset.range T,
      2 * (((Q (j + 1))⁻¹ *ᵥ stateDefect f x u j) ⬝ᵥ
        (lxMap (j + 1) v -
          fderiv ℝ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j p.1 p.2) (x j, u j)
            (lxMap j v, luMap j v))) =
      (∑ j ∈ Finset.range T,
        (μ⁻¹ • ((Q (j + 1))⁻¹ *ᵥ stateDefect f x u j)) ⬝ᵥ lxMap (j + 1) v) -
      (∑ j ∈ Finset.range T,
        (μ⁻¹ • ((dynJacX f x u j)ᵀ *ᵥ ((Q (j + 1))⁻¹ *ᵥ stateDefect f x u j))) ⬝ᵥ lxMap j v) -
      (∑ j ∈ Finset.range T,
        (μ⁻¹ • ((dynJacU f x u j)ᵀ *ᵥ ((Q (j + 1))⁻¹ *ᵥ stateDefect f x u j))) ⬝ᵥ luMap j v) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjT := Finset.mem_range.mp hj
    rw [hf_split j hjT, hhalf]
    simp only [dotProduct_sub, dotProduct_add, smul_dotProduct, smul_eq_mul,
      dotProduct_transpose_mulVec]
    ring
  have hr3 : (1 / (2 * μ)) * (2 * ((P⁻¹ *ᵥ (x 0 - xHat0)) ⬝ᵥ lxMap 0 v)) =
      (μ⁻¹ • (P⁻¹ *ᵥ (x 0 - xHat0))) ⬝ᵥ lxMap 0 v := by
    rw [hhalf, smul_dotProduct, smul_eq_mul]
  rw [hr1, hr3, hr4, hr5]
  -- Convert `Fin (T + 1)` and `Fin (T - t)` sums on LHS to `Finset.range` sums!
  have hlhs_x : ∑ k : Fin (T + 1),
      blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u k.val ⬝ᵥ unpackState v k =
      ∑ k ∈ Finset.range (T + 1),
        blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u k ⬝ᵥ lxMap k v := by
    have hfin : ∑ k ∈ Finset.range (T + 1),
        blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u k ⬝ᵥ lxMap k v =
        ∑ k : Fin (T + 1),
          blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u k.val ⬝ᵥ unpackState v k := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦
        blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u k ⬝ᵥ lxMap k v)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hlx_val k.val k.isLt]
    exact hfin.symm
  have hlhs_u : ∑ m : Fin (T - t),
      blockGradU μ f ℓ Q x u (t + m.val) ⬝ᵥ unpackControl v m =
      ∑ j ∈ Finset.range T,
        (costGradU ℓ x u j +
          μ⁻¹ • ((dynJacU f x u j)ᵀ *ᵥ ((Q (j + 1))⁻¹ *ᵥ stateDefect f x u j))) ⬝ᵥ luMap j v := by
    have hsplit : ∑ j ∈ Finset.range T,
        (costGradU ℓ x u j +
          μ⁻¹ • ((dynJacU f x u j)ᵀ *ᵥ ((Q (j + 1))⁻¹ *ᵥ stateDefect f x u j))) ⬝ᵥ luMap j v =
        ∑ j ∈ Finset.Ico t T, blockGradU μ f ℓ Q x u j ⬝ᵥ
          if hjm : j - t < T - t then unpackControl v ⟨j - t, hjm⟩ else 0 := by
      have hdecomp : Finset.range T = Finset.range t ∪ Finset.Ico t T := by
        ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range t) (Finset.Ico t T) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
      rw [hdecomp, Finset.sum_union hdisj]
      have h0 : ∑ j ∈ Finset.range t,
          (costGradU ℓ x u j + μ⁻¹ • ((dynJacU f x u j)ᵀ *ᵥ
            ((Q (j + 1))⁻¹ *ᵥ stateDefect f x u j))) ⬝ᵥ luMap j v = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjt := Finset.mem_range.mp hj
        have hlu0 : luMap j v = 0 := by simp [luMap, hjt]
        rw [hlu0, dotProduct_zero]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjIco := Finset.mem_Ico.mp hj
      have hjm : j - t < T - t := by omega
      rw [hlu_val j hjIco.2, dite_eq_left hjIco.1, dite_eq_left hjm]
      rfl
    rw [hsplit]
    have hIco : ∑ j ∈ Finset.Ico t T,
        blockGradU μ f ℓ Q x u j ⬝ᵥ
          (if hjm : j - t < T - t then unpackControl v ⟨j - t, hjm⟩ else 0) =
        ∑ m ∈ Finset.range (T - t),
          blockGradU μ f ℓ Q x u (t + m) ⬝ᵥ
            (if hm : m < T - t then unpackControl v ⟨m, hm⟩ else 0) := by
      refine Finset.sum_nbij' (fun j ↦ j - t) (fun m ↦ t + m) ?_ ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
      · intro m hm; simp only [Finset.mem_range, Finset.mem_Ico] at hm ⊢; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj; omega
      · intro m _; omega
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        have hadd : t + (j - t) = j := by omega
        simp [hadd]
    rw [hIco]
    have hfin : ∑ m ∈ Finset.range (T - t),
        blockGradU μ f ℓ Q x u (t + m) ⬝ᵥ
          (if hm : m < T - t then unpackControl v ⟨m, hm⟩ else 0) =
        ∑ m : Fin (T - t),
          blockGradU μ f ℓ Q x u (t + m.val) ⬝ᵥ unpackControl v m := by
      rw [← Fin.sum_univ_eq_sum_range (fun m ↦
        blockGradU μ f ℓ Q x u (t + m) ⬝ᵥ
          (if hm : m < T - t then unpackControl v ⟨m, hm⟩ else 0))]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [dite_eq_left m.isLt]
    exact hfin.symm
  rw [hlhs_x, hlhs_u]
  -- Expand `∑ k ∈ range (T + 1), blockGradX ... k ⬝ᵥ lxMap k v` and match every term!
  have hsum_blockX : ∑ k ∈ Finset.range (T + 1),
      blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u k ⬝ᵥ lxMap k v =
      (∑ k ∈ Finset.range T, costGradX ℓ x u k ⬝ᵥ lxMap k v) +
      termGradX ℓT (x T) ⬝ᵥ lxMap T v +
      (∑ k ∈ Finset.range T,
        (μ⁻¹ • ((dynJacX f x u k)ᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ stateDefect f x u k))) ⬝ᵥ lxMap k v) -
      (μ⁻¹ • (P⁻¹ *ᵥ (x 0 - xHat0))) ⬝ᵥ lxMap 0 v -
      (∑ k ∈ Finset.range T,
        (μ⁻¹ • ((Q (k + 1))⁻¹ *ᵥ stateDefect f x u k)) ⬝ᵥ lxMap (k + 1) v) +
      (∑ k ∈ Finset.Icc 1 t,
        (μ⁻¹ • ((measJacX h x k)ᵀ *ᵥ ((R k)⁻¹ *ᵥ measDefect h yMeas x k))) ⬝ᵥ lxMap k v) := by
    have hblock_exp : ∀ k ∈ Finset.range (T + 1),
        blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u k ⬝ᵥ lxMap k v =
        (if k = T then termGradX ℓT (x T) ⬝ᵥ lxMap T v
          else costGradX ℓ x u k ⬝ᵥ lxMap k v +
            (μ⁻¹ • ((dynJacX f x u k)ᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ stateDefect f x u k))) ⬝ᵥ lxMap k v) -
        (if k = 0 then (μ⁻¹ • (P⁻¹ *ᵥ (x 0 - xHat0))) ⬝ᵥ lxMap 0 v
          else (μ⁻¹ • ((Q k)⁻¹ *ᵥ stateDefect f x u (k - 1))) ⬝ᵥ lxMap k v) +
        (if 1 ≤ k ∧ k ≤ t then
          (μ⁻¹ • ((measJacX h x k)ᵀ *ᵥ ((R k)⁻¹ *ᵥ measDefect h yMeas x k))) ⬝ᵥ lxMap k v
          else 0) := by
      intro k _
      by_cases hk0 : k = 0
      · have hprev_eq : (if k = 0 then P⁻¹ *ᵥ (x 0 - xHat0)
            else (Q k)⁻¹ *ᵥ (x k - f (k - 1) (x (k - 1)) (u (k - 1)))) =
            P⁻¹ *ᵥ (x 0 - xHat0) := ite_eq_left_iff.mpr (fun h ↦ absurd hk0 h)
        have hm0 : ¬ (1 ≤ k ∧ k ≤ t) := by omega
        have hmterm : (if 1 ≤ k ∧ k ≤ t then
            (measJacX h x k)ᵀ *ᵥ ((R k)⁻¹ *ᵥ measDefect h yMeas x k) else 0) = 0 :=
          ite_eq_right_iff.mpr (fun h ↦ absurd h hm0)
        dsimp [blockGradX]
        rw [hprev_eq, hmterm, smul_zero, add_zero]
        by_cases hT0 : k = T
        · have hkx : lxMap k v = lxMap T v := by rw [hT0]
          have hk0x : lxMap k v = lxMap 0 v := by rw [hk0]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hT0 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hT0 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hk0 h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hm0),
            add_zero, sub_dotProduct, hkx]
          rw [← hkx, hk0x]
        · have hk0x : lxMap k v = lxMap 0 v := by rw [hk0]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hT0),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hT0),
            ite_eq_left_iff.mpr (fun h ↦ absurd hk0 h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hm0),
            add_zero, add_zero, sub_dotProduct, add_dotProduct, hk0x, stateDefect_def]
      · have hsucc : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
        have hprev_eq : (if k = 0 then P⁻¹ *ᵥ (x 0 - xHat0)
            else (Q k)⁻¹ *ᵥ (x k - f (k - 1) (x (k - 1)) (u (k - 1)))) =
            (Q k)⁻¹ *ᵥ stateDefect f x u (k - 1) := by
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), stateDefect_def, hsucc]
        dsimp [blockGradX]
        rw [hprev_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)]
        by_cases hT : k = T
        · have hkx : lxMap k v = lxMap T v := by rw [hT]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hT h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hT h)]
          by_cases hm : 1 ≤ k ∧ k ≤ t
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hm h),
              add_dotProduct, sub_dotProduct, hkx]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hm), smul_zero, add_zero, add_zero,
              sub_dotProduct, hkx]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hT),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hT)]
          by_cases hm : 1 ≤ k ∧ k ≤ t
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hm h),
              add_dotProduct, sub_dotProduct, add_dotProduct, stateDefect_def]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hm), smul_zero, add_zero, add_zero,
              sub_dotProduct, add_dotProduct, stateDefect_def]
    rw [Finset.sum_congr rfl hblock_exp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hA : ∑ k ∈ Finset.range (T + 1),
        (if k = T then termGradX ℓT (x T) ⬝ᵥ lxMap T v
          else costGradX ℓ x u k ⬝ᵥ lxMap k v +
            (μ⁻¹ • ((dynJacX f x u k)ᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ stateDefect f x u k))) ⬝ᵥ lxMap k v) =
        (∑ k ∈ Finset.range T, costGradX ℓ x u k ⬝ᵥ lxMap k v) +
        termGradX ℓT (x T) ⬝ᵥ lxMap T v +
        (∑ k ∈ Finset.range T,
          (μ⁻¹ • ((dynJacX f x u k)ᵀ *ᵥ
            ((Q (k + 1))⁻¹ *ᵥ stateDefect f x u k))) ⬝ᵥ lxMap k v) := by
      rw [Finset.sum_range_succ, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hsub : ∑ k ∈ Finset.range T,
          (if k = T then termGradX ℓT (x T) ⬝ᵥ lxMap T v
            else costGradX ℓ x u k ⬝ᵥ lxMap k v +
              (μ⁻¹ • ((dynJacX f x u k)ᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ stateDefect f x u k))) ⬝ᵥ lxMap k v) =
          ∑ k ∈ Finset.range T,
            (costGradX ℓ x u k ⬝ᵥ lxMap k v +
              (μ⁻¹ • ((dynJacX f x u k)ᵀ *ᵥ
                ((Q (k + 1))⁻¹ *ᵥ stateDefect f x u k))) ⬝ᵥ lxMap k v) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_range.mp hk).ne
      rw [hsub, Finset.sum_add_distrib]
      ring
    have hB : ∑ k ∈ Finset.range (T + 1),
        (if k = 0 then (μ⁻¹ • (P⁻¹ *ᵥ (x 0 - xHat0))) ⬝ᵥ lxMap 0 v
          else (μ⁻¹ • ((Q k)⁻¹ *ᵥ stateDefect f x u (k - 1))) ⬝ᵥ lxMap k v) =
        (μ⁻¹ • (P⁻¹ *ᵥ (x 0 - xHat0))) ⬝ᵥ lxMap 0 v +
        ∑ k ∈ Finset.range T,
          (μ⁻¹ • ((Q (k + 1))⁻¹ *ᵥ stateDefect f x u k)) ⬝ᵥ lxMap (k + 1) v := by
      rw [Finset.sum_range_succ', ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hsub : ∑ k ∈ Finset.range T,
          (if k + 1 = 0 then (μ⁻¹ • (P⁻¹ *ᵥ (x 0 - xHat0))) ⬝ᵥ lxMap 0 v
            else (μ⁻¹ • ((Q (k + 1))⁻¹ *ᵥ stateDefect f x u (k + 1 - 1))) ⬝ᵥ lxMap (k + 1) v) =
          ∑ k ∈ Finset.range T,
            (μ⁻¹ • ((Q (k + 1))⁻¹ *ᵥ stateDefect f x u k)) ⬝ᵥ lxMap (k + 1) v := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k), Nat.add_sub_cancel]
      rw [hsub, add_comm]
    have hC : ∑ k ∈ Finset.range (T + 1),
        (if 1 ≤ k ∧ k ≤ t then
          (μ⁻¹ • ((measJacX h x k)ᵀ *ᵥ ((R k)⁻¹ *ᵥ measDefect h yMeas x k))) ⬝ᵥ lxMap k v
          else 0) =
        ∑ k ∈ Finset.Icc 1 t,
          (μ⁻¹ • ((measJacX h x k)ᵀ *ᵥ ((R k)⁻¹ *ᵥ measDefect h yMeas x k))) ⬝ᵥ lxMap k v := by
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [hA, hB, hC]
    ring
  rw [hsum_blockX]
  simp only [add_dotProduct, Finset.sum_add_distrib]
  ring

end FrechetDerivativeBridges

end Papers.arxiv_2206_11341
