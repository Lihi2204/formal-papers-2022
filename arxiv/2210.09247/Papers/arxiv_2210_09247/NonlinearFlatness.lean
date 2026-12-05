module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Kolar, Johannes Diwold, Conrad
   Gstöttner, Markus Schöberl, "Discrete-time Flatness and Linearization along Trajectories",
   arXiv:2210.09247 (v1), https://arxiv.org/abs/2210.09247, DOI:
   https://doi.org/10.1016/j.ifacol.2023.10.1405. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09247.DiscreteSystems
public import Papers.arxiv_2210_09247.LtvSystems

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Nonlinear Discrete-Time Flatness, Rank Conditions, and Local Reachability

This module formalizes the nonlinear local flatness framework for time-varying discrete-time
systems $x(k + 1) = f(k, x(k), u(k))$ (`IFAC_2023.tex`, Section 2):

1. **Linearized system and extension matrices along a trajectory**: `linStateMat`, `linInputMat`,
   `extStateMat`, `extInputMat`, determinant regularity from `IsSystemExtensionAlong`, and Fréchet
   derivative matrix-vector formulas.
2. **Backward trajectory determination and shift/window evaluators**: `iterBackwardState`,
   `iterBackwardControl`, `flatOutputTraj`, `shiftFlatOutputState`, `shiftFlatOutputJet`,
   `FlatWindow`, `flatWindowTraj`, `flatWindowCenter`, `paramShiftCoord`, and smoothness lemmas.
3. **Nonlinear local flatness definitions**: `IsEquilibrium`, `IsLocallyFlatOutputAlong`,
   `IsLocallyFlatAlong`, and `IsLocallyFlatAroundEquilibrium`.
4. **Local uniqueness, full-rank Jacobian properties, and local reachability**: local
   uniqueness of `(F_x, F_u)` and `F_x`, surjectivity and full row rank `n + m` of `(F_x, F_u)`
   and `n` of `F_x`, and local finite-horizon reachability for $k_f \ge k_i + \max_j r^j$.

## Main declarations

* `Papers.arxiv_2210_09247.linStateMat`, `Papers.arxiv_2210_09247.linInputMat`,
  `Papers.arxiv_2210_09247.extStateMat`, `Papers.arxiv_2210_09247.extInputMat`,
  `Papers.arxiv_2210_09247.jacobianExtMatrix_lin_eq`,
  `Papers.arxiv_2210_09247.fderiv_eq_linStateMat_add_linInputMat`.
* `Papers.arxiv_2210_09247.iterBackwardState`, `Papers.arxiv_2210_09247.iterBackwardControl`,
  `Papers.arxiv_2210_09247.iterBackwardState_eq_of_inverse`.
* `Papers.arxiv_2210_09247.flatOutputTraj`, `Papers.arxiv_2210_09247.shiftFlatOutputState`,
  `Papers.arxiv_2210_09247.shiftFlatOutputJet`, `Papers.arxiv_2210_09247.FlatWindow`,
  `Papers.arxiv_2210_09247.flatWindowTraj`, `Papers.arxiv_2210_09247.flatWindowCenter`,
  `Papers.arxiv_2210_09247.paramShiftCoord`.
* `Papers.arxiv_2210_09247.IsEquilibrium`, `Papers.arxiv_2210_09247.IsLocallyFlatOutputAlong`,
  `Papers.arxiv_2210_09247.IsLocallyFlatAlong`,
  `Papers.arxiv_2210_09247.IsLocallyFlatAroundEquilibrium`,
  `Papers.arxiv_2210_09247.IsLocallyFlatOutputAlong.isSubmersiveAlong`,
  `Papers.arxiv_2210_09247.IsLocallyFlatOutputAlong.trajectory_param_eventually`,
  `Papers.arxiv_2210_09247.IsLocallyFlatOutputAlong.param_trajectory_eventually`.
* `Papers.arxiv_2210_09247.IsLocallyFlatOutputAlong.param_unique_eventuallyEq`,
  `Papers.arxiv_2210_09247.IsLocallyFlatOutputAlong.paramState_unique_eventuallyEq`,
  `Papers.arxiv_2210_09247.flatJetSigmaEquiv`, `Papers.arxiv_2210_09247.flatStateJetSigmaEquiv`,
  `Papers.arxiv_2210_09247.jacobianFlatPairMatrix`,
  `Papers.arxiv_2210_09247.jacobianFlatStateJetMatrix`,
  `Papers.arxiv_2210_09247.IsLocallyFlatOutputAlong.surjective_fderiv_paramPair`,
  `Papers.arxiv_2210_09247.IsLocallyFlatOutputAlong.rank_jacobian_paramPair_eq`,
  `Papers.arxiv_2210_09247.IsLocallyFlatOutputAlong.surjective_fderiv_paramState`,
  `Papers.arxiv_2210_09247.IsLocallyFlatOutputAlong.rank_jacobian_paramState_eq`,
  `Papers.arxiv_2210_09247.IsLocallyReachableWithHorizon`,
  `Papers.arxiv_2210_09247.IsLocallyReachable`,
  `Papers.arxiv_2210_09247.IsLocallyFlatOutputAlong.isLocallyReachableWithHorizon`,
  `Papers.arxiv_2210_09247.IsLocallyFlatAlong.isLocallyReachable`.

## Source correspondence

`arXiv:2210.09247v1` (`IFAC_2023.tex`):
* Section 2 (, ,
  , , ,
  , lines 220–359): backward state/input determination,
  local flatness along a trajectory and around an equilibrium, local uniqueness of the
  parameterization, rank conditions `n + m` and `n`, and local reachability within `max_j r^j`
  steps.
* Section 3 (, , lines 362–408): linearized
  matrices `A(k)`, `B(k)`, `C_g(k)`, `D_g(k)` along a reference trajectory `(x, u)`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Matrix Topology

namespace Papers.arxiv_2210_09247

/-! ### 1. Linearized system and extension matrices along a trajectory -/

section LinearizedMatrices

variable {n m : ℕ} (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
  (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
  (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ)

/-- State Jacobian matrix `A(k) = \partial_x f(k, x(k), u(k))` along a trajectory `(x, u)`. -/
def linStateMat (k : ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  jacobianStateMatrix (f k) (x k, u k)

theorem linStateMat_def (k : ℤ) :
    linStateMat f x u k = jacobianStateMatrix (f k) (x k, u k) := rfl

@[simp, grind =]
theorem linStateMat_apply (k : ℤ) (i j : Fin n) :
    linStateMat f x u k i j = fderiv ℝ (f k) (x k, u k) (Pi.single j 1, 0) i := by
  simp [linStateMat_def]

/-- Input Jacobian matrix `B(k) = \partial_u f(k, x(k), u(k))` along a trajectory `(x, u)`. -/
def linInputMat (k : ℤ) : Matrix (Fin n) (Fin m) ℝ :=
  jacobianInputMatrix (f k) (x k, u k)

theorem linInputMat_def (k : ℤ) :
    linInputMat f x u k = jacobianInputMatrix (f k) (x k, u k) := rfl

@[simp, grind =]
theorem linInputMat_apply (k : ℤ) (i : Fin n) (j : Fin m) :
    linInputMat f x u k i j = fderiv ℝ (f k) (x k, u k) (0, Pi.single j 1) i := by
  simp [linInputMat_def]

/-- Extension state Jacobian matrix `C_g(k) = \partial_x g(k, x(k), u(k))` along `(x, u)`. -/
def extStateMat (k : ℤ) : Matrix (Fin m) (Fin n) ℝ :=
  LinearMap.toMatrix'
    (((fderiv ℝ (g k) (x k, u k)).comp
      (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin m → ℝ))).toLinearMap)

theorem extStateMat_def (k : ℤ) :
    extStateMat g x u k = LinearMap.toMatrix'
      (((fderiv ℝ (g k) (x k, u k)).comp
        (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin m → ℝ))).toLinearMap) := rfl

@[simp, grind =]
theorem extStateMat_apply (k : ℤ) (i : Fin m) (j : Fin n) :
    extStateMat g x u k i j = fderiv ℝ (g k) (x k, u k) (Pi.single j 1, 0) i := rfl

/-- Extension input Jacobian matrix `D_g(k) = \partial_u g(k, x(k), u(k))` along `(x, u)`. -/
def extInputMat (k : ℤ) : Matrix (Fin m) (Fin m) ℝ :=
  LinearMap.toMatrix'
    (((fderiv ℝ (g k) (x k, u k)).comp
      (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ))).toLinearMap)

theorem extInputMat_def (k : ℤ) :
    extInputMat g x u k = LinearMap.toMatrix'
      (((fderiv ℝ (g k) (x k, u k)).comp
        (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ))).toLinearMap) := rfl

@[simp, grind =]
theorem extInputMat_apply (k : ℤ) (i j : Fin m) :
    extInputMat g x u k i j = fderiv ℝ (g k) (x k, u k) (0, Pi.single j 1) i := rfl

/-- The block matrix built from `linStateMat`, `linInputMat`, `extStateMat`, `extInputMat`
equals `jacobianExtMatrix (f k) (g k) (x k, u k)`. -/
theorem jacobianExtMatrix_lin_eq (k : ℤ) :
    Matrix.fromBlocks (linStateMat f x u k) (linInputMat f x u k)
      (extStateMat g x u k) (extInputMat g x u k) =
      jacobianExtMatrix (f k) (g k) (x k, u k) := by
  ext (i | i) (j | j) <;> simp

/-- Matrix-vector action of `fderiv ℝ (f k) (x k, u k)` via `linStateMat` and `linInputMat`. -/
theorem fderiv_eq_linStateMat_add_linInputMat (k : ℤ) (dx : Fin n → ℝ) (du : Fin m → ℝ) :
    fderiv ℝ (f k) (x k, u k) (dx, du) =
      linStateMat f x u k *ᵥ dx + linInputMat f x u k *ᵥ du := by
  have hsplit : (dx, du) = (dx, 0) + (0, du) := Prod.ext (add_zero dx).symm (zero_add du).symm
  calc fderiv ℝ (f k) (x k, u k) (dx, du)
      = fderiv ℝ (f k) (x k, u k) (dx, 0) + fderiv ℝ (f k) (x k, u k) (0, du) := by
        rw [hsplit, ContinuousLinearMap.map_add]
    _ = linStateMat f x u k *ᵥ dx + linInputMat f x u k *ᵥ du := by
        rw [linStateMat_def, linInputMat_def, jacobianStateMatrix_mulVec,
          jacobianInputMatrix_mulVec]

/-- Matrix-vector action of `fderiv ℝ (g k) (x k, u k)` via `extStateMat` and `extInputMat`. -/
theorem fderiv_ext_eq_extStateMat_add_extInputMat (k : ℤ) (dx : Fin n → ℝ) (du : Fin m → ℝ) :
    fderiv ℝ (g k) (x k, u k) (dx, du) =
      extStateMat g x u k *ᵥ dx + extInputMat g x u k *ᵥ du := by
  have hsplit : (dx, du) = (dx, 0) + (0, du) := Prod.ext (add_zero dx).symm (zero_add du).symm
  have h1 : extStateMat g x u k *ᵥ dx = fderiv ℝ (g k) (x k, u k) (dx, 0) :=
    LinearMap.toMatrix'_mulVec _ dx
  have h2 : extInputMat g x u k *ᵥ du = fderiv ℝ (g k) (x k, u k) (0, du) :=
    LinearMap.toMatrix'_mulVec _ du
  calc fderiv ℝ (g k) (x k, u k) (dx, du)
      = fderiv ℝ (g k) (x k, u k) (dx, 0) + fderiv ℝ (g k) (x k, u k) (0, du) := by
        rw [hsplit, ContinuousLinearMap.map_add]
    _ = extStateMat g x u k *ᵥ dx + extInputMat g x u k *ᵥ du := by rw [h1, h2]

/-- Regularity of the linearized block matrix `[A(k) B(k); C_g(k) D_g(k)]` from
`IsSystemExtensionAlong f g x u`. -/
theorem extMat_det_ne_zero {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    (hfg : IsSystemExtensionAlong f g x u) (k : ℤ) :
    (Matrix.fromBlocks (linStateMat f x u k) (linInputMat f x u k)
      (extStateMat g x u k) (extInputMat g x u k)).det ≠ 0 := by
  rw [jacobianExtMatrix_lin_eq]
  exact ((isRegularExtensionAt_iff_det_ne_zero (f k) (g k) (x k, u k)).1 (hfg k)).2.2

end LinearizedMatrices

/-! ### 2. Backward trajectory determination and shift / window evaluators -/

section BackwardPropagation

variable {n m : ℕ} (ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))

/-- Backward-propagated state `x(k - β)` determined recursively from `x_k` and past `ζ`
values via the local inverse `ψ`. -/
def iterBackwardState (ζ : ℤ → Fin m → ℝ) (k : ℤ) (x_k : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x_k
  | β + 1 =>
      (ψ (k - (β + 1 : ℤ)) (iterBackwardState ζ k x_k β, ζ (k - (β + 1 : ℤ)))).1

@[simp, grind =]
theorem iterBackwardState_zero (ζ : ℤ → Fin m → ℝ) (k : ℤ) (x_k : Fin n → ℝ) :
    iterBackwardState ψ ζ k x_k 0 = x_k := rfl

theorem iterBackwardState_succ (ζ : ℤ → Fin m → ℝ) (k : ℤ) (x_k : Fin n → ℝ) (β : ℕ) :
    iterBackwardState ψ ζ k x_k (β + 1) =
      (ψ (k - (β + 1 : ℤ)) (iterBackwardState ψ ζ k x_k β, ζ (k - (β + 1 : ℤ)))).1 := rfl

/-- Backward-propagated input `u(k - (β + 1))` determined recursively from `x_k` and past `ζ`
values via `ψ`. -/
def iterBackwardControl (ζ : ℤ → Fin m → ℝ) (k : ℤ) (x_k : Fin n → ℝ) (β : ℕ) : Fin m → ℝ :=
  (ψ (k - (β + 1 : ℤ)) (iterBackwardState ψ ζ k x_k β, ζ (k - (β + 1 : ℤ)))).2

theorem iterBackwardControl_def (ζ : ℤ → Fin m → ℝ) (k : ℤ) (x_k : Fin n → ℝ) (β : ℕ) :
    iterBackwardControl ψ ζ k x_k β =
      (ψ (k - (β + 1 : ℤ)) (iterBackwardState ψ ζ k x_k β, ζ (k - (β + 1 : ℤ)))).2 := rfl

/-- Any trajectory satisfying `(x (t - 1), u (t - 1)) = ψ (t - 1) (x t, ζ (t - 1))` agrees with
`iterBackwardState` and `iterBackwardControl` at all backward steps. -/
theorem iterBackwardState_eq_of_inverse
    {ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    {ζ : ℤ → Fin m → ℝ} {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    (hψ : ∀ t : ℤ, (x (t - 1), u (t - 1)) = ψ (t - 1) (x t, ζ (t - 1))) (k : ℤ) :
    ∀ β : ℕ, iterBackwardState ψ ζ k (x k) β = x (k - (β : ℤ)) ∧
      iterBackwardControl ψ ζ k (x k) β = u (k - (β + 1 : ℤ)) := by
  intro β
  induction β with
  | zero =>
    have h0 : iterBackwardState ψ ζ k (x k) 0 = x (k - (0 : ℕ)) := by simp
    refine ⟨h0, ?_⟩
    rw [iterBackwardControl_def, h0]
    simpa using (congrArg Prod.snd (hψ k)).symm
  | succ β ih =>
    have hs : iterBackwardState ψ ζ k (x k) (β + 1) = x (k - ((β + 1 : ℕ) : ℤ)) := by
      rw [iterBackwardState_succ, ih.1]
      have ht := congrArg Prod.fst (hψ (k - (β : ℤ)))
      rw [show (k - (β : ℤ)) - 1 = k - ((β + 1 : ℕ) : ℤ) by push_cast; ring] at ht
      simpa [show k - ((β : ℤ) + 1) = k - ((β + 1 : ℕ) : ℤ) by push_cast; ring] using ht.symm
    refine ⟨hs, ?_⟩
    rw [iterBackwardControl_def, hs]
    have ht := congrArg Prod.snd (hψ (k - ((β + 1 : ℕ) : ℤ)))
    rw [show (k - ((β + 1 : ℕ) : ℤ)) - 1 = k - (((β + 1 : ℕ) : ℤ) + 1) by ring] at ht
    simpa [show k - (((β + 1 : ℕ) : ℤ) + 1) = k - ((β + 1 : ℕ) + 1 : ℤ) by push_cast; ring] using
      ht.symm

end BackwardPropagation

section ShiftEvaluators

variable {n m : ℕ}

/-- Trajectory of the flat output `φ` evaluated along a system trajectory `(x, u)` with
extension `ζ k = g k (x k, u k)`. -/
def flatOutputTraj {q₁ q₂ : ℕ}
    (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ)
    (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)) (k : ℤ) : Fin m → ℝ :=
  φ k (trajJet (fun t ↦ g t (x t, u t)) x u q₁ q₂ k)

theorem flatOutputTraj_def {q₁ q₂ : ℕ}
    (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ)
    (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)) (k : ℤ) :
    flatOutputTraj g x u φ k =
      φ k (trajJet (fun t ↦ g t (x t, u t)) x u q₁ q₂ k) := rfl

/-- Evaluation of the state-parameterizing shifts `φ, δ(φ), ..., δ^{R - 1}(φ)` on a single
common shift-coordinate space `ShiftCoord n m q₁ (q₂ + Finset.univ.sup r)`. -/
def shiftFlatOutputState {q₁ q₂ : ℕ}
    (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (r : Fin m → ℕ)
    (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ))
    (k : ℤ) (p : ShiftCoord n m q₁ (q₂ + Finset.univ.sup r)) : FlatStateJet m r :=
  fun j a ↦ iterShiftOp f g a.1 φ k
    (truncateShift (Nat.sub_le q₁ a.1)
      (Nat.add_le_add_left (Nat.le_trans (Nat.le_of_lt a.2) (Finset.le_sup (Finset.mem_univ j)))
        q₂) p) j

theorem shiftFlatOutputState_def {q₁ q₂ : ℕ}
    (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (r : Fin m → ℕ) (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ))
    (k : ℤ) (p : ShiftCoord n m q₁ (q₂ + Finset.univ.sup r)) (j : Fin m) (a : Fin (r j)) :
    shiftFlatOutputState f g r φ k p j a =
      iterShiftOp f g a.1 φ k
        (truncateShift (Nat.sub_le q₁ a.1)
          (Nat.add_le_add_left
            (Nat.le_trans (Nat.le_of_lt a.2) (Finset.le_sup (Finset.mem_univ j))) q₂) p) j :=
  rfl

/-- Evaluation of the full parameterization shifts `φ, δ(φ), ..., δ^R(φ)` on
`ShiftCoord n m q₁ (q₂ + Finset.univ.sup r)`. -/
def shiftFlatOutputJet {q₁ q₂ : ℕ}
    (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (r : Fin m → ℕ)
    (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ))
    (k : ℤ) (p : ShiftCoord n m q₁ (q₂ + Finset.univ.sup r)) : FlatJet m r :=
  fun j a ↦ iterShiftOp f g a.1 φ k
    (truncateShift (Nat.sub_le q₁ a.1)
      (Nat.add_le_add_left
        (Nat.le_trans (Nat.le_of_lt_succ a.2) (Finset.le_sup (Finset.mem_univ j))) q₂) p) j

theorem shiftFlatOutputJet_def {q₁ q₂ : ℕ}
    (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (r : Fin m → ℕ) (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ))
    (k : ℤ) (p : ShiftCoord n m q₁ (q₂ + Finset.univ.sup r)) (j : Fin m) (a : Fin (r j + 1)) :
    shiftFlatOutputJet f g r φ k p j a =
      iterShiftOp f g a.1 φ k
        (truncateShift (Nat.sub_le q₁ a.1)
          (Nat.add_le_add_left
            (Nat.le_trans (Nat.le_of_lt_succ a.2) (Finset.le_sup (Finset.mem_univ j))) q₂) p) j :=
  rfl

@[simp, grind =]
theorem flatJetToStateJet_shiftFlatOutputJet {q₁ q₂ : ℕ}
    (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (r : Fin m → ℕ) (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ))
    (k : ℤ) (p : ShiftCoord n m q₁ (q₂ + Finset.univ.sup r)) :
    flatJetToStateJet (shiftFlatOutputJet f g r φ k p) = shiftFlatOutputState f g r φ k p := rfl

theorem shiftFlatOutputState_trajJet {q₁ q₂ : ℕ}
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    (hx : IsDiscreteTrajectory f x u) (r : Fin m → ℕ)
    (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)) (k : ℤ) :
    shiftFlatOutputState f g r φ k
        (trajJet (fun t ↦ g t (x t, u t)) x u q₁ (q₂ + Finset.univ.sup r) k) =
      flatStateJetTraj r (flatOutputTraj g x u φ) k := by
  ext j a
  rw [shiftFlatOutputState_def, truncateShift_trajJet,
    iterShiftOp_trajJet hx (fun _ ↦ rfl) a.1 φ k, flatStateJetTraj_apply, flatOutputTraj_def]

theorem shiftFlatOutputJet_trajJet {q₁ q₂ : ℕ}
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    (hx : IsDiscreteTrajectory f x u) (r : Fin m → ℕ)
    (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)) (k : ℤ) :
    shiftFlatOutputJet f g r φ k
        (trajJet (fun t ↦ g t (x t, u t)) x u q₁ (q₂ + Finset.univ.sup r) k) =
      flatJetTraj r (flatOutputTraj g x u φ) k := by
  ext j a
  rw [shiftFlatOutputJet_def, truncateShift_trajJet,
    iterShiftOp_trajJet hx (fun _ ↦ rfl) a.1 φ k, flatJetTraj_apply, flatOutputTraj_def]

/-- Smoothness of `shiftFlatOutputJet` at the trajectory jet `p_k`. -/
theorem contDiffAt_shiftFlatOutputJet {q₁ q₂ : ℕ}
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    (hx : IsDiscreteTrajectory f x u) (hfg : IsSystemExtensionAlong f g x u)
    (r : Fin m → ℕ) {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    (hφ : ∀ t : ℤ, ContDiffAt ℝ ⊤ (φ t) (trajJet (fun s ↦ g s (x s, u s)) x u q₁ q₂ t))
    (k : ℤ) :
    ContDiffAt ℝ ⊤ (shiftFlatOutputJet f g r φ k)
      (trajJet (fun t ↦ g t (x t, u t)) x u q₁ (q₂ + Finset.univ.sup r) k) := by
  let ζ : ℤ → Fin m → ℝ := fun t ↦ g t (x t, u t)
  let p₀ := trajJet ζ x u q₁ (q₂ + Finset.univ.sup r) k
  refine contDiffAt_pi.2 fun j ↦ contDiffAt_pi.2 fun a ↦ ?_
  let h₁ : q₁ - a.1 ≤ q₁ := Nat.sub_le q₁ a.1
  let h₂ : q₂ + a.1 ≤ q₂ + Finset.univ.sup r :=
    Nat.add_le_add_left (Nat.le_trans (Nat.le_of_lt_succ a.2) (Finset.le_sup (Finset.mem_univ j)))
      q₂
  let q₀ := truncateShift (n := n) (m := m) h₁ h₂ p₀
  have hq₀ : q₀ = trajJet ζ x u (q₁ - a.1) (q₂ + a.1) k := truncateShift_trajJet h₁ h₂ ζ x u k
  have hshift : ContDiffAt ℝ ⊤ (iterForwardShiftCoord f g k q₁ q₂ a.1) q₀ := by
    refine contDiffAt_iterForwardShiftCoord a.1 (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [hq₀, iterForwardState_trajJet hx (q₁ - a.1) (q₂ + a.1) k s (by omega), trajJet_snd_snd]
      exact (hfg (k + s)).1
    · rw [hq₀, iterForwardState_trajJet hx (q₁ - a.1) (q₂ + a.1) k s (by omega), trajJet_snd_snd]
      exact (hfg (k + s)).2.1
  have hφ' : ContDiffAt ℝ ⊤ (φ (k + a.1))
      (iterForwardShiftCoord f g k q₁ q₂ a.1 q₀) := by
    rw [hq₀, iterForwardShiftCoord_trajJet hx (fun _ ↦ rfl) q₁ q₂ a.1 k]
    exact hφ (k + a.1)
  have hproj : ContDiffAt ℝ ⊤ (fun v : Fin m → ℝ ↦ v j)
      (φ (k + a.1) (iterForwardShiftCoord f g k q₁ q₂ a.1 q₀)) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).contDiff.contDiffAt
  have htrunc : ContDiffAt ℝ ⊤ (truncateShift (n := n) (m := m) h₁ h₂) p₀ :=
    (truncateShift (n := n) (m := m) h₁ h₂).contDiff.contDiffAt
  have hcomp : ContDiffAt ℝ ⊤
      (fun p ↦ φ (k + a.1) (iterForwardShiftCoord f g k q₁ q₂ a.1 (truncateShift h₁ h₂ p)) j)
      p₀ :=
    (hproj.fun_comp q₀ (hφ'.fun_comp q₀ hshift)).fun_comp p₀ htrunc
  simpa [shiftFlatOutputJet_def, iterShiftOp_def] using hcomp

/-- Smoothness of `shiftFlatOutputState` at the trajectory jet `p_k`. -/
theorem contDiffAt_shiftFlatOutputState {q₁ q₂ : ℕ}
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    (hx : IsDiscreteTrajectory f x u) (hfg : IsSystemExtensionAlong f g x u)
    (r : Fin m → ℕ) {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    (hφ : ∀ t : ℤ, ContDiffAt ℝ ⊤ (φ t) (trajJet (fun s ↦ g s (x s, u s)) x u q₁ q₂ t))
    (k : ℤ) :
    ContDiffAt ℝ ⊤ (shiftFlatOutputState f g r φ k)
      (trajJet (fun t ↦ g t (x t, u t)) x u q₁ (q₂ + Finset.univ.sup r) k) := by
  have hfull := contDiffAt_shiftFlatOutputJet hx hfg r hφ k
  exact flatJetToStateJet.contDiff.contDiffAt.comp _ hfull

/-- Finite two-sided flat-output window `(y_{[-q₁]}, ..., y_{[l₂]})`. -/
abbrev FlatWindow (m q₁ l₂ : ℕ) : Type := Fin (q₁ + l₂ + 1) → Fin m → ℝ

/-- Evaluation of a flat-output trajectory `y : ℤ → Fin m → ℝ` on the finite window
`[k - q₁, k + l₂]`. -/
def flatWindowTraj (q₁ l₂ : ℕ) (y : ℤ → Fin m → ℝ) (k : ℤ) : FlatWindow m q₁ l₂ :=
  fun s j ↦ y (k - (q₁ : ℤ) + (s.1 : ℤ)) j

@[simp, grind =]
theorem flatWindowTraj_apply (q₁ l₂ : ℕ) (y : ℤ → Fin m → ℝ) (k : ℤ)
    (s : Fin (q₁ + l₂ + 1)) (j : Fin m) :
    flatWindowTraj q₁ l₂ y k s j = y (k - (q₁ : ℤ) + (s.1 : ℤ)) j := rfl

/-- Center coordinate projection extracting `y(k)` from `FlatWindow m q₁ l₂`. -/
def flatWindowCenter (q₁ l₂ : ℕ) : FlatWindow m q₁ l₂ →L[ℝ] (Fin m → ℝ) where
  toFun w := w ⟨q₁, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_apply _

@[simp, grind =]
theorem flatWindowCenter_apply (q₁ l₂ : ℕ) (w : FlatWindow m q₁ l₂) :
    flatWindowCenter (m := m) q₁ l₂ w = w ⟨q₁, by omega⟩ := rfl

theorem flatWindowCenter_flatWindowTraj (q₁ l₂ : ℕ) (y : ℤ → Fin m → ℝ) (k : ℤ) :
    flatWindowCenter (m := m) q₁ l₂ (flatWindowTraj q₁ l₂ y k) = y k := by
  ext j
  simp

/-- Continuous linear extraction of a `FlatStateJet m r` starting at offset `d` inside
`FlatWindow m q₁ l₂`. -/
def flatWindowToStateJet (q₁ l₂ : ℕ) (r : Fin m → ℕ) (d : ℕ)
    (hd : d + Finset.univ.sup r ≤ q₁ + l₂) : FlatWindow m q₁ l₂ →L[ℝ] FlatStateJet m r where
  toFun w j a :=
    w ⟨d + a.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left a.2 d)
      (Nat.le_trans (Nat.add_le_add_left (Finset.le_sup (Finset.mem_univ j)) d) hd))⟩ j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun j ↦ continuous_pi fun _ ↦
    (continuous_apply j).comp (continuous_apply _)

@[simp, grind =]
theorem flatWindowToStateJet_apply (q₁ l₂ : ℕ) (r : Fin m → ℕ) (d : ℕ)
    (hd : d + Finset.univ.sup r ≤ q₁ + l₂) (w : FlatWindow m q₁ l₂)
    (j : Fin m) (a : Fin (r j)) :
    flatWindowToStateJet q₁ l₂ r d hd w j a =
      w ⟨d + a.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left a.2 d)
        (Nat.le_trans (Nat.add_le_add_left (Finset.le_sup (Finset.mem_univ j)) d) hd))⟩ j :=
  rfl

@[simp]
theorem flatWindowToStateJet_flatWindowTraj (q₁ l₂ : ℕ) (r : Fin m → ℕ) (d : ℕ)
    (hd : d + Finset.univ.sup r ≤ q₁ + l₂) (y : ℤ → Fin m → ℝ) (k : ℤ) :
    flatWindowToStateJet q₁ l₂ r d hd (flatWindowTraj q₁ l₂ y k) =
      flatStateJetTraj r y (k - (q₁ : ℤ) + (d : ℤ)) := by
  ext j a
  simp only [flatWindowToStateJet_apply, flatWindowTraj_apply, flatStateJetTraj_apply]
  congr 1; push_cast; ring

/-- Continuous linear extraction of a `FlatJet m r` starting at offset `d` inside
`FlatWindow m q₁ l₂`. -/
def flatWindowToJet (q₁ l₂ : ℕ) (r : Fin m → ℕ) (d : ℕ)
    (hd : d + Finset.univ.sup r ≤ q₁ + l₂) : FlatWindow m q₁ l₂ →L[ℝ] FlatJet m r where
  toFun w j a :=
    w ⟨d + a.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt_succ a.2) d)
      (Nat.le_trans (Nat.add_le_add_left (Finset.le_sup (Finset.mem_univ j)) d) hd))⟩ j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun j ↦ continuous_pi fun _ ↦
    (continuous_apply j).comp (continuous_apply _)

@[simp, grind =]
theorem flatWindowToJet_apply (q₁ l₂ : ℕ) (r : Fin m → ℕ) (d : ℕ)
    (hd : d + Finset.univ.sup r ≤ q₁ + l₂) (w : FlatWindow m q₁ l₂)
    (j : Fin m) (a : Fin (r j + 1)) :
    flatWindowToJet q₁ l₂ r d hd w j a =
      w ⟨d + a.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt_succ a.2) d)
        (Nat.le_trans (Nat.add_le_add_left (Finset.le_sup (Finset.mem_univ j)) d) hd))⟩ j :=
  rfl

@[simp]
theorem flatWindowToJet_flatWindowTraj (q₁ l₂ : ℕ) (r : Fin m → ℕ) (d : ℕ)
    (hd : d + Finset.univ.sup r ≤ q₁ + l₂) (y : ℤ → Fin m → ℝ) (k : ℤ) :
    flatWindowToJet q₁ l₂ r d hd (flatWindowTraj q₁ l₂ y k) =
      flatJetTraj r y (k - (q₁ : ℤ) + (d : ℤ)) := by
  ext j a
  simp only [flatWindowToJet_apply, flatWindowTraj_apply, flatJetTraj_apply]
  congr 1; push_cast; ring

/-- Map substituting a flat-output parameterization `(F_x, F_u)` and system extension `g` into
the shift coordinates `ShiftCoord n m q₁ q₂` at time `k`. -/
def paramShiftCoord {q₁ q₂ : ℕ}
    (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (r : Fin m → ℕ)
    (F_x : ℤ → FlatStateJet m r → (Fin n → ℝ))
    (F_u : ℤ → FlatJet m r → (Fin m → ℝ))
    (k : ℤ) (w : FlatWindow m q₁ (q₂ + Finset.univ.sup r)) : ShiftCoord n m q₁ q₂ :=
  (fun b ↦ g (k - (b.1 + 1 : ℤ))
      (F_x (k - (b.1 + 1 : ℤ))
          (flatWindowToStateJet q₁ (q₂ + Finset.univ.sup r) r (q₁ - (b.1 + 1)) (by omega) w),
        F_u (k - (b.1 + 1 : ℤ))
          (flatWindowToJet q₁ (q₂ + Finset.univ.sup r) r (q₁ - (b.1 + 1)) (by omega) w)),
    F_x k (flatWindowToStateJet q₁ (q₂ + Finset.univ.sup r) r q₁ (by omega) w),
    fun c ↦ F_u (k + (c.1 : ℤ))
      (flatWindowToJet q₁ (q₂ + Finset.univ.sup r) r (q₁ + c.1) (by omega) w))

theorem paramShiftCoord_def {q₁ q₂ : ℕ}
    (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (r : Fin m → ℕ) (F_x : ℤ → FlatStateJet m r → (Fin n → ℝ))
    (F_u : ℤ → FlatJet m r → (Fin m → ℝ))
    (k : ℤ) (w : FlatWindow m q₁ (q₂ + Finset.univ.sup r)) :
    paramShiftCoord g r F_x F_u k w =
      (fun b ↦ g (k - (b.1 + 1 : ℤ))
          (F_x (k - (b.1 + 1 : ℤ))
              (flatWindowToStateJet q₁ (q₂ + Finset.univ.sup r) r (q₁ - (b.1 + 1)) (by omega) w),
            F_u (k - (b.1 + 1 : ℤ))
              (flatWindowToJet q₁ (q₂ + Finset.univ.sup r) r (q₁ - (b.1 + 1)) (by omega) w)),
        F_x k (flatWindowToStateJet q₁ (q₂ + Finset.univ.sup r) r q₁ (by omega) w),
        fun c ↦ F_u (k + (c.1 : ℤ))
          (flatWindowToJet q₁ (q₂ + Finset.univ.sup r) r (q₁ + c.1) (by omega) w)) := rfl

/-- Along a trajectory `(x, u)` parameterized by `y`, `paramShiftCoord` evaluates to `trajJet`. -/
theorem paramShiftCoord_flatWindowTraj {q₁ q₂ : ℕ}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {r : Fin m → ℕ} {F_x : ℤ → FlatStateJet m r → (Fin n → ℝ)}
    {F_u : ℤ → FlatJet m r → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ} {y : ℤ → Fin m → ℝ}
    (hx : ∀ t : ℤ, F_x t (flatStateJetTraj r y t) = x t)
    (hu : ∀ t : ℤ, F_u t (flatJetTraj r y t) = u t) (k : ℤ) :
    paramShiftCoord g r F_x F_u k (flatWindowTraj q₁ (q₂ + Finset.univ.sup r) y k) =
      trajJet (fun t ↦ g t (x t, u t)) x u q₁ q₂ k := by
  refine Prod.ext (funext fun b ↦ ?_) (Prod.ext ?_ (funext fun c ↦ ?_))
  · have htb : k - (q₁ : ℤ) + ((q₁ - (b.1 + 1) : ℕ) : ℤ) = k - (b.1 + 1 : ℤ) := by
      have := b.2; omega
    simp only [paramShiftCoord_def, flatWindowToStateJet_flatWindowTraj,
      flatWindowToJet_flatWindowTraj, htb, hx, hu, trajJet_fst]
  · simp only [paramShiftCoord_def, flatWindowToStateJet_flatWindowTraj,
      show k - (q₁ : ℤ) + (q₁ : ℤ) = k by ring, hx, trajJet_snd_fst]
  · simp only [paramShiftCoord_def, flatWindowToJet_flatWindowTraj,
      show k - (q₁ : ℤ) + ((q₁ + c.1 : ℕ) : ℤ) = k + (c.1 : ℤ) by push_cast; ring, hu,
      trajJet_snd_snd]

/-- Smoothness of `paramShiftCoord` at `flatWindowTraj q₁ (q₂ + Finset.univ.sup r) y k`. -/
theorem contDiffAt_paramShiftCoord {q₁ q₂ : ℕ}
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    (hfg : IsSystemExtensionAlong f g x u)
    {r : Fin m → ℕ} {F_x : ℤ → FlatStateJet m r → (Fin n → ℝ)}
    {F_u : ℤ → FlatJet m r → (Fin m → ℝ)} {y : ℤ → Fin m → ℝ}
    (hx : ∀ t : ℤ, F_x t (flatStateJetTraj r y t) = x t)
    (hu : ∀ t : ℤ, F_u t (flatJetTraj r y t) = u t)
    (hFx : ∀ t : ℤ, ContDiffAt ℝ ⊤ (F_x t) (flatStateJetTraj r y t))
    (hFu : ∀ t : ℤ, ContDiffAt ℝ ⊤ (F_u t) (flatJetTraj r y t)) (k : ℤ) :
    ContDiffAt ℝ ⊤ (paramShiftCoord g r F_x F_u k)
      (flatWindowTraj q₁ (q₂ + Finset.univ.sup r) y k) := by
  let w₀ := flatWindowTraj q₁ (q₂ + Finset.univ.sup r) y k
  refine ContDiffAt.prodMk (contDiffAt_pi.2 fun b ↦ ?_)
    (ContDiffAt.prodMk ?_ (contDiffAt_pi.2 fun c ↦ ?_))
  · let LX := flatWindowToStateJet (m := m) q₁ (q₂ + Finset.univ.sup r) r (q₁ - (b.1 + 1))
      (by omega)
    let LU := flatWindowToJet (m := m) q₁ (q₂ + Finset.univ.sup r) r (q₁ - (b.1 + 1)) (by omega)
    have hXpt : LX w₀ = flatStateJetTraj r y (k - (b.1 + 1 : ℤ)) := by
      simp only [w₀, LX, flatWindowToStateJet_flatWindowTraj]
      congr 1; have := b.2; omega
    have hX : ContDiffAt ℝ ⊤ (fun w ↦ F_x (k - (b.1 + 1 : ℤ)) (LX w)) w₀ :=
      (hXpt.symm ▸ hFx (k - (b.1 + 1 : ℤ))).comp w₀ LX.contDiff.contDiffAt
    have hUpt : LU w₀ = flatJetTraj r y (k - (b.1 + 1 : ℤ)) := by
      simp only [w₀, LU, flatWindowToJet_flatWindowTraj]
      congr 1; have := b.2; omega
    have hU : ContDiffAt ℝ ⊤ (fun w ↦ F_u (k - (b.1 + 1 : ℤ)) (LU w)) w₀ :=
      (hUpt.symm ▸ hFu (k - (b.1 + 1 : ℤ))).comp w₀ LU.contDiff.contDiffAt
    have hpair : (F_x (k - (b.1 + 1 : ℤ)) (LX w₀), F_u (k - (b.1 + 1 : ℤ)) (LU w₀)) =
        (x (k - (b.1 + 1 : ℤ)), u (k - (b.1 + 1 : ℤ))) := by
      simp [hXpt, hUpt, hx, hu]
    exact (hpair.symm ▸ (hfg (k - (b.1 + 1 : ℤ))).2.1).comp w₀ (hX.prodMk hU)
  · let LX := flatWindowToStateJet (m := m) q₁ (q₂ + Finset.univ.sup r) r q₁ (by omega)
    have hXpt : LX w₀ = flatStateJetTraj r y k := by simp [w₀, LX]
    exact (hXpt.symm ▸ hFx k).comp w₀ LX.contDiff.contDiffAt
  · let LU := flatWindowToJet (m := m) q₁ (q₂ + Finset.univ.sup r) r (q₁ + c.1) (by omega)
    have hUpt : LU w₀ = flatJetTraj r y (k + (c.1 : ℤ)) := by
      simp only [w₀, LU, flatWindowToJet_flatWindowTraj]
      congr 1; push_cast; ring
    exact (hUpt.symm ▸ hFu (k + (c.1 : ℤ))).comp w₀ LU.contDiff.contDiffAt

end ShiftEvaluators

/-! ### 3. Nonlinear local flatness, equilibrium specialization, and two-sided reduction -/

section NonlinearFlatnessDefs

variable {n m : ℕ}

/-- Equilibrium condition `f(k, x₀, u₀) = x₀` for all `k : ℤ`. -/
def IsEquilibrium (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) : Prop :=
  ∀ k : ℤ, f k (x₀, u₀) = x₀

theorem isEquilibrium_def (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) :
    IsEquilibrium f x₀ u₀ ↔ ∀ k : ℤ, f k (x₀, u₀) = x₀ := Iff.rfl

@[simp, grind =]
theorem isEquilibrium_iff_isDiscreteTrajectory
    (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) :
    IsEquilibrium f x₀ u₀ ↔ IsDiscreteTrajectory f (fun _ ↦ x₀) (fun _ ↦ u₀) := by
  simp [IsEquilibrium, isDiscreteTrajectory_iff, eq_comm]

/-- Certificate that `(g, φ, F_x, F_u)` witnesses local discrete-time flatness of `f` along the
reference trajectory `(x, u)` with shift orders `(q₁, q₂)` and multi-index `r`. -/
structure IsLocallyFlatOutputAlong
    (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ)
    (q₁ q₂ : ℕ) (r : Fin m → ℕ)
    (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ))
    (F_x : ℤ → FlatStateJet m r → (Fin n → ℝ))
    (F_u : ℤ → FlatJet m r → (Fin m → ℝ)) : Prop where
  /-- `(x, u)` is a trajectory of `f`. -/
  is_trajectory : IsDiscreteTrajectory f x u
  /-- `g` forms a smooth regular system extension of `f` along `(x, u)`. -/
  is_extension : IsSystemExtensionAlong f g x u
  /-- `φ k` is smooth at the reference trajectory jet for every `k`. -/
  phi_smooth : ∀ k : ℤ, ContDiffAt ℝ ⊤ (φ k) (trajJet (fun t ↦ g t (x t, u t)) x u q₁ q₂ k)
  /-- `F_x k` is smooth at the induced flat-output state jet for every `k`. -/
  fx_smooth : ∀ k : ℤ, ContDiffAt ℝ ⊤ (F_x k) (flatStateJetTraj r (flatOutputTraj g x u φ) k)
  /-- `F_u k` is smooth at the induced flat-output jet for every `k`. -/
  fu_smooth : ∀ k : ℤ, ContDiffAt ℝ ⊤ (F_u k) (flatJetTraj r (flatOutputTraj g x u φ) k)
  /-- Local state recovery `x = F_x(k, φ, ..., δ^{R - 1}(φ))` around the trajectory. -/
  identity_state : ∀ k : ℤ,
    ∀ᶠ p in 𝓝 (trajJet (fun t ↦ g t (x t, u t)) x u q₁ (q₂ + Finset.univ.sup r) k),
      F_x k (shiftFlatOutputState f g r φ k p) = p.2.1
  /-- Local input recovery `u = F_u(k, φ, ..., δ^R(φ))` around the trajectory. -/
  identity_input : ∀ k : ℤ,
    ∀ᶠ p in 𝓝 (trajJet (fun t ↦ g t (x t, u t)) x u q₁ (q₂ + Finset.univ.sup r) k),
      F_u k (shiftFlatOutputJet f g r φ k p) = p.2.2 0
  /-- Local difference-equation identity
  `F_x(k + 1, y_{[1..R]}) = f(k, F_x(k, ...), F_u(k, ...))`. -/
  param_identity : ∀ k : ℤ,
    ∀ᶠ y in 𝓝 (flatJetTraj r (flatOutputTraj g x u φ) k),
      F_x (k + 1) (shiftFlatStateJet y) = f k (F_x k (flatJetToStateJet y), F_u k y)
  /-- Local flat-output recovery `φ(k, paramShiftCoord(w)) = w_0` around the flat-output
  trajectory. -/
  inverse_identity : ∀ k : ℤ,
    ∀ᶠ w in 𝓝 (flatWindowTraj q₁ (q₂ + Finset.univ.sup r) (flatOutputTraj g x u φ) k),
      φ k (paramShiftCoord g r F_x F_u k w) = flatWindowCenter q₁ (q₂ + Finset.univ.sup r) w

/-- Along the reference trajectory `(x, u)`, `F_x` evaluates the flat-output state jet to
`x k`. -/
theorem IsLocallyFlatOutputAlong.paramState_trajJet
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {q₁ q₂ : ℕ} {r : Fin m → ℕ}
    {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatStateJet m r → (Fin n → ℝ)}
    {F_u : ℤ → FlatJet m r → (Fin m → ℝ)}
    (h : IsLocallyFlatOutputAlong f g x u q₁ q₂ r φ F_x F_u) (k : ℤ) :
    F_x k (flatStateJetTraj r (flatOutputTraj g x u φ) k) = x k := by
  have hpt := (h.identity_state k).self_of_nhds
  simpa [shiftFlatOutputState_trajJet h.is_trajectory] using hpt

/-- Along the reference trajectory `(x, u)`, `F_u` evaluates the flat-output jet to `u k`. -/
theorem IsLocallyFlatOutputAlong.paramInput_trajJet
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {q₁ q₂ : ℕ} {r : Fin m → ℕ}
    {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatStateJet m r → (Fin n → ℝ)}
    {F_u : ℤ → FlatJet m r → (Fin m → ℝ)}
    (h : IsLocallyFlatOutputAlong f g x u q₁ q₂ r φ F_x F_u) (k : ℤ) :
    F_u k (flatJetTraj r (flatOutputTraj g x u φ) k) = u k := by
  have hpt := (h.identity_input k).self_of_nhds
  simpa [shiftFlatOutputJet_trajJet h.is_trajectory] using hpt

/-- Local flatness of the nonlinear discrete-time system `f` along a trajectory `(x, u)`. -/
def IsLocallyFlatAlong (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) : Prop :=
  ∃ (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (q₁ q₂ : ℕ) (r : Fin m → ℕ)
    (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ))
    (F_x : ℤ → FlatStateJet m r → (Fin n → ℝ))
    (F_u : ℤ → FlatJet m r → (Fin m → ℝ)),
    IsLocallyFlatOutputAlong f g x u q₁ q₂ r φ F_x F_u

theorem isLocallyFlatAlong_def (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) :
    IsLocallyFlatAlong f x u ↔
      ∃ (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
        (q₁ q₂ : ℕ) (r : Fin m → ℕ)
        (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ))
        (F_x : ℤ → FlatStateJet m r → (Fin n → ℝ))
        (F_u : ℤ → FlatJet m r → (Fin m → ℝ)),
        IsLocallyFlatOutputAlong f g x u q₁ q₂ r φ F_x F_u := Iff.rfl

/-- Local flatness of `f` around an equilibrium `(x₀, u₀)`. -/
def IsLocallyFlatAroundEquilibrium (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) : Prop :=
  IsEquilibrium f x₀ u₀ ∧ IsLocallyFlatAlong f (fun _ ↦ x₀) (fun _ ↦ u₀)

theorem isLocallyFlatAroundEquilibrium_def
    (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) :
    IsLocallyFlatAroundEquilibrium f x₀ u₀ ↔
      IsEquilibrium f x₀ u₀ ∧ IsLocallyFlatAlong f (fun _ ↦ x₀) (fun _ ↦ u₀) := Iff.rfl

/-- Every local flat-output certificate along `(x, u)` implies submersivity along `(x, u)`. -/
theorem IsLocallyFlatOutputAlong.isSubmersiveAlong
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {q₁ q₂ : ℕ} {r : Fin m → ℕ}
    {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatStateJet m r → (Fin n → ℝ)}
    {F_u : ℤ → FlatJet m r → (Fin m → ℝ)}
    (h : IsLocallyFlatOutputAlong f g x u q₁ q₂ r φ F_x F_u) :
    IsSubmersiveAlong f x u :=
  h.is_extension.isSubmersiveAlong

/-- Local flatness along `(x, u)` implies submersivity along `(x, u)`. -/
theorem IsLocallyFlatAlong.isSubmersiveAlong
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    (h : IsLocallyFlatAlong f x u) : IsSubmersiveAlong f x u := by
  obtain ⟨_, _, _, _, _, _, _, hflat⟩ := h
  exact hflat.isSubmersiveAlong

/-- Local trajectory-level recovery: for every `k : ℤ`, any system trajectory `(x', u')` whose
jet at `k` lies in a suitable neighborhood of the reference trajectory jet is recovered at time `k`
from its flat-output trajectory `flatOutputTraj g x' u' φ` via `(F_x k, F_u k)`. -/
theorem IsLocallyFlatOutputAlong.trajectory_param_eventually
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {q₁ q₂ : ℕ} {r : Fin m → ℕ}
    {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatStateJet m r → (Fin n → ℝ)}
    {F_u : ℤ → FlatJet m r → (Fin m → ℝ)}
    (h : IsLocallyFlatOutputAlong f g x u q₁ q₂ r φ F_x F_u) (k : ℤ) :
    ∀ᶠ p in 𝓝 (trajJet (fun t ↦ g t (x t, u t)) x u q₁ (q₂ + Finset.univ.sup r) k),
      ∀ (x' : ℤ → Fin n → ℝ) (u' : ℤ → Fin m → ℝ),
        IsDiscreteTrajectory f x' u' →
        trajJet (fun t ↦ g t (x' t, u' t)) x' u' q₁ (q₂ + Finset.univ.sup r) k = p →
        x' k = F_x k (flatStateJetTraj r (flatOutputTraj g x' u' φ) k) ∧
          u' k = F_u k (flatJetTraj r (flatOutputTraj g x' u' φ) k) := by
  filter_upwards [h.identity_state k, h.identity_input k] with p hst hin x' u' hx' hp
  subst hp
  rw [shiftFlatOutputState_trajJet hx'] at hst
  rw [shiftFlatOutputJet_trajJet hx'] at hin
  exact ⟨by simpa using hst.symm, by simpa using hin.symm⟩

/-- Local trajectory-level realization: for every `k : ℤ`, any flat-output sequence `y'` whose
window at `k` lies sufficiently close to the reference flat-output window generates state/input
sequences `x' t = F_x t (flatStateJetTraj r y' t)` and `u' t = F_u t (flatJetTraj r y' t)` that
satisfy the difference equation at `k` and evaluate back to `y' k` under `flatOutputTraj`. -/
theorem IsLocallyFlatOutputAlong.param_trajectory_eventually
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {q₁ q₂ : ℕ} {r : Fin m → ℕ}
    {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatStateJet m r → (Fin n → ℝ)}
    {F_u : ℤ → FlatJet m r → (Fin m → ℝ)}
    (h : IsLocallyFlatOutputAlong f g x u q₁ q₂ r φ F_x F_u) (k : ℤ) :
    ∀ᶠ w in 𝓝 (flatWindowTraj q₁ (q₂ + Finset.univ.sup r) (flatOutputTraj g x u φ) k),
      ∀ y' : ℤ → Fin m → ℝ,
        flatWindowTraj q₁ (q₂ + Finset.univ.sup r) y' k = w →
        let x' : ℤ → Fin n → ℝ := fun t ↦ F_x t (flatStateJetTraj r y' t)
        let u' : ℤ → Fin m → ℝ := fun t ↦ F_u t (flatJetTraj r y' t)
        x' (k + 1) = f k (x' k, u' k) ∧ flatOutputTraj g x' u' φ k = y' k := by
  let y₀ := flatOutputTraj g x u φ
  let rMax := Finset.univ.sup r
  let L := flatWindowToJet (m := m) q₁ (q₂ + rMax) r q₁ (by omega)
  have hL_pt : L (flatWindowTraj q₁ (q₂ + rMax) y₀ k) = flatJetTraj r y₀ k := by
    simp [L]
  have hpar_w := L.continuous.continuousAt.eventually (by rw [hL_pt]; exact h.param_identity k)
  filter_upwards [hpar_w, h.inverse_identity k] with w hpw hinvw y' hy'
  subst hy'
  refine ⟨?_, ?_⟩
  · have hpw' : F_x (k + 1)
        (shiftFlatStateJet (L (flatWindowTraj q₁ (q₂ + Finset.univ.sup r) y' k))) =
        f k (F_x k (flatJetToStateJet (L (flatWindowTraj q₁ (q₂ + Finset.univ.sup r) y' k))),
          F_u k (L (flatWindowTraj q₁ (q₂ + Finset.univ.sup r) y' k))) := hpw
    have hjet : L (flatWindowTraj q₁ (q₂ + Finset.univ.sup r) y' k) = flatJetTraj r y' k := by
      simp [L, rMax]
    rw [hjet] at hpw'
    simpa using hpw'
  · rw [flatOutputTraj_def, ← paramShiftCoord_flatWindowTraj (fun _ ↦ rfl) (fun _ ↦ rfl) k,
      hinvw, flatWindowCenter_flatWindowTraj]

end NonlinearFlatnessDefs

/-! ### 4. Local uniqueness, full-rank Jacobian properties, and local reachability -/

section UniquenessAndRank

variable {n m : ℕ}

private theorem trajJet_succ_eq_forwardShiftCoord_at
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {ζ : ℤ → Fin m → ℝ} {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {k : ℤ} (hx : x (k + 1) = f k (x k, u k)) (hζ : ζ k = g k (x k, u k))
    (l₁ l₂ : ℕ) :
    trajJet ζ x u l₁ l₂ (k + 1) =
      forwardShiftCoord f g k l₁ l₂ (trajJet ζ x u (l₁ - 1) (l₂ + 1) k) := by
  refine Prod.ext (funext fun b ↦ ?_) (Prod.ext ?_ (funext fun a ↦ ?_))
  · by_cases hb : b.1 = 0
    · simp [trajJet_def, forwardShiftCoord_fst_apply, hb, hζ]
    · simp only [trajJet_fst, forwardShiftCoord_fst_apply, hb, ↓reduceDIte]; congr 1; omega
  · simp [trajJet_snd_fst, forwardShiftCoord_snd_fst, hx]
  · simp only [trajJet_snd_snd, forwardShiftCoord_snd_snd, Fin.val_succ]; congr 1; omega

private theorem iterForwardShiftCoord_trajJet_local
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {ζ : ℤ → Fin m → ℝ} {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    (k : ℤ) (l₁ l₂ α : ℕ)
    (hx : ∀ s < α, x (k + s + 1) = f (k + s) (x (k + s), u (k + s)))
    (hζ : ∀ s < α, ζ (k + s) = g (k + s) (x (k + s), u (k + s))) :
    iterForwardShiftCoord f g k l₁ l₂ α (trajJet ζ x u (l₁ - α) (l₂ + α) k) =
      trajJet ζ x u l₁ l₂ (k + α) := by
  induction α generalizing k with
  | zero => simp
  | succ α ih =>
    have h0x : x (k + 1) = f k (x k, u k) := by simpa using hx 0 (Nat.zero_lt_succ α)
    have h0ζ : ζ k = g k (x k, u k) := by simpa using hζ 0 (Nat.zero_lt_succ α)
    have hstep := trajJet_succ_eq_forwardShiftCoord_at h0x h0ζ (l₁ - α) (l₂ + α)
    rw [iterForwardShiftCoord_succ]
    change iterForwardShiftCoord f g (k + 1) l₁ l₂ α
      (forwardShiftCoord f g k (l₁ - α) (l₂ + α)
        (trajJet ζ x u ((l₁ - α) - 1) ((l₂ + α) + 1) k)) = trajJet ζ x u l₁ l₂ (k + ↑(α + 1))
    rw [← hstep, ih (k + 1)]
    · rw [show (k + 1) + (α : ℤ) = k + ↑(α + 1) by omega]
    · intro s hs
      have hs' := hx (s + 1) (Nat.succ_lt_succ hs)
      simpa [show (k + 1) + (s : ℤ) = k + ↑(s + 1) by omega, add_assoc] using hs'
    · intro s hs
      have hs' := hζ (s + 1) (Nat.succ_lt_succ hs)
      simpa [show (k + 1) + (s : ℤ) = k + ↑(s + 1) by omega] using hs'

/-- Local uniqueness of the full flat-output parameterization `(F_x, F_u)` around the reference
flat-output trajectory jet: any two parameterizations associated with the same flat output `φ`
agree on a neighborhood of `flatJetTraj r y₀ k`. -/
theorem IsLocallyFlatOutputAlong.param_unique_eventuallyEq
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {q₁ q₂ : ℕ} {r : Fin m → ℕ}
    {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x F_x' : ℤ → FlatStateJet m r → (Fin n → ℝ)}
    {F_u F_u' : ℤ → FlatJet m r → (Fin m → ℝ)}
    (h : IsLocallyFlatOutputAlong f g x u q₁ q₂ r φ F_x F_u)
    (h' : IsLocallyFlatOutputAlong f g x u q₁ q₂ r φ F_x' F_u') (k : ℤ) :
    ∀ᶠ y in 𝓝 (flatJetTraj r (flatOutputTraj g x u φ) k),
      F_x k (flatJetToStateJet y) = F_x' k (flatJetToStateJet y) ∧ F_u k y = F_u' k y := by
  let y₀ : ℤ → Fin m → ℝ := flatOutputTraj g x u φ
  let rMax : ℕ := Finset.univ.sup r
  let yExt (y : FlatJet m r) (t : ℤ) (j : Fin m) : ℝ :=
    if ht : k ≤ t ∧ t - k ≤ (r j : ℤ) then y j ⟨(t - k).toNat, by omega⟩ else y₀ t j
  have hyExt_base : yExt (flatJetTraj r y₀ k) = y₀ := by
    ext t j
    dsimp only [yExt]
    by_cases ht : k ≤ t ∧ t - k ≤ (r j : ℤ)
    · rw [dite_eq_left ht, flatJetTraj_apply]
      dsimp only
      exact congrArg (fun t' ↦ y₀ t' j) (by omega)
    · rw [dite_eq_right ht]
  have hyExt_cont : ∀ t : ℤ, Continuous (fun y : FlatJet m r ↦ yExt y t) := by
    intro t
    refine continuous_pi fun j ↦ ?_
    by_cases ht : k ≤ t ∧ t - k ≤ (r j : ℤ)
    · have hfun : (fun y : FlatJet m r ↦ yExt y t j) = fun y ↦ y j ⟨(t - k).toNat, by omega⟩ :=
        funext fun y ↦ dite_eq_left ht
      rw [hfun]
      exact (continuous_apply _).comp (continuous_apply j)
    · have hfun : (fun y : FlatJet m r ↦ yExt y t j) = fun _ ↦ y₀ t j :=
        funext fun y ↦ dite_eq_right ht
      rw [hfun]
      exact continuous_const
  let x' (y : FlatJet m r) (t : ℤ) : Fin n → ℝ := F_x t (flatStateJetTraj r (yExt y) t)
  let u' (y : FlatJet m r) (t : ℤ) : Fin m → ℝ := F_u t (flatJetTraj r (yExt y) t)
  let ζ' (y : FlatJet m r) (t : ℤ) : Fin m → ℝ := g t (x' y t, u' y t)
  let p (y : FlatJet m r) : ShiftCoord n m q₁ (q₂ + rMax) :=
    trajJet (ζ' y) (x' y) (u' y) q₁ (q₂ + rMax) k
  have hjet_cont : ∀ t : ℤ,
      Continuous (fun y : FlatJet m r ↦ flatJetTraj r (yExt y) t) := fun t ↦
    continuous_pi fun j ↦ continuous_pi fun a ↦
      (continuous_apply j).comp (hyExt_cont (t + (a.1 : ℤ)))
  have hsjet_cont : ∀ t : ℤ,
      Continuous (fun y : FlatJet m r ↦ flatStateJetTraj r (yExt y) t) := fun t ↦
    continuous_pi fun j ↦ continuous_pi fun a ↦
      (continuous_apply j).comp (hyExt_cont (t + (a.1 : ℤ)))
  have hwin_cont : ∀ t : ℤ,
      Continuous (fun y : FlatJet m r ↦ flatWindowTraj q₁ (q₂ + rMax) (yExt y) t) := fun t ↦
    continuous_pi fun s ↦ continuous_pi fun j ↦
      (continuous_apply j).comp (hyExt_cont (t - (q₁ : ℤ) + (s.1 : ℤ)))
  have hfx_pt : ∀ t : ℤ, x' (flatJetTraj r y₀ k) t = x t := fun t ↦ by
    simp only [x', hyExt_base]
    exact h.paramState_trajJet t
  have hfu_pt : ∀ t : ℤ, u' (flatJetTraj r y₀ k) t = u t := fun t ↦ by
    simp only [u', hyExt_base]
    exact h.paramInput_trajJet t
  have hfx_cont : ∀ t : ℤ, ContinuousAt (fun y : FlatJet m r ↦ x' y t) (flatJetTraj r y₀ k) := by
    intro t
    have h2 : ContinuousAt (fun y : FlatJet m r ↦ flatStateJetTraj r (yExt y) t)
        (flatJetTraj r y₀ k) := (hsjet_cont t).continuousAt
    exact (h.fx_smooth t).continuousAt.comp_of_eq h2 (by rw [hyExt_base])
  have hfu_cont : ∀ t : ℤ, ContinuousAt (fun y : FlatJet m r ↦ u' y t) (flatJetTraj r y₀ k) := by
    intro t
    have h2 : ContinuousAt (fun y : FlatJet m r ↦ flatJetTraj r (yExt y) t)
        (flatJetTraj r y₀ k) := (hjet_cont t).continuousAt
    exact (h.fu_smooth t).continuousAt.comp_of_eq h2 (by rw [hyExt_base])
  have hζ_cont : ∀ t : ℤ, ContinuousAt (fun y : FlatJet m r ↦ ζ' y t) (flatJetTraj r y₀ k) := by
    intro t
    have hpair : (x' (flatJetTraj r y₀ k) t, u' (flatJetTraj r y₀ k) t) = (x t, u t) :=
      Prod.ext (hfx_pt t) (hfu_pt t)
    exact (h.is_extension t).2.1.continuousAt.comp_of_eq ((hfx_cont t).prodMk (hfu_cont t)) hpair
  have hp_cont : ContinuousAt p (flatJetTraj r y₀ k) := by
    refine ContinuousAt.prodMk (continuousAt_pi.2 fun b ↦ hζ_cont _)
      (ContinuousAt.prodMk (hfx_cont k) (continuousAt_pi.2 fun a ↦ hfu_cont _))
  have hp_base : p (flatJetTraj r y₀ k) =
      trajJet (fun t ↦ g t (x t, u t)) x u q₁ (q₂ + rMax) k := by
    refine Prod.ext (funext fun b ↦ ?_) (Prod.ext ?_ (funext fun a ↦ ?_))
    · simp [p, ζ', hfx_pt, hfu_pt]
    · simp [p, hfx_pt]
    · simp [p, hfu_pt]
  have hp_state : ∀ᶠ y in 𝓝 (flatJetTraj r y₀ k),
      F_x' k (shiftFlatOutputState f g r φ k (p y)) = (p y).2.1 :=
    hp_cont.eventually (by simpa [hp_base] using h'.identity_state k)
  have hp_input : ∀ᶠ y in 𝓝 (flatJetTraj r y₀ k),
      F_u' k (shiftFlatOutputJet f g r φ k (p y)) = (p y).2.2 0 :=
    hp_cont.eventually (by simpa [hp_base] using h'.identity_input k)
  have hparam_ev : ∀ᶠ y in 𝓝 (flatJetTraj r y₀ k),
      ∀ s : ℕ, s < rMax →
        x' y (k + (s : ℤ) + 1) = f (k + (s : ℤ)) (x' y (k + (s : ℤ)), u' y (k + (s : ℤ))) := by
    have hfin : ∀ s ∈ Finset.range rMax, ∀ᶠ y in 𝓝 (flatJetTraj r y₀ k),
        x' y (k + (s : ℤ) + 1) = f (k + (s : ℤ)) (x' y (k + (s : ℤ)), u' y (k + (s : ℤ))) := by
      intro s _
      have hev := (hjet_cont (k + (s : ℤ))).continuousAt (x := flatJetTraj r y₀ k) |>.eventually
        (by simpa [hyExt_base] using h.param_identity (k + (s : ℤ)))
      filter_upwards [hev] with y hy
      simpa [x', u', add_assoc] using hy
    exact (Filter.eventually_all_finset (Finset.range rMax)).2 hfin |>.mono fun y hy s hs ↦
      hy s (Finset.mem_range.2 hs)
  have hinv_ev : ∀ᶠ y in 𝓝 (flatJetTraj r y₀ k),
      ∀ a : ℕ, a < rMax + 1 →
        φ (k + (a : ℤ)) (paramShiftCoord g r F_x F_u (k + (a : ℤ))
          (flatWindowTraj q₁ (q₂ + rMax) (yExt y) (k + (a : ℤ)))) =
        flatWindowCenter q₁ (q₂ + rMax)
          (flatWindowTraj q₁ (q₂ + rMax) (yExt y) (k + (a : ℤ))) := by
    have hfin : ∀ a ∈ Finset.range (rMax + 1), ∀ᶠ y in 𝓝 (flatJetTraj r y₀ k),
        φ (k + (a : ℤ)) (paramShiftCoord g r F_x F_u (k + (a : ℤ))
          (flatWindowTraj q₁ (q₂ + rMax) (yExt y) (k + (a : ℤ)))) =
        flatWindowCenter q₁ (q₂ + rMax)
          (flatWindowTraj q₁ (q₂ + rMax) (yExt y) (k + (a : ℤ))) := by
      intro a _
      exact (hwin_cont (k + (a : ℤ))).continuousAt (x := flatJetTraj r y₀ k) |>.eventually
        (by simpa [hyExt_base] using h.inverse_identity (k + (a : ℤ)))
    exact (Filter.eventually_all_finset (Finset.range (rMax + 1))).2 hfin |>.mono fun y hy a ha ↦
      hy a (Finset.mem_range.2 ha)
  filter_upwards [hp_state, hp_input, hparam_ev, hinv_ev] with y hst hin hpar hinv
  have hshift_eq : shiftFlatOutputJet f g r φ k (p y) = y := by
    ext j a
    have ha_max : a.1 < rMax + 1 :=
      lt_of_lt_of_le a.2 (Nat.add_le_add_right (Finset.le_sup (Finset.mem_univ j)) 1)
    have htr : truncateShift (Nat.sub_le q₁ a.1)
        (Nat.add_le_add_left (le_trans (Nat.le_of_lt_succ a.2)
          (Finset.le_sup (Finset.mem_univ j))) q₂) (p y) =
        trajJet (ζ' y) (x' y) (u' y) (q₁ - a.1) (q₂ + a.1) k :=
      truncateShift_trajJet _ _ (ζ' y) (x' y) (u' y) k
    have hiter : iterForwardShiftCoord f g k q₁ q₂ a.1
        (trajJet (ζ' y) (x' y) (u' y) (q₁ - a.1) (q₂ + a.1) k) =
        trajJet (ζ' y) (x' y) (u' y) q₁ q₂ (k + (a.1 : ℤ)) :=
      iterForwardShiftCoord_trajJet_local k q₁ q₂ a.1
        (fun s hs ↦ hpar s (lt_of_lt_of_le hs (le_trans (Nat.le_of_lt_succ a.2)
          (Finset.le_sup (Finset.mem_univ j)))))
        (fun _ _ ↦ rfl)
    have hps : paramShiftCoord g r F_x F_u (k + (a.1 : ℤ))
        (flatWindowTraj q₁ (q₂ + rMax) (yExt y) (k + (a.1 : ℤ))) =
        trajJet (ζ' y) (x' y) (u' y) q₁ q₂ (k + (a.1 : ℤ)) :=
      paramShiftCoord_flatWindowTraj (fun _ ↦ rfl) (fun _ ↦ rfl) (k + (a.1 : ℤ))
    have hinv_a := congr_fun (hinv a.1 ha_max) j
    have hyext_a : flatWindowCenter q₁ (q₂ + rMax)
        (flatWindowTraj q₁ (q₂ + rMax) (yExt y) (k + (a.1 : ℤ))) j = y j a := by
      rw [flatWindowCenter_flatWindowTraj]
      have hcond : k ≤ k + (a.1 : ℤ) ∧ (k + (a.1 : ℤ)) - k ≤ (r j : ℤ) := by
        have := a.2; omega
      dsimp only [yExt]
      rw [dite_eq_left hcond]
      exact congrArg (y j) (Fin.ext (by simp))
    rw [shiftFlatOutputJet_def, iterShiftOp_apply, htr, hiter, ← hps, hinv_a, hyext_a]
  have hstate_eq : shiftFlatOutputState f g r φ k (p y) = flatJetToStateJet y := by
    rw [← flatJetToStateJet_shiftFlatOutputJet, hshift_eq]
  have hxk : (p y).2.1 = F_x k (flatJetToStateJet y) := by
    simp only [p, trajJet_snd_fst, x']
    congr 1; ext j a
    have hcond : k ≤ k + (a.1 : ℤ) ∧ (k + (a.1 : ℤ)) - k ≤ (r j : ℤ) := by
      have := a.2; omega
    dsimp only [flatStateJetTraj_apply, yExt]
    rw [dite_eq_left hcond, flatJetToStateJet_apply]
    exact congrArg (y j) (Fin.ext (by simp))
  have huk : (p y).2.2 0 = F_u k y := by
    simp only [p, trajJet_snd_snd, Fin.val_zero, CharP.cast_eq_zero, add_zero, u']
    congr 1; ext j a
    have hcond : k ≤ k + (a.1 : ℤ) ∧ (k + (a.1 : ℤ)) - k ≤ (r j : ℤ) := by
      have := a.2; omega
    dsimp only [flatJetTraj_apply, yExt]
    rw [dite_eq_left hcond]
    exact congrArg (y j) (Fin.ext (by simp))
  have hx_eq : F_x k (flatJetToStateJet y) = F_x' k (flatJetToStateJet y) :=
    hxk.symm.trans (hst.symm.trans (congrArg (F_x' k) hstate_eq))
  have hu_eq : F_u k y = F_u' k y :=
    huk.symm.trans (hin.symm.trans (congrArg (F_u' k) hshift_eq))
  exact ⟨hx_eq, hu_eq⟩

/-- Local uniqueness of the state parameterization `F_x` around `flatStateJetTraj r y₀ k`. -/
theorem IsLocallyFlatOutputAlong.paramState_unique_eventuallyEq
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {q₁ q₂ : ℕ} {r : Fin m → ℕ}
    {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x F_x' : ℤ → FlatStateJet m r → (Fin n → ℝ)}
    {F_u F_u' : ℤ → FlatJet m r → (Fin m → ℝ)}
    (h : IsLocallyFlatOutputAlong f g x u q₁ q₂ r φ F_x F_u)
    (h' : IsLocallyFlatOutputAlong f g x u q₁ q₂ r φ F_x' F_u') (k : ℤ) :
    ∀ᶠ z in 𝓝 (flatStateJetTraj r (flatOutputTraj g x u φ) k), F_x k z = F_x' k z := by
  let y₀ := flatOutputTraj g x u φ
  let lift (z : FlatStateJet m r) : FlatJet m r := fun j a ↦
    if ha : a.1 < r j then z j ⟨a.1, ha⟩ else y₀ (k + (r j : ℤ)) j
  have hcont : Continuous lift := by
    refine continuous_pi fun j ↦ continuous_pi fun a ↦ ?_
    by_cases ha : a.1 < r j
    · simp only [lift, ha, ↓reduceDIte]
      exact (continuous_apply _).comp (continuous_apply j)
    · simp only [lift, ha, ↓reduceDIte]
      exact continuous_const
  have hbase : lift (flatStateJetTraj r y₀ k) = flatJetTraj r y₀ k := by
    ext j a
    by_cases ha : a.1 < r j
    · simp [lift, ha]
    · have haeq : a.1 = r j := by have := a.2; omega
      simp [lift, haeq]
  have hproj : ∀ z : FlatStateJet m r, flatJetToStateJet (lift z) = z := by
    intro z; ext j a
    simp [lift, a.2]
  have hev := hcont.continuousAt.eventually (by rw [hbase]; exact h.param_unique_eventuallyEq h' k)
  filter_upwards [hev] with z hz
  simpa [hproj z] using hz.1

/-- Linear equivalence flattening `FlatJet m r` to functions on `(j : Fin m) × Fin (r j + 1)`. -/
def flatJetSigmaEquiv (m : ℕ) (r : Fin m → ℕ) :
    (((j : Fin m) × Fin (r j + 1)) → ℝ) ≃ₗ[ℝ] FlatJet m r where
  toFun v j a := v ⟨j, a⟩
  invFun y p := y p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem flatJetSigmaEquiv_apply (m : ℕ) (r : Fin m → ℕ)
    (v : ((j : Fin m) × Fin (r j + 1)) → ℝ) (j : Fin m) (a : Fin (r j + 1)) :
    flatJetSigmaEquiv m r v j a = v ⟨j, a⟩ := rfl

@[simp, grind =]
theorem flatJetSigmaEquiv_symm_apply (m : ℕ) (r : Fin m → ℕ)
    (y : FlatJet m r) (p : (j : Fin m) × Fin (r j + 1)) :
    (flatJetSigmaEquiv m r).symm y p = y p.1 p.2 := rfl

/-- Linear equivalence flattening `FlatStateJet m r` to functions on `(j : Fin m) × Fin (r j)`. -/
def flatStateJetSigmaEquiv (m : ℕ) (r : Fin m → ℕ) :
    (((j : Fin m) × Fin (r j)) → ℝ) ≃ₗ[ℝ] FlatStateJet m r where
  toFun v j a := v ⟨j, a⟩
  invFun y p := y p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem flatStateJetSigmaEquiv_apply (m : ℕ) (r : Fin m → ℕ)
    (v : ((j : Fin m) × Fin (r j)) → ℝ) (j : Fin m) (a : Fin (r j)) :
    flatStateJetSigmaEquiv m r v j a = v ⟨j, a⟩ := rfl

@[simp, grind =]
theorem flatStateJetSigmaEquiv_symm_apply (m : ℕ) (r : Fin m → ℕ)
    (y : FlatStateJet m r) (p : (j : Fin m) × Fin (r j)) :
    (flatStateJetSigmaEquiv m r).symm y p = y p.1 p.2 := rfl

/-- Jacobian matrix of `(F_x, F_u)` with respect to the full flat-output jet `FlatJet m r`. -/
def jacobianFlatPairMatrix {r : Fin m → ℕ}
    (F_x : FlatStateJet m r → (Fin n → ℝ)) (F_u : FlatJet m r → (Fin m → ℝ))
    (y : FlatJet m r) : Matrix (Fin n ⊕ Fin m) ((j : Fin m) × Fin (r j + 1)) ℝ :=
  LinearMap.toMatrix'
    ((LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) ℝ ℝ).symm.toLinearMap.comp
      ((fderiv ℝ (fun z : FlatJet m r ↦ (F_x (flatJetToStateJet z), F_u z)) y).toLinearMap.comp
        (flatJetSigmaEquiv m r).toLinearMap))

theorem jacobianFlatPairMatrix_mulVec {r : Fin m → ℕ}
    (F_x : FlatStateJet m r → (Fin n → ℝ)) (F_u : FlatJet m r → (Fin m → ℝ))
    (y : FlatJet m r) (v : ((j : Fin m) × Fin (r j + 1)) → ℝ) :
    jacobianFlatPairMatrix F_x F_u y *ᵥ v =
      (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) ℝ ℝ).symm
        (fderiv ℝ (fun z : FlatJet m r ↦ (F_x (flatJetToStateJet z), F_u z)) y
          (flatJetSigmaEquiv m r v)) := by
  rw [jacobianFlatPairMatrix, LinearMap.toMatrix'_mulVec]; rfl

/-- Jacobian matrix of `F_x` with respect to the flat-output state jet `FlatStateJet m r`. -/
def jacobianFlatStateJetMatrix {r : Fin m → ℕ}
    (F_x : FlatStateJet m r → (Fin n → ℝ)) (z : FlatStateJet m r) :
    Matrix (Fin n) ((j : Fin m) × Fin (r j)) ℝ :=
  LinearMap.toMatrix'
    ((fderiv ℝ F_x z).toLinearMap.comp (flatStateJetSigmaEquiv m r).toLinearMap)

theorem jacobianFlatStateJetMatrix_mulVec {r : Fin m → ℕ}
    (F_x : FlatStateJet m r → (Fin n → ℝ)) (z : FlatStateJet m r)
    (v : ((j : Fin m) × Fin (r j)) → ℝ) :
    jacobianFlatStateJetMatrix F_x z *ᵥ v = fderiv ℝ F_x z (flatStateJetSigmaEquiv m r v) := by
  rw [jacobianFlatStateJetMatrix, LinearMap.toMatrix'_mulVec]; rfl

/-- Surjectivity of the Fréchet derivative of `z ↦ (F_x k (flatJetToStateJet z), F_u k z)`
along the flat-output trajectory jet for every `k : ℤ`. -/
theorem IsLocallyFlatOutputAlong.surjective_fderiv_paramPair
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {q₁ q₂ : ℕ} {r : Fin m → ℕ}
    {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatStateJet m r → (Fin n → ℝ)}
    {F_u : ℤ → FlatJet m r → (Fin m → ℝ)}
    (h : IsLocallyFlatOutputAlong f g x u q₁ q₂ r φ F_x F_u) (k : ℤ) :
    Function.Surjective
      (fderiv ℝ (fun z : FlatJet m r ↦ (F_x k (flatJetToStateJet z), F_u k z))
        (flatJetTraj r (flatOutputTraj g x u φ) k)) := by
  let ζ : ℤ → Fin m → ℝ := fun t ↦ g t (x t, u t)
  let p₀ := trajJet ζ x u q₁ (q₂ + Finset.univ.sup r) k
  let S := shiftFlatOutputJet f g r φ k
  let G : FlatJet m r → (Fin n → ℝ) × (Fin m → ℝ) :=
    fun z ↦ (F_x k (flatJetToStateJet z), F_u k z)
  let L : ShiftCoord n m q₁ (q₂ + Finset.univ.sup r) →L[ℝ] (Fin n → ℝ) × (Fin m → ℝ) :=
    (ContinuousLinearMap.fst ℝ (Fin n → ℝ) _).comp (ContinuousLinearMap.snd ℝ _ _) |>.prod
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ((q₂ + Finset.univ.sup r) + 1) ↦
        Fin m → ℝ) 0).comp
        ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) _).comp (ContinuousLinearMap.snd ℝ _ _)))
  have hS_eq : S p₀ = flatJetTraj r (flatOutputTraj g x u φ) k :=
    shiftFlatOutputJet_trajJet h.is_trajectory r φ k
  have hS_diff : DifferentiableAt ℝ S p₀ :=
    (contDiffAt_shiftFlatOutputJet h.is_trajectory h.is_extension r h.phi_smooth k).differentiableAt
      (by simp)
  have hG_diff : DifferentiableAt ℝ G (S p₀) := by
    rw [hS_eq]
    have hfx := (h.fx_smooth k).comp (flatJetTraj r (flatOutputTraj g x u φ) k)
      flatJetToStateJet.contDiff.contDiffAt
    exact (hfx.prodMk (h.fu_smooth k)).differentiableAt (by simp)
  have hev : (fun p ↦ G (S p)) =ᶠ[𝓝 p₀] L := by
    filter_upwards [(h.identity_state k).and (h.identity_input k)] with p ⟨hst, hin⟩
    exact Prod.ext hst hin
  have hcomp : HasFDerivAt (fun p ↦ G (S p)) ((fderiv ℝ G (S p₀)).comp (fderiv ℝ S p₀)) p₀ :=
    hG_diff.hasFDerivAt.comp p₀ hS_diff.hasFDerivAt
  have hderiv_eq : (fderiv ℝ G (S p₀)).comp (fderiv ℝ S p₀) = L :=
    hcomp.fderiv.symm.trans (L.hasFDerivAt.congr_of_eventuallyEq hev).fderiv
  have hL_surj : Function.Surjective L := by
    rintro ⟨dx, du⟩
    exact ⟨(0, dx, fun _ ↦ du), Prod.ext rfl rfl⟩
  rw [← hS_eq]
  intro y
  obtain ⟨Δp, hΔp⟩ := hL_surj y
  exact ⟨fderiv ℝ S p₀ Δp, by simpa [← hderiv_eq] using hΔp⟩

/-- Full row rank `n + m` of the Jacobian matrix of `(F_x k, F_u k)` with respect to `FlatJet m r`
along the flat-output trajectory jet. -/
theorem IsLocallyFlatOutputAlong.rank_jacobian_paramPair_eq
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {q₁ q₂ : ℕ} {r : Fin m → ℕ}
    {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatStateJet m r → (Fin n → ℝ)}
    {F_u : ℤ → FlatJet m r → (Fin m → ℝ)}
    (h : IsLocallyFlatOutputAlong f g x u q₁ q₂ r φ F_x F_u) (k : ℤ) :
    (jacobianFlatPairMatrix (F_x k) (F_u k) (flatJetTraj r (flatOutputTraj g x u φ) k)).rank =
      n + m := by
  let M := jacobianFlatPairMatrix (F_x k) (F_u k) (flatJetTraj r (flatOutputTraj g x u φ) k)
  let eOut := (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) ℝ ℝ).symm
  let eIn := flatJetSigmaEquiv m r
  have hmul : ∀ v, M.mulVec v =
      eOut (fderiv ℝ (fun z : FlatJet m r ↦ (F_x k (flatJetToStateJet z), F_u k z))
        (flatJetTraj r (flatOutputTraj g x u φ) k) (eIn v)) := fun v ↦
    jacobianFlatPairMatrix_mulVec (F_x k) (F_u k) (flatJetTraj r (flatOutputTraj g x u φ) k) v
  have hsurj : Function.Surjective M.mulVec := by
    intro w
    obtain ⟨z, hz⟩ := h.surjective_fderiv_paramPair k (eOut.symm w)
    exact ⟨eIn.symm z, by simpa [hmul] using congrArg eOut hz⟩
  change M.rank = n + m
  rw [Matrix.mulVec_surjective_iff_rank_eq_card] at hsurj
  simpa [Fintype.card_sum, Fintype.card_fin] using hsurj

/-- Surjectivity of the Fréchet derivative of `F_x k` along the flat-output state jet for
every `k : ℤ`. -/
theorem IsLocallyFlatOutputAlong.surjective_fderiv_paramState
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {q₁ q₂ : ℕ} {r : Fin m → ℕ}
    {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatStateJet m r → (Fin n → ℝ)}
    {F_u : ℤ → FlatJet m r → (Fin m → ℝ)}
    (h : IsLocallyFlatOutputAlong f g x u q₁ q₂ r φ F_x F_u) (k : ℤ) :
    Function.Surjective (fderiv ℝ (F_x k) (flatStateJetTraj r (flatOutputTraj g x u φ) k)) := by
  intro dx
  let y₀ := flatJetTraj r (flatOutputTraj g x u φ) k
  obtain ⟨z, hz⟩ := h.surjective_fderiv_paramPair k (dx, 0)
  have hfx_diff : DifferentiableAt ℝ (F_x k) (flatJetToStateJet y₀) := by
    rw [flatJetToStateJet_flatJetTraj]; exact (h.fx_smooth k).differentiableAt (by simp)
  have hfx : HasFDerivAt (fun z : FlatJet m r ↦ F_x k (flatJetToStateJet z))
      ((fderiv ℝ (F_x k) (flatJetToStateJet y₀)).comp flatJetToStateJet) y₀ :=
    hfx_diff.hasFDerivAt.comp y₀ flatJetToStateJet.hasFDerivAt
  have hfu : HasFDerivAt (F_u k) (fderiv ℝ (F_u k) y₀) y₀ :=
    ((h.fu_smooth k).differentiableAt (by simp)).hasFDerivAt
  have hlin : fderiv ℝ (fun z : FlatJet m r ↦ (F_x k (flatJetToStateJet z), F_u k z)) y₀ z =
      (fderiv ℝ (F_x k) (flatJetToStateJet y₀) (flatJetToStateJet z),
        fderiv ℝ (F_u k) y₀ z) := by
    rw [(hfx.prodMk hfu).fderiv]; rfl
  rw [hlin] at hz
  refine ⟨flatJetToStateJet z, ?_⟩
  simpa [y₀] using congrArg Prod.fst hz

/-- Full row rank `n` of the Jacobian matrix of `F_x k` with respect to `FlatStateJet m r` along
the flat-output state jet. -/
theorem IsLocallyFlatOutputAlong.rank_jacobian_paramState_eq
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {q₁ q₂ : ℕ} {r : Fin m → ℕ}
    {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatStateJet m r → (Fin n → ℝ)}
    {F_u : ℤ → FlatJet m r → (Fin m → ℝ)}
    (h : IsLocallyFlatOutputAlong f g x u q₁ q₂ r φ F_x F_u) (k : ℤ) :
    (jacobianFlatStateJetMatrix (F_x k) (flatStateJetTraj r (flatOutputTraj g x u φ) k)).rank =
      n := by
  let M := jacobianFlatStateJetMatrix (F_x k) (flatStateJetTraj r (flatOutputTraj g x u φ) k)
  let eIn := flatStateJetSigmaEquiv m r
  have hmul : ∀ v, M.mulVec v =
      fderiv ℝ (F_x k) (flatStateJetTraj r (flatOutputTraj g x u φ) k) (eIn v) := fun v ↦
    jacobianFlatStateJetMatrix_mulVec (F_x k) (flatStateJetTraj r (flatOutputTraj g x u φ) k) v
  have hsurj : Function.Surjective M.mulVec := by
    intro dx
    obtain ⟨z, hz⟩ := h.surjective_fderiv_paramState k dx
    exact ⟨eIn.symm z, by simpa [hmul] using hz⟩
  change M.rank = n
  rw [Matrix.mulVec_surjective_iff_rank_eq_card] at hsurj
  simpa [Fintype.card_fin] using hsurj

end UniquenessAndRank

section LocalReachability

variable {n m : ℕ}

/-- Local finite-horizon reachability of `f` along `x` with horizon `rHorizon`: for any
`k_i + rHorizon ≤ k_f`, sufficiently small neighborhoods of `x k_i` and `x k_f` can be steered
into one another by a local trajectory of `f` on `[k_i, k_f)`. -/
def IsLocallyReachableWithHorizon (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (x : ℤ → Fin n → ℝ) (rHorizon : ℕ) : Prop :=
  ∀ k_i k_f : ℤ, k_i + (rHorizon : ℤ) ≤ k_f →
    ∃ U_i ∈ 𝓝 (x k_i), ∃ U_f ∈ 𝓝 (x k_f), ∀ x_i ∈ U_i, ∀ x_f ∈ U_f,
      ∃ (x' : ℤ → Fin n → ℝ) (u' : ℤ → Fin m → ℝ),
        x' k_i = x_i ∧ x' k_f = x_f ∧
        ∀ t : ℤ, k_i ≤ t → t < k_f → x' (t + 1) = f t (x' t, u' t)

theorem isLocallyReachableWithHorizon_def
    (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (x : ℤ → Fin n → ℝ) (rHorizon : ℕ) :
    IsLocallyReachableWithHorizon f x rHorizon ↔
      ∀ k_i k_f : ℤ, k_i + (rHorizon : ℤ) ≤ k_f →
        ∃ U_i ∈ 𝓝 (x k_i), ∃ U_f ∈ 𝓝 (x k_f), ∀ x_i ∈ U_i, ∀ x_f ∈ U_f,
          ∃ (x' : ℤ → Fin n → ℝ) (u' : ℤ → Fin m → ℝ),
            x' k_i = x_i ∧ x' k_f = x_f ∧
            ∀ t : ℤ, k_i ≤ t → t < k_f → x' (t + 1) = f t (x' t, u' t) := Iff.rfl

/-- Local finite-horizon reachability of `f` along `x` (for some uniform horizon `rHorizon`). -/
def IsLocallyReachable (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (x : ℤ → Fin n → ℝ) : Prop :=
  ∃ rHorizon : ℕ, IsLocallyReachableWithHorizon f x rHorizon

theorem isLocallyReachable_def
    (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)) (x : ℤ → Fin n → ℝ) :
    IsLocallyReachable f x ↔ ∃ rHorizon : ℕ, IsLocallyReachableWithHorizon f x rHorizon := Iff.rfl

private theorem exists_localRightInverse_paramState
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {q₁ q₂ : ℕ} {r : Fin m → ℕ}
    {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatStateJet m r → (Fin n → ℝ)}
    {F_u : ℤ → FlatJet m r → (Fin m → ℝ)}
    (h : IsLocallyFlatOutputAlong f g x u q₁ q₂ r φ F_x F_u) (k : ℤ) :
    ∃ s : (Fin n → ℝ) → FlatStateJet m r,
      ContinuousAt s (x k) ∧
      s (x k) = flatStateJetTraj r (flatOutputTraj g x u φ) k ∧
      ∀ᶠ ξ in 𝓝 (x k), F_x k (s ξ) = ξ := by
  let z₀ := flatStateJetTraj r (flatOutputTraj g x u φ) k
  let L := fderiv ℝ (F_x k) z₀
  have hL : L.toLinearMap.range = ⊤ :=
    LinearMap.range_eq_top.2 (h.surjective_fderiv_paramState k)
  obtain ⟨Rlin, hRlin⟩ := LinearMap.exists_rightInverse_of_surjective L.toLinearMap hL
  let R : (Fin n → ℝ) →L[ℝ] FlatStateJet m r := Rlin.toContinuousLinearMap
  have hLR : L.comp R = ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
    apply ContinuousLinearMap.ext; intro v
    exact DFunLike.congr_fun hRlin v
  let Φ : (Fin n → ℝ) → (Fin n → ℝ) := fun v ↦ F_x k (z₀ + R v)
  have hz0 : z₀ + R 0 = z₀ := by simp
  have hFx_sm : ContDiffAt ℝ ⊤ (F_x k) (z₀ + R 0) := by
    simpa [hz0, z₀] using h.fx_smooth k
  have hΦ_smooth : ContDiffAt ℝ ⊤ Φ 0 :=
    hFx_sm.comp 0 (contDiffAt_const.add R.contDiff.contDiffAt)
  have hFx_deriv : HasFDerivAt (F_x k) L (z₀ + R 0) := by
    rw [hz0]; exact ((h.fx_smooth k).differentiableAt (by simp)).hasFDerivAt
  have hΦ_deriv : HasFDerivAt Φ (ContinuousLinearEquiv.refl ℝ (Fin n → ℝ) : _ →L[ℝ] _) 0 := by
    have haff : HasFDerivAt (fun v ↦ z₀ + R v) R 0 := by
      simpa using (hasFDerivAt_const z₀ 0).add R.hasFDerivAt
    simpa [hLR] using hFx_deriv.comp 0 haff
  have hstrict := hΦ_smooth.hasStrictFDerivAt hΦ_deriv (by simp)
  let σ := hstrict.localInverse Φ (ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)) 0
  have hΦ0 : Φ 0 = x k := by simp [Φ, z₀, h.paramState_trajJet]
  refine ⟨fun ξ ↦ z₀ + R (σ ξ), ?_, ?_, ?_⟩
  · have hσ_cont : ContinuousAt σ (x k) := by
      rw [← hΦ0]; exact hstrict.localInverse_continuousAt
    exact continuousAt_const.add (R.continuous.continuousAt.comp hσ_cont)
  · have hσ0 : σ (x k) = 0 := by
      rw [← hΦ0]; exact hstrict.localInverse_apply_image
    simp [hσ0, z₀]
  · simpa [Φ, hΦ0] using hstrict.eventually_right_inverse

/-- Flat-output trajectory realization and local finite-horizon reachability for
`IsLocallyFlatOutputAlong` with horizon `rMax := Finset.univ.sup r`. -/
theorem IsLocallyFlatOutputAlong.isLocallyReachableWithHorizon
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {q₁ q₂ : ℕ} {r : Fin m → ℕ}
    {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatStateJet m r → (Fin n → ℝ)}
    {F_u : ℤ → FlatJet m r → (Fin m → ℝ)}
    (h : IsLocallyFlatOutputAlong f g x u q₁ q₂ r φ F_x F_u) :
    IsLocallyReachableWithHorizon f x (Finset.univ.sup r) := by
  intro k_i k_f hkf
  let y₀ := flatOutputTraj g x u φ
  obtain ⟨si, hsi_cont, hsi_base, hsi_inv⟩ := exists_localRightInverse_paramState h k_i
  obtain ⟨sf, hsf_cont, hsf_base, hsf_inv⟩ := exists_localRightInverse_paramState h k_f
  let y (x_i x_f : Fin n → ℝ) (t : ℤ) (j : Fin m) : ℝ :=
    if h1 : k_i ≤ t ∧ t - k_i < (r j : ℤ) then si x_i j ⟨(t - k_i).toNat, by omega⟩
    else if h2 : k_f ≤ t ∧ t - k_f < (r j : ℤ) then sf x_f j ⟨(t - k_f).toNat, by omega⟩
    else y₀ t j
  have hy_i : ∀ x_i x_f, flatStateJetTraj r (y x_i x_f) k_i = si x_i := by
    intro x_i x_f; ext j a
    have h1 : k_i ≤ k_i + (a.1 : ℤ) ∧ (k_i + (a.1 : ℤ)) - k_i < (r j : ℤ) := by
      have := a.2; omega
    dsimp only [flatStateJetTraj_apply, y]
    rw [dite_eq_left h1]
    exact congrArg (si x_i j) (Fin.ext (by simp))
  have hy_f : ∀ x_i x_f, flatStateJetTraj r (y x_i x_f) k_f = sf x_f := by
    intro x_i x_f; ext j a
    have hrj : r j ≤ Finset.univ.sup r := Finset.le_sup (Finset.mem_univ j)
    have h1 : ¬ (k_i ≤ k_f + (a.1 : ℤ) ∧ (k_f + (a.1 : ℤ)) - k_i < (r j : ℤ)) := by omega
    have h2 : k_f ≤ k_f + (a.1 : ℤ) ∧ (k_f + (a.1 : ℤ)) - k_f < (r j : ℤ) := by
      have := a.2; omega
    dsimp only [flatStateJetTraj_apply, y]
    rw [dite_eq_right h1, dite_eq_left h2]
    exact congrArg (sf x_f j) (Fin.ext (by simp))
  have hjet_cont : ∀ t : ℤ,
      ContinuousAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ flatJetTraj r (y p.1 p.2) t)
        (x k_i, x k_f) := by
    intro t
    refine continuousAt_pi.2 fun j ↦ continuousAt_pi.2 fun a ↦ ?_
    dsimp only [flatJetTraj_apply, y]
    by_cases h1 : k_i ≤ t + (a.1 : ℤ) ∧ (t + (a.1 : ℤ)) - k_i < (r j : ℤ)
    · have hfun : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
          if h1 : k_i ≤ t + (a.1 : ℤ) ∧ (t + (a.1 : ℤ)) - k_i < (r j : ℤ) then
            si p.1 j ⟨(t + (a.1 : ℤ) - k_i).toNat, by omega⟩
          else if h2 : k_f ≤ t + (a.1 : ℤ) ∧ (t + (a.1 : ℤ)) - k_f < (r j : ℤ) then
            sf p.2 j ⟨(t + (a.1 : ℤ) - k_f).toNat, by omega⟩
          else y₀ (t + (a.1 : ℤ)) j) =
          fun p ↦ si p.1 j ⟨(t + (a.1 : ℤ) - k_i).toNat, by omega⟩ :=
        funext fun p ↦ dite_eq_left h1
      rw [hfun]
      exact (continuous_apply _).continuousAt.comp
        ((continuous_apply j).continuousAt.comp
          (hsi_cont.comp_of_eq (continuousAt_fst (p := (x k_i, x k_f))) rfl))
    · by_cases h2 : k_f ≤ t + (a.1 : ℤ) ∧ (t + (a.1 : ℤ)) - k_f < (r j : ℤ)
      · have hfun : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
            if h1 : k_i ≤ t + (a.1 : ℤ) ∧ (t + (a.1 : ℤ)) - k_i < (r j : ℤ) then
              si p.1 j ⟨(t + (a.1 : ℤ) - k_i).toNat, by omega⟩
            else if h2 : k_f ≤ t + (a.1 : ℤ) ∧ (t + (a.1 : ℤ)) - k_f < (r j : ℤ) then
              sf p.2 j ⟨(t + (a.1 : ℤ) - k_f).toNat, by omega⟩
            else y₀ (t + (a.1 : ℤ)) j) =
            fun p ↦ sf p.2 j ⟨(t + (a.1 : ℤ) - k_f).toNat, by omega⟩ :=
          funext fun p ↦ (dite_eq_right h1).trans (dite_eq_left h2)
        rw [hfun]
        exact (continuous_apply _).continuousAt.comp
          ((continuous_apply j).continuousAt.comp
            (hsf_cont.comp_of_eq (continuousAt_snd (p := (x k_i, x k_f))) rfl))
      · have hfun : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
            if h1 : k_i ≤ t + (a.1 : ℤ) ∧ (t + (a.1 : ℤ)) - k_i < (r j : ℤ) then
              si p.1 j ⟨(t + (a.1 : ℤ) - k_i).toNat, by omega⟩
            else if h2 : k_f ≤ t + (a.1 : ℤ) ∧ (t + (a.1 : ℤ)) - k_f < (r j : ℤ) then
              sf p.2 j ⟨(t + (a.1 : ℤ) - k_f).toNat, by omega⟩
            else y₀ (t + (a.1 : ℤ)) j) = fun _ ↦ y₀ (t + (a.1 : ℤ)) j :=
          funext fun p ↦ (dite_eq_right h1).trans (dite_eq_right h2)
        rw [hfun]
        exact continuousAt_const
  have hjet_base : ∀ t : ℤ, flatJetTraj r (y (x k_i) (x k_f)) t = flatJetTraj r y₀ t := by
    intro t; ext j a
    dsimp only [flatJetTraj_apply, y]
    by_cases h1 : k_i ≤ t + (a.1 : ℤ) ∧ (t + (a.1 : ℤ)) - k_i < (r j : ℤ)
    · rw [dite_eq_left h1, hsi_base, flatStateJetTraj_apply]
      dsimp only
      exact congrArg (fun t' ↦ y₀ t' j) (by omega)
    · by_cases h2 : k_f ≤ t + (a.1 : ℤ) ∧ (t + (a.1 : ℤ)) - k_f < (r j : ℤ)
      · rw [dite_eq_right h1, dite_eq_left h2, hsf_base, flatStateJetTraj_apply]
        dsimp only
        exact congrArg (fun t' ↦ y₀ t' j) (by omega)
      · rw [dite_eq_right h1, dite_eq_right h2]
  have hpar_prod : ∀ᶠ p in 𝓝 (x k_i, x k_f), ∀ t ∈ Finset.Ico k_i k_f,
      F_x (t + 1) (shiftFlatStateJet (flatJetTraj r (y p.1 p.2) t)) =
        f t (F_x t (flatJetToStateJet (flatJetTraj r (y p.1 p.2) t)),
          F_u t (flatJetTraj r (y p.1 p.2) t)) := by
    refine (Filter.eventually_all_finset (Finset.Ico k_i k_f)).2 fun t _ ↦ ?_
    have hid := h.param_identity t
    rw [← hjet_base t] at hid
    exact (hjet_cont t).eventually hid
  rw [nhds_prod_eq] at hpar_prod
  obtain ⟨U_i', hU_i', U_f', hU_f', hpar_rect⟩ := Filter.mem_prod_iff.1 hpar_prod
  refine ⟨U_i' ∩ {x_i | F_x k_i (si x_i) = x_i}, Filter.inter_mem hU_i' hsi_inv,
    U_f' ∩ {x_f | F_x k_f (sf x_f) = x_f}, Filter.inter_mem hU_f' hsf_inv,
    fun x_i ⟨hx_i, hxi_eq⟩ x_f ⟨hx_f, hxf_eq⟩ ↦ ?_⟩
  refine ⟨fun t ↦ F_x t (flatStateJetTraj r (y x_i x_f) t),
    fun t ↦ F_u t (flatJetTraj r (y x_i x_f) t), ?_, ?_, fun t hti htf ↦ ?_⟩
  · simpa [hy_i] using hxi_eq
  · simpa [hy_f] using hxf_eq
  · have htmem : t ∈ Finset.Ico k_i k_f := Finset.mem_Ico.2 ⟨hti, htf⟩
    have hstep := hpar_rect (Set.mk_mem_prod hx_i hx_f) t htmem
    simpa using hstep

/-- Local flatness along `(x, u)` implies local finite-horizon reachability along `x`. -/
theorem IsLocallyFlatAlong.isLocallyReachable
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    (h : IsLocallyFlatAlong f x u) : IsLocallyReachable f x := by
  obtain ⟨_, _, _, r, _, _, _, hflat⟩ := h
  exact ⟨Finset.univ.sup r, hflat.isLocallyReachableWithHorizon⟩

end LocalReachability

end Papers.arxiv_2210_09247

end
