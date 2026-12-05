module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: A. Dutta and A. K. Das,
"Solution of oligopoly market equilibrium problem using modified newton method",
arXiv:2209.07966 (2022-09-16), https://arxiv.org/abs/2209.07966.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.PositivelyBounded
public import PaperLib.Optimization.TrustRegion.ConvergenceRate
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Four-Stage Modified Newton Method and Quartic Convergence (`arXiv:2209.07966`, Section 3.1)

Formalization of the four-stage modified Newton method from Section 3.1 of Dutta and Das
(`arXiv:2209.07966`), together with the sharp local quartic (fourth-order) convergence theorem at a
nonsingular root.

## Main declarations

- `modifiedNewtonMat1`–`modifiedNewtonStep`, `modifiedNewtonSeq`, `modifiedNewtonNorm`,
  `ModifiedNewtonSignRules`, with `_def`/`_apply`/`_iff` and `modifiedNewtonStep_fixed`.
- `exists_ball_modifiedNewton_isUnit_and_quartic_bound`, `modifiedNewtonSeq_quartic_convergence`,
  `modifiedNewtonSeq_quartic_convergence_contDiffOn_three`,
  `modifiedNewtonSeq_quartic_convergence_canonicalSign`: local step invertibility, quartic
  convergence, `ContDiffOn ℝ 3` open neighborhood corollary, and canonical sign choice.

## Source correspondence

- `main.tex` (Section 3.1, lines 223–275): `\label{newmodi}`, `\label{eq1}` ->
  `modifiedNewtonMat1`–`ModifiedNewtonSignRules`; Theorem 3.2 ->
  `exists_ball_modifiedNewton_isUnit_and_quartic_bound`, `modifiedNewtonSeq_quartic_convergence`,
  `modifiedNewtonSeq_quartic_convergence_contDiffOn_three`,
  `modifiedNewtonSeq_quartic_convergence_canonicalSign`.

## Formalization notes

See `Papers/arxiv_2209_07966/ModifiedNewtonCounterexamples.lean` and
`Papers/arxiv_2209_07966/README.md` for counterexamples documenting the diagonal invertibility
hypothesis at the root, the sharp fourth-order (rather than seventh-order) convergence rate,
non-superlinearity at singular roots, and `Real.sign 0 = 0` on zero coordinates.
-/

@[expose] public section

namespace Papers.arxiv_2209_07966

open Optimization Filter Set
open scoped Topology Matrix

/-! ### Four-stage modified Newton method -/

section Definitions

/-- First-stage modified Newton matrix `ψ'(z) + diag(t_i ψ_i(z))`. -/
noncomputable def modifiedNewtonMat1 {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ))
    (t z : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Complementarity.jacobianMatrix ψ z + Matrix.diagonal (fun i ↦ t i * ψ z i)

/-- Definitional expansion of `modifiedNewtonMat1`. -/
theorem modifiedNewtonMat1_def {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ)) (t z : Fin n → ℝ) :
    modifiedNewtonMat1 ψ t z =
      Complementarity.jacobianMatrix ψ z + Matrix.diagonal (fun i ↦ t i * ψ z i) := rfl

/-- Entrywise evaluation of `modifiedNewtonMat1`. -/
@[simp, grind =] theorem modifiedNewtonMat1_apply {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ))
    (t z : Fin n → ℝ) (i j : Fin n) : modifiedNewtonMat1 ψ t z i j =
      fderiv ℝ ψ z (Pi.single j 1) i + if i = j then t i * ψ z i else 0 := by
  simp [modifiedNewtonMat1_def, Matrix.diagonal_apply]

/-- First-stage modified Newton predictor `y = z - (1 / 2) • (Mat1(t, z)⁻¹ *ᵥ ψ(z))`. -/
noncomputable def modifiedNewtonY {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ))
    (t z : Fin n → ℝ) : Fin n → ℝ := z - (1 / 2 : ℝ) • ((modifiedNewtonMat1 ψ t z)⁻¹ *ᵥ ψ z)

/-- Definitional expansion of `modifiedNewtonY`. -/
theorem modifiedNewtonY_def {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ)) (t z : Fin n → ℝ) :
    modifiedNewtonY ψ t z = z - (1 / 2 : ℝ) • ((modifiedNewtonMat1 ψ t z)⁻¹ *ᵥ ψ z) := rfl

/-- Coordinatewise evaluation of `modifiedNewtonY`. -/
@[simp, grind =] theorem modifiedNewtonY_apply {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ))
    (t z : Fin n → ℝ) (i : Fin n) :
    modifiedNewtonY ψ t z i = z i - 2⁻¹ * ((modifiedNewtonMat1 ψ t z)⁻¹ *ᵥ ψ z) i := by
  simp [modifiedNewtonY_def]

/-- Fixed-point property of `modifiedNewtonY` at any root `ψ z = 0`. -/
theorem modifiedNewtonY_fixed {n : ℕ} {ψ : (Fin n → ℝ) → (Fin n → ℝ)} {t z : Fin n → ℝ}
    (hz : ψ z = 0) : modifiedNewtonY ψ t z = z := by simp [modifiedNewtonY_def, hz]

/-- Second-stage modified Newton matrix `ψ'(z)^2 + ψ'(y)^2 + diag(λ_i ψ_i(z)^2)`. -/
noncomputable def modifiedNewtonMat2 {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ))
    (lam z y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (Complementarity.jacobianMatrix ψ z) ^ 2 + (Complementarity.jacobianMatrix ψ y) ^ 2 +
    Matrix.diagonal (fun i ↦ lam i * (ψ z i) ^ 2)

/-- Definitional expansion of `modifiedNewtonMat2`. -/
theorem modifiedNewtonMat2_def {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ)) (lam z y : Fin n → ℝ) :
    modifiedNewtonMat2 ψ lam z y = (Complementarity.jacobianMatrix ψ z) ^ 2 +
      (Complementarity.jacobianMatrix ψ y) ^ 2 + Matrix.diagonal (fun i ↦ lam i * (ψ z i) ^ 2) :=
  rfl

/-- Entrywise evaluation of `modifiedNewtonMat2`. -/
@[simp, grind =] theorem modifiedNewtonMat2_apply {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ))
    (lam z y : Fin n → ℝ) (i j : Fin n) : modifiedNewtonMat2 ψ lam z y i j =
      ((Complementarity.jacobianMatrix ψ z) ^ 2) i j +
        ((Complementarity.jacobianMatrix ψ y) ^ 2) i j +
        if i = j then lam i * (ψ z i) ^ 2 else 0 := by
  simp [modifiedNewtonMat2_def, Matrix.diagonal_apply]

/-- Second-stage modified Newton iterate `x`. -/
noncomputable def modifiedNewtonX {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ))
    (t lam z : Fin n → ℝ) : Fin n → ℝ :=
  let y := modifiedNewtonY ψ t z
  z - (1 / 2 : ℝ) • ((modifiedNewtonMat2 ψ lam z y)⁻¹ *ᵥ
    ((Complementarity.jacobianMatrix ψ z + Complementarity.jacobianMatrix ψ y) *ᵥ ψ z))

/-- Definitional expansion of `modifiedNewtonX`. -/
theorem modifiedNewtonX_def {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ)) (t lam z : Fin n → ℝ) :
    modifiedNewtonX ψ t lam z = let y := modifiedNewtonY ψ t z
      z - (1 / 2 : ℝ) • ((modifiedNewtonMat2 ψ lam z y)⁻¹ *ᵥ
        ((Complementarity.jacobianMatrix ψ z + Complementarity.jacobianMatrix ψ y) *ᵥ ψ z)) := rfl

/-- Coordinatewise evaluation of `modifiedNewtonX`. -/
@[simp, grind =] theorem modifiedNewtonX_apply {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ))
    (t lam z : Fin n → ℝ) (i : Fin n) : modifiedNewtonX ψ t lam z i =
      z i - 2⁻¹ * ((modifiedNewtonMat2 ψ lam z (modifiedNewtonY ψ t z))⁻¹ *ᵥ
        ((Complementarity.jacobianMatrix ψ z +
          Complementarity.jacobianMatrix ψ (modifiedNewtonY ψ t z)) *ᵥ ψ z)) i := by
  simp [modifiedNewtonX_def]

/-- Fixed-point property of `modifiedNewtonX` at any root `ψ z = 0`. -/
theorem modifiedNewtonX_fixed {n : ℕ} {ψ : (Fin n → ℝ) → (Fin n → ℝ)} {t lam z : Fin n → ℝ}
    (hz : ψ z = 0) : modifiedNewtonX ψ t lam z = z := by simp [modifiedNewtonX_def, hz]

/-- Third-stage modified Newton matrix `ψ'(x)^2 + ψ'(y)^2 + diag(μ_i ψ_i(x)^2)`. -/
noncomputable def modifiedNewtonMat3 {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ))
    (mu x y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (Complementarity.jacobianMatrix ψ x) ^ 2 + (Complementarity.jacobianMatrix ψ y) ^ 2 +
    Matrix.diagonal (fun i ↦ mu i * (ψ x i) ^ 2)

/-- Definitional expansion of `modifiedNewtonMat3`. -/
theorem modifiedNewtonMat3_def {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ)) (mu x y : Fin n → ℝ) :
    modifiedNewtonMat3 ψ mu x y = (Complementarity.jacobianMatrix ψ x) ^ 2 +
      (Complementarity.jacobianMatrix ψ y) ^ 2 + Matrix.diagonal (fun i ↦ mu i * (ψ x i) ^ 2) :=
  rfl

/-- Entrywise evaluation of `modifiedNewtonMat3`. -/
@[simp, grind =] theorem modifiedNewtonMat3_apply {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ))
    (mu x y : Fin n → ℝ) (i j : Fin n) : modifiedNewtonMat3 ψ mu x y i j =
      ((Complementarity.jacobianMatrix ψ x) ^ 2) i j +
        ((Complementarity.jacobianMatrix ψ y) ^ 2) i j +
        if i = j then mu i * (ψ x i) ^ 2 else 0 := by
  simp [modifiedNewtonMat3_def, Matrix.diagonal_apply]

/-- Third-stage modified Newton iterate `w`. -/
noncomputable def modifiedNewtonW {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ))
    (t lam mu z : Fin n → ℝ) : Fin n → ℝ :=
  let y := modifiedNewtonY ψ t z; let x := modifiedNewtonX ψ t lam z
  x - (modifiedNewtonMat3 ψ mu x y)⁻¹ *ᵥ
    ((Complementarity.jacobianMatrix ψ x + Complementarity.jacobianMatrix ψ y) *ᵥ ψ x)

/-- Definitional expansion of `modifiedNewtonW`. -/
theorem modifiedNewtonW_def {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ)) (t lam mu z : Fin n → ℝ) :
    modifiedNewtonW ψ t lam mu z =
      let y := modifiedNewtonY ψ t z; let x := modifiedNewtonX ψ t lam z
      x - (modifiedNewtonMat3 ψ mu x y)⁻¹ *ᵥ
        ((Complementarity.jacobianMatrix ψ x + Complementarity.jacobianMatrix ψ y) *ᵥ ψ x) := rfl

/-- Coordinatewise evaluation of `modifiedNewtonW`. -/
@[simp, grind =] theorem modifiedNewtonW_apply {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ))
    (t lam mu z : Fin n → ℝ) (i : Fin n) : modifiedNewtonW ψ t lam mu z i =
      modifiedNewtonX ψ t lam z i -
        ((modifiedNewtonMat3 ψ mu (modifiedNewtonX ψ t lam z) (modifiedNewtonY ψ t z))⁻¹ *ᵥ
          ((Complementarity.jacobianMatrix ψ (modifiedNewtonX ψ t lam z) +
            Complementarity.jacobianMatrix ψ (modifiedNewtonY ψ t z)) *ᵥ
              ψ (modifiedNewtonX ψ t lam z))) i := by simp [modifiedNewtonW_def]

/-- Fixed-point property of `modifiedNewtonW` at any root `ψ z = 0`. -/
theorem modifiedNewtonW_fixed {n : ℕ} {ψ : (Fin n → ℝ) → (Fin n → ℝ)} {t lam mu z : Fin n → ℝ}
    (hz : ψ z = 0) : modifiedNewtonW ψ t lam mu z = z := by
  simp [modifiedNewtonW_def, modifiedNewtonX_fixed hz, hz]

/-- Fourth-stage modified Newton matrix `ψ'(w) + diag(η_i ψ_i(w)^2)`. -/
noncomputable def modifiedNewtonMat4 {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ))
    (eta w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Complementarity.jacobianMatrix ψ w + Matrix.diagonal (fun i ↦ eta i * (ψ w i) ^ 2)

/-- Definitional expansion of `modifiedNewtonMat4`. -/
theorem modifiedNewtonMat4_def {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ)) (eta w : Fin n → ℝ) :
    modifiedNewtonMat4 ψ eta w =
      Complementarity.jacobianMatrix ψ w + Matrix.diagonal (fun i ↦ eta i * (ψ w i) ^ 2) := rfl

/-- Entrywise evaluation of `modifiedNewtonMat4`. -/
@[simp, grind =] theorem modifiedNewtonMat4_apply {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ))
    (eta w : Fin n → ℝ) (i j : Fin n) : modifiedNewtonMat4 ψ eta w i j =
      fderiv ℝ ψ w (Pi.single j 1) i + if i = j then eta i * (ψ w i) ^ 2 else 0 := by
  simp [modifiedNewtonMat4_def, Matrix.diagonal_apply]

/-- Full four-stage modified Newton step `z^{k+1}` from `z^k`. -/
noncomputable def modifiedNewtonStep {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ))
    (t lam mu eta z : Fin n → ℝ) : Fin n → ℝ :=
  let w := modifiedNewtonW ψ t lam mu z; w - (modifiedNewtonMat4 ψ eta w)⁻¹ *ᵥ ψ w

/-- Definitional expansion of `modifiedNewtonStep`. -/
theorem modifiedNewtonStep_def {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ))
    (t lam mu eta z : Fin n → ℝ) : modifiedNewtonStep ψ t lam mu eta z =
      let w := modifiedNewtonW ψ t lam mu z; w - (modifiedNewtonMat4 ψ eta w)⁻¹ *ᵥ ψ w := rfl

/-- Coordinatewise evaluation of `modifiedNewtonStep`. -/
@[simp, grind =] theorem modifiedNewtonStep_apply {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ))
    (t lam mu eta z : Fin n → ℝ) (i : Fin n) : modifiedNewtonStep ψ t lam mu eta z i =
      modifiedNewtonW ψ t lam mu z i -
        ((modifiedNewtonMat4 ψ eta (modifiedNewtonW ψ t lam mu z))⁻¹ *ᵥ
          ψ (modifiedNewtonW ψ t lam mu z)) i := by simp [modifiedNewtonStep_def]

/-- Fixed-point property of `modifiedNewtonStep` at any root `ψ z = 0`. -/
theorem modifiedNewtonStep_fixed {n : ℕ} {ψ : (Fin n → ℝ) → (Fin n → ℝ)}
    {t lam mu eta z : Fin n → ℝ} (hz : ψ z = 0) : modifiedNewtonStep ψ t lam mu eta z = z := by
  simp [modifiedNewtonStep_def, modifiedNewtonW_fixed hz, hz]

/-- Sequence of four-stage modified Newton iterates starting from `z₀`. -/
noncomputable def modifiedNewtonSeq {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ))
    (t lam mu eta : ℕ → Fin n → ℝ) (z₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => z₀
  | k + 1 => modifiedNewtonStep ψ (t k) (lam k) (mu k) (eta k)
      (modifiedNewtonSeq ψ t lam mu eta z₀ k)

/-- Initial iterate of `modifiedNewtonSeq`. -/
@[simp, grind =] theorem modifiedNewtonSeq_zero {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ))
    (t lam mu eta : ℕ → Fin n → ℝ) (z₀ : Fin n → ℝ) :
    modifiedNewtonSeq ψ t lam mu eta z₀ 0 = z₀ := rfl

/-- Recurrence relation for `modifiedNewtonSeq`. -/
@[simp, grind =] theorem modifiedNewtonSeq_succ {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ))
    (t lam mu eta : ℕ → Fin n → ℝ) (z₀ : Fin n → ℝ) (k : ℕ) :
    modifiedNewtonSeq ψ t lam mu eta z₀ (k + 1) = modifiedNewtonStep ψ (t k) (lam k) (mu k)
      (eta k) (modifiedNewtonSeq ψ t lam mu eta z₀ k) := rfl

/-- Definitional recurrence characterization of `modifiedNewtonSeq`. -/
theorem modifiedNewtonSeq_def {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ))
    (t lam mu eta : ℕ → Fin n → ℝ) (z₀ : Fin n → ℝ) :
    modifiedNewtonSeq ψ t lam mu eta z₀ 0 = z₀ ∧
      ∀ k, modifiedNewtonSeq ψ t lam mu eta z₀ (k + 1) = modifiedNewtonStep ψ (t k) (lam k) (mu k)
        (eta k) (modifiedNewtonSeq ψ t lam mu eta z₀ k) := ⟨rfl, fun _ ↦ rfl⟩

/-- If `z₀` is a root of `ψ`, then `modifiedNewtonSeq` remains constant at `z₀`. -/
theorem modifiedNewtonSeq_fixed {n : ℕ} {ψ : (Fin n → ℝ) → (Fin n → ℝ)}
    (t lam mu eta : ℕ → Fin n → ℝ) {z₀ : Fin n → ℝ} (hz₀ : ψ z₀ = 0) (k : ℕ) :
    modifiedNewtonSeq ψ t lam mu eta z₀ k = z₀ := by
  induction k with | zero => rfl | succ k ih => rw [modifiedNewtonSeq_succ, ih,
    modifiedNewtonStep_fixed hz₀]

/-- Euclidean residual norm `n₁ = ‖ψ(z)‖₂ = √(∑ i, ψ_i(z)^2)` used in Step 2. -/
noncomputable def modifiedNewtonNorm {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ))
    (z : Fin n → ℝ) : ℝ := Real.sqrt (∑ i : Fin n, (ψ z i) ^ 2)

/-- Definitional expansion of `modifiedNewtonNorm`. -/
theorem modifiedNewtonNorm_def {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ)) (z : Fin n → ℝ) :
    modifiedNewtonNorm ψ z = Real.sqrt (∑ i : Fin n, (ψ z i) ^ 2) := rfl

/-- Nonnegativity of `modifiedNewtonNorm`. -/
theorem modifiedNewtonNorm_nonneg {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ)) (z : Fin n → ℝ) :
    0 ≤ modifiedNewtonNorm ψ z := Real.sqrt_nonneg _

/-- Squared residual identity for `modifiedNewtonNorm`. -/
theorem modifiedNewtonNorm_sq {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ)) (z : Fin n → ℝ) :
    modifiedNewtonNorm ψ z ^ 2 = ∑ i : Fin n, (ψ z i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `modifiedNewtonNorm ψ z = 0` if and only if `ψ z = 0`. -/
@[simp, grind =] theorem modifiedNewtonNorm_eq_zero_iff {n : ℕ}
    {ψ : (Fin n → ℝ) → (Fin n → ℝ)} {z : Fin n → ℝ} :
    modifiedNewtonNorm ψ z = 0 ↔ ψ z = 0 := by
  rw [modifiedNewtonNorm_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]; simp [funext_iff]

/-- Parameter sign rules at `z` matching Step 1 of the modified Newton algorithm. -/
noncomputable def ModifiedNewtonSignRules {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ))
    (t lam mu eta z : Fin n → ℝ) : Prop :=
  ∀ i : Fin n,
    Real.sign (t i * ψ z i) = Real.sign (Complementarity.jacobianMatrix ψ z i i) ∧
    Real.sign (lam i) = Real.sign (Complementarity.jacobianMatrix ψ z i i) ∧
    Real.sign (mu i) =
      Real.sign (Complementarity.jacobianMatrix ψ (modifiedNewtonX ψ t lam z) i i) ∧
    Real.sign (eta i) =
      Real.sign (Complementarity.jacobianMatrix ψ (modifiedNewtonW ψ t lam mu z) i i)

/-- Definitional expansion of `ModifiedNewtonSignRules`. -/
theorem modifiedNewtonSignRules_def {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ))
    (t lam mu eta z : Fin n → ℝ) : ModifiedNewtonSignRules ψ t lam mu eta z ↔ ∀ i : Fin n,
      Real.sign (t i * ψ z i) = Real.sign (Complementarity.jacobianMatrix ψ z i i) ∧
      Real.sign (lam i) = Real.sign (Complementarity.jacobianMatrix ψ z i i) ∧
      Real.sign (mu i) =
        Real.sign (Complementarity.jacobianMatrix ψ (modifiedNewtonX ψ t lam z) i i) ∧
      Real.sign (eta i) =
        Real.sign (Complementarity.jacobianMatrix ψ (modifiedNewtonW ψ t lam mu z) i i) := Iff.rfl

/-- Coordinatewise `fderiv` simplification of `ModifiedNewtonSignRules`. -/
@[simp, grind =] theorem modifiedNewtonSignRules_iff {n : ℕ} {ψ : (Fin n → ℝ) → (Fin n → ℝ)}
    {t lam mu eta z : Fin n → ℝ} : ModifiedNewtonSignRules ψ t lam mu eta z ↔ ∀ i : Fin n,
      Real.sign (t i * ψ z i) = Real.sign (fderiv ℝ ψ z (Pi.single i 1) i) ∧
      Real.sign (lam i) = Real.sign (fderiv ℝ ψ z (Pi.single i 1) i) ∧
      Real.sign (mu i) =
        Real.sign (fderiv ℝ ψ (modifiedNewtonX ψ t lam z) (Pi.single i 1) i) ∧
      Real.sign (eta i) =
        Real.sign (fderiv ℝ ψ (modifiedNewtonW ψ t lam mu z) (Pi.single i 1) i) := by
  simp [ModifiedNewtonSignRules]

end Definitions

/-! ### Sharp repaired Theorem 3.2: local quartic convergence -/

section QuarticConvergence

private noncomputable def matrixToCLM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := M.mulVecLin.toContinuousLinearMap

private lemma matrixToCLM_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    matrixToCLM M v = M *ᵥ v := rfl

private lemma matrixToCLM_injective {n : ℕ} : Function.Injective (matrixToCLM (n := n)) := by
  intro A B hAB; ext i j
  simpa [matrixToCLM_apply, Matrix.mulVec_single_one] using
    congrFun (DFunLike.congr_fun hAB (Pi.single j 1)) i

private lemma matrixToCLM_one {n : ℕ} :
    matrixToCLM (1 : Matrix (Fin n) (Fin n) ℝ) = ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
  ext v i; simp [matrixToCLM_apply]

private lemma matrixToCLM_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matrixToCLM (A + B) = matrixToCLM A + matrixToCLM B := by
  ext v i; simp [matrixToCLM_apply, Matrix.add_mulVec]

private lemma matrixToCLM_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matrixToCLM (A * B) = (matrixToCLM A).comp (matrixToCLM B) := by
  ext v i; simp [matrixToCLM_apply, Matrix.mulVec_mulVec]

private lemma matrixToCLM_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixToCLM (A ^ 2) = (matrixToCLM A).comp (matrixToCLM A) := by rw [sq, matrixToCLM_mul]

private lemma matrixToCLM_jacobianMatrix {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ))
    (z : Fin n → ℝ) : matrixToCLM (Complementarity.jacobianMatrix ψ z) = fderiv ℝ ψ z := by
  ext v; simp [matrixToCLM_apply, Complementarity.jacobianMatrix_mulVec]

private lemma isUnit_iff_isInvertible_matrixToCLM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    IsUnit M ↔ (matrixToCLM M).IsInvertible := by
  constructor
  · intro hM; have hdet := (Matrix.isUnit_iff_isUnit_det M).mp hM
    exact ContinuousLinearMap.IsInvertible.of_inverse (g := matrixToCLM M⁻¹)
      (by rw [← matrixToCLM_mul, Matrix.mul_nonsing_inv M hdet, matrixToCLM_one])
      (by rw [← matrixToCLM_mul, Matrix.nonsing_inv_mul M hdet, matrixToCLM_one])
  · intro hM; let g := (matrixToCLM M).inverse
    let N : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ g (Pi.single j 1) i
    have hN : matrixToCLM N = g := by
      ext v i; simp only [matrixToCLM_apply, Matrix.mulVec, dotProduct, N, Matrix.of_apply]
      conv_rhs => rw [show v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) from by
        ext k; simp [Finset.sum_apply, Pi.single_apply]]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    exact ⟨⟨M, N, matrixToCLM_injective (by
      rw [matrixToCLM_mul, hN, hM.self_comp_inverse, matrixToCLM_one]),
      matrixToCLM_injective (by
        rw [matrixToCLM_mul, hN, hM.inverse_comp_self, matrixToCLM_one])⟩, rfl⟩

private lemma inv_mulVec_eq_inverse_matrixToCLM {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M) (v : Fin n → ℝ) : M⁻¹ *ᵥ v = (matrixToCLM M).inverse v := by
  have hdet := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hinv : (matrixToCLM M).inverse = matrixToCLM M⁻¹ := ContinuousLinearMap.inverse_eq
    (by rw [← matrixToCLM_mul, Matrix.mul_nonsing_inv M hdet, matrixToCLM_one])
    (by rw [← matrixToCLM_mul, Matrix.nonsing_inv_mul M hdet, matrixToCLM_one])
  rw [← matrixToCLM_apply, ← hinv]

private lemma isUnit_and_inv_norm_of_sub_le_half {n : ℕ}
    {J : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} (hJ : J.IsInvertible) {A : Matrix (Fin n) (Fin n) ℝ}
    {d : ℝ} (hA : ‖matrixToCLM A - J‖ ≤ d) (hd : ‖J.inverse‖ * d ≤ 1 / 2) :
    IsUnit A ∧ (matrixToCLM A).IsInvertible ∧ ‖(matrixToCLM A).inverse‖ ≤ 2 * ‖J.inverse‖ := by
  have hlt : ‖J.inverse‖ * ‖matrixToCLM A - J‖ < 1 :=
    (mul_le_mul_of_nonneg_left hA (norm_nonneg _)).trans_lt (hd.trans_lt (by norm_num))
  have hinv : (matrixToCLM A).IsInvertible := hJ.of_mul_norm_sub_lt le_rfl hlt
  have hhalf : (1 / 2 : ℝ) ≤ 1 - ‖J.inverse‖ * ‖matrixToCLM A - J‖ := by
    have : ‖J.inverse‖ * ‖matrixToCLM A - J‖ ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hA (norm_nonneg _)).trans hd
    linarith
  have hnorm : ‖(matrixToCLM A).inverse‖ ≤ 2 * ‖J.inverse‖ :=
    (hJ.norm_inverse_le_of_mul_norm_sub_lt le_rfl hlt).trans (by
      rw [div_le_iff₀ (sub_pos.mpr hlt)]
      linarith [mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ 2 * ‖J.inverse‖)])
  exact ⟨(isUnit_iff_isInvertible_matrixToCLM _).mpr hinv, hinv, hnorm⟩

private lemma mul_inv_two_add_one_le_half {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r)
    (hle : r ≤ 1 / (2 * (a + 1))) : a * r ≤ 1 / 2 := by
  have h1 : 2 * (a + 1) * r ≤ 1 := by rwa [le_div_iff₀ (by positivity), mul_comm] at hle
  nlinarith only [h1, hr]

private lemma opNorm_diagonal_matrixToCLM_le {n : ℕ} (d : Fin n → ℝ) :
    ‖matrixToCLM (Matrix.diagonal d)‖ ≤ ‖d‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg d) fun v ↦ ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg d) (norm_nonneg v))]
  intro i; simp only [matrixToCLM_apply, Matrix.mulVec_diagonal, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm d i)
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i) (abs_nonneg _) (norm_nonneg d)

private lemma norm_mul_entry_le {n : ℕ} (a b : Fin n → ℝ) : ‖fun i ↦ a i * b i‖ ≤ ‖a‖ * ‖b‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg a) (norm_nonneg b))]
  intro i; simpa [Real.norm_eq_abs, abs_mul] using
    mul_le_mul (norm_le_pi_norm a i) (norm_le_pi_norm b i) (norm_nonneg _) (norm_nonneg a)

private lemma opNorm_sum_sq_pert_sub_le {n : ℕ} {ψ : (Fin n → ℝ) → (Fin n → ℝ)}
    {zStar u v z p : Fin n → ℝ} {L Kψ B cu cv : ℝ}
    (hL : 0 ≤ L) (hKψ : 0 ≤ Kψ) (hcu : 1 ≤ cu) (hp : ‖p‖ ≤ B)
    (hu_le : ‖u - zStar‖ ≤ cu * ‖z - zStar‖) (hv_le : ‖v - zStar‖ ≤ cv * ‖z - zStar‖)
    (hu_one : ‖u - zStar‖ ≤ 1) (hJu_sub : ‖fderiv ℝ ψ u - fderiv ℝ ψ zStar‖ ≤ L * ‖u - zStar‖)
    (hJu_norm : ‖fderiv ℝ ψ u‖ ≤ Kψ) (hJv_sub : ‖fderiv ℝ ψ v - fderiv ℝ ψ zStar‖ ≤ L * ‖v - zStar‖)
    (hJv_norm : ‖fderiv ℝ ψ v‖ ≤ Kψ) (hψu_norm : ‖ψ u‖ ≤ Kψ * ‖u - zStar‖)
    (hK_le : ‖fderiv ℝ ψ zStar‖ ≤ Kψ) :
    ‖matrixToCLM ((Complementarity.jacobianMatrix ψ u) ^ 2 +
        (Complementarity.jacobianMatrix ψ v) ^ 2 +
        Matrix.diagonal (fun i ↦ p i * (ψ u i) ^ 2)) -
        (2 : ℝ) • ((fderiv ℝ ψ zStar).comp (fderiv ℝ ψ zStar))‖ ≤
      (2 * Kψ * L * (cu + cv) + B * Kψ ^ 2 * cu ^ 2) * ‖z - zStar‖ := by
  have hB : 0 ≤ B := (norm_nonneg p).trans hp
  let Jstar := fderiv ℝ ψ zStar; let J2 := (2 : ℝ) • (Jstar.comp Jstar)
  have hsq : ∀ (U V : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)),
      ‖U.comp U - V.comp V‖ ≤ (‖U‖ + ‖V‖) * ‖U - V‖ := fun U V ↦ by
    have hd : U.comp U - V.comp V = (U - V).comp U + V.comp (U - V) := by
      ext x; simp [ContinuousLinearMap.comp_apply]
    rw [hd]; exact (norm_add_le _ _).trans ((add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
      (ContinuousLinearMap.opNorm_comp_le _ _)).trans_eq (by ring))
  have hsplit : matrixToCLM ((Complementarity.jacobianMatrix ψ u) ^ 2 +
        (Complementarity.jacobianMatrix ψ v) ^ 2 +
        Matrix.diagonal (fun i ↦ p i * (ψ u i) ^ 2)) - J2 =
      ((fderiv ℝ ψ u).comp (fderiv ℝ ψ u) - Jstar.comp Jstar) +
      ((fderiv ℝ ψ v).comp (fderiv ℝ ψ v) - Jstar.comp Jstar) +
      matrixToCLM (Matrix.diagonal (fun i ↦ p i * (ψ u i) ^ 2)) := by
    simp only [matrixToCLM_add, matrixToCLM_sq, matrixToCLM_jacobianMatrix, J2,
      two_smul ℝ (Jstar.comp Jstar)]; abel
  have hu_sq : ‖(fderiv ℝ ψ u).comp (fderiv ℝ ψ u) - Jstar.comp Jstar‖ ≤
      2 * Kψ * L * cu * ‖z - zStar‖ := (hsq _ _).trans ((mul_le_mul (add_le_add hJu_norm hK_le)
    (hJu_sub.trans (mul_le_mul_of_nonneg_left hu_le hL)) (norm_nonneg _)
    (add_nonneg hKψ hKψ)).trans_eq (by ring))
  have hv_sq : ‖(fderiv ℝ ψ v).comp (fderiv ℝ ψ v) - Jstar.comp Jstar‖ ≤
      2 * Kψ * L * cv * ‖z - zStar‖ := (hsq _ _).trans ((mul_le_mul (add_le_add hJv_norm hK_le)
    (hJv_sub.trans (mul_le_mul_of_nonneg_left hv_le hL)) (norm_nonneg _)
    (add_nonneg hKψ hKψ)).trans_eq (by ring))
  have hdiag : ‖matrixToCLM (Matrix.diagonal (fun i ↦ p i * (ψ u i) ^ 2))‖ ≤
      B * Kψ ^ 2 * cu ^ 2 * ‖z - zStar‖ := by
    have hmul : ‖fun i ↦ p i * (ψ u i) ^ 2‖ ≤ ‖p‖ * ‖ψ u‖ ^ 2 := by
      simp only [sq]; exact (norm_mul_entry_le p _).trans
        (mul_le_mul_of_nonneg_left (norm_mul_entry_le (ψ u) (ψ u)) (norm_nonneg p))
    have h1 : ‖fun i ↦ p i * (ψ u i) ^ 2‖ ≤ B * (Kψ * ‖u - zStar‖) ^ 2 :=
      hmul.trans (mul_le_mul hp (pow_le_pow_left₀ (norm_nonneg _) hψu_norm 2) (sq_nonneg _) hB)
    exact (opNorm_diagonal_matrixToCLM_le _).trans (h1.trans (((mul_le_mul_of_nonneg_left
      (mul_le_mul (hu_one.trans hcu) hu_le (norm_nonneg _) (by positivity))
      (mul_nonneg hB (sq_nonneg Kψ))).trans_eq' (by ring)).trans_eq (by ring)))
  rw [hsplit]
  have h12 := (norm_add_le _ _).trans (add_le_add hu_sq hv_sq)
  exact ((norm_add_le _ _).trans (add_le_add h12 hdiag)).trans_eq (by ring)

private lemma exists_ball_quadratic_taylor_of_contDiffAt_two {n : ℕ}
    {ψ : (Fin n → ℝ) → (Fin n → ℝ)} {zStar : Fin n → ℝ}
    (hzStar : ψ zStar = 0) (hψ : ContDiffAt ℝ 2 ψ zStar) :
    ∃ r₀ > 0, r₀ ≤ 1 ∧ ∃ L ≥ 0, ∀ u ∈ Metric.ball zStar r₀,
      ‖fderiv ℝ ψ u - fderiv ℝ ψ zStar‖ ≤ L * ‖u - zStar‖ ∧
      ‖ψ u - fderiv ℝ ψ zStar (u - zStar)‖ ≤ L * ‖u - zStar‖ ^ 2 ∧
      ‖ψ u‖ ≤ (‖fderiv ℝ ψ zStar‖ + L) * ‖u - zStar‖ ∧
      ‖fderiv ℝ ψ u‖ ≤ ‖fderiv ℝ ψ zStar‖ + L := by
  obtain ⟨r₁, hr₁, hr₁_diff⟩ := Metric.eventually_nhds_iff.mp
    ((hψ.eventually (by simp)).mono fun _ hu ↦ hu.differentiableAt (by norm_num))
  obtain ⟨L, hL_ev⟩ := (Asymptotics.isBigO_iff).mp
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).isBigO_sub
  let L' : ℝ := max L 0; have hL'_nn : 0 ≤ L' := le_max_right L 0
  obtain ⟨r₂, hr₂, hr₂_bound⟩ := Metric.eventually_nhds_iff.mp hL_ev
  let r₀ : ℝ := min 1 (min r₁ r₂); have hr₀_pos : 0 < r₀ := lt_min one_pos (lt_min hr₁ hr₂)
  refine ⟨r₀, hr₀_pos, min_le_left _ _, L', hL'_nn, fun u hu ↦ ?_⟩
  have hu_dist : dist u zStar < r₀ := Metric.mem_ball.mp hu
  have hu_fderiv : ∀ w ∈ Metric.closedBall zStar ‖u - zStar‖,
      DifferentiableAt ℝ ψ w ∧ ‖fderiv ℝ ψ w - fderiv ℝ ψ zStar‖ ≤ L' * ‖w - zStar‖ := fun w hw ↦ by
    have hw_ball : dist w zStar < r₀ :=
      (Metric.mem_closedBall.mp hw).trans_lt (by simpa [dist_eq_norm] using hu_dist)
    refine ⟨hr₁_diff (hw_ball.trans_le ((min_le_right _ _).trans (min_le_left _ _))), ?_⟩
    simpa [L', Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      (hr₂_bound (hw_ball.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).trans
        (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
  have h1 : ‖fderiv ℝ ψ u - fderiv ℝ ψ zStar‖ ≤ L' * ‖u - zStar‖ :=
    (hu_fderiv u (by simp [Metric.mem_closedBall, dist_eq_norm])).2
  have h2 : ‖ψ u - fderiv ℝ ψ zStar (u - zStar)‖ ≤ L' * ‖u - zStar‖ ^ 2 := by
    have hmvt := (convex_closedBall zStar ‖u - zStar‖).norm_image_sub_le_of_norm_fderiv_le'
      (𝕜 := ℝ) (f := ψ) (φ := fderiv ℝ ψ zStar) (C := L' * ‖u - zStar‖) (y := u)
      (fun w hw ↦ (hu_fderiv w hw).1) (fun w hw ↦ (hu_fderiv w hw).2.trans
        (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hw)
          hL'_nn))
      (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [Metric.mem_closedBall, dist_eq_norm])
    rw [hzStar, sub_zero] at hmvt; exact hmvt.trans_eq (by ring)
  have hu_le_one : ‖u - zStar‖ ≤ 1 := by
    simpa [dist_eq_norm] using (hu_dist.trans_le (min_le_left _ _)).le
  have hsq_le : ‖u - zStar‖ ^ 2 ≤ 1 * ‖u - zStar‖ := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hu_le_one (norm_nonneg _)
  have h3a : ‖ψ u‖ ≤ ‖ψ u - fderiv ℝ ψ zStar (u - zStar)‖ + ‖fderiv ℝ ψ zStar (u - zStar)‖ := by
    simpa only [sub_add_cancel] using
      norm_add_le (ψ u - fderiv ℝ ψ zStar (u - zStar)) (fderiv ℝ ψ zStar (u - zStar))
  have h4a : ‖fderiv ℝ ψ u‖ ≤ ‖fderiv ℝ ψ zStar‖ + ‖fderiv ℝ ψ u - fderiv ℝ ψ zStar‖ := by
    simpa only [add_sub_cancel] using
      norm_add_le (fderiv ℝ ψ zStar) (fderiv ℝ ψ u - fderiv ℝ ψ zStar)
  exact ⟨h1, h2, (h3a.trans (add_le_add (h2.trans (mul_le_mul_of_nonneg_left hsq_le hL'_nn))
    ((fderiv ℝ ψ zStar).le_opNorm _))).trans_eq (by ring),
    (h4a.trans (add_le_add_right (h1.trans (mul_le_mul_of_nonneg_left hu_le_one hL'_nn))
      _)).trans_eq (by ring)⟩

private lemma stage3_w_quadratic_bound {n : ℕ} {ψ : (Fin n → ℝ) → (Fin n → ℝ)}
    {zStar t lam mu z : Fin n → ℝ} {L Kψ M₂ C₃_diff Cx Cy : ℝ}
    (hL : 0 ≤ L) (hKψ : 0 ≤ Kψ) (hM₂ : 0 ≤ M₂) (hC₃ : 0 ≤ C₃_diff) (hCx : 0 ≤ Cx) (hCy : 0 ≤ Cy)
    (hMat3_unit : IsUnit (modifiedNewtonMat3 ψ mu
      (modifiedNewtonX ψ t lam z) (modifiedNewtonY ψ t z)))
    (hA₃_inv_norm : ‖(matrixToCLM (modifiedNewtonMat3 ψ mu
      (modifiedNewtonX ψ t lam z) (modifiedNewtonY ψ t z))).inverse‖ ≤ 2 * M₂)
    (hA₃_sub : ‖matrixToCLM (modifiedNewtonMat3 ψ mu (modifiedNewtonX ψ t lam z)
      (modifiedNewtonY ψ t z)) - (2 : ℝ) • ((fderiv ℝ ψ zStar).comp (fderiv ℝ ψ zStar))‖ ≤
        C₃_diff * ‖z - zStar‖)
    (hx_le : ‖modifiedNewtonX ψ t lam z - zStar‖ ≤ Cx * ‖z - zStar‖)
    (hy_le : ‖modifiedNewtonY ψ t z - zStar‖ ≤ Cy * ‖z - zStar‖)
    (hJx_sub : ‖fderiv ℝ ψ (modifiedNewtonX ψ t lam z) - fderiv ℝ ψ zStar‖ ≤
      L * ‖modifiedNewtonX ψ t lam z - zStar‖)
    (hψx_tay : ‖ψ (modifiedNewtonX ψ t lam z) - fderiv ℝ ψ zStar
      (modifiedNewtonX ψ t lam z - zStar)‖ ≤ L * ‖modifiedNewtonX ψ t lam z - zStar‖ ^ 2)
    (hJx_norm : ‖fderiv ℝ ψ (modifiedNewtonX ψ t lam z)‖ ≤ Kψ)
    (hJy_sub : ‖fderiv ℝ ψ (modifiedNewtonY ψ t z) - fderiv ℝ ψ zStar‖ ≤
      L * ‖modifiedNewtonY ψ t z - zStar‖)
    (hJy_norm : ‖fderiv ℝ ψ (modifiedNewtonY ψ t z)‖ ≤ Kψ) :
    ‖modifiedNewtonW ψ t lam mu z - zStar‖ ≤ 2 * M₂ * (C₃_diff * Cx + 2 * Kψ * L * Cx ^ 2 +
      L * (Cx + Cy) * ‖fderiv ℝ ψ zStar‖ * Cx) * ‖z - zStar‖ ^ 2 := by
  let Jstar := fderiv ℝ ψ zStar; let J2 := (2 : ℝ) • (Jstar.comp Jstar)
  let y := modifiedNewtonY ψ t z; let x := modifiedNewtonX ψ t lam z
  let A₃ := matrixToCLM (modifiedNewtonMat3 ψ mu x y)
  have hA₃_inv : A₃.IsInvertible := (isUnit_iff_isInvertible_matrixToCLM _).mp hMat3_unit
  let v₃ : Fin n → ℝ := A₃ (x - zStar) - (fderiv ℝ ψ x + fderiv ℝ ψ y) (ψ x)
  have hw_eq : modifiedNewtonW ψ t lam mu z - zStar = A₃.inverse v₃ := by
    have hsub : modifiedNewtonW ψ t lam mu z - zStar =
        (x - zStar) - A₃.inverse ((fderiv ℝ ψ x + fderiv ℝ ψ y) (ψ x)) := by
      change (x - (modifiedNewtonMat3 ψ mu x y)⁻¹ *ᵥ
        ((Complementarity.jacobianMatrix ψ x + Complementarity.jacobianMatrix ψ y) *ᵥ ψ x)) -
        zStar = _
      rw [inv_mulVec_eq_inverse_matrixToCLM hMat3_unit, Matrix.add_mulVec,
        Complementarity.jacobianMatrix_mulVec, Complementarity.jacobianMatrix_mulVec]
      simp only [add_apply]; abel
    rw [hsub, ← hA₃_inv.inverse_apply_self (x - zStar), ← map_sub]
  have ht1 : ‖(A₃ - J2) (x - zStar)‖ ≤ C₃_diff * Cx * ‖z - zStar‖ ^ 2 :=
    ((A₃ - J2).le_opNorm _).trans ((mul_le_mul hA₃_sub hx_le (norm_nonneg _)
      (mul_nonneg hC₃ (norm_nonneg _))).trans_eq (by ring))
  have ht2 : ‖(fderiv ℝ ψ x + fderiv ℝ ψ y) (ψ x - Jstar (x - zStar))‖ ≤
      2 * Kψ * L * Cx ^ 2 * ‖z - zStar‖ ^ 2 :=
    ((fderiv ℝ ψ x + fderiv ℝ ψ y).le_opNorm _).trans ((mul_le_mul
      ((norm_add_le _ _).trans (add_le_add hJx_norm hJy_norm))
      (hψx_tay.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx_le 2) hL))
      (norm_nonneg _) (add_nonneg hKψ hKψ)).trans_eq (by ring))
  have ht3 : ‖((fderiv ℝ ψ x - Jstar) + (fderiv ℝ ψ y - Jstar)) (Jstar (x - zStar))‖ ≤
      L * (Cx + Cy) * ‖Jstar‖ * Cx * ‖z - zStar‖ ^ 2 :=
    (((fderiv ℝ ψ x - Jstar) + (fderiv ℝ ψ y - Jstar)).le_opNorm _).trans
      ((mul_le_mul (((norm_add_le _ _).trans (add_le_add hJx_sub hJy_sub)).trans
        (add_le_add (mul_le_mul_of_nonneg_left hx_le hL) (mul_le_mul_of_nonneg_left hy_le hL)))
        ((Jstar.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx_le (norm_nonneg _)))
        (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hv₃_norm : ‖v₃‖ ≤
      (C₃_diff * Cx + 2 * Kψ * L * Cx ^ 2 + L * (Cx + Cy) * ‖Jstar‖ * Cx) * ‖z - zStar‖ ^ 2 := by
    rw [show v₃ = (A₃ - J2) (x - zStar) - (fderiv ℝ ψ x + fderiv ℝ ψ y) (ψ x - Jstar (x - zStar)) -
      ((fderiv ℝ ψ x - Jstar) + (fderiv ℝ ψ y - Jstar)) (Jstar (x - zStar)) by
      simp only [v₃, J2, two_smul ℝ (Jstar.comp Jstar), sub_apply, add_apply,
        ContinuousLinearMap.comp_apply, map_sub]; abel]
    have h12 := (norm_sub_le _ _).trans (add_le_add ht1 ht2)
    exact ((norm_sub_le _ _).trans (add_le_add h12 ht3)).trans_eq (by ring)
  rw [hw_eq]; exact (A₃.inverse.le_opNorm _).trans
    ((mul_le_mul hA₃_inv_norm hv₃_norm (norm_nonneg _) (by positivity)).trans_eq (by ring))

private lemma stage4_step_quartic_bound {n : ℕ} {ψ : (Fin n → ℝ) → (Fin n → ℝ)}
    {zStar t lam mu eta z : Fin n → ℝ} {L Kψ B M₁ C₄_diff Cw r : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hC₄ : 0 ≤ C₄_diff) (hC₄_def : C₄_diff = L + B * Kψ ^ 2)
    (heta : ‖eta‖ ≤ B) (hJinv : (fderiv ℝ ψ zStar).IsInvertible)
    (hM₁_eq : M₁ = ‖(fderiv ℝ ψ zStar).inverse‖)
    (hr_M₁C₄ : M₁ * (C₄_diff * (Cw * r)) ≤ 1 / 2)
    (hw_le : ‖modifiedNewtonW ψ t lam mu z - zStar‖ ≤ Cw * ‖z - zStar‖ ^ 2)
    (hw_le_r : ‖modifiedNewtonW ψ t lam mu z - zStar‖ ≤ Cw * r)
    (hw_one : ‖modifiedNewtonW ψ t lam mu z - zStar‖ ≤ 1)
    (hJw_sub : ‖fderiv ℝ ψ (modifiedNewtonW ψ t lam mu z) - fderiv ℝ ψ zStar‖ ≤
      L * ‖modifiedNewtonW ψ t lam mu z - zStar‖)
    (hψw_tay : ‖ψ (modifiedNewtonW ψ t lam mu z) - fderiv ℝ ψ zStar
      (modifiedNewtonW ψ t lam mu z - zStar)‖ ≤ L * ‖modifiedNewtonW ψ t lam mu z - zStar‖ ^ 2)
    (hψw_norm : ‖ψ (modifiedNewtonW ψ t lam mu z)‖ ≤
      Kψ * ‖modifiedNewtonW ψ t lam mu z - zStar‖) :
    IsUnit (modifiedNewtonMat4 ψ eta (modifiedNewtonW ψ t lam mu z)) ∧
    ‖modifiedNewtonStep ψ t lam mu eta z - zStar‖ ≤
      2 * M₁ * (C₄_diff + L) * Cw ^ 2 * ‖z - zStar‖ ^ 4 := by
  let Jstar := fderiv ℝ ψ zStar; let w := modifiedNewtonW ψ t lam mu z
  let A₄ := matrixToCLM (modifiedNewtonMat4 ψ eta w)
  have hA₄_sub_w : ‖A₄ - Jstar‖ ≤ C₄_diff * ‖w - zStar‖ := by
    have hmul : ‖fun i ↦ eta i * (ψ w i) ^ 2‖ ≤ ‖eta‖ * ‖ψ w‖ ^ 2 := by
      simp only [sq]; exact (norm_mul_entry_le _ _).trans
        (mul_le_mul_of_nonneg_left (norm_mul_entry_le _ _) (norm_nonneg _))
    have h1 : ‖fun i ↦ eta i * (ψ w i) ^ 2‖ ≤ B * (Kψ * ‖w - zStar‖) ^ 2 :=
      hmul.trans (mul_le_mul heta (pow_le_pow_left₀ (norm_nonneg _) hψw_norm 2) (sq_nonneg _) hB)
    have hsq1 : ‖w - zStar‖ ^ 2 ≤ 1 * ‖w - zStar‖ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hw_one (norm_nonneg _)
    have hdiag4 : ‖matrixToCLM (Matrix.diagonal (fun i ↦ eta i * (ψ w i) ^ 2))‖ ≤
        B * Kψ ^ 2 * ‖w - zStar‖ :=
      (opNorm_diagonal_matrixToCLM_le _).trans ((h1.trans_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_left hsq1 (mul_nonneg hB (sq_nonneg Kψ))).trans_eq (by ring)))
    rw [show A₄ - Jstar = (fderiv ℝ ψ w - Jstar) +
      matrixToCLM (Matrix.diagonal (fun i ↦ eta i * (ψ w i) ^ 2)) by
      simp only [A₄, modifiedNewtonMat4_def, matrixToCLM_add, matrixToCLM_jacobianMatrix]; abel]
    exact ((norm_add_le _ _).trans (add_le_add hJw_sub hdiag4)).trans_eq (by rw [hC₄_def]; ring)
  obtain ⟨hMat4_unit, hA₄_inv, hA₄_inv_norm⟩ := isUnit_and_inv_norm_of_sub_le_half hJinv
    (hA₄_sub_w.trans (mul_le_mul_of_nonneg_left hw_le_r hC₄)) (hM₁_eq ▸ hr_M₁C₄)
  refine ⟨hMat4_unit, ?_⟩
  let v₄ : Fin n → ℝ := A₄ (w - zStar) - ψ w
  have hz₁_eq : modifiedNewtonStep ψ t lam mu eta z - zStar = A₄.inverse v₄ := by
    have hsub : modifiedNewtonStep ψ t lam mu eta z - zStar = (w - zStar) - A₄.inverse (ψ w) := by
      change (w - (modifiedNewtonMat4 ψ eta w)⁻¹ *ᵥ ψ w) - zStar = _
      rw [inv_mulVec_eq_inverse_matrixToCLM hMat4_unit]; abel
    rw [hsub, ← hA₄_inv.inverse_apply_self (w - zStar), ← map_sub]
  have hv₄_norm : ‖v₄‖ ≤ (C₄_diff + L) * (Cw * ‖z - zStar‖ ^ 2) ^ 2 := by
    have h1 : ‖v₄‖ ≤ (C₄_diff + L) * ‖w - zStar‖ ^ 2 := by
      rw [show v₄ = (A₄ - Jstar) (w - zStar) - (ψ w - Jstar (w - zStar)) by
        simp only [v₄, sub_apply]; abel]
      exact (norm_sub_le _ _).trans ((add_le_add (((A₄ - Jstar).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hA₄_sub_w (norm_nonneg _))) hψw_tay).trans_eq (by ring))
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw_le 2)
      (add_nonneg hC₄ hL))
  have hM₁ : 0 ≤ M₁ := hM₁_eq ▸ norm_nonneg _
  rw [hz₁_eq]; exact (A₄.inverse.le_opNorm _).trans ((mul_le_mul (hM₁_eq ▸ hA₄_inv_norm) hv₄_norm
    (norm_nonneg _) (by positivity)).trans_eq (by ring))

/-- **Local ball invertibility and quartic convergence estimate** for the four-stage modified Newton
step (`arXiv:2209.07966`, Theorem 3.2 repaired): at any root `ψ zStar = 0` where `ψ` is `C²` at
`zStar` and `Complementarity.jacobianMatrix ψ zStar` is invertible, there exist `r > 0` and
`C ≥ 0` such that on `Metric.ball zStar r`, for all parameter vectors bounded by `B`, all four
step matrices are invertible and
`‖modifiedNewtonStep ψ t lam mu eta z - zStar‖ ≤ C * ‖z - zStar‖ ^ 4`. -/
theorem exists_ball_modifiedNewton_isUnit_and_quartic_bound {n : ℕ}
    {ψ : (Fin n → ℝ) → (Fin n → ℝ)} {zStar : Fin n → ℝ}
    (hzStar : ψ zStar = 0) (hψ : ContDiffAt ℝ 2 ψ zStar)
    (hJ : IsUnit (Complementarity.jacobianMatrix ψ zStar))
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ r > 0, ∃ C ≥ 0, ∀ z ∈ Metric.ball zStar r, ∀ t lam mu eta : Fin n → ℝ,
      ‖t‖ ≤ B → ‖lam‖ ≤ B → ‖mu‖ ≤ B → ‖eta‖ ≤ B →
      let y := modifiedNewtonY ψ t z; let x := modifiedNewtonX ψ t lam z
      let w := modifiedNewtonW ψ t lam mu z
      IsUnit (modifiedNewtonMat1 ψ t z) ∧ IsUnit (modifiedNewtonMat2 ψ lam z y) ∧
      IsUnit (modifiedNewtonMat3 ψ mu x y) ∧ IsUnit (modifiedNewtonMat4 ψ eta w) ∧
      ‖modifiedNewtonStep ψ t lam mu eta z - zStar‖ ≤ C * ‖z - zStar‖ ^ 4 := by
  let Jstar := fderiv ℝ ψ zStar
  have hJinv : Jstar.IsInvertible := by
    dsimp only [Jstar]; rw [← matrixToCLM_jacobianMatrix ψ zStar]
    exact (isUnit_iff_isInvertible_matrixToCLM _).mp hJ
  let J2 := (2 : ℝ) • (Jstar.comp Jstar)
  have hJ2inv : J2.IsInvertible := ContinuousLinearMap.IsInvertible.of_inverse
    (g := (1 / 2 : ℝ) • (Jstar.inverse.comp Jstar.inverse))
    (by ext v; simp [J2, hJinv.self_apply_inverse, smul_smul])
    (by ext v; simp [J2, hJinv.inverse_apply_self, smul_smul])
  obtain ⟨r₀, hr₀_pos, hr₀_le_one, L, hL_nn, htaylor⟩ :=
    exists_ball_quadratic_taylor_of_contDiffAt_two hzStar hψ
  let M₁ := ‖Jstar.inverse‖; let M₂ := ‖J2.inverse‖; let K := ‖Jstar‖; let Kψ := K + L
  have hM₁_nn : 0 ≤ M₁ := norm_nonneg _; have hKψ_nn : 0 ≤ Kψ := add_nonneg (norm_nonneg _) hL_nn
  let C₁_diff := L + B * Kψ; let Cy := 1 + M₁ * Kψ
  let C₂_diff := 2 * Kψ * L * (1 + Cy) + B * Kψ ^ 2 * 1 ^ 2
  let Cx := 1 + 2 * M₂ * Kψ * Kψ; let C₃_diff := 2 * Kψ * L * (Cx + Cy) + B * Kψ ^ 2 * Cx ^ 2
  let Cw := 2 * M₂ * (C₃_diff * Cx + 2 * Kψ * L * Cx ^ 2 + L * (Cx + Cy) * K * Cx)
  let C₄_diff := L + B * Kψ ^ 2; let C := 2 * M₁ * (C₄_diff + L) * Cw ^ 2
  have hC₁_nn : 0 ≤ C₁_diff := by positivity
  have hCy_ge : 1 ≤ Cy := le_add_of_nonneg_right (mul_nonneg hM₁_nn hKψ_nn)
  have hC₂_nn : 0 ≤ C₂_diff := by positivity
  have hCx_ge : 1 ≤ Cx := le_add_of_nonneg_right (by positivity)
  have hC₃_nn : 0 ≤ C₃_diff := by positivity
  have hC₄_nn : 0 ≤ C₄_diff := by positivity
  let R := max Cy (max Cx (Cw + 1))
  let D := max (M₁ * C₁_diff) (max (M₂ * C₂_diff) (max (M₂ * C₃_diff) (M₁ * C₄_diff * Cw)))
  have hR_pos : 0 < R := lt_of_lt_of_le (by linarith only [hCy_ge]) (le_max_left _ _)
  have hD_nn : 0 ≤ D := le_trans (mul_nonneg hM₁_nn hC₁_nn) (le_max_left _ _)
  let r := min (r₀ / R) (1 / (2 * (D + 1)))
  have hr_pos : 0 < r := lt_min (div_pos hr₀_pos hR_pos) (by positivity)
  have hr_le_r₀ : r ≤ r₀ := (min_le_left _ _).trans ((div_le_div_of_nonneg_left hr₀_pos.le
    zero_lt_one (hCy_ge.trans (le_max_left _ _))).trans_eq (div_one r₀))
  have hRr : R * r ≤ r₀ := by
    have h := min_le_left (r₀ / R) (1 / (2 * (D + 1))); rwa [le_div_iff₀ hR_pos, mul_comm] at h
  have hDr : D * r ≤ 1 / 2 := mul_inv_two_add_one_le_half hD_nn hr_pos (min_le_right _ _)
  refine ⟨r, hr_pos, C, by positivity, fun z hz t lam mu eta ht hlam hmu heta ↦ ?_⟩
  have hz_dist : ‖z - zStar‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hz_le_one : ‖z - zStar‖ ≤ 1 := hz_dist.le.trans (hr_le_r₀.trans hr₀_le_one)
  obtain ⟨hJz_sub, _, hψz_norm, hJz_norm⟩ := htaylor z (by
    simpa [Metric.mem_ball, dist_eq_norm] using hz_dist.trans_le hr_le_r₀)
  have hA₁_sub : ‖matrixToCLM (modifiedNewtonMat1 ψ t z) - Jstar‖ ≤ C₁_diff * r := by
    rw [show matrixToCLM (modifiedNewtonMat1 ψ t z) - Jstar =
      (fderiv ℝ ψ z - Jstar) + matrixToCLM (Matrix.diagonal (fun i ↦ t i * ψ z i)) by
      simp only [modifiedNewtonMat1_def, matrixToCLM_add, matrixToCLM_jacobianMatrix]; abel]
    have hd : ‖matrixToCLM (Matrix.diagonal (fun i ↦ t i * ψ z i))‖ ≤ B * (Kψ * ‖z - zStar‖) :=
      (opNorm_diagonal_matrixToCLM_le _).trans ((norm_mul_entry_le _ _).trans
        (mul_le_mul ht hψz_norm (norm_nonneg _) hB))
    exact (((norm_add_le _ _).trans (add_le_add hJz_sub hd)).trans_eq
      (by simp only [C₁_diff]; ring)).trans (mul_le_mul_of_nonneg_left hz_dist.le hC₁_nn)
  obtain ⟨hMat1_unit, _, hA₁_inv_norm⟩ := isUnit_and_inv_norm_of_sub_le_half hJinv hA₁_sub
    (by rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hr_pos.le).trans hDr)
  let y := modifiedNewtonY ψ t z
  have hy_norm : ‖y - zStar‖ ≤ Cy * ‖z - zStar‖ := by
    have hy_eq : y - zStar = (z - zStar) - (1 / 2 : ℝ) •
        (matrixToCLM (modifiedNewtonMat1 ψ t z)).inverse (ψ z) := by
      change (z - (1 / 2 : ℝ) • ((modifiedNewtonMat1 ψ t z)⁻¹ *ᵥ ψ z)) - zStar = _
      rw [inv_mulVec_eq_inverse_matrixToCLM hMat1_unit]; abel
    have h1 : ‖(1 / 2 : ℝ) • (matrixToCLM (modifiedNewtonMat1 ψ t z)).inverse (ψ z)‖ ≤
        (1 / 2 : ℝ) * ((2 * M₁) * (Kψ * ‖z - zStar‖)) := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hA₁_inv_norm hψz_norm (norm_nonneg _) (by positivity))) (by norm_num)
    rw [hy_eq]; exact ((norm_sub_le _ _).trans (add_le_add_right h1 _)).trans_eq
      (by simp only [Cy]; ring)
  have hy_r₀ : y ∈ Metric.ball zStar r₀ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hy_norm.trans_lt (mul_lt_mul_of_pos_left hz_dist (by linarith only [hCy_ge]))).trans_le
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) hr_pos.le).trans hRr)
  obtain ⟨hJy_sub, _, _, hJy_norm⟩ := htaylor y hy_r₀
  have hA₂_sub : ‖matrixToCLM (modifiedNewtonMat2 ψ lam z y) - J2‖ ≤ C₂_diff * r :=
    (opNorm_sum_sq_pert_sub_le hL_nn hKψ_nn le_rfl hlam (by simp) hy_norm hz_le_one hJz_sub
      hJz_norm hJy_sub hJy_norm hψz_norm (le_add_of_nonneg_right hL_nn)).trans
      (mul_le_mul_of_nonneg_left hz_dist.le hC₂_nn)
  obtain ⟨hMat2_unit, _, hA₂_inv_norm⟩ := isUnit_and_inv_norm_of_sub_le_half hJ2inv hA₂_sub
    (by rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans
      (le_max_right _ _)) hr_pos.le).trans hDr)
  let x := modifiedNewtonX ψ t lam z
  have hx_norm : ‖x - zStar‖ ≤ Cx * ‖z - zStar‖ := by
    let A₂ := matrixToCLM (modifiedNewtonMat2 ψ lam z y)
    have hx_eq : x - zStar = (z - zStar) - (1 / 2 : ℝ) •
        A₂.inverse ((fderiv ℝ ψ z + fderiv ℝ ψ y) (ψ z)) := by
      change (z - (1 / 2 : ℝ) • ((modifiedNewtonMat2 ψ lam z y)⁻¹ *ᵥ
        ((Complementarity.jacobianMatrix ψ z + Complementarity.jacobianMatrix ψ y) *ᵥ ψ z))) -
        zStar = _
      rw [inv_mulVec_eq_inverse_matrixToCLM hMat2_unit, Matrix.add_mulVec,
        Complementarity.jacobianMatrix_mulVec, Complementarity.jacobianMatrix_mulVec]
      simp only [add_apply]; abel
    have h1 : ‖(1 / 2 : ℝ) • A₂.inverse ((fderiv ℝ ψ z + fderiv ℝ ψ y) (ψ z))‖ ≤
        (1 / 2 : ℝ) * ((2 * M₂) * ((Kψ + Kψ) * (Kψ * ‖z - zStar‖))) := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left ((A₂.inverse.le_opNorm _).trans
        (mul_le_mul hA₂_inv_norm (((fderiv ℝ ψ z + fderiv ℝ ψ y).le_opNorm _).trans
          (mul_le_mul ((norm_add_le _ _).trans (add_le_add hJz_norm hJy_norm)) hψz_norm
            (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity))) (by norm_num)
    rw [hx_eq]; exact ((norm_sub_le _ _).trans (add_le_add_right h1 _)).trans_eq
      (by simp only [Cx]; ring)
  have hx_r₀ : x ∈ Metric.ball zStar r₀ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hx_norm.trans_lt (mul_lt_mul_of_pos_left hz_dist (by linarith only [hCx_ge]))).trans_le
      ((mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        hr_pos.le).trans hRr)
  have hx_le_one : ‖x - zStar‖ ≤ 1 :=
    (by simpa [Metric.mem_ball, dist_eq_norm] using hx_r₀ : ‖x - zStar‖ < r₀).le.trans hr₀_le_one
  obtain ⟨hJx_sub, hψx_tay, hψx_norm, hJx_norm⟩ := htaylor x hx_r₀
  have hA₃_sub_z : ‖matrixToCLM (modifiedNewtonMat3 ψ mu x y) - J2‖ ≤ C₃_diff * ‖z - zStar‖ :=
    opNorm_sum_sq_pert_sub_le hL_nn hKψ_nn hCx_ge hmu hx_norm hy_norm hx_le_one hJx_sub hJx_norm
      hJy_sub hJy_norm hψx_norm (le_add_of_nonneg_right hL_nn)
  obtain ⟨hMat3_unit, _, hA₃_inv_norm⟩ := isUnit_and_inv_norm_of_sub_le_half hJ2inv
    (hA₃_sub_z.trans (mul_le_mul_of_nonneg_left hz_dist.le hC₃_nn))
    (by rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))) hr_pos.le).trans hDr)
  let w := modifiedNewtonW ψ t lam mu z
  have hw_norm : ‖w - zStar‖ ≤ Cw * ‖z - zStar‖ ^ 2 :=
    stage3_w_quadratic_bound hL_nn hKψ_nn (norm_nonneg _) hC₃_nn (by linarith only [hCx_ge])
      (by linarith only [hCy_ge]) hMat3_unit hA₃_inv_norm hA₃_sub_z hx_norm hy_norm hJx_sub
      hψx_tay hJx_norm hJy_sub hJy_norm
  have hw_le_Cw_r : ‖w - zStar‖ ≤ Cw * r := hw_norm.trans (mul_le_mul_of_nonneg_left (by
    rw [sq]; exact (mul_le_mul hz_le_one hz_dist.le (norm_nonneg _) zero_le_one).trans_eq
      (one_mul r)) (by positivity))
  have hw_r₀ : w ∈ Metric.ball zStar r₀ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hw_le_Cw_r.trans_lt (by linarith only [hr_pos])).trans_le
      ((mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        hr_pos.le).trans hRr)
  have hw_le_one : ‖w - zStar‖ ≤ 1 :=
    (by simpa [Metric.mem_ball, dist_eq_norm] using hw_r₀ : ‖w - zStar‖ < r₀).le.trans hr₀_le_one
  obtain ⟨hJw_sub, hψw_tay, hψw_norm, _⟩ := htaylor w hw_r₀
  obtain ⟨hMat4_unit, hstep_bound⟩ := stage4_step_quartic_bound hL_nn hB hC₄_nn rfl heta hJinv rfl
    (by rw [← mul_assoc, ← mul_assoc]; exact (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))) hr_pos.le).trans hDr)
    hw_norm hw_le_Cw_r hw_le_one hJw_sub hψw_tay hψw_norm
  exact ⟨hMat1_unit, hMat2_unit, hMat3_unit, hMat4_unit, hstep_bound⟩

private lemma quartic_step_contraction_of_ball_bound {n : ℕ}
    {ψ : (Fin n → ℝ) → (Fin n → ℝ)} {zStar : Fin n → ℝ}
    {t lam mu eta : ℕ → Fin n → ℝ} {r δ C : ℝ}
    (hδ_r : δ ≤ r) (hδ_one : δ ≤ 1) (hC_nn : 0 ≤ C) (hCδ : C * δ ≤ 1 / 2)
    (hball : ∀ k z, z ∈ Metric.ball zStar r →
      let y := modifiedNewtonY ψ (t k) z; let x := modifiedNewtonX ψ (t k) (lam k) z
      let w := modifiedNewtonW ψ (t k) (lam k) (mu k) z
      IsUnit (modifiedNewtonMat1 ψ (t k) z) ∧ IsUnit (modifiedNewtonMat2 ψ (lam k) z y) ∧
      IsUnit (modifiedNewtonMat3 ψ (mu k) x y) ∧ IsUnit (modifiedNewtonMat4 ψ (eta k) w) ∧
      ‖modifiedNewtonStep ψ (t k) (lam k) (mu k) (eta k) z - zStar‖ ≤ C * ‖z - zStar‖ ^ 4)
    {z₀ : Fin n → ℝ} (hz₀ : z₀ ∈ Metric.ball zStar δ) :
    (let z := modifiedNewtonSeq ψ t lam mu eta z₀
    (∀ k, z k ∈ Metric.ball zStar δ ∧ IsUnit (modifiedNewtonMat1 ψ (t k) (z k)) ∧
      IsUnit (modifiedNewtonMat2 ψ (lam k) (z k) (modifiedNewtonY ψ (t k) (z k))) ∧
      IsUnit (modifiedNewtonMat3 ψ (mu k)
        (modifiedNewtonX ψ (t k) (lam k) (z k)) (modifiedNewtonY ψ (t k) (z k))) ∧
      IsUnit (modifiedNewtonMat4 ψ (eta k) (modifiedNewtonW ψ (t k) (lam k) (mu k) (z k)))) ∧
    (∀ k, ‖z (k + 1) - zStar‖ ≤ C * ‖z k - zStar‖ ^ 4) ∧
    Filter.Tendsto z Filter.atTop (𝓝 zStar) ∧ ConvergesQSuperlinearlyTo z zStar) := by
  intro z
  have hδ_pos : 0 < δ := (norm_nonneg (z₀ - zStar)).trans_lt
    (by simpa [Metric.mem_ball, dist_eq_norm] using hz₀)
  have hlin_of_mem : ∀ k, z k ∈ Metric.ball zStar δ →
      ‖z (k + 1) - zStar‖ ≤ C * ‖z k - zStar‖ ^ 4 ∧
      ‖z (k + 1) - zStar‖ ≤ (1 / 2 : ℝ) * ‖z k - zStar‖ := fun k hk ↦ by
    have hstep : ‖z (k + 1) - zStar‖ ≤ C * ‖z k - zStar‖ ^ 4 := by
      simpa only [z, modifiedNewtonSeq_succ] using
        (hball k (z k) (Metric.ball_subset_ball hδ_r hk)).2.2.2.2
    have hzk_dist : ‖z k - zStar‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hk
    have hzk_le_one : ‖z k - zStar‖ ≤ 1 := hzk_dist.le.trans hδ_one
    refine ⟨hstep, hstep.trans ?_⟩
    calc C * ‖z k - zStar‖ ^ 4 = C * ‖z k - zStar‖ ^ 3 * ‖z k - zStar‖ := by ring
      _ ≤ (C * δ) * ‖z k - zStar‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (((pow_le_pow_of_le_one (norm_nonneg _) hzk_le_one (by norm_num)).trans_eq
            (pow_one _)).trans hzk_dist.le) hC_nn) (norm_nonneg _)
      _ ≤ (1 / 2 : ℝ) * ‖z k - zStar‖ := mul_le_mul_of_nonneg_right hCδ (norm_nonneg _)
  have hmem : ∀ k, z k ∈ Metric.ball zStar δ := fun k ↦ by
    induction k with
    | zero => simpa [z] using hz₀
    | succ k ih =>
      have hzk_dist : ‖z k - zStar‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using ih
      rw [Metric.mem_ball, dist_eq_norm]
      exact (hlin_of_mem k ih).2.trans_lt
        ((mul_lt_mul_of_pos_left hzk_dist (by norm_num)).trans (by linarith only [hδ_pos]))
  have hunit_quartic : ∀ k, (z k ∈ Metric.ball zStar δ ∧ IsUnit (modifiedNewtonMat1 ψ (t k) (z k)) ∧
        IsUnit (modifiedNewtonMat2 ψ (lam k) (z k) (modifiedNewtonY ψ (t k) (z k))) ∧
        IsUnit (modifiedNewtonMat3 ψ (mu k)
          (modifiedNewtonX ψ (t k) (lam k) (z k)) (modifiedNewtonY ψ (t k) (z k))) ∧
        IsUnit (modifiedNewtonMat4 ψ (eta k) (modifiedNewtonW ψ (t k) (lam k) (mu k) (z k)))) ∧
      ‖z (k + 1) - zStar‖ ≤ C * ‖z k - zStar‖ ^ 4 := fun k ↦ by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hball k (z k) (Metric.ball_subset_ball hδ_r (hmem k))
    exact ⟨⟨hmem k, h1, h2, h3, h4⟩, by simpa only [z, modifiedNewtonSeq_succ] using h5⟩
  have hlim : Filter.Tendsto z Filter.atTop (𝓝 zStar) := ConvergesQLinearlyTo.tendsto
    (⟨by norm_num, by norm_num, Filter.Eventually.of_forall fun k ↦ by
      simpa only [dist_eq_norm] using (hlin_of_mem k (hmem k)).2⟩ :
        ConvergesQLinearlyTo z zStar (1 / 2))
  refine ⟨fun k ↦ (hunit_quartic k).1, fun k ↦ (hunit_quartic k).2, hlim,
    convergesQSuperlinearlyTo_of_eventually_le_mul_sq (C := C) hlim
      (Filter.Eventually.of_forall fun k ↦ ?_)⟩
  have hzk_le_one : ‖z k - zStar‖ ≤ 1 :=
    (by simpa [Metric.mem_ball, dist_eq_norm] using hmem k : ‖z k - zStar‖ < δ).le.trans hδ_one
  rw [dist_eq_norm, dist_eq_norm]
  exact (hunit_quartic k).2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (norm_nonneg _) hzk_le_one (by norm_num)) hC_nn)

/-- **Sharp repaired Theorem 3.2 (local quartic convergence)**: if `ψ zStar = 0`, `ψ` is `C²` at
`zStar`, `Complementarity.jacobianMatrix ψ zStar` is invertible, and parameter sequences
`t, lam, mu, eta` are uniformly bounded by `B`, then there exist `δ > 0` and `C ≥ 0` such that
every sequence starting in `Metric.ball zStar δ` remains in the ball with all four step matrices
invertible, satisfies the quartic error bound `‖z (k + 1) - zStar‖ ≤ C * ‖z k - zStar‖ ^ 4`, and
converges Q-superlinearly to `zStar`. -/
theorem modifiedNewtonSeq_quartic_convergence {n : ℕ}
    {ψ : (Fin n → ℝ) → (Fin n → ℝ)} {zStar : Fin n → ℝ}
    (hzStar : ψ zStar = 0) (hψ : ContDiffAt ℝ 2 ψ zStar)
    (hJ : IsUnit (Complementarity.jacobianMatrix ψ zStar))
    {t lam mu eta : ℕ → Fin n → ℝ} {B : ℝ}
    (hB : ∀ k, ‖t k‖ ≤ B ∧ ‖lam k‖ ≤ B ∧ ‖mu k‖ ≤ B ∧ ‖eta k‖ ≤ B) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ z₀ ∈ Metric.ball zStar δ,
      (let z := modifiedNewtonSeq ψ t lam mu eta z₀
      (∀ k, z k ∈ Metric.ball zStar δ ∧ IsUnit (modifiedNewtonMat1 ψ (t k) (z k)) ∧
        IsUnit (modifiedNewtonMat2 ψ (lam k) (z k) (modifiedNewtonY ψ (t k) (z k))) ∧
        IsUnit (modifiedNewtonMat3 ψ (mu k)
          (modifiedNewtonX ψ (t k) (lam k) (z k)) (modifiedNewtonY ψ (t k) (z k))) ∧
        IsUnit (modifiedNewtonMat4 ψ (eta k)
          (modifiedNewtonW ψ (t k) (lam k) (mu k) (z k)))) ∧
      (∀ k, ‖z (k + 1) - zStar‖ ≤ C * ‖z k - zStar‖ ^ 4) ∧
      Filter.Tendsto z Filter.atTop (𝓝 zStar) ∧ ConvergesQSuperlinearlyTo z zStar) := by
  have hB0 : 0 ≤ B := (norm_nonneg (t 0)).trans (hB 0).1
  obtain ⟨r, hr_pos, C, hC_nn, hball⟩ :=
    exists_ball_modifiedNewton_isUnit_and_quartic_bound hzStar hψ hJ hB0
  let δ : ℝ := min r (min 1 (1 / (2 * (C + 1))))
  have hδ_pos : 0 < δ := lt_min hr_pos (lt_min one_pos (by positivity))
  refine ⟨δ, hδ_pos, C, hC_nn, fun z₀ hz₀ ↦ quartic_step_contraction_of_ball_bound (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) hC_nn (mul_inv_two_add_one_le_half hC_nn hδ_pos
      ((min_le_right _ _).trans (min_le_right _ _)))
    (fun k z hz ↦ hball z hz (t k) (lam k) (mu k) (eta k)
      (hB k).1 (hB k).2.1 (hB k).2.2.1 (hB k).2.2.2) hz₀⟩

/-- **Open `C³` neighborhood corollary** matching the `ContDiffOn ℝ 3 ψ N` setup of
Theorem 3.2 (`arXiv:2209.07966`). -/
theorem modifiedNewtonSeq_quartic_convergence_contDiffOn_three {n : ℕ}
    {ψ : (Fin n → ℝ) → (Fin n → ℝ)} {N : Set (Fin n → ℝ)} {zStar : Fin n → ℝ}
    (hN : IsOpen N) (hzStarN : zStar ∈ N) (hψ : ContDiffOn ℝ 3 ψ N) (hzStar : ψ zStar = 0)
    (hJ : IsUnit (Complementarity.jacobianMatrix ψ zStar)) {t lam mu eta : ℕ → Fin n → ℝ} {B : ℝ}
    (hB : ∀ k, ‖t k‖ ≤ B ∧ ‖lam k‖ ≤ B ∧ ‖mu k‖ ≤ B ∧ ‖eta k‖ ≤ B) :
    ∃ δ > 0, Metric.ball zStar δ ⊆ N ∧ ∃ C ≥ 0, ∀ z₀ ∈ Metric.ball zStar δ,
      (let z := modifiedNewtonSeq ψ t lam mu eta z₀
      (∀ k, z k ∈ Metric.ball zStar δ ∧ IsUnit (modifiedNewtonMat1 ψ (t k) (z k)) ∧
        IsUnit (modifiedNewtonMat2 ψ (lam k) (z k) (modifiedNewtonY ψ (t k) (z k))) ∧
        IsUnit (modifiedNewtonMat3 ψ (mu k)
          (modifiedNewtonX ψ (t k) (lam k) (z k)) (modifiedNewtonY ψ (t k) (z k))) ∧
        IsUnit (modifiedNewtonMat4 ψ (eta k)
          (modifiedNewtonW ψ (t k) (lam k) (mu k) (z k)))) ∧
      (∀ k, ‖z (k + 1) - zStar‖ ≤ C * ‖z k - zStar‖ ^ 4) ∧
      Filter.Tendsto z Filter.atTop (𝓝 zStar) ∧ ConvergesQSuperlinearlyTo z zStar) := by
  have hB0 : 0 ≤ B := (norm_nonneg (t 0)).trans (hB 0).1
  have hψ2 : ContDiffAt ℝ 2 ψ zStar := (hψ.contDiffAt (hN.mem_nhds hzStarN)).of_le (by norm_num)
  obtain ⟨rN, hrN_pos, hrN_sub⟩ := Metric.isOpen_iff.mp hN zStar hzStarN
  obtain ⟨r, hr_pos, C, hC_nn, hball⟩ :=
    exists_ball_modifiedNewton_isUnit_and_quartic_bound hzStar hψ2 hJ hB0
  let δ : ℝ := min r (min rN (min 1 (1 / (2 * (C + 1)))))
  have hδ_pos : 0 < δ := lt_min hr_pos (lt_min hrN_pos (lt_min one_pos (by positivity)))
  refine ⟨δ, hδ_pos, (Metric.ball_subset_ball ((min_le_right _ _).trans
    (min_le_left _ _))).trans hrN_sub, C, hC_nn, fun z₀ hz₀ ↦
      quartic_step_contraction_of_ball_bound (min_le_left _ _)
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hC_nn
        (mul_inv_two_add_one_le_half hC_nn hδ_pos ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _))))
        (fun k z hz ↦ hball z hz (t k) (lam k) (mu k) (eta k)
          (hB k).1 (hB k).2.1 (hB k).2.2.1 (hB k).2.2.2) hz₀⟩

private noncomputable def canonicalSignState {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ))
    (z₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => z₀
  | k + 1 =>
    let z := canonicalSignState ψ z₀ k
    let t : Fin n → ℝ := fun i ↦
      Real.sign (ψ z i) * Real.sign (Complementarity.jacobianMatrix ψ z i i)
    let lam : Fin n → ℝ := fun i ↦ Real.sign (Complementarity.jacobianMatrix ψ z i i)
    let mu : Fin n → ℝ := fun i ↦ Real.sign (Complementarity.jacobianMatrix ψ
      (modifiedNewtonX ψ t lam z) i i)
    let eta : Fin n → ℝ := fun i ↦ Real.sign (Complementarity.jacobianMatrix ψ
      (modifiedNewtonW ψ t lam mu z) i i)
    modifiedNewtonStep ψ t lam mu eta z

private lemma abs_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> rw [h] <;> norm_num

private lemma sign_sign_eq (r : ℝ) : Real.sign (Real.sign r) = Real.sign r := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [Real.sign_of_neg h, Real.sign_of_neg (by norm_num)]
  · simp
  · rw [Real.sign_of_pos h, Real.sign_one]

private lemma sign_mul_pos {a p : ℝ} (hp : 0 < p) : Real.sign (a * p) = Real.sign a := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_neg_of_pos h hp)]
  · simp
  · rw [Real.sign_of_pos h, Real.sign_of_pos (mul_pos h hp)]

/-- **Canonical bounded sign-rule instantiation**: at any nonsingular `C²` root `zStar` of `ψ`,
there exist `δ > 0` and `C ≥ 0` such that every starting point `z₀ ∈ Metric.ball zStar δ` admits
parameter sequences `t, lam, mu, eta` bounded in norm by `1` whose iterates satisfy all
step-matrix invertibility, quartic convergence, Q-superlinear convergence, and sign-rule conditions
(for `lam, mu, eta` unconditionally, and for `t` on every coordinate with `ψ (z k) i ≠ 0` or
`jacobianMatrix ψ (z k) i i = 0`). -/
theorem modifiedNewtonSeq_quartic_convergence_canonicalSign {n : ℕ}
    {ψ : (Fin n → ℝ) → (Fin n → ℝ)} {zStar : Fin n → ℝ}
    (hzStar : ψ zStar = 0) (hψ : ContDiffAt ℝ 2 ψ zStar)
    (hJ : IsUnit (Complementarity.jacobianMatrix ψ zStar)) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ z₀ ∈ Metric.ball zStar δ,
      ∃ t lam mu eta : ℕ → Fin n → ℝ,
        (∀ k, ‖t k‖ ≤ 1 ∧ ‖lam k‖ ≤ 1 ∧ ‖mu k‖ ≤ 1 ∧ ‖eta k‖ ≤ 1) ∧
        (let z := modifiedNewtonSeq ψ t lam mu eta z₀
        (∀ k, z k ∈ Metric.ball zStar δ ∧ IsUnit (modifiedNewtonMat1 ψ (t k) (z k)) ∧
          IsUnit (modifiedNewtonMat2 ψ (lam k) (z k) (modifiedNewtonY ψ (t k) (z k))) ∧
          IsUnit (modifiedNewtonMat3 ψ (mu k)
            (modifiedNewtonX ψ (t k) (lam k) (z k)) (modifiedNewtonY ψ (t k) (z k))) ∧
          IsUnit (modifiedNewtonMat4 ψ (eta k)
            (modifiedNewtonW ψ (t k) (lam k) (mu k) (z k)))) ∧
        (∀ k, ‖z (k + 1) - zStar‖ ≤ C * ‖z k - zStar‖ ^ 4) ∧
        Filter.Tendsto z Filter.atTop (𝓝 zStar) ∧ ConvergesQSuperlinearlyTo z zStar ∧
        (∀ k i, (ψ (z k) i ≠ 0 ∨ Complementarity.jacobianMatrix ψ (z k) i i = 0 →
            Real.sign (t k i * ψ (z k) i) =
              Real.sign (Complementarity.jacobianMatrix ψ (z k) i i)) ∧
          Real.sign (lam k i) = Real.sign (Complementarity.jacobianMatrix ψ (z k) i i) ∧
          Real.sign (mu k i) = Real.sign (Complementarity.jacobianMatrix ψ
            (modifiedNewtonX ψ (t k) (lam k) (z k)) i i) ∧
          Real.sign (eta k i) = Real.sign (Complementarity.jacobianMatrix ψ
            (modifiedNewtonW ψ (t k) (lam k) (mu k) (z k)) i i)) ∧
        (∀ k, (∀ i, ψ (z k) i ≠ 0) →
          ModifiedNewtonSignRules ψ (t k) (lam k) (mu k) (eta k) (z k))) := by
  obtain ⟨r, hr_pos, C, hC_nn, hball⟩ :=
    exists_ball_modifiedNewton_isUnit_and_quartic_bound hzStar hψ hJ zero_le_one
  let δ : ℝ := min r (min 1 (1 / (2 * (C + 1))))
  have hδ_pos : 0 < δ := lt_min hr_pos (lt_min one_pos (by positivity))
  refine ⟨δ, hδ_pos, C, hC_nn, fun z₀ hz₀ ↦ ?_⟩
  let t : ℕ → Fin n → ℝ := fun k i ↦ let z := canonicalSignState ψ z₀ k
    Real.sign (ψ z i) * Real.sign (Complementarity.jacobianMatrix ψ z i i)
  let lam : ℕ → Fin n → ℝ := fun k i ↦
    Real.sign (Complementarity.jacobianMatrix ψ (canonicalSignState ψ z₀ k) i i)
  let mu : ℕ → Fin n → ℝ := fun k i ↦ Real.sign (Complementarity.jacobianMatrix ψ
    (modifiedNewtonX ψ (t k) (lam k) (canonicalSignState ψ z₀ k)) i i)
  let eta : ℕ → Fin n → ℝ := fun k i ↦ Real.sign (Complementarity.jacobianMatrix ψ
    (modifiedNewtonW ψ (t k) (lam k) (mu k) (canonicalSignState ψ z₀ k)) i i)
  have hnorms : ∀ k, ‖t k‖ ≤ 1 ∧ ‖lam k‖ ≤ 1 ∧ ‖mu k‖ ≤ 1 ∧ ‖eta k‖ ≤ 1 := fun k ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [pi_norm_le_iff_of_nonneg zero_le_one] <;> intro i
    · simpa [t, Real.norm_eq_abs] using
        mul_le_mul (abs_sign_le_one _) (abs_sign_le_one _) (abs_nonneg _) zero_le_one
    · simpa [lam, Real.norm_eq_abs] using abs_sign_le_one _
    · simpa [mu, Real.norm_eq_abs] using abs_sign_le_one _
    · simpa [eta, Real.norm_eq_abs] using abs_sign_le_one _
  have hseq_eq : ∀ k, modifiedNewtonSeq ψ t lam mu eta z₀ k = canonicalSignState ψ z₀ k :=
    fun k ↦ by induction k with | zero => rfl | succ k ih => rw [modifiedNewtonSeq_succ, ih]; rfl
  obtain ⟨hunits, hquart, hlim, hsup⟩ := quartic_step_contraction_of_ball_bound (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) hC_nn (mul_inv_two_add_one_le_half hC_nn hδ_pos
      ((min_le_right _ _).trans (min_le_right _ _)))
    (fun k z hz ↦ hball z hz (t k) (lam k) (mu k) (eta k)
      (hnorms k).1 (hnorms k).2.1 (hnorms k).2.2.1 (hnorms k).2.2.2) hz₀
  have hsigns : ∀ k i, (ψ (modifiedNewtonSeq ψ t lam mu eta z₀ k) i ≠ 0 ∨
          Complementarity.jacobianMatrix ψ (modifiedNewtonSeq ψ t lam mu eta z₀ k) i i = 0 →
        Real.sign (t k i * ψ (modifiedNewtonSeq ψ t lam mu eta z₀ k) i) =
          Real.sign (Complementarity.jacobianMatrix ψ
            (modifiedNewtonSeq ψ t lam mu eta z₀ k) i i)) ∧
      Real.sign (lam k i) = Real.sign (Complementarity.jacobianMatrix ψ
        (modifiedNewtonSeq ψ t lam mu eta z₀ k) i i) ∧
      Real.sign (mu k i) = Real.sign (Complementarity.jacobianMatrix ψ
        (modifiedNewtonX ψ (t k) (lam k) (modifiedNewtonSeq ψ t lam mu eta z₀ k)) i i) ∧
      Real.sign (eta k i) = Real.sign (Complementarity.jacobianMatrix ψ
        (modifiedNewtonW ψ (t k) (lam k) (mu k) (modifiedNewtonSeq ψ t lam mu eta z₀ k)) i i) :=
    fun k i ↦ by
      rw [hseq_eq k]; refine ⟨?_, sign_sign_eq _, sign_sign_eq _, sign_sign_eq _⟩
      rintro (hψne | hJ0)
      · rw [show t k i * ψ (canonicalSignState ψ z₀ k) i =
            Real.sign (Complementarity.jacobianMatrix ψ (canonicalSignState ψ z₀ k) i i) *
              (Real.sign (ψ (canonicalSignState ψ z₀ k) i) *
                ψ (canonicalSignState ψ z₀ k) i) by dsimp [t]; ring,
          sign_mul_pos (Real.sign_mul_pos_of_ne_zero _ hψne), sign_sign_eq]
      · have hJ0' : fderiv ℝ ψ (canonicalSignState ψ z₀ k) (Pi.single i 1) i = 0 := hJ0
        simp [t, hJ0']
  exact ⟨t, lam, mu, eta, hnorms, hunits, hquart, hlim, hsup, hsigns, fun k hne i ↦
    let ⟨ht1, hlam1, hmu1, heta1⟩ := hsigns k i; ⟨ht1 (Or.inl (hne i)), hlam1, hmu1, heta1⟩⟩

/-- **Step 2 residual convergence**: if `ψ` is continuous at a root `zStar` and `z k → zStar`,
then the Euclidean residual norm `modifiedNewtonNorm ψ (z k)` converges to `0`. -/
theorem tendsto_modifiedNewtonNorm_zero {n : ℕ} {ψ : (Fin n → ℝ) → (Fin n → ℝ)}
    {zStar : Fin n → ℝ} {z : ℕ → Fin n → ℝ}
    (hcont : ContinuousAt ψ zStar) (hzStar : ψ zStar = 0)
    (hlim : Filter.Tendsto z Filter.atTop (𝓝 zStar)) :
    Filter.Tendsto (fun k ↦ modifiedNewtonNorm ψ (z k)) Filter.atTop (𝓝 0) := by
  have hψ_lim : Filter.Tendsto (fun k ↦ ψ (z k)) Filter.atTop (𝓝 0) := by
    rw [← hzStar]
    exact hcont.tendsto.comp hlim
  have hnorm_cont : Continuous fun w : Fin n → ℝ ↦ Real.sqrt (∑ i : Fin n, (w i) ^ 2) := by
    fun_prop
  have h0 : Real.sqrt (∑ i : Fin n, ((0 : Fin n → ℝ) i) ^ 2) = 0 := by simp
  rw [← h0]
  exact hnorm_cont.continuousAt.tendsto.comp hψ_lim

/-- **Step 3 finite-step residual termination**: for any tolerance `e > 0`, every sequence
starting sufficiently close to a nonsingular `C²` root `zStar` achieves
`modifiedNewtonNorm ψ (z (k + 1)) < e` for all sufficiently large `k`. -/
theorem exists_modifiedNewtonNorm_lt {n : ℕ}
    {ψ : (Fin n → ℝ) → (Fin n → ℝ)} {zStar : Fin n → ℝ}
    (hzStar : ψ zStar = 0) (hψ : ContDiffAt ℝ 2 ψ zStar)
    (hJ : IsUnit (Complementarity.jacobianMatrix ψ zStar))
    {t lam mu eta : ℕ → Fin n → ℝ} {B : ℝ}
    (hB : ∀ k, ‖t k‖ ≤ B ∧ ‖lam k‖ ≤ B ∧ ‖mu k‖ ≤ B ∧ ‖eta k‖ ≤ B) :
    ∃ δ > 0, ∀ z₀ ∈ Metric.ball zStar δ, ∀ e : ℝ, 0 < e →
      ∃ K : ℕ, ∀ k ≥ K,
        modifiedNewtonNorm ψ (modifiedNewtonSeq ψ t lam mu eta z₀ (k + 1)) < e := by
  obtain ⟨δ, hδ_pos, _, _, hconv⟩ :=
    modifiedNewtonSeq_quartic_convergence hzStar hψ hJ hB
  refine ⟨δ, hδ_pos, fun z₀ hz₀ e he ↦ ?_⟩
  obtain ⟨_, _, hlim, _⟩ := hconv z₀ hz₀
  have hnorm_lim := tendsto_modifiedNewtonNorm_zero hψ.continuousAt hzStar hlim
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hnorm_lim e he)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hdist := hK (k + 1) (Nat.le_succ_of_le hk)
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (modifiedNewtonNorm_nonneg _ _)] at hdist

/-- **Neighborhood `C³` corollary** matching the `N ∈ 𝓝 zStar` and `ContDiffOn ℝ 3 ψ N` setup of
Theorem 3.2 (`arXiv:2209.07966`). -/
theorem modifiedNewtonSeq_quartic_convergence_nhds_three {n : ℕ}
    {ψ : (Fin n → ℝ) → (Fin n → ℝ)} {N : Set (Fin n → ℝ)} {zStar : Fin n → ℝ}
    (hN : N ∈ 𝓝 zStar) (hψ : ContDiffOn ℝ 3 ψ N) (hzStar : ψ zStar = 0)
    (hJ : IsUnit (Complementarity.jacobianMatrix ψ zStar))
    {t lam mu eta : ℕ → Fin n → ℝ} {B : ℝ}
    (hB : ∀ k, ‖t k‖ ≤ B ∧ ‖lam k‖ ≤ B ∧ ‖mu k‖ ≤ B ∧ ‖eta k‖ ≤ B) :
    ∃ δ > 0, Metric.ball zStar δ ⊆ N ∧ ∃ C ≥ 0, ∀ z₀ ∈ Metric.ball zStar δ,
      (let z := modifiedNewtonSeq ψ t lam mu eta z₀
      (∀ k, z k ∈ Metric.ball zStar δ ∧ IsUnit (modifiedNewtonMat1 ψ (t k) (z k)) ∧
        IsUnit (modifiedNewtonMat2 ψ (lam k) (z k) (modifiedNewtonY ψ (t k) (z k))) ∧
        IsUnit (modifiedNewtonMat3 ψ (mu k)
          (modifiedNewtonX ψ (t k) (lam k) (z k)) (modifiedNewtonY ψ (t k) (z k))) ∧
        IsUnit (modifiedNewtonMat4 ψ (eta k)
          (modifiedNewtonW ψ (t k) (lam k) (mu k) (z k)))) ∧
      (∀ k, ‖z (k + 1) - zStar‖ ≤ C * ‖z k - zStar‖ ^ 4) ∧
      Filter.Tendsto z Filter.atTop (𝓝 zStar) ∧ ConvergesQSuperlinearlyTo z zStar) := by
  have hB0 : 0 ≤ B := (norm_nonneg (t 0)).trans (hB 0).1
  have hψ2 : ContDiffAt ℝ 2 ψ zStar := (hψ.contDiffAt hN).of_le (by norm_num)
  obtain ⟨rN, hrN_pos, hrN_sub⟩ := Metric.mem_nhds_iff.mp hN
  obtain ⟨r, hr_pos, C, hC_nn, hball⟩ :=
    exists_ball_modifiedNewton_isUnit_and_quartic_bound hzStar hψ2 hJ hB0
  let δ : ℝ := min r (min rN (min 1 (1 / (2 * (C + 1)))))
  have hδ_pos : 0 < δ := lt_min hr_pos (lt_min hrN_pos (lt_min one_pos (by positivity)))
  refine ⟨δ, hδ_pos, (Metric.ball_subset_ball ((min_le_right _ _).trans
    (min_le_left _ _))).trans hrN_sub, C, hC_nn, fun z₀ hz₀ ↦
      quartic_step_contraction_of_ball_bound (min_le_left _ _)
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hC_nn
        (mul_inv_two_add_one_le_half hC_nn hδ_pos ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _))))
        (fun k z hz ↦ hball z hz (t k) (lam k) (mu k) (eta k)
          (hB k).1 (hB k).2.1 (hB k).2.2.1 (hB k).2.2.2) hz₀⟩

/-- **Non-vacuity witness in dimension `2`**: the nonlinear map
`ψ(z) = (z₀ + z₁^2, z₁ + z₀^2)` is `C³` on `Set.univ` with a nonsingular root at `0`,
and satisfies the full canonical sign-rule quartic convergence conclusion of
`modifiedNewtonSeq_quartic_convergence_canonicalSign`. -/
theorem exists_modifiedNewton_quartic_witness_fin_two :
    let ψ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z ↦ ![z 0 + (z 1) ^ 2, z 1 + (z 0) ^ 2]
    ContDiffOn ℝ 3 ψ Set.univ ∧ ψ 0 = 0 ∧ IsUnit (Complementarity.jacobianMatrix ψ 0) ∧
    ∃ δ > 0, ∃ C ≥ 0, ∀ z₀ ∈ Metric.ball (0 : Fin 2 → ℝ) δ,
      ∃ t lam mu eta : ℕ → Fin 2 → ℝ,
        (∀ k, ‖t k‖ ≤ 1 ∧ ‖lam k‖ ≤ 1 ∧ ‖mu k‖ ≤ 1 ∧ ‖eta k‖ ≤ 1) ∧
        (let z := modifiedNewtonSeq ψ t lam mu eta z₀
        (∀ k, z k ∈ Metric.ball (0 : Fin 2 → ℝ) δ ∧ IsUnit (modifiedNewtonMat1 ψ (t k) (z k)) ∧
          IsUnit (modifiedNewtonMat2 ψ (lam k) (z k) (modifiedNewtonY ψ (t k) (z k))) ∧
          IsUnit (modifiedNewtonMat3 ψ (mu k)
            (modifiedNewtonX ψ (t k) (lam k) (z k)) (modifiedNewtonY ψ (t k) (z k))) ∧
          IsUnit (modifiedNewtonMat4 ψ (eta k)
            (modifiedNewtonW ψ (t k) (lam k) (mu k) (z k)))) ∧
        (∀ k, ‖z (k + 1) - (0 : Fin 2 → ℝ)‖ ≤ C * ‖z k - (0 : Fin 2 → ℝ)‖ ^ 4) ∧
        Filter.Tendsto z Filter.atTop (𝓝 (0 : Fin 2 → ℝ)) ∧
        ConvergesQSuperlinearlyTo z (0 : Fin 2 → ℝ) ∧
        (∀ k i, (ψ (z k) i ≠ 0 ∨ Complementarity.jacobianMatrix ψ (z k) i i = 0 →
            Real.sign (t k i * ψ (z k) i) =
              Real.sign (Complementarity.jacobianMatrix ψ (z k) i i)) ∧
          Real.sign (lam k i) = Real.sign (Complementarity.jacobianMatrix ψ (z k) i i) ∧
          Real.sign (mu k i) = Real.sign (Complementarity.jacobianMatrix ψ
            (modifiedNewtonX ψ (t k) (lam k) (z k)) i i) ∧
          Real.sign (eta k i) = Real.sign (Complementarity.jacobianMatrix ψ
            (modifiedNewtonW ψ (t k) (lam k) (mu k) (z k)) i i)) ∧
        (∀ k, (∀ i, ψ (z k) i ≠ 0) →
          ModifiedNewtonSignRules ψ (t k) (lam k) (mu k) (eta k) (z k))) := by
  intro ψ
  let pr0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let pr1 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hψ3 : ContDiffOn ℝ 3 ψ Set.univ := by
    rw [contDiffOn_univ, contDiff_pi]
    intro i
    fin_cases i
    · simpa [ψ, pr0, pr1] using pr0.contDiff.add (pr1.contDiff.pow 2)
    · simpa [ψ, pr0, pr1] using pr1.contDiff.add (pr0.contDiff.pow 2)
  have hzStar : ψ 0 = 0 := by
    ext i
    fin_cases i <;> simp [ψ]
  have hfderiv : HasFDerivAt ψ (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) 0 := by
    rw [show ContinuousLinearMap.id ℝ (Fin 2 → ℝ) =
      ContinuousLinearMap.pi fun i : Fin 2 ↦ ContinuousLinearMap.proj i from by ext; simp,
      hasFDerivAt_pi]
    intro i
    fin_cases i
    · have h0 := (pr0.hasFDerivAt (x := 0)).add ((pr1.hasFDerivAt (x := 0)).pow 2)
      simpa [ψ, pr0, pr1, Pi.add_def] using h0
    · have h1 := (pr1.hasFDerivAt (x := 0)).add ((pr0.hasFDerivAt (x := 0)).pow 2)
      simpa [ψ, pr0, pr1, Pi.add_def] using h1
  have hJ : IsUnit (Complementarity.jacobianMatrix ψ 0) := by
    have hmat : Complementarity.jacobianMatrix ψ 0 = 1 := by
      rw [Complementarity.jacobianMatrix_of_hasFDerivAt hfderiv]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hmat]
    exact isUnit_one
  have hψ2 : ContDiffAt ℝ 2 ψ 0 := (hψ3.contDiffAt Filter.univ_mem).of_le (by norm_num)
  exact ⟨hψ3, hzStar, hJ,
    modifiedNewtonSeq_quartic_convergence_canonicalSign hzStar hψ2 hJ⟩

end QuarticConvergence

end Papers.arxiv_2209_07966

end
