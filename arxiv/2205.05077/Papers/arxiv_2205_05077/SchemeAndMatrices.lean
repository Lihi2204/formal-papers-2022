module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Ngondiep, "Unconditional Stability Of
   A Two-Step Fourth-Order Modified Explicit Euler/Crank-Nicolson Approach For Solving
   Time-Variable Fractional Mobile-Immobile Advection-Dispersion Equation", arXiv:2205.05077,
   https://arxiv.org/abs/2205.05077. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2205_05077.CaputoWeights

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Step Euler/Crank–Nicolson Scheme and Pentadiagonal Banded Toeplitz Matrices

Formalizes the two-step fourth-order modified explicit Euler/Crank–Nicolson scheme (both the
mathematically consistent derivation form and the verbatim printed matrix summary), the
pentadiagonal `(2, 2)`-banded Toeplitz system matrices `A₀`, `A₁`, `A`, `A₂` via `Matrix.toeplitz`,
operator-matrix action identities, and the linear-in-time exactness/discrepancy theorem from
Section 2 of Eric Ngondiep (`arXiv:2205.05077v1`).

## Main declarations

- **Two-step numerical scheme**: `IsTwoStepEulerCNSol`, `IsTwoStepEulerCNSolPaper`.
- **Pentadiagonal banded Toeplitz matrices**: `pentadiagSymbol`, `pentadiagMatrix`,
  `isToeplitz_pentadiagMatrix`, `isBanded_pentadiagMatrix`, `matrixA₀`, `matrixA₁`, `matrixA`,
  `matrixA₂`, `matrixA₀_mulVec_eq`, `matrixA₁_mulVec_eq`, `matrixA_mulVec_eq`, `matrixA₂_mulVec_eq`.
- **Exactness & discrepancy witness**: `not_isTwoStepEulerCNSolPaper_linear_time`.

## Source correspondence

- `A_two_step_explicit_Euler_Crank_Nicolson_mobile_immobile_model.tex`:
  - Section 2 (`\label{30}`, `\label{34a}`, `\label{34}`, `\label{35aa}`, `\label{36aa}`,
    `\label{35}`, `\label{s1}`–`\label{s5}`, `\label{M1}`–`\label{M4}`): `IsTwoStepEulerCNSol`,
    `IsTwoStepEulerCNSolPaper`, `pentadiagMatrix`, `matrixA₀`, `matrixA₁`, `matrixA`, `matrixA₂`,
    and operator-matrix equivalence theorems.

## Formalization notes

1. Equations `\label{35aa}` / `\label{s1}` omit the factor `α` present in `\label{32a}` /
   `\label{34a}` on `k θ_0^α δ_t U^0`, and equations `\label{35}` / `\label{s2}` / `\label{s4}`
   insert an extraneous `(1 + 2α)^{-1}` factor on the Caputo sum absent from `\label{32}` /
   `\label{34}` (`not_isTwoStepEulerCNSolPaper_linear_time`).
2. Equations `\label{M1}` and `\label{M3}` describe the interior unknown dimension `{2, ..., M - 2}`
   as `(M - 2) × (M - 2)` instead of `(M - 3) × (M - 3)` and repeat diagonal symbols across row 2.
-/

public section

namespace Papers.arxiv_2205_05077

noncomputable section

open MeasureTheory NumericalAnalysis
open scoped Matrix

section SchemeAndMatrices

/-- Two-step fourth-order modified explicit Euler/Crank–Nicolson scheme using the consistent
half-step Caputo weights `caputoCoeffHalfRepaired`, coefficient `α * k * θ_0^α * δ_t U^0` in the
initial half-step, and factor `k / 4` in the Crank–Nicolson step. -/
def IsTwoStepEulerCNSol (L₀ L T : ℝ) (M N : ℕ) (α : ℝ)
    (β f : ℝ → ℝ → ℝ) (u₀ g₁ g₂ : ℝ → ℝ) (U : ℕ → Fin (M + 1) → ℝ) : Prop :=
  let h := gridStepX L₀ L M; let k := gridStepT T N
  (∀ j : Fin (M + 1), U 0 j = u₀ (gridNodeX L₀ h j.1)) ∧
  (∀ m ≤ 2 * N, valAt (U m) 0 = g₁ (gridNodeHalfT k m) ∧
    valAt (U m) M = g₂ (gridNodeHalfT k m)) ∧
  (0 < N → ∀ j : ℕ, 2 ≤ j → j ≤ M - 2 →
    valAt (U 1) j - α * k * valAt (discreteAdvDiffOp h (U 1)) j = valAt (U 0) j -
      α * k * thetaWeightInitAlpha k α (β (gridNodeX L₀ h j) (gridNodeTShift k α 0)) *
        valAt (halfStepTimeDiff k (U 0) (U 1)) j + (1 / 2 - α) * k *
        valAt (discreteAdvDiffOp h (U 0)) j +
        (k / 2) * f (gridNodeX L₀ h j) (gridNodeTShift k α 0)) ∧
  (∀ n : ℕ, 1 ≤ n → n < N → ∀ j : ℕ, 2 ≤ j → j ≤ M - 2 →
    valAt (U (2 * n + 1)) j - α * k * valAt (discreteAdvDiffOp h (U (2 * n + 1))) j =
      valAt (U (2 * n)) j - (k / 2) * discreteCaputoFull k α
          (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n))) (fun m ↦ valAt (U m) j) (n - 1) +
        (1 / 2 - α) * k * valAt (discreteAdvDiffOp h (U (2 * n))) j +
        (k / 2) * f (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n))) ∧
  (∀ n : ℕ, n < N → ∀ j : ℕ, 2 ≤ j → j ≤ M - 2 →
    valAt (U (2 * n + 2)) j -
      ((1 + 4 * α) / 4) * k * valAt (discreteAdvDiffOp h (U (2 * n + 2))) j + (k / 4) *
      (discreteCaputoFull k α (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 2)))
        (fun m ↦ valAt (U m) j) n + discreteCaputoHalfRepaired k α
        (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 1))) (fun m ↦ valAt (U m) j) n) =
      valAt (U (2 * n + 1)) j + ((1 - 4 * α) / 4) * k *
        valAt (discreteAdvDiffOp h (U (2 * n + 1))) j + (k / 4) *
        (f (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 2)) +
          f (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 1))))

@[simp, grind =] lemma isTwoStepEulerCNSol_iff (L₀ L T : ℝ) (M N : ℕ) (α : ℝ)
    (β f : ℝ → ℝ → ℝ) (u₀ g₁ g₂ : ℝ → ℝ) (U : ℕ → Fin (M + 1) → ℝ) :
    IsTwoStepEulerCNSol L₀ L T M N α β f u₀ g₁ g₂ U ↔
      let h := gridStepX L₀ L M; let k := gridStepT T N
      (∀ j : Fin (M + 1), U 0 j = u₀ (gridNodeX L₀ h j.1)) ∧
      (∀ m ≤ 2 * N, valAt (U m) 0 = g₁ (gridNodeHalfT k m) ∧
        valAt (U m) M = g₂ (gridNodeHalfT k m)) ∧
      (0 < N → ∀ j : ℕ, 2 ≤ j → j ≤ M - 2 →
        valAt (U 1) j - α * k * valAt (discreteAdvDiffOp h (U 1)) j = valAt (U 0) j -
          α * k * thetaWeightInitAlpha k α (β (gridNodeX L₀ h j) (gridNodeTShift k α 0)) *
            valAt (halfStepTimeDiff k (U 0) (U 1)) j + (1 / 2 - α) * k *
            valAt (discreteAdvDiffOp h (U 0)) j +
            (k / 2) * f (gridNodeX L₀ h j) (gridNodeTShift k α 0)) ∧
      (∀ n : ℕ, 1 ≤ n → n < N → ∀ j : ℕ, 2 ≤ j → j ≤ M - 2 →
        valAt (U (2 * n + 1)) j - α * k * valAt (discreteAdvDiffOp h (U (2 * n + 1))) j =
          valAt (U (2 * n)) j - (k / 2) * discreteCaputoFull k α
              (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n))) (fun m ↦ valAt (U m) j) (n - 1) +
            (1 / 2 - α) * k * valAt (discreteAdvDiffOp h (U (2 * n))) j +
            (k / 2) * f (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n))) ∧
      (∀ n : ℕ, n < N → ∀ j : ℕ, 2 ≤ j → j ≤ M - 2 →
        valAt (U (2 * n + 2)) j -
          ((1 + 4 * α) / 4) * k * valAt (discreteAdvDiffOp h (U (2 * n + 2))) j + (k / 4) *
          (discreteCaputoFull k α (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 2)))
            (fun m ↦ valAt (U m) j) n + discreteCaputoHalfRepaired k α
            (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 1))) (fun m ↦ valAt (U m) j) n) =
          valAt (U (2 * n + 1)) j + ((1 - 4 * α) / 4) * k *
            valAt (discreteAdvDiffOp h (U (2 * n + 1))) j + (k / 4) *
            (f (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 2)) +
              f (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 1)))) := by rfl

/-- Verbatim printed matrix-summary scheme using `caputoCoeffHalfPaper`, `k * θ_0^α` in the initial
step, and `k / (4 * (1 + 2 * α))` on the second-step Caputo sum. -/
def IsTwoStepEulerCNSolPaper (L₀ L T : ℝ) (M N : ℕ) (α : ℝ)
    (β f : ℝ → ℝ → ℝ) (u₀ g₁ g₂ : ℝ → ℝ) (U : ℕ → Fin (M + 1) → ℝ) : Prop :=
  let h := gridStepX L₀ L M; let k := gridStepT T N
  (∀ j : Fin (M + 1), U 0 j = u₀ (gridNodeX L₀ h j.1)) ∧
  (∀ m ≤ 2 * N, valAt (U m) 0 = g₁ (gridNodeHalfT k m) ∧
    valAt (U m) M = g₂ (gridNodeHalfT k m)) ∧
  (0 < N → ∀ j : ℕ, 2 ≤ j → j ≤ M - 2 →
    valAt (U 1) j - α * k * valAt (discreteAdvDiffOp h (U 1)) j +
      k * thetaWeightInitAlpha k α (β (gridNodeX L₀ h j) (gridNodeTShift k α 0)) *
        valAt (halfStepTimeDiff k (U 0) (U 1)) j = valAt (U 0) j + (1 / 2 - α) * k *
        valAt (discreteAdvDiffOp h (U 0)) j +
        (k / 2) * f (gridNodeX L₀ h j) (gridNodeTShift k α 0)) ∧
  (∀ n : ℕ, 1 ≤ n → n < N → ∀ j : ℕ, 2 ≤ j → j ≤ M - 2 →
    valAt (U (2 * n + 1)) j - α * k * valAt (discreteAdvDiffOp h (U (2 * n + 1))) j +
      (k / 2) * discreteCaputoFull k α (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n)))
        (fun m ↦ valAt (U m) j) (n - 1) = valAt (U (2 * n)) j +
      (1 / 2 - α) * k * valAt (discreteAdvDiffOp h (U (2 * n))) j +
      (k / 2) * f (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n))) ∧
  (∀ n : ℕ, n < N → ∀ j : ℕ, 2 ≤ j → j ≤ M - 2 →
    valAt (U (2 * n + 2)) j -
      ((1 + 4 * α) / 4) * k * valAt (discreteAdvDiffOp h (U (2 * n + 2))) j +
      (k / (4 * (1 + 2 * α))) * (discreteCaputoFull k α
        (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 2))) (fun m ↦ valAt (U m) j) n +
        discreteCaputoHalfPaper k α (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 1)))
          (fun m ↦ valAt (U m) j) n) =
      valAt (U (2 * n + 1)) j + ((1 - 4 * α) / 4) * k *
        valAt (discreteAdvDiffOp h (U (2 * n + 1))) j + (k / 4) *
        (f (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 2)) +
          f (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 1))))

@[simp, grind =] lemma isTwoStepEulerCNSolPaper_iff (L₀ L T : ℝ) (M N : ℕ) (α : ℝ)
    (β f : ℝ → ℝ → ℝ) (u₀ g₁ g₂ : ℝ → ℝ) (U : ℕ → Fin (M + 1) → ℝ) :
    IsTwoStepEulerCNSolPaper L₀ L T M N α β f u₀ g₁ g₂ U ↔
      let h := gridStepX L₀ L M; let k := gridStepT T N
      (∀ j : Fin (M + 1), U 0 j = u₀ (gridNodeX L₀ h j.1)) ∧
      (∀ m ≤ 2 * N, valAt (U m) 0 = g₁ (gridNodeHalfT k m) ∧
        valAt (U m) M = g₂ (gridNodeHalfT k m)) ∧
      (0 < N → ∀ j : ℕ, 2 ≤ j → j ≤ M - 2 →
        valAt (U 1) j - α * k * valAt (discreteAdvDiffOp h (U 1)) j +
          k * thetaWeightInitAlpha k α (β (gridNodeX L₀ h j) (gridNodeTShift k α 0)) *
            valAt (halfStepTimeDiff k (U 0) (U 1)) j = valAt (U 0) j + (1 / 2 - α) * k *
            valAt (discreteAdvDiffOp h (U 0)) j +
            (k / 2) * f (gridNodeX L₀ h j) (gridNodeTShift k α 0)) ∧
      (∀ n : ℕ, 1 ≤ n → n < N → ∀ j : ℕ, 2 ≤ j → j ≤ M - 2 →
        valAt (U (2 * n + 1)) j - α * k * valAt (discreteAdvDiffOp h (U (2 * n + 1))) j +
          (k / 2) * discreteCaputoFull k α (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n)))
            (fun m ↦ valAt (U m) j) (n - 1) = valAt (U (2 * n)) j +
          (1 / 2 - α) * k * valAt (discreteAdvDiffOp h (U (2 * n))) j +
          (k / 2) * f (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n))) ∧
      (∀ n : ℕ, n < N → ∀ j : ℕ, 2 ≤ j → j ≤ M - 2 →
        valAt (U (2 * n + 2)) j -
          ((1 + 4 * α) / 4) * k * valAt (discreteAdvDiffOp h (U (2 * n + 2))) j +
          (k / (4 * (1 + 2 * α))) * (discreteCaputoFull k α
            (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 2))) (fun m ↦ valAt (U m) j) n +
            discreteCaputoHalfPaper k α (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 1)))
              (fun m ↦ valAt (U m) j) n) = valAt (U (2 * n + 1)) j + ((1 - 4 * α) / 4) * k *
            valAt (discreteAdvDiffOp h (U (2 * n + 1))) j + (k / 4) *
            (f (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 2)) +
              f (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 1)))) := by rfl

section
variable {L₀ L T : ℝ} {M N : ℕ} {α : ℝ} {β f : ℝ → ℝ → ℝ} {u₀ g₁ g₂ : ℝ → ℝ}
  {U : ℕ → Fin (M + 1) → ℝ}

lemma IsTwoStepEulerCNSol.ic (hU : IsTwoStepEulerCNSol L₀ L T M N α β f u₀ g₁ g₂ U) :
    ∀ j : Fin (M + 1), U 0 j = u₀ (gridNodeX L₀ (gridStepX L₀ L M) j.1) := hU.1

lemma IsTwoStepEulerCNSol.bc (hU : IsTwoStepEulerCNSol L₀ L T M N α β f u₀ g₁ g₂ U)
    {m : ℕ} (hm : m ≤ 2 * N) : valAt (U m) 0 = g₁ (gridNodeHalfT (gridStepT T N) m) ∧
      valAt (U m) M = g₂ (gridNodeHalfT (gridStepT T N) m) := hU.2.1 m hm

lemma IsTwoStepEulerCNSol.step0 (hU : IsTwoStepEulerCNSol L₀ L T M N α β f u₀ g₁ g₂ U)
    (hN : 0 < N) {j : ℕ} (hj2 : 2 ≤ j) (hjM : j ≤ M - 2) :
    let h := gridStepX L₀ L M; let k := gridStepT T N
    valAt (U 1) j - α * k * valAt (discreteAdvDiffOp h (U 1)) j = valAt (U 0) j -
      α * k * thetaWeightInitAlpha k α (β (gridNodeX L₀ h j) (gridNodeTShift k α 0)) *
        valAt (halfStepTimeDiff k (U 0) (U 1)) j + (1 / 2 - α) * k *
        valAt (discreteAdvDiffOp h (U 0)) j +
        (k / 2) * f (gridNodeX L₀ h j) (gridNodeTShift k α 0) := hU.2.2.1 hN j hj2 hjM

lemma IsTwoStepEulerCNSol.step1 (hU : IsTwoStepEulerCNSol L₀ L T M N α β f u₀ g₁ g₂ U)
    {n j : ℕ} (hn1 : 1 ≤ n) (hnN : n < N) (hj2 : 2 ≤ j) (hjM : j ≤ M - 2) :
    let h := gridStepX L₀ L M; let k := gridStepT T N
    valAt (U (2 * n + 1)) j - α * k * valAt (discreteAdvDiffOp h (U (2 * n + 1))) j =
      valAt (U (2 * n)) j - (k / 2) * discreteCaputoFull k α
          (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n))) (fun m ↦ valAt (U m) j) (n - 1) +
        (1 / 2 - α) * k * valAt (discreteAdvDiffOp h (U (2 * n))) j +
        (k / 2) * f (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n)) :=
  hU.2.2.2.1 n hn1 hnN j hj2 hjM

lemma IsTwoStepEulerCNSol.step2 (hU : IsTwoStepEulerCNSol L₀ L T M N α β f u₀ g₁ g₂ U)
    {n j : ℕ} (hnN : n < N) (hj2 : 2 ≤ j) (hjM : j ≤ M - 2) :
    let h := gridStepX L₀ L M; let k := gridStepT T N
    valAt (U (2 * n + 2)) j -
      ((1 + 4 * α) / 4) * k * valAt (discreteAdvDiffOp h (U (2 * n + 2))) j + (k / 4) *
      (discreteCaputoFull k α (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 2)))
        (fun m ↦ valAt (U m) j) n + discreteCaputoHalfRepaired k α
        (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 1))) (fun m ↦ valAt (U m) j) n) =
      valAt (U (2 * n + 1)) j + ((1 - 4 * α) / 4) * k *
        valAt (discreteAdvDiffOp h (U (2 * n + 1))) j + (k / 4) *
        (f (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 2)) +
          f (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 1))) := hU.2.2.2.2 n hnN j hj2 hjM
end

/-- Diagonal Toeplitz symbol of a pentadiagonal matrix with main diagonal `a`, superdiagonals `b`
and `c`, and subdiagonals `d` and `e`. -/
def pentadiagSymbol (a b c d e : ℝ) (s : ℤ) : ℝ :=
  if s = -2 then e
  else if s = -1 then d
  else if s = 0 then a
  else if s = 1 then b
  else if s = 2 then c
  else 0

/-- `(M - 3) × (M - 3)` pentadiagonal banded Toeplitz matrix built via `Matrix.toeplitz`. -/
def pentadiagMatrix (M : ℕ) (a b c d e : ℝ) : Matrix (Fin (M - 3)) (Fin (M - 3)) ℝ :=
  Matrix.toeplitz (M - 3) (pentadiagSymbol a b c d e)

lemma pentadiagMatrix_def (M : ℕ) (a b c d e : ℝ) :
    pentadiagMatrix M a b c d e = Matrix.toeplitz (M - 3) (pentadiagSymbol a b c d e) := by rfl

/-- Every `pentadiagMatrix` satisfies `Matrix.IsToeplitz`. -/
theorem isToeplitz_pentadiagMatrix (M : ℕ) (a b c d e : ℝ) :
    (pentadiagMatrix M a b c d e).IsToeplitz :=
  Matrix.isToeplitz_toeplitz (M - 3) (pentadiagSymbol a b c d e)

/-- Every `pentadiagMatrix` is `(2, 2)`-banded (`Matrix.IsBanded 2 2`). -/
theorem isBanded_pentadiagMatrix (M : ℕ) (a b c d e : ℝ) :
    (pentadiagMatrix M a b c d e).IsBanded 2 2 := by
  intro i j hgt
  rw [pentadiagMatrix_def, Matrix.toeplitz_apply]
  dsimp only [pentadiagSymbol]
  split_ifs <;> first | rfl | omega

lemma pentadiagMatrix_apply (M : ℕ) (a b c d e : ℝ) (i j : Fin (M - 3)) :
    pentadiagMatrix M a b c d e i j = (if j.1 + 2 = i.1 then e else 0) +
      (if j.1 + 1 = i.1 then d else 0) + (if j.1 = i.1 then a else 0) +
      (if i.1 + 1 = j.1 then b else 0) + (if i.1 + 2 = j.1 then c else 0) := by
  rw [pentadiagMatrix_def, Matrix.toeplitz_apply]
  dsimp only [pentadiagSymbol]
  split_ifs <;> first | omega | ring1

private lemma sum_fin_ite_eq {K : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (huniq : ∀ r₁ r₂ : Fin K, P r₁.1 → P r₂.1 → r₁ = r₂) (g : Fin K → ℝ) (v : ℝ)
    (hpos : ∀ r : Fin K, P r.1 → g r = v) (hneg : (¬∃ r : Fin K, P r.1) → v = 0) :
    (∑ r : Fin K, if P r.1 then g r else 0) = v := by
  by_cases hex : ∃ r : Fin K, P r.1
  · rw [Finset.sum_eq_single hex.choose]
    · simp [hex.choose_spec, hpos hex.choose hex.choose_spec]
    · intro r _ hr
      exact ite_eq_right_iff.mpr fun hPr ↦ absurd (huniq r hex.choose hPr hex.choose_spec) hr
    · simp
  · rw [hneg hex]
    exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun hPr ↦ absurd ⟨r, hPr⟩ hex

private lemma pentadiagMatrix_mulVec_eq {M : ℕ} {h coeff a b c d e : ℝ} (hh : h ≠ 0)
    (ha : a = 1 + 5 * coeff / (2 * h ^ 2)) (hb : b = 2 * coeff / (3 * h) * (1 - 2 * h⁻¹))
    (hc : c = coeff / (12 * h) * (-1 + h⁻¹)) (hd : d = -2 * coeff / (3 * h) * (1 + 2 * h⁻¹))
    (he : e = coeff / (12 * h) * (1 + h⁻¹)) {U : Fin (M + 1) → ℝ}
    (hbc : HasHomogeneousTwoLayerBC U) (i : Fin (M - 3)) :
    (pentadiagMatrix M a b c d e *ᵥ fun r : Fin (M - 3) ↦ valAt U (r.1 + 2)) i =
      valAt U (i.1 + 2) - coeff * valAt (discreteAdvDiffOp h U) (i.1 + 2) := by
  obtain ⟨h0, h1, hM1, hM0⟩ := (hasHomogeneousTwoLayerBC_iff U).mp hbc
  have hi_lt : i.1 < M - 3 := i.isLt; have hj_le : i.1 + 2 ≤ M := by omega
  have hsplit : ∀ r : Fin (M - 3), pentadiagMatrix M a b c d e i r * valAt U (r.1 + 2) =
      (if r.1 + 2 = i.1 then e * valAt U (r.1 + 2) else 0) +
      (if r.1 + 1 = i.1 then d * valAt U (r.1 + 2) else 0) +
      (if r.1 = i.1 then a * valAt U (r.1 + 2) else 0) +
      (if i.1 + 1 = r.1 then b * valAt U (r.1 + 2) else 0) +
      (if i.1 + 2 = r.1 then c * valAt U (r.1 + 2) else 0) :=
    fun r ↦ by rw [pentadiagMatrix_apply]; simp only [add_mul, ite_mul, zero_mul]
  change (∑ r : Fin (M - 3), pentadiagMatrix M a b c d e i r * valAt U (r.1 + 2)) = _
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hm2 := sum_fin_ite_eq (K := M - 3) (fun r ↦ r + 2 = i.1) (fun _ _ _ _ ↦ Fin.ext (by omega))
    (fun r ↦ e * valAt U (r.1 + 2)) (e * valAt U i.1) (fun r hr ↦ by rw [hr]) fun hex ↦ by
      rcases (by by_contra hgt; exact hex ⟨⟨i.1 - 2, by omega⟩, by dsimp; omega⟩ :
        i.1 = 0 ∨ i.1 = 1) with hi0 | hi1 <;> [rw [hi0, h0, mul_zero]; rw [hi1, h1, mul_zero]]
  have hm1 := sum_fin_ite_eq (K := M - 3) (fun r ↦ r + 1 = i.1) (fun _ _ _ _ ↦ Fin.ext (by omega))
    (fun r ↦ d * valAt U (r.1 + 2)) (d * valAt U (i.1 + 1))
    (fun _ hr ↦ by rw [show _ + 2 = i.1 + 1 by omega]) fun hex ↦ by
      rw [show i.1 = 0 by by_contra hgt; exact hex ⟨⟨i.1 - 1, by omega⟩, by dsimp; omega⟩,
        zero_add, h1, mul_zero]
  have hc0 := sum_fin_ite_eq (K := M - 3) (fun r ↦ r = i.1) (fun _ _ _ _ ↦ Fin.ext (by omega))
    (fun r ↦ a * valAt U (r.1 + 2)) (a * valAt U (i.1 + 2))
    (fun _ hr ↦ by rw [hr]) fun hex ↦ absurd ⟨i, rfl⟩ hex
  have hp1 := sum_fin_ite_eq (K := M - 3) (fun r ↦ i.1 + 1 = r) (fun _ _ _ _ ↦ Fin.ext (by omega))
    (fun r ↦ b * valAt U (r.1 + 2)) (b * valAt U (i.1 + 3))
    (fun _ hr ↦ by rw [show _ + 2 = i.1 + 3 by omega]) fun hex ↦ by
      rw [show i.1 + 3 = M - 1 by by_contra hne; exact hex ⟨⟨i.1 + 1, by omega⟩, rfl⟩,
        hM1, mul_zero]
  have hp2 := sum_fin_ite_eq (K := M - 3) (fun r ↦ i.1 + 2 = r) (fun _ _ _ _ ↦ Fin.ext (by omega))
    (fun r ↦ c * valAt U (r.1 + 2)) (c * valAt U (i.1 + 4))
    (fun _ hr ↦ by rw [show _ + 2 = i.1 + 4 by omega]) fun hex ↦ by
      rcases (by by_contra hne; exact hex ⟨⟨i.1 + 2, by omega⟩, rfl⟩ :
        i.1 + 4 = M - 1 ∨ i.1 + 4 = M) with hA | hB
      · rw [hA, hM1, mul_zero]
      · rw [hB, hM0, mul_zero]
  rw [hm2, hm1, hc0, hp1, hp2, valAt_discreteAdvDiffOp h U hj_le,
    valAt_fourthOrderSecondDiff h U hj_le, valAt_fourthOrderFirstDiff h U hj_le]
  simp only [show i.1 + 2 + 2 = i.1 + 4 by omega, show i.1 + 2 + 1 = i.1 + 3 by omega,
    show i.1 + 2 - 1 = i.1 + 1 by omega, show i.1 + 2 - 2 = i.1 by omega]
  rw [ha, hb, hc, hd, he]; field_simp [hh]; ring

/-- Pentadiagonal system matrix `A₀` of size `(M - 3) × (M - 3)` for the implicit operator
`I - α k L_h` in the first half-step. -/
def matrixA₀ (M : ℕ) (k h α : ℝ) : Matrix (Fin (M - 3)) (Fin (M - 3)) ℝ :=
  pentadiagMatrix M (1 + (5 / 2) * (α * k / h ^ 2)) (2 * α * k / (3 * h) * (1 - 2 * h⁻¹))
    (α * k / (12 * h) * (-1 + h⁻¹)) (-2 * α * k / (3 * h) * (1 + 2 * h⁻¹))
    (α * k / (12 * h) * (1 + h⁻¹))

lemma matrixA₀_def (M : ℕ) (k h α : ℝ) : matrixA₀ M k h α = pentadiagMatrix M
    (1 + (5 / 2) * (α * k / h ^ 2)) (2 * α * k / (3 * h) * (1 - 2 * h⁻¹))
    (α * k / (12 * h) * (-1 + h⁻¹)) (-2 * α * k / (3 * h) * (1 + 2 * h⁻¹))
    (α * k / (12 * h) * (1 + h⁻¹)) := by rfl

/-- Pentadiagonal system matrix `A₁` of size `(M - 3) × (M - 3)` for the explicit operator
`I + (1 / 2 - α) k L_h` in the first half-step. -/
def matrixA₁ (M : ℕ) (k h α : ℝ) : Matrix (Fin (M - 3)) (Fin (M - 3)) ℝ :=
  pentadiagMatrix M (1 - 5 * (1 - 2 * α) * k / (4 * h ^ 2))
    ((1 - 2 * α) * k / (3 * h) * (-1 + 2 * h⁻¹)) ((1 - 2 * α) * k / (24 * h) * (1 - h⁻¹))
    ((1 - 2 * α) * k / (3 * h) * (1 + 2 * h⁻¹)) ((-1 + 2 * α) * k / (24 * h) * (1 + h⁻¹))

lemma matrixA₁_def (M : ℕ) (k h α : ℝ) : matrixA₁ M k h α = pentadiagMatrix M
    (1 - 5 * (1 - 2 * α) * k / (4 * h ^ 2)) ((1 - 2 * α) * k / (3 * h) * (-1 + 2 * h⁻¹))
    ((1 - 2 * α) * k / (24 * h) * (1 - h⁻¹)) ((1 - 2 * α) * k / (3 * h) * (1 + 2 * h⁻¹))
    ((-1 + 2 * α) * k / (24 * h) * (1 + h⁻¹)) := by rfl

/-- Pentadiagonal system matrix `A` of size `(M - 3) × (M - 3)` for the implicit operator
`I - ((1 + 4α) / 4) k L_h` in the second half-step. -/
def matrixA (M : ℕ) (k h α : ℝ) : Matrix (Fin (M - 3)) (Fin (M - 3)) ℝ :=
  pentadiagMatrix M (1 + 5 * (1 + 4 * α) * k / (8 * h ^ 2))
    ((1 + 4 * α) * k / (6 * h) * (1 - 2 * h⁻¹)) ((1 + 4 * α) * k / (48 * h) * (-1 + h⁻¹))
    (-(1 + 4 * α) * k / (6 * h) * (1 + 2 * h⁻¹)) ((1 + 4 * α) * k / (48 * h) * (1 + h⁻¹))

lemma matrixA_def (M : ℕ) (k h α : ℝ) : matrixA M k h α = pentadiagMatrix M
    (1 + 5 * (1 + 4 * α) * k / (8 * h ^ 2)) ((1 + 4 * α) * k / (6 * h) * (1 - 2 * h⁻¹))
    ((1 + 4 * α) * k / (48 * h) * (-1 + h⁻¹)) (-(1 + 4 * α) * k / (6 * h) * (1 + 2 * h⁻¹))
    ((1 + 4 * α) * k / (48 * h) * (1 + h⁻¹)) := by rfl

/-- Pentadiagonal system matrix `A₂` of size `(M - 3) × (M - 3)` for the explicit operator
`I + ((1 - 4α) / 4) k L_h` in the second half-step. -/
def matrixA₂ (M : ℕ) (k h α : ℝ) : Matrix (Fin (M - 3)) (Fin (M - 3)) ℝ :=
  pentadiagMatrix M (1 - 5 * (1 - 4 * α) * k / (8 * h ^ 2))
    ((1 - 4 * α) * k / (6 * h) * (-1 + 2 * h⁻¹)) ((1 - 4 * α) * k / (48 * h) * (1 - h⁻¹))
    ((1 - 4 * α) * k / (6 * h) * (1 + 2 * h⁻¹)) ((-1 + 4 * α) * k / (48 * h) * (1 + h⁻¹))

lemma matrixA₂_def (M : ℕ) (k h α : ℝ) : matrixA₂ M k h α = pentadiagMatrix M
    (1 - 5 * (1 - 4 * α) * k / (8 * h ^ 2)) ((1 - 4 * α) * k / (6 * h) * (-1 + 2 * h⁻¹))
    ((1 - 4 * α) * k / (48 * h) * (1 - h⁻¹)) ((1 - 4 * α) * k / (6 * h) * (1 + 2 * h⁻¹))
    ((-1 + 4 * α) * k / (48 * h) * (1 + h⁻¹)) := by rfl

/-- Operator action of `matrixA₀`: `(A₀ U)_i = U_{i+2} - α k (L_h U)_{i+2}` under homogeneous
two-layer boundary values. -/
theorem matrixA₀_mulVec_eq {M : ℕ} {k h α : ℝ} (hh : h ≠ 0) {U : Fin (M + 1) → ℝ}
    (hbc : HasHomogeneousTwoLayerBC U) (i : Fin (M - 3)) :
    (matrixA₀ M k h α *ᵥ fun r : Fin (M - 3) ↦ valAt U (r.1 + 2)) i =
      valAt U (i.1 + 2) - α * k * valAt (discreteAdvDiffOp h U) (i.1 + 2) :=
  pentadiagMatrix_mulVec_eq (coeff := α * k) hh
    (by ring) (by ring) (by ring) (by ring) (by ring) hbc i

/-- Operator action of `matrixA₁`: `(A₁ U)_i = U_{i+2} + (1 / 2 - α) k (L_h U)_{i+2}` under
homogeneous two-layer boundary values. -/
theorem matrixA₁_mulVec_eq {M : ℕ} {k h α : ℝ} (hh : h ≠ 0) {U : Fin (M + 1) → ℝ}
    (hbc : HasHomogeneousTwoLayerBC U) (i : Fin (M - 3)) :
    (matrixA₁ M k h α *ᵥ fun r : Fin (M - 3) ↦ valAt U (r.1 + 2)) i =
      valAt U (i.1 + 2) + (1 / 2 - α) * k * valAt (discreteAdvDiffOp h U) (i.1 + 2) := by
  rw [matrixA₁_def, pentadiagMatrix_mulVec_eq (coeff := -(1 / 2 - α) * k) hh
    (by ring) (by ring) (by ring) (by ring) (by ring) hbc i]; ring

/-- Operator action of `matrixA`: `(A U)_i = U_{i+2} - ((1 + 4α) / 4) k (L_h U)_{i+2}` under
homogeneous two-layer boundary values. -/
theorem matrixA_mulVec_eq {M : ℕ} {k h α : ℝ} (hh : h ≠ 0) {U : Fin (M + 1) → ℝ}
    (hbc : HasHomogeneousTwoLayerBC U) (i : Fin (M - 3)) :
    (matrixA M k h α *ᵥ fun r : Fin (M - 3) ↦ valAt U (r.1 + 2)) i =
      valAt U (i.1 + 2) - ((1 + 4 * α) / 4) * k * valAt (discreteAdvDiffOp h U) (i.1 + 2) :=
  pentadiagMatrix_mulVec_eq (coeff := ((1 + 4 * α) / 4) * k) hh
    (by ring) (by ring) (by ring) (by ring) (by ring) hbc i

/-- Operator action of `matrixA₂`: `(A₂ U)_i = U_{i+2} + ((1 - 4α) / 4) k (L_h U)_{i+2}` under
homogeneous two-layer boundary values. -/
theorem matrixA₂_mulVec_eq {M : ℕ} {k h α : ℝ} (hh : h ≠ 0) {U : Fin (M + 1) → ℝ}
    (hbc : HasHomogeneousTwoLayerBC U) (i : Fin (M - 3)) :
    (matrixA₂ M k h α *ᵥ fun r : Fin (M - 3) ↦ valAt U (r.1 + 2)) i =
      valAt U (i.1 + 2) + ((1 - 4 * α) / 4) * k * valAt (discreteAdvDiffOp h U) (i.1 + 2) := by
  rw [matrixA₂_def, pentadiagMatrix_mulVec_eq (coeff := -((1 - 4 * α) / 4) * k) hh
    (by ring) (by ring) (by ring) (by ring) (by ring) hbc i]; ring

/-- Discrepancy witness: on the spatially constant linear-in-time exact PDE solution `u(x, t) = t`
with `β ≡ 1 / 2`, `f(x, t) = 1 + t^{1 / 2} / Γ(3 / 2)`, `M = 4`, `N = 1`, `T = 1`, `α = 1 / 4`, the
nodal samples satisfy `IsTwoStepEulerCNSol` exactly whereas `IsTwoStepEulerCNSolPaper` fails due to
the omitted `α` factor in the initial step. -/
theorem not_isTwoStepEulerCNSolPaper_linear_time :
    let β : ℝ → ℝ → ℝ := fun _ _ ↦ 1 / 2
    let f : ℝ → ℝ → ℝ := fun _ t ↦ 1 + t ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2)
    let U : ℕ → Fin 5 → ℝ := fun m _ ↦ gridNodeHalfT (gridStepT 1 1) m
    IsTwoStepEulerCNSol 0 1 1 4 1 (1 / 4) β f (fun _ ↦ 0) id id U ∧
      ¬IsTwoStepEulerCNSolPaper 0 1 1 4 1 (1 / 4) β f (fun _ ↦ 0) id id U := by
  intro β f U
  have hL_const : ∀ c : ℝ,
      valAt (discreteAdvDiffOp (gridStepX 0 1 4) (fun _ : Fin 5 ↦ c)) 2 = 0 := fun c ↦ by
    rw [valAt_discreteAdvDiffOp _ _ (by omega), valAt_fourthOrderSecondDiff _ _ (by omega),
      valAt_fourthOrderFirstDiff _ _ (by omega)]
    repeat rw [valAt_of_le _ (by omega)]
    ring
  have hk : gridStepT 1 1 = 1 := by simp [gridStepT_def]
  have hpow4 : (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) = 2 ∧ (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 ∧
      (3 / 4 : ℝ) ^ (1 - (1 / 2 : ℝ)) = Real.sqrt 3 / 2 ∧
      (5 / 4 : ℝ) ^ (1 - (1 / 2 : ℝ)) = Real.sqrt 5 / 2 ∧
      (5 / 4 : ℝ) ^ (2 - (1 / 2 : ℝ)) = 5 / 4 * (Real.sqrt 5 / 2) := by
    have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
    have h34 : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
      rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
        rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num]
    have h54 : Real.sqrt (5 / 4 : ℝ) = Real.sqrt 5 / 2 := by
      rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
        rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num]
    refine ⟨by rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, h14]; norm_num,
      by rw [← Real.sqrt_eq_rpow, h14],
      by rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, h34],
      by rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, h54],
      by rw [show (2 : ℝ) - 1 / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, ← Real.sqrt_eq_rpow, h54]⟩
  have hG : 0 < Real.Gamma (3 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  constructor
  · rw [isTwoStepEulerCNSol_iff]
    refine ⟨fun _ ↦ by simp [U],
      fun m _ ↦ ⟨valAt_of_le _ (by omega), valAt_of_le _ (by omega)⟩,
      fun _ j hj2 hjM ↦ ?_, fun n hn1 hnN ↦ by omega, fun n hnN j hj2 hjM ↦ ?_⟩
    · have hj : j = 2 := by omega
      subst hj
      simp only [U, hk, hL_const, valAt_halfStepTimeDiff _ _ _ (by omega : 2 ≤ 4),
        valAt_of_le _ (by omega : 2 ≤ 4), gridNodeHalfT_def, gridNodeTShift_def,
        thetaWeightInitAlpha_def, f, β]
      norm_num [hpow4.1, hpow4.2.1]; field_simp [hG.ne']; ring
    · have hn0 : n = 0 := by omega
      have hj : j = 2 := by omega
      subst hn0 hj
      have hcf := caputoCoeffFull_sum_eq (1 / 4) (1 / 2) 0
      have hch := caputoCoeffHalfRepaired_sum_eq (1 / 4) (1 / 2) 0
      simp only [U, hk, hL_const, valAt_of_le _ (by omega : 2 ≤ 4),
        discreteCaputoFull_def, discreteCaputoHalfRepaired_def, thetaWeightFull_def,
        thetaWeightHalfRepaired_def, gridNodeTShift_def, f, β]
      have hdiff_m : ∀ m : ℕ,
          (gridNodeHalfT 1 (m + 1) - gridNodeHalfT 1 m) / (1 / 2 : ℝ) = 1 := fun m ↦ by
        rw [gridNodeHalfT_succ]; ring
      simp only [hdiff_m, mul_one, ← Finset.mul_sum, hcf, hch]
      rw [gridNodeHalfT_def, gridNodeHalfT_def]
      norm_num; ring
  · intro hP
    rw [isTwoStepEulerCNSolPaper_iff] at hP
    have hs0 := hP.2.2.1 Nat.one_pos 2 le_rfl le_rfl
    simp only [U, hk, hL_const, valAt_halfStepTimeDiff _ _ _ (by omega : 2 ≤ 4),
      valAt_of_le _ (by omega : 2 ≤ 4), gridNodeHalfT_def, gridNodeTShift_def,
      thetaWeightInitAlpha_def, f, β] at hs0
    norm_num [hpow4.1, hpow4.2.1] at hs0
    field_simp [hG.ne'] at hs0
    linarith

end SchemeAndMatrices

end

end Papers.arxiv_2205_05077
