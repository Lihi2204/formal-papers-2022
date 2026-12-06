module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam H Nguyen, Marek Kimmel, "Stochastic
   Models of Stem Cells and Their Descendants under Different Criticality Assumptions",
   arXiv:2204.11941, https://arxiv.org/abs/2204.11941v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import Papers.arxiv_2204_11941.Model

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.LinearCombination

/-!
# Closed-Form Gauss Hypergeometric Joint PGF for Non-Critical $B$-Cells (Theorem 1(c))

Formalizes Theorem 1(c) and its Supplement proof from Nam H. Nguyen and Marek Kimmel,
*Stochastic Models of Stem Cells and Their Descendants under Different Criticality Assumptions*
(`arXiv:2204.11941`), giving the closed-form solution of the backward Kolmogorov differential
equation system `(eq:backward_A)`–`(eq:backward_B)` in the non-critical $B$-cell regime
($p \ne q$) in terms of Gauss's ordinary hypergeometric function ${}_2 F_1$ under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2204_11941.noncriticalBMu`: rate ratio $\mu = \lambda_A / (\lambda_B (p - q))$.
- `Papers.arxiv_2204_11941.noncriticalBP`, `Papers.arxiv_2204_11941.noncriticalBZ`,
  `Papers.arxiv_2204_11941.noncriticalBFB`: exponential transformation
  $z(t) = \frac{p^2 - y q^2}{1 - y} e^{\lambda_B (p - q) t}$ and closed-form $B$-cell PGF
  $F_B(x, y, t) = (z(t) - p^2) / (z(t) - q^2)$.
- `Papers.arxiv_2204_11941.noncriticalBTheta1`, `Papers.arxiv_2204_11941.noncriticalBTheta2`,
  `Papers.arxiv_2204_11941.noncriticalBTheta3`: complex hypergeometric parameter combinations
  $\theta_1, \theta_2, \theta_3$.
- `Papers.arxiv_2204_11941.noncriticalBF0Plus`, `Papers.arxiv_2204_11941.noncriticalBF0Minus`,
  `Papers.arxiv_2204_11941.noncriticalBF1Plus`, `Papers.arxiv_2204_11941.noncriticalBF1Minus`:
  Gauss ${}_2 F_1$ building blocks `(F01_theorem4)`.
- `Papers.arxiv_2204_11941.noncriticalBFAOfConst`, `Papers.arxiv_2204_11941.noncriticalBKappa`,
  `Papers.arxiv_2204_11941.noncriticalBConstC`, `Papers.arxiv_2204_11941.noncriticalBFA`:
  general and initial-value-matched $A$-cell PGF `(FA_theorem4)`.
- `Papers.arxiv_2204_11941.hasDerivAt_noncriticalBFB`,
  `Papers.arxiv_2204_11941.hasDerivAt_noncriticalBFAOfConst`,
  `Papers.arxiv_2204_11941.noncriticalBFA_zero`,
  `Papers.arxiv_2204_11941.theorem1c_noncriticalB_pgf`: ODE verification via the
  Riccati-to-Sturm-Liouville-to-Gauss-hypergeometric reduction, initial condition
  $F_A(x, y, 0) = x$, and `SatisfiesBackwardSystem` certificate.

## Source correspondence

- `arxiv.tex`:
  - Section 4.2, Theorem 1(c):
    `noncriticalBMu`, `noncriticalBZ`, `noncriticalBTheta1`, `noncriticalBTheta2`,
    `noncriticalBTheta3`, `noncriticalBF0Plus`, `noncriticalBF0Minus`, `noncriticalBF1Plus`,
    `noncriticalBF1Minus`, `noncriticalBFAOfConst`.
  - Supplement, Proof of Theorem 1(c): `noncriticalBP`, `noncriticalBFB`, `noncriticalBKappa`,
    `noncriticalBConstC`, `noncriticalBFA`, `hasDerivAt_noncriticalBFB`,
    `hasDerivAt_noncriticalBFAOfConst`, `noncriticalBFA_zero`, `theorem1c_noncriticalB_pgf`.
- Note: in the Supplement's formula for $\kappa$ at $\bar{z} = (p^2 - y q^2)/(1 - y)$, the term
  $-\mu(x + y)/4$ corresponds to $-\mu(1 - \alpha)^2 x - \alpha(1 - \alpha)\mu y$ when
  $\alpha = 1/2$; `noncriticalBKappa` uses the exact $\alpha$-dependent expression so that
  $F_A(x, y, 0) = x$ holds for all $\alpha \ne 1$.

## Formalization Notes

- In the Supplement (`Proof of Theorem 1c`), the initial-condition auxiliary constant $\kappa$ is
  written with $-\mu(x + y)/4$ (which equals $-\mu(1 - \alpha)^2 x - \alpha(1 - \alpha)\mu y$
  only at $\alpha = 1/2$); `noncriticalBKappa` uses the general expression valid for all
  $\alpha \ne 1$.
-/

public section

noncomputable section

open Complex
open scoped Topology

namespace Papers.arxiv_2204_11941

/-! ### 1. Definitions for Theorem 1(c) (non-critical $B$-cells) -/

/-- Rate ratio $\mu = \lambda_A / (\lambda_B (p - q))$ for non-critical $B$-cells. -/
@[nolint defsWithUnderscore]
def noncriticalBMu (P : StemCellParams) : ℝ :=
  P.lamA / (P.lamB * (P.p - P.q))

/-- Definitional unfolding of `noncriticalBMu`. -/
theorem noncriticalBMu_def (P : StemCellParams) :
    noncriticalBMu P = P.lamA / (P.lamB * (P.p - P.q)) := by rfl

/-- Initial-condition scale constant $P = (p^2 - y q^2) / (1 - y)$ in the non-critical
$B$-cell transformation. -/
@[nolint defsWithUnderscore]
def noncriticalBP (P : StemCellParams) (y : ℂ) : ℂ :=
  ((P.p : ℂ) ^ 2 - y * (P.q : ℂ) ^ 2) / (1 - y)

/-- Definitional unfolding of `noncriticalBP`. -/
theorem noncriticalBP_def (P : StemCellParams) (y : ℂ) :
    noncriticalBP P y = ((P.p : ℂ) ^ 2 - y * (P.q : ℂ) ^ 2) / (1 - y) := by rfl

/-- Transformed time coordinate $z(t) = \frac{p^2 - y q^2}{1 - y} e^{\lambda_B (p - q) t}$. -/
@[nolint defsWithUnderscore]
def noncriticalBZ (P : StemCellParams) (y : ℂ) (t : ℝ) : ℂ :=
  noncriticalBP P y * Complex.exp ((P.lamB : ℂ) * ((P.p : ℂ) - (P.q : ℂ)) * (t : ℂ))

/-- Definitional unfolding of `noncriticalBZ`. -/
theorem noncriticalBZ_def (P : StemCellParams) (y : ℂ) (t : ℝ) :
    noncriticalBZ P y t =
      noncriticalBP P y * Complex.exp ((P.lamB : ℂ) * ((P.p : ℂ) - (P.q : ℂ)) * (t : ℂ)) := by rfl

/-- Closed-form $B$-cell generating function $F_B(x, y, t) = (z(t) - p^2) / (z(t) - q^2)$ for
non-critical $B$-cells. -/
@[nolint defsWithUnderscore]
def noncriticalBFB (P : StemCellParams) (_x y : ℂ) (t : ℝ) : ℂ :=
  (noncriticalBZ P y t - (P.p : ℂ) ^ 2) / (noncriticalBZ P y t - (P.q : ℂ) ^ 2)

/-- Definitional unfolding of `noncriticalBFB`. -/
theorem noncriticalBFB_def (P : StemCellParams) (x y : ℂ) (t : ℝ) :
    noncriticalBFB P x y t =
      (noncriticalBZ P y t - (P.p : ℂ) ^ 2) / (noncriticalBZ P y t - (P.q : ℂ) ^ 2) := by rfl

/-- Parameter $\theta_1 = \mu \sqrt{q^2 - 4\alpha(1 - \alpha)p^2} / q$ in Theorem 1(c), using the
principal complex square root `w ^ ((1 : ℂ) / 2)`. -/
@[nolint defsWithUnderscore]
def noncriticalBTheta1 (P : StemCellParams) : ℂ :=
  (noncriticalBMu P : ℂ) *
    (((P.q : ℂ) ^ 2 - 4 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) * (P.p : ℂ) ^ 2) ^
      ((1 : ℂ) / 2)) / (P.q : ℂ)

/-- Definitional unfolding of `noncriticalBTheta1`. -/
theorem noncriticalBTheta1_def (P : StemCellParams) :
    noncriticalBTheta1 P =
      (noncriticalBMu P : ℂ) *
        (((P.q : ℂ) ^ 2 - 4 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) * (P.p : ℂ) ^ 2) ^
          ((1 : ℂ) / 2)) / (P.q : ℂ) := by rfl

/-- Parameter $\theta_2 = \sqrt{q^2 - 4\alpha(1 - \alpha)\mu(p - q)} / q$ in Theorem 1(c), using
the principal complex square root `w ^ ((1 : ℂ) / 2)`. -/
@[nolint defsWithUnderscore]
def noncriticalBTheta2 (P : StemCellParams) : ℂ :=
  (((P.q : ℂ) ^ 2 -
      4 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) * (noncriticalBMu P : ℂ) *
        ((P.p : ℂ) - (P.q : ℂ))) ^ ((1 : ℂ) / 2)) / (P.q : ℂ)

/-- Definitional unfolding of `noncriticalBTheta2`. -/
theorem noncriticalBTheta2_def (P : StemCellParams) :
    noncriticalBTheta2 P =
      (((P.q : ℂ) ^ 2 -
          4 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) * (noncriticalBMu P : ℂ) *
            ((P.p : ℂ) - (P.q : ℂ))) ^ ((1 : ℂ) / 2)) / (P.q : ℂ) := by rfl

/-- Parameter $\theta_3 = \mu |1 - 2\alpha|$ in Theorem 1(c). -/
@[nolint defsWithUnderscore]
def noncriticalBTheta3 (P : StemCellParams) : ℂ :=
  (noncriticalBMu P : ℂ) * (|1 - 2 * P.alpha| : ℝ)

/-- Definitional unfolding of `noncriticalBTheta3`. -/
theorem noncriticalBTheta3_def (P : StemCellParams) :
    noncriticalBTheta3 P = (noncriticalBMu P : ℂ) * (|1 - 2 * P.alpha| : ℝ) := by rfl

/-- Hypergeometric function $F_0^+(z)$ from `(F01_theorem4)`. -/
@[nolint defsWithUnderscore]
def noncriticalBF0Plus (P : StemCellParams) (z : ℂ) : ℂ :=
  ordinaryHypergeometric
    ((1 + noncriticalBTheta1 P + noncriticalBTheta2 P + noncriticalBTheta3 P) / 2)
    ((1 + noncriticalBTheta1 P + noncriticalBTheta2 P - noncriticalBTheta3 P) / 2)
    (1 + noncriticalBTheta1 P) (z / (P.q : ℂ) ^ 2)

/-- Definitional unfolding of `noncriticalBF0Plus`. -/
theorem noncriticalBF0Plus_def (P : StemCellParams) (z : ℂ) :
    noncriticalBF0Plus P z =
      ordinaryHypergeometric
        ((1 + noncriticalBTheta1 P + noncriticalBTheta2 P + noncriticalBTheta3 P) / 2)
        ((1 + noncriticalBTheta1 P + noncriticalBTheta2 P - noncriticalBTheta3 P) / 2)
        (1 + noncriticalBTheta1 P) (z / (P.q : ℂ) ^ 2) := by rfl

/-- Hypergeometric function $F_0^-(z)$ from `(F01_theorem4)`. -/
@[nolint defsWithUnderscore]
def noncriticalBF0Minus (P : StemCellParams) (z : ℂ) : ℂ :=
  ordinaryHypergeometric
    ((1 - noncriticalBTheta1 P + noncriticalBTheta2 P + noncriticalBTheta3 P) / 2)
    ((1 - noncriticalBTheta1 P + noncriticalBTheta2 P - noncriticalBTheta3 P) / 2)
    (1 - noncriticalBTheta1 P) (z / (P.q : ℂ) ^ 2)

/-- Definitional unfolding of `noncriticalBF0Minus`. -/
theorem noncriticalBF0Minus_def (P : StemCellParams) (z : ℂ) :
    noncriticalBF0Minus P z =
      ordinaryHypergeometric
        ((1 - noncriticalBTheta1 P + noncriticalBTheta2 P + noncriticalBTheta3 P) / 2)
        ((1 - noncriticalBTheta1 P + noncriticalBTheta2 P - noncriticalBTheta3 P) / 2)
        (1 - noncriticalBTheta1 P) (z / (P.q : ℂ) ^ 2) := by rfl

/-- Shifted hypergeometric function $F_1^+(z)$ from `(F01_theorem4)`. -/
@[nolint defsWithUnderscore]
def noncriticalBF1Plus (P : StemCellParams) (z : ℂ) : ℂ :=
  ordinaryHypergeometric
    (1 + (1 + noncriticalBTheta1 P + noncriticalBTheta2 P + noncriticalBTheta3 P) / 2)
    (1 + (1 + noncriticalBTheta1 P + noncriticalBTheta2 P - noncriticalBTheta3 P) / 2)
    (2 + noncriticalBTheta1 P) (z / (P.q : ℂ) ^ 2)

/-- Definitional unfolding of `noncriticalBF1Plus`. -/
theorem noncriticalBF1Plus_def (P : StemCellParams) (z : ℂ) :
    noncriticalBF1Plus P z =
      ordinaryHypergeometric
        (1 + (1 + noncriticalBTheta1 P + noncriticalBTheta2 P + noncriticalBTheta3 P) / 2)
        (1 + (1 + noncriticalBTheta1 P + noncriticalBTheta2 P - noncriticalBTheta3 P) / 2)
        (2 + noncriticalBTheta1 P) (z / (P.q : ℂ) ^ 2) := by rfl

/-- Shifted hypergeometric function $F_1^-(z)$ from `(F01_theorem4)`. -/
@[nolint defsWithUnderscore]
def noncriticalBF1Minus (P : StemCellParams) (z : ℂ) : ℂ :=
  ordinaryHypergeometric
    (1 + (1 - noncriticalBTheta1 P + noncriticalBTheta2 P + noncriticalBTheta3 P) / 2)
    (1 + (1 - noncriticalBTheta1 P + noncriticalBTheta2 P - noncriticalBTheta3 P) / 2)
    (2 - noncriticalBTheta1 P) (z / (P.q : ℂ) ^ 2)

/-- Definitional unfolding of `noncriticalBF1Minus`. -/
theorem noncriticalBF1Minus_def (P : StemCellParams) (z : ℂ) :
    noncriticalBF1Minus P z =
      ordinaryHypergeometric
        (1 + (1 - noncriticalBTheta1 P + noncriticalBTheta2 P + noncriticalBTheta3 P) / 2)
        (1 + (1 - noncriticalBTheta1 P + noncriticalBTheta2 P - noncriticalBTheta3 P) / 2)
        (2 - noncriticalBTheta1 P) (z / (P.q : ℂ) ^ 2) := by rfl

/-- General solution $F_A(z)$ with integration constant $C$ from `(FA_theorem4)`. -/
@[nolint defsWithUnderscore]
def noncriticalBFAOfConst (P : StemCellParams) (C z : ℂ) : ℂ :=
  let μ : ℂ := (noncriticalBMu P : ℂ)
  let α : ℂ := (P.alpha : ℂ)
  let p : ℂ := (P.p : ℂ)
  let q : ℂ := (P.q : ℂ)
  let θ₁ : ℂ := noncriticalBTheta1 P
  let θ₂ : ℂ := noncriticalBTheta2 P
  let θ₃ : ℂ := noncriticalBTheta3 P
  let numPlus : ℂ :=
    (1 + θ₁) / 2 * z ^ (-(1 - θ₁) / 2) * noncriticalBF0Plus P z +
      ((1 + θ₁ + θ₂) ^ 2 - θ₃ ^ 2) / (4 * q ^ 2 * (1 + θ₁)) * z ^ ((1 + θ₁) / 2) *
        noncriticalBF1Plus P z
  let numMinus : ℂ :=
    (1 - θ₁) / 2 * z ^ (-(1 + θ₁) / 2) * noncriticalBF0Minus P z +
      ((1 - θ₁ + θ₂) ^ 2 - θ₃ ^ 2) / (4 * q ^ 2 * (1 - θ₁)) * z ^ ((1 - θ₁) / 2) *
        noncriticalBF1Minus P z
  let denom : ℂ :=
    z ^ ((1 + θ₁) / 2) * noncriticalBF0Plus P z + C * z ^ ((1 - θ₁) / 2) * noncriticalBF0Minus P z
  (-z / (μ * (1 - α) ^ 2)) *
    ((numPlus + C * numMinus) / denom + (1 + θ₂) / (2 * (z - q ^ 2)) -
      (1 / z - (μ / z) * (2 * α * (1 - α) * ((z - p ^ 2) / (z - q ^ 2)) - 1)) / 2)

/-- Definitional unfolding of `noncriticalBFAOfConst`. -/
theorem noncriticalBFAOfConst_def (P : StemCellParams) (C z : ℂ) :
    noncriticalBFAOfConst P C z =
      let μ : ℂ := (noncriticalBMu P : ℂ)
      let α : ℂ := (P.alpha : ℂ)
      let p : ℂ := (P.p : ℂ)
      let q : ℂ := (P.q : ℂ)
      let θ₁ : ℂ := noncriticalBTheta1 P
      let θ₂ : ℂ := noncriticalBTheta2 P
      let θ₃ : ℂ := noncriticalBTheta3 P
      let numPlus : ℂ :=
        (1 + θ₁) / 2 * z ^ (-(1 - θ₁) / 2) * noncriticalBF0Plus P z +
          ((1 + θ₁ + θ₂) ^ 2 - θ₃ ^ 2) / (4 * q ^ 2 * (1 + θ₁)) * z ^ ((1 + θ₁) / 2) *
            noncriticalBF1Plus P z
      let numMinus : ℂ :=
        (1 - θ₁) / 2 * z ^ (-(1 + θ₁) / 2) * noncriticalBF0Minus P z +
          ((1 - θ₁ + θ₂) ^ 2 - θ₃ ^ 2) / (4 * q ^ 2 * (1 - θ₁)) * z ^ ((1 - θ₁) / 2) *
            noncriticalBF1Minus P z
      let denom : ℂ :=
        z ^ ((1 + θ₁) / 2) * noncriticalBF0Plus P z +
          C * z ^ ((1 - θ₁) / 2) * noncriticalBF0Minus P z
      (-z / (μ * (1 - α) ^ 2)) *
        ((numPlus + C * numMinus) / denom + (1 + θ₂) / (2 * (z - q ^ 2)) -
          (1 / z - (μ / z) * (2 * α * (1 - α) * ((z - p ^ 2) / (z - q ^ 2)) - 1)) / 2) := by rfl

/-- Initial-condition logarithmic derivative ratio $\kappa$ at $\bar{z} = (p^2 - y q^2)/(1 - y)$
satisfying $F_A(\bar{z}) = x$. -/
@[nolint defsWithUnderscore]
def noncriticalBKappa (P : StemCellParams) (x y : ℂ) : ℂ :=
  let zBar : ℂ := noncriticalBP P y
  let μ : ℂ := (noncriticalBMu P : ℂ)
  let α : ℂ := (P.alpha : ℂ)
  let q : ℂ := (P.q : ℂ)
  (1 / zBar) * (-μ * (1 - α) ^ 2 * x + (1 + μ - 2 * α * (1 - α) * μ * y) / 2) -
    (1 + noncriticalBTheta2 P) / (2 * (zBar - q ^ 2))

/-- Definitional unfolding of `noncriticalBKappa`. -/
theorem noncriticalBKappa_def (P : StemCellParams) (x y : ℂ) :
    noncriticalBKappa P x y =
      let zBar : ℂ := noncriticalBP P y
      let μ : ℂ := (noncriticalBMu P : ℂ)
      let α : ℂ := (P.alpha : ℂ)
      let q : ℂ := (P.q : ℂ)
      (1 / zBar) * (-μ * (1 - α) ^ 2 * x + (1 + μ - 2 * α * (1 - α) * μ * y) / 2) -
        (1 + noncriticalBTheta2 P) / (2 * (zBar - q ^ 2)) := by rfl

/-- Integration constant $C$ determined by the initial condition $F_A(\bar{z}) = x$ (Supplement,
Proof of Theorem 1(c)). -/
@[nolint defsWithUnderscore]
def noncriticalBConstC (P : StemCellParams) (x y : ℂ) : ℂ :=
  let zBar : ℂ := noncriticalBP P y
  let q : ℂ := (P.q : ℂ)
  let θ₁ : ℂ := noncriticalBTheta1 P
  let θ₂ : ℂ := noncriticalBTheta2 P
  let θ₃ : ℂ := noncriticalBTheta3 P
  let κ : ℂ := noncriticalBKappa P x y
  let aPlus : ℂ := zBar ^ ((1 + θ₁) / 2) * noncriticalBF0Plus P zBar
  let bPlus : ℂ :=
    (1 + θ₁) / 2 * zBar ^ (-(1 - θ₁) / 2) * noncriticalBF0Plus P zBar +
      ((1 + θ₁ + θ₂) ^ 2 - θ₃ ^ 2) / (4 * q ^ 2 * (1 + θ₁)) * zBar ^ ((1 + θ₁) / 2) *
        noncriticalBF1Plus P zBar
  let aMinus : ℂ := zBar ^ ((1 - θ₁) / 2) * noncriticalBF0Minus P zBar
  let bMinus : ℂ :=
    (1 - θ₁) / 2 * zBar ^ (-(1 + θ₁) / 2) * noncriticalBF0Minus P zBar +
      ((1 - θ₁ + θ₂) ^ 2 - θ₃ ^ 2) / (4 * q ^ 2 * (1 - θ₁)) * zBar ^ ((1 - θ₁) / 2) *
        noncriticalBF1Minus P zBar
  (aPlus * κ - bPlus) / (bMinus - aMinus * κ)

/-- Definitional unfolding of `noncriticalBConstC`. -/
theorem noncriticalBConstC_def (P : StemCellParams) (x y : ℂ) :
    noncriticalBConstC P x y =
      let zBar : ℂ := noncriticalBP P y
      let q : ℂ := (P.q : ℂ)
      let θ₁ : ℂ := noncriticalBTheta1 P
      let θ₂ : ℂ := noncriticalBTheta2 P
      let θ₃ : ℂ := noncriticalBTheta3 P
      let κ : ℂ := noncriticalBKappa P x y
      let aPlus : ℂ := zBar ^ ((1 + θ₁) / 2) * noncriticalBF0Plus P zBar
      let bPlus : ℂ :=
        (1 + θ₁) / 2 * zBar ^ (-(1 - θ₁) / 2) * noncriticalBF0Plus P zBar +
          ((1 + θ₁ + θ₂) ^ 2 - θ₃ ^ 2) / (4 * q ^ 2 * (1 + θ₁)) * zBar ^ ((1 + θ₁) / 2) *
            noncriticalBF1Plus P zBar
      let aMinus : ℂ := zBar ^ ((1 - θ₁) / 2) * noncriticalBF0Minus P zBar
      let bMinus : ℂ :=
        (1 - θ₁) / 2 * zBar ^ (-(1 + θ₁) / 2) * noncriticalBF0Minus P zBar +
          ((1 - θ₁ + θ₂) ^ 2 - θ₃ ^ 2) / (4 * q ^ 2 * (1 - θ₁)) * zBar ^ ((1 - θ₁) / 2) *
            noncriticalBF1Minus P zBar
      (aPlus * κ - bPlus) / (bMinus - aMinus * κ) := by rfl

/-- Closed-form $A$-cell generating function $F_A(x, y, t)$ for non-critical $B$-cells
(Theorem 1(c)). -/
@[nolint defsWithUnderscore]
def noncriticalBFA (P : StemCellParams) (x y : ℂ) (t : ℝ) : ℂ :=
  noncriticalBFAOfConst P (noncriticalBConstC P x y) (noncriticalBZ P y t)

/-- Definitional unfolding of `noncriticalBFA`. -/
theorem noncriticalBFA_def (P : StemCellParams) (x y : ℂ) (t : ℝ) :
    noncriticalBFA P x y t =
      noncriticalBFAOfConst P (noncriticalBConstC P x y) (noncriticalBZ P y t) := by rfl

/-! ### 2. $B$-cell backward equation and initial value -/

private lemma noncriticalBZ_zero (P : StemCellParams) (y : ℂ) :
    noncriticalBZ P y 0 = noncriticalBP P y := by
  simp [noncriticalBZ]

private lemma hasDerivAt_noncriticalBZ (P : StemCellParams) (y : ℂ) (t : ℝ) :
    HasDerivAt (noncriticalBZ P y)
      ((P.lamB : ℂ) * ((P.p : ℂ) - (P.q : ℂ)) * noncriticalBZ P y t) t := by
  set c : ℂ := (P.lamB : ℂ) * ((P.p : ℂ) - (P.q : ℂ))
  have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) (c * 1) t :=
    (Complex.ofRealCLM.hasDerivAt).const_mul c
  refine ((hlin.cexp).const_mul (noncriticalBP P y)).congr_deriv ?_
  dsimp only [noncriticalBZ, c]
  ring

private lemma p_sq_sub_q_sq (P : StemCellParams) :
    (P.p : ℂ) ^ 2 - (P.q : ℂ) ^ 2 = (P.p : ℂ) - (P.q : ℂ) := by
  have hpq : (P.p : ℂ) + (P.q : ℂ) = 1 := by exact_mod_cast P.p_add_q
  linear_combination ((P.p : ℂ) - (P.q : ℂ)) * hpq

private lemma noncriticalBP_sub_p_sq {P : StemCellParams} {y : ℂ} (hy : y ≠ 1) :
    noncriticalBP P y - (P.p : ℂ) ^ 2 = y * ((P.p : ℂ) - (P.q : ℂ)) / (1 - y) := by
  have hy1 : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  rw [noncriticalBP, div_sub' hy1]; congr 1; linear_combination y * p_sq_sub_q_sq P

private lemma noncriticalBP_sub_q_sq {P : StemCellParams} {y : ℂ} (hy : y ≠ 1) :
    noncriticalBP P y - (P.q : ℂ) ^ 2 = ((P.p : ℂ) - (P.q : ℂ)) / (1 - y) := by
  have hy1 : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  rw [noncriticalBP, div_sub' hy1]; congr 1; linear_combination p_sq_sub_q_sq P

private lemma noncriticalBFB_zero {P : StemCellParams} (hP : P.IsNoncriticalB) {y : ℂ}
    (hy : y ≠ 1) (x : ℂ) : noncriticalBFB P x y 0 = y := by
  have hy1 : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hpq : (P.p : ℂ) - (P.q : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hP)
  rw [noncriticalBFB, noncriticalBZ_zero, noncriticalBP_sub_p_sq hy, noncriticalBP_sub_q_sq hy]
  field_simp [hy1, hpq]

/-- `noncriticalBFB` solves the backward Kolmogorov differential equation `(eq:backward_B)`
whenever `noncriticalBZ P y t - (P.q : ℂ) ^ 2 ≠ 0`. -/
theorem hasDerivAt_noncriticalBFB (P : StemCellParams) (x y : ℂ) (FA : ℝ → ℂ) {t : ℝ}
    (hz : noncriticalBZ P y t - (P.q : ℂ) ^ 2 ≠ 0) :
    HasDerivAt (noncriticalBFB P x y)
      (-(P.lamB : ℂ) * noncriticalBFB P x y t +
        (P.lamB : ℂ) * progenyPGFB (P.p : ℂ) (P.q : ℂ) (FA t) (noncriticalBFB P x y t)) t := by
  have hz' := hasDerivAt_noncriticalBZ P y t
  have hnum : HasDerivAt (fun s : ℝ ↦ noncriticalBZ P y s - (P.p : ℂ) ^ 2)
      ((P.lamB : ℂ) * ((P.p : ℂ) - (P.q : ℂ)) * noncriticalBZ P y t) t := hz'.sub_const _
  have hden : HasDerivAt (fun s : ℝ ↦ noncriticalBZ P y s - (P.q : ℂ) ^ 2)
      ((P.lamB : ℂ) * ((P.p : ℂ) - (P.q : ℂ)) * noncriticalBZ P y t) t := hz'.sub_const _
  refine (hnum.div hden hz).congr_deriv ?_
  rw [progenyPGFB_def]
  dsimp only [noncriticalBFB]
  have hpq : (P.p : ℂ) + (P.q : ℂ) = 1 := by exact_mod_cast P.p_add_q
  have hq_eq : (P.q : ℂ) = 1 - (P.p : ℂ) := by linear_combination hpq
  field_simp [hz]
  rw [hq_eq]
  ring

/-! ### 3. Gauss hypergeometric ODE and Sturm-Liouville branch helpers -/

private lemma hasDerivAt_hgCompose (a b c q z : ℂ) (hq : q ≠ 0)
    (hc : ∀ n : ℕ, c + n ≠ 0) (hz : ‖z / q ^ 2‖ < 1) :
    HasDerivAt (fun w : ℂ ↦ ordinaryHypergeometric a b c (w / q ^ 2))
      (a * b / (q ^ 2 * c) * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) (z / q ^ 2)) z := by
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hlin : HasDerivAt (fun w : ℂ ↦ w / q ^ 2) (1 / q ^ 2) z := by
    simpa using (hasDerivAt_id z).div_const (q ^ 2)
  refine ((hasDerivAt_ordinaryHypergeometric a b hc hz).comp z hlin).congr_deriv ?_
  field_simp [hq2, hc 0]

private lemma hgCompose_ode (a b c q z : ℂ) (hq : q ≠ 0)
    (hc : ∀ n : ℕ, c + n ≠ 0) (hz : ‖z / q ^ 2‖ < 1) :
    let f0 := ordinaryHypergeometric a b c (z / q ^ 2)
    let f1 := a * b / (q ^ 2 * c) * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) (z / q ^ 2)
    let f2 := (a * b / (q ^ 2 * c)) * ((a + 1) * (b + 1) / (q ^ 2 * (c + 1))) *
      ordinaryHypergeometric (a + 2) (b + 2) (c + 2) (z / q ^ 2)
    z * (q ^ 2 - z) * f2 + (c * q ^ 2 - (a + b + 1) * z) * f1 - a * b * f0 = 0 := by
  intro f0 f1 f2
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hc1 : ∀ n : ℕ, (c + 1) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hc (n + 1)
  have hc1_0 : c + 1 ≠ 0 := by simpa using hc1 0
  have hode := ordinaryHypergeometric_ode a b hc hz
  have hd_nhd : deriv (ordinaryHypergeometric a b c) =ᶠ[𝓝 (z / q ^ 2)]
      fun w ↦ a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show z / q ^ 2 ∈ Metric.ball (0 : ℂ) 1 by
      simpa [Metric.mem_ball, dist_zero_right] using hz)] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact deriv_ordinaryHypergeometric a b hc hw
  have hd1 : deriv (ordinaryHypergeometric a b c) (z / q ^ 2) =
      a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) (z / q ^ 2) :=
    deriv_ordinaryHypergeometric a b hc hz
  have hd2 : deriv (deriv (ordinaryHypergeometric a b c)) (z / q ^ 2) =
      (a * b / c) * ((a + 1) * (b + 1) / (c + 1) *
        ordinaryHypergeometric (a + 2) (b + 2) (c + 2) (z / q ^ 2)) := by
    rw [Filter.EventuallyEq.deriv_eq hd_nhd,
      ((hasDerivAt_ordinaryHypergeometric (a + 1) (b + 1) hc1 hz).const_mul (a * b / c)).deriv]
    simp [add_assoc, one_add_one_eq_two]
  rw [hd1, hd2] at hode
  dsimp only [f0, f1, f2]
  rw [← hode]
  simp only [add_assoc]
  field_simp [hq2, hc0, hc1_0]

private def branchVal (r a b c q z : ℂ) : ℂ :=
  z ^ r * ordinaryHypergeometric a b c (z / q ^ 2)

private def branchDeriv (r a b c q z : ℂ) : ℂ :=
  r * z ^ (r - 1) * ordinaryHypergeometric a b c (z / q ^ 2) +
    a * b / (q ^ 2 * c) * z ^ r * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) (z / q ^ 2)

private def branchDeriv2 (r a b c q z : ℂ) : ℂ :=
  r * (r - 1) * z ^ (r - 2) * ordinaryHypergeometric a b c (z / q ^ 2) +
    2 * r * (a * b / (q ^ 2 * c)) * z ^ (r - 1) *
      ordinaryHypergeometric (a + 1) (b + 1) (c + 1) (z / q ^ 2) +
    (a * b / (q ^ 2 * c)) * ((a + 1) * (b + 1) / (q ^ 2 * (c + 1))) * z ^ r *
      ordinaryHypergeometric (a + 2) (b + 2) (c + 2) (z / q ^ 2)

private lemma hasDerivAt_branchVal (r a b c q z : ℂ) (hq : q ≠ 0)
    (hz : z ∈ Complex.slitPlane) (hc : ∀ n : ℕ, c + n ≠ 0) (hzn : ‖z / q ^ 2‖ < 1) :
    HasDerivAt (branchVal r a b c q) (branchDeriv r a b c q z) z := by
  have hp : HasDerivAt (fun w : ℂ ↦ w ^ r) (r * z ^ (r - 1) * 1) z :=
    (hasDerivAt_id z).cpow_const hz
  have hf := hasDerivAt_hgCompose a b c q z hq hc hzn
  refine (hp.mul hf).congr_deriv ?_
  dsimp only [branchDeriv]
  ring

private lemma hasDerivAt_branchDeriv (r a b c q z : ℂ) (hq : q ≠ 0)
    (hz : z ∈ Complex.slitPlane) (hc : ∀ n : ℕ, c + n ≠ 0) (hzn : ‖z / q ^ 2‖ < 1) :
    HasDerivAt (branchDeriv r a b c q) (branchDeriv2 r a b c q z) z := by
  have hc1 : ∀ n : ℕ, (c + 1) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hc (n + 1)
  have hp1 : HasDerivAt (fun w : ℂ ↦ w ^ (r - 1)) ((r - 1) * z ^ (r - 1 - 1) * 1) z :=
    (hasDerivAt_id z).cpow_const hz
  have hp0 : HasDerivAt (fun w : ℂ ↦ w ^ r) (r * z ^ (r - 1) * 1) z :=
    (hasDerivAt_id z).cpow_const hz
  have hf0 := hasDerivAt_hgCompose a b c q z hq hc hzn
  have hf1 := hasDerivAt_hgCompose (a + 1) (b + 1) (c + 1) q z hq hc1 hzn
  have hterm1 := (hp1.const_mul r).mul hf0
  have hterm2 := (hp0.const_mul (a * b / (q ^ 2 * c))).mul hf1
  refine (hterm1.add hterm2).congr_deriv ?_
  dsimp only [branchDeriv2]
  have hr2 : r - 1 - 1 = r - 2 := by ring
  rw [hr2]
  simp only [add_assoc, one_add_one_eq_two]
  ring

private lemma branch_sl_ode (r a b c θ₂ θ₃ q z : ℂ) (hq : q ≠ 0)
    (hc : ∀ n : ℕ, c + n ≠ 0) (hzn : ‖z / q ^ 2‖ < 1)
    (hz0 : z ≠ 0) (hzq : z - q ^ 2 ≠ 0)
    (hc_eq : c = 2 * r) (hab_sum : a + b = 2 * r + θ₂)
    (hab_prod : a * b = ((2 * r + θ₂) ^ 2 - θ₃ ^ 2) / 4) :
    let pot : ℂ := 1 / (z * (z - q ^ 2)) *
      (q ^ 2 * (4 * r * (r - 1)) / (4 * z) +
        q ^ 2 * (θ₂ ^ 2 - 1) / (4 * (q ^ 2 - z)) + (1 - θ₃ ^ 2) / 4)
    branchDeriv2 r a b c q z + ((1 + θ₂) / (z - q ^ 2)) * branchDeriv r a b c q z +
      (((1 + θ₂) * (θ₂ - 1)) / (4 * (z - q ^ 2) ^ 2) + pot) * branchVal r a b c q z = 0 := by
  intro pot
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hqz_eq : q ^ 2 - z = -(z - q ^ 2) := by ring
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hc1 : c + 1 ≠ 0 := by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hc 1
  have hzr1 : z ^ (r - 1) = z ^ r / z := by
    rw [Complex.cpow_sub _ _ hz0, Complex.cpow_one]
  have hzr2 : z ^ (r - 2) = z ^ r / z ^ 2 := by
    rw [Complex.cpow_sub _ _ hz0, Complex.cpow_two]
  have hab1 : (a + 1) * (b + 1) = a * b + (a + b) + 1 := by ring
  have hode := hgCompose_ode a b c q z hq hc hzn
  dsimp only at hode
  have hsum :
      (branchDeriv2 r a b c q z + ((1 + θ₂) / (z - q ^ 2)) * branchDeriv r a b c q z +
        (((1 + θ₂) * (θ₂ - 1)) / (4 * (z - q ^ 2) ^ 2) + pot) * branchVal r a b c q z) +
      (z ^ r / (z * (z - q ^ 2))) *
        (z * (q ^ 2 - z) * ((a * b / (q ^ 2 * c)) * ((a + 1) * (b + 1) / (q ^ 2 * (c + 1))) *
          ordinaryHypergeometric (a + 2) (b + 2) (c + 2) (z / q ^ 2)) +
          (c * q ^ 2 - (a + b + 1) * z) * (a * b / (q ^ 2 * c) *
            ordinaryHypergeometric (a + 1) (b + 1) (c + 1) (z / q ^ 2)) -
          a * b * ordinaryHypergeometric a b c (z / q ^ 2)) = 0 := by
    dsimp only [branchVal, branchDeriv, branchDeriv2, pot]
    rw [hzr1, hzr2, hab1]
    set F0 := ordinaryHypergeometric a b c (z / q ^ 2)
    set F1 := ordinaryHypergeometric (a + 1) (b + 1) (c + 1) (z / q ^ 2)
    set F2 := ordinaryHypergeometric (a + 2) (b + 2) (c + 2) (z / q ^ 2)
    set zr := z ^ r
    clear_value F0 F1 F2 zr
    rw [hqz_eq, hab_prod]
    field_simp [hq2, hc0, hc1, hz0, hzq]
    rw [hc_eq, hab_sum]; ring
  rw [hode, mul_zero, add_zero] at hsum; exact hsum

/-! ### 4. Parameter identities and Riccati ODE verification -/

private lemma noncriticalBMu_ne_zero {P : StemCellParams} (hP : P.IsNoncriticalB) :
    (noncriticalBMu P : ℂ) ≠ 0 := by
  have hpq : P.p - P.q ≠ 0 := sub_ne_zero.mpr hP
  have hmu : noncriticalBMu P ≠ 0 :=
    div_ne_zero P.lamA_pos.ne' (mul_ne_zero P.lamB_pos.ne' hpq)
  exact_mod_cast hmu

private lemma theta1_sq (P : StemCellParams) :
    (noncriticalBTheta1 P) ^ 2 = (noncriticalBMu P : ℂ) ^ 2 *
      ((P.q : ℂ) ^ 2 - 4 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) * (P.p : ℂ) ^ 2) /
      (P.q : ℂ) ^ 2 := by
  dsimp only [noncriticalBTheta1]
  rw [div_pow, mul_pow]
  simp [one_div]

private lemma theta2_sq (P : StemCellParams) :
    (noncriticalBTheta2 P) ^ 2 = ((P.q : ℂ) ^ 2 -
      4 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) * (noncriticalBMu P : ℂ) *
        ((P.p : ℂ) - (P.q : ℂ))) / (P.q : ℂ) ^ 2 := by
  dsimp only [noncriticalBTheta2]
  rw [div_pow]
  simp [one_div]

private lemma theta3_sq (P : StemCellParams) :
    (noncriticalBTheta3 P) ^ 2 =
      (noncriticalBMu P : ℂ) ^ 2 * (1 - 2 * (P.alpha : ℂ)) ^ 2 := by
  dsimp only [noncriticalBTheta3]
  rw [mul_pow]
  congr 1
  have habs : (|1 - 2 * P.alpha| : ℝ) ^ 2 = (1 - 2 * P.alpha) ^ 2 := sq_abs _
  exact_mod_cast habs

private def noncriticalBPotential (P : StemCellParams) (z : ℂ) : ℂ :=
  (1 - (noncriticalBMu P : ℂ) ^ 2) / (4 * z ^ 2) +
    (noncriticalBMu P : ℂ) * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) / (z * (z - (P.q : ℂ) ^ 2)) *
      ((noncriticalBMu P : ℂ) * (z - (P.p : ℂ) ^ 2) / z +
        ((P.p : ℂ) - (P.q : ℂ)) / (z - (P.q : ℂ) ^ 2))

private lemma noncriticalBPotential_eq {P : StemCellParams} (hq : P.q ≠ 0) {z : ℂ}
    (hz0 : z ≠ 0) (hzq : z - (P.q : ℂ) ^ 2 ≠ 0) :
    1 / (z * (z - (P.q : ℂ) ^ 2)) *
      ((P.q : ℂ) ^ 2 * ((noncriticalBTheta1 P) ^ 2 - 1) / (4 * z) +
        (P.q : ℂ) ^ 2 * ((noncriticalBTheta2 P) ^ 2 - 1) / (4 * ((P.q : ℂ) ^ 2 - z)) +
        (1 - (noncriticalBTheta3 P) ^ 2) / 4) =
      noncriticalBPotential P z := by
  have hqc : (P.q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hq2 : (P.q : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hqc
  have hqz : (P.q : ℂ) ^ 2 - z ≠ 0 := neg_ne_zero.mp (by simpa [neg_sub] using hzq)
  rw [theta1_sq, theta2_sq, theta3_sq]; dsimp only [noncriticalBPotential]
  field_simp [hqc, hq2, hz0, hzq, hqz]; ring

private lemma sub_q_sq_ne_zero_of_norm_div_lt_one {P : StemCellParams} (hq : P.q ≠ 0) {z : ℂ}
    (hz_norm : ‖z / (P.q : ℂ) ^ 2‖ < 1) : z - (P.q : ℂ) ^ 2 ≠ 0 := by
  intro h
  have hz : z = (P.q : ℂ) ^ 2 := sub_eq_zero.mp h
  have hqc : (P.q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hq2 : (P.q : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hqc
  rw [hz, div_self hq2, norm_one] at hz_norm
  exact lt_irrefl 1 hz_norm

/-- `noncriticalBFAOfConst` satisfies the Riccati ODE in $z$ (Supplement, Proof of Theorem 1(c))
on `‖z / (P.q : ℂ) ^ 2‖ < 1` and `z ∈ Complex.slitPlane` when `1 ± θ₁ + n ≠ 0` for all `n : ℕ`. -/
theorem hasDerivAt_noncriticalBFAOfConst {P : StemCellParams} (hP : P.IsNoncriticalB)
    (hq : P.q ≠ 0) (hα : P.alpha ≠ 1) (C : ℂ) {z : ℂ}
    (hz_norm : ‖z / (P.q : ℂ) ^ 2‖ < 1) (hz_slit : z ∈ Complex.slitPlane)
    (hc_plus : ∀ n : ℕ, 1 + noncriticalBTheta1 P + n ≠ 0)
    (hc_minus : ∀ n : ℕ, 1 - noncriticalBTheta1 P + n ≠ 0)
    (hdenom : z ^ ((1 + noncriticalBTheta1 P) / 2) * noncriticalBF0Plus P z +
      C * z ^ ((1 - noncriticalBTheta1 P) / 2) * noncriticalBF0Minus P z ≠ 0) :
    HasDerivAt (noncriticalBFAOfConst P C)
      (((noncriticalBMu P : ℂ) / z) * (1 - (P.alpha : ℂ)) ^ 2 *
          (noncriticalBFAOfConst P C z) ^ 2 +
        ((noncriticalBMu P : ℂ) / z) *
          (2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) *
            ((z - (P.p : ℂ) ^ 2) / (z - (P.q : ℂ) ^ 2)) - 1) *
          noncriticalBFAOfConst P C z +
        ((noncriticalBMu P : ℂ) / z) * (P.alpha : ℂ) ^ 2 *
          ((z - (P.p : ℂ) ^ 2) / (z - (P.q : ℂ) ^ 2)) ^ 2) z := by
  have hqc : (P.q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hq2 : (P.q : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hqc
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz_slit
  have hzq : z - (P.q : ℂ) ^ 2 ≠ 0 := sub_q_sq_ne_zero_of_norm_div_lt_one hq hz_norm
  have hmu : (noncriticalBMu P : ℂ) ≠ 0 := noncriticalBMu_ne_zero hP
  have hα1 : 1 - (P.alpha : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hα.symm)
  set θ₁ := noncriticalBTheta1 P
  set θ₂ := noncriticalBTheta2 P
  set θ₃ := noncriticalBTheta3 P
  set rP := (1 + θ₁) / 2
  set aP := (1 + θ₁ + θ₂ + θ₃) / 2
  set bP := (1 + θ₁ + θ₂ - θ₃) / 2
  set cP := 1 + θ₁
  set rM := (1 - θ₁) / 2
  set aM := (1 - θ₁ + θ₂ + θ₃) / 2
  set bM := (1 - θ₁ + θ₂ - θ₃) / 2
  set cM := 1 - θ₁
  have hcP0 : cP ≠ 0 := by simpa [cP] using hc_plus 0
  have hcM0 : cM ≠ 0 := by simpa [cM] using hc_minus 0
  have hcP1 : cP + 1 ≠ 0 := by simpa [cP, add_comm, add_left_comm] using hc_plus 1
  have hcM1 : cM + 1 ≠ 0 := by simpa [cM, add_comm, add_left_comm] using hc_minus 1
  have hDP := hasDerivAt_branchVal rP aP bP cP (P.q : ℂ) z hqc hz_slit hc_plus hz_norm
  have hDM := hasDerivAt_branchVal rM aM bM cM (P.q : ℂ) z hqc hz_slit hc_minus hz_norm
  have hNP := hasDerivAt_branchDeriv rP aP bP cP (P.q : ℂ) z hqc hz_slit hc_plus hz_norm
  have hNM := hasDerivAt_branchDeriv rM aM bM cM (P.q : ℂ) z hqc hz_slit hc_minus hz_norm
  have hD := hDP.add (hDM.const_mul C)
  have hN := hNP.add (hNM.const_mul C)
  have hodeP := branch_sl_ode rP aP bP cP θ₂ θ₃ (P.q : ℂ) z hqc hc_plus hz_norm hz0 hzq
    (by dsimp [cP, rP]; ring) (by dsimp [aP, bP, rP]; ring) (by dsimp [aP, bP, rP]; ring)
  have hodeM := branch_sl_ode rM aM bM cM θ₂ θ₃ (P.q : ℂ) z hqc hc_minus hz_norm hz0 hzq
    (by dsimp [cM, rM]; ring) (by dsimp [aM, bM, rM]; ring) (by dsimp [aM, bM, rM]; ring)
  dsimp only at hodeP hodeM
  have hrP_sq : 4 * rP * (rP - 1) = θ₁ ^ 2 - 1 := by dsimp [rP]; ring
  have hrM_sq : 4 * rM * (rM - 1) = θ₁ ^ 2 - 1 := by dsimp [rM]; ring
  rw [hrP_sq, noncriticalBPotential_eq hq hz0 hzq] at hodeP
  rw [hrM_sq, noncriticalBPotential_eq hq hz0 hzq] at hodeM
  have hR_slit : HasDerivAt (fun w : ℂ ↦
      (branchDeriv rP aP bP cP (P.q : ℂ) w + C * branchDeriv rM aM bM cM (P.q : ℂ) w) /
      (branchVal rP aP bP cP (P.q : ℂ) w + C * branchVal rM aM bM cM (P.q : ℂ) w) +
      (1 + θ₂) / (2 * (w - (P.q : ℂ) ^ 2)))
      (((branchDeriv2 rP aP bP cP (P.q : ℂ) z + C * branchDeriv2 rM aM bM cM (P.q : ℂ) z) *
        (branchVal rP aP bP cP (P.q : ℂ) z + C * branchVal rM aM bM cM (P.q : ℂ) z) -
        (branchDeriv rP aP bP cP (P.q : ℂ) z + C * branchDeriv rM aM bM cM (P.q : ℂ) z) ^ 2) /
        (branchVal rP aP bP cP (P.q : ℂ) z + C * branchVal rM aM bM cM (P.q : ℂ) z) ^ 2 -
        (1 + θ₂) * (2 * 1) / (2 * (z - (P.q : ℂ) ^ 2)) ^ 2) z := by
    have hD0 : branchVal rP aP bP cP (P.q : ℂ) z + C * branchVal rM aM bM cM (P.q : ℂ) z ≠ 0 := by
      simpa [branchVal, rP, rM, aP, bP, cP, aM, bM, cM, noncriticalBF0Plus, noncriticalBF0Minus,
        mul_assoc] using hdenom
    have hq_deriv := (hN.div hD hD0).congr_deriv (by dsimp only [Pi.add_apply])
    have h2zq : 2 * (z - (P.q : ℂ) ^ 2) ≠ 0 := mul_ne_zero two_ne_zero hzq
    have hshift : HasDerivAt (fun w : ℂ ↦ (1 + θ₂) / (2 * (w - (P.q : ℂ) ^ 2)))
        (-(1 + θ₂) * (2 * 1) / (2 * (z - (P.q : ℂ) ^ 2)) ^ 2) z := by
      have hden2 : HasDerivAt (fun w : ℂ ↦ 2 * (w - (P.q : ℂ) ^ 2)) (2 * 1) z :=
        ((hasDerivAt_id z).sub_const _).const_mul 2
      exact ((hasDerivAt_const z (1 + θ₂)).div hden2 h2zq).congr_deriv (by ring)
    exact (hq_deriv.add hshift).congr_deriv (by ring)
  have hγ : HasDerivAt (fun w : ℂ ↦
      (1 / w - ((noncriticalBMu P : ℂ) / w) *
        (2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) *
          ((w - (P.p : ℂ) ^ 2) / (w - (P.q : ℂ) ^ 2)) - 1)) / 2)
      ((-1 / z ^ 2 -
        ((-noncriticalBMu P / z ^ 2) *
          (2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) *
            ((z - (P.p : ℂ) ^ 2) / (z - (P.q : ℂ) ^ 2)) - 1) +
        ((noncriticalBMu P : ℂ) / z) *
          (2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) *
            ((1 * (z - (P.q : ℂ) ^ 2) - (z - (P.p : ℂ) ^ 2) * 1) /
              (z - (P.q : ℂ) ^ 2) ^ 2)))) / 2) z := by
    have h1z : HasDerivAt (fun w : ℂ ↦ 1 / w) (-1 / z ^ 2) z :=
      ((hasDerivAt_const z (1 : ℂ)).div (hasDerivAt_id z) hz0).congr_deriv (by simp [id_eq])
    have hmz : HasDerivAt (fun w : ℂ ↦ (noncriticalBMu P : ℂ) / w)
        (-(noncriticalBMu P : ℂ) / z ^ 2) z :=
      ((hasDerivAt_const z (noncriticalBMu P : ℂ)).div (hasDerivAt_id z) hz0).congr_deriv
        (by simp [id_eq])
    have hfb : HasDerivAt (fun w : ℂ ↦ (w - (P.p : ℂ) ^ 2) / (w - (P.q : ℂ) ^ 2))
        ((1 * (z - (P.q : ℂ) ^ 2) - (z - (P.p : ℂ) ^ 2) * 1) / (z - (P.q : ℂ) ^ 2) ^ 2) z :=
      ((hasDerivAt_id z).sub_const _).div ((hasDerivAt_id z).sub_const _) hzq
    have hinner := ((hfb.const_mul (2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)))).sub_const 1)
    exact ((h1z.sub (hmz.mul hinner)).div_const 2).congr_deriv (by ring)
  have hpref : HasDerivAt (fun w : ℂ ↦ -w / ((noncriticalBMu P : ℂ) * (1 - (P.alpha : ℂ)) ^ 2))
      (-1 / ((noncriticalBMu P : ℂ) * (1 - (P.alpha : ℂ)) ^ 2)) z := by
    simpa using ((hasDerivAt_id z).neg).div_const _
  have hfun_eq : noncriticalBFAOfConst P C = fun w : ℂ ↦
      (-w / ((noncriticalBMu P : ℂ) * (1 - (P.alpha : ℂ)) ^ 2)) *
        ((branchDeriv rP aP bP cP (P.q : ℂ) w + C * branchDeriv rM aM bM cM (P.q : ℂ) w) /
          (branchVal rP aP bP cP (P.q : ℂ) w + C * branchVal rM aM bM cM (P.q : ℂ) w) +
          (1 + θ₂) / (2 * (w - (P.q : ℂ) ^ 2)) -
          (1 / w - ((noncriticalBMu P : ℂ) / w) *
            (2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) *
              ((w - (P.p : ℂ) ^ 2) / (w - (P.q : ℂ) ^ 2)) - 1)) / 2) := by
    ext w
    dsimp only [noncriticalBFAOfConst, branchVal, branchDeriv, noncriticalBF0Plus,
      noncriticalBF0Minus, noncriticalBF1Plus, noncriticalBF1Minus, rP, rM, aP, bP, cP, aM, bM, cM]
    have hp1 : 1 + (1 + θ₁ + θ₂ + θ₃) / 2 = aP + 1 := by dsimp [aP]; ring
    have hp2 : 1 + (1 + θ₁ + θ₂ - θ₃) / 2 = bP + 1 := by dsimp [bP]; ring
    have hp3 : 2 + θ₁ = cP + 1 := by dsimp [cP]; ring
    have hm1 : 1 + (1 - θ₁ + θ₂ + θ₃) / 2 = aM + 1 := by dsimp [aM]; ring
    have hm2 : 1 + (1 - θ₁ + θ₂ - θ₃) / 2 = bM + 1 := by dsimp [bM]; ring
    have hm3 : 2 - θ₁ = cM + 1 := by dsimp [cM]; ring
    have hcoeffP : ((1 + θ₁ + θ₂) ^ 2 - θ₃ ^ 2) / (4 * (P.q : ℂ) ^ 2 * (1 + θ₁)) =
        aP * bP / ((P.q : ℂ) ^ 2 * cP) := by dsimp [aP, bP, cP]; field_simp [hq2, hcP0]; ring
    have hcoeffM : ((1 - θ₁ + θ₂) ^ 2 - θ₃ ^ 2) / (4 * (P.q : ℂ) ^ 2 * (1 - θ₁)) =
        aM * bM / ((P.q : ℂ) ^ 2 * cM) := by dsimp [aM, bM, cM]; field_simp [hq2, hcM0]; ring
    have hexpP : -(1 - θ₁) / 2 = rP - 1 := by dsimp [rP]; ring
    have hexpM : -(1 + θ₁) / 2 = rM - 1 := by dsimp [rM]; ring
    rw [hp1, hp2, hp3, hm1, hm2, hm3, hcoeffP, hcoeffM, hexpP, hexpM]; ring
  rw [hfun_eq]
  refine (hpref.mul (hR_slit.sub hγ)).congr_deriv ?_
  dsimp only [Pi.sub_apply]
  have hD0 : branchVal rP aP bP cP (P.q : ℂ) z + C * branchVal rM aM bM cM (P.q : ℂ) z ≠ 0 := by
    simpa [branchVal, rP, rM, aP, bP, cP, aM, bM, cM, noncriticalBF0Plus, noncriticalBF0Minus,
      mul_assoc] using hdenom
  generalize hDP_eq : branchVal rP aP bP cP (P.q : ℂ) z = DP
  generalize hDM_eq : branchVal rM aM bM cM (P.q : ℂ) z = DM
  generalize hNP_eq : branchDeriv rP aP bP cP (P.q : ℂ) z = NP
  generalize hNM_eq : branchDeriv rM aM bM cM (P.q : ℂ) z = NM
  generalize hN2P_eq : branchDeriv2 rP aP bP cP (P.q : ℂ) z = N2P
  generalize hN2M_eq : branchDeriv2 rM aM bM cM (P.q : ℂ) z = N2M
  rw [hDP_eq, hDM_eq] at hD0
  rw [hDP_eq, hNP_eq, hN2P_eq] at hodeP
  rw [hDM_eq, hNM_eq, hN2M_eq] at hodeM
  have hlin_ode : (N2P + C * N2M) + ((1 + θ₂) / (z - (P.q : ℂ) ^ 2)) * (NP + C * NM) +
      (((1 + θ₂) * (θ₂ - 1)) / (4 * (z - (P.q : ℂ) ^ 2) ^ 2) +
        noncriticalBPotential P z) * (DP + C * DM) = 0 := by linear_combination hodeP + C * hodeM
  dsimp only [noncriticalBPotential] at hlin_ode
  have hlin_scaled :
      (z / ((noncriticalBMu P : ℂ) * (1 - (P.alpha : ℂ)) ^ 2 * (DP + C * DM))) *
        ((N2P + C * N2M) + ((1 + θ₂) / (z - (P.q : ℂ) ^ 2)) * (NP + C * NM) +
          (((1 + θ₂) * (θ₂ - 1)) / (4 * (z - (P.q : ℂ) ^ 2) ^ 2) +
            ((1 - (noncriticalBMu P : ℂ) ^ 2) / (4 * z ^ 2) +
              (noncriticalBMu P : ℂ) * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) /
                (z * (z - (P.q : ℂ) ^ 2)) *
                ((noncriticalBMu P : ℂ) * (z - (P.p : ℂ) ^ 2) / z +
                  ((P.p : ℂ) - (P.q : ℂ)) / (z - (P.q : ℂ) ^ 2)))) * (DP + C * DM)) = 0 := by
    rw [hlin_ode, mul_zero]
  have h2zq : 2 * (z - (P.q : ℂ) ^ 2) ≠ 0 := mul_ne_zero two_ne_zero hzq
  have hmu_a : (noncriticalBMu P : ℂ) * (1 - (P.alpha : ℂ)) ^ 2 ≠ 0 :=
    mul_ne_zero hmu (pow_ne_zero 2 hα1)
  apply sub_eq_zero.mp
  have hsum_zero :
      (-1 / ((noncriticalBMu P : ℂ) * (1 - (P.alpha : ℂ)) ^ 2) *
        ((NP + C * NM) / (DP + C * DM) + (1 + θ₂) / (2 * (z - (P.q : ℂ) ^ 2)) -
          (1 / z - ((noncriticalBMu P : ℂ) / z) *
            (2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) *
              ((z - (P.p : ℂ) ^ 2) / (z - (P.q : ℂ) ^ 2)) - 1)) / 2) +
      -z / ((noncriticalBMu P : ℂ) * (1 - (P.alpha : ℂ)) ^ 2) *
        (((N2P + C * N2M) * (DP + C * DM) - (NP + C * NM) ^ 2) / (DP + C * DM) ^ 2 -
          (1 + θ₂) * (2 * 1) / (2 * (z - (P.q : ℂ) ^ 2)) ^ 2 -
          (-1 / z ^ 2 -
            ((-noncriticalBMu P / z ^ 2) *
              (2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) *
                ((z - (P.p : ℂ) ^ 2) / (z - (P.q : ℂ) ^ 2)) - 1) +
            ((noncriticalBMu P : ℂ) / z) *
              (2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) *
                ((1 * (z - (P.q : ℂ) ^ 2) - (z - (P.p : ℂ) ^ 2) * 1) /
                  (z - (P.q : ℂ) ^ 2) ^ 2)))) / 2) -
      (((noncriticalBMu P : ℂ) / z) * (1 - (P.alpha : ℂ)) ^ 2 *
          ((-z / ((noncriticalBMu P : ℂ) * (1 - (P.alpha : ℂ)) ^ 2)) *
            ((NP + C * NM) / (DP + C * DM) + (1 + θ₂) / (2 * (z - (P.q : ℂ) ^ 2)) -
              (1 / z - ((noncriticalBMu P : ℂ) / z) *
                (2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) *
                  ((z - (P.p : ℂ) ^ 2) / (z - (P.q : ℂ) ^ 2)) - 1)) / 2)) ^ 2 +
        ((noncriticalBMu P : ℂ) / z) *
          (2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) *
            ((z - (P.p : ℂ) ^ 2) / (z - (P.q : ℂ) ^ 2)) - 1) *
          ((-z / ((noncriticalBMu P : ℂ) * (1 - (P.alpha : ℂ)) ^ 2)) *
            ((NP + C * NM) / (DP + C * DM) + (1 + θ₂) / (2 * (z - (P.q : ℂ) ^ 2)) -
              (1 / z - ((noncriticalBMu P : ℂ) / z) *
                (2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) *
                  ((z - (P.p : ℂ) ^ 2) / (z - (P.q : ℂ) ^ 2)) - 1)) / 2)) +
        ((noncriticalBMu P : ℂ) / z) * (P.alpha : ℂ) ^ 2 *
          ((z - (P.p : ℂ) ^ 2) / (z - (P.q : ℂ) ^ 2)) ^ 2)) +
      (z / ((noncriticalBMu P : ℂ) * (1 - (P.alpha : ℂ)) ^ 2 * (DP + C * DM))) *
        ((N2P + C * N2M) + ((1 + θ₂) / (z - (P.q : ℂ) ^ 2)) * (NP + C * NM) +
          (((1 + θ₂) * (θ₂ - 1)) / (4 * (z - (P.q : ℂ) ^ 2) ^ 2) +
            ((1 - (noncriticalBMu P : ℂ) ^ 2) / (4 * z ^ 2) +
              (noncriticalBMu P : ℂ) * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) /
                (z * (z - (P.q : ℂ) ^ 2)) *
                ((noncriticalBMu P : ℂ) * (z - (P.p : ℂ) ^ 2) / z +
                  ((P.p : ℂ) - (P.q : ℂ)) / (z - (P.q : ℂ) ^ 2)))) * (DP + C * DM)) = 0 := by
    field_simp [hmu, hα1, hmu_a, hz0, hzq, h2zq, hD0]
    have hpq1 : (P.p : ℂ) + (P.q : ℂ) = 1 := by exact_mod_cast P.p_add_q
    have hq_eq : (P.q : ℂ) = 1 - (P.p : ℂ) := by linear_combination hpq1
    rw [hq_eq]; ring
  rw [hlin_scaled, add_zero] at hsum_zero
  exact hsum_zero

/-! ### 5. Initial condition $F_A(x, y, 0) = x$ and main backward-system theorem -/

private lemma wronsk_const_ratio {aPlus bPlus aMinus bMinus κ : ℂ}
    (hdenom : bMinus - aMinus * κ ≠ 0)
    (hwronsk : aPlus * bMinus - bPlus * aMinus ≠ 0) :
    let C := (aPlus * κ - bPlus) / (bMinus - aMinus * κ)
    aPlus + C * aMinus ≠ 0 ∧ (bPlus + C * bMinus) / (aPlus + C * aMinus) = κ := by
  intro C
  have hsum : aPlus + C * aMinus = (aPlus * bMinus - bPlus * aMinus) / (bMinus - aMinus * κ) := by
    dsimp only [C]
    rw [eq_div_iff hdenom, add_mul, mul_right_comm, div_mul_cancel₀ _ hdenom]
    ring
  have hsum_ne : aPlus + C * aMinus ≠ 0 := by rw [hsum]; exact div_ne_zero hwronsk hdenom
  refine ⟨hsum_ne, ?_⟩
  rw [div_eq_iff hsum_ne, hsum]
  dsimp only [C]
  rw [mul_div_assoc', eq_div_iff hdenom, add_mul, mul_right_comm, div_mul_cancel₀ _ hdenom]
  ring

/-- At $t = 0$, the closed-form $A$-cell generating function `noncriticalBFA P x y 0` reduces to
$x$ under the non-degeneracy conditions of Theorem 1(c). -/
theorem noncriticalBFA_zero {P : StemCellParams} (hP : P.IsNoncriticalB)
    (hα : P.alpha ≠ 1) {x y : ℂ} (hy : y ≠ 1) (hzBar : noncriticalBP P y ≠ 0)
    (hC_denom :
      ((1 - noncriticalBTheta1 P) / 2 * (noncriticalBP P y) ^ (-(1 + noncriticalBTheta1 P) / 2) *
        noncriticalBF0Minus P (noncriticalBP P y) +
        ((1 - noncriticalBTheta1 P + noncriticalBTheta2 P) ^ 2 - (noncriticalBTheta3 P) ^ 2) /
          (4 * (P.q : ℂ) ^ 2 * (1 - noncriticalBTheta1 P)) *
          (noncriticalBP P y) ^ ((1 - noncriticalBTheta1 P) / 2) *
          noncriticalBF1Minus P (noncriticalBP P y)) -
      (noncriticalBP P y) ^ ((1 - noncriticalBTheta1 P) / 2) *
        noncriticalBF0Minus P (noncriticalBP P y) * noncriticalBKappa P x y ≠ 0)
    (hwronsk :
      (noncriticalBP P y) ^ ((1 + noncriticalBTheta1 P) / 2) *
        noncriticalBF0Plus P (noncriticalBP P y) *
      ((1 - noncriticalBTheta1 P) / 2 * (noncriticalBP P y) ^ (-(1 + noncriticalBTheta1 P) / 2) *
        noncriticalBF0Minus P (noncriticalBP P y) +
        ((1 - noncriticalBTheta1 P + noncriticalBTheta2 P) ^ 2 - (noncriticalBTheta3 P) ^ 2) /
          (4 * (P.q : ℂ) ^ 2 * (1 - noncriticalBTheta1 P)) *
          (noncriticalBP P y) ^ ((1 - noncriticalBTheta1 P) / 2) *
          noncriticalBF1Minus P (noncriticalBP P y)) -
      ((1 + noncriticalBTheta1 P) / 2 * (noncriticalBP P y) ^ (-(1 - noncriticalBTheta1 P) / 2) *
        noncriticalBF0Plus P (noncriticalBP P y) +
        ((1 + noncriticalBTheta1 P + noncriticalBTheta2 P) ^ 2 - (noncriticalBTheta3 P) ^ 2) /
          (4 * (P.q : ℂ) ^ 2 * (1 + noncriticalBTheta1 P)) *
          (noncriticalBP P y) ^ ((1 + noncriticalBTheta1 P) / 2) *
          noncriticalBF1Plus P (noncriticalBP P y)) *
      ((noncriticalBP P y) ^ ((1 - noncriticalBTheta1 P) / 2) *
        noncriticalBF0Minus P (noncriticalBP P y)) ≠ 0) :
    noncriticalBFA P x y 0 = x := by
  have hmu : (noncriticalBMu P : ℂ) ≠ 0 := noncriticalBMu_ne_zero hP
  have hα1 : 1 - (P.alpha : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hα.symm)
  have hy1 : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hpq : (P.p : ℂ) - (P.q : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hP)
  have hzq : noncriticalBP P y - (P.q : ℂ) ^ 2 ≠ 0 := by
    rw [noncriticalBP_sub_q_sq hy]; exact div_ne_zero hpq hy1
  have hfb0 : (noncriticalBP P y - (P.p : ℂ) ^ 2) / (noncriticalBP P y - (P.q : ℂ) ^ 2) = y := by
    rw [noncriticalBP_sub_p_sq hy, noncriticalBP_sub_q_sq hy]; field_simp [hy1, hpq]
  have hratio := (wronsk_const_ratio hC_denom hwronsk).2
  simp only [← mul_assoc] at hratio
  rw [noncriticalBFA, noncriticalBZ_zero]
  dsimp only [noncriticalBFAOfConst, noncriticalBConstC]
  rw [hfb0, hratio]
  dsimp only [noncriticalBKappa]
  generalize hzBar_eq : noncriticalBP P y = zBar
  rw [hzBar_eq] at hzBar hzq
  field_simp [hmu, hα1, hzBar, hzq]
  ring

/-- **Theorem 1(c) (`arXiv:2204.11941`)**: In the non-critical $B$-cell regime ($p \ne q$), the
closed-form functions `(noncriticalBFA P x y, noncriticalBFB P x y)` solve the backward Kolmogorov
differential equation system `(eq:backward_A)`–`(eq:backward_B)` with initial condition
$(F_A(0), F_B(0)) = (x, y)$ on any time set $S \subseteq \mathbb{R}$ where $z(t)$ lies inside the
analyticity domain of the hypergeometric representation. -/
theorem theorem1c_noncriticalB_pgf {P : StemCellParams} (hP : P.IsNoncriticalB) (hq : P.q ≠ 0)
    (hα : P.alpha ≠ 1) {x y : ℂ} (hy : y ≠ 1) (hzBar : noncriticalBP P y ≠ 0)
    (hc_plus : ∀ n : ℕ, 1 + noncriticalBTheta1 P + n ≠ 0)
    (hc_minus : ∀ n : ℕ, 1 - noncriticalBTheta1 P + n ≠ 0)
    (hC_denom :
      ((1 - noncriticalBTheta1 P) / 2 * (noncriticalBP P y) ^ (-(1 + noncriticalBTheta1 P) / 2) *
        noncriticalBF0Minus P (noncriticalBP P y) +
        ((1 - noncriticalBTheta1 P + noncriticalBTheta2 P) ^ 2 - (noncriticalBTheta3 P) ^ 2) /
          (4 * (P.q : ℂ) ^ 2 * (1 - noncriticalBTheta1 P)) *
          (noncriticalBP P y) ^ ((1 - noncriticalBTheta1 P) / 2) *
          noncriticalBF1Minus P (noncriticalBP P y)) -
      (noncriticalBP P y) ^ ((1 - noncriticalBTheta1 P) / 2) *
        noncriticalBF0Minus P (noncriticalBP P y) * noncriticalBKappa P x y ≠ 0)
    (hwronsk :
      (noncriticalBP P y) ^ ((1 + noncriticalBTheta1 P) / 2) *
        noncriticalBF0Plus P (noncriticalBP P y) *
      ((1 - noncriticalBTheta1 P) / 2 * (noncriticalBP P y) ^ (-(1 + noncriticalBTheta1 P) / 2) *
        noncriticalBF0Minus P (noncriticalBP P y) +
        ((1 - noncriticalBTheta1 P + noncriticalBTheta2 P) ^ 2 - (noncriticalBTheta3 P) ^ 2) /
          (4 * (P.q : ℂ) ^ 2 * (1 - noncriticalBTheta1 P)) *
          (noncriticalBP P y) ^ ((1 - noncriticalBTheta1 P) / 2) *
          noncriticalBF1Minus P (noncriticalBP P y)) -
      ((1 + noncriticalBTheta1 P) / 2 * (noncriticalBP P y) ^ (-(1 - noncriticalBTheta1 P) / 2) *
        noncriticalBF0Plus P (noncriticalBP P y) +
        ((1 + noncriticalBTheta1 P + noncriticalBTheta2 P) ^ 2 - (noncriticalBTheta3 P) ^ 2) /
          (4 * (P.q : ℂ) ^ 2 * (1 + noncriticalBTheta1 P)) *
          (noncriticalBP P y) ^ ((1 + noncriticalBTheta1 P) / 2) *
          noncriticalBF1Plus P (noncriticalBP P y)) *
      ((noncriticalBP P y) ^ ((1 - noncriticalBTheta1 P) / 2) *
        noncriticalBF0Minus P (noncriticalBP P y)) ≠ 0)
    {S : Set ℝ}
    (hS : ∀ t ∈ S,
      ‖noncriticalBZ P y t / (P.q : ℂ) ^ 2‖ < 1 ∧
      noncriticalBZ P y t ∈ Complex.slitPlane ∧
      (noncriticalBZ P y t) ^ ((1 + noncriticalBTheta1 P) / 2) *
        noncriticalBF0Plus P (noncriticalBZ P y t) +
      noncriticalBConstC P x y * (noncriticalBZ P y t) ^ ((1 - noncriticalBTheta1 P) / 2) *
        noncriticalBF0Minus P (noncriticalBZ P y t) ≠ 0) :
    SatisfiesBackwardSystem P x y S (noncriticalBFA P x y) (noncriticalBFB P x y) := by
  refine ⟨noncriticalBFA_zero hP hα hy hzBar hC_denom hwronsk,
    noncriticalBFB_zero hP hy x, fun t ht ↦ ?_⟩
  rcases hS t ht with ⟨hzn, hz_slit, hdenom⟩
  have hzq : noncriticalBZ P y t - (P.q : ℂ) ^ 2 ≠ 0 :=
    sub_q_sq_ne_zero_of_norm_div_lt_one hq hzn
  refine ⟨?_, hasDerivAt_noncriticalBFB P x y (noncriticalBFA P x y) hzq⟩
  have hz_deriv := hasDerivAt_noncriticalBZ P y t
  have hFA_z := hasDerivAt_noncriticalBFAOfConst hP hq hα (noncriticalBConstC P x y)
    hzn hz_slit hc_plus hc_minus hdenom
  refine (hFA_z.comp t hz_deriv).congr_deriv ?_
  have hz0 : noncriticalBZ P y t ≠ 0 := Complex.slitPlane_ne_zero hz_slit
  have hlamB : (P.lamB : ℂ) ≠ 0 := by exact_mod_cast P.lamB_pos.ne'
  have hpq : (P.p : ℂ) - (P.q : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hP)
  have hmu_eq : (noncriticalBMu P : ℂ) =
      (P.lamA : ℂ) / ((P.lamB : ℂ) * ((P.p : ℂ) - (P.q : ℂ))) := by
    dsimp only [noncriticalBMu]; push_cast; rfl
  rw [progenyPGFA_def]
  dsimp only [noncriticalBFB, noncriticalBFA]
  rw [hmu_eq]
  generalize hz_eq : noncriticalBZ P y t = z
  rw [hz_eq] at hz0 hzq
  generalize hFA_eq : noncriticalBFAOfConst P (noncriticalBConstC P x y) z = FA
  field_simp [hz0, hzq, hlamB, hpq]
  ring

end Papers.arxiv_2204_11941
