module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kyzioł and Andrzej Okniński,
   "Asymmetric Duffing oscillator: jump manifold and border set", arXiv:2203.05017 (v1),
   https://arxiv.org/abs/2203.05017. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2203_05017.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Singular Points of the Steady-State Response Curve

This module formalizes Section 3 of Jan Kyzioł and Andrzej Okniński, *Asymmetric Duffing
oscillator: jump manifold and border set* (`arXiv:2203.05017v1`,
`Duffing1-2-3-v6b.tex`).

We define the singular-point conditions `(3a)`–`(3c)` (`IsSingularPoint`) via actual real
derivatives `deriv` of `steadyFn`, prove the exact partial-derivative factorization `(factor)`
(`deriv_steadyFn_omega`, noting the source's `\delta^2` notational typo for `\zeta^2`), establish
the nontrivial branch `(F_0)` (`singularF0Branch`), derive the exact elimination equations `(X)`
(`singularQuarticX`) and `(A_0)` (`singularA0TrueLHS` vs the paper's inverted coefficient
`singularA0PrintedLHS`), commit a compiling erratum witness for `(A_0)`, and prove globally
(via an exact sum-of-squares identity on `45 * singularQuarticX`) that `IsSingularPoint` has **no
real solutions** whenever `γ ≠ 0`, `F ≠ 0`, and `F₀ ≠ 0`, along with sharpness witnesses when any
of those nonvanishing conditions is dropped.

## Main declarations

* `Papers.arxiv_2203_05017.IsSingularPoint`: singular-point system `(3a)`–`(3c)` via `deriv`.
* `Papers.arxiv_2203_05017.hasDerivAt_steadyFn_omega`,
  `Papers.arxiv_2203_05017.deriv_steadyFn_omega`:
  exact factorization `(factor)` of `∂f/∂Ω`.
* `Papers.arxiv_2203_05017.hasDerivAt_steadyFn_A0`,
  `Papers.arxiv_2203_05017.deriv_steadyFn_A0`:
  exact formula for `∂f/∂A₀` matching `(steadyPolyA0 ...).derivative.eval A₀`.
* `Papers.arxiv_2203_05017.singularF0Branch`,
  `Papers.arxiv_2203_05017.eq_singularF0Branch_of_isSingularPoint`:
  branch `(F_0)` isolated from `(3b)` under `A₀ ≠ 0`, `Ω ≠ 0`, `F₀ ≠ γ A₀^3`.
* `Papers.arxiv_2203_05017.singularQuarticX`, `Papers.arxiv_2203_05017.singularA0RHS`,
  `Papers.arxiv_2203_05017.singularA0TrueLHS`, `Papers.arxiv_2203_05017.singularA0PrintedLHS`:
  elimination equations `(X)` and `(A_0)` with exact ideal identities and the erratum witness
  `Papers.arxiv_2203_05017.erratum_eq_A0_counterexample`.
* `Papers.arxiv_2203_05017.no_singularPoint_of_ne_zero`: global non-existence of real singular
  points for all `γ ≠ 0`, `F ≠ 0`, `F₀ ≠ 0`, plus sharpness witnesses for `F₀ = 0`, `γ = 0`, and
  `F = 0`.

## Source correspondence

* `Duffing1-2-3-v6b.tex` (`arXiv:2203.05017v1`):
  - Section 3,  (`(3a)`–`(3c)`): `Papers.arxiv_2203_05017.IsSingularPoint`.
  - Section 3, : `Papers.arxiv_2203_05017.deriv_steadyFn_omega`.
  - Section 3, : `Papers.arxiv_2203_05017.singularF0Branch`,
    `Papers.arxiv_2203_05017.eq_singularF0Branch_of_isSingularPoint`.
  - Section 3, , : `Papers.arxiv_2203_05017.singularQuarticX`,
    `Papers.arxiv_2203_05017.singularA0True_of_branch`,
    `Papers.arxiv_2203_05017.singularQuarticX_eq_zero_of_branch`.
  - Section 3, concluding claim (lines 227–230):
    `Papers.arxiv_2203_05017.no_singularPoint_of_ne_zero`.

## Formalization Notes

* Eq. `(A_0)` (lines 221–223): prints `(1 / (45 F^2 γ^2)) A₀^2` on the left-hand side instead of
  `45 F^2 γ^2 A₀^2`; witnessed on an exact rational solution of `(F_0)`, `(X)`, `(3a)`, and `(3c)`
  by `Papers.arxiv_2203_05017.erratum_eq_A0_counterexample`.
-/

public section

namespace Papers.arxiv_2203_05017

open Polynomial

/-! ### 1. Partial Derivatives of `f` and Singular-Point Conditions `(3a)`–`(3c)` -/

/-- Singular-point system `(3a)`–`(3c)` for `f(Ω, A₀; γ, ζ, F, F₀)`:
`f = 0`, `∂f/∂Ω = 0`, and `∂f/∂A₀ = 0`. -/
def IsSingularPoint (Ω A₀ γ ζ F F₀ : ℝ) : Prop :=
  steadyFn Ω A₀ γ ζ F F₀ = 0 ∧
    deriv (fun ω ↦ steadyFn ω A₀ γ ζ F F₀) Ω = 0 ∧
    deriv (fun a ↦ steadyFn Ω a γ ζ F F₀) A₀ = 0

/-- Definitional expansion of `Papers.arxiv_2203_05017.IsSingularPoint`. -/
theorem isSingularPoint_def (Ω A₀ γ ζ F F₀ : ℝ) :
    IsSingularPoint Ω A₀ γ ζ F F₀ =
      (steadyFn Ω A₀ γ ζ F F₀ = 0 ∧
        deriv (fun ω ↦ steadyFn ω A₀ γ ζ F F₀) Ω = 0 ∧
        deriv (fun a ↦ steadyFn Ω a γ ζ F F₀) A₀ = 0) := by
  rfl

@[simp, grind =]
theorem isSingularPoint_iff (Ω A₀ γ ζ F F₀ : ℝ) :
    IsSingularPoint Ω A₀ γ ζ F F₀ ↔
      steadyFn Ω A₀ γ ζ F F₀ = 0 ∧
        deriv (fun ω ↦ steadyFn ω A₀ γ ζ F F₀) Ω = 0 ∧
        deriv (fun a ↦ steadyFn Ω a γ ζ F F₀) A₀ = 0 := by
  rfl

/-- `HasDerivAt` for `ω ↦ steadyFn ω A₀ γ ζ F F₀`, yielding the exact factorization `(factor)`. -/
theorem hasDerivAt_steadyFn_omega (Ω A₀ γ ζ F F₀ : ℝ) :
    HasDerivAt (fun ω ↦ steadyFn ω A₀ γ ζ F F₀)
      (8 * A₀ * Ω * (F₀ - γ * A₀ ^ 3) *
        (F₀ + A₀ * (5 * γ * A₀ ^ 2 - 4 * ζ ^ 2 - 2 * Ω ^ 2))) Ω := by
  have hfun : (fun ω ↦ steadyFn ω A₀ γ ζ F F₀) =
      fun ω ↦ (γ * A₀ ^ 3 - F₀) *
        ((5 * γ * A₀ ^ 3 - 2 * A₀ * ω ^ 2 + F₀) ^ 2 + 16 * ω ^ 2 * ζ ^ 2 * A₀ ^ 2) +
        6 * γ * F ^ 2 * A₀ ^ 3 :=
    funext fun ω ↦ steadyFn_eq_factored ω A₀ γ ζ F F₀
  rw [hfun]
  have hsq : HasDerivAt (fun ω : ℝ ↦ ω ^ 2) (2 * Ω) Ω := by
    simpa using (hasDerivAt_pow 2 Ω)
  have hlin : HasDerivAt (fun ω ↦ 5 * γ * A₀ ^ 3 - 2 * A₀ * ω ^ 2 + F₀)
      (-2 * A₀ * (2 * Ω)) Ω := by
    have h1 := (hasDerivAt_const Ω (5 * γ * A₀ ^ 3)).sub (hsq.const_mul (2 * A₀))
    simpa using h1.add_const F₀
  have hpow : HasDerivAt (fun ω ↦ (5 * γ * A₀ ^ 3 - 2 * A₀ * ω ^ 2 + F₀) ^ 2)
      ((2 : ℕ) * (5 * γ * A₀ ^ 3 - 2 * A₀ * Ω ^ 2 + F₀) ^ (2 - 1) * (-2 * A₀ * (2 * Ω))) Ω := by
    simpa only [Function.comp_def] using
      (hasDerivAt_pow 2 (5 * γ * A₀ ^ 3 - 2 * A₀ * Ω ^ 2 + F₀)).comp Ω hlin
  have hdamp : HasDerivAt (fun ω ↦ 16 * ω ^ 2 * ζ ^ 2 * A₀ ^ 2)
      (16 * (2 * Ω) * ζ ^ 2 * A₀ ^ 2) Ω := by
    have h1 := ((hsq.const_mul 16).mul_const (ζ ^ 2)).mul_const (A₀ ^ 2)
    exact h1.congr_deriv (by ring)
  have htot := ((hpow.add hdamp).const_mul (γ * A₀ ^ 3 - F₀)).add_const (6 * γ * F ^ 2 * A₀ ^ 3)
  refine htot.congr_deriv ?_
  ring

/-- Exact derivative factorization `(factor)` for `∂f/∂Ω`:
`8 A₀ Ω (F₀ - γ A₀^3) (F₀ + A₀ (5 γ A₀^2 - 4 ζ^2 - 2 Ω^2))`
(using `ζ^2`, correcting the source's `\delta^2` typo on line 200). -/
theorem deriv_steadyFn_omega (Ω A₀ γ ζ F F₀ : ℝ) :
    deriv (fun ω ↦ steadyFn ω A₀ γ ζ F F₀) Ω =
      8 * A₀ * Ω * (F₀ - γ * A₀ ^ 3) *
        (F₀ + A₀ * (5 * γ * A₀ ^ 2 - 4 * ζ ^ 2 - 2 * Ω ^ 2)) :=
  (hasDerivAt_steadyFn_omega Ω A₀ γ ζ F F₀).deriv

/-- `HasDerivAt` for `a ↦ steadyFn Ω a γ ζ F F₀`, matching `(steadyPolyA0 ...).derivative.eval`. -/
theorem hasDerivAt_steadyFn_A0 (Ω A₀ γ ζ F F₀ : ℝ) :
    HasDerivAt (fun a ↦ steadyFn Ω a γ ζ F F₀)
      ((steadyPolyA0 Ω γ ζ F F₀).derivative.eval A₀) A₀ := by
  have hfun : (fun a ↦ steadyFn Ω a γ ζ F F₀) = fun a ↦ (steadyPolyA0 Ω γ ζ F F₀).eval a :=
    funext fun a ↦ steadyFn_def Ω a γ ζ F F₀
  rw [hfun]
  exact (steadyPolyA0 Ω γ ζ F F₀).hasDerivAt A₀

/-- Exact derivative identity for `∂f/∂A₀` via `Polynomial.derivative`. -/
theorem deriv_steadyFn_A0 (Ω A₀ γ ζ F F₀ : ℝ) :
    deriv (fun a ↦ steadyFn Ω a γ ζ F F₀) A₀ =
      (steadyPolyA0 Ω γ ζ F F₀).derivative.eval A₀ :=
  (hasDerivAt_steadyFn_A0 Ω A₀ γ ζ F F₀).deriv

/-- Explicit expanded formula for `∂f/∂A₀` matching the factored expression `(A0)`. -/
theorem deriv_steadyFn_A0_eq_factored (Ω A₀ γ ζ F F₀ : ℝ) :
    deriv (fun a ↦ steadyFn Ω a γ ζ F F₀) A₀ =
      3 * γ * A₀ ^ 2 *
          ((5 * γ * A₀ ^ 3 - 2 * A₀ * Ω ^ 2 + F₀) ^ 2 + 16 * Ω ^ 2 * ζ ^ 2 * A₀ ^ 2) +
        (γ * A₀ ^ 3 - F₀) *
          (2 * (5 * γ * A₀ ^ 3 - 2 * A₀ * Ω ^ 2 + F₀) * (15 * γ * A₀ ^ 2 - 2 * Ω ^ 2) +
            32 * Ω ^ 2 * ζ ^ 2 * A₀) +
        18 * γ * F ^ 2 * A₀ ^ 2 := by
  rw [deriv_steadyFn_A0, steadyPolyA0_def]
  simp only [derivative_add, derivative_C_mul, derivative_X_pow, derivative_X, derivative_C,
    eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one, eval_zero, Nat.cast_ofNat]
  ring

/-! ### 2. Nontrivial Branch `(F_0)`, Quartic `(X)`, and Amplitude Relation `(A_0)` -/

/-- The `F₀`-branch expression `2 Ω^2 A₀ + 4 ζ^2 A₀ - 5 γ A₀^3` from Eq. `(F_0)`. -/
def singularF0Branch (Ω A₀ γ ζ : ℝ) : ℝ :=
  2 * Ω ^ 2 * A₀ + 4 * ζ ^ 2 * A₀ - 5 * γ * A₀ ^ 3

/-- Definitional expansion of `Papers.arxiv_2203_05017.singularF0Branch`. -/
theorem singularF0Branch_def (Ω A₀ γ ζ : ℝ) :
    singularF0Branch Ω A₀ γ ζ = 2 * Ω ^ 2 * A₀ + 4 * ζ ^ 2 * A₀ - 5 * γ * A₀ ^ 3 := by
  rfl

/-- Same branch written directly in terms of `X = Ω^2`. -/
def singularF0BranchX (X A₀ γ ζ : ℝ) : ℝ :=
  2 * X * A₀ + 4 * ζ ^ 2 * A₀ - 5 * γ * A₀ ^ 3

/-- Definitional expansion of `Papers.arxiv_2203_05017.singularF0BranchX`. -/
theorem singularF0BranchX_def (X A₀ γ ζ : ℝ) :
    singularF0BranchX X A₀ γ ζ = 2 * X * A₀ + 4 * ζ ^ 2 * A₀ - 5 * γ * A₀ ^ 3 := by
  rfl

/-- Equivalence between `singularF0Branch` and `singularF0BranchX` at `X = Ω²`. -/
theorem singularF0Branch_eq_X (Ω A₀ γ ζ : ℝ) :
    singularF0Branch Ω A₀ γ ζ = singularF0BranchX (Ω ^ 2) A₀ γ ζ := by
  rw [singularF0Branch_def, singularF0BranchX_def]

/-- From `(3b)` (`∂f/∂Ω = 0`), any singular point with `A₀ ≠ 0`, `Ω ≠ 0`, and `F₀ ≠ γ A₀^3`
satisfies Eq. `(F_0)`. -/
theorem eq_singularF0Branch_of_isSingularPoint {Ω A₀ γ ζ F F₀ : ℝ}
    (hs : IsSingularPoint Ω A₀ γ ζ F F₀) (hA0 : A₀ ≠ 0) (hΩ : Ω ≠ 0)
    (hF0 : F₀ ≠ γ * A₀ ^ 3) :
    F₀ = singularF0Branch Ω A₀ γ ζ := by
  have hderiv := hs.2.1
  rw [deriv_steadyFn_omega] at hderiv
  have h8 : 8 * A₀ * Ω * (F₀ - γ * A₀ ^ 3) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hA0) hΩ) ?_
    exact sub_ne_zero.mpr hF0
  have hfac : F₀ + A₀ * (5 * γ * A₀ ^ 2 - 4 * ζ ^ 2 - 2 * Ω ^ 2) = 0 :=
    (mul_eq_zero.mp hderiv).resolve_left h8
  rw [singularF0Branch_def]
  linarith

/-- Left-hand side of Eq. `(X)` in `X = Ω^2` and `c = γ F^2`. -/
def singularQuarticX (X ζ γ F : ℝ) : ℝ :=
  256 * ζ ^ 4 * X ^ 4 + 1280 * ζ ^ 6 * X ^ 3 +
    (-96 * (γ * F ^ 2) * ζ ^ 2 + 2304 * ζ ^ 8) * X ^ 2 +
    (-336 * (γ * F ^ 2) * ζ ^ 4 + 1792 * ζ ^ 10) * X +
    512 * ζ ^ 12 - 240 * ζ ^ 6 * (γ * F ^ 2) + 45 * (γ * F ^ 2) ^ 2

/-- Definitional expansion of `Papers.arxiv_2203_05017.singularQuarticX`. -/
theorem singularQuarticX_def (X ζ γ F : ℝ) :
    singularQuarticX X ζ γ F =
      256 * ζ ^ 4 * X ^ 4 + 1280 * ζ ^ 6 * X ^ 3 +
        (-96 * (γ * F ^ 2) * ζ ^ 2 + 2304 * ζ ^ 8) * X ^ 2 +
        (-336 * (γ * F ^ 2) * ζ ^ 4 + 1792 * ζ ^ 10) * X +
        512 * ζ ^ 12 - 240 * ζ ^ 6 * (γ * F ^ 2) + 45 * (γ * F ^ 2) ^ 2 := by
  rfl

/-- Polynomial `f` expressed as a function of `X = Ω^2` (for algebraic elimination in `X`). -/
def steadyFnX (X A₀ γ ζ F F₀ : ℝ) : ℝ :=
  (γ * A₀ ^ 3 - F₀) *
    ((5 * γ * A₀ ^ 3 - 2 * A₀ * X + F₀) ^ 2 + 16 * X * ζ ^ 2 * A₀ ^ 2) +
    6 * γ * F ^ 2 * A₀ ^ 3

/-- Definitional expansion of `Papers.arxiv_2203_05017.steadyFnX`. -/
theorem steadyFnX_def (X A₀ γ ζ F F₀ : ℝ) :
    steadyFnX X A₀ γ ζ F F₀ =
      (γ * A₀ ^ 3 - F₀) *
        ((5 * γ * A₀ ^ 3 - 2 * A₀ * X + F₀) ^ 2 + 16 * X * ζ ^ 2 * A₀ ^ 2) +
        6 * γ * F ^ 2 * A₀ ^ 3 := by
  rfl

/-- Equivalence between `steadyFn` and `steadyFnX` at `X = Ω²`. -/
theorem steadyFn_eq_steadyFnX (Ω A₀ γ ζ F F₀ : ℝ) :
    steadyFn Ω A₀ γ ζ F F₀ = steadyFnX (Ω ^ 2) A₀ γ ζ F F₀ :=
  steadyFn_eq_factored Ω A₀ γ ζ F F₀

/-- Derivative `∂f/∂A₀` expressed as a function of `X = Ω^2`. -/
def steadyFnDerivA0X (X A₀ γ ζ F F₀ : ℝ) : ℝ :=
  3 * γ * A₀ ^ 2 *
      ((5 * γ * A₀ ^ 3 - 2 * A₀ * X + F₀) ^ 2 + 16 * X * ζ ^ 2 * A₀ ^ 2) +
    (γ * A₀ ^ 3 - F₀) *
      (2 * (5 * γ * A₀ ^ 3 - 2 * A₀ * X + F₀) * (15 * γ * A₀ ^ 2 - 2 * X) +
        32 * X * ζ ^ 2 * A₀) +
    18 * γ * F ^ 2 * A₀ ^ 2

/-- Definitional expansion of `Papers.arxiv_2203_05017.steadyFnDerivA0X`. -/
theorem steadyFnDerivA0X_def (X A₀ γ ζ F F₀ : ℝ) :
    steadyFnDerivA0X X A₀ γ ζ F F₀ =
      3 * γ * A₀ ^ 2 *
          ((5 * γ * A₀ ^ 3 - 2 * A₀ * X + F₀) ^ 2 + 16 * X * ζ ^ 2 * A₀ ^ 2) +
        (γ * A₀ ^ 3 - F₀) *
          (2 * (5 * γ * A₀ ^ 3 - 2 * A₀ * X + F₀) * (15 * γ * A₀ ^ 2 - 2 * X) +
            32 * X * ζ ^ 2 * A₀) +
        18 * γ * F ^ 2 * A₀ ^ 2 := by
  rfl

/-- Equivalence between `∂f/∂A₀` and `steadyFnDerivA0X` at `X = Ω²`. -/
theorem deriv_steadyFn_A0_eq_X (Ω A₀ γ ζ F F₀ : ℝ) :
    deriv (fun a ↦ steadyFn Ω a γ ζ F F₀) A₀ = steadyFnDerivA0X (Ω ^ 2) A₀ γ ζ F F₀ :=
  deriv_steadyFn_A0_eq_factored Ω A₀ γ ζ F F₀

/-- Right-hand side of Eq. `(A_0)` in `X = Ω^2`. -/
def singularA0RHS (X ζ γ F : ℝ) : ℝ :=
  16 * ζ ^ 2 * X ^ 3 + 64 * ζ ^ 4 * X ^ 2 + (9 * γ * F ^ 2 + 80 * ζ ^ 6) * X +
    15 * γ * F ^ 2 * ζ ^ 2 + 32 * ζ ^ 8

/-- Definitional expansion of `Papers.arxiv_2203_05017.singularA0RHS`. -/
theorem singularA0RHS_def (X ζ γ F : ℝ) :
    singularA0RHS X ζ γ F =
      16 * ζ ^ 2 * X ^ 3 + 64 * ζ ^ 4 * X ^ 2 + (9 * γ * F ^ 2 + 80 * ζ ^ 6) * X +
        15 * γ * F ^ 2 * ζ ^ 2 + 32 * ζ ^ 8 := by
  rfl

/-- True left-hand side of Eq. `(A_0)`: `45 F^2 γ^2 A₀^2`. -/
def singularA0TrueLHS (A₀ γ F : ℝ) : ℝ :=
  45 * F ^ 2 * γ ^ 2 * A₀ ^ 2

/-- Definitional expansion of `Papers.arxiv_2203_05017.singularA0TrueLHS`. -/
theorem singularA0TrueLHS_def (A₀ γ F : ℝ) :
    singularA0TrueLHS A₀ γ F = 45 * F ^ 2 * γ ^ 2 * A₀ ^ 2 := by
  rfl

/-- Printed left-hand side of Eq. `(A_0)` (`Duffing1-2-3-v6b.tex`, lines 221–223):
`(1 / (45 F^2 γ^2)) A₀^2`, with `45 F^2 γ^2` inverted. -/
noncomputable def singularA0PrintedLHS (A₀ γ F : ℝ) : ℝ :=
  (1 / (45 * F ^ 2 * γ ^ 2)) * A₀ ^ 2

/-- Definitional expansion of `Papers.arxiv_2203_05017.singularA0PrintedLHS`. -/
theorem singularA0PrintedLHS_def (A₀ γ F : ℝ) :
    singularA0PrintedLHS A₀ γ F = (1 / (45 * F ^ 2 * γ ^ 2)) * A₀ ^ 2 := by
  rfl

/-- Exact factored form of `steadyFnX` along the `(F_0)` branch (`F₀ = singularF0BranchX X A₀ γ ζ`):
`steadyFnX = A₀^3 * (96 γ ζ^2 (X + ζ^2) A₀^2 + 6 γ F^2 - 32 ζ^2 (X + ζ^2) (X + 2 ζ^2))`. -/
theorem steadyFnX_on_branch (X A₀ γ ζ F : ℝ) :
    steadyFnX X A₀ γ ζ F (singularF0BranchX X A₀ γ ζ) =
      A₀ ^ 3 * (96 * γ * ζ ^ 2 * (X + ζ ^ 2) * A₀ ^ 2 +
        6 * γ * F ^ 2 - 32 * ζ ^ 2 * (X + ζ ^ 2) * (X + 2 * ζ ^ 2)) := by
  rw [steadyFnX_def, singularF0BranchX_def]
  ring

/-- Exact factored form of `steadyFnDerivA0X` along the `(F_0)` branch. -/
theorem steadyFnDerivA0X_on_branch (X A₀ γ ζ F : ℝ) :
    steadyFnDerivA0X X A₀ γ ζ F (singularF0BranchX X A₀ γ ζ) =
      A₀ ^ 2 * (720 * γ ^ 2 * ζ ^ 2 * A₀ ^ 4 - 48 * γ * ζ ^ 2 * (2 * X + 9 * ζ ^ 2) * A₀ ^ 2 +
        18 * γ * F ^ 2 - 32 * X * ζ ^ 2 * (X + 2 * ζ ^ 2)) := by
  rw [steadyFnDerivA0X_def, singularF0BranchX_def]
  ring

/-- Exact polynomial ideal identity deriving the corrected Eq. `(A_0)`
(`45 F^2 γ^2 A₀^2 = singularA0RHS X ζ γ F`) from `steadyFnX = 0` and `steadyFnDerivA0X = 0`
along the `(F_0)` branch (when `A₀ ≠ 0`). -/
theorem singularA0True_ideal_identity (X A₀ γ ζ F : ℝ) :
    2 * A₀ ^ 3 * (singularA0TrueLHS A₀ γ F - singularA0RHS X ζ γ F) =
      (15 * γ * A₀ ^ 2 + 3 * X + ζ ^ 2) *
          steadyFnX X A₀ γ ζ F (singularF0BranchX X A₀ γ ζ) -
        2 * A₀ * (X + ζ ^ 2) *
          steadyFnDerivA0X X A₀ γ ζ F (singularF0BranchX X A₀ γ ζ) := by
  rw [singularA0TrueLHS_def, singularA0RHS_def, steadyFnX_on_branch, steadyFnDerivA0X_on_branch]
  ring

/-- Exact polynomial ideal identity deriving Eq. `(X)` (`singularQuarticX X ζ γ F = 0`) from
`steadyFnX = 0` and `45 F^2 γ^2 A₀^2 = singularA0RHS X ζ γ F` (hence from `steadyFnX = 0` and
`steadyFnDerivA0X = 0` along the `(F_0)` branch). -/
theorem singularQuarticX_ideal_identity (X A₀ γ ζ F : ℝ) :
    6 * A₀ ^ 3 * singularQuarticX X ζ γ F =
      45 * γ * F ^ 2 * steadyFnX X A₀ γ ζ F (singularF0BranchX X A₀ γ ζ) -
        96 * A₀ ^ 3 * ζ ^ 2 * (X + ζ ^ 2) *
          (singularA0TrueLHS A₀ γ F - singularA0RHS X ζ γ F) := by
  rw [singularQuarticX_def, steadyFnX_on_branch, singularA0TrueLHS_def, singularA0RHS_def]
  ring

/-- Corrected Eq. `(A_0)` holds on any solution of `(3a)` and `(3c)` along the `(F_0)` branch
with `A₀ ≠ 0`. -/
theorem singularA0True_of_branch {X A₀ γ ζ F : ℝ} (hA0 : A₀ ≠ 0)
    (hf : steadyFnX X A₀ γ ζ F (singularF0BranchX X A₀ γ ζ) = 0)
    (hdf : steadyFnDerivA0X X A₀ γ ζ F (singularF0BranchX X A₀ γ ζ) = 0) :
    singularA0TrueLHS A₀ γ F = singularA0RHS X ζ γ F := by
  have hid := singularA0True_ideal_identity X A₀ γ ζ F
  rw [hf, hdf] at hid
  have hzero : 2 * A₀ ^ 3 * (singularA0TrueLHS A₀ γ F - singularA0RHS X ζ γ F) = 0 := by
    linarith
  have h2A0 : 2 * A₀ ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hA0)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left h2A0)

/-- Eq. `(X)` holds on any solution of `(3a)` and `(3c)` along the `(F_0)` branch with `A₀ ≠ 0`. -/
theorem singularQuarticX_eq_zero_of_branch {X A₀ γ ζ F : ℝ} (hA0 : A₀ ≠ 0)
    (hf : steadyFnX X A₀ γ ζ F (singularF0BranchX X A₀ γ ζ) = 0)
    (hdf : steadyFnDerivA0X X A₀ γ ζ F (singularF0BranchX X A₀ γ ζ) = 0) :
    singularQuarticX X ζ γ F = 0 := by
  have hA0_eq := singularA0True_of_branch hA0 hf hdf
  have hid := singularQuarticX_ideal_identity X A₀ γ ζ F
  rw [hf, hA0_eq, sub_self] at hid
  have hzero : 6 * A₀ ^ 3 * singularQuarticX X ζ γ F = 0 := by linarith
  have h6A0 : 6 * A₀ ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hA0)
  exact (mul_eq_zero.mp hzero).resolve_left h6A0

/-- Erratum witness for Eq. `(A_0)` (`Duffing1-2-3-v6b.tex`, lines 221–223): at the exact
rational solution `(X, A₀, γ, ζ, F, F₀) = (-1/2, 1/2, 4/3, 1, 1, 2/3)` (all parameters
strictly positive: `0 < A₀, γ, ζ, F, F₀`; `X < 0` is algebraically inherent since
`singularQuarticX > 0` for all `X ≥ 0`), `(F_0)`, `(3a)`, `(3c)`, `(X)`, and the corrected
identity `45 F^2 γ^2 A₀^2 = rhs` all hold, whereas the printed left-hand side
`(1 / (45 F^2 γ^2)) A₀^2` evaluates to `1 / 320 ≠ 20`. -/
theorem erratum_eq_A0_counterexample :
    let X : ℝ := -1 / 2
    let A₀ : ℝ := 1 / 2
    let γ : ℝ := 4 / 3
    let ζ : ℝ := 1
    let F : ℝ := 1
    let F₀ : ℝ := 2 / 3
    0 < A₀ ∧ 0 < γ ∧ 0 < ζ ∧ 0 < F ∧ 0 < F₀ ∧
      F₀ = singularF0BranchX X A₀ γ ζ ∧
      steadyFnX X A₀ γ ζ F F₀ = 0 ∧
      steadyFnDerivA0X X A₀ γ ζ F F₀ = 0 ∧
      singularQuarticX X ζ γ F = 0 ∧
      singularA0TrueLHS A₀ γ F = singularA0RHS X ζ γ F ∧
      singularA0PrintedLHS A₀ γ F = 1 / 320 ∧
      singularA0RHS X ζ γ F = 20 ∧
      singularA0PrintedLHS A₀ γ F ≠ singularA0RHS X ζ γ F := by
  intro X A₀ γ ζ F F₀
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [A₀]; norm_num
  · dsimp only [γ]; norm_num
  · dsimp only [ζ]; norm_num
  · dsimp only [F]; norm_num
  · dsimp only [F₀]; norm_num
  · simp only [X, A₀, γ, ζ, singularF0BranchX_def]; norm_num
  · simp only [X, A₀, γ, ζ, F, F₀, steadyFnX_def]; norm_num
  · simp only [X, A₀, γ, ζ, F, F₀, steadyFnDerivA0X_def]; norm_num
  · simp only [X, ζ, γ, F, singularQuarticX_def]; norm_num
  · simp only [X, A₀, γ, ζ, F, singularA0TrueLHS_def, singularA0RHS_def]; norm_num
  · simp only [A₀, γ, F, singularA0PrintedLHS_def]; norm_num
  · simp only [X, ζ, γ, F, singularA0RHS_def]; norm_num
  · simp only [X, A₀, γ, ζ, F, singularA0PrintedLHS_def, singularA0RHS_def]; norm_num

/-! ### 3. Global Non-Existence of Real Singular Points -/

/-- Exact sum-of-squares identity for `45 * singularQuarticX X ζ γ F`:
`45 P(X) = (45 γ F^2 - (48 X^2 ζ^2 + 168 X ζ^4 + 120 ζ^6))^2
  + 576 (X + ζ^2)^2 (16 X^2 ζ^4 + 40 X ζ^6 + 15 ζ^8)`. -/
theorem singularQuarticX_mul_fortyfive_eq_sos (X ζ γ F : ℝ) :
    45 * singularQuarticX X ζ γ F =
      (45 * (γ * F ^ 2) - (48 * X ^ 2 * ζ ^ 2 + 168 * X * ζ ^ 4 + 120 * ζ ^ 6)) ^ 2 +
        576 * (X + ζ ^ 2) ^ 2 * (16 * X ^ 2 * ζ ^ 4 + 40 * X * ζ ^ 6 + 15 * ζ ^ 8) := by
  rw [singularQuarticX_def]
  ring

/-- For every `X ≥ 0`, if either `ζ ≠ 0` or `γ ≠ 0 ∧ F ≠ 0`, then `singularQuarticX X ζ γ F > 0`.
In particular, Eq. `(X)` has no real solutions `X = Ω^2 ≥ 0`. -/
theorem singularQuarticX_pos_of_nonneg {X ζ γ F : ℝ} (hX : 0 ≤ X)
    (hne : ζ ≠ 0 ∨ (γ ≠ 0 ∧ F ≠ 0)) :
    0 < singularQuarticX X ζ γ F := by
  have hid := singularQuarticX_mul_fortyfive_eq_sos X ζ γ F
  rcases hne with hζ | ⟨hγ, hF⟩
  · have hpos1 : 0 < 16 * X ^ 2 * ζ ^ 4 + 40 * X * ζ ^ 6 + 15 * ζ ^ 8 := by
      have hz8 : 0 < 15 * ζ ^ 8 := by positivity
      have h1 : 0 ≤ 16 * X ^ 2 * ζ ^ 4 := by positivity
      have h2 : 0 ≤ 40 * X * ζ ^ 6 := by positivity
      linarith
    have hpos2 : 0 < 576 * (X + ζ ^ 2) ^ 2 := by
      have hz2 : 0 < ζ ^ 2 := sq_pos_of_ne_zero hζ
      positivity
    have hsq : 0 ≤ (45 * (γ * F ^ 2) -
        (48 * X ^ 2 * ζ ^ 2 + 168 * X * ζ ^ 4 + 120 * ζ ^ 6)) ^ 2 := sq_nonneg _
    have h45 : 0 < 45 * singularQuarticX X ζ γ F := by nlinarith
    linarith
  · by_cases hζ : ζ = 0
    · subst hζ
      have h45 : 45 * singularQuarticX X 0 γ F = (45 * (γ * F ^ 2)) ^ 2 := by
        simpa using hid
      have hne0 : 45 * (γ * F ^ 2) ≠ 0 :=
        mul_ne_zero (by norm_num) (mul_ne_zero hγ (pow_ne_zero 2 hF))
      have h45_pos : 0 < 45 * singularQuarticX X 0 γ F := by
        rw [h45]
        exact sq_pos_of_ne_zero hne0
      linarith
    · have hpos1 : 0 < 16 * X ^ 2 * ζ ^ 4 + 40 * X * ζ ^ 6 + 15 * ζ ^ 8 := by
        have hz8 : 0 < 15 * ζ ^ 8 := by positivity
        have h1 : 0 ≤ 16 * X ^ 2 * ζ ^ 4 := by positivity
        have h2 : 0 ≤ 40 * X * ζ ^ 6 := by positivity
        linarith
      have hpos2 : 0 < 576 * (X + ζ ^ 2) ^ 2 := by
        have hz2 : 0 < ζ ^ 2 := sq_pos_of_ne_zero hζ
        positivity
      have hsq : 0 ≤ (45 * (γ * F ^ 2) -
          (48 * X ^ 2 * ζ ^ 2 + 168 * X * ζ ^ 4 + 120 * ζ ^ 6)) ^ 2 := sq_nonneg _
      have h45 : 0 < 45 * singularQuarticX X ζ γ F := by nlinarith
      linarith

/-- Global non-existence of real singular points: whenever `γ ≠ 0`, `F ≠ 0`, and `F₀ ≠ 0`,
no real pair `(Ω, A₀)` satisfies `(3a)`–`(3c)`. -/
theorem no_singularPoint_of_ne_zero {Ω A₀ γ ζ F F₀ : ℝ}
    (hγ : γ ≠ 0) (hF : F ≠ 0) (hF0 : F₀ ≠ 0) :
    ¬ IsSingularPoint Ω A₀ γ ζ F F₀ := by
  intro hs
  rcases eq_or_ne A₀ 0 with rfl | hA0
  · have hf := hs.1
    rw [steadyFn_eq_factored] at hf
    have hpow : F₀ ^ 3 = 0 := by linarith
    exact hF0 ((pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp hpow)
  · by_cases hF0_eq : F₀ = γ * A₀ ^ 3
    · have hf := hs.1
      rw [steadyFn_eq_factored, hF0_eq] at hf
      have h6 : 6 * γ * F ^ 2 * A₀ ^ 3 = 0 := by linarith
      have hne : 6 * γ * F ^ 2 * A₀ ^ 3 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hγ) (pow_ne_zero 2 hF))
          (pow_ne_zero 3 hA0)
      exact hne h6
    · by_cases hΩ : Ω = 0
      · subst hΩ
        have hf : (γ * A₀ ^ 3 - F₀) * (5 * γ * A₀ ^ 3 + F₀) ^ 2 + 6 * γ * F ^ 2 * A₀ ^ 3 = 0 := by
          have := hs.1
          rw [steadyFn_eq_factored] at this
          linarith
        have hdf : 3 * γ * A₀ ^ 2 *
            ((5 * γ * A₀ ^ 3 + F₀) ^ 2 + 10 * (γ * A₀ ^ 3 - F₀) * (5 * γ * A₀ ^ 3 + F₀) +
              6 * F ^ 2) = 0 := by
          have := hs.2.2
          rw [deriv_steadyFn_A0_eq_factored] at this
          linarith
        have h3A0 : 3 * γ * A₀ ^ 2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) hγ) (pow_ne_zero 2 hA0)
        have hpoly :
            (5 * γ * A₀ ^ 3 + F₀) ^ 2 + 10 * (γ * A₀ ^ 3 - F₀) * (5 * γ * A₀ ^ 3 + F₀) +
              6 * F ^ 2 = 0 :=
          (mul_eq_zero.mp hdf).resolve_left h3A0
        set u := γ * A₀ ^ 3
        have hf' : (u - F₀) * (5 * u + F₀) ^ 2 + 6 * F ^ 2 * u = 0 := by
          dsimp [u]
          linear_combination hf
        have hp' : (5 * u + F₀) ^ 2 + 10 * (u - F₀) * (5 * u + F₀) + 6 * F ^ 2 = 0 := by
          dsimp [u]
          linear_combination hpoly
        have helim : (5 * u + F₀) * (10 * u ^ 2 - 5 * F₀ * u + F₀ ^ 2) = 0 := by
          calc
            (5 * u + F₀) * (10 * u ^ 2 - 5 * F₀ * u + F₀ ^ 2)
                = u * ((5 * u + F₀) ^ 2 + 10 * (u - F₀) * (5 * u + F₀) + 6 * F ^ 2) -
                    ((u - F₀) * (5 * u + F₀) ^ 2 + 6 * F ^ 2 * u) := by ring
            _ = 0 := by rw [hp', hf']; ring
        have hpos : 0 < 10 * u ^ 2 - 5 * F₀ * u + F₀ ^ 2 := by
          have hid : 10 * u ^ 2 - 5 * F₀ * u + F₀ ^ 2 =
              10 * (u - F₀ / 4) ^ 2 + (3 / 8) * F₀ ^ 2 := by ring
          rw [hid]
          have hF0sq : 0 < F₀ ^ 2 := sq_pos_of_ne_zero hF0
          have hsq : 0 ≤ (u - F₀ / 4) ^ 2 := sq_nonneg _
          linarith
        have h5u : 5 * u + F₀ = 0 := (mul_eq_zero.mp helim).resolve_right hpos.ne'
        have hf_u : 6 * F ^ 2 * u = 0 := by
          rw [h5u] at hf'
          linarith
        have hu_zero : u = 0 := (mul_eq_zero.mp hf_u).resolve_left
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 hF))
        have hF0_zero : F₀ = 0 := by linarith
        exact hF0 hF0_zero
      · have hbranch : F₀ = singularF0Branch Ω A₀ γ ζ :=
          eq_singularF0Branch_of_isSingularPoint hs hA0 hΩ hF0_eq
        have hfX : steadyFnX (Ω ^ 2) A₀ γ ζ F (singularF0BranchX (Ω ^ 2) A₀ γ ζ) = 0 := by
          rw [← singularF0Branch_eq_X, ← hbranch, ← steadyFn_eq_steadyFnX]
          exact hs.1
        have hdfX :
            steadyFnDerivA0X (Ω ^ 2) A₀ γ ζ F (singularF0BranchX (Ω ^ 2) A₀ γ ζ) = 0 := by
          rw [← singularF0Branch_eq_X, ← hbranch, ← deriv_steadyFn_A0_eq_X]
          exact hs.2.2
        have hX0 : singularQuarticX (Ω ^ 2) ζ γ F = 0 :=
          singularQuarticX_eq_zero_of_branch hA0 hfX hdfX
        have hXpos : 0 < singularQuarticX (Ω ^ 2) ζ γ F :=
          singularQuarticX_pos_of_nonneg (sq_nonneg Ω) (Or.inr ⟨hγ, hF⟩)
        linarith

/-- Sharpness witnesses showing each nonvanishing hypothesis (`F₀ ≠ 0`, `γ ≠ 0`, `F ≠ 0`) in
`no_singularPoint_of_ne_zero` is necessary:
1. When `F₀ = 0`, `(Ω, A₀) = (1, 0)` is singular.
2. When `γ = 0` (and `ζ = 0`), `(Ω, A₀) = (1, 1/2)` with `F₀ = 1` is singular.
3. When `F = 0` (and `ζ = 0`), `(Ω, A₀) = (√3, 1)` with `γ = 1, F₀ = 1` is singular. -/
theorem singularPoint_sharpness_witnesses :
    IsSingularPoint 1 0 1 1 1 0 ∧
      IsSingularPoint 1 (1 / 2) 0 0 1 1 ∧
      IsSingularPoint (√3) 1 1 0 0 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isSingularPoint_iff, steadyFn_eq_factored, deriv_steadyFn_omega,
      deriv_steadyFn_A0_eq_factored]
    norm_num
  · rw [isSingularPoint_iff, steadyFn_eq_factored, deriv_steadyFn_omega,
      deriv_steadyFn_A0_eq_factored]
    norm_num
  · rw [isSingularPoint_iff, steadyFn_eq_factored, deriv_steadyFn_omega,
      deriv_steadyFn_A0_eq_factored]
    have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [hsq]
    norm_num

/-- Explicit exclusion of the degenerate factors `A₀ = 0`, `F₀ = γ A₀^3`, and `Ω = 0` of
Eq. `(factor)` (`Duffing1-2-3-v6b.tex`, line 208): whenever `γ ≠ 0`, `F ≠ 0`, and `F₀ ≠ 0`,
no solution of `(3a)` and `(3c)` can satisfy `A₀ = 0`, `F₀ = γ A₀^3`, or `Ω = 0`. -/
theorem steadyFn_and_deriv_A0_degenerate_impossible {Ω A₀ γ ζ F F₀ : ℝ}
    (hγ : γ ≠ 0) (hF : F ≠ 0) (hF0 : F₀ ≠ 0)
    (hf : steadyFn Ω A₀ γ ζ F F₀ = 0)
    (hdf : deriv (fun a ↦ steadyFn Ω a γ ζ F F₀) A₀ = 0) :
    A₀ ≠ 0 ∧ F₀ ≠ γ * A₀ ^ 3 ∧ Ω ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    rw [steadyFn_eq_factored] at hf
    have hpow : F₀ ^ 3 = 0 := by linarith
    exact hF0 ((pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp hpow)
  · intro hF0_eq
    have hA0 : A₀ ≠ 0 := by
      rintro rfl
      norm_num at hF0_eq
      exact hF0 hF0_eq
    rw [steadyFn_eq_factored, hF0_eq] at hf
    have h6 : 6 * γ * F ^ 2 * A₀ ^ 3 = 0 := by linarith
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hγ) (pow_ne_zero 2 hF))
      (pow_ne_zero 3 hA0)) h6
  · rintro rfl
    have hω0 : deriv (fun ω ↦ steadyFn ω A₀ γ ζ F F₀) 0 = 0 := by
      rw [deriv_steadyFn_omega]
      ring
    exact no_singularPoint_of_ne_zero hγ hF hF0 ⟨hf, hω0, hdf⟩

/-- Whenever `γ ≠ 0`, `F ≠ 0`, and `F₀ ≠ 0`, no solution `(Ω, A₀, A₁)` of `(1d)`–`(1e)` can be
a singular point of `f(Ω, A₀) = 0`. -/
theorem no_singularPoint_on_implicitSteadyState {Ω A₀ A₁ γ ζ F F₀ : ℝ}
    (hγ : γ ≠ 0) (hF : F ≠ 0) (hF0 : F₀ ≠ 0)
    (himp : ImplicitSteadyState Ω A₀ A₁ γ ζ F F₀) :
    ¬ (deriv (fun ω ↦ steadyFn ω A₀ γ ζ F F₀) Ω = 0 ∧
        deriv (fun a ↦ steadyFn Ω a γ ζ F F₀) A₀ = 0) := by
  rintro ⟨h1, h2⟩
  exact no_singularPoint_of_ne_zero hγ hF hF0
    ⟨steadyFn_eq_zero_of_implicitSteadyState himp, h1, h2⟩

end Papers.arxiv_2203_05017
