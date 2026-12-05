module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Brier, David Naccache, Ofer
   Yifrach-Stav, "A Note on the Ramanujan Machine", arXiv:2211.01058,
   https://arxiv.org/abs/2211.01058. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2211_01058.Preamble
public import Papers.arxiv_2211_01058.SeriesEngine

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symbolic Parametric Summation for Ramanujan-Machine Continued Fractions

This file formalizes the five-parameter rational-series and continued-fraction identity of Section 4
(*Using Formal Manipulations*) from Brier, Naccache, and Yifrach-Stav, *A Note on the Ramanujan
Machine* (`arXiv:2211.01058`), under standard Lean axioms.

Given real parameters `a, b, c, d, u` and input polynomials
`f(z) = ((a z)⁴ + (c z)³) u` (`paramF`) and `g(z) = d + b (2 + 2 z)` (`paramG`), the associated
series summand is
`g(0)² / (f(n + 1) g(n) g(n + 1)) = (2 b + d)² / (u (n + 1)³ (a⁴ (n + 1) + c³) (2 b (n + 1) + d)
(2 b (n + 1) + 2 b + d))`.
Away from degenerate parameter loci and nonpositive integer digamma poles, partial-fraction
decomposition separates this summand into a zero-residue combination of four simple poles together
with `(n + 1)⁻²` and `(n + 1)⁻³` terms, yielding an explicit closed form in terms of
`Real.digamma`, `Real.eulerMascheroniConstant`, `Real.pi ^ 2`, and `realZeta 3` and bridging back
to the continued fraction `ramanujanRealGCF (paramF a c u) (paramG b d)`.

## Main declarations

* `Papers.«arxiv-2211.01058».paramF`, `Papers.«arxiv-2211.01058».paramG`,
  `Papers.«arxiv-2211.01058».paramG_nat_ne_zero_iff`,
  `Papers.«arxiv-2211.01058».paramF_add_one_ne_zero_iff`: parametric input polynomials and exact
  equivalence between nonvanishing on `ℕ` and avoidance of nonpositive integer digamma poles.
* `Papers.«arxiv-2211.01058».paramDenom`, `Papers.«arxiv-2211.01058».paramL1`,
  `Papers.«arxiv-2211.01058».paramL2Base`, `Papers.«arxiv-2211.01058».paramL2Literal`,
  `Papers.«arxiv-2211.01058».paramL3`, `Papers.«arxiv-2211.01058».paramL4`,
  `Papers.«arxiv-2211.01058».paramL5`, `Papers.«arxiv-2211.01058».paramL6`,
  `Papers.«arxiv-2211.01058».paramL7`, `Papers.«arxiv-2211.01058».paramClosedForm`,
  `Papers.«arxiv-2211.01058».paramLiteralForm`: denominator and numerator pieces for both the
  repaired closed form and the literal printed display.
* `Papers.«arxiv-2211.01058».hasSum_ramanujanTerm_param`,
  `Papers.«arxiv-2211.01058».ramanujanLimit_param`,
  `Papers.«arxiv-2211.01058».tendsto_dens_div_nums_ramanujanRealGCF_param`,
  `Papers.«arxiv-2211.01058».tendsto_convs_ramanujanRealGCF_param`: general non-degenerate
  parametric series evaluation and continued-fraction convergence theorems.
* `Papers.«arxiv-2211.01058».paramClosedForm_pos_of_pos`,
  `Papers.«arxiv-2211.01058».hasSum_ramanujanTerm_param_of_pos`,
  `Papers.«arxiv-2211.01058».ramanujanLimit_param_of_pos`,
  `Papers.«arxiv-2211.01058».tendsto_convs_ramanujanRealGCF_param_of_pos`: specializations to
  strictly positive parameters `a, b, c, d, u > 0` with distinct simple poles, where pole
  avoidance and positivity of the limit hold automatically.
* `Papers.«arxiv-2211.01058».paramClosedForm_ones`,
  `Papers.«arxiv-2211.01058».ramanujanLimit_param_ones`,
  `Papers.«arxiv-2211.01058».errata_parametric_literal_counterexample`,
  `Papers.«arxiv-2211.01058».errata_parametric_literal_nonunit_factor_counterexample`: explicit
  closed-form evaluation at `(1, 1, 1, 1, 1)` and strictly positive rational counterexamples to the
  literal printed split of `ℓ₂`.

## Source correspondence

* Section 4, Mathematica parametric input `Ex = {{((a z)^4 + (c z)^3) u, d + b (2 + 2 z)}}` and
  formal summand `G[0]^2 / (F[t + 1] G[t] G[t + 1])` (`main.tex`, lines 468–479): `paramF`,
  `paramG`, `ramanujanTerm_param_eq_partial_fractions`.
* Section 4, closed-form numerator pieces `ℓ₁, …, ℓ₇` and common denominator (`main.tex`, lines
  483–505): `paramDenom`, `paramL1`, `paramL2Base`, `paramL2Literal`, `paramL3`, `paramL4`,
  `paramL5`, `paramL6`, `paramL7`, `paramClosedForm`, `paramLiteralForm`,
  `hasSum_ramanujanTerm_param`, `ramanujanLimit_param`, `tendsto_convs_ramanujanRealGCF_param`.
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2211_01058

/-! ### 1. Parametric Input Polynomials and Pole-Avoidance Equivalence -/

/-- Parametric quartic-cubic input polynomial `f(z) = ((a z)⁴ + (c z)³) u`. -/
def paramF (a c u : ℝ) (z : ℝ) : ℝ :=
  ((a * z) ^ 4 + (c * z) ^ 3) * u

/-- Explicit polynomial formula for `paramF`. -/
theorem paramF_def (a c u z : ℝ) :
    paramF a c u z = ((a * z) ^ 4 + (c * z) ^ 3) * u := by
  rfl

@[simp, grind =]
theorem paramF_zero (a c u : ℝ) :
    paramF a c u 0 = 0 := by
  simp [paramF]

/-- Parametric affine input polynomial `g(z) = d + b (2 + 2 z)`. -/
def paramG (b d : ℝ) (z : ℝ) : ℝ :=
  d + b * (2 + 2 * z)

/-- Explicit polynomial formula for `paramG`. -/
theorem paramG_def (b d z : ℝ) :
    paramG b d z = d + b * (2 + 2 * z) := by
  rfl

@[simp, grind =]
theorem paramG_zero (b d : ℝ) :
    paramG b d 0 = d + 2 * b := by
  rw [paramG_def]
  ring

/-- For `b ≠ 0`, `paramG b d` is nonzero at every natural number if and only if `d / (2 b) + 1`
avoids all nonpositive integer poles `-n`. -/
theorem paramG_nat_ne_zero_iff {b d : ℝ} (hb : b ≠ 0) :
    (∀ n : ℕ, paramG b d n ≠ 0) ↔ ∀ n : ℕ, d / (2 * b) + 1 ≠ -(n : ℝ) := by
  have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb
  refine ⟨fun hg n hpole ↦ hg n ?_, fun hpole n hg ↦ hpole n ?_⟩
  · rw [paramG_def]
    have hd : d = (-(n : ℝ) - 1) * (2 * b) := by
      have hsub : d / (2 * b) = -(n : ℝ) - 1 := by linarith
      exact (div_eq_iff h2b).mp hsub
    rw [hd]
    ring
  · rw [paramG_def] at hg
    rw [div_add_one h2b, div_eq_iff h2b]
    linarith

/-- For `a ≠ 0` and `u ≠ 0`, `paramF a c u (n + 1)` is nonzero at every natural number if and only
if `c³ / a⁴ + 1` avoids all nonpositive integer poles `-n`. -/
theorem paramF_add_one_ne_zero_iff {a c u : ℝ} (ha : a ≠ 0) (hu : u ≠ 0) :
    (∀ n : ℕ, paramF a c u ((n : ℝ) + 1) ≠ 0) ↔ ∀ n : ℕ, c ^ 3 / a ^ 4 + 1 ≠ -(n : ℝ) := by
  have ha4 : a ^ 4 ≠ 0 := pow_ne_zero 4 ha
  refine ⟨fun hf n hpole ↦ hf n ?_, fun hpole n hf ↦ hpole n ?_⟩
  · rw [paramF_def]
    have hc3 : c ^ 3 = (-(n : ℝ) - 1) * a ^ 4 := by
      have hsub : c ^ 3 / a ^ 4 = -(n : ℝ) - 1 := by linarith
      exact (div_eq_iff ha4).mp hsub
    have hfac :
        ((a * ((n : ℝ) + 1)) ^ 4 + (c * ((n : ℝ) + 1)) ^ 3) * u =
          ((n : ℝ) + 1) ^ 3 * (a ^ 4 * ((n : ℝ) + 1) + c ^ 3) * u := by
      ring
    rw [hfac, hc3]
    ring
  · rw [paramF_def] at hf
    have hx : (n : ℝ) + 1 ≠ 0 := by positivity
    have hfac :
        ((a * ((n : ℝ) + 1)) ^ 4 + (c * ((n : ℝ) + 1)) ^ 3) * u =
          (((n : ℝ) + 1) ^ 3 * u) * (a ^ 4 * ((n : ℝ) + 1) + c ^ 3) := by
      ring
    rw [hfac] at hf
    have hlin : a ^ 4 * ((n : ℝ) + 1) + c ^ 3 = 0 :=
      (mul_eq_zero.mp hf).resolve_left (mul_ne_zero (pow_ne_zero 3 hx) hu)
    rw [div_add_one ha4, div_eq_iff ha4]
    linarith

/-! ### 2. Closed-Form Pieces and Literal Split Definitions -/

/-- Common denominator `6 c⁹ d³ u (2 b + d)² (2 b c³ - a⁴ d) (2 b c³ - a⁴ (2 b + d))` of the
parametric closed form. -/
def paramDenom (a b c d u : ℝ) : ℝ :=
  6 * c ^ 9 * d ^ 3 * u * (2 * b + d) ^ 2 * (2 * b * c ^ 3 - a ^ 4 * d) *
    (2 * b * c ^ 3 - a ^ 4 * (2 * b + d))

/-- Explicit polynomial formula for `paramDenom`. -/
theorem paramDenom_def (a b c d u : ℝ) :
    paramDenom a b c d u =
      6 * c ^ 9 * d ^ 3 * u * (2 * b + d) ^ 2 * (2 * b * c ^ 3 - a ^ 4 * d) *
        (2 * b * c ^ 3 - a ^ 4 * (2 * b + d)) := by
  rfl

/-- First digamma piece `ℓ₁` of the parametric closed-form numerator, involving
`ψ(d / (2 b) + 1)`. -/
noncomputable def paramL1 (a b c d : ℝ) : ℝ :=
  96 * b ^ 3 * c ^ 9 * (2 * b + d) * Real.digamma (d / (2 * b) + 1) *
    (b * c ^ 3 * (4 * b ^ 2 + 6 * b * d + 3 * d ^ 2) -
      2 * a ^ 4 * (2 * b ^ 3 + 4 * b ^ 2 * d + 3 * b * d ^ 2 + d ^ 3))

/-- Explicit formula for `paramL1`. -/
theorem paramL1_def (a b c d : ℝ) :
    paramL1 a b c d =
      96 * b ^ 3 * c ^ 9 * (2 * b + d) * Real.digamma (d / (2 * b) + 1) *
        (b * c ^ 3 * (4 * b ^ 2 + 6 * b * d + 3 * d ^ 2) -
          2 * a ^ 4 * (2 * b ^ 3 + 4 * b ^ 2 * d + 3 * b * d ^ 2 + d ^ 3)) := by
  rfl

/-- Repaired second digamma piece `6 a¹⁶ d³ (2 b + d)⁴ ψ(c³ / a⁴ + 1)` without the detached
`+ (2 b c³ - a⁴ d)` prefactor. -/
noncomputable def paramL2Base (a b c d : ℝ) : ℝ :=
  6 * a ^ 16 * d ^ 3 * (2 * b + d) ^ 4 * Real.digamma (c ^ 3 / a ^ 4 + 1)

/-- Explicit formula for `paramL2Base`. -/
theorem paramL2Base_def (a b c d : ℝ) :
    paramL2Base a b c d =
      6 * a ^ 16 * d ^ 3 * (2 * b + d) ^ 4 * Real.digamma (c ^ 3 / a ^ 4 + 1) := by
  rfl

/-- Literal printed expression for `ℓ₂`, carrying the additive `+ (2 b c³ - a⁴ d)` term. -/
noncomputable def paramL2Literal (a b c d : ℝ) : ℝ :=
  paramL2Base a b c d + (2 * b * c ^ 3 - a ^ 4 * d)

/-- Explicit formula for `paramL2Literal`. -/
theorem paramL2Literal_def (a b c d : ℝ) :
    paramL2Literal a b c d = paramL2Base a b c d + (2 * b * c ^ 3 - a ^ 4 * d) := by
  rfl

/-- Piece `ℓ₃` of the parametric numerator, linear in `γ`, `π²`, and `ζ(3)`. -/
noncomputable def paramL3 (a b c d : ℝ) : ℝ :=
  384 * Real.eulerMascheroniConstant * b ^ 6 * c ^ 6 * (c ^ 3 - a ^ 4) -
    32 * b ^ 5 * c ^ 3 * d *
      (6 * Real.eulerMascheroniConstant * a ^ 8 +
        (24 * Real.eulerMascheroniConstant - Real.pi ^ 2) * a ^ 4 * c ^ 3 +
        (Real.pi ^ 2 - 24 * Real.eulerMascheroniConstant) * c ^ 6) +
    a ^ 4 * d ^ 6 *
      (-6 * Real.eulerMascheroniConstant * a ^ 8 + Real.pi ^ 2 * a ^ 4 * c ^ 3 -
        6 * c ^ 6 * realZeta 3)

/-- Explicit formula for `paramL3`. -/
theorem paramL3_def (a b c d : ℝ) :
    paramL3 a b c d =
      384 * Real.eulerMascheroniConstant * b ^ 6 * c ^ 6 * (c ^ 3 - a ^ 4) -
        32 * b ^ 5 * c ^ 3 * d *
          (6 * Real.eulerMascheroniConstant * a ^ 8 +
            (24 * Real.eulerMascheroniConstant - Real.pi ^ 2) * a ^ 4 * c ^ 3 +
            (Real.pi ^ 2 - 24 * Real.eulerMascheroniConstant) * c ^ 6) +
        a ^ 4 * d ^ 6 *
          (-6 * Real.eulerMascheroniConstant * a ^ 8 + Real.pi ^ 2 * a ^ 4 * c ^ 3 -
            6 * c ^ 6 * realZeta 3) := by
  rfl

/-- Piece `ℓ₄` (`b⁴ d²` homogeneous slice) of the parametric numerator. -/
noncomputable def paramL4 (a b c d : ℝ) : ℝ :=
  -16 * b ^ 4 * d ^ 2 *
    (6 * Real.eulerMascheroniConstant * a ^ 12 +
      (24 * Real.eulerMascheroniConstant - Real.pi ^ 2) * a ^ 8 * c ^ 3 +
      2 * a ^ 4 * c ^ 6 *
        (3 * realZeta 3 - 2 * Real.pi ^ 2 + 18 * Real.eulerMascheroniConstant) -
      2 * c ^ 9 * (3 * realZeta 3 - 2 * Real.pi ^ 2 + 18 * Real.eulerMascheroniConstant))

/-- Explicit formula for `paramL4`. -/
theorem paramL4_def (a b c d : ℝ) :
    paramL4 a b c d =
      -16 * b ^ 4 * d ^ 2 *
        (6 * Real.eulerMascheroniConstant * a ^ 12 +
          (24 * Real.eulerMascheroniConstant - Real.pi ^ 2) * a ^ 8 * c ^ 3 +
          2 * a ^ 4 * c ^ 6 *
            (3 * realZeta 3 - 2 * Real.pi ^ 2 + 18 * Real.eulerMascheroniConstant) -
          2 * c ^ 9 * (3 * realZeta 3 - 2 * Real.pi ^ 2 + 18 * Real.eulerMascheroniConstant)) := by
  rfl

/-- Piece `ℓ₅` (`b³ d³` slice, including the rational `-6` shift) of the parametric numerator. -/
noncomputable def paramL5 (a b c d : ℝ) : ℝ :=
  8 * b ^ 3 * d ^ 3 *
    (-24 * Real.eulerMascheroniConstant * a ^ 12 +
      4 * (Real.pi ^ 2 - 9 * Real.eulerMascheroniConstant) * a ^ 8 * c ^ 3 -
      6 * a ^ 4 * c ^ 6 * (4 * realZeta 3 - Real.pi ^ 2 + 4 * Real.eulerMascheroniConstant) +
      c ^ 9 * (18 * realZeta 3 - 5 * Real.pi ^ 2 + 18 * Real.eulerMascheroniConstant - 6))

/-- Explicit formula for `paramL5`. -/
theorem paramL5_def (a b c d : ℝ) :
    paramL5 a b c d =
      8 * b ^ 3 * d ^ 3 *
        (-24 * Real.eulerMascheroniConstant * a ^ 12 +
          4 * (Real.pi ^ 2 - 9 * Real.eulerMascheroniConstant) * a ^ 8 * c ^ 3 -
          6 * a ^ 4 * c ^ 6 * (4 * realZeta 3 - Real.pi ^ 2 + 4 * Real.eulerMascheroniConstant) +
          c ^ 9 * (18 * realZeta 3 - 5 * Real.pi ^ 2 + 18 * Real.eulerMascheroniConstant - 6)) := by
  rfl

/-- Piece `ℓ₆` (`b d⁵` homogeneous slice) of the parametric numerator. -/
noncomputable def paramL6 (a b c d : ℝ) : ℝ :=
  -2 * b * d ^ 5 *
    (24 * Real.eulerMascheroniConstant * a ^ 12 +
      2 * (3 * Real.eulerMascheroniConstant - 2 * Real.pi ^ 2) * a ^ 8 * c ^ 3 -
      a ^ 4 * c ^ 6 * (Real.pi ^ 2 - 24 * realZeta 3) -
      6 * c ^ 9 * realZeta 3)

/-- Explicit formula for `paramL6`. -/
theorem paramL6_def (a b c d : ℝ) :
    paramL6 a b c d =
      -2 * b * d ^ 5 *
        (24 * Real.eulerMascheroniConstant * a ^ 12 +
          2 * (3 * Real.eulerMascheroniConstant - 2 * Real.pi ^ 2) * a ^ 8 * c ^ 3 -
          a ^ 4 * c ^ 6 * (Real.pi ^ 2 - 24 * realZeta 3) -
          6 * c ^ 9 * realZeta 3) := by
  rfl

/-- Piece `ℓ₇` (`b² d⁴` homogeneous slice) of the parametric numerator. -/
noncomputable def paramL7 (a b c d : ℝ) : ℝ :=
  -8 * b ^ 2 * d ^ 4 *
    (18 * Real.eulerMascheroniConstant * a ^ 12 +
      3 * (4 * Real.eulerMascheroniConstant - Real.pi ^ 2) * a ^ 8 * c ^ 3 +
      a ^ 4 * c ^ 6 * (18 * realZeta 3 - 2 * Real.pi ^ 2 + 3 * Real.eulerMascheroniConstant) +
      c ^ 9 * (Real.pi ^ 2 - 9 * realZeta 3))

/-- Explicit formula for `paramL7`. -/
theorem paramL7_def (a b c d : ℝ) :
    paramL7 a b c d =
      -8 * b ^ 2 * d ^ 4 *
        (18 * Real.eulerMascheroniConstant * a ^ 12 +
          3 * (4 * Real.eulerMascheroniConstant - Real.pi ^ 2) * a ^ 8 * c ^ 3 +
          a ^ 4 * c ^ 6 * (18 * realZeta 3 - 2 * Real.pi ^ 2 + 3 * Real.eulerMascheroniConstant) +
          c ^ 9 * (Real.pi ^ 2 - 9 * realZeta 3)) := by
  rfl

/-- Repaired closed-form value of the five-parameter infinite series
`∑_{n=0}^∞ g(0)² / (f(n + 1) g(n) g(n + 1))` with `(2 b c³ - a⁴ d)` multiplying
`ℓ₃ + ℓ₄ + ℓ₅ + ℓ₇ + ℓ₆`. -/
noncomputable def paramClosedForm (a b c d u : ℝ) : ℝ :=
  (paramL1 a b c d + paramL2Base a b c d +
      (2 * b * c ^ 3 - a ^ 4 * d) *
        (paramL3 a b c d + paramL4 a b c d + paramL5 a b c d +
          paramL7 a b c d + paramL6 a b c d)) /
    paramDenom a b c d u

/-- Explicit formula for `paramClosedForm`. -/
theorem paramClosedForm_def (a b c d u : ℝ) :
    paramClosedForm a b c d u =
      (paramL1 a b c d + paramL2Base a b c d +
          (2 * b * c ^ 3 - a ^ 4 * d) *
            (paramL3 a b c d + paramL4 a b c d + paramL5 a b c d +
              paramL7 a b c d + paramL6 a b c d)) /
        paramDenom a b c d u := by
  rfl

/-- Literal printed quotient `(ℓ₁ + ℓ₂ + ℓ₃ + ℓ₄ + ℓ₅ + ℓ₇ + ℓ₆) / paramDenom` using
`paramL2Literal`. -/
noncomputable def paramLiteralForm (a b c d u : ℝ) : ℝ :=
  (paramL1 a b c d + paramL2Literal a b c d + paramL3 a b c d + paramL4 a b c d +
      paramL5 a b c d + paramL7 a b c d + paramL6 a b c d) /
    paramDenom a b c d u

/-- Explicit formula for `paramLiteralForm`. -/
theorem paramLiteralForm_def (a b c d u : ℝ) :
    paramLiteralForm a b c d u =
      (paramL1 a b c d + paramL2Literal a b c d + paramL3 a b c d + paramL4 a b c d +
          paramL5 a b c d + paramL7 a b c d + paramL6 a b c d) /
        paramDenom a b c d u := by
  rfl

/-! ### 3. Partial-Fraction Decomposition and Repaired Parametric Summation -/

private def pfNumA (a b d : ℝ) : ℝ :=
  -6 * a ^ 16 * d ^ 3 * (2 * b + d) ^ 4

private def pfNumD (a b c d : ℝ) : ℝ :=
  -24 * b ^ 2 * c ^ 9 * (2 * b + d) ^ 4 * (2 * b * c ^ 3 - a ^ 4 * (2 * b + d))

private def pfNumDBDiv (a b c d : ℝ) : ℝ :=
  24 * b ^ 2 * c ^ 9 * d ^ 3 * (2 * b * c ^ 3 - a ^ 4 * d)

private def pfNumDB (a b c d : ℝ) : ℝ :=
  pfNumDBDiv a b c d * (2 * b + d)

private def pfNum1 (a b c d : ℝ) : ℝ :=
  -(pfNumA a b d + pfNumD a b c d + pfNumDB a b c d)

private def pfNum2Div6 (a b c d : ℝ) : ℝ :=
  -c ^ 3 * d * (2 * b + d) ^ 2 *
    (a ^ 4 * d * (2 * b + d) + 2 * b * c ^ 3 * (2 * b + 2 * d)) *
    (2 * b * c ^ 3 - a ^ 4 * d) * (2 * b * c ^ 3 - a ^ 4 * (2 * b + d))

private def pfNum3 (a b c d : ℝ) : ℝ :=
  6 * c ^ 6 * d ^ 2 * (2 * b + d) ^ 3 * (2 * b * c ^ 3 - a ^ 4 * d) *
    (2 * b * c ^ 3 - a ^ 4 * (2 * b + d))

private theorem paramDenom_ne_zero {a b c d u : ℝ}
    (hc : c ≠ 0) (hd : d ≠ 0) (hu : u ≠ 0) (h2bd : 2 * b + d ≠ 0)
    (hdiff1 : 2 * b * c ^ 3 - a ^ 4 * d ≠ 0)
    (hdiff2 : 2 * b * c ^ 3 - a ^ 4 * (2 * b + d) ≠ 0) :
    paramDenom a b c d u ≠ 0 := by
  rw [paramDenom_def]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_)
    hu) ?_) hdiff1) hdiff2
  · norm_num
  · exact pow_ne_zero 9 hc
  · exact pow_ne_zero 3 hd
  · exact pow_ne_zero 2 h2bd

private theorem pf_polynomial_ident (a b c d u x : ℝ) :
    paramDenom a b c d u * (2 * b + d) ^ 2 =
      u * (pfNum1 a b c d * x ^ 2 * (a ^ 4 * x + c ^ 3) * (2 * b * x + d) *
            (2 * b * x + 2 * b + d) +
          pfNumA a b d * a ^ 4 * x ^ 3 * (2 * b * x + d) * (2 * b * x + 2 * b + d) +
          pfNumD a b c d * (2 * b) * x ^ 3 * (a ^ 4 * x + c ^ 3) * (2 * b * x + 2 * b + d) +
          pfNumDB a b c d * (2 * b) * x ^ 3 * (a ^ 4 * x + c ^ 3) * (2 * b * x + d) +
          6 * pfNum2Div6 a b c d * x * (a ^ 4 * x + c ^ 3) * (2 * b * x + d) *
            (2 * b * x + 2 * b + d) +
          pfNum3 a b c d * (a ^ 4 * x + c ^ 3) * (2 * b * x + d) * (2 * b * x + 2 * b + d)) := by
  simp only [paramDenom, pfNum1, pfNumA, pfNumD, pfNumDB, pfNumDBDiv, pfNum2Div6, pfNum3]
  ring

private theorem closedForm_numerator_ident (a b c d psiD psiA gamma pi2 zeta3 : ℝ) :
    -(pfNum1 a b c d * (-gamma) + pfNumA a b d * psiA + pfNumD a b c d * psiD +
        pfNumDB a b c d * psiD + pfNumDBDiv a b c d * (2 * b)) +
      pfNum2Div6 a b c d * pi2 + pfNum3 a b c d * zeta3 =
    96 * b ^ 3 * c ^ 9 * (2 * b + d) * psiD *
        (b * c ^ 3 * (4 * b ^ 2 + 6 * b * d + 3 * d ^ 2) -
          2 * a ^ 4 * (2 * b ^ 3 + 4 * b ^ 2 * d + 3 * b * d ^ 2 + d ^ 3)) +
      6 * a ^ 16 * d ^ 3 * (2 * b + d) ^ 4 * psiA +
      (2 * b * c ^ 3 - a ^ 4 * d) *
        ((384 * gamma * b ^ 6 * c ^ 6 * (c ^ 3 - a ^ 4) -
            32 * b ^ 5 * c ^ 3 * d *
              (6 * gamma * a ^ 8 + (24 * gamma - pi2) * a ^ 4 * c ^ 3 +
                (pi2 - 24 * gamma) * c ^ 6) +
            a ^ 4 * d ^ 6 * (-6 * gamma * a ^ 8 + pi2 * a ^ 4 * c ^ 3 - 6 * c ^ 6 * zeta3)) +
          (-16 * b ^ 4 * d ^ 2 *
            (6 * gamma * a ^ 12 + (24 * gamma - pi2) * a ^ 8 * c ^ 3 +
              2 * a ^ 4 * c ^ 6 * (3 * zeta3 - 2 * pi2 + 18 * gamma) -
              2 * c ^ 9 * (3 * zeta3 - 2 * pi2 + 18 * gamma))) +
          (8 * b ^ 3 * d ^ 3 *
            (-24 * gamma * a ^ 12 + 4 * (pi2 - 9 * gamma) * a ^ 8 * c ^ 3 -
              6 * a ^ 4 * c ^ 6 * (4 * zeta3 - pi2 + 4 * gamma) +
              c ^ 9 * (18 * zeta3 - 5 * pi2 + 18 * gamma - 6))) +
          (-8 * b ^ 2 * d ^ 4 *
            (18 * gamma * a ^ 12 + 3 * (4 * gamma - pi2) * a ^ 8 * c ^ 3 +
              a ^ 4 * c ^ 6 * (18 * zeta3 - 2 * pi2 + 3 * gamma) +
              c ^ 9 * (pi2 - 9 * zeta3))) +
          (-2 * b * d ^ 5 *
            (24 * gamma * a ^ 12 + 2 * (3 * gamma - 2 * pi2) * a ^ 8 * c ^ 3 -
              a ^ 4 * c ^ 6 * (pi2 - 24 * zeta3) - 6 * c ^ 9 * zeta3))) := by
  simp only [pfNum1, pfNumA, pfNumD, pfNumDB, pfNumDBDiv, pfNum2Div6, pfNum3]
  ring

private theorem ramanujanTerm_param_eq_partial_fractions_aux {a b c d u : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hu : u ≠ 0)
    (h2bd : 2 * b + d ≠ 0) (hdiff1 : 2 * b * c ^ 3 - a ^ 4 * d ≠ 0)
    (hdiff2 : 2 * b * c ^ 3 - a ^ 4 * (2 * b + d) ≠ 0)
    (hpole1 : ∀ m : ℕ, d / (2 * b) + 1 ≠ -(m : ℝ))
    (hpole2 : ∀ m : ℕ, c ^ 3 / a ^ 4 + 1 ≠ -(m : ℝ)) (n : ℕ) :
    ramanujanTerm (paramF a c u) (paramG b d) n =
      (pfNum1 a b c d / paramDenom a b c d u) / ((n : ℝ) + 1) +
        (pfNumA a b d / paramDenom a b c d u) / ((n : ℝ) + (c ^ 3 / a ^ 4 + 1)) +
        (pfNumD a b c d / paramDenom a b c d u) / ((n : ℝ) + (d / (2 * b) + 1)) +
        (pfNumDB a b c d / paramDenom a b c d u) / ((n : ℝ) + (d / (2 * b) + 2)) +
        (6 * pfNum2Div6 a b c d / paramDenom a b c d u) * (1 / ((n : ℝ) + 1) ^ 2) +
        (pfNum3 a b c d / paramDenom a b c d u) * (1 / ((n : ℝ) + 1) ^ 3) := by
  let x : ℝ := (n : ℝ) + 1
  have hx : x ≠ 0 := by positivity
  have ha4 : a ^ 4 ≠ 0 := pow_ne_zero 4 ha
  have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb
  have hD0 : paramDenom a b c d u ≠ 0 := paramDenom_ne_zero hc hd hu h2bd hdiff1 hdiff2
  have hsA : (n : ℝ) + (c ^ 3 / a ^ 4 + 1) ≠ 0 := by
    intro h0
    exact hpole2 n (by linarith)
  have hsD : (n : ℝ) + (d / (2 * b) + 1) ≠ 0 := by
    intro h0
    exact hpole1 n (by linarith)
  have hsDB : (n : ℝ) + (d / (2 * b) + 2) ≠ 0 := by
    intro h0
    exact hpole1 (n + 1) (by push_cast; linarith)
  have hAxC : a ^ 4 * x + c ^ 3 ≠ 0 := by
    intro h0
    apply hsA
    have h1 : x + c ^ 3 / a ^ 4 = (a ^ 4 * x + c ^ 3) / a ^ 4 := by
      field_simp [ha4]
    have h2 : (n : ℝ) + (c ^ 3 / a ^ 4 + 1) = x + c ^ 3 / a ^ 4 := by
      dsimp only [x]; ring
    rw [h2, h1, h0, zero_div]
  have hBxD : 2 * b * x + d ≠ 0 := by
    intro h0
    apply hsD
    have h1 : x + d / (2 * b) = (2 * b * x + d) / (2 * b) := by
      field_simp [h2b]
    have h2 : (n : ℝ) + (d / (2 * b) + 1) = x + d / (2 * b) := by
      dsimp only [x]; ring
    rw [h2, h1, h0, zero_div]
  have hBxDB : 2 * b * x + 2 * b + d ≠ 0 := by
    intro h0
    apply hsDB
    have h1 : x + d / (2 * b) + 1 = (2 * b * x + 2 * b + d) / (2 * b) := by
      field_simp [h2b]; ring
    have h2 : (n : ℝ) + (d / (2 * b) + 2) = x + d / (2 * b) + 1 := by
      dsimp only [x]; ring
    rw [h2, h1, h0, zero_div]
  have htermA :
      (pfNumA a b d / paramDenom a b c d u) / ((n : ℝ) + (c ^ 3 / a ^ 4 + 1)) =
        (pfNumA a b d * a ^ 4) / (paramDenom a b c d u * (a ^ 4 * x + c ^ 3)) := by
    have hden : (n : ℝ) + (c ^ 3 / a ^ 4 + 1) = (a ^ 4 * x + c ^ 3) / a ^ 4 := by
      dsimp only [x]; field_simp [ha4]; ring
    rw [hden]
    field_simp [hD0, ha4, hAxC]
  have htermD :
      (pfNumD a b c d / paramDenom a b c d u) / ((n : ℝ) + (d / (2 * b) + 1)) =
        (pfNumD a b c d * (2 * b)) / (paramDenom a b c d u * (2 * b * x + d)) := by
    have hden : (n : ℝ) + (d / (2 * b) + 1) = (2 * b * x + d) / (2 * b) := by
      dsimp only [x]; field_simp [h2b]; ring
    rw [hden]
    field_simp [hD0, h2b, hBxD]
  have htermDB :
      (pfNumDB a b c d / paramDenom a b c d u) / ((n : ℝ) + (d / (2 * b) + 2)) =
        (pfNumDB a b c d * (2 * b)) / (paramDenom a b c d u * (2 * b * x + 2 * b + d)) := by
    have hden : (n : ℝ) + (d / (2 * b) + 2) = (2 * b * x + 2 * b + d) / (2 * b) := by
      dsimp only [x]; field_simp [h2b]; ring
    rw [hden]
    field_simp [hD0, h2b, hBxDB]
  rw [htermA, htermD, htermDB, ramanujanTerm_def, paramG_zero, paramF_def, paramG_def, paramG_def]
  have hlhs_den :
      ((a * ((n : ℝ) + 1)) ^ 4 + (c * ((n : ℝ) + 1)) ^ 3) * u *
          (d + b * (2 + 2 * (n : ℝ))) * (d + b * (2 + 2 * ((n : ℝ) + 1))) =
        u * x ^ 3 * (a ^ 4 * x + c ^ 3) * (2 * b * x + d) * (2 * b * x + 2 * b + d) := by
    dsimp only [x]
    ring
  have hlhs_num : (d + 2 * b) ^ 2 = (2 * b + d) ^ 2 := by ring
  rw [hlhs_den, hlhs_num]
  change (2 * b + d) ^ 2 /
        (u * x ^ 3 * (a ^ 4 * x + c ^ 3) * (2 * b * x + d) * (2 * b * x + 2 * b + d)) =
      (pfNum1 a b c d / paramDenom a b c d u) / x +
        pfNumA a b d * a ^ 4 / (paramDenom a b c d u * (a ^ 4 * x + c ^ 3)) +
        pfNumD a b c d * (2 * b) / (paramDenom a b c d u * (2 * b * x + d)) +
        pfNumDB a b c d * (2 * b) / (paramDenom a b c d u * (2 * b * x + 2 * b + d)) +
        6 * pfNum2Div6 a b c d / paramDenom a b c d u * (1 / x ^ 2) +
        pfNum3 a b c d / paramDenom a b c d u * (1 / x ^ 3)
  let D0 : ℝ := paramDenom a b c d u
  let P : ℝ := x ^ 3 * (a ^ 4 * x + c ^ 3) * (2 * b * x + d) * (2 * b * x + 2 * b + d)
  have hP : P ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hx) hAxC) hBxD) hBxDB
  have huP : u * x ^ 3 * (a ^ 4 * x + c ^ 3) * (2 * b * x + d) * (2 * b * x + 2 * b + d) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hu (pow_ne_zero 3 hx)) hAxC) hBxD) hBxDB
  have hD0P : D0 * P ≠ 0 := mul_ne_zero hD0 hP
  have hrhs :
      (pfNum1 a b c d / D0) / x +
          pfNumA a b d * a ^ 4 / (D0 * (a ^ 4 * x + c ^ 3)) +
          pfNumD a b c d * (2 * b) / (D0 * (2 * b * x + d)) +
          pfNumDB a b c d * (2 * b) / (D0 * (2 * b * x + 2 * b + d)) +
          6 * pfNum2Div6 a b c d / D0 * (1 / x ^ 2) +
          pfNum3 a b c d / D0 * (1 / x ^ 3) =
        (pfNum1 a b c d * x ^ 2 * (a ^ 4 * x + c ^ 3) * (2 * b * x + d) *
              (2 * b * x + 2 * b + d) +
            pfNumA a b d * a ^ 4 * x ^ 3 * (2 * b * x + d) * (2 * b * x + 2 * b + d) +
            pfNumD a b c d * (2 * b) * x ^ 3 * (a ^ 4 * x + c ^ 3) * (2 * b * x + 2 * b + d) +
            pfNumDB a b c d * (2 * b) * x ^ 3 * (a ^ 4 * x + c ^ 3) * (2 * b * x + d) +
            6 * pfNum2Div6 a b c d * x * (a ^ 4 * x + c ^ 3) * (2 * b * x + d) *
              (2 * b * x + 2 * b + d) +
            pfNum3 a b c d * (a ^ 4 * x + c ^ 3) * (2 * b * x + d) * (2 * b * x + 2 * b + d)) /
          (D0 * P) := by
    rw [eq_div_iff hD0P]
    have t1 : (pfNum1 a b c d / D0) / x * (D0 * P) =
        pfNum1 a b c d * x ^ 2 * (a ^ 4 * x + c ^ 3) * (2 * b * x + d) *
          (2 * b * x + 2 * b + d) := by
      dsimp only [P]; rw [div_div, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hD0 hx)]; ring
    have t2 : pfNumA a b d * a ^ 4 / (D0 * (a ^ 4 * x + c ^ 3)) * (D0 * P) =
        pfNumA a b d * a ^ 4 * x ^ 3 * (2 * b * x + d) * (2 * b * x + 2 * b + d) := by
      dsimp only [P]; rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hD0 hAxC)]; ring
    have t3 : pfNumD a b c d * (2 * b) / (D0 * (2 * b * x + d)) * (D0 * P) =
        pfNumD a b c d * (2 * b) * x ^ 3 * (a ^ 4 * x + c ^ 3) * (2 * b * x + 2 * b + d) := by
      dsimp only [P]; rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hD0 hBxD)]; ring
    have t4 : pfNumDB a b c d * (2 * b) / (D0 * (2 * b * x + 2 * b + d)) * (D0 * P) =
        pfNumDB a b c d * (2 * b) * x ^ 3 * (a ^ 4 * x + c ^ 3) * (2 * b * x + d) := by
      dsimp only [P]; rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hD0 hBxDB)]; ring
    have t5 : 6 * pfNum2Div6 a b c d / D0 * (1 / x ^ 2) * (D0 * P) =
        6 * pfNum2Div6 a b c d * x * (a ^ 4 * x + c ^ 3) * (2 * b * x + d) *
          (2 * b * x + 2 * b + d) := by
      dsimp only [P]
      rw [mul_one_div, div_div, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hD0 (pow_ne_zero 2 hx))]
      ring
    have t6 : pfNum3 a b c d / D0 * (1 / x ^ 3) * (D0 * P) =
        pfNum3 a b c d * (a ^ 4 * x + c ^ 3) * (2 * b * x + d) * (2 * b * x + 2 * b + d) := by
      dsimp only [P]
      rw [mul_one_div, div_div, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hD0 (pow_ne_zero 3 hx))]
      ring
    rw [add_mul, add_mul, add_mul, add_mul, add_mul, t1, t2, t3, t4, t5, t6]
  change _ = (pfNum1 a b c d / D0) / x + _ + _ + _ + _ + _
  rw [hrhs, div_eq_div_iff huP hD0P]
  dsimp only [D0, P]
  linear_combination P * pf_polynomial_ident a b c d u x

/-- Exact termwise partial-fraction decomposition of `ramanujanTerm (paramF a c u) (paramG b d) n`
into four zero-sum simple poles and `(n + 1)⁻²`, `(n + 1)⁻³` powers at every `n : ℕ`. -/
theorem ramanujanTerm_param_eq_partial_fractions {a b c d u : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hu : u ≠ 0)
    (h2bd : 2 * b + d ≠ 0) (hdiff1 : 2 * b * c ^ 3 - a ^ 4 * d ≠ 0)
    (hdiff2 : 2 * b * c ^ 3 - a ^ 4 * (2 * b + d) ≠ 0)
    (hpole1 : ∀ m : ℕ, d / (2 * b) + 1 ≠ -(m : ℝ))
    (hpole2 : ∀ m : ℕ, c ^ 3 / a ^ 4 + 1 ≠ -(m : ℝ)) (n : ℕ) :
    let eA : ℝ :=
      -a ^ 16 * (2 * b + d) ^ 2 /
        (u * c ^ 9 * (2 * b * c ^ 3 - a ^ 4 * d) * (2 * b * c ^ 3 - a ^ 4 * (2 * b + d)))
    let eD : ℝ := -4 * b ^ 2 * (2 * b + d) ^ 2 / (u * d ^ 3 * (2 * b * c ^ 3 - a ^ 4 * d))
    let eDB : ℝ := 4 * b ^ 2 / (u * (2 * b + d) * (2 * b * c ^ 3 - a ^ 4 * (2 * b + d)))
    let e1 : ℝ := -(eA + eD + eDB)
    let e3 : ℝ := (2 * b + d) / (u * c ^ 3 * d)
    let e2 : ℝ := -e3 * (a ^ 4 / c ^ 3 + 2 * b / d + 2 * b / (2 * b + d))
    ramanujanTerm (paramF a c u) (paramG b d) n =
      e1 / ((n : ℝ) + 1) +
        eA / ((n : ℝ) + (c ^ 3 / a ^ 4 + 1)) +
        eD / ((n : ℝ) + (d / (2 * b) + 1)) +
        eDB / ((n : ℝ) + (d / (2 * b) + 2)) +
        e2 / ((n : ℝ) + 1) ^ 2 +
        e3 / ((n : ℝ) + 1) ^ 3 := by
  intro eA eD eDB e1 e3 e2
  rw [ramanujanTerm_param_eq_partial_fractions_aux ha hb hc hd hu h2bd hdiff1 hdiff2 hpole1 hpole2]
  have hD0 : paramDenom a b c d u ≠ 0 := paramDenom_ne_zero hc hd hu h2bd hdiff1 hdiff2
  have hc3 : c ^ 3 ≠ 0 := pow_ne_zero 3 hc
  have huc3d : u * c ^ 3 * d ≠ 0 := mul_ne_zero (mul_ne_zero hu hc3) hd
  have heA : pfNumA a b d / paramDenom a b c d u = eA := by
    have hden : u * c ^ 9 * (2 * b * c ^ 3 - a ^ 4 * d) *
        (2 * b * c ^ 3 - a ^ 4 * (2 * b + d)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hu (pow_ne_zero 9 hc)) hdiff1) hdiff2
    dsimp only [eA]
    rw [div_eq_div_iff hD0 hden, pfNumA, paramDenom_def]
    ring
  have heD : pfNumD a b c d / paramDenom a b c d u = eD := by
    have hden : u * d ^ 3 * (2 * b * c ^ 3 - a ^ 4 * d) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hu (pow_ne_zero 3 hd)) hdiff1
    dsimp only [eD]
    rw [div_eq_div_iff hD0 hden, pfNumD, paramDenom_def]
    ring
  have heDB : pfNumDB a b c d / paramDenom a b c d u = eDB := by
    have hden : u * (2 * b + d) * (2 * b * c ^ 3 - a ^ 4 * (2 * b + d)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hu h2bd) hdiff2
    dsimp only [eDB]
    rw [div_eq_div_iff hD0 hden, pfNumDB, pfNumDBDiv, paramDenom_def]
    ring
  have he1 : pfNum1 a b c d / paramDenom a b c d u = e1 := by
    dsimp only [e1]
    rw [pfNum1, ← heA, ← heD, ← heDB]
    ring
  have he3 : pfNum3 a b c d / paramDenom a b c d u = e3 := by
    dsimp only [e3]
    rw [div_eq_div_iff hD0 huc3d, pfNum3, paramDenom_def]
    ring
  have he2 : 6 * pfNum2Div6 a b c d / paramDenom a b c d u = e2 := by
    rw [div_eq_iff hD0]
    dsimp only [e2, e3]
    rw [pfNum2Div6, paramDenom_def]
    field_simp [hc3, hd, h2bd, huc3d]
    ring
  rw [he1, heA, heD, heDB, he2, he3]
  ring

/-- **Repaired five-parameter infinite-series evaluation**: away from degenerate parameter loci and
nonpositive integer digamma poles, `ramanujanTerm (paramF a c u) (paramG b d)` sums to
`paramClosedForm a b c d u`. -/
theorem hasSum_ramanujanTerm_param {a b c d u : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hu : u ≠ 0)
    (h2bd : 2 * b + d ≠ 0) (hdiff1 : 2 * b * c ^ 3 - a ^ 4 * d ≠ 0)
    (hdiff2 : 2 * b * c ^ 3 - a ^ 4 * (2 * b + d) ≠ 0)
    (hpole1 : ∀ n : ℕ, d / (2 * b) + 1 ≠ -(n : ℝ))
    (hpole2 : ∀ n : ℕ, c ^ 3 / a ^ 4 + 1 ≠ -(n : ℝ)) :
    HasSum (ramanujanTerm (paramF a c u) (paramG b d)) (paramClosedForm a b c d u) := by
  let D0 : ℝ := paramDenom a b c d u
  have hD0 : D0 ≠ 0 := paramDenom_ne_zero hc hd hu h2bd hdiff1 hdiff2
  have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb
  let cVec : Fin 4 → ℝ :=
    ![pfNum1 a b c d / D0, pfNumA a b d / D0, pfNumD a b c d / D0, pfNumDB a b c d / D0]
  let sVec : Fin 4 → ℝ :=
    ![1, c ^ 3 / a ^ 4 + 1, d / (2 * b) + 1, d / (2 * b) + 2]
  have hs_poles : ∀ i ∈ (Finset.univ : Finset (Fin 4)), ∀ m : ℕ, sVec i ≠ -(m : ℝ) := by
    intro i _ m
    fin_cases i
    · dsimp [sVec]; linarith [Nat.cast_nonneg (α := ℝ) m]
    · exact hpole2 m
    · exact hpole1 m
    · dsimp [sVec]
      intro hm
      exact hpole1 (m + 1) (by push_cast; linarith)
  have hc_sum : ∑ i ∈ (Finset.univ : Finset (Fin 4)), cVec i = 0 := by
    rw [Fin.sum_univ_four]
    simp only [cVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pfNum1]
    ring
  have hsimple := hasSum_zero_residue_simple_poles Finset.univ cVec sVec hs_poles hc_sum
  have hzeta2 := (hasSum_realZeta (k := 2) (by decide)).mul_left (6 * pfNum2Div6 a b c d / D0)
  have hzeta3 := (hasSum_realZeta (k := 3) (by decide)).mul_left (pfNum3 a b c d / D0)
  have htot := (hsimple.add hzeta2).add hzeta3
  convert htot using 1
  · ext n
    rw [ramanujanTerm_param_eq_partial_fractions_aux ha hb hc hd hu h2bd hdiff1 hdiff2
      hpole1 hpole2 n, Fin.sum_univ_four]
    simp only [D0, cVec, sVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · rw [Fin.sum_univ_four, realZeta_two]
    simp only [cVec, sVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hdigDB :
        Real.digamma (d / (2 * b) + 2) =
          Real.digamma (d / (2 * b) + 1) + 2 * b / (2 * b + d) := by
      have hshift : d / (2 * b) + 2 = (d / (2 * b) + 1) + 1 := by ring
      have hd2b : d + 2 * b ≠ 0 := by rwa [add_comm]
      rw [hshift, Real.digamma_apply_add_one hpole1]
      congr 1
      field_simp [h2b, h2bd, hd2b]
      ring
    rw [Real.digamma_one, hdigDB]
    have hDB_cancel :
        pfNumDB a b c d / D0 * (Real.digamma (d / (2 * b) + 1) + 2 * b / (2 * b + d)) =
          (pfNumDB a b c d * Real.digamma (d / (2 * b) + 1) +
            pfNumDBDiv a b c d * (2 * b)) / D0 := by
      rw [pfNumDB]
      field_simp [hD0, h2bd]
    rw [hDB_cancel, paramClosedForm_def, paramL1_def, paramL2Base_def, paramL3_def, paramL4_def,
      paramL5_def, paramL6_def, paramL7_def]
    have hId := closedForm_numerator_ident a b c d
      (Real.digamma (d / (2 * b) + 1)) (Real.digamma (c ^ 3 / a ^ 4 + 1))
      Real.eulerMascheroniConstant (Real.pi ^ 2) (realZeta 3)
    dsimp only [D0]
    linear_combination -(1 / paramDenom a b c d u) * hId

/-- Closed-form `tsum` evaluation `ramanujanLimit (paramF a c u) (paramG b d) =
paramClosedForm a b c d u`. -/
theorem ramanujanLimit_param {a b c d u : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hu : u ≠ 0)
    (h2bd : 2 * b + d ≠ 0) (hdiff1 : 2 * b * c ^ 3 - a ^ 4 * d ≠ 0)
    (hdiff2 : 2 * b * c ^ 3 - a ^ 4 * (2 * b + d) ≠ 0)
    (hpole1 : ∀ n : ℕ, d / (2 * b) + 1 ≠ -(n : ℝ))
    (hpole2 : ∀ n : ℕ, c ^ 3 / a ^ 4 + 1 ≠ -(n : ℝ)) :
    ramanujanLimit (paramF a c u) (paramG b d) = paramClosedForm a b c d u := by
  exact (hasSum_ramanujanTerm_param ha hb hc hd hu h2bd hdiff1 hdiff2 hpole1 hpole2).tsum_eq

/-- Convergence of the reciprocal continued-fraction ratios `dens n / nums n` of
`ramanujanRealGCF (paramF a c u) (paramG b d)` to `paramClosedForm a b c d u`. -/
theorem tendsto_dens_div_nums_ramanujanRealGCF_param {a b c d u : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hu : u ≠ 0)
    (h2bd : 2 * b + d ≠ 0) (hdiff1 : 2 * b * c ^ 3 - a ^ 4 * d ≠ 0)
    (hdiff2 : 2 * b * c ^ 3 - a ^ 4 * (2 * b + d) ≠ 0)
    (hpole1 : ∀ n : ℕ, d / (2 * b) + 1 ≠ -(n : ℝ))
    (hpole2 : ∀ n : ℕ, c ^ 3 / a ^ 4 + 1 ≠ -(n : ℝ)) :
    Tendsto (fun n : ℕ ↦
      (ramanujanRealGCF (paramF a c u) (paramG b d)).dens n /
        (ramanujanRealGCF (paramF a c u) (paramG b d)).nums n)
      atTop (nhds (paramClosedForm a b c d u)) := by
  have hf := (paramF_add_one_ne_zero_iff ha hu).mpr hpole2
  have hg := (paramG_nat_ne_zero_iff hb).mpr hpole1
  exact (hasSum_ramanujanTerm_bridge (paramF_zero a c u) hf hg
    (hasSum_ramanujanTerm_param ha hb hc hd hu h2bd hdiff1 hdiff2 hpole1 hpole2)).2.1

/-- Convergence of the continued-fraction convergents
`(ramanujanRealGCF (paramF a c u) (paramG b d)).convs` to `(paramClosedForm a b c d u)⁻¹` whenever
`paramClosedForm a b c d u ≠ 0`. -/
theorem tendsto_convs_ramanujanRealGCF_param {a b c d u : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hu : u ≠ 0)
    (h2bd : 2 * b + d ≠ 0) (hdiff1 : 2 * b * c ^ 3 - a ^ 4 * d ≠ 0)
    (hdiff2 : 2 * b * c ^ 3 - a ^ 4 * (2 * b + d) ≠ 0)
    (hpole1 : ∀ n : ℕ, d / (2 * b) + 1 ≠ -(n : ℝ))
    (hpole2 : ∀ n : ℕ, c ^ 3 / a ^ 4 + 1 ≠ -(n : ℝ))
    (hL : paramClosedForm a b c d u ≠ 0) :
    Tendsto (ramanujanRealGCF (paramF a c u) (paramG b d)).convs
      atTop (nhds (paramClosedForm a b c d u)⁻¹) := by
  have hf := (paramF_add_one_ne_zero_iff ha hu).mpr hpole2
  have hg := (paramG_nat_ne_zero_iff hb).mpr hpole1
  exact tendsto_convs_ramanujanRealGCF (paramF_zero a c u) hf hg
    (hasSum_ramanujanTerm_param ha hb hc hd hu h2bd hdiff1 hdiff2 hpole1 hpole2) hL

/-! ### 4. Positive-Parameter Specialization -/

/-- When `a, b, c, d, u > 0` with distinct simple poles, every series summand is strictly positive
and `HasSum (ramanujanTerm (paramF a c u) (paramG b d)) (paramClosedForm a b c d u)` holds
without extra pole hypotheses. -/
theorem hasSum_ramanujanTerm_param_of_pos {a b c d u : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hu : 0 < u)
    (hdiff1 : 2 * b * c ^ 3 - a ^ 4 * d ≠ 0)
    (hdiff2 : 2 * b * c ^ 3 - a ^ 4 * (2 * b + d) ≠ 0) :
    HasSum (ramanujanTerm (paramF a c u) (paramG b d)) (paramClosedForm a b c d u) := by
  have hpole1 : ∀ n : ℕ, d / (2 * b) + 1 ≠ -(n : ℝ) := fun n ↦ by
    have hpos : 0 < d / (2 * b) + 1 := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpole2 : ∀ n : ℕ, c ^ 3 / a ^ 4 + 1 ≠ -(n : ℝ) := fun n ↦ by
    have hpos : 0 < c ^ 3 / a ^ 4 + 1 := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact hasSum_ramanujanTerm_param ha.ne' hb.ne' hc.ne' hd.ne' hu.ne' (by positivity)
    hdiff1 hdiff2 hpole1 hpole2

/-- For `a, b, c, d, u > 0` with distinct simple poles, `paramClosedForm a b c d u` is strictly
positive. -/
theorem paramClosedForm_pos_of_pos {a b c d u : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hu : 0 < u)
    (hdiff1 : 2 * b * c ^ 3 - a ^ 4 * d ≠ 0)
    (hdiff2 : 2 * b * c ^ 3 - a ^ 4 * (2 * b + d) ≠ 0) :
    0 < paramClosedForm a b c d u := by
  have hS := hasSum_ramanujanTerm_param_of_pos ha hb hc hd hu hdiff1 hdiff2
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ ramanujanTerm (paramF a c u) (paramG b d) n := fun n ↦ by
    rw [ramanujanTerm_def, paramG_zero, paramF_def, paramG_def, paramG_def]
    positivity
  have hterm0_pos : 0 < ramanujanTerm (paramF a c u) (paramG b d) 0 := by
    rw [ramanujanTerm_def, paramG_zero, paramF_def, paramG_def, paramG_def]
    positivity
  have hle : ∑ i ∈ Finset.range 1, ramanujanTerm (paramF a c u) (paramG b d) i ≤
      paramClosedForm a b c d u := by
    rw [← hS.tsum_eq]
    exact hS.summable.sum_le_tsum (Finset.range 1) fun n _ ↦ hterm_nonneg n
  rw [Finset.sum_range_one] at hle
  exact lt_of_lt_of_le hterm0_pos hle

/-- Positive-parameter specialization of `ramanujanLimit_param`. -/
theorem ramanujanLimit_param_of_pos {a b c d u : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hu : 0 < u)
    (hdiff1 : 2 * b * c ^ 3 - a ^ 4 * d ≠ 0)
    (hdiff2 : 2 * b * c ^ 3 - a ^ 4 * (2 * b + d) ≠ 0) :
    ramanujanLimit (paramF a c u) (paramG b d) = paramClosedForm a b c d u := by
  exact (hasSum_ramanujanTerm_param_of_pos ha hb hc hd hu hdiff1 hdiff2).tsum_eq

/-- Positive-parameter continued-fraction convergence: when `a, b, c, d, u > 0` with distinct
simple poles, `(ramanujanRealGCF (paramF a c u) (paramG b d)).convs` converges unconditionally to
`(paramClosedForm a b c d u)⁻¹`. -/
theorem tendsto_convs_ramanujanRealGCF_param_of_pos {a b c d u : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hu : 0 < u)
    (hdiff1 : 2 * b * c ^ 3 - a ^ 4 * d ≠ 0)
    (hdiff2 : 2 * b * c ^ 3 - a ^ 4 * (2 * b + d) ≠ 0) :
    Tendsto (ramanujanRealGCF (paramF a c u) (paramG b d)).convs
      atTop (nhds (paramClosedForm a b c d u)⁻¹) := by
  have hpole1 : ∀ n : ℕ, d / (2 * b) + 1 ≠ -(n : ℝ) := fun n ↦ by
    have hpos : 0 < d / (2 * b) + 1 := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpole2 : ∀ n : ℕ, c ^ 3 / a ^ 4 + 1 ≠ -(n : ℝ) := fun n ↦ by
    have hpos : 0 < c ^ 3 / a ^ 4 + 1 := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact tendsto_convs_ramanujanRealGCF_param ha.ne' hb.ne' hc.ne' hd.ne' hu.ne' (by positivity)
    hdiff1 hdiff2 hpole1 hpole2 (paramClosedForm_pos_of_pos ha hb hc hd hu hdiff1 hdiff2).ne'

/-! ### 5. Benchmark Evaluation and Counterexamples to the Literal Display -/

/-- Exact transcendental evaluation of `paramClosedForm` at `(a, b, c, d, u) = (1, 1, 1, 1, 1)`. -/
theorem paramClosedForm_ones :
    paramClosedForm 1 1 1 1 1 =
      599 / 9 - 224 / 3 * Real.log 2 - 11 / 6 * Real.pi ^ 2 + 3 * realZeta 3 := by
  rw [paramClosedForm_def, paramDenom_def, paramL1_def, paramL2Base_def, paramL3_def, paramL4_def,
    paramL5_def, paramL6_def, paramL7_def]
  have h32 : (1 : ℝ) / (2 * 1) + 1 = 3 / 2 := by norm_num
  have h2 : (1 : ℝ) ^ 3 / (1 : ℝ) ^ 4 + 1 = (1 : ℝ) + 1 := by norm_num
  have hdig2 : Real.digamma ((1 : ℝ) + 1) = 1 - Real.eulerMascheroniConstant := by
    simpa using real_digamma_nat_add_one 1
  rw [h32, h2, real_digamma_three_halves, hdig2]
  ring

/-- Concrete evaluation of the infinite series `ramanujanLimit (paramF 1 1 1) (paramG 1 1)`. -/
theorem ramanujanLimit_param_ones :
    ramanujanLimit (paramF 1 1 1) (paramG 1 1) =
      599 / 9 - 224 / 3 * Real.log 2 - 11 / 6 * Real.pi ^ 2 + 3 * realZeta 3 := by
  rw [ramanujanLimit_param_of_pos zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    (by norm_num) (by norm_num), paramClosedForm_ones]

/-- At `(a, b, c, d, u) = (1, 1, 1, 1, 1)`, the literal expression `paramLiteralForm` differs from
`paramClosedForm` by `-1 / 54`. -/
theorem paramLiteralForm_sub_paramClosedForm_ones :
    paramLiteralForm 1 1 1 1 1 - paramClosedForm 1 1 1 1 1 = -1 / 54 := by
  rw [paramLiteralForm_def, paramClosedForm_def, paramL2Literal_def, paramDenom_def]
  ring

/-- Strictly positive rational counterexample `(a, b, c, d, u) = (1, 1, 1, 1, 1)` satisfying every
positivity, nonvanishing, and distinct-pole condition while refuting equality between
`ramanujanLimit (paramF a c u) (paramG b d)` and the literal printed expression
`paramLiteralForm a b c d u`. -/
theorem errata_parametric_literal_counterexample :
    let a : ℝ := 1
    let b : ℝ := 1
    let c : ℝ := 1
    let d : ℝ := 1
    let u : ℝ := 1
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < u ∧
      2 * b + d ≠ 0 ∧
      2 * b * c ^ 3 - a ^ 4 * d ≠ 0 ∧
      2 * b * c ^ 3 - a ^ 4 * (2 * b + d) ≠ 0 ∧
      (∀ n : ℕ, paramG b d n ≠ 0) ∧
      (∀ n : ℕ, paramF a c u ((n : ℝ) + 1) ≠ 0) ∧
      paramLiteralForm a b c d u ≠ paramClosedForm a b c d u ∧
      ramanujanLimit (paramF a c u) (paramG b d) ≠ paramLiteralForm a b c d u := by
  dsimp only
  refine ⟨zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [paramG_def]
    positivity
  · intro n
    rw [paramF_def]
    positivity
  · have hdiff := paramLiteralForm_sub_paramClosedForm_ones
    linarith
  · rw [ramanujanLimit_param_of_pos zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
      (by norm_num) (by norm_num)]
    have hdiff := paramLiteralForm_sub_paramClosedForm_ones
    linarith

/-- Second strictly positive counterexample `(a, b, c, d, u) = (2, 1, 1, 1, 1)` where the detached
prefactor `2 b c³ - a⁴ d = -14 ≠ 1`, exhibiting both the additive `+` split in `paramL2Literal` and
the missing parentheses around `ℓ₃ + ℓ₄ + ℓ₅ + ℓ₇ + ℓ₆` simultaneously. -/
theorem errata_parametric_literal_nonunit_factor_counterexample :
    let a : ℝ := 2
    let b : ℝ := 1
    let c : ℝ := 1
    let d : ℝ := 1
    let u : ℝ := 1
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < u ∧
      2 * b * c ^ 3 - a ^ 4 * d ≠ 0 ∧
      2 * b * c ^ 3 - a ^ 4 * d ≠ 1 ∧
      2 * b * c ^ 3 - a ^ 4 * (2 * b + d) ≠ 0 ∧
      ramanujanLimit (paramF a c u) (paramG b d) ≠ paramLiteralForm a b c d u := by
  dsimp only
  refine ⟨by norm_num, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
    by norm_num, by norm_num, by norm_num, ?_⟩
  rw [ramanujanLimit_param_of_pos (by norm_num) zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    (by norm_num) (by norm_num)]
  have hsub :
      paramLiteralForm 2 1 1 1 1 - paramClosedForm 2 1 1 1 1 =
        -367 / 17388 - 6850 / 7 * Real.eulerMascheroniConstant + 10 * Real.pi ^ 2 -
          45 / 14 * realZeta 3 := by
    rw [paramLiteralForm_def, paramClosedForm_def, paramL2Literal_def, paramDenom_def,
      paramL3_def, paramL4_def, paramL5_def, paramL6_def, paramL7_def]
    ring
  have hgamma : 1 / 2 < Real.eulerMascheroniConstant := Real.one_half_lt_eulerMascheroniConstant
  have hpi_sq : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_le_four]
  have hzeta : 1 < realZeta 3 := one_lt_realZeta_three
  intro heq
  have hzero : paramLiteralForm 2 1 1 1 1 - paramClosedForm 2 1 1 1 1 = 0 := by linarith
  linarith

end Papers.arxiv_2211_01058
