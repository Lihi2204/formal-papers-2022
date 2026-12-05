module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr O. Smirnov, Aleksandra A.
   Caplieva, "The vector form of Kundu-Eckhaus equation and its simplest solutions",
   arXiv:2211.12895 (v1), https://arxiv.org/abs/2211.12895, DOI:
   https://doi.org/10.13108/2023-15-3-148. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12895.TwoGapSpectralCurve
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Two-Soliton Potential and Two-Gap One-Phase Traveling-Wave Solutions

Constructs the hyperbolic two-soliton Schrödinger potential, proves global denominator positivity,
derives the stationary ODEs, integration constants, and degenerate genus-two spectral curve
factorization, resolves the printed exponent and sign discrepancies at the spectral branch points,
and establishes the explicit two-gap one-phase vector Kundu–Eckhaus and Manakov solutions for
`arXiv:2211.12895v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.12895».twoGapDenom`, `Papers.«arxiv-2211.12895».two_mul_twoGapDenom`,
  `Papers.«arxiv-2211.12895».le_twoGapDenom`, `Papers.«arxiv-2211.12895».twoGapDenom_pos`,
  `Papers.«arxiv-2211.12895».contDiff_twoGapDenom`: hyperbolic denominator $D(T)$, product-to-sum
  identity, uniform lower bound $b \le D(T)$, strict positivity, and $C^\infty$ smoothness.
* `Papers.«arxiv-2211.12895».twoGapFp1`, `Papers.«arxiv-2211.12895».twoGapFp2`,
  `Papers.«arxiv-2211.12895».twoSolitonUShift`, `Papers.«arxiv-2211.12895».twoSolitonU`,
  `Papers.«arxiv-2211.12895».neg_sq_add_sq_twoGapFp`: real two-gap envelope amplitudes
  $\mathfrak{p}_1, \mathfrak{p}_2$ and two-soliton potential $u(T) = -(\mathfrak{p}_1^2 +
  \mathfrak{p}_2^2)$.
* `Papers.«arxiv-2211.12895».twoGapFp_second_deriv`,
  `Papers.«arxiv-2211.12895».twoSoliton_stationary_whpq`,
  `Papers.«arxiv-2211.12895».isTwoGapODE_twoSolitonUShift`,
  `Papers.«arxiv-2211.12895».isTwoGapODE_twoSolitonU`,
  `Papers.«arxiv-2211.12895».twoSoliton_spectral_curve`: stationary Schrödinger ODEs for
  $\mathfrak{p}_1, \mathfrak{p}_2$, `IsReducedLinearODE`, `IsTwoGapODE` with $A = -2(a^2 + b^2)$,
  $C_1 = -((a^2 - b^2)^2 - B^2)/(2B)$, $C_2 = 0$, and spectral curve factorization
  $\nu^2(E) = E(E - a^2)^2(E - b^2)^2$ ($C_3 = a^4 b^4, C_4 = 0$).
* `Papers.«arxiv-2211.12895».twoSoliton_nu_sq_at_spectral_points`,
  `Papers.«arxiv-2211.12895».twoSoliton_nu_sq_nonpos_iff`,
  `Papers.«arxiv-2211.12895».twoSoliton_nu_sq_printed_missing_sq_counterexample`,
  `Papers.«arxiv-2211.12895».twoSoliton_spectral_points_sign`,
  `Papers.«arxiv-2211.12895».twoSoliton_printed_B_sign_counterexample`,
  `Papers.«arxiv-2211.12895».twoSoliton_printed_c3_cube_counterexample`: repaired $\nu^2(E_{1,2})$
  identities, characterization $B = \pm(b^2 - a^2)$, sign reconciliation $B = c_3 - c_2 =
  a^2 - b^2$, and genuine two-soliton counterexamples.
* `Papers.«arxiv-2211.12895».twoGapSolPhase1`, `Papers.«arxiv-2211.12895».twoGapSolPhase2`,
  `Papers.«arxiv-2211.12895».twoGapSolP`, `Papers.«arxiv-2211.12895».twoGapSolQ`,
  `Papers.«arxiv-2211.12895».isKunduEckhausSolution_twoGapSol`,
  `Papers.«arxiv-2211.12895».isDiagonalReduction_twoGapSol`,
  `Papers.«arxiv-2211.12895».isManakovSolution_twoGapSol`,
  `Papers.«arxiv-2211.12895».twoGapSolP_components_linearIndependent`: explicit two-gap one-phase
  solution, PDE and involution verification, and component linear independence.

## Source correspondence

* `manres.tex` (`arXiv:2211.12895v1`), Section 3.3
  (`\label{u.twosol}`–`\label{figsol.3}`, lines 846–923):
  * `\eqref{u.twosol}` and stationary constants: `twoGapDenom`, `twoSolitonU`, `twoSolitonUShift`,
    `isTwoGapODE_twoSolitonU`, `isTwoGapODE_twoSolitonUShift`.
  * Degenerate spectral curve and branch-point evaluation: `twoSoliton_spectral_curve`,
    `twoSoliton_nu_sq_at_spectral_points`, `twoSoliton_nu_sq_nonpos_iff`,
    `twoSoliton_spectral_points_sign`, `twoSoliton_stationary_whpq`.
  * `\eqref{sol.g2}` and Figure 3 envelopes: `twoGapFp1`, `twoGapFp2`, `twoGapSolPhase1`,
    `twoGapSolPhase2`, `twoGapSolP`, `twoGapSolQ`, `isKunduEckhausSolution_twoGapSol`,
    `isDiagonalReduction_twoGapSol`, `isManakovSolution_twoGapSol`,
    `twoGapSolP_components_linearIndependent`.

## Formalization notes

* In `manres.tex` (`arXiv:2211.12895v1`), lines 867–868 omit the outer square on
  $((a^2 - b^2)^2 - B^2)^2$ when evaluating $\nu^2(E_{1,2}) = E_{1,2}(E_{1,2} - a^2)^2
  (E_{1,2} - b^2)^2$; the exact squared identity and equivalence $\nu^2(E_1) \le 0 \land
  \nu^2(E_2) \le 0 \iff B = \pm(b^2 - a^2)$ are proved in `twoSoliton_nu_sq_at_spectral_points`
  and `twoSoliton_nu_sq_nonpos_iff`, with a counterexample in
  `twoSoliton_nu_sq_printed_missing_sq_counterexample`.
* Line 873 writes $B = b^2 - a^2$ alongside $E_1 = b^2, E_2 = a^2$ and line 876's formulas for
  $(c_2, c_3)$; under $B = c_3 - c_2$ and $E_1 = -(A + 2B)/4$, line 876 gives $B = a^2 - b^2 =
  -(b^2 - a^2)$ and $(E_1, E_2) = (b^2, a^2)$, whereas $B = b^2 - a^2$ gives $(E_1, E_2) =
  (a^2, b^2)$ (`twoSoliton_spectral_points_sign`, `twoSoliton_printed_B_sign_counterexample`).
* `twoSoliton_printed_c3_cube_counterexample` instantiates the `\eqref{u.t4}` $4c_3^3$ vs $4c_3^2$
  discrepancy on the genuine non-constant two-soliton `twoSolitonU 1 2` ($v \ne \mathrm{const}$,
  $c_3 \ne c_2$).
-/

public section

namespace Papers.arxiv_2211_12895

open Complex Matrix
open scoped ContDiff ComplexConjugate

/-! ### Private calculus helpers -/

private theorem contDiff_succ_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {n : ℕ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (deriv f) :=
  (contDiff_succ_iff_deriv.mp hf).2.2

private theorem ofReal_deriv_eq {u : ℝ → ℝ} (hu : Differentiable ℝ u) (t : ℝ) :
    deriv (fun τ ↦ (u τ : ℂ)) t = ↑(deriv u t) := by
  have hd : HasDerivAt (fun τ ↦ (u τ : ℂ)) ↑(deriv u t) t := by
    simpa [Function.comp_def] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hu t).hasDerivAt
  exact hd.deriv

private theorem ofReal_second_deriv_eq {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (t : ℝ) :
    deriv (deriv (fun τ ↦ (u τ : ℂ))) t = ↑(deriv (deriv u) t) := by
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hdu1 : Differentiable ℝ (deriv u) :=
    (contDiff_succ_deriv hu).differentiable (by norm_num)
  have hd1 : deriv (fun τ ↦ (u τ : ℂ)) = fun τ ↦ ↑(deriv u τ) :=
    funext fun τ ↦ ofReal_deriv_eq hu1 τ
  rw [hd1]
  exact ofReal_deriv_eq hdu1 t

private theorem hasDerivAt_cosh_lin (m c k T : ℝ) :
    HasDerivAt (fun τ ↦ k * Real.cosh (m * τ + c)) (k * m * Real.sinh (m * T + c)) T := by
  have hl : HasDerivAt (fun τ ↦ m * τ + c) m T := by
    simpa using ((hasDerivAt_id T).const_mul m).add_const c
  have hc := (Real.hasDerivAt_cosh (m * T + c)).comp T hl
  dsimp only [Function.comp_def] at hc
  exact (hc.const_mul k).congr_deriv (by ring)

private theorem hasDerivAt_sinh_lin (m c k T : ℝ) :
    HasDerivAt (fun τ ↦ k * Real.sinh (m * τ + c)) (k * m * Real.cosh (m * T + c)) T := by
  have hl : HasDerivAt (fun τ ↦ m * τ + c) m T := by
    simpa using ((hasDerivAt_id T).const_mul m).add_const c
  have hs := (Real.hasDerivAt_sinh (m * T + c)).comp T hl
  dsimp only [Function.comp_def] at hs
  exact (hs.const_mul k).congr_deriv (by ring)

private theorem quot_derivs {N D : ℝ → ℝ}
    (hN : ContDiff ℝ 2 N) (hD : ContDiff ℝ 2 D) (hD_ne : ∀ T, D T ≠ 0) :
    (∀ T, deriv (fun τ ↦ N τ / D τ) T =
      (deriv N T * D T - N T * deriv D T) / D T ^ 2) ∧
    (∀ T, deriv (deriv (fun τ ↦ N τ / D τ)) T =
      (deriv (deriv N) T * D T ^ 2 - 2 * deriv N T * D T * deriv D T -
        N T * D T * deriv (deriv D) T + 2 * N T * deriv D T ^ 2) / D T ^ 3) := by
  have hN1 : Differentiable ℝ N := hN.differentiable (by norm_num)
  have hD1 : Differentiable ℝ D := hD.differentiable (by norm_num)
  have hdN1 : Differentiable ℝ (deriv N) :=
    (contDiff_succ_deriv hN).differentiable (by norm_num)
  have hdD1 : Differentiable ℝ (deriv D) :=
    (contDiff_succ_deriv hD).differentiable (by norm_num)
  have hd1_eq : deriv (fun τ ↦ N τ / D τ) =
      fun T ↦ (deriv N T * D T - N T * deriv D T) / D T ^ 2 :=
    funext fun T ↦ ((hN1 T).hasDerivAt.div (hD1 T).hasDerivAt (hD_ne T)).deriv
  refine ⟨fun T ↦ congrFun hd1_eq T, fun T ↦ ?_⟩
  rw [hd1_eq]
  have hnum : HasDerivAt (fun τ ↦ deriv N τ * D τ - N τ * deriv D τ)
      ((deriv (deriv N) T * D T + deriv N T * deriv D T) -
        (deriv N T * deriv D T + N T * deriv (deriv D) T)) T :=
    ((hdN1 T).hasDerivAt.mul (hD1 T).hasDerivAt).sub
      ((hN1 T).hasDerivAt.mul (hdD1 T).hasDerivAt)
  have hden : HasDerivAt (fun τ ↦ D τ ^ 2) (2 * D T * deriv D T) T :=
    ((hD1 T).hasDerivAt.pow 2).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun τ ↦ (deriv N τ * D τ - N τ * deriv D τ) / D τ ^ 2)
      ((((deriv (deriv N) T * D T + deriv N T * deriv D T) -
          (deriv N T * deriv D T + N T * deriv (deriv D) T)) * D T ^ 2 -
        (deriv N T * D T - N T * deriv D T) * (2 * D T * deriv D T)) / (D T ^ 2) ^ 2) T :=
    hnum.div hden (pow_ne_zero 2 (hD_ne T))
  rw [hd2.deriv]
  have hDT : D T ≠ 0 := hD_ne T
  field_simp
  ring

/-! ### Hyperbolic denominator positivity and two-soliton potential -/

/-- Hyperbolic denominator
`b cosh(b T + t_b) cosh(a T + t_a) - a sinh(b T + t_b) sinh(a T + t_a)` of the two-soliton
potential and two-gap traveling-wave envelopes. -/
noncomputable def twoGapDenom (a b t_a t_b T : ℝ) : ℝ :=
  b * Real.cosh (b * T + t_b) * Real.cosh (a * T + t_a) -
    a * Real.sinh (b * T + t_b) * Real.sinh (a * T + t_a)

theorem twoGapDenom_def (a b t_a t_b : ℝ) :
    twoGapDenom a b t_a t_b = fun T ↦
      b * Real.cosh (b * T + t_b) * Real.cosh (a * T + t_a) -
        a * Real.sinh (b * T + t_b) * Real.sinh (a * T + t_a) := by rfl

@[simp, grind =]
theorem twoGapDenom_apply (a b t_a t_b T : ℝ) :
    twoGapDenom a b t_a t_b T =
      b * Real.cosh (b * T + t_b) * Real.cosh (a * T + t_a) -
        a * Real.sinh (b * T + t_b) * Real.sinh (a * T + t_a) := by rfl

/-- Product-to-sum decomposition
`2 D(T) = (b - a) cosh((b + a) T + (t_b + t_a)) + (b + a) cosh((b - a) T + (t_b - t_a))`. -/
theorem two_mul_twoGapDenom (a b t_a t_b T : ℝ) :
    2 * twoGapDenom a b t_a t_b T =
      (b - a) * Real.cosh ((b + a) * T + (t_b + t_a)) +
        (b + a) * Real.cosh ((b - a) * T + (t_b - t_a)) := by
  rw [twoGapDenom_apply]
  have hc1 := Real.cosh_add (b * T + t_b) (a * T + t_a)
  have hc2 := Real.cosh_sub (b * T + t_b) (a * T + t_a)
  have hadd : (b + a) * T + (t_b + t_a) = (b * T + t_b) + (a * T + t_a) := by ring
  have hsub : (b - a) * T + (t_b - t_a) = (b * T + t_b) - (a * T + t_a) := by ring
  rw [hadd, hsub, hc1, hc2]
  ring

/-- For `0 < a` and `a < b`, the denominator satisfies the uniform positive lower bound
`b ≤ twoGapDenom a b t_a t_b T` for all `T, t_a, t_b : ℝ`. -/
theorem le_twoGapDenom {a b : ℝ} (ha : 0 < a) (hab : a < b) (t_a t_b T : ℝ) :
    b ≤ twoGapDenom a b t_a t_b T := by
  have h1 : 1 ≤ Real.cosh ((b + a) * T + (t_b + t_a)) := Real.one_le_cosh _
  have h2 : 1 ≤ Real.cosh ((b - a) * T + (t_b - t_a)) := Real.one_le_cosh _
  have hsum := two_mul_twoGapDenom a b t_a t_b T
  nlinarith

/-- Strict positivity `0 < twoGapDenom a b t_a t_b T` everywhere on `ℝ` when `0 < a` and `a < b`. -/
theorem twoGapDenom_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) (t_a t_b T : ℝ) :
    0 < twoGapDenom a b t_a t_b T :=
  lt_of_lt_of_le (lt_trans ha hab) (le_twoGapDenom ha hab t_a t_b T)

/-- Non-vanishing `twoGapDenom a b t_a t_b T ≠ 0` everywhere on `ℝ` when `0 < a` and `a < b`. -/
theorem twoGapDenom_ne_zero {a b : ℝ} (ha : 0 < a) (hab : a < b) (t_a t_b T : ℝ) :
    twoGapDenom a b t_a t_b T ≠ 0 :=
  (twoGapDenom_pos ha hab t_a t_b T).ne'

/-- Global $C^\infty$ smoothness of `twoGapDenom a b t_a t_b` on `ℝ`. -/
theorem contDiff_twoGapDenom (a b t_a t_b : ℝ) :
    ContDiff ℝ ∞ (twoGapDenom a b t_a t_b) := by
  rw [twoGapDenom_def]
  have hlin_b : ContDiff ℝ ∞ (fun T : ℝ ↦ b * T + t_b) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  have hlin_a : ContDiff ℝ ∞ (fun T : ℝ ↦ a * T + t_a) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  exact ((contDiff_const.mul (Real.contDiff_cosh.comp hlin_b)).mul
    (Real.contDiff_cosh.comp hlin_a)).sub
    ((contDiff_const.mul (Real.contDiff_sinh.comp hlin_b)).mul
      (Real.contDiff_sinh.comp hlin_a))

/-- First real two-gap envelope amplitude
`b √(b² - a²) cosh(a T + t_a) / twoGapDenom a b t_a t_b T`. -/
noncomputable def twoGapFp1 (a b t_a t_b T : ℝ) : ℝ :=
  b * Real.sqrt (b ^ 2 - a ^ 2) * Real.cosh (a * T + t_a) / twoGapDenom a b t_a t_b T

/-- Second real two-gap envelope amplitude
`a √(b² - a²) sinh(b T + t_b) / twoGapDenom a b t_a t_b T`. -/
noncomputable def twoGapFp2 (a b t_a t_b T : ℝ) : ℝ :=
  a * Real.sqrt (b ^ 2 - a ^ 2) * Real.sinh (b * T + t_b) / twoGapDenom a b t_a t_b T

theorem twoGapFp1_def (a b t_a t_b : ℝ) :
    twoGapFp1 a b t_a t_b = fun T ↦
      b * Real.sqrt (b ^ 2 - a ^ 2) * Real.cosh (a * T + t_a) /
        twoGapDenom a b t_a t_b T := by rfl

@[simp, grind =]
theorem twoGapFp1_apply (a b t_a t_b T : ℝ) :
    twoGapFp1 a b t_a t_b T =
      b * Real.sqrt (b ^ 2 - a ^ 2) * Real.cosh (a * T + t_a) /
        twoGapDenom a b t_a t_b T := by rfl

theorem twoGapFp2_def (a b t_a t_b : ℝ) :
    twoGapFp2 a b t_a t_b = fun T ↦
      a * Real.sqrt (b ^ 2 - a ^ 2) * Real.sinh (b * T + t_b) /
        twoGapDenom a b t_a t_b T := by rfl

@[simp, grind =]
theorem twoGapFp2_apply (a b t_a t_b T : ℝ) :
    twoGapFp2 a b t_a t_b T =
      a * Real.sqrt (b ^ 2 - a ^ 2) * Real.sinh (b * T + t_b) /
        twoGapDenom a b t_a t_b T := by rfl

/-- Phase-shifted two-soliton Schrödinger potential
`(a² - b²) (b² - a² + a² cosh(2(b T + t_b)) + b² cosh(2(a T + t_a))) / (2 D(T)²)`. -/
noncomputable def twoSolitonUShift (a b t_a t_b T : ℝ) : ℝ :=
  (a ^ 2 - b ^ 2) *
    (b ^ 2 - a ^ 2 + a ^ 2 * Real.cosh (2 * (b * T + t_b)) +
      b ^ 2 * Real.cosh (2 * (a * T + t_a))) /
    (2 * twoGapDenom a b t_a t_b T ^ 2)

/-- Centered two-soliton Schrödinger potential
`(a² - b²) (b² - a² + a² cosh(2 b T) + b² cosh(2 a T)) / (2 D₀(T)²)`. -/
noncomputable def twoSolitonU (a b T : ℝ) : ℝ :=
  (a ^ 2 - b ^ 2) *
    (b ^ 2 - a ^ 2 + a ^ 2 * Real.cosh (2 * b * T) + b ^ 2 * Real.cosh (2 * a * T)) /
    (2 * twoGapDenom a b 0 0 T ^ 2)

theorem twoSolitonUShift_def (a b t_a t_b : ℝ) :
    twoSolitonUShift a b t_a t_b = fun T ↦
      (a ^ 2 - b ^ 2) *
        (b ^ 2 - a ^ 2 + a ^ 2 * Real.cosh (2 * (b * T + t_b)) +
          b ^ 2 * Real.cosh (2 * (a * T + t_a))) /
        (2 * twoGapDenom a b t_a t_b T ^ 2) := by rfl

@[simp, grind =]
theorem twoSolitonUShift_apply (a b t_a t_b T : ℝ) :
    twoSolitonUShift a b t_a t_b T =
      (a ^ 2 - b ^ 2) *
        (b ^ 2 - a ^ 2 + a ^ 2 * Real.cosh (2 * (b * T + t_b)) +
          b ^ 2 * Real.cosh (2 * (a * T + t_a))) /
        (2 * twoGapDenom a b t_a t_b T ^ 2) := by rfl

theorem twoSolitonU_def (a b : ℝ) :
    twoSolitonU a b = fun T ↦
      (a ^ 2 - b ^ 2) *
        (b ^ 2 - a ^ 2 + a ^ 2 * Real.cosh (2 * b * T) + b ^ 2 * Real.cosh (2 * a * T)) /
        (2 * twoGapDenom a b 0 0 T ^ 2) := by rfl

@[simp, grind =]
theorem twoSolitonU_apply (a b T : ℝ) :
    twoSolitonU a b T =
      (a ^ 2 - b ^ 2) *
        (b ^ 2 - a ^ 2 + a ^ 2 * Real.cosh (2 * b * T) + b ^ 2 * Real.cosh (2 * a * T)) /
        (2 * twoGapDenom a b 0 0 T ^ 2) := by rfl

/-- Specialization `twoSolitonU a b T = twoSolitonUShift a b 0 0 T` at zero phase shift. -/
theorem twoSolitonU_eq_shift_zero (a b T : ℝ) :
    twoSolitonU a b T = twoSolitonUShift a b 0 0 T := by
  rw [twoSolitonU_apply, twoSolitonUShift_apply]
  have hb : 2 * (b * T + 0) = 2 * b * T := by ring
  have ha : 2 * (a * T + 0) = 2 * a * T := by ring
  rw [hb, ha]

/-- Exact algebraic identity `-(twoGapFp1² + twoGapFp2²) = twoSolitonUShift` (and `twoSolitonU` at
`t_a = t_b = 0`) when `0 < a` and `a < b`. -/
theorem neg_sq_add_sq_twoGapFp {a b : ℝ} (ha : 0 < a) (hab : a < b) (t_a t_b T : ℝ) :
    -(twoGapFp1 a b t_a t_b T ^ 2 + twoGapFp2 a b t_a t_b T ^ 2) =
      twoSolitonUShift a b t_a t_b T ∧
    -(twoGapFp1 a b 0 0 T ^ 2 + twoGapFp2 a b 0 0 T ^ 2) = twoSolitonU a b T := by
  have hmain : ∀ s_a s_b : ℝ,
      -(twoGapFp1 a b s_a s_b T ^ 2 + twoGapFp2 a b s_a s_b T ^ 2) =
        twoSolitonUShift a b s_a s_b T := fun s_a s_b ↦ by
    rw [twoGapFp1_apply, twoGapFp2_apply, twoSolitonUShift_apply]
    have hD : twoGapDenom a b s_a s_b T ≠ 0 := twoGapDenom_ne_zero ha hab s_a s_b T
    have hsq : Real.sqrt (b ^ 2 - a ^ 2) ^ 2 = b ^ 2 - a ^ 2 :=
      Real.sq_sqrt (by nlinarith)
    let x := b * T + s_b
    let y := a * T + s_a
    have hx2 : 2 * (b * T + s_b) = x + x := by dsimp only [x]; ring
    have hy2 : 2 * (a * T + s_a) = y + y := by dsimp only [y]; ring
    have h2x := Real.cosh_add x x
    have h2y := Real.cosh_add y y
    rw [hx2, hy2, h2x, h2y]
    have hcx : Real.cosh (b * T + s_b) ^ 2 = 1 + Real.sinh (b * T + s_b) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (b * T + s_b)]
    have hcy : Real.cosh (a * T + s_a) ^ 2 = 1 + Real.sinh (a * T + s_a) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (a * T + s_a)]
    dsimp only [x, y]
    field_simp
    ring_nf
    rw [hsq, hcx, hcy]
    ring
  exact ⟨hmain t_a t_b, by rw [hmain 0 0, twoSolitonU_eq_shift_zero]⟩

/-- Global $C^\infty$ smoothness of `twoGapFp1`, `twoGapFp2`, `twoSolitonUShift`, and `twoSolitonU`
when `0 < a` and `a < b`. -/
theorem contDiff_twoGapFp_and_twoSolitonU {a b : ℝ} (ha : 0 < a) (hab : a < b) (t_a t_b : ℝ) :
    ContDiff ℝ ∞ (twoGapFp1 a b t_a t_b) ∧
    ContDiff ℝ ∞ (twoGapFp2 a b t_a t_b) ∧
    ContDiff ℝ ∞ (twoSolitonUShift a b t_a t_b) ∧
    ContDiff ℝ ∞ (twoSolitonU a b) := by
  have hlin_b : ContDiff ℝ ∞ (fun T : ℝ ↦ b * T + t_b) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  have hlin_a : ContDiff ℝ ∞ (fun T : ℝ ↦ a * T + t_a) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  have hfp1 : ContDiff ℝ ∞ (twoGapFp1 a b t_a t_b) := by
    rw [twoGapFp1_def]
    exact (contDiff_const.mul (Real.contDiff_cosh.comp hlin_a)).div
      (contDiff_twoGapDenom a b t_a t_b) (twoGapDenom_ne_zero ha hab t_a t_b)
  have hfp2 : ContDiff ℝ ∞ (twoGapFp2 a b t_a t_b) := by
    rw [twoGapFp2_def]
    exact (contDiff_const.mul (Real.contDiff_sinh.comp hlin_b)).div
      (contDiff_twoGapDenom a b t_a t_b) (twoGapDenom_ne_zero ha hab t_a t_b)
  have hushift : ∀ s_a s_b : ℝ, ContDiff ℝ ∞ (twoSolitonUShift a b s_a s_b) := fun s_a s_b ↦ by
    have hlb : ContDiff ℝ ∞ (fun T : ℝ ↦ 2 * (b * T + s_b)) :=
      contDiff_const.mul ((contDiff_const.mul contDiff_id).add contDiff_const)
    have hla : ContDiff ℝ ∞ (fun T : ℝ ↦ 2 * (a * T + s_a)) :=
      contDiff_const.mul ((contDiff_const.mul contDiff_id).add contDiff_const)
    rw [twoSolitonUShift_def]
    exact (contDiff_const.mul
      ((contDiff_const.add (contDiff_const.mul (Real.contDiff_cosh.comp hlb))).add
        (contDiff_const.mul (Real.contDiff_cosh.comp hla)))).div
      (contDiff_const.mul ((contDiff_twoGapDenom a b s_a s_b).pow 2))
      (fun T ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (twoGapDenom_ne_zero ha hab s_a s_b T)))
  have hu0 : twoSolitonU a b = twoSolitonUShift a b 0 0 :=
    funext (twoSolitonU_eq_shift_zero a b)
  exact ⟨hfp1, hfp2, hushift t_a t_b, hu0 ▸ hushift 0 0⟩

/-! ### Stationary Schrödinger ODEs, two-gap fourth-order ODE, and spectral curve -/

private theorem twoGapDenom_derivs (a b t_a t_b : ℝ) :
    (∀ T, deriv (twoGapDenom a b t_a t_b) T =
      (b ^ 2 - a ^ 2) * Real.sinh (b * T + t_b) * Real.cosh (a * T + t_a)) ∧
    (∀ T, deriv (deriv (twoGapDenom a b t_a t_b)) T =
      (b ^ 2 - a ^ 2) *
        (b * Real.cosh (b * T + t_b) * Real.cosh (a * T + t_a) +
          a * Real.sinh (b * T + t_b) * Real.sinh (a * T + t_a))) := by
  have hca : ∀ T, HasDerivAt (fun τ ↦ Real.cosh (a * τ + t_a))
      (a * Real.sinh (a * T + t_a)) T := fun T ↦ by
    simpa [one_mul] using hasDerivAt_cosh_lin a t_a 1 T
  have hsa : ∀ T, HasDerivAt (fun τ ↦ Real.sinh (a * τ + t_a))
      (a * Real.cosh (a * T + t_a)) T := fun T ↦ by
    simpa [one_mul] using hasDerivAt_sinh_lin a t_a 1 T
  have hd1 : ∀ T, HasDerivAt (twoGapDenom a b t_a t_b)
      ((b ^ 2 - a ^ 2) * Real.sinh (b * T + t_b) * Real.cosh (a * T + t_a)) T := fun T ↦ by
    rw [twoGapDenom_def]
    exact (((hasDerivAt_cosh_lin b t_b b T).mul (hca T)).sub
      ((hasDerivAt_sinh_lin b t_b a T).mul (hsa T))).congr_deriv (by ring)
  have hd1_eq : deriv (twoGapDenom a b t_a t_b) =
      fun T ↦ (b ^ 2 - a ^ 2) * Real.sinh (b * T + t_b) * Real.cosh (a * T + t_a) :=
    funext fun T ↦ (hd1 T).deriv
  refine ⟨fun T ↦ congrFun hd1_eq T, fun T ↦ ?_⟩
  rw [hd1_eq]
  exact (((hasDerivAt_sinh_lin b t_b (b ^ 2 - a ^ 2) T).mul (hca T)).congr_deriv (by ring)).deriv

/-- Second-order ODEs `fp₁'' = (-2 (fp₁² + fp₂²) + b²) fp₁` and
`fp₂'' = (-2 (fp₁² + fp₂²) + a²) fp₂` satisfied by `twoGapFp1` and `twoGapFp2` for `0 < a < b`. -/
theorem twoGapFp_second_deriv {a b : ℝ} (ha : 0 < a) (hab : a < b) (t_a t_b T : ℝ) :
    deriv (deriv (twoGapFp1 a b t_a t_b)) T =
      (-2 * (twoGapFp1 a b t_a t_b T ^ 2 + twoGapFp2 a b t_a t_b T ^ 2) + b ^ 2) *
        twoGapFp1 a b t_a t_b T ∧
    deriv (deriv (twoGapFp2 a b t_a t_b)) T =
      (-2 * (twoGapFp1 a b t_a t_b T ^ 2 + twoGapFp2 a b t_a t_b T ^ 2) + a ^ 2) *
        twoGapFp2 a b t_a t_b T := by
  let k := Real.sqrt (b ^ 2 - a ^ 2)
  have hk2 : k ^ 2 = b ^ 2 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  let N₁ : ℝ → ℝ := fun τ ↦ b * k * Real.cosh (a * τ + t_a)
  let N₂ : ℝ → ℝ := fun τ ↦ a * k * Real.sinh (b * τ + t_b)
  let D := twoGapDenom a b t_a t_b
  have hD_cd : ContDiff ℝ 2 D := (contDiff_twoGapDenom a b t_a t_b).of_le (by simp)
  have hD_ne : ∀ τ, D τ ≠ 0 := twoGapDenom_ne_zero ha hab t_a t_b
  have hN₁_cd : ContDiff ℝ 2 N₁ :=
    contDiff_const.mul (Real.contDiff_cosh.comp
      ((contDiff_const.mul contDiff_id).add contDiff_const))
  have hN₂_cd : ContDiff ℝ 2 N₂ :=
    contDiff_const.mul (Real.contDiff_sinh.comp
      ((contDiff_const.mul contDiff_id).add contDiff_const))
  have hN₁_d1_eq : deriv N₁ = fun τ ↦ a * b * k * Real.sinh (a * τ + t_a) :=
    funext fun τ ↦ ((hasDerivAt_cosh_lin a t_a (b * k) τ).congr_deriv (by ring)).deriv
  have hN₁_d2 : deriv (deriv N₁) T = a ^ 2 * b * k * Real.cosh (a * T + t_a) := by
    rw [hN₁_d1_eq]
    exact ((hasDerivAt_sinh_lin a t_a (a * b * k) T).congr_deriv (by ring)).deriv
  have hN₂_d1_eq : deriv N₂ = fun τ ↦ a * b * k * Real.cosh (b * τ + t_b) :=
    funext fun τ ↦ ((hasDerivAt_sinh_lin b t_b (a * k) τ).congr_deriv (by ring)).deriv
  have hN₂_d2 : deriv (deriv N₂) T = a * b ^ 2 * k * Real.sinh (b * T + t_b) := by
    rw [hN₂_d1_eq]
    exact ((hasDerivAt_cosh_lin b t_b (a * b * k) T).congr_deriv (by ring)).deriv
  obtain ⟨hD1, hD2⟩ := twoGapDenom_derivs a b t_a t_b
  have hq1 := (quot_derivs hN₁_cd hD_cd hD_ne).2 T
  have hq2 := (quot_derivs hN₂_cd hD_cd hD_ne).2 T
  change deriv (deriv (fun τ ↦ N₁ τ / D τ)) T = _ ∧ deriv (deriv (fun τ ↦ N₂ τ / D τ)) T = _
  rw [hq1, hq2, hN₁_d2, hN₂_d2, congrFun hN₁_d1_eq T, congrFun hN₂_d1_eq T,
    twoGapFp1_apply, twoGapFp2_apply]
  change _ / D T ^ 3 = (-2 * ((N₁ T / D T) ^ 2 + (N₂ T / D T) ^ 2) + b ^ 2) * (N₁ T / D T) ∧
    _ / D T ^ 3 = (-2 * ((N₁ T / D T) ^ 2 + (N₂ T / D T) ^ 2) + a ^ 2) * (N₂ T / D T)
  have hDT : D T ≠ 0 := hD_ne T
  have hk3 : k ^ 3 = k * (b ^ 2 - a ^ 2) := by rw [pow_succ', hk2]
  have hDT_val : D T = b * Real.cosh (b * T + t_b) * Real.cosh (a * T + t_a) -
      a * Real.sinh (b * T + t_b) * Real.sinh (a * T + t_a) := rfl
  constructor <;>
  · field_simp
    rw [hD1 T, hD2 T, hDT_val]
    dsimp only [N₁, N₂]
    generalize hcb_eq : Real.cosh (b * T + t_b) = cb
    generalize hsb_eq : Real.sinh (b * T + t_b) = sb
    generalize hca_eq : Real.cosh (a * T + t_a) = ca
    generalize hsa_eq : Real.sinh (a * T + t_a) = sa
    have hcb_id : cb ^ 2 = 1 + sb ^ 2 := by
      have h := Real.cosh_sq_sub_sinh_sq (b * T + t_b); rw [hcb_eq, hsb_eq] at h; linarith
    have hsa_id : sa ^ 2 = ca ^ 2 - 1 := by
      have h := Real.cosh_sq_sub_sinh_sq (a * T + t_a); rw [hca_eq, hsa_eq] at h; linarith
    ring_nf
    rw [hk3, hcb_id, hsa_id]
    ring

/-- Stationary purely imaginary envelopes `hp₁ = hq₁ = i fp₁` and `hp₂ = hq₂ = i fp₂` satisfy
`hq₁ = -hp₁*`, `hq₂ = -hp₂*`, and `IsReducedLinearODE c₁ c₂ c₃` with
`c₂ = (c₁² + 8 b² - 4 a²) / 12` and `c₃ = (c₁² + 8 a² - 4 b²) / 12`. -/
theorem twoSoliton_stationary_whpq {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (c₁ : ℂ) (t_a t_b : ℝ) :
    let c₂ : ℂ := (c₁ ^ 2 + 8 * (b : ℂ) ^ 2 - 4 * (a : ℂ) ^ 2) / 12
    let c₃ : ℂ := (c₁ ^ 2 + 8 * (a : ℂ) ^ 2 - 4 * (b : ℂ) ^ 2) / 12
    let hp₁ : ℝ → ℂ := fun T ↦ Complex.I * (twoGapFp1 a b t_a t_b T : ℂ)
    let hp₂ : ℝ → ℂ := fun T ↦ Complex.I * (twoGapFp2 a b t_a t_b T : ℂ)
    let hq₁ : ℝ → ℂ := fun T ↦ Complex.I * (twoGapFp1 a b t_a t_b T : ℂ)
    let hq₂ : ℝ → ℂ := fun T ↦ Complex.I * (twoGapFp2 a b t_a t_b T : ℂ)
    (∀ T, hq₁ T = -star (hp₁ T)) ∧
    (∀ T, hq₂ T = -star (hp₂ T)) ∧
    IsReducedLinearODE c₁ c₂ c₃ hp₁ hp₂ hq₁ hq₂ := by
  intro c₂ c₃ hp₁ hp₂ hq₁ hq₂
  obtain ⟨hfp1_inf, hfp2_inf, _, _⟩ := contDiff_twoGapFp_and_twoSolitonU ha hab t_a t_b
  have hfp1_cd : ContDiff ℝ 2 (twoGapFp1 a b t_a t_b) := hfp1_inf.of_le (by simp)
  have hfp2_cd : ContDiff ℝ 2 (twoGapFp2 a b t_a t_b) := hfp2_inf.of_le (by simp)
  have hp1_cd : ContDiff ℝ 2 hp₁ :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hfp1_cd)
  have hp2_cd : ContDiff ℝ 2 hp₂ :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hfp2_cd)
  have hstar1 : ∀ T, hq₁ T = -star (hp₁ T) := fun T ↦ by
    dsimp only [hp₁, hq₁]
    simp only [star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hstar2 : ∀ T, hq₂ T = -star (hp₂ T) := fun T ↦ by
    dsimp only [hp₂, hq₂]
    simp only [star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  refine ⟨hstar1, hstar2, ?_⟩
  rw [isReducedLinearODE_def]
  refine ⟨hp1_cd, hp2_cd, hp1_cd, hp2_cd, fun T ↦ ?_⟩
  have hdd1 : deriv (deriv hp₁) T = Complex.I * ↑(deriv (deriv (twoGapFp1 a b t_a t_b)) T) := by
    let g₁ : ℝ → ℂ := fun τ ↦ (twoGapFp1 a b t_a t_b τ : ℂ)
    have hg1_cd : ContDiff ℝ 2 g₁ := Complex.ofRealCLM.contDiff.comp hfp1_cd
    have hd1 : deriv hp₁ = fun τ ↦ Complex.I * deriv g₁ τ :=
      funext fun τ ↦ ((hg1_cd.differentiable (by norm_num) τ).hasDerivAt.const_mul Complex.I).deriv
    rw [hd1, (((contDiff_succ_deriv hg1_cd).differentiable (by norm_num) T).hasDerivAt.const_mul
      Complex.I).deriv, ofReal_second_deriv_eq hfp1_cd T]
  have hdd2 : deriv (deriv hp₂) T = Complex.I * ↑(deriv (deriv (twoGapFp2 a b t_a t_b)) T) := by
    let g₂ : ℝ → ℂ := fun τ ↦ (twoGapFp2 a b t_a t_b τ : ℂ)
    have hg2_cd : ContDiff ℝ 2 g₂ := Complex.ofRealCLM.contDiff.comp hfp2_cd
    have hd1 : deriv hp₂ = fun τ ↦ Complex.I * deriv g₂ τ :=
      funext fun τ ↦ ((hg2_cd.differentiable (by norm_num) τ).hasDerivAt.const_mul Complex.I).deriv
    rw [hd1, (((contDiff_succ_deriv hg2_cd).differentiable (by norm_num) T).hasDerivAt.const_mul
      Complex.I).deriv, ofReal_second_deriv_eq hfp2_cd T]
  obtain ⟨hfp1_dd, hfp2_dd⟩ := twoGapFp_second_deriv ha hab t_a t_b T
  have hq1_eq : hq₁ = hp₁ := rfl
  have hq2_eq : hq₂ = hp₂ := rfl
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  dsimp only
  rw [hq1_eq, hq2_eq, hdd1, hdd2, hfp1_dd, hfp2_dd]
  dsimp only [hp₁, hp₂, c₂, c₃]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · ring_nf; rw [hI3]; ring

private theorem twoSoliton_base_constants {a b : ℝ} (ha : 0 < a) (hab : a < b) (t_a t_b : ℝ) :
    let uc : ℝ → ℂ := fun T ↦ (twoSolitonUShift a b t_a t_b T : ℂ)
    let A₀ : ℂ := -2 * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2)
    let B₀ : ℂ := (a : ℂ) ^ 2 - (b : ℂ) ^ 2
    let γ₁ : ℂ := -((a : ℂ) ^ 2 + (b : ℂ) ^ 2)
    let γ₂ : ℂ := (a : ℂ) ^ 2 * (b : ℂ) ^ 2
    IsTwoGapODE A₀ B₀ 0 0 uc ∧
    (∀ T, twoGapConstC3 γ₁ γ₂ 0 uc T = (a : ℂ) ^ 4 * (b : ℂ) ^ 4) ∧
    (∀ T, twoGapConstC4 γ₁ γ₂ 0 uc T = 0) := by
  intro uc A₀ B₀ γ₁ γ₂
  let c₂ : ℂ := (8 * (b : ℂ) ^ 2 - 4 * (a : ℂ) ^ 2) / 12
  let c₃ : ℂ := (8 * (a : ℂ) ^ 2 - 4 * (b : ℂ) ^ 2) / 12
  let f₁ := twoGapFp1 a b t_a t_b
  let f₂ := twoGapFp2 a b t_a t_b
  let hp₁ : ℝ → ℂ := fun T ↦ Complex.I * (f₁ T : ℂ)
  let hp₂ : ℝ → ℂ := fun T ↦ Complex.I * (f₂ T : ℂ)
  have hred : IsReducedLinearODE 0 c₂ c₃ hp₁ hp₂ hp₁ hp₂ := by
    have hc₂_eq : ((0 : ℂ) ^ 2 + 8 * (b : ℂ) ^ 2 - 4 * (a : ℂ) ^ 2) / 12 = c₂ := by
      dsimp only [c₂]; ring
    have hc₃_eq : ((0 : ℂ) ^ 2 + 8 * (a : ℂ) ^ 2 - 4 * (b : ℂ) ^ 2) / 12 = c₃ := by
      dsimp only [c₃]; ring
    have h0 := (twoSoliton_stationary_whpq ha hab 0 t_a t_b).2.2
    rwa [hc₂_eq, hc₃_eq] at h0
  have happ := isAppellSystem_of_isReducedLinearODE 0 c₂ c₃ hp₁ hp₂ hp₁ hp₂ hred
  have huv_raw := (isUVSystem_iff_isAppellSystem 0 c₂ c₃
    (fun T ↦ hp₁ T * hp₁ T) (fun T ↦ hp₂ T * hp₂ T)).mp happ
  let u_r : ℝ → ℝ := fun T ↦ -(f₁ T ^ 2 + f₂ T ^ 2)
  let v_r : ℝ → ℝ := fun T ↦ -f₁ T ^ 2 + f₂ T ^ 2
  let vc : ℝ → ℂ := fun T ↦ (v_r T : ℂ)
  have hur_eq : u_r = twoSolitonUShift a b t_a t_b :=
    funext fun T ↦ (neg_sq_add_sq_twoGapFp ha hab t_a t_b T).1
  have huc_eq : (fun T ↦ hp₁ T * hp₁ T + hp₂ T * hp₂ T) = uc := by
    ext T
    dsimp only [hp₁, hp₂, uc]
    rw [← (neg_sq_add_sq_twoGapFp ha hab t_a t_b T).1]
    push_cast
    ring_nf; rw [Complex.I_sq]; ring
  have hvc_eq : (fun T ↦ hp₁ T * hp₁ T - hp₂ T * hp₂ T) = vc := by
    ext T
    dsimp only [hp₁, hp₂, vc, v_r]
    push_cast
    ring_nf; rw [Complex.I_sq]; ring
  rw [huc_eq, hvc_eq] at huv_raw
  have hc_ne : c₃ ≠ c₂ := by
    have hdiff : c₃ - c₂ = ((a ^ 2 - b ^ 2 : ℝ) : ℂ) := by
      dsimp only [c₂, c₃]; push_cast; ring
    intro heq
    have hz : ((a ^ 2 - b ^ 2 : ℝ) : ℂ) = 0 := by rw [← hdiff, heq, sub_self]
    have hrz : a ^ 2 - b ^ 2 = 0 := Complex.ofReal_eq_zero.mp hz
    nlinarith
  obtain ⟨hv_rel, C₂, h2gap_raw⟩ := isTwoGapODE_of_isUVSystem 0 c₂ c₃ uc vc huv_raw hc_ne
  have hA_eq : (0 : ℂ) ^ 2 - 6 * (c₃ + c₂) = A₀ := by dsimp only [c₂, c₃, A₀]; ring
  have hB_eq : c₃ - c₂ = B₀ := by dsimp only [c₂, c₃, B₀]; ring
  let C₁ := vc 0 - (1 / (2 * (c₂ - c₃))) *
    (deriv (deriv uc) 0 - 6 * uc 0 ^ 2 + ((0 : ℂ) ^ 2 - 6 * c₂ - 6 * c₃) * uc 0)
  have h2gap' : IsTwoGapODE A₀ B₀ C₁ C₂ uc := by
    rwa [hA_eq, hB_eq] at h2gap_raw
  obtain ⟨hf1_inf, hf2_inf, huc_r_inf, _⟩ := contDiff_twoGapFp_and_twoSolitonU ha hab t_a t_b
  have hf1_cd : ContDiff ℝ 2 f₁ := hf1_inf.of_le (by simp)
  have hf2_cd : ContDiff ℝ 2 f₂ := hf2_inf.of_le (by simp)
  have hf1_d : Differentiable ℝ f₁ := hf1_cd.differentiable (by norm_num)
  have hf2_d : Differentiable ℝ f₂ := hf2_cd.differentiable (by norm_num)
  have hdf1_d : Differentiable ℝ (deriv f₁) :=
    (contDiff_succ_deriv hf1_cd).differentiable (by norm_num)
  have hdf2_d : Differentiable ℝ (deriv f₂) :=
    (contDiff_succ_deriv hf2_cd).differentiable (by norm_num)
  have hur_d1_eq : deriv u_r = fun T ↦ -2 * (f₁ T * deriv f₁ T + f₂ T * deriv f₂ T) :=
    funext fun T ↦ ((((hf1_d T).hasDerivAt.pow 2).add
      ((hf2_d T).hasDerivAt.pow 2)).neg.congr_deriv (by ring)).deriv
  have hur_d2 : ∀ T, deriv (deriv u_r) T =
      -2 * (deriv f₁ T ^ 2 + f₁ T * deriv (deriv f₁) T +
        deriv f₂ T ^ 2 + f₂ T * deriv (deriv f₂) T) := fun T ↦ by
    rw [hur_d1_eq]
    exact (((((hf1_d T).hasDerivAt.mul (hdf1_d T).hasDerivAt).add
      ((hf2_d T).hasDerivAt.mul (hdf2_d T).hasDerivAt)).const_mul (-2)).congr_deriv
      (by ring)).deriv
  have hvr_d1_eq : deriv v_r = fun T ↦ -2 * f₁ T * deriv f₁ T + 2 * f₂ T * deriv f₂ T :=
    funext fun T ↦ (((((hf1_d T).hasDerivAt.pow 2).neg).add
      ((hf2_d T).hasDerivAt.pow 2)).congr_deriv (by ring)).deriv
  have hvr_d2 : ∀ T, deriv (deriv v_r) T =
      -2 * (deriv f₁ T ^ 2 + f₁ T * deriv (deriv f₁) T) +
        2 * (deriv f₂ T ^ 2 + f₂ T * deriv (deriv f₂) T) := fun T ↦ by
    rw [hvr_d1_eq]
    exact (((((hf1_d T).hasDerivAt.const_mul (-2)).mul (hdf1_d T).hasDerivAt).add
      (((hf2_d T).hasDerivAt.const_mul 2).mul (hdf2_d T).hasDerivAt)).congr_deriv
      (by ring)).deriv
  have hb_pos : 0 < b := lt_trans ha hab
  have hb_ne : b ≠ 0 := hb_pos.ne'
  let T₀ : ℝ := -t_b / b
  have hbT0 : b * T₀ + t_b = 0 := by dsimp only [T₀]; field_simp; ring
  let ca₀ := Real.cosh (a * T₀ + t_a)
  let sa₀ := Real.sinh (a * T₀ + t_a)
  have hca0_ne : ca₀ ≠ 0 := (Real.cosh_pos _).ne'
  have hcs0 : ca₀ ^ 2 - sa₀ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (a * T₀ + t_a)
  have hca0_sq : ca₀ ^ 2 = 1 + sa₀ ^ 2 := by linarith
  let k := Real.sqrt (b ^ 2 - a ^ 2)
  have hk2 : k ^ 2 = b ^ 2 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  have hk4 : k ^ 4 = (b ^ 2 - a ^ 2) ^ 2 := by rw [show k ^ 4 = (k ^ 2) ^ 2 by ring, hk2]
  have hD_T0 : twoGapDenom a b t_a t_b T₀ = b * ca₀ := by
    rw [twoGapDenom_apply, hbT0, Real.cosh_zero, Real.sinh_zero]; dsimp only [ca₀]; ring
  have hdD_T0 : deriv (twoGapDenom a b t_a t_b) T₀ = 0 := by
    rw [(twoGapDenom_derivs a b t_a t_b).1 T₀, hbT0, Real.sinh_zero]; ring
  have hf1_T0 : f₁ T₀ = k := by
    dsimp only [f₁]; rw [twoGapFp1_apply, hD_T0]; dsimp only [k, ca₀]; field_simp
  have hf2_T0 : f₂ T₀ = 0 := by
    dsimp only [f₂]; rw [twoGapFp2_apply, hbT0, Real.sinh_zero]; ring
  have hdf1_T0 : deriv f₁ T₀ = a * k * sa₀ / ca₀ := by
    let N₁ : ℝ → ℝ := fun τ ↦ b * k * Real.cosh (a * τ + t_a)
    have hN₁_cd : ContDiff ℝ 2 N₁ :=
      contDiff_const.mul (Real.contDiff_cosh.comp
        ((contDiff_const.mul contDiff_id).add contDiff_const))
    have hN₁_d : deriv N₁ T₀ = a * b * k * sa₀ :=
      ((hasDerivAt_cosh_lin a t_a (b * k) T₀).congr_deriv (by dsimp only [sa₀]; ring)).deriv
    have hq := (quot_derivs hN₁_cd ((contDiff_twoGapDenom a b t_a t_b).of_le (by simp))
      (twoGapDenom_ne_zero ha hab t_a t_b)).1 T₀
    change deriv (fun τ ↦ N₁ τ / twoGapDenom a b t_a t_b τ) T₀ = _
    rw [hq, hN₁_d, hD_T0, hdD_T0]; dsimp only [N₁, ca₀]; field_simp; ring
  have hdf2_T0 : deriv f₂ T₀ = a * k / ca₀ := by
    let N₂ : ℝ → ℝ := fun τ ↦ a * k * Real.sinh (b * τ + t_b)
    have hN₂_cd : ContDiff ℝ 2 N₂ :=
      contDiff_const.mul (Real.contDiff_sinh.comp
        ((contDiff_const.mul contDiff_id).add contDiff_const))
    have hN₂_d : deriv N₂ T₀ = a * b * k :=
      ((hasDerivAt_sinh_lin b t_b (a * k) T₀).congr_deriv
        (by rw [hbT0, Real.cosh_zero]; ring)).deriv
    have hq := (quot_derivs hN₂_cd ((contDiff_twoGapDenom a b t_a t_b).of_le (by simp))
      (twoGapDenom_ne_zero ha hab t_a t_b)).1 T₀
    change deriv (fun τ ↦ N₂ τ / twoGapDenom a b t_a t_b τ) T₀ = _
    rw [hq, hN₂_d, hD_T0, hdD_T0]; dsimp only [N₂]; rw [hbT0, Real.sinh_zero]; field_simp; ring
  have hddf1_T0 : deriv (deriv f₁) T₀ = (-2 * k ^ 2 + b ^ 2) * k := by
    have h := (twoGapFp_second_deriv ha hab t_a t_b T₀).1
    change deriv (deriv f₁) T₀ = (-2 * (f₁ T₀ ^ 2 + f₂ T₀ ^ 2) + b ^ 2) * f₁ T₀ at h
    rw [hf1_T0, hf2_T0] at h; linarith
  have hddf2_T0 : deriv (deriv f₂) T₀ = 0 := by
    have h := (twoGapFp_second_deriv ha hab t_a t_b T₀).2
    change deriv (deriv f₂) T₀ = (-2 * (f₁ T₀ ^ 2 + f₂ T₀ ^ 2) + a ^ 2) * f₂ T₀ at h
    rw [hf2_T0, mul_zero] at h; exact h
  have hur_T0 : u_r T₀ = -(b ^ 2 - a ^ 2) := by
    dsimp only [u_r]; rw [hf1_T0, hf2_T0, hk2]; ring
  have hvr_T0 : v_r T₀ = -(b ^ 2 - a ^ 2) := by
    dsimp only [v_r]; rw [hf1_T0, hf2_T0, hk2]; ring
  have hdur_T0 : deriv u_r T₀ = -2 * a * (b ^ 2 - a ^ 2) * sa₀ / ca₀ := by
    rw [congrFun hur_d1_eq T₀, hf1_T0, hf2_T0, hdf1_T0]; field_simp; rw [hk2]; ring
  have hdvr_T0 : deriv v_r T₀ = -2 * a * (b ^ 2 - a ^ 2) * sa₀ / ca₀ := by
    rw [congrFun hvr_d1_eq T₀, hf1_T0, hf2_T0, hdf1_T0]; field_simp; rw [hk2]; ring
  have hddur_T0 : deriv (deriv u_r) T₀ = 2 * (b ^ 2 - a ^ 2) * (b ^ 2 - 3 * a ^ 2) := by
    rw [hur_d2 T₀, hf1_T0, hf2_T0, hdf1_T0, hdf2_T0, hddf1_T0, hddf2_T0]
    field_simp; ring_nf; rw [hk2, hk4, hca0_sq]; ring
  have hddvr_T0 : deriv (deriv v_r) T₀ =
      2 * (b ^ 2 - a ^ 2) *
        ((b ^ 2 - 2 * a ^ 2) + a ^ 2 * (1 - sa₀ ^ 2) / ca₀ ^ 2) := by
    rw [hvr_d2 T₀, hf1_T0, hf2_T0, hdf1_T0, hdf2_T0, hddf1_T0, hddf2_T0]
    field_simp; ring_nf; rw [hk2, hk4]; ring
  have huc_cd2 : ContDiff ℝ 2 u_r := hur_eq ▸ huc_r_inf.of_le (by simp)
  have huc_eq_ur : uc = fun T ↦ (u_r T : ℂ) := by ext T; rw [hur_eq]
  have hC₁_zero : C₁ = 0 := by
    have hvT0 := hv_rel T₀
    have hc_diff : 2 * (c₂ - c₃) = -2 * B₀ := by dsimp only [c₂, c₃, B₀]; ring
    have hA_raw : (0 : ℂ) ^ 2 - 6 * c₂ - 6 * c₃ = A₀ := by dsimp only [c₂, c₃, A₀]; ring
    change vc T₀ = (1 / (2 * (c₂ - c₃))) *
      (deriv (deriv uc) T₀ - 6 * uc T₀ ^ 2 + ((0 : ℂ) ^ 2 - 6 * c₂ - 6 * c₃) * uc T₀) + C₁ at hvT0
    have hdduc_T0 : deriv (deriv uc) T₀ = ↑(deriv (deriv u_r) T₀) := by
      rw [huc_eq_ur, ofReal_second_deriv_eq huc_cd2 T₀]
    have huc_T0 : uc T₀ = ↑(u_r T₀) := congrFun huc_eq_ur T₀
    have hvc_T0 : vc T₀ = ↑(v_r T₀) := rfl
    rw [hc_diff, hA_raw, hdduc_T0, huc_T0, hvc_T0] at hvT0
    have hba_c : (a : ℂ) ^ 2 - (b : ℂ) ^ 2 ≠ 0 := by
      have hne : (a ^ 2 - b ^ 2 : ℝ) ≠ 0 := by nlinarith
      exact_mod_cast hne
    have hfrac : (1 / (-2 * B₀)) *
        (↑(deriv (deriv u_r) T₀) - 6 * (↑(u_r T₀) : ℂ) ^ 2 + A₀ * ↑(u_r T₀)) =
        ↑(v_r T₀) := by
      rw [hddur_T0, hur_T0, hvr_T0]
      dsimp only [A₀, B₀]
      push_cast; field_simp; ring
    rw [hfrac] at hvT0
    exact add_eq_left.mp hvT0.symm
  have hddu_alg : ∀ T, deriv (deriv u_r) T =
      6 * u_r T ^ 2 + 2 * (a ^ 2 + b ^ 2) * u_r T - 2 * (a ^ 2 - b ^ 2) * v_r T := fun T ↦ by
    have hvT := hv_rel T
    change vc T = (1 / (2 * (c₂ - c₃))) *
      (deriv (deriv uc) T - 6 * uc T ^ 2 + ((0 : ℂ) ^ 2 - 6 * c₂ - 6 * c₃) * uc T) + C₁ at hvT
    rw [hC₁_zero, add_zero] at hvT
    have hc_diff : 2 * (c₂ - c₃) = ((2 * (b ^ 2 - a ^ 2) : ℝ) : ℂ) := by
      dsimp only [c₂, c₃]; push_cast; ring
    have hA_raw : (0 : ℂ) ^ 2 - 6 * c₂ - 6 * c₃ = ((-2 * (a ^ 2 + b ^ 2) : ℝ) : ℂ) := by
      dsimp only [c₂, c₃]; push_cast; ring
    have hdduc_T : deriv (deriv uc) T = ↑(deriv (deriv u_r) T) := by
      rw [huc_eq_ur, ofReal_second_deriv_eq huc_cd2 T]
    have huc_T : uc T = ↑(u_r T) := congrFun huc_eq_ur T
    have hvc_T : vc T = ↑(v_r T) := rfl
    rw [hc_diff, hA_raw, hdduc_T, huc_T, hvc_T] at hvT
    have hr : v_r T = (1 / (2 * (b ^ 2 - a ^ 2))) *
        (deriv (deriv u_r) T - 6 * u_r T ^ 2 + (-2 * (a ^ 2 + b ^ 2)) * u_r T) := by
      exact_mod_cast hvT
    have hba_ne : b ^ 2 - a ^ 2 ≠ 0 := by nlinarith
    field_simp at hr
    linear_combination -hr
  have hur_d : Differentiable ℝ u_r := huc_cd2.differentiable (by norm_num)
  have hdur_d : Differentiable ℝ (deriv u_r) :=
    (contDiff_succ_deriv huc_cd2).differentiable (by norm_num)
  have hvr_cd2 : ContDiff ℝ 2 v_r := ((hf1_cd.pow 2).neg).add (hf2_cd.pow 2)
  have hvr_d : Differentiable ℝ v_r := hvr_cd2.differentiable (by norm_num)
  have hdvr_d : Differentiable ℝ (deriv v_r) :=
    (contDiff_succ_deriv hvr_cd2).differentiable (by norm_num)
  have hdddu_alg : ∀ T, deriv (deriv (deriv u_r)) T =
      (12 * u_r T + 2 * (a ^ 2 + b ^ 2)) * deriv u_r T -
        2 * (a ^ 2 - b ^ 2) * deriv v_r T := fun T ↦ by
    rw [funext hddu_alg]
    exact ((((((hur_d T).hasDerivAt.pow 2).const_mul 6).add
      ((hur_d T).hasDerivAt.const_mul (2 * (a ^ 2 + b ^ 2)))).sub
      ((hvr_d T).hasDerivAt.const_mul (2 * (a ^ 2 - b ^ 2)))).congr_deriv (by ring)).deriv
  have hddddu_T0 : deriv (deriv (deriv (deriv u_r))) T₀ =
      12 * deriv u_r T₀ ^ 2 +
        (12 * u_r T₀ + 2 * (a ^ 2 + b ^ 2)) * deriv (deriv u_r) T₀ -
        2 * (a ^ 2 - b ^ 2) * deriv (deriv v_r) T₀ := by
    rw [funext hdddu_alg]
    have hm1 : HasDerivAt (fun τ ↦ (12 * u_r τ + 2 * (a ^ 2 + b ^ 2)) * deriv u_r τ)
        (12 * deriv u_r T₀ ^ 2 +
          (12 * u_r T₀ + 2 * (a ^ 2 + b ^ 2)) * deriv (deriv u_r) T₀) T₀ :=
      ((((hur_d T₀).hasDerivAt.const_mul 12).add_const (2 * (a ^ 2 + b ^ 2))).mul
        (hdur_d T₀).hasDerivAt).congr_deriv (by ring)
    exact (hm1.sub ((hdvr_d T₀).hasDerivAt.const_mul (2 * (a ^ 2 - b ^ 2)))).deriv
  have hur_inf : ContDiff ℝ ∞ u_r := hur_eq ▸ huc_r_inf
  have hd1_uc : deriv uc = fun T ↦ ↑(deriv u_r T) :=
    funext fun T ↦ huc_eq_ur ▸ ofReal_deriv_eq (hur_inf.differentiable (by simp)) T
  have hd2_uc : deriv (deriv uc) = fun T ↦ ↑(deriv (deriv u_r) T) :=
    funext fun T ↦ hd1_uc ▸ ofReal_deriv_eq
      ((contDiff_succ_deriv (hur_inf.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp))).differentiable
        (by norm_num)) T
  have hd3_uc : deriv (deriv (deriv uc)) = fun T ↦ ↑(deriv (deriv (deriv u_r)) T) :=
    funext fun T ↦ hd2_uc ▸ ofReal_deriv_eq
      ((contDiff_succ_deriv (contDiff_succ_deriv
        (hur_inf.of_le (show (3 : WithTop ℕ∞) ≤ ∞ by simp)))).differentiable (by norm_num)) T
  have hd4_uc : deriv (deriv (deriv (deriv uc))) =
      fun T ↦ ↑(deriv (deriv (deriv (deriv u_r))) T) :=
    funext fun T ↦ hd3_uc ▸ ofReal_deriv_eq
      ((contDiff_succ_deriv (contDiff_succ_deriv (contDiff_succ_deriv
        (hur_inf.of_le (show (4 : WithTop ℕ∞) ≤ ∞ by simp))))).differentiable (by norm_num)) T
  have hca0_c : (ca₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hca0_ne
  have hC₂_zero : C₂ = 0 := by
    rw [hC₁_zero] at h2gap'
    have hode_T0 := (isTwoGapODE_def A₀ B₀ 0 C₂ uc ▸ h2gap').2 T₀
    dsimp only at hode_T0
    rw [congrFun hd4_uc T₀, congrFun hd2_uc T₀, congrFun hd1_uc T₀,
      congrFun huc_eq_ur T₀] at hode_T0
    have hr_ode :
        (deriv (deriv (deriv (deriv u_r))) T₀ - 20 * u_r T₀ * deriv (deriv u_r) T₀ -
          10 * deriv u_r T₀ ^ 2 + 40 * u_r T₀ ^ 3) +
        2 * (-2 * (a ^ 2 + b ^ 2)) * (deriv (deriv u_r) T₀ - 6 * u_r T₀ ^ 2) +
        ((-2 * (a ^ 2 + b ^ 2)) ^ 2 - 4 * (a ^ 2 - b ^ 2) ^ 2) * u_r T₀ = 0 := by
      rw [hddddu_T0, hddur_T0, hddvr_T0, hdur_T0, hur_T0]
      field_simp; ring_nf; rw [hca0_sq]; ring
    have hc_zero := congrArg (fun x : ℝ ↦ (x : ℂ)) hr_ode
    dsimp only [A₀, B₀] at hode_T0
    push_cast at hc_zero
    linear_combination hode_T0 - hc_zero
  rw [hC₁_zero, hC₂_zero] at h2gap'
  have hconst := fun T ↦ twoGapConst_const_of_isTwoGapODE A₀ B₀ 0 0 uc h2gap' T
  have hγ₁_eq : A₀ / 2 = γ₁ := by dsimp only [A₀, γ₁]; ring
  have hγ₂_eq : (A₀ ^ 2 - 4 * B₀ ^ 2 + 8 * 0 * B₀) / 16 = γ₂ := by dsimp only [A₀, B₀, γ₂]; ring
  have hC3_T0 : twoGapConstC3 γ₁ γ₂ 0 uc T₀ = (a : ℂ) ^ 4 * (b : ℂ) ^ 4 := by
    rw [twoGapConstC3_apply, congrFun hd3_uc T₀, congrFun hd2_uc T₀, congrFun hd1_uc T₀,
      congrFun huc_eq_ur T₀, hdddu_alg T₀, hddur_T0, hdur_T0, hdvr_T0, hur_T0]
    dsimp only [γ₁, γ₂]
    push_cast; field_simp; ring
  have hC4_T0 : twoGapConstC4 γ₁ γ₂ 0 uc T₀ = 0 := by
    rw [twoGapConstC4_apply, congrFun hd3_uc T₀, congrFun hd2_uc T₀, congrFun hd1_uc T₀,
      congrFun huc_eq_ur T₀, hdddu_alg T₀, hddur_T0, hdur_T0, hdvr_T0, hur_T0]
    dsimp only [γ₁, γ₂]
    push_cast; field_simp; ring
  have hc_T0 := hconst T₀
  dsimp only at hc_T0
  rw [hγ₁_eq, hγ₂_eq] at hc_T0
  refine ⟨h2gap', fun T ↦ ?_, fun T ↦ ?_⟩
  · have hc_T := (hconst T).1; rw [hγ₁_eq, hγ₂_eq] at hc_T
    rw [hc_T, ← hc_T0.1, hC3_T0]
  · have hc_T := (hconst T).2; rw [hγ₁_eq, hγ₂_eq] at hc_T
    rw [hc_T, ← hc_T0.2, hC4_T0]

/-- The phase-shifted two-soliton potential `twoSolitonUShift a b t_a t_b` satisfies the
fourth-order stationary two-gap ODE `IsTwoGapODE A B C₁ 0` with `A = -2 (a² + b²)`,
`C₁ = -((a² - b²)² - B²) / (2 B)`, and `C₂ = 0` for all `0 < a < b` and `B ≠ 0`. -/
theorem isTwoGapODE_twoSolitonUShift {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (t_a t_b : ℝ) (B : ℂ) (hB : B ≠ 0) :
    let A : ℂ := -2 * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2)
    let C₁ : ℂ := -(((a : ℂ) ^ 2 - (b : ℂ) ^ 2) ^ 2 - B ^ 2) / (2 * B)
    IsTwoGapODE A B C₁ 0 (fun T ↦ (twoSolitonUShift a b t_a t_b T : ℂ)) := by
  intro A C₁
  have hbase := (twoSoliton_base_constants ha hab t_a t_b).1
  rw [isTwoGapODE_def] at hbase ⊢
  refine ⟨hbase.1, fun T ↦ ?_⟩
  have hT := hbase.2 T
  dsimp only at hT ⊢
  have hcoeff : A ^ 2 - 4 * B ^ 2 + 8 * C₁ * B =
      (-2 * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2)) ^ 2 - 4 * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) ^ 2 +
        8 * 0 * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) := by
    dsimp only [A, C₁]; field_simp; ring
  rw [hcoeff]
  exact hT

/-- The centered two-soliton potential `twoSolitonU a b` satisfies `IsTwoGapODE A B C₁ 0` with
`A = -2 (a² + b²)`, `C₁ = -((a² - b²)² - B²) / (2 B)`, and `C₂ = 0` for all `0 < a < b` and
`B ≠ 0`. -/
theorem isTwoGapODE_twoSolitonU {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (B : ℂ) (hB : B ≠ 0) :
    let A : ℂ := -2 * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2)
    let C₁ : ℂ := -(((a : ℂ) ^ 2 - (b : ℂ) ^ 2) ^ 2 - B ^ 2) / (2 * B)
    IsTwoGapODE A B C₁ 0 (fun T ↦ (twoSolitonU a b T : ℂ)) := by
  have heq : (fun T ↦ (twoSolitonU a b T : ℂ)) =
      fun T ↦ (twoSolitonUShift a b 0 0 T : ℂ) :=
    funext fun T ↦ congrArg (fun x : ℝ ↦ (x : ℂ)) (twoSolitonU_eq_shift_zero a b T)
  rw [heq]
  exact isTwoGapODE_twoSolitonUShift ha hab 0 0 B hB

/-- Degenerate genus-two spectral curve of the two-soliton potential: for `0 < a < b` and any
`B ≠ 0`, the spectral invariants equal `C₃ = a⁴ b⁴` and `C₄ = 0`, and the spectral polynomial
factors as `ν²(E) = E (E - a²)² (E - b²)²`. -/
theorem twoSoliton_spectral_curve {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (t_a t_b : ℝ) (B E : ℂ) (hB : B ≠ 0) (T : ℝ) :
    let A : ℂ := -2 * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2)
    let C₁ : ℂ := -(((a : ℂ) ^ 2 - (b : ℂ) ^ 2) ^ 2 - B ^ 2) / (2 * B)
    let γ₁ : ℂ := A / 2
    let γ₂ : ℂ := (A ^ 2 - 4 * B ^ 2 + 8 * C₁ * B) / 16
    let ucShift : ℝ → ℂ := fun τ ↦ (twoSolitonUShift a b t_a t_b τ : ℂ)
    let uc0 : ℝ → ℂ := fun τ ↦ (twoSolitonU a b τ : ℂ)
    twoGapConstC3 γ₁ γ₂ 0 ucShift T = (a : ℂ) ^ 4 * (b : ℂ) ^ 4 ∧
    twoGapConstC4 γ₁ γ₂ 0 ucShift T = 0 ∧
    twoGapConstC3 γ₁ γ₂ 0 uc0 T = (a : ℂ) ^ 4 * (b : ℂ) ^ 4 ∧
    twoGapConstC4 γ₁ γ₂ 0 uc0 T = 0 ∧
    twoGapSpectralPoly γ₁ γ₂ 0
        (twoGapConstC3 γ₁ γ₂ 0 uc0 T) (twoGapConstC4 γ₁ γ₂ 0 uc0 T) E =
      E * (E - (a : ℂ) ^ 2) ^ 2 * (E - (b : ℂ) ^ 2) ^ 2 := by
  intro A C₁ γ₁ γ₂ ucShift uc0
  have hγ₁ : γ₁ = -((a : ℂ) ^ 2 + (b : ℂ) ^ 2) := by dsimp only [γ₁, A]; ring
  have hγ₂ : γ₂ = (a : ℂ) ^ 2 * (b : ℂ) ^ 2 := by dsimp only [γ₂, A, C₁]; field_simp; ring
  obtain ⟨_, hC3_s, hC4_s⟩ := twoSoliton_base_constants ha hab t_a t_b
  obtain ⟨_, hC3_0, hC4_0⟩ := twoSoliton_base_constants ha hab 0 0
  have huc0_eq : uc0 = fun τ ↦ (twoSolitonUShift a b 0 0 τ : ℂ) :=
    funext fun τ ↦ congrArg (fun x : ℝ ↦ (x : ℂ)) (twoSolitonU_eq_shift_zero a b τ)
  have hc3_shift : twoGapConstC3 γ₁ γ₂ 0 ucShift T = (a : ℂ) ^ 4 * (b : ℂ) ^ 4 := by
    rw [hγ₁, hγ₂]; exact hC3_s T
  have hc4_shift : twoGapConstC4 γ₁ γ₂ 0 ucShift T = 0 := by
    rw [hγ₁, hγ₂]; exact hC4_s T
  have hc3_zero : twoGapConstC3 γ₁ γ₂ 0 uc0 T = (a : ℂ) ^ 4 * (b : ℂ) ^ 4 := by
    rw [huc0_eq, hγ₁, hγ₂]; exact hC3_0 T
  have hc4_zero : twoGapConstC4 γ₁ γ₂ 0 uc0 T = 0 := by
    rw [huc0_eq, hγ₁, hγ₂]; exact hC4_0 T
  refine ⟨hc3_shift, hc4_shift, hc3_zero, hc4_zero, ?_⟩
  rw [hc3_zero, hc4_zero, hγ₁, hγ₂, twoGapSpectralPoly_apply]
  ring

/-! ### Branch-point evaluations `ν²(E₁), ν²(E₂)`, sign reconciliation, and counterexamples -/

/-- Exact evaluation of `ν²(E) = E (E - a²)² (E - b²)²` at the spectral points
`E₁ = -(A + 2 B) / 4` and `E₂ = -(A - 2 B) / 4` for `A = -2 (a² + b²)`: the factor
`((a² - b²)² - B²)` appears squared. -/
theorem twoSoliton_nu_sq_at_spectral_points (a b B : ℂ) :
    let A := -2 * (a ^ 2 + b ^ 2)
    let E₁ := -(A + 2 * B) / 4
    let E₂ := -(A - 2 * B) / 4
    E₁ * (E₁ - a ^ 2) ^ 2 * (E₁ - b ^ 2) ^ 2 =
      (1 / 32) * (a ^ 2 + b ^ 2 - B) * ((a ^ 2 - b ^ 2) ^ 2 - B ^ 2) ^ 2 ∧
    E₂ * (E₂ - a ^ 2) ^ 2 * (E₂ - b ^ 2) ^ 2 =
      (1 / 32) * (a ^ 2 + b ^ 2 + B) * ((a ^ 2 - b ^ 2) ^ 2 - B ^ 2) ^ 2 := by
  intro A E₁ E₂
  dsimp only [E₁, E₂, A]
  constructor <;> ring

/-- For all `0 < a < b` and real `B : ℝ`, `0 < b² - a²` (so the roots `±(b² - a²)` are nonzero)
and the non-positivity conditions `ν²(E₁) ≤ 0` and `ν²(E₂) ≤ 0` hold simultaneously if and only if
`B = b² - a²` or `B = -(b² - a²)`. -/
theorem twoSoliton_nu_sq_nonpos_iff {a b : ℝ} (ha : 0 < a) (hab : a < b) (B : ℝ) :
    let A := -2 * (a ^ 2 + b ^ 2)
    let E₁ := -(A + 2 * B) / 4
    let E₂ := -(A - 2 * B) / 4
    0 < b ^ 2 - a ^ 2 ∧
    ((E₁ * (E₁ - a ^ 2) ^ 2 * (E₁ - b ^ 2) ^ 2 ≤ 0 ∧
      E₂ * (E₂ - a ^ 2) ^ 2 * (E₂ - b ^ 2) ^ 2 ≤ 0) ↔
      (B = b ^ 2 - a ^ 2 ∨ B = -(b ^ 2 - a ^ 2))) := by
  intro A E₁ E₂
  refine ⟨by nlinarith, ?_⟩
  have h1 : E₁ * (E₁ - a ^ 2) ^ 2 * (E₁ - b ^ 2) ^ 2 =
      (1 / 32) * (a ^ 2 + b ^ 2 - B) * ((a ^ 2 - b ^ 2) ^ 2 - B ^ 2) ^ 2 := by
    dsimp only [E₁, A]; ring
  have h2 : E₂ * (E₂ - a ^ 2) ^ 2 * (E₂ - b ^ 2) ^ 2 =
      (1 / 32) * (a ^ 2 + b ^ 2 + B) * ((a ^ 2 - b ^ 2) ^ 2 - B ^ 2) ^ 2 := by
    dsimp only [E₂, A]; ring
  rw [h1, h2]
  constructor
  · rintro ⟨hle1, hle2⟩
    have hab_pos : 0 < a ^ 2 + b ^ 2 := by positivity
    have hsq_nonneg : 0 ≤ ((a ^ 2 - b ^ 2) ^ 2 - B ^ 2) ^ 2 := sq_nonneg _
    have hsum_le : (1 / 16) * (a ^ 2 + b ^ 2) * ((a ^ 2 - b ^ 2) ^ 2 - B ^ 2) ^ 2 ≤ 0 := by
      linarith
    have hz : (a ^ 2 - b ^ 2) ^ 2 - B ^ 2 = 0 := sq_eq_zero_iff.mp (by nlinarith)
    have hdiff : (b ^ 2 - a ^ 2 - B) * (b ^ 2 - a ^ 2 + B) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with hm | hp
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;>
    · have hz : (a ^ 2 - b ^ 2) ^ 2 - (b ^ 2 - a ^ 2) ^ 2 = 0 := by ring
      have hz' : (a ^ 2 - b ^ 2) ^ 2 - (-(b ^ 2 - a ^ 2)) ^ 2 = 0 := by ring
      simp only [hz, hz', ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        le_refl, and_self]

/-- Counterexample on genuine parameters `0 < a < b` (`a = 1, b = 2`) showing that omitting the
outer square on `((a² - b²)² - B²)` neither agrees with `E_j (E_j - a²)² (E_j - b²)²` (at `B = 0`)
nor forces `B = ±(b² - a²)` under non-positivity (at `B = 4`). -/
theorem twoSoliton_nu_sq_printed_missing_sq_counterexample :
    let a : ℝ := 1
    let b : ℝ := 2
    let A := -2 * (a ^ 2 + b ^ 2)
    0 < a ∧ a < b ∧
    (let B : ℝ := 0
     let E₁ := -(A + 2 * B) / 4
     E₁ * (E₁ - a ^ 2) ^ 2 * (E₁ - b ^ 2) ^ 2 ≠
       (1 / 32) * (a ^ 2 + b ^ 2 - B) * ((a ^ 2 - b ^ 2) ^ 2 - B ^ 2)) ∧
    (let B : ℝ := 4
     (1 / 32) * (a ^ 2 + b ^ 2 - B) * ((a ^ 2 - b ^ 2) ^ 2 - B ^ 2) ≤ 0 ∧
     (1 / 32) * (a ^ 2 + b ^ 2 + B) * ((a ^ 2 - b ^ 2) ^ 2 - B ^ 2) ≤ 0 ∧
     B ≠ b ^ 2 - a ^ 2 ∧ B ≠ -(b ^ 2 - a ^ 2)) := by
  norm_num

/-- Sign correspondence between `B = c₃ - c₂`, `(E₁, E₂) = (-(A + 2 B) / 4, -(A - 2 B) / 4)`, and
`(c₂, c₃)`: for `c₂ = (c₁² + 8 b² - 4 a²) / 12` and `c₃ = (c₁² + 8 a² - 4 b²) / 12`, one has
`c₁² - 6 (c₃ + c₂) = -2 (a² + b²)`, `B = c₃ - c₂ = a² - b² = -(b² - a²)`, `E₁ = b²`, and
`E₂ = a²`, whereas the opposite sign `B' = b² - a²` swaps `(E₁, E₂)` to `(a², b²)`. -/
theorem twoSoliton_spectral_points_sign (a b c₁ : ℂ) :
    let A := -2 * (a ^ 2 + b ^ 2)
    let c₂ := (c₁ ^ 2 + 8 * b ^ 2 - 4 * a ^ 2) / 12
    let c₃ := (c₁ ^ 2 + 8 * a ^ 2 - 4 * b ^ 2) / 12
    let B := c₃ - c₂
    let B' := b ^ 2 - a ^ 2
    c₁ ^ 2 - 6 * (c₃ + c₂) = A ∧
    B = a ^ 2 - b ^ 2 ∧
    -(A + 2 * B) / 4 = b ^ 2 ∧
    -(A - 2 * B) / 4 = a ^ 2 ∧
    -(A + 2 * B') / 4 = a ^ 2 ∧
    -(A - 2 * B') / 4 = b ^ 2 := by
  intro A c₂ c₃ B B'
  dsimp only [A, c₂, c₃, B, B']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Counterexample on `a = 1, b = 2, c₁ = 0` (`0 < a < b`) showing that the printed sign
`B = b² - a²` yields `-(A + 2 B) / 4 = a² ≠ b²` and disagrees with `c₃ - c₂ = a² - b²`. -/
theorem twoSoliton_printed_B_sign_counterexample :
    let a : ℝ := 1
    let b : ℝ := 2
    let c₁ : ℝ := 0
    let A := -2 * (a ^ 2 + b ^ 2)
    let B := b ^ 2 - a ^ 2
    let c₂ := (c₁ ^ 2 + 8 * b ^ 2 - 4 * a ^ 2) / 12
    let c₃ := (c₁ ^ 2 + 8 * a ^ 2 - 4 * b ^ 2) / 12
    0 < a ∧ a < b ∧ -(A + 2 * B) / 4 ≠ b ^ 2 ∧ c₃ - c₂ ≠ B := by
  norm_num

/-! ### Explicit two-gap one-phase vector Kundu–Eckhaus and Manakov solutions -/

/-- First real phase `θ₁(t, z) = (c₁ / 2) t + (b² - c₁² / 4) z - α ∫₀^{t - c₁ z} (fp₁² + fp₂²)`
of the two-gap one-phase traveling-wave solution. -/
noncomputable def twoGapSolPhase1 (a b c₁ t_a t_b α t z : ℝ) : ℝ :=
  (c₁ / 2) * t + (b ^ 2 - c₁ ^ 2 / 4) * z -
    α * ∫ τ in (0 : ℝ)..(t - c₁ * z),
      (twoGapFp1 a b t_a t_b τ ^ 2 + twoGapFp2 a b t_a t_b τ ^ 2)

/-- Second real phase `θ₂(t, z) = (c₁ / 2) t + (a² - c₁² / 4) z - α ∫₀^{t - c₁ z} (fp₁² + fp₂²)`
of the two-gap one-phase traveling-wave solution. -/
noncomputable def twoGapSolPhase2 (a b c₁ t_a t_b α t z : ℝ) : ℝ :=
  (c₁ / 2) * t + (a ^ 2 - c₁ ^ 2 / 4) * z -
    α * ∫ τ in (0 : ℝ)..(t - c₁ * z),
      (twoGapFp1 a b t_a t_b τ ^ 2 + twoGapFp2 a b t_a t_b τ ^ 2)

theorem twoGapSolPhase1_def (a b c₁ t_a t_b α : ℝ) :
    twoGapSolPhase1 a b c₁ t_a t_b α = fun t z ↦
      (c₁ / 2) * t + (b ^ 2 - c₁ ^ 2 / 4) * z -
        α * ∫ τ in (0 : ℝ)..(t - c₁ * z),
          (twoGapFp1 a b t_a t_b τ ^ 2 + twoGapFp2 a b t_a t_b τ ^ 2) := by rfl

@[simp, grind =]
theorem twoGapSolPhase1_apply (a b c₁ t_a t_b α t z : ℝ) :
    twoGapSolPhase1 a b c₁ t_a t_b α t z =
      (c₁ / 2) * t + (b ^ 2 - c₁ ^ 2 / 4) * z -
        α * ∫ τ in (0 : ℝ)..(t - c₁ * z),
          (twoGapFp1 a b t_a t_b τ ^ 2 + twoGapFp2 a b t_a t_b τ ^ 2) := by rfl

theorem twoGapSolPhase2_def (a b c₁ t_a t_b α : ℝ) :
    twoGapSolPhase2 a b c₁ t_a t_b α = fun t z ↦
      (c₁ / 2) * t + (a ^ 2 - c₁ ^ 2 / 4) * z -
        α * ∫ τ in (0 : ℝ)..(t - c₁ * z),
          (twoGapFp1 a b t_a t_b τ ^ 2 + twoGapFp2 a b t_a t_b τ ^ 2) := by rfl

@[simp, grind =]
theorem twoGapSolPhase2_apply (a b c₁ t_a t_b α t z : ℝ) :
    twoGapSolPhase2 a b c₁ t_a t_b α t z =
      (c₁ / 2) * t + (a ^ 2 - c₁ ^ 2 / 4) * z -
        α * ∫ τ in (0 : ℝ)..(t - c₁ * z),
          (twoGapFp1 a b t_a t_b τ ^ 2 + twoGapFp2 a b t_a t_b τ ^ 2) := by rfl

/-- First two-component vector potential
`p(t, z) = ![i fp₁(t - c₁ z) exp(i θ₁(t, z)), i fp₂(t - c₁ z) exp(i θ₂(t, z))]` of the two-gap
one-phase solution. -/
noncomputable def twoGapSolP (a b c₁ t_a t_b α : ℝ) (t z : ℝ) : Fin 2 → ℂ :=
  ![Complex.I * (twoGapFp1 a b t_a t_b (t - c₁ * z) : ℂ) *
      Complex.exp (Complex.I * (twoGapSolPhase1 a b c₁ t_a t_b α t z : ℂ)),
    Complex.I * (twoGapFp2 a b t_a t_b (t - c₁ * z) : ℂ) *
      Complex.exp (Complex.I * (twoGapSolPhase2 a b c₁ t_a t_b α t z : ℂ))]

/-- Second two-component vector potential `q(t, z) = -p*(t, z)` of the two-gap one-phase
solution. -/
noncomputable def twoGapSolQ (a b c₁ t_a t_b α : ℝ) (t z : ℝ) : Fin 2 → ℂ :=
  ![-star (twoGapSolP a b c₁ t_a t_b α t z 0),
    -star (twoGapSolP a b c₁ t_a t_b α t z 1)]

theorem twoGapSolP_def (a b c₁ t_a t_b α : ℝ) :
    twoGapSolP a b c₁ t_a t_b α = fun t z ↦
      ![Complex.I * (twoGapFp1 a b t_a t_b (t - c₁ * z) : ℂ) *
          Complex.exp (Complex.I * (twoGapSolPhase1 a b c₁ t_a t_b α t z : ℂ)),
        Complex.I * (twoGapFp2 a b t_a t_b (t - c₁ * z) : ℂ) *
          Complex.exp (Complex.I * (twoGapSolPhase2 a b c₁ t_a t_b α t z : ℂ))] := by rfl

@[simp, grind =]
theorem twoGapSolP_apply (a b c₁ t_a t_b α t z : ℝ) (j : Fin 2) :
    twoGapSolP a b c₁ t_a t_b α t z j =
      if j = 0 then
        Complex.I * (twoGapFp1 a b t_a t_b (t - c₁ * z) : ℂ) *
          Complex.exp (Complex.I * (twoGapSolPhase1 a b c₁ t_a t_b α t z : ℂ))
      else
        Complex.I * (twoGapFp2 a b t_a t_b (t - c₁ * z) : ℂ) *
          Complex.exp (Complex.I * (twoGapSolPhase2 a b c₁ t_a t_b α t z : ℂ)) := by
  fin_cases j <;> rfl

theorem twoGapSolQ_def (a b c₁ t_a t_b α : ℝ) :
    twoGapSolQ a b c₁ t_a t_b α = fun t z ↦
      ![-star (twoGapSolP a b c₁ t_a t_b α t z 0),
        -star (twoGapSolP a b c₁ t_a t_b α t z 1)] := by rfl

@[simp, grind =]
theorem twoGapSolQ_apply (a b c₁ t_a t_b α t z : ℝ) (j : Fin 2) :
    twoGapSolQ a b c₁ t_a t_b α t z j =
      -star (twoGapSolP a b c₁ t_a t_b α t z j) := by
  fin_cases j <;> rfl

private theorem twoGapSol_eq_travelingWave (a b c₁ t_a t_b α : ℝ) :
    let c₂ : ℂ := ((c₁ : ℂ) ^ 2 + 8 * (b : ℂ) ^ 2 - 4 * (a : ℂ) ^ 2) / 12
    let c₃ : ℂ := ((c₁ : ℂ) ^ 2 + 8 * (a : ℂ) ^ 2 - 4 * (b : ℂ) ^ 2) / 12
    let hp₁ : ℝ → ℂ := fun T ↦ Complex.I * (twoGapFp1 a b t_a t_b T : ℂ)
    let hp₂ : ℝ → ℂ := fun T ↦ Complex.I * (twoGapFp2 a b t_a t_b T : ℂ)
    twoGapSolP a b c₁ t_a t_b α =
      travelingWaveP c₁ c₂ c₃ (α : ℂ) hp₁ hp₂ hp₁ hp₂ ∧
    twoGapSolQ a b c₁ t_a t_b α =
      travelingWaveQ c₁ c₂ c₃ (α : ℂ) hp₁ hp₂ hp₁ hp₂ := by
  intro c₂ c₃ hp₁ hp₂
  let S : ℝ → ℂ := fun τ ↦ hp₁ τ * hp₁ τ + hp₂ τ * hp₂ τ
  let Wtot : ℂ := deriv hp₁ 0 * hp₁ 0 - hp₁ 0 * deriv hp₁ 0 +
    (deriv hp₂ 0 * hp₂ 0 - hp₂ 0 * deriv hp₂ 0)
  have hW_zero : Wtot = 0 := by dsimp only [Wtot]; ring
  have hS_eq : S = fun τ ↦
      ((-((twoGapFp1 a b t_a t_b τ ^ 2 + twoGapFp2 a b t_a t_b τ ^ 2))) : ℂ) := by
    ext τ; dsimp only [S, hp₁, hp₂]; ring_nf; rw [Complex.I_sq]; ring
  have hint : ∀ T : ℝ, (∫ τ in (0 : ℝ)..T, S τ) =
      -((∫ τ in (0 : ℝ)..T,
          (twoGapFp1 a b t_a t_b τ ^ 2 + twoGapFp2 a b t_a t_b τ ^ 2) : ℝ) : ℂ) := fun T ↦ by
    have hfn : S = fun τ ↦
        ((-(twoGapFp1 a b t_a t_b τ ^ 2 + twoGapFp2 a b t_a t_b τ ^ 2) : ℝ) : ℂ) := by
      rw [hS_eq]; ext τ; push_cast; rfl
    rw [hfn, intervalIntegral.integral_ofReal, intervalIntegral.integral_neg, Complex.ofReal_neg]
  have hθ₁ : ∀ t z, travelingWavePhase c₁ (α : ℂ) (2 * c₂ + c₃) S Wtot t z =
      (twoGapSolPhase1 a b c₁ t_a t_b α t z : ℂ) := fun t z ↦ by
    rw [travelingWavePhase_apply, twoGapSolPhase1_apply, hW_zero, hint (t - c₁ * z)]
    dsimp only [c₂, c₃]; push_cast; ring
  have hθ₂ : ∀ t z, travelingWavePhase c₁ (α : ℂ) (c₂ + 2 * c₃) S Wtot t z =
      (twoGapSolPhase2 a b c₁ t_a t_b α t z : ℂ) := fun t z ↦ by
    rw [travelingWavePhase_apply, twoGapSolPhase2_apply, hW_zero, hint (t - c₁ * z)]
    dsimp only [c₂, c₃]; push_cast; ring
  have hexp_conj : ∀ r : ℝ,
      star (Complex.exp (Complex.I * (r : ℂ))) = Complex.exp (-Complex.I * (r : ℂ)) := fun r ↦ by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.star_def]
    have harg : star (Complex.I * (r : ℂ)) = -Complex.I * (r : ℂ) := by simp
    rw [harg]
  constructor
  · ext t z j
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj with rfl | rfl
    · rw [twoGapSolP_apply, travelingWaveP_apply,
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
      change _ = hp₁ (t - c₁ * z) *
        Complex.exp (Complex.I * travelingWavePhase c₁ (α : ℂ) (2 * c₂ + c₃) S Wtot t z)
      rw [hθ₁ t z]
    · rw [twoGapSolP_apply, travelingWaveP_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
      change _ = hp₂ (t - c₁ * z) *
        Complex.exp (Complex.I * travelingWavePhase c₁ (α : ℂ) (c₂ + 2 * c₃) S Wtot t z)
      rw [hθ₂ t z]
  · ext t z j
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj with rfl | rfl
    · rw [twoGapSolQ_apply, twoGapSolP_apply, travelingWaveQ_apply,
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
      change _ = hp₁ (t - c₁ * z) *
        Complex.exp (-Complex.I * travelingWavePhase c₁ (α : ℂ) (2 * c₂ + c₃) S Wtot t z)
      rw [hθ₁ t z, star_mul, star_mul, hexp_conj]
      dsimp only [hp₁]
      simp only [Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      ring
    · rw [twoGapSolQ_apply, twoGapSolP_apply, travelingWaveQ_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
      change _ = hp₂ (t - c₁ * z) *
        Complex.exp (-Complex.I * travelingWavePhase c₁ (α : ℂ) (c₂ + 2 * c₃) S Wtot t z)
      rw [hθ₂ t z, star_mul, star_mul, hexp_conj]
      dsimp only [hp₂]
      simp only [Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      ring

/-- Involution reduction `q = -p*` (`IsDiagonalReduction (-1) (-1)`) satisfied unconditionally by
`(twoGapSolP, twoGapSolQ)`. -/
theorem isDiagonalReduction_twoGapSol (a b c₁ t_a t_b α : ℝ) :
    IsDiagonalReduction (-1) (-1)
      (twoGapSolP a b c₁ t_a t_b α)
      (twoGapSolQ a b c₁ t_a t_b α) := by
  rw [isDiagonalReduction_def]
  intro t z
  simp [twoGapSolQ_apply]

/-- For `0 < a < b` and all real parameters `(c₁, t_a, t_b, α)`, `(twoGapSolP, twoGapSolQ)` is a
smooth global solution of the vector Kundu–Eckhaus system `IsKunduEckhausSolution (α : ℂ)`. -/
theorem isKunduEckhausSolution_twoGapSol {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (c₁ t_a t_b α : ℝ) :
    IsKunduEckhausSolution (α : ℂ)
      (twoGapSolP a b c₁ t_a t_b α)
      (twoGapSolQ a b c₁ t_a t_b α) := by
  obtain ⟨hp_eq, hq_eq⟩ := twoGapSol_eq_travelingWave a b c₁ t_a t_b α
  rw [hp_eq, hq_eq]
  exact isKunduEckhausSolution_travelingWave c₁ _ _ (α : ℂ) _ _ _ _
    (twoSoliton_stationary_whpq ha hab (c₁ : ℂ) t_a t_b).2.2

/-- Specialization of `isKunduEckhausSolution_twoGapSol` to `α = 0` yielding a two-gap one-phase
solution of the defocusing vector Manakov system `IsManakovSolution`. -/
theorem isManakovSolution_twoGapSol {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (c₁ t_a t_b : ℝ) :
    IsManakovSolution
      (twoGapSolP a b c₁ t_a t_b 0)
      (twoGapSolQ a b c₁ t_a t_b 0) := by
  rw [isManakovSolution_def]
  simpa using isKunduEckhausSolution_twoGapSol ha hab c₁ t_a t_b 0

private theorem twoGapFp_eval_witness {a b : ℝ} (ha : 0 < a) (hab : a < b) (t_a t_b : ℝ) :
    twoGapFp1 a b t_a t_b (-t_b / b) ≠ 0 ∧
    twoGapFp2 a b t_a t_b (-t_b / b) = 0 ∧
    twoGapFp2 a b t_a t_b ((1 - t_b) / b) ≠ 0 := by
  have hb_pos : 0 < b := lt_trans ha hab
  have hb_ne : b ≠ 0 := hb_pos.ne'
  have hk_pos : 0 < Real.sqrt (b ^ 2 - a ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hb0 : b * (-t_b / b) + t_b = 0 := by field_simp; ring
  have hb1 : b * ((1 - t_b) / b) + t_b = 1 := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [twoGapFp1_apply]
    exact (div_pos (mul_pos (mul_pos hb_pos hk_pos) (Real.cosh_pos _))
      (twoGapDenom_pos ha hab t_a t_b _)).ne'
  · rw [twoGapFp2_apply, hb0, Real.sinh_zero, mul_zero, zero_div]
  · rw [twoGapFp2_apply, hb1]
    exact (div_pos (mul_pos (mul_pos ha hk_pos) (Real.sinh_pos_iff.mpr one_pos))
      (twoGapDenom_pos ha hab t_a t_b _)).ne'

/-- For `0 < a < b` and all shifts `(t_a, t_b)`, the real envelope amplitudes `twoGapFp1` and
`twoGapFp2` are `ℝ`-linearly independent on `ℝ`. -/
theorem twoGapFp_linearIndependent {a b : ℝ} (ha : 0 < a) (hab : a < b) (t_a t_b : ℝ) :
    LinearIndependent ℝ ![twoGapFp1 a b t_a t_b, twoGapFp2 a b t_a t_b] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨hf1_0_ne, hf2_0, hf2_1_ne⟩ := twoGapFp_eval_witness ha hab t_a t_b
  have hsum : ∀ T, g 0 * twoGapFp1 a b t_a t_b T + g 1 * twoGapFp2 a b t_a t_b T = 0 :=
    fun T ↦ by simpa [Fin.sum_univ_two] using congrFun hg T
  have hg0 : g 0 = 0 := by
    have h0 := hsum (-t_b / b); rw [hf2_0, mul_zero, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_right hf1_0_ne
  have hg1 : g 1 = 0 := by
    have h1 := hsum ((1 - t_b) / b); rw [hg0, zero_mul, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_right hf2_1_ne
  intro i; fin_cases i <;> assumption

/-- For `0 < a < b` and every fixed spatial coordinate `z : ℝ`, the two complex components
`t ↦ p₁(t, z)` and `t ↦ p₂(t, z)` of `twoGapSolP` are `ℂ`-linearly independent on `ℝ`, and hence
`p₁, p₂` are `ℂ`-linearly independent on `ℝ × ℝ`. -/
theorem twoGapSolP_components_linearIndependent {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (c₁ t_a t_b α : ℝ) :
    (∀ z : ℝ,
      LinearIndependent ℂ
        ![fun t : ℝ ↦ twoGapSolP a b c₁ t_a t_b α t z 0,
          fun t : ℝ ↦ twoGapSolP a b c₁ t_a t_b α t z 1]) ∧
    LinearIndependent ℂ
      ![fun x : ℝ × ℝ ↦ twoGapSolP a b c₁ t_a t_b α x.1 x.2 0,
        fun x : ℝ × ℝ ↦ twoGapSolP a b c₁ t_a t_b α x.1 x.2 1] := by
  obtain ⟨hf1_0_ne, hf2_0, hf2_1_ne⟩ := twoGapFp_eval_witness ha hab t_a t_b
  have hslice : ∀ z : ℝ,
      LinearIndependent ℂ
        ![fun t : ℝ ↦ twoGapSolP a b c₁ t_a t_b α t z 0,
          fun t : ℝ ↦ twoGapSolP a b c₁ t_a t_b α t z 1] := fun z ↦ by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let t₀ : ℝ := c₁ * z - t_b / b
    let t₁ : ℝ := c₁ * z + (1 - t_b) / b
    have hT0 : t₀ - c₁ * z = -t_b / b := by dsimp only [t₀]; ring
    have hT1 : t₁ - c₁ * z = (1 - t_b) / b := by dsimp only [t₁]; ring
    have hp2_0 : twoGapSolP a b c₁ t_a t_b α t₀ z 1 = 0 := by
      rw [twoGapSolP_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
        hT0, hf2_0, Complex.ofReal_zero, mul_zero, zero_mul]
    have hp1_0_ne : twoGapSolP a b c₁ t_a t_b α t₀ z 0 ≠ 0 := by
      rw [twoGapSolP_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), hT0]
      exact mul_ne_zero
        (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hf1_0_ne))
        (Complex.exp_ne_zero _)
    have hp2_1_ne : twoGapSolP a b c₁ t_a t_b α t₁ z 1 ≠ 0 := by
      rw [twoGapSolP_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), hT1]
      exact mul_ne_zero
        (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hf2_1_ne))
        (Complex.exp_ne_zero _)
    have hsum : ∀ t, g 0 * twoGapSolP a b c₁ t_a t_b α t z 0 +
        g 1 * twoGapSolP a b c₁ t_a t_b α t z 1 = 0 :=
      fun t ↦ by simpa [Fin.sum_univ_two] using congrFun hg t
    have hg0 : g 0 = 0 := by
      have h0 := hsum t₀; rw [hp2_0, mul_zero, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_right hp1_0_ne
    have hg1 : g 1 = 0 := by
      have h1 := hsum t₁; rw [hg0, zero_mul, zero_add] at h1
      exact (mul_eq_zero.mp h1).resolve_right hp2_1_ne
    intro i; fin_cases i <;> assumption
  refine ⟨hslice, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg_z0 : ∑ i : Fin 2,
      g i • (fun t : ℝ ↦ twoGapSolP a b c₁ t_a t_b α t 0 i) = 0 := by
    ext t; simpa [Fin.sum_univ_two] using congrFun hg (t, 0)
  exact Fintype.linearIndependent_iff.mp (hslice 0) g hg_z0

/-- Non-constant genuine two-soliton counterexample (`a = 1, b = 2`, `c₁ = 0, c₂ = 7/3,
c₃ = -2/3`) satisfying `IsReducedLinearODE`, `IsUVSystem`, `v 0 ≠ v 1`, and `c₃ ≠ c₂`, on which the
printed `4 c₃³` coefficient in the expanded fourth-order equation fails both at `T = 0` with
`(C₁, C₂) = (0, 0)` and for every candidate pair of constants `(C₁, C₂)`. -/
theorem twoSoliton_printed_c3_cube_counterexample :
    let a : ℝ := 1
    let b : ℝ := 2
    let c₁ : ℂ := 0
    let c₂ : ℂ := 7 / 3
    let c₃ : ℂ := -2 / 3
    let hp₁ : ℝ → ℂ := fun T ↦ Complex.I * (twoGapFp1 a b 0 0 T : ℂ)
    let hp₂ : ℝ → ℂ := fun T ↦ Complex.I * (twoGapFp2 a b 0 0 T : ℂ)
    let u : ℝ → ℂ := fun T ↦ (twoSolitonU a b T : ℂ)
    let v : ℝ → ℂ := fun T ↦ hp₁ T * hp₁ T - hp₂ T * hp₂ T
    IsReducedLinearODE c₁ c₂ c₃ hp₁ hp₂ hp₁ hp₂ ∧
    IsUVSystem c₁ c₂ c₃ u v ∧
    v 0 ≠ v 1 ∧
    c₃ ≠ c₂ ∧
    IsTwoGapODE (c₁ ^ 2 - 6 * (c₃ + c₂)) (c₃ - c₂) 0 0 u ∧
    (let ut := deriv u 0
     let utt := deriv (deriv u) 0
     let utttt := deriv (deriv (deriv (deriv u))) 0
     utttt + 2 * (c₁ ^ 2 - 6 * c₂ - 6 * c₃ - 10 * u 0) * utt - 10 * ut ^ 2 +
       40 * u 0 ^ 3 - 12 * (c₁ ^ 2 - 6 * c₂ - 6 * c₃) * u 0 ^ 2 +
       (c₁ ^ 4 - 12 * c₁ ^ 2 * (c₂ + c₃) +
         8 * (4 * c₂ ^ 2 + 10 * c₂ * c₃ + 4 * c₃ ^ 3)) * u 0 ≠ 0) ∧
    ¬ ∃ C₁ C₂ : ℂ,
      (∀ t, v t = (1 / (2 * (c₂ - c₃))) *
        (deriv (deriv u) t - 6 * u t ^ 2 + (c₁ ^ 2 - 6 * c₂ - 6 * c₃) * u t) + C₁) ∧
      ∀ t,
        let ut := deriv u t
        let utt := deriv (deriv u) t
        let utttt := deriv (deriv (deriv (deriv u))) t
        utttt + 2 * (c₁ ^ 2 - 6 * c₂ - 6 * c₃ - 10 * u t) * utt - 10 * ut ^ 2 +
          40 * u t ^ 3 - 12 * (c₁ ^ 2 - 6 * c₂ - 6 * c₃) * u t ^ 2 +
          (c₁ ^ 4 - 12 * c₁ ^ 2 * (c₂ + c₃) +
            8 * (4 * c₂ ^ 2 + 10 * c₂ * c₃ + 4 * c₃ ^ 3 - C₁ * c₂ + C₁ * c₃)) * u t +
          C₂ = 0 := by
  intro a b c₁ c₂ c₃ hp₁ hp₂ u v
  have ha : 0 < a := by norm_num [a]
  have hab : a < b := by norm_num [a, b]
  have hred : IsReducedLinearODE c₁ c₂ c₃ hp₁ hp₂ hp₁ hp₂ := by
    have hc₂_eq : (c₁ ^ 2 + 8 * (b : ℂ) ^ 2 - 4 * (a : ℂ) ^ 2) / 12 = c₂ := by
      norm_num [a, b, c₁, c₂]
    have hc₃_eq : (c₁ ^ 2 + 8 * (a : ℂ) ^ 2 - 4 * (b : ℂ) ^ 2) / 12 = c₃ := by
      norm_num [a, b, c₁, c₃]
    have h0 := (twoSoliton_stationary_whpq ha hab c₁ 0 0).2.2
    rwa [hc₂_eq, hc₃_eq] at h0
  have hu_sum : (fun T ↦ hp₁ T * hp₁ T + hp₂ T * hp₂ T) = u := by
    ext T; dsimp only [hp₁, hp₂, u]
    rw [← (neg_sq_add_sq_twoGapFp ha hab 0 0 T).2]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have huv : IsUVSystem c₁ c₂ c₃ u v := by
    rw [← hu_sum]
    exact (isUVSystem_iff_isAppellSystem c₁ c₂ c₃
      (fun T ↦ hp₁ T * hp₁ T) (fun T ↦ hp₂ T * hp₂ T)).mp
      (isAppellSystem_of_isReducedLinearODE c₁ c₂ c₃ hp₁ hp₂ hp₁ hp₂ hred)
  have hc : c₃ ≠ c₂ := by norm_num [c₂, c₃]
  have hD_12 : ∀ T, twoGapDenom a b 0 0 T = 2 * Real.cosh T ^ 3 := fun T ↦ by
    rw [twoGapDenom_apply]; dsimp only [a, b]
    have h2T : 2 * T + 0 = T + T := by ring
    have h1T : 1 * T + 0 = T := by ring
    rw [h2T, h1T, Real.cosh_add, Real.sinh_add]
    ring
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc1_gt : 1 < Real.cosh 1 := Real.one_lt_cosh.mpr one_ne_zero
  have hc1_pos : 0 < Real.cosh 1 := Real.cosh_pos 1
  have hu_0 : u 0 = -3 := by
    dsimp only [u]; rw [twoSolitonU_apply, hD_12 0]; norm_num [a, b]
  have hu_1_ne : u 0 ≠ u 1 := by
    have hu1_r : twoSolitonU a b 1 = -3 / Real.cosh 1 ^ 2 := by
      rw [← (neg_sq_add_sq_twoGapFp ha hab 0 0 1).2, twoGapFp1_apply, twoGapFp2_apply, hD_12 1]
      dsimp only [a, b]
      have h21 : (2 : ℝ) * 1 + 0 = 1 + 1 := by ring
      have h11 : (1 : ℝ) * 1 + 0 = 1 := by ring
      rw [h21, h11, Real.sinh_add]
      have hc1_ne : Real.cosh 1 ≠ 0 := hc1_pos.ne'
      field_simp; ring_nf; rw [hsq3]
      linarith [Real.cosh_sq_sub_sinh_sq 1]
    have hur_ne : (-3 : ℝ) ≠ twoSolitonU a b 1 := by
      rw [hu1_r]; intro heq
      have hc1_ne : Real.cosh 1 ^ 2 ≠ 0 := pow_ne_zero 2 hc1_pos.ne'
      field_simp at heq; nlinarith
    intro hc_eq; rw [hu_0] at hc_eq; dsimp only [u] at hc_eq
    exact hur_ne (by exact_mod_cast hc_eq)
  have hv_ne : v 0 ≠ v 1 := by
    have hv0_r : -(twoGapFp1 a b 0 0 0 ^ 2) + twoGapFp2 a b 0 0 0 ^ 2 = -3 := by
      rw [twoGapFp1_apply, twoGapFp2_apply, hD_12 0]; dsimp only [a, b]
      norm_num [Real.cosh_zero, Real.sinh_zero]
    have hv1_gt : -3 < -(twoGapFp1 a b 0 0 1 ^ 2) + twoGapFp2 a b 0 0 1 ^ 2 := by
      have hfp1_1 : twoGapFp1 a b 0 0 1 ^ 2 = 3 / Real.cosh 1 ^ 4 := by
        rw [twoGapFp1_apply, hD_12 1]; dsimp only [a, b]
        have hc1_ne : Real.cosh 1 ≠ 0 := hc1_pos.ne'
        have h11 : (1 : ℝ) * 1 + 0 = 1 := by ring
        rw [h11]; field_simp; ring_nf; exact hsq3
      have hfp1_lt : twoGapFp1 a b 0 0 1 ^ 2 < 3 := by
        rw [hfp1_1]
        have hc4 : 1 < Real.cosh 1 ^ 4 := one_lt_pow₀ hc1_gt (by decide)
        rw [div_lt_iff₀ (by positivity)]; nlinarith
      have hfp2_nonneg : 0 ≤ twoGapFp2 a b 0 0 1 ^ 2 := sq_nonneg _
      linarith
    have hv_eq_r : ∀ T, v T =
        ((-(twoGapFp1 a b 0 0 T ^ 2) + twoGapFp2 a b 0 0 T ^ 2 : ℝ) : ℂ) := fun T ↦ by
      dsimp only [v, hp₁, hp₂]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    intro heq
    rw [hv_eq_r 0, hv_eq_r 1] at heq
    have hr_eq := Complex.ofReal_injective heq
    linarith
  have h2gap : IsTwoGapODE (c₁ ^ 2 - 6 * (c₃ + c₂)) (c₃ - c₂) 0 0 u := by
    have h := isTwoGapODE_twoSolitonU ha hab (c₃ - c₂) (sub_ne_zero.mpr hc)
    convert h using 2 <;> norm_num [a, b, c₁, c₂, c₃]
  have hexp0 := ((isTwoGapODE_expanded_iff c₁ c₂ c₃ 0 0 u).mp h2gap).2 0
  have hdisc0 := twoGapODE_printed_c3_cube_discrepancy c₁ c₂ c₃ 0 0 u 0
  have hpt0_ne :
      (let ut := deriv u 0
       let utt := deriv (deriv u) 0
       let utttt := deriv (deriv (deriv (deriv u))) 0
       utttt + 2 * (c₁ ^ 2 - 6 * c₂ - 6 * c₃ - 10 * u 0) * utt - 10 * ut ^ 2 +
         40 * u 0 ^ 3 - 12 * (c₁ ^ 2 - 6 * c₂ - 6 * c₃) * u 0 ^ 2 +
         (c₁ ^ 4 - 12 * c₁ ^ 2 * (c₂ + c₃) +
           8 * (4 * c₂ ^ 2 + 10 * c₂ * c₃ + 4 * c₃ ^ 3)) * u 0) ≠ 0 := by
    dsimp only at hexp0 hdisc0 ⊢
    have hval :
        deriv (deriv (deriv (deriv u))) 0 +
          2 * (c₁ ^ 2 - 6 * c₂ - 6 * c₃ - 10 * u 0) * deriv (deriv u) 0 -
          10 * deriv u 0 ^ 2 + 40 * u 0 ^ 3 -
          12 * (c₁ ^ 2 - 6 * c₂ - 6 * c₃) * u 0 ^ 2 +
          (c₁ ^ 4 - 12 * c₁ ^ 2 * (c₂ + c₃) +
            8 * (4 * c₂ ^ 2 + 10 * c₂ * c₃ + 4 * c₃ ^ 3)) * u 0 =
        32 * c₃ ^ 2 * (c₃ - 1) * u 0 := by linear_combination hexp0 + hdisc0
    rw [hval, hu_0]; norm_num [c₃]
  refine ⟨hred, huv, hv_ne, hc, h2gap, hpt0_ne, ?_⟩
  rintro ⟨C₁', C₂', hv_eq', hprint⟩
  obtain ⟨hv_eq, C₂_true, h2gap_true⟩ := isTwoGapODE_of_isUVSystem c₁ c₂ c₃ u v huv hc
  have hC₁_eq : C₁' = v 0 - (1 / (2 * (c₂ - c₃))) *
      (deriv (deriv u) 0 - 6 * u 0 ^ 2 + (c₁ ^ 2 - 6 * c₂ - 6 * c₃) * u 0) := by
    linear_combination hv_eq 0 - hv_eq' 0
  subst hC₁_eq
  have hexp_true := ((isTwoGapODE_expanded_iff c₁ c₂ c₃ _ C₂_true u).mp h2gap_true).2
  have hdiff : ∀ t, 32 * c₃ ^ 2 * (c₃ - 1) * u t + (C₂' - C₂_true) = 0 := fun t ↦ by
    have hp := hprint t
    have ht := hexp_true t
    have hd := twoGapODE_printed_c3_cube_discrepancy c₁ c₂ c₃
      (v 0 - (1 / (2 * (c₂ - c₃))) *
        (deriv (deriv u) 0 - 6 * u 0 ^ 2 + (c₁ ^ 2 - 6 * c₂ - 6 * c₃) * u 0))
      C₂_true u t
    dsimp only at hp ht hd
    linear_combination hp - ht - hd
  have hd0 := hdiff 0
  have hd1 := hdiff 1
  have hsub : (-640 / 27 : ℂ) * (u 0 - u 1) = 0 := by
    dsimp only [c₃] at hd0 hd1; linear_combination hd0 - hd1
  exact hu_1_ne (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (by norm_num)))

end Papers.arxiv_2211_12895
