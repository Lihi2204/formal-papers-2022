/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin J. Gander, Hui Zhang, "Schwarz
   methods by domain truncation", arXiv:2207.09791v1, https://arxiv.org/abs/2207.09791, DOI:
   https://doi.org/10.1017/s0962492922000034. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RobinTransmission
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Two-Subdomain Screened Laplace Schwarz Convergence Factors and DtN Symbols

Exact Fourier-mode convergence factors, unbounded transparent collapse, bounded-domain DtN symbols
and high-frequency asymptotics, classical Dirichlet limits, smoother properties, and Robin
contraction superiority from Section 2.1 of M. J. Gander and H. Zhang (2022), *Schwarz methods by
domain truncation* (`arXiv:2207.09791v1`), formalized under standard Lean axioms. Small-overlap
equioscillation and Taylor-0 asymptotics are formalized in
`Papers.arxiv_2207_09791.ScreenedLaplaceAsymptotics`.

## Main declarations

* Modes, convergence factors, DtN symbols, and classical limit: `slModeLeft`, `slModeRight`,
  `slRho1`, `slRho2`, `slRho`, `slRhoUnbounded`, `slRhoClassical`, `slDtNRight`, `slDtNLeft`,
  `hasDerivAt_slModeLeft_deriv`, `slModeLeft_ode`, `hasDerivAt_slModeRight_deriv`,
  `slModeRight_ode`, `slModeLeft_outer_bc`, `slModeRight_outer_bc`, `sl_transmission_left_eq`,
  `sl_transmission_right_eq`, `sl_alternating_step_eq`, `slRho_transparent`,
  `sl_halfLine_transparent`, `slRho1_eq_zero_of_dtN`, `slRho2_eq_zero_of_dtN`,
  `slRho_eq_zero_of_dtN_left`, `slRho_eq_zero_of_dtN_right`, `slDtNRight_eq_neg_deriv_div`,
  `slDtNLeft_eq_deriv_div`, `tendsto_slDtNRight_div_sqrt`, `tendsto_slDtNLeft_div_sqrt`,
  `tendsto_slRhoUnbounded_dirichlet`, `slRhoClassical_pos`, `slRhoClassical_lt_one`,
  `slRhoClassical_strictAnti_abs`, `abs_slRhoUnbounded_lt_classical`,
  `abs_slRhoUnbounded_zero_lt_one`.

## Source correspondence

* `paper.tex` (`arXiv:2207.09791v1`), Section 2.1 (lines 748–1060):
* `\eqref{SMDTerrorF}`, `\eqref{ScreenedLaplaceSols}`: `slModeLeft`, `slModeRight`, ODEs, BCs.
* `\eqref{rho12}`, `\eqref{RhoOSM}`, `\eqref{RhoOSMUnbounded}`, `\label{footnoteDtN}`: `slRho1`,
  `slRho2`, `slRho`, `slRhoUnbounded`, transmission equations, transparent collapse, half-line mode.
* `\eqref{DtNbdd}`, `\eqref{RhoAltSUnbounded}`: `slDtNRight`, `slDtNLeft`, DtN vanishing/ratios,
  `slRhoClassical`, Dirichlet limit, contraction, smoother property, Robin superiority.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_09791

open Filter Set Topology

private lemma tendsto_sqrt_sq_add_atTop (η : ℝ) :
    Tendsto (fun k : ℝ ↦ Real.sqrt (k ^ 2 + η)) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro b
  refine ⟨max 0 (Real.sqrt (max 0 (b ^ 2 - η))), fun k hk ↦ Real.le_sqrt_of_sq_le ?_⟩
  have hsq : max 0 (b ^ 2 - η) ≤ k ^ 2 := by
    calc max 0 (b ^ 2 - η) = (Real.sqrt (max 0 (b ^ 2 - η))) ^ 2 :=
          (Real.sq_sqrt (le_max_left _ _)).symm
      _ ≤ k ^ 2 := by gcongr; exact le_trans (le_max_right _ _) hk
  linarith [le_max_right (0 : ℝ) (b ^ 2 - η)]

/-! ### 1. Exact Modes, Convergence Factors, DtN Symbols, and Classical Limit -/

/-- Left-subdomain mode solving `(η - ∂_xx + k^2) u = 0` and `-u'(0) + p_l u(0) = 0`. -/
noncomputable def slModeLeft (k η p_l : ℝ) : ℝ → ℝ :=
  ODE.robinDiffusiveLeft (Real.sqrt (k ^ 2 + η)) p_l
theorem slModeLeft_def (k η p_l x : ℝ) :
    slModeLeft k η p_l x = ODE.robinDiffusiveLeft (Real.sqrt (k ^ 2 + η)) p_l x := rfl
@[simp, grind =] theorem slModeLeft_zero (k η p_l : ℝ) :
    slModeLeft k η p_l 0 = Real.sqrt (k ^ 2 + η) := by
  rw [slModeLeft_def, ODE.robinDiffusiveLeft_zero]

/-- Right-subdomain mode solving `(η - ∂_xx + k^2) u = 0` and `u'(1) + p_r u(1) = 0`. -/
noncomputable def slModeRight (k η p_r : ℝ) : ℝ → ℝ :=
  ODE.robinDiffusiveRight (Real.sqrt (k ^ 2 + η)) p_r
theorem slModeRight_def (k η p_r x : ℝ) :
    slModeRight k η p_r x = ODE.robinDiffusiveRight (Real.sqrt (k ^ 2 + η)) p_r x := rfl
@[simp, grind =] theorem slModeRight_one (k η p_r : ℝ) :
    slModeRight k η p_r 1 = Real.sqrt (k ^ 2 + η) := by
  rw [slModeRight_def, ODE.robinDiffusiveRight_one]

/-- Left-to-right screened Laplace subdomain transmission factor `ρ_1`. -/
noncomputable def slRho1 (k η p_l p_r σ1r X1r : ℝ) : ℝ :=
  ODE.robinDiffusiveRho1 (Real.sqrt (k ^ 2 + η)) p_l p_r σ1r X1r
theorem slRho1_def (k η p_l p_r σ1r X1r : ℝ) :
    slRho1 k η p_l p_r σ1r X1r = ODE.robinDiffusiveRho1 (Real.sqrt (k ^ 2 + η)) p_l p_r σ1r X1r :=
  rfl

/-- Expanded hyperbolic formula for `slRho1` when `0 ≤ k^2 + η`. -/
theorem slRho1_eq {k η : ℝ} (h : 0 ≤ k ^ 2 + η) (p_l p_r σ1r X1r : ℝ) :
    slRho1 k η p_l p_r σ1r X1r =
      ((k ^ 2 - σ1r * p_r + η) * Real.sinh (Real.sqrt (k ^ 2 + η) * (X1r - 1)) -
          Real.cosh (Real.sqrt (k ^ 2 + η) * (X1r - 1)) * Real.sqrt (k ^ 2 + η) * (p_r - σ1r)) /
        ((k ^ 2 + σ1r * p_l + η) * Real.sinh (Real.sqrt (k ^ 2 + η) * X1r) +
          Real.cosh (Real.sqrt (k ^ 2 + η) * X1r) * Real.sqrt (k ^ 2 + η) * (p_l + σ1r)) := by
  rw [slRho1_def, ODE.robinDiffusiveRho1_def, Real.sq_sqrt h]; ring

/-- Right-to-left screened Laplace subdomain transmission factor `ρ_2`. -/
noncomputable def slRho2 (k η p_l p_r σ2l X2l : ℝ) : ℝ :=
  ODE.robinDiffusiveRho2 (Real.sqrt (k ^ 2 + η)) p_l p_r σ2l X2l
theorem slRho2_def (k η p_l p_r σ2l X2l : ℝ) :
    slRho2 k η p_l p_r σ2l X2l = ODE.robinDiffusiveRho2 (Real.sqrt (k ^ 2 + η)) p_l p_r σ2l X2l :=
  rfl

/-- Expanded hyperbolic formula for `slRho2` when `0 ≤ k^2 + η`. -/
theorem slRho2_eq {k η : ℝ} (h : 0 ≤ k ^ 2 + η) (p_l p_r σ2l X2l : ℝ) :
    slRho2 k η p_l p_r σ2l X2l =
      ((k ^ 2 - σ2l * p_l + η) * Real.sinh (Real.sqrt (k ^ 2 + η) * X2l) +
          Real.cosh (Real.sqrt (k ^ 2 + η) * X2l) * Real.sqrt (k ^ 2 + η) * (p_l - σ2l)) /
        ((k ^ 2 + σ2l * p_r + η) * Real.sinh (Real.sqrt (k ^ 2 + η) * (X2l - 1)) -
          Real.cosh (Real.sqrt (k ^ 2 + η) * (X2l - 1)) * Real.sqrt (k ^ 2 + η) * (p_r + σ2l)) := by
  rw [slRho2_def, ODE.robinDiffusiveRho2_def, Real.sq_sqrt h]; ring

/-- Two-subdomain bounded-domain screened Laplace convergence factor `ρ = ρ_1 * ρ_2`. -/
noncomputable def slRho (k η p_l p_r σ1r σ2l X1r X2l : ℝ) : ℝ :=
  slRho1 k η p_l p_r σ1r X1r * slRho2 k η p_l p_r σ2l X2l
theorem slRho_def (k η p_l p_r σ1r σ2l X1r X2l : ℝ) :
    slRho k η p_l p_r σ1r σ2l X1r X2l = slRho1 k η p_l p_r σ1r X1r * slRho2 k η p_l p_r σ2l X2l :=
  rfl

/-- Unbounded-domain screened Laplace Robin convergence factor with overlap `L`. -/
noncomputable def slRhoUnbounded (k η σ1r σ2l L : ℝ) : ℝ :=
  ((Real.sqrt (k ^ 2 + η) - σ1r) / (Real.sqrt (k ^ 2 + η) + σ1r)) *
    ((Real.sqrt (k ^ 2 + η) - σ2l) / (Real.sqrt (k ^ 2 + η) + σ2l)) *
      Real.exp (-2 * L * Real.sqrt (k ^ 2 + η))
theorem slRhoUnbounded_def (k η σ1r σ2l L : ℝ) :
    slRhoUnbounded k η σ1r σ2l L =
      ((Real.sqrt (k ^ 2 + η) - σ1r) / (Real.sqrt (k ^ 2 + η) + σ1r)) *
        ((Real.sqrt (k ^ 2 + η) - σ2l) / (Real.sqrt (k ^ 2 + η) + σ2l)) *
          Real.exp (-2 * L * Real.sqrt (k ^ 2 + η)) := rfl
@[simp, grind =] theorem slRhoUnbounded_zero_overlap (k η σ1r σ2l : ℝ) :
    slRhoUnbounded k η σ1r σ2l 0 =
      ((Real.sqrt (k ^ 2 + η) - σ1r) / (Real.sqrt (k ^ 2 + η) + σ1r)) *
        ((Real.sqrt (k ^ 2 + η) - σ2l) / (Real.sqrt (k ^ 2 + η) + σ2l)) := by
  simp [slRhoUnbounded_def]

/-- Optimal transparent transmission on the left interface annihilates `slRhoUnbounded` when both
unbounded denominators are nonzero (`0 < k^2 + η` and `√(k^2 + η) + σ2l ≠ 0`). -/
theorem slRhoUnbounded_eq_zero_left {k η σ2l : ℝ} (hpos : 0 < k ^ 2 + η)
    (hden : Real.sqrt (k ^ 2 + η) + σ2l ≠ 0) (L : ℝ) :
    slRhoUnbounded k η (Real.sqrt (k ^ 2 + η)) σ2l L = 0 := by
  have hs : Real.sqrt (k ^ 2 + η) + Real.sqrt (k ^ 2 + η) ≠ 0 := by
    linarith [Real.sqrt_pos.mpr hpos]
  rw [slRhoUnbounded_def]; field_simp [hs, hden]; ring

/-- Optimal transparent transmission on the right interface annihilates `slRhoUnbounded` when both
unbounded denominators are nonzero (`0 < k^2 + η` and `√(k^2 + η) + σ1r ≠ 0`). -/
theorem slRhoUnbounded_eq_zero_right {k η σ1r : ℝ} (hpos : 0 < k ^ 2 + η)
    (hden : Real.sqrt (k ^ 2 + η) + σ1r ≠ 0) (L : ℝ) :
    slRhoUnbounded k η σ1r (Real.sqrt (k ^ 2 + η)) L = 0 := by
  have hs : Real.sqrt (k ^ 2 + η) + Real.sqrt (k ^ 2 + η) ≠ 0 := by
    linarith [Real.sqrt_pos.mpr hpos]
  rw [slRhoUnbounded_def]; field_simp [hs, hden]; ring

/-- Classical unbounded-domain alternating Schwarz convergence factor `exp (-2 L √(k^2 + η))`. -/
noncomputable def slRhoClassical (k η L : ℝ) : ℝ := Real.exp (-2 * L * Real.sqrt (k ^ 2 + η))
theorem slRhoClassical_def (k η L : ℝ) :
    slRhoClassical k η L = Real.exp (-2 * L * Real.sqrt (k ^ 2 + η)) := rfl
@[simp, grind =] theorem slRhoClassical_zero_overlap (k η : ℝ) : slRhoClassical k η 0 = 1 := by
  simp [slRhoClassical_def]
@[simp, grind =] theorem slRhoClassical_zero_zero (L : ℝ) : slRhoClassical 0 0 L = 1 := by
  simp [slRhoClassical_def]

/-- Exact bounded-domain screened Laplace DtN symbol at `X1r` for `(X1r, 1)`. -/
noncomputable def slDtNRight (k η p_r X1r : ℝ) : ℝ :=
  ODE.robinDiffusiveDtNRight (Real.sqrt (k ^ 2 + η)) p_r X1r
theorem slDtNRight_def (k η p_r X1r : ℝ) :
    slDtNRight k η p_r X1r = ODE.robinDiffusiveDtNRight (Real.sqrt (k ^ 2 + η)) p_r X1r := rfl
@[simp, grind =] theorem slDtNRight_one {k η p_r : ℝ} (hs : 0 < k ^ 2 + η) :
    slDtNRight k η p_r 1 = p_r := by
  rw [slDtNRight_def, ODE.robinDiffusiveDtNRight_one (Real.sqrt_pos.mpr hs).ne']

/-- Exact bounded-domain screened Laplace DtN symbol at `X2l` for `(0, X2l)`. -/
noncomputable def slDtNLeft (k η p_l X2l : ℝ) : ℝ :=
  ODE.robinDiffusiveDtNLeft (Real.sqrt (k ^ 2 + η)) p_l X2l
theorem slDtNLeft_def (k η p_l X2l : ℝ) :
    slDtNLeft k η p_l X2l = ODE.robinDiffusiveDtNLeft (Real.sqrt (k ^ 2 + η)) p_l X2l := rfl
@[simp, grind =] theorem slDtNLeft_zero {k η p_l : ℝ} (hs : 0 < k ^ 2 + η) :
    slDtNLeft k η p_l 0 = p_l := by
  rw [slDtNLeft_def, ODE.robinDiffusiveDtNLeft_zero (Real.sqrt_pos.mpr hs).ne']

/-- Second derivative of `slModeLeft`, verifying `u'' = (k^2 + η) u` when `0 ≤ k^2 + η`. -/
theorem hasDerivAt_slModeLeft_deriv {k η : ℝ} (h : 0 ≤ k ^ 2 + η) (p_l x : ℝ) :
    HasDerivAt (deriv (slModeLeft k η p_l)) ((k ^ 2 + η) * slModeLeft k η p_l x) x := by
  have hd := ODE.hasDerivAt_robinDiffusiveLeft_deriv (Real.sqrt (k ^ 2 + η)) p_l x
  rw [Real.sq_sqrt h] at hd; exact hd

/-- Exact Fourier-mode screened Laplace ODE `(η - ∂_xx + k^2) e_1 = 0` for `slModeLeft`. -/
theorem slModeLeft_ode {k η : ℝ} (h : 0 ≤ k ^ 2 + η) (p_l x : ℝ) :
    η * slModeLeft k η p_l x - deriv (deriv (slModeLeft k η p_l)) x +
      k ^ 2 * slModeLeft k η p_l x = 0 := by
  rw [(hasDerivAt_slModeLeft_deriv h p_l x).deriv]; ring

/-- Second derivative of `slModeRight`, verifying `u'' = (k^2 + η) u` when `0 ≤ k^2 + η`. -/
theorem hasDerivAt_slModeRight_deriv {k η : ℝ} (h : 0 ≤ k ^ 2 + η) (p_r x : ℝ) :
    HasDerivAt (deriv (slModeRight k η p_r)) ((k ^ 2 + η) * slModeRight k η p_r x) x := by
  have hd := ODE.hasDerivAt_robinDiffusiveRight_deriv (Real.sqrt (k ^ 2 + η)) p_r x
  rw [Real.sq_sqrt h] at hd; exact hd

/-- Exact Fourier-mode screened Laplace ODE `(η - ∂_xx + k^2) e_2 = 0` for `slModeRight`. -/
theorem slModeRight_ode {k η : ℝ} (h : 0 ≤ k ^ 2 + η) (p_r x : ℝ) :
    η * slModeRight k η p_r x - deriv (deriv (slModeRight k η p_r)) x +
      k ^ 2 * slModeRight k η p_r x = 0 := by
  rw [(hasDerivAt_slModeRight_deriv h p_r x).deriv]; ring

/-- Outer left Robin boundary condition `-e_1'(0) + p_l e_1(0) = 0`. -/
theorem slModeLeft_outer_bc (k η p_l : ℝ) :
    -deriv (slModeLeft k η p_l) 0 + p_l * slModeLeft k η p_l 0 = 0 :=
  ODE.robinDiffusiveLeft_outer_bc (Real.sqrt (k ^ 2 + η)) p_l

/-- Outer right Robin boundary condition `e_2'(1) + p_r e_2(1) = 0`. -/
theorem slModeRight_outer_bc (k η p_r : ℝ) :
    deriv (slModeRight k η p_r) 1 + p_r * slModeRight k η p_r 1 = 0 :=
  ODE.robinDiffusiveRight_outer_bc (Real.sqrt (k ^ 2 + η)) p_r

/-- Right-interface Robin transmission determines `A1 = slRho1 * A2`. -/
theorem sl_transmission_left_eq {k η p_l p_r σ1r X1r A1 A2 : ℝ}
    (htr : deriv (fun x ↦ A1 * slModeLeft k η p_l x) X1r + σ1r * (A1 * slModeLeft k η p_l X1r) =
      deriv (fun x ↦ A2 * slModeRight k η p_r x) X1r + σ1r * (A2 * slModeRight k η p_r X1r))
    (hden : ((Real.sqrt (k ^ 2 + η)) ^ 2 + σ1r * p_l) * Real.sinh (Real.sqrt (k ^ 2 + η) * X1r) +
      Real.cosh (Real.sqrt (k ^ 2 + η) * X1r) * Real.sqrt (k ^ 2 + η) * (p_l + σ1r) ≠ 0) :
    A1 = slRho1 k η p_l p_r σ1r X1r * A2 :=
  ODE.robinDiffusive_transmission_left_eq htr hden

/-- Left-interface Robin transmission determines `A2 = slRho2 * A1`. -/
theorem sl_transmission_right_eq {k η p_l p_r σ2l X2l A1 A2 : ℝ}
    (htr : -deriv (fun x ↦ A2 * slModeRight k η p_r x) X2l + σ2l * (A2 * slModeRight k η p_r X2l) =
      -deriv (fun x ↦ A1 * slModeLeft k η p_l x) X2l + σ2l * (A1 * slModeLeft k η p_l X2l))
    (hden : ((Real.sqrt (k ^ 2 + η)) ^ 2 + σ2l * p_r) *
        Real.sinh (Real.sqrt (k ^ 2 + η) * (X2l - 1)) -
      Real.cosh (Real.sqrt (k ^ 2 + η) * (X2l - 1)) * Real.sqrt (k ^ 2 + η) * (p_r + σ2l) ≠ 0) :
    A2 = slRho2 k η p_l p_r σ2l X2l * A1 :=
  ODE.robinDiffusive_transmission_right_eq htr hden

/-- One alternating Schwarz step multiplies the right-subdomain Fourier amplitude by `slRho`. -/
theorem sl_alternating_step_eq {k η p_l p_r σ1r σ2l X1r X2l A1 A2_prev A2_next : ℝ}
    (htr1 : deriv (fun x ↦ A1 * slModeLeft k η p_l x) X1r + σ1r * (A1 * slModeLeft k η p_l X1r) =
      deriv (fun x ↦ A2_prev * slModeRight k η p_r x) X1r +
        σ1r * (A2_prev * slModeRight k η p_r X1r))
    (htr2 : -deriv (fun x ↦ A2_next * slModeRight k η p_r x) X2l +
        σ2l * (A2_next * slModeRight k η p_r X2l) =
      -deriv (fun x ↦ A1 * slModeLeft k η p_l x) X2l + σ2l * (A1 * slModeLeft k η p_l X2l))
    (hden1 : ((Real.sqrt (k ^ 2 + η)) ^ 2 + σ1r * p_l) * Real.sinh (Real.sqrt (k ^ 2 + η) * X1r) +
      Real.cosh (Real.sqrt (k ^ 2 + η) * X1r) * Real.sqrt (k ^ 2 + η) * (p_l + σ1r) ≠ 0)
    (hden2 : ((Real.sqrt (k ^ 2 + η)) ^ 2 + σ2l * p_r) *
        Real.sinh (Real.sqrt (k ^ 2 + η) * (X2l - 1)) -
      Real.cosh (Real.sqrt (k ^ 2 + η) * (X2l - 1)) * Real.sqrt (k ^ 2 + η) * (p_r + σ2l) ≠ 0) :
    A2_next = slRho k η p_l p_r σ1r σ2l X1r X2l * A2_prev := by
  rw [sl_transmission_right_eq htr2 hden2, sl_transmission_left_eq htr1 hden1, slRho_def]; ring

/-- Transparent outer Robin parameters `p_l = p_r = √(k^2 + η)` collapse `slRho` to
`slRhoUnbounded` with overlap `X1r - X2l`. -/
theorem slRho_transparent {k η σ1r σ2l X1r X2l : ℝ} (hs : 0 < k ^ 2 + η)
    (h1 : Real.sqrt (k ^ 2 + η) + σ1r ≠ 0) (h2 : Real.sqrt (k ^ 2 + η) + σ2l ≠ 0) :
    slRho k η (Real.sqrt (k ^ 2 + η)) (Real.sqrt (k ^ 2 + η)) σ1r σ2l X1r X2l =
      slRhoUnbounded k η σ1r σ2l (X1r - X2l) :=
  ODE.robinDiffusiveRho1_mul_rho2_transparent (Real.sqrt_pos.mpr hs).ne' h1 h2

/-- Half-line transparent mode on `(-∞, 0]`: `e(x) = g * exp (√(k^2 + η) * x)` solves
`(η - ∂_xx + k^2) e = 0`, `e(0) = g`, decays at `-∞`, and `-e'(x) + √(k^2 + η) e(x) = 0`. -/
theorem sl_halfLine_transparent (g : ℝ) {k η : ℝ} (hs : 0 < k ^ 2 + η) :
    let e : ℝ → ℝ := fun y ↦ g * Real.exp (Real.sqrt (k ^ 2 + η) * y)
    (∀ x, HasDerivAt (deriv e) ((k ^ 2 + η) * e x) x) ∧ e 0 = g ∧
      Tendsto e atBot (𝓝 0) ∧ (∀ x, -deriv e x + Real.sqrt (k ^ 2 + η) * e x = 0) := by
  dsimp only
  refine ⟨fun x ↦ ?_, (ODE.halfLineTransparent_ode g (Real.sqrt (k ^ 2 + η)) 0).2,
    ODE.tendsto_halfLineTransparent_atBot g (Real.sqrt_pos.mpr hs),
    fun x ↦ ODE.halfLineTransparent_bc g (Real.sqrt (k ^ 2 + η)) x⟩
  have hd := (ODE.halfLineTransparent_ode g (Real.sqrt (k ^ 2 + η)) x).1
  rw [Real.sq_sqrt hs.le] at hd; exact hd

/-- Exact vanishing of `slRho1` at `slDtNRight`, guarded by nonvanishing DtN and transmission
denominators. -/
theorem slRho1_eq_zero_of_dtN {k η p_l p_r X1r : ℝ}
    (hdtn : Real.tanh (Real.sqrt (k ^ 2 + η) * (X1r - 1)) * p_r - Real.sqrt (k ^ 2 + η) ≠ 0)
    (hden : (Real.sqrt (k ^ 2 + η) ^ 2 + slDtNRight k η p_r X1r * p_l) *
        Real.sinh (Real.sqrt (k ^ 2 + η) * X1r) +
      Real.cosh (Real.sqrt (k ^ 2 + η) * X1r) * Real.sqrt (k ^ 2 + η) *
        (p_l + slDtNRight k η p_r X1r) ≠ 0) :
    slRho1 k η p_l p_r (slDtNRight k η p_r X1r) X1r = 0 :=
  ODE.robinDiffusiveRho1_eq_zero_of_dtN hdtn hden

/-- Exact vanishing of `slRho2` at `slDtNLeft`, guarded by nonvanishing DtN and transmission
denominators. -/
theorem slRho2_eq_zero_of_dtN {k η p_l p_r X2l : ℝ}
    (hdtn : Real.tanh (Real.sqrt (k ^ 2 + η) * X2l) * p_l + Real.sqrt (k ^ 2 + η) ≠ 0)
    (hden : (Real.sqrt (k ^ 2 + η) ^ 2 + slDtNLeft k η p_l X2l * p_r) *
        Real.sinh (Real.sqrt (k ^ 2 + η) * (X2l - 1)) -
      Real.cosh (Real.sqrt (k ^ 2 + η) * (X2l - 1)) * Real.sqrt (k ^ 2 + η) *
        (p_r + slDtNLeft k η p_l X2l) ≠ 0) :
    slRho2 k η p_l p_r (slDtNLeft k η p_l X2l) X2l = 0 :=
  ODE.robinDiffusiveRho2_eq_zero_of_dtN hdtn hden

/-- Optimal Schwarz direct-solver property: `σ1r = slDtNRight` annihilates `slRho` when the DtN
denominator and both interface transmission denominators are nonzero. -/
theorem slRho_eq_zero_of_dtN_left {k η p_l p_r σ2l X1r X2l : ℝ}
    (hdtn : Real.tanh (Real.sqrt (k ^ 2 + η) * (X1r - 1)) * p_r - Real.sqrt (k ^ 2 + η) ≠ 0)
    (hden1 : (Real.sqrt (k ^ 2 + η) ^ 2 + slDtNRight k η p_r X1r * p_l) *
        Real.sinh (Real.sqrt (k ^ 2 + η) * X1r) +
      Real.cosh (Real.sqrt (k ^ 2 + η) * X1r) * Real.sqrt (k ^ 2 + η) *
        (p_l + slDtNRight k η p_r X1r) ≠ 0)
    (hden2 : (Real.sqrt (k ^ 2 + η) ^ 2 + σ2l * p_r) *
        Real.sinh (Real.sqrt (k ^ 2 + η) * (X2l - 1)) -
      Real.cosh (Real.sqrt (k ^ 2 + η) * (X2l - 1)) * Real.sqrt (k ^ 2 + η) *
        (p_r + σ2l) ≠ 0) :
    slRho k η p_l p_r (slDtNRight k η p_r X1r) σ2l X1r X2l = 0 := by
  have h1 := slRho1_eq_zero_of_dtN (p_l := p_l) hdtn hden1
  rw [slRho1_def, ODE.robinDiffusiveRho1_def, div_eq_iff hden1, zero_mul] at h1
  rw [slRho_def, slRho1_def, slRho2_def, ODE.robinDiffusiveRho1_def, ODE.robinDiffusiveRho2_def,
    div_mul_div_comm, div_eq_iff (mul_ne_zero hden1 hden2), zero_mul, h1, zero_mul]

/-- Optimal Schwarz direct-solver property: `σ2l = slDtNLeft` annihilates `slRho` when the DtN
denominator and both interface transmission denominators are nonzero. -/
theorem slRho_eq_zero_of_dtN_right {k η p_l p_r σ1r X1r X2l : ℝ}
    (hdtn : Real.tanh (Real.sqrt (k ^ 2 + η) * X2l) * p_l + Real.sqrt (k ^ 2 + η) ≠ 0)
    (hden1 : (Real.sqrt (k ^ 2 + η) ^ 2 + σ1r * p_l) *
        Real.sinh (Real.sqrt (k ^ 2 + η) * X1r) +
      Real.cosh (Real.sqrt (k ^ 2 + η) * X1r) * Real.sqrt (k ^ 2 + η) *
        (p_l + σ1r) ≠ 0)
    (hden2 : (Real.sqrt (k ^ 2 + η) ^ 2 + slDtNLeft k η p_l X2l * p_r) *
        Real.sinh (Real.sqrt (k ^ 2 + η) * (X2l - 1)) -
      Real.cosh (Real.sqrt (k ^ 2 + η) * (X2l - 1)) * Real.sqrt (k ^ 2 + η) *
        (p_r + slDtNLeft k η p_l X2l) ≠ 0) :
    slRho k η p_l p_r σ1r (slDtNLeft k η p_l X2l) X1r X2l = 0 := by
  have h2 := slRho2_eq_zero_of_dtN (p_r := p_r) hdtn hden2
  rw [slRho2_def, ODE.robinDiffusiveRho2_def, div_eq_iff hden2, zero_mul] at h2
  rw [slRho_def, slRho1_def, slRho2_def, ODE.robinDiffusiveRho1_def, ODE.robinDiffusiveRho2_def,
    div_mul_div_comm, div_eq_iff (mul_ne_zero hden1 hden2), zero_mul, h2, mul_zero]

/-- The bounded-domain symbol `slDtNRight` equals `-e_2'(X1r) / e_2(X1r)`. -/
theorem slDtNRight_eq_neg_deriv_div {k η p_r X1r : ℝ} (hu : slModeRight k η p_r X1r ≠ 0) :
    slDtNRight k η p_r X1r = -deriv (slModeRight k η p_r) X1r / slModeRight k η p_r X1r :=
  ODE.robinDiffusiveDtNRight_eq_neg_deriv_div hu

/-- The bounded-domain symbol `slDtNLeft` equals `e_1'(X2l) / e_1(X2l)`. -/
theorem slDtNLeft_eq_deriv_div {k η p_l X2l : ℝ} (hu : slModeLeft k η p_l X2l ≠ 0) :
    slDtNLeft k η p_l X2l = deriv (slModeLeft k η p_l) X2l / slModeLeft k η p_l X2l :=
  ODE.robinDiffusiveDtNLeft_eq_deriv_div hu

/-- High-frequency equivalence `slDtNRight k η p_r X1r / √(k^2 + η) → 1` as `k → ∞` (`X1r < 1`). -/
theorem tendsto_slDtNRight_div_sqrt {η p_r X1r : ℝ} (hX : X1r < 1) :
    Tendsto (fun k : ℝ ↦ slDtNRight k η p_r X1r / Real.sqrt (k ^ 2 + η)) atTop (𝓝 1) :=
  (ODE.tendsto_robinDiffusiveDtNRight_div hX).comp (tendsto_sqrt_sq_add_atTop η)

/-- High-frequency equivalence `slDtNLeft k η p_l X2l / √(k^2 + η) → 1` as `k → ∞` (`0 < X2l`). -/
theorem tendsto_slDtNLeft_div_sqrt {η p_l X2l : ℝ} (hX : 0 < X2l) :
    Tendsto (fun k : ℝ ↦ slDtNLeft k η p_l X2l / Real.sqrt (k ^ 2 + η)) atTop (𝓝 1) :=
  (ODE.tendsto_robinDiffusiveDtNLeft_div hX).comp (tendsto_sqrt_sq_add_atTop η)

/-- Classical Dirichlet limit of the symmetric unbounded Robin convergence factor as `p → ∞`. -/
theorem tendsto_slRhoUnbounded_dirichlet (k η L : ℝ) :
    Tendsto (fun p : ℝ ↦ slRhoUnbounded k η p p L) atTop (𝓝 (slRhoClassical k η L)) :=
  ODE.tendsto_robinDiffusive_dirichlet_limit (Real.sqrt (k ^ 2 + η)) L

/-- Positivity of the classical Schwarz convergence factor. -/
theorem slRhoClassical_pos (k η L : ℝ) : 0 < slRhoClassical k η L := Real.exp_pos _

/-- Strict contraction of classical Schwarz whenever `L > 0`, `η ≥ 0`, and `η > 0 ∨ k ≠ 0`. -/
theorem slRhoClassical_lt_one {k η L : ℝ} (hL : 0 < L) (hη : 0 ≤ η) (hpos : 0 < η ∨ k ≠ 0) :
    slRhoClassical k η L < 1 := by
  have hs_pos : 0 < Real.sqrt (k ^ 2 + η) := Real.sqrt_pos.mpr
    (hpos.elim (fun h ↦ by linarith [sq_nonneg k]) (fun hk ↦ by linarith [sq_pos_of_ne_zero hk]))
  rw [slRhoClassical_def, Real.exp_lt_one_iff]; nlinarith

/-- Smoother property: for `L > 0` and `η ≥ 0`, `slRhoClassical` is strictly decreasing in `|k|`. -/
theorem slRhoClassical_strictAnti_abs {k₁ k₂ η L : ℝ} (hL : 0 < L) (hη : 0 ≤ η)
    (hk : |k₁| < |k₂|) : slRhoClassical k₂ η L < slRhoClassical k₁ η L := by
  have hsq : k₁ ^ 2 < k₂ ^ 2 := by
    rw [← sq_abs k₁, ← sq_abs k₂]; exact sq_lt_sq' (by linarith [abs_nonneg k₁]) hk
  have hsqrt : Real.sqrt (k₁ ^ 2 + η) < Real.sqrt (k₂ ^ 2 + η) :=
    Real.sqrt_lt_sqrt (by linarith [sq_nonneg k₁]) (by linarith)
  rw [slRhoClassical_def, slRhoClassical_def, Real.exp_lt_exp]; nlinarith

/-- Strict superiority of positive-parameter Robin over classical Dirichlet on `ℝ`. -/
theorem abs_slRhoUnbounded_lt_classical {k η p1 p2 L : ℝ}
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hs : 0 < Real.sqrt (k ^ 2 + η)) :
    |slRhoUnbounded k η p1 p2 L| < slRhoClassical k η L := by
  set s := Real.sqrt (k ^ 2 + η)
  have hfrac : ∀ {p : ℝ}, 0 < p → |(s - p) / (s + p)| < 1 := fun {p} hp ↦ by
    rw [abs_div, abs_of_pos (by linarith : 0 < s + p), div_lt_one (by linarith), abs_lt]
    constructor <;> linarith
  have hprod : |(s - p1) / (s + p1)| * |(s - p2) / (s + p2)| < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hfrac hp1).le (abs_nonneg _))
      (by simpa using hfrac hp2)
  rw [slRhoUnbounded_def, slRhoClassical_def, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  simpa only [one_mul] using mul_lt_mul_of_pos_right hprod (Real.exp_pos _)

/-- Non-overlapping convergence of the optimized Schwarz method with positive Robin parameters. -/
theorem abs_slRhoUnbounded_zero_lt_one {k η p1 p2 : ℝ}
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hs : 0 < Real.sqrt (k ^ 2 + η)) :
    |slRhoUnbounded k η p1 p2 0| < 1 := by
  simpa only [slRhoClassical_zero_overlap] using
    abs_slRhoUnbounded_lt_classical (L := 0) hp1 hp2 hs


end Papers.arxiv_2207_09791
