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
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Two-Subdomain Helmholtz Schwarz Analysis

Formalization of Section 2.2 of M. J. Gander and H. Zhang (2022), *Schwarz methods by domain
truncation* (`arXiv:2207.09791v1`), formalized under standard Lean axioms, analyzing two-subdomain
alternating and optimized Schwarz methods for `(\Delta + \omega^2) u = f` via
`PaperLib.Analysis.ODE.RobinTransmission`. Small-overlap asymptotics and the refutation of
`\eqref{TaylorRhoHelmholtz}` are formalized in `Papers.arxiv_2207_09791.HelmholtzAsymptotics`.

## Main declarations

* Wavenumber, branch sign, modes, transmission factors, and DtN symbols:
  `helmholtzMu`, `helmholtzSign`,
  `helmholtzSign_mul_I_mul_mu`, `helmholtzModeLeft`,
  `helmholtzModeRight`, `helmholtzRho1`,
  `helmholtzRho2`, `helmholtzRho`,
  `helmholtzRhoUnbounded`, `helmholtzDtNRight`,
  `helmholtzDtNLeft`, `helmholtzRhoClassical`.
* ODE, outer BCs, transmission ratios, evanescent continuation, transparent limit, bounded DtN
  optimality and high-frequency asymptotics, Dirichlet limit, Taylor-0 resonance, and radiation
  zero-frequency DtN identity:
  `helmholtzModeLeft_ode`, `helmholtzModeRight_ode`,
  `helmholtzModeLeft_outer_bc`, `helmholtzModeRight_outer_bc`,
  `helmholtz_transmission_left_eq`,
  `helmholtz_transmission_right_eq`,
  `helmholtzModeLeft_evanescent`,
  `helmholtzModeRight_evanescent`,
  `helmholtzRho1_evanescent`, `helmholtzRho2_evanescent`,
  `helmholtzRho_transparent`,
  `helmholtzRhoUnbounded_eq_zero_right`,
  `helmholtzRhoUnbounded_eq_zero_left`,
  `helmholtzRho1_eq_zero_of_dtN`,
  `helmholtzRho2_eq_zero_of_dtN`,
  `helmholtzDtNRight_eq_neg_deriv_div`,
  `helmholtzDtNLeft_eq_deriv_div`,
  `tendsto_helmholtzDtNRight_div`,
  `tendsto_helmholtzDtNLeft_div`,
  `tendsto_helmholtzRhoUnbounded_dirichlet`,
  `norm_helmholtzRhoClassical_evanescent`,
  `norm_helmholtzRhoClassical_lt_one`,
  `norm_helmholtzRhoClassical_propagating`,
  `helmholtzRhoUnbounded_taylor0_zero`,
  `helmholtzRhoUnbounded_taylor0_resonance`,
  `norm_helmholtzRhoUnbounded_taylor0_resonance`,
  `norm_helmholtzSymbol_sub_taylor0_le`,
  `helmholtzDtNRight_zero_freq_radiation`,
  `helmholtzDtNLeft_zero_freq_radiation`.
* Symmetric radiation Taylor-0 analysis, exact modulus formulas, resonance limit, propagating
  contraction, general Neumann outer BC divergence, and witnesses:
  `helmholtzTaylorRho`, `helmholtzTaylorEvanSup`,
  `helmholtzTaylorSup`, `helmholtzTaylorTestS`,
  `norm_helmholtzTaylorRho_evanescent`,
  `norm_helmholtzTaylorRho_propagating`,
  `norm_helmholtzTaylorRho_evanescent_lt_one`,
  `tendsto_norm_helmholtzTaylorRho_resonance`,
  `norm_helmholtzTaylorRho_propagating_le`,
  `helmholtz_neumann_outer_bc_diverges`,
  `helmholtzTwoSubdomain_witness_positive`,
  `helmholtzTwoSubdomain_witness_negative`.

## Source correspondence

* `paper.tex`, Section 2.2 (lines 1227–1482):
  * `\eqref{SMDTerrorFH}` & `\eqref{HelmholtzSols}` (lines 1240–1278): modes, ODE, outer BCs,
    evanescent continuation to `ODE.robinDiffusiveLeft`/`ODE.robinDiffusiveRight`.
  * `\eqref{rho12H}` (lines 1284–1299): `helmholtzRho1`, `helmholtzRho2`, `helmholtzRho`,
    `helmholtz_transmission_left_eq`, `helmholtz_transmission_right_eq`.
  * `\eqref{RhoOSMUnboundedH}` (lines 1301–1325): `helmholtzSign`, `helmholtzSign_mul_I_mul_mu`,
    `helmholtzRhoUnbounded`, `helmholtzRho_transparent`, unbounded optimal vanishing.
  * `\eqref{DtNbddH}` (lines 1327–1355): `helmholtzDtNRight`, `helmholtzDtNLeft`,
    bounded DtN vanishing/ratios, `tendsto_helmholtzDtNRight_div`, `tendsto_helmholtzDtNLeft_div`.
  * `\eqref{RhoAltSUnboundedH}` (lines 1357–1371, 1393): `helmholtzRhoClassical`,
    `tendsto_helmholtzRhoUnbounded_dirichlet`, evanescent contraction and propagating stagnation.
  * Figure `\label{SchwarzHelmholtzRhos}` (lines 1388–1412), footnote (lines 1400–1402), Taylor-0
    expansion (line 1404), and resonance (lines 1413–1416, 1440): zero-frequency bounded DtN
    identity, quadratic error bound, unbounded Taylor-0 resonance, bounded radiation resonance
    contraction, and Neumann outer BC divergence `helmholtz_neumann_outer_bc_diverges`.

## Formalization Notes

* None in this module (the small-overlap asymptotic erratum for `\eqref{TaylorRhoHelmholtz}` at line
  1490 is repaired and refuted in `Papers.arxiv_2207_09791.HelmholtzAsymptotics`).
-/

@[expose] public section

namespace Papers.arxiv_2207_09791

open Filter Set Topology

/-! ### 1. Principal Wavenumber, Branch Sign, Modes, and Transmission Factors -/

/-- Principal complex square root wavenumber `\sqrt{\omega^2 - k^2}`. -/
noncomputable def helmholtzMu (k ω : ℝ) : ℂ := Complex.sqrt ((ω ^ 2 - k ^ 2 : ℝ) : ℂ)

/-- Explicit defining formula for `helmholtzMu`. -/
theorem helmholtzMu_def (k ω : ℝ) :
    helmholtzMu k ω = Complex.sqrt ((ω ^ 2 - k ^ 2 : ℝ) : ℂ) := rfl

/-- Branch sign `\vartheta = \mathrm{sign}(\omega^2 - k^2)` (`1` if `k^2 < \omega^2`, else `-1`). -/
noncomputable def helmholtzSign (k ω : ℝ) : ℂ := if k ^ 2 < ω ^ 2 then 1 else -1

/-- Explicit defining formula for `helmholtzSign`. -/
theorem helmholtzSign_def (k ω : ℝ) :
    helmholtzSign k ω = if k ^ 2 < ω ^ 2 then 1 else -1 := rfl

private lemma complex_sqrt_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  simpa using Complex.sqrt_of_nonneg (a := (x : ℂ)) (by simpa [Complex.nonneg_iff])

private lemma complex_sqrt_ofReal_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    Complex.sqrt (x : ℂ) = Complex.I * (Real.sqrt (-x) : ℂ) := by
  have h1 := Complex.sqrt_neg_of_nonneg (a := ((-x : ℝ) : ℂ))
    (by simpa [Complex.nonneg_iff] using neg_nonneg.mpr hx)
  rw [← Complex.ofReal_neg, neg_neg] at h1
  rwa [complex_sqrt_ofReal_of_nonneg (neg_nonneg.mpr hx)] at h1

/-- Propagating regime (`k^2 \le \omega^2`): `helmholtzMu k ω = \sqrt{\omega^2 - k^2}`. -/
theorem helmholtzMu_of_le {k ω : ℝ} (hk : k ^ 2 ≤ ω ^ 2) :
    helmholtzMu k ω = (Real.sqrt (ω ^ 2 - k ^ 2) : ℂ) :=
  complex_sqrt_ofReal_of_nonneg (sub_nonneg.mpr hk)

/-- Evanescent regime (`\omega^2 \le k^2`): `helmholtzMu k ω = I * \sqrt{k^2 - \omega^2}`. -/
theorem helmholtzMu_of_ge {k ω : ℝ} (hk : ω ^ 2 ≤ k ^ 2) :
    helmholtzMu k ω = Complex.I * (Real.sqrt (k ^ 2 - ω ^ 2) : ℂ) := by
  rw [helmholtzMu_def, complex_sqrt_ofReal_of_nonpos (sub_nonpos.mpr hk), neg_sub]

@[simp, grind =] theorem helmholtzMu_sq (k ω : ℝ) :
    helmholtzMu k ω ^ 2 = ((ω ^ 2 - k ^ 2 : ℝ) : ℂ) := by
  rcases le_total (k ^ 2) (ω ^ 2) with h | h
  · rw [helmholtzMu_of_le h, ← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr h)]
  · rw [helmholtzMu_of_ge h, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (sub_nonneg.mpr h)]; push_cast; ring

@[simp, grind =] theorem helmholtzMu_neg_left (k ω : ℝ) : helmholtzMu (-k) ω = helmholtzMu k ω := by
  simp [helmholtzMu]
@[simp, grind =] theorem helmholtzMu_neg_right (k ω : ℝ) :
    helmholtzMu k (-ω) = helmholtzMu k ω := by simp [helmholtzMu]
@[simp, grind =] theorem helmholtzMu_self (ω : ℝ) : helmholtzMu ω ω = 0 := by simp [helmholtzMu]

/-- At `k = 0` with `0 \le \omega`, `helmholtzMu 0 ω = ω`. -/
theorem helmholtzMu_zero {ω : ℝ} (hω : 0 ≤ ω) : helmholtzMu 0 ω = (ω : ℂ) := by
  rw [helmholtzMu_of_le (by nlinarith), zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hω]

/-- `helmholtzMu k ω` is nonzero iff `k^2 \ne \omega^2`. -/
theorem helmholtzMu_ne_zero_iff (k ω : ℝ) : helmholtzMu k ω ≠ 0 ↔ k ^ 2 ≠ ω ^ 2 := by
  constructor
  · intro hμ heq; apply hμ
    rw [helmholtzMu_def, heq, sub_self, Complex.ofReal_zero, Complex.sqrt_zero]
  · intro hne h0; have hsq := helmholtzMu_sq k ω; rw [h0, zero_pow two_ne_zero] at hsq
    exact hne (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hsq.symm)).symm

@[simp, grind =] theorem helmholtzSign_sq (k ω : ℝ) : helmholtzSign k ω ^ 2 = 1 := by
  rw [helmholtzSign_def]; split_ifs <;> norm_num
@[simp, grind =] theorem helmholtzSign_neg_left (k ω : ℝ) :
    helmholtzSign (-k) ω = helmholtzSign k ω := by simp [helmholtzSign]
@[simp, grind =] theorem helmholtzSign_neg_right (k ω : ℝ) :
    helmholtzSign k (-ω) = helmholtzSign k ω := by simp [helmholtzSign]

/-- Propagating regime (`k^2 < \omega^2`): `helmholtzSign k ω = 1`. -/
theorem helmholtzSign_of_lt {k ω : ℝ} (hk : k ^ 2 < ω ^ 2) : helmholtzSign k ω = 1 := by
  simp [helmholtzSign, hk]

/-- Evanescent/resonant regime (`\omega^2 \le k^2`): `helmholtzSign k ω = -1`. -/
theorem helmholtzSign_of_le {k ω : ℝ} (hk : ω ^ 2 ≤ k ^ 2) : helmholtzSign k ω = -1 := by
  simp [helmholtzSign, not_lt.mpr hk]

/-- Universal branch-cut identity `\vartheta I \sqrt{\omega^2 - k^2} = \sqrt{k^2 - \omega^2}`. -/
theorem helmholtzSign_mul_I_mul_mu (k ω : ℝ) :
    helmholtzSign k ω * Complex.I * helmholtzMu k ω = Complex.sqrt ((k ^ 2 - ω ^ 2 : ℝ) : ℂ) := by
  by_cases hk : k ^ 2 < ω ^ 2
  · rw [helmholtzSign_of_lt hk, one_mul, helmholtzMu_of_le (le_of_lt hk),
      complex_sqrt_ofReal_of_nonpos (sub_nonpos.mpr (le_of_lt hk)), neg_sub]
  · have hge : ω ^ 2 ≤ k ^ 2 := not_lt.mp hk
    rw [helmholtzSign_of_le hge, helmholtzMu_of_ge hge,
      complex_sqrt_ofReal_of_nonneg (sub_nonneg.mpr hge)]
    linear_combination -(Real.sqrt (k ^ 2 - ω ^ 2) : ℂ) * Complex.I_sq

/-- Left-subdomain Helmholtz Fourier mode `\hat{e}_1(x, k)`. -/
noncomputable def helmholtzModeLeft (k ω : ℝ) (p_l : ℂ) (x : ℝ) : ℂ :=
  ODE.robinOscillatoryLeft (helmholtzMu k ω) p_l x
/-- Explicit defining formula for `helmholtzModeLeft`. -/
theorem helmholtzModeLeft_def (k ω : ℝ) (p_l : ℂ) (x : ℝ) :
    helmholtzModeLeft k ω p_l x = ODE.robinOscillatoryLeft (helmholtzMu k ω) p_l x := rfl
@[simp, grind =] theorem helmholtzModeLeft_zero (k ω : ℝ) (p_l : ℂ) :
    helmholtzModeLeft k ω p_l 0 = helmholtzMu k ω := ODE.robinOscillatoryLeft_zero _ p_l

/-- Right-subdomain Helmholtz Fourier mode `\hat{e}_2(x, k)`. -/
noncomputable def helmholtzModeRight (k ω : ℝ) (p_r : ℂ) (x : ℝ) : ℂ :=
  ODE.robinOscillatoryRight (helmholtzMu k ω) p_r x
/-- Explicit defining formula for `helmholtzModeRight`. -/
theorem helmholtzModeRight_def (k ω : ℝ) (p_r : ℂ) (x : ℝ) :
    helmholtzModeRight k ω p_r x = ODE.robinOscillatoryRight (helmholtzMu k ω) p_r x := rfl
@[simp, grind =] theorem helmholtzModeRight_one (k ω : ℝ) (p_r : ℂ) :
    helmholtzModeRight k ω p_r 1 = helmholtzMu k ω := ODE.robinOscillatoryRight_one _ p_r

/-- Left-to-right bounded-domain Helmholtz subdomain transmission factor `\rho_1`. -/
noncomputable def helmholtzRho1 (k ω : ℝ) (p_l p_r σ1r : ℂ) (X1r : ℝ) : ℂ :=
  ODE.robinOscillatoryRho1 (helmholtzMu k ω) p_l p_r σ1r X1r
/-- Explicit defining formula for `helmholtzRho1`. -/
theorem helmholtzRho1_def (k ω : ℝ) (p_l p_r σ1r : ℂ) (X1r : ℝ) :
    helmholtzRho1 k ω p_l p_r σ1r X1r =
      ODE.robinOscillatoryRho1 (helmholtzMu k ω) p_l p_r σ1r X1r := rfl
@[simp, grind =] theorem helmholtzRho1_neg_left (k ω : ℝ) (p_l p_r σ1r : ℂ) (X1r : ℝ) :
    helmholtzRho1 (-k) ω p_l p_r σ1r X1r = helmholtzRho1 k ω p_l p_r σ1r X1r := by
  rw [helmholtzRho1_def, helmholtzRho1_def, helmholtzMu_neg_left]

/-- Right-to-left bounded-domain Helmholtz subdomain transmission factor `\rho_2`. -/
noncomputable def helmholtzRho2 (k ω : ℝ) (p_l p_r σ2l : ℂ) (X2l : ℝ) : ℂ :=
  ODE.robinOscillatoryRho2 (helmholtzMu k ω) p_l p_r σ2l X2l
/-- Explicit defining formula for `helmholtzRho2`. -/
theorem helmholtzRho2_def (k ω : ℝ) (p_l p_r σ2l : ℂ) (X2l : ℝ) :
    helmholtzRho2 k ω p_l p_r σ2l X2l =
      ODE.robinOscillatoryRho2 (helmholtzMu k ω) p_l p_r σ2l X2l := rfl
@[simp, grind =] theorem helmholtzRho2_neg_left (k ω : ℝ) (p_l p_r σ2l : ℂ) (X2l : ℝ) :
    helmholtzRho2 (-k) ω p_l p_r σ2l X2l = helmholtzRho2 k ω p_l p_r σ2l X2l := by
  rw [helmholtzRho2_def, helmholtzRho2_def, helmholtzMu_neg_left]

/-- Two-subdomain Helmholtz Schwarz convergence factor `\rho = \rho_1 \rho_2`. -/
noncomputable def helmholtzRho (k ω : ℝ) (p_l p_r σ1r σ2l : ℂ) (X1r X2l : ℝ) : ℂ :=
  helmholtzRho1 k ω p_l p_r σ1r X1r * helmholtzRho2 k ω p_l p_r σ2l X2l
/-- Explicit defining formula for `helmholtzRho`. -/
theorem helmholtzRho_def (k ω : ℝ) (p_l p_r σ1r σ2l : ℂ) (X1r X2l : ℝ) :
    helmholtzRho k ω p_l p_r σ1r σ2l X1r X2l =
      helmholtzRho1 k ω p_l p_r σ1r X1r * helmholtzRho2 k ω p_l p_r σ2l X2l := rfl
@[simp, grind =] theorem helmholtzRho_neg_left (k ω : ℝ) (p_l p_r σ1r σ2l : ℂ) (X1r X2l : ℝ) :
    helmholtzRho (-k) ω p_l p_r σ1r σ2l X1r X2l = helmholtzRho k ω p_l p_r σ1r σ2l X1r X2l := by
  rw [helmholtzRho_def, helmholtzRho_def, helmholtzRho1_neg_left, helmholtzRho2_neg_left]

/-- Unbounded-domain Helmholtz optimized Schwarz convergence factor with overlap `L`. -/
noncomputable def helmholtzRhoUnbounded (k ω : ℝ) (σ1r σ2l : ℂ) (L : ℝ) : ℂ :=
  ((helmholtzSign k ω * Complex.I * helmholtzMu k ω - σ2l) /
      (helmholtzSign k ω * Complex.I * helmholtzMu k ω + σ2l)) *
    ((helmholtzSign k ω * Complex.I * helmholtzMu k ω - σ1r) /
      (helmholtzSign k ω * Complex.I * helmholtzMu k ω + σ1r)) *
    Complex.exp (-2 * (L : ℂ) * Complex.sqrt ((k ^ 2 - ω ^ 2 : ℝ) : ℂ))
/-- Explicit defining formula for `helmholtzRhoUnbounded`. -/
theorem helmholtzRhoUnbounded_def (k ω : ℝ) (σ1r σ2l : ℂ) (L : ℝ) :
    helmholtzRhoUnbounded k ω σ1r σ2l L =
      ((helmholtzSign k ω * Complex.I * helmholtzMu k ω - σ2l) /
          (helmholtzSign k ω * Complex.I * helmholtzMu k ω + σ2l)) *
        ((helmholtzSign k ω * Complex.I * helmholtzMu k ω - σ1r) /
          (helmholtzSign k ω * Complex.I * helmholtzMu k ω + σ1r)) *
        Complex.exp (-2 * (L : ℂ) * Complex.sqrt ((k ^ 2 - ω ^ 2 : ℝ) : ℂ)) := rfl
@[simp, grind =] theorem helmholtzRhoUnbounded_neg_left (k ω : ℝ) (σ1r σ2l : ℂ) (L : ℝ) :
    helmholtzRhoUnbounded (-k) ω σ1r σ2l L = helmholtzRhoUnbounded k ω σ1r σ2l L := by
  simp [helmholtzRhoUnbounded]

/-- Bounded-domain right Helmholtz DtN symbol `\sigma_1^r` at `X_1^r`. -/
noncomputable def helmholtzDtNRight (k ω : ℝ) (p_r : ℂ) (X1r : ℝ) : ℂ :=
  ODE.robinOscillatoryDtNRight (helmholtzMu k ω) p_r X1r
/-- Explicit defining formula for `helmholtzDtNRight`. -/
theorem helmholtzDtNRight_def (k ω : ℝ) (p_r : ℂ) (X1r : ℝ) :
    helmholtzDtNRight k ω p_r X1r = ODE.robinOscillatoryDtNRight (helmholtzMu k ω) p_r X1r := rfl
@[simp, grind =] theorem helmholtzDtNRight_one {k ω : ℝ} (hk : k ^ 2 ≠ ω ^ 2) (p_r : ℂ) :
    helmholtzDtNRight k ω p_r 1 = p_r :=
  ODE.robinOscillatoryDtNRight_one ((helmholtzMu_ne_zero_iff k ω).mpr hk)

/-- Bounded-domain left Helmholtz DtN symbol `\sigma_2^l` at `X_2^l`. -/
noncomputable def helmholtzDtNLeft (k ω : ℝ) (p_l : ℂ) (X2l : ℝ) : ℂ :=
  ODE.robinOscillatoryDtNLeft (helmholtzMu k ω) p_l X2l
/-- Explicit defining formula for `helmholtzDtNLeft`. -/
theorem helmholtzDtNLeft_def (k ω : ℝ) (p_l : ℂ) (X2l : ℝ) :
    helmholtzDtNLeft k ω p_l X2l = ODE.robinOscillatoryDtNLeft (helmholtzMu k ω) p_l X2l := rfl
@[simp, grind =] theorem helmholtzDtNLeft_zero {k ω : ℝ} (hk : k ^ 2 ≠ ω ^ 2) (p_l : ℂ) :
    helmholtzDtNLeft k ω p_l 0 = p_l :=
  ODE.robinOscillatoryDtNLeft_zero ((helmholtzMu_ne_zero_iff k ω).mpr hk)

/-- Classical alternating Schwarz convergence factor `\exp(-2 L \sqrt{k^2 - \omega^2})`. -/
noncomputable def helmholtzRhoClassical (k ω L : ℝ) : ℂ :=
  Complex.exp (-2 * (L : ℂ) * Complex.sqrt ((k ^ 2 - ω ^ 2 : ℝ) : ℂ))
/-- Explicit defining formula for `helmholtzRhoClassical`. -/
theorem helmholtzRhoClassical_def (k ω L : ℝ) :
    helmholtzRhoClassical k ω L =
      Complex.exp (-2 * (L : ℂ) * Complex.sqrt ((k ^ 2 - ω ^ 2 : ℝ) : ℂ)) := rfl
@[simp, grind =] theorem helmholtzRhoClassical_zero_overlap (k ω : ℝ) :
    helmholtzRhoClassical k ω 0 = 1 := by simp [helmholtzRhoClassical]
@[simp, grind =] theorem helmholtzRhoClassical_neg_left (k ω L : ℝ) :
    helmholtzRhoClassical (-k) ω L = helmholtzRhoClassical k ω L := by simp [helmholtzRhoClassical]

/-! ### 2. Helmholtz ODE, Transmission Factors, DtN Symbols, and Classical Limit -/

/-- Exact second derivative of `helmholtzModeLeft` (`(\partial_{xx} + \omega^2 - k^2) u = 0`). -/
theorem hasDerivAt_helmholtzModeLeft_deriv (k ω : ℝ) (p_l : ℂ) (x : ℝ) :
    HasDerivAt (deriv (helmholtzModeLeft k ω p_l))
      (-((ω ^ 2 - k ^ 2 : ℝ) : ℂ) * helmholtzModeLeft k ω p_l x) x := by
  have h := ODE.hasDerivAt_robinOscillatoryLeft_deriv (helmholtzMu k ω) p_l x
  rwa [helmholtzMu_sq] at h

/-- Pointwise Helmholtz ODE `(\partial_{xx} + \omega^2 - k^2) \hat{e}_1(x) = 0`. -/
theorem helmholtzModeLeft_ode (k ω : ℝ) (p_l : ℂ) (x : ℝ) :
    deriv (deriv (helmholtzModeLeft k ω p_l)) x +
      ((ω ^ 2 - k ^ 2 : ℝ) : ℂ) * helmholtzModeLeft k ω p_l x = 0 := by
  rw [(hasDerivAt_helmholtzModeLeft_deriv k ω p_l x).deriv]; ring

/-- Exact second derivative of `helmholtzModeRight` (`(\partial_{xx} + \omega^2 - k^2) u = 0`). -/
theorem hasDerivAt_helmholtzModeRight_deriv (k ω : ℝ) (p_r : ℂ) (x : ℝ) :
    HasDerivAt (deriv (helmholtzModeRight k ω p_r))
      (-((ω ^ 2 - k ^ 2 : ℝ) : ℂ) * helmholtzModeRight k ω p_r x) x := by
  have h := ODE.hasDerivAt_robinOscillatoryRight_deriv (helmholtzMu k ω) p_r x
  rwa [helmholtzMu_sq] at h

/-- Pointwise Helmholtz ODE `(\partial_{xx} + \omega^2 - k^2) \hat{e}_2(x) = 0`. -/
theorem helmholtzModeRight_ode (k ω : ℝ) (p_r : ℂ) (x : ℝ) :
    deriv (deriv (helmholtzModeRight k ω p_r)) x +
      ((ω ^ 2 - k ^ 2 : ℝ) : ℂ) * helmholtzModeRight k ω p_r x = 0 := by
  rw [(hasDerivAt_helmholtzModeRight_deriv k ω p_r x).deriv]; ring

/-- Outer left Robin boundary condition `-\hat{e}_1'(0) + p_l \hat{e}_1(0) = 0`. -/
theorem helmholtzModeLeft_outer_bc (k ω : ℝ) (p_l : ℂ) :
    -deriv (helmholtzModeLeft k ω p_l) 0 + p_l * helmholtzModeLeft k ω p_l 0 = 0 :=
  ODE.robinOscillatoryLeft_outer_bc (helmholtzMu k ω) p_l

/-- Outer right Robin boundary condition `\hat{e}_2'(1) + p_r \hat{e}_2(1) = 0`. -/
theorem helmholtzModeRight_outer_bc (k ω : ℝ) (p_r : ℂ) :
    deriv (helmholtzModeRight k ω p_r) 1 + p_r * helmholtzModeRight k ω p_r 1 = 0 :=
  ODE.robinOscillatoryRight_outer_bc (helmholtzMu k ω) p_r

/-- Right-interface Helmholtz Robin transmission determines `A_1 = \rho_1 A_2`. -/
theorem helmholtz_transmission_left_eq {k ω X1r : ℝ} {p_l p_r σ1r A1 A2 : ℂ}
    (htr : deriv (fun x ↦ A1 * helmholtzModeLeft k ω p_l x) X1r +
        σ1r * (A1 * helmholtzModeLeft k ω p_l X1r) =
      deriv (fun x ↦ A2 * helmholtzModeRight k ω p_r x) X1r +
        σ1r * (A2 * helmholtzModeRight k ω p_r X1r))
    (hden : (((k ^ 2 - ω ^ 2 : ℝ) : ℂ) + σ1r * p_l) * Complex.sin (helmholtzMu k ω * (X1r : ℂ)) +
        Complex.cos (helmholtzMu k ω * (X1r : ℂ)) * helmholtzMu k ω * (p_l + σ1r) ≠ 0) :
    A1 = helmholtzRho1 k ω p_l p_r σ1r X1r * A2 :=
  ODE.robinOscillatory_transmission_left_eq htr <| by
    rwa [helmholtzMu_sq, show -((ω ^ 2 - k ^ 2 : ℝ) : ℂ) = ((k ^ 2 - ω ^ 2 : ℝ) : ℂ) by
      push_cast; ring]

/-- Left-interface Helmholtz Robin transmission determines `A_2 = \rho_2 A_1`. -/
theorem helmholtz_transmission_right_eq {k ω X2l : ℝ} {p_l p_r σ2l A1 A2 : ℂ}
    (htr : -deriv (fun x ↦ A2 * helmholtzModeRight k ω p_r x) X2l +
        σ2l * (A2 * helmholtzModeRight k ω p_r X2l) =
      -deriv (fun x ↦ A1 * helmholtzModeLeft k ω p_l x) X2l +
        σ2l * (A1 * helmholtzModeLeft k ω p_l X2l))
    (hden : (((k ^ 2 - ω ^ 2 : ℝ) : ℂ) + σ2l * p_r) *
          Complex.sin (helmholtzMu k ω * ((X2l - 1 : ℝ) : ℂ)) -
        Complex.cos (helmholtzMu k ω * ((X2l - 1 : ℝ) : ℂ)) * helmholtzMu k ω *
          (p_r + σ2l) ≠ 0) :
    A2 = helmholtzRho2 k ω p_l p_r σ2l X2l * A1 :=
  ODE.robinOscillatory_transmission_right_eq htr <| by
    rwa [helmholtzMu_sq, show -((ω ^ 2 - k ^ 2 : ℝ) : ℂ) = ((k ^ 2 - ω ^ 2 : ℝ) : ℂ) by
      push_cast; ring]

/-- Evanescent regime (`\omega^2 \le k^2`): `helmholtzModeLeft` becomes hyperbolic. -/
theorem helmholtzModeLeft_evanescent {k ω p_l x : ℝ} (hk : ω ^ 2 ≤ k ^ 2) :
    helmholtzModeLeft k ω (p_l : ℂ) x =
      Complex.I * (ODE.robinDiffusiveLeft (Real.sqrt (k ^ 2 - ω ^ 2)) p_l x : ℂ) := by
  rw [helmholtzModeLeft_def, helmholtzMu_of_ge hk, ODE.robinOscillatoryLeft_I_mul]

/-- Evanescent regime (`\omega^2 \le k^2`): `helmholtzModeRight` becomes hyperbolic. -/
theorem helmholtzModeRight_evanescent {k ω p_r x : ℝ} (hk : ω ^ 2 ≤ k ^ 2) :
    helmholtzModeRight k ω (p_r : ℂ) x =
      Complex.I * (ODE.robinDiffusiveRight (Real.sqrt (k ^ 2 - ω ^ 2)) p_r x : ℂ) := by
  rw [helmholtzModeRight_def, helmholtzMu_of_ge hk, ODE.robinOscillatoryRight_I_mul]

/-- Evanescent regime (`\omega^2 \le k^2`): `helmholtzRho1` reduces to `ODE.robinDiffusiveRho1`. -/
theorem helmholtzRho1_evanescent {k ω p_l p_r σ1r X1r : ℝ} (hk : ω ^ 2 ≤ k ^ 2) :
    helmholtzRho1 k ω (p_l : ℂ) (p_r : ℂ) (σ1r : ℂ) X1r =
      (ODE.robinDiffusiveRho1 (Real.sqrt (k ^ 2 - ω ^ 2)) p_l p_r σ1r X1r : ℂ) := by
  rw [helmholtzRho1_def, helmholtzMu_of_ge hk, ODE.robinOscillatoryRho1_I_mul]

/-- Evanescent regime (`\omega^2 \le k^2`): `helmholtzRho2` reduces to `ODE.robinDiffusiveRho2`. -/
theorem helmholtzRho2_evanescent {k ω p_l p_r σ2l X2l : ℝ} (hk : ω ^ 2 ≤ k ^ 2) :
    helmholtzRho2 k ω (p_l : ℂ) (p_r : ℂ) (σ2l : ℂ) X2l =
      (ODE.robinDiffusiveRho2 (Real.sqrt (k ^ 2 - ω ^ 2)) p_l p_r σ2l X2l : ℂ) := by
  rw [helmholtzRho2_def, helmholtzMu_of_ge hk, ODE.robinOscillatoryRho2_I_mul]

/-- Transparent outer boundary specialization (`p_l = p_r = \vartheta I \mu`): collapses to
`helmholtzRhoUnbounded` with overlap `L = X_1^r - X_2^l`. -/
theorem helmholtzRho_transparent {k ω X1r X2l : ℝ} {σ1r σ2l : ℂ} (hk : k ^ 2 ≠ ω ^ 2)
    (h1 : helmholtzSign k ω * Complex.I * helmholtzMu k ω + σ1r ≠ 0)
    (h2 : helmholtzSign k ω * Complex.I * helmholtzMu k ω + σ2l ≠ 0) :
    helmholtzRho k ω (helmholtzSign k ω * Complex.I * helmholtzMu k ω)
        (helmholtzSign k ω * Complex.I * helmholtzMu k ω) σ1r σ2l X1r X2l =
      helmholtzRhoUnbounded k ω σ1r σ2l (X1r - X2l) := by
  rw [helmholtzRho_def, helmholtzRho1_def, helmholtzRho2_def,
    ODE.robinOscillatoryRho1_mul_rho2_transparent (helmholtzSign_sq k ω)
      ((helmholtzMu_ne_zero_iff k ω).mpr hk) h1 h2, helmholtzRhoUnbounded_def,
    show -2 * helmholtzSign k ω * Complex.I * helmholtzMu k ω * ((X1r - X2l : ℝ) : ℂ) =
      -2 * ((X1r - X2l : ℝ) : ℂ) * Complex.sqrt ((k ^ 2 - ω ^ 2 : ℝ) : ℂ) by
        rw [← helmholtzSign_mul_I_mul_mu k ω]; ring]
  ring

/-- Optimal Schwarz vanishing on the unbounded domain when `\sigma_1^r = \vartheta I \mu`, guarded
by non-resonance `k^2 ≠ ω^2` and nonvanishing denominator `\vartheta I \mu + \sigma_2^l ≠ 0`. -/
theorem helmholtzRhoUnbounded_eq_zero_right {k ω : ℝ} {σ2l : ℂ}
    (hk : k ^ 2 ≠ ω ^ 2)
    (hden : helmholtzSign k ω * Complex.I * helmholtzMu k ω + σ2l ≠ 0) (L : ℝ) :
    helmholtzRhoUnbounded k ω (helmholtzSign k ω * Complex.I * helmholtzMu k ω) σ2l L = 0 := by
  have h1 : helmholtzSign k ω * Complex.I * helmholtzMu k ω +
      helmholtzSign k ω * Complex.I * helmholtzMu k ω ≠ 0 := by
    have hμ : helmholtzMu k ω ≠ 0 := (helmholtzMu_ne_zero_iff k ω).mpr hk
    have hϑ : helmholtzSign k ω ≠ 0 := fun h0 ↦ by
      have hsq := helmholtzSign_sq k ω; rw [h0] at hsq; norm_num at hsq
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero hϑ Complex.I_ne_zero) hμ)
  rw [helmholtzRhoUnbounded_def]; field_simp [h1, hden]; ring

/-- Optimal Schwarz vanishing on the unbounded domain when `\sigma_2^l = \vartheta I \mu`, guarded
by non-resonance `k^2 ≠ ω^2` and nonvanishing denominator `\vartheta I \mu + \sigma_1^r ≠ 0`. -/
theorem helmholtzRhoUnbounded_eq_zero_left {k ω : ℝ} {σ1r : ℂ}
    (hk : k ^ 2 ≠ ω ^ 2)
    (hden : helmholtzSign k ω * Complex.I * helmholtzMu k ω + σ1r ≠ 0) (L : ℝ) :
    helmholtzRhoUnbounded k ω σ1r (helmholtzSign k ω * Complex.I * helmholtzMu k ω) L = 0 := by
  have h2 : helmholtzSign k ω * Complex.I * helmholtzMu k ω +
      helmholtzSign k ω * Complex.I * helmholtzMu k ω ≠ 0 := by
    have hμ : helmholtzMu k ω ≠ 0 := (helmholtzMu_ne_zero_iff k ω).mpr hk
    have hϑ : helmholtzSign k ω ≠ 0 := fun h0 ↦ by
      have hsq := helmholtzSign_sq k ω; rw [h0] at hsq; norm_num at hsq
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero hϑ Complex.I_ne_zero) hμ)
  rw [helmholtzRhoUnbounded_def]; field_simp [hden, h2]; ring

/-- Exact vanishing of `helmholtzRho1` at the bounded-domain right Helmholtz DtN symbol, guarded by
nonvanishing cosine, DtN, and transmission denominators. -/
theorem helmholtzRho1_eq_zero_of_dtN {k ω X1r : ℝ} {p_l p_r : ℂ}
    (hcos : Complex.cos (helmholtzMu k ω * ((X1r - 1 : ℝ) : ℂ)) ≠ 0)
    (hdtn : Complex.tan (helmholtzMu k ω * ((X1r - 1 : ℝ) : ℂ)) * p_r - helmholtzMu k ω ≠ 0)
    (hden : (-(helmholtzMu k ω) ^ 2 + helmholtzDtNRight k ω p_r X1r * p_l) *
        Complex.sin (helmholtzMu k ω * (X1r : ℂ)) +
      Complex.cos (helmholtzMu k ω * (X1r : ℂ)) * helmholtzMu k ω *
        (p_l + helmholtzDtNRight k ω p_r X1r) ≠ 0) :
    helmholtzRho1 k ω p_l p_r (helmholtzDtNRight k ω p_r X1r) X1r = 0 :=
  ODE.robinOscillatoryRho1_eq_zero_of_dtN hcos hdtn hden

/-- Exact vanishing of `helmholtzRho2` at the bounded-domain left Helmholtz DtN symbol, guarded by
nonvanishing cosine, DtN, and transmission denominators. -/
theorem helmholtzRho2_eq_zero_of_dtN {k ω X2l : ℝ} {p_l p_r : ℂ}
    (hcos : Complex.cos (helmholtzMu k ω * (X2l : ℂ)) ≠ 0)
    (hdtn : Complex.tan (helmholtzMu k ω * (X2l : ℂ)) * p_l + helmholtzMu k ω ≠ 0)
    (hden : (-(helmholtzMu k ω) ^ 2 + helmholtzDtNLeft k ω p_l X2l * p_r) *
        Complex.sin (helmholtzMu k ω * ((X2l - 1 : ℝ) : ℂ)) -
      Complex.cos (helmholtzMu k ω * ((X2l - 1 : ℝ) : ℂ)) * helmholtzMu k ω *
        (p_r + helmholtzDtNLeft k ω p_l X2l) ≠ 0) :
    helmholtzRho2 k ω p_l p_r (helmholtzDtNLeft k ω p_l X2l) X2l = 0 :=
  ODE.robinOscillatoryRho2_eq_zero_of_dtN hcos hdtn hden

/-- Bounded-domain right DtN symbol equals `-\hat{e}_2'(X_1^r) / \hat{e}_2(X_1^r)`. -/
theorem helmholtzDtNRight_eq_neg_deriv_div {k ω X1r : ℝ} {p_r : ℂ}
    (hcos : Complex.cos (helmholtzMu k ω * ((X1r - 1 : ℝ) : ℂ)) ≠ 0)
    (hu : helmholtzModeRight k ω p_r X1r ≠ 0) :
    helmholtzDtNRight k ω p_r X1r =
      -deriv (helmholtzModeRight k ω p_r) X1r / helmholtzModeRight k ω p_r X1r :=
  ODE.robinOscillatoryDtNRight_eq_neg_deriv_div hcos hu

/-- Bounded-domain left DtN symbol equals `\hat{e}_1'(X_2^l) / \hat{e}_1(X_2^l)`. -/
theorem helmholtzDtNLeft_eq_deriv_div {k ω X2l : ℝ} {p_l : ℂ}
    (hcos : Complex.cos (helmholtzMu k ω * (X2l : ℂ)) ≠ 0)
    (hu : helmholtzModeLeft k ω p_l X2l ≠ 0) :
    helmholtzDtNLeft k ω p_l X2l =
      deriv (helmholtzModeLeft k ω p_l) X2l / helmholtzModeLeft k ω p_l X2l :=
  ODE.robinOscillatoryDtNLeft_eq_deriv_div hcos hu

private lemma tendsto_real_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have hform : ∀ x : ℝ, Real.tanh x = (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)) :=
    fun x ↦ by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
        div_eq_div_iff (by positivity) (by positivity)]
      have hmul : Real.exp (-2 * x) * Real.exp x = Real.exp (-x) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination hmul
  have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp (-2 * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
  have h := (tendsto_const_nhds (x := (1 : ℝ)).sub hexp0).div
    (tendsto_const_nhds (x := (1 : ℝ)).add hexp0) (by norm_num : (1 : ℝ) + 0 ≠ 0)
  rw [sub_zero, add_zero, div_one] at h; exact h.congr fun x ↦ (hform x).symm

private lemma tendsto_sqrt_sq_sub_atTop (ω : ℝ) :
    Tendsto (fun k : ℝ ↦ Real.sqrt (k ^ 2 - ω ^ 2)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp
    (by simpa [sub_eq_add_neg] using (tendsto_pow_atTop two_ne_zero).atTop_add tendsto_const_nhds)

private lemma tendsto_complex_div_ofReal {f : ℝ → ℝ} (c : ℂ) (hf : Tendsto f atTop atTop) :
    Tendsto (fun x : ℝ ↦ c / (f x : ℂ)) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun x : ℝ ↦ ‖(f x : ℂ)‖) atTop atTop :=
    hf.congr' <| by filter_upwards [hf.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
                    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hx)]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    ((tendsto_const_nhds (x := ‖c‖).div_atTop hnorm).congr fun x ↦ (norm_div c (f x : ℂ)).symm)

private lemma complex_tan_I_mul_ofReal (r : ℝ) :
    Complex.tan (Complex.I * (r : ℂ)) = Complex.I * (Real.tanh r : ℂ) := by
  rw [mul_comm Complex.I (r : ℂ), Complex.tan_eq_sin_div_cos, Complex.sin_mul_I, Complex.cos_mul_I,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div]
  ring

private lemma dtN_ratio_evanescent (s : ℝ) (hs : s ≠ 0) (p : ℂ) (t : ℝ) (σ : ℂ) :
    (Complex.I * (s : ℂ) * (-(Complex.I * (t : ℂ)) * (Complex.I * (s : ℂ)) + σ * p) /
      (Complex.I * (t : ℂ) * p + σ * (Complex.I * (s : ℂ)))) / (s : ℂ) =
    ((t : ℂ) + σ * (p / (s : ℂ))) / ((t : ℂ) * (p / (s : ℂ)) + σ) := by
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hnum : Complex.I * (s : ℂ) * (-(Complex.I * (t : ℂ)) * (Complex.I * (s : ℂ)) + σ * p) =
      Complex.I * (s : ℂ) ^ 2 * ((t : ℂ) + σ * (p / (s : ℂ))) := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc Complex.I * (s : ℂ) * (-(Complex.I * (t : ℂ)) * (Complex.I * (s : ℂ)) + σ * p)
        = -(Complex.I * Complex.I ^ 2 * (s : ℂ) ^ 2 * (t : ℂ)) +
            Complex.I * (s : ℂ) * σ * p := by ring
      _ = Complex.I * (s : ℂ) ^ 2 * (t : ℂ) +
            Complex.I * (s : ℂ) * σ * ((s : ℂ) * (p / (s : ℂ))) := by
          rw [hI2, mul_div_cancel₀ _ hs0]; ring
      _ = Complex.I * (s : ℂ) ^ 2 * ((t : ℂ) + σ * (p / (s : ℂ))) := by ring
  have hden : Complex.I * (t : ℂ) * p + σ * (Complex.I * (s : ℂ)) =
      Complex.I * (s : ℂ) * ((t : ℂ) * (p / (s : ℂ)) + σ) := by field_simp [hs0]
  rw [hnum, hden]
  by_cases h0 : (t : ℂ) * (p / (s : ℂ)) + σ = 0
  · rw [h0]; simp
  · field_simp [hs0, h0, Complex.I_ne_zero]

/-- High-frequency evanescent asymptotic `\sigma_1^r(k) / \sqrt{k^2 - \omega^2} \to 1` as
`k \to \infty` for every `X_1^r < 1` and arbitrary complex `p_r`. -/
theorem tendsto_helmholtzDtNRight_div (ω : ℝ) (p_r : ℂ) {X1r : ℝ} (hX : X1r < 1) :
    Tendsto (fun k : ℝ ↦ helmholtzDtNRight k ω p_r X1r / (Real.sqrt (k ^ 2 - ω ^ 2) : ℂ))
      atTop (𝓝 1) := by
  have hs_top := tendsto_sqrt_sq_sub_atTop ω
  have hbot : Tendsto Real.tanh atBot (𝓝 (-1)) :=
    ((tendsto_real_tanh_atTop.comp tendsto_neg_atBot_atTop).neg).congr fun x ↦ by
      simp [Real.tanh_neg]
  have ht : Tendsto (fun k : ℝ ↦ (Real.tanh (Real.sqrt (k ^ 2 - ω ^ 2) * (X1r - 1)) : ℂ))
      atTop (𝓝 (-1)) := by
    have h := (Complex.continuous_ofReal.tendsto (-1)).comp
      (hbot.comp (hs_top.atTop_mul_const_of_neg (sub_neg.mpr hX)))
    rwa [Complex.ofReal_neg, Complex.ofReal_one] at h
  have hinv := tendsto_complex_div_ofReal p_r hs_top
  have hlim := (ht.add (hinv.const_mul (-1 : ℂ))).div
    ((ht.mul hinv).add (tendsto_const_nhds (x := (-1 : ℂ)))) (by norm_num : (-1 : ℂ) * 0 + -1 ≠ 0)
  rw [show ((-1 : ℂ) + -1 * 0) / ((-1 : ℂ) * 0 + -1) = 1 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop |ω|] with k hk
  have hsq : ω ^ 2 < k ^ 2 := by
    nlinarith [lt_of_lt_of_le hk (le_abs_self k), sq_abs ω, sq_abs k, abs_nonneg ω, abs_nonneg k]
  set s := Real.sqrt (k ^ 2 - ω ^ 2)
  have hd := dtN_ratio_evanescent s (ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr hsq))) p_r
    (Real.tanh (s * (X1r - 1))) (-1)
  rw [helmholtzDtNRight_def, ODE.robinOscillatoryDtNRight_def, helmholtzMu_of_ge (le_of_lt hsq),
    show Complex.I * (s : ℂ) * ((X1r - 1 : ℝ) : ℂ) = Complex.I * ((s * (X1r - 1) : ℝ) : ℂ) by
      push_cast; ring, complex_tan_I_mul_ofReal]
  simpa only [Pi.div_apply, neg_one_mul, ← sub_eq_add_neg] using hd.symm

/-- High-frequency evanescent asymptotic `\sigma_2^l(k) / \sqrt{k^2 - \omega^2} \to 1` as
`k \to \infty` for every `0 < X_2^l` and arbitrary complex `p_l`. -/
theorem tendsto_helmholtzDtNLeft_div (ω : ℝ) (p_l : ℂ) {X2l : ℝ} (hX : 0 < X2l) :
    Tendsto (fun k : ℝ ↦ helmholtzDtNLeft k ω p_l X2l / (Real.sqrt (k ^ 2 - ω ^ 2) : ℂ))
      atTop (𝓝 1) := by
  have hs_top := tendsto_sqrt_sq_sub_atTop ω
  have ht : Tendsto (fun k : ℝ ↦ (Real.tanh (Real.sqrt (k ^ 2 - ω ^ 2) * X2l) : ℂ))
      atTop (𝓝 1) := by
    have h := (Complex.continuous_ofReal.tendsto 1).comp
      (tendsto_real_tanh_atTop.comp (hs_top.atTop_mul_const hX))
    rwa [Complex.ofReal_one] at h
  have hinv := tendsto_complex_div_ofReal p_l hs_top
  have hlim := (ht.add (hinv.const_mul (1 : ℂ))).div
    ((ht.mul hinv).add (tendsto_const_nhds (x := (1 : ℂ)))) (by norm_num : (1 : ℂ) * 0 + 1 ≠ 0)
  rw [show ((1 : ℂ) + 1 * 0) / ((1 : ℂ) * 0 + 1) = 1 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop |ω|] with k hk
  have hsq : ω ^ 2 < k ^ 2 := by
    nlinarith [lt_of_lt_of_le hk (le_abs_self k), sq_abs ω, sq_abs k, abs_nonneg ω, abs_nonneg k]
  set s := Real.sqrt (k ^ 2 - ω ^ 2)
  have hd := dtN_ratio_evanescent s (ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr hsq))) p_l
    (Real.tanh (s * X2l)) 1
  rw [helmholtzDtNLeft_def, ODE.robinOscillatoryDtNLeft_def, helmholtzMu_of_ge (le_of_lt hsq),
    show Complex.I * (s : ℂ) * (X2l : ℂ) = Complex.I * ((s * X2l : ℝ) : ℂ) by push_cast; ring,
    complex_tan_I_mul_ofReal]
  simpa only [Pi.div_apply, one_mul] using hd.symm

/-- Classical Dirichlet limit (`p \to \infty`) of the unbounded Helmholtz convergence factor. -/
theorem tendsto_helmholtzRhoUnbounded_dirichlet (k ω L : ℝ) :
    Tendsto (fun p : ℝ ↦ helmholtzRhoUnbounded k ω (p : ℂ) (p : ℂ) L)
      atTop (𝓝 (helmholtzRhoClassical k ω L)) := by
  set z : ℂ := helmholtzSign k ω * Complex.I * helmholtzMu k ω
  have hinv := tendsto_complex_div_ofReal z tendsto_id
  have hfrac : Tendsto (fun p : ℝ ↦ (z - (p : ℂ)) / (z + (p : ℂ))) atTop (𝓝 (-1)) := by
    have hlim := (hinv.sub (tendsto_const_nhds (x := (1 : ℂ)))).div
      (hinv.add (tendsto_const_nhds (x := (1 : ℂ)))) (by norm_num : (0 : ℂ) + 1 ≠ 0)
    rw [show ((0 : ℂ) - 1) / ((0 : ℂ) + 1) = -1 by norm_num] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 ‖z‖)] with p hp
    have hp_pos : 0 < p := lt_of_le_of_lt (le_max_left _ _) hp
    have hp0 : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp_pos)
    have hzp : z + (p : ℂ) ≠ 0 := fun h0 ↦ by
      have h1 : ‖z‖ = ‖(p : ℂ)‖ := by
        rw [show z = -(p : ℂ) from eq_neg_of_add_eq_zero_left h0, norm_neg]
      rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hp_pos)] at h1
      linarith [lt_of_le_of_lt (le_max_right _ _) hp]
    simp only [Pi.div_apply, id_eq]; field_simp [hp0, hzp]
  simpa only [helmholtzRhoUnbounded_def, helmholtzRhoClassical_def, neg_mul, neg_neg, one_mul] using
    (hfrac.mul hfrac).mul_const (helmholtzRhoClassical k ω L)

/-- Modulus of `helmholtzRhoClassical` for evanescent modes `\omega^2 \le k^2`. -/
theorem norm_helmholtzRhoClassical_evanescent {k ω L : ℝ} (hk : ω ^ 2 ≤ k ^ 2) :
    ‖helmholtzRhoClassical k ω L‖ = Real.exp (-2 * L * Real.sqrt (k ^ 2 - ω ^ 2)) := by
  rw [helmholtzRhoClassical_def, complex_sqrt_ofReal_of_nonneg (sub_nonneg.mpr hk),
    show -2 * (L : ℂ) * (Real.sqrt (k ^ 2 - ω ^ 2) : ℂ) =
      ((-2 * L * Real.sqrt (k ^ 2 - ω ^ 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]

/-- Classical alternating Schwarz contracts strictly for all evanescent modes (`L > 0`). -/
theorem norm_helmholtzRhoClassical_lt_one {k ω L : ℝ} (hk : ω ^ 2 < k ^ 2) (hL : 0 < L) :
    ‖helmholtzRhoClassical k ω L‖ < 1 := by
  rw [norm_helmholtzRhoClassical_evanescent (le_of_lt hk), Real.exp_lt_one_iff]
  nlinarith [Real.sqrt_pos.mpr (sub_pos.mpr hk)]

/-- Classical alternating Schwarz stagnates (`|\rho_{\mathrm{cl}}| = 1`) for `k^2 \le \omega^2`. -/
theorem norm_helmholtzRhoClassical_propagating {k ω L : ℝ} (hk : k ^ 2 ≤ ω ^ 2) :
    ‖helmholtzRhoClassical k ω L‖ = 1 := by
  rw [helmholtzRhoClassical_def, complex_sqrt_ofReal_of_nonpos (sub_nonpos.mpr hk), neg_sub,
    show -2 * (L : ℂ) * (Complex.I * (Real.sqrt (ω ^ 2 - k ^ 2) : ℂ)) =
      ((-2 * L * Real.sqrt (ω ^ 2 - k ^ 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Unbounded Taylor-0 transmission (`\sigma_1^r = \sigma_2^l = I \omega`) vanishes at `k = 0`. -/
theorem helmholtzRhoUnbounded_taylor0_zero {ω : ℝ} (hω : 0 < ω) (L : ℝ) :
    helmholtzRhoUnbounded 0 ω (Complex.I * (ω : ℂ)) (Complex.I * (ω : ℂ)) L = 0 := by
  rw [helmholtzRhoUnbounded_def, helmholtzSign_of_lt (by nlinarith), one_mul,
    helmholtzMu_zero (le_of_lt hω), sub_self, zero_div, zero_mul, zero_mul]

/-- Unbounded Taylor-0 convergence factor at resonance `k = \omega` (`\omega \ne 0`) equals `1`. -/
theorem helmholtzRhoUnbounded_taylor0_resonance {ω : ℝ} (hω : ω ≠ 0) (L : ℝ) :
    helmholtzRhoUnbounded ω ω (Complex.I * (ω : ℂ)) (Complex.I * (ω : ℂ)) L = 1 := by
  have hIω : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  rw [helmholtzRhoUnbounded_def, helmholtzMu_self, mul_zero, zero_sub, zero_add, sub_self,
    Complex.ofReal_zero, Complex.sqrt_zero, mul_zero, Complex.exp_zero, mul_one, neg_div,
    div_self hIω]; norm_num

/-- Modulus of the unbounded Taylor-0 convergence factor at resonance `k = \omega` equals `1`. -/
theorem norm_helmholtzRhoUnbounded_taylor0_resonance {ω : ℝ} (hω : ω ≠ 0) (L : ℝ) :
    ‖helmholtzRhoUnbounded ω ω (Complex.I * (ω : ℂ)) (Complex.I * (ω : ℂ)) L‖ = 1 := by
  rw [helmholtzRhoUnbounded_taylor0_resonance hω L, norm_one]

/-- Quadratic Taylor-0 error bound around `k = 0`:
`\|\vartheta I \sqrt{\omega^2 - k^2} - I \omega\| \le k^2 / \omega` for `k^2 < \omega^2`. -/
theorem norm_helmholtzSymbol_sub_taylor0_le {k ω : ℝ} (hω : 0 < ω) (hk : k ^ 2 < ω ^ 2) :
    ‖helmholtzSign k ω * Complex.I * helmholtzMu k ω - Complex.I * (ω : ℂ)‖ ≤ k ^ 2 / ω := by
  rw [helmholtzSign_of_lt hk, one_mul, helmholtzMu_of_le (le_of_lt hk),
    show Complex.I * (Real.sqrt (ω ^ 2 - k ^ 2) : ℂ) - Complex.I * (ω : ℂ) =
      Complex.I * ((Real.sqrt (ω ^ 2 - k ^ 2) - ω : ℝ) : ℂ) by push_cast; ring,
    norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hpos : 0 < Real.sqrt (ω ^ 2 - k ^ 2) + ω := by linarith [Real.sqrt_nonneg (ω ^ 2 - k ^ 2)]
  have hid : Real.sqrt (ω ^ 2 - k ^ 2) - ω = -(k ^ 2) / (Real.sqrt (ω ^ 2 - k ^ 2) + ω) := by
    rw [eq_div_iff (ne_of_gt hpos)]; linear_combination Real.sq_sqrt (sub_nonneg.mpr (le_of_lt hk))
  rw [hid, abs_div, abs_neg, abs_of_nonneg (sq_nonneg k), abs_of_pos hpos]
  exact div_le_div_of_nonneg_left (sq_nonneg k) hω (by linarith [Real.sqrt_nonneg (ω ^ 2 - k ^ 2)])

/-- Bounded-domain right DtN symbol at `k = 0` with `p_r = I \omega` equals `I \omega` away from
tangent poles `cos (\omega (X1r - 1)) ≠ 0`. -/
theorem helmholtzDtNRight_zero_freq_radiation {ω : ℝ} (hω : 0 < ω) {X1r : ℝ}
    (hcos : Real.cos (ω * (X1r - 1)) ≠ 0) :
    helmholtzDtNRight 0 ω (Complex.I * (ω : ℂ)) X1r = Complex.I * (ω : ℂ) := by
  rw [helmholtzDtNRight_def, ODE.robinOscillatoryDtNRight_def, helmholtzMu_zero (le_of_lt hω),
    show (ω : ℂ) * ((X1r - 1 : ℝ) : ℂ) = ((ω * (X1r - 1) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_tan, Real.tan_eq_sin_div_cos, Complex.ofReal_div]
  have hc : (Real.cos (ω * (X1r - 1)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  have hden : ((Real.sin (ω * (X1r - 1)) : ℂ) / (Real.cos (ω * (X1r - 1)) : ℂ)) *
      (Complex.I * (ω : ℂ)) - (ω : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congr_arg Complex.re h0
    simp only [Complex.sub_re, Complex.mul_re, ← Complex.ofReal_div, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, mul_zero, sub_zero,
      zero_mul] at hre
    linarith
  rw [div_eq_iff hden]; field_simp [hc]; ring_nf; rw [Complex.I_sq]; ring

/-- Bounded-domain left DtN symbol at `k = 0` with `p_l = I \omega` equals `I \omega` away from
tangent poles `cos (\omega X2l) ≠ 0`. -/
theorem helmholtzDtNLeft_zero_freq_radiation {ω : ℝ} (hω : 0 < ω) {X2l : ℝ}
    (hcos : Real.cos (ω * X2l) ≠ 0) :
    helmholtzDtNLeft 0 ω (Complex.I * (ω : ℂ)) X2l = Complex.I * (ω : ℂ) := by
  rw [helmholtzDtNLeft_def, ODE.robinOscillatoryDtNLeft_def, helmholtzMu_zero (le_of_lt hω),
    show (ω : ℂ) * (X2l : ℂ) = ((ω * X2l : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_tan, Real.tan_eq_sin_div_cos, Complex.ofReal_div]
  have hc : (Real.cos (ω * X2l) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  have hden : ((Real.sin (ω * X2l) : ℂ) / (Real.cos (ω * X2l) : ℂ)) *
      (Complex.I * (ω : ℂ)) + (ω : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congr_arg Complex.re h0
    simp only [Complex.add_re, Complex.mul_re, ← Complex.ofReal_div, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, mul_zero, sub_zero,
      zero_mul] at hre
    linarith
  rw [div_eq_iff hden]; field_simp [hc]; ring_nf; rw [Complex.I_sq]; ring

/-! ### 3. Symmetric Bounded Radiation Helmholtz with Taylor-0 Transmission -/

/-- Symmetric Helmholtz convergence factor with outer radiation `p_l = p_r = I \omega` and
Taylor-0 transmission `\sigma_1^r = \sigma_2^l = I \omega`. -/
noncomputable def helmholtzTaylorRho (k ω L : ℝ) : ℂ :=
  helmholtzRho k ω (Complex.I * (ω : ℂ)) (Complex.I * (ω : ℂ))
    (Complex.I * (ω : ℂ)) (Complex.I * (ω : ℂ)) ((1 + L) / 2) ((1 - L) / 2)
/-- Explicit defining formula for `helmholtzTaylorRho`. -/
theorem helmholtzTaylorRho_def (k ω L : ℝ) :
    helmholtzTaylorRho k ω L =
      helmholtzRho k ω (Complex.I * (ω : ℂ)) (Complex.I * (ω : ℂ))
        (Complex.I * (ω : ℂ)) (Complex.I * (ω : ℂ)) ((1 + L) / 2) ((1 - L) / 2) := rfl
@[simp, grind =] theorem helmholtzTaylorRho_neg_left (k ω L : ℝ) :
    helmholtzTaylorRho (-k) ω L = helmholtzTaylorRho k ω L := by
  rw [helmholtzTaylorRho_def, helmholtzTaylorRho_def, helmholtzRho_neg_left]

/-- Evanescent supremum `\sup_{k > \omega} |\rho(k, \omega, L)|`. -/
noncomputable def helmholtzTaylorEvanSup (ω L : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ k : ℝ, ω < k ∧ r = ‖helmholtzTaylorRho k ω L‖}
/-- Explicit defining formula for `helmholtzTaylorEvanSup`. -/
theorem helmholtzTaylorEvanSup_def (ω L : ℝ) :
    helmholtzTaylorEvanSup ω L =
      sSup {r : ℝ | ∃ k : ℝ, ω < k ∧ r = ‖helmholtzTaylorRho k ω L‖} := rfl

/-- Full non-resonant supremum `\sup_{k^2 \ne \omega^2} |\rho(k, \omega, L)|`. -/
noncomputable def helmholtzTaylorSup (ω L : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ k : ℝ, k ^ 2 ≠ ω ^ 2 ∧ r = ‖helmholtzTaylorRho k ω L‖}
/-- Explicit defining formula for `helmholtzTaylorSup`. -/
theorem helmholtzTaylorSup_def (ω L : ℝ) :
    helmholtzTaylorSup ω L =
      sSup {r : ℝ | ∃ k : ℝ, k ^ 2 ≠ ω ^ 2 ∧ r = ‖helmholtzTaylorRho k ω L‖} := rfl

/-- Near-optimal evanescent decay rate `\ln(1 / L) - 2 \ln \ln(1 / L) + \ln(8 \omega^2)`. -/
noncomputable def helmholtzTaylorTestS (ω L : ℝ) : ℝ :=
  Real.log (1 / L) - 2 * Real.log (Real.log (1 / L)) + Real.log (8 * ω ^ 2)
/-- Explicit defining formula for `helmholtzTaylorTestS`. -/
theorem helmholtzTaylorTestS_def (ω L : ℝ) :
    helmholtzTaylorTestS ω L =
      Real.log (1 / L) - 2 * Real.log (Real.log (1 / L)) + Real.log (8 * ω ^ 2) := rfl

private lemma helmholtzRho1_eq_rho2_symm (k ω L : ℝ) (p σ : ℂ) :
    helmholtzRho1 k ω p p σ ((1 + L) / 2) = helmholtzRho2 k ω p p σ ((1 - L) / 2) := by
  rw [helmholtzRho1_def, helmholtzRho2_def, ODE.robinOscillatoryRho1_def,
    ODE.robinOscillatoryRho2_def]
  set μ := helmholtzMu k ω
  rw [show μ * (((1 + L) / 2 - 1 : ℝ) : ℂ) = -(μ * (((1 - L) / 2 : ℝ) : ℂ)) by push_cast; ring,
    show μ * (((1 - L) / 2 - 1 : ℝ) : ℂ) = -(μ * (((1 + L) / 2 : ℝ) : ℂ)) by push_cast; ring,
    Complex.sin_neg, Complex.cos_neg, Complex.sin_neg, Complex.cos_neg,
    show (-μ ^ 2 - σ * p) * -Complex.sin (μ * (((1 - L) / 2 : ℝ) : ℂ)) -
        Complex.cos (μ * (((1 - L) / 2 : ℝ) : ℂ)) * μ * (p - σ) =
      -(((-μ ^ 2 - σ * p) * Complex.sin (μ * (((1 - L) / 2 : ℝ) : ℂ)) +
        Complex.cos (μ * (((1 - L) / 2 : ℝ) : ℂ)) * μ * (p - σ))) by ring,
    show (-μ ^ 2 + σ * p) * -Complex.sin (μ * (((1 + L) / 2 : ℝ) : ℂ)) -
        Complex.cos (μ * (((1 + L) / 2 : ℝ) : ℂ)) * μ * (p + σ) =
      -(((-μ ^ 2 + σ * p) * Complex.sin (μ * (((1 + L) / 2 : ℝ) : ℂ)) +
        Complex.cos (μ * (((1 + L) / 2 : ℝ) : ℂ)) * μ * (p + σ))) by ring,
    neg_div, div_neg]

private lemma norm_sq_ofReal_add_I_mul (a b : ℝ) :
    ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp [pow_two]

/-- Exact closed-form modulus of `helmholtzTaylorRho` for all evanescent modes `k > \omega > 0`. -/
theorem norm_helmholtzTaylorRho_evanescent {k ω L : ℝ} (hω : 0 < ω) (hk : ω < k) :
    ‖helmholtzTaylorRho k ω L‖ =
      (k ^ 4 * Real.sinh (Real.sqrt (k ^ 2 - ω ^ 2) * (1 - L) / 2) ^ 2) /
        (k ^ 4 * Real.sinh (Real.sqrt (k ^ 2 - ω ^ 2) * (1 + L) / 2) ^ 2 +
          4 * Real.sqrt (k ^ 2 - ω ^ 2) ^ 2 * ω ^ 2) := by
  have hsq : ω ^ 2 < k ^ 2 := by nlinarith
  set s := Real.sqrt (k ^ 2 - ω ^ 2)
  have hs2 : s ^ 2 = k ^ 2 - ω ^ 2 := Real.sq_sqrt (sub_nonneg.mpr (le_of_lt hsq))
  set sha := Real.sinh (s * (1 - L) / 2); set shb := Real.sinh (s * (1 + L) / 2)
  set chb := Real.cosh (s * (1 + L) / 2)
  rw [helmholtzTaylorRho_def, helmholtzRho_def, ← helmholtzRho1_eq_rho2_symm, norm_mul, ← pow_two,
    helmholtzRho1_def, ODE.robinOscillatoryRho1_def, helmholtzMu_of_ge (le_of_lt hsq),
    show Complex.I * (s : ℂ) * (((1 + L) / 2 - 1 : ℝ) : ℂ) =
      ((-(s * (1 - L) / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show Complex.I * (s : ℂ) * (((1 + L) / 2 : ℝ) : ℂ) =
      ((s * (1 + L) / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.sin_mul_I, Complex.cos_mul_I, Complex.sin_mul_I, Complex.cos_mul_I,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh,
    Real.sinh_neg, sub_self, mul_zero, sub_zero]
  have hks_c : (s : ℂ) ^ 2 + (ω : ℂ) ^ 2 = (k : ℂ) ^ 2 := by
    exact_mod_cast (show s ^ 2 + ω ^ 2 = k ^ 2 by linarith)
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hnum : (-(Complex.I * (s : ℂ)) ^ 2 - Complex.I * (ω : ℂ) * (Complex.I * (ω : ℂ))) *
        (((-sha : ℝ) : ℂ) * Complex.I) = Complex.I * ((-(k ^ 2 * sha) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow]
    linear_combination ((s : ℂ) ^ 2 + (ω : ℂ) ^ 2) * (sha : ℂ) * Complex.I * hI2 -
      (sha : ℂ) * Complex.I * hks_c
  have hden : (-(Complex.I * (s : ℂ)) ^ 2 + Complex.I * (ω : ℂ) * (Complex.I * (ω : ℂ))) *
        ((shb : ℂ) * Complex.I) + (chb : ℂ) * (Complex.I * (s : ℂ)) *
        (Complex.I * (ω : ℂ) + Complex.I * (ω : ℂ)) =
      ((-2 * s * ω * chb : ℝ) : ℂ) + Complex.I * (((s ^ 2 - ω ^ 2) * shb : ℝ) : ℂ) := by
    simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    linear_combination ((-(s : ℂ) ^ 2 + (ω : ℂ) ^ 2) * (shb : ℂ) * Complex.I +
      2 * (s : ℂ) * (ω : ℂ) * (chb : ℂ)) * hI2
  rw [hnum, hden, norm_div, div_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, norm_sq_ofReal_add_I_mul]
  congr 1
  · ring
  · have hks : s ^ 2 + ω ^ 2 = k ^ 2 := by linarith
    linear_combination 4 * s ^ 2 * ω ^ 2 * Real.cosh_sq (s * (1 + L) / 2) +
      shb ^ 2 * (s ^ 2 + ω ^ 2 + k ^ 2) * hks

/-- Exact closed-form modulus of `helmholtzTaylorRho` for all propagating modes `|k| < \omega`. -/
theorem norm_helmholtzTaylorRho_propagating {k ω L : ℝ} (hω : 0 < ω) (hk : |k| < ω) :
    ‖helmholtzTaylorRho k ω L‖ =
      (k ^ 4 * Real.sin (Real.sqrt (ω ^ 2 - k ^ 2) * (1 - L) / 2) ^ 2) /
        (k ^ 4 * Real.sin (Real.sqrt (ω ^ 2 - k ^ 2) * (1 + L) / 2) ^ 2 +
          4 * Real.sqrt (ω ^ 2 - k ^ 2) ^ 2 * ω ^ 2) := by
  have hsq : k ^ 2 < ω ^ 2 := by nlinarith [sq_abs k, abs_nonneg k]
  set μ := Real.sqrt (ω ^ 2 - k ^ 2)
  have hμ2 : μ ^ 2 = ω ^ 2 - k ^ 2 := Real.sq_sqrt (sub_nonneg.mpr (le_of_lt hsq))
  set sa := Real.sin (μ * (1 - L) / 2); set sb := Real.sin (μ * (1 + L) / 2)
  set cb := Real.cos (μ * (1 + L) / 2)
  rw [helmholtzTaylorRho_def, helmholtzRho_def, ← helmholtzRho1_eq_rho2_symm, norm_mul, ← pow_two,
    helmholtzRho1_def, ODE.robinOscillatoryRho1_def, helmholtzMu_of_le (le_of_lt hsq),
    show (μ : ℂ) * (((1 + L) / 2 - 1 : ℝ) : ℂ) = ((-(μ * (1 - L) / 2) : ℝ) : ℂ) by
      push_cast; ring,
    show (μ : ℂ) * (((1 + L) / 2 : ℝ) : ℂ) = ((μ * (1 + L) / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_sin, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
    Real.sin_neg, sub_self, mul_zero, sub_zero]
  have hkμ_c : (ω : ℂ) ^ 2 - (μ : ℂ) ^ 2 = (k : ℂ) ^ 2 := by
    exact_mod_cast (show ω ^ 2 - μ ^ 2 = k ^ 2 by linarith)
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hnum : (-(μ : ℂ) ^ 2 - Complex.I * (ω : ℂ) * (Complex.I * (ω : ℂ))) * ((-sa : ℝ) : ℂ) =
      ((-(k ^ 2 * sa) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow]
    linear_combination (ω : ℂ) ^ 2 * (sa : ℂ) * hI2 - (sa : ℂ) * hkμ_c
  have hden : (-(μ : ℂ) ^ 2 + Complex.I * (ω : ℂ) * (Complex.I * (ω : ℂ))) * (sb : ℂ) +
      (cb : ℂ) * (μ : ℂ) * (Complex.I * (ω : ℂ) + Complex.I * (ω : ℂ)) =
      ((-(μ ^ 2 + ω ^ 2) * sb : ℝ) : ℂ) + Complex.I * ((2 * μ * ω * cb : ℝ) : ℂ) := by
    simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    linear_combination (ω : ℂ) ^ 2 * (sb : ℂ) * hI2
  rw [hnum, hden, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    norm_sq_ofReal_add_I_mul]
  congr 1
  · ring
  · have hkμ : ω ^ 2 - μ ^ 2 = k ^ 2 := by linarith
    linear_combination 4 * μ ^ 2 * ω ^ 2 * Real.cos_sq' (μ * (1 + L) / 2) +
      sb ^ 2 * (ω ^ 2 - μ ^ 2 + k ^ 2) * hkμ

/-- Strict contraction for every evanescent mode `k > \omega > 0` and overlap `0 \le L`. -/
theorem norm_helmholtzTaylorRho_evanescent_lt_one {k ω L : ℝ} (hω : 0 < ω) (hk : ω < k)
    (hL : 0 ≤ L) : ‖helmholtzTaylorRho k ω L‖ < 1 := by
  rw [norm_helmholtzTaylorRho_evanescent hω hk]
  set s := Real.sqrt (k ^ 2 - ω ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr (by nlinarith))
  rw [div_lt_one (by positivity)]
  have hsinh : |Real.sinh (s * (1 - L) / 2)| ≤ Real.sinh (s * (1 + L) / 2) :=
    abs_le.mpr ⟨by rw [← Real.sinh_neg]; exact Real.sinh_le_sinh.mpr (by nlinarith),
                Real.sinh_le_sinh.mpr (by nlinarith)⟩
  have hsinh_sq : Real.sinh (s * (1 - L) / 2) ^ 2 ≤ Real.sinh (s * (1 + L) / 2) ^ 2 := by
    nlinarith [sq_abs (Real.sinh (s * (1 - L) / 2)), abs_nonneg (Real.sinh (s * (1 - L) / 2))]
  nlinarith [mul_le_mul_of_nonneg_left hsinh_sq (by positivity : 0 ≤ k ^ 4),
    mul_pos (sq_pos_of_pos hs) (sq_pos_of_pos hω)]

private lemma tendsto_mul_div_self_zero {f : ℝ → ℝ} (hf : HasDerivAt f 1 0) (hf0 : f 0 = 0)
    (c : ℝ) : Tendsto (fun x : ℝ ↦ f (x * c) / x) (𝓝[>] 0) (𝓝 c) := by
  have h1 : Tendsto (fun x : ℝ ↦ f x / x) (𝓝[≠] 0) (𝓝 1) := by
    simpa [hf0, div_eq_inv_mul] using hf.tendsto_slope_zero
  by_cases hc : c = 0
  · subst hc; simp [hf0]
  · have hcomp : Tendsto (fun x : ℝ ↦ x * c) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by have h : Tendsto (fun x : ℝ ↦ x * c) (𝓝 0) (𝓝 (0 * c)) :=
              (tendsto_id : Tendsto (fun x : ℝ ↦ x) (𝓝 0) (𝓝 0)).mul_const c
            rw [zero_mul] at h; exact h.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with x hx; exact mul_ne_zero (ne_of_gt hx) hc)
    have h2 := (h1.comp hcomp).mul_const c; rw [one_mul] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [Function.comp_apply]; field_simp [ne_of_gt hx, hc]

/-- Two-sided resonance limit of `‖helmholtzTaylorRho k ω L‖` as `k \to \omega` (`k \ne \omega`). -/
theorem tendsto_norm_helmholtzTaylorRho_resonance {ω L : ℝ} (hω : 0 < ω) :
    Tendsto (fun k : ℝ ↦ ‖helmholtzTaylorRho k ω L‖) (𝓝[≠] ω)
      (𝓝 (ω ^ 2 * (1 - L) ^ 2 / (ω ^ 2 * (1 + L) ^ 2 + 16))) := by
  have hval : ω ^ 4 * ((1 - L) / 2) ^ 2 / (ω ^ 4 * ((1 + L) / 2) ^ 2 + 4 * ω ^ 2) =
      ω ^ 2 * (1 - L) ^ 2 / (ω ^ 2 * (1 + L) ^ 2 + 16) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]; ring
  rw [← hval, ← nhdsLT_sup_nhdsGT]
  refine tendsto_sup.mpr ⟨?_, ?_⟩
  · have hμ : Tendsto (fun k : ℝ ↦ Real.sqrt (ω ^ 2 - k ^ 2)) (𝓝[<] ω) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by have hc : Continuous (fun k : ℝ ↦ Real.sqrt (ω ^ 2 - k ^ 2)) := by fun_prop
            simpa [sub_self, Real.sqrt_zero] using (hc.tendsto ω).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT hω] with k hk hkoo
            exact Real.sqrt_pos.mpr (sub_pos.mpr (by nlinarith [hkoo.1, hkoo.2])))
    have hk4 : Tendsto (fun k : ℝ ↦ k ^ 4) (𝓝[<] ω) (𝓝 (ω ^ 4)) :=
      ((continuous_pow 4).tendsto ω).mono_left nhdsWithin_le_nhds
    have hds : HasDerivAt Real.sin 1 0 := by simpa [Real.cos_zero] using Real.hasDerivAt_sin 0
    have h1 := ((tendsto_mul_div_self_zero hds Real.sin_zero ((1 - L) / 2)).comp hμ).pow 2
    have h2 := ((tendsto_mul_div_self_zero hds Real.sin_zero ((1 + L) / 2)).comp hμ).pow 2
    have hlim := (hk4.mul h1).div ((hk4.mul h2).add (tendsto_const_nhds (x := 4 * ω ^ 2)))
      (by positivity)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT hω] with k hk hkoo
    rw [norm_helmholtzTaylorRho_propagating hω (by rw [abs_of_pos hkoo.1]; exact hk)]
    set μ := Real.sqrt (ω ^ 2 - k ^ 2)
    have hμ0 : μ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr (by nlinarith [hkoo.1, hkoo.2])))
    change (k ^ 4 * (Real.sin (μ * ((1 - L) / 2)) / μ) ^ 2) /
      (k ^ 4 * (Real.sin (μ * ((1 + L) / 2)) / μ) ^ 2 + 4 * ω ^ 2) = _
    rw [show μ * ((1 - L) / 2) = μ * (1 - L) / 2 by ring,
      show μ * ((1 + L) / 2) = μ * (1 + L) / 2 by ring]; field_simp [hμ0]
  · have hs : Tendsto (fun k : ℝ ↦ Real.sqrt (k ^ 2 - ω ^ 2)) (𝓝[>] ω) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by have hc : Continuous (fun k : ℝ ↦ Real.sqrt (k ^ 2 - ω ^ 2)) := by fun_prop
            simpa [sub_self, Real.sqrt_zero] using (hc.tendsto ω).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with k hk
            exact Real.sqrt_pos.mpr (sub_pos.mpr (by nlinarith [Set.mem_Ioi.mp hk])))
    have hk4 : Tendsto (fun k : ℝ ↦ k ^ 4) (𝓝[>] ω) (𝓝 (ω ^ 4)) :=
      ((continuous_pow 4).tendsto ω).mono_left nhdsWithin_le_nhds
    have hdh : HasDerivAt Real.sinh 1 0 := by simpa [Real.cosh_zero] using Real.hasDerivAt_sinh 0
    have h1 := ((tendsto_mul_div_self_zero hdh Real.sinh_zero ((1 - L) / 2)).comp hs).pow 2
    have h2 := ((tendsto_mul_div_self_zero hdh Real.sinh_zero ((1 + L) / 2)).comp hs).pow 2
    have hlim := (hk4.mul h1).div ((hk4.mul h2).add (tendsto_const_nhds (x := 4 * ω ^ 2)))
      (by positivity)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hkgt : ω < k := Set.mem_Ioi.mp hk
    rw [norm_helmholtzTaylorRho_evanescent hω hkgt]
    set s := Real.sqrt (k ^ 2 - ω ^ 2)
    have hs0 : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr (by nlinarith)))
    change (k ^ 4 * (Real.sinh (s * ((1 - L) / 2)) / s) ^ 2) /
      (k ^ 4 * (Real.sinh (s * ((1 + L) / 2)) / s) ^ 2 + 4 * ω ^ 2) = _
    rw [show s * ((1 - L) / 2) = s * (1 - L) / 2 by ring,
      show s * ((1 + L) / 2) = s * (1 + L) / 2 by ring]; field_simp [hs0]

/-- Uniform strict contraction of all propagating modes `|k| < \omega` when `0 \le L \le 1` and
`L \le 1 / \omega^2`: `|\rho(k, \omega, L)| \le 1 - 1 / (\omega^2 + 4)`. -/
theorem norm_helmholtzTaylorRho_propagating_le {k ω L : ℝ} (hω : 0 < ω) (hk : |k| < ω)
    (hL0 : 0 ≤ L) (hL1 : L ≤ 1) (hLω : L ≤ 1 / ω ^ 2) :
    ‖helmholtzTaylorRho k ω L‖ ≤ 1 - 1 / (ω ^ 2 + 4) := by
  rw [norm_helmholtzTaylorRho_propagating hω hk]
  have hsq : k ^ 2 < ω ^ 2 := by nlinarith [sq_abs k, abs_nonneg k]
  set μ := Real.sqrt (ω ^ 2 - k ^ 2); have hμ : 0 < μ := Real.sqrt_pos.mpr (sub_pos.mpr hsq)
  set a := μ * (1 - L) / 2; set b := μ * (1 + L) / 2
  have hdiff : |Real.sin a - Real.sin b| ≤ μ * L :=
    calc |Real.sin a - Real.sin b| ≤ |a - b| := Real.abs_sin_sub_sin_le a b
      _ = |-(μ * L)| := by congr 1; simp only [a, b]; ring
      _ = μ * L := by rw [abs_neg, abs_of_nonneg (mul_nonneg (le_of_lt hμ) hL0)]
  have hsb : |Real.sin b| ≤ μ :=
    calc |Real.sin b| ≤ |b| := Real.abs_sin_le_abs
      _ = μ * (1 + L) / 2 := abs_of_nonneg (by positivity)
      _ ≤ μ := by nlinarith
  have hsa : |Real.sin a| ≤ |Real.sin b| + μ * L := by
    linarith [abs_sub_abs_le_abs_sub (Real.sin a) (Real.sin b)]
  have hsin_sq : Real.sin a ^ 2 ≤ Real.sin b ^ 2 + 3 * μ ^ 2 * L := by
    have h1 : Real.sin a ^ 2 ≤ (|Real.sin b| + μ * L) ^ 2 := by
      rw [← sq_abs (Real.sin a)]; exact pow_le_pow_left₀ (abs_nonneg _) hsa 2
    have h2 := mul_le_mul_of_nonneg_right hsb (mul_nonneg (le_of_lt hμ) hL0)
    have h3 : (μ * L) ^ 2 ≤ μ ^ 2 * L := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg μ)
    nlinarith [sq_abs (Real.sin b)]
  have hk4 : k ^ 4 ≤ ω ^ 4 := by nlinarith [sq_nonneg k, sq_nonneg ω]
  have hω2L : ω ^ 2 * L ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hLω (sq_nonneg ω)
    rwa [mul_one_div_cancel (ne_of_gt (sq_pos_of_pos hω))] at this
  have hnum_le : k ^ 4 * Real.sin a ^ 2 ≤ k ^ 4 * Real.sin b ^ 2 + 3 * ω ^ 2 * μ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsin_sq (by positivity : 0 ≤ k ^ 4)
    have h2 := mul_le_mul_of_nonneg_right hk4 (by positivity : 0 ≤ 3 * μ ^ 2 * L)
    have h3 : ω ^ 4 * μ ^ 2 * L ≤ ω ^ 2 * μ ^ 2 := by
      rw [show ω ^ 4 * μ ^ 2 * L = (ω ^ 2 * L) * (ω ^ 2 * μ ^ 2) by ring]
      nlinarith [mul_nonneg (sq_nonneg ω) (sq_nonneg μ)]
    linarith
  have hden_pos : 0 < k ^ 4 * Real.sin b ^ 2 + 4 * μ ^ 2 * ω ^ 2 := by positivity
  have hden_le : k ^ 4 * Real.sin b ^ 2 + 4 * μ ^ 2 * ω ^ 2 ≤ (ω ^ 2 + 4) * (ω ^ 2 * μ ^ 2) := by
    have hsb2 : Real.sin b ^ 2 ≤ μ ^ 2 := by
      rw [← sq_abs (Real.sin b)]; exact pow_le_pow_left₀ (abs_nonneg _) hsb 2
    linarith [mul_le_mul hk4 hsb2 (sq_nonneg _) (by positivity)]
  have hfrac : 1 / (ω ^ 2 + 4) ≤
      ((k ^ 4 * Real.sin b ^ 2 + 4 * μ ^ 2 * ω ^ 2) - k ^ 4 * Real.sin a ^ 2) /
        (k ^ 4 * Real.sin b ^ 2 + 4 * μ ^ 2 * ω ^ 2) :=
    calc 1 / (ω ^ 2 + 4)
        = (ω ^ 2 * μ ^ 2) / ((ω ^ 2 + 4) * (ω ^ 2 * μ ^ 2)) := by
            field_simp [ne_of_gt hω, ne_of_gt hμ]
      _ ≤ (ω ^ 2 * μ ^ 2) / (k ^ 4 * Real.sin b ^ 2 + 4 * μ ^ 2 * ω ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (le_of_lt hden_pos)
  rw [sub_div, div_self (ne_of_gt hden_pos)] at hfrac; linarith

/-! ### 4. General Neumann Divergence and Concrete Positive/Negative Witnesses -/

/-- Homogeneous Neumann outer BCs (`p_l = p_r = 0`) with Taylor-0 transmission strictly diverge
for every symmetric overlap `0 < L < 1` with `\omega > \pi / (1 + L)`. -/
theorem helmholtz_neumann_outer_bc_diverges {ω L : ℝ} (hL0 : 0 < L) (hL1 : L < 1)
    (hω : Real.pi / (1 + L) < ω) :
    ∃ k : ℝ, 0 < k ∧ k < ω ∧
      1 < ‖helmholtzRho k ω 0 0 (Complex.I * (ω : ℂ)) (Complex.I * (ω : ℂ))
        ((1 + L) / 2) ((1 - L) / 2)‖ := by
  set μ : ℝ := Real.pi / (1 + L); have hμ : 0 < μ := div_pos Real.pi_pos (by linarith)
  have hωpos : 0 < ω := lt_trans hμ hω; set k : ℝ := Real.sqrt (ω ^ 2 - μ ^ 2)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (sub_pos.mpr (by nlinarith))
  have hk_lt : k < ω := by
    rw [← Real.sqrt_sq (le_of_lt hωpos)]
    exact Real.sqrt_lt_sqrt (sub_nonneg.mpr (by nlinarith)) (by nlinarith)
  have hk2 : k ^ 2 = ω ^ 2 - μ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr (by nlinarith))
  have hmu_eq : helmholtzMu k ω = (μ : ℂ) := by
    rw [helmholtzMu_of_le (by nlinarith), show ω ^ 2 - k ^ 2 = μ ^ 2 by linarith,
      Real.sqrt_sq (le_of_lt hμ)]
  refine ⟨k, hk_pos, hk_lt, ?_⟩
  rw [helmholtzRho_def, ← helmholtzRho1_eq_rho2_symm, norm_mul, ← pow_two,
    helmholtzRho1_def, ODE.robinOscillatoryRho1_def, hmu_eq]
  set a : ℝ := μ * (1 - L) / 2
  have harg1 : (μ : ℂ) * (((1 + L) / 2 - 1 : ℝ) : ℂ) = ((-a : ℝ) : ℂ) := by
    simp only [a]; push_cast; ring
  have harg2 : (μ : ℂ) * (((1 + L) / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by
    have hreal : μ * ((1 + L) / 2) = Real.pi / 2 := by
      simp only [μ]; field_simp [show (1 : ℝ) + L ≠ 0 by linarith]
    exact_mod_cast hreal
  rw [harg1, harg2, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two]
  simp only [mul_zero, sub_zero, zero_sub, zero_add, add_zero, Complex.ofReal_one,
    Complex.ofReal_zero, mul_one, zero_mul]
  have hnum : -((μ : ℂ) ^ 2) * ((-(Real.sin a) : ℝ) : ℂ) -
      (Real.cos a : ℂ) * (μ : ℂ) * -(Complex.I * (ω : ℂ)) =
      ((μ ^ 2 * Real.sin a : ℝ) : ℂ) + Complex.I * ((μ * ω * Real.cos a : ℝ) : ℂ) := by
    push_cast; ring
  rw [hnum, norm_div, div_pow, norm_sq_ofReal_add_I_mul, norm_neg, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (le_of_lt hμ), show (μ ^ 2) ^ 2 = μ ^ 4 by ring]
  have ha0 : 0 < a := by positivity
  have ha_lt : a < Real.pi / 2 := by
    simp only [a, μ]; rw [div_mul_eq_mul_div, div_div, div_lt_div_iff₀ (by linarith) two_pos]
    nlinarith [Real.pi_pos]
  have hcos_pos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ha_lt⟩
  rw [one_lt_div (pow_pos hμ 4)]
  have hgap : 0 < μ ^ 2 * (ω ^ 2 - μ ^ 2) * Real.cos a ^ 2 := by
    have : 0 < ω ^ 2 - μ ^ 2 := by nlinarith
    positivity
  have htrig : μ ^ 4 * Real.sin a ^ 2 + μ ^ 4 * Real.cos a ^ 2 = μ ^ 4 := by
    linear_combination μ ^ 4 * Real.sin_sq_add_cos_sq a
  nlinarith

/-- Concrete positive witness: at `(\omega, L, k) = (1, 1 / 2, 2)`, the symmetric Helmholtz
Taylor-0 factor strictly contracts, unbounded Taylor-0 vanishes at `k = 0`, and classical
alternating Schwarz contracts for `k = 2`. -/
theorem helmholtzTwoSubdomain_witness_positive :
    ‖helmholtzTaylorRho 2 1 (1 / 2)‖ < 1 ∧
    helmholtzRhoUnbounded 0 1 (Complex.I * (1 : ℂ)) (Complex.I * (1 : ℂ)) (1 / 2) = 0 ∧
    ‖helmholtzRhoClassical 2 1 (1 / 2)‖ < 1 :=
  ⟨norm_helmholtzTaylorRho_evanescent_lt_one one_pos (by norm_num) (by norm_num),
   helmholtzRhoUnbounded_taylor0_zero one_pos (1 / 2),
   norm_helmholtzRhoClassical_lt_one (by norm_num) (by norm_num)⟩

/-- Concrete negative witness: classical alternating Schwarz stagnates at `k = 1 / 2, \omega = 1`,
unbounded Taylor-0 stagnates at resonance `k = \omega = 1`, and Neumann outer BCs at
`\omega = 10, L = 1 / 50` admit a strictly divergent propagating mode. -/
theorem helmholtzTwoSubdomain_witness_negative :
    ‖helmholtzRhoClassical (1 / 2) 1 (1 / 2)‖ = 1 ∧
    ‖helmholtzRhoUnbounded 1 1 (Complex.I * (1 : ℂ)) (Complex.I * (1 : ℂ)) (1 / 2)‖ = 1 ∧
    ∃ k : ℝ, 0 < k ∧ k < 10 ∧
      1 < ‖helmholtzRho k 10 0 0 (Complex.I * (10 : ℂ)) (Complex.I * (10 : ℂ))
        ((1 + 1 / 50) / 2) ((1 - 1 / 50) / 2)‖ :=
  ⟨norm_helmholtzRhoClassical_propagating (by norm_num),
   norm_helmholtzRhoUnbounded_taylor0_resonance one_ne_zero (1 / 2),
   helmholtz_neumann_outer_bc_diverges (by norm_num) (by norm_num)
     (by rw [div_lt_iff₀ (by norm_num)]; linarith [Real.pi_lt_four])⟩

end Papers.arxiv_2207_09791
