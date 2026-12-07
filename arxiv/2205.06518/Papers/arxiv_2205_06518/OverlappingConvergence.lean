module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Marsic, Christophe Geuzaine,
   Herbert De Gersem, "Transmission operators for the non-overlapping Schwarz method for solving
   Helmholtz problems in rectangular cavities", arXiv:2205.06518,
   https://arxiv.org/abs/2205.06518v3, DOI: https://doi.org/10.1016/j.camwa.2023.02.019. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2205_06518.DirichletToNeumann

/-!
# Overlapping Parallel Schwarz Convergence Analysis in Rectangular Cavities

This module formalizes the overlapping two-subdomain parallel Schwarz iteration, the optimal
overlapping Dirichlet-to-Neumann (DtN) symbol, the convergence-factor formula
$(\rho^{\mathrm{overlap}})^2(s)$, exact zero-overlap recovery, evanescent-mode damping, and
propagating-mode oscillation exceeding unity from Section 3.2 and Appendix B of N. Marsic,
C. Geuzaine, and H. De Gersem, *Transmission operators for the non-overlapping Schwarz method for
solving Helmholtz problems in rectangular cavities* (`arXiv:2205.06518v3`), in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2205_06518.overlapPos0`, `Papers.arxiv_2205_06518.overlapPos1`,
  `Papers.arxiv_2205_06518.overlapLen01`,
  `Papers.arxiv_2205_06518.overlapLen10`, `Papers.arxiv_2205_06518.overlapLenPrime01`,
  `Papers.arxiv_2205_06518.overlapLenPrime10`: overlapping subdomain interface positions
  $\gamma_0 = \gamma + \delta$, $\gamma_1 = \gamma - \delta$ and full/trimmed lengths
  $\ell_{ij}, \ell'_{ij}$.
* `Papers.arxiv_2205_06518.IsOverlappingFourierModeSchwarzStep`,
  `Papers.arxiv_2205_06518.overlapDtNSymbol01`,
  `Papers.arxiv_2205_06518.overlapDtNSymbol10`, `Papers.arxiv_2205_06518.overlapDampingFactor`,
  `Papers.arxiv_2205_06518.overlapConvFactorSq`: overlapping 1D Fourier-mode Schwarz iteration,
  optimal
  overlapping DtN symbol $\lambda_{ij}^{\mathrm{c,dtn,overlap}}(s)$, overlap damping factor, and
  squared overlapping convergence factor $(\rho^{\mathrm{overlap}})^2(s)$.
* `Papers.arxiv_2205_06518.overlapConvFactorSq_eq_modeExponent_coth_sinh`,
  `Papers.arxiv_2205_06518.overlapConvFactorSq_overlapDtNSymbol`,
  `Papers.arxiv_2205_06518.overlapConvFactorSq_zero_overlap`,
  `Papers.arxiv_2205_06518.IsOverlappingFourierModeSchwarzStep.two_step_overlapConvFactorSq`,
  `Papers.arxiv_2205_06518.overlapDampingFactor_pos_and_lt_one_of_gt`,
  `Papers.arxiv_2205_06518.exists_propagating_overlapDampingFactor_gt_one_witness`: Appendix B
  hyperbolic
  form, optimal DtN annihilation, zero-overlap recovery, two-step overlapping convergence identity,
  strict evanescent damping in $(0, 1)$, and propagating-mode oscillation exceeding $1$.

## Source correspondence

* `\label{eq:fourier:rho:overlap}`, `\label{eq:close:lambda:dtn:overlap}`
  (`ddm.tex:444–541`): `Papers.arxiv_2205_06518.overlapDtNSymbol01`,
  `Papers.arxiv_2205_06518.overlapDtNSymbol10`, `Papers.arxiv_2205_06518.overlapDampingFactor`,
  `Papers.arxiv_2205_06518.overlapConvFactorSq`,
  `Papers.arxiv_2205_06518.overlapConvFactorSq_overlapDtNSymbol`,
  `Papers.arxiv_2205_06518.overlapConvFactorSq_zero_overlap`,
  `Papers.arxiv_2205_06518.overlapDampingFactor_pos_and_lt_one_of_gt`,
  `Papers.arxiv_2205_06518.exists_propagating_overlapDampingFactor_gt_one_witness`.
* `\label{sec:dtn:overlap}` (`ddm.tex:2333–2503`): `Papers.arxiv_2205_06518.overlapPos0`,
  `Papers.arxiv_2205_06518.overlapPos1`, `Papers.arxiv_2205_06518.overlapLen01`,
  `Papers.arxiv_2205_06518.overlapLen10`,
  `Papers.arxiv_2205_06518.overlapLenPrime01`, `Papers.arxiv_2205_06518.overlapLenPrime10`,
  `Papers.arxiv_2205_06518.IsOverlappingFourierModeSchwarzStep`,
  `Papers.arxiv_2205_06518.overlapConvFactorSq_eq_modeExponent_coth_sinh`,
  `Papers.arxiv_2205_06518.IsOverlappingFourierModeSchwarzStep.two_step_overlapConvFactorSq`.

## Formalization Notes

* **Real vs imaginary wavenumber factor in `\eqref{eq:fourier:rho:overlap:prop}`
  (`ddm.tex:460–470, 498–502` vs `ddm.tex:508–519, 2431–2439`)**: In Section 3.2,
  `\eqref{eq:alpha}` defines $\alpha(s) = -i\sqrt{k^2 - s^2}$ for propagating modes $s^2 < k^2$,
  while `\eqref{eq:fourier:rho:overlap:prop}` writes trigonometric $\alpha\cot(\alpha\ell)$ and
  $\sin(\alpha\ell')/\sin(\alpha\ell)$ in place of Appendix B's hyperbolic
  $\alpha\coth(\alpha\ell)$ and $\sinh(\alpha\ell')/\sinh(\alpha\ell)$. Because
  $(-i\beta)\cot(-i\beta\ell) = +\beta\coth(\beta\ell)$ rather than $\beta\cot(\beta\ell)$,
  substituting $\alpha = -i\sqrt{k^2 - s^2}$ literally into
  `\eqref{eq:fourier:rho:overlap:prop}` fails to vanish at the paper's optimal overlapping DtN
  symbol `\eqref{eq:close:lambda:dtn:overlap}`
  (`Papers.arxiv_2205_06518.literal_overlapPropFormula_modeExponent_ne_zero_witness`). Using the
  real
  transverse propagation constant $\beta = |\alpha(s)| = \sqrt{k^2 - s^2}$ in the $s^2 < k^2$
  branch (`Papers.arxiv_2205_06518.overlapConvFactorSq`) matches both Appendix B's hyperbolic
  derivation
  (`Papers.arxiv_2205_06518.overlapConvFactorSq_eq_modeExponent_coth_sinh`) and Section 3.2's
  optimal
  symbol `\eqref{eq:close:lambda:dtn:overlap}`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2205_06518

open Set
open scoped Real

section OverlappingSchwarz

/-- Right boundary $\gamma_0 = \gamma(t) + \delta$ of $[-\ell/2, \gamma_0]$. -/
def overlapPos0 (ℓ t delta : ℝ) : ℝ := interfacePos ℓ t + delta

theorem overlapPos0_def (ℓ t delta : ℝ) :
    overlapPos0 ℓ t delta = interfacePos ℓ t + delta := rfl

/-- Left boundary $\gamma_1 = \gamma(t) - \delta$ of $[\gamma_1, \ell/2]$. -/
def overlapPos1 (ℓ t delta : ℝ) : ℝ := interfacePos ℓ t - delta

theorem overlapPos1_def (ℓ t delta : ℝ) :
    overlapPos1 ℓ t delta = interfacePos ℓ t - delta := rfl

/-- Full length $\ell_{01} = \ell/2 + \gamma + \delta$ of the left overlapping subdomain. -/
def overlapLen01 (ℓ t delta : ℝ) : ℝ := ℓ / 2 + interfacePos ℓ t + delta

theorem overlapLen01_def (ℓ t delta : ℝ) :
    overlapLen01 ℓ t delta = ℓ / 2 + interfacePos ℓ t + delta := rfl

/-- Full length $\ell_{10} = \ell/2 - \gamma + \delta$ of the right overlapping subdomain. -/
def overlapLen10 (ℓ t delta : ℝ) : ℝ := ℓ / 2 - interfacePos ℓ t + delta

theorem overlapLen10_def (ℓ t delta : ℝ) :
    overlapLen10 ℓ t delta = ℓ / 2 - interfacePos ℓ t + delta := rfl

/-- Non-overlapping length $\ell'_{01} = \ell/2 + \gamma - \delta$ of the left subdomain. -/
def overlapLenPrime01 (ℓ t delta : ℝ) : ℝ := ℓ / 2 + interfacePos ℓ t - delta

theorem overlapLenPrime01_def (ℓ t delta : ℝ) :
    overlapLenPrime01 ℓ t delta = ℓ / 2 + interfacePos ℓ t - delta := rfl

/-- Non-overlapping length $\ell'_{10} = \ell/2 - \gamma - \delta$ of the right subdomain. -/
def overlapLenPrime10 (ℓ t delta : ℝ) : ℝ := ℓ / 2 - interfacePos ℓ t - delta

theorem overlapLenPrime10_def (ℓ t delta : ℝ) :
    overlapLenPrime10 ℓ t delta = ℓ / 2 - interfacePos ℓ t - delta := rfl

@[simp] theorem overlapPos0_sub_neg_half (ℓ t delta : ℝ) :
    overlapPos0 ℓ t delta - (-ℓ / 2) = overlapLen01 ℓ t delta := by
  rw [overlapPos0_def, overlapLen01_def]; ring

@[simp] theorem overlapPos1_sub_neg_half (ℓ t delta : ℝ) :
    overlapPos1 ℓ t delta - (-ℓ / 2) = overlapLenPrime01 ℓ t delta := by
  rw [overlapPos1_def, overlapLenPrime01_def]; ring

@[simp] theorem half_sub_overlapPos1 (ℓ t delta : ℝ) :
    ℓ / 2 - overlapPos1 ℓ t delta = overlapLen10 ℓ t delta := by
  rw [overlapPos1_def, overlapLen10_def]; ring

@[simp] theorem half_sub_overlapPos0 (ℓ t delta : ℝ) :
    ℓ / 2 - overlapPos0 ℓ t delta = overlapLenPrime10 ℓ t delta := by
  rw [overlapPos0_def, overlapLenPrime10_def]; ring

@[simp] theorem overlapLen01_zero (ℓ t : ℝ) : overlapLen01 ℓ t 0 = subdomainLen01 ℓ t := by
  rw [overlapLen01_def, interfacePos_def, subdomainLen01_def]; ring

@[simp] theorem overlapLen10_zero (ℓ t : ℝ) : overlapLen10 ℓ t 0 = subdomainLen10 ℓ t := by
  rw [overlapLen10_def, interfacePos_def, subdomainLen10_def]; ring

@[simp] theorem overlapLenPrime01_zero (ℓ t : ℝ) :
    overlapLenPrime01 ℓ t 0 = subdomainLen01 ℓ t := by
  rw [overlapLenPrime01_def, interfacePos_def, subdomainLen01_def]; ring

@[simp] theorem overlapLenPrime10_zero (ℓ t : ℝ) :
    overlapLenPrime10 ℓ t 0 = subdomainLen10 ℓ t := by
  rw [overlapLenPrime10_def, interfacePos_def, subdomainLen10_def]; ring

/-- One iteration of the overlapping 1D Fourier-mode Schwarz method on $[-\ell/2, \gamma_0]$ and
$[\gamma_1, \ell/2]$ with $\gamma_0 = \gamma + \delta$ and $\gamma_1 = \gamma - \delta$. -/
def IsOverlappingFourierModeSchwarzStep (ℓ t delta k s : ℝ) (lam01 lam10 : ℂ)
    (u0Prev u1Prev u0Next u1Next : ℝ → ℂ) : Prop :=
  IsModeHelmholtzODE k s (Icc (-ℓ / 2) (overlapPos0 ℓ t delta)) u0Next ∧
    derivWithin u0Next (Icc (-ℓ / 2) (overlapPos0 ℓ t delta)) (overlapPos0 ℓ t delta) +
        lam01 * u0Next (overlapPos0 ℓ t delta) =
      derivWithin u1Prev (Icc (overlapPos1 ℓ t delta) (ℓ / 2)) (overlapPos0 ℓ t delta) +
        lam01 * u1Prev (overlapPos0 ℓ t delta) ∧
    u0Next (-ℓ / 2) = 0 ∧
    IsModeHelmholtzODE k s (Icc (overlapPos1 ℓ t delta) (ℓ / 2)) u1Next ∧
    -derivWithin u1Next (Icc (overlapPos1 ℓ t delta) (ℓ / 2)) (overlapPos1 ℓ t delta) +
        lam10 * u1Next (overlapPos1 ℓ t delta) =
      -derivWithin u0Prev (Icc (-ℓ / 2) (overlapPos0 ℓ t delta)) (overlapPos1 ℓ t delta) +
        lam10 * u0Prev (overlapPos1 ℓ t delta) ∧
    u1Next (ℓ / 2) = 0

@[simp, grind =] theorem isOverlappingFourierModeSchwarzStep_iff (ℓ t delta k s : ℝ)
    (lam01 lam10 : ℂ) (u0Prev u1Prev u0Next u1Next : ℝ → ℂ) :
    IsOverlappingFourierModeSchwarzStep ℓ t delta k s lam01 lam10 u0Prev u1Prev u0Next u1Next ↔
      IsModeHelmholtzODE k s (Icc (-ℓ / 2) (overlapPos0 ℓ t delta)) u0Next ∧
        derivWithin u0Next (Icc (-ℓ / 2) (overlapPos0 ℓ t delta)) (overlapPos0 ℓ t delta) +
            lam01 * u0Next (overlapPos0 ℓ t delta) =
          derivWithin u1Prev (Icc (overlapPos1 ℓ t delta) (ℓ / 2)) (overlapPos0 ℓ t delta) +
            lam01 * u1Prev (overlapPos0 ℓ t delta) ∧
        u0Next (-ℓ / 2) = 0 ∧
        IsModeHelmholtzODE k s (Icc (overlapPos1 ℓ t delta) (ℓ / 2)) u1Next ∧
        -derivWithin u1Next (Icc (overlapPos1 ℓ t delta) (ℓ / 2)) (overlapPos1 ℓ t delta) +
            lam10 * u1Next (overlapPos1 ℓ t delta) =
          -derivWithin u0Prev (Icc (-ℓ / 2) (overlapPos0 ℓ t delta)) (overlapPos1 ℓ t delta) +
            lam10 * u0Prev (overlapPos1 ℓ t delta) ∧
        u1Next (ℓ / 2) = 0 := Iff.rfl

/-- Optimal overlapping DtN Fourier symbol $\lambda_{01}^{\mathrm{c,dtn,overlap}}(s)$ from
`\eqref{eq:close:lambda:dtn:overlap}`. -/
def overlapDtNSymbol01 (ℓ t delta k s : ℝ) : ℝ :=
  cavityDtNSymbol (overlapLenPrime10 ℓ t delta) k s

theorem overlapDtNSymbol01_def (ℓ t delta k s : ℝ) :
    overlapDtNSymbol01 ℓ t delta k s = cavityDtNSymbol (overlapLenPrime10 ℓ t delta) k s := rfl

/-- Optimal overlapping DtN Fourier symbol $\lambda_{10}^{\mathrm{c,dtn,overlap}}(s)$ from
`\eqref{eq:close:lambda:dtn:overlap}`. -/
def overlapDtNSymbol10 (ℓ t delta k s : ℝ) : ℝ :=
  cavityDtNSymbol (overlapLenPrime01 ℓ t delta) k s

theorem overlapDtNSymbol10_def (ℓ t delta k s : ℝ) :
    overlapDtNSymbol10 ℓ t delta k s = cavityDtNSymbol (overlapLenPrime01 ℓ t delta) k s := rfl

/-- Overlap damping/oscillation factor in `\eqref{eq:fourier:rho:overlap}`:
$\frac{\sin(\beta\ell'_{10})\sin(\beta\ell'_{01})}{\sin(\beta\ell_{10})\sin(\beta\ell_{01})}$ for
$s^2 < k^2$, $\frac{\ell'_{10}\ell'_{01}}{\ell_{10}\ell_{01}}$ for $s^2 = k^2$, and
$\frac{\sinh(\alpha\ell'_{10})\sinh(\alpha\ell'_{01})}
{\sinh(\alpha\ell_{10})\sinh(\alpha\ell_{01})}$ for $s^2 > k^2$. -/
def overlapDampingFactor (ℓ t delta k s : ℝ) : ℝ :=
  let l01 := overlapLen01 ℓ t delta
  let l10 := overlapLen10 ℓ t delta
  let l01' := overlapLenPrime01 ℓ t delta
  let l10' := overlapLenPrime10 ℓ t delta
  if s ^ 2 < k ^ 2 then
    (Real.sin (l10' * Real.sqrt (k ^ 2 - s ^ 2)) / Real.sin (l10 * Real.sqrt (k ^ 2 - s ^ 2))) *
      (Real.sin (l01' * Real.sqrt (k ^ 2 - s ^ 2)) / Real.sin (l01 * Real.sqrt (k ^ 2 - s ^ 2)))
  else if s ^ 2 = k ^ 2 then
    (l10' / l10) * (l01' / l01)
  else
    (Real.sinh (l10' * Real.sqrt (s ^ 2 - k ^ 2)) / Real.sinh (l10 * Real.sqrt (s ^ 2 - k ^ 2))) *
      (Real.sinh (l01' * Real.sqrt (s ^ 2 - k ^ 2)) / Real.sinh (l01 * Real.sqrt (s ^ 2 - k ^ 2)))

theorem overlapDampingFactor_def (ℓ t delta k s : ℝ) :
    overlapDampingFactor ℓ t delta k s =
      let l01 := overlapLen01 ℓ t delta
      let l10 := overlapLen10 ℓ t delta
      let l01' := overlapLenPrime01 ℓ t delta
      let l10' := overlapLenPrime10 ℓ t delta
      if s ^ 2 < k ^ 2 then
        (Real.sin (l10' * Real.sqrt (k ^ 2 - s ^ 2)) /
          Real.sin (l10 * Real.sqrt (k ^ 2 - s ^ 2))) *
          (Real.sin (l01' * Real.sqrt (k ^ 2 - s ^ 2)) /
            Real.sin (l01 * Real.sqrt (k ^ 2 - s ^ 2)))
      else if s ^ 2 = k ^ 2 then (l10' / l10) * (l01' / l01)
      else
        (Real.sinh (l10' * Real.sqrt (s ^ 2 - k ^ 2)) /
          Real.sinh (l10 * Real.sqrt (s ^ 2 - k ^ 2))) *
          (Real.sinh (l01' * Real.sqrt (s ^ 2 - k ^ 2)) /
            Real.sinh (l01 * Real.sqrt (s ^ 2 - k ^ 2))) := rfl

/-- Complex hyperbolic representation of `overlapDampingFactor` for $s^2 \neq k^2$. -/
theorem ofReal_overlapDampingFactor_eq_sinh {ℓ t delta k s : ℝ} (hs : s ^ 2 ≠ k ^ 2) :
    (overlapDampingFactor ℓ t delta k s : ℂ) =
      (Complex.sinh (modeExponent k s * overlapLenPrime10 ℓ t delta) /
        Complex.sinh (modeExponent k s * overlapLen10 ℓ t delta)) *
      (Complex.sinh (modeExponent k s * overlapLenPrime01 ℓ t delta) /
        Complex.sinh (modeExponent k s * overlapLen01 ℓ t delta)) := by
  rw [overlapDampingFactor_def]
  rcases lt_or_gt_of_ne hs with hlt | hgt
  · rw [ite_eq_left hlt, modeExponent_of_lt hlt]
    have hsin_eq : ∀ L : ℝ,
        Complex.sinh (-Complex.I * ↑(Real.sqrt (k ^ 2 - s ^ 2)) * (L : ℂ)) =
          -Complex.I * (Real.sin (L * Real.sqrt (k ^ 2 - s ^ 2)) : ℂ) := fun L ↦ by
      have harg : -Complex.I * ↑(Real.sqrt (k ^ 2 - s ^ 2)) * (L : ℂ) =
          -(↑(L * Real.sqrt (k ^ 2 - s ^ 2)) * Complex.I) := by push_cast; ring
      rw [harg, Complex.sinh_neg, Complex.sinh_mul_I, ← Complex.ofReal_sin]; ring
    rw [hsin_eq, hsin_eq, hsin_eq, hsin_eq]
    have hI : -Complex.I ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
    push_cast; rw [mul_div_mul_left _ _ hI, mul_div_mul_left _ _ hI]
  · rw [ite_eq_right (not_lt_of_gt hgt), ite_eq_right hgt.ne', modeExponent_of_gt hgt]
    have hsinh_eq : ∀ L : ℝ, Complex.sinh (↑(Real.sqrt (s ^ 2 - k ^ 2)) * (L : ℂ)) =
        (Real.sinh (L * Real.sqrt (s ^ 2 - k ^ 2)) : ℂ) := fun L ↦ by
      have harg : (↑(Real.sqrt (s ^ 2 - k ^ 2)) : ℂ) * (L : ℂ) =
          ↑(L * Real.sqrt (s ^ 2 - k ^ 2)) := by push_cast; ring
      rw [harg, ← Complex.ofReal_sinh]
    rw [hsinh_eq, hsinh_eq, hsinh_eq, hsinh_eq]; push_cast; rfl

/-- Squared overlapping Fourier Schwarz convergence factor $(\rho^{\mathrm{overlap}})^2(s)$
from `\eqref{eq:fourier:rho:overlap}`. -/
def overlapConvFactorSq (ℓ t delta k s : ℝ) (lam01 lam10 : ℂ) : ℂ :=
  ((lam01 - overlapDtNSymbol01 ℓ t delta k s) /
      (lam01 + cavityDtNSymbol (overlapLen01 ℓ t delta) k s)) *
    ((lam10 - overlapDtNSymbol10 ℓ t delta k s) /
      (lam10 + cavityDtNSymbol (overlapLen10 ℓ t delta) k s)) *
    (overlapDampingFactor ℓ t delta k s : ℂ)

theorem overlapConvFactorSq_def (ℓ t delta k s : ℝ) (lam01 lam10 : ℂ) :
    overlapConvFactorSq ℓ t delta k s lam01 lam10 =
      ((lam01 - overlapDtNSymbol01 ℓ t delta k s) /
          (lam01 + cavityDtNSymbol (overlapLen01 ℓ t delta) k s)) *
        ((lam10 - overlapDtNSymbol10 ℓ t delta k s) /
          (lam10 + cavityDtNSymbol (overlapLen10 ℓ t delta) k s)) *
        (overlapDampingFactor ℓ t delta k s : ℂ) := rfl

/-- Appendix B hyperbolic representation of `overlapConvFactorSq` for all $s^2 \neq k^2$. -/
theorem overlapConvFactorSq_eq_modeExponent_coth_sinh {ℓ t delta k s : ℝ} (hs : s ^ 2 ≠ k ^ 2)
    (lam01 lam10 : ℂ) :
    overlapConvFactorSq ℓ t delta k s lam01 lam10 =
      ((lam01 - modeExponent k s * Complex.coth (modeExponent k s * overlapLenPrime10 ℓ t delta)) /
          (lam01 + modeExponent k s * Complex.coth (modeExponent k s * overlapLen01 ℓ t delta))) *
        ((lam10 -
            modeExponent k s * Complex.coth (modeExponent k s * overlapLenPrime01 ℓ t delta)) /
          (lam10 + modeExponent k s * Complex.coth (modeExponent k s * overlapLen10 ℓ t delta))) *
        ((Complex.sinh (modeExponent k s * overlapLenPrime10 ℓ t delta) /
            Complex.sinh (modeExponent k s * overlapLen10 ℓ t delta)) *
          (Complex.sinh (modeExponent k s * overlapLenPrime01 ℓ t delta) /
            Complex.sinh (modeExponent k s * overlapLen01 ℓ t delta))) := by
  rw [overlapConvFactorSq_def, overlapDtNSymbol01_def, overlapDtNSymbol10_def,
    ofReal_cavityDtNSymbol_eq_modeExponent_mul_coth hs,
    ofReal_cavityDtNSymbol_eq_modeExponent_mul_coth hs,
    ofReal_cavityDtNSymbol_eq_modeExponent_mul_coth hs,
    ofReal_cavityDtNSymbol_eq_modeExponent_mul_coth hs,
    ofReal_overlapDampingFactor_eq_sinh hs]

@[simp] theorem overlapConvFactorSq_overlapDtNSymbol (ℓ t delta k s : ℝ) (lam01 lam10 : ℂ)
    (h01 : lam01 = overlapDtNSymbol01 ℓ t delta k s ∨ lam10 = overlapDtNSymbol10 ℓ t delta k s) :
    overlapConvFactorSq ℓ t delta k s lam01 lam10 = 0 := by
  rcases h01 with rfl | rfl <;> simp [overlapConvFactorSq_def]

/-- Exact zero-overlap recovery: at $\delta = 0$, `overlapConvFactorSq` reduces to
`schwarzConvFactorSq`. -/
theorem overlapConvFactorSq_zero_overlap {ℓ t k s : ℝ} (lam01 lam10 : ℂ)
    (h01 : subdomainLen01 ℓ t ≠ 0) (h10 : subdomainLen10 ℓ t ≠ 0)
    (hsin01 : s ^ 2 < k ^ 2 → Real.sin (subdomainLen01 ℓ t * Real.sqrt (k ^ 2 - s ^ 2)) ≠ 0)
    (hsin10 : s ^ 2 < k ^ 2 → Real.sin (subdomainLen10 ℓ t * Real.sqrt (k ^ 2 - s ^ 2)) ≠ 0) :
    overlapConvFactorSq ℓ t 0 k s lam01 lam10 = schwarzConvFactorSq ℓ t k s lam01 lam10 := by
  have hdamp : overlapDampingFactor ℓ t 0 k s = 1 := by
    rw [overlapDampingFactor_def, overlapLen01_zero, overlapLen10_zero,
      overlapLenPrime01_zero, overlapLenPrime10_zero]
    rcases lt_trichotomy (s ^ 2) (k ^ 2) with hlt | heq | hgt
    · rw [ite_eq_left hlt, div_self (hsin10 hlt), div_self (hsin01 hlt), mul_one]
    · rw [ite_eq_right heq.not_lt, ite_eq_left heq, div_self h10, div_self h01, mul_one]
    · rw [ite_eq_right hgt.not_gt, ite_eq_right hgt.ne']
      have hα_pos : 0 < Real.sqrt (s ^ 2 - k ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hgt)
      have hne0 : Real.sinh (subdomainLen01 ℓ t * Real.sqrt (s ^ 2 - k ^ 2)) ≠ 0 := by
        simpa [Real.sinh_eq_zero] using mul_ne_zero h01 hα_pos.ne'
      have hne1 : Real.sinh (subdomainLen10 ℓ t * Real.sqrt (s ^ 2 - k ^ 2)) ≠ 0 := by
        simpa [Real.sinh_eq_zero] using mul_ne_zero h10 hα_pos.ne'
      rw [div_self hne1, div_self hne0, mul_one]
  rw [overlapConvFactorSq_def, hdamp, Complex.ofReal_one, mul_one,
    overlapDtNSymbol01_def, overlapDtNSymbol10_def,
    overlapLen01_zero, overlapLen10_zero, overlapLenPrime01_zero, overlapLenPrime10_zero,
    ← cavityDtNSymbol01_def, ← cavityDtNSymbol10_def, schwarzConvFactorSq_def]

private lemma overlapping_rel0 {ℓ t delta k s : ℝ} {lam01 : ℂ} {uPrev1 uNext0 : ℝ → ℂ}
    (hγ1_gt : -ℓ / 2 < overlapPos1 ℓ t delta)
    (hγ_ord : overlapPos1 ℓ t delta ≤ overlapPos0 ℓ t delta)
    (hγ0_lt : overlapPos0 ℓ t delta < ℓ / 2)
    (hres0 : IsSubdomainDirichletNonResonant (overlapLen01 ℓ t delta) k s)
    (hres1 : IsSubdomainDirichletNonResonant (overlapLen10 ℓ t delta) k s)
    (hres1' : IsSubdomainDirichletNonResonant (overlapLenPrime10 ℓ t delta) k s)
    (hode0 : IsModeHelmholtzODE k s (Icc (-ℓ / 2) (overlapPos0 ℓ t delta)) uNext0)
    (hbc0 : uNext0 (-ℓ / 2) = 0)
    (hode1 : IsModeHelmholtzODE k s (Icc (overlapPos1 ℓ t delta) (ℓ / 2)) uPrev1)
    (hbc1 : uPrev1 (ℓ / 2) = 0)
    (htr : derivWithin uNext0 (Icc (-ℓ / 2) (overlapPos0 ℓ t delta)) (overlapPos0 ℓ t delta) +
        lam01 * uNext0 (overlapPos0 ℓ t delta) =
      derivWithin uPrev1 (Icc (overlapPos1 ℓ t delta) (ℓ / 2)) (overlapPos0 ℓ t delta) +
        lam01 * uPrev1 (overlapPos0 ℓ t delta)) :
    (lam01 + cavityDtNSymbol (overlapLen01 ℓ t delta) k s) * uNext0 (overlapPos0 ℓ t delta) =
      (lam01 - overlapDtNSymbol01 ℓ t delta k s) *
        (if s ^ 2 = k ^ 2 then (overlapLenPrime10 ℓ t delta / overlapLen10 ℓ t delta : ℂ)
         else Complex.sinh (modeExponent k s * overlapLenPrime10 ℓ t delta) /
           Complex.sinh (modeExponent k s * overlapLen10 ℓ t delta)) *
        uPrev1 (overlapPos1 ℓ t delta) := by
  let γ₀ := overlapPos0 ℓ t delta; let γ₁ := overlapPos1 ℓ t delta
  let l01 := overlapLen01 ℓ t delta; let l10 := overlapLen10 ℓ t delta
  let l10' := overlapLenPrime10 ℓ t delta
  have hγ0_lo : -ℓ / 2 < γ₀ := lt_of_lt_of_le hγ1_gt hγ_ord
  have hγ1_hi : γ₁ < ℓ / 2 := lt_of_le_of_lt hγ_ord hγ0_lt
  have hγ0_mem1 : γ₀ ∈ Icc γ₁ (ℓ / 2) := ⟨hγ_ord, hγ0_lt.le⟩
  have hl10_pos : 0 < l10 := by dsimp [l10, γ₁] at *; rw [← half_sub_overlapPos1]; linarith
  have hl10'_pos : 0 < l10' := by dsimp [l10', γ₀] at *; rw [← half_sub_overlapPos0]; linarith
  have hl01_eq : γ₀ - (-ℓ / 2) = l01 := overlapPos0_sub_neg_half ℓ t delta
  have hl10_eq : ℓ / 2 - γ₁ = l10 := half_sub_overlapPos1 ℓ t delta
  have hl10'_eq : ℓ / 2 - γ₀ = l10' := half_sub_overlapPos0 ℓ t delta
  have hl10_eqC : ((ℓ / 2 : ℝ) : ℂ) - γ₁ = l10 := by
    rw [← hl10_eq]; push_cast; rfl
  have hl10'_eqC : ((ℓ / 2 : ℝ) : ℂ) - γ₀ = l10' := by
    rw [← hl10'_eq]; push_cast; rfl
  have hres0_int : IsSubdomainDirichletNonResonant (γ₀ - (-ℓ / 2)) k s := hl01_eq ▸ hres0
  have hres1_int : IsSubdomainDirichletNonResonant (ℓ / 2 - γ₁) k s := hl10_eq ▸ hres1
  have hd0 := derivWithin_right_of_isModeHelmholtzODE_of_left_eq_zero hγ0_lo hres0_int hode0 hbc0
  rw [hl01_eq] at hd0
  by_cases hs : s ^ 2 = k ^ 2
  · rw [ite_eq_left hs]
    have hval1 : uPrev1 γ₀ = uPrev1 γ₁ * ((l10' : ℂ) / (l10 : ℂ)) := by
      have h := eq_div_sub_of_isModeHelmholtzODE_of_right_eq_zero hγ1_hi hs hode1 hbc1 hγ0_mem1
      rwa [show ((ℓ / 2 : ℝ) : ℂ) - γ₀ = l10' from hl10'_eqC,
        show ((ℓ / 2 : ℝ) : ℂ) - γ₁ = l10 from hl10_eqC] at h
    have hd1 : derivWithin uPrev1 (Icc γ₁ (ℓ / 2)) γ₀ =
        -(overlapDtNSymbol01 ℓ t delta k s : ℂ) * ((l10' : ℂ) / (l10 : ℂ)) * uPrev1 γ₁ := by
      rw [derivWithin_eq_const_of_isModeHelmholtzODE hγ1_hi hs hode1 hγ0_mem1]
      have hdl :=
        derivWithin_left_of_isModeHelmholtzODE_of_right_eq_zero hγ1_hi hres1_int hode1 hbc1
      rw [hl10_eq, cavityDtNSymbol_of_eq hs] at hdl
      rw [overlapDtNSymbol01_def, cavityDtNSymbol_of_eq hs]
      have hl10C : (l10 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl10_pos.ne'
      have hl10'C : (l10' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl10'_pos.ne'
      have hdu1 : derivWithin uPrev1 (Icc γ₁ (ℓ / 2)) γ₁ = -((1 : ℂ) / l10 * uPrev1 γ₁) := by
        have hdl' : -derivWithin uPrev1 (Icc γ₁ (ℓ / 2)) γ₁ = (1 : ℂ) / l10 * uPrev1 γ₁ := by
          simpa using hdl
        linear_combination -hdl'
      rw [hdu1]; push_cast
      change -(1 / (l10 : ℂ) * uPrev1 γ₁) = -(1 / (l10' : ℂ)) * ((l10' : ℂ) / (l10 : ℂ)) * uPrev1 γ₁
      field_simp [hl10C, hl10'C]
    change derivWithin uNext0 (Icc (-ℓ / 2) γ₀) γ₀ + lam01 * uNext0 γ₀ =
      derivWithin uPrev1 (Icc γ₁ (ℓ / 2)) γ₀ + lam01 * uPrev1 γ₀ at htr
    rw [hd0, hval1, hd1] at htr; linear_combination htr
  · rw [ite_eq_right hs]
    let α := modeExponent k s
    have hsinh10_ne : Complex.sinh (α * (l10 : ℂ)) ≠ 0 :=
      ((isSubdomainDirichletNonResonant_iff_sinh_ne_zero l10 k s).mp hres1).2 hs
    have hsinh10'_ne : Complex.sinh (α * (l10' : ℂ)) ≠ 0 :=
      ((isSubdomainDirichletNonResonant_iff_sinh_ne_zero l10' k s).mp hres1').2 hs
    have hval1 : uPrev1 γ₀ = uPrev1 γ₁ * (Complex.sinh (α * l10') / Complex.sinh (α * l10)) := by
      have h := eq_div_sinh_of_isModeHelmholtzODE_of_right_eq_zero hγ1_hi hs hres1_int hode1 hbc1
        hγ0_mem1
      rwa [show ((ℓ / 2 : ℝ) : ℂ) - γ₀ = l10' from hl10'_eqC,
        show ((ℓ / 2 : ℝ) : ℂ) - γ₁ = l10 from hl10_eqC] at h
    have hd1 : derivWithin uPrev1 (Icc γ₁ (ℓ / 2)) γ₀ =
        -(α * Complex.cosh (α * l10') / Complex.sinh (α * l10)) * uPrev1 γ₁ := by
      have h := derivWithin_eq_neg_mul_cosh_div_sinh_of_right_eq_zero hγ1_hi hs hres1_int hode1
        hbc1 hγ0_mem1
      rw [show ((ℓ / 2 : ℝ) : ℂ) - γ₀ = l10' from hl10'_eqC,
        show ((ℓ / 2 : ℝ) : ℂ) - γ₁ = l10 from hl10_eqC] at h
      rw [h]; ring
    have hsym : (overlapDtNSymbol01 ℓ t delta k s : ℂ) = α * Complex.coth (α * l10') := by
      rw [overlapDtNSymbol01_def, ofReal_cavityDtNSymbol_eq_modeExponent_mul_coth hs]
    change derivWithin uNext0 (Icc (-ℓ / 2) γ₀) γ₀ + lam01 * uNext0 γ₀ =
      derivWithin uPrev1 (Icc γ₁ (ℓ / 2)) γ₀ + lam01 * uPrev1 γ₀ at htr
    rw [hd0, hval1, hd1] at htr
    change (lam01 + ↑(cavityDtNSymbol l01 k s)) * uNext0 γ₀ =
      (lam01 - ↑(overlapDtNSymbol01 ℓ t delta k s)) *
        (Complex.sinh (α * ↑l10') / Complex.sinh (α * ↑l10)) * uPrev1 γ₁
    rw [hsym, Complex.coth_def]
    apply mul_right_cancel₀ (mul_ne_zero hsinh10_ne hsinh10'_ne)
    calc (lam01 + ↑(cavityDtNSymbol l01 k s)) * uNext0 γ₀ *
          (Complex.sinh (α * ↑l10) * Complex.sinh (α * ↑l10'))
        = (↑(cavityDtNSymbol l01 k s) * uNext0 γ₀ + lam01 * uNext0 γ₀) *
            (Complex.sinh (α * ↑l10) * Complex.sinh (α * ↑l10')) := by ring
      _ = (-(α * Complex.cosh (α * ↑l10') / Complex.sinh (α * ↑l10)) * uPrev1 γ₁ +
            lam01 * (uPrev1 γ₁ * (Complex.sinh (α * ↑l10') / Complex.sinh (α * ↑l10)))) *
            (Complex.sinh (α * ↑l10) * Complex.sinh (α * ↑l10')) := by rw [htr]
      _ = (lam01 - α * (Complex.cosh (α * ↑l10') / Complex.sinh (α * ↑l10'))) *
            (Complex.sinh (α * ↑l10') / Complex.sinh (α * ↑l10)) * uPrev1 γ₁ *
            (Complex.sinh (α * ↑l10) * Complex.sinh (α * ↑l10')) := by
          field_simp [hsinh10_ne, hsinh10'_ne]; ring

private lemma overlapping_rel1 {ℓ t delta k s : ℝ} {lam10 : ℂ} {uPrev0 uNext1 : ℝ → ℂ}
    (hγ1_gt : -ℓ / 2 < overlapPos1 ℓ t delta)
    (hγ_ord : overlapPos1 ℓ t delta ≤ overlapPos0 ℓ t delta)
    (hγ0_lt : overlapPos0 ℓ t delta < ℓ / 2)
    (hres0 : IsSubdomainDirichletNonResonant (overlapLen01 ℓ t delta) k s)
    (hres1 : IsSubdomainDirichletNonResonant (overlapLen10 ℓ t delta) k s)
    (hres0' : IsSubdomainDirichletNonResonant (overlapLenPrime01 ℓ t delta) k s)
    (hode0 : IsModeHelmholtzODE k s (Icc (-ℓ / 2) (overlapPos0 ℓ t delta)) uPrev0)
    (hbc0 : uPrev0 (-ℓ / 2) = 0)
    (hode1 : IsModeHelmholtzODE k s (Icc (overlapPos1 ℓ t delta) (ℓ / 2)) uNext1)
    (hbc1 : uNext1 (ℓ / 2) = 0)
    (htr : -derivWithin uNext1 (Icc (overlapPos1 ℓ t delta) (ℓ / 2)) (overlapPos1 ℓ t delta) +
        lam10 * uNext1 (overlapPos1 ℓ t delta) =
      -derivWithin uPrev0 (Icc (-ℓ / 2) (overlapPos0 ℓ t delta)) (overlapPos1 ℓ t delta) +
        lam10 * uPrev0 (overlapPos1 ℓ t delta)) :
    (lam10 + cavityDtNSymbol (overlapLen10 ℓ t delta) k s) * uNext1 (overlapPos1 ℓ t delta) =
      (lam10 - overlapDtNSymbol10 ℓ t delta k s) *
        (if s ^ 2 = k ^ 2 then (overlapLenPrime01 ℓ t delta / overlapLen01 ℓ t delta : ℂ)
         else Complex.sinh (modeExponent k s * overlapLenPrime01 ℓ t delta) /
           Complex.sinh (modeExponent k s * overlapLen01 ℓ t delta)) *
        uPrev0 (overlapPos0 ℓ t delta) := by
  let γ₀ := overlapPos0 ℓ t delta; let γ₁ := overlapPos1 ℓ t delta
  let l01 := overlapLen01 ℓ t delta; let l10 := overlapLen10 ℓ t delta
  let l01' := overlapLenPrime01 ℓ t delta
  have hγ0_lo : -ℓ / 2 < γ₀ := lt_of_lt_of_le hγ1_gt hγ_ord
  have hγ1_hi : γ₁ < ℓ / 2 := lt_of_le_of_lt hγ_ord hγ0_lt
  have hγ1_mem0 : γ₁ ∈ Icc (-ℓ / 2) γ₀ := ⟨hγ1_gt.le, hγ_ord⟩
  have hl01_pos : 0 < l01 := by dsimp [l01, γ₀] at *; rw [← overlapPos0_sub_neg_half]; linarith
  have hl01'_pos : 0 < l01' := by dsimp [l01', γ₁] at *; rw [← overlapPos1_sub_neg_half]; linarith
  have hl01_eq : γ₀ - (-ℓ / 2) = l01 := overlapPos0_sub_neg_half ℓ t delta
  have hl10_eq : ℓ / 2 - γ₁ = l10 := half_sub_overlapPos1 ℓ t delta
  have hl01'_eq : γ₁ - (-ℓ / 2) = l01' := overlapPos1_sub_neg_half ℓ t delta
  have hl01_eqC : (γ₀ : ℂ) - ((-ℓ / 2 : ℝ) : ℂ) = l01 := by rw [← hl01_eq]; push_cast; rfl
  have hl01'_eqC : (γ₁ : ℂ) - ((-ℓ / 2 : ℝ) : ℂ) = l01' := by rw [← hl01'_eq]; push_cast; rfl
  have hres0_int : IsSubdomainDirichletNonResonant (γ₀ - (-ℓ / 2)) k s := hl01_eq ▸ hres0
  have hres1_int : IsSubdomainDirichletNonResonant (ℓ / 2 - γ₁) k s := hl10_eq ▸ hres1
  have hd1 := derivWithin_left_of_isModeHelmholtzODE_of_right_eq_zero hγ1_hi hres1_int hode1 hbc1
  rw [hl10_eq] at hd1
  by_cases hs : s ^ 2 = k ^ 2
  · rw [ite_eq_left hs]
    have hval0 : uPrev0 γ₁ = uPrev0 γ₀ * ((l01' : ℂ) / (l01 : ℂ)) := by
      have h := eq_div_sub_of_isModeHelmholtzODE_of_left_eq_zero hγ0_lo hs hode0 hbc0 hγ1_mem0
      rwa [show (γ₁ : ℂ) - ((-ℓ / 2 : ℝ) : ℂ) = l01' from hl01'_eqC,
        show (γ₀ : ℂ) - ((-ℓ / 2 : ℝ) : ℂ) = l01 from hl01_eqC] at h
    have hd0 : derivWithin uPrev0 (Icc (-ℓ / 2) γ₀) γ₁ =
        (overlapDtNSymbol10 ℓ t delta k s : ℂ) * ((l01' : ℂ) / (l01 : ℂ)) * uPrev0 γ₀ := by
      rw [derivWithin_eq_const_of_isModeHelmholtzODE hγ0_lo hs hode0 hγ1_mem0]
      have hdr := eq_linear_of_isModeHelmholtzODE hγ0_lo hs hode0 (right_mem_Icc.mpr hγ0_lo.le)
      rw [hbc0, zero_add, show (γ₀ : ℂ) - ((-ℓ / 2 : ℝ) : ℂ) = l01 from hl01_eqC] at hdr
      rw [overlapDtNSymbol10_def, cavityDtNSymbol_of_eq hs]
      have hl01C : (l01 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl01_pos.ne'
      have hl01'C : (l01' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl01'_pos.ne'
      have hdu_l : derivWithin uPrev0 (Icc (-ℓ / 2) γ₀) (-ℓ / 2) = uPrev0 γ₀ / (l01 : ℂ) := by
        rw [hdr, mul_div_cancel_right₀ _ hl01C]
      rw [hdu_l]; push_cast
      change uPrev0 γ₀ / (l01 : ℂ) = 1 / (l01' : ℂ) * ((l01' : ℂ) / (l01 : ℂ)) * uPrev0 γ₀
      field_simp [hl01C, hl01'C]
    change -derivWithin uNext1 (Icc γ₁ (ℓ / 2)) γ₁ + lam10 * uNext1 γ₁ =
      -derivWithin uPrev0 (Icc (-ℓ / 2) γ₀) γ₁ + lam10 * uPrev0 γ₁ at htr
    rw [hd1, hval0, hd0] at htr; linear_combination htr
  · rw [ite_eq_right hs]
    let α := modeExponent k s
    have hsinh01_ne : Complex.sinh (α * (l01 : ℂ)) ≠ 0 :=
      ((isSubdomainDirichletNonResonant_iff_sinh_ne_zero l01 k s).mp hres0).2 hs
    have hsinh01'_ne : Complex.sinh (α * (l01' : ℂ)) ≠ 0 :=
      ((isSubdomainDirichletNonResonant_iff_sinh_ne_zero l01' k s).mp hres0').2 hs
    have hval0 : uPrev0 γ₁ = uPrev0 γ₀ * (Complex.sinh (α * l01') / Complex.sinh (α * l01)) := by
      have h := eq_div_sinh_of_isModeHelmholtzODE_of_left_eq_zero hγ0_lo hs hres0_int hode0 hbc0
        hγ1_mem0
      rwa [show (γ₁ : ℂ) - ((-ℓ / 2 : ℝ) : ℂ) = l01' from hl01'_eqC,
        show (γ₀ : ℂ) - ((-ℓ / 2 : ℝ) : ℂ) = l01 from hl01_eqC] at h
    have hd0 : derivWithin uPrev0 (Icc (-ℓ / 2) γ₀) γ₁ =
        (α * Complex.cosh (α * l01') / Complex.sinh (α * l01)) * uPrev0 γ₀ := by
      have h := derivWithin_eq_mul_cosh_div_sinh_of_left_eq_zero hγ0_lo hs hres0_int hode0 hbc0
        hγ1_mem0
      rw [show (γ₁ : ℂ) - ((-ℓ / 2 : ℝ) : ℂ) = l01' from hl01'_eqC,
        show (γ₀ : ℂ) - ((-ℓ / 2 : ℝ) : ℂ) = l01 from hl01_eqC] at h
      rw [h]; ring
    have hsym : (overlapDtNSymbol10 ℓ t delta k s : ℂ) = α * Complex.coth (α * l01') := by
      rw [overlapDtNSymbol10_def, ofReal_cavityDtNSymbol_eq_modeExponent_mul_coth hs]
    change -derivWithin uNext1 (Icc γ₁ (ℓ / 2)) γ₁ + lam10 * uNext1 γ₁ =
      -derivWithin uPrev0 (Icc (-ℓ / 2) γ₀) γ₁ + lam10 * uPrev0 γ₁ at htr
    rw [hd1, hval0, hd0] at htr
    change (lam10 + ↑(cavityDtNSymbol l10 k s)) * uNext1 γ₁ =
      (lam10 - ↑(overlapDtNSymbol10 ℓ t delta k s)) *
        (Complex.sinh (α * ↑l01') / Complex.sinh (α * ↑l01)) * uPrev0 γ₀
    rw [hsym, Complex.coth_def]
    apply mul_right_cancel₀ (mul_ne_zero hsinh01_ne hsinh01'_ne)
    calc (lam10 + ↑(cavityDtNSymbol l10 k s)) * uNext1 γ₁ *
          (Complex.sinh (α * ↑l01) * Complex.sinh (α * ↑l01'))
        = (↑(cavityDtNSymbol l10 k s) * uNext1 γ₁ + lam10 * uNext1 γ₁) *
            (Complex.sinh (α * ↑l01) * Complex.sinh (α * ↑l01')) := by ring
      _ = (-(α * Complex.cosh (α * ↑l01') / Complex.sinh (α * ↑l01) * uPrev0 γ₀) +
            lam10 * (uPrev0 γ₀ * (Complex.sinh (α * ↑l01') / Complex.sinh (α * ↑l01)))) *
            (Complex.sinh (α * ↑l01) * Complex.sinh (α * ↑l01')) := by rw [htr]
      _ = (lam10 - α * (Complex.cosh (α * ↑l01') / Complex.sinh (α * ↑l01'))) *
            (Complex.sinh (α * ↑l01') / Complex.sinh (α * ↑l01)) * uPrev0 γ₀ *
            (Complex.sinh (α * ↑l01) * Complex.sinh (α * ↑l01')) := by
          field_simp [hsinh01_ne, hsinh01'_ne]; ring

/-- **Two-step overlapping Schwarz convergence factor formula (`\eqref{eq:fourier:rho:overlap}`).**
-/
theorem IsOverlappingFourierModeSchwarzStep.two_step_overlapConvFactorSq {ℓ t delta k s : ℝ}
    {lam01 lam10 : ℂ} {u0_0 u1_0 u0_1 u1_1 u0_2 u1_2 : ℝ → ℂ}
    (hγ1_gt : -ℓ / 2 < overlapPos1 ℓ t delta)
    (hγ_ord : overlapPos1 ℓ t delta ≤ overlapPos0 ℓ t delta)
    (hγ0_lt : overlapPos0 ℓ t delta < ℓ / 2)
    (hres0 : IsSubdomainDirichletNonResonant (overlapLen01 ℓ t delta) k s)
    (hres1 : IsSubdomainDirichletNonResonant (overlapLen10 ℓ t delta) k s)
    (hres0' : IsSubdomainDirichletNonResonant (overlapLenPrime01 ℓ t delta) k s)
    (hres1' : IsSubdomainDirichletNonResonant (overlapLenPrime10 ℓ t delta) k s)
    (hPrev0 : IsModeHelmholtzODE k s (Icc (-ℓ / 2) (overlapPos0 ℓ t delta)) u0_0)
    (hbcPrev0 : u0_0 (-ℓ / 2) = 0)
    (hPrev1 : IsModeHelmholtzODE k s (Icc (overlapPos1 ℓ t delta) (ℓ / 2)) u1_0)
    (hbcPrev1 : u1_0 (ℓ / 2) = 0)
    (hStep1 : IsOverlappingFourierModeSchwarzStep ℓ t delta k s lam01 lam10 u0_0 u1_0 u0_1 u1_1)
    (hStep2 : IsOverlappingFourierModeSchwarzStep ℓ t delta k s lam01 lam10 u0_1 u1_1 u0_2 u1_2)
    (hden0 : lam01 + cavityDtNSymbol (overlapLen01 ℓ t delta) k s ≠ 0)
    (hden1 : lam10 + cavityDtNSymbol (overlapLen10 ℓ t delta) k s ≠ 0) :
    u0_2 (overlapPos0 ℓ t delta) =
        overlapConvFactorSq ℓ t delta k s lam01 lam10 * u0_0 (overlapPos0 ℓ t delta) ∧
      u1_2 (overlapPos1 ℓ t delta) =
        overlapConvFactorSq ℓ t delta k s lam01 lam10 * u1_0 (overlapPos1 ℓ t delta) := by
  let l01 := overlapLen01 ℓ t delta; let l10 := overlapLen10 ℓ t delta
  let l01' := overlapLenPrime01 ℓ t delta; let l10' := overlapLenPrime10 ℓ t delta
  have hrel0_2 := overlapping_rel0 hγ1_gt hγ_ord hγ0_lt hres0 hres1 hres1' hStep2.1 hStep2.2.2.1
    hStep1.2.2.2.1 hStep1.2.2.2.2.2 hStep2.2.1
  have hrel1_1 := overlapping_rel1 hγ1_gt hγ_ord hγ0_lt hres0 hres1 hres0' hPrev0 hbcPrev0
    hStep1.2.2.2.1 hStep1.2.2.2.2.2 hStep1.2.2.2.2.1
  have hrel1_2 := overlapping_rel1 hγ1_gt hγ_ord hγ0_lt hres0 hres1 hres0' hStep1.1 hStep1.2.2.1
    hStep2.2.2.2.1 hStep2.2.2.2.2.2 hStep2.2.2.2.2.1
  have hrel0_1 := overlapping_rel0 hγ1_gt hγ_ord hγ0_lt hres0 hres1 hres1' hStep1.1 hStep1.2.2.1
    hPrev1 hbcPrev1 hStep1.2.1
  have hdamp_eq :
      (overlapDampingFactor ℓ t delta k s : ℂ) =
        (if s ^ 2 = k ^ 2 then (l10' / l10 : ℂ)
         else Complex.sinh (modeExponent k s * l10') / Complex.sinh (modeExponent k s * l10)) *
        (if s ^ 2 = k ^ 2 then (l01' / l01 : ℂ)
         else Complex.sinh (modeExponent k s * l01') / Complex.sinh (modeExponent k s * l01)) := by
    by_cases hs : s ^ 2 = k ^ 2
    · rw [ite_eq_left hs, ite_eq_left hs, overlapDampingFactor_def,
        ite_eq_right hs.not_lt, ite_eq_left hs]; push_cast; rfl
    · rw [ite_eq_right hs, ite_eq_right hs, ofReal_overlapDampingFactor_eq_sinh hs]
  rw [overlapConvFactorSq_def, hdamp_eq]
  have hlhs0 : (lam01 + cavityDtNSymbol l01 k s) * (lam10 + cavityDtNSymbol l10 k s) *
        u0_2 (overlapPos0 ℓ t delta) =
      ((lam01 - overlapDtNSymbol01 ℓ t delta k s) *
        (if s ^ 2 = k ^ 2 then (l10' / l10 : ℂ)
         else Complex.sinh (modeExponent k s * l10') /
           Complex.sinh (modeExponent k s * l10))) *
      ((lam10 - overlapDtNSymbol10 ℓ t delta k s) *
        (if s ^ 2 = k ^ 2 then (l01' / l01 : ℂ)
         else Complex.sinh (modeExponent k s * l01') /
           Complex.sinh (modeExponent k s * l01))) *
      u0_0 (overlapPos0 ℓ t delta) := by
    calc (lam01 + cavityDtNSymbol l01 k s) * (lam10 + cavityDtNSymbol l10 k s) *
          u0_2 (overlapPos0 ℓ t delta)
        = (lam10 + cavityDtNSymbol l10 k s) *
            ((lam01 + cavityDtNSymbol l01 k s) * u0_2 (overlapPos0 ℓ t delta)) := by ring
      _ = ((lam01 - overlapDtNSymbol01 ℓ t delta k s) *
            (if s ^ 2 = k ^ 2 then (l10' / l10 : ℂ)
             else Complex.sinh (modeExponent k s * l10') /
               Complex.sinh (modeExponent k s * l10))) *
            ((lam10 + cavityDtNSymbol l10 k s) * u1_1 (overlapPos1 ℓ t delta)) := by
          rw [hrel0_2]; ring
      _ = _ := by rw [hrel1_1]; ring
  have hlhs1 : (lam01 + cavityDtNSymbol l01 k s) * (lam10 + cavityDtNSymbol l10 k s) *
        u1_2 (overlapPos1 ℓ t delta) =
      ((lam10 - overlapDtNSymbol10 ℓ t delta k s) *
        (if s ^ 2 = k ^ 2 then (l01' / l01 : ℂ)
         else Complex.sinh (modeExponent k s * l01') /
           Complex.sinh (modeExponent k s * l01))) *
      ((lam01 - overlapDtNSymbol01 ℓ t delta k s) *
        (if s ^ 2 = k ^ 2 then (l10' / l10 : ℂ)
         else Complex.sinh (modeExponent k s * l10') /
           Complex.sinh (modeExponent k s * l10))) *
      u1_0 (overlapPos1 ℓ t delta) := by
    calc (lam01 + cavityDtNSymbol l01 k s) * (lam10 + cavityDtNSymbol l10 k s) *
          u1_2 (overlapPos1 ℓ t delta)
        = (lam01 + cavityDtNSymbol l01 k s) *
            ((lam10 + cavityDtNSymbol l10 k s) * u1_2 (overlapPos1 ℓ t delta)) := by ring
      _ = ((lam10 - overlapDtNSymbol10 ℓ t delta k s) *
            (if s ^ 2 = k ^ 2 then (l01' / l01 : ℂ)
             else Complex.sinh (modeExponent k s * l01') /
               Complex.sinh (modeExponent k s * l01))) *
            ((lam01 + cavityDtNSymbol l01 k s) * u0_1 (overlapPos0 ℓ t delta)) := by
          rw [hrel1_2]; ring
      _ = _ := by rw [hrel0_1]; ring
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero hden0 hden1)
    rw [hlhs0]; field_simp [hden0, hden1]
  · apply mul_left_cancel₀ (mul_ne_zero hden0 hden1)
    rw [hlhs1]; field_simp [hden0, hden1]

/-- **Evanescent-mode overlap damping:** for $s^2 > k^2$ and positive overlap $\delta > 0$ with
$0 < \ell'_{01}$ and $0 < \ell'_{10}$, `overlapDampingFactor` lies strictly in $(0, 1)$. -/
theorem overlapDampingFactor_pos_and_lt_one_of_gt {ℓ t delta k s : ℝ} (hs : k ^ 2 < s ^ 2)
    (hdelta : 0 < delta) (h01' : 0 < overlapLenPrime01 ℓ t delta)
    (h10' : 0 < overlapLenPrime10 ℓ t delta) :
    0 < overlapDampingFactor ℓ t delta k s ∧ overlapDampingFactor ℓ t delta k s < 1 := by
  have hα : 0 < Real.sqrt (s ^ 2 - k ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hs)
  have hlt01 : overlapLenPrime01 ℓ t delta < overlapLen01 ℓ t delta := by
    rw [overlapLenPrime01_def, overlapLen01_def]; linarith
  have hlt10 : overlapLenPrime10 ℓ t delta < overlapLen10 ℓ t delta := by
    rw [overlapLenPrime10_def, overlapLen10_def]; linarith
  have hs01_pos : 0 < Real.sinh (overlapLen01 ℓ t delta * Real.sqrt (s ^ 2 - k ^ 2)) :=
    Real.sinh_pos_iff.mpr (mul_pos (h01'.trans hlt01) hα)
  have hs10_pos : 0 < Real.sinh (overlapLen10 ℓ t delta * Real.sqrt (s ^ 2 - k ^ 2)) :=
    Real.sinh_pos_iff.mpr (mul_pos (h10'.trans hlt10) hα)
  have hr01_pos : 0 < Real.sinh (overlapLenPrime01 ℓ t delta * Real.sqrt (s ^ 2 - k ^ 2)) /
      Real.sinh (overlapLen01 ℓ t delta * Real.sqrt (s ^ 2 - k ^ 2)) :=
    div_pos (Real.sinh_pos_iff.mpr (mul_pos h01' hα)) hs01_pos
  have hr10_pos : 0 < Real.sinh (overlapLenPrime10 ℓ t delta * Real.sqrt (s ^ 2 - k ^ 2)) /
      Real.sinh (overlapLen10 ℓ t delta * Real.sqrt (s ^ 2 - k ^ 2)) :=
    div_pos (Real.sinh_pos_iff.mpr (mul_pos h10' hα)) hs10_pos
  have hr01_lt : Real.sinh (overlapLenPrime01 ℓ t delta * Real.sqrt (s ^ 2 - k ^ 2)) /
      Real.sinh (overlapLen01 ℓ t delta * Real.sqrt (s ^ 2 - k ^ 2)) < 1 :=
    (div_lt_one hs01_pos).mpr (Real.sinh_strictMono (mul_lt_mul_of_pos_right hlt01 hα))
  have hr10_lt : Real.sinh (overlapLenPrime10 ℓ t delta * Real.sqrt (s ^ 2 - k ^ 2)) /
      Real.sinh (overlapLen10 ℓ t delta * Real.sqrt (s ^ 2 - k ^ 2)) < 1 :=
    (div_lt_one hs10_pos).mpr (Real.sinh_strictMono (mul_lt_mul_of_pos_right hlt10 hα))
  rw [overlapDampingFactor_def, ite_eq_right hs.not_gt, ite_eq_right hs.ne']
  refine ⟨mul_pos hr10_pos hr01_pos, ?_⟩
  nlinarith

/-- **Propagating-mode non-monotone oscillation witness:** in the propagating regime ($s^2 < k^2$),
`overlapDampingFactor` can strictly exceed $1$. -/
theorem exists_propagating_overlapDampingFactor_gt_one_witness :
    ∃ (ℓ t delta k s : ℝ),
      0 < ℓ ∧ t ∈ Ioo (0 : ℝ) 1 ∧ 0 < delta ∧
      0 < overlapLenPrime01 ℓ t delta ∧ 0 < overlapLenPrime10 ℓ t delta ∧
      s ^ 2 < k ^ 2 ∧ 1 < overlapDampingFactor ℓ t delta k s := by
  refine ⟨4 * Real.pi / 3, 1 / 2, Real.pi / 6, 1, 0, by positivity, ⟨by norm_num, by norm_num⟩,
    by positivity, ?_, ?_, by norm_num, ?_⟩
  · rw [overlapLenPrime01_def, interfacePos_def]; linarith [Real.pi_pos]
  · rw [overlapLenPrime10_def, interfacePos_def]; linarith [Real.pi_pos]
  · have hγ : interfacePos (4 * Real.pi / 3) (1 / 2) = 0 := by rw [interfacePos_def]; ring
    have hl : overlapLen01 (4 * Real.pi / 3) (1 / 2) (Real.pi / 6) = 5 * Real.pi / 6 := by
      rw [overlapLen01_def, hγ]; ring
    have hl10 : overlapLen10 (4 * Real.pi / 3) (1 / 2) (Real.pi / 6) = 5 * Real.pi / 6 := by
      rw [overlapLen10_def, hγ]; ring
    have hl' : overlapLenPrime01 (4 * Real.pi / 3) (1 / 2) (Real.pi / 6) = Real.pi / 2 := by
      rw [overlapLenPrime01_def, hγ]; ring
    have hl10' : overlapLenPrime10 (4 * Real.pi / 3) (1 / 2) (Real.pi / 6) = Real.pi / 2 := by
      rw [overlapLenPrime10_def, hγ]; ring
    have hsqrt : Real.sqrt ((1 : ℝ) ^ 2 - (0 : ℝ) ^ 2) = 1 := by norm_num
    rw [overlapDampingFactor_def, ite_eq_left (by norm_num : (0 : ℝ) ^ 2 < 1 ^ 2),
      hl, hl10, hl', hl10', hsqrt, mul_one, mul_one, Real.sin_pi_div_two]
    have h56 : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
      rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_six]
    rw [h56]; norm_num

/-- Witness for Source Erratum 2: substituting `modeExponent k s` ($= -i\sqrt{k^2 - s^2}$)
literally into `\eqref{eq:fourier:rho:overlap:prop}` fails to vanish when $\lambda_{01}$ equals the
optimal overlapping DtN symbol `\eqref{eq:close:lambda:dtn:overlap}`. -/
theorem literal_overlapPropFormula_modeExponent_ne_zero_witness :
    let ℓ : ℝ := Real.pi
    let t : ℝ := 1 / 2
    let delta : ℝ := Real.pi / 4
    let k : ℝ := 1
    let s : ℝ := 0
    let α := modeExponent k s
    let lam01 : ℂ := overlapDtNSymbol01 ℓ t delta k s
    let l10' := overlapLenPrime10 ℓ t delta
    lam01 - α * (Complex.cos (α * l10') / Complex.sin (α * l10')) ≠ 0 := by
  intro ℓ t delta k s α lam01 l10'
  have hl10' : l10' = Real.pi / 4 := by
    dsimp [l10', overlapLenPrime10_def, interfacePos_def, ℓ, t, delta]; ring
  have hα : α = -Complex.I := by
    dsimp [α]; rw [modeExponent_of_lt (by norm_num : s ^ 2 < k ^ 2)]; norm_num [k, s]
  have hlam : lam01 = (1 : ℂ) := by
    dsimp [lam01, overlapDtNSymbol01_def, overlapLenPrime10_def, interfacePos_def, ℓ, t, delta]
    rw [cavityDtNSymbol_of_lt (by norm_num : s ^ 2 < k ^ 2)]
    have hlen : (Real.pi / 2 - (1 / 2 * Real.pi - Real.pi / 2) - Real.pi / 4) *
        Real.sqrt ((1 : ℝ) ^ 2 - (0 : ℝ) ^ 2) = Real.pi / 4 := by norm_num; ring
    have hsqrt1 : Real.sqrt ((1 : ℝ) ^ 2 - (0 : ℝ) ^ 2) = 1 := by norm_num
    rw [hlen, hsqrt1, one_mul, Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
      div_self (by norm_num)]
    simp
  have htrig : α * (Complex.cos (α * l10') / Complex.sin (α * l10')) =
      (Real.coth (Real.pi / 4) : ℂ) := by
    rw [hα, hl10']
    have harg : -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = -(((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
      ring
    rw [harg, Complex.cos_neg, Complex.sin_neg, Complex.cos_mul_I, Complex.sin_mul_I]
    have hne : Complex.sinh ((Real.pi / 4 : ℝ) : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sinh, Complex.ofReal_ne_zero]
      exact (Real.sinh_pos_iff.mpr (by positivity)).ne'
    have hrew : -Complex.I * (Complex.cosh ((Real.pi / 4 : ℝ) : ℂ) /
        -(Complex.sinh ((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) =
        Complex.cosh ((Real.pi / 4 : ℝ) : ℂ) / Complex.sinh ((Real.pi / 4 : ℝ) : ℂ) := by
      field_simp [hne, Complex.I_ne_zero]
    rw [hrew, ← Complex.coth_def, Complex.coth_ofReal]
  rw [hlam, htrig, show (1 : ℂ) - (Real.coth (Real.pi / 4) : ℂ) =
      ((1 - Real.coth (Real.pi / 4) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_ne_zero]
  linarith [Real.one_lt_coth_of_pos (by positivity : 0 < Real.pi / 4)]

end OverlappingSchwarz

end Papers.arxiv_2205_06518

end
