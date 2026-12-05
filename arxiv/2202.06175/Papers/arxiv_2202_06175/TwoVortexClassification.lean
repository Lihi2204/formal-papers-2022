module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nataliya A. Balabanova, "A Hamiltonian approach for point vortices on non-orientable surfaces II:
the Klein bottle", arXiv:2202.06175v1, https://arxiv.org/abs/2202.06175.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Papers.arxiv_2202_06175.TwoVortices

/-!
# Critical Points, Singularities, and Stationary Classification for Two Vortices (Section 5)

Formalization of Lemma 5.1, Lemma 5.2, and the instantaneous/coalescence classification parts of
Theorem 5.3 in `main.tex` (`arXiv:2202.06175v1`, Section 5,
lines 984–1044; ODE trajectory and level-set dynamics follow in `TwoVortexDynamics` and
`TwoVortexDrifts`):

- `singleVortexVerticalFlowKernel`, `singleVortexVerticalFlowKernel_eq_zero_of_xi_eq_int_mul_pi`,
  `singleVortexVerticalFlowKernel_eq_zero_iff`, `singleVortexVerticalFlowKernel_pos_of_mem_Ioo`,
  `singleVortexVerticalFlowKernel_neg_of_mem_Ioo`, `reducedHamiltonian_deriv_xi_eq_zero_iff`,
  `reducedHamiltonian_critical_point_xi_eq`, `reducedHamiltonian_critical_point_mem_axes`, and
  `reducedHamiltonian_critical_point_xi_pi_witness` (Lemma 5.1, line 984): critical points of the
  reduced Hamiltonian belong unconditionally to $x_1 - x_2 = 0, \pm\pi$ (settling even the
  $y_1 \neq y_2$ case via `UpperHalfPlane.re_logDeriv_thetaOne_pos`), and $Y_1$ has strict constant
  sign on $(0, \pi)$ and $(-\pi, 0)$.
- `reducedHamiltonian_singular_iff_xi_zero` and `reducedHamiltonian_singular_iff_xi_pi`
  (Lemma 5.2, line 1008): exact classification of singular (collision) points on $x = 0, \pm\pi$.
- Region I/II coalescence limits and stationary momentum criteria (Theorem 5.3, line 1027):
  `twoVortex_weighted_velX_add`, `mem_closure_nonCollidingKleinComplex_pair`,
  `twoVortex_closePair_velX_limit`, `twoVortex_stationary_pair_momentum_iff`,
  `twoVortex_weighted_velX_sub`, `mem_closure_nonCollidingKleinComplex_oppositePair`,
  `twoVortex_oppositePair_velX_limit`, `twoVortex_stationary_oppositePair_momentum_iff`, and
  `erratum_regionII_stationary_momentum_counterexample`.

## Main declarations

- `singleVortexVerticalFlowKernel`, `singleVortexVerticalFlowKernel_eq_zero_iff`,
  `singleVortexVerticalFlowKernel_pos_of_mem_Ioo`, `singleVortexVerticalFlowKernel_neg_of_mem_Ioo`
- `reducedHamiltonian_deriv_xi_eq_zero_iff`, `reducedHamiltonian_critical_point_xi_eq`,
  `reducedHamiltonian_critical_point_mem_axes`, `reducedHamiltonian_critical_point_xi_pi_witness`
- `reducedHamiltonian_singular_iff_xi_zero`, `reducedHamiltonian_singular_iff_xi_pi`
- `twoVortex_weighted_velX_add`, `twoVortex_closePair_velX_limit`,
  `twoVortex_stationary_pair_momentum_iff`, `twoVortex_weighted_velX_sub`,
  `twoVortex_oppositePair_velX_limit`, `twoVortex_stationary_oppositePair_momentum_iff`,
  `erratum_regionII_stationary_momentum_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2202.06175v1`), Section 5 (lines 984–1044).

## Source discrepancies

- `erratum_regionII_stationary_momentum_counterexample`: documents that line 1036 states
  $C \in \{0, \pm\frac{\pi}{4}(\Gamma_1 + \Gamma_2), \pm\frac{\pi}{2}(\Gamma_1 + \Gamma_2)\}$
  for both Regions I and II, whereas Region II opposite-copy pairs carry momentum
  $C = (\Gamma_1 - \Gamma_2) y_0$ and require $\Gamma_1 - \Gamma_2$; see
  `Papers/arxiv-2202.06175/README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open Complex Filter Real Topology
open scoped ComplexConjugate Real UpperHalfPlane

namespace Papers.arxiv_2202_06175

/-! ### 1. Critical Points on $x_1 - x_2 = 0, \pm\pi$ (Lemma 5.1, Line 984) -/

/-- The solitary-vortex vertical-flow kernel
$$Y_1(\xi, y_1, y_2) = \mathrm{Re}\left(
  \frac{\theta_1'}{\theta_1}\left(\frac{\xi + i(y_1 - y_2)}{2}\right)
  - \frac{\theta_2'}{\theta_2}\left(\frac{\xi + i(y_1 + y_2)}{2}\right)\right)$$
governing $\dot{y}_1 = \frac{\Gamma_2}{4\pi} Y_1(\xi, y_1, y_2)$ (Section 5, line 987). -/
def singleVortexVerticalFlowKernel (ξ y₁ y₂ : ℝ) : ℝ :=
  (logDeriv tauHalf.thetaOne (((ξ : ℂ) + Complex.I * (y₁ - y₂)) / 2)).re -
    (logDeriv tauHalf.thetaTwo (((ξ : ℂ) + Complex.I * (y₁ + y₂)) / 2)).re

/-- Definitional unfolding of `singleVortexVerticalFlowKernel`. -/
theorem singleVortexVerticalFlowKernel_def (ξ y₁ y₂ : ℝ) :
    singleVortexVerticalFlowKernel ξ y₁ y₂ =
      (logDeriv tauHalf.thetaOne (((ξ : ℂ) + Complex.I * (y₁ - y₂)) / 2)).re -
        (logDeriv tauHalf.thetaTwo (((ξ : ℂ) + Complex.I * (y₁ + y₂)) / 2)).re := rfl

theorem twoVortexVelY₁_eq_kernel (Γ₂ ξ y₁ y₂ : ℝ) :
    twoVortexVelY₁ Γ₂ ((ξ : ℂ) + Complex.I * y₁) (Complex.I * y₂) =
      (1 / (4 * π)) * Γ₂ * singleVortexVerticalFlowKernel ξ y₁ y₂ := by
  have h1 : (((ξ : ℂ) + Complex.I * (y₁ : ℂ)) - Complex.I * (y₂ : ℂ)) / 2 =
      (((ξ : ℂ) + Complex.I * ((y₁ - y₂ : ℝ) : ℂ)) / 2) := by
    push_cast; ring
  have h2 : (((ξ : ℂ) + Complex.I * (y₁ : ℂ)) - star (Complex.I * (y₂ : ℂ))) / 2 =
      (((ξ : ℂ) + Complex.I * ((y₁ + y₂ : ℝ) : ℂ)) / 2) := by
    simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast; ring
  simp only [twoVortexVelY₁_def, singleVortexVerticalFlowKernel, h1, h2]
  push_cast
  rfl

private lemma logDeriv_thetaOne_neg' (w : ℂ) :
    logDeriv tauHalf.thetaOne (-w) = -logDeriv tauHalf.thetaOne w :=
  UpperHalfPlane.logDeriv_thetaOne_neg tauHalf w

private lemma thetaOne_add_int_mul_pi_ne_zero {w : ℂ} (p : ℤ)
    (hw : tauHalf.thetaOne w ≠ 0) : tauHalf.thetaOne (w + (p : ℂ) * π) ≠ 0 := by
  induction p using Int.induction_on with
  | zero => simpa using hw
  | succ a ih =>
    rw [show w + ((a + 1 : ℤ) : ℂ) * π = (w + (a : ℂ) * π) + π by push_cast; ring,
      UpperHalfPlane.thetaOne_add_pi, neg_ne_zero]
    exact ih
  | pred a ih =>
    intro h0
    apply ih
    have hadd : tauHalf.thetaOne ((w + ((-(a : ℤ) - 1 : ℤ) : ℂ) * π) + π) =
        -tauHalf.thetaOne (w + ((-(a : ℤ) - 1 : ℤ) : ℂ) * π) :=
      UpperHalfPlane.thetaOne_add_pi tauHalf _
    rw [show (w + ((-(a : ℤ) - 1 : ℤ) : ℂ) * π) + π = w + ((-(a : ℤ) : ℤ) : ℂ) * π by
      push_cast; ring] at hadd
    rw [hadd, h0, neg_zero]

private lemma thetaTwo_add_int_mul_pi_ne_zero {w : ℂ} (p : ℤ)
    (hw : tauHalf.thetaTwo w ≠ 0) : tauHalf.thetaTwo (w + (p : ℂ) * π) ≠ 0 := by
  rw [UpperHalfPlane.thetaTwo_def] at hw ⊢
  rw [show w + (p : ℂ) * π + (π : ℂ) / 2 = (w + (π : ℂ) / 2) + (p : ℂ) * π by ring]
  exact thetaOne_add_int_mul_pi_ne_zero p hw

private lemma logDeriv_thetaOne_imag_re_eq_zero_of_ne {t : ℝ}
    (ht : tauHalf.thetaOne (Complex.I * (t : ℂ)) ≠ 0) :
    (logDeriv tauHalf.thetaOne (Complex.I * (t : ℂ))).re = 0 := by
  have hst : star (Complex.I * (t : ℂ)) = -(Complex.I * (t : ℂ)) := by
    apply Complex.ext <;> simp
  have hst_ne : tauHalf.thetaOne (-(Complex.I * (t : ℂ))) ≠ 0 := by
    rw [UpperHalfPlane.thetaOne_neg, neg_ne_zero]
    exact ht
  have hconj : star (logDeriv tauHalf.thetaOne (Complex.I * (t : ℂ))) =
      logDeriv tauHalf.thetaOne (star (Complex.I * (t : ℂ))) := by
    rw [logDeriv_apply, logDeriv_apply, deriv_thetaOne_conj_of_re_eq_zero re_tauHalf,
      ← UpperHalfPlane.thetaOne_conj_of_re_eq_zero re_tauHalf, Complex.star_def, map_div₀]
  have hneg : logDeriv tauHalf.thetaOne (-(Complex.I * (t : ℂ))) =
      -logDeriv tauHalf.thetaOne (Complex.I * (t : ℂ)) := by
    have hcomp := (UpperHalfPlane.differentiable_thetaOne tauHalf
      (-(Complex.I * (t : ℂ)))).hasDerivAt.comp (Complex.I * (t : ℂ)) (hasDerivAt_neg _)
    have hfun : (tauHalf.thetaOne ∘ Neg.neg) = fun u : ℂ ↦ -tauHalf.thetaOne u :=
      funext fun u ↦ UpperHalfPlane.thetaOne_neg tauHalf u
    rw [hfun] at hcomp
    have hderiv : deriv tauHalf.thetaOne (-(Complex.I * (t : ℂ))) =
        deriv tauHalf.thetaOne (Complex.I * (t : ℂ)) := by
      have hu := hcomp.unique (UpperHalfPlane.differentiable_thetaOne tauHalf _).hasDerivAt.neg
      linear_combination -hu
    rw [logDeriv_apply, logDeriv_apply, hderiv, UpperHalfPlane.thetaOne_neg, div_neg]
  rw [hst, hneg] at hconj
  have hre := congrArg Complex.re hconj
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
  linarith

private lemma logDeriv_thetaTwo_imag_re_eq_zero_of_ne {t : ℝ}
    (ht : tauHalf.thetaTwo (Complex.I * (t : ℂ)) ≠ 0) :
    (logDeriv tauHalf.thetaTwo (Complex.I * (t : ℂ))).re = 0 := by
  have hst : star (Complex.I * (t : ℂ)) = -(Complex.I * (t : ℂ)) := by
    apply Complex.ext <;> simp
  have hst_ne : tauHalf.thetaTwo (-(Complex.I * (t : ℂ))) ≠ 0 := by
    rw [UpperHalfPlane.thetaTwo_neg]
    exact ht
  have hconj : star (logDeriv tauHalf.thetaTwo (Complex.I * (t : ℂ))) =
      logDeriv tauHalf.thetaTwo (star (Complex.I * (t : ℂ))) := by
    rw [logDeriv_apply, logDeriv_apply, deriv_thetaTwo_conj_of_re_eq_zero re_tauHalf,
      ← UpperHalfPlane.thetaTwo_conj_of_re_eq_zero re_tauHalf, Complex.star_def, map_div₀]
  have hneg : logDeriv tauHalf.thetaTwo (-(Complex.I * (t : ℂ))) =
      -logDeriv tauHalf.thetaTwo (Complex.I * (t : ℂ)) := by
    have hcomp := (UpperHalfPlane.differentiable_thetaTwo tauHalf
      (-(Complex.I * (t : ℂ)))).hasDerivAt.comp (Complex.I * (t : ℂ)) (hasDerivAt_neg _)
    have hfun : (tauHalf.thetaTwo ∘ Neg.neg) = tauHalf.thetaTwo :=
      funext fun u ↦ UpperHalfPlane.thetaTwo_neg tauHalf u
    rw [hfun] at hcomp
    have hderiv : deriv tauHalf.thetaTwo (-(Complex.I * (t : ℂ))) =
        -deriv tauHalf.thetaTwo (Complex.I * (t : ℂ)) := by
      have hu := hcomp.unique (UpperHalfPlane.differentiable_thetaTwo tauHalf _).hasDerivAt
      linear_combination -hu
    rw [logDeriv_apply, logDeriv_apply, hderiv, UpperHalfPlane.thetaTwo_neg, neg_div]
  rw [hst, hneg] at hconj
  have hre := congrArg Complex.re hconj
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
  linarith

private lemma logDeriv_thetaOne_half_pi_shift' (w : ℂ) :
    logDeriv tauHalf.thetaOne (w + π / 2) = logDeriv tauHalf.thetaTwo w := by
  have hfun : (tauHalf.thetaOne ∘ fun u : ℂ ↦ u + (π : ℂ) / 2) = tauHalf.thetaTwo :=
    funext fun u ↦ (UpperHalfPlane.thetaTwo_def tauHalf u).symm
  have hcomp :=
    (UpperHalfPlane.differentiable_thetaOne tauHalf (w + π / 2)).hasDerivAt.scomp w
      ((hasDerivAt_id' w).add_const ((π : ℂ) / 2))
  rw [hfun, one_smul] at hcomp
  have hderiv : deriv tauHalf.thetaOne (w + π / 2) = deriv tauHalf.thetaTwo w :=
    hcomp.unique (UpperHalfPlane.differentiable_thetaTwo tauHalf w).hasDerivAt
  rw [logDeriv_apply, logDeriv_apply, hderiv, UpperHalfPlane.thetaTwo_def]

private lemma logDeriv_thetaOne_half_pi_shift_of_ne {w : ℂ} (hw : tauHalf.thetaTwo w ≠ 0) :
    logDeriv tauHalf.thetaOne (w + π / 2) = logDeriv tauHalf.thetaTwo w := by
  have hfun : (tauHalf.thetaOne ∘ fun u : ℂ ↦ u + (π : ℂ) / 2) = tauHalf.thetaTwo :=
    funext fun u ↦ (UpperHalfPlane.thetaTwo_def tauHalf u).symm
  have hcomp :=
    (UpperHalfPlane.differentiable_thetaOne tauHalf (w + π / 2)).hasDerivAt.scomp w
      ((hasDerivAt_id' w).add_const ((π : ℂ) / 2))
  rw [hfun, one_smul] at hcomp
  have hderiv : deriv tauHalf.thetaOne (w + π / 2) = deriv tauHalf.thetaTwo w :=
    hcomp.unique (UpperHalfPlane.differentiable_thetaTwo tauHalf w).hasDerivAt
  have hw1 : tauHalf.thetaOne (w + π / 2) ≠ 0 := by
    rwa [← UpperHalfPlane.thetaTwo_def]
  rw [logDeriv_apply, logDeriv_apply]
  exact (div_eq_div_iff hw1 hw).mpr (by rw [hderiv, UpperHalfPlane.thetaTwo_def])

private lemma logDeriv_thetaTwo_half_pi_shift_of_ne {w : ℂ} (hw : tauHalf.thetaOne w ≠ 0) :
    logDeriv tauHalf.thetaTwo (w + π / 2) = logDeriv tauHalf.thetaOne w := by
  have hfun : (tauHalf.thetaTwo ∘ fun u : ℂ ↦ u + (π : ℂ) / 2) =
      fun u : ℂ ↦ -tauHalf.thetaOne u :=
    funext fun u ↦ by
      dsimp only [Function.comp_apply]
      rw [UpperHalfPlane.thetaTwo_def, show u + (π : ℂ) / 2 + (π : ℂ) / 2 = u + (π : ℂ) by ring,
        UpperHalfPlane.thetaOne_add_pi]
  have hcomp :=
    (UpperHalfPlane.differentiable_thetaTwo tauHalf (w + π / 2)).hasDerivAt.scomp w
      ((hasDerivAt_id' w).add_const ((π : ℂ) / 2))
  rw [hfun, one_smul] at hcomp
  have hderiv : deriv tauHalf.thetaTwo (w + π / 2) = -deriv tauHalf.thetaOne w :=
    hcomp.unique (UpperHalfPlane.differentiable_thetaOne tauHalf w).hasDerivAt.neg
  have hth2 : tauHalf.thetaTwo (w + π / 2) = -tauHalf.thetaOne w := by
    rw [UpperHalfPlane.thetaTwo_def, show w + (π : ℂ) / 2 + (π : ℂ) / 2 = w + (π : ℂ) by ring,
      UpperHalfPlane.thetaOne_add_pi]
  have hw2 : tauHalf.thetaTwo (w + π / 2) ≠ 0 := by
    rw [hth2, neg_ne_zero]; exact hw
  rw [logDeriv_apply, logDeriv_apply]
  exact (div_eq_div_iff hw2 hw).mpr (by rw [hderiv, hth2]; ring)

private lemma logDeriv_thetaTwo_half_pi_shift' (w : ℂ) :
    logDeriv tauHalf.thetaTwo (w + π / 2) = logDeriv tauHalf.thetaOne w := by
  have hfun : (tauHalf.thetaTwo ∘ fun u : ℂ ↦ u + (π : ℂ) / 2) =
      fun u : ℂ ↦ -tauHalf.thetaOne u :=
    funext fun u ↦ by
      dsimp only [Function.comp_apply]
      rw [UpperHalfPlane.thetaTwo_def, show u + (π : ℂ) / 2 + (π : ℂ) / 2 = u + (π : ℂ) by ring,
        UpperHalfPlane.thetaOne_add_pi]
  have hcomp :=
    (UpperHalfPlane.differentiable_thetaTwo tauHalf (w + π / 2)).hasDerivAt.scomp w
      ((hasDerivAt_id' w).add_const ((π : ℂ) / 2))
  rw [hfun, one_smul] at hcomp
  have hderiv : deriv tauHalf.thetaTwo (w + π / 2) = -deriv tauHalf.thetaOne w :=
    hcomp.unique (UpperHalfPlane.differentiable_thetaOne tauHalf w).hasDerivAt.neg
  rw [logDeriv_apply, logDeriv_apply, hderiv, UpperHalfPlane.thetaTwo_def,
    show w + (π : ℂ) / 2 + (π : ℂ) / 2 = w + (π : ℂ) by ring, UpperHalfPlane.thetaOne_add_pi,
    neg_div_neg_eq]

private lemma logDeriv_thetaOne_add_int_mul_pi' (w : ℂ) (p : ℤ) :
    logDeriv tauHalf.thetaOne (w + (p : ℂ) * π) = logDeriv tauHalf.thetaOne w := by
  induction p using Int.induction_on with
  | zero => simp
  | succ a ih =>
    rw [show w + ((a + 1 : ℤ) : ℂ) * π =
          ((w + ((a : ℤ) : ℂ) * π) + (π : ℂ) / 2) + (π : ℂ) / 2 by push_cast; ring,
      logDeriv_thetaOne_half_pi_shift', logDeriv_thetaTwo_half_pi_shift', ih]
  | pred a ih =>
    have hs : logDeriv tauHalf.thetaOne (w + ((-(a : ℤ) - 1 : ℤ) : ℂ) * π + π) =
        logDeriv tauHalf.thetaOne (w + ((-(a : ℤ) - 1 : ℤ) : ℂ) * π) := by
      rw [show w + ((-(a : ℤ) - 1 : ℤ) : ℂ) * π + π =
          ((w + ((-(a : ℤ) - 1 : ℤ) : ℂ) * π) + (π : ℂ) / 2) + (π : ℂ) / 2 by ring,
        logDeriv_thetaOne_half_pi_shift', logDeriv_thetaTwo_half_pi_shift']
    rw [show w + ((-(a : ℤ) - 1 : ℤ) : ℂ) * π + π = w + ((-(a : ℤ) : ℤ) : ℂ) * π by
      push_cast; ring] at hs
    exact hs.symm.trans ih

private lemma logDeriv_thetaOne_add_int_mul_pi_of_ne {w : ℂ} (p : ℤ)
    (hw : tauHalf.thetaOne w ≠ 0) :
    logDeriv tauHalf.thetaOne (w + (p : ℂ) * π) = logDeriv tauHalf.thetaOne w := by
  induction p using Int.induction_on with
  | zero => simp
  | succ a ih =>
    have hwa : tauHalf.thetaOne (w + ((a : ℤ) : ℂ) * π) ≠ 0 := thetaOne_add_int_mul_pi_ne_zero a hw
    have hwa2 : tauHalf.thetaTwo (w + ((a : ℤ) : ℂ) * π + (π : ℂ) / 2) ≠ 0 := by
      rw [UpperHalfPlane.thetaTwo_def,
        show w + ((a : ℤ) : ℂ) * π + (π : ℂ) / 2 + (π : ℂ) / 2 =
          (w + ((a : ℤ) : ℂ) * π) + (π : ℂ) by ring,
        UpperHalfPlane.thetaOne_add_pi, neg_ne_zero]
      exact hwa
    rw [show w + ((a + 1 : ℤ) : ℂ) * π =
          ((w + ((a : ℤ) : ℂ) * π) + (π : ℂ) / 2) + (π : ℂ) / 2 by push_cast; ring,
      logDeriv_thetaOne_half_pi_shift_of_ne hwa2,
      logDeriv_thetaTwo_half_pi_shift_of_ne hwa, ih]
  | pred a ih =>
    have hwa : tauHalf.thetaOne (w + ((-(a : ℤ) - 1 : ℤ) : ℂ) * π) ≠ 0 :=
      thetaOne_add_int_mul_pi_ne_zero (-a - 1) hw
    have hwa2 : tauHalf.thetaTwo (w + ((-(a : ℤ) - 1 : ℤ) : ℂ) * π + (π : ℂ) / 2) ≠ 0 := by
      rw [UpperHalfPlane.thetaTwo_def,
        show w + ((-(a : ℤ) - 1 : ℤ) : ℂ) * π + (π : ℂ) / 2 + (π : ℂ) / 2 =
          (w + ((-(a : ℤ) - 1 : ℤ) : ℂ) * π) + (π : ℂ) by ring,
        UpperHalfPlane.thetaOne_add_pi, neg_ne_zero]
      exact hwa
    have hs : logDeriv tauHalf.thetaOne (w + ((-(a : ℤ) - 1 : ℤ) : ℂ) * π + π) =
        logDeriv tauHalf.thetaOne (w + ((-(a : ℤ) - 1 : ℤ) : ℂ) * π) := by
      rw [show w + ((-(a : ℤ) - 1 : ℤ) : ℂ) * π + π =
          ((w + ((-(a : ℤ) - 1 : ℤ) : ℂ) * π) + (π : ℂ) / 2) + (π : ℂ) / 2 by ring,
        logDeriv_thetaOne_half_pi_shift_of_ne hwa2,
        logDeriv_thetaTwo_half_pi_shift_of_ne hwa]
    rw [show w + ((-(a : ℤ) - 1 : ℤ) : ℂ) * π + π = w + ((-(a : ℤ) : ℤ) : ℂ) * π by
      push_cast; ring] at hs
    exact hs.symm.trans ih

private lemma logDeriv_thetaTwo_add_int_mul_pi_of_ne {w : ℂ} (p : ℤ)
    (hw : tauHalf.thetaTwo w ≠ 0) :
    logDeriv tauHalf.thetaTwo (w + (p : ℂ) * π) = logDeriv tauHalf.thetaTwo w := by
  have hw2 : tauHalf.thetaTwo (w + (p : ℂ) * π) ≠ 0 := thetaTwo_add_int_mul_pi_ne_zero p hw
  have hw1 : tauHalf.thetaOne (w + (π : ℂ) / 2) ≠ 0 := by
    rwa [← UpperHalfPlane.thetaTwo_def]
  rw [← logDeriv_thetaOne_half_pi_shift_of_ne hw2,
    show w + (p : ℂ) * π + (π : ℂ) / 2 = (w + (π : ℂ) / 2) + (p : ℂ) * π by ring,
    logDeriv_thetaOne_add_int_mul_pi_of_ne p hw1,
    logDeriv_thetaOne_half_pi_shift_of_ne hw]

private lemma nonCollidingKleinComplex_two_theta_ne {ξ y₁ y₂ : ℝ}
    (hz : NonCollidingKleinComplex ![((ξ : ℂ) + Complex.I * y₁), Complex.I * y₂]) :
    tauHalf.thetaOne (((ξ : ℂ) + Complex.I * (y₁ - y₂)) / 2) ≠ 0 ∧
      tauHalf.thetaTwo (((ξ : ℂ) + Complex.I * (y₁ + y₂)) / 2) ≠ 0 := by
  rw [nonCollidingKleinComplex_iff_theta] at hz
  have h01 := hz 0 1 (by decide)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  have h1 : (((ξ : ℂ) + Complex.I * y₁) - Complex.I * y₂) / 2 =
      ((ξ : ℂ) + Complex.I * ((y₁ : ℂ) - (y₂ : ℂ))) / 2 := by ring
  have h2 : (((ξ : ℂ) + Complex.I * y₁) - star (Complex.I * y₂)) / 2 =
      ((ξ : ℂ) + Complex.I * ((y₁ : ℂ) + (y₂ : ℂ))) / 2 := by
    simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  exact ⟨by rw [← h1]; exact h01.1, by rw [← h2]; exact h01.2⟩

/-- Sufficiency for Lemma 5.1 on non-colliding configurations: whenever $\xi = k\pi$
($k \in \mathbb{Z}$, in particular $\xi = 0, \pm\pi$), the vertical velocity kernel
$Y_1(\xi, y_1, y_2)$ vanishes. -/
theorem singleVortexVerticalFlowKernel_eq_zero_of_xi_eq_int_mul_pi (k : ℤ) (y₁ y₂ : ℝ)
    (hz : NonCollidingKleinComplex
      ![((((k : ℝ) * π : ℝ) : ℂ) + Complex.I * y₁), Complex.I * y₂]) :
    singleVortexVerticalFlowKernel ((k : ℝ) * π) y₁ y₂ = 0 := by
  obtain ⟨hne1, hne2⟩ := nonCollidingKleinComplex_two_theta_ne hz
  rw [singleVortexVerticalFlowKernel]
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : (((((m + m : ℤ) : ℝ) * π : ℝ) : ℂ) + Complex.I * ((y₁ : ℂ) - (y₂ : ℂ))) / 2 =
        Complex.I * (((y₁ - y₂) / 2 : ℝ) : ℂ) + (m : ℂ) * π := by
      push_cast; ring
    have h2 : (((((m + m : ℤ) : ℝ) * π : ℝ) : ℂ) + Complex.I * ((y₁ : ℂ) + (y₂ : ℂ))) / 2 =
        Complex.I * (((y₁ + y₂) / 2 : ℝ) : ℂ) + (m : ℂ) * π := by
      push_cast; ring
    have hne1' : tauHalf.thetaOne (Complex.I * (((y₁ - y₂) / 2 : ℝ) : ℂ)) ≠ 0 := by
      rw [h1] at hne1
      have h := thetaOne_add_int_mul_pi_ne_zero (-m) hne1
      simpa [show Complex.I * (((y₁ - y₂) / 2 : ℝ) : ℂ) + (m : ℂ) * π +
          ((-m : ℤ) : ℂ) * π = Complex.I * (((y₁ - y₂) / 2 : ℝ) : ℂ) by push_cast; ring] using h
    have hne2' : tauHalf.thetaTwo (Complex.I * (((y₁ + y₂) / 2 : ℝ) : ℂ)) ≠ 0 := by
      rw [h2] at hne2
      have h := thetaTwo_add_int_mul_pi_ne_zero (-m) hne2
      simpa [show Complex.I * (((y₁ + y₂) / 2 : ℝ) : ℂ) + (m : ℂ) * π +
          ((-m : ℤ) : ℂ) * π = Complex.I * (((y₁ + y₂) / 2 : ℝ) : ℂ) by push_cast; ring] using h
    rw [h1, h2, logDeriv_thetaOne_add_int_mul_pi_of_ne m hne1',
      logDeriv_thetaTwo_add_int_mul_pi_of_ne m hne2',
      logDeriv_thetaOne_imag_re_eq_zero_of_ne hne1',
      logDeriv_thetaTwo_imag_re_eq_zero_of_ne hne2', sub_self]
  · have h1 :
        (((((2 * m + 1 : ℤ) : ℝ) * π : ℝ) : ℂ) + Complex.I * ((y₁ : ℂ) - (y₂ : ℂ))) / 2 =
        (Complex.I * (((y₁ - y₂) / 2 : ℝ) : ℂ) + (π : ℂ) / 2) + (m : ℂ) * π := by
      push_cast; ring
    have h2 :
        (((((2 * m + 1 : ℤ) : ℝ) * π : ℝ) : ℂ) + Complex.I * ((y₁ : ℂ) + (y₂ : ℂ))) / 2 =
        (Complex.I * (((y₁ + y₂) / 2 : ℝ) : ℂ) + (π : ℂ) / 2) + (m : ℂ) * π := by
      push_cast; ring
    have hne1_shift :
        tauHalf.thetaOne (Complex.I * (((y₁ - y₂) / 2 : ℝ) : ℂ) + (π : ℂ) / 2) ≠ 0 := by
      rw [h1] at hne1
      have h := thetaOne_add_int_mul_pi_ne_zero (-m) hne1
      simpa [show (Complex.I * (((y₁ - y₂) / 2 : ℝ) : ℂ) + (π : ℂ) / 2) + (m : ℂ) * π +
          ((-m : ℤ) : ℂ) * π =
          Complex.I * (((y₁ - y₂) / 2 : ℝ) : ℂ) + (π : ℂ) / 2 by push_cast; ring] using h
    have hne2_shift :
        tauHalf.thetaTwo (Complex.I * (((y₁ + y₂) / 2 : ℝ) : ℂ) + (π : ℂ) / 2) ≠ 0 := by
      rw [h2] at hne2
      have h := thetaTwo_add_int_mul_pi_ne_zero (-m) hne2
      simpa [show (Complex.I * (((y₁ + y₂) / 2 : ℝ) : ℂ) + (π : ℂ) / 2) + (m : ℂ) * π +
          ((-m : ℤ) : ℂ) * π =
          Complex.I * (((y₁ + y₂) / 2 : ℝ) : ℂ) + (π : ℂ) / 2 by push_cast; ring] using h
    have hne1' : tauHalf.thetaTwo (Complex.I * (((y₁ - y₂) / 2 : ℝ) : ℂ)) ≠ 0 := by
      rwa [UpperHalfPlane.thetaTwo_def]
    have hne2' : tauHalf.thetaOne (Complex.I * (((y₁ + y₂) / 2 : ℝ) : ℂ)) ≠ 0 := by
      intro h0
      apply hne2_shift
      rw [UpperHalfPlane.thetaTwo_def,
        show Complex.I * (((y₁ + y₂) / 2 : ℝ) : ℂ) + (π : ℂ) / 2 + (π : ℂ) / 2 =
          Complex.I * (((y₁ + y₂) / 2 : ℝ) : ℂ) + (π : ℂ) by ring,
        UpperHalfPlane.thetaOne_add_pi, h0, neg_zero]
    rw [h1, h2, logDeriv_thetaOne_add_int_mul_pi_of_ne m hne1_shift,
      logDeriv_thetaTwo_add_int_mul_pi_of_ne m hne2_shift,
      logDeriv_thetaOne_half_pi_shift_of_ne hne1',
      logDeriv_thetaTwo_half_pi_shift_of_ne hne2',
      logDeriv_thetaTwo_imag_re_eq_zero_of_ne hne1',
      logDeriv_thetaOne_imag_re_eq_zero_of_ne hne2', sub_self]

/-- Characterization of zeros of the vertical velocity kernel $Y_1(\xi, y_1, y_2)$ on any
non-colliding configuration: $Y_1(\xi, y_1, y_2) = 0 \iff \xi \in \pi\mathbb{Z}$.
Because `UpperHalfPlane.re_logDeriv_thetaOne_pos` holds for arbitrary imaginary parts
$v \in \mathbb{R}$, both the equal-height locus $y_1 = y_2$ and the general $y_1 \neq y_2$ regime
noted in Section 5 (line 997) follow unconditionally on the non-colliding domain. -/
theorem singleVortexVerticalFlowKernel_eq_zero_iff (ξ y₁ y₂ : ℝ)
    (hz : NonCollidingKleinComplex ![((ξ : ℂ) + Complex.I * y₁), Complex.I * y₂]) :
    singleVortexVerticalFlowKernel ξ y₁ y₂ = 0 ↔ ∃ k : ℤ, ξ = (k : ℝ) * π := by
  constructor
  · intro h0
    obtain ⟨hne1, hne2⟩ := nonCollidingKleinComplex_two_theta_ne hz
    rw [singleVortexVerticalFlowKernel] at h0
    have h2pi : 0 < 2 * π := by positivity
    let m : ℤ := ⌊(ξ + π) / (2 * π)⌋
    let r : ℝ := ξ / 2 - (m : ℝ) * π
    let v₁ : ℝ := (y₁ - y₂) / 2
    let v₂ : ℝ := (y₁ + y₂) / 2
    have hm_le : (m : ℝ) ≤ (ξ + π) / (2 * π) := Int.floor_le _
    have hm_lt : (ξ + π) / (2 * π) < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hr_lo : -(π / 2) ≤ r := by
      have h1 : (m : ℝ) * (2 * π) ≤ ξ + π := (le_div_iff₀ h2pi).mp hm_le
      dsimp only [r]
      linarith
    have hr_hi : r < π / 2 := by
      have h1 : ξ + π < ((m : ℝ) + 1) * (2 * π) := (div_lt_iff₀ h2pi).mp hm_lt
      dsimp only [r]
      linarith
    have hterm1 : (logDeriv tauHalf.thetaOne (((ξ : ℂ) + Complex.I * (y₁ - y₂)) / 2)).re =
        (logDeriv tauHalf.thetaOne ((r : ℂ) + Complex.I * (v₁ : ℂ))).re := by
      have harg : (((ξ : ℂ) + Complex.I * (y₁ - y₂)) / 2) =
          ((r : ℂ) + Complex.I * (v₁ : ℂ)) + (m : ℂ) * π := by
        dsimp only [r, v₁]; push_cast; ring
      have hne1' : tauHalf.thetaOne ((r : ℂ) + Complex.I * (v₁ : ℂ)) ≠ 0 := by
        rw [harg] at hne1
        have h := thetaOne_add_int_mul_pi_ne_zero (-m) hne1
        simpa [show ((r : ℂ) + Complex.I * (v₁ : ℂ)) + (m : ℂ) * π + ((-m : ℤ) : ℂ) * π =
          (r : ℂ) + Complex.I * (v₁ : ℂ) by push_cast; ring] using h
      rw [harg, logDeriv_thetaOne_add_int_mul_pi_of_ne m hne1']
    have hterm2 : (logDeriv tauHalf.thetaTwo (((ξ : ℂ) + Complex.I * (y₁ + y₂)) / 2)).re =
        (logDeriv tauHalf.thetaOne (((r + π / 2 : ℝ) : ℂ) + Complex.I * (v₂ : ℂ))).re := by
      have harg : (((ξ : ℂ) + Complex.I * (y₁ + y₂)) / 2) =
          ((r : ℂ) + Complex.I * (v₂ : ℂ)) + (m : ℂ) * π := by
        dsimp only [r, v₂]; push_cast; ring
      have hne2' : tauHalf.thetaTwo ((r : ℂ) + Complex.I * (v₂ : ℂ)) ≠ 0 := by
        rw [harg] at hne2
        have h := thetaTwo_add_int_mul_pi_ne_zero (-m) hne2
        simpa [show ((r : ℂ) + Complex.I * (v₂ : ℂ)) + (m : ℂ) * π + ((-m : ℤ) : ℂ) * π =
          (r : ℂ) + Complex.I * (v₂ : ℂ) by push_cast; ring] using h
      rw [harg, logDeriv_thetaTwo_add_int_mul_pi_of_ne m hne2',
        ← logDeriv_thetaOne_half_pi_shift_of_ne hne2']
      congr 2
      push_cast; ring
    have hhalf : UpperHalfPlane.imagAxis (1 / 2) (by norm_num) = tauHalf := rfl
    rw [hterm1, hterm2] at h0
    rcases lt_trichotomy r 0 with hr_neg | hr_zero | hr_pos
    · rcases eq_or_lt_of_le hr_lo with hr_eq | hr_gt
      · refine ⟨2 * m - 1, ?_⟩
        have hr_def : ξ / 2 - (m : ℝ) * π = -(π / 2) := hr_eq.symm
        push_cast; linarith
      · have hpos1 : 0 < (logDeriv tauHalf.thetaOne
            (((-r : ℝ) : ℂ) + Complex.I * ((-v₁ : ℝ) : ℂ))).re := by
          rw [← hhalf]
          exact UpperHalfPlane.re_logDeriv_thetaOne_pos (by norm_num) (by linarith) (by linarith)
        have hneg1 : (logDeriv tauHalf.thetaOne ((r : ℂ) + Complex.I * (v₁ : ℂ))).re < 0 := by
          have harg : (r : ℂ) + Complex.I * (v₁ : ℂ) =
              -(((-r : ℝ) : ℂ) + Complex.I * ((-v₁ : ℝ) : ℂ)) := by
            push_cast; ring
          rw [harg, logDeriv_thetaOne_neg', Complex.neg_re]
          linarith
        have hpos2 : 0 < (logDeriv tauHalf.thetaOne
            (((r + π / 2 : ℝ) : ℂ) + Complex.I * (v₂ : ℂ))).re := by
          rw [← hhalf]
          exact UpperHalfPlane.re_logDeriv_thetaOne_pos (by norm_num) (by linarith) (by linarith)
        linarith
    · refine ⟨2 * m, ?_⟩
      have hr_def : ξ / 2 - (m : ℝ) * π = 0 := hr_zero
      push_cast; linarith
    · have hpos1 :
          0 < (logDeriv tauHalf.thetaOne ((r : ℂ) + Complex.I * (v₁ : ℂ))).re := by
        rw [← hhalf]
        exact UpperHalfPlane.re_logDeriv_thetaOne_pos (by norm_num) hr_pos hr_hi
      have hpos_aux : 0 < (logDeriv tauHalf.thetaOne
          (((π / 2 - r : ℝ) : ℂ) + Complex.I * ((-v₂ : ℝ) : ℂ))).re := by
        rw [← hhalf]
        exact UpperHalfPlane.re_logDeriv_thetaOne_pos (t := 1 / 2) (u := π / 2 - r) (v := -v₂)
          (by norm_num) (by linarith) (by linarith)
      have hneg2 : (logDeriv tauHalf.thetaOne
          (((r + π / 2 : ℝ) : ℂ) + Complex.I * (v₂ : ℂ))).re < 0 := by
        have harg : ((r + π / 2 : ℝ) : ℂ) + Complex.I * (v₂ : ℂ) =
            -(((π / 2 - r : ℝ) : ℂ) + Complex.I * ((-v₂ : ℝ) : ℂ)) + (1 : ℤ) * π := by
          push_cast; ring
        rw [harg, logDeriv_thetaOne_add_int_mul_pi', logDeriv_thetaOne_neg', Complex.neg_re]
        linarith
      linarith
  · rintro ⟨k, rfl⟩
    exact singleVortexVerticalFlowKernel_eq_zero_of_xi_eq_int_mul_pi k y₁ y₂ hz

/-- Strict positivity of the vertical flow kernel $Y_1(\xi, y_1, y_2)$ on the open vertical
strip $\xi \in (0, \pi)$ for all $y_1, y_2 \in \mathbb{R}$ (Region III). -/
theorem singleVortexVerticalFlowKernel_pos_of_mem_Ioo {ξ : ℝ} (hξ0 : 0 < ξ) (hξπ : ξ < π)
    (y₁ y₂ : ℝ) :
    0 < singleVortexVerticalFlowKernel ξ y₁ y₂ := by
  rw [singleVortexVerticalFlowKernel]
  have hhalf : UpperHalfPlane.imagAxis (1 / 2) (by norm_num) = tauHalf := rfl
  have hr_pos : 0 < ξ / 2 := half_pos hξ0
  have hr_hi : ξ / 2 < π / 2 := by linarith
  have h1 : (((ξ : ℂ) + Complex.I * ((y₁ : ℂ) - (y₂ : ℂ))) / 2) =
      (((ξ / 2 : ℝ) : ℂ) + Complex.I * (((y₁ - y₂) / 2 : ℝ) : ℂ)) := by
    push_cast; ring
  have h2 : (((ξ : ℂ) + Complex.I * ((y₁ : ℂ) + (y₂ : ℂ))) / 2) =
      (((ξ / 2 : ℝ) : ℂ) + Complex.I * (((y₁ + y₂) / 2 : ℝ) : ℂ)) := by
    push_cast; ring
  have hpos1 : 0 < (logDeriv tauHalf.thetaOne
      (((ξ / 2 : ℝ) : ℂ) + Complex.I * (((y₁ - y₂) / 2 : ℝ) : ℂ))).re := by
    rw [← hhalf]
    exact UpperHalfPlane.re_logDeriv_thetaOne_pos (by norm_num) hr_pos hr_hi
  have hpos_aux : 0 < (logDeriv tauHalf.thetaOne
      (((π / 2 - ξ / 2 : ℝ) : ℂ) + Complex.I * ((-((y₁ + y₂) / 2) : ℝ) : ℂ))).re := by
    rw [← hhalf]
    exact UpperHalfPlane.re_logDeriv_thetaOne_pos (t := 1 / 2) (u := π / 2 - ξ / 2)
      (v := -((y₁ + y₂) / 2)) (by norm_num) (by linarith) (by linarith)
  have hneg2 : (logDeriv tauHalf.thetaTwo
      (((ξ / 2 : ℝ) : ℂ) + Complex.I * (((y₁ + y₂) / 2 : ℝ) : ℂ))).re < 0 := by
    have harg : (((ξ / 2 : ℝ) : ℂ) + Complex.I * (((y₁ + y₂) / 2 : ℝ) : ℂ)) + (π : ℂ) / 2 =
        -(((π / 2 - ξ / 2 : ℝ) : ℂ) + Complex.I * ((-((y₁ + y₂) / 2) : ℝ) : ℂ)) +
          (1 : ℤ) * π := by
      push_cast; ring
    rw [← logDeriv_thetaOne_half_pi_shift', harg, logDeriv_thetaOne_add_int_mul_pi',
      logDeriv_thetaOne_neg', Complex.neg_re]
    linarith
  rw [h1, h2]
  linarith

/-- Strict negativity of the vertical flow kernel $Y_1(\xi, y_1, y_2)$ on the open vertical
strip $\xi \in (-\pi, 0)$ for all $y_1, y_2 \in \mathbb{R}$. -/
theorem singleVortexVerticalFlowKernel_neg_of_mem_Ioo {ξ : ℝ} (hξπ : -π < ξ) (hξ0 : ξ < 0)
    (y₁ y₂ : ℝ) :
    singleVortexVerticalFlowKernel ξ y₁ y₂ < 0 := by
  have hpos := singleVortexVerticalFlowKernel_pos_of_mem_Ioo (neg_pos.mpr hξ0) (by linarith)
    (-y₁) (-y₂)
  have hodd : singleVortexVerticalFlowKernel (-ξ) (-y₁) (-y₂) =
      -singleVortexVerticalFlowKernel ξ y₁ y₂ := by
    rw [singleVortexVerticalFlowKernel, singleVortexVerticalFlowKernel]
    have h1 : ((((-ξ : ℝ) : ℂ) + Complex.I * (((-y₁ : ℝ) : ℂ) - ((-y₂ : ℝ) : ℂ))) / 2) =
        -(((ξ : ℂ) + Complex.I * ((y₁ : ℂ) - (y₂ : ℂ))) / 2) := by push_cast; ring
    have h2 : ((((-ξ : ℝ) : ℂ) + Complex.I * (((-y₁ : ℝ) : ℂ) + ((-y₂ : ℝ) : ℂ))) / 2) =
        -(((ξ : ℂ) + Complex.I * ((y₁ : ℂ) + (y₂ : ℂ))) / 2) := by push_cast; ring
    rw [h1, h2, logDeriv_thetaOne_neg', logDeriv_thetaTwo_odd, Complex.neg_re, Complex.neg_re]
    ring
  linarith

/-- Unconditional $\xi$-derivative characterization for `kleinTwoVortexReducedHamiltonian` on
any non-colliding configuration with $\Gamma_1, \Gamma_2 \neq 0$:
$\partial_\xi \mathcal{H}_{\mathrm{red}}(\Gamma_1, \Gamma_2, C, \xi, y_1) = 0 \iff
\xi \in \pi\mathbb{Z}$. -/
theorem reducedHamiltonian_deriv_xi_eq_zero_iff {Γ₁ Γ₂ : ℝ} (hΓ₁ : Γ₁ ≠ 0) (hΓ₂ : Γ₂ ≠ 0)
    (C ξ y₁ : ℝ)
    (hz : NonCollidingKleinComplex
      ![((ξ : ℂ) + Complex.I * y₁), Complex.I * ((C - Γ₁ * y₁) / Γ₂)]) :
    deriv (fun s : ℝ ↦ kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C s y₁) ξ = 0 ↔
      ∃ k : ℤ, ξ = (k : ℝ) * π := by
  have hd := (hasDerivAt_kleinTwoVortexReducedHamiltonian_xi Γ₁ hΓ₂ C ξ y₁ hz).deriv
  have hy2c : Complex.I * (((C : ℂ) - (Γ₁ : ℂ) * (y₁ : ℂ)) / (Γ₂ : ℂ)) =
      Complex.I * (((C - Γ₁ * y₁) / Γ₂ : ℝ) : ℂ) := by
    push_cast; ring
  have hz' : NonCollidingKleinComplex
      ![((ξ : ℂ) + Complex.I * y₁), Complex.I * (((C - Γ₁ * y₁) / Γ₂ : ℝ) : ℂ)] := by
    simpa [hy2c] using hz
  rw [hd, hy2c, twoVortexVelY₁_eq_kernel]
  have hpref : -Γ₁ * ((1 / (4 * π)) * Γ₂) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hΓ₁) (mul_ne_zero (by positivity) hΓ₂)
  rw [show -Γ₁ * ((1 / (4 * π)) * Γ₂ *
        singleVortexVerticalFlowKernel ξ y₁ ((C - Γ₁ * y₁) / Γ₂)) =
      (-Γ₁ * ((1 / (4 * π)) * Γ₂)) *
        singleVortexVerticalFlowKernel ξ y₁ ((C - Γ₁ * y₁) / Γ₂) by ring,
    mul_eq_zero, or_iff_right hpref, singleVortexVerticalFlowKernel_eq_zero_iff ξ y₁ _ hz']

/-- Lemma 5.1 (Section 5, line 984): every critical point of the reduced Hamiltonian
$\mathcal{H}_{\mathrm{red}}(\xi, y_1)$ satisfies $\xi \in \pi\mathbb{Z}$ unconditionally for all
$y_1, y_2 \in \mathbb{R}$. -/
theorem reducedHamiltonian_critical_point_xi_eq {Γ₁ Γ₂ : ℝ} (hΓ₁ : Γ₁ ≠ 0) (hΓ₂ : Γ₂ ≠ 0)
    (C ξ y₁ : ℝ)
    (hz : NonCollidingKleinComplex
      ![((ξ : ℂ) + Complex.I * y₁), Complex.I * ((C - Γ₁ * y₁) / Γ₂)])
    (hcrit_xi : deriv (fun s : ℝ ↦ kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C s y₁) ξ = 0) :
    ∃ k : ℤ, ξ = (k : ℝ) * π :=
  (reducedHamiltonian_deriv_xi_eq_zero_iff hΓ₁ hΓ₂ C ξ y₁ hz).mp hcrit_xi

/-- Specialization of Lemma 5.1 to the fundamental period $\xi \in [-\pi, \pi]$:
any critical point of $\mathcal{H}_{\mathrm{red}}$ unconditionally satisfies $\xi = 0$,
$\xi = \pi$, or $\xi = -\pi$. -/
theorem reducedHamiltonian_critical_point_mem_axes {Γ₁ Γ₂ : ℝ} (hΓ₁ : Γ₁ ≠ 0) (hΓ₂ : Γ₂ ≠ 0)
    (C ξ y₁ : ℝ) (hξ_lo : -π ≤ ξ) (hξ_hi : ξ ≤ π)
    (hz : NonCollidingKleinComplex
      ![((ξ : ℂ) + Complex.I * y₁), Complex.I * ((C - Γ₁ * y₁) / Γ₂)])
    (hcrit_xi : deriv (fun s : ℝ ↦ kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C s y₁) ξ = 0) :
    ξ = 0 ∨ ξ = π ∨ ξ = -π := by
  obtain ⟨k, rfl⟩ := reducedHamiltonian_critical_point_xi_eq hΓ₁ hΓ₂ C ξ y₁ hz hcrit_xi
  have hk_lo : (-1 : ℤ) ≤ k := by
    exact_mod_cast le_of_mul_le_mul_right (by linarith : (-1 : ℝ) * π ≤ (k : ℝ) * π) Real.pi_pos
  have hk_hi : k ≤ 1 := by
    exact_mod_cast le_of_mul_le_mul_right (by linarith : (k : ℝ) * π ≤ (1 : ℝ) * π) Real.pi_pos
  have hk_cases : k = 0 ∨ k = 1 ∨ k = -1 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · left; simp
  · right; left; simp
  · right; right; push_cast; ring

private lemma nonCollidingKleinComplex_pi_zero_half_pi :
    NonCollidingKleinComplex ![(π : ℂ) + Complex.I * (0 : ℝ), Complex.I * ((π / 2 : ℝ) : ℂ)] := by
  rw [nonCollidingKleinComplex_iff]
  intro i j hij
  have him_ne : ∀ s : ℤ, (s : ℝ) = 1 / 2 ∨ (s : ℝ) = -1 / 2 → False := by
    intro s hs
    have hs2 : 2 * s = 1 ∨ 2 * s = -1 := by
      rcases hs with h1 | h1
      · left; exact_mod_cast (by linarith : (2 * (s : ℝ)) = 1)
      · right; exact_mod_cast (by linarith : (2 * (s : ℝ)) = -1)
    omega
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  · refine ⟨?_, ?_⟩
    · rw [ne_eq, coordToTorus_eq_iff]
      rintro ⟨p, q, hpq⟩
      have him : -(π / 2) = π * (q : ℝ) := by simpa using congrArg Complex.im hpq
      have hq : (q : ℝ) = -1 / 2 := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
      exact him_ne q (Or.inr hq)
    · rw [ne_eq, muTorus_coordToTorus, coordToTorus_eq_iff]
      rintro ⟨p, q, hpq⟩
      have him : π / 2 = π * (q : ℝ) := by simpa [muComplex_im] using congrArg Complex.im hpq
      have hq : (q : ℝ) = 1 / 2 := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
      exact him_ne q (Or.inl hq)
  · refine ⟨?_, ?_⟩
    · rw [ne_eq, coordToTorus_eq_iff]
      rintro ⟨p, q, hpq⟩
      have him : π / 2 = π * (q : ℝ) := by simpa using congrArg Complex.im hpq
      have hq : (q : ℝ) = 1 / 2 := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
      exact him_ne q (Or.inl hq)
    · rw [ne_eq, muTorus_coordToTorus, coordToTorus_eq_iff]
      rintro ⟨p, q, hpq⟩
      have him : π / 2 = π * (q : ℝ) := by simpa [muComplex_im] using congrArg Complex.im hpq
      have hq : (q : ℝ) = 1 / 2 := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
      exact him_ne q (Or.inl hq)

private lemma logDeriv_thetaOne_I_mul_pi_div_four :
    logDeriv tauHalf.thetaOne (Complex.I * ((π / 4 : ℝ) : ℂ)) = -Complex.I := by
  let w₀ : ℂ := -Complex.I * ((π / 4 : ℝ) : ℂ)
  have hw₀_ne : tauHalf.thetaOne w₀ ≠ 0 := by
    intro h0
    rw [UpperHalfPlane.thetaOne_eq_zero_iff, PeriodPair.mem_lattice] at h0
    obtain ⟨m, n, hmn⟩ := h0
    simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one,
      coe_tauHalf] at hmn
    have him := congrArg Complex.im hmn
    have h1 : (w₀ / (π : ℂ)).im = -1 / 4 := by
      have hdiv : w₀ / (π : ℂ) = ((-1 / 4 : ℝ) : ℂ) * Complex.I := by
        dsimp only [w₀]
        have hpi0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast
        field_simp [hpi0]
      rw [hdiv]; simp
    have h2 : ((m : ℂ) * (Complex.I * (1 / 2 : ℝ)) + (n : ℂ)).im = (m : ℝ) * (1 / 2) := by
      simp
    rw [h1, h2] at him
    have hm2 : 2 * m = -1 := by exact_mod_cast (by linarith : (2 * (m : ℝ)) = -1)
    omega
  have hshift := UpperHalfPlane.logDeriv_thetaOne_add_pi_mul_tau tauHalf hw₀_ne
  have harg_shift : w₀ + (π : ℂ) * (tauHalf : ℂ) = -w₀ := by
    dsimp only [w₀]; rw [coe_tauHalf]; push_cast; ring
  rw [harg_shift, UpperHalfPlane.logDeriv_thetaOne_neg] at hshift
  have hval : logDeriv tauHalf.thetaOne w₀ = Complex.I := by
    linear_combination (1 / 2 : ℂ) * hshift.symm
  rw [show Complex.I * ((π / 4 : ℝ) : ℂ) = -w₀ by dsimp only [w₀]; ring,
    UpperHalfPlane.logDeriv_thetaOne_neg, hval]

private lemma logDeriv_thetaOne_half_pi_sub_I_pi_div_four :
    logDeriv tauHalf.thetaOne ((π / 2 : ℂ) - Complex.I * ((π / 4 : ℝ) : ℂ)) = Complex.I := by
  let u₀ : ℂ := (π / 2 : ℂ) - Complex.I * ((π / 4 : ℝ) : ℂ)
  have hu₀_ne : tauHalf.thetaOne u₀ ≠ 0 := by
    intro h0
    rw [UpperHalfPlane.thetaOne_eq_zero_iff, PeriodPair.mem_lattice] at h0
    obtain ⟨m, n, hmn⟩ := h0
    simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one,
      coe_tauHalf] at hmn
    have hre := congrArg Complex.re hmn
    have h1 : (u₀ / (π : ℂ)).re = 1 / 2 := by
      have hdiv : u₀ / (π : ℂ) = (1 / 2 : ℂ) - ((1 / 4 : ℝ) : ℂ) * Complex.I := by
        dsimp only [u₀]
        have hpi0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast
        field_simp [hpi0]
      rw [hdiv]; simp
    have h2 : ((m : ℂ) * (Complex.I * (1 / 2 : ℝ)) + (n : ℂ)).re = (n : ℝ) := by
      simp
    rw [h1, h2] at hre
    have hn2 : 2 * n = 1 := by exact_mod_cast (by linarith : (2 * (n : ℝ)) = 1)
    omega
  have hshift := UpperHalfPlane.logDeriv_thetaOne_add_pi_mul_tau tauHalf hu₀_ne
  have harg_shift : u₀ + (π : ℂ) * (tauHalf : ℂ) = -u₀ + (π : ℂ) := by
    dsimp only [u₀]; rw [coe_tauHalf]; push_cast; ring
  rw [harg_shift, UpperHalfPlane.logDeriv_thetaOne_add_pi,
    UpperHalfPlane.logDeriv_thetaOne_neg] at hshift
  linear_combination (1 / 2 : ℂ) * hshift.symm

/-- Non-vacuity witness for Lemma 5.1 with $y_1 \neq y_2$ and unequal strengths:
at $(\Gamma_1 = 2, \Gamma_2 = 1, C = \pi/2, \xi = \pi, y_1 = 0)$ (so $y_2 = \pi/2 \neq y_1$),
the configuration is non-colliding and is an exact critical point of
`kleinTwoVortexReducedHamiltonian` ($\partial_\xi \mathcal{H}_{\mathrm{red}} = 0$ and
$\partial_{y_1} \mathcal{H}_{\mathrm{red}} = 0$). -/
theorem reducedHamiltonian_critical_point_xi_pi_witness :
    let Γ₁ : ℝ := 2
    let Γ₂ : ℝ := 1
    let C : ℝ := π / 2
    let ξ : ℝ := π
    let y₁ : ℝ := 0
    NonCollidingKleinComplex
        ![((ξ : ℂ) + Complex.I * y₁), Complex.I * ((C - Γ₁ * y₁) / Γ₂)] ∧
      deriv (fun s : ℝ ↦ kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C s y₁) ξ = 0 ∧
      deriv (fun s : ℝ ↦ kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C ξ s) y₁ = 0 ∧
      twoVortexVelX₁ Γ₁ Γ₂ ((ξ : ℂ) + Complex.I * y₁) (Complex.I * ((C - Γ₁ * y₁) / Γ₂)) = 0 ∧
      twoVortexVelX₂ Γ₁ Γ₂ ((ξ : ℂ) + Complex.I * y₁) (Complex.I * ((C - Γ₁ * y₁) / Γ₂)) = 0 := by
  intro Γ₁ Γ₂ C ξ y₁
  have hnc : NonCollidingKleinComplex
      ![((ξ : ℂ) + Complex.I * y₁), Complex.I * ((C - Γ₁ * y₁) / Γ₂)] := by
    have heq :
        ![((ξ : ℂ) + Complex.I * y₁), Complex.I * ((C - Γ₁ * y₁) / Γ₂)] =
          ![(π : ℂ) + Complex.I * (0 : ℝ), Complex.I * ((π / 2 : ℝ) : ℂ)] := by
      simp [Γ₁, Γ₂, C, ξ, y₁]
    simpa only [heq] using nonCollidingKleinComplex_pi_zero_half_pi
  have hd_xi : deriv (fun s : ℝ ↦ kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C s y₁) ξ = 0 := by
    rw [reducedHamiltonian_deriv_xi_eq_zero_iff (by norm_num) (by norm_num) C ξ y₁ hnc]
    exact ⟨1, by simp [ξ]⟩
  have hy2 : ((C : ℂ) - (Γ₁ : ℂ) * (y₁ : ℂ)) / (Γ₂ : ℂ) = ((π / 2 : ℝ) : ℂ) := by
    simp only [Γ₁, Γ₂, C, y₁]; push_cast; ring
  have hv1 : twoVortexVelX₁ Γ₁ Γ₂ ((ξ : ℂ) + Complex.I * y₁)
      (Complex.I * ((C - Γ₁ * y₁) / Γ₂)) = 0 := by
    have h1 : (((ξ : ℂ) + Complex.I * y₁) - Complex.I * ((C - Γ₁ * y₁) / Γ₂)) / 2 =
        (π / 2 : ℂ) - Complex.I * ((π / 4 : ℝ) : ℂ) := by
      rw [hy2]; simp only [ξ, y₁]; push_cast; ring
    have h2 : (((ξ : ℂ) + Complex.I * y₁) - star (Complex.I * ((C - Γ₁ * y₁) / Γ₂))) / 2 =
        (Complex.I * ((π / 4 : ℝ) : ℂ) + (π / 2 : ℂ)) := by
      rw [hy2]; simp only [ξ, y₁, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast; ring
    have hld2 : logDeriv tauHalf.thetaTwo (Complex.I * ((π / 4 : ℝ) : ℂ) + (π / 2 : ℂ)) =
        -Complex.I := by
      rw [← logDeriv_thetaOne_half_pi_shift',
        show Complex.I * ((π / 4 : ℝ) : ℂ) + (π : ℂ) / 2 + (π : ℂ) / 2 =
          Complex.I * ((π / 4 : ℝ) : ℂ) + (1 : ℤ) * π by push_cast; ring,
        logDeriv_thetaOne_add_int_mul_pi', logDeriv_thetaOne_I_mul_pi_div_four]
    have hrob : oneVortexVelX Γ₁ ((ξ : ℂ) + Complex.I * y₁).im = 0 := by
      have him : ((ξ : ℂ) + Complex.I * (y₁ : ℂ)).im = 0 := by simp [ξ, y₁]
      rw [him, oneVortexVelX_eq_zero_iff_mem_Icc (by norm_num : Γ₁ ≠ 0)
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
      exact Or.inl rfl
    rw [twoVortexVelX₁_def, h1, h2, hld2, logDeriv_thetaOne_half_pi_sub_I_pi_div_four, hrob, hy2]
    have him2 : (Complex.I * (((π / 2 : ℝ) : ℂ))).im = π / 2 := by simp
    simp only [Complex.I_im, Complex.neg_im, Γ₂, him2]
    have hpi0 : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    field_simp [hpi0]
    ring
  have hv2 : twoVortexVelX₂ Γ₁ Γ₂ ((ξ : ℂ) + Complex.I * y₁)
      (Complex.I * ((C - Γ₁ * y₁) / Γ₂)) = 0 := by
    have h1 : (Complex.I * ((C - Γ₁ * y₁) / Γ₂) - ((ξ : ℂ) + Complex.I * y₁)) / 2 =
        -((π / 2 : ℂ) - Complex.I * ((π / 4 : ℝ) : ℂ)) := by
      rw [hy2]; simp only [ξ, y₁]; push_cast; ring
    have h2 : (Complex.I * ((C - Γ₁ * y₁) / Γ₂) - star ((ξ : ℂ) + Complex.I * y₁)) / 2 =
        (Complex.I * ((π / 4 : ℝ) : ℂ) - (π / 2 : ℂ)) := by
      rw [hy2]; simp only [ξ, y₁, Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
        Complex.conj_I]
      push_cast; ring
    have hld2 : logDeriv tauHalf.thetaTwo (Complex.I * ((π / 4 : ℝ) : ℂ) - (π / 2 : ℂ)) =
        -Complex.I := by
      rw [← logDeriv_thetaOne_half_pi_shift',
        show Complex.I * ((π / 4 : ℝ) : ℂ) - (π : ℂ) / 2 + (π : ℂ) / 2 =
          Complex.I * ((π / 4 : ℝ) : ℂ) by ring,
        logDeriv_thetaOne_I_mul_pi_div_four]
    have hrob : oneVortexVelX Γ₂ (Complex.I * ((C - Γ₁ * y₁) / Γ₂)).im = 0 := by
      have him : (Complex.I * (((C : ℂ) - (Γ₁ : ℂ) * (y₁ : ℂ)) / (Γ₂ : ℂ))).im = π / 2 := by
        rw [hy2]; simp
      rw [him, oneVortexVelX_eq_zero_iff_mem_Icc (by norm_num : Γ₂ ≠ 0)
        (by linarith [Real.pi_pos]) le_rfl]
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    rw [twoVortexVelX₂_def, h1, h2, hld2, UpperHalfPlane.logDeriv_thetaOne_neg,
      logDeriv_thetaOne_half_pi_sub_I_pi_div_four, hrob]
    have him1 : ((ξ : ℂ) + Complex.I * (y₁ : ℂ)).im = 0 := by simp [ξ, y₁]
    simp only [Complex.neg_im, Complex.I_im, Γ₁, him1, mul_zero, sub_zero, add_zero]
    ring
  have hd_y₁ : deriv (fun s : ℝ ↦ kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C ξ s) y₁ = 0 := by
    rw [(hasDerivAt_kleinTwoVortexReducedHamiltonian_y₁ Γ₁ (by norm_num : Γ₂ ≠ 0) C ξ y₁ hnc).deriv,
      hv1, hv2, sub_self, mul_zero]
  exact ⟨hnc, hd_xi, hd_y₁, hv1, hv2⟩

/-! ### 2. Singularities on $x_1 - x_2 = 0, \pm\pi$ (Lemma 5.2, Line 1008) -/

private lemma coordToTorus_imag_eq_iff (y₁ y₂ : ℝ) :
    coordToTorus (Complex.I * (y₁ : ℂ)) = coordToTorus (Complex.I * (y₂ : ℂ)) ↔
      ∃ k : ℤ, y₁ - y₂ = (k : ℝ) * π := by
  rw [coordToTorus_eq_iff]
  constructor
  · rintro ⟨p, k, hpk⟩
    have him : y₁ - y₂ = π * k := by simpa using congrArg Complex.im hpk
    exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩
    refine ⟨0, k, ?_⟩
    apply Complex.ext
    · simp
    · simp; linarith

private lemma not_coordToTorus_imag_eq_muTorus (y₁ y₂ : ℝ) :
    coordToTorus (Complex.I * (y₁ : ℂ)) ≠ muTorus (coordToTorus (Complex.I * (y₂ : ℂ))) := by
  rw [ne_eq, muTorus_coordToTorus, coordToTorus_eq_iff]
  rintro ⟨p, q, hpq⟩
  have hre : -π = 2 * π * p := by simpa using congrArg Complex.re hpq
  have hp : (-1 : ℝ) = 2 * p := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
  have hp2 : (-1 : ℤ) = 2 * p := by exact_mod_cast hp
  omega

private lemma not_coordToTorus_pi_shift_eq {ξ : ℝ} (hξ : ξ = π ∨ ξ = -π) (y₁ y₂ : ℝ) :
    coordToTorus ((ξ : ℂ) + Complex.I * (y₁ : ℂ)) ≠ coordToTorus (Complex.I * (y₂ : ℂ)) := by
  rw [ne_eq, coordToTorus_eq_iff]
  rintro ⟨p, q, hpq⟩
  have hre : ξ = 2 * π * p := by simpa using congrArg Complex.re hpq
  rcases hξ with rfl | rfl
  · have hp : (1 : ℝ) = 2 * p := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    have hp2 : (1 : ℤ) = 2 * p := by exact_mod_cast hp
    omega
  · have hp : (-1 : ℝ) = 2 * p := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    have hp2 : (-1 : ℤ) = 2 * p := by exact_mod_cast hp
    omega

private lemma coordToTorus_pi_shift_eq_muTorus_iff {ξ : ℝ} (hξ : ξ = π ∨ ξ = -π) (y₁ y₂ : ℝ) :
    coordToTorus ((ξ : ℂ) + Complex.I * (y₁ : ℂ)) =
        muTorus (coordToTorus (Complex.I * (y₂ : ℂ))) ↔
      ∃ k : ℤ, y₁ + y₂ = (k : ℝ) * π := by
  rw [muTorus_coordToTorus, coordToTorus_eq_iff]
  constructor
  · rintro ⟨p, k, hpk⟩
    have him : y₁ + y₂ = π * k := by simpa using congrArg Complex.im hpk
    exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩
    rcases hξ with rfl | rfl
    · refine ⟨0, k, ?_⟩
      apply Complex.ext
      · simp
      · simp; linarith
    · refine ⟨-1, k, ?_⟩
      apply Complex.ext
      · simp; ring
      · simp; linarith

private lemma not_nonCollidingKleinComplex_two_iff (z₁ z₂ : ℂ) :
    ¬ NonCollidingKleinComplex ![z₁, z₂] ↔
      coordToTorus z₁ = coordToTorus z₂ ∨ coordToTorus z₁ = muTorus (coordToTorus z₂) := by
  rw [nonCollidingKleinComplex_iff]
  constructor
  · intro hnot
    by_contra hno
    apply hnot
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨fun h1 ↦ hno (Or.inl h1), fun h2 ↦ hno (Or.inr h2)⟩
    · refine ⟨fun h1 ↦ hno (Or.inl h1.symm), fun h2 ↦ hno (Or.inr ?_)⟩
      calc
        coordToTorus z₁ = muTorus (muTorus (coordToTorus z₁)) := (muTorus_involutive _).symm
        _ = muTorus (coordToTorus z₂) := congrArg muTorus h2.symm
    · exact absurd rfl hij
  · rintro (h1 | h2) hall
    · exact (hall 0 1 (by decide)).1 h1
    · exact (hall 0 1 (by decide)).2 h2

/-- Lemma 5.2(a) (Section 5, line 1008): along the line $\xi = x_1 - x_2 = 0$, the reduced
Hamiltonian is singular (a vortex collision occurs) if and only if
$$y_1 = \frac{k\pi\Gamma_2 + C}{\Gamma_1 + \Gamma_2} \qquad (k \in \mathbb{Z}).$$ -/
theorem reducedHamiltonian_singular_iff_xi_zero {Γ₁ Γ₂ : ℝ} (hΓ₂ : Γ₂ ≠ 0)
    (hsum : Γ₁ + Γ₂ ≠ 0) (C y₁ : ℝ) :
    ¬ NonCollidingKleinComplex
        ![((0 : ℂ) + Complex.I * y₁), Complex.I * ((C - Γ₁ * y₁) / Γ₂)] ↔
      ∃ k : ℤ, y₁ = ((k : ℝ) * π * Γ₂ + C) / (Γ₁ + Γ₂) := by
  have hy2c : Complex.I * (((C : ℂ) - (Γ₁ : ℂ) * (y₁ : ℂ)) / (Γ₂ : ℂ)) =
      Complex.I * (((C - Γ₁ * y₁) / Γ₂ : ℝ) : ℂ) := by
    push_cast; ring
  rw [not_nonCollidingKleinComplex_two_iff, zero_add, hy2c,
    or_iff_left (not_coordToTorus_imag_eq_muTorus y₁ ((C - Γ₁ * y₁) / Γ₂)),
    coordToTorus_imag_eq_iff]
  refine exists_congr fun k ↦ ?_
  constructor
  · intro hk
    have hmul : (Γ₁ + Γ₂) * y₁ = (k : ℝ) * π * Γ₂ + C := by
      have h' : (y₁ - (C - Γ₁ * y₁) / Γ₂) * Γ₂ = ((k : ℝ) * π) * Γ₂ := congrArg (· * Γ₂) hk
      field_simp [hΓ₂] at h'
      linarith
    exact eq_div_of_mul_eq hsum (by linarith)
  · intro hy₁
    have hmul : (Γ₁ + Γ₂) * y₁ = (k : ℝ) * π * Γ₂ + C := by
      rw [hy₁, mul_div_cancel₀ _ hsum]
    field_simp [hΓ₂]
    linarith

/-- Lemma 5.2(b) (Section 5, line 1008): along the lines $\xi = x_1 - x_2 = \pm\pi$, the reduced
Hamiltonian is singular (a vortex collides with the opposite-circulation image copy of the other)
if and only if
$$y_1 = \frac{k\pi\Gamma_2 - C}{\Gamma_2 - \Gamma_1} \qquad (k \in \mathbb{Z}).$$ -/
theorem reducedHamiltonian_singular_iff_xi_pi {Γ₁ Γ₂ : ℝ} (hΓ₂ : Γ₂ ≠ 0)
    (hdiff : Γ₂ - Γ₁ ≠ 0) (C : ℝ) {ξ : ℝ} (hξ : ξ = π ∨ ξ = -π) (y₁ : ℝ) :
    ¬ NonCollidingKleinComplex
        ![((ξ : ℂ) + Complex.I * y₁), Complex.I * ((C - Γ₁ * y₁) / Γ₂)] ↔
      ∃ k : ℤ, y₁ = ((k : ℝ) * π * Γ₂ - C) / (Γ₂ - Γ₁) := by
  have hy2c : Complex.I * (((C : ℂ) - (Γ₁ : ℂ) * (y₁ : ℂ)) / (Γ₂ : ℂ)) =
      Complex.I * (((C - Γ₁ * y₁) / Γ₂ : ℝ) : ℂ) := by
    push_cast; ring
  rw [not_nonCollidingKleinComplex_two_iff, hy2c,
    or_iff_right (not_coordToTorus_pi_shift_eq hξ y₁ ((C - Γ₁ * y₁) / Γ₂)),
    coordToTorus_pi_shift_eq_muTorus_iff hξ]
  refine exists_congr fun k ↦ ?_
  constructor
  · intro hk
    have hmul : (Γ₂ - Γ₁) * y₁ = (k : ℝ) * π * Γ₂ - C := by
      have h' : (y₁ + (C - Γ₁ * y₁) / Γ₂) * Γ₂ = ((k : ℝ) * π) * Γ₂ := congrArg (· * Γ₂) hk
      field_simp [hΓ₂] at h'
      linarith
    exact eq_div_of_mul_eq hdiff (by linarith)
  · intro hy₁
    have hmul : (Γ₂ - Γ₁) * y₁ = (k : ℝ) * π * Γ₂ - C := by
      rw [hy₁, mul_div_cancel₀ _ hdiff]
    field_simp [hΓ₂]
    linarith

/-! ### 3. Qualitative Dynamics in Regions I, II, and III (Theorem 5.3, Line 1027) -/

/-- Exact cancellation of the direct-interaction $\theta_1$ term in the center-of-vorticity
horizontal velocity $\Gamma_1 \dot{x}_1 + \Gamma_2 \dot{x}_2$ (Region I close-pair dynamics,
Theorem 5.3, line 1036). -/
theorem twoVortex_weighted_velX_add (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) :
    Γ₁ * twoVortexVelX₁ Γ₁ Γ₂ z₁ z₂ + Γ₂ * twoVortexVelX₂ Γ₁ Γ₂ z₁ z₂ =
      -(1 / (2 * π)) * (Γ₁ * Γ₂) * (logDeriv tauHalf.thetaTwo ((z₁ - star z₂) / 2)).im -
        (1 / π ^ 2) * (Γ₁ * Γ₂) * (z₁.im + z₂.im) +
        Γ₁ * oneVortexVelX Γ₁ z₁.im + Γ₂ * oneVortexVelX Γ₂ z₂.im := by
  dsimp only [twoVortexVelX₁_def, twoVortexVelX₂_def]
  have him1 : (logDeriv tauHalf.thetaOne ((z₂ - z₁) / 2)).im =
      -(logDeriv tauHalf.thetaOne ((z₁ - z₂) / 2)).im := by
    rw [show (z₂ - z₁) / 2 = -((z₁ - z₂) / 2) by ring, logDeriv_thetaOne_neg', Complex.neg_im]
  have him2 : (logDeriv tauHalf.thetaTwo ((z₂ - star z₁) / 2)).im =
      (logDeriv tauHalf.thetaTwo ((z₁ - star z₂) / 2)).im := by
    have hc := logDeriv_thetaTwo_conj tauHalf ((z₁ - star z₂) / 2)
    rw [conjTau_of_re_eq_zero re_tauHalf] at hc
    have hst : star ((z₁ - star z₂) / 2) = -((z₂ - star z₁) / 2) := by
      simp only [Complex.star_def, map_div₀, map_sub, starRingEnd_self_apply, map_ofNat]
      ring
    rw [hst] at hc
    have hodd : logDeriv tauHalf.thetaTwo (-((z₂ - star z₁) / 2)) =
        -logDeriv tauHalf.thetaTwo ((z₂ - star z₁) / 2) := by
      have hcomp :=
        (UpperHalfPlane.differentiable_thetaTwo tauHalf (-((z₂ - star z₁) / 2))).hasDerivAt.comp
          ((z₂ - star z₁) / 2) (hasDerivAt_neg _)
      have hfun : (tauHalf.thetaTwo ∘ Neg.neg) = tauHalf.thetaTwo :=
        funext fun u ↦ UpperHalfPlane.thetaTwo_neg tauHalf u
      rw [hfun] at hcomp
      have hderiv : deriv tauHalf.thetaTwo (-((z₂ - star z₁) / 2)) =
          -deriv tauHalf.thetaTwo ((z₂ - star z₁) / 2) := by
        have hu := hcomp.unique
          (UpperHalfPlane.differentiable_thetaTwo tauHalf ((z₂ - star z₁) / 2)).hasDerivAt
        linear_combination -hu
      rw [logDeriv_apply, logDeriv_apply, hderiv, UpperHalfPlane.thetaTwo_neg, neg_div]
    rw [hodd] at hc
    have him : -(logDeriv tauHalf.thetaTwo ((z₂ - star z₁) / 2)).im =
        -(logDeriv tauHalf.thetaTwo ((z₁ - star z₂) / 2)).im := by
      simpa using congrArg Complex.im hc
    linarith
  rw [him1, him2]
  ring

private lemma im_logDeriv_thetaTwo_imag_eq (y₀ : ℝ) :
    (logDeriv tauHalf.thetaTwo (Complex.I * (y₀ : ℂ))).im =
      -(Complex.I * logDeriv tauHalf.thetaOne (Complex.I * (y₀ : ℂ) - (π : ℂ) / 2)).re := by
  have hshift : logDeriv tauHalf.thetaTwo (Complex.I * (y₀ : ℂ)) =
      logDeriv tauHalf.thetaOne (Complex.I * (y₀ : ℂ) - (π : ℂ) / 2) := by
    rw [← logDeriv_thetaOne_half_pi_shift',
      show Complex.I * (y₀ : ℂ) + (π : ℂ) / 2 =
        (Complex.I * (y₀ : ℂ) - (π : ℂ) / 2) + (1 : ℤ) * π by push_cast; ring,
      logDeriv_thetaOne_add_int_mul_pi']
  rw [hshift, Complex.mul_re, Complex.I_re, Complex.I_im]
  ring

private lemma thetaTwo_imag_mul_ne_zero (y₀ : ℝ) :
    tauHalf.thetaTwo (Complex.I * (y₀ : ℂ)) ≠ 0 := by
  rw [UpperHalfPlane.thetaTwo_def,
    show Complex.I * (y₀ : ℂ) + (π : ℂ) / 2 =
      ((Complex.I * (y₀ : ℂ) - (π : ℂ) / 2) + (π : ℂ)) by ring,
    UpperHalfPlane.thetaOne_add_pi, neg_ne_zero]
  exact UpperHalfPlane.thetaOne_imag_sub_pi_div_two_ne_zero re_tauHalf y₀

private lemma analyticAt_logDeriv_thetaTwo (w : ℂ) (hw : tauHalf.thetaTwo w ≠ 0) :
    ContinuousAt (logDeriv tauHalf.thetaTwo) w := by
  have h1 : AnalyticAt ℂ tauHalf.thetaTwo w :=
    (UpperHalfPlane.differentiable_thetaTwo tauHalf).analyticAt w
  have h2 : AnalyticAt ℂ (deriv tauHalf.thetaTwo) w := h1.deriv
  have hcont : ContinuousAt (fun u : ℂ ↦ deriv tauHalf.thetaTwo u / tauHalf.thetaTwo u) w :=
    h2.continuousAt.div h1.continuousAt hw
  refine hcont.congr ?_
  filter_upwards with u
  exact (logDeriv_apply tauHalf.thetaTwo u).symm

private lemma analyticAt_logDeriv_thetaOne_imag_sub (y : ℝ) :
    ContinuousAt (fun s : ℝ ↦ logDeriv tauHalf.thetaOne (Complex.I * s - π / 2)) y := by
  have hw : tauHalf.thetaOne (Complex.I * (y : ℂ) - (π : ℂ) / 2) ≠ 0 :=
    UpperHalfPlane.thetaOne_imag_sub_pi_div_two_ne_zero re_tauHalf y
  have h1 : AnalyticAt ℂ tauHalf.thetaOne (Complex.I * (y : ℂ) - (π : ℂ) / 2) :=
    (UpperHalfPlane.differentiable_thetaOne tauHalf).analyticAt _
  have h2 : AnalyticAt ℂ (deriv tauHalf.thetaOne) (Complex.I * (y : ℂ) - (π : ℂ) / 2) :=
    h1.deriv
  have hdiv : ContinuousAt (logDeriv tauHalf.thetaOne) (Complex.I * (y : ℂ) - (π : ℂ) / 2) :=
    (h2.continuousAt.div h1.continuousAt hw).congr
      (Filter.Eventually.of_forall fun u ↦ (logDeriv_apply tauHalf.thetaOne u).symm)
  have harg : Continuous (fun s : ℝ ↦ Complex.I * (s : ℂ) - (π : ℂ) / 2) :=
    (continuous_const.mul Complex.continuous_ofReal).sub continuous_const
  exact ContinuousAt.comp
    (g := logDeriv tauHalf.thetaOne)
    (f := fun s : ℝ ↦ Complex.I * (s : ℂ) - (π : ℂ) / 2) hdiv harg.continuousAt

private lemma continuous_oneVortexVelX (Γ : ℝ) : Continuous (oneVortexVelX Γ) := by
  rw [show oneVortexVelX Γ = fun y : ℝ ↦ (Γ / (4 * π)) *
      (Complex.I * logDeriv tauHalf.thetaOne (Complex.I * y - π / 2) - 4 * y / π).re from
    funext (oneVortexVelX_def Γ)]
  refine continuous_const.mul (Complex.continuous_re.comp ?_)
  refine Continuous.sub ?_ ?_
  · exact continuous_const.mul
      (continuous_iff_continuousAt.mpr analyticAt_logDeriv_thetaOne_imag_sub)
  · exact (continuous_const.mul Complex.continuous_ofReal).div_const _

/-- Non-degeneracy of the coalescence domain: every `(z₀, z₀)` lies in the closure of the
non-colliding two-vortex phase space `{p : ℂ × ℂ | NonCollidingKleinComplex ![p.1, p.2]}`. -/
theorem mem_closure_nonCollidingKleinComplex_pair (x₀ y₀ : ℝ) :
    let z₀ : ℂ := (x₀ : ℂ) + Complex.I * y₀
    (z₀, z₀) ∈ closure {p : ℂ × ℂ | NonCollidingKleinComplex ![p.1, p.2]} := by
  intro z₀
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := min (ε / 2) (π / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by positivity)
  have hδ_lt_pi : δ < π := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  refine ⟨(z₀ + (δ : ℂ), z₀), ?_, ?_⟩
  · rw [Set.mem_ofPred_eq, nonCollidingKleinComplex_iff]
    intro i j hij
    have h01 : coordToTorus (z₀ + (δ : ℂ)) ≠ coordToTorus z₀ := by
      rw [ne_eq, coordToTorus_eq_iff]
      rintro ⟨m, n, hmn⟩
      have him : (0 : ℝ) = π * (n : ℝ) := by simpa using congrArg Complex.im hmn
      have hn0 : n = 0 := by
        have hr : (n : ℝ) = 0 := (mul_eq_zero.mp him.symm).resolve_left Real.pi_ne_zero
        exact_mod_cast hr
      subst hn0
      have hre : δ = 2 * π * (m : ℝ) := by simpa using congrArg Complex.re hmn
      rcases le_or_gt m 0 with hm | hm
      · have hm0 : (m : ℝ) ≤ 0 := by exact_mod_cast hm
        have hle : 2 * π * (m : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hm0
        linarith
      · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hge : 2 * π ≤ 2 * π * (m : ℝ) := by nlinarith [Real.pi_pos]
        linarith
    have hmu : coordToTorus (z₀ + (δ : ℂ)) ≠ muTorus (coordToTorus z₀) := by
      rw [ne_eq, muTorus_coordToTorus, coordToTorus_eq_iff]
      rintro ⟨m, n, hmn⟩
      have hre : δ - π = 2 * π * (m : ℝ) := by
        have hr := congrArg Complex.re hmn
        simpa [muComplex_re] using hr
      rcases lt_or_ge m 0 with hm | hm
      · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
        have hle : 2 * π * (m : ℝ) ≤ -(2 * π) := by nlinarith [Real.pi_pos]
        linarith
      · have hm0 : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hge : 0 ≤ 2 * π * (m : ℝ) := mul_nonneg (by positivity) hm0
        linarith
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨h01, hmu⟩
    · refine ⟨h01.symm, ?_⟩
      intro heq
      apply hmu
      calc coordToTorus (z₀ + (δ : ℂ))
          = muTorus (muTorus (coordToTorus (z₀ + (δ : ℂ)))) := (muTorus_involutive _).symm
        _ = muTorus (coordToTorus z₀) := congrArg muTorus heq.symm
    · exact absurd rfl hij
  · rw [Prod.dist_eq, Complex.dist_eq, dist_self]
    have hnorm : ‖z₀ - (z₀ + (δ : ℂ))‖ = δ := by
      rw [show z₀ - (z₀ + (δ : ℂ)) = -(δ : ℂ) by ring, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hδ_pos.le]
    rw [hnorm]
    exact max_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)) hε

/-- Close-pair solitary-vortex coalescence limit (Theorem 5.3, line 1036): as two non-colliding
vortices $(z_1, z_2)$ of strengths $\Gamma_1, \Gamma_2$ coalesce to a common location
$z_0 = x_0 + i y_0$, the singular $\theta_1$ self-interaction cancels in
$\Gamma_1 \dot{x}_1 + \Gamma_2 \dot{x}_2$, which converges to $(\Gamma_1 + \Gamma_2) \cdot
v_1(\Gamma_1 + \Gamma_2, y_0)$ (a solitary vortex of combined strength $\Gamma_1 + \Gamma_2$ at
height $y_0$). -/
theorem twoVortex_closePair_velX_limit (Γ₁ Γ₂ x₀ y₀ : ℝ) :
    let z₀ : ℂ := (x₀ : ℂ) + Complex.I * y₀
    Filter.Tendsto (fun p : ℂ × ℂ ↦ Γ₁ * twoVortexVelX₁ Γ₁ Γ₂ p.1 p.2 +
        Γ₂ * twoVortexVelX₂ Γ₁ Γ₂ p.1 p.2)
      (𝓝[{p : ℂ × ℂ | NonCollidingKleinComplex ![p.1, p.2]}] (z₀, z₀))
      (𝓝 ((Γ₁ + Γ₂) * oneVortexVelX (Γ₁ + Γ₂) y₀)) := by
  intro z₀
  let F : ℂ × ℂ → ℝ := fun p ↦
    -(1 / (2 * π)) * (Γ₁ * Γ₂) * (logDeriv tauHalf.thetaTwo ((p.1 - star p.2) / 2)).im -
      (1 / π ^ 2) * (Γ₁ * Γ₂) * (p.1.im + p.2.im) +
      Γ₁ * oneVortexVelX Γ₁ p.1.im + Γ₂ * oneVortexVelX Γ₂ p.2.im
  have hfun : (fun p : ℂ × ℂ ↦ Γ₁ * twoVortexVelX₁ Γ₁ Γ₂ p.1 p.2 +
      Γ₂ * twoVortexVelX₂ Γ₁ Γ₂ p.1 p.2) = F := by
    ext p
    exact twoVortex_weighted_velX_add Γ₁ Γ₂ p.1 p.2
  rw [hfun]
  have harg0 : (z₀ - star z₀) / 2 = Complex.I * (y₀ : ℂ) := by
    simp only [z₀, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hval : F (z₀, z₀) = (Γ₁ + Γ₂) * oneVortexVelX (Γ₁ + Γ₂) y₀ := by
    dsimp only [F]
    have him : z₀.im = y₀ := by simp [z₀]
    rw [harg0, him, im_logDeriv_thetaTwo_imag_eq]
    simp only [oneVortexVelX_def, Complex.sub_re, Complex.div_ofReal_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    ring
  have hcont : ContinuousAt F (z₀, z₀) := by
    have hlog : ContinuousAt (fun p : ℂ × ℂ ↦
        (logDeriv tauHalf.thetaTwo ((p.1 - star p.2) / 2)).im) (z₀, z₀) := by
      have hsub : Continuous (fun p : ℂ × ℂ ↦ (p.1 - star p.2) / 2) :=
        (continuous_fst.sub (continuous_star.comp continuous_snd)).div_const _
      have hld : ContinuousAt (fun p : ℂ × ℂ ↦
          logDeriv tauHalf.thetaTwo ((p.1 - star p.2) / 2)) (z₀, z₀) :=
        ContinuousAt.comp
          (g := logDeriv tauHalf.thetaTwo)
          (f := fun p : ℂ × ℂ ↦ (p.1 - star p.2) / 2)
          (analyticAt_logDeriv_thetaTwo ((z₀ - star z₀) / 2)
            (by rw [harg0]; exact thetaTwo_imag_mul_ne_zero y₀))
          hsub.continuousAt
      exact ContinuousAt.comp
        (g := Complex.im)
        (f := fun p : ℂ × ℂ ↦ logDeriv tauHalf.thetaTwo ((p.1 - star p.2) / 2))
        Complex.continuous_im.continuousAt hld
    have him1 : ContinuousAt (fun p : ℂ × ℂ ↦ p.1.im) (z₀, z₀) :=
      (Complex.continuous_im.comp continuous_fst).continuousAt
    have him2 : ContinuousAt (fun p : ℂ × ℂ ↦ p.2.im) (z₀, z₀) :=
      (Complex.continuous_im.comp continuous_snd).continuousAt
    have hv1 : ContinuousAt (fun p : ℂ × ℂ ↦ oneVortexVelX Γ₁ p.1.im) (z₀, z₀) :=
      ContinuousAt.comp (g := oneVortexVelX Γ₁) (f := fun p : ℂ × ℂ ↦ p.1.im)
        (continuous_oneVortexVelX Γ₁).continuousAt him1
    have hv2 : ContinuousAt (fun p : ℂ × ℂ ↦ oneVortexVelX Γ₂ p.2.im) (z₀, z₀) :=
      ContinuousAt.comp (g := oneVortexVelX Γ₂) (f := fun p : ℂ × ℂ ↦ p.2.im)
        (continuous_oneVortexVelX Γ₂).continuousAt him2
    exact ((((continuousAt_const.mul hlog).sub
      (continuousAt_const.mul (him1.add him2))).add
      (continuousAt_const.mul hv1)).add (continuousAt_const.mul hv2))
  rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Stationary vortex-pair momentum characterization (Theorem 5.3, line 1036):
for a close vortex pair at height $y_0 \in [-\pi/2, \pi/2]$ with $\Gamma_1 + \Gamma_2 \neq 0$ and
momentum $C = (\Gamma_1 + \Gamma_2) y_0$, the pair has zero net horizontal drift
$(\Gamma_1 + \Gamma_2) v_1(\Gamma_1 + \Gamma_2, y_0) = 0$ if and only if
$$C \in \left\{0,\, \pm\frac{\pi}{4}(\Gamma_1 + \Gamma_2),\,
  \pm\frac{\pi}{2}(\Gamma_1 + \Gamma_2)\right\}.$$ -/
theorem twoVortex_stationary_pair_momentum_iff {Γ₁ Γ₂ : ℝ} (hsum : Γ₁ + Γ₂ ≠ 0) {y₀ : ℝ}
    (hy₀_lo : -(π / 2) ≤ y₀) (hy₀_hi : y₀ ≤ π / 2) :
    let C : ℝ := (Γ₁ + Γ₂) * y₀
    (Γ₁ + Γ₂) * oneVortexVelX (Γ₁ + Γ₂) y₀ = 0 ↔
      C = 0 ∨ C = (π / 4) * (Γ₁ + Γ₂) ∨ C = -(π / 4) * (Γ₁ + Γ₂) ∨
        C = (π / 2) * (Γ₁ + Γ₂) ∨ C = -(π / 2) * (Γ₁ + Γ₂) := by
  intro C
  rw [mul_eq_zero, or_iff_right hsum, oneVortexVelX_eq_zero_iff_mem_Icc hsum hy₀_lo hy₀_hi]
  constructor
  · rintro (hy | hy | hy | hy | hy)
    · left; simp [C, hy]
    · right; left; dsimp only [C]; rw [hy]; ring
    · right; right; left; dsimp only [C]; rw [hy]; ring
    · right; right; right; left; dsimp only [C]; rw [hy]; ring
    · right; right; right; right; dsimp only [C]; rw [hy]; ring
  · rintro (hC | hC | hC | hC | hC)
    · left
      have h0 : (Γ₁ + Γ₂) * y₀ = 0 := hC
      exact (mul_eq_zero.mp h0).resolve_left hsum
    · right; left
      have h1 : (Γ₁ + Γ₂) * y₀ = (Γ₁ + Γ₂) * (π / 4) := by dsimp only [C] at hC; linarith
      exact mul_left_cancel₀ hsum h1
    · right; right; left
      have h1 : (Γ₁ + Γ₂) * y₀ = (Γ₁ + Γ₂) * (-(π / 4)) := by dsimp only [C] at hC; linarith
      exact mul_left_cancel₀ hsum h1
    · right; right; right; left
      have h1 : (Γ₁ + Γ₂) * y₀ = (Γ₁ + Γ₂) * (π / 2) := by dsimp only [C] at hC; linarith
      exact mul_left_cancel₀ hsum h1
    · right; right; right; right
      have h1 : (Γ₁ + Γ₂) * y₀ = (Γ₁ + Γ₂) * (-(π / 2)) := by dsimp only [C] at hC; linarith
      exact mul_left_cancel₀ hsum h1

/-- Exact cancellation of the image-copy $\theta_2$ term in
$\Gamma_1 \dot{x}_1 - \Gamma_2 \dot{x}_2$ (Region II dynamics near $x_1 - x_2 = \pm\pi$,
Theorem 5.3, line 1036). -/
theorem twoVortex_weighted_velX_sub (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) :
    Γ₁ * twoVortexVelX₁ Γ₁ Γ₂ z₁ z₂ - Γ₂ * twoVortexVelX₂ Γ₁ Γ₂ z₁ z₂ =
      (1 / (2 * π)) * (Γ₁ * Γ₂) * (logDeriv tauHalf.thetaOne ((z₁ - z₂) / 2)).im -
        (1 / π ^ 2) * (Γ₁ * Γ₂) * (z₂.im - z₁.im) +
        Γ₁ * oneVortexVelX Γ₁ z₁.im - Γ₂ * oneVortexVelX Γ₂ z₂.im := by
  dsimp only [twoVortexVelX₁_def, twoVortexVelX₂_def]
  have him1 : (logDeriv tauHalf.thetaOne ((z₂ - z₁) / 2)).im =
      -(logDeriv tauHalf.thetaOne ((z₁ - z₂) / 2)).im := by
    rw [show (z₂ - z₁) / 2 = -((z₁ - z₂) / 2) by ring, logDeriv_thetaOne_neg', Complex.neg_im]
  have him2 : (logDeriv tauHalf.thetaTwo ((z₂ - star z₁) / 2)).im =
      (logDeriv tauHalf.thetaTwo ((z₁ - star z₂) / 2)).im := by
    have hc := logDeriv_thetaTwo_conj tauHalf ((z₁ - star z₂) / 2)
    rw [conjTau_of_re_eq_zero re_tauHalf] at hc
    have hst : star ((z₁ - star z₂) / 2) = -((z₂ - star z₁) / 2) := by
      simp only [Complex.star_def, map_div₀, map_sub, starRingEnd_self_apply, map_ofNat]
      ring
    rw [hst] at hc
    have hodd : logDeriv tauHalf.thetaTwo (-((z₂ - star z₁) / 2)) =
        -logDeriv tauHalf.thetaTwo ((z₂ - star z₁) / 2) := by
      have hcomp :=
        (UpperHalfPlane.differentiable_thetaTwo tauHalf (-((z₂ - star z₁) / 2))).hasDerivAt.comp
          ((z₂ - star z₁) / 2) (hasDerivAt_neg _)
      have hfun : (tauHalf.thetaTwo ∘ Neg.neg) = tauHalf.thetaTwo :=
        funext fun u ↦ UpperHalfPlane.thetaTwo_neg tauHalf u
      rw [hfun] at hcomp
      have hderiv : deriv tauHalf.thetaTwo (-((z₂ - star z₁) / 2)) =
          -deriv tauHalf.thetaTwo ((z₂ - star z₁) / 2) := by
        have hu := hcomp.unique
          (UpperHalfPlane.differentiable_thetaTwo tauHalf ((z₂ - star z₁) / 2)).hasDerivAt
        linear_combination -hu
      rw [logDeriv_apply, logDeriv_apply, hderiv, UpperHalfPlane.thetaTwo_neg, neg_div]
    rw [hodd] at hc
    have him : -(logDeriv tauHalf.thetaTwo ((z₂ - star z₁) / 2)).im =
        -(logDeriv tauHalf.thetaTwo ((z₁ - star z₂) / 2)).im := by
      simpa using congrArg Complex.im hc
    linarith
  rw [him1, him2]
  ring

/-- Non-degeneracy of the Region II opposite-pair coalescence domain: every `(z₀, muComplex z₀)`
lies in the closure of the non-colliding two-vortex phase space
`{p : ℂ × ℂ | NonCollidingKleinComplex ![p.1, p.2]}`. -/
theorem mem_closure_nonCollidingKleinComplex_oppositePair (x₀ y₀ : ℝ) :
    let z₀ : ℂ := (x₀ : ℂ) + Complex.I * y₀
    (z₀, muComplex z₀) ∈ closure {p : ℂ × ℂ | NonCollidingKleinComplex ![p.1, p.2]} := by
  intro z₀
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := min (ε / 2) (π / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by positivity)
  have hδ_lt_pi : δ < π := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  refine ⟨(z₀ + (δ : ℂ), muComplex z₀), ?_, ?_⟩
  · rw [Set.mem_ofPred_eq, nonCollidingKleinComplex_iff]
    intro i j hij
    have h01 : coordToTorus (z₀ + (δ : ℂ)) ≠ coordToTorus (muComplex z₀) := by
      rw [ne_eq, coordToTorus_eq_iff]
      rintro ⟨m, n, hmn⟩
      have hre : δ - π = 2 * π * (m : ℝ) := by
        simpa [muComplex_re] using congrArg Complex.re hmn
      rcases lt_or_ge m 0 with hm | hm
      · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
        have hle : 2 * π * (m : ℝ) ≤ -(2 * π) := by nlinarith [Real.pi_pos]
        linarith
      · have hm0 : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hge : 0 ≤ 2 * π * (m : ℝ) := mul_nonneg (by positivity) hm0
        linarith
    have hmu : coordToTorus (z₀ + (δ : ℂ)) ≠ muTorus (coordToTorus (muComplex z₀)) := by
      rw [muTorus_coordToTorus, coordToTorus_muComplex_muComplex, ne_eq, coordToTorus_eq_iff]
      rintro ⟨m, n, hmn⟩
      have him : (0 : ℝ) = π * (n : ℝ) := by simpa using congrArg Complex.im hmn
      have hn0 : n = 0 := by
        have hr : (n : ℝ) = 0 := (mul_eq_zero.mp him.symm).resolve_left Real.pi_ne_zero
        exact_mod_cast hr
      subst hn0
      have hre : δ = 2 * π * (m : ℝ) := by simpa using congrArg Complex.re hmn
      rcases le_or_gt m 0 with hm | hm
      · have hm0 : (m : ℝ) ≤ 0 := by exact_mod_cast hm
        have hle : 2 * π * (m : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hm0
        linarith
      · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hge : 2 * π ≤ 2 * π * (m : ℝ) := by nlinarith [Real.pi_pos]
        linarith
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨h01, hmu⟩
    · refine ⟨h01.symm, ?_⟩
      intro heq
      apply hmu
      calc coordToTorus (z₀ + (δ : ℂ))
          = muTorus (muTorus (coordToTorus (z₀ + (δ : ℂ)))) := (muTorus_involutive _).symm
        _ = muTorus (coordToTorus (muComplex z₀)) := congrArg muTorus heq.symm
    · exact absurd rfl hij
  · rw [Prod.dist_eq, Complex.dist_eq, dist_self]
    have hnorm : ‖z₀ - (z₀ + (δ : ℂ))‖ = δ := by
      rw [show z₀ - (z₀ + (δ : ℂ)) = -(δ : ℂ) by ring, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hδ_pos.le]
    rw [hnorm]
    exact max_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)) hε

/-- Region II opposite-pair solitary-vortex coalescence limit (Theorem 5.3, line 1036): as two
non-colliding vortices $(z_1, z_2)$ approach an opposite-copy pair $(z_0, \mu(z_0))$ with
$z_0 = x_0 + i y_0$, the singular $\theta_2$ image interaction cancels in
$\Gamma_1 \dot{x}_1 - \Gamma_2 \dot{x}_2$, which converges to
$(\Gamma_1 - \Gamma_2) \cdot v_1(\Gamma_1 - \Gamma_2, y_0)$ (a solitary vortex of effective
strength $\Gamma_1 - \Gamma_2$ at height $y_0$). -/
theorem twoVortex_oppositePair_velX_limit (Γ₁ Γ₂ x₀ y₀ : ℝ) :
    let z₀ : ℂ := (x₀ : ℂ) + Complex.I * y₀
    Filter.Tendsto (fun p : ℂ × ℂ ↦ Γ₁ * twoVortexVelX₁ Γ₁ Γ₂ p.1 p.2 -
        Γ₂ * twoVortexVelX₂ Γ₁ Γ₂ p.1 p.2)
      (𝓝[{p : ℂ × ℂ | NonCollidingKleinComplex ![p.1, p.2]}] (z₀, muComplex z₀))
      (𝓝 ((Γ₁ - Γ₂) * oneVortexVelX (Γ₁ - Γ₂) y₀)) := by
  intro z₀
  let G : ℂ × ℂ → ℝ := fun p ↦
    (1 / (2 * π)) * (Γ₁ * Γ₂) * (logDeriv tauHalf.thetaOne ((p.1 - p.2) / 2)).im -
      (1 / π ^ 2) * (Γ₁ * Γ₂) * (p.2.im - p.1.im) +
      Γ₁ * oneVortexVelX Γ₁ p.1.im - Γ₂ * oneVortexVelX Γ₂ p.2.im
  have hfun : (fun p : ℂ × ℂ ↦ Γ₁ * twoVortexVelX₁ Γ₁ Γ₂ p.1 p.2 -
      Γ₂ * twoVortexVelX₂ Γ₁ Γ₂ p.1 p.2) = G := by
    ext p
    exact twoVortex_weighted_velX_sub Γ₁ Γ₂ p.1 p.2
  rw [hfun]
  have harg0 : (z₀ - muComplex z₀) / 2 = Complex.I * (y₀ : ℂ) - (π : ℂ) / 2 := by
    simp only [z₀, muComplex_apply, Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  have hval : G (z₀, muComplex z₀) = (Γ₁ - Γ₂) * oneVortexVelX (Γ₁ - Γ₂) y₀ := by
    dsimp only [G]
    have him1 : z₀.im = y₀ := by simp [z₀]
    have him2 : (muComplex z₀).im = -y₀ := by simp [muComplex_im, z₀]
    rw [harg0, him1, him2, oneVortexVelX_odd Γ₂ y₀]
    simp only [oneVortexVelX_def, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, zero_sub, Complex.div_ofReal_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat]
    have hpi0 : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    field_simp [hpi0]
    ring
  have hcont : ContinuousAt G (z₀, muComplex z₀) := by
    have hw : tauHalf.thetaOne (Complex.I * (y₀ : ℂ) - (π : ℂ) / 2) ≠ 0 :=
      UpperHalfPlane.thetaOne_imag_sub_pi_div_two_ne_zero re_tauHalf y₀
    have h1 : AnalyticAt ℂ tauHalf.thetaOne (Complex.I * (y₀ : ℂ) - (π : ℂ) / 2) :=
      (UpperHalfPlane.differentiable_thetaOne tauHalf).analyticAt _
    have h2 : AnalyticAt ℂ (deriv tauHalf.thetaOne) (Complex.I * (y₀ : ℂ) - (π : ℂ) / 2) :=
      h1.deriv
    have hld0 : ContinuousAt (logDeriv tauHalf.thetaOne) (Complex.I * (y₀ : ℂ) - (π : ℂ) / 2) :=
      (h2.continuousAt.div h1.continuousAt hw).congr
        (Filter.Eventually.of_forall fun u ↦ (logDeriv_apply tauHalf.thetaOne u).symm)
    have hsub : Continuous (fun p : ℂ × ℂ ↦ (p.1 - p.2) / 2) :=
      (continuous_fst.sub continuous_snd).div_const _
    have hld : ContinuousAt (fun p : ℂ × ℂ ↦
        logDeriv tauHalf.thetaOne ((p.1 - p.2) / 2)) (z₀, muComplex z₀) :=
      ContinuousAt.comp (g := logDeriv tauHalf.thetaOne)
        (f := fun p : ℂ × ℂ ↦ (p.1 - p.2) / 2) (by rw [harg0]; exact hld0) hsub.continuousAt
    have hlog : ContinuousAt (fun p : ℂ × ℂ ↦
        (logDeriv tauHalf.thetaOne ((p.1 - p.2) / 2)).im) (z₀, muComplex z₀) :=
      ContinuousAt.comp (g := Complex.im)
        (f := fun p : ℂ × ℂ ↦ logDeriv tauHalf.thetaOne ((p.1 - p.2) / 2))
        Complex.continuous_im.continuousAt hld
    have him1 : ContinuousAt (fun p : ℂ × ℂ ↦ p.1.im) (z₀, muComplex z₀) :=
      (Complex.continuous_im.comp continuous_fst).continuousAt
    have him2 : ContinuousAt (fun p : ℂ × ℂ ↦ p.2.im) (z₀, muComplex z₀) :=
      (Complex.continuous_im.comp continuous_snd).continuousAt
    have hv1 : ContinuousAt (fun p : ℂ × ℂ ↦ oneVortexVelX Γ₁ p.1.im) (z₀, muComplex z₀) :=
      ContinuousAt.comp (g := oneVortexVelX Γ₁) (f := fun p : ℂ × ℂ ↦ p.1.im)
        (continuous_oneVortexVelX Γ₁).continuousAt him1
    have hv2 : ContinuousAt (fun p : ℂ × ℂ ↦ oneVortexVelX Γ₂ p.2.im) (z₀, muComplex z₀) :=
      ContinuousAt.comp (g := oneVortexVelX Γ₂) (f := fun p : ℂ × ℂ ↦ p.2.im)
        (continuous_oneVortexVelX Γ₂).continuousAt him2
    exact ((((continuousAt_const.mul hlog).sub
      (continuousAt_const.mul (him2.sub him1))).add
      (continuousAt_const.mul hv1)).sub (continuousAt_const.mul hv2))
  rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Stationary opposite-pair momentum characterization in Region II (Theorem 5.3, line 1036):
for a vortex pair $(z_0, \mu(z_0))$ at height $y_0 \in [-\pi/2, \pi/2]$ with
$\Gamma_1 - \Gamma_2 \neq 0$ and momentum $C = \Gamma_1 y_0 + \Gamma_2 (-y_0) =
(\Gamma_1 - \Gamma_2) y_0$, the effective drift
$(\Gamma_1 - \Gamma_2) v_1(\Gamma_1 - \Gamma_2, y_0)$ vanishes if and only if
$$C \in \left\{0,\, \pm\frac{\pi}{4}(\Gamma_1 - \Gamma_2),\,
  \pm\frac{\pi}{2}(\Gamma_1 - \Gamma_2)\right\}.$$ -/
theorem twoVortex_stationary_oppositePair_momentum_iff {Γ₁ Γ₂ : ℝ} (hdiff : Γ₁ - Γ₂ ≠ 0)
    {y₀ : ℝ} (hy₀_lo : -(π / 2) ≤ y₀) (hy₀_hi : y₀ ≤ π / 2) :
    let C : ℝ := (Γ₁ - Γ₂) * y₀
    (Γ₁ - Γ₂) * oneVortexVelX (Γ₁ - Γ₂) y₀ = 0 ↔
      C = 0 ∨ C = (π / 4) * (Γ₁ - Γ₂) ∨ C = -(π / 4) * (Γ₁ - Γ₂) ∨
        C = (π / 2) * (Γ₁ - Γ₂) ∨ C = -(π / 2) * (Γ₁ - Γ₂) := by
  intro C
  rw [mul_eq_zero, or_iff_right hdiff, oneVortexVelX_eq_zero_iff_mem_Icc hdiff hy₀_lo hy₀_hi]
  constructor
  · rintro (hy | hy | hy | hy | hy)
    · left; simp [C, hy]
    · right; left; dsimp only [C]; rw [hy]; ring
    · right; right; left; dsimp only [C]; rw [hy]; ring
    · right; right; right; left; dsimp only [C]; rw [hy]; ring
    · right; right; right; right; dsimp only [C]; rw [hy]; ring
  · rintro (hC | hC | hC | hC | hC)
    · left
      have h0 : (Γ₁ - Γ₂) * y₀ = 0 := hC
      exact (mul_eq_zero.mp h0).resolve_left hdiff
    · right; left
      have h1 : (Γ₁ - Γ₂) * y₀ = (Γ₁ - Γ₂) * (π / 4) := by dsimp only [C] at hC; linarith
      exact mul_left_cancel₀ hdiff h1
    · right; right; left
      have h1 : (Γ₁ - Γ₂) * y₀ = (Γ₁ - Γ₂) * (-(π / 4)) := by dsimp only [C] at hC; linarith
      exact mul_left_cancel₀ hdiff h1
    · right; right; right; left
      have h1 : (Γ₁ - Γ₂) * y₀ = (Γ₁ - Γ₂) * (π / 2) := by dsimp only [C] at hC; linarith
      exact mul_left_cancel₀ hdiff h1
    · right; right; right; right
      have h1 : (Γ₁ - Γ₂) * y₀ = (Γ₁ - Γ₂) * (-(π / 2)) := by dsimp only [C] at hC; linarith
      exact mul_left_cancel₀ hdiff h1

/-- Compiling counterexample for Erratum 6 (Theorem 5.3, Section 5, line 1036): the source
claims that in both Regions I and II a pair is stationary if and only if
$C \in \{0, \pm\frac{\pi}{4}(\Gamma_1 + \Gamma_2), \pm\frac{\pi}{2}(\Gamma_1 + \Gamma_2)\}$.
In Region II around $(z_0, \mu(z_0))$, the momentum is $C = (\Gamma_1 - \Gamma_2) y_0$ and the
effective solitary-vortex drift is $(\Gamma_1 - \Gamma_2) v_1(\Gamma_1 - \Gamma_2, y_0)$.
At $(\Gamma_1, \Gamma_2) = (2, 1)$ and $y_0 = \frac{\pi}{4}$, the pair is stationary while
$C = \frac{\pi}{4} \notin \{0, \pm\frac{\pi}{4}(\Gamma_1 + \Gamma_2),
\pm\frac{\pi}{2}(\Gamma_1 + \Gamma_2)\}$; conversely, at $(\Gamma_1, \Gamma_2) = (5, 1)$ and
$y_0 = \frac{3\pi}{8}$, $C = \frac{\pi}{4}(\Gamma_1 + \Gamma_2)$ lies in the stated set yet
$(\Gamma_1 - \Gamma_2) v_1(\Gamma_1 - \Gamma_2, y_0) \neq 0$. -/
theorem erratum_regionII_stationary_momentum_counterexample :
    (∃ (Γ₁ Γ₂ x₀ y₀ : ℝ),
      let z₀ : ℂ := (x₀ : ℂ) + Complex.I * y₀
      let C : ℝ := kleinMomentum ![Γ₁, Γ₂] ![z₀, muComplex z₀]
      Γ₁ - Γ₂ ≠ 0 ∧ -(π / 2) ≤ y₀ ∧ y₀ ≤ π / 2 ∧
      (z₀, muComplex z₀) ∈ closure {p : ℂ × ℂ | NonCollidingKleinComplex ![p.1, p.2]} ∧
      (Γ₁ - Γ₂) * oneVortexVelX (Γ₁ - Γ₂) y₀ = 0 ∧
      ¬ (C = 0 ∨ C = (π / 4) * (Γ₁ + Γ₂) ∨ C = -(π / 4) * (Γ₁ + Γ₂) ∨
          C = (π / 2) * (Γ₁ + Γ₂) ∨ C = -(π / 2) * (Γ₁ + Γ₂))) ∧
    (∃ (Γ₁ Γ₂ x₀ y₀ : ℝ),
      let z₀ : ℂ := (x₀ : ℂ) + Complex.I * y₀
      let C : ℝ := kleinMomentum ![Γ₁, Γ₂] ![z₀, muComplex z₀]
      Γ₁ - Γ₂ ≠ 0 ∧ -(π / 2) ≤ y₀ ∧ y₀ ≤ π / 2 ∧
      (z₀, muComplex z₀) ∈ closure {p : ℂ × ℂ | NonCollidingKleinComplex ![p.1, p.2]} ∧
      C = (π / 4) * (Γ₁ + Γ₂) ∧
      (Γ₁ - Γ₂) * oneVortexVelX (Γ₁ - Γ₂) y₀ ≠ 0) := by
  have hpi : 0 < π := Real.pi_pos
  refine ⟨⟨2, 1, 0, π / 4, by norm_num, by linarith, by linarith,
      mem_closure_nonCollidingKleinComplex_oppositePair 0 (π / 4), ?_, ?_⟩,
    ⟨5, 1, 0, 3 * π / 8, by norm_num, by linarith, by linarith,
      mem_closure_nonCollidingKleinComplex_oppositePair 0 (3 * π / 8), ?_, ?_⟩⟩
  · exact (twoVortex_stationary_oppositePair_momentum_iff (Γ₁ := 2) (Γ₂ := 1)
      (by norm_num) (by linarith) (by linarith)).mpr (Or.inr (Or.inl (by ring)))
  · have hC : kleinMomentum ![2, 1] ![(((0 : ℝ) : ℂ) + Complex.I * (π / 4 : ℝ)),
        muComplex (((0 : ℝ) : ℂ) + Complex.I * (π / 4 : ℝ))] = π / 4 := by
      simp [kleinMomentum_def, Fin.sum_univ_two, muComplex_im]; ring
    rw [hC]; rintro (h | h | h | h | h) <;> linarith
  · simp [kleinMomentum_def, Fin.sum_univ_two, muComplex_im]; ring
  · have hiff := twoVortex_stationary_oppositePair_momentum_iff (Γ₁ := 5) (Γ₂ := 1)
      (y₀ := 3 * π / 8) (by norm_num) (by linarith) (by linarith)
    dsimp only at hiff
    rw [ne_eq, hiff]
    rintro (h | h | h | h | h) <;> linarith

end Papers.arxiv_2202_06175

end
