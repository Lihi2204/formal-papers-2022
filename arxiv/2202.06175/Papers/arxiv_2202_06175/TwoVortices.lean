module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nataliya A. Balabanova, "A Hamiltonian approach for point vortices on non-orientable surfaces II:
the Klein bottle", arXiv:2202.06175v1, https://arxiv.org/abs/2202.06175. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2202_06175.SpecialSolutions

/-!
# Two-Vortex Dynamics and Reduced Hamiltonian on the Klein Bottle (Section 5)

Formalization of the first half of Section 5 of `main.tex`
(`arXiv:2202.06175v1`, lines 939–982):

- `kleinTwoVortexHamiltonian`, `kleinTwoVortexHamiltonian_def`, and
  `kleinTwoVortexHamiltonian_eq_kleinHamiltonian`: explicit two-vortex Hamiltonian (Eq. (5.1),
  line 944), its dependence on $\xi = x_1 - x_2$, and $2\pi$-periodicity in $\xi$.
- `twoVortexVelX₁`, `twoVortexVelY₁`, `twoVortexVelX₂`, `twoVortexVelY₂`, `twoVortexVelZ₁`,
  `twoVortexVelZ₁_def`, `twoVortexVelZ₂`, `twoVortexVelZ₂_def`: two-vortex equations of motion
  (Eq. (5.2), line 963), agreement with the general $N$-vortex velocities at $N = 2$,
  conjugate-variable formulas, and Wirtinger form
  $\dot{z}_k = -\frac{2i}{\Gamma_k}\frac{\partial \mathcal{H}}{\partial \bar{z}_k}$.
- `kleinTwoVortexReducedHamiltonian` and `kleinTwoVortexReducedHamiltonian_def`: reduced
  Hamiltonian obtained by eliminating $y_2 = (C - \Gamma_1 y_1) / \Gamma_2$ (lines 975–982), its
  $2\pi$-periodicity in $\xi$, loss of $\pi$-periodicity in $y_1$, partial derivatives
  `hasDerivAt_kleinTwoVortexReducedHamiltonian_xi`
  ($\partial_\xi \mathcal{H}_{\mathrm{red}} = -\Gamma_1 \dot{y}_1$) and
  `hasDerivAt_kleinTwoVortexReducedHamiltonian_y₁`
  ($\partial_{y_1} \mathcal{H}_{\mathrm{red}} = \Gamma_1(\dot{x}_1 - \dot{x}_2)$), and
  `reducedHamiltonian_critical_iff`.
- Compiling counterexamples documenting four source discrepancies recorded in `README.md`.

## Main declarations

- `kleinTwoVortexHamiltonian`, `kleinTwoVortexHamiltonian_def`,
  `kleinTwoVortexHamiltonian_eq_kleinHamiltonian`
- `twoVortexVelZ₁`, `twoVortexVelZ₁_def`, `twoVortexVelZ₂`, `twoVortexVelZ₂_def`,
  `twoVortexVelZ₁_conj_formula`, `twoVortexVelZ₂_conj_formula`, `twoVortexVelZ₁_wirtinger`
- `kleinTwoVortexReducedHamiltonian`, `kleinTwoVortexReducedHamiltonian_def`,
  `hasDerivAt_kleinTwoVortexReducedHamiltonian_xi`,
  `hasDerivAt_kleinTwoVortexReducedHamiltonian_y₁`, `reducedHamiltonian_critical_iff`
- `erratum_kleinRobin_remark_sign_counterexample`, `erratum_wirtinger_factor_counterexample`,
  `erratum_twoVortex_eom_half_factor_counterexample`,
  `erratum_thetaFour_cosine_series_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2202.06175v1`), Section 2.1 (line 197),
  Section 2.3 Remark (line 773), and Section 5 (lines 939–982).

## Source discrepancies

- Verified counterexamples to Def. 2.1 at line 197 (doubled $n = 0$ term in the $\theta_4$ cosine
  series, item 1), Remark at line 773 ($R_M$ sign, item 2), unnumbered display at line 958
  (missing $1/\Gamma_k$ factor in $\dot{z}_k = -2i \partial_{\bar{z}_k}\mathcal{H}$, item 4),
  and Eq. (5.2) at lines 963–969 (missing inner $1/2$ chain-rule factor, item 5); see
  `Papers/arxiv-2202.06175/README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open Complex Filter Real Topology
open scoped ComplexConjugate Real UpperHalfPlane

namespace Papers.arxiv_2202_06175

/-! ### 1. Two-Vortex Hamiltonian and Equations of Motion (Eqs. (5.1)–(5.2)) -/

/-- Explicit two-vortex Hamiltonian on the Klein bottle (Section 5, Eq. (5.1), line 944):
$$\mathcal{H} = -\frac{1}{2\pi}\Gamma_1\Gamma_2\log\left|\theta_1\left(\frac{z_1-z_2}{2},
e^{-\pi/2}\right)\right| + \frac{1}{2\pi}\Gamma_1\Gamma_2
\log\left|\theta_2\left(\frac{z_1-\bar{z}_2}{2}, e^{-\pi/2}\right)\right|
- \frac{1}{\pi^2}\Gamma_1\Gamma_2 y_1 y_2 + \sum_{k=1}^2 \frac{\Gamma_k^2}{4\pi}
\left(\log\left|\theta_1\left(iy_k - \frac{\pi}{2}, e^{-\pi/2}\right)\right|
- \frac{2y_k^2}{\pi}\right).$$ -/
def kleinTwoVortexHamiltonian (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) : ℝ :=
  -(1 / (2 * π)) * (Γ₁ * Γ₂) * Real.log ‖tauHalf.thetaOne ((z₁ - z₂) / 2)‖ +
    (1 / (2 * π)) * (Γ₁ * Γ₂) * Real.log ‖tauHalf.thetaTwo ((z₁ - star z₂) / 2)‖ -
    (1 / π ^ 2) * (Γ₁ * Γ₂) * (z₁.im * z₂.im) +
    (1 / (4 * π)) * Γ₁ ^ 2 *
      (Real.log ‖tauHalf.thetaOne (Complex.I * z₁.im - π / 2)‖ - 2 * z₁.im ^ 2 / π) +
    (1 / (4 * π)) * Γ₂ ^ 2 *
      (Real.log ‖tauHalf.thetaOne (Complex.I * z₂.im - π / 2)‖ - 2 * z₂.im ^ 2 / π)

/-- Definitional unfolding of `kleinTwoVortexHamiltonian`. -/
theorem kleinTwoVortexHamiltonian_def (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) :
    kleinTwoVortexHamiltonian Γ₁ Γ₂ z₁ z₂ =
      -(1 / (2 * π)) * (Γ₁ * Γ₂) * Real.log ‖tauHalf.thetaOne ((z₁ - z₂) / 2)‖ +
        (1 / (2 * π)) * (Γ₁ * Γ₂) * Real.log ‖tauHalf.thetaTwo ((z₁ - star z₂) / 2)‖ -
        (1 / π ^ 2) * (Γ₁ * Γ₂) * (z₁.im * z₂.im) +
        (1 / (4 * π)) * Γ₁ ^ 2 *
          (Real.log ‖tauHalf.thetaOne (Complex.I * z₁.im - π / 2)‖ - 2 * z₁.im ^ 2 / π) +
        (1 / (4 * π)) * Γ₂ ^ 2 *
          (Real.log ‖tauHalf.thetaOne (Complex.I * z₂.im - π / 2)‖ - 2 * z₂.im ^ 2 / π) := rfl

/-- `kleinTwoVortexHamiltonian` agrees identically with the general $N$-vortex Hamiltonian
`kleinHamiltonian` specialized to $N = 2$. -/
theorem kleinTwoVortexHamiltonian_eq_kleinHamiltonian (Γ : Fin 2 → ℝ) (z : Fin 2 → ℂ) :
    kleinHamiltonian Γ z = kleinTwoVortexHamiltonian (Γ 0) (Γ 1) (z 0) (z 1) := by
  simp only [kleinHamiltonian_def, Fin.sum_univ_two, lt_self_iff_false, Fin.isValue, ↓reduceIte,
    zero_lt_one, not_lt_of_gt, add_zero, zero_add, kleinTwoVortexHamiltonian, kleinRobinTerm_def]
  ring

/-- `kleinTwoVortexHamiltonian` depends on the horizontal coordinates $x_1, x_2$ only through
their difference $\xi = x_1 - x_2$ (Section 5, line 971). -/
theorem kleinTwoVortexHamiltonian_eq_of_xSub (Γ₁ Γ₂ x₁ y₁ x₂ y₂ : ℝ) :
    kleinTwoVortexHamiltonian Γ₁ Γ₂ ((x₁ : ℂ) + Complex.I * y₁) ((x₂ : ℂ) + Complex.I * y₂) =
      kleinTwoVortexHamiltonian Γ₁ Γ₂ (((x₁ - x₂ : ℝ) : ℂ) + Complex.I * y₁) (Complex.I * y₂) := by
  have h1 : (((x₁ : ℂ) + Complex.I * y₁) - ((x₂ : ℂ) + Complex.I * y₂)) / 2 =
      ((((x₁ - x₂ : ℝ) : ℂ) + Complex.I * y₁) - Complex.I * y₂) / 2 := by
    push_cast; ring
  have h2 : (((x₁ : ℂ) + Complex.I * y₁) - star ((x₂ : ℂ) + Complex.I * y₂)) / 2 =
      ((((x₁ - x₂ : ℝ) : ℂ) + Complex.I * y₁) - star (Complex.I * y₂)) / 2 := by
    simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have him1 : ((x₁ : ℂ) + Complex.I * y₁).im = (((x₁ - x₂ : ℝ) : ℂ) + Complex.I * y₁).im := by
    simp
  have him2 : ((x₂ : ℂ) + Complex.I * y₂).im = (Complex.I * (y₂ : ℂ)).im := by simp
  simp only [kleinTwoVortexHamiltonian, h1, h2, him1, him2]

/-- `kleinTwoVortexHamiltonian` is $2\pi$-periodic in $\xi = x_1 - x_2$ (Section 5, line 978). -/
theorem kleinTwoVortexHamiltonian_periodic_xSub (Γ₁ Γ₂ ξ y₁ y₂ : ℝ) :
    kleinTwoVortexHamiltonian Γ₁ Γ₂
        (((ξ + 2 * π : ℝ) : ℂ) + Complex.I * y₁) (Complex.I * y₂) =
      kleinTwoVortexHamiltonian Γ₁ Γ₂ ((ξ : ℂ) + Complex.I * y₁) (Complex.I * y₂) := by
  have h1 : ((((ξ + 2 * π : ℝ) : ℂ) + Complex.I * y₁) - Complex.I * y₂) / 2 =
      (((ξ : ℂ) + Complex.I * y₁) - Complex.I * y₂) / 2 + π := by
    push_cast; ring
  have h2 : ((((ξ + 2 * π : ℝ) : ℂ) + Complex.I * y₁) - star (Complex.I * y₂)) / 2 =
      (((ξ : ℂ) + Complex.I * y₁) - star (Complex.I * y₂)) / 2 + π := by
    simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have him1 : (((ξ + 2 * π : ℝ) : ℂ) + Complex.I * y₁).im = ((ξ : ℂ) + Complex.I * y₁).im := by
    simp
  simp only [kleinTwoVortexHamiltonian, h1, h2, him1, UpperHalfPlane.thetaOne_add_pi,
    UpperHalfPlane.thetaTwo_add_pi, norm_neg]

/-- Horizontal velocity $\dot{x}_1$ of the first vortex in a two-vortex system. -/
def twoVortexVelX₁ (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) : ℝ :=
  (1 / (4 * π)) * Γ₂ *
      ((logDeriv tauHalf.thetaOne ((z₁ - z₂) / 2)).im -
        (logDeriv tauHalf.thetaTwo ((z₁ - star z₂) / 2)).im) -
    (1 / π ^ 2) * Γ₂ * z₂.im + oneVortexVelX Γ₁ z₁.im

/-- Definitional unfolding of `twoVortexVelX₁`. -/
theorem twoVortexVelX₁_def (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) :
    twoVortexVelX₁ Γ₁ Γ₂ z₁ z₂ =
      (1 / (4 * π)) * Γ₂ *
          ((logDeriv tauHalf.thetaOne ((z₁ - z₂) / 2)).im -
            (logDeriv tauHalf.thetaTwo ((z₁ - star z₂) / 2)).im) -
        (1 / π ^ 2) * Γ₂ * z₂.im + oneVortexVelX Γ₁ z₁.im := rfl

/-- Vertical velocity $\dot{y}_1$ of the first vortex in a two-vortex system. -/
def twoVortexVelY₁ (Γ₂ : ℝ) (z₁ z₂ : ℂ) : ℝ :=
  (1 / (4 * π)) * Γ₂ *
    ((logDeriv tauHalf.thetaOne ((z₁ - z₂) / 2)).re -
      (logDeriv tauHalf.thetaTwo ((z₁ - star z₂) / 2)).re)

/-- Definitional unfolding of `twoVortexVelY₁`. -/
theorem twoVortexVelY₁_def (Γ₂ : ℝ) (z₁ z₂ : ℂ) :
    twoVortexVelY₁ Γ₂ z₁ z₂ =
      (1 / (4 * π)) * Γ₂ *
        ((logDeriv tauHalf.thetaOne ((z₁ - z₂) / 2)).re -
          (logDeriv tauHalf.thetaTwo ((z₁ - star z₂) / 2)).re) := rfl

/-- Horizontal velocity $\dot{x}_2$ of the second vortex in a two-vortex system. -/
def twoVortexVelX₂ (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) : ℝ :=
  (1 / (4 * π)) * Γ₁ *
      ((logDeriv tauHalf.thetaOne ((z₂ - z₁) / 2)).im -
        (logDeriv tauHalf.thetaTwo ((z₂ - star z₁) / 2)).im) -
    (1 / π ^ 2) * Γ₁ * z₁.im + oneVortexVelX Γ₂ z₂.im

/-- Definitional unfolding of `twoVortexVelX₂`. -/
theorem twoVortexVelX₂_def (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) :
    twoVortexVelX₂ Γ₁ Γ₂ z₁ z₂ =
      (1 / (4 * π)) * Γ₁ *
          ((logDeriv tauHalf.thetaOne ((z₂ - z₁) / 2)).im -
            (logDeriv tauHalf.thetaTwo ((z₂ - star z₁) / 2)).im) -
        (1 / π ^ 2) * Γ₁ * z₁.im + oneVortexVelX Γ₂ z₂.im := rfl

/-- Vertical velocity $\dot{y}_2$ of the second vortex in a two-vortex system. -/
def twoVortexVelY₂ (Γ₁ : ℝ) (z₁ z₂ : ℂ) : ℝ :=
  (1 / (4 * π)) * Γ₁ *
    ((logDeriv tauHalf.thetaOne ((z₂ - z₁) / 2)).re -
      (logDeriv tauHalf.thetaTwo ((z₂ - star z₁) / 2)).re)

/-- Definitional unfolding of `twoVortexVelY₂`. -/
theorem twoVortexVelY₂_def (Γ₁ : ℝ) (z₁ z₂ : ℂ) :
    twoVortexVelY₂ Γ₁ z₁ z₂ =
      (1 / (4 * π)) * Γ₁ *
        ((logDeriv tauHalf.thetaOne ((z₂ - z₁) / 2)).re -
          (logDeriv tauHalf.thetaTwo ((z₂ - star z₁) / 2)).re) := rfl

/-- Complex velocity $\dot{z}_1 = \dot{x}_1 + i \dot{y}_1$ of the first vortex. -/
def twoVortexVelZ₁ (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  (twoVortexVelX₁ Γ₁ Γ₂ z₁ z₂ : ℂ) + Complex.I * (twoVortexVelY₁ Γ₂ z₁ z₂ : ℂ)

/-- Definitional unfolding of `twoVortexVelZ₁`. -/
theorem twoVortexVelZ₁_def (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) :
    twoVortexVelZ₁ Γ₁ Γ₂ z₁ z₂ =
      (twoVortexVelX₁ Γ₁ Γ₂ z₁ z₂ : ℂ) + Complex.I * (twoVortexVelY₁ Γ₂ z₁ z₂ : ℂ) := rfl

/-- Complex velocity $\dot{z}_2 = \dot{x}_2 + i \dot{y}_2$ of the second vortex. -/
def twoVortexVelZ₂ (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  (twoVortexVelX₂ Γ₁ Γ₂ z₁ z₂ : ℂ) + Complex.I * (twoVortexVelY₂ Γ₁ z₁ z₂ : ℂ)

/-- Definitional unfolding of `twoVortexVelZ₂`. -/
theorem twoVortexVelZ₂_def (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) :
    twoVortexVelZ₂ Γ₁ Γ₂ z₁ z₂ =
      (twoVortexVelX₂ Γ₁ Γ₂ z₁ z₂ : ℂ) + Complex.I * (twoVortexVelY₂ Γ₁ z₁ z₂ : ℂ) := rfl

theorem twoVortexVelX₁_eq_vortexVelX (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) :
    twoVortexVelX₁ Γ₁ Γ₂ z₁ z₂ = vortexVelX ![Γ₁, Γ₂] ![z₁, z₂] 0 := by
  simp [twoVortexVelX₁, vortexVelX_def, mul_assoc]

theorem twoVortexVelY₁_eq_vortexVelY (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) :
    twoVortexVelY₁ Γ₂ z₁ z₂ = vortexVelY ![Γ₁, Γ₂] ![z₁, z₂] 0 := by
  simp [twoVortexVelY₁, vortexVelY_def, mul_assoc]

theorem twoVortexVelX₂_eq_vortexVelX (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) :
    twoVortexVelX₂ Γ₁ Γ₂ z₁ z₂ = vortexVelX ![Γ₁, Γ₂] ![z₁, z₂] 1 := by
  simp [twoVortexVelX₂, vortexVelX_def, mul_assoc]

theorem twoVortexVelY₂_eq_vortexVelY (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) :
    twoVortexVelY₂ Γ₁ z₁ z₂ = vortexVelY ![Γ₁, Γ₂] ![z₁, z₂] 1 := by
  simp [twoVortexVelY₂, vortexVelY_def, mul_assoc]

private lemma logDeriv_thetaOne_neg_c (w : ℂ) :
    logDeriv tauHalf.thetaOne (-w) = -logDeriv tauHalf.thetaOne w := by
  have hcomp :=
    (UpperHalfPlane.differentiable_thetaOne tauHalf (-w)).hasDerivAt.comp w (hasDerivAt_neg w)
  have hfun : (tauHalf.thetaOne ∘ Neg.neg) = fun u : ℂ ↦ -tauHalf.thetaOne u :=
    funext fun u ↦ UpperHalfPlane.thetaOne_neg tauHalf u
  rw [hfun] at hcomp
  have hneg := (UpperHalfPlane.differentiable_thetaOne tauHalf w).hasDerivAt.neg
  have hderiv : deriv tauHalf.thetaOne (-w) = deriv tauHalf.thetaOne w := by
    have hu := hcomp.unique hneg
    linear_combination -hu
  rw [logDeriv_apply, logDeriv_apply, hderiv, UpperHalfPlane.thetaOne_neg, div_neg]

private lemma star_logDeriv_thetaOne_div_two {w : ℂ} (hw : tauHalf.thetaOne (w / 2) ≠ 0) :
    star (logDeriv tauHalf.thetaOne (w / 2)) = logDeriv tauHalf.thetaOne (star w / 2) := by
  have hstar : star w / 2 = star (w / 2) := by
    simp only [Complex.star_def, map_div₀, map_ofNat]
  have hw_star : tauHalf.thetaOne (star w / 2) ≠ 0 := by
    rw [hstar, ← UpperHalfPlane.thetaOne_conj_of_re_eq_zero re_tauHalf]
    exact star_ne_zero.mpr hw
  rw [logDeriv_apply, logDeriv_apply, hstar, deriv_thetaOne_conj_of_re_eq_zero re_tauHalf,
    ← UpperHalfPlane.thetaOne_conj_of_re_eq_zero re_tauHalf, Complex.star_def, map_div₀]

private lemma star_logDeriv_thetaTwo_div_two {w : ℂ} (hw : tauHalf.thetaTwo (w / 2) ≠ 0) :
    star (logDeriv tauHalf.thetaTwo (w / 2)) = logDeriv tauHalf.thetaTwo (star w / 2) := by
  have hstar : star w / 2 = star (w / 2) := by
    simp only [Complex.star_def, map_div₀, map_ofNat]
  have hw_star : tauHalf.thetaTwo (star w / 2) ≠ 0 := by
    rw [hstar, ← UpperHalfPlane.thetaTwo_conj_of_re_eq_zero re_tauHalf]
    exact star_ne_zero.mpr hw
  rw [logDeriv_apply, logDeriv_apply, hstar, deriv_thetaTwo_conj_of_re_eq_zero re_tauHalf,
    ← UpperHalfPlane.thetaTwo_conj_of_re_eq_zero re_tauHalf, Complex.star_def, map_div₀]

private lemma star_logDeriv_thetaOne_self_term (z : ℂ) :
    star (logDeriv tauHalf.thetaOne (Complex.I * z.im - π / 2)) =
      logDeriv tauHalf.thetaOne ((star z - z) / 2 + π / 2) := by
  have hc := logDeriv_thetaOne_conj tauHalf (Complex.I * z.im - π / 2)
  rw [conjTau_of_re_eq_zero re_tauHalf] at hc
  have harg : star (Complex.I * (z.im : ℂ) - (π : ℂ) / 2) =
      ((star z - z) / 2 + (π : ℂ) / 2) - π := by
    apply Complex.ext <;> simp <;> ring
  have hper : logDeriv tauHalf.thetaOne (((star z - z) / 2 + (π : ℂ) / 2) - π) =
      logDeriv tauHalf.thetaOne ((star z - z) / 2 + (π : ℂ) / 2) := by
    set w := ((star z - z) / 2 + (π : ℂ) / 2) - π
    have hw_pi : w + (π : ℂ) = (star z - z) / 2 + (π : ℂ) / 2 := by ring
    have hfun : (tauHalf.thetaOne ∘ fun u : ℂ ↦ u + (π : ℂ)) =
        fun u : ℂ ↦ -tauHalf.thetaOne u :=
      funext fun u ↦ UpperHalfPlane.thetaOne_add_pi tauHalf u
    have hcomp :=
      (UpperHalfPlane.differentiable_thetaOne tauHalf (w + π)).hasDerivAt.scomp
        w ((hasDerivAt_id' w).add_const (π : ℂ))
    rw [hfun, one_smul] at hcomp
    have hderiv : deriv tauHalf.thetaOne (w + π) = -deriv tauHalf.thetaOne w :=
      hcomp.unique (UpperHalfPlane.differentiable_thetaOne tauHalf w).hasDerivAt.neg
    rw [← hw_pi, logDeriv_apply, logDeriv_apply, hderiv, UpperHalfPlane.thetaOne_add_pi,
      neg_div_neg_eq]
  rw [harg, hper] at hc
  exact hc.symm

private lemma im_add_I_mul_re (w : ℂ) :
    (w.im : ℂ) + Complex.I * (w.re : ℂ) = Complex.I * star w := by
  apply Complex.ext <;> simp

/-- Corrected conjugate-variable equation of motion for $\dot{z}_1$ (Section 5, Eq. (5.2),
line 965, restoring the inner $1/2$ chain-rule factor on the $\theta_k'/\theta_k$ terms so their
prefactors are $\frac{1}{8\pi}$ rather than $\frac{1}{4\pi}$). -/
theorem twoVortexVelZ₁_conj_formula (Γ₁ Γ₂ : ℝ) {z₁ z₂ : ℂ}
    (hz : NonCollidingKleinComplex ![z₁, z₂]) :
    twoVortexVelZ₁ Γ₁ Γ₂ z₁ z₂ =
      -2 * Complex.I *
        (-(1 / (8 * π)) * Γ₂ * logDeriv tauHalf.thetaOne ((star z₁ - star z₂) / 2) +
          (1 / (8 * π)) * Γ₂ * logDeriv tauHalf.thetaTwo ((star z₁ - z₂) / 2) +
          (1 / (4 * π ^ 2)) * Γ₂ * (star z₂ - z₂) +
          (1 / (8 * π)) * Γ₁ * logDeriv tauHalf.thetaOne ((star z₁ - z₁) / 2 + π / 2) +
          (1 / (4 * π)) * Γ₁ * ((star z₁ - z₁) / π)) := by
  have hnc := hz
  rw [nonCollidingKleinComplex_iff_theta] at hnc
  have hne1 : tauHalf.thetaOne ((z₁ - z₂) / 2) ≠ 0 := (hnc 0 1 (by decide)).1
  have hne2 : tauHalf.thetaTwo ((z₁ - star z₂) / 2) ≠ 0 := (hnc 0 1 (by decide)).2
  rw [twoVortexVelZ₁, twoVortexVelX₁, twoVortexVelY₁, oneVortexVelX_def]
  have h1 : ((logDeriv tauHalf.thetaOne ((z₁ - z₂) / 2)).im : ℂ) +
      Complex.I * ((logDeriv tauHalf.thetaOne ((z₁ - z₂) / 2)).re : ℂ) =
      Complex.I * logDeriv tauHalf.thetaOne ((star z₁ - star z₂) / 2) := by
    rw [im_add_I_mul_re, star_logDeriv_thetaOne_div_two hne1]
    simp
  have h2 : ((logDeriv tauHalf.thetaTwo ((z₁ - star z₂) / 2)).im : ℂ) +
      Complex.I * ((logDeriv tauHalf.thetaTwo ((z₁ - star z₂) / 2)).re : ℂ) =
      Complex.I * logDeriv tauHalf.thetaTwo ((star z₁ - z₂) / 2) := by
    rw [im_add_I_mul_re, star_logDeriv_thetaTwo_div_two hne2]
    simp
  have h3 : (z₂.im : ℂ) = Complex.I * (star z₂ - z₂) / 2 := by
    apply Complex.ext <;> simp
  have hself_re : (Complex.I * logDeriv tauHalf.thetaOne (Complex.I * z₁.im - π / 2) -
      4 * z₁.im / π).re =
      -(logDeriv tauHalf.thetaOne (Complex.I * z₁.im - π / 2)).im - 4 * z₁.im / π := by
    simp
  have hself : ((Complex.I * logDeriv tauHalf.thetaOne (Complex.I * z₁.im - π / 2) -
      4 * z₁.im / π).re : ℂ) =
      -Complex.I *
        (logDeriv tauHalf.thetaOne ((star z₁ - z₁) / 2 + π / 2) + 2 * (star z₁ - z₁) / π) := by
    have hconj := star_logDeriv_thetaOne_self_term z₁
    have harg : (star z₁ - z₁) / 2 + (π : ℂ) / 2 =
        -(Complex.I * (z₁.im : ℂ) - (π : ℂ) / 2) := by
      apply Complex.ext
      · simp
      · simp; ring
    have hneg : logDeriv tauHalf.thetaOne ((star z₁ - z₁) / 2 + π / 2) =
        -logDeriv tauHalf.thetaOne (Complex.I * z₁.im - π / 2) := by
      rw [harg, logDeriv_thetaOne_neg_c]
    have him0 : (logDeriv tauHalf.thetaOne (Complex.I * z₁.im - π / 2)).re = 0 := by
      have hre := congrArg Complex.re (hconj.trans hneg)
      simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
      linarith
    have hstar_eq : logDeriv tauHalf.thetaOne ((star z₁ - z₁) / 2 + π / 2) =
        -Complex.I * ((logDeriv tauHalf.thetaOne (Complex.I * z₁.im - π / 2)).im : ℂ) := by
      rw [hneg]
      conv_lhs =>
        rw [← Complex.re_add_im (logDeriv tauHalf.thetaOne (Complex.I * z₁.im - π / 2)), him0]
      simp [mul_comm]
    have hz1_sub : star z₁ - z₁ = -2 * Complex.I * (z₁.im : ℂ) := by
      apply Complex.ext
      · simp
      · simp; ring
    rw [hself_re, hstar_eq, hz1_sub]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  push_cast
  calc
    (1 / (4 * (π : ℂ))) * (Γ₂ : ℂ) *
        ((logDeriv tauHalf.thetaOne ((z₁ - z₂) / 2)).im -
          (logDeriv tauHalf.thetaTwo ((z₁ - star z₂) / 2)).im) -
      (1 / (π : ℂ) ^ 2) * (Γ₂ : ℂ) * (z₂.im : ℂ) +
      ((Γ₁ : ℂ) / (4 * (π : ℂ))) *
        ((Complex.I * logDeriv tauHalf.thetaOne (Complex.I * z₁.im - π / 2) -
          4 * z₁.im / π).re : ℂ) +
      Complex.I * ((1 / (4 * (π : ℂ))) * (Γ₂ : ℂ) *
        ((logDeriv tauHalf.thetaOne ((z₁ - z₂) / 2)).re -
          (logDeriv tauHalf.thetaTwo ((z₁ - star z₂) / 2)).re))
      = (1 / (4 * (π : ℂ))) * (Γ₂ : ℂ) *
          (((logDeriv tauHalf.thetaOne ((z₁ - z₂) / 2)).im +
              Complex.I * (logDeriv tauHalf.thetaOne ((z₁ - z₂) / 2)).re) -
            ((logDeriv tauHalf.thetaTwo ((z₁ - star z₂) / 2)).im +
              Complex.I * (logDeriv tauHalf.thetaTwo ((z₁ - star z₂) / 2)).re)) -
          (1 / (π : ℂ) ^ 2) * (Γ₂ : ℂ) * (z₂.im : ℂ) +
          ((Γ₁ : ℂ) / (4 * (π : ℂ))) *
            ((Complex.I * logDeriv tauHalf.thetaOne (Complex.I * z₁.im - π / 2) -
              4 * z₁.im / π).re : ℂ) := by ring
    _ = -2 * Complex.I *
          (-(1 / (8 * π)) * Γ₂ * logDeriv tauHalf.thetaOne ((star z₁ - star z₂) / 2) +
            (1 / (8 * π)) * Γ₂ * logDeriv tauHalf.thetaTwo ((star z₁ - z₂) / 2) +
            (1 / (4 * π ^ 2)) * Γ₂ * (star z₂ - z₂) +
            (1 / (8 * π)) * Γ₁ * logDeriv tauHalf.thetaOne ((star z₁ - z₁) / 2 + π / 2) +
            (1 / (4 * π)) * Γ₁ * ((star z₁ - z₁) / π)) := by
          rw [h1, h2, h3, hself]
          ring_nf

/-- Corrected conjugate-variable equation of motion for $\dot{z}_2$ (Section 5, Eq. (5.2),
line 966, restoring the inner $1/2$ chain-rule factor on the $\theta_k'/\theta_k$ terms). -/
theorem twoVortexVelZ₂_conj_formula (Γ₁ Γ₂ : ℝ) {z₁ z₂ : ℂ}
    (hz : NonCollidingKleinComplex ![z₁, z₂]) :
    twoVortexVelZ₂ Γ₁ Γ₂ z₁ z₂ =
      -2 * Complex.I *
        ((1 / (8 * π)) * Γ₁ * logDeriv tauHalf.thetaOne ((star z₁ - star z₂) / 2) +
          (1 / (8 * π)) * Γ₁ * logDeriv tauHalf.thetaTwo ((star z₂ - z₁) / 2) +
          (1 / (4 * π ^ 2)) * Γ₁ * (star z₁ - z₁) +
          (1 / (8 * π)) * Γ₂ * logDeriv tauHalf.thetaOne ((star z₂ - z₂) / 2 + π / 2) +
          (1 / (4 * π)) * Γ₂ * ((star z₂ - z₂) / π)) := by
  have hz_swap : NonCollidingKleinComplex ![z₂, z₁] := by
    rw [nonCollidingKleinComplex_iff] at hz ⊢
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hz 1 0 (by decide)
    · exact hz 0 1 (by decide)
    · exact absurd rfl hij
  have hswap : twoVortexVelZ₂ Γ₁ Γ₂ z₁ z₂ = twoVortexVelZ₁ Γ₂ Γ₁ z₂ z₁ := by
    simp [twoVortexVelZ₂, twoVortexVelZ₁, twoVortexVelX₂, twoVortexVelX₁, twoVortexVelY₂,
      twoVortexVelY₁]
  rw [hswap, twoVortexVelZ₁_conj_formula Γ₂ Γ₁ hz_swap,
    show (star z₂ - star z₁) / 2 = -((star z₁ - star z₂) / 2) by ring, logDeriv_thetaOne_neg_c]
  ring

/-- Wirtinger Hamiltonian form $\dot{z}_k = -\frac{2i}{\Gamma_k}\frac{\partial \mathcal{H}}
{\partial \bar{z}_k}$ on `NonCollidingKleinComplex ![z₁, z₂]` for $\Gamma_k \neq 0$, where
$\frac{\partial \mathcal{H}}{\partial \bar{z}_k} = \frac{1}{2}(\partial_{x_k}\mathcal{H}
+ i\partial_{y_k}\mathcal{H})$
(correcting the missing $1/\Gamma_k$ factor in the unnumbered display at line 958). -/
theorem twoVortexVelZ₁_wirtinger {Γ₁ Γ₂ : ℝ} (hΓ₁ : Γ₁ ≠ 0) {z₁ z₂ : ℂ}
    (hz : NonCollidingKleinComplex ![z₁, z₂]) :
    let dH_dx₁ := -Γ₁ * twoVortexVelY₁ Γ₂ z₁ z₂
    let dH_dy₁ := Γ₁ * twoVortexVelX₁ Γ₁ Γ₂ z₁ z₂
    let dH_dzbar₁ : ℂ := (1 / 2 : ℂ) * ((dH_dx₁ : ℂ) + Complex.I * (dH_dy₁ : ℂ))
    HasDerivAt (fun x : ℝ ↦ kleinTwoVortexHamiltonian Γ₁ Γ₂ (x + Complex.I * z₁.im) z₂)
        dH_dx₁ z₁.re ∧
      HasDerivAt (fun y : ℝ ↦ kleinTwoVortexHamiltonian Γ₁ Γ₂ (z₁.re + Complex.I * y) z₂)
        dH_dy₁ z₁.im ∧
      twoVortexVelZ₁ Γ₁ Γ₂ z₁ z₂ = (-2 * Complex.I / (Γ₁ : ℂ)) * dH_dzbar₁ := by
  intro dH_dx₁ dH_dy₁ dH_dzbar₁
  refine ⟨?_, ?_, ?_⟩
  · have hx := hasDerivAt_kleinHamiltonian_x ![Γ₁, Γ₂] hz 0
    have hfun : (fun x : ℝ ↦ kleinHamiltonian ![Γ₁, Γ₂]
        (Function.update ![z₁, z₂] 0 (x + Complex.I * (![z₁, z₂] 0).im))) =
        fun x : ℝ ↦ kleinTwoVortexHamiltonian Γ₁ Γ₂ (x + Complex.I * z₁.im) z₂ := by
      ext x
      rw [kleinTwoVortexHamiltonian_eq_kleinHamiltonian ![Γ₁, Γ₂] _]
      simp
    rw [hfun] at hx
    simpa [dH_dx₁, twoVortexVelY₁_eq_vortexVelY Γ₁ Γ₂] using hx
  · have hy := hasDerivAt_kleinHamiltonian_y ![Γ₁, Γ₂] hz 0
    have hfun : (fun y : ℝ ↦ kleinHamiltonian ![Γ₁, Γ₂]
        (Function.update ![z₁, z₂] 0 ((![z₁, z₂] 0).re + Complex.I * y))) =
        fun y : ℝ ↦ kleinTwoVortexHamiltonian Γ₁ Γ₂ (z₁.re + Complex.I * y) z₂ := by
      ext y
      rw [kleinTwoVortexHamiltonian_eq_kleinHamiltonian ![Γ₁, Γ₂] _]
      simp
    rw [hfun] at hy
    simpa [dH_dy₁, twoVortexVelX₁_eq_vortexVelX Γ₁ Γ₂] using hy
  · dsimp only [dH_dzbar₁, dH_dx₁, dH_dy₁, twoVortexVelZ₁]
    have hΓ₁c : (Γ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΓ₁
    push_cast
    field_simp [hΓ₁c]
    ring_nf
    rw [Complex.I_sq]
    ring

/-! ### 2. Compiling Counterexamples for Source Discrepancies (`README.md`) -/

/-- Compiling counterexample for Erratum 2 (Section 2.3, Remark at line 773):
the remark writes $R_M(y) = +\frac{1}{2\pi}(\log|\theta_1(iy - \frac{\pi}{2}, e^{-\pi/2})| -
\frac{2y^2}{\pi})$ with the opposite overall sign from `kleinRobin y`. Since
`kleinRobinTerm (π / 4) ≠ kleinRobinTerm 0`, `kleinRobinRemark` and `kleinRobin` do not agree
even up to any additive constant $c \in \mathbb{R}$. -/
theorem erratum_kleinRobin_remark_sign_counterexample (c : ℝ) :
    ∃ y : ℝ, kleinRobinRemark y ≠ kleinRobin y + c := by
  by_contra hall
  push Not at hall
  have h0 := hall 0
  have h1 := hall (π / 4)
  rw [kleinRobinRemark_def, kleinRobin_def] at h0 h1
  have hdiff : (2 * (1 / (2 * π))) * (kleinRobinTerm (π / 4) - kleinRobinTerm 0) = 0 := by
    linarith
  have heq : kleinRobinTerm (π / 4) - kleinRobinTerm 0 = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left (by positivity)
  exact kleinRobinTerm_pi_div_four_ne_zero (sub_eq_zero.mp heq)

private lemma nonCollidingKleinComplex_half_pi_zero :
    NonCollidingKleinComplex ![(π / 2 : ℂ), 0] := by
  rw [nonCollidingKleinComplex_iff]
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · refine ⟨?_, ?_⟩
    · rw [ne_eq, coordToTorus_eq_iff]
      rintro ⟨p, q, hpq⟩
      have hre : π / 2 - 0 = 2 * π * p := by simpa using congrArg Complex.re hpq
      have hp : (1 : ℝ) = 4 * p := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
      have hp4 : (1 : ℤ) = 4 * p := by exact_mod_cast hp
      omega
    · rw [ne_eq, muTorus_coordToTorus, coordToTorus_eq_iff]
      rintro ⟨p, q, hpq⟩
      have hre : π / 2 - (0 + π) = 2 * π * p := by simpa using congrArg Complex.re hpq
      have hp : (-1 : ℝ) = 4 * p := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
      have hp4 : (-1 : ℤ) = 4 * p := by exact_mod_cast hp
      omega
  · refine ⟨?_, ?_⟩
    · rw [ne_eq, coordToTorus_eq_iff]
      rintro ⟨p, q, hpq⟩
      have hre : 0 - π / 2 = 2 * π * p := by simpa using congrArg Complex.re hpq
      have hp : (-1 : ℝ) = 4 * p := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
      have hp4 : (-1 : ℤ) = 4 * p := by exact_mod_cast hp
      omega
    · rw [ne_eq, muTorus_coordToTorus, coordToTorus_eq_iff]
      rintro ⟨p, q, hpq⟩
      have hre : 0 - (π / 2 + π) = 2 * π * p := by simpa using congrArg Complex.re hpq
      have hp : (-3 : ℝ) = 4 * p := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
      have hp4 : (-3 : ℤ) = 4 * p := by exact_mod_cast hp
      omega
  · exact absurd rfl hij

private lemma twoVortexVelZ₁_witness_ne_zero :
    twoVortexVelZ₁ 2 1 (π / 2 : ℂ) 0 ≠ 0 := by
  intro hv0
  have hy0 : twoVortexVelY₁ 1 (π / 2 : ℂ) 0 = 0 := by
    have him := congrArg Complex.im hv0
    simpa [twoVortexVelZ₁] using him
  rw [twoVortexVelY₁] at hy0
  have harg1 : ((π / 2 : ℂ) - 0) / 2 = ((π / 4 : ℝ) : ℂ) + Complex.I * (0 : ℝ) := by
    push_cast; ring
  have harg2 : ((π / 2 : ℂ) - star 0) / 2 = ((π / 4 : ℝ) : ℂ) := by
    simp only [star_zero, sub_zero]
    push_cast; ring
  have hshift2 : logDeriv tauHalf.thetaTwo ((π / 4 : ℝ) : ℂ) =
      -logDeriv tauHalf.thetaOne (((π / 4 : ℝ) : ℂ) + Complex.I * (0 : ℝ)) := by
    have hfun : (tauHalf.thetaOne ∘ fun u : ℂ ↦ u + (π : ℂ) / 2) = tauHalf.thetaTwo :=
      funext fun u ↦ (UpperHalfPlane.thetaTwo_def tauHalf u).symm
    have hcomp :=
      (UpperHalfPlane.differentiable_thetaOne tauHalf (((π / 4 : ℝ) : ℂ) + π / 2)).hasDerivAt.scomp
        ((π / 4 : ℝ) : ℂ) ((hasDerivAt_id' _).add_const ((π : ℂ) / 2))
    rw [hfun, one_smul] at hcomp
    have hderiv : deriv tauHalf.thetaOne (((π / 4 : ℝ) : ℂ) + π / 2) =
        deriv tauHalf.thetaTwo ((π / 4 : ℝ) : ℂ) :=
      hcomp.unique (UpperHalfPlane.differentiable_thetaTwo tauHalf ((π / 4 : ℝ) : ℂ)).hasDerivAt
    have hlog2 : logDeriv tauHalf.thetaTwo ((π / 4 : ℝ) : ℂ) =
        logDeriv tauHalf.thetaOne (((π / 4 : ℝ) : ℂ) + π / 2) := by
      rw [logDeriv_apply, logDeriv_apply, hderiv, UpperHalfPlane.thetaTwo_def]
    have harg3 : ((π / 4 : ℝ) : ℂ) + (π : ℂ) / 2 =
        -(((π / 4 : ℝ) : ℂ) + Complex.I * (0 : ℝ)) + (π : ℂ) := by
      push_cast; ring
    have hper : logDeriv tauHalf.thetaOne (-(((π / 4 : ℝ) : ℂ) + Complex.I * (0 : ℝ)) + π) =
        logDeriv tauHalf.thetaOne (-(((π / 4 : ℝ) : ℂ) + Complex.I * (0 : ℝ))) := by
      have hfunp : (tauHalf.thetaOne ∘ fun u : ℂ ↦ u + (π : ℂ)) =
          fun u : ℂ ↦ -tauHalf.thetaOne u :=
        funext fun u ↦ UpperHalfPlane.thetaOne_add_pi tauHalf u
      have hcp :=
        (UpperHalfPlane.differentiable_thetaOne tauHalf
          (-(((π / 4 : ℝ) : ℂ) + Complex.I * (0 : ℝ)) + π)).hasDerivAt.scomp
          (-(((π / 4 : ℝ) : ℂ) + Complex.I * (0 : ℝ))) ((hasDerivAt_id' _).add_const (π : ℂ))
      rw [hfunp, one_smul] at hcp
      have hdp : deriv tauHalf.thetaOne (-(((π / 4 : ℝ) : ℂ) + Complex.I * (0 : ℝ)) + π) =
          -deriv tauHalf.thetaOne (-(((π / 4 : ℝ) : ℂ) + Complex.I * (0 : ℝ))) :=
        hcp.unique (UpperHalfPlane.differentiable_thetaOne tauHalf _).hasDerivAt.neg
      rw [logDeriv_apply, logDeriv_apply, hdp, UpperHalfPlane.thetaOne_add_pi, neg_div_neg_eq]
    rw [hlog2, harg3, hper, logDeriv_thetaOne_neg_c]
  have hpos := UpperHalfPlane.re_logDeriv_thetaOne_pos (t := 1 / 2) (u := π / 4) (v := 0)
    (by norm_num) (by positivity) (by linarith [Real.pi_pos])
  rw [show UpperHalfPlane.imagAxis (1 / 2) (by norm_num) = tauHalf from rfl] at hpos
  rw [harg1, harg2, hshift2, Complex.neg_re] at hy0
  have hpi : (0 : ℝ) < 1 / (4 * π) := by positivity
  nlinarith

/-- Compiling counterexample for Erratum 4 (Section 5, unnumbered display at line 958):
the display $\dot{z}_k = -2i \frac{\partial\mathcal{H}}{\partial\bar{z}_k}$ omits the factor
$1/\Gamma_k$. On a genuine non-colliding configuration with $\Gamma_1 = 2, \Gamma_2 = 1$,
$\dot{z}_1 \neq -2i \frac{\partial\mathcal{H}}{\partial\bar{z}_1}$. -/
theorem erratum_wirtinger_factor_counterexample :
    ∃ (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ),
      NonCollidingKleinComplex ![z₁, z₂] ∧
      let dH_dzbar₁ : ℂ :=
        (1 / 2 : ℂ) * ((-Γ₁ * twoVortexVelY₁ Γ₂ z₁ z₂ : ℂ) +
          Complex.I * (Γ₁ * twoVortexVelX₁ Γ₁ Γ₂ z₁ z₂ : ℂ))
      twoVortexVelZ₁ Γ₁ Γ₂ z₁ z₂ ≠ (-2 * Complex.I) * dH_dzbar₁ := by
  refine ⟨2, 1, (π / 2 : ℂ), 0, nonCollidingKleinComplex_half_pi_zero, ?_⟩
  intro dH_dzbar₁ hbad
  have hw := (twoVortexVelZ₁_wirtinger (Γ₂ := 1) (by norm_num : (2 : ℝ) ≠ 0)
    nonCollidingKleinComplex_half_pi_zero).2.2
  have h1 : (2 : ℂ) * twoVortexVelZ₁ 2 1 (π / 2 : ℂ) 0 =
      twoVortexVelZ₁ 2 1 (π / 2 : ℂ) 0 := by
    calc
      (2 : ℂ) * twoVortexVelZ₁ 2 1 (π / 2 : ℂ) 0
          = (2 : ℂ) * ((-2 * Complex.I / ((2 : ℝ) : ℂ)) * dH_dzbar₁) := by
              rw [hw]; dsimp only [dH_dzbar₁]; push_cast; ring
      _ = (-2 * Complex.I) * dH_dzbar₁ := by push_cast; ring
      _ = twoVortexVelZ₁ 2 1 (π / 2 : ℂ) 0 := hbad.symm
  exact twoVortexVelZ₁_witness_ne_zero (by linear_combination h1)

/-- Compiling counterexample for Erratum 5 (Section 5, Eq. (5.2), lines 963–969):
Eq. (5.2) omits the inner $1/2$ chain-rule factor on the $\theta_k'/\theta_k$ logarithmic
derivatives (displaying $\frac{1}{4\pi}$ instead of $\frac{1}{8\pi}$), doubling the velocity
$\dot{z}_1$ when $y_1 = y_2 = 0$. -/
theorem erratum_twoVortex_eom_half_factor_counterexample :
    ∃ (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ),
      NonCollidingKleinComplex ![z₁, z₂] ∧
      -2 * Complex.I *
        (-(1 / (4 * π)) * Γ₂ * logDeriv tauHalf.thetaOne ((star z₁ - star z₂) / 2) +
          (1 / (4 * π)) * Γ₂ * logDeriv tauHalf.thetaTwo ((star z₁ - z₂) / 2) +
          (1 / (4 * π ^ 2)) * Γ₂ * (star z₂ - z₂) +
          (1 / (4 * π)) * Γ₁ *
            (logDeriv tauHalf.thetaOne ((star z₁ - z₁) / 2 + π / 2) + (star z₁ - z₁) / π)) ≠
        twoVortexVelZ₁ Γ₁ Γ₂ z₁ z₂ := by
  refine ⟨2, 1, (π / 2 : ℂ), 0, nonCollidingKleinComplex_half_pi_zero, ?_⟩
  intro heq
  have hcorr := twoVortexVelZ₁_conj_formula 2 1 nonCollidingKleinComplex_half_pi_zero
  have hzero1 : (star (π / 2 : ℂ) - (π / 2 : ℂ)) / (π : ℂ) = 0 := by
    apply Complex.ext <;> simp
  have hzero2 : (star (0 : ℂ) - (0 : ℂ)) = 0 := by simp
  have h2 : (2 : ℂ) * twoVortexVelZ₁ 2 1 (π / 2 : ℂ) 0 =
      twoVortexVelZ₁ 2 1 (π / 2 : ℂ) 0 := by
    calc
      (2 : ℂ) * twoVortexVelZ₁ 2 1 (π / 2 : ℂ) 0
          = -2 * Complex.I *
              (-(1 / (4 * π)) * (1 : ℝ) *
                  logDeriv tauHalf.thetaOne ((star (π / 2 : ℂ) - star 0) / 2) +
                (1 / (4 * π)) * (1 : ℝ) *
                  logDeriv tauHalf.thetaTwo ((star (π / 2 : ℂ) - 0) / 2) +
                (1 / (4 * π ^ 2)) * (1 : ℝ) * (star 0 - 0) +
                (1 / (4 * π)) * (2 : ℝ) *
                  (logDeriv tauHalf.thetaOne ((star (π / 2 : ℂ) - (π / 2 : ℂ)) / 2 + π / 2) +
                    (star (π / 2 : ℂ) - (π / 2 : ℂ)) / π)) := by
            rw [hcorr, hzero1, hzero2]
            push_cast
            ring
      _ = twoVortexVelZ₁ 2 1 (π / 2 : ℂ) 0 := by
            push_cast at heq ⊢
            exact heq
  exact twoVortexVelZ₁_witness_ne_zero (by linear_combination h2)

/-- Compiling counterexample for Erratum 1 (Section 2.1, Def. 2.1, line 197):
the definition prints $\theta_4(z, q) = 2 \sum_{n=0}^{\infty} (-1)^n q^{n^2} \cos(2nz)$, doubling
the $n = 0$ constant term so the right-hand side equals $\theta_4(z, \tau) + 1 \neq \theta_4(z,
\tau)$ for every $\tau \in \mathbb{H}$ and $z \in \mathbb{C}$. -/
theorem erratum_thetaFour_cosine_series_counterexample (τ : ℍ) (z : ℂ) :
    2 * ∑' n : ℕ, (-1 : ℂ) ^ n * cexp ((π : ℂ) * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ)) *
      Complex.cos (2 * (n : ℂ) * z) ≠ τ.thetaFour z := by
  let f : ℕ → ℂ := fun n ↦
    (-1 : ℂ) ^ n * cexp ((π : ℂ) * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ)) *
      Complex.cos (2 * (n : ℂ) * z)
  have hs := UpperHalfPlane.hasSum_thetaFour_int τ z
  have hpos : Summable fun n : ℕ ↦
      (-1 : ℂ) ^ (n : ℤ) *
        cexp ((π : ℂ) * Complex.I * ((n : ℤ) : ℂ) ^ 2 * (τ : ℂ) +
          2 * ((n : ℤ) : ℂ) * Complex.I * z) :=
    hs.summable.comp_injective Int.ofNat_injective
  have hneg : Summable fun n : ℕ ↦
      (-1 : ℂ) ^ (-(n : ℤ)) *
        cexp ((π : ℂ) * Complex.I * ((-(n : ℤ) : ℤ) : ℂ) ^ 2 * (τ : ℂ) +
          2 * ((-(n : ℤ) : ℤ) : ℂ) * Complex.I * z) :=
    hs.summable.comp_injective (fun a b h ↦ by omega)
  have hf_sum : Summable f := by
    have h2 : Summable fun n : ℕ ↦ (2 : ℂ) * f n := by
      refine (hpos.add hneg).congr fun n ↦ ?_
      have hneg1 : (-1 : ℂ) ^ (-(n : ℤ)) = (-1 : ℂ) ^ n := by
        rw [zpow_neg, zpow_natCast]
        rcases neg_one_pow_eq_or ℂ n with h | h <;> rw [h] <;> norm_num
      have hcos : Complex.cos (2 * (n : ℂ) * z) =
          (cexp (2 * (n : ℂ) * Complex.I * z) + cexp (-(2 * (n : ℂ) * Complex.I * z))) / 2 := by
        rw [Complex.cos, show 2 * (n : ℂ) * z * Complex.I = 2 * (n : ℂ) * Complex.I * z by ring,
          show -(2 * (n : ℂ) * z) * Complex.I = -(2 * (n : ℂ) * Complex.I * z) by ring]
      dsimp only [f]
      rw [zpow_natCast, hneg1, Int.cast_neg, Int.cast_natCast, hcos, Complex.exp_add,
        Complex.exp_add,
        show (2 : ℂ) * -(n : ℂ) * Complex.I * z = -(2 * (n : ℂ) * Complex.I * z) by ring]
      ring
    exact (h2.mul_left (1 / 2 : ℂ)).congr fun n ↦ by ring
  have hsplit : ∑' n : ℕ, f n = 1 + ∑' n : ℕ, f (n + 1) := by
    simpa [f] using hf_sum.tsum_eq_zero_add
  have hθ : τ.thetaFour z = 1 + 2 * ∑' n : ℕ, f (n + 1) := by
    simpa [f, pow_add, pow_one, mul_assoc] using
      UpperHalfPlane.thetaFour_eq_one_add_two_mul_tsum_cos τ z
  intro hbad
  have hbad' : 2 * ∑' n : ℕ, f n = τ.thetaFour z := hbad
  rw [hsplit, hθ] at hbad'
  have h10 : (1 : ℂ) = 0 := by linear_combination hbad'
  norm_num at h10

/-! ### 3. Reduced Hamiltonian on the Cylinder (Lines 975–982) -/

/-- Reduced Hamiltonian $\mathcal{H}_{\mathrm{red}}(\Gamma_1, \Gamma_2, C, \xi, y_1)$ on the
covering cylinder obtained by setting $\xi = x_1 - x_2$ and eliminating
$y_2 = (C - \Gamma_1 y_1) / \Gamma_2$ via the local $S^1$-momentum $C = \Gamma_1 y_1 + \Gamma_2 y_2$
(Section 5, line 978). -/
def kleinTwoVortexReducedHamiltonian (Γ₁ Γ₂ C ξ y₁ : ℝ) : ℝ :=
  kleinTwoVortexHamiltonian Γ₁ Γ₂ ((ξ : ℂ) + Complex.I * y₁)
    (Complex.I * ((C - Γ₁ * y₁) / Γ₂))

/-- Definitional unfolding of `kleinTwoVortexReducedHamiltonian`. -/
theorem kleinTwoVortexReducedHamiltonian_def (Γ₁ Γ₂ C ξ y₁ : ℝ) :
    kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C ξ y₁ =
      kleinTwoVortexHamiltonian Γ₁ Γ₂ ((ξ : ℂ) + Complex.I * y₁)
        (Complex.I * ((C - Γ₁ * y₁) / Γ₂)) := rfl

/-- When $C = \Gamma_1 y_1 + \Gamma_2 y_2$ and $\Gamma_2 \neq 0$, `kleinTwoVortexReducedHamiltonian`
equals `kleinTwoVortexHamiltonian` at $(x_1 + iy_1, x_2 + iy_2)$ with $\xi = x_1 - x_2$. -/
theorem kleinTwoVortexReducedHamiltonian_eq {Γ₁ Γ₂ : ℝ} (hΓ₂ : Γ₂ ≠ 0) (x₁ y₁ x₂ y₂ : ℝ) :
    let C := Γ₁ * y₁ + Γ₂ * y₂
    kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C (x₁ - x₂) y₁ =
      kleinTwoVortexHamiltonian Γ₁ Γ₂ ((x₁ : ℂ) + Complex.I * y₁) ((x₂ : ℂ) + Complex.I * y₂) := by
  intro C
  have hy₂ : (C - Γ₁ * y₁) / Γ₂ = y₂ := by
    dsimp only [C]; field_simp [hΓ₂]; ring
  have hy₂c : ((C : ℂ) - (Γ₁ : ℂ) * (y₁ : ℂ)) / (Γ₂ : ℂ) = (y₂ : ℂ) := by
    exact_mod_cast hy₂
  rw [kleinTwoVortexReducedHamiltonian_def, hy₂c, kleinTwoVortexHamiltonian_eq_of_xSub]

/-- The reduced Hamiltonian retains $2\pi$-periodicity in $\xi = x_1 - x_2$ (Section 5, line 981).
-/
theorem kleinTwoVortexReducedHamiltonian_periodic_xi (Γ₁ Γ₂ C ξ y₁ : ℝ) :
    kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C (ξ + 2 * π) y₁ =
      kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C ξ y₁ := by
  rw [kleinTwoVortexReducedHamiltonian_def, kleinTwoVortexReducedHamiltonian_def]
  have hy₂ : ((C : ℂ) - (Γ₁ : ℂ) * (y₁ : ℂ)) / (Γ₂ : ℂ) =
      (((C - Γ₁ * y₁) / Γ₂ : ℝ) : ℂ) := by
    push_cast; ring
  rw [hy₂, kleinTwoVortexHamiltonian_periodic_xSub]

/-- Periodicity in $y_1$ by $\pi$ is lost in the reduced Hamiltonian when
$\Gamma_1 / \Gamma_2 \notin \mathbb{Z}$ (Section 5, line 981): for $\Gamma_1 = 1, \Gamma_2 = 2,
C = 0, \xi = 0$, $y_1 = 2\pi/3$ is a collision ($y_2 = -\pi/3$), whereas $y_1 + \pi = 5\pi/3$
($y_2 = -5\pi/6$) is non-colliding. -/
theorem kleinTwoVortexReducedHamiltonian_not_periodic_y₁ :
    let Γ₁ : ℝ := 1
    let Γ₂ : ℝ := 2
    let C : ℝ := 0
    let ξ : ℝ := 0
    let y₁ : ℝ := 2 * π / 3
    ¬ NonCollidingKleinComplex
        ![((ξ : ℂ) + Complex.I * y₁), Complex.I * ((C - Γ₁ * y₁) / Γ₂)] ∧
      NonCollidingKleinComplex
        ![((ξ : ℂ) + Complex.I * (y₁ + π)), Complex.I * ((C - Γ₁ * (y₁ + π)) / Γ₂)] := by
  intro Γ₁ Γ₂ C ξ y₁
  refine ⟨?_, ?_⟩
  · rw [nonCollidingKleinComplex_iff]
    intro hnc
    have h01 := (hnc 0 1 (by decide)).1
    absurd h01
    rw [coordToTorus_eq_iff]
    refine ⟨0, 1, ?_⟩
    apply Complex.ext
    · simp [Γ₁, Γ₂, C, ξ, y₁]
    · simp [Γ₁, Γ₂, C, ξ, y₁]; ring
  · rw [nonCollidingKleinComplex_iff]
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · refine ⟨?_, ?_⟩
      · rw [ne_eq, coordToTorus_eq_iff]
        rintro ⟨p, q, hpq⟩
        have him : (y₁ + π) - (C - Γ₁ * (y₁ + π)) / Γ₂ = π * q := by
          simpa [Γ₁, Γ₂, C, ξ, y₁] using congrArg Complex.im hpq
        dsimp only [Γ₁, Γ₂, C, ξ, y₁] at him
        have hq : (5 / 2 : ℝ) = q := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
        have hq2 : (5 : ℤ) = 2 * q := by exact_mod_cast (by linarith : (5 : ℝ) = (2 : ℝ) * q)
        omega
      · rw [ne_eq, muTorus_coordToTorus, coordToTorus_eq_iff]
        rintro ⟨p, q, hpq⟩
        have hre : ξ - (ξ + π) = 2 * π * p := by
          simpa [Γ₁, Γ₂, C, ξ, y₁] using congrArg Complex.re hpq
        have hp : (-1 : ℝ) = 2 * p := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
        have hp2 : (-1 : ℤ) = 2 * p := by exact_mod_cast hp
        omega
    · refine ⟨?_, ?_⟩
      · rw [ne_eq, coordToTorus_eq_iff]
        rintro ⟨p, q, hpq⟩
        have him : (C - Γ₁ * (y₁ + π)) / Γ₂ - (y₁ + π) = π * q := by
          simpa [Γ₁, Γ₂, C, ξ, y₁] using congrArg Complex.im hpq
        dsimp only [Γ₁, Γ₂, C, ξ, y₁] at him
        have hq : (-5 / 2 : ℝ) = q := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
        have hq2 : (-5 : ℤ) = 2 * q := by exact_mod_cast (by linarith : (-5 : ℝ) = (2 : ℝ) * q)
        omega
      · rw [ne_eq, muTorus_coordToTorus, coordToTorus_eq_iff]
        rintro ⟨p, q, hpq⟩
        have hre : ξ - (ξ + π) = 2 * π * p := by
          simpa [Γ₁, Γ₂, C, ξ, y₁] using congrArg Complex.re hpq
        have hp : (-1 : ℝ) = 2 * p := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
        have hp2 : (-1 : ℤ) = 2 * p := by exact_mod_cast hp
        omega
    · exact absurd rfl hij

/-- Partial derivative of the reduced Hamiltonian with respect to $\xi = x_1 - x_2$ along
$y_2 = (C - \Gamma_1 y_1)/\Gamma_2$ ($\Gamma_2 \neq 0$):
$$\frac{\partial \mathcal{H}_{\mathrm{red}}}{\partial \xi} = -\Gamma_1 \dot{y}_1.$$ -/
theorem hasDerivAt_kleinTwoVortexReducedHamiltonian_xi (Γ₁ : ℝ) {Γ₂ : ℝ} (hΓ₂ : Γ₂ ≠ 0)
    (C ξ y₁ : ℝ)
    (hz : NonCollidingKleinComplex
      ![((ξ : ℂ) + Complex.I * y₁), Complex.I * ((C - Γ₁ * y₁) / Γ₂)]) :
    let z₁ : ℂ := (ξ : ℂ) + Complex.I * y₁
    let z₂ : ℂ := Complex.I * ((C - Γ₁ * y₁) / Γ₂)
    HasDerivAt (fun s : ℝ ↦ kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C s y₁)
      (-Γ₁ * twoVortexVelY₁ Γ₂ z₁ z₂) ξ := by
  intro z₁ z₂
  have hx := hasDerivAt_kleinHamiltonian_x ![Γ₁, Γ₂] hz 0
  have hre : (![z₁, z₂] 0).re = ξ := by simp [z₁]
  have hC : Γ₁ * y₁ + Γ₂ * ((C - Γ₁ * y₁) / Γ₂) = C := by
    field_simp [hΓ₂]; ring
  have hfun : (fun s : ℝ ↦ kleinHamiltonian ![Γ₁, Γ₂]
      (Function.update ![z₁, z₂] 0 ((s : ℂ) + Complex.I * (![z₁, z₂] 0).im))) =
      fun s : ℝ ↦ kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C s y₁ := by
    ext s
    rw [kleinTwoVortexHamiltonian_eq_kleinHamiltonian ![Γ₁, Γ₂] _]
    have hred := kleinTwoVortexReducedHamiltonian_eq (Γ₁ := Γ₁) hΓ₂ s y₁ 0 ((C - Γ₁ * y₁) / Γ₂)
    rw [hC, sub_zero] at hred
    simpa [z₁, z₂] using hred.symm
  rw [hfun, hre] at hx
  simpa [twoVortexVelY₁_eq_vortexVelY Γ₁ Γ₂] using hx

/-- Partial derivative of the reduced Hamiltonian with respect to $y_1$ along
$y_2 = (C - \Gamma_1 y_1)/\Gamma_2$:
$$\frac{\partial \mathcal{H}_{\mathrm{red}}}{\partial y_1} = \Gamma_1(\dot{x}_1 - \dot{x}_2).$$ -/
theorem hasDerivAt_kleinTwoVortexReducedHamiltonian_y₁ (Γ₁ : ℝ) {Γ₂ : ℝ} (hΓ₂ : Γ₂ ≠ 0)
    (C ξ y₁ : ℝ)
    (hz : NonCollidingKleinComplex
      ![((ξ : ℂ) + Complex.I * y₁), Complex.I * ((C - Γ₁ * y₁) / Γ₂)]) :
    let z₁ : ℂ := (ξ : ℂ) + Complex.I * y₁
    let z₂ : ℂ := Complex.I * ((C - Γ₁ * y₁) / Γ₂)
    HasDerivAt (fun s : ℝ ↦ kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C ξ s)
      (Γ₁ * (twoVortexVelX₁ Γ₁ Γ₂ z₁ z₂ - twoVortexVelX₂ Γ₁ Γ₂ z₁ z₂)) y₁ := by
  intro z₁ z₂
  have hnc := hz
  rw [nonCollidingKleinComplex_iff_theta] at hnc
  have hne1 : tauHalf.thetaOne ((z₁ - z₂) / 2) ≠ 0 := (hnc 0 1 (by decide)).1
  have hne2 : tauHalf.thetaTwo ((z₁ - star z₂) / 2) ≠ 0 := (hnc 0 1 (by decide)).2
  let y₂_fn : ℝ → ℝ := fun s ↦ (C - Γ₁ * s) / Γ₂
  have hy₂_deriv : HasDerivAt y₂_fn (-Γ₁ / Γ₂) y₁ := by
    have hd := (((hasDerivAt_id' y₁).const_mul Γ₁).const_sub C).div_const Γ₂
    refine hd.congr_deriv ?_
    ring
  have hγ1 : HasDerivAt (fun s : ℝ ↦ (((ξ : ℂ) + Complex.I * (s : ℂ)) -
      Complex.I * (y₂_fn s : ℂ)) / 2)
      (Complex.I * ((1 + Γ₁ / Γ₂ : ℝ) : ℂ) / 2) y₁ := by
    have hd := (((hasDerivAt_id' y₁).ofReal_comp.const_mul Complex.I |>.const_add (ξ : ℂ)).sub
      (hy₂_deriv.ofReal_comp.const_mul Complex.I)).div_const (2 : ℂ)
    refine hd.congr_deriv ?_
    push_cast; ring
  have hγ2 : HasDerivAt (fun s : ℝ ↦ (((ξ : ℂ) + Complex.I * (s : ℂ)) -
      star (Complex.I * (y₂_fn s : ℂ))) / 2)
      (Complex.I * ((1 - Γ₁ / Γ₂ : ℝ) : ℂ) / 2) y₁ := by
    have hfun : (fun s : ℝ ↦ (((ξ : ℂ) + Complex.I * (s : ℂ)) -
        star (Complex.I * (y₂_fn s : ℂ))) / 2) =
        fun s : ℝ ↦ (((ξ : ℂ) + Complex.I * (s : ℂ)) + Complex.I * (y₂_fn s : ℂ)) / 2 := by
      ext s
      simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [hfun]
    have hd := (((hasDerivAt_id' y₁).ofReal_comp.const_mul Complex.I |>.const_add (ξ : ℂ)).add
      (hy₂_deriv.ofReal_comp.const_mul Complex.I)).div_const (2 : ℂ)
    refine hd.congr_deriv ?_
    push_cast; ring
  have hd1 := (hasDerivAt_log_norm_comp (f := tauHalf.thetaOne)
    (γ := fun s : ℝ ↦ (((ξ : ℂ) + Complex.I * (s : ℂ)) - Complex.I * (y₂_fn s : ℂ)) / 2)
    (UpperHalfPlane.differentiable_thetaOne tauHalf _)
    (by simpa [z₁, z₂, y₂_fn] using hne1) hγ1).const_mul
    (-(1 / (2 * π)) * (Γ₁ * Γ₂))
  have hd2 := (hasDerivAt_log_norm_comp (f := tauHalf.thetaTwo)
    (γ := fun s : ℝ ↦ (((ξ : ℂ) + Complex.I * (s : ℂ)) -
      star (Complex.I * (y₂_fn s : ℂ))) / 2)
    (UpperHalfPlane.differentiable_thetaTwo tauHalf _)
    (by simpa [z₁, z₂, y₂_fn] using hne2) hγ2).const_mul
    ((1 / (2 * π)) * (Γ₁ * Γ₂))
  have hd3 : HasDerivAt (fun s : ℝ ↦ (1 / π ^ 2) * (Γ₁ * Γ₂) * (s * y₂_fn s))
      ((1 / π ^ 2) * (Γ₁ * Γ₂) * (1 * y₂_fn y₁ + y₁ * (-Γ₁ / Γ₂))) y₁ :=
    ((hasDerivAt_id' y₁).mul hy₂_deriv).const_mul _
  have hd4 : HasDerivAt (fun s : ℝ ↦ (1 / (4 * π)) * Γ₁ ^ 2 * kleinRobinTerm s)
      ((1 / (4 * π)) * Γ₁ ^ 2 *
        (Complex.I * logDeriv tauHalf.thetaOne (Complex.I * y₁ - π / 2) - 4 * y₁ / π).re) y₁ :=
    (hasDerivAt_kleinRobinTerm y₁).const_mul _
  have hd5 : HasDerivAt (fun s : ℝ ↦ (1 / (4 * π)) * Γ₂ ^ 2 * kleinRobinTerm (y₂_fn s))
      ((1 / (4 * π)) * Γ₂ ^ 2 *
        ((Complex.I * logDeriv tauHalf.thetaOne (Complex.I * y₂_fn y₁ - π / 2) -
          4 * y₂_fn y₁ / π).re * (-Γ₁ / Γ₂))) y₁ :=
    ((hasDerivAt_kleinRobinTerm (y₂_fn y₁)).comp y₁ hy₂_deriv).const_mul _
  have hfn : (fun s : ℝ ↦ kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C ξ s) =
      fun s : ℝ ↦
        -(1 / (2 * π)) * (Γ₁ * Γ₂) *
            Real.log ‖tauHalf.thetaOne
              ((((ξ : ℂ) + Complex.I * (s : ℂ)) - Complex.I * (y₂_fn s : ℂ)) / 2)‖ +
          (1 / (2 * π)) * (Γ₁ * Γ₂) *
            Real.log ‖tauHalf.thetaTwo
              ((((ξ : ℂ) + Complex.I * (s : ℂ)) - star (Complex.I * (y₂_fn s : ℂ))) / 2)‖ -
          (1 / π ^ 2) * (Γ₁ * Γ₂) * (s * y₂_fn s) +
          (1 / (4 * π)) * Γ₁ ^ 2 * kleinRobinTerm s +
          (1 / (4 * π)) * Γ₂ ^ 2 * kleinRobinTerm (y₂_fn s) := by
    ext s
    simp [kleinTwoVortexReducedHamiltonian, kleinTwoVortexHamiltonian, kleinRobinTerm_def, y₂_fn]
  rw [hfn]
  refine (((hd1.add hd2).sub hd3).add hd4 |>.add hd5).congr_deriv ?_
  have harg_swap1 : (z₂ - z₁) / 2 = -((z₁ - z₂) / 2) := by ring
  have harg_swap2 : (z₂ - star z₁) / 2 = -star ((z₁ - star z₂) / 2) := by
    simp only [z₁, z₂, Complex.star_def, map_div₀, map_sub, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_I, map_ofNat]
    apply Complex.ext <;> simp <;> ring
  have hre_im1 : (logDeriv tauHalf.thetaOne ((z₁ - z₂) / 2) *
      (Complex.I * ((1 + Γ₁ / Γ₂ : ℝ) : ℂ) / 2)).re =
      -((1 + Γ₁ / Γ₂) / 2) * (logDeriv tauHalf.thetaOne ((z₁ - z₂) / 2)).im := by
    simp [Complex.mul_re]; ring
  have hre_im2 : (logDeriv tauHalf.thetaTwo ((z₁ - star z₂) / 2) *
      (Complex.I * ((1 - Γ₁ / Γ₂ : ℝ) : ℂ) / 2)).re =
      -((1 - Γ₁ / Γ₂) / 2) * (logDeriv tauHalf.thetaTwo ((z₁ - star z₂) / 2)).im := by
    simp [Complex.mul_re]; ring
  have him_swap1 : (logDeriv tauHalf.thetaOne ((z₂ - z₁) / 2)).im =
      -(logDeriv tauHalf.thetaOne ((z₁ - z₂) / 2)).im := by
    rw [harg_swap1, logDeriv_thetaOne_neg_c, Complex.neg_im]
  have him_swap2 : (logDeriv tauHalf.thetaTwo ((z₂ - star z₁) / 2)).im =
      (logDeriv tauHalf.thetaTwo ((z₁ - star z₂) / 2)).im := by
    have hodd2 : logDeriv tauHalf.thetaTwo (-star ((z₁ - star z₂) / 2)) =
        -logDeriv tauHalf.thetaTwo (star ((z₁ - star z₂) / 2)) := by
      have hcomp :=
        (UpperHalfPlane.differentiable_thetaTwo tauHalf
          (-star ((z₁ - star z₂) / 2))).hasDerivAt.comp
            (star ((z₁ - star z₂) / 2)) (hasDerivAt_neg _)
      have hfun : (tauHalf.thetaTwo ∘ Neg.neg) = tauHalf.thetaTwo :=
        funext fun u ↦ UpperHalfPlane.thetaTwo_neg tauHalf u
      rw [hfun] at hcomp
      have hderiv : deriv tauHalf.thetaTwo (-star ((z₁ - star z₂) / 2)) =
          -deriv tauHalf.thetaTwo (star ((z₁ - star z₂) / 2)) := by
        have hu := hcomp.unique
          (UpperHalfPlane.differentiable_thetaTwo tauHalf
            (star ((z₁ - star z₂) / 2))).hasDerivAt
        linear_combination -hu
      rw [logDeriv_apply, logDeriv_apply, hderiv, UpperHalfPlane.thetaTwo_neg, neg_div]
    have hc2 := logDeriv_thetaTwo_conj tauHalf ((z₁ - star z₂) / 2)
    rw [conjTau_of_re_eq_zero re_tauHalf] at hc2
    rw [harg_swap2, hodd2, hc2]
    simp
  have hz12_eq1 : (((ξ : ℂ) + Complex.I * (y₁ : ℂ)) - Complex.I * (y₂_fn y₁ : ℂ)) / 2 =
      (z₁ - z₂) / 2 := by
    dsimp only [z₁, z₂, y₂_fn]; push_cast; ring
  have hz12_eq2 : (((ξ : ℂ) + Complex.I * (y₁ : ℂ)) - star (Complex.I * (y₂_fn y₁ : ℂ))) / 2 =
      (z₁ - star z₂) / 2 := by
    dsimp only [z₁, z₂, y₂_fn]; push_cast; ring
  rw [hz12_eq1, hz12_eq2, hre_im1, hre_im2]
  dsimp only [twoVortexVelX₁, twoVortexVelX₂, oneVortexVelX_def]
  rw [him_swap1, him_swap2]
  have hz1_im : z₁.im = y₁ := by simp [z₁]
  have hz2_im : z₂.im = y₂_fn y₁ := by simp [z₂, y₂_fn]
  rw [hz1_im, hz2_im]
  field_simp [hΓ₂]
  ring

/-- Characterization of critical points of the reduced Hamiltonian as relative equilibria
($\dot{y}_1 = \dot{y}_2 = 0$ and $\dot{x}_1 = \dot{x}_2$, Section 5, line 987). -/
theorem reducedHamiltonian_critical_iff {Γ₁ Γ₂ : ℝ} (hΓ₁ : Γ₁ ≠ 0) (hΓ₂ : Γ₂ ≠ 0)
    (C ξ y₁ : ℝ) :
    let z₁ : ℂ := (ξ : ℂ) + Complex.I * y₁
    let z₂ : ℂ := Complex.I * ((C - Γ₁ * y₁) / Γ₂)
    (-Γ₁ * twoVortexVelY₁ Γ₂ z₁ z₂ = 0 ∧
        Γ₁ * (twoVortexVelX₁ Γ₁ Γ₂ z₁ z₂ - twoVortexVelX₂ Γ₁ Γ₂ z₁ z₂) = 0) ↔
      (twoVortexVelY₁ Γ₂ z₁ z₂ = 0 ∧ twoVortexVelY₂ Γ₁ z₁ z₂ = 0 ∧
        twoVortexVelX₁ Γ₁ Γ₂ z₁ z₂ = twoVortexVelX₂ Γ₁ Γ₂ z₁ z₂) := by
  intro z₁ z₂
  have hsum : Γ₁ * twoVortexVelY₁ Γ₂ z₁ z₂ + Γ₂ * twoVortexVelY₂ Γ₁ z₁ z₂ = 0 := by
    have hs := sum_mul_vortexVelY_eq_zero ![Γ₁, Γ₂] ![z₁, z₂]
    rw [Fin.sum_univ_two] at hs
    simpa [twoVortexVelY₁_eq_vortexVelY Γ₁ Γ₂, twoVortexVelY₂_eq_vortexVelY Γ₁ Γ₂] using hs
  constructor
  · rintro ⟨hξ, hy⟩
    have hy1_0 : twoVortexVelY₁ Γ₂ z₁ z₂ = 0 := by
      have h' : Γ₁ * twoVortexVelY₁ Γ₂ z₁ z₂ = 0 := by linarith
      exact (mul_eq_zero.mp h').resolve_left hΓ₁
    have hy2_0 : twoVortexVelY₂ Γ₁ z₁ z₂ = 0 := by
      have h' : Γ₂ * twoVortexVelY₂ Γ₁ z₁ z₂ = 0 := by linarith
      exact (mul_eq_zero.mp h').resolve_left hΓ₂
    have hx_eq : twoVortexVelX₁ Γ₁ Γ₂ z₁ z₂ = twoVortexVelX₂ Γ₁ Γ₂ z₁ z₂ := by
      have hdiff := (mul_eq_zero.mp hy).resolve_left hΓ₁
      linarith
    exact ⟨hy1_0, hy2_0, hx_eq⟩
  · rintro ⟨hy1_0, _, hx_eq⟩
    exact ⟨by simp [hy1_0], by simp [hx_eq]⟩

end Papers.arxiv_2202_06175

end
