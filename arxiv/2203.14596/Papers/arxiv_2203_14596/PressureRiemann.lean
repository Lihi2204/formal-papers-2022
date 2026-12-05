module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Bourgeois, Pascal Tremblin, Samuel
   Kokh, Thomas Padioleau, "Recasting an operator splitting solver into a standard finite volume
   flux-based algorithm. The case of a Lagrange-Projection-type method for gas dynamics",
   arXiv:2203.14596v2, https://arxiv.org/abs/2203.14596v2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14596.EOS

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate Riemann Solver and Stability for the Pressure Subsystem

Formalization of the well-balanced approximate Riemann solver for the pressure subsystem,
the low-Mach $\theta$-modification, internal-energy positivity and entropy inequalities,
and errata counterexamples from Bourgeois–Tremblin–Kokh–Padioleau, *Recasting an operator
splitting solver into a standard finite volume flux-based algorithm. The case of a
Lagrange-Projection-type method for gas dynamics* (`arXiv:2203.14596`). The low-Mach
finite-volume truncation expansion of the pressure subsystem is formalized in
`Papers.«arxiv-2203.14596».LowMachTruncation`.

## Main declarations

* `Papers.«arxiv-2203.14596».rpPiJump`, `Papers.«arxiv-2203.14596».rpUStar`,
  `Papers.«arxiv-2203.14596».rpPiStar`, `Papers.«arxiv-2203.14596».rpPiStarTheta`,
  `Papers.«arxiv-2203.14596».rpPiLStar`, `Papers.«arxiv-2203.14596».rpPiRStar`,
  `Papers.«arxiv-2203.14596».rpELStar`, `Papers.«arxiv-2203.14596».rpERStar`,
  `Papers.«arxiv-2203.14596».rpTauLStar`, `Papers.«arxiv-2203.14596».rpTauRStar`,
  `Papers.«arxiv-2203.14596».rpULStarTheta`, `Papers.«arxiv-2203.14596».rpURStarTheta`,
  `Papers.«arxiv-2203.14596».rpELStarTheta`, `Papers.«arxiv-2203.14596».rpERStarTheta`:
  intermediate states of the original and $\theta$-modified approximate Riemann solvers.
* `Papers.«arxiv-2203.14596».rp_rankineHugoniot_left`,
  `Papers.«arxiv-2203.14596».rp_rankineHugoniot_right`,
  `Papers.«arxiv-2203.14596».rp_integralConsistency`,
  `Papers.«arxiv-2203.14596».rp_integralConsistency_theta`,
  `Papers.«arxiv-2203.14596».rp_numericalFlux`,
  `Papers.«arxiv-2203.14596».rp_numericalFlux_theta`,
  `Papers.«arxiv-2203.14596».rp_hydrostatic_invariance`: Rankine–Hugoniot jump relations,
  integral consistency, flux recovery, and exact preservation of discrete hydrostatic equilibria.
* `Papers.«arxiv-2203.14596».rp_riemannInvariant_e_left`,
  `Papers.«arxiv-2203.14596».rp_riemannInvariant_e_right`,
  `Papers.«arxiv-2203.14596».rp_riemannInvariant_tau_left`,
  `Papers.«arxiv-2203.14596».rp_riemannInvariant_tau_right`,
  `Papers.«arxiv-2203.14596».not_rp_riemannInvariant_tau_linear_a`: acoustic Riemann
  invariants (with $1/a^2$ in the $\mathcal{T}_k^*$ invariant) and refutation of the linear
  $1/a$ formula.
* `Papers.«arxiv-2203.14596».rp_tauStar_pos_iff`,
  `Papers.«arxiv-2203.14596».exists_a_rp_tauStar_pos`,
  `Papers.«arxiv-2203.14596».rp_energy_ineq_left`,
  `Papers.«arxiv-2203.14596».rp_energy_ineq_right`,
  `Papers.«arxiv-2203.14596».rp_energy_diff_theta_left`,
  `Papers.«arxiv-2203.14596».rp_energy_diff_theta_right`,
  `Papers.«arxiv-2203.14596».rp_energy_ineq_theta_left`,
  `Papers.«arxiv-2203.14596».rp_energy_ineq_theta_right`: positivity of $\mathcal{T}_k^*$ and
  internal-energy lower bounds under the subcharacteristic condition.
* `Papers.«arxiv-2203.14596».rp_modified_positivity_and_entropy`,
  `Papers.«arxiv-2203.14596».not_rp_printed_entropy_ineq`: positivity and discrete entropy
  inequality for the $\theta$-modified solver, together with a counterexample to the sign-inverted
  entropy inequality printed in Appendix C.

## Source correspondence

Corresponds to `main.tex`:
* Appendix B (`section: appendix approx riemann solver acoustic`):
  integral consistency, discrete hydrostatic balance, Rankine–Hugoniot jump relations,
  `Solution riemann gravité`, `pressure system flux definition`,
  `eq: riemann invariants across acoustic waves`, positivity of $\mathcal{T}_k^*$, and `lemme 1`.
* Appendix C (`section: appendix modified approx riemann solver acoustic`):
  `intg form theta`, `eq: flux eq theta`, `Solution riemann gravité all-regime`,
  `lemme 2`, `inegalité sur Co`, and `prop: e*>0 and s*>s modified scheme`.

## Formalization notes

* In Appendix B (`\eqref{eq: riemann invariants across acoustic waves}`), the second Riemann
  invariant is printed as $\mathcal{T}_k^* + \Pi_k^* / a = \mathcal{T}_k + \Pi_k / a$, omitting
  the square on $a$. The invariant is
  $\mathcal{T}_k^* + \Pi_k^* / a^2 = \mathcal{T}_k + \Pi_k / a^2$
  (`rp_riemannInvariant_tau_left`, `rp_riemannInvariant_tau_right`), and the linear-$a$ form
  fails for an ideal gas state with $\gamma = 5/3$ (`not_rp_riemannInvariant_tau_linear_a`).
* In Appendix B (`\eqref{intg form}`), the printed left-hand side of the $\rho\Pi$ and
  $\rho\mathcal{T}$ rows writes $u_R^* - u_L^*$ instead of $u_R - u_L$ (whereas
  `\eqref{intg form theta}` in Appendix C writes $u_R - u_L$); `rp_integralConsistency` proves
  the exact identity with $u_R - u_L$.
* In Appendix C (`\eqref{eq: flux eq theta}`), the printed numerical flux equality omits the
  scaling factor $1/(2\alpha)$ on the right-hand side; `rp_numericalFlux_theta` establishes the
  exact $(1/2)$-averaged recovery.
* In Appendix C (Proposition `\ref{prop: e*>0 and s*>s modified scheme}`), the entropy inequality
  is printed with inverted signs as $-a(s_L^{*,\theta} - s_L) + a(s_R - s_R^{*,\theta}) \geq 0$.
  Whenever $a > 0$ and $s_k^{*,\theta} > s_k$, that expression is strictly negative
  (`not_rp_printed_entropy_ineq`); the valid inequality is
  $a(s_L^{*,\theta} - s_L) + a(s_R^{*,\theta} - s_R) \geq 0$
  (`rp_modified_positivity_and_entropy`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2203_14596

open Set

/-! ### 1. Approximate Riemann solver intermediate states (Appendices B and C) -/

/-- Well-balanced pressure jump $\mathcal{M} = \frac{\rho_L + \rho_R}{2}(\phi_R - \phi_L)$
across the stationary contact wave. -/
def rpPiJump (ρL ρR φL φR : ℝ) : ℝ :=
  ((ρL + ρR) / 2) * (φR - φL)

/-- Definitional unfolding of `rpPiJump`. -/
theorem rpPiJump_def (ρL ρR φL φR : ℝ) :
    rpPiJump ρL ρR φL φR = ((ρL + ρR) / 2) * (φR - φL) := rfl

/-- Intermediate acoustic velocity $u^*$ in the pressure approximate Riemann solver. -/
def rpUStar (uL piL ρL φL uR piR ρR φR a : ℝ) : ℝ :=
  (uR + uL) / 2 - (piR - piL) / (2 * a) - rpPiJump ρL ρR φL φR / (2 * a)

/-- Definitional unfolding of `rpUStar`. -/
theorem rpUStar_def (uL piL ρL φL uR piR ρR φR a : ℝ) :
    rpUStar uL piL ρL φL uR piR ρR φR a =
      (uR + uL) / 2 - (piR - piL) / (2 * a) - rpPiJump ρL ρR φL φR / (2 * a) := rfl

/-- Centered intermediate pressure $\Pi^* = \frac{\Pi_R + \Pi_L}{2} - \frac{a}{2}(u_R - u_L)$. -/
def rpPiStar (uL piL uR piR a : ℝ) : ℝ := (piR + piL) / 2 - (a / 2) * (uR - uL)

/-- Definitional unfolding of `rpPiStar`. -/
theorem rpPiStar_def (uL piL uR piR a : ℝ) :
    rpPiStar uL piL uR piR a = (piR + piL) / 2 - (a / 2) * (uR - uL) := rfl

/-- Low-Mach modified interface pressure
$\Pi^{*,\theta} = \frac{\Pi_R + \Pi_L}{2} - \theta\frac{a}{2}(u_R - u_L)$. -/
def rpPiStarTheta (uL piL uR piR a θ : ℝ) : ℝ := (piR + piL) / 2 - θ * (a / 2) * (uR - uL)

/-- Definitional unfolding of `rpPiStarTheta`. -/
theorem rpPiStarTheta_def (uL piL uR piR a θ : ℝ) :
    rpPiStarTheta uL piL uR piR a θ = (piR + piL) / 2 - θ * (a / 2) * (uR - uL) := rfl

@[simp, grind =]
theorem rpPiStarTheta_one (uL piL uR piR a : ℝ) :
    rpPiStarTheta uL piL uR piR a 1 = rpPiStar uL piL uR piR a := by
  simp [rpPiStarTheta, rpPiStar]

/-- Left intermediate surrogate pressure $\Pi_L^* = \Pi^* + \mathcal{M} / 2$. -/
def rpPiLStar (uL piL ρL φL uR piR ρR φR a : ℝ) : ℝ :=
  rpPiStar uL piL uR piR a + rpPiJump ρL ρR φL φR / 2

/-- Definitional unfolding of `rpPiLStar`. -/
theorem rpPiLStar_def (uL piL ρL φL uR piR ρR φR a : ℝ) :
    rpPiLStar uL piL ρL φL uR piR ρR φR a =
      rpPiStar uL piL uR piR a + rpPiJump ρL ρR φL φR / 2 := rfl

/-- Right intermediate surrogate pressure $\Pi_R^* = \Pi^* - \mathcal{M} / 2$. -/
def rpPiRStar (uL piL ρL φL uR piR ρR φR a : ℝ) : ℝ :=
  rpPiStar uL piL uR piR a - rpPiJump ρL ρR φL φR / 2

/-- Definitional unfolding of `rpPiRStar`. -/
theorem rpPiRStar_def (uL piL ρL φL uR piR ρR φR a : ℝ) :
    rpPiRStar uL piL ρL φL uR piR ρR φR a =
      rpPiStar uL piL uR piR a - rpPiJump ρL ρR φL φR / 2 := rfl

/-- Left intermediate total energy $E_L^* = E_L - \frac{1}{a}(\Pi_L^* u^* - \Pi_L u_L)$. -/
def rpELStar (uL EL piL ρL φL uR piR ρR φR a : ℝ) : ℝ :=
  EL - (1 / a) *
    (rpPiLStar uL piL ρL φL uR piR ρR φR a * rpUStar uL piL ρL φL uR piR ρR φR a - piL * uL)

/-- Definitional unfolding of `rpELStar`. -/
theorem rpELStar_def (uL EL piL ρL φL uR piR ρR φR a : ℝ) :
    rpELStar uL EL piL ρL φL uR piR ρR φR a = EL - (1 / a) *
      (rpPiLStar uL piL ρL φL uR piR ρR φR a * rpUStar uL piL ρL φL uR piR ρR φR a -
        piL * uL) := rfl

/-- Right intermediate total energy $E_R^* = E_R + \frac{1}{a}(\Pi_R^* u^* - \Pi_R u_R)$. -/
def rpERStar (uL piL ρL φL uR ER piR ρR φR a : ℝ) : ℝ :=
  ER + (1 / a) *
    (rpPiRStar uL piL ρL φL uR piR ρR φR a * rpUStar uL piL ρL φL uR piR ρR φR a - piR * uR)

/-- Definitional unfolding of `rpERStar`. -/
theorem rpERStar_def (uL piL ρL φL uR ER piR ρR φR a : ℝ) :
    rpERStar uL piL ρL φL uR ER piR ρR φR a = ER + (1 / a) *
      (rpPiRStar uL piL ρL φL uR piR ρR φR a * rpUStar uL piL ρL φL uR piR ρR φR a -
        piR * uR) := rfl

/-- Left intermediate specific volume $\mathcal{T}_L^* = \frac{1}{\rho_L} + \frac{1}{a}(u^* - u_L)$.
-/
def rpTauLStar (ρL uL piL φL ρR uR piR φR a : ℝ) : ℝ :=
  1 / ρL + (1 / a) * (rpUStar uL piL ρL φL uR piR ρR φR a - uL)

/-- Definitional unfolding of `rpTauLStar`. -/
theorem rpTauLStar_def (ρL uL piL φL ρR uR piR φR a : ℝ) :
    rpTauLStar ρL uL piL φL ρR uR piR φR a =
      1 / ρL + (1 / a) * (rpUStar uL piL ρL φL uR piR ρR φR a - uL) := rfl

/-- Right intermediate specific volume
$\mathcal{T}_R^* = \frac{1}{\rho_R} - \frac{1}{a}(u^* - u_R)$. -/
def rpTauRStar (ρL uL piL φL ρR uR piR φR a : ℝ) : ℝ :=
  1 / ρR - (1 / a) * (rpUStar uL piL ρL φL uR piR ρR φR a - uR)

/-- Definitional unfolding of `rpTauRStar`. -/
theorem rpTauRStar_def (ρL uL piL φL ρR uR piR φR a : ℝ) :
    rpTauRStar ρL uL piL φL ρR uR piR φR a =
      1 / ρR - (1 / a) * (rpUStar uL piL ρL φL uR piR ρR φR a - uR) := rfl

/-- Left $\theta$-modified intermediate velocity
$u_L^{*,\theta} = u^* - (1 - \theta)\frac{u_R - u_L}{2}$. -/
def rpULStarTheta (uL piL ρL φL uR piR ρR φR a θ : ℝ) : ℝ :=
  rpUStar uL piL ρL φL uR piR ρR φR a - (1 - θ) * (uR - uL) / 2

/-- Definitional unfolding of `rpULStarTheta`. -/
theorem rpULStarTheta_def (uL piL ρL φL uR piR ρR φR a θ : ℝ) :
    rpULStarTheta uL piL ρL φL uR piR ρR φR a θ =
      rpUStar uL piL ρL φL uR piR ρR φR a - (1 - θ) * (uR - uL) / 2 := rfl

@[simp, grind =]
theorem rpULStarTheta_one (uL piL ρL φL uR piR ρR φR a : ℝ) :
    rpULStarTheta uL piL ρL φL uR piR ρR φR a 1 = rpUStar uL piL ρL φL uR piR ρR φR a := by
  simp [rpULStarTheta]

/-- Right $\theta$-modified intermediate velocity
$u_R^{*,\theta} = u^* + (1 - \theta)\frac{u_R - u_L}{2}$. -/
def rpURStarTheta (uL piL ρL φL uR piR ρR φR a θ : ℝ) : ℝ :=
  rpUStar uL piL ρL φL uR piR ρR φR a + (1 - θ) * (uR - uL) / 2

/-- Definitional unfolding of `rpURStarTheta`. -/
theorem rpURStarTheta_def (uL piL ρL φL uR piR ρR φR a θ : ℝ) :
    rpURStarTheta uL piL ρL φL uR piR ρR φR a θ =
      rpUStar uL piL ρL φL uR piR ρR φR a + (1 - θ) * (uR - uL) / 2 := rfl

@[simp, grind =]
theorem rpURStarTheta_one (uL piL ρL φL uR piR ρR φR a : ℝ) :
    rpURStarTheta uL piL ρL φL uR piR ρR φR a 1 = rpUStar uL piL ρL φL uR piR ρR φR a := by
  simp [rpURStarTheta]

/-- Left $\theta$-modified intermediate total energy
$E_L^{*,\theta} = E_L^* - (1 - \theta)\frac{u_R - u_L}{2} u^*$. -/
def rpELStarTheta (uL EL piL ρL φL uR piR ρR φR a θ : ℝ) : ℝ :=
  rpELStar uL EL piL ρL φL uR piR ρR φR a -
    (1 - θ) * (uR - uL) / 2 * rpUStar uL piL ρL φL uR piR ρR φR a

/-- Definitional unfolding of `rpELStarTheta`. -/
theorem rpELStarTheta_def (uL EL piL ρL φL uR piR ρR φR a θ : ℝ) :
    rpELStarTheta uL EL piL ρL φL uR piR ρR φR a θ = rpELStar uL EL piL ρL φL uR piR ρR φR a -
      (1 - θ) * (uR - uL) / 2 * rpUStar uL piL ρL φL uR piR ρR φR a := rfl

@[simp, grind =]
theorem rpELStarTheta_one (uL EL piL ρL φL uR piR ρR φR a : ℝ) :
    rpELStarTheta uL EL piL ρL φL uR piR ρR φR a 1 = rpELStar uL EL piL ρL φL uR piR ρR φR a := by
  simp [rpELStarTheta]

/-- Right $\theta$-modified intermediate total energy
$E_R^{*,\theta} = E_R^* + (1 - \theta)\frac{u_R - u_L}{2} u^*$. -/
def rpERStarTheta (uL piL ρL φL uR ER piR ρR φR a θ : ℝ) : ℝ :=
  rpERStar uL piL ρL φL uR ER piR ρR φR a +
    (1 - θ) * (uR - uL) / 2 * rpUStar uL piL ρL φL uR piR ρR φR a

/-- Definitional unfolding of `rpERStarTheta`. -/
theorem rpERStarTheta_def (uL piL ρL φL uR ER piR ρR φR a θ : ℝ) :
    rpERStarTheta uL piL ρL φL uR ER piR ρR φR a θ = rpERStar uL piL ρL φL uR ER piR ρR φR a +
      (1 - θ) * (uR - uL) / 2 * rpUStar uL piL ρL φL uR piR ρR φR a := rfl

@[simp, grind =]
theorem rpERStarTheta_one (uL piL ρL φL uR ER piR ρR φR a : ℝ) :
    rpERStarTheta uL piL ρL φL uR ER piR ρR φR a 1 = rpERStar uL piL ρL φL uR ER piR ρR φR a := by
  simp [rpERStarTheta]

/-! ### 2. Rankine–Hugoniot relations, integral consistency, fluxes, and equilibria -/

private lemma rpPiLStar_sub_eq (uL piL ρL φL uR piR ρR φR a : ℝ) (ha : a ≠ 0) :
    rpPiLStar uL piL ρL φL uR piR ρR φR a - piL =
      -a * (rpUStar uL piL ρL φL uR piR ρR φR a - uL) := by
  simp only [rpPiLStar, rpPiStar, rpUStar, rpPiJump]; field_simp [ha]; ring

private lemma rpPiR_sub_eq (uL piL ρL φL uR piR ρR φR a : ℝ) (ha : a ≠ 0) :
    piR - rpPiRStar uL piL ρL φL uR piR ρR φR a =
      a * (uR - rpUStar uL piL ρL φL uR piR ρR φR a) := by
  simp only [rpPiRStar, rpPiStar, rpUStar, rpPiJump]; field_simp [ha]; ring

/-- Rankine–Hugoniot jump relations across the left acoustic wave of speed $-2a/\rho_L$ for the
pressure subsystem (`ρ`, `ρ u`, `ρ E`, `ρ Π`, `ρ Τ`). -/
theorem rp_rankineHugoniot_left
    {ρL uL EL piL φL ρR uR piR φR a : ℝ} (hρL : ρL ≠ 0) (ha : a ≠ 0) :
    let uStar := rpUStar uL piL ρL φL uR piR ρR φR a
    let piLStar := rpPiLStar uL piL ρL φL uR piR ρR φR a
    let eLStar := rpELStar uL EL piL ρL φL uR piR ρR φR a
    let tauLStar := rpTauLStar ρL uL piL φL ρR uR piR φR a
    (2 * a / ρL) * (ρL - ρL) + 0 = 0 ∧
      (2 * a / ρL) * (ρL * uStar - ρL * uL) + (2 * piLStar - 2 * piL) = 0 ∧
      (2 * a / ρL) * (ρL * eLStar - ρL * EL) + (2 * (piLStar * uStar) - 2 * (piL * uL)) = 0 ∧
      (2 * a / ρL) * (ρL * piLStar - ρL * piL) + (2 * a ^ 2 * uStar - 2 * a ^ 2 * uL) = 0 ∧
      (2 * a / ρL) * (ρL * tauLStar - ρL * (1 / ρL)) + (-2 * uStar + 2 * uL) = 0 := by
  dsimp only
  have hpi := rpPiLStar_sub_eq uL piL ρL φL uR piR ρR φR a ha
  refine ⟨by ring, ?_, ?_, ?_, ?_⟩
  · have h1 : (2 * a / ρL) * (ρL * rpUStar uL piL ρL φL uR piR ρR φR a - ρL * uL) =
        2 * a * (rpUStar uL piL ρL φL uR piR ρR φR a - uL) := by field_simp [hρL]
    linarith
  · simp only [rpELStar]; field_simp [hρL, ha]; ring
  · have h1 : (2 * a / ρL) * (ρL * rpPiLStar uL piL ρL φL uR piR ρR φR a - ρL * piL) =
        2 * a * (rpPiLStar uL piL ρL φL uR piR ρR φR a - piL) := by field_simp [hρL]
    rw [h1, hpi]; ring
  · simp only [rpTauLStar]; field_simp [hρL, ha]; ring

/-- Rankine–Hugoniot jump relations across the right acoustic wave of speed $+2a/\rho_R$ for the
pressure subsystem (`ρ`, `ρ u`, `ρ E`, `ρ Π`, `ρ Τ`). -/
theorem rp_rankineHugoniot_right
    {ρL uL piL φL ρR uR ER piR φR a : ℝ} (hρR : ρR ≠ 0) (ha : a ≠ 0) :
    let uStar := rpUStar uL piL ρL φL uR piR ρR φR a
    let piRStar := rpPiRStar uL piL ρL φL uR piR ρR φR a
    let eRStar := rpERStar uL piL ρL φL uR ER piR ρR φR a
    let tauRStar := rpTauRStar ρL uL piL φL ρR uR piR φR a
    (-(2 * a / ρR)) * (ρR - ρR) + 0 = 0 ∧
      -(2 * a / ρR) * (ρR * uR - ρR * uStar) + (2 * piR - 2 * piRStar) = 0 ∧
      -(2 * a / ρR) * (ρR * ER - ρR * eRStar) + (2 * (piR * uR) - 2 * (piRStar * uStar)) = 0 ∧
      -(2 * a / ρR) * (ρR * piR - ρR * piRStar) + (2 * a ^ 2 * uR - 2 * a ^ 2 * uStar) = 0 ∧
      -(2 * a / ρR) * (ρR * (1 / ρR) - ρR * tauRStar) + (-2 * uR + 2 * uStar) = 0 := by
  dsimp only
  have hpi := rpPiR_sub_eq uL piL ρL φL uR piR ρR φR a ha
  refine ⟨by ring, ?_, ?_, ?_, ?_⟩
  · have h1 : -(2 * a / ρR) * (ρR * uR - ρR * rpUStar uL piL ρL φL uR piR ρR φR a) =
        -2 * a * (uR - rpUStar uL piL ρL φL uR piR ρR φR a) := by field_simp [hρR]
    linarith
  · simp only [rpERStar]; field_simp [hρR, ha]; ring
  · have h1 : -(2 * a / ρR) * (ρR * piR - ρR * rpPiRStar uL piL ρL φL uR piR ρR φR a) =
        -2 * a * (piR - rpPiRStar uL piL ρL φL uR piR ρR φR a) := by field_simp [hρR]
    rw [h1, hpi]; ring
  · simp only [rpTauRStar]; field_simp [hρR, ha]; ring

/-- Integral consistency of the un-modified approximate Riemann solver with the pressure subsystem
and discrete gravity source term. -/
theorem rp_integralConsistency
    {ρL uL EL piL φL ρR uR ER piR φR a dxL dxR : ℝ}
    (hρL : ρL ≠ 0) (hρR : ρR ≠ 0) (ha : a ≠ 0) (hdx : dxL + dxR ≠ 0) :
    let uStar := rpUStar uL piL ρL φL uR piR ρR φR a
    let piLStar := rpPiLStar uL piL ρL φL uR piR ρR φR a
    let piRStar := rpPiRStar uL piL ρL φL uR piR ρR φR a
    let eLStar := rpELStar uL EL piL ρL φL uR piR ρR φR a
    let eRStar := rpERStar uL piL ρL φL uR ER piR ρR φR a
    let tauLStar := rpTauLStar ρL uL piL φL ρR uR piR φR a
    let tauRStar := rpTauRStar ρL uL piL φL ρR uR piR φR a
    let srcMom := -((ρL + ρR) * (φR - φL) / (dxL + dxR))
    let srcEn := -((ρL + ρR) * uStar * (φR - φL) / (dxL + dxR))
    (0 : ℝ) = -(2 * a / ρL) * (ρL - ρL) + (2 * a / ρR) * (ρR - ρR) + (dxL + dxR) * 0 ∧
      2 * piR - 2 * piL =
        -(2 * a / ρL) * (ρL * uStar - ρL * uL) + (2 * a / ρR) * (ρR * uR - ρR * uStar) +
          (dxL + dxR) * srcMom ∧
      2 * (piR * uR) - 2 * (piL * uL) =
        -(2 * a / ρL) * (ρL * eLStar - ρL * EL) + (2 * a / ρR) * (ρR * ER - ρR * eRStar) +
          (dxL + dxR) * srcEn ∧
      2 * a ^ 2 * (uR - uL) =
        -(2 * a / ρL) * (ρL * piLStar - ρL * piL) + (2 * a / ρR) * (ρR * piR - ρR * piRStar) ∧
      -(2 * uR - 2 * uL) =
        -(2 * a / ρL) * (ρL * tauLStar - ρL * (1 / ρL)) +
          (2 * a / ρR) * (ρR * (1 / ρR) - ρR * tauRStar) := by
  dsimp only
  have hpiL := rpPiLStar_sub_eq uL piL ρL φL uR piR ρR φR a ha
  have hpiR := rpPiR_sub_eq uL piL ρL φL uR piR ρR φR a ha
  refine ⟨by ring, ?_, ?_, ?_, ?_⟩
  · simp only [rpUStar, rpPiJump]; field_simp [hρL, hρR, ha, hdx]; ring
  · simp only [rpELStar, rpERStar, rpPiLStar, rpPiRStar, rpPiJump]
    field_simp [hρL, hρR, ha, hdx]; ring
  · have hlhs : -(2 * a / ρL) * (ρL * rpPiLStar uL piL ρL φL uR piR ρR φR a - ρL * piL) =
        -2 * a * (rpPiLStar uL piL ρL φL uR piR ρR φR a - piL) := by field_simp [hρL]
    have hrhs : (2 * a / ρR) * (ρR * piR - ρR * rpPiRStar uL piL ρL φL uR piR ρR φR a) =
        2 * a * (piR - rpPiRStar uL piL ρL φL uR piR ρR φR a) := by field_simp [hρR]
    rw [hlhs, hrhs, hpiL, hpiR]; ring
  · simp only [rpTauLStar, rpTauRStar]; field_simp [hρL, hρR, ha]; ring

/-- Integral consistency of the $\theta$-modified approximate Riemann solver with the
$(1/\alpha)$-weighted pressure subsystem. -/
theorem rp_integralConsistency_theta
    {α ρL uL EL piL φL ρR uR ER piR φR a θ dxL dxR : ℝ}
    (hα : α ≠ 0) (hρL : ρL ≠ 0) (hρR : ρR ≠ 0) (ha : a ≠ 0) (hdx : dxL + dxR ≠ 0) :
    let uStar := rpUStar uL piL ρL φL uR piR ρR φR a
    let uLTheta := rpULStarTheta uL piL ρL φL uR piR ρR φR a θ
    let uRTheta := rpURStarTheta uL piL ρL φL uR piR ρR φR a θ
    let piLStar := rpPiLStar uL piL ρL φL uR piR ρR φR a
    let piRStar := rpPiRStar uL piL ρL φL uR piR ρR φR a
    let eLTheta := rpELStarTheta uL EL piL ρL φL uR piR ρR φR a θ
    let eRTheta := rpERStarTheta uL piL ρL φL uR ER piR ρR φR a θ
    let tauLStar := rpTauLStar ρL uL piL φL ρR uR piR φR a
    let tauRStar := rpTauRStar ρL uL piL φL ρR uR piR φR a
    let srcMom := -((ρL + ρR) * (φR - φL) / (dxL + dxR))
    let srcEn := -((ρL + ρR) * uStar * (φR - φL) / (dxL + dxR))
    (0 : ℝ) = -(a / (α * ρL)) * (ρL - ρL) + (a / (α * ρR)) * (ρR - ρR) ∧
      (1 / α) * (piR - piL) =
        -(a / (α * ρL)) * (ρL * uLTheta - ρL * uL) +
          (a / (α * ρR)) * (ρR * uR - ρR * uRTheta) + ((dxL + dxR) / 2) * ((1 / α) * srcMom) ∧
      (1 / α) * (piR * uR - piL * uL) =
        -(a / (α * ρL)) * (ρL * eLTheta - ρL * EL) +
          (a / (α * ρR)) * (ρR * ER - ρR * eRTheta) + ((dxL + dxR) / 2) * ((1 / α) * srcEn) ∧
      (1 / α) * a ^ 2 * (uR - uL) =
        -(a / (α * ρL)) * (ρL * piLStar - ρL * piL) +
          (a / (α * ρR)) * (ρR * piR - ρR * piRStar) ∧
      -((1 / α) * uR - (1 / α) * uL) =
        -(a / (α * ρL)) * (ρL * tauLStar - ρL * (1 / ρL)) +
          (a / (α * ρR)) * (ρR * (1 / ρR) - ρR * tauRStar) := by
  dsimp only
  have hpiL := rpPiLStar_sub_eq uL piL ρL φL uR piR ρR φR a ha
  have hpiR := rpPiR_sub_eq uL piL ρL φL uR piR ρR φR a ha
  refine ⟨by ring, ?_, ?_, ?_, ?_⟩
  · simp only [rpULStarTheta, rpURStarTheta, rpUStar, rpPiJump]
    field_simp [hα, hρL, hρR, ha, hdx]; ring
  · simp only [rpELStarTheta, rpERStarTheta, rpELStar, rpERStar, rpPiLStar, rpPiRStar, rpPiJump]
    field_simp [hα, hρL, hρR, ha, hdx]; ring
  · have hlhs : -(a / (α * ρL)) * (ρL * rpPiLStar uL piL ρL φL uR piR ρR φR a - ρL * piL) =
        -(a / α) * (rpPiLStar uL piL ρL φL uR piR ρR φR a - piL) := by field_simp [hα, hρL]
    have hrhs : (a / (α * ρR)) * (ρR * piR - ρR * rpPiRStar uL piL ρL φL uR piR ρR φR a) =
        (a / α) * (piR - rpPiRStar uL piL ρL φL uR piR ρR φR a) := by field_simp [hα, hρR]
    rw [hlhs, hrhs, hpiL, hpiR]; field_simp [hα]; ring
  · simp only [rpTauLStar, rpTauRStar]; field_simp [hα, hρL, hρR, ha]; ring

/-- Recovery of the un-modified numerical pressure flux `(0, Π^*, Π^* u^*)` from the Godunov
integral flux formula. -/
theorem rp_numericalFlux
    {ρL uL EL piL φL ρR uR ER piR φR a : ℝ} (hρL : ρL ≠ 0) (hρR : ρR ≠ 0) (ha : a ≠ 0) :
    let uStar := rpUStar uL piL ρL φL uR piR ρR φR a
    let piStar := rpPiStar uL piL uR piR a
    let eLStar := rpELStar uL EL piL ρL φL uR piR ρR φR a
    let eRStar := rpERStar uL piL ρL φL uR ER piR ρR φR a
    ((0 : ℝ) + 0) / 2 - (a / (2 * ρL)) * (ρL - ρL) - (a / (2 * ρR)) * (ρR - ρR) = 0 ∧
      (piR + piL) / 2 - (a / (2 * ρL)) * (ρL * uStar - ρL * uL) -
          (a / (2 * ρR)) * (ρR * uR - ρR * uStar) = piStar ∧
      (piR * uR + piL * uL) / 2 - (a / (2 * ρL)) * (ρL * eLStar - ρL * EL) -
          (a / (2 * ρR)) * (ρR * ER - ρR * eRStar) = piStar * uStar := by
  dsimp only
  refine ⟨by ring, ?_, ?_⟩
  · simp only [rpPiStar]; field_simp [hρL, hρR]; ring
  · simp only [rpELStar, rpERStar, rpPiLStar, rpPiRStar, rpPiStar]; field_simp [hρL, hρR, ha]; ring

/-- Recovery of the $\theta$-modified numerical flux `(0, Π^{*,θ}, Π^{*,θ} u^*)` and the
surrogate-pressure / specific-volume fluxes `a^2 u^*` and `-u^*`. -/
theorem rp_numericalFlux_theta
    {ρL uL EL piL φL ρR uR ER piR φR a θ : ℝ} (hρL : ρL ≠ 0) (hρR : ρR ≠ 0) (ha : a ≠ 0) :
    let uStar := rpUStar uL piL ρL φL uR piR ρR φR a
    let uLTheta := rpULStarTheta uL piL ρL φL uR piR ρR φR a θ
    let uRTheta := rpURStarTheta uL piL ρL φL uR piR ρR φR a θ
    let piStarTheta := rpPiStarTheta uL piL uR piR a θ
    let piLStar := rpPiLStar uL piL ρL φL uR piR ρR φR a
    let piRStar := rpPiRStar uL piL ρL φL uR piR ρR φR a
    let eLTheta := rpELStarTheta uL EL piL ρL φL uR piR ρR φR a θ
    let eRTheta := rpERStarTheta uL piL ρL φL uR ER piR ρR φR a θ
    let tauLStar := rpTauLStar ρL uL piL φL ρR uR piR φR a
    let tauRStar := rpTauRStar ρL uL piL φL ρR uR piR φR a
    ((0 : ℝ) + 0) / 2 - (a / (2 * ρL)) * (ρL - ρL) - (a / (2 * ρR)) * (ρR - ρR) = 0 ∧
      (piR + piL) / 2 - (a / (2 * ρL)) * (ρL * uLTheta - ρL * uL) -
          (a / (2 * ρR)) * (ρR * uR - ρR * uRTheta) = piStarTheta ∧
      (piR * uR + piL * uL) / 2 - (a / (2 * ρL)) * (ρL * eLTheta - ρL * EL) -
          (a / (2 * ρR)) * (ρR * ER - ρR * eRTheta) = piStarTheta * uStar ∧
      (a ^ 2 * uR + a ^ 2 * uL) / 2 - (a / (2 * ρL)) * (ρL * piLStar - ρL * piL) -
          (a / (2 * ρR)) * (ρR * piR - ρR * piRStar) = a ^ 2 * uStar ∧
      -(uR + uL) / 2 - (a / (2 * ρL)) * (ρL * tauLStar - ρL * (1 / ρL)) -
          (a / (2 * ρR)) * (ρR * (1 / ρR) - ρR * tauRStar) = -uStar := by
  dsimp only
  have hpiL := rpPiLStar_sub_eq uL piL ρL φL uR piR ρR φR a ha
  have hpiR := rpPiR_sub_eq uL piL ρL φL uR piR ρR φR a ha
  refine ⟨by ring, ?_, ?_, ?_, ?_⟩
  · simp only [rpULStarTheta, rpURStarTheta, rpPiStarTheta]; field_simp [hρL, hρR]; ring
  · simp only [rpELStarTheta, rpERStarTheta, rpELStar, rpERStar, rpPiLStar, rpPiRStar,
      rpPiStarTheta, rpPiStar]
    field_simp [hρL, hρR, ha]; ring
  · have hlhs : -(a / (2 * ρL)) * (ρL * rpPiLStar uL piL ρL φL uR piR ρR φR a - ρL * piL) =
        -(a / 2) * (rpPiLStar uL piL ρL φL uR piR ρR φR a - piL) := by field_simp [hρL]
    have hrhs : -(a / (2 * ρR)) * (ρR * piR - ρR * rpPiRStar uL piL ρL φL uR piR ρR φR a) =
        -(a / 2) * (piR - rpPiRStar uL piL ρL φL uR piR ρR φR a) := by field_simp [hρR]
    have heq : (a ^ 2 * uR + a ^ 2 * uL) / 2 -
          (a / (2 * ρL)) * (ρL * rpPiLStar uL piL ρL φL uR piR ρR φR a - ρL * piL) -
          (a / (2 * ρR)) * (ρR * piR - ρR * rpPiRStar uL piL ρL φL uR piR ρR φR a) =
        (a ^ 2 * uR + a ^ 2 * uL) / 2 -
          (a / 2) * (rpPiLStar uL piL ρL φL uR piR ρR φR a - piL) -
          (a / 2) * (piR - rpPiRStar uL piL ρL φL uR piR ρR φR a) := by linarith
    rw [heq, hpiL, hpiR]; ring
  · simp only [rpTauLStar, rpTauRStar]; field_simp [hρL, hρR, ha]; ring

/-- Exact preservation of discrete hydrostatic equilibria: if
$\Pi_R - \Pi_L = -\frac{\rho_L + \rho_R}{2}(\phi_R - \phi_L)$ and $u_L = u_R = 0$, then all
intermediate states coincide with the left and right equilibrium states (for both the un-modified
and $\theta$-modified solvers). -/
theorem rp_hydrostatic_invariance
    {ρL EL piL φL ρR ER piR φR a θ : ℝ}
    (heq : piR - piL = -((ρL + ρR) / 2) * (φR - φL)) (ha : a ≠ 0) :
    rpUStar 0 piL ρL φL 0 piR ρR φR a = 0 ∧
      rpPiLStar 0 piL ρL φL 0 piR ρR φR a = piL ∧
      rpPiRStar 0 piL ρL φL 0 piR ρR φR a = piR ∧
      rpELStar 0 EL piL ρL φL 0 piR ρR φR a = EL ∧
      rpERStar 0 piL ρL φL 0 ER piR ρR φR a = ER ∧
      rpTauLStar ρL 0 piL φL ρR 0 piR φR a = 1 / ρL ∧
      rpTauRStar ρL 0 piL φL ρR 0 piR φR a = 1 / ρR ∧
      rpULStarTheta 0 piL ρL φL 0 piR ρR φR a θ = 0 ∧
      rpURStarTheta 0 piL ρL φL 0 piR ρR φR a θ = 0 ∧
      rpELStarTheta 0 EL piL ρL φL 0 piR ρR φR a θ = EL ∧
      rpERStarTheta 0 piL ρL φL 0 ER piR ρR φR a θ = ER := by
  have hjump : rpPiJump ρL ρR φL φR = -(piR - piL) := by rw [rpPiJump_def, heq]; ring
  have hu : rpUStar 0 piL ρL φL 0 piR ρR φR a = 0 := by
    rw [rpUStar_def, hjump]; field_simp [ha]; ring
  have hpiL : rpPiLStar 0 piL ρL φL 0 piR ρR φR a = piL := by
    rw [rpPiLStar_def, rpPiStar_def, hjump]; ring
  have hpiR : rpPiRStar 0 piL ρL φL 0 piR ρR φR a = piR := by
    rw [rpPiRStar_def, rpPiStar_def, hjump]; ring
  refine ⟨hu, hpiL, hpiR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [rpELStar, hu]
  · simp [rpERStar, hu]
  · simp [rpTauLStar, hu]
  · simp [rpTauRStar, hu]
  · simp [rpULStarTheta, hu]
  · simp [rpURStarTheta, hu]
  · simp [rpELStarTheta, rpELStar, hu]
  · simp [rpERStarTheta, rpERStar, hu]

/-! ### 3. Acoustic Riemann invariants and linear-`a` counterexample -/

/-- Left acoustic wave invariant for specific internal energy:
$e_L^* - \frac{(\Pi_L^*)^2}{2a^2} = e_L - \frac{\Pi_L^2}{2a^2}$. -/
theorem rp_riemannInvariant_e_left
    {uL EL piL ρL φL uR piR ρR φR a : ℝ} (ha : a ≠ 0) :
    let uStar := rpUStar uL piL ρL φL uR piR ρR φR a
    let piLStar := rpPiLStar uL piL ρL φL uR piR ρR φR a
    let eLStar := rpELStar uL EL piL ρL φL uR piR ρR φR a - uStar ^ 2 / 2
    let eL := EL - uL ^ 2 / 2
    eLStar - piLStar ^ 2 / (2 * a ^ 2) = eL - piL ^ 2 / (2 * a ^ 2) := by
  dsimp only
  have hpi := rpPiLStar_sub_eq uL piL ρL φL uR piR ρR φR a ha
  have huStar : rpUStar uL piL ρL φL uR piR ρR φR a =
      uL + (piL - rpPiLStar uL piL ρL φL uR piR ρR φR a) / a := by
    field_simp [ha]; linarith
  simp only [rpELStar]; rw [huStar]; field_simp [ha]; ring

/-- Right acoustic wave invariant for specific internal energy:
$e_R^* - \frac{(\Pi_R^*)^2}{2a^2} = e_R - \frac{\Pi_R^2}{2a^2}$. -/
theorem rp_riemannInvariant_e_right
    {uL piL ρL φL uR ER piR ρR φR a : ℝ} (ha : a ≠ 0) :
    let uStar := rpUStar uL piL ρL φL uR piR ρR φR a
    let piRStar := rpPiRStar uL piL ρL φL uR piR ρR φR a
    let eRStar := rpERStar uL piL ρL φL uR ER piR ρR φR a - uStar ^ 2 / 2
    let eR := ER - uR ^ 2 / 2
    eRStar - piRStar ^ 2 / (2 * a ^ 2) = eR - piR ^ 2 / (2 * a ^ 2) := by
  dsimp only
  have hpi := rpPiR_sub_eq uL piL ρL φL uR piR ρR φR a ha
  have huStar : rpUStar uL piL ρL φL uR piR ρR φR a =
      uR - (piR - rpPiRStar uL piL ρL φL uR piR ρR φR a) / a := by
    field_simp [ha]; linarith
  simp only [rpERStar]; rw [huStar]; field_simp [ha]; ring

/-- Left acoustic wave invariant for specific volume:
$\mathcal{T}_L^* + \frac{\Pi_L^*}{a^2} = \frac{1}{\rho_L} + \frac{\Pi_L}{a^2}$. -/
theorem rp_riemannInvariant_tau_left
    {ρL uL piL φL ρR uR piR φR a : ℝ} (ha : a ≠ 0) :
    rpTauLStar ρL uL piL φL ρR uR piR φR a +
        rpPiLStar uL piL ρL φL uR piR ρR φR a / a ^ 2 = 1 / ρL + piL / a ^ 2 := by
  simp only [rpTauLStar, rpPiLStar, rpPiStar, rpUStar, rpPiJump]
  field_simp [ha]
  ring

/-- Right acoustic wave invariant for specific volume:
$\mathcal{T}_R^* + \frac{\Pi_R^*}{a^2} = \frac{1}{\rho_R} + \frac{\Pi_R}{a^2}$. -/
theorem rp_riemannInvariant_tau_right
    {ρL uL piL φL ρR uR piR φR a : ℝ} (ha : a ≠ 0) :
    rpTauRStar ρL uL piL φL ρR uR piR φR a +
        rpPiRStar uL piL ρL φL uR piR ρR φR a / a ^ 2 = 1 / ρR + piR / a ^ 2 := by
  simp only [rpTauRStar, rpPiRStar, rpPiStar, rpUStar, rpPiJump]
  field_simp [ha]
  ring

/-- Counterexample on an equilibrium ideal gas state ($\gamma = 5/3$) at
$a = 2, \rho_L = \rho_R = 1, u_L = 0, u_R = 1, \Pi_L = \Pi_R = 1, \phi_L = \phi_R = 0$ refuting the
linear-$1/a$ formula $\mathcal{T}_k^* + \Pi_k^* / a = 1 / \rho_k + \Pi_k / a$
(all standing equilibrium, subcharacteristic, and positive-$\mathcal{T}_k^*$ hypotheses hold). -/
theorem not_rp_riemannInvariant_tau_linear_a :
    let eos := idealGasEOS (5 / 3) (by norm_num)
    let ρL : ℝ := 1; let ρR : ℝ := 1; let uL : ℝ := 0; let uR : ℝ := 1
    let piL : ℝ := 1; let piR : ℝ := 1; let φL : ℝ := 0; let φR : ℝ := 0; let a : ℝ := 2
    let eL : ℝ := 3 / 2; let eR : ℝ := 3 / 2
    let sL : ℝ := eos.sEOS (1 / ρL) eL; let sR : ℝ := eos.sEOS (1 / ρR) eR
    0 < ρL ∧ 0 < ρR ∧ 0 < eL ∧ 0 < eR ∧
      eos.pEOS (1 / ρL) sL = piL ∧ eos.pEOS (1 / ρR) sR = piR ∧
      max (ρL * eos.soundSpeed (1 / ρL) sL) (ρR * eos.soundSpeed (1 / ρR) sR) < a ∧
      0 < rpTauLStar ρL uL piL φL ρR uR piR φR a ∧
      0 < rpTauRStar ρL uL piL φL ρR uR piR φR a ∧
      rpTauLStar ρL uL piL φL ρR uR piR φR a +
          rpPiLStar uL piL ρL φL uR piR ρR φR a / a ≠ 1 / ρL + piL / a ∧
      rpTauRStar ρL uL piL φL ρR uR piR φR a +
          rpPiRStar uL piL ρL φL uR piR ρR φR a / a ≠ 1 / ρR + piR / a := by
  dsimp only
  let eos := idealGasEOS (5 / 3) (by norm_num)
  let sL := eos.sEOS (1 / (1 : ℝ)) (3 / 2)
  have hdiv1 : (1 / (1 : ℝ)) = 1 := by norm_num
  have hsL_def : sL = eos.sEOS 1 (3 / 2) := by simp only [sL]; norm_num
  have hsL_e : eos.eEOS 1 sL = 3 / 2 := by
    rw [hsL_def]; exact eos.eEOS_sEOS 1 (3 / 2) (by norm_num) (by norm_num)
  have hpL : eos.pEOS 1 sL = 1 := by
    rw [idealGasEOS_pEOS_apply (5 / 3) (by norm_num) sL (by norm_num), hsL_e]; norm_num
  have hc_lt : 1 * eos.soundSpeed 1 sL < 2 := by
    have hc2 : eos.soundSpeed 1 sL ^ 2 = 5 / 3 := by
      rw [idealGasEOS_soundSpeed_sq (5 / 3) (by norm_num) sL (by norm_num), hsL_e]; norm_num
    nlinarith [eos.soundSpeed_pos (τ := 1) sL (by norm_num)]
  have hpiL : rpPiLStar 0 1 1 0 1 1 1 0 2 = 0 := by simp [rpPiLStar, rpPiStar, rpPiJump]
  have hpiR : rpPiRStar 0 1 1 0 1 1 1 0 2 = 0 := by simp [rpPiRStar, rpPiStar, rpPiJump]
  have htauL : rpTauLStar 1 0 1 0 1 1 1 0 2 = 5 / 4 := by
    simp [rpTauLStar, rpUStar, rpPiJump]; norm_num
  have htauR : rpTauRStar 1 0 1 0 1 1 1 0 2 = 5 / 4 := by
    simp [rpTauRStar, rpUStar, rpPiJump]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_,
    by rw [htauL]; norm_num, by rw [htauR]; norm_num,
    by rw [htauL, hpiL]; norm_num, by rw [htauR, hpiR]; norm_num⟩
  · change eos.pEOS (1 / (1 : ℝ)) sL = 1; rw [hdiv1]; exact hpL
  · change eos.pEOS (1 / (1 : ℝ)) sL = 1; rw [hdiv1]; exact hpL
  · change max (1 * eos.soundSpeed (1 / (1 : ℝ)) sL) (1 * eos.soundSpeed (1 / (1 : ℝ)) sL) < 2
    rw [hdiv1]; exact max_lt hc_lt hc_lt

/-! ### 4. Positivity of `rpTauLStar` and `rpTauRStar` -/

private lemma pos_add_div_iff {τ a u u₀ : ℝ} (hτ : 0 < τ) (ha : 0 < a) :
    0 < 1 / τ + (1 / a) * (u - u₀) ↔ u₀ - a / τ < u := by
  have h1 : a * (1 / τ + 1 / a * (u - u₀)) = a / τ + (u - u₀) := by field_simp [hτ.ne', ha.ne']
  constructor <;> intro h
  · linarith [mul_lt_mul_of_pos_left h ha]
  · have hdiv := div_pos (by linarith : 0 < a / τ + (u - u₀)) ha
    have h2 : (a / τ + (u - u₀)) / a = 1 / τ + 1 / a * (u - u₀) := by field_simp [hτ.ne', ha.ne']
    linarith

/-- Equivalence characterizing positivity of $\mathcal{T}_L^*$ and $\mathcal{T}_R^*$ for $a > 0$:
$\mathcal{T}_L^* > 0 \land \mathcal{T}_R^* > 0$ iff $u_L - a/\rho_L < u^* < u_R + a/\rho_R$. -/
theorem rp_tauStar_pos_iff
    {ρL uL piL φL ρR uR piR φR a : ℝ} (hρL : 0 < ρL) (hρR : 0 < ρR) (ha : 0 < a) :
    (0 < rpTauLStar ρL uL piL φL ρR uR piR φR a ∧
        0 < rpTauRStar ρL uL piL φL ρR uR piR φR a) ↔
      (uL - a / ρL < rpUStar uL piL ρL φL uR piR ρR φR a ∧
        rpUStar uL piL ρL φL uR piR ρR φR a < uR + a / ρR) := by
  simp only [rpTauLStar, rpTauRStar]
  refine and_congr (pos_add_div_iff hρL ha) ?_
  have h2 := pos_add_div_iff hρR ha (u := 2 * uR - rpUStar uL piL ρL φL uR piR ρR φR a) (u₀ := uR)
  rw [show 1 / ρR - 1 / a * (rpUStar uL piL ρL φL uR piR ρR φR a - uR) =
      1 / ρR + 1 / a * (2 * uR - rpUStar uL piL ρL φL uR piR ρR φR a - uR) by ring, h2]
  constructor <;> intro h <;> linarith

/-- For any positive densities $\rho_L, \rho_R > 0$, all sufficiently large acoustic impedances $a$
ensure $\mathcal{T}_L^* > 0$ and $\mathcal{T}_R^* > 0$. -/
theorem eventually_rp_tauStar_pos
    {ρL ρR : ℝ} (hρL : 0 < ρL) (hρR : 0 < ρR) (uL piL φL uR piR φR : ℝ) :
    ∃ a₀ > 0, ∀ a ≥ a₀,
      0 < rpTauLStar ρL uL piL φL ρR uR piR φR a ∧
        0 < rpTauRStar ρL uL piL φL ρR uR piR φR a := by
  let B : ℝ := |uR - uL| / 2 + |piR - piL + rpPiJump ρL ρR φL φR| / 2
  let ρmax : ℝ := max ρL ρR
  have hρmax : 0 < ρmax := lt_max_iff.mpr (Or.inl hρL)
  refine ⟨max 1 (ρmax * (B + 1)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun a ha ↦ ?_⟩
  have h1a : 1 ≤ a := le_trans (le_max_left _ _) ha
  have hρa : ρmax * (B + 1) ≤ a := le_trans (le_max_right _ _) ha
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one h1a
  have hB : 0 ≤ B := by positivity
  have ha_gt : ρmax * B < a := by nlinarith
  have hjb : |(piR - piL + rpPiJump ρL ρR φL φR) / (2 * a)| ≤
      |piR - piL + rpPiJump ρL ρR φL φR| / 2 := by
    rw [abs_div, abs_of_pos (mul_pos two_pos ha_pos)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith)
  have hhalf : |(uR - uL) / 2| = |uR - uL| / 2 := by rw [abs_div, abs_two]
  have hL_bound : |rpUStar uL piL ρL φL uR piR ρR φR a - uL| ≤ B := by
    rw [show rpUStar uL piL ρL φL uR piR ρR φR a - uL =
      (uR - uL) / 2 - (piR - piL + rpPiJump ρL ρR φL φR) / (2 * a) by simp [rpUStar]; ring]
    dsimp only [B]
    linarith [abs_sub ((uR - uL) / 2) ((piR - piL + rpPiJump ρL ρR φL φR) / (2 * a)), hhalf, hjb]
  have hR_bound : |rpUStar uL piL ρL φL uR piR ρR φR a - uR| ≤ B := by
    rw [show rpUStar uL piL ρL φL uR piR ρR φR a - uR =
      -((uR - uL) / 2) - (piR - piL + rpPiJump ρL ρR φL φR) / (2 * a) by simp [rpUStar]; ring]
    have hneg : |-((uR - uL) / 2)| = |uR - uL| / 2 := by rw [abs_neg, hhalf]
    dsimp only [B]
    linarith [abs_sub (-((uR - uL) / 2)) ((piR - piL + rpPiJump ρL ρR φL φR) / (2 * a)), hneg, hjb]
  have hρL_B : B * ρL < a := (mul_comm B ρL).trans_lt
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hB) ha_gt)
  have hρR_B : B * ρR < a := (mul_comm B ρR).trans_lt
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) hB) ha_gt)
  rw [rp_tauStar_pos_iff hρL hρR ha_pos]
  exact ⟨by linarith [neg_le_of_abs_le hL_bound, (lt_div_iff₀ hρL).mpr hρL_B],
    by linarith [le_of_abs_le hR_bound, (lt_div_iff₀ hρR).mpr hρR_B]⟩

/-- Existence of a positive acoustic impedance $a > 0$ ensuring $\mathcal{T}_L^* > 0$ and
$\mathcal{T}_R^* > 0$ when $\rho_L, \rho_R > 0$. -/
theorem exists_a_rp_tauStar_pos
    {ρL ρR : ℝ} (hρL : 0 < ρL) (hρR : 0 < ρR) (uL piL φL uR piR φR : ℝ) :
    ∃ a > 0,
      0 < rpTauLStar ρL uL piL φL ρR uR piR φR a ∧
        0 < rpTauRStar ρL uL piL φL ρR uR piR φR a :=
  let ⟨a₀, ha₀, h⟩ := eventually_rp_tauStar_pos hρL hρR uL piL φL uR piR φR
  ⟨a₀, ha₀, h a₀ le_rfl⟩

/-! ### 5. Internal energy inequalities under the subcharacteristic condition -/

private lemma rp_energy_ineq_aux (eos : WeylEOS)
    {τ₀ e₀ pi₀ s₀ τStar eStar piStar a : ℝ}
    (hτ₀ : 0 < τ₀) (hτStar : 0 < τStar) (ha : 0 < a)
    (he₀ : eos.eEOS τ₀ s₀ = e₀) (hpi₀ : eos.pEOS τ₀ s₀ = pi₀)
    (hinv_e : eStar - piStar ^ 2 / (2 * a ^ 2) = e₀ - pi₀ ^ 2 / (2 * a ^ 2))
    (hinv_τ : τStar + piStar / a ^ 2 = τ₀ + pi₀ / a ^ 2)
    (hsub : ∀ τ ∈ Set.uIcc τ₀ τStar, -eos.dpdTau τ s₀ ≤ a ^ 2) :
    0 ≤ eStar - eos.eEOS τStar s₀ - (eos.pEOS τStar s₀ - piStar) ^ 2 / (2 * a ^ 2) := by
  let χ : ℝ → ℝ := fun τ ↦ eos.eEOS τ s₀ - eos.pEOS τ s₀ ^ 2 / (2 * a ^ 2) -
    eos.eEOS τStar s₀ + eos.pEOS τStar s₀ ^ 2 / (2 * a ^ 2) +
    eos.pEOS τStar s₀ * (τ + eos.pEOS τ s₀ / a ^ 2 - τStar - eos.pEOS τStar s₀ / a ^ 2)
  let χ' : ℝ → ℝ := fun τ ↦ (eos.pEOS τStar s₀ - eos.pEOS τ s₀) * (1 + eos.dpdTau τ s₀ / a ^ 2)
  have hχ_star : χ τStar = 0 := by dsimp [χ]; ring
  have hχ_zero :
      χ τ₀ = eStar - eos.eEOS τStar s₀ - (eos.pEOS τStar s₀ - piStar) ^ 2 / (2 * a ^ 2) := by
    dsimp [χ]; rw [he₀, hpi₀]
    have hτ_diff : τ₀ + pi₀ / a ^ 2 - τStar = piStar / a ^ 2 := by linarith
    have he_eq : e₀ - pi₀ ^ 2 / (2 * a ^ 2) = eStar - piStar ^ 2 / (2 * a ^ 2) := hinv_e.symm
    rw [he_eq, hτ_diff]; field_simp [ha.ne']; ring
  have hderiv : ∀ τ : ℝ, 0 < τ → HasDerivAt χ (χ' τ) τ := fun τ hτ ↦ by
    have hd_e := eos.hasDerivAt_eEOS_tau τ s₀ hτ
    have hd_p := eos.hasDerivAt_pEOS_tau τ s₀ hτ
    refine ((((hd_e.sub ((hd_p.pow 2).div_const (2 * a ^ 2))).sub_const
      (eos.eEOS τStar s₀)).add_const (eos.pEOS τStar s₀ ^ 2 / (2 * a ^ 2))).add
      ((((hasDerivAt_id τ).add (hd_p.div_const (a ^ 2))).sub_const τStar).sub_const
        (eos.pEOS τStar s₀ / a ^ 2) |>.const_mul (eos.pEOS τStar s₀))).congr_deriv ?_
    dsimp [χ']; field_simp [ha.ne']; ring
  have hfac_nn : ∀ τ ∈ Set.uIcc τ₀ τStar, 0 ≤ 1 + eos.dpdTau τ s₀ / a ^ 2 := fun τ hτ ↦ by
    have h1 := (div_le_one (sq_pos_of_pos ha)).mpr (hsub τ hτ)
    linarith [show (-eos.dpdTau τ s₀) / a ^ 2 = -(eos.dpdTau τ s₀ / a ^ 2) by ring]
  have hχ_nonneg : 0 ≤ χ τ₀ := by
    rw [← hχ_star]
    rcases le_total τStar τ₀ with hle | hle
    · have hpos : ∀ τ ∈ Set.Icc τStar τ₀, 0 < τ := fun τ hτ ↦ lt_of_lt_of_le hτStar hτ.1
      exact (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc τStar τ₀)
        (fun τ hτ ↦ (hderiv τ (hpos τ hτ)).continuousAt.continuousWithinAt)
        (fun τ hτ ↦ (hderiv τ (hpos τ (interior_subset hτ))).hasDerivWithinAt)
        (fun τ hτ ↦ mul_nonneg (sub_nonneg.mpr ((eos.pEOS_strictAnti_tau s₀).antitoneOn
          (mem_Ioi.mpr hτStar) (mem_Ioi.mpr (hpos τ (interior_subset hτ)))
          (interior_subset hτ).1))
          (hfac_nn τ ((Set.uIcc_of_ge hle).symm ▸ interior_subset hτ))))
        (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
    · have hpos : ∀ τ ∈ Set.Icc τ₀ τStar, 0 < τ := fun τ hτ ↦ lt_of_lt_of_le hτ₀ hτ.1
      exact (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc τ₀ τStar)
        (fun τ hτ ↦ (hderiv τ (hpos τ hτ)).continuousAt.continuousWithinAt)
        (fun τ hτ ↦ (hderiv τ (hpos τ (interior_subset hτ))).hasDerivWithinAt)
        (fun τ hτ ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
          ((eos.pEOS_strictAnti_tau s₀).antitoneOn (mem_Ioi.mpr (hpos τ (interior_subset hτ)))
            (mem_Ioi.mpr hτStar) (interior_subset hτ).2))
          (hfac_nn τ ((Set.uIcc_of_le hle).symm ▸ interior_subset hτ))))
        (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
  linarith [hχ_zero, hχ_nonneg]

/-- Left intermediate internal-energy inequality for the pressure approximate Riemann solver under
the subcharacteristic condition on $1/\rho_L$ and $\mathcal{T}_L^*$. -/
theorem rp_energy_ineq_left (eos : WeylEOS)
    {ρL uL EL piL φL ρR uR piR φR a : ℝ}
    (hρL : 0 < ρL) (ha : 0 < a) (heL : 0 < EL - uL ^ 2 / 2)
    (hpiL : piL = eos.pEOS (1 / ρL) (eos.sEOS (1 / ρL) (EL - uL ^ 2 / 2)))
    (hτL : 0 < rpTauLStar ρL uL piL φL ρR uR piR φR a)
    (hsub : ∀ τ ∈ Set.uIcc (1 / ρL) (rpTauLStar ρL uL piL φL ρR uR piR φR a),
      -eos.dpdTau τ (eos.sEOS (1 / ρL) (EL - uL ^ 2 / 2)) ≤ a ^ 2) :
    let uStar := rpUStar uL piL ρL φL uR piR ρR φR a
    let piLStar := rpPiLStar uL piL ρL φL uR piR ρR φR a
    let eLStar := rpELStar uL EL piL ρL φL uR piR ρR φR a - uStar ^ 2 / 2
    let tauLStar := rpTauLStar ρL uL piL φL ρR uR piR φR a
    let sL := eos.sEOS (1 / ρL) (EL - uL ^ 2 / 2)
    0 ≤ eLStar - eos.eEOS tauLStar sL - (eos.pEOS tauLStar sL - piLStar) ^ 2 / (2 * a ^ 2) :=
  rp_energy_ineq_aux eos (div_pos one_pos hρL) hτL ha
    (eos.eEOS_sEOS (1 / ρL) (EL - uL ^ 2 / 2) (div_pos one_pos hρL) heL) hpiL.symm
    (rp_riemannInvariant_e_left ha.ne') (rp_riemannInvariant_tau_left ha.ne') hsub

/-- Right intermediate internal-energy inequality for the pressure approximate Riemann solver under
the subcharacteristic condition on $1/\rho_R$ and $\mathcal{T}_R^*$. -/
theorem rp_energy_ineq_right (eos : WeylEOS)
    {ρL uL piL φL ρR uR ER piR φR a : ℝ}
    (hρR : 0 < ρR) (ha : 0 < a) (heR : 0 < ER - uR ^ 2 / 2)
    (hpiR : piR = eos.pEOS (1 / ρR) (eos.sEOS (1 / ρR) (ER - uR ^ 2 / 2)))
    (hτR : 0 < rpTauRStar ρL uL piL φL ρR uR piR φR a)
    (hsub : ∀ τ ∈ Set.uIcc (1 / ρR) (rpTauRStar ρL uL piL φL ρR uR piR φR a),
      -eos.dpdTau τ (eos.sEOS (1 / ρR) (ER - uR ^ 2 / 2)) ≤ a ^ 2) :
    let uStar := rpUStar uL piL ρL φL uR piR ρR φR a
    let piRStar := rpPiRStar uL piL ρL φL uR piR ρR φR a
    let eRStar := rpERStar uL piL ρL φL uR ER piR ρR φR a - uStar ^ 2 / 2
    let tauRStar := rpTauRStar ρL uL piL φL ρR uR piR φR a
    let sR := eos.sEOS (1 / ρR) (ER - uR ^ 2 / 2)
    0 ≤ eRStar - eos.eEOS tauRStar sR - (eos.pEOS tauRStar sR - piRStar) ^ 2 / (2 * a ^ 2) :=
  rp_energy_ineq_aux eos (div_pos one_pos hρR) hτR ha
    (eos.eEOS_sEOS (1 / ρR) (ER - uR ^ 2 / 2) (div_pos one_pos hρR) heR) hpiR.symm
    (rp_riemannInvariant_e_right ha.ne') (rp_riemannInvariant_tau_right ha.ne') hsub

/-- Exact left internal-energy difference between the $\theta$-modified and un-modified solvers:
$e_L^{*,\theta} - e_L^* = -\frac{1}{8}(1 - \theta)^2 (u_R - u_L)^2$. -/
theorem rp_energy_diff_theta_left (uL EL piL ρL φL uR piR ρR φR a θ : ℝ) :
    let eLTheta := rpELStarTheta uL EL piL ρL φL uR piR ρR φR a θ -
      rpULStarTheta uL piL ρL φL uR piR ρR φR a θ ^ 2 / 2
    let eLStar := rpELStar uL EL piL ρL φL uR piR ρR φR a -
      rpUStar uL piL ρL φL uR piR ρR φR a ^ 2 / 2
    eLTheta - eLStar = -(1 - θ) ^ 2 * (uR - uL) ^ 2 / 8 := by
  dsimp only; simp only [rpELStarTheta, rpULStarTheta]; ring

/-- Exact right internal-energy difference between the $\theta$-modified and un-modified solvers:
$e_R^{*,\theta} - e_R^* = -\frac{1}{8}(1 - \theta)^2 (u_R - u_L)^2$. -/
theorem rp_energy_diff_theta_right (uL piL ρL φL uR ER piR ρR φR a θ : ℝ) :
    let eRTheta := rpERStarTheta uL piL ρL φL uR ER piR ρR φR a θ -
      rpURStarTheta uL piL ρL φL uR piR ρR φR a θ ^ 2 / 2
    let eRStar := rpERStar uL piL ρL φL uR ER piR ρR φR a -
      rpUStar uL piL ρL φL uR piR ρR φR a ^ 2 / 2
    eRTheta - eRStar = -(1 - θ) ^ 2 * (uR - uL) ^ 2 / 8 := by
  dsimp only; simp only [rpERStarTheta, rpURStarTheta]; ring

/-- Left internal-energy bound for the $\theta$-modified approximate Riemann solver under the
subcharacteristic condition on $1/\rho_L$ and $\mathcal{T}_L^*$. -/
theorem rp_energy_ineq_theta_left (eos : WeylEOS)
    {ρL uL EL piL φL ρR uR piR φR a : ℝ} (θ : ℝ)
    (hρL : 0 < ρL) (ha : 0 < a) (heL : 0 < EL - uL ^ 2 / 2)
    (hpiL : piL = eos.pEOS (1 / ρL) (eos.sEOS (1 / ρL) (EL - uL ^ 2 / 2)))
    (hτL : 0 < rpTauLStar ρL uL piL φL ρR uR piR φR a)
    (hsub : ∀ τ ∈ Set.uIcc (1 / ρL) (rpTauLStar ρL uL piL φL ρR uR piR φR a),
      -eos.dpdTau τ (eos.sEOS (1 / ρL) (EL - uL ^ 2 / 2)) ≤ a ^ 2) :
    let uLTheta := rpULStarTheta uL piL ρL φL uR piR ρR φR a θ
    let piLStar := rpPiLStar uL piL ρL φL uR piR ρR φR a
    let eLTheta := rpELStarTheta uL EL piL ρL φL uR piR ρR φR a θ - uLTheta ^ 2 / 2
    let tauLStar := rpTauLStar ρL uL piL φL ρR uR piR φR a
    let sL := eos.sEOS (1 / ρL) (EL - uL ^ 2 / 2)
    0 ≤ eLTheta - eos.eEOS tauLStar sL - (eos.pEOS tauLStar sL - piLStar) ^ 2 / (2 * a ^ 2) +
      (1 - θ) ^ 2 * (uR - uL) ^ 2 / 8 := by
  have h1 := rp_energy_ineq_left eos hρL ha heL hpiL hτL hsub
  have hd := rp_energy_diff_theta_left uL EL piL ρL φL uR piR ρR φR a θ
  dsimp only at h1 hd ⊢; linarith

/-- Right internal-energy bound for the $\theta$-modified approximate Riemann solver under the
subcharacteristic condition on $1/\rho_R$ and $\mathcal{T}_R^*$. -/
theorem rp_energy_ineq_theta_right (eos : WeylEOS)
    {ρL uL piL φL ρR uR ER piR φR a : ℝ} (θ : ℝ)
    (hρR : 0 < ρR) (ha : 0 < a) (heR : 0 < ER - uR ^ 2 / 2)
    (hpiR : piR = eos.pEOS (1 / ρR) (eos.sEOS (1 / ρR) (ER - uR ^ 2 / 2)))
    (hτR : 0 < rpTauRStar ρL uL piL φL ρR uR piR φR a)
    (hsub : ∀ τ ∈ Set.uIcc (1 / ρR) (rpTauRStar ρL uL piL φL ρR uR piR φR a),
      -eos.dpdTau τ (eos.sEOS (1 / ρR) (ER - uR ^ 2 / 2)) ≤ a ^ 2) :
    let uRTheta := rpURStarTheta uL piL ρL φL uR piR ρR φR a θ
    let piRStar := rpPiRStar uL piL ρL φL uR piR ρR φR a
    let eRTheta := rpERStarTheta uL piL ρL φL uR ER piR ρR φR a θ - uRTheta ^ 2 / 2
    let tauRStar := rpTauRStar ρL uL piL φL ρR uR piR φR a
    let sR := eos.sEOS (1 / ρR) (ER - uR ^ 2 / 2)
    0 ≤ eRTheta - eos.eEOS tauRStar sR - (eos.pEOS tauRStar sR - piRStar) ^ 2 / (2 * a ^ 2) +
      (1 - θ) ^ 2 * (uR - uL) ^ 2 / 8 := by
  have h1 := rp_energy_ineq_right eos hρR ha heR hpiR hτR hsub
  have hd := rp_energy_diff_theta_right uL piL ρL φL uR ER piR ρR φR a θ
  dsimp only at h1 hd ⊢; linarith

/-! ### 6. Positivity and entropy inequality for the modified solver (Appendix C) -/

/-- Repaired positivity and entropy stability theorem for the $\theta$-modified approximate
Riemann solver under the subcharacteristic condition and the low-Mach compatibility inequalities:
$e_k^{*,\theta} > 0$, $s_k^{*,\theta} \geq s_k$, and
$a(s_L^{*,\theta} - s_L) + a(s_R^{*,\theta} - s_R) \geq 0$. -/
theorem rp_modified_positivity_and_entropy (eos : WeylEOS)
    {ρL uL EL piL φL ρR uR ER piR φR a θ : ℝ}
    (hρL : 0 < ρL) (hρR : 0 < ρR) (ha : 0 < a)
    (heL : 0 < EL - uL ^ 2 / 2) (heR : 0 < ER - uR ^ 2 / 2)
    (hpiL : piL = eos.pEOS (1 / ρL) (eos.sEOS (1 / ρL) (EL - uL ^ 2 / 2)))
    (hpiR : piR = eos.pEOS (1 / ρR) (eos.sEOS (1 / ρR) (ER - uR ^ 2 / 2)))
    (hτL : 0 < rpTauLStar ρL uL piL φL ρR uR piR φR a)
    (hτR : 0 < rpTauRStar ρL uL piL φL ρR uR piR φR a)
    (hsubL : ∀ τ ∈ Set.uIcc (1 / ρL) (rpTauLStar ρL uL piL φL ρR uR piR φR a),
      -eos.dpdTau τ (eos.sEOS (1 / ρL) (EL - uL ^ 2 / 2)) ≤ a ^ 2)
    (hsubR : ∀ τ ∈ Set.uIcc (1 / ρR) (rpTauRStar ρL uL piL φL ρR uR piR φR a),
      -eos.dpdTau τ (eos.sEOS (1 / ρR) (ER - uR ^ 2 / 2)) ≤ a ^ 2)
    (hCoL : (1 - θ) ^ 2 * (uR - uL) ^ 2 / 8 ≤
      (eos.pEOS (rpTauLStar ρL uL piL φL ρR uR piR φR a)
          (eos.sEOS (1 / ρL) (EL - uL ^ 2 / 2)) -
        rpPiLStar uL piL ρL φL uR piR ρR φR a) ^ 2 / (2 * a ^ 2))
    (hCoR : (1 - θ) ^ 2 * (uR - uL) ^ 2 / 8 ≤
      (eos.pEOS (rpTauRStar ρL uL piL φL ρR uR piR φR a)
          (eos.sEOS (1 / ρR) (ER - uR ^ 2 / 2)) -
        rpPiRStar uL piL ρL φL uR piR ρR φR a) ^ 2 / (2 * a ^ 2)) :
    let tauLStar := rpTauLStar ρL uL piL φL ρR uR piR φR a
    let tauRStar := rpTauRStar ρL uL piL φL ρR uR piR φR a
    let eLTheta := rpELStarTheta uL EL piL ρL φL uR piR ρR φR a θ -
      rpULStarTheta uL piL ρL φL uR piR ρR φR a θ ^ 2 / 2
    let eRTheta := rpERStarTheta uL piL ρL φL uR ER piR ρR φR a θ -
      rpURStarTheta uL piL ρL φL uR piR ρR φR a θ ^ 2 / 2
    let sL := eos.sEOS (1 / ρL) (EL - uL ^ 2 / 2)
    let sR := eos.sEOS (1 / ρR) (ER - uR ^ 2 / 2)
    let sLTheta := eos.sEOS tauLStar eLTheta
    let sRTheta := eos.sEOS tauRStar eRTheta
    0 < eLTheta ∧ 0 < eRTheta ∧ sL ≤ sLTheta ∧ sR ≤ sRTheta ∧
      0 ≤ a * (sLTheta - sL) + a * (sRTheta - sR) := by
  dsimp only
  let tauLStar := rpTauLStar ρL uL piL φL ρR uR piR φR a
  let tauRStar := rpTauRStar ρL uL piL φL ρR uR piR φR a
  let eLTheta := rpELStarTheta uL EL piL ρL φL uR piR ρR φR a θ -
    rpULStarTheta uL piL ρL φL uR piR ρR φR a θ ^ 2 / 2
  let eRTheta := rpERStarTheta uL piL ρL φL uR ER piR ρR φR a θ -
    rpURStarTheta uL piL ρL φL uR piR ρR φR a θ ^ 2 / 2
  have hiL := rp_energy_ineq_theta_left eos θ hρL ha heL hpiL hτL hsubL
  have hiR := rp_energy_ineq_theta_right eos θ hρR ha heR hpiR hτR hsubR
  dsimp only at hiL hiR
  have heL_ge : eos.eEOS tauLStar (eos.sEOS (1 / ρL) (EL - uL ^ 2 / 2)) ≤ eLTheta := by
    dsimp [tauLStar, eLTheta]; linarith only [hiL, hCoL]
  have heR_ge : eos.eEOS tauRStar (eos.sEOS (1 / ρR) (ER - uR ^ 2 / 2)) ≤ eRTheta := by
    dsimp [tauRStar, eRTheta]; linarith only [hiR, hCoR]
  have heL_eos := eos.eEOS_pos tauLStar (eos.sEOS (1 / ρL) (EL - uL ^ 2 / 2)) hτL
  have heR_eos := eos.eEOS_pos tauRStar (eos.sEOS (1 / ρR) (ER - uR ^ 2 / 2)) hτR
  have heL_pos := lt_of_lt_of_le heL_eos heL_ge
  have heR_pos := lt_of_lt_of_le heR_eos heR_ge
  have hsL_le : eos.sEOS (1 / ρL) (EL - uL ^ 2 / 2) ≤ eos.sEOS tauLStar eLTheta := by
    have hm := (eos.sEOS_strictMono_e hτL).monotoneOn heL_eos heL_pos heL_ge
    rwa [eos.sEOS_eEOS tauLStar _ hτL] at hm
  have hsR_le : eos.sEOS (1 / ρR) (ER - uR ^ 2 / 2) ≤ eos.sEOS tauRStar eRTheta := by
    have hm := (eos.sEOS_strictMono_e hτR).monotoneOn heR_eos heR_pos heR_ge
    rwa [eos.sEOS_eEOS tauRStar _ hτR] at hm
  exact ⟨heL_pos, heR_pos, hsL_le, hsR_le,
    add_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hsL_le))
      (mul_nonneg ha.le (sub_nonneg.mpr hsR_le))⟩

private lemma idealGas53_dpdTau_le {τ e : ℝ} (hτ₀ : 17 / 18 ≤ τ) (he_le : e ≤ 3) (he_pos : 0 < e) :
    -(idealGasEOS (5 / 3) (by norm_num)).dpdTau τ
        ((idealGasEOS (5 / 3) (by norm_num)).sEOS 1 e) ≤ 3 ^ 2 := by
  let eos := idealGasEOS (5 / 3) (by norm_num)
  have hexp : Real.exp (eos.sEOS 1 e) = e := by
    simpa [eos, idealGasEOS_eEOS_apply, Real.one_rpow] using eos.eEOS_sEOS 1 e (by norm_num) he_pos
  have hdp : -eos.dpdTau τ (eos.sEOS 1 e) = (5 / 3) * (2 / 3) * e * τ ^ (-(5 / 3 : ℝ) - 1) := by
    simp only [eos, idealGasEOS_dpdTau_apply]; rw [hexp]; ring
  have hrpow : τ ^ (-(5 / 3 : ℝ) - 1) ≤ (18 / 17 : ℝ) ^ (3 : ℕ) :=
    calc τ ^ (-(5 / 3 : ℝ) - 1)
        ≤ (17 / 18 : ℝ) ^ (-(5 / 3 : ℝ) - 1) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hτ₀ (by norm_num)
      _ ≤ (17 / 18 : ℝ) ^ (-3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      _ = (18 / 17 : ℝ) ^ (3 : ℕ) := by
          rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
            Real.rpow_natCast]; norm_num
  change -eos.dpdTau τ (eos.sEOS 1 e) ≤ 3 ^ 2
  rw [hdp]
  have hrpow_num : (5 / 3 : ℝ) * (2 / 3) * 3 * (18 / 17 : ℝ) ^ (3 : ℕ) ≤ 3 ^ 2 := by norm_num
  have hprod : (5 / 3 : ℝ) * (2 / 3) * e * τ ^ (-(5 / 3 : ℝ) - 1) ≤
      (5 / 3 : ℝ) * (2 / 3) * 3 * (18 / 17 : ℝ) ^ (3 : ℕ) := by gcongr
  linarith

/-- Counterexample on an ideal gas with $\gamma = 5/3$ ($\theta = 1, \rho_L = \rho_R = 1,
u_L = u_R = 0, p_L = 1, p_R = 2, \phi_L = \phi_R = 0, a = 3$) satisfying every standing,
subcharacteristic, and low-Mach compatibility hypothesis of the modified solver, yet violating the
sign-inverted entropy inequality $-a(s_L^{*,1} - s_L) + a(s_R - s_R^{*,1}) \geq 0$. -/
theorem not_rp_printed_entropy_ineq :
    let eos := idealGasEOS (5 / 3) (by norm_num)
    let θ : ℝ := 1; let ρL : ℝ := 1; let ρR : ℝ := 1; let uL : ℝ := 0; let uR : ℝ := 0
    let piL : ℝ := 1; let piR : ℝ := 2; let φL : ℝ := 0; let φR : ℝ := 0; let a : ℝ := 3
    let EL : ℝ := 3 / 2; let ER : ℝ := 3
    let sL := eos.sEOS (1 / ρL) (EL - uL ^ 2 / 2); let sR := eos.sEOS (1 / ρR) (ER - uR ^ 2 / 2)
    let tauLStar := rpTauLStar ρL uL piL φL ρR uR piR φR a
    let tauRStar := rpTauRStar ρL uL piL φL ρR uR piR φR a
    let eLTheta := rpELStarTheta uL EL piL ρL φL uR piR ρR φR a θ -
      rpULStarTheta uL piL ρL φL uR piR ρR φR a θ ^ 2 / 2
    let eRTheta := rpERStarTheta uL piL ρL φL uR ER piR ρR φR a θ -
      rpURStarTheta uL piL ρL φL uR piR ρR φR a θ ^ 2 / 2
    let sLTheta := eos.sEOS tauLStar eLTheta; let sRTheta := eos.sEOS tauRStar eRTheta
    0 < ρL ∧ 0 < ρR ∧ 0 < a ∧ 0 < EL - uL ^ 2 / 2 ∧ 0 < ER - uR ^ 2 / 2 ∧
      piL = eos.pEOS (1 / ρL) sL ∧ piR = eos.pEOS (1 / ρR) sR ∧
      max (ρL * eos.soundSpeed (1 / ρL) sL) (ρR * eos.soundSpeed (1 / ρR) sR) < a ∧
      0 < tauLStar ∧ 0 < tauRStar ∧
      (∀ τ ∈ Set.uIcc (1 / ρL) tauLStar, -eos.dpdTau τ sL ≤ a ^ 2) ∧
      (∀ τ ∈ Set.uIcc (1 / ρR) tauRStar, -eos.dpdTau τ sR ≤ a ^ 2) ∧
      (1 - θ) ^ 2 * (uR - uL) ^ 2 / 8 ≤
        (eos.pEOS tauLStar sL - rpPiLStar uL piL ρL φL uR piR ρR φR a) ^ 2 / (2 * a ^ 2) ∧
      (1 - θ) ^ 2 * (uR - uL) ^ 2 / 8 ≤
        (eos.pEOS tauRStar sR - rpPiRStar uL piL ρL φL uR piR ρR φR a) ^ 2 / (2 * a ^ 2) ∧
      -a * (sLTheta - sL) + a * (sR - sRTheta) < 0 := by
  dsimp only
  let eos := idealGasEOS (5 / 3) (by norm_num)
  let sL := eos.sEOS (1 / (1 : ℝ)) (3 / 2 - 0 ^ 2 / 2)
  let sR := eos.sEOS (1 / (1 : ℝ)) (3 - 0 ^ 2 / 2)
  have hdiv1 : (1 / (1 : ℝ)) = 1 := by norm_num
  have hsL_def : sL = eos.sEOS 1 (3 / 2) := by simp only [sL]; norm_num
  have hsR_def : sR = eos.sEOS 1 3 := by simp only [sR]; norm_num
  have hsL_e : eos.eEOS 1 sL = 3 / 2 := by
    rw [hsL_def]; exact eos.eEOS_sEOS 1 (3 / 2) (by norm_num) (by norm_num)
  have hsR_e : eos.eEOS 1 sR = 3 := by
    rw [hsR_def]; exact eos.eEOS_sEOS 1 3 (by norm_num) (by norm_num)
  have hpL : eos.pEOS 1 sL = 1 := by
    rw [idealGasEOS_pEOS_apply (5 / 3) (by norm_num) sL (by norm_num), hsL_e]; norm_num
  have hpR : eos.pEOS 1 sR = 2 := by
    rw [idealGasEOS_pEOS_apply (5 / 3) (by norm_num) sR (by norm_num), hsR_e]; norm_num
  have hcL : 1 * eos.soundSpeed 1 sL < 3 := by
    have hc2 : eos.soundSpeed 1 sL ^ 2 = 5 / 3 := by
      rw [idealGasEOS_soundSpeed_sq (5 / 3) (by norm_num) sL (by norm_num), hsL_e]; norm_num
    nlinarith [eos.soundSpeed_pos (τ := 1) sL (by norm_num)]
  have hcR : 1 * eos.soundSpeed 1 sR < 3 := by
    have hc2 : eos.soundSpeed 1 sR ^ 2 = 10 / 3 := by
      rw [idealGasEOS_soundSpeed_sq (5 / 3) (by norm_num) sR (by norm_num), hsR_e]; norm_num
    nlinarith [eos.soundSpeed_pos (τ := 1) sR (by norm_num)]
  have htauL : rpTauLStar 1 0 1 0 1 0 2 0 3 = 17 / 18 := by
    simp [rpTauLStar, rpUStar, rpPiJump]; norm_num
  have htauR : rpTauRStar 1 0 1 0 1 0 2 0 3 = 19 / 18 := by
    simp [rpTauRStar, rpUStar, rpPiJump]; norm_num
  have hsubL : ∀ τ ∈ Set.uIcc (1 / (1 : ℝ)) (17 / 18), -eos.dpdTau τ sL ≤ 3 ^ 2 := fun τ hτ ↦ by
    rw [Set.uIcc_of_ge (by norm_num : (17 / 18 : ℝ) ≤ 1 / 1)] at hτ
    rw [hsL_def]; exact idealGas53_dpdTau_le hτ.1 (by norm_num) (by norm_num)
  have hsubR : ∀ τ ∈ Set.uIcc (1 / (1 : ℝ)) (19 / 18), -eos.dpdTau τ sR ≤ 3 ^ 2 := fun τ hτ ↦ by
    rw [Set.uIcc_of_le (by norm_num : (1 / (1 : ℝ)) ≤ 19 / 18)] at hτ
    rw [hsR_def]; exact idealGas53_dpdTau_le (by linarith [hτ.1]) le_rfl (by norm_num)
  have heL_val : rpELStarTheta 0 (3 / 2) 1 1 0 0 2 1 0 3 1 -
      rpULStarTheta 0 1 1 0 0 2 1 0 3 1 ^ 2 / 2 = 113 / 72 := by
    simp [rpELStarTheta, rpULStarTheta, rpELStar, rpPiLStar, rpPiStar, rpUStar, rpPiJump]; norm_num
  have hsL_lt : sL < eos.sEOS (17 / 18) (113 / 72) := by
    rw [hsL_def]; simp only [eos, idealGasEOS_sEOS_apply, Real.log_one, mul_zero, add_zero]
    rw [← sub_pos, show (5 / 3 - 1 : ℝ) = 2 / 3 by norm_num]
    have hdiv : Real.log (113 / 108 : ℝ) = Real.log (113 / 72) - Real.log (3 / 2) := by
      rw [show (113 / 108 : ℝ) = (113 / 72) / (3 / 2) by norm_num,
        Real.log_div (by norm_num) (by norm_num)]
    rw [show Real.log (113 / 72) + (2 / 3) * Real.log (17 / 18) - Real.log (3 / 2) =
        (1 / 3) * Real.log ((113 / 108) ^ 3 * (17 / 18) ^ 2) by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, hdiv]
      push_cast; ring]
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hCoL : (1 - (1 : ℝ)) ^ 2 * (0 - 0) ^ 2 / 8 ≤
      (eos.pEOS (rpTauLStar 1 0 1 0 1 0 2 0 3) sL -
        rpPiLStar 0 1 1 0 0 2 1 0 3) ^ 2 / (2 * 3 ^ 2) := by norm_num; positivity
  have hCoR : (1 - (1 : ℝ)) ^ 2 * (0 - 0) ^ 2 / 8 ≤
      (eos.pEOS (rpTauRStar 1 0 1 0 1 0 2 0 3) sR -
        rpPiRStar 0 1 1 0 0 2 1 0 3) ^ 2 / (2 * 3 ^ 2) := by norm_num; positivity
  have hpL' : (1 : ℝ) = eos.pEOS (1 / (1 : ℝ)) sL := by rw [hdiv1]; exact hpL.symm
  have hpR' : (2 : ℝ) = eos.pEOS (1 / (1 : ℝ)) sR := by rw [hdiv1]; exact hpR.symm
  have hsubL' : ∀ τ ∈ Set.uIcc (1 / (1 : ℝ)) (rpTauLStar 1 0 1 0 1 0 2 0 3),
      -eos.dpdTau τ sL ≤ 3 ^ 2 := by rw [htauL]; exact hsubL
  have hsubR' : ∀ τ ∈ Set.uIcc (1 / (1 : ℝ)) (rpTauRStar 1 0 1 0 1 0 2 0 3),
      -eos.dpdTau τ sR ≤ 3 ^ 2 := by rw [htauR]; exact hsubR
  have hs_all := rp_modified_positivity_and_entropy eos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hpL' hpR' (by rw [htauL]; norm_num) (by rw [htauR]; norm_num)
    hsubL' hsubR' hCoL hCoR
  dsimp only at hs_all
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hpL', hpR', ?_,
    by rw [htauL]; norm_num, by rw [htauR]; norm_num, hsubL', hsubR', hCoL, hCoR, ?_⟩
  · change max (1 * eos.soundSpeed (1 / (1 : ℝ)) sL) (1 * eos.soundSpeed (1 / (1 : ℝ)) sR) < 3
    rw [hdiv1]; exact max_lt hcL hcR
  · have hsL_lt' : sL < eos.sEOS (rpTauLStar 1 0 1 0 1 0 2 0 3)
        (rpELStarTheta 0 (3 / 2) 1 1 0 0 2 1 0 3 1 -
          rpULStarTheta 0 1 1 0 0 2 1 0 3 1 ^ 2 / 2) := by rw [htauL, heL_val]; exact hsL_lt
    have hsR_le : sR ≤ eos.sEOS (rpTauRStar 1 0 1 0 1 0 2 0 3)
        (rpERStarTheta 0 1 1 0 0 3 2 1 0 3 1 -
          rpURStarTheta 0 1 1 0 0 2 1 0 3 1 ^ 2 / 2) := hs_all.2.2.2.1
    linarith

end Papers.arxiv_2203_14596
