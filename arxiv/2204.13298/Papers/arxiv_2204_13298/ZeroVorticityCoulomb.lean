module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Mustafa, "PDM Klein-Gordon particles in
   G\"odel-type Som-Raychaudhuri cosmic string spacetime background", arXiv:2204.13298 (v1),
   https://arxiv.org/abs/2204.13298, DOI: https://doi.org/10.1140/epjp/s13360-022-03630-6.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerSpecial
public import PaperLib.Analysis.SpecialFunctions.Whittaker
public import Papers.arxiv_2204_13298.KGOscillator
public import Papers.arxiv_2204_13298.PDMGeneral

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Polynomial

/-!
# Zero-Vorticity PDM–KG Coulomb Problem and Quasi-Free PDM Oscillator

Formalizes Sections 4.2 (`Eqs. (37)–(43)`) and 4.4 (`Eqs. (50)–(56)`) and Remarks 2 and 4 of
Section 5 of O. Mustafa, *PDM Klein-Gordon particles in Gödel-type Som-Raychaudhuri cosmic string
spacetime background*, `arXiv:2204.13298v1` (`main.tex`, lines
572–644 and 704–760), under standard Lean axioms:

1. **Zero-vorticity PDM–KG Coulomb separation and exact solutions (`§4.2`, `Eqs. (37)–(40)`)**:
   `zeroVortLambdaTilde`, `zeroVortBetaTilde`, `zeroVortL2`, reduction of the 4D covariant PDM
   Klein–Gordon PDE at `Ω = 0` (`pdmKleinGordon_zeroVortCoulomb_iff_radialODE`), exact radial
   eigenfunction `zeroVortCoulombRadialEigenfun` bridged to `Real.whittakerM` and
   `Polynomial.genLaguerre`, ODE and 4D PDE solvability, `L²((0, ∞))` integrability for `Λ > 0`,
   non-normalizability for `Λ ≤ 0`, and Erratum #5 disproof
   `zeroVortCoulomb_literal_eq38_and_eq40_disproof`.
2. **Zero-vorticity Coulomb energy spectrum (`§4.2`, `Eqs. (41)–(43)`)**:
   `zeroVortLambda1`, `zeroVortLambda2`, `zeroVortCoulombEnergy`, quadratic quantization
   equivalence `zeroVortCoulombEnergy_iff_quantization`, `L²` bound-state threshold
   `zeroVortCoulombEnergy_bound_state_iff`, and magnetic degeneracy lifting
   `zeroVortCoulombEnergy_degeneracy_lift`.
3. **Quasi-free PDM KG-oscillator (`§4.4`, `Eqs. (50)–(56)`)**:
   `quasiFreeEpsTilde`, 4D PDE separation `pdmKleinGordon_quasiFreeOsc_iff_radialODE`, Erratum #6
   centrifugal sign disproof `quasiFreeOsc_literal_centrifugal_sign_disproof`, literal vs.
   repaired spectrum `quasiFreeGammaLit`, `quasiFreeEnergyLit`, `quasiFreeGammaSharp`,
   `quasiFreeEnergySharp`, Erratum #7 disproof `quasiFreeEnergyLit_fails_quantization_disproof`,
   quantization, frequency positivity, unit-norm 4D PDE solvability, `ξ = 0` collapse to
   `srOscEnergySharp`, and zero-vorticity PDM bound states.

## Main declarations

* `zeroVortLambdaTilde`, `zeroVortBetaTilde`, `zeroVortL2`,
  `pdmKleinGordon_zeroVortCoulomb_iff_radialODE`.
* `zeroVortCoulombRadialEigenfun`, `zeroVortCoulombRadialEigenfun_eq_whittakerM`,
  `zeroVortCoulombRadialEigenfun_eq_genLaguerre`, `zeroVortCoulombRadialEigenfun_solves_ode`,
  `kleinGordonOp_zeroVortCoulomb_eigenfun`, `integrableOn_zeroVortCoulombRadialEigenfun_sq`,
  `not_integrableOn_zeroVortCoulomb_neg_lambda`,
  `zeroVortCoulomb_literal_eq38_and_eq40_disproof`.
* `zeroVortLambda1`, `zeroVortLambda2`, `zeroVortCoulombEnergy`,
  `zeroVortCoulombEnergy_iff_quantization`, `zeroVortCoulombEnergy_bound_state_iff`,
  `zeroVortCoulombEnergy_degeneracy_lift`.
* `quasiFreeEpsTilde`, `pdmKleinGordon_quasiFreeOsc_iff_radialODE`,
  `quasiFreeOsc_literal_centrifugal_sign_disproof`, `quasiFreeGammaLit`,
  `quasiFreeEnergyLit`, `quasiFreeGammaSharp`, `quasiFreeEnergySharp`,
  `quasiFreeEnergyLit_fails_quantization_disproof`, `quasiFreeEnergySharp_quantization`,
  `quasiFreeEnergySharp_freq_pos`, `quasiFreeEnergySharp_solves_and_norm`,
  `quasiFreeEnergySharp_zero_xi`, `quasiFreeEnergySharp_zero_vorticity_bound_state`.

## Source correspondence (`main.tex`)

* Eqs. `\eqref{PDM-KG Coulomb 1}`–`\eqref{PDM-KG psi(r) 1}` (lines 576–614):
  `zeroVortLambdaTilde`, `zeroVortBetaTilde`, `zeroVortL2`,
  `pdmKleinGordon_zeroVortCoulomb_iff_radialODE`, `zeroVortCoulombRadialEigenfun`,
  `zeroVortCoulombRadialEigenfun_eq_whittakerM`, `zeroVortCoulombRadialEigenfun_eq_genLaguerre`,
  `zeroVortCoulombRadialEigenfun_solves_ode`, `kleinGordonOp_zeroVortCoulomb_eigenfun`,
  `integrableOn_zeroVortCoulombRadialEigenfun_sq`, `not_integrableOn_zeroVortCoulomb_neg_lambda`,
  `zeroVortCoulomb_literal_eq38_and_eq40_disproof`.
* Eqs. `\eqref{PDM-Coulomb energy 1}`–`\eqref{Lambdas}` (lines 616–643):
  `zeroVortLambda1`, `zeroVortLambda2`, `zeroVortCoulombEnergy`,
  `zeroVortCoulombEnergy_iff_quantization`, `zeroVortCoulombEnergy_bound_state_iff`,
  `zeroVortCoulombEnergy_degeneracy_lift`.
* Eqs. `\eqref{PDM KG-oscillator}`–`\eqref{PDM quasi HO energies}` (lines 709–759):
  `quasiFreeEpsTilde`, `pdmKleinGordon_quasiFreeOsc_iff_radialODE`,
  `quasiFreeOsc_literal_centrifugal_sign_disproof`, `quasiFreeGammaLit`,
  `quasiFreeEnergyLit`, `quasiFreeGammaSharp`, `quasiFreeEnergySharp`,
  `quasiFreeEnergyLit_fails_quantization_disproof`, `quasiFreeEnergySharp_quantization`,
  `quasiFreeEnergySharp_freq_pos`, `quasiFreeEnergySharp_solves_and_norm`,
  `quasiFreeEnergySharp_zero_xi`, `quasiFreeEnergySharp_zero_vorticity_bound_state`.

## Formalization Notes

* Erratum #5 (Eqs. `\eqref{R(r) PDM-KG Coulomb 1}` and `\eqref{PDM-KG psi(r) 1}`, lines
  586–613): Eq. (38) writes `\exp(+i \sqrt{\tilde\lambda} r)` instead of
  `\exp(-i \sqrt{\tilde\lambda} r)` in `Complex.whittakerM`, and Eq. (40) writes
  `\exp(+i \sqrt{\tilde\lambda} r)` (`\exp(+\Lambda r)` under Eq. (39)) and drops the factor of
  `2` in `{}_1F_1(-n_r; 1 + 2 |\mathcal{L}|; \Lambda r)` instead of `2 \Lambda r`. Formalized in
  `zeroVortCoulomb_literal_eq38_and_eq40_disproof`.
* Erratum #6 (Eq. `\eqref{PDM HO1}`, lines 721–723): writes `+ (\tilde\ell^2 - 1/4) / r^2`
  instead of `- (\tilde\ell^2 - 1/4) / r^2`. Formalized in
  `quasiFreeOsc_literal_centrifugal_sign_disproof`.
* Erratum #7 (Eq. `\eqref{PDM quasi HO energies}`, lines 748–751): writes
  `(\Omega^2 + \xi^2)` instead of `\sqrt{\Omega^2 + \xi^2}` in `\tilde\gamma` and uses the
  signed branch `\tilde\Omega = +E \sqrt{\Omega^2 + \xi^2}` on both `±` roots, giving a
  non-`L²` mode for `s = -1`. Formalized in `quasiFreeEnergyLit_fails_quantization_disproof` and
  repaired in `quasiFreeEnergySharp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_13298

open Filter MeasureTheory Polynomial Set
open scoped Topology

/-! ### 1. Section 4.2 Zero-Vorticity PDM–KG Coulomb Separation (`Eq. (37)`) -/

/-- Zero-vorticity radial Coulomb energy-mass parameter
`\tilde{\lambda} = E² - k_z² - m² - \tilde{B}² - \beta²` (`Eq. \eqref{lambdat}` at `\Omega = 0`).
-/
def zeroVortLambdaTilde (E kz m BTilde β : ℝ) : ℝ :=
  E ^ 2 - kz ^ 2 - m ^ 2 - BTilde ^ 2 - β ^ 2

theorem zeroVortLambdaTilde_def (E kz m BTilde β : ℝ) :
    zeroVortLambdaTilde E kz m BTilde β = E ^ 2 - kz ^ 2 - m ^ 2 - BTilde ^ 2 - β ^ 2 := by
  rfl

/-- Zero-vorticity Coulombic `1 / r` coupling parameter
`\tilde{\beta} = -\beta - 2 m \beta_2 + 2 E \beta_1 + 2 \tilde{\ell} \tilde{B}`
(`Eq. \eqref{betas}` at `\Omega = 0`). -/
def zeroVortBetaTilde (E m lTilde BTilde β β₁ β₂ : ℝ) : ℝ :=
  -β - 2 * m * β₂ + 2 * E * β₁ + 2 * lTilde * BTilde

theorem zeroVortBetaTilde_def (E m lTilde BTilde β β₁ β₂ : ℝ) :
    zeroVortBetaTilde E m lTilde BTilde β β₁ β₂ =
      -β - 2 * m * β₂ + 2 * E * β₁ + 2 * lTilde * BTilde := by rfl

/-- Centrifugal angular-Coulomb parameter `\mathcal{L}² = \tilde{\ell}² - \beta_1² + \beta_2²`
(`Eq. \eqref{betas}`). -/
def zeroVortL2 (lTilde β₁ β₂ : ℝ) : ℝ :=
  lTilde ^ 2 - β₁ ^ 2 + β₂ ^ 2

theorem zeroVortL2_def (lTilde β₁ β₂ : ℝ) :
    zeroVortL2 lTilde β₁ β₂ = lTilde ^ 2 - β₁ ^ 2 + β₂ ^ 2 := by rfl

/-- Reduction of the 4D covariant PDM Klein–Gordon PDE on `srOpen` at zero vorticity
(`\Omega = 0`) with `f(r) = \exp(4 \beta r)`, `V(r) = \beta_1 / r`, `S(r) = \beta_2 / r`, and
`A_\varphi(r) = B_\circ r / 2` to the 2D radial Coulomb ODE (`Eq. \eqref{PDM-KG Coulomb 1}`). -/
theorem pdmKleinGordon_zeroVortCoulomb_iff_radialODE
    {α e ℓ kz E m β β₁ β₂ B₀ : ℝ} (hα : α ≠ 0)
    {A : Fin 4 → (Fin 4 → ℝ) → ℝ} {R : ℝ → ℝ} {x : Fin 4 → ℝ} (hx : x ∈ srOpen)
    (hA0 : ∀ y ∈ srChart, e * A 0 y = β₁ / y 1) (hA1 : ∀ y ∈ srChart, A 1 y = 0)
    (hA2 : ∀ y ∈ srChart, A 2 y = B₀ * y 1 / 2) (hA3 : ∀ y ∈ srChart, A 3 y = 0)
    (hR : ContDiffAt ℝ 2 R (x 1)) :
    pdmKleinGordonOp (srInvMetric α 0) (fun y ↦ α * y 1) e A
        (fun t ↦ Real.exp (4 * β * t)) 1 (-1) (pdmRadialAnsatz ℓ kz E R) x =
        (((m + β₂ / x 1) ^ 2 : ℝ) : ℂ) * pdmRadialAnsatz ℓ kz E R x ↔
      deriv (deriv R) (x 1) +
        (-((zeroVortL2 (ℓ / α) β₁ β₂ - 1 / 4) / (x 1) ^ 2) +
          zeroVortBetaTilde E m (ℓ / α) (e * B₀ / (2 * α)) β β₁ β₂ / x 1 +
          zeroVortLambdaTilde E kz m (e * B₀ / (2 * α)) β) * R (x 1) = 0 := by
  have hr : 0 < x 1 := mem_srOpen_iff.mp hx
  have hV : DifferentiableAt ℝ (fun t : ℝ ↦ β₁ / t) (x 1) :=
    (differentiableAt_const β₁).fun_div differentiableAt_id hr.ne'
  have hAφ : DifferentiableAt ℝ (fun t : ℝ ↦ B₀ * t / 2) (x 1) :=
    ((differentiableAt_id.const_mul B₀).div_const 2)
  have hf : ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.exp (4 * β * t)) (x 1) :=
    (Real.contDiff_exp.comp ((contDiff_const (c := 4 * β)).mul contDiff_id)).contDiffAt.of_le
      le_top
  rw [pdmKleinGordon_sep_iff_radialEq (V := fun t ↦ β₁ / t) (Aφ := fun t ↦ B₀ * t / 2)
      (S := fun t ↦ β₂ / t) hα hx hV hAφ hA0 hA1 hA2 hA3 hf (Real.exp_pos _) hR,
    pdmEffPotential_exp_four_mul β hr, zeroVortL2_def, zeroVortBetaTilde_def,
    zeroVortLambdaTilde_def]
  have hrne : x 1 ≠ 0 := hr.ne'
  have heq : 1 / (4 * (x 1) ^ 2) + (E + β₁ / x 1) ^ 2 -
        (0 * x 1 * (E + β₁ / x 1) + (ℓ - e * (B₀ * x 1 / 2)) / (α * x 1)) ^ 2 -
        (β ^ 2 + β / x 1) - kz ^ 2 - (m + β₂ / x 1) ^ 2 =
      -((ℓ / α) ^ 2 - β₁ ^ 2 + β₂ ^ 2 - 1 / 4) / (x 1) ^ 2 +
        (-β - 2 * m * β₂ + 2 * E * β₁ + 2 * (ℓ / α) * (e * B₀ / (2 * α))) / x 1 +
        (E ^ 2 - kz ^ 2 - m ^ 2 - (e * B₀ / (2 * α)) ^ 2 - β ^ 2) := by
    field_simp [hα, hrne]; ring
  rw [heq]; simp only [neg_div]

/-! ### 2. Exact Whittaker/Kummer Radial Eigenfunctions, `L²` Normalizability, and Erratum #5 -/

/-- Exact repaired zero-vorticity radial Coulomb eigenfunction (`Eq. \eqref{PDM-KG psi(r) 1}`):
`R(r) = r^{L + 1/2} \exp(-\Lambda r) {}_1F_1(-n_r; 1 + 2 L; 2 \Lambda r)`. -/
def zeroVortCoulombRadialEigenfun (Λ L : ℝ) (nr : ℕ) (r : ℝ) : ℝ :=
  r ^ (L + 1 / 2) * Real.exp (-Λ * r) *
    (Complex.kummerM (-(nr : ℂ)) (1 + 2 * (L : ℂ)) ((2 * Λ * r : ℝ) : ℂ)).re

theorem zeroVortCoulombRadialEigenfun_def (Λ L : ℝ) (nr : ℕ) (r : ℝ) :
    zeroVortCoulombRadialEigenfun Λ L nr r =
      r ^ (L + 1 / 2) * Real.exp (-Λ * r) *
        (Complex.kummerM (-(nr : ℂ)) (1 + 2 * (L : ℂ)) ((2 * Λ * r : ℝ) : ℂ)).re := by rfl

/-- Bridge from `zeroVortCoulombRadialEigenfun` to `Real.whittakerM` for `0 < Λ`, `0 < r`:
`zeroVortCoulombRadialEigenfun Λ L nr r = (2 * Λ) ^ (-(L + 1/2)) * M_{nr + L + 1/2, L}(2 Λ r)`. -/
theorem zeroVortCoulombRadialEigenfun_eq_whittakerM {Λ L : ℝ} (hΛ : 0 < Λ) (nr : ℕ) {r : ℝ}
    (hr : 0 < r) :
    zeroVortCoulombRadialEigenfun Λ L nr r =
      (2 * Λ) ^ (-(L + 1 / 2)) * Real.whittakerM ((nr : ℝ) + L + 1 / 2) L (2 * Λ * r) := by
  have h2Λ : 0 < 2 * Λ := by positivity
  have h2Λr : 0 < 2 * Λ * r := mul_pos h2Λ hr
  have hparam : (L : ℂ) - (((nr : ℝ) + L + 1 / 2 : ℝ) : ℂ) + 1 / 2 = -(nr : ℂ) := by
    push_cast; ring
  have hexp_eq : Complex.exp (-((2 * Λ * r : ℝ) : ℂ) / 2) = ((Real.exp (-Λ * r) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have hpow_eq : ((2 * Λ * r : ℝ) : ℂ) ^ ((L : ℂ) + 1 / 2) =
      (((2 * Λ) ^ (L + 1 / 2) * r ^ (L + 1 / 2) : ℝ) : ℂ) := by
    rw [show (L : ℂ) + 1 / 2 = ((L + 1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow h2Λr.le, Real.mul_rpow h2Λ.le hr.le]
  have hre : (Complex.exp (-((2 * Λ * r : ℝ) : ℂ) / 2) *
        ((2 * Λ * r : ℝ) : ℂ) ^ ((L : ℂ) + 1 / 2) *
        Complex.kummerM (-(nr : ℂ)) (1 + 2 * (L : ℂ)) ((2 * Λ * r : ℝ) : ℂ)).re =
      (2 * Λ) ^ (L + 1 / 2) * (r ^ (L + 1 / 2) * Real.exp (-Λ * r) *
        (Complex.kummerM (-(nr : ℂ)) (1 + 2 * (L : ℂ)) ((2 * Λ * r : ℝ) : ℂ)).re) := by
    rw [hexp_eq, hpow_eq, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [Real.whittakerM_def, Complex.whittakerM_def, hparam,
    show 1 + 2 * (L : ℂ) = 1 + 2 * (L : ℂ) by rfl, hre, ← mul_assoc,
    Real.rpow_neg h2Λ.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos h2Λ _).ne', one_mul]
  rfl

private lemma ascPochhammer_eval_two_mul_add_one_pos {L : ℝ} (hL : 0 ≤ L) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval (2 * L + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

/-- Bridge from `zeroVortCoulombRadialEigenfun` to `Polynomial.genLaguerre` when `0 ≤ L`. -/
theorem zeroVortCoulombRadialEigenfun_eq_genLaguerre (Λ : ℝ) {L : ℝ} (hL : 0 ≤ L) (nr : ℕ)
    (r : ℝ) :
    zeroVortCoulombRadialEigenfun Λ L nr r =
      ((nr.factorial : ℝ) / (ascPochhammer ℝ nr).eval (2 * L + 1)) *
        (r ^ (L + 1 / 2) * Real.exp (-Λ * r) *
          (Polynomial.genLaguerre ℝ (2 * L) nr).eval (2 * Λ * r)) := by
  have hα : ∀ k < nr, (2 * (L : ℂ)) + 1 + k ≠ 0 := fun k _ h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re,
      Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero, Complex.one_re,
      Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlag := Polynomial.genLaguerre_eval_eq_mul_kummerM nr hα ((2 * Λ * r : ℝ) : ℂ)
  have hmap : (Polynomial.genLaguerre ℂ (2 * (L : ℂ)) nr).eval ((2 * Λ * r : ℝ) : ℂ) =
      (((Polynomial.genLaguerre ℝ (2 * L) nr).eval (2 * Λ * r) : ℝ) : ℂ) := by
    rw [show 2 * (L : ℂ) = Complex.ofRealHom (2 * L) by simp,
      ← Polynomial.map_genLaguerre Complex.ofRealHom (2 * L) nr, Polynomial.eval_map,
      show ((2 * Λ * r : ℝ) : ℂ) = Complex.ofRealHom (2 * Λ * r) from rfl,
      Polynomial.eval₂_hom]
    rfl
  have hpoch_c : ∀ n : ℕ, (ascPochhammer ℂ n).eval (2 * (L : ℂ) + 1) =
      (((ascPochhammer ℝ n).eval (2 * L + 1) : ℝ) : ℂ) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
      push_cast; ring
  rw [hmap, hpoch_c nr] at hlag
  have hlag_re := congrArg Complex.re hlag
  rw [Complex.ofReal_re, show (2 * (L : ℂ) + 1) = 1 + 2 * (L : ℂ) by ring] at hlag_re
  have hc_re : ((((ascPochhammer ℝ nr).eval (2 * L + 1) : ℝ) : ℂ) / (nr.factorial : ℂ) *
        Complex.kummerM (-(nr : ℂ)) (1 + 2 * (L : ℂ)) ((2 * Λ * r : ℝ) : ℂ)).re =
      ((ascPochhammer ℝ nr).eval (2 * L + 1) / (nr.factorial : ℝ)) *
        (Complex.kummerM (-(nr : ℂ)) (1 + 2 * (L : ℂ)) ((2 * Λ * r : ℝ) : ℂ)).re := by
    rw [show (((ascPochhammer ℝ nr).eval (2 * L + 1) : ℝ) : ℂ) / (nr.factorial : ℂ) =
        (((ascPochhammer ℝ nr).eval (2 * L + 1) / (nr.factorial : ℝ) : ℝ) : ℂ) by
          push_cast; rfl,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hc_re] at hlag_re
  have hpoch_ne : (ascPochhammer ℝ nr).eval (2 * L + 1) ≠ 0 :=
    (ascPochhammer_eval_two_mul_add_one_pos hL nr).ne'
  have hfac_ne : (nr.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr nr.factorial_ne_zero
  have hk : (Complex.kummerM (-(nr : ℂ)) (1 + 2 * (L : ℂ)) ((2 * Λ * r : ℝ) : ℂ)).re =
      ((nr.factorial : ℝ) / (ascPochhammer ℝ nr).eval (2 * L + 1)) *
        (Polynomial.genLaguerre ℝ (2 * L) nr).eval (2 * Λ * r) := by
    rw [hlag_re]; field_simp [hpoch_ne, hfac_ne]
  rw [zeroVortCoulombRadialEigenfun_def, hk]; ring

/-- Smoothness (`C^2`) of `zeroVortCoulombRadialEigenfun` on `(0, ∞)`. -/
theorem contDiffAt_zeroVortCoulombRadialEigenfun (Λ L : ℝ) (nr : ℕ) {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ 2 (zeroVortCoulombRadialEigenfun Λ L nr) r := by
  have hsum : (fun t : ℝ ↦
      (Complex.kummerM (-(nr : ℂ)) (1 + 2 * (L : ℂ)) ((2 * Λ * t : ℝ) : ℂ)).re) =
      fun t : ℝ ↦ ∑ k ∈ Finset.range (nr + 1),
        (((ascPochhammer ℂ k).eval (-(nr : ℂ)) /
          ((ascPochhammer ℂ k).eval (1 + 2 * (L : ℂ)) * (k.factorial : ℂ))).re) *
            (2 * Λ * t) ^ k := by
    ext t
    rw [Polynomial.kummerM_neg_natCast_eq_sum]
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (((2 * Λ * t : ℝ) : ℂ) ^ k) = ((((2 * Λ * t) ^ k : ℝ) : ℂ)) by push_cast; rfl,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hcd_kummer : ContDiffAt ℝ 2 (fun t : ℝ ↦
      (Complex.kummerM (-(nr : ℂ)) (1 + 2 * (L : ℂ)) ((2 * Λ * t : ℝ) : ℂ)).re) r := by
    rw [hsum]
    exact (ContDiff.contDiffAt (ContDiff.sum fun k _ ↦ contDiff_const.mul
      (((contDiff_const.mul contDiff_id).pow k)))).of_le le_top
  have hcd_rpow : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ (L + 1 / 2)) r :=
    contDiffAt_id.rpow_const_of_ne hr.ne'
  have hcd_exp : ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.exp (-Λ * t)) r :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt.of_le le_top
  rw [show zeroVortCoulombRadialEigenfun Λ L nr = fun t : ℝ ↦ t ^ (L + 1 / 2) *
      Real.exp (-Λ * t) *
      (Complex.kummerM (-(nr : ℂ)) (1 + 2 * (L : ℂ)) ((2 * Λ * t : ℝ) : ℂ)).re from rfl]
  exact (hcd_rpow.mul hcd_exp).mul hcd_kummer

/-- Exact radial ODE solution theorem for `zeroVortCoulombRadialEigenfun` via
`Real.whittakerM_ode` (`0 < Λ`, `0 ≤ L`, `0 < r`). -/
theorem zeroVortCoulombRadialEigenfun_solves_ode {Λ L : ℝ} (hΛ : 0 < Λ) (hL : 0 ≤ L) (nr : ℕ)
    {r : ℝ} (hr : 0 < r) :
    deriv (deriv (zeroVortCoulombRadialEigenfun Λ L nr)) r +
      (-((L ^ 2 - 1 / 4) / r ^ 2) + Λ * (2 * (nr : ℝ) + 2 * L + 1) / r - Λ ^ 2) *
        zeroVortCoulombRadialEigenfun Λ L nr r = 0 := by
  let κ : ℝ := (nr : ℝ) + L + 1 / 2
  let c : ℝ := (2 * Λ) ^ (-(L + 1 / 2))
  let W : ℝ → ℝ := Real.whittakerM κ L
  have hL_pole : ∀ n : ℕ, 1 + 2 * L + (n : ℝ) ≠ 0 := fun n ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hev : zeroVortCoulombRadialEigenfun Λ L nr =ᶠ[𝓝 r] fun t : ℝ ↦ c * W (2 * Λ * t) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact zeroVortCoulombRadialEigenfun_eq_whittakerM hΛ nr ht
  have hd1_ev : deriv (zeroVortCoulombRadialEigenfun Λ L nr) =ᶠ[𝓝 r]
      fun t : ℝ ↦ (c * (2 * Λ)) * deriv W (2 * Λ * t) := by
    filter_upwards [hev.eventuallyEq_nhds, Ioi_mem_nhds hr] with t hte ht
    have h2Λt : 0 < 2 * Λ * t := mul_pos (by positivity) ht
    have hdW : HasDerivAt (fun s : ℝ ↦ c * W (2 * Λ * s))
        ((c * (2 * Λ)) * deriv W (2 * Λ * t)) t := by
      have hd := (Real.hasDerivAt_whittakerM κ hL_pole h2Λt).comp t
        ((hasDerivAt_id t).const_mul (2 * Λ))
      rw [← (Real.hasDerivAt_whittakerM κ hL_pole h2Λt).deriv] at hd
      refine (hd.const_mul c).congr_deriv ?_; ring
    rw [hte.deriv_eq, hdW.deriv]
  have hdW_ev : deriv W =ᶠ[𝓝 (2 * Λ * r)]
      fun u : ℝ ↦ (1 / 2 - κ / u) * W u +
        ((1 / 2 + κ + L) / u) * Real.whittakerM (κ + 1) L u := by
    filter_upwards [Ioi_mem_nhds (by positivity : 0 < 2 * Λ * r)] with u hu
    exact Real.deriv_whittakerM κ hL_pole hu
  have hu0 : 0 < 2 * Λ * r := by positivity
  have hdiff_rhs : DifferentiableAt ℝ
      (fun u : ℝ ↦ (1 / 2 - κ / u) * W u +
        ((1 / 2 + κ + L) / u) * Real.whittakerM (κ + 1) L u) (2 * Λ * r) := by
    have hW1 : DifferentiableAt ℝ W (2 * Λ * r) :=
      (Real.hasDerivAt_whittakerM κ hL_pole hu0).differentiableAt
    have hW2 : DifferentiableAt ℝ (Real.whittakerM (κ + 1) L) (2 * Λ * r) :=
      (Real.hasDerivAt_whittakerM (κ + 1) hL_pole hu0).differentiableAt
    exact (((differentiableAt_const (1 / 2 : ℝ)).sub
        ((differentiableAt_const κ).div differentiableAt_id hu0.ne')).mul hW1).add
      ((((differentiableAt_const (1 / 2 + κ + L)).div differentiableAt_id hu0.ne')).mul hW2)
  have hdW' : DifferentiableAt ℝ (deriv W) (2 * Λ * r) :=
    hdiff_rhs.congr_of_eventuallyEq hdW_ev
  have hd2_comp : HasDerivAt (fun t : ℝ ↦ (c * (2 * Λ)) * deriv W (2 * Λ * t))
      (c * (2 * Λ) ^ 2 * deriv (deriv W) (2 * Λ * r)) r := by
    have hd := (hdW'.hasDerivAt.comp r ((hasDerivAt_id r).const_mul (2 * Λ))).const_mul
      (c * (2 * Λ))
    refine hd.congr_deriv ?_; ring
  have hode := Real.whittakerM_ode κ hL_pole hu0
  rw [hd1_ev.deriv_eq, hd2_comp.deriv, hev.eq_of_nhds]
  change c * (2 * Λ) ^ 2 * deriv (deriv W) (2 * Λ * r) +
    (-((L ^ 2 - 1 / 4) / r ^ 2) + Λ * (2 * (nr : ℝ) + 2 * L + 1) / r - Λ ^ 2) *
      (c * W (2 * Λ * r)) = 0
  have hΛne : Λ ≠ 0 := hΛ.ne'
  have hrne : r ≠ 0 := hr.ne'
  have hmul : c * (2 * Λ) ^ 2 * (deriv (deriv W) (2 * Λ * r) +
      (-1 / 4 + κ / (2 * Λ * r) + (1 / 4 - L ^ 2) / (2 * Λ * r) ^ 2) * W (2 * Λ * r)) =
    c * (2 * Λ) ^ 2 * deriv (deriv W) (2 * Λ * r) +
      (-((L ^ 2 - 1 / 4) / r ^ 2) + Λ * (2 * (nr : ℝ) + 2 * L + 1) / r - Λ ^ 2) *
        (c * W (2 * Λ * r)) := by
    dsimp only [κ]; field_simp [hΛne, hrne]; ring
  rw [← hmul, hode, mul_zero]

/-- Full 4D covariant PDM Klein–Gordon PDE solution theorem on `srOpen` for the zero-vorticity
Coulombic particle (`\Omega = 0`, `0 < \tilde{\beta}`, `0 \le \mathcal{L}^2`). -/
theorem kleinGordonOp_zeroVortCoulomb_eigenfun
    {α e ℓ kz E m β β₁ β₂ B₀ : ℝ} (nr : ℕ) (hα : α ≠ 0)
    {A : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hA0 : ∀ y ∈ srChart, e * A 0 y = β₁ / y 1) (hA1 : ∀ y ∈ srChart, A 1 y = 0)
    (hA2 : ∀ y ∈ srChart, A 2 y = B₀ * y 1 / 2) (hA3 : ∀ y ∈ srChart, A 3 y = 0)
    (hL2 : 0 ≤ zeroVortL2 (ℓ / α) β₁ β₂)
    (hβ : 0 < zeroVortBetaTilde E m (ℓ / α) (e * B₀ / (2 * α)) β β₁ β₂)
    (hlam : zeroVortLambdaTilde E kz m (e * B₀ / (2 * α)) β =
      -((zeroVortBetaTilde E m (ℓ / α) (e * B₀ / (2 * α)) β β₁ β₂ /
        (2 * (nr : ℝ) + 2 * Real.sqrt (zeroVortL2 (ℓ / α) β₁ β₂) + 1)) ^ 2))
    {x : Fin 4 → ℝ} (hx : x ∈ srOpen) :
    let L := Real.sqrt (zeroVortL2 (ℓ / α) β₁ β₂)
    let Λ := zeroVortBetaTilde E m (ℓ / α) (e * B₀ / (2 * α)) β β₁ β₂ / (2 * (nr : ℝ) + 2 * L + 1)
    pdmKleinGordonOp (srInvMetric α 0) (fun y ↦ α * y 1) e A
        (fun t ↦ Real.exp (4 * β * t)) 1 (-1)
        (pdmRadialAnsatz ℓ kz E (zeroVortCoulombRadialEigenfun Λ L nr)) x =
      (((m + β₂ / x 1) ^ 2 : ℝ) : ℂ) *
        pdmRadialAnsatz ℓ kz E (zeroVortCoulombRadialEigenfun Λ L nr) x := by
  dsimp only
  set L := Real.sqrt (zeroVortL2 (ℓ / α) β₁ β₂)
  set Λ := zeroVortBetaTilde E m (ℓ / α) (e * B₀ / (2 * α)) β β₁ β₂ / (2 * (nr : ℝ) + 2 * L + 1)
  have hr : 0 < x 1 := mem_srOpen_iff.mp hx
  have hL_nn : 0 ≤ L := Real.sqrt_nonneg _
  have hden_pos : 0 < 2 * (nr : ℝ) + 2 * L + 1 := by positivity
  have hΛ_pos : 0 < Λ := div_pos hβ hden_pos
  have hL_sq : L ^ 2 = zeroVortL2 (ℓ / α) β₁ β₂ := Real.sq_sqrt hL2
  have hβ_eq : Λ * (2 * (nr : ℝ) + 2 * L + 1) =
      zeroVortBetaTilde E m (ℓ / α) (e * B₀ / (2 * α)) β β₁ β₂ :=
    div_mul_cancel₀ _ hden_pos.ne'
  rw [pdmKleinGordon_zeroVortCoulomb_iff_radialODE hα hx hA0 hA1 hA2 hA3
    (contDiffAt_zeroVortCoulombRadialEigenfun Λ L nr hr)]
  have hode := zeroVortCoulombRadialEigenfun_solves_ode hΛ_pos hL_nn nr hr
  rw [← hL_sq, ← hβ_eq, hlam]
  linear_combination hode

/-- `L²((0, ∞))` integrability of `(zeroVortCoulombRadialEigenfun Λ L nr r) ^ 2` for `0 < Λ` and
`0 ≤ L`. -/
theorem integrableOn_zeroVortCoulombRadialEigenfun_sq {Λ L : ℝ} (hΛ : 0 < Λ) (hL : 0 ≤ L)
    (nr : ℕ) :
    IntegrableOn (fun r : ℝ ↦ zeroVortCoulombRadialEigenfun Λ L nr r ^ 2) (Set.Ioi 0) := by
  let c : ℝ := (nr.factorial : ℝ) / (ascPochhammer ℝ nr).eval (2 * L + 1)
  let P : ℝ[X] := (Polynomial.genLaguerre ℝ (2 * L) nr).comp (C (2 * Λ) * X)
  have heq :
      (fun r : ℝ ↦ zeroVortCoulombRadialEigenfun Λ L nr r ^ 2) =ᶠ[ae (volume.restrict (Ioi 0))]
      fun r : ℝ ↦ ∑ k ∈ (P ^ 2).support,
        (c ^ 2 * (P ^ 2).coeff k) * (r ^ (2 * L + 1 + (k : ℝ)) * Real.exp (-(2 * Λ) * r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    rw [zeroVortCoulombRadialEigenfun_eq_genLaguerre Λ hL nr r]
    have hP : (Polynomial.genLaguerre ℝ (2 * L) nr).eval (2 * Λ * r) = P.eval r := by
      simp [P, eval_comp]
    have hexp : Real.exp (-Λ * r) ^ 2 = Real.exp (-(2 * Λ) * r) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hrpow : (r ^ (L + 1 / 2)) ^ 2 = r ^ (2 * L + 1) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hr.le]; congr 1; ring
    have hsum : (P.eval r) ^ 2 = ∑ k ∈ (P ^ 2).support, (P ^ 2).coeff k * r ^ k := by
      rw [← eval_pow, eval_eq_sum]
      simp only [sum_def]
    rw [mul_pow, mul_pow, mul_pow, hrpow, hexp, hP, hsum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrk : r ^ (2 * L + 1) * r ^ k = r ^ (2 * L + 1 + (k : ℝ)) := by
      rw [← Real.rpow_natCast r k, ← Real.rpow_add hr]
    dsimp only [c]; rw [← hrk]; ring
  refine Integrable.congr ?_ heq.symm
  refine integrable_finsetSum (P ^ 2).support fun k _ ↦ ?_
  have hgam := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2 * L + 1 + (k : ℝ))
    (b := 2 * Λ) (by linarith [Nat.cast_nonneg (α := ℝ) k]) zero_lt_one (by positivity)
  simpa only [Real.rpow_one] using hgam.const_mul (c ^ 2 * (P ^ 2).coeff k)

/-- Non-integrability in `L²((0, ∞))` of `r ^ a * exp (-Λ * r)` whenever `Λ < 0`. -/
theorem not_integrableOn_zeroVortCoulomb_neg_lambda {Λ : ℝ} (hΛ : Λ < 0) (a : ℝ) :
    ¬ IntegrableOn (fun r : ℝ ↦ (r ^ a * Real.exp (-Λ * r)) ^ 2) (Set.Ioi 0) := by
  have hdec : Tendsto (fun r : ℝ ↦ r ^ (-a) * Real.exp (-(-Λ) * r)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-a) (-Λ) (by linarith), ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact mul_pos (Real.rpow_pos_of_pos hr _) (Real.exp_pos _)
  have hgrow : Tendsto (fun r : ℝ ↦ r ^ a * Real.exp (-Λ * r)) atTop atTop := by
    refine (tendsto_inv_nhdsGT_zero.comp hdec).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    simp only [Function.comp_apply, mul_inv, ← Real.rpow_neg hr.le, neg_neg, ← Real.exp_neg]
    ring_nf
  intro hint
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hgrow.eventually (eventually_ge_atTop (1 : ℝ)))
  have hint_sub : IntegrableOn (fun r : ℝ ↦ (r ^ a * Real.exp (-Λ * r)) ^ 2)
      (Set.Ioi (max M 1)) :=
    hint.mono_set fun r hr ↦ lt_of_le_of_lt (le_trans zero_le_one (le_max_right M 1)) hr
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi (max M 1)) := by
    refine hint_sub.mono' aestronglyMeasurable_const
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_)
    have h1 := hM r (le_trans (le_max_left M 1) hr.le)
    rw [Real.norm_of_nonneg zero_le_one]; nlinarith
  rw [integrableOn_const_iff] at hconst; simp at hconst

/-- Non-integrability in `L²((0, ∞))` of `zeroVortCoulombRadialEigenfun Λ L nr` for all
`Λ ≤ 0`, `0 ≤ L`, and `nr : ℕ`. -/
theorem not_integrableOn_zeroVortCoulombRadialEigenfun_sq_of_nonpos {Λ L : ℝ} (hΛ : Λ ≤ 0)
    (hL : 0 ≤ L) (nr : ℕ) :
    ¬ IntegrableOn (fun r : ℝ ↦ zeroVortCoulombRadialEigenfun Λ L nr r ^ 2) (Set.Ioi 0) := by
  rcases eq_or_lt_of_le hΛ with rfl | hΛ_neg
  · intro hint
    have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi (1 : ℝ)) := by
      refine (hint.mono_set (Ioi_subset_Ioi zero_le_one)).mono' aestronglyMeasurable_const
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 1 < r) ↦ ?_)
      have hval : zeroVortCoulombRadialEigenfun 0 L nr r = r ^ (L + 1 / 2) := by
        simp [zeroVortCoulombRadialEigenfun_def, Complex.kummerM_zero_right]
      have hge1 : 1 ≤ r ^ (L + 1 / 2) := Real.one_le_rpow hr.le (by linarith)
      rw [hval, Real.norm_of_nonneg zero_le_one]; nlinarith
    rw [integrableOn_const_iff] at hconst; simp at hconst
  · let c : ℝ := (nr.factorial : ℝ) / (ascPochhammer ℝ nr).eval (2 * L + 1)
    let P : ℝ[X] := Polynomial.genLaguerre ℝ (2 * L) nr
    let Q : ℝ[X] := P.comp (C (2 * Λ) * X)
    have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr nr.factorial_pos)
      (ascPochhammer_eval_two_mul_add_one_pos hL nr)
    have hQ_ne : Q ≠ 0 := by
      intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      rw [natDegree_comp, natDegree_C_mul_X (2 * Λ) (by linarith), mul_one, natDegree_zero,
        Polynomial.natDegree_genLaguerre] at hdeg
      dsimp only [Q, P] at h0
      rw [hdeg, Polynomial.genLaguerre_zero] at h0
      simp at h0
    obtain ⟨d, hd_pos, M₀, hM₀⟩ : ∃ d > 0, ∃ M₀ : ℝ, ∀ r ≥ M₀, d ≤ |Q.eval r| := by
      rcases Nat.eq_zero_or_pos Q.natDegree with hdeg0 | hdeg_pos
      · have hQC : Q = C (Q.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
        have hc0 : Q.coeff 0 ≠ 0 := fun h ↦ hQ_ne (by rw [hQC, h, C_0])
        refine ⟨|Q.coeff 0|, abs_pos.mpr hc0, 0, fun r _ ↦ ?_⟩
        conv_rhs => rw [hQC, eval_C]
      · have hlim := Polynomial.tendsto_norm_atTop Q (natDegree_pos_iff_degree_pos.mp hdeg_pos)
          tendsto_norm_atTop_atTop
        obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hlim.eventually (eventually_ge_atTop (1 : ℝ)))
        exact ⟨1, zero_lt_one, M₀, fun r hr ↦ by simpa using hM₀ r hr⟩
    intro hint
    have hconst : IntegrableOn (fun _ : ℝ ↦ (c * d) ^ 2) (Set.Ioi (max M₀ 1)) := by
      refine (hint.mono_set (Ioi_subset_Ioi (le_trans zero_le_one (le_max_right M₀ 1)))).mono'
        aestronglyMeasurable_const (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_)
      have hr1 : 1 ≤ r := le_trans (le_max_right M₀ 1) hr.le
      have hrM : M₀ ≤ r := le_trans (le_max_left M₀ 1) hr.le
      have hrpow : 1 ≤ r ^ (L + 1 / 2) := Real.one_le_rpow hr1 (by linarith)
      have hexp : 1 ≤ Real.exp (-Λ * r) := Real.one_le_exp (by nlinarith)
      have hQ : d ≤ |Q.eval r| := hM₀ r hrM
      have heval : zeroVortCoulombRadialEigenfun Λ L nr r =
          c * r ^ (L + 1 / 2) * Real.exp (-Λ * r) * Q.eval r := by
        rw [zeroVortCoulombRadialEigenfun_eq_genLaguerre Λ hL nr r]
        simp only [Q, P, eval_comp, eval_mul, eval_C, eval_X, c]; ring
      rw [heval, Real.norm_of_nonneg (sq_nonneg _)]
      have habs : c * d ≤ |c * r ^ (L + 1 / 2) * Real.exp (-Λ * r) * Q.eval r| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc_pos,
          abs_of_pos (Real.rpow_pos_of_pos (by linarith) _), abs_of_pos (Real.exp_pos _)]
        have h1 : 1 ≤ r ^ (L + 1 / 2) * Real.exp (-Λ * r) := by nlinarith
        calc c * d ≤ c * |Q.eval r| := mul_le_mul_of_nonneg_left hQ hc_pos.le
          _ ≤ c * (r ^ (L + 1 / 2) * Real.exp (-Λ * r)) * |Q.eval r| := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
                (le_mul_of_one_le_left (abs_nonneg _) h1) hc_pos.le
          _ = c * r ^ (L + 1 / 2) * Real.exp (-Λ * r) * |Q.eval r| := by ring
      rw [← sq_abs (c * r ^ (L + 1 / 2) * Real.exp (-Λ * r) * Q.eval r)]
      exact pow_le_pow_left₀ (by positivity) habs 2
    rw [integrableOn_const_iff, eNorm_eq_zero] at hconst
    rcases hconst with h0 | hlt
    · exact absurd h0 (pow_ne_zero 2 (mul_pos hc_pos hd_pos).ne')
    · simp at hlt

private lemma deriv2_rpow_half_mul_exp_mul_lin (a c : ℝ) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (fun s : ℝ ↦ s ^ (1 / 2 : ℝ) * (Real.exp (a * s) * (1 - c * s)))) r =
      r ^ (1 / 2 : ℝ) * Real.exp (a * r) *
        ((a ^ 2 * (1 - c * r) - 2 * a * c) + (a * (1 - c * r) - c) / r -
          (1 - c * r) / (4 * r ^ 2)) := by
  have hd_step : ∀ {t : ℝ}, 0 < t →
      HasDerivAt (fun s : ℝ ↦ s ^ (1 / 2 : ℝ) * (Real.exp (a * s) * (1 - c * s)))
        ((1 / 2) * t ^ (-(1 / 2 : ℝ)) * (Real.exp (a * t) * (1 - c * t)) +
          t ^ (1 / 2 : ℝ) * (Real.exp (a * t) * (a * (1 - c * t) - c))) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ (1 / 2 : ℝ)) ((1 / 2) * t ^ (-(1 / 2 : ℝ))) t :=
      ((hasDerivAt_id t).rpow_const (p := (1 / 2 : ℝ)) (Or.inl ht.ne')).congr_deriv
        (by norm_num)
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (a * s)) (a * Real.exp (a * t)) t :=
      (((hasDerivAt_id t).const_mul a).exp).congr_deriv (by simp; ring)
    have hl : HasDerivAt (fun s : ℝ ↦ 1 - c * s) (-c) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul c)).congr_deriv (by simp)
    exact h1.mul ((he.mul hl).congr_deriv (by ring))
  have hd1_ev : deriv (fun s : ℝ ↦ s ^ (1 / 2 : ℝ) * (Real.exp (a * s) * (1 - c * s))) =ᶠ[𝓝 r]
      fun t : ℝ ↦ (1 / 2) * t ^ (-(1 / 2 : ℝ)) * (Real.exp (a * t) * (1 - c * t)) +
        t ^ (1 / 2 : ℝ) * (Real.exp (a * t) * (a * (1 - c * t) - c)) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht; exact (hd_step ht).deriv
  have he_r : HasDerivAt (fun s : ℝ ↦ Real.exp (a * s)) (a * Real.exp (a * r)) r :=
    (((hasDerivAt_id r).const_mul a).exp).congr_deriv (by simp; ring)
  have hp1 : HasDerivAt (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)))
      (-(1 / 2) * r ^ (-(3 / 2 : ℝ))) r :=
    ((hasDerivAt_id r).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hr.ne')).congr_deriv
      (by norm_num)
  have hp2 : HasDerivAt (fun s : ℝ ↦ s ^ (1 / 2 : ℝ)) ((1 / 2) * r ^ (-(1 / 2 : ℝ))) r :=
    ((hasDerivAt_id r).rpow_const (p := (1 / 2 : ℝ)) (Or.inl hr.ne')).congr_deriv
      (by norm_num)
  have hA : HasDerivAt (fun s : ℝ ↦ Real.exp (a * s) * (1 - c * s))
      (Real.exp (a * r) * (a * (1 - c * r) - c)) r := by
    have hl : HasDerivAt (fun s : ℝ ↦ 1 - c * s) (-c) r :=
      ((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id r).const_mul c)).congr_deriv (by simp)
    exact (he_r.mul hl).congr_deriv (by ring)
  have hB : HasDerivAt (fun s : ℝ ↦ Real.exp (a * s) * (a * (1 - c * s) - c))
      (Real.exp (a * r) * (a * (a * (1 - c * r) - c) - a * c)) r := by
    have hl : HasDerivAt (fun s : ℝ ↦ a * (1 - c * s) - c) (-a * c) r := by
      have h := (((hasDerivAt_const r (1 : ℝ)).sub
        ((hasDerivAt_id r).const_mul c)).const_mul a).sub (hasDerivAt_const r c)
      exact h.congr_deriv (by simp)
    exact (he_r.mul hl).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun t : ℝ ↦
      (1 / 2) * t ^ (-(1 / 2 : ℝ)) * (Real.exp (a * t) * (1 - c * t)) +
        t ^ (1 / 2 : ℝ) * (Real.exp (a * t) * (a * (1 - c * t) - c)))
      ((1 / 2 * (-(1 / 2) * r ^ (-(3 / 2 : ℝ))) * (Real.exp (a * r) * (1 - c * r)) +
        (1 / 2) * r ^ (-(1 / 2 : ℝ)) * (Real.exp (a * r) * (a * (1 - c * r) - c))) +
      (((1 / 2) * r ^ (-(1 / 2 : ℝ))) * (Real.exp (a * r) * (a * (1 - c * r) - c)) +
        r ^ (1 / 2 : ℝ) * (Real.exp (a * r) * (a * (a * (1 - c * r) - c) - a * c)))) r :=
    ((hp1.const_mul (1 / 2 : ℝ)).mul hA).add (hp2.mul hB)
  have hr_m12 : r ^ (-(1 / 2 : ℝ)) = r ^ (1 / 2 : ℝ) / r := by
    rw [show -(1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by norm_num, Real.rpow_sub hr, Real.rpow_one]
  have hr_m32 : r ^ (-(3 / 2 : ℝ)) = r ^ (1 / 2 : ℝ) / r ^ 2 := by
    rw [show -(3 / 2 : ℝ) = (1 / 2 : ℝ) - 2 by norm_num, Real.rpow_sub hr,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hd1_ev.deriv_eq, hd2.deriv, hr_m12, hr_m32]
  field_simp [hr.ne']; ring

/-- **Erratum #5 Disproof (`Eqs. \eqref{R(r) PDM-KG Coulomb 1}` & `\eqref{PDM-KG psi(r) 1}`)**:
1. `Complex.whittakerM` has exponential factor `\exp(-i \sqrt{\tilde\lambda} r)`, whereas literal
   Eq. (38) writes `\exp(+i \sqrt{\tilde\lambda} r)` (opposite sign at
   `\sqrt{\tilde\lambda} = -i`).
2. Literal Eq. (40) `R_lit(r) = r^{L+1/2} \exp(+\Lambda r) {}_1F_1(-n_r; 1+2L; \Lambda r)` at
   `n_r = 0, L = 0, \Lambda = 1` both fails the ODE (residual `(2/r) R_lit(r)`) and is not `L²`.
3. Even after repairing the exponential to `\exp(-\Lambda r)`, omitting the factor `2` in
   `{}_1F_1(-n_r; 1+2L; \Lambda r)` fails the ODE at `n_r = 1, L = 0, \Lambda = 1`. -/
theorem zeroVortCoulomb_literal_eq38_and_eq40_disproof :
    (∀ zSqrt betaT r μ : ℂ,
      Complex.whittakerM (-Complex.I * betaT / (2 * zSqrt)) μ (2 * Complex.I * zSqrt * r) =
        Complex.exp (-Complex.I * zSqrt * r) * (2 * Complex.I * zSqrt * r) ^ (μ + 1 / 2) *
          Complex.kummerM (μ + 1 / 2 + Complex.I * betaT / (2 * zSqrt)) (1 + 2 * μ)
            (2 * Complex.I * zSqrt * r)) ∧
    Complex.exp (Complex.I * (-Complex.I) * 1) ≠ Complex.exp (-Complex.I * (-Complex.I) * 1) ∧
    (let RLit0 : ℝ → ℝ := fun r ↦ r ^ (0 + 1 / 2 : ℝ) * Real.exp (1 * r) *
        (Complex.kummerM (-(0 : ℂ)) (1 + 2 * (0 : ℂ)) ((1 * r : ℝ) : ℂ)).re;
      (∀ r > 0, deriv (deriv RLit0) r +
        (-((0 ^ 2 - 1 / 4) / r ^ 2) + 1 * (2 * (0 : ℕ) + 2 * 0 + 1) / r - 1 ^ 2) * RLit0 r =
          (2 / r) * RLit0 r ∧
        deriv (deriv RLit0) r +
          (-((0 ^ 2 - 1 / 4) / r ^ 2) + 1 * (2 * (0 : ℕ) + 2 * 0 + 1) / r - 1 ^ 2) *
            RLit0 r ≠ 0) ∧
      ¬ IntegrableOn (fun r : ℝ ↦ RLit0 r ^ 2) (Set.Ioi 0)) ∧
    (let RLit1 : ℝ → ℝ := fun r ↦ r ^ (0 + 1 / 2 : ℝ) * Real.exp (-1 * r) *
        (Complex.kummerM (-(1 : ℂ)) (1 + 2 * (0 : ℂ)) ((1 * r : ℝ) : ℂ)).re;
      ∀ r > 0, deriv (deriv RLit1) r +
        (-((0 ^ 2 - 1 / 4) / r ^ 2) + 1 * (2 * (1 : ℕ) + 2 * 0 + 1) / r - 1 ^ 2) * RLit1 r =
          r ^ (-(1 / 2 : ℝ)) * Real.exp (-r) ∧
        deriv (deriv RLit1) r +
          (-((0 ^ 2 - 1 / 4) / r ^ 2) + 1 * (2 * (1 : ℕ) + 2 * 0 + 1) / r - 1 ^ 2) *
            RLit1 r ≠ 0) := by
  refine ⟨fun zSqrt betaT r μ ↦ ?_, ?_, ⟨fun r hr ↦ ?_, ?_⟩, fun r hr ↦ ?_⟩
  · rw [Complex.whittakerM_def,
      show -(2 * Complex.I * zSqrt * r) / 2 = -Complex.I * zSqrt * r by ring,
      show μ - (-Complex.I * betaT / (2 * zSqrt)) + 1 / 2 =
        μ + 1 / 2 + Complex.I * betaT / (2 * zSqrt) by ring]
  · rw [show Complex.I * (-Complex.I) * 1 = (1 : ℂ) by
        calc Complex.I * (-Complex.I) * 1 = -(Complex.I ^ 2) := by ring
          _ = 1 := by rw [Complex.I_sq]; ring,
      show -Complex.I * (-Complex.I) * 1 = (-1 : ℂ) by
        calc -Complex.I * (-Complex.I) * 1 = Complex.I ^ 2 := by ring
          _ = -1 := Complex.I_sq]
    intro h
    have hre := congrArg Complex.re h
    simp only [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      Complex.ofReal_re] at hre
    linarith [Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 1)]
  · have hfn : (fun t : ℝ ↦ t ^ (0 + 1 / 2 : ℝ) * Real.exp (1 * t) *
        (Complex.kummerM (-(0 : ℂ)) (1 + 2 * (0 : ℂ)) ((1 * t : ℝ) : ℂ)).re) =
        fun s : ℝ ↦ s ^ (1 / 2 : ℝ) * (Real.exp (1 * s) * (1 - 0 * s)) := by
      ext s; simp
    rw [hfn, deriv2_rpow_half_mul_exp_mul_lin 1 0 hr]
    have heq : r ^ (1 / 2 : ℝ) * Real.exp (1 * r) *
        ((1 ^ 2 * (1 - 0 * r) - 2 * 1 * 0) + (1 * (1 - 0 * r) - 0) / r -
          (1 - 0 * r) / (4 * r ^ 2)) +
        (-((0 ^ 2 - 1 / 4) / r ^ 2) + 1 * (2 * (0 : ℕ) + 2 * 0 + 1) / r - 1 ^ 2) *
          (r ^ (1 / 2 : ℝ) * (Real.exp (1 * r) * (1 - 0 * r))) =
        (2 / r) * (r ^ (1 / 2 : ℝ) * (Real.exp (1 * r) * (1 - 0 * r))) := by
      field_simp [hr.ne']; ring
    refine ⟨heq, ?_⟩
    rw [heq]; simp only [zero_mul, sub_zero, mul_one, one_mul]
    exact mul_ne_zero (div_ne_zero two_ne_zero hr.ne')
      (mul_ne_zero (Real.rpow_pos_of_pos hr _).ne' (Real.exp_pos r).ne')
  · have hfn : (fun r : ℝ ↦ (r ^ (0 + 1 / 2 : ℝ) * Real.exp (1 * r) *
        (Complex.kummerM (-(0 : ℂ)) (1 + 2 * (0 : ℂ)) ((1 * r : ℝ) : ℂ)).re) ^ 2) =
        fun r : ℝ ↦ (r ^ (1 / 2 : ℝ) * Real.exp (-(-1 : ℝ) * r)) ^ 2 := by
      ext r; simp
    rw [hfn]
    exact not_integrableOn_zeroVortCoulomb_neg_lambda (by norm_num : (-1 : ℝ) < 0) (1 / 2)
  · have hfn : (fun t : ℝ ↦ t ^ (0 + 1 / 2 : ℝ) * Real.exp (-1 * t) *
        (Complex.kummerM (-(1 : ℂ)) (1 + 2 * (0 : ℂ)) ((1 * t : ℝ) : ℂ)).re) =
        fun s : ℝ ↦ s ^ (1 / 2 : ℝ) * (Real.exp (-1 * s) * (1 - 1 * s)) := by
      ext s
      rw [show (-(1 : ℂ)) = -1 by rfl, show 1 + 2 * (0 : ℂ) = 1 by norm_num,
        Complex.kummerM_neg_one_left, div_one, show ((1 * s : ℝ) : ℂ) = (s : ℂ) by simp,
        show (1 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
      ring_nf
    rw [hfn, deriv2_rpow_half_mul_exp_mul_lin (-1) 1 hr]
    have hm12 : r ^ (-(1 / 2 : ℝ)) = r ^ (1 / 2 : ℝ) / r := by
      rw [show -(1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by norm_num, Real.rpow_sub hr, Real.rpow_one]
    have heq : r ^ (1 / 2 : ℝ) * Real.exp (-1 * r) *
        (((-1) ^ 2 * (1 - 1 * r) - 2 * (-1) * 1) + (-1 * (1 - 1 * r) - 1) / r -
          (1 - 1 * r) / (4 * r ^ 2)) +
        (-((0 ^ 2 - 1 / 4) / r ^ 2) + 1 * (2 * (1 : ℕ) + 2 * 0 + 1) / r - 1 ^ 2) *
          (r ^ (1 / 2 : ℝ) * (Real.exp (-1 * r) * (1 - 1 * r))) =
        r ^ (-(1 / 2 : ℝ)) * Real.exp (-r) := by
      rw [hm12, show (-1 : ℝ) * r = -r by ring]; field_simp [hr.ne']; ring
    refine ⟨heq, ?_⟩
    rw [heq]
    exact mul_ne_zero (Real.rpow_pos_of_pos hr _).ne' (Real.exp_pos (-r)).ne'

/-! ### 3. Section 4.2 Energy Spectrum and Magnetic Degeneracy Lifting (`Eqs. (41)–(43)`) -/

/-- Auxiliary squared parameter `\Lambda_1 = k_z² + m² + \tilde{B}² + \beta²`
(`Eq. \eqref{Lambdas}`). -/
def zeroVortLambda1 (kz m BTilde β : ℝ) : ℝ :=
  kz ^ 2 + m ^ 2 + BTilde ^ 2 + β ^ 2

theorem zeroVortLambda1_def (kz m BTilde β : ℝ) :
    zeroVortLambda1 kz m BTilde β = kz ^ 2 + m ^ 2 + BTilde ^ 2 + β ^ 2 := by rfl

/-- Auxiliary linear-coupling parameter
`\Lambda_2 = -\beta - 2 m \beta_2 + 2 \tilde{\ell} \tilde{B}` (`Eq. \eqref{Lambdas}`). -/
def zeroVortLambda2 (m lTilde BTilde β β₂ : ℝ) : ℝ :=
  -β - 2 * m * β₂ + 2 * lTilde * BTilde

theorem zeroVortLambda2_def (m lTilde BTilde β β₂ : ℝ) :
    zeroVortLambda2 m lTilde BTilde β β₂ = -β - 2 * m * β₂ + 2 * lTilde * BTilde := by rfl

/-- Zero-vorticity Coulombic energy root (`Eq. \eqref{KG-Coulomb energy 1}`, `s = \pm 1`):
`E = (-\beta_1 \Lambda_2 + s \sqrt{4 \tilde{n}² \Lambda_1 (\tilde{n}² + \beta_1²) -`
`\tilde{n}² \Lambda_2²}) / (2 (\tilde{n}² + \beta_1²))`. -/
def zeroVortCoulombEnergy (nTilde Λ₁ Λ₂ β₁ s : ℝ) : ℝ :=
  (-β₁ * Λ₂ + s * Real.sqrt (4 * nTilde ^ 2 * Λ₁ * (nTilde ^ 2 + β₁ ^ 2) - nTilde ^ 2 * Λ₂ ^ 2)) /
    (2 * (nTilde ^ 2 + β₁ ^ 2))

theorem zeroVortCoulombEnergy_def (nTilde Λ₁ Λ₂ β₁ s : ℝ) :
    zeroVortCoulombEnergy nTilde Λ₁ Λ₂ β₁ s =
      (-β₁ * Λ₂ +
          s * Real.sqrt (4 * nTilde ^ 2 * Λ₁ * (nTilde ^ 2 + β₁ ^ 2) - nTilde ^ 2 * Λ₂ ^ 2)) /
        (2 * (nTilde ^ 2 + β₁ ^ 2)) := by rfl

/-- Exact equivalence between the zero-vorticity quantization equation
`E² - \Lambda_1 = -(\Lambda_2 + 2 E \beta_1)² / (2 \tilde{n})²`
(`Eq. \eqref{PDM-Coulomb energy 1}`) and the closed-form roots
`zeroVortCoulombEnergy ... (±1)` when `0 < \tilde{n}` and the discriminant is nonnegative. -/
theorem zeroVortCoulombEnergy_iff_quantization {nTilde Λ₁ Λ₂ β₁ E : ℝ} (hn : 0 < nTilde)
    (hdisc : 0 ≤ 4 * nTilde ^ 2 * Λ₁ * (nTilde ^ 2 + β₁ ^ 2) - nTilde ^ 2 * Λ₂ ^ 2) :
    E ^ 2 - Λ₁ = -((Λ₂ + 2 * E * β₁) ^ 2) / (2 * nTilde) ^ 2 ↔
      E = zeroVortCoulombEnergy nTilde Λ₁ Λ₂ β₁ 1 ∨
        E = zeroVortCoulombEnergy nTilde Λ₁ Λ₂ β₁ (-1) := by
  set D := 4 * nTilde ^ 2 * Λ₁ * (nTilde ^ 2 + β₁ ^ 2) - nTilde ^ 2 * Λ₂ ^ 2
  have hden1 : nTilde ^ 2 + β₁ ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos hn) (sq_nonneg β₁)).ne'
  have hden2 : 2 * (nTilde ^ 2 + β₁ ^ 2) ≠ 0 := mul_ne_zero two_ne_zero hden1
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hdisc
  have hmul_eq : 4 * nTilde ^ 2 * (nTilde ^ 2 + β₁ ^ 2) *
      (E ^ 2 - Λ₁ + (Λ₂ + 2 * E * β₁) ^ 2 / (2 * nTilde) ^ 2) =
      (2 * (nTilde ^ 2 + β₁ ^ 2) * E + β₁ * Λ₂ - Real.sqrt D) *
        (2 * (nTilde ^ 2 + β₁ ^ 2) * E + β₁ * Λ₂ + Real.sqrt D) := by
    have h1 : 4 * nTilde ^ 2 * (nTilde ^ 2 + β₁ ^ 2) *
        (E ^ 2 - Λ₁ + (Λ₂ + 2 * E * β₁) ^ 2 / (2 * nTilde) ^ 2) =
        (2 * (nTilde ^ 2 + β₁ ^ 2) * E + β₁ * Λ₂) ^ 2 - D := by
      rw [show (2 * nTilde) ^ 2 = 4 * nTilde ^ 2 by ring]
      field_simp [hn.ne']; dsimp [D]; ring
    rw [h1]; conv_lhs => rw [← hsq]
    ring
  have hne0 : 4 * nTilde ^ 2 * (nTilde ^ 2 + β₁ ^ 2) ≠ 0 :=
    mul_ne_zero (by positivity) hden1
  have hD_def : 4 * nTilde ^ 2 * Λ₁ * (nTilde ^ 2 + β₁ ^ 2) - nTilde ^ 2 * Λ₂ ^ 2 = D := rfl
  rw [← sub_eq_zero, sub_eq_add_neg, neg_div, neg_neg,
    ← mul_eq_zero_iff_right hne0, mul_comm _ (4 * nTilde ^ 2 * _), hmul_eq, mul_eq_zero,
    zeroVortCoulombEnergy_def, zeroVortCoulombEnergy_def, hD_def, one_mul, neg_one_mul]
  constructor
  · rintro (h | h)
    · left; rw [eq_div_iff hden2]; linear_combination h
    · right; rw [eq_div_iff hden2]; linear_combination h
  · rintro (rfl | rfl)
    · left; rw [mul_div_cancel₀ _ hden2]; ring
    · right; rw [mul_div_cancel₀ _ hden2]; ring

/-- Bound-state `L²((0, ∞))` threshold for an algebraic root: for `0 ≤ L` and
`\tilde{n} = n_r + L + 1/2`, the radial eigenfunction with
`\Lambda = (\Lambda_2 + 2 \beta_1 E) / (2 \tilde{n})` is `L²((0, ∞))`-integrable if and only if
`0 < \Lambda_2 + 2 \beta_1 E`. -/
theorem zeroVortCoulombEnergy_bound_state_iff (Λ₂ β₁ E : ℝ) {L : ℝ} (hL : 0 ≤ L) (nr : ℕ) :
    let nTilde := (nr : ℝ) + L + 1 / 2
    let Λ := (Λ₂ + 2 * β₁ * E) / (2 * nTilde)
    IntegrableOn (fun r : ℝ ↦ zeroVortCoulombRadialEigenfun Λ L nr r ^ 2) (Set.Ioi 0) ↔
      0 < Λ₂ + 2 * β₁ * E := by
  dsimp only
  have hn_pos : 0 < (nr : ℝ) + L + 1 / 2 := by positivity
  constructor
  · intro hint
    by_contra hle
    have hnonpos : (Λ₂ + 2 * β₁ * E) / (2 * ((nr : ℝ) + L + 1 / 2)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (by positivity)
    exact not_integrableOn_zeroVortCoulombRadialEigenfun_sq_of_nonpos hnonpos hL nr hint
  · intro hpos
    exact integrableOn_zeroVortCoulombRadialEigenfun_sq (div_pos hpos (by positivity)) hL nr

/-- Explicit witness for the `s = ±1` asymmetry when `\Lambda_2 = 0`, `\beta_1 = 1`,
`\Lambda_1 = 1`, `n_r = 0`, `L = 0` (`\tilde{n} = 1/2`): `s = +1` gives `E = 1 / √5 > 0`
(`\Lambda > 0`, `L²`), while `s = -1` gives `E = -1 / √5 < 0` (`\Lambda < 0`, non-`L²`). -/
theorem zeroVortCoulombEnergy_neg_branch_witness :
    let nTilde : ℝ := 0 + 0 + 1 / 2
    let EPos := zeroVortCoulombEnergy nTilde 1 0 1 1
    let ENeg := zeroVortCoulombEnergy nTilde 1 0 1 (-1)
    0 < 0 + 2 * 1 * EPos ∧
      IntegrableOn (fun r : ℝ ↦
        zeroVortCoulombRadialEigenfun ((0 + 2 * 1 * EPos) / (2 * nTilde)) 0 0 r ^ 2) (Set.Ioi 0) ∧
      (0 + 2 * 1 * ENeg < 0) ∧
      ¬ IntegrableOn (fun r : ℝ ↦
        zeroVortCoulombRadialEigenfun ((0 + 2 * 1 * ENeg) / (2 * nTilde)) 0 0 r ^ 2)
          (Set.Ioi 0) := by
  set nTilde : ℝ := 0 + 0 + 1 / 2
  set EPos := zeroVortCoulombEnergy nTilde 1 0 1 1
  set ENeg := zeroVortCoulombEnergy nTilde 1 0 1 (-1)
  have hdisc : 4 * nTilde ^ 2 * 1 * (nTilde ^ 2 + 1 ^ 2) - nTilde ^ 2 * 0 ^ 2 = 5 / 4 := by
    dsimp [nTilde]; norm_num
  have hden : 2 * (nTilde ^ 2 + 1 ^ 2) = 5 / 2 := by dsimp [nTilde]; norm_num
  have hsqrt : 0 < Real.sqrt (5 / 4 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hEPos : 0 < EPos := by
    rw [show EPos = zeroVortCoulombEnergy nTilde 1 0 1 1 from rfl,
      zeroVortCoulombEnergy_def, hdisc, hden]
    exact div_pos (by linarith) (by norm_num)
  have hENeg : ENeg < 0 := by
    rw [show ENeg = zeroVortCoulombEnergy nTilde 1 0 1 (-1) from rfl,
      zeroVortCoulombEnergy_def, hdisc, hden]
    exact div_neg_of_neg_of_pos (by linarith) (by norm_num)
  have hnT : nTilde = ((0 : ℕ) : ℝ) + 0 + 1 / 2 := by dsimp [nTilde]; norm_num
  refine ⟨by linarith, ?_, by linarith, ?_⟩
  · change IntegrableOn (fun r : ℝ ↦
        zeroVortCoulombRadialEigenfun ((0 + 2 * 1 * EPos) / (2 * nTilde)) 0 0 r ^ 2) (Set.Ioi 0)
    rw [hnT]
    exact (zeroVortCoulombEnergy_bound_state_iff 0 1 EPos le_rfl 0).mpr (by linarith)
  · intro hint
    change IntegrableOn (fun r : ℝ ↦
        zeroVortCoulombRadialEigenfun ((0 + 2 * 1 * ENeg) / (2 * nTilde)) 0 0 r ^ 2) (Set.Ioi 0)
      at hint
    rw [hnT] at hint
    linarith [(zeroVortCoulombEnergy_bound_state_iff 0 1 ENeg le_rfl 0).mp hint]

/-- Magnetic degeneracy lifting (`Eq. \eqref{Lambdas}` and Remark 2):
at `B̃ = 0`, `\Lambda_2` and the energy `E(\ell)` are invariant under `\ell \mapsto -\ell`; when
`B̃ ≠ 0`, `\ell ≠ 0`, `\alpha ≠ 0`, `\Lambda_2(\ell) - \Lambda_2(-\ell) = 4 (\ell/\alpha) B̃ ≠ 0`,
lifting the energy degeneracy (e.g. whenever `\beta = \beta_2 = 0` and `\beta_1 ≠ 0`). -/
theorem zeroVortCoulombEnergy_degeneracy_lift (nTilde Λ₁ m ℓ α BTilde β β₁ β₂ s : ℝ) :
    (zeroVortLambda2 m (ℓ / α) 0 β β₂ = zeroVortLambda2 m (-ℓ / α) 0 β β₂ ∧
      zeroVortCoulombEnergy nTilde Λ₁ (zeroVortLambda2 m (ℓ / α) 0 β β₂) β₁ s =
        zeroVortCoulombEnergy nTilde Λ₁ (zeroVortLambda2 m (-ℓ / α) 0 β β₂) β₁ s) ∧
    (ℓ ≠ 0 → α ≠ 0 → BTilde ≠ 0 →
      zeroVortLambda2 m (ℓ / α) BTilde β β₂ - zeroVortLambda2 m (-ℓ / α) BTilde β β₂ =
        4 * (ℓ / α) * BTilde ∧
      zeroVortLambda2 m (ℓ / α) BTilde β β₂ ≠ zeroVortLambda2 m (-ℓ / α) BTilde β β₂) ∧
    (ℓ ≠ 0 → α ≠ 0 → BTilde ≠ 0 → β₁ ≠ 0 →
      zeroVortCoulombEnergy nTilde Λ₁ (zeroVortLambda2 m (ℓ / α) BTilde 0 0) β₁ s ≠
        zeroVortCoulombEnergy nTilde Λ₁ (zeroVortLambda2 m (-ℓ / α) BTilde 0 0) β₁ s) := by
  refine ⟨⟨?_, ?_⟩, fun hℓ hα hB ↦ ⟨?_, ?_⟩, fun hℓ hα hB hβ1 heq ↦ ?_⟩
  · simp [zeroVortLambda2_def]
  · simp [zeroVortLambda2_def]
  · rw [zeroVortLambda2_def, zeroVortLambda2_def]; ring
  · rw [← sub_ne_zero, zeroVortLambda2_def, zeroVortLambda2_def]
    have hdiff : -β - 2 * m * β₂ + 2 * (ℓ / α) * BTilde -
        (-β - 2 * m * β₂ + 2 * (-ℓ / α) * BTilde) = 4 * (ℓ / α) * BTilde := by ring
    rw [hdiff]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (div_ne_zero hℓ hα)) hB
  · have hL2_neg : zeroVortLambda2 m (-ℓ / α) BTilde 0 0 =
        -zeroVortLambda2 m (ℓ / α) BTilde 0 0 := by
      simp [zeroVortLambda2_def]; ring
    rw [zeroVortCoulombEnergy_def, zeroVortCoulombEnergy_def, hL2_neg, neg_sq] at heq
    have hden : 2 * (nTilde ^ 2 + β₁ ^ 2) ≠ 0 := by
      intro h0
      have : nTilde ^ 2 + β₁ ^ 2 = 0 := by linarith
      have hβ0 : β₁ ^ 2 = 0 := by nlinarith [sq_nonneg nTilde, sq_nonneg β₁]
      exact hβ1 (sq_eq_zero_iff.mp hβ0)
    have hnum := (div_left_inj₀ hden).mp heq
    have hΛ2_eq : zeroVortLambda2 m (ℓ / α) BTilde 0 0 = 0 := by
      have hsub : 2 * β₁ * zeroVortLambda2 m (ℓ / α) BTilde 0 0 = 0 := by
        linear_combination -hnum
      exact (mul_eq_zero.mp hsub).resolve_left (mul_ne_zero two_ne_zero hβ1)
    simp only [zeroVortLambda2_def, neg_zero, mul_zero, sub_zero, zero_add] at hΛ2_eq
    exact (mul_ne_zero (mul_ne_zero two_ne_zero (div_ne_zero hℓ hα)) hB) hΛ2_eq

/-! ### 4. Section 4.4 Quasi-Free PDM KG-Oscillator (`Eqs. (50)–(56)`) & Errata #6–7 -/

/-- Effective spectral parameter
`\tilde{\varepsilon} = E² - 2 \tilde{\ell} \Omega E - 2 E \xi - (m² + k_z²)`
for the quasi-free PDM Klein–Gordon oscillator (`Eq. \eqref{PDM HO1 parameters}`). -/
def quasiFreeEpsTilde (E kz m ℓ α Ω ξ : ℝ) : ℝ :=
  E ^ 2 - 2 * (ℓ / α) * Ω * E - 2 * E * ξ - (m ^ 2 + kz ^ 2)

theorem quasiFreeEpsTilde_def (E kz m ℓ α Ω ξ : ℝ) :
    quasiFreeEpsTilde E kz m ℓ α Ω ξ =
      E ^ 2 - 2 * (ℓ / α) * Ω * E - 2 * E * ξ - (m ^ 2 + kz ^ 2) := by rfl

/-- Separation of the 4D covariant PDM Klein–Gordon PDE on `srOpen` for the quasi-free PDM
oscillator (`f(r) = \exp(2 \xi E r²)`, `V = S = A = 0`) to the 2D radial harmonic oscillator ODE
(`Eq. \eqref{PDM HO1}` with the repaired `-(\tilde{\ell}² - 1/4) / r²` centrifugal sign). -/
theorem pdmKleinGordon_quasiFreeOsc_iff_radialODE
    {α Ω e ℓ kz E m ξ : ℝ} (hα : α ≠ 0) {R : ℝ → ℝ} {x : Fin 4 → ℝ} (hx : x ∈ srOpen)
    (hR : ContDiffAt ℝ 2 R (x 1)) :
    pdmKleinGordonOp (srInvMetric α Ω) (fun y ↦ α * y 1) e 0
        (fun t ↦ Real.exp (2 * ξ * E * t ^ 2)) 1 (-1) (pdmRadialAnsatz ℓ kz E R) x =
        (m : ℂ) ^ 2 * pdmRadialAnsatz ℓ kz E R x ↔
      deriv (deriv R) (x 1) +
        (-(((ℓ / α) ^ 2 - 1 / 4) / (x 1) ^ 2) - E ^ 2 * (Ω ^ 2 + ξ ^ 2) * (x 1) ^ 2 +
          quasiFreeEpsTilde E kz m ℓ α Ω ξ) * R (x 1) = 0 := by
  have hr : 0 < x 1 := mem_srOpen_iff.mp hx
  have hf : ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.exp (2 * ξ * E * t ^ 2)) (x 1) :=
    (Real.contDiff_exp.comp
      ((contDiff_const (c := 2 * ξ * E)).mul (contDiff_id.pow 2))).contDiffAt.of_le le_top
  have hS0 : (((m + (0 : ℝ)) ^ 2 : ℝ) : ℂ) = (m : ℂ) ^ 2 := by push_cast; ring
  rw [← hS0, pdmKleinGordon_sep_iff_radialEq (V := fun _ ↦ 0) (Aφ := fun _ ↦ 0)
      (S := fun _ ↦ 0) hα hx (differentiableAt_const 0) (differentiableAt_const 0)
      (fun _ _ ↦ by simp) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      hf (Real.exp_pos _) hR,
    pdmEffPotential_exp_two_mul_sq ξ E hr, quasiFreeEpsTilde_def]
  have heq : 1 / (4 * (x 1) ^ 2) + (E + 0) ^ 2 -
        (Ω * x 1 * (E + 0) + (ℓ - e * 0) / (α * x 1)) ^ 2 -
        (E ^ 2 * ξ ^ 2 * (x 1) ^ 2 + 2 * E * ξ) - kz ^ 2 - (m + 0) ^ 2 =
      -(((ℓ / α) ^ 2 - 1 / 4) / (x 1) ^ 2) - E ^ 2 * (Ω ^ 2 + ξ ^ 2) * (x 1) ^ 2 +
        (E ^ 2 - 2 * (ℓ / α) * Ω * E - 2 * E * ξ - (m ^ 2 + kz ^ 2)) := by
    field_simp [hα, hr.ne']; ring
  rw [heq]

/-- **Erratum #6 Disproof (`Eq. \eqref{PDM HO1}`)**:
Eq. (52) literally prints `+ (\tilde{\ell}² - 1/4) / r²` instead of
`- (\tilde{\ell}² - 1/4) / r²`. For `ℓ = 0, α = 1, Ω = 1, ξ = 0, m = 1, kz = 0`, at the
ground-state energy `E = 1 + √2`, `R = srOscRadialEigenfun E 0 0` solves the 4D covariant PDM-KG
PDE and the repaired radial ODE, whereas the literal Eq. (52) expression has nonzero residual
`-(1/2)/r² * R(r) ≠ 0` at `r = 1`. -/
theorem quasiFreeOsc_literal_centrifugal_sign_disproof :
    (∀ R : ℝ → ℝ, ∀ ℓ α E Ω ξ kz m r : ℝ, r ≠ 0 →
      (deriv (deriv R) r +
        (((ℓ / α) ^ 2 - 1 / 4) / r ^ 2 - E ^ 2 * (Ω ^ 2 + ξ ^ 2) * r ^ 2 +
          quasiFreeEpsTilde E kz m ℓ α Ω ξ) * R r) -
      (deriv (deriv R) r +
        (-(((ℓ / α) ^ 2 - 1 / 4) / r ^ 2) - E ^ 2 * (Ω ^ 2 + ξ ^ 2) * r ^ 2 +
          quasiFreeEpsTilde E kz m ℓ α Ω ξ) * R r) =
        2 * ((ℓ / α) ^ 2 - 1 / 4) / r ^ 2 * R r) ∧
    (let E : ℝ := 1 + Real.sqrt 2;
     let R : ℝ → ℝ := srOscRadialEigenfun E 0 0;
     let x := srCoordPt 0 1 0 0;
     pdmKleinGordonOp (srInvMetric 1 1) (fun y ↦ 1 * y 1) 0 0
         (fun t ↦ Real.exp (2 * 0 * E * t ^ 2)) 1 (-1) (pdmRadialAnsatz 0 0 E R) x =
       (1 : ℂ) ^ 2 * pdmRadialAnsatz 0 0 E R x ∧
     deriv (deriv R) 1 + (((0 / 1 : ℝ) ^ 2 - 1 / 4) / 1 ^ 2 -
       E ^ 2 * (1 ^ 2 + 0 ^ 2) * 1 ^ 2 + quasiFreeEpsTilde E 0 1 0 1 1 0) * R 1 =
         -(1 / 2 : ℝ) * R 1 ∧
     deriv (deriv R) 1 + (((0 / 1 : ℝ) ^ 2 - 1 / 4) / 1 ^ 2 -
       E ^ 2 * (1 ^ 2 + 0 ^ 2) * 1 ^ 2 + quasiFreeEpsTilde E 0 1 0 1 1 0) * R 1 ≠ 0) := by
  refine ⟨fun R ℓ α E Ω ξ kz m r hr ↦ by field_simp [hr]; ring, ?_⟩
  dsimp only
  set E : ℝ := 1 + Real.sqrt 2
  set R : ℝ → ℝ := srOscRadialEigenfun E 0 0
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hE_pos : 0 < E := by linarith
  have hode : deriv (deriv R) 1 +
      (-(((0 / 1 : ℝ) ^ 2 - 1 / 4) / 1 ^ 2) - E ^ 2 * (1 ^ 2 + 0 ^ 2) * 1 ^ 2 +
        quasiFreeEpsTilde E 0 1 0 1 1 0) * R 1 = 0 := by
    have hlag := ODE.laguerreSturmFunction_ode E 0 0 (one_pos : (0 : ℝ) < 1)
    have hE2 : E ^ 2 = 3 + 2 * Real.sqrt 2 := by
      dsimp only [E]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have heps : quasiFreeEpsTilde E 0 1 0 1 1 0 = 2 * E := by
      rw [quasiFreeEpsTilde_def]; dsimp only [E] at hE2 ⊢; linarith
    have hR_eq : R = ODE.laguerreSturmFunction E 0 0 := by
      ext r; simp [R, srOscRadialEigenfun_def]
    rw [heps, hR_eq]
    linear_combination -hlag
  have hpde : pdmKleinGordonOp (srInvMetric 1 1) (fun y ↦ 1 * y 1) 0 0
      (fun t ↦ Real.exp (2 * 0 * E * t ^ 2)) 1 (-1) (pdmRadialAnsatz 0 0 E R)
      (srCoordPt 0 1 0 0) = (1 : ℂ) ^ 2 * pdmRadialAnsatz 0 0 E R (srCoordPt 0 1 0 0) := by
    have hcd : ContDiffAt ℝ 2 R (srCoordPt 0 1 0 0 1) := by
      simpa only [srCoordPt_one] using contDiffAt_srOscRadialEigenfun E 0 0 one_pos
    have h1c : (1 : ℂ) ^ 2 = ((1 : ℝ) : ℂ) ^ 2 := by simp
    rw [h1c, pdmKleinGordon_quasiFreeOsc_iff_radialODE (e := 0) one_ne_zero
      (mem_srOpen_iff.mpr (by simp : (0 : ℝ) < srCoordPt 0 1 0 0 1)) hcd]
    simpa only [srCoordPt_one] using hode
  have hR1_pos : 0 < R 1 := by
    simp only [R, srOscRadialEigenfun_def, abs_zero, ODE.laguerreSturmFunction_def,
      Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, Real.Gamma_one, div_one,
      mul_one, one_div, Polynomial.genLaguerre_zero, Polynomial.eval_one, Real.one_rpow]
    have hc : 0 < Real.sqrt (2 * E ^ (1 + 0 : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    exact mul_pos hc (Real.exp_pos _)
  have hres : deriv (deriv R) 1 + (((0 / 1 : ℝ) ^ 2 - 1 / 4) / 1 ^ 2 -
      E ^ 2 * (1 ^ 2 + 0 ^ 2) * 1 ^ 2 + quasiFreeEpsTilde E 0 1 0 1 1 0) * R 1 =
      -(1 / 2 : ℝ) * R 1 := by
    linear_combination hode
  refine ⟨hpde, hres, ?_⟩
  rw [hres]; exact mul_ne_zero (by norm_num) hR1_pos.ne'

/-- Literal Eq. (56) parameter `\tilde\gamma_{\text{lit}} = \tilde\ell \Omega + \xi +`
`(\Omega² + \xi²) (2 n_r + |\tilde\ell| + 1)` (missing the square root on `\Omega² + \xi²`). -/
def quasiFreeGammaLit (nr : ℕ) (ℓ α Ω ξ : ℝ) : ℝ :=
  (ℓ / α) * Ω + ξ + (Ω ^ 2 + ξ ^ 2) * (2 * (nr : ℝ) + |ℓ / α| + 1)

theorem quasiFreeGammaLit_def (nr : ℕ) (ℓ α Ω ξ : ℝ) :
    quasiFreeGammaLit nr ℓ α Ω ξ =
      (ℓ / α) * Ω + ξ + (Ω ^ 2 + ξ ^ 2) * (2 * (nr : ℝ) + |ℓ / α| + 1) := by rfl

/-- Literal Eq. (56) energy formula (`\tilde\gamma_{\text{lit}} + s \sqrt{\dots}`). -/
def quasiFreeEnergyLit (nr : ℕ) (ℓ α Ω m kz ξ s : ℝ) : ℝ :=
  let g := quasiFreeGammaLit nr ℓ α Ω ξ
  g + s * Real.sqrt (g ^ 2 + m ^ 2 + kz ^ 2)

theorem quasiFreeEnergyLit_def (nr : ℕ) (ℓ α Ω m kz ξ s : ℝ) :
    quasiFreeEnergyLit nr ℓ α Ω m kz ξ s =
      let g := quasiFreeGammaLit nr ℓ α Ω ξ
      g + s * Real.sqrt (g ^ 2 + m ^ 2 + kz ^ 2) := by rfl

/-- Repaired parameter `\tilde\gamma` with `\sqrt{\Omega² + \xi²}` and normalizability sign
(`+1` for `posBranch = true`, `-1` for `posBranch = false`). -/
def quasiFreeGammaSharp (nr : ℕ) (ℓ α Ω ξ : ℝ) (posBranch : Bool) : ℝ :=
  if posBranch then
    (ℓ / α) * Ω + ξ + Real.sqrt (Ω ^ 2 + ξ ^ 2) * (2 * (nr : ℝ) + |ℓ / α| + 1)
  else
    (ℓ / α) * Ω + ξ - Real.sqrt (Ω ^ 2 + ξ ^ 2) * (2 * (nr : ℝ) + |ℓ / α| + 1)

theorem quasiFreeGammaSharp_def (nr : ℕ) (ℓ α Ω ξ : ℝ) (posBranch : Bool) :
    quasiFreeGammaSharp nr ℓ α Ω ξ posBranch =
      if posBranch then
        (ℓ / α) * Ω + ξ + Real.sqrt (Ω ^ 2 + ξ ^ 2) * (2 * (nr : ℝ) + |ℓ / α| + 1)
      else
        (ℓ / α) * Ω + ξ - Real.sqrt (Ω ^ 2 + ξ ^ 2) * (2 * (nr : ℝ) + |ℓ / α| + 1) := by rfl

@[simp] theorem quasiFreeGammaSharp_true (nr : ℕ) (ℓ α Ω ξ : ℝ) :
    quasiFreeGammaSharp nr ℓ α Ω ξ true =
      (ℓ / α) * Ω + ξ + Real.sqrt (Ω ^ 2 + ξ ^ 2) * (2 * (nr : ℝ) + |ℓ / α| + 1) := by rfl

@[simp] theorem quasiFreeGammaSharp_false (nr : ℕ) (ℓ α Ω ξ : ℝ) :
    quasiFreeGammaSharp nr ℓ α Ω ξ false =
      (ℓ / α) * Ω + ξ - Real.sqrt (Ω ^ 2 + ξ ^ 2) * (2 * (nr : ℝ) + |ℓ / α| + 1) := by rfl

/-- Repaired normalizable quasi-free PDM oscillator energy spectrum
(`Eq. \eqref{PDM quasi HO energies}` repaired with `\sqrt{\Omega² + \xi²}` and
`\tilde\Omega = |E| \sqrt{\Omega² + \xi²} > 0`). -/
def quasiFreeEnergySharp (nr : ℕ) (ℓ α Ω m kz ξ : ℝ) (posBranch : Bool) : ℝ :=
  let g := quasiFreeGammaSharp nr ℓ α Ω ξ posBranch
  if posBranch then g + Real.sqrt (g ^ 2 + m ^ 2 + kz ^ 2)
  else g - Real.sqrt (g ^ 2 + m ^ 2 + kz ^ 2)

theorem quasiFreeEnergySharp_def (nr : ℕ) (ℓ α Ω m kz ξ : ℝ) (posBranch : Bool) :
    quasiFreeEnergySharp nr ℓ α Ω m kz ξ posBranch =
      let g := quasiFreeGammaSharp nr ℓ α Ω ξ posBranch
      if posBranch then g + Real.sqrt (g ^ 2 + m ^ 2 + kz ^ 2)
      else g - Real.sqrt (g ^ 2 + m ^ 2 + kz ^ 2) := by rfl

@[simp] theorem quasiFreeEnergySharp_true (nr : ℕ) (ℓ α Ω m kz ξ : ℝ) :
    quasiFreeEnergySharp nr ℓ α Ω m kz ξ true =
      let g := quasiFreeGammaSharp nr ℓ α Ω ξ true
      g + Real.sqrt (g ^ 2 + m ^ 2 + kz ^ 2) := by rfl

@[simp] theorem quasiFreeEnergySharp_false (nr : ℕ) (ℓ α Ω m kz ξ : ℝ) :
    quasiFreeEnergySharp nr ℓ α Ω m kz ξ false =
      let g := quasiFreeGammaSharp nr ℓ α Ω ξ false
      g - Real.sqrt (g ^ 2 + m ^ 2 + kz ^ 2) := by rfl

/-- **Erratum #7 Disproof (`Eq. \eqref{PDM quasi HO energies}`)**:
At `n_r = 0, ℓ = 0, α = 1, Ω = 2, ξ = 0, m = 1, k_z = 0`, the literal Eq. (56) energy fails the
true quantization identity for both `s = 1` (`4 + √17`) and `s = -1` (`4 - √17`), and `s = -1`
yields a negative naive frequency `\tilde\Omega = E \sqrt{\Omega² + \xi²} < 0` whose Gaussian mode
is non-`L²`. -/
theorem quasiFreeEnergyLit_fails_quantization_disproof :
    let EPos := quasiFreeEnergyLit 0 0 1 2 1 0 0 1
    let ENeg := quasiFreeEnergyLit 0 0 1 2 1 0 0 (-1)
    let ωNeg := ENeg * Real.sqrt (2 ^ 2 + 0 ^ 2)
    EPos = 4 + Real.sqrt 17 ∧
      quasiFreeEpsTilde EPos 0 1 0 1 2 0 ≠
        2 * (|EPos| * Real.sqrt (2 ^ 2 + 0 ^ 2)) * (2 * (0 : ℕ) + |0 / 1| + 1) ∧
      ENeg = 4 - Real.sqrt 17 ∧
      quasiFreeEpsTilde ENeg 0 1 0 1 2 0 ≠
        2 * (ENeg * Real.sqrt (2 ^ 2 + 0 ^ 2)) * (2 * (0 : ℕ) + |0 / 1| + 1) ∧
      ωNeg < 0 ∧
      ¬ IntegrableOn (fun r : ℝ ↦ (r ^ (1 / 2 : ℝ) * Real.exp (-(1 / 2) * ωNeg * r ^ 2)) ^ 2)
        (Set.Ioi 0) := by
  dsimp only
  have hEPos : quasiFreeEnergyLit 0 0 1 2 1 0 0 1 = 4 + Real.sqrt 17 := by
    rw [quasiFreeEnergyLit_def, quasiFreeGammaLit_def]; norm_num
  have hENeg : quasiFreeEnergyLit 0 0 1 2 1 0 0 (-1) = 4 - Real.sqrt 17 := by
    rw [quasiFreeEnergyLit_def, quasiFreeGammaLit_def]; norm_num; ring
  have hsq17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hgt4 : (4 : ℝ) < Real.sqrt 17 := by nlinarith [Real.sqrt_nonneg 17]
  have hsqrt4 : Real.sqrt ((2 : ℝ) ^ 2 + 0 ^ 2) = 2 := by
    rw [show (2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hωNeg : quasiFreeEnergyLit 0 0 1 2 1 0 0 (-1) * Real.sqrt (2 ^ 2 + 0 ^ 2) < 0 := by
    rw [hENeg, hsqrt4]; linarith
  refine ⟨hEPos, ?_, hENeg, ?_, hωNeg, not_integrableOn_exp_pos_r_sq_Ioi hωNeg (1 / 2)⟩
  · rw [quasiFreeEpsTilde_def, hEPos, hsqrt4, abs_of_pos (by linarith)]
    simp only [zero_div, mul_zero, zero_mul, sub_zero, add_zero, abs_zero, Nat.cast_zero]
    intro heq
    have hdiff : (4 + Real.sqrt 17) ^ 2 - (1 ^ 2 + 0 ^ 2) -
        2 * ((4 + Real.sqrt 17) * 2) * 1 = 4 * (4 + Real.sqrt 17) := by linear_combination hsq17
    linarith [hdiff]
  · rw [quasiFreeEpsTilde_def, hENeg, hsqrt4]
    simp only [zero_div, mul_zero, zero_mul, sub_zero, add_zero, abs_zero, Nat.cast_zero]
    intro heq
    have hdiff : (4 - Real.sqrt 17) ^ 2 - (1 ^ 2 + 0 ^ 2) -
        2 * ((4 - Real.sqrt 17) * 2) * 1 = 4 * (4 - Real.sqrt 17) := by linear_combination hsq17
    linarith [hdiff]

/-- Nonnegativity of the `posBranch = true` sharp quasi-free energy. -/
theorem quasiFreeEnergySharp_nonneg_of_true (nr : ℕ) (ℓ α Ω m kz ξ : ℝ) :
    0 ≤ quasiFreeEnergySharp nr ℓ α Ω m kz ξ true := by
  rw [quasiFreeEnergySharp_true]
  set g := quasiFreeGammaSharp nr ℓ α Ω ξ true
  have hle : |g| ≤ Real.sqrt (g ^ 2 + m ^ 2 + kz ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg m, sq_nonneg kz])
  linarith [neg_le_abs g]

/-- Nonpositivity of the `posBranch = false` sharp quasi-free energy. -/
theorem quasiFreeEnergySharp_nonpos_of_false (nr : ℕ) (ℓ α Ω m kz ξ : ℝ) :
    quasiFreeEnergySharp nr ℓ α Ω m kz ξ false ≤ 0 := by
  rw [quasiFreeEnergySharp_false]
  set g := quasiFreeGammaSharp nr ℓ α Ω ξ false
  have hle : |g| ≤ Real.sqrt (g ^ 2 + m ^ 2 + kz ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg m, sq_nonneg kz])
  linarith [le_abs_self g]

/-- The repaired sharp spectrum solves the normalizable quantization condition
`\tilde\varepsilon = 2 |E| \sqrt{\Omega² + \xi²} (2 n_r + |\tilde\ell| + 1)` on both branches. -/
theorem quasiFreeEnergySharp_quantization (nr : ℕ) (ℓ α Ω m kz ξ : ℝ) (posBranch : Bool) :
    quasiFreeEpsTilde (quasiFreeEnergySharp nr ℓ α Ω m kz ξ posBranch) kz m ℓ α Ω ξ =
      2 * (|quasiFreeEnergySharp nr ℓ α Ω m kz ξ posBranch| * Real.sqrt (Ω ^ 2 + ξ ^ 2)) *
        (2 * (nr : ℝ) + |ℓ / α| + 1) := by
  cases posBranch
  · set g := quasiFreeGammaSharp nr ℓ α Ω ξ false
    set d := Real.sqrt (g ^ 2 + m ^ 2 + kz ^ 2)
    have hE : quasiFreeEnergySharp nr ℓ α Ω m kz ξ false = g - d := by simp [g, d]
    have habs : |g - d| = -(g - d) :=
      abs_of_nonpos (by simpa [hE] using quasiFreeEnergySharp_nonpos_of_false nr ℓ α Ω m kz ξ)
    have hg : g = (ℓ / α) * Ω + ξ - Real.sqrt (Ω ^ 2 + ξ ^ 2) * (2 * (nr : ℝ) + |ℓ / α| + 1) := by
      simp [g]
    have hsq : d ^ 2 = g ^ 2 + m ^ 2 + kz ^ 2 := Real.sq_sqrt (by positivity)
    rw [quasiFreeEpsTilde_def, hE, habs]
    linear_combination hsq + 2 * (g - d) * hg
  · set g := quasiFreeGammaSharp nr ℓ α Ω ξ true
    set d := Real.sqrt (g ^ 2 + m ^ 2 + kz ^ 2)
    have hE : quasiFreeEnergySharp nr ℓ α Ω m kz ξ true = g + d := by simp [g, d]
    have habs : |g + d| = g + d :=
      abs_of_nonneg (by simpa [hE] using quasiFreeEnergySharp_nonneg_of_true nr ℓ α Ω m kz ξ)
    have hg : g = (ℓ / α) * Ω + ξ + Real.sqrt (Ω ^ 2 + ξ ^ 2) * (2 * (nr : ℝ) + |ℓ / α| + 1) := by
      simp [g]
    have hsq : d ^ 2 = g ^ 2 + m ^ 2 + kz ^ 2 := Real.sq_sqrt (by positivity)
    rw [quasiFreeEpsTilde_def, hE, habs]
    linear_combination hsq + 2 * (g + d) * hg

/-- Strict positivity of the radial frequency `\tilde\Omega = |E| \sqrt{\Omega² + \xi²} > 0`
for the sharp quasi-free PDM oscillator spectrum whenever `\Omega² + \xi² ≠ 0` and the branch does
not hit the zero-energy threshold (`m = k_z = \Omega = n_r = \ell = 0` with `\xi \le 0` on `+` or
`\xi \ge 0` on `-`). -/
theorem quasiFreeEnergySharp_freq_pos (nr : ℕ) (ℓ α : ℝ) {Ω m kz ξ : ℝ}
    (hΩξ : Ω ^ 2 + ξ ^ 2 ≠ 0) (posBranch : Bool)
    (hbranch : m ≠ 0 ∨ kz ≠ 0 ∨ Ω ≠ 0 ∨ (if posBranch then 0 < ξ else ξ < 0)) :
    0 < |quasiFreeEnergySharp nr ℓ α Ω m kz ξ posBranch| * Real.sqrt (Ω ^ 2 + ξ ^ 2) := by
  set R := Real.sqrt (Ω ^ 2 + ξ ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hΩξ.symm)
  have hOm_le : |Ω| ≤ R := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ξ])
  have hXi_le : |ξ| ≤ R := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg Ω])
  have hlOm : |(ℓ / α) * Ω| ≤ |ℓ / α| * R := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hOm_le (abs_nonneg _)
  have hXi_lt_of_Ω : Ω ≠ 0 → |ξ| < R := fun hΩ ↦ by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_ne_zero hΩ])
  have hE_ne : quasiFreeEnergySharp nr ℓ α Ω m kz ξ posBranch ≠ 0 := by
    cases posBranch
    · simp only [Bool.false_eq_true, ↓reduceIte] at hbranch
      rw [quasiFreeEnergySharp_false]
      set g := quasiFreeGammaSharp nr ℓ α Ω ξ false
      have hg_eq : g = (ℓ / α) * Ω + ξ - R * (2 * (nr : ℝ) + |ℓ / α| + 1) := by simp [g, R]
      have hg_nonpos : g ≤ 0 := by
        rw [hg_eq]
        nlinarith [(abs_le.mp hlOm).2, (abs_le.mp hXi_le).2, Nat.cast_nonneg (α := ℝ) nr]
      rcases hbranch with hm | hkz | hΩ | hξ
      · have hlt : |g| < Real.sqrt (g ^ 2 + m ^ 2 + kz ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_ne_zero hm, sq_nonneg kz])
        linarith [le_abs_self g]
      · have hlt : |g| < Real.sqrt (g ^ 2 + m ^ 2 + kz ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_ne_zero hkz, sq_nonneg m])
        linarith [le_abs_self g]
      · have hg_neg : g < 0 := by
          rw [hg_eq]
          nlinarith [(abs_le.mp hlOm).2, (abs_lt.mp (hXi_lt_of_Ω hΩ)).2,
            Nat.cast_nonneg (α := ℝ) nr]
        linarith [Real.sqrt_nonneg (g ^ 2 + m ^ 2 + kz ^ 2)]
      · have hg_neg : g < 0 := by
          rw [hg_eq]
          nlinarith [(abs_le.mp hlOm).2, Nat.cast_nonneg (α := ℝ) nr]
        linarith [Real.sqrt_nonneg (g ^ 2 + m ^ 2 + kz ^ 2)]
    · simp only [↓reduceIte] at hbranch
      rw [quasiFreeEnergySharp_true]
      set g := quasiFreeGammaSharp nr ℓ α Ω ξ true
      have hg_eq : g = (ℓ / α) * Ω + ξ + R * (2 * (nr : ℝ) + |ℓ / α| + 1) := by simp [g, R]
      have hg_nonneg : 0 ≤ g := by
        rw [hg_eq]
        nlinarith [(abs_le.mp hlOm).1, (abs_le.mp hXi_le).1, Nat.cast_nonneg (α := ℝ) nr]
      rcases hbranch with hm | hkz | hΩ | hξ
      · have hlt : |g| < Real.sqrt (g ^ 2 + m ^ 2 + kz ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_ne_zero hm, sq_nonneg kz])
        linarith [neg_le_abs g]
      · have hlt : |g| < Real.sqrt (g ^ 2 + m ^ 2 + kz ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_ne_zero hkz, sq_nonneg m])
        linarith [neg_le_abs g]
      · have hg_pos : 0 < g := by
          rw [hg_eq]
          nlinarith [(abs_le.mp hlOm).1, (abs_lt.mp (hXi_lt_of_Ω hΩ)).1,
            Nat.cast_nonneg (α := ℝ) nr]
        linarith [Real.sqrt_nonneg (g ^ 2 + m ^ 2 + kz ^ 2)]
      · have hg_pos : 0 < g := by
          rw [hg_eq]
          nlinarith [(abs_le.mp hlOm).1, Nat.cast_nonneg (α := ℝ) nr]
        linarith [Real.sqrt_nonneg (g ^ 2 + m ^ 2 + kz ^ 2)]
  exact mul_pos (abs_pos.mpr hE_ne) hR_pos

/-- Full 4D covariant PDM Klein–Gordon PDE solvability and unit `L²((0, ∞))` radial normalization
for the repaired quasi-free PDM oscillator spectrum (`srOscRadialEigenfun`). -/
theorem quasiFreeEnergySharp_solves_and_norm (nr : ℕ) (ℓ α Ω m kz ξ : ℝ) (hα : α ≠ 0)
    (hΩξ : Ω ^ 2 + ξ ^ 2 ≠ 0) (posBranch : Bool)
    (hbranch : m ≠ 0 ∨ kz ≠ 0 ∨ Ω ≠ 0 ∨ (if posBranch then 0 < ξ else ξ < 0)) :
    let E := quasiFreeEnergySharp nr ℓ α Ω m kz ξ posBranch
    let ω := |E| * Real.sqrt (Ω ^ 2 + ξ ^ 2)
    0 < ω ∧
      (∫ r in Set.Ioi (0 : ℝ), srOscRadialEigenfun ω (ℓ / α) nr r ^ 2 = 1) ∧
      ∀ {x : Fin 4 → ℝ}, x ∈ srOpen →
        pdmKleinGordonOp (srInvMetric α Ω) (fun y ↦ α * y 1) 0 0
            (fun t ↦ Real.exp (2 * ξ * E * t ^ 2)) 1 (-1)
            (pdmRadialAnsatz ℓ kz E (srOscRadialEigenfun ω (ℓ / α) nr)) x =
          (m : ℂ) ^ 2 * pdmRadialAnsatz ℓ kz E (srOscRadialEigenfun ω (ℓ / α) nr) x := by
  dsimp only
  set E := quasiFreeEnergySharp nr ℓ α Ω m kz ξ posBranch
  set ω := |E| * Real.sqrt (Ω ^ 2 + ξ ^ 2)
  have hωpos := quasiFreeEnergySharp_freq_pos nr ℓ α hΩξ posBranch hbranch
  refine ⟨hωpos, srOscRadialEigenfun_norm_sq_eq_one hωpos (ℓ / α) nr, ?_⟩
  intro x hx
  have hr : 0 < x 1 := mem_srOpen_iff.mp hx
  rw [pdmKleinGordon_quasiFreeOsc_iff_radialODE hα hx
    (contDiffAt_srOscRadialEigenfun ω (ℓ / α) nr hr)]
  have hode := ODE.laguerreSturmFunction_ode ω |ℓ / α| nr hr
  have hωsq : ω ^ 2 = E ^ 2 * (Ω ^ 2 + ξ ^ 2) := by
    dsimp only [ω]
    rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
  have hR_eq : srOscRadialEigenfun ω (ℓ / α) nr = ODE.laguerreSturmFunction ω |ℓ / α| nr :=
    funext (srOscRadialEigenfun_def ω (ℓ / α) nr)
  rw [sq_abs] at hode
  rw [hR_eq, quasiFreeEnergySharp_quantization nr ℓ α Ω m kz ξ posBranch, ← hωsq]
  linear_combination -hode

/-- Exact collapse of `quasiFreeEnergySharp` to Section 2's `srOscEnergySharp` when `\xi = 0`. -/
theorem quasiFreeEnergySharp_zero_xi (nr : ℕ) (ℓ α Ω m kz : ℝ) (posBranch : Bool) :
    quasiFreeEnergySharp nr ℓ α Ω m kz 0 posBranch =
      srOscEnergySharp nr ℓ α Ω m kz posBranch := by
  cases posBranch
  · rw [quasiFreeEnergySharp_false, quasiFreeGammaSharp_false, srOscEnergySharp_false]
    simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Real.sqrt_sq_eq_abs]
    ring_nf
  · rw [quasiFreeEnergySharp_true, quasiFreeGammaSharp_true, srOscEnergySharp_true]
    simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Real.sqrt_sq_eq_abs]
    ring_nf

/-- Zero-vorticity PDM bound states (`Remark 4`): even at `\Omega = 0`, any nonzero PDM
deformation parameter `\xi ≠ 0` produces genuine unit-`L²` bound-state solutions to the 4D
covariant PDM Klein–Gordon equation on `srOpen`. -/
theorem quasiFreeEnergySharp_zero_vorticity_bound_state (nr : ℕ) (ℓ α m kz ξ : ℝ)
    (hα : α ≠ 0) (hξ : ξ ≠ 0) (posBranch : Bool)
    (hbranch : m ≠ 0 ∨ kz ≠ 0 ∨ (if posBranch then 0 < ξ else ξ < 0)) :
    let E := quasiFreeEnergySharp nr ℓ α 0 m kz ξ posBranch
    let ω := |E| * |ξ|
    0 < ω ∧
      (∫ r in Set.Ioi (0 : ℝ), srOscRadialEigenfun ω (ℓ / α) nr r ^ 2 = 1) ∧
      ∀ {x : Fin 4 → ℝ}, x ∈ srOpen →
        pdmKleinGordonOp (srInvMetric α 0) (fun y ↦ α * y 1) 0 0
            (fun t ↦ Real.exp (2 * ξ * E * t ^ 2)) 1 (-1)
            (pdmRadialAnsatz ℓ kz E (srOscRadialEigenfun ω (ℓ / α) nr)) x =
          (m : ℂ) ^ 2 * pdmRadialAnsatz ℓ kz E (srOscRadialEigenfun ω (ℓ / α) nr) x := by
  have hΩξ : (0 : ℝ) ^ 2 + ξ ^ 2 ≠ 0 := by simpa using hξ
  have hbranch' : m ≠ 0 ∨ kz ≠ 0 ∨ (0 : ℝ) ≠ 0 ∨ (if posBranch then 0 < ξ else ξ < 0) := by
    rcases hbranch with hm | hkz | hxi
    · exact Or.inl hm
    · exact Or.inr (Or.inl hkz)
    · exact Or.inr (Or.inr (Or.inr hxi))
  have h := quasiFreeEnergySharp_solves_and_norm nr ℓ α 0 m kz ξ hα hΩξ posBranch hbranch'
  simpa only [zero_pow (by norm_num : 2 ≠ 0), zero_add, Real.sqrt_sq_eq_abs] using h

end Papers.arxiv_2204_13298

end
