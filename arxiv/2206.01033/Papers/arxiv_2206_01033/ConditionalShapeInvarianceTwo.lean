module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Quesne, "Quasi-exactly solvable
   extensions of the Kepler-Coulomb potential on the sphere", arXiv:2206.01033,
   https://arxiv.org/abs/2206.01033, DOI: https://doi.org/10.1016/j.aop.2023.169265. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_01033.DeformedSupersymmetry
public import Papers.arxiv_2206_01033.GeneratingFunctionHierarchy

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditionally Deformed Shape Invariance: Second QES Extension (`m = 2`)

Formalization under standard Lean axioms of the shared five-term deformed supersymmetry (DSUSY)
and damped-`L²` machinery, the conditionally deformed shape invariance (CDSI) derivation and exact
quasi-exactly solvable (QES) bound-state pair for the second (`m = 2`) extension of the
Kepler–Coulomb potential on the `d`-dimensional sphere, and its Section 4.1 generating-function
bridge from C. Quesne, *Quasi-exactly solvable extensions of the Kepler–Coulomb potential on the
sphere*, Annals of Physics **451** (2023), 169265 (`arXiv:2206.01033v3`), Section 3.2 and
Section 4.1.

## Main declarations

* **Five-term DSUSY calculus and damped-`L²` helpers**: `fiveTermSuperpotential`,
  `fiveTermSuperpotential_def`, `fiveTermState`, `fiveTermState_def`,
  `contDiffOn_fiveTermSuperpotential`, `dsusyPartnerPot₁_fiveTermSuperpotential`,
  `dsusyPartnerPot₂_fiveTermSuperpotential`, `dsusyOpNeg_fiveTermState`,
  `deformedSchrodingerOp_fiveTermState`, `deformedSchrodingerOp_fiveTermExcited`,
  `integrableOn_sq_dampedExpOne`, `integrableOn_sq_dampedExpTwo`, `exists_mem_Ioo_mul_ne_zero`.
* **Section 3.2 (`m = 2` CDSI derivation)**: `extTwoSuperpotentialAnsatz`,
  `extTwoSuperpotentialAnsatz_def`, `dsusyPartnerPot₁_extTwoSuperpotentialAnsatz`,
  `dsusyPartnerPot₂_extTwoSuperpotentialAnsatz`, `extTwoCDSIEnergy₀`, `extTwoCDSIEnergy₀_def`,
  `extTwoCDSIConstraint₁`, `extTwoCDSIConstraint₁_def`, `extTwoRiccatiSystem_iff`,
  `extTwoRiccatiSystem_kcEffectiveL_iff`, `dsusyPartnerPot₁_extTwoCDSI`, `extTwoCDSIGroundState`,
  `extTwoCDSIGroundState_def`, `dsusyOpNeg_extTwoCDSIGroundState`,
  `deformedSchrodingerOp_extTwoCDSIGroundState`, `integrableOn_sq_extTwoCDSIGroundState`,
  `dsusyOpNeg_extTwoCDSIGroundState_literal_ne_zero`, `extTwoPartnerCoeff`,
  `extTwoPartnerCoeff_def`, `dsusyPartnerPot₂_extTwoCDSI`, `extTwoCDSIEnergy₁`,
  `extTwoCDSIEnergy₁_def`, `extTwoCDSIConstraint₂`, `extTwoCDSIConstraint₂_def`,
  `extTwoSecondStepRiccatiSystem_iff`.
* **Section 3.2 (`m = 2` QES hierarchy)**: `extTwoCoeff`, `extTwoCoeff_def`,
  `extTwoCoeff_four_pos`, `extTwoCDSIConstraints_iff`, `extTwoSuperpotential₁`,
  `extTwoSuperpotential₁_def`, `extTwoSuperpotential₂`, `extTwoSuperpotential₂_def`,
  `extTwoEnergy₀`, `extTwoEnergy₀_def`, `extTwoEnergy₁`, `extTwoEnergy₁_def`,
  `extTwoGroundState`, `extTwoGroundState_def`, `extTwoPartnerGroundState`,
  `extTwoPartnerGroundState_def`, `extTwoExcitedState`, `extTwoExcitedState_def`,
  `dsusyPartnerPot₁_extTwoSuperpotential₁`, `dsusyPartnerPot₂_extTwoSuperpotential₁`,
  `extTwoEnergy₁_sub_extTwoEnergy₀`, `extTwoEnergy₀_lt_extTwoEnergy₁`,
  `dsusyOpNeg_extTwoGroundState`, `dsusyOpNeg_extTwoPartnerGroundState`,
  `extTwoPartnerSuperpotential_add_mul_partnerGroundState`, `dsusyOpPos_extTwoPartnerGroundState`,
  `deformedSchrodingerOp_extTwoGroundState`, `deformedSchrodingerOp_extTwoExcitedState`,
  `integrableOn_sq_extTwoGroundState`, `integrableOn_sq_extTwoExcitedState`,
  `exists_extTwoGroundState_ne_zero`, `exists_extTwoExcitedState_ne_zero`.
* **Section 4.1 (`m = 2` generating-function bridge)**: `genSuperpotential₁_two_eq_extTwo`,
  `genSuperpotential₂_two_eq_extTwo`, `kcGenEnergy₀_two_eq_extTwo`,
  `kcGenEnergy₁_two_eq_extTwo`.

## Source correspondence

- `QES-KC-3.tex` (`arXiv:2206.01033v3`), Section 3.2 (`m = 2`),
  `(3.26)`–`(3.46)`.
- `QES-KC-3.tex` (`arXiv:2206.01033v3`), Section 4.1 (`m = 2`),
  lines 797–803, 821, and 846–847.

## Formalization Notes

1. **Section 3.2, Eq. `(3.32)` (`QES-KC-3.tex`, line 601)**: the printed ground-state formula has
   `\arcsin(\sqrt{\kappa r})` instead of `\arcsin(\sqrt{\kappa} r)`. Because
   `\int dr / \sqrt{1 - \kappa r^2} = \kappa^{-1/2} \arcsin(\sqrt{\kappa} r)`, the literal formula
   fails `\hat{A}^- \psi_0 = 0` for `\kappa \neq 1`
   (`dsusyOpNeg_extTwoCDSIGroundState_literal_ne_zero` at
   `\kappa = 4, L = 1, Q = 24, B_3 = 0, B_4 = 1, r = 1/8`); `extTwoCDSIGroundState` uses the
   repaired `\arcsin(\sqrt{\kappa} r)`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2206_01033

/-! ### 0. Shared Five-Term DSUSY Calculus and Damped-`L²` Helpers -/

/-- Five-parameter deformed superpotential ansatz
`W(r) = (ξ / r) f(r) + η + ζ r / f(r) + σ / f(r)² + τ r / f(r)³`. -/
noncomputable def fiveTermSuperpotential (κ ξ η ζ σ τ r : ℝ) : ℝ :=
  ξ / r * sphereFactor κ r + η + ζ * r / sphereFactor κ r +
    σ / sphereFactor κ r ^ 2 + τ * r / sphereFactor κ r ^ 3

/-- Definitional expansion of `fiveTermSuperpotential`. -/
theorem fiveTermSuperpotential_def (κ ξ η ζ σ τ r : ℝ) :
    fiveTermSuperpotential κ ξ η ζ σ τ r =
      ξ / r * sphereFactor κ r + η + ζ * r / sphereFactor κ r +
        σ / sphereFactor κ r ^ 2 + τ * r / sphereFactor κ r ^ 3 := by rfl

/-- Five-parameter ground-state wavefunction ansatz
`ψ(r) = r^{-ξ} f(r)^{ζ / κ - 1 / 2} exp(-(η / √κ) arcsin(√κ r) - σ r / f(r) - τ / (2 κ f(r)²))`.
-/
noncomputable def fiveTermState (κ ξ η ζ σ τ r : ℝ) : ℝ :=
  r ^ (-ξ) * sphereFactor κ r ^ (ζ / κ - 1 / 2) *
    Real.exp (-η / √κ * Real.arcsin (√κ * r) - σ * r / sphereFactor κ r -
      τ / (2 * κ * sphereFactor κ r ^ 2))

/-- Definitional expansion of `fiveTermState`. -/
theorem fiveTermState_def (κ ξ η ζ σ τ r : ℝ) :
    fiveTermState κ ξ η ζ σ τ r =
      r ^ (-ξ) * sphereFactor κ r ^ (ζ / κ - 1 / 2) *
        Real.exp (-η / √κ * Real.arcsin (√κ * r) - σ * r / sphereFactor κ r -
          τ / (2 * κ * sphereFactor κ r ^ 2)) := by rfl

private lemma hasDerivAt_genFiveTermW {κ ξ η ζ σ τ r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    HasDerivAt (fiveTermSuperpotential κ ξ η ζ σ τ)
      (-ξ / (r ^ 2 * sphereFactor κ r) + ζ / sphereFactor κ r ^ 3 +
        2 * σ * κ * r / sphereFactor κ r ^ 4 +
        τ * (1 + 2 * κ * r ^ 2) / sphereFactor κ r ^ 5) r := by
  have h1 := ((hasDerivAt_sphereFactor_div hκ hr).const_mul ξ).add_const η
  have h2 := (hasDerivAt_div_sphereFactor hκ hr).const_mul ζ
  have h3 := (hasDerivAt_inv_pow_sphereFactor hκ hr 2).const_mul σ
  have h4 := (hasDerivAt_div_pow_sphereFactor hκ hr 3).const_mul τ
  have hfun : fiveTermSuperpotential κ ξ η ζ σ τ = fun s ↦ ξ * (sphereFactor κ s / s) + η +
      ζ * (s / sphereFactor κ s) + σ * (1 / sphereFactor κ s ^ 2) +
      τ * (s / sphereFactor κ s ^ 3) :=
    funext fun s ↦ by rw [fiveTermSuperpotential_def]; ring
  rw [hfun]; exact (((h1.fun_add h2).fun_add h3).fun_add h4).congr_deriv (by norm_num; ring)

/-- Continuous differentiability `ContDiffOn ℝ 1` of `fiveTermSuperpotential` on
`(0, 1 / √κ)`. -/
theorem contDiffOn_fiveTermSuperpotential {κ : ℝ} (hκ : 0 < κ) (ξ η ζ σ τ : ℝ) :
    ContDiffOn ℝ 1 (fiveTermSuperpotential κ ξ η ζ σ τ) (Set.Ioo 0 (1 / √κ)) := fun r hr ↦ by
  have hf := contDiffAt_sphereFactor (n := 1) hκ hr; have hfne := sphereFactor_ne_zero hκ hr
  have h1 : ContDiffAt ℝ 1 (fun s : ℝ ↦ ξ / s * sphereFactor κ s + η) r :=
    ((contDiffAt_const.div contDiffAt_id hr.1.ne').mul hf).add contDiffAt_const
  have h2 : ContDiffAt ℝ 1 (fun s : ℝ ↦ ζ * s / sphereFactor κ s) r :=
    (contDiffAt_const.mul contDiffAt_id).div hf hfne
  have h3 : ContDiffAt ℝ 1 (fun s : ℝ ↦ σ / sphereFactor κ s ^ 2) r :=
    contDiffAt_const.div (hf.pow 2) (pow_ne_zero 2 hfne)
  have h4 : ContDiffAt ℝ 1 (fun s : ℝ ↦ τ * s / sphereFactor κ s ^ 3) r :=
    (contDiffAt_const.mul contDiffAt_id).div (hf.pow 3) (pow_ne_zero 3 hfne)
  rw [show fiveTermSuperpotential κ ξ η ζ σ τ = fun s ↦
      (ξ / s * sphereFactor κ s + η) + ζ * s / sphereFactor κ s +
        σ / sphereFactor κ s ^ 2 + τ * s / sphereFactor κ s ^ 3 from
    funext fun s ↦ by rw [fiveTermSuperpotential_def]]
  exact (((h1.add h2).add h3).add h4).contDiffWithinAt

/-- Exact Riccati expansion of `V₁ = W² - f W'` for `fiveTermSuperpotential` on
`(0, 1 / √κ)`. -/
theorem dsusyPartnerPot₁_fiveTermSuperpotential {κ ξ η ζ σ τ r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    dsusyPartnerPot₁ (sphereFactor κ) (fiveTermSuperpotential κ ξ η ζ σ τ) r =
      ξ * (ξ + 1) / r ^ 2 + 2 * ξ * (η + σ) / r * sphereFactor κ r +
        (-κ * ξ ^ 2 + 2 * ξ * ζ + η ^ 2 - ζ ^ 2 / κ) +
        2 * (η * ζ + κ * ξ * σ) * r / sphereFactor κ r +
        (2 * η * σ + ζ * (ζ - κ) / κ + 2 * ξ * τ - 2 * ζ * τ / κ + 2 * τ) /
          sphereFactor κ r ^ 2 +
        (2 * σ * (ζ - κ) + 2 * η * τ) * r / sphereFactor κ r ^ 3 +
        (σ ^ 2 + 2 * ζ * τ / κ - τ ^ 2 / κ - 3 * τ) / sphereFactor κ r ^ 4 +
        2 * σ * τ * r / sphereFactor κ r ^ 5 + (τ ^ 2 / κ) / sphereFactor κ r ^ 6 := by
  rw [dsusyPartnerPot₁_def, (hasDerivAt_genFiveTermW hκ hr).deriv, fiveTermSuperpotential_def]
  have hf2 := sq_sphereFactor_of_mem_Ioo hκ hr
  have hf3 : sphereFactor κ r ^ 3 = (1 - κ * r ^ 2) * sphereFactor κ r := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, hf2]
  have hf4 : sphereFactor κ r ^ 4 = (1 - κ * r ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hf2]
  have hf5 : sphereFactor κ r ^ 5 = (1 - κ * r ^ 2) ^ 2 * sphereFactor κ r := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, pow_add, pow_one, hf4]
  have hf6 : sphereFactor κ r ^ 6 = (1 - κ * r ^ 2) ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, hf2]
  have hf7 : sphereFactor κ r ^ 7 = (1 - κ * r ^ 2) ^ 3 * sphereFactor κ r := by
    rw [show (7 : ℕ) = 6 + 1 from rfl, pow_add, pow_one, hf6]
  have hf8 : sphereFactor κ r ^ 8 = (1 - κ * r ^ 2) ^ 4 := by
    rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, hf2]
  have hfne := sphereFactor_ne_zero hκ hr; have hrne := hr.1.ne'; have hκne := hκ.ne'
  field_simp; ring_nf; rw [hf8, hf7, hf6, hf5, hf4, hf3, hf2]; ring

/-- Exact Riccati expansion of `V₂ = W² + f W'` for `fiveTermSuperpotential` on
`(0, 1 / √κ)`. -/
theorem dsusyPartnerPot₂_fiveTermSuperpotential {κ ξ η ζ σ τ r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    dsusyPartnerPot₂ (sphereFactor κ) (fiveTermSuperpotential κ ξ η ζ σ τ) r =
      ξ * (ξ - 1) / r ^ 2 + 2 * ξ * (η + σ) / r * sphereFactor κ r +
        (-κ * ξ ^ 2 + 2 * ξ * ζ + η ^ 2 - ζ ^ 2 / κ) +
        2 * (η * ζ + κ * ξ * σ) * r / sphereFactor κ r +
        (2 * η * σ + ζ * (ζ + κ) / κ + 2 * ξ * τ - 2 * ζ * τ / κ - 2 * τ) /
          sphereFactor κ r ^ 2 +
        (2 * σ * (ζ + κ) + 2 * η * τ) * r / sphereFactor κ r ^ 3 +
        (σ ^ 2 + 2 * ζ * τ / κ - τ ^ 2 / κ + 3 * τ) / sphereFactor κ r ^ 4 +
        2 * σ * τ * r / sphereFactor κ r ^ 5 + (τ ^ 2 / κ) / sphereFactor κ r ^ 6 := by
  have hneg : fiveTermSuperpotential κ (-ξ) (-η) (-ζ) (-σ) (-τ) =
      -fiveTermSuperpotential κ ξ η ζ σ τ :=
    funext fun s ↦ by
      rw [fiveTermSuperpotential_def, Pi.neg_apply, fiveTermSuperpotential_def]; ring
  have h := dsusyPartnerPot₁_fiveTermSuperpotential
    (ξ := -ξ) (η := -η) (ζ := -ζ) (σ := -σ) (τ := -τ) hκ hr
  rw [hneg, dsusyPartnerPot₁_def, Pi.neg_apply, deriv.neg] at h
  rw [dsusyPartnerPot₂_def]; linear_combination h

private noncomputable def genFiveTermPhase (κ ξ η ζ σ τ s : ℝ) : ℝ :=
  ξ * Real.log s - (ζ / κ) * Real.log (sphereFactor κ s) + η / √κ * Real.arcsin (√κ * s) +
    σ * (s / sphereFactor κ s) + τ / (2 * κ) * (1 / sphereFactor κ s ^ 2)

private lemma hasDerivAt_genFiveTermPhase {κ s : ℝ} (ξ η ζ σ τ : ℝ)
    (hκ : 0 < κ) (hs : s ∈ Set.Ioo 0 (1 / √κ)) :
    HasDerivAt (genFiveTermPhase κ ξ η ζ σ τ)
      (fiveTermSuperpotential κ ξ η ζ σ τ s / sphereFactor κ s) s := by
  have hfpos := sphereFactor_pos hκ hs
  have h1 := (Real.hasDerivAt_log hs.1.ne').const_mul ξ
  have h2 := ((hasDerivAt_sphereFactor hκ hs).log hfpos.ne').const_mul (ζ / κ)
  have h3 := (hasDerivAt_arcsin_sqrt_mul hκ hs).const_mul (η / √κ)
  have h4 := (hasDerivAt_div_sphereFactor hκ hs).const_mul σ
  have h5 := (hasDerivAt_inv_pow_sphereFactor hκ hs 2).const_mul (τ / (2 * κ))
  refine ((((h1.fun_sub h2).fun_add h3).fun_add h4).fun_add h5).congr_deriv ?_
  rw [fiveTermSuperpotential_def]; have hsqrt := (Real.sqrt_pos.mpr hκ).ne'
  have hfne := hfpos.ne'; have hsne := hs.1.ne'; have hκne := hκ.ne'; field_simp; ring

private lemma exp_neg_genFiveTermPhase_eq {κ s : ℝ} (ξ η ζ σ τ : ℝ)
    (hκ : 0 < κ) (hs : s ∈ Set.Ioo 0 (1 / √κ)) :
    1 * sphereFactor κ s ^ (-(1 / 2 : ℝ)) * Real.exp (-genFiveTermPhase κ ξ η ζ σ τ s) =
      fiveTermState κ ξ η ζ σ τ s := by
  have hfpos := sphereFactor_pos hκ hs; rw [fiveTermState_def]; dsimp only [genFiveTermPhase]
  rw [show -(ξ * Real.log s - ζ / κ * Real.log (sphereFactor κ s) +
      η / √κ * Real.arcsin (√κ * s) + σ * (s / sphereFactor κ s) +
      τ / (2 * κ) * (1 / sphereFactor κ s ^ 2)) =
      Real.log s * (-ξ) + Real.log (sphereFactor κ s) * (ζ / κ) +
      (-η / √κ * Real.arcsin (√κ * s) - σ * s / sphereFactor κ s -
        τ / (2 * κ * sphereFactor κ s ^ 2)) by ring,
    Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos hs.1, ← Real.rpow_def_of_pos hfpos,
    one_mul, show sphereFactor κ s ^ (-(1 / 2 : ℝ)) *
      (s ^ (-ξ) * sphereFactor κ s ^ (ζ / κ) *
        Real.exp (-η / √κ * Real.arcsin (√κ * s) - σ * s / sphereFactor κ s -
          τ / (2 * κ * sphereFactor κ s ^ 2))) =
      s ^ (-ξ) * (sphereFactor κ s ^ (ζ / κ) * sphereFactor κ s ^ (-(1 / 2 : ℝ))) *
        Real.exp (-η / √κ * Real.arcsin (√κ * s) - σ * s / sphereFactor κ s -
          τ / (2 * κ * sphereFactor κ s ^ 2)) by ring,
    ← Real.rpow_add hfpos, show ζ / κ + -(1 / 2 : ℝ) = ζ / κ - 1 / 2 by ring]

/-- Annihilation `Â⁻ ψ = 0` on `(0, 1 / √κ)` for `fiveTermSuperpotential` and
`fiveTermState`. -/
theorem dsusyOpNeg_fiveTermState {κ ξ η ζ σ τ r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    dsusyOpNeg (sphereFactor κ) (fiveTermSuperpotential κ ξ η ζ σ τ)
      (fiveTermState κ ξ η ζ σ τ) r = 0 := by
  have hann := dsusyOpNeg_exp_groundState_eq_zero isOpen_Ioo (fun _ hs ↦ sphereFactor_pos hκ hs)
    (fun _ hs ↦ hasDerivAt_genFiveTermPhase ξ η ζ σ τ hκ hs) 1 r hr
  rwa [dsusyOpNeg_congr (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr)
    fun _ hs ↦ exp_neg_genFiveTermPhase_eq ξ η ζ σ τ hκ hs)] at hann

/-- Deformed Schrödinger ground-state eigenvalue equation on `(0, 1 / √κ)` for
`fiveTermState`. -/
theorem deformedSchrodingerOp_fiveTermState {κ ξ η ζ σ τ E₀ : ℝ} {V : ℝ → ℝ}
    (hκ : 0 < κ)
    (hV : ∀ s ∈ Set.Ioo 0 (1 / √κ),
      V s = dsusyPartnerPot₁ (sphereFactor κ) (fiveTermSuperpotential κ ξ η ζ σ τ) s + E₀) :
    ∀ r ∈ Set.Ioo 0 (1 / √κ),
      deformedSchrodingerOp (sphereFactor κ) V (fiveTermState κ ξ η ζ σ τ) r =
        E₀ * fiveTermState κ ξ η ζ σ τ r := fun r hr ↦ by
  have hgs := deformedSchrodingerOp_exp_groundState isOpen_Ioo
    (fun _ hs ↦ sphereFactor_pos hκ hs) (contDiffOn_sphereFactor hκ)
    (contDiffOn_fiveTermSuperpotential hκ ξ η ζ σ τ) hV
    (fun _ hs ↦ hasDerivAt_genFiveTermPhase ξ η ζ σ τ hκ hs) 1 r hr
  rw [deformedSchrodingerOp_congr Filter.EventuallyEq.rfl rfl
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr)
      fun _ hs ↦ (exp_neg_genFiveTermPhase_eq ξ η ζ σ τ hκ hs).symm),
    hgs, exp_neg_genFiveTermPhase_eq ξ η ζ σ τ hκ hr]

/-- Deformed Schrödinger first-excited-state eigenvalue equation on `(0, 1 / √κ)` obtained by
intertwining a five-term partner ground state `fiveTermState`. -/
theorem deformedSchrodingerOp_fiveTermExcited {κ ξ η ζ σ τ ξ' η' ζ' σ' τ' E₀ E₁ c : ℝ}
    {V ψ₁ : ℝ → ℝ} (hκ : 0 < κ) (hc : c ≠ 0)
    (hV : ∀ s ∈ Set.Ioo 0 (1 / √κ),
      V s = dsusyPartnerPot₁ (sphereFactor κ) (fiveTermSuperpotential κ ξ η ζ σ τ) s + E₀)
    (hpot : ∀ s ∈ Set.Ioo 0 (1 / √κ),
      dsusyPartnerPot₁ (sphereFactor κ) (fiveTermSuperpotential κ ξ' η' ζ' σ' τ') s + E₁ =
        dsusyPartnerPot₂ (sphereFactor κ) (fiveTermSuperpotential κ ξ η ζ σ τ) s + E₀)
    (hψ₁ : ∀ s ∈ Set.Ioo 0 (1 / √κ),
      (fiveTermSuperpotential κ ξ' η' ζ' σ' τ' s + fiveTermSuperpotential κ ξ η ζ σ τ s) *
        fiveTermState κ ξ' η' ζ' σ' τ' s = c * ψ₁ s) :
    ∀ r ∈ Set.Ioo 0 (1 / √κ),
      deformedSchrodingerOp (sphereFactor κ) V ψ₁ r = E₁ * ψ₁ r := fun r hr ↦ by
  obtain ⟨heq, _, heig⟩ := dsusyHamiltonian₁_excitedState isOpen_Ioo
    (fun _ hs ↦ sphereFactor_pos hκ hs) (contDiffOn_sphereFactor hκ)
    (contDiffOn_fiveTermSuperpotential hκ ξ η ζ σ τ)
    (contDiffOn_fiveTermSuperpotential hκ ξ' η' ζ' σ' τ')
    hpot (fun _ hs ↦ hasDerivAt_genFiveTermPhase ξ' η' ζ' σ' τ' hκ hs) 1
  have hrel : ∀ s ∈ Set.Ioo 0 (1 / √κ),
      dsusyOpPos (sphereFactor κ) (fiveTermSuperpotential κ ξ η ζ σ τ)
        (fun t ↦ 1 * sphereFactor κ t ^ (-(1 / 2 : ℝ)) *
          Real.exp (-genFiveTermPhase κ ξ' η' ζ' σ' τ' t)) s = c * ψ₁ s := fun s hs ↦ by
    rw [heq s hs]; dsimp only
    rw [exp_neg_genFiveTermPhase_eq ξ' η' ζ' σ' τ' hκ hs, hψ₁ s hs]
  have h1 := heig r hr
  rw [dsusyHamiltonian₁_def, deformedSchrodingerOp_congr Filter.EventuallyEq.rfl (hV r hr).symm
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) hrel), hrel r hr,
    deformedSchrodingerOp_const_mul] at h1
  exact mul_left_cancel₀ hc (by linarith)

private lemma sphereFactor_at_edge {κ : ℝ} (hκ : 0 < κ) : sphereFactor κ (1 / √κ) = 0 := by
  rw [sphereFactor_def, one_div, inv_pow, Real.sq_sqrt hκ.le, mul_inv_cancel₀ hκ.ne',
    sub_self, Real.sqrt_zero]

private lemma sphereFactor_ne_zero_of_mem_Ico {κ r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ico 0 (1 / √κ)) : sphereFactor κ r ≠ 0 := by
  rcases eq_or_lt_of_le hr.1 with rfl | hpos
  · simp
  · exact sphereFactor_ne_zero hκ ⟨hpos, hr.2⟩

/-- `L²(0, 1 / √κ)` integrability for wavefunctions with first-order exponential damping
`exp(-a arcsin(√κ r) - b r / f(r))` (`0 < κ`, `-1 / 2 < α`, `0 < b`). -/
theorem integrableOn_sq_dampedExpOne {κ α γ a b : ℝ} {g : ℝ → ℝ}
    (hκ : 0 < κ) (hα : -(1 / 2 : ℝ) < α) (hb : 0 < b) (hg : Continuous g) :
    MeasureTheory.IntegrableOn
      (fun r ↦ (r ^ α * sphereFactor κ r ^ γ *
        Real.exp (-a * Real.arcsin (√κ * r) - b * r / sphereFactor κ r) * g r) ^ 2)
      (Set.Ioo 0 (1 / √κ)) MeasureTheory.volume := by
  let h : ℝ → ℝ := fun r ↦ a * Real.arcsin (√κ * r) + b * r / sphereFactor κ r
  have hsqrt : 0 < √κ := Real.sqrt_pos.mpr hκ
  have hh_cont : ContinuousOn h (Set.Ico 0 (1 / √κ)) := fun r hr ↦
    ((continuous_const.continuousAt.mul (Real.continuous_arcsin.continuousAt.comp
      (continuous_const.mul continuous_id).continuousAt)).add
      ((continuous_const.mul continuous_id).continuousAt.div
        (continuous_sphereFactor κ).continuousAt
        (sphereFactor_ne_zero_of_mem_Ico hκ hr))).continuousWithinAt
  have hh_lim : Filter.Tendsto (fun r ↦ h r * sphereFactor κ r ^ 1)
      (𝓝[<] (1 / √κ)) (𝓝 (b / √κ)) := by
    have hcongr : (fun r ↦ h r * sphereFactor κ r ^ 1) =ᶠ[𝓝[<] (1 / √κ)]
        fun r ↦ a * Real.arcsin (√κ * r) * sphereFactor κ r + b * r := by
      filter_upwards [Ioo_mem_nhdsLT (div_pos zero_lt_one hsqrt)] with r hr
      dsimp only [h]; rw [pow_one]; have hfne := sphereFactor_ne_zero hκ hr; field_simp
    rw [tendsto_congr' hcongr]
    have hc_lim : Continuous (fun r ↦ a * Real.arcsin (√κ * r) * sphereFactor κ r + b * r) :=
      ((continuous_const.mul (Real.continuous_arcsin.comp
        (continuous_const.mul continuous_id))).mul (continuous_sphereFactor κ)).add
        (continuous_const.mul continuous_id)
    refine (hc_lim.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans ?_
    rw [sphereFactor_at_edge hκ, mul_zero, zero_add, mul_one_div]
  have hg_reg : ContinuousOn (fun r ↦ g r * sphereFactor κ r ^ 0) (Set.Icc 0 (1 / √κ)) := by
    simpa only [pow_zero, mul_one] using hg.continuousOn
  refine (integrableOn_sq_rpow_mul_sphereFactor_rpow_mul_exp_neg_of_tendsto (γ := γ) hκ hα le_rfl
    (div_pos hb hsqrt) hh_cont hh_lim hg_reg).congr_fun (fun r _ ↦ ?_) measurableSet_Ioo
  dsimp only [h]; rw [show -(a * Real.arcsin (√κ * r) + b * r / sphereFactor κ r) =
    -a * Real.arcsin (√κ * r) - b * r / sphereFactor κ r by ring]

/-- `L²(0, 1 / √κ)` integrability for wavefunctions with second-order exponential damping
`exp(-a arcsin(√κ r) - b r / f(r) - d / f(r)²)` (`0 < κ`, `-1 / 2 < α`, `0 < d`). -/
theorem integrableOn_sq_dampedExpTwo {κ α γ a b d : ℝ} {g : ℝ → ℝ}
    (hκ : 0 < κ) (hα : -(1 / 2 : ℝ) < α) (hd : 0 < d) (hg : Continuous g) :
    MeasureTheory.IntegrableOn
      (fun r ↦ (r ^ α * sphereFactor κ r ^ γ *
        Real.exp (-a * Real.arcsin (√κ * r) - b * r / sphereFactor κ r -
          d / sphereFactor κ r ^ 2) * g r) ^ 2)
      (Set.Ioo 0 (1 / √κ)) MeasureTheory.volume := by
  let h : ℝ → ℝ := fun r ↦ a * Real.arcsin (√κ * r) + b * r / sphereFactor κ r +
    d / sphereFactor κ r ^ 2
  have hsqrt : 0 < √κ := Real.sqrt_pos.mpr hκ
  have hh_cont : ContinuousOn h (Set.Ico 0 (1 / √κ)) := fun r hr ↦ by
    have hfne := sphereFactor_ne_zero_of_mem_Ico hκ hr
    exact (((continuous_const.continuousAt.mul (Real.continuous_arcsin.continuousAt.comp
      (continuous_const.mul continuous_id).continuousAt)).add
      ((continuous_const.mul continuous_id).continuousAt.div
        (continuous_sphereFactor κ).continuousAt hfne)).add
      (continuous_const.continuousAt.div ((continuous_sphereFactor κ).pow 2).continuousAt
        (pow_ne_zero 2 hfne))).continuousWithinAt
  have hh_lim : Filter.Tendsto (fun r ↦ h r * sphereFactor κ r ^ 2) (𝓝[<] (1 / √κ)) (𝓝 d) := by
    have hcongr : (fun r ↦ h r * sphereFactor κ r ^ 2) =ᶠ[𝓝[<] (1 / √κ)]
        fun r ↦ a * Real.arcsin (√κ * r) * sphereFactor κ r ^ 2 +
          b * r * sphereFactor κ r + d := by
      filter_upwards [Ioo_mem_nhdsLT (div_pos zero_lt_one hsqrt)] with r hr
      dsimp only [h]; have hfne := sphereFactor_ne_zero hκ hr; field_simp
    rw [tendsto_congr' hcongr]
    have hc_lim : Continuous (fun r ↦ a * Real.arcsin (√κ * r) * sphereFactor κ r ^ 2 +
        b * r * sphereFactor κ r + d) :=
      (((continuous_const.mul (Real.continuous_arcsin.comp
        (continuous_const.mul continuous_id))).mul ((continuous_sphereFactor κ).pow 2)).add
        ((continuous_const.mul continuous_id).mul (continuous_sphereFactor κ))).add continuous_const
    refine (hc_lim.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans ?_
    rw [sphereFactor_at_edge hκ]; simp
  have hg_reg : ContinuousOn (fun r ↦ g r * sphereFactor κ r ^ 0) (Set.Icc 0 (1 / √κ)) := by
    simpa only [pow_zero, mul_one] using hg.continuousOn
  refine (integrableOn_sq_rpow_mul_sphereFactor_rpow_mul_exp_neg_of_tendsto (γ := γ) hκ hα
    (by omega : 1 ≤ 2) hd hh_cont hh_lim hg_reg).congr_fun (fun r _ ↦ ?_) measurableSet_Ioo
  dsimp only [h]; rw [show -(a * Real.arcsin (√κ * r) + b * r / sphereFactor κ r +
      d / sphereFactor κ r ^ 2) =
    -a * Real.arcsin (√κ * r) - b * r / sphereFactor κ r - d / sphereFactor κ r ^ 2 by ring]

/-- Non-vanishing helper on `(0, 1 / √κ)` from continuity and non-vanishing at `0` of a
polynomial factor `P`. -/
theorem exists_mem_Ioo_mul_ne_zero {κ : ℝ} {P ψ : ℝ → ℝ}
    (hκ : 0 < κ) (hP_cont : Continuous P) (hP₀ : P 0 ≠ 0)
    (hψ : ∀ r ∈ Set.Ioo 0 (1 / √κ), P r ≠ 0 → ψ r ≠ 0) :
    ∃ r ∈ Set.Ioo 0 (1 / √κ), ψ r ≠ 0 := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hP_cont.continuousAt.eventually_ne hP₀)
  let r₀ : ℝ := min (1 / (2 * √κ)) (δ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (half_pos hδ_pos)
  have hr₀_lt : r₀ < 1 / √κ := (min_le_left _ _).trans_lt (by
    have hb : 0 < 1 / √κ := div_pos zero_lt_one (Real.sqrt_pos.mpr hκ)
    rw [show 1 / (2 * √κ) = (1 / √κ) / 2 by ring]; linarith)
  refine ⟨r₀, ⟨hr₀_pos, hr₀_lt⟩, hψ r₀ ⟨hr₀_pos, hr₀_lt⟩ (hδ ?_)⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hr₀_pos]
  exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)

/-! ### 1. Second Extension (`m = 2`): CDSI Riccati System and Partner Hierarchy -/

/-- Four-parameter superpotential ansatz `W(r) = (ξ / r) f + η + ζ r / f + σ / f²` for `m = 2`. -/
noncomputable def extTwoSuperpotentialAnsatz (κ ξ η ζ σ r : ℝ) : ℝ :=
  ξ / r * sphereFactor κ r + η + ζ * r / sphereFactor κ r + σ / sphereFactor κ r ^ 2

/-- Definitional expansion of `extTwoSuperpotentialAnsatz`. -/
theorem extTwoSuperpotentialAnsatz_def (κ ξ η ζ σ r : ℝ) :
    extTwoSuperpotentialAnsatz κ ξ η ζ σ r =
      ξ / r * sphereFactor κ r + η + ζ * r / sphereFactor κ r + σ / sphereFactor κ r ^ 2 := by rfl

private lemma extTwoSuperpotentialAnsatz_eq_genFiveTermW (κ ξ η ζ σ : ℝ) :
    extTwoSuperpotentialAnsatz κ ξ η ζ σ = fiveTermSuperpotential κ ξ η ζ σ 0 :=
  funext fun r ↦ by
    rw [extTwoSuperpotentialAnsatz_def, fiveTermSuperpotential_def]; ring

/-- Exact Riccati expansion of `V₁ = W² - f W'` for `extTwoSuperpotentialAnsatz`. -/
theorem dsusyPartnerPot₁_extTwoSuperpotentialAnsatz {κ ξ η ζ σ r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    dsusyPartnerPot₁ (sphereFactor κ) (extTwoSuperpotentialAnsatz κ ξ η ζ σ) r =
      ξ * (ξ + 1) / r ^ 2 + 2 * ξ * (η + σ) / r * sphereFactor κ r +
        (-κ * ξ ^ 2 + 2 * ξ * ζ + η ^ 2 - ζ ^ 2 / κ) +
        2 * (η * ζ + κ * ξ * σ) * r / sphereFactor κ r +
        (2 * η * σ + ζ * (ζ - κ) / κ) / sphereFactor κ r ^ 2 +
        2 * σ * (ζ - κ) * r / sphereFactor κ r ^ 3 + σ ^ 2 / sphereFactor κ r ^ 4 := by
  rw [extTwoSuperpotentialAnsatz_eq_genFiveTermW,
    dsusyPartnerPot₁_fiveTermSuperpotential hκ hr]
  ring

/-- Exact Riccati expansion of `V₂ = W² + f W'` for `extTwoSuperpotentialAnsatz`. -/
theorem dsusyPartnerPot₂_extTwoSuperpotentialAnsatz {κ ξ η ζ σ r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    dsusyPartnerPot₂ (sphereFactor κ) (extTwoSuperpotentialAnsatz κ ξ η ζ σ) r =
      ξ * (ξ - 1) / r ^ 2 + 2 * ξ * (η + σ) / r * sphereFactor κ r +
        (-κ * ξ ^ 2 + 2 * ξ * ζ + η ^ 2 - ζ ^ 2 / κ) +
        2 * (η * ζ + κ * ξ * σ) * r / sphereFactor κ r +
        (2 * η * σ + ζ * (ζ + κ) / κ) / sphereFactor κ r ^ 2 +
        2 * σ * (ζ + κ) * r / sphereFactor κ r ^ 3 + σ ^ 2 / sphereFactor κ r ^ 4 := by
  rw [extTwoSuperpotentialAnsatz_eq_genFiveTermW,
    dsusyPartnerPot₂_fiveTermSuperpotential hκ hr]
  ring

/-- CDSI ground-state energy for the first step of the `m = 2` extension. -/
noncomputable def extTwoCDSIEnergy₀ (κ L Q B₃ B₄ : ℝ) : ℝ :=
  κ * (B₃ / (2 * √(κ * B₄)) + L + 2) ^ 2 - (Q / (2 * (L + 1)) - √(κ * B₄)) ^ 2

/-- Definitional expansion of `extTwoCDSIEnergy₀`. -/
theorem extTwoCDSIEnergy₀_def (κ L Q B₃ B₄ : ℝ) :
    extTwoCDSIEnergy₀ κ L Q B₃ B₄ =
      κ * (B₃ / (2 * √(κ * B₄)) + L + 2) ^ 2 - (Q / (2 * (L + 1)) - √(κ * B₄)) ^ 2 := by rfl

/-- First-step CDSI parameter constraints on `(B₁, B₂)` in terms of `(κ, L, Q, B₃, B₄)`. -/
def extTwoCDSIConstraint₁ (κ L Q : ℝ) (B : ℕ → ℝ) : Prop :=
  B 1 = 2 * (Q / (2 * (L + 1)) - √(κ * B 4)) * (B 3 / (2 * √(κ * B 4)) + 1) -
      2 * (L + 1) * √(κ * B 4) ∧
    B 2 = (2 * (Q / (2 * (L + 1)) - √(κ * B 4)) * √(κ * B 4) +
      κ * (B 3 / (2 * √(κ * B 4)) + 1) * (B 3 / (2 * √(κ * B 4)))) / κ

/-- Definitional expansion of `extTwoCDSIConstraint₁`. -/
theorem extTwoCDSIConstraint₁_def (κ L Q : ℝ) (B : ℕ → ℝ) :
    extTwoCDSIConstraint₁ κ L Q B ↔
      B 1 = 2 * (Q / (2 * (L + 1)) - √(κ * B 4)) * (B 3 / (2 * √(κ * B 4)) + 1) -
          2 * (L + 1) * √(κ * B 4) ∧
        B 2 = (2 * (Q / (2 * (L + 1)) - √(κ * B 4)) * √(κ * B 4) +
          κ * (B 3 / (2 * √(κ * B 4)) + 1) * (B 3 / (2 * √(κ * B 4)))) / κ := by rfl

/-- Unique resolution of the seven-equation Riccati system for the `m = 2` superpotential
parameters `(ξ, η, ζ, σ)`, ground-state energy `E₀`, and first-step CDSI constraints. -/
theorem extTwoRiccatiSystem_iff {κ L Q E₀ ξ η ζ σ : ℝ} {B : ℕ → ℝ}
    (hκ : 0 < κ) (hL : -1 < L) (hQ : 0 < Q) (hB₄ : 0 < B 4)
    (hL_branch : 0 ≤ L ∨ L = -(1 / 2 : ℝ)) (hξ : ξ ≤ 0) (hσ : 0 < σ) :
    (ξ * (ξ + 1) = L * (L + 1) ∧
      -κ * ξ ^ 2 + 2 * ξ * ζ + η ^ 2 - ζ ^ 2 / κ = -E₀ ∧
      2 * ξ * (η + σ) = -Q ∧
      2 * (η * ζ + κ * ξ * σ) = κ * B 1 ∧
      2 * η * σ + ζ * (ζ - κ) / κ = κ * B 2 ∧
      2 * σ * (ζ - κ) = κ * B 3 ∧
      σ ^ 2 = κ * B 4) ↔
      (ξ = -L - 1 ∧ σ = √(κ * B 4) ∧ η = Q / (2 * (L + 1)) - √(κ * B 4) ∧
        ζ = κ * (B 3 / (2 * √(κ * B 4)) + 1) ∧ E₀ = extTwoCDSIEnergy₀ κ L Q (B 3) (B 4) ∧
        extTwoCDSIConstraint₁ κ L Q B) := by
  have hκB₄ : 0 ≤ κ * B 4 := (mul_pos hκ hB₄).le
  have hsne : √(κ * B 4) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hκ hB₄)).ne'
  have hL1 : L + 1 ≠ 0 := by linarith
  have hκne := hκ.ne'
  constructor
  · rintro ⟨eq1, eq2, eq3, eq4, eq5, eq6, eq7⟩
    have hξ_eq : ξ = -L - 1 := by
      rcases mul_eq_zero.mp (show (ξ - L) * (ξ + L + 1) = 0 by linear_combination eq1) with h | h
      · have hξL : ξ = L := sub_eq_zero.mp h
        rcases hL_branch with hL0 | rfl
        · exfalso; rw [show ξ = 0 by linarith] at eq3; linarith
        · linarith
      · linarith
    have hσ_eq : σ = √(κ * B 4) := by rw [← eq7, Real.sqrt_sq hσ.le]
    have hη_eq : η = Q / (2 * (L + 1)) - √(κ * B 4) := by
      rw [hξ_eq, hσ_eq] at eq3
      have hdiv : η + √(κ * B 4) = Q / (2 * (L + 1)) := by
        rw [eq_div_iff (mul_ne_zero two_ne_zero hL1)]; linarith
      linarith
    have hζ_eq : ζ = κ * (B 3 / (2 * √(κ * B 4)) + 1) := by
      rw [hσ_eq] at eq6
      have hdiv : ζ - κ = κ * B 3 / (2 * √(κ * B 4)) := by
        rw [eq_div_iff (mul_ne_zero two_ne_zero hsne)]; linarith
      calc ζ = κ * B 3 / (2 * √(κ * B 4)) + κ := by linarith
        _ = κ * (B 3 / (2 * √(κ * B 4)) + 1) := by ring
    refine ⟨hξ_eq, hσ_eq, hη_eq, hζ_eq, ?_, ?_⟩
    · rw [extTwoCDSIEnergy₀_def, show E₀ = κ * ξ ^ 2 - 2 * ξ * ζ - η ^ 2 + ζ ^ 2 / κ by linarith,
        hξ_eq, hη_eq, hζ_eq]; field_simp; ring
    · rw [extTwoCDSIConstraint₁_def]
      rw [hξ_eq, hσ_eq, hη_eq, hζ_eq] at eq4
      rw [hσ_eq, hη_eq, hζ_eq] at eq5
      refine ⟨mul_left_cancel₀ hκne (by linear_combination -eq4), ?_⟩
      rw [eq_div_iff hκne]
      have heq5 : B 2 * κ = 2 * (Q / (2 * (L + 1)) - √(κ * B 4)) * √(κ * B 4) +
          κ * (B 3 / (2 * √(κ * B 4)) + 1) * (B 3 / (2 * √(κ * B 4))) := by
        rw [show B 2 * κ = κ * B 2 by ring, ← eq5]; field_simp; ring
      exact heq5
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, hc1⟩
    rw [extTwoCDSIConstraint₁_def] at hc1; rw [extTwoCDSIEnergy₀_def]
    rcases hc1 with ⟨hB1, hB2⟩
    refine ⟨by ring, by field_simp; ring, by field_simp; ring, by rw [hB1]; ring,
      by rw [hB2]; field_simp; ring, by field_simp; ring, Real.sq_sqrt hκB₄⟩

/-- Specialization of `extTwoRiccatiSystem_iff` to the physical `d`-sphere angular momentum
`kcEffectiveL l d` for any ambient dimension `d ≥ 2` and `l : ℕ`. -/
theorem extTwoRiccatiSystem_kcEffectiveL_iff {l d : ℕ} {κ Q E₀ ξ η ζ σ : ℝ} {B : ℕ → ℝ}
    (hd : 2 ≤ d) (hκ : 0 < κ) (hQ : 0 < Q) (hB₄ : 0 < B 4) (hξ : ξ ≤ 0) (hσ : 0 < σ) :
    let L := kcEffectiveL l d
    (ξ * (ξ + 1) = L * (L + 1) ∧
      -κ * ξ ^ 2 + 2 * ξ * ζ + η ^ 2 - ζ ^ 2 / κ = -E₀ ∧
      2 * ξ * (η + σ) = -Q ∧
      2 * (η * ζ + κ * ξ * σ) = κ * B 1 ∧
      2 * η * σ + ζ * (ζ - κ) / κ = κ * B 2 ∧
      2 * σ * (ζ - κ) = κ * B 3 ∧
      σ ^ 2 = κ * B 4) ↔
      (ξ = -L - 1 ∧ σ = √(κ * B 4) ∧ η = Q / (2 * (L + 1)) - √(κ * B 4) ∧
        ζ = κ * (B 3 / (2 * √(κ * B 4)) + 1) ∧ E₀ = extTwoCDSIEnergy₀ κ L Q (B 3) (B 4) ∧
        extTwoCDSIConstraint₁ κ L Q B) := by
  have hbranch : 0 ≤ kcEffectiveL l d ∨ kcEffectiveL l d = -(1 / 2 : ℝ) := by
    rw [kcEffectiveL_def]
    rcases eq_or_lt_of_le hd with rfl | hd3
    · rcases eq_or_lt_of_le (Nat.zero_le l) with rfl | hl1
      · right; norm_num
      · left; have : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl1; norm_num; linarith
    · left; linarith [(Nat.ofNat_le_cast (α := ℝ)).mpr hd3, Nat.cast_nonneg (α := ℝ) l]
  exact extTwoRiccatiSystem_iff hκ (kcEffectiveL_gt_neg_one hd) hQ hB₄ hbranch hξ hσ

/-- Pointwise Riccati identity `V₁ + E₀ = V` on `(0, 1 / √κ)` for the first CDSI step of `m = 2`.
-/
theorem dsusyPartnerPot₁_extTwoCDSI {κ L Q r : ℝ} {B : ℕ → ℝ}
    (hκ : 0 < κ) (hL : L ≠ -1) (hB₄ : 0 < B 4) (hc₁ : extTwoCDSIConstraint₁ κ L Q B)
    (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    dsusyPartnerPot₁ (sphereFactor κ)
      (extTwoSuperpotentialAnsatz κ (-L - 1) (Q / (2 * (L + 1)) - √(κ * B 4))
        (κ * (B 3 / (2 * √(κ * B 4)) + 1)) √(κ * B 4)) r +
      extTwoCDSIEnergy₀ κ L Q (B 3) (B 4) = extendedKCPotential κ L Q 2 B r := by
  rw [dsusyPartnerPot₁_extTwoSuperpotentialAnsatz hκ hr, extTwoCDSIEnergy₀_def,
    extendedKCPotential_two]
  rw [extTwoCDSIConstraint₁_def] at hc₁; rcases hc₁ with ⟨hB1, hB2⟩
  have hsq : √(κ * B 4) ^ 2 = κ * B 4 := Real.sq_sqrt (mul_pos hκ hB₄).le
  have hsne : √(κ * B 4) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hκ hB₄)).ne'
  have hL1 : L + 1 ≠ 0 := fun h ↦ hL (by linarith)
  have hκne := hκ.ne'
  have hc_const : -κ * (-L - 1) ^ 2 + 2 * (-L - 1) * (κ * (B 3 / (2 * √(κ * B 4)) + 1)) +
      (Q / (2 * (L + 1)) - √(κ * B 4)) ^ 2 - (κ * (B 3 / (2 * √(κ * B 4)) + 1)) ^ 2 / κ +
      (κ * (B 3 / (2 * √(κ * B 4)) + L + 2) ^ 2 - (Q / (2 * (L + 1)) - √(κ * B 4)) ^ 2) = 0 := by
    field_simp; ring
  have hc_Q : 2 * (-L - 1) * (Q / (2 * (L + 1)) - √(κ * B 4) + √(κ * B 4)) = -Q := by
    field_simp; ring
  have hc_B1 : 2 * ((Q / (2 * (L + 1)) - √(κ * B 4)) * (κ * (B 3 / (2 * √(κ * B 4)) + 1)) +
      κ * (-L - 1) * √(κ * B 4)) = κ * B 1 := by rw [hB1]; ring
  have hc_B2 : 2 * (Q / (2 * (L + 1)) - √(κ * B 4)) * √(κ * B 4) +
      κ * (B 3 / (2 * √(κ * B 4)) + 1) * (κ * (B 3 / (2 * √(κ * B 4)) + 1) - κ) / κ =
      κ * B 2 := by rw [hB2]; field_simp; ring
  have hc_B3 : 2 * √(κ * B 4) * (κ * (B 3 / (2 * √(κ * B 4)) + 1) - κ) = κ * B 3 := by
    field_simp; ring
  rw [show (-L - 1) * (-L - 1 + 1) = L * (L + 1) by ring, hc_Q, hc_B1, hc_B2, hc_B3, hsq]
  linear_combination hc_const

/-- Repaired CDSI ground-state wavefunction
`ψ₀(r) = r^{-ξ} exp(-(η / √κ) arcsin(√κ r) - σ r / f) f^{ζ / κ - 1 / 2}` for `m = 2`. -/
noncomputable def extTwoCDSIGroundState (κ ξ η ζ σ r : ℝ) : ℝ :=
  r ^ (-ξ) * Real.exp (-η / √κ * Real.arcsin (√κ * r) - σ * r / sphereFactor κ r) *
    sphereFactor κ r ^ (ζ / κ - 1 / 2)

/-- Definitional expansion of `extTwoCDSIGroundState`. -/
theorem extTwoCDSIGroundState_def (κ ξ η ζ σ r : ℝ) :
    extTwoCDSIGroundState κ ξ η ζ σ r =
      r ^ (-ξ) * Real.exp (-η / √κ * Real.arcsin (√κ * r) - σ * r / sphereFactor κ r) *
        sphereFactor κ r ^ (ζ / κ - 1 / 2) := by rfl

private lemma extTwoCDSIGroundState_eq_genFiveTermState (κ ξ η ζ σ : ℝ) :
    extTwoCDSIGroundState κ ξ η ζ σ = fiveTermState κ ξ η ζ σ 0 :=
  funext fun r ↦ by
    rw [extTwoCDSIGroundState_def, fiveTermState_def]; simp only [zero_div, sub_zero]; ring

/-- Annihilation `Â⁻ ψ₀ = 0` on `(0, 1 / √κ)` for `extTwoCDSIGroundState`. -/
theorem dsusyOpNeg_extTwoCDSIGroundState {κ ξ η ζ σ r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    dsusyOpNeg (sphereFactor κ) (extTwoSuperpotentialAnsatz κ ξ η ζ σ)
      (extTwoCDSIGroundState κ ξ η ζ σ) r = 0 := by
  rw [extTwoSuperpotentialAnsatz_eq_genFiveTermW, extTwoCDSIGroundState_eq_genFiveTermState]
  exact dsusyOpNeg_fiveTermState hκ hr

/-- Deformed Schrödinger ground-state eigenvalue equation on `(0, 1 / √κ)` for the first-step
CDSI ground state `extTwoCDSIGroundState`. -/
theorem deformedSchrodingerOp_extTwoCDSIGroundState {κ L Q r : ℝ} {B : ℕ → ℝ}
    (hκ : 0 < κ) (hL : L ≠ -1) (hB₄ : 0 < B 4) (hc₁ : extTwoCDSIConstraint₁ κ L Q B)
    (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    let ξ := -L - 1
    let σ := √(κ * B 4)
    let η := Q / (2 * (L + 1)) - σ
    let ζ := κ * (B 3 / (2 * σ) + 1)
    deformedSchrodingerOp (sphereFactor κ) (extendedKCPotential κ L Q 2 B)
      (extTwoCDSIGroundState κ ξ η ζ σ) r =
        extTwoCDSIEnergy₀ κ L Q (B 3) (B 4) * extTwoCDSIGroundState κ ξ η ζ σ r := by
  intro ξ σ η ζ; rw [extTwoCDSIGroundState_eq_genFiveTermState]
  refine deformedSchrodingerOp_fiveTermState hκ (fun s hs ↦ ?_) r hr
  rw [← extTwoSuperpotentialAnsatz_eq_genFiveTermW,
    dsusyPartnerPot₁_extTwoCDSI hκ hL hB₄ hc₁ hs]

/-- Square-integrability of `extTwoCDSIGroundState` in `L²(0, 1 / √κ)` for `0 < κ`, `ξ < 1 / 2`,
and `0 < σ`. -/
theorem integrableOn_sq_extTwoCDSIGroundState {κ ξ η ζ σ : ℝ}
    (hκ : 0 < κ) (hξ : ξ < 1 / 2) (hσ : 0 < σ) :
    MeasureTheory.IntegrableOn (fun r ↦ (extTwoCDSIGroundState κ ξ η ζ σ r) ^ 2)
      (Set.Ioo 0 (1 / √κ)) MeasureTheory.volume := by
  refine (integrableOn_sq_dampedExpOne (γ := ζ / κ - 1 / 2) (a := η / √κ)
    hκ (by linarith : -(1 / 2 : ℝ) < -ξ) hσ (continuous_const (y := (1 : ℝ)))).congr_fun
      (fun r _ ↦ ?_) measurableSet_Ioo
  dsimp only; rw [extTwoCDSIGroundState_def, mul_one]; ring_nf

/-- Genuine-carrier counterexample showing that the literal printed ground-state formula with
`Real.arcsin √(κ * r)` in place of `Real.arcsin (√κ * r)` at `κ = 4, L = 1, Q = 24, B₃ = 0,
B₄ = 1` (`ξ = -2, η = 4, ζ = 4, σ = 2`) and `r = 1 / 8 ∈ (0, 1 / √4)` is not annihilated by
`dsusyOpNeg`. -/
theorem dsusyOpNeg_extTwoCDSIGroundState_literal_ne_zero :
    (1 / 8 : ℝ) ∈ Set.Ioo 0 (1 / √(4 : ℝ)) ∧
      dsusyOpNeg (sphereFactor 4) (extTwoSuperpotentialAnsatz 4 (-2) 4 4 2)
        (fun s ↦ s ^ (-(-2 : ℝ)) *
          Real.exp (-4 / √(4 : ℝ) * Real.arcsin √(4 * s) - 2 * s / sphereFactor 4 s) *
          sphereFactor 4 s ^ (4 / 4 - 1 / 2 : ℝ)) (1 / 8) ≠ 0 := by
  have hκ4 : (0 : ℝ) < 4 := by norm_num
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hr : (1 / 8 : ℝ) ∈ Set.Ioo 0 (1 / √(4 : ℝ)) := by rw [hsqrt4]; constructor <;> norm_num
  refine ⟨hr, ?_⟩
  let g : ℝ → ℝ := fun s ↦ 2 * Real.arcsin (2 * s) - 2 * Real.arcsin √(4 * s)
  let ψrep : ℝ → ℝ := extTwoCDSIGroundState 4 (-2) 4 4 2
  have hlit_eq : ∀ᶠ s in 𝓝 (1 / 8 : ℝ),
      s ^ (-(-2 : ℝ)) *
        Real.exp (-4 / √(4 : ℝ) * Real.arcsin √(4 * s) - 2 * s / sphereFactor 4 s) *
        sphereFactor 4 s ^ (4 / 4 - 1 / 2 : ℝ) = ψrep s * Real.exp (g s) := by
    filter_upwards with s
    dsimp only [ψrep, g]; rw [extTwoCDSIGroundState_def, hsqrt4]
    rw [show -4 / (2 : ℝ) * Real.arcsin √(4 * s) - 2 * s / sphereFactor 4 s =
      (-4 / (2 : ℝ) * Real.arcsin (2 * s) - 2 * s / sphereFactor 4 s) +
        (2 * Real.arcsin (2 * s) - 2 * Real.arcsin √(4 * s)) by ring, Real.exp_add]
    ring
  rw [dsusyOpNeg_congr hlit_eq]
  have hfpos := sphereFactor_pos hκ4 hr
  have hg1 : HasDerivAt (fun s : ℝ ↦ 2 * Real.arcsin (2 * s))
      (2 * (2 / sphereFactor 4 (1 / 8))) (1 / 8) := by
    have ha := hasDerivAt_arcsin_sqrt_mul hκ4 hr; rw [hsqrt4] at ha; exact ha.const_mul 2
  have hg2 : HasDerivAt (fun s : ℝ ↦ 2 * Real.arcsin √(4 * s)) 8 (1 / 8) := by
    have h4s := ((hasDerivAt_id (1 / 8 : ℝ)).const_mul (4 : ℝ)).sqrt (by norm_num)
    have hlt1 : √(4 * (1 / 8 : ℝ)) ≠ -1 := fun h ↦ by
      linarith [Real.sqrt_nonneg (4 * (1 / 8 : ℝ))]
    have hlt2 : √(4 * (1 / 8 : ℝ)) ≠ 1 := fun h ↦ by
      have hsq := congrArg (· ^ 2) h; rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
    refine ((Real.hasDerivAt_arcsin hlt1 hlt2).comp (1 / 8 : ℝ) h4s).const_mul 2 |>.congr_deriv ?_
    dsimp only [id]
    have hsq2 : √(1 / 2 : ℝ) * √(1 / 2 : ℝ) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
    have hne2 : √(1 / 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [Real.sq_sqrt (by norm_num), show (4 : ℝ) * (1 / 8) = 1 / 2 by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    field_simp [hne2]; linear_combination -8 * hsq2
  have hdg : HasDerivAt g (4 / sphereFactor 4 (1 / 8) - 8) (1 / 8) :=
    (hg1.fun_sub hg2).congr_deriv (by ring)
  have hu_diff : DifferentiableAt ℝ (fun t ↦ √(sphereFactor 4 t) * ψrep t) (1 / 8) := by
    have hcd := contDiffOn_exp_groundState isOpen_Ioo
      (fun _ hs ↦ sphereFactor_pos hκ4 hs) (contDiffOn_sphereFactor hκ4)
      (contDiffOn_fiveTermSuperpotential hκ4 (-2) 4 4 2 0)
      (fun _ hs ↦ hasDerivAt_genFiveTermPhase (-2) 4 4 2 0 hκ4 hs) 1
    have hψ_at := (hcd.contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt (by norm_num)
    have hψ_diff : DifferentiableAt ℝ ψrep (1 / 8) :=
      hψ_at.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun s hs ↦
        (extTwoCDSIGroundState_eq_genFiveTermState 4 (-2) 4 4 2 ▸
          exp_neg_genFiveTermPhase_eq (-2) 4 4 2 0 hκ4 hs).symm)
    exact ((differentiableAt_sphereFactor hκ4 hr).sqrt hfpos.ne').mul hψ_diff
  have hann : √(sphereFactor 4 (1 / 8)) * deriv (fun t ↦ √(sphereFactor 4 t) * ψrep t) (1 / 8) +
      extTwoSuperpotentialAnsatz 4 (-2) 4 4 2 (1 / 8) * ψrep (1 / 8) = 0 := by
    simpa only [dsusyOpNeg_def, ψrep] using
      dsusyOpNeg_extTwoCDSIGroundState (ξ := -2) (η := 4) (ζ := 4) (σ := 2) hκ4 hr
  rw [dsusyOpNeg_def]
  have hprod : (fun t ↦ √(sphereFactor 4 t) * (ψrep t * Real.exp (g t))) =
      fun t ↦ (√(sphereFactor 4 t) * ψrep t) * Real.exp (g t) := funext fun _ ↦ by ring
  rw [hprod, (hu_diff.hasDerivAt.fun_mul hdg.exp).deriv]
  have hlin : √(sphereFactor 4 (1 / 8)) *
      (deriv (fun t ↦ √(sphereFactor 4 t) * ψrep t) (1 / 8) * Real.exp (g (1 / 8)) +
        √(sphereFactor 4 (1 / 8)) * ψrep (1 / 8) *
          (Real.exp (g (1 / 8)) * (4 / sphereFactor 4 (1 / 8) - 8))) +
      extTwoSuperpotentialAnsatz 4 (-2) 4 4 2 (1 / 8) * (ψrep (1 / 8) * Real.exp (g (1 / 8))) =
      sphereFactor 4 (1 / 8) * ψrep (1 / 8) * Real.exp (g (1 / 8)) *
        (4 / sphereFactor 4 (1 / 8) - 8) := by
    have hsqf := Real.mul_self_sqrt hfpos.le
    linear_combination Real.exp (g (1 / 8)) * hann +
      ψrep (1 / 8) * Real.exp (g (1 / 8)) * (4 / sphereFactor 4 (1 / 8) - 8) * hsqf
  rw [hlin]
  have hψpos : 0 < ψrep (1 / 8) := by
    dsimp only [ψrep]; rw [extTwoCDSIGroundState_def]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.exp_pos _))
      (Real.rpow_pos_of_pos hfpos _)
  have hdiff_ne : 4 / sphereFactor 4 (1 / 8) - 8 ≠ 0 := fun h0 ↦ by
    have hf_eq : sphereFactor 4 (1 / 8) = 1 / 2 := by
      have h1 : 4 / sphereFactor 4 (1 / 8) = 8 := sub_eq_zero.mp h0
      rw [div_eq_iff hfpos.ne'] at h1; linarith
    have hsqf := sq_sphereFactor_of_mem_Ioo hκ4 hr; rw [hf_eq] at hsqf; norm_num at hsqf
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hfpos.ne' hψpos.ne') (Real.exp_pos _).ne') hdiff_ne

/-- Partner potential coefficient map `B ↦ B'` for the CDSI translation `L ↦ L + 1`, `Q ↦ Q` in
the `m = 2` extension. -/
noncomputable def extTwoPartnerCoeff (κ : ℝ) (B : ℕ → ℝ) : ℕ → ℝ
  | 1 => B 1
  | 2 => B 2 + B 3 / √(κ * B 4) + 2
  | 3 => B 3 + 4 * √(κ * B 4)
  | 4 => B 4
  | _ => 0

/-- Definitional characterization of `extTwoPartnerCoeff`. -/
theorem extTwoPartnerCoeff_def (κ : ℝ) (B : ℕ → ℝ) (k : ℕ) :
    extTwoPartnerCoeff κ B k = match k with
      | 1 => B 1 | 2 => B 2 + B 3 / √(κ * B 4) + 2 | 3 => B 3 + 4 * √(κ * B 4)
      | 4 => B 4 | _ => 0 := by rfl

@[simp] private lemma extTwoPartnerCoeff_one (κ : ℝ) (B : ℕ → ℝ) :
    extTwoPartnerCoeff κ B 1 = B 1 := rfl
@[simp] private lemma extTwoPartnerCoeff_two (κ : ℝ) (B : ℕ → ℝ) :
    extTwoPartnerCoeff κ B 2 = B 2 + B 3 / √(κ * B 4) + 2 := rfl
@[simp] private lemma extTwoPartnerCoeff_three (κ : ℝ) (B : ℕ → ℝ) :
    extTwoPartnerCoeff κ B 3 = B 3 + 4 * √(κ * B 4) := rfl
@[simp] private lemma extTwoPartnerCoeff_four (κ : ℝ) (B : ℕ → ℝ) :
    extTwoPartnerCoeff κ B 4 = B 4 := rfl

/-- Conditionally deformed shape invariance of `V₁` for `m = 2`: under `extTwoCDSIConstraint₁`,
the partner potential `V₂` has the same `m = 2` extended Kepler–Coulomb functional form with
`L' = L + 1`, `Q' = Q`, `B' = extTwoPartnerCoeff κ B`, and remainder `R = -E₀`. -/
theorem dsusyPartnerPot₂_extTwoCDSI {κ L Q r : ℝ} {B : ℕ → ℝ}
    (hκ : 0 < κ) (hL : L ≠ -1) (hB₄ : 0 < B 4) (hc₁ : extTwoCDSIConstraint₁ κ L Q B)
    (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    dsusyPartnerPot₂ (sphereFactor κ)
      (extTwoSuperpotentialAnsatz κ (-L - 1) (Q / (2 * (L + 1)) - √(κ * B 4))
        (κ * (B 3 / (2 * √(κ * B 4)) + 1)) √(κ * B 4)) r =
      extendedKCPotential κ (L + 1) Q 2 (extTwoPartnerCoeff κ B) r -
        extTwoCDSIEnergy₀ κ L Q (B 3) (B 4) := by
  rw [dsusyPartnerPot₂_extTwoSuperpotentialAnsatz hκ hr, extTwoCDSIEnergy₀_def,
    extendedKCPotential_two]
  simp only [extTwoPartnerCoeff_one, extTwoPartnerCoeff_two, extTwoPartnerCoeff_three,
    extTwoPartnerCoeff_four]
  rw [extTwoCDSIConstraint₁_def] at hc₁; rcases hc₁ with ⟨hB1, hB2⟩
  have hsq : √(κ * B 4) ^ 2 = κ * B 4 := Real.sq_sqrt (mul_pos hκ hB₄).le
  have hsne : √(κ * B 4) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hκ hB₄)).ne'
  have hL1 : L + 1 ≠ 0 := fun h ↦ hL (by linarith)
  have hκne := hκ.ne'
  have hc_const : -κ * (-L - 1) ^ 2 + 2 * (-L - 1) * (κ * (B 3 / (2 * √(κ * B 4)) + 1)) +
      (Q / (2 * (L + 1)) - √(κ * B 4)) ^ 2 - (κ * (B 3 / (2 * √(κ * B 4)) + 1)) ^ 2 / κ =
      -(κ * (B 3 / (2 * √(κ * B 4)) + L + 2) ^ 2 - (Q / (2 * (L + 1)) - √(κ * B 4)) ^ 2) := by
    field_simp; ring
  have hc_Q : 2 * (-L - 1) * (Q / (2 * (L + 1)) - √(κ * B 4) + √(κ * B 4)) = -Q := by
    field_simp; ring
  have hc_B1 : 2 * ((Q / (2 * (L + 1)) - √(κ * B 4)) * (κ * (B 3 / (2 * √(κ * B 4)) + 1)) +
      κ * (-L - 1) * √(κ * B 4)) = κ * B 1 := by rw [hB1]; ring
  have hc_B2 : 2 * (Q / (2 * (L + 1)) - √(κ * B 4)) * √(κ * B 4) +
      κ * (B 3 / (2 * √(κ * B 4)) + 1) * (κ * (B 3 / (2 * √(κ * B 4)) + 1) + κ) / κ =
      κ * (B 2 + B 3 / √(κ * B 4) + 2) := by rw [hB2]; field_simp; ring
  have hc_B3 : 2 * √(κ * B 4) * (κ * (B 3 / (2 * √(κ * B 4)) + 1) + κ) =
      κ * (B 3 + 4 * √(κ * B 4)) := by field_simp; ring
  rw [show (-L - 1) * (-L - 1 - 1) = (L + 1) * (L + 1 + 1) by ring,
    hc_const, hc_Q, hc_B1, hc_B2, hc_B3, hsq]
  ring

/-- Second-step CDSI partner ground-state energy `E'₀` for `m = 2`. -/
noncomputable def extTwoCDSIEnergy₁ (κ L Q B₃ B₄ : ℝ) : ℝ :=
  κ * (B₃ / (2 * √(κ * B₄)) + L + 5) ^ 2 - (Q / (2 * (L + 2)) - √(κ * B₄)) ^ 2

/-- Definitional expansion of `extTwoCDSIEnergy₁`. -/
theorem extTwoCDSIEnergy₁_def (κ L Q B₃ B₄ : ℝ) :
    extTwoCDSIEnergy₁ κ L Q B₃ B₄ =
      κ * (B₃ / (2 * √(κ * B₄)) + L + 5) ^ 2 - (Q / (2 * (L + 2)) - √(κ * B₄)) ^ 2 := by rfl

/-- Second-step CDSI parameter constraints on `(B₁, B₂)` obtained from the partner Riccati
system. -/
def extTwoCDSIConstraint₂ (κ L Q : ℝ) (B : ℕ → ℝ) : Prop :=
  B 1 = 2 * (Q / (2 * (L + 2)) - √(κ * B 4)) * (B 3 / (2 * √(κ * B 4)) + 3) -
      2 * (L + 2) * √(κ * B 4) ∧
    B 2 = (2 * (Q / (2 * (L + 2)) - √(κ * B 4)) * √(κ * B 4) +
      κ * ((B 3 / (2 * √(κ * B 4))) ^ 2 + 3 * (B 3 / (2 * √(κ * B 4))) + 4)) / κ

/-- Definitional expansion of `extTwoCDSIConstraint₂`. -/
theorem extTwoCDSIConstraint₂_def (κ L Q : ℝ) (B : ℕ → ℝ) :
    extTwoCDSIConstraint₂ κ L Q B ↔
      B 1 = 2 * (Q / (2 * (L + 2)) - √(κ * B 4)) * (B 3 / (2 * √(κ * B 4)) + 3) -
          2 * (L + 2) * √(κ * B 4) ∧
        B 2 = (2 * (Q / (2 * (L + 2)) - √(κ * B 4)) * √(κ * B 4) +
          κ * ((B 3 / (2 * √(κ * B 4))) ^ 2 + 3 * (B 3 / (2 * √(κ * B 4))) + 4)) / κ := by rfl

/-- Unique resolution of the second-step partner Riccati system for `(ξ', η', ζ', σ')`, `E'₀`,
and `extTwoCDSIConstraint₂` for all `-1 < L`, `0 < Q`, `0 < B 4`, `ξ' ≤ 0`, and `0 < σ'`. -/
theorem extTwoSecondStepRiccatiSystem_iff {κ L Q E'₀ ξ' η' ζ' σ' : ℝ} {B : ℕ → ℝ}
    (hκ : 0 < κ) (hL : -1 < L) (hQ : 0 < Q) (hB₄ : 0 < B 4) (hξ' : ξ' ≤ 0) (hσ' : 0 < σ') :
    let B' := extTwoPartnerCoeff κ B
    (ξ' * (ξ' + 1) = (L + 1) * (L + 2) ∧
      -κ * ξ' ^ 2 + 2 * ξ' * ζ' + η' ^ 2 - ζ' ^ 2 / κ = -E'₀ ∧
      2 * ξ' * (η' + σ') = -Q ∧
      2 * (η' * ζ' + κ * ξ' * σ') = κ * B' 1 ∧
      2 * η' * σ' + ζ' * (ζ' - κ) / κ = κ * B' 2 ∧
      2 * σ' * (ζ' - κ) = κ * B' 3 ∧
      σ' ^ 2 = κ * B' 4) ↔
      (ξ' = -L - 2 ∧ σ' = √(κ * B 4) ∧ η' = Q / (2 * (L + 2)) - √(κ * B 4) ∧
        ζ' = κ * (B 3 / (2 * √(κ * B 4)) + 3) ∧ E'₀ = extTwoCDSIEnergy₁ κ L Q (B 3) (B 4) ∧
        extTwoCDSIConstraint₂ κ L Q B) := by
  intro B'
  have hstep := extTwoRiccatiSystem_iff (L := L + 1) (B := B') (E₀ := E'₀)
    (ξ := ξ') (η := η') (ζ := ζ') (σ := σ') hκ (by linarith) hQ (by simpa [B'] using hB₄)
    (Or.inl (by linarith)) hξ' hσ'
  rw [show L + 1 + 1 = L + 2 by ring] at hstep
  rw [hstep]
  have hsne : √(κ * B 4) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hκ hB₄)).ne'
  have hκne := hκ.ne'
  have hB3_shift : (B 3 + 4 * √(κ * B 4)) / (2 * √(κ * B 4)) =
      B 3 / (2 * √(κ * B 4)) + 2 := by field_simp; ring
  simp only [B', extTwoCDSIConstraint₁_def, extTwoCDSIConstraint₂_def, extTwoCDSIEnergy₀_def,
    extTwoCDSIEnergy₁_def, extTwoPartnerCoeff_one, extTwoPartnerCoeff_two,
    extTwoPartnerCoeff_three, extTwoPartnerCoeff_four, hB3_shift,
    show L + 1 + 1 = L + 2 by ring]
  refine and_congr (by constructor <;> intro h <;> linarith)
    (and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr (by rw [show B 3 / (2 * √(κ * B 4)) + 2 + 1 =
          B 3 / (2 * √(κ * B 4)) + 3 by ring])
        (and_congr (by rw [show B 3 / (2 * √(κ * B 4)) + 2 + (L + 1) + 2 =
            B 3 / (2 * √(κ * B 4)) + L + 5 by ring]) ?_))))
  refine and_congr (by rw [show B 3 / (2 * √(κ * B 4)) + 2 + 1 =
      B 3 / (2 * √(κ * B 4)) + 3 by ring]) ?_
  rw [eq_div_iff hκne, eq_div_iff hκne]
  constructor <;> intro h <;> (field_simp at h ⊢; linarith)

/-! ### 2. Second Extension (`m = 2`): Unique Compatibility and QES Bound-State Pair -/

/-- Closed-form rational potential coefficients `B₁, B₂, B₃, B₄` of the QES second extension
(`m = 2`) in terms of `(κ, L, 𝒬)`. -/
noncomputable def extTwoCoeff (κ L 𝒬 : ℝ) : ℕ → ℝ
  | 1 => 2 * 𝒬 * (2 * (L + 1) * (L + 2) * 𝒬 ^ 4 - 3 * κ * 𝒬 ^ 2 -
      6 * κ ^ 2 * (L ^ 2 + 3 * L + 3)) / (𝒬 ^ 2 + 3 * κ) ^ 2
  | 2 => (2 * (4 * L ^ 2 + 10 * L + 7) * 𝒬 ^ 4 + κ * (4 * L ^ 2 + 3) * 𝒬 ^ 2 +
      18 * κ ^ 2) / (𝒬 ^ 2 + 3 * κ) ^ 2
  | 3 => 2 * κ * (2 * L + 3) * 𝒬 * ((2 * L + 1) * 𝒬 ^ 2 - 6 * κ) / (𝒬 ^ 2 + 3 * κ) ^ 2
  | 4 => κ * (2 * L + 3) ^ 2 * 𝒬 ^ 2 / (𝒬 ^ 2 + 3 * κ) ^ 2
  | _ => 0

/-- Definitional characterization of `extTwoCoeff`. -/
theorem extTwoCoeff_def (κ L 𝒬 : ℝ) (k : ℕ) :
    extTwoCoeff κ L 𝒬 k = match k with
      | 1 => 2 * 𝒬 * (2 * (L + 1) * (L + 2) * 𝒬 ^ 4 - 3 * κ * 𝒬 ^ 2 -
          6 * κ ^ 2 * (L ^ 2 + 3 * L + 3)) / (𝒬 ^ 2 + 3 * κ) ^ 2
      | 2 => (2 * (4 * L ^ 2 + 10 * L + 7) * 𝒬 ^ 4 + κ * (4 * L ^ 2 + 3) * 𝒬 ^ 2 +
          18 * κ ^ 2) / (𝒬 ^ 2 + 3 * κ) ^ 2
      | 3 => 2 * κ * (2 * L + 3) * 𝒬 * ((2 * L + 1) * 𝒬 ^ 2 - 6 * κ) / (𝒬 ^ 2 + 3 * κ) ^ 2
      | 4 => κ * (2 * L + 3) ^ 2 * 𝒬 ^ 2 / (𝒬 ^ 2 + 3 * κ) ^ 2
      | _ => 0 := by rfl

@[simp] private lemma extTwoCoeff_one (κ L 𝒬 : ℝ) :
    extTwoCoeff κ L 𝒬 1 = 2 * 𝒬 * (2 * (L + 1) * (L + 2) * 𝒬 ^ 4 - 3 * κ * 𝒬 ^ 2 -
      6 * κ ^ 2 * (L ^ 2 + 3 * L + 3)) / (𝒬 ^ 2 + 3 * κ) ^ 2 := rfl
@[simp] private lemma extTwoCoeff_two (κ L 𝒬 : ℝ) :
    extTwoCoeff κ L 𝒬 2 = (2 * (4 * L ^ 2 + 10 * L + 7) * 𝒬 ^ 4 + κ * (4 * L ^ 2 + 3) * 𝒬 ^ 2 +
      18 * κ ^ 2) / (𝒬 ^ 2 + 3 * κ) ^ 2 := rfl
@[simp] private lemma extTwoCoeff_three (κ L 𝒬 : ℝ) :
    extTwoCoeff κ L 𝒬 3 = 2 * κ * (2 * L + 3) * 𝒬 * ((2 * L + 1) * 𝒬 ^ 2 - 6 * κ) /
      (𝒬 ^ 2 + 3 * κ) ^ 2 := rfl
@[simp] private lemma extTwoCoeff_four (κ L 𝒬 : ℝ) :
    extTwoCoeff κ L 𝒬 4 = κ * (2 * L + 3) ^ 2 * 𝒬 ^ 2 / (𝒬 ^ 2 + 3 * κ) ^ 2 := rfl

/-- Strict positivity `0 < extTwoCoeff κ L 𝒬 4` of the leading confining coefficient for `0 < κ`,
`-3 / 2 < L`, and `0 < 𝒬`. -/
theorem extTwoCoeff_four_pos {κ L 𝒬 : ℝ} (hκ : 0 < κ) (hL : -(3 / 2 : ℝ) < L) (h𝒬 : 0 < 𝒬) :
    0 < extTwoCoeff κ L 𝒬 4 := by
  rw [extTwoCoeff_four]; have h2L3 : 0 < 2 * L + 3 := by linarith
  positivity

/-- Exact compatibility equivalence for `m = 2`: for `0 < κ`, `-1 < L`, `0 < Q`, and `0 < B 4`,
the first-step and second-step CDSI constraint pairs hold simultaneously if and only if
`B₁, B₂, B₃, B₄` equal `extTwoCoeff κ L (kcReducedCharge L Q)`. -/
theorem extTwoCDSIConstraints_iff {κ L Q : ℝ} {B : ℕ → ℝ}
    (hκ : 0 < κ) (hL : -1 < L) (hQ : 0 < Q) (hB₄ : 0 < B 4) :
    (extTwoCDSIConstraint₁ κ L Q B ∧ extTwoCDSIConstraint₂ κ L Q B) ↔
      (B 1 = extTwoCoeff κ L (kcReducedCharge L Q) 1 ∧
        B 2 = extTwoCoeff κ L (kcReducedCharge L Q) 2 ∧
        B 3 = extTwoCoeff κ L (kcReducedCharge L Q) 3 ∧
        B 4 = extTwoCoeff κ L (kcReducedCharge L Q) 4) := by
  set 𝒬 := kcReducedCharge L Q
  have hL1 : L ≠ -1 := by linarith
  have hL2 : L ≠ -2 := by linarith
  have h2L3_pos : 0 < 2 * L + 3 := by linarith
  have h𝒬_pos : 0 < 𝒬 := kcReducedCharge_pos hL hQ
  have hden_pos : 0 < 𝒬 ^ 2 + 3 * κ := by positivity
  have hQ1 : Q / (2 * (L + 1)) = (L + 2) * 𝒬 := div_two_mul_add_one_eq_kcReducedCharge hL1 hL2
  have hQ2 : Q / (2 * (L + 2)) = (L + 1) * 𝒬 := div_two_mul_add_two_eq_kcReducedCharge hL1 hL2
  rw [extTwoCDSIConstraint₁_def, extTwoCDSIConstraint₂_def, hQ1, hQ2]
  simp only [extTwoCoeff_one, extTwoCoeff_two, extTwoCoeff_three, extTwoCoeff_four]
  have hκne := hκ.ne'; have hden_ne := hden_pos.ne'
  constructor
  · rintro ⟨⟨hb1a, hb2a⟩, ⟨hb1b, hb2b⟩⟩
    set σ := √(κ * B 4)
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (mul_pos hκ hB₄)
    have hσ_ne := hσ_pos.ne'
    have hσ_sq : σ ^ 2 = κ * B 4 := Real.sq_sqrt (mul_pos hκ hB₄).le
    have hB3_rel : B 3 = 2 * 𝒬 * σ ^ 2 / κ - 4 * σ := by
      have hd2 : (2 * ((L + 1) * 𝒬 - σ) * σ +
          κ * ((B 3 / (2 * σ)) ^ 2 + 3 * (B 3 / (2 * σ)) + 4)) / κ -
          (2 * ((L + 2) * 𝒬 - σ) * σ + κ * (B 3 / (2 * σ) + 1) * (B 3 / (2 * σ))) / κ = 0 := by
        rw [← hb2b, ← hb2a, sub_self]
      have hlin : κ * B 3 - (2 * 𝒬 * σ ^ 2 - 4 * κ * σ) = 0 := by
        have hstep : ((2 * ((L + 1) * 𝒬 - σ) * σ +
            κ * ((B 3 / (2 * σ)) ^ 2 + 3 * (B 3 / (2 * σ)) + 4)) / κ -
            (2 * ((L + 2) * 𝒬 - σ) * σ +
              κ * (B 3 / (2 * σ) + 1) * (B 3 / (2 * σ))) / κ) * (κ * σ) =
            κ * B 3 - (2 * 𝒬 * σ ^ 2 - 4 * κ * σ) := by field_simp; ring
        rw [hd2, zero_mul] at hstep; exact hstep.symm
      rw [show 2 * 𝒬 * σ ^ 2 / κ - 4 * σ = (2 * 𝒬 * σ ^ 2 - 4 * κ * σ) / κ by field_simp,
        eq_div_iff hκne]; linarith
    have hσ_val : σ = κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 3 * κ) := by
      have hd1 : (2 * ((L + 1) * 𝒬 - σ) * (B 3 / (2 * σ) + 3) - 2 * (L + 2) * σ) -
          (2 * ((L + 2) * 𝒬 - σ) * (B 3 / (2 * σ) + 1) - 2 * (L + 1) * σ) = 0 := by
        rw [← hb1b, ← hb1a, sub_self]
      rw [hB3_rel] at hd1
      have hstep : ((2 * ((L + 1) * 𝒬 - σ) * ((2 * 𝒬 * σ ^ 2 / κ - 4 * σ) / (2 * σ) + 3) -
          2 * (L + 2) * σ) -
          (2 * ((L + 2) * 𝒬 - σ) * ((2 * 𝒬 * σ ^ 2 / κ - 4 * σ) / (2 * σ) + 1) -
            2 * (L + 1) * σ)) * κ =
          2 * (κ * (2 * L + 3) * 𝒬 - (𝒬 ^ 2 + 3 * κ) * σ) := by field_simp; ring
      rw [hd1, zero_mul] at hstep; rw [eq_div_iff hden_ne]; linarith
    have hB4_val : B 4 = κ * (2 * L + 3) ^ 2 * 𝒬 ^ 2 / (𝒬 ^ 2 + 3 * κ) ^ 2 := by
      have h1 : κ * B 4 = σ ^ 2 := hσ_sq.symm
      rw [hσ_val] at h1; apply mul_left_cancel₀ hκne; rw [h1]; field_simp
    have hB3_val : B 3 =
        2 * κ * (2 * L + 3) * 𝒬 * ((2 * L + 1) * 𝒬 ^ 2 - 6 * κ) / (𝒬 ^ 2 + 3 * κ) ^ 2 := by
      rw [hB3_rel, hσ_val]; field_simp; ring
    refine ⟨by rw [hb1a, hB3_val, hσ_val]; field_simp; ring,
      by rw [hb2a, hB3_val, hσ_val]; field_simp; ring, hB3_val, hB4_val⟩
  · rintro ⟨hB1, hB2, hB3, hB4⟩
    have hsqrt_val : √(κ * B 4) = κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 3 * κ) := by
      have hsq_eq : κ * B 4 = (κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 3 * κ)) ^ 2 := by
        rw [hB4]; field_simp
      rw [hsq_eq, Real.sqrt_sq (by positivity)]
    have hs0_ne : κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 3 * κ) ≠ 0 := by positivity
    rw [hsqrt_val, hB1, hB2, hB3]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (field_simp; ring)

/-- First superpotential `W(r)` of the QES second extension (`m = 2`). -/
noncomputable def extTwoSuperpotential₁ (κ L 𝒬 r : ℝ) : ℝ :=
  -(L + 1) / r * sphereFactor κ r + 𝒬 * ((L + 2) * 𝒬 ^ 2 + κ * (L + 3)) / (𝒬 ^ 2 + 3 * κ) +
    κ * (2 * (L + 1) * 𝒬 ^ 2 - 3 * κ) / (𝒬 ^ 2 + 3 * κ) * r / sphereFactor κ r +
    κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 3 * κ) / sphereFactor κ r ^ 2

/-- Definitional expansion of `extTwoSuperpotential₁`. -/
theorem extTwoSuperpotential₁_def (κ L 𝒬 r : ℝ) :
    extTwoSuperpotential₁ κ L 𝒬 r =
      -(L + 1) / r * sphereFactor κ r +
        𝒬 * ((L + 2) * 𝒬 ^ 2 + κ * (L + 3)) / (𝒬 ^ 2 + 3 * κ) +
        κ * (2 * (L + 1) * 𝒬 ^ 2 - 3 * κ) / (𝒬 ^ 2 + 3 * κ) * r / sphereFactor κ r +
        κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 3 * κ) / sphereFactor κ r ^ 2 := by rfl

/-- Partner superpotential `W'(r)` of the QES second extension (`m = 2`). -/
noncomputable def extTwoSuperpotential₂ (κ L 𝒬 r : ℝ) : ℝ :=
  -(L + 2) / r * sphereFactor κ r + 𝒬 * ((L + 1) * 𝒬 ^ 2 + κ * L) / (𝒬 ^ 2 + 3 * κ) +
    κ * (2 * (L + 2) * 𝒬 ^ 2 + 3 * κ) / (𝒬 ^ 2 + 3 * κ) * r / sphereFactor κ r +
    κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 3 * κ) / sphereFactor κ r ^ 2

/-- Definitional expansion of `extTwoSuperpotential₂`. -/
theorem extTwoSuperpotential₂_def (κ L 𝒬 r : ℝ) :
    extTwoSuperpotential₂ κ L 𝒬 r =
      -(L + 2) / r * sphereFactor κ r + 𝒬 * ((L + 1) * 𝒬 ^ 2 + κ * L) / (𝒬 ^ 2 + 3 * κ) +
        κ * (2 * (L + 2) * 𝒬 ^ 2 + 3 * κ) / (𝒬 ^ 2 + 3 * κ) * r / sphereFactor κ r +
        κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 3 * κ) / sphereFactor κ r ^ 2 := by rfl

/-- Ground-state energy `E₀` of the QES second extension (`m = 2`). -/
noncomputable def extTwoEnergy₀ (κ L 𝒬 : ℝ) : ℝ :=
  9 * κ * (((L + 1) * 𝒬 ^ 2 + κ * L) / (𝒬 ^ 2 + 3 * κ)) ^ 2 -
    𝒬 ^ 2 * (((L + 2) * 𝒬 ^ 2 + κ * (L + 3)) / (𝒬 ^ 2 + 3 * κ)) ^ 2

/-- Definitional expansion of `extTwoEnergy₀`. -/
theorem extTwoEnergy₀_def (κ L 𝒬 : ℝ) :
    extTwoEnergy₀ κ L 𝒬 =
      9 * κ * (((L + 1) * 𝒬 ^ 2 + κ * L) / (𝒬 ^ 2 + 3 * κ)) ^ 2 -
        𝒬 ^ 2 * (((L + 2) * 𝒬 ^ 2 + κ * (L + 3)) / (𝒬 ^ 2 + 3 * κ)) ^ 2 := by rfl

/-- First-excited-state energy `E₁` of the QES second extension (`m = 2`). -/
noncomputable def extTwoEnergy₁ (κ L 𝒬 : ℝ) : ℝ :=
  9 * κ * (((L + 2) * 𝒬 ^ 2 + κ * (L + 3)) / (𝒬 ^ 2 + 3 * κ)) ^ 2 -
    𝒬 ^ 2 * (((L + 1) * 𝒬 ^ 2 + κ * L) / (𝒬 ^ 2 + 3 * κ)) ^ 2

/-- Definitional expansion of `extTwoEnergy₁`. -/
theorem extTwoEnergy₁_def (κ L 𝒬 : ℝ) :
    extTwoEnergy₁ κ L 𝒬 =
      9 * κ * (((L + 2) * 𝒬 ^ 2 + κ * (L + 3)) / (𝒬 ^ 2 + 3 * κ)) ^ 2 -
        𝒬 ^ 2 * (((L + 1) * 𝒬 ^ 2 + κ * L) / (𝒬 ^ 2 + 3 * κ)) ^ 2 := by rfl

/-- Unnormalized ground-state wavefunction `ψ₀(r)` of the QES second extension (`m = 2`). -/
noncomputable def extTwoGroundState (κ L 𝒬 r : ℝ) : ℝ :=
  r ^ (L + 1) * sphereFactor κ r ^ (((4 * L + 3) * 𝒬 ^ 2 - 9 * κ) / (2 * (𝒬 ^ 2 + 3 * κ))) *
    Real.exp (-(𝒬 / √κ * (((L + 2) * 𝒬 ^ 2 + κ * (L + 3)) / (𝒬 ^ 2 + 3 * κ)) *
        Real.arcsin (√κ * r)) -
      κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 3 * κ) * r / sphereFactor κ r)

/-- Definitional expansion of `extTwoGroundState`. -/
theorem extTwoGroundState_def (κ L 𝒬 r : ℝ) :
    extTwoGroundState κ L 𝒬 r =
      r ^ (L + 1) *
        sphereFactor κ r ^ (((4 * L + 3) * 𝒬 ^ 2 - 9 * κ) / (2 * (𝒬 ^ 2 + 3 * κ))) *
        Real.exp (-(𝒬 / √κ * (((L + 2) * 𝒬 ^ 2 + κ * (L + 3)) / (𝒬 ^ 2 + 3 * κ)) *
            Real.arcsin (√κ * r)) -
          κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 3 * κ) * r / sphereFactor κ r) := by rfl

/-- Partner ground-state wavefunction `ψ'₀(r)` of the QES second extension (`m = 2`). -/
noncomputable def extTwoPartnerGroundState (κ L 𝒬 r : ℝ) : ℝ :=
  r ^ (L + 2) * sphereFactor κ r ^ (((4 * L + 7) * 𝒬 ^ 2 + 3 * κ) / (2 * (𝒬 ^ 2 + 3 * κ))) *
    Real.exp (-(𝒬 / √κ * (((L + 1) * 𝒬 ^ 2 + κ * L) / (𝒬 ^ 2 + 3 * κ)) *
        Real.arcsin (√κ * r)) -
      κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 3 * κ) * r / sphereFactor κ r)

/-- Definitional expansion of `extTwoPartnerGroundState`. -/
theorem extTwoPartnerGroundState_def (κ L 𝒬 r : ℝ) :
    extTwoPartnerGroundState κ L 𝒬 r =
      r ^ (L + 2) *
        sphereFactor κ r ^ (((4 * L + 7) * 𝒬 ^ 2 + 3 * κ) / (2 * (𝒬 ^ 2 + 3 * κ))) *
        Real.exp (-(𝒬 / √κ * (((L + 1) * 𝒬 ^ 2 + κ * L) / (𝒬 ^ 2 + 3 * κ)) *
            Real.arcsin (√κ * r)) -
          κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 3 * κ) * r / sphereFactor κ r) := by rfl

/-- Unnormalized first-excited-state wavefunction `ψ₁(r)` of the QES second extension (`m = 2`). -/
noncomputable def extTwoExcitedState (κ L 𝒬 r : ℝ) : ℝ :=
  r ^ (L + 1) * sphereFactor κ r ^ (((4 * L + 3) * 𝒬 ^ 2 - 9 * κ) / (2 * (𝒬 ^ 2 + 3 * κ))) *
    Real.exp (-(𝒬 / √κ * (((L + 1) * 𝒬 ^ 2 + κ * L) / (𝒬 ^ 2 + 3 * κ)) *
        Real.arcsin (√κ * r)) -
      κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 3 * κ) * r / sphereFactor κ r) *
    ((-1 + 3 * ((𝒬 ^ 2 + κ) / (𝒬 ^ 2 + 3 * κ)) * κ * r ^ 2) * sphereFactor κ r +
      𝒬 * r * (1 - ((𝒬 ^ 2 + κ) / (𝒬 ^ 2 + 3 * κ)) * κ * r ^ 2))

/-- Definitional expansion of `extTwoExcitedState`. -/
theorem extTwoExcitedState_def (κ L 𝒬 r : ℝ) :
    extTwoExcitedState κ L 𝒬 r =
      r ^ (L + 1) *
        sphereFactor κ r ^ (((4 * L + 3) * 𝒬 ^ 2 - 9 * κ) / (2 * (𝒬 ^ 2 + 3 * κ))) *
        Real.exp (-(𝒬 / √κ * (((L + 1) * 𝒬 ^ 2 + κ * L) / (𝒬 ^ 2 + 3 * κ)) *
            Real.arcsin (√κ * r)) -
          κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 3 * κ) * r / sphereFactor κ r) *
        ((-1 + 3 * ((𝒬 ^ 2 + κ) / (𝒬 ^ 2 + 3 * κ)) * κ * r ^ 2) * sphereFactor κ r +
          𝒬 * r * (1 - ((𝒬 ^ 2 + κ) / (𝒬 ^ 2 + 3 * κ)) * κ * r ^ 2)) := by rfl

private lemma extTwoSuperpotential₁_eq_gen (κ L 𝒬 : ℝ) :
    extTwoSuperpotential₁ κ L 𝒬 = fiveTermSuperpotential κ (-(L + 1))
      (𝒬 * ((L + 2) * 𝒬 ^ 2 + κ * (L + 3)) / (𝒬 ^ 2 + 3 * κ))
      (κ * (2 * (L + 1) * 𝒬 ^ 2 - 3 * κ) / (𝒬 ^ 2 + 3 * κ))
      (κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 3 * κ)) 0 :=
  funext fun r ↦ by
    rw [extTwoSuperpotential₁_def, fiveTermSuperpotential_def]; ring

private lemma extTwoSuperpotential₂_eq_gen (κ L 𝒬 : ℝ) :
    extTwoSuperpotential₂ κ L 𝒬 = fiveTermSuperpotential κ (-(L + 2))
      (𝒬 * ((L + 1) * 𝒬 ^ 2 + κ * L) / (𝒬 ^ 2 + 3 * κ))
      (κ * (2 * (L + 2) * 𝒬 ^ 2 + 3 * κ) / (𝒬 ^ 2 + 3 * κ))
      (κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 3 * κ)) 0 :=
  funext fun r ↦ by
    rw [extTwoSuperpotential₂_def, fiveTermSuperpotential_def]; ring

private lemma extTwoGroundState_eq_gen {κ : ℝ} (hκ : 0 < κ) (L 𝒬 : ℝ) :
    extTwoGroundState κ L 𝒬 = fiveTermState κ (-(L + 1))
      (𝒬 * ((L + 2) * 𝒬 ^ 2 + κ * (L + 3)) / (𝒬 ^ 2 + 3 * κ))
      (κ * (2 * (L + 1) * 𝒬 ^ 2 - 3 * κ) / (𝒬 ^ 2 + 3 * κ))
      (κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 3 * κ)) 0 :=
  funext fun r ↦ by
    rw [extTwoGroundState_def, fiveTermState_def]; simp only [zero_div, sub_zero]
    have hκne := hκ.ne'; have hdne : 𝒬 ^ 2 + 3 * κ ≠ 0 := by positivity
    have hexp : κ * (2 * (L + 1) * 𝒬 ^ 2 - 3 * κ) / (𝒬 ^ 2 + 3 * κ) / κ - 1 / 2 =
        ((4 * L + 3) * 𝒬 ^ 2 - 9 * κ) / (2 * (𝒬 ^ 2 + 3 * κ)) := by field_simp; ring
    rw [neg_neg, hexp]
    congr 2; ring

private lemma extTwoPartnerGroundState_eq_gen {κ : ℝ} (hκ : 0 < κ) (L 𝒬 : ℝ) :
    extTwoPartnerGroundState κ L 𝒬 = fiveTermState κ (-(L + 2))
      (𝒬 * ((L + 1) * 𝒬 ^ 2 + κ * L) / (𝒬 ^ 2 + 3 * κ))
      (κ * (2 * (L + 2) * 𝒬 ^ 2 + 3 * κ) / (𝒬 ^ 2 + 3 * κ))
      (κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 3 * κ)) 0 :=
  funext fun r ↦ by
    rw [extTwoPartnerGroundState_def, fiveTermState_def]; simp only [zero_div, sub_zero]
    have hκne := hκ.ne'; have hdne : 𝒬 ^ 2 + 3 * κ ≠ 0 := by positivity
    have hexp : κ * (2 * (L + 2) * 𝒬 ^ 2 + 3 * κ) / (𝒬 ^ 2 + 3 * κ) / κ - 1 / 2 =
        ((4 * L + 7) * 𝒬 ^ 2 + 3 * κ) / (2 * (𝒬 ^ 2 + 3 * κ)) := by field_simp; ring
    rw [neg_neg, hexp]
    congr 2; ring

/-- Exact Riccati factorization `V₁ + E₀ = V` on `(0, 1 / √κ)` for the QES second extension
(`m = 2`). -/
theorem dsusyPartnerPot₁_extTwoSuperpotential₁ {κ L 𝒬 r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    dsusyPartnerPot₁ (sphereFactor κ) (extTwoSuperpotential₁ κ L 𝒬) r + extTwoEnergy₀ κ L 𝒬 =
      extendedKCPotential κ L (2 * (L + 1) * (L + 2) * 𝒬) 2 (extTwoCoeff κ L 𝒬) r := by
  rw [extTwoSuperpotential₁_eq_gen, dsusyPartnerPot₁_fiveTermSuperpotential hκ hr,
    extTwoEnergy₀_def, extendedKCPotential_two]
  simp only [extTwoCoeff_one, extTwoCoeff_two, extTwoCoeff_three, extTwoCoeff_four,
    mul_zero, zero_pow (by omega : 2 ≠ 0), zero_div, add_zero, sub_zero]
  have hκne := hκ.ne'; have hdne : 𝒬 ^ 2 + 3 * κ ≠ 0 := by positivity
  set η := 𝒬 * ((L + 2) * 𝒬 ^ 2 + κ * (L + 3)) / (𝒬 ^ 2 + 3 * κ)
  set ζ := κ * (2 * (L + 1) * 𝒬 ^ 2 - 3 * κ) / (𝒬 ^ 2 + 3 * κ)
  set σ := κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 3 * κ)
  have hc0 : -κ * (-(L + 1)) ^ 2 + 2 * (-(L + 1)) * ζ + η ^ 2 - ζ ^ 2 / κ +
      (9 * κ * (((L + 1) * 𝒬 ^ 2 + κ * L) / (𝒬 ^ 2 + 3 * κ)) ^ 2 -
        𝒬 ^ 2 * (((L + 2) * 𝒬 ^ 2 + κ * (L + 3)) / (𝒬 ^ 2 + 3 * κ)) ^ 2) = 0 := by
    dsimp only [η, ζ]; field_simp; ring
  have hcQ : 2 * -(L + 1) * (η + σ) = -(2 * (L + 1) * (L + 2) * 𝒬) := by
    dsimp only [η, σ]; field_simp; ring
  have hc1 : 2 * (η * ζ + κ * -(L + 1) * σ) = κ * (2 * 𝒬 * (2 * (L + 1) * (L + 2) * 𝒬 ^ 4 -
      3 * κ * 𝒬 ^ 2 - 6 * κ ^ 2 * (L ^ 2 + 3 * L + 3)) / (𝒬 ^ 2 + 3 * κ) ^ 2) := by
    dsimp only [η, ζ, σ]; field_simp; ring
  have hc2 : 2 * η * σ + ζ * (ζ - κ) / κ = κ * ((2 * (4 * L ^ 2 + 10 * L + 7) * 𝒬 ^ 4 +
      κ * (4 * L ^ 2 + 3) * 𝒬 ^ 2 + 18 * κ ^ 2) / (𝒬 ^ 2 + 3 * κ) ^ 2) := by
    dsimp only [η, ζ, σ]; field_simp; ring
  have hc3 : 2 * σ * (ζ - κ) = κ * (2 * κ * (2 * L + 3) * 𝒬 * ((2 * L + 1) * 𝒬 ^ 2 - 6 * κ) /
      (𝒬 ^ 2 + 3 * κ) ^ 2) := by dsimp only [ζ, σ]; field_simp; ring
  have hc4 : σ ^ 2 = κ * (κ * (2 * L + 3) ^ 2 * 𝒬 ^ 2 / (𝒬 ^ 2 + 3 * κ) ^ 2) := by
    dsimp only [σ]; field_simp
  rw [show -(L + 1) * (-(L + 1) + 1) = L * (L + 1) by ring, hcQ, hc1, hc2, hc3, hc4]
  linear_combination hc0

/-- Exact DSUSY partner compatibility `V₂ + E₀ = V'₁ + E₁` on `(0, 1 / √κ)` for `m = 2`. -/
theorem dsusyPartnerPot₂_extTwoSuperpotential₁ {κ L 𝒬 r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    dsusyPartnerPot₂ (sphereFactor κ) (extTwoSuperpotential₁ κ L 𝒬) r + extTwoEnergy₀ κ L 𝒬 =
      dsusyPartnerPot₁ (sphereFactor κ) (extTwoSuperpotential₂ κ L 𝒬) r +
        extTwoEnergy₁ κ L 𝒬 := by
  rw [extTwoSuperpotential₁_eq_gen, extTwoSuperpotential₂_eq_gen,
    dsusyPartnerPot₂_fiveTermSuperpotential hκ hr,
    dsusyPartnerPot₁_fiveTermSuperpotential hκ hr,
    extTwoEnergy₀_def, extTwoEnergy₁_def]
  simp only [mul_zero, zero_pow (by omega : 2 ≠ 0), zero_div, add_zero, sub_zero]
  have hκne := hκ.ne'; have hdne : 𝒬 ^ 2 + 3 * κ ≠ 0 := by positivity
  set η := 𝒬 * ((L + 2) * 𝒬 ^ 2 + κ * (L + 3)) / (𝒬 ^ 2 + 3 * κ)
  set ζ := κ * (2 * (L + 1) * 𝒬 ^ 2 - 3 * κ) / (𝒬 ^ 2 + 3 * κ)
  set η' := 𝒬 * ((L + 1) * 𝒬 ^ 2 + κ * L) / (𝒬 ^ 2 + 3 * κ)
  set ζ' := κ * (2 * (L + 2) * 𝒬 ^ 2 + 3 * κ) / (𝒬 ^ 2 + 3 * κ)
  set σ := κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 3 * κ)
  have hc0 : -κ * (-(L + 1)) ^ 2 + 2 * -(L + 1) * ζ + η ^ 2 - ζ ^ 2 / κ +
      (9 * κ * (((L + 1) * 𝒬 ^ 2 + κ * L) / (𝒬 ^ 2 + 3 * κ)) ^ 2 -
        𝒬 ^ 2 * (((L + 2) * 𝒬 ^ 2 + κ * (L + 3)) / (𝒬 ^ 2 + 3 * κ)) ^ 2) =
      -κ * (-(L + 2)) ^ 2 + 2 * -(L + 2) * ζ' + η' ^ 2 - ζ' ^ 2 / κ +
      (9 * κ * (((L + 2) * 𝒬 ^ 2 + κ * (L + 3)) / (𝒬 ^ 2 + 3 * κ)) ^ 2 -
        𝒬 ^ 2 * (((L + 1) * 𝒬 ^ 2 + κ * L) / (𝒬 ^ 2 + 3 * κ)) ^ 2) := by
    dsimp only [η, ζ, η', ζ']; field_simp; ring
  have hcQ : 2 * -(L + 1) * (η + σ) = 2 * -(L + 2) * (η' + σ) := by
    dsimp only [η, η', σ]; field_simp; ring
  have hc1 : 2 * (η * ζ + κ * -(L + 1) * σ) = 2 * (η' * ζ' + κ * -(L + 2) * σ) := by
    dsimp only [η, ζ, η', ζ', σ]; field_simp; ring
  have hc2 : 2 * η * σ + ζ * (ζ + κ) / κ = 2 * η' * σ + ζ' * (ζ' - κ) / κ := by
    dsimp only [η, ζ, η', ζ', σ]; field_simp; ring
  have hc3 : 2 * σ * (ζ + κ) = 2 * σ * (ζ' - κ) := by dsimp only [ζ, ζ']; field_simp; ring
  rw [show -(L + 1) * (-(L + 1) - 1) = -(L + 2) * (-(L + 2) + 1) by ring, hcQ, hc1, hc2, hc3]
  linear_combination hc0

/-- Factored energy gap `E₁ - E₀ = (2 L + 3)(𝒬² + κ)(𝒬² + 9 κ) / (𝒬² + 3 κ)` for `m = 2`. -/
theorem extTwoEnergy₁_sub_extTwoEnergy₀ {κ L 𝒬 : ℝ} (hκ : 0 < κ) :
    extTwoEnergy₁ κ L 𝒬 - extTwoEnergy₀ κ L 𝒬 =
      (2 * L + 3) * (𝒬 ^ 2 + κ) * (𝒬 ^ 2 + 9 * κ) / (𝒬 ^ 2 + 3 * κ) := by
  rw [extTwoEnergy₁_def, extTwoEnergy₀_def]
  have hdne : 𝒬 ^ 2 + 3 * κ ≠ 0 := by positivity
  field_simp; ring

/-- Strict energy ordering `extTwoEnergy₀ κ L 𝒬 < extTwoEnergy₁ κ L 𝒬` for `0 < κ` and
`-3 / 2 < L`. -/
theorem extTwoEnergy₀_lt_extTwoEnergy₁ {κ L 𝒬 : ℝ} (hκ : 0 < κ) (hL : -(3 / 2 : ℝ) < L) :
    extTwoEnergy₀ κ L 𝒬 < extTwoEnergy₁ κ L 𝒬 := by
  have hsub := extTwoEnergy₁_sub_extTwoEnergy₀ (L := L) (𝒬 := 𝒬) hκ
  have h2L3 : 0 < 2 * L + 3 := by linarith
  have hpos : 0 < (2 * L + 3) * (𝒬 ^ 2 + κ) * (𝒬 ^ 2 + 9 * κ) / (𝒬 ^ 2 + 3 * κ) := by positivity
  linarith

/-- Annihilation `Â⁻_W ψ₀ = 0` on `(0, 1 / √κ)` for `extTwoGroundState`. -/
theorem dsusyOpNeg_extTwoGroundState {κ L 𝒬 r : ℝ} (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    dsusyOpNeg (sphereFactor κ) (extTwoSuperpotential₁ κ L 𝒬) (extTwoGroundState κ L 𝒬) r = 0 := by
  rw [extTwoSuperpotential₁_eq_gen, extTwoGroundState_eq_gen hκ]
  exact dsusyOpNeg_fiveTermState hκ hr

/-- Annihilation `Â⁻_{W'} ψ'₀ = 0` on `(0, 1 / √κ)` for `extTwoPartnerGroundState`. -/
theorem dsusyOpNeg_extTwoPartnerGroundState {κ L 𝒬 r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    dsusyOpNeg (sphereFactor κ) (extTwoSuperpotential₂ κ L 𝒬)
      (extTwoPartnerGroundState κ L 𝒬) r = 0 := by
  rw [extTwoSuperpotential₂_eq_gen, extTwoPartnerGroundState_eq_gen hκ]
  exact dsusyOpNeg_fiveTermState hκ hr

/-- Pointwise algebraic identity `(W'(r) + W(r)) ψ'₀(r) = (2 L + 3) ψ₁(r)` on `(0, 1 / √κ)` for
`m = 2`. -/
theorem extTwoPartnerSuperpotential_add_mul_partnerGroundState {κ L 𝒬 r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    (extTwoSuperpotential₂ κ L 𝒬 r + extTwoSuperpotential₁ κ L 𝒬 r) *
      extTwoPartnerGroundState κ L 𝒬 r = (2 * L + 3) * extTwoExcitedState κ L 𝒬 r := by
  have hfpos := sphereFactor_pos hκ hr; have hdne : 𝒬 ^ 2 + 3 * κ ≠ 0 := by positivity
  have hr_split : r ^ (L + 2) = r ^ (L + 1) * r := by
    rw [show L + 2 = (L + 1) + 1 by ring, Real.rpow_add_one hr.1.ne']
  have hf_split :
      sphereFactor κ r ^ (((4 * L + 7) * 𝒬 ^ 2 + 3 * κ) / (2 * (𝒬 ^ 2 + 3 * κ))) =
      sphereFactor κ r ^ (((4 * L + 3) * 𝒬 ^ 2 - 9 * κ) / (2 * (𝒬 ^ 2 + 3 * κ))) *
        sphereFactor κ r ^ 2 := by
    rw [show ((4 * L + 7) * 𝒬 ^ 2 + 3 * κ) / (2 * (𝒬 ^ 2 + 3 * κ)) =
        ((4 * L + 3) * 𝒬 ^ 2 - 9 * κ) / (2 * (𝒬 ^ 2 + 3 * κ)) + (2 : ℕ) by field_simp; ring,
      Real.rpow_add hfpos, Real.rpow_natCast]
  have hpoly : (extTwoSuperpotential₂ κ L 𝒬 r + extTwoSuperpotential₁ κ L 𝒬 r) *
      (r * sphereFactor κ r ^ 2) =
      (2 * L + 3) *
        ((-1 + 3 * ((𝒬 ^ 2 + κ) / (𝒬 ^ 2 + 3 * κ)) * κ * r ^ 2) * sphereFactor κ r +
          𝒬 * r * (1 - ((𝒬 ^ 2 + κ) / (𝒬 ^ 2 + 3 * κ)) * κ * r ^ 2)) := by
    rw [extTwoSuperpotential₂_def, extTwoSuperpotential₁_def]
    have hf2 := sq_sphereFactor_of_mem_Ioo hκ hr
    have hf3 : sphereFactor κ r ^ 3 = (1 - κ * r ^ 2) * sphereFactor κ r := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, hf2]
    have hrne := hr.1.ne'; have hfne := hfpos.ne'
    field_simp; ring_nf; rw [hf3, hf2]; ring
  rw [extTwoPartnerGroundState_def, extTwoExcitedState_def, hr_split, hf_split]
  linear_combination r ^ (L + 1) *
    sphereFactor κ r ^ (((4 * L + 3) * 𝒬 ^ 2 - 9 * κ) / (2 * (𝒬 ^ 2 + 3 * κ))) *
    Real.exp (-(𝒬 / √κ * (((L + 1) * 𝒬 ^ 2 + κ * L) / (𝒬 ^ 2 + 3 * κ)) *
        Real.arcsin (√κ * r)) -
      κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 3 * κ) * r / sphereFactor κ r) * hpoly

/-- Intertwining action `Â⁺_W ψ'₀(r) = (2 L + 3) ψ₁(r)` on `(0, 1 / √κ)` for `m = 2`. -/
theorem dsusyOpPos_extTwoPartnerGroundState {κ L 𝒬 r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    dsusyOpPos (sphereFactor κ) (extTwoSuperpotential₁ κ L 𝒬)
      (extTwoPartnerGroundState κ L 𝒬) r = (2 * L + 3) * extTwoExcitedState κ L 𝒬 r := by
  rw [dsusyOpPos_eq_of_dsusyOpNeg_eq_zero (dsusyOpNeg_extTwoPartnerGroundState hκ hr),
    extTwoPartnerSuperpotential_add_mul_partnerGroundState hκ hr]

/-- Exact deformed Schrödinger ground-state eigenvalue equation on `(0, 1 / √κ)` for
`extTwoGroundState` with energy `extTwoEnergy₀`. -/
theorem deformedSchrodingerOp_extTwoGroundState {κ L 𝒬 r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    deformedSchrodingerOp (sphereFactor κ)
      (extendedKCPotential κ L (2 * (L + 1) * (L + 2) * 𝒬) 2 (extTwoCoeff κ L 𝒬))
      (extTwoGroundState κ L 𝒬) r = extTwoEnergy₀ κ L 𝒬 * extTwoGroundState κ L 𝒬 r := by
  rw [extTwoGroundState_eq_gen hκ]
  refine deformedSchrodingerOp_fiveTermState hκ (fun s hs ↦ ?_) r hr
  rw [← extTwoSuperpotential₁_eq_gen, ← dsusyPartnerPot₁_extTwoSuperpotential₁ hκ hs]

/-- Exact deformed Schrödinger first-excited-state eigenvalue equation on `(0, 1 / √κ)` for
`extTwoExcitedState` with energy `extTwoEnergy₁` (`-3 / 2 < L`). -/
theorem deformedSchrodingerOp_extTwoExcitedState {κ L 𝒬 r : ℝ}
    (hκ : 0 < κ) (hL : -(3 / 2 : ℝ) < L) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    deformedSchrodingerOp (sphereFactor κ)
      (extendedKCPotential κ L (2 * (L + 1) * (L + 2) * 𝒬) 2 (extTwoCoeff κ L 𝒬))
      (extTwoExcitedState κ L 𝒬) r = extTwoEnergy₁ κ L 𝒬 * extTwoExcitedState κ L 𝒬 r := by
  have hc : 2 * L + 3 ≠ 0 := by linarith
  refine deformedSchrodingerOp_fiveTermExcited
    (ξ' := -(L + 2)) (η' := 𝒬 * ((L + 1) * 𝒬 ^ 2 + κ * L) / (𝒬 ^ 2 + 3 * κ))
    (ζ' := κ * (2 * (L + 2) * 𝒬 ^ 2 + 3 * κ) / (𝒬 ^ 2 + 3 * κ))
    (σ' := κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 3 * κ)) (τ' := 0) (c := 2 * L + 3) hκ hc
    (fun s hs ↦ by
      rw [← extTwoSuperpotential₁_eq_gen, ← dsusyPartnerPot₁_extTwoSuperpotential₁ hκ hs])
    (fun s hs ↦ by
      rw [← extTwoSuperpotential₂_eq_gen, ← extTwoSuperpotential₁_eq_gen,
        (dsusyPartnerPot₂_extTwoSuperpotential₁ hκ hs).symm])
    (fun s hs ↦ by
      rw [← extTwoSuperpotential₂_eq_gen, ← extTwoSuperpotential₁_eq_gen,
        ← extTwoPartnerGroundState_eq_gen hκ,
        extTwoPartnerSuperpotential_add_mul_partnerGroundState hκ hs]) r hr

/-- Square-integrability of `extTwoGroundState` in `L²(0, 1 / √κ)` for `0 < κ`, `-3 / 2 < L`,
and `0 < 𝒬`. -/
theorem integrableOn_sq_extTwoGroundState {κ L 𝒬 : ℝ}
    (hκ : 0 < κ) (hL : -(3 / 2 : ℝ) < L) (h𝒬 : 0 < 𝒬) :
    MeasureTheory.IntegrableOn (fun r ↦ (extTwoGroundState κ L 𝒬 r) ^ 2)
      (Set.Ioo 0 (1 / √κ)) MeasureTheory.volume := by
  have h2L3 : 0 < 2 * L + 3 := by linarith
  refine (integrableOn_sq_dampedExpOne
    (γ := ((4 * L + 3) * 𝒬 ^ 2 - 9 * κ) / (2 * (𝒬 ^ 2 + 3 * κ)))
    (a := 𝒬 / √κ * (((L + 2) * 𝒬 ^ 2 + κ * (L + 3)) / (𝒬 ^ 2 + 3 * κ)))
    (b := κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 3 * κ))
    hκ (by linarith : -(1 / 2 : ℝ) < L + 1) (by positivity)
    (continuous_const (y := (1 : ℝ)))).congr_fun (fun r _ ↦ ?_) measurableSet_Ioo
  dsimp only; rw [extTwoGroundState_def, mul_one, neg_mul]

/-- Square-integrability of `extTwoExcitedState` in `L²(0, 1 / √κ)` for `0 < κ`, `-3 / 2 < L`,
and `0 < 𝒬`. -/
theorem integrableOn_sq_extTwoExcitedState {κ L 𝒬 : ℝ}
    (hκ : 0 < κ) (hL : -(3 / 2 : ℝ) < L) (h𝒬 : 0 < 𝒬) :
    MeasureTheory.IntegrableOn (fun r ↦ (extTwoExcitedState κ L 𝒬 r) ^ 2)
      (Set.Ioo 0 (1 / √κ)) MeasureTheory.volume := by
  have h2L3 : 0 < 2 * L + 3 := by linarith
  have hg : Continuous (fun r ↦
      (-1 + 3 * ((𝒬 ^ 2 + κ) / (𝒬 ^ 2 + 3 * κ)) * κ * r ^ 2) * sphereFactor κ r +
        𝒬 * r * (1 - ((𝒬 ^ 2 + κ) / (𝒬 ^ 2 + 3 * κ)) * κ * r ^ 2)) :=
    ((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).mul
      (continuous_sphereFactor κ)).add ((continuous_const.mul continuous_id).mul
        (continuous_const.sub (continuous_const.mul (continuous_id.pow 2))))
  refine (integrableOn_sq_dampedExpOne
    (γ := ((4 * L + 3) * 𝒬 ^ 2 - 9 * κ) / (2 * (𝒬 ^ 2 + 3 * κ)))
    (a := 𝒬 / √κ * (((L + 1) * 𝒬 ^ 2 + κ * L) / (𝒬 ^ 2 + 3 * κ)))
    (b := κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 3 * κ))
    hκ (by linarith : -(1 / 2 : ℝ) < L + 1) (by positivity) hg).congr_fun
    (fun r _ ↦ ?_) measurableSet_Ioo
  dsimp only; rw [extTwoExcitedState_def, neg_mul]

/-- Non-vanishing of `extTwoGroundState` on `(0, 1 / √κ)` for `0 < κ`. -/
theorem exists_extTwoGroundState_ne_zero {κ L 𝒬 : ℝ} (hκ : 0 < κ) :
    ∃ r ∈ Set.Ioo 0 (1 / √κ), extTwoGroundState κ L 𝒬 r ≠ 0 := by
  have hr : 1 / (2 * √κ) ∈ Set.Ioo 0 (1 / √κ) := by
    have hb : 0 < 1 / √κ := div_pos zero_lt_one (Real.sqrt_pos.mpr hκ)
    exact ⟨by positivity, by rw [show 1 / (2 * √κ) = (1 / √κ) / 2 by ring]; linarith⟩
  refine ⟨1 / (2 * √κ), hr, ?_⟩
  rw [extTwoGroundState_def]
  exact (mul_pos (mul_pos (Real.rpow_pos_of_pos hr.1 _)
    (Real.rpow_pos_of_pos (sphereFactor_pos hκ hr) _)) (Real.exp_pos _)).ne'

/-- Non-vanishing of `extTwoExcitedState` on `(0, 1 / √κ)` for `0 < κ`. -/
theorem exists_extTwoExcitedState_ne_zero {κ L 𝒬 : ℝ} (hκ : 0 < κ) :
    ∃ r ∈ Set.Ioo 0 (1 / √κ), extTwoExcitedState κ L 𝒬 r ≠ 0 := by
  let P : ℝ → ℝ := fun r ↦
    (-1 + 3 * ((𝒬 ^ 2 + κ) / (𝒬 ^ 2 + 3 * κ)) * κ * r ^ 2) * sphereFactor κ r +
      𝒬 * r * (1 - ((𝒬 ^ 2 + κ) / (𝒬 ^ 2 + 3 * κ)) * κ * r ^ 2)
  have hP_cont : Continuous P :=
    ((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).mul
      (continuous_sphereFactor κ)).add ((continuous_const.mul continuous_id).mul
        (continuous_const.sub (continuous_const.mul (continuous_id.pow 2))))
  refine exists_mem_Ioo_mul_ne_zero hκ hP_cont (by simp [P]) fun r hr hPr ↦ ?_
  rw [extTwoExcitedState_def]
  exact mul_ne_zero (mul_pos (mul_pos (Real.rpow_pos_of_pos hr.1 _)
    (Real.rpow_pos_of_pos (sphereFactor_pos hκ hr) _)) (Real.exp_pos _)).ne' hPr

/-! ### 3. Section 4.1 Generating-Function Bridge for `m = 2` -/

/-- Exact identification of the generating-function superpotential `W = (W_+ - W_-) / 2` at
`m = 2` with `extTwoSuperpotential₁` whenever `𝒬² + 3 κ ≠ 0`. -/
theorem genSuperpotential₁_two_eq_extTwo {κ L 𝒬 r : ℝ} (hd : 𝒬 ^ 2 + 3 * κ ≠ 0) :
    genSuperpotential₁ (kcGenWPos κ L 𝒬 2 (kcGenCoeffTwo κ 𝒬)) (kcGenWNeg κ 𝒬 2) r =
      extTwoSuperpotential₁ κ L 𝒬 r := by
  rw [genSuperpotential₁_def, kcGenWPos_two, kcGenWNeg_two, extTwoSuperpotential₁_def]
  have h0 : ((2 * L + 3) * (𝒬 * ((𝒬 ^ 2 + κ) / (𝒬 ^ 2 + 3 * κ))) + 𝒬) / 2 =
      𝒬 * ((L + 2) * 𝒬 ^ 2 + κ * (L + 3)) / (𝒬 ^ 2 + 3 * κ) := by
    field_simp [hd]; ring
  have h1 : ((2 * L + 3) * (2 * κ * 𝒬 ^ 2 / (𝒬 ^ 2 + 3 * κ)) - 2 * κ) / 2 =
      κ * (2 * (L + 1) * 𝒬 ^ 2 - 3 * κ) / (𝒬 ^ 2 + 3 * κ) := by
    field_simp [hd]; ring
  calc
    ((2 * L + 3) * (-sphereFactor κ r / r + 𝒬 * ((𝒬 ^ 2 + κ) / (𝒬 ^ 2 + 3 * κ)) +
          2 * κ * 𝒬 ^ 2 / (𝒬 ^ 2 + 3 * κ) * (r / sphereFactor κ r) +
          2 * κ * 𝒬 / (𝒬 ^ 2 + 3 * κ) * (1 / sphereFactor κ r ^ 2)) -
        (-sphereFactor κ r / r - 𝒬 + 2 * κ * r / sphereFactor κ r)) / 2
      = -(L + 1) / r * sphereFactor κ r +
          ((2 * L + 3) * (𝒬 * ((𝒬 ^ 2 + κ) / (𝒬 ^ 2 + 3 * κ))) + 𝒬) / 2 +
          ((2 * L + 3) * (2 * κ * 𝒬 ^ 2 / (𝒬 ^ 2 + 3 * κ)) - 2 * κ) / 2 *
            r / sphereFactor κ r +
          κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 3 * κ) / sphereFactor κ r ^ 2 := by ring
    _ = extTwoSuperpotential₁ κ L 𝒬 r := by rw [h0, h1, ← extTwoSuperpotential₁_def]

/-- Exact identification of the partner generating-function superpotential `W' = (W_+ + W_-) / 2`
at `m = 2` with `extTwoSuperpotential₂` whenever `𝒬² + 3 κ ≠ 0`. -/
theorem genSuperpotential₂_two_eq_extTwo {κ L 𝒬 r : ℝ} (hd : 𝒬 ^ 2 + 3 * κ ≠ 0) :
    genSuperpotential₂ (kcGenWPos κ L 𝒬 2 (kcGenCoeffTwo κ 𝒬)) (kcGenWNeg κ 𝒬 2) r =
      extTwoSuperpotential₂ κ L 𝒬 r := by
  rw [genSuperpotential₂_def, kcGenWPos_two, kcGenWNeg_two, extTwoSuperpotential₂_def]
  have h0 : ((2 * L + 3) * (𝒬 * ((𝒬 ^ 2 + κ) / (𝒬 ^ 2 + 3 * κ))) - 𝒬) / 2 =
      𝒬 * ((L + 1) * 𝒬 ^ 2 + κ * L) / (𝒬 ^ 2 + 3 * κ) := by
    field_simp [hd]; ring
  have h1 : ((2 * L + 3) * (2 * κ * 𝒬 ^ 2 / (𝒬 ^ 2 + 3 * κ)) + 2 * κ) / 2 =
      κ * (2 * (L + 2) * 𝒬 ^ 2 + 3 * κ) / (𝒬 ^ 2 + 3 * κ) := by
    field_simp [hd]; ring
  calc
    ((2 * L + 3) * (-sphereFactor κ r / r + 𝒬 * ((𝒬 ^ 2 + κ) / (𝒬 ^ 2 + 3 * κ)) +
          2 * κ * 𝒬 ^ 2 / (𝒬 ^ 2 + 3 * κ) * (r / sphereFactor κ r) +
          2 * κ * 𝒬 / (𝒬 ^ 2 + 3 * κ) * (1 / sphereFactor κ r ^ 2)) +
        (-sphereFactor κ r / r - 𝒬 + 2 * κ * r / sphereFactor κ r)) / 2
      = -(L + 2) / r * sphereFactor κ r +
          ((2 * L + 3) * (𝒬 * ((𝒬 ^ 2 + κ) / (𝒬 ^ 2 + 3 * κ))) - 𝒬) / 2 +
          ((2 * L + 3) * (2 * κ * 𝒬 ^ 2 / (𝒬 ^ 2 + 3 * κ)) + 2 * κ) / 2 *
            r / sphereFactor κ r +
          κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 3 * κ) / sphereFactor κ r ^ 2 := by ring
    _ = extTwoSuperpotential₂ κ L 𝒬 r := by rw [h0, h1, ← extTwoSuperpotential₂_def]

/-- Exact identification of the generating-function ground-state energy `kcGenEnergy₀` at `m = 2`
with `extTwoEnergy₀` whenever `𝒬² + 3 κ ≠ 0`. -/
theorem kcGenEnergy₀_two_eq_extTwo {κ L 𝒬 : ℝ} (hd : 𝒬 ^ 2 + 3 * κ ≠ 0) :
    kcGenEnergy₀ κ L 𝒬 2 (kcGenCoeffTwo κ 𝒬 0) = extTwoEnergy₀ κ L 𝒬 := by
  rw [kcGenEnergy₀_def, kcGenCoeffTwo_zero, extTwoEnergy₀_def, Nat.cast_ofNat]
  field_simp [hd]; ring

/-- Exact identification of the generating-function first-excited-state energy `kcGenEnergy₁` at
`m = 2` with `extTwoEnergy₁` whenever `𝒬² + 3 κ ≠ 0`. -/
theorem kcGenEnergy₁_two_eq_extTwo {κ L 𝒬 : ℝ} (hd : 𝒬 ^ 2 + 3 * κ ≠ 0) :
    kcGenEnergy₁ κ L 𝒬 2 (kcGenCoeffTwo κ 𝒬 0) = extTwoEnergy₁ κ L 𝒬 := by
  rw [kcGenEnergy₁_def, kcGenCoeffTwo_zero, extTwoEnergy₁_def, Nat.cast_ofNat]
  field_simp [hd]; ring

end Papers.arxiv_2206_01033
