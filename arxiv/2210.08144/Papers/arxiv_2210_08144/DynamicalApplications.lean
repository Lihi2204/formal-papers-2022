module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. C. Vestal, Z. E. Musielak, "Null
   Lagrangians and Gauge Functions in Dynamical Systems: Forces and Nonlinearities",
   arXiv:2210.08144 (v1), https://arxiv.org/abs/2210.08144. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08144.Foundations
public import Papers.arxiv_2210_08144.ComplexVariational

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Dynamical Applications: Driven Oscillators, Nonlinearities, and Inverse Null Lagrangians

Formalization of Section 3 (, altered simple harmonic oscillator, Table 1,
, Table 2, combined forced and nonlinear oscillators, and inverse null Lagrangians /
non-standard Lagrangians) of `JPA_vm.tex` (`arXiv:2210.08144v1`),
under standard Lean axioms.

## Main declarations

* `alteredSHOGauge`, `alteredSHONullLag`, `totalTimeDeriv_alteredSHOGauge`,
  `eulerLagrange1D_alteredSHONullLag`, `partialFst_partialSnd_alteredSHOGauge`,
  `eulerLagrange1D_modified_alteredSHO_iff`: altered simple harmonic oscillator
  `x''(t) + (1 + ε F₀) x(t) = 0`.
* `cosForceGauge`, `cosForceNullLag`, `cosForceResonantSol`,
  `eulerLagrange1D_modified_cosForce_iff`, `eulerLagrange1D_modified_cosForce_resonant`,
  `cos_sq_eq_half_one_add_cos_two_mul`, `cosSqForceGauge₁`, `cosSqForceGauge₂`,
  `cosSqForceGauge`, `cosSqForceNullLag`, `cosSqForceParticularSol`,
  `cosSqForceGauge_general_identifications`, `eulerLagrange1D_modified_cosSqForce_particular`,
  `cos_cube_eq_quarter_three_cos_add_cos_three_mul`, `cosCubeForceGauge₁`,
  `cosCubeForceGauge₂`, `cosCubeForceGauge`, `cosCubeForceNullLag`, `cosCubeForceParticularSol`,
  `eulerLagrange1D_modified_cosCubeForce_particular`, `table1_row4_expForce_summary`,
  `trigCombForceGauge₁`, `trigCombForceGauge₂`, `trigCombForceGauge`, `trigCombForceNullLag`,
  `trigCombForceResonantSol`, `eulerLagrange1D_modified_trigCombForce_resonant`,
  `rlcForceGauge`, `rlcForceNullLag`, `rlcForceResonantSol`,
  `eulerLagrange1D_modified_rlcForce_resonant`: all six rows of Table 1.
* `powerNonlinGauge`, `powerNonlinNullLag`, `eulerLagrange1D_modified_powerNonlin_iff`,
  `quadraticOscGauge`, `duffingOscGauge`, `quadCubicOscGauge`, `quarticOscGauge`,
  `quinticOscGauge`, `higherOrderOscGauge`, `eulerLagrange1D_modified_forcedPowerNonlin_iff`,
  `eulerLagrange1D_modified_forcedDuffing_iff`: all six rows of Table 2 and
  combined forced nonlinear oscillators.
* `invNullLagrangian`, `eulerLagrange1D_invNullLagrangian`,
  `eulerLagrange1D_invNullLagrangian_eq_zero_iff`,
  `eulerLagrange1D_invNullLagrangian_eq_zero_iff_ode`,
  `eulerLagrange1D_invNullLagrangian_constForce_iff`,
  `eulerLagrange1D_invNullLagrangian_cosForce_iff`: inverse null Lagrangians and induced
  second-order differential equations (Section 3.3).

## Source correspondence

Read against `JPA_vm.tex` (Section 3, lines 470–685):
* Section 3.1 (, altered SHO, Table 1, lines 500–558): `alteredSHOGauge` through
  `eulerLagrange1D_modified_rlcForce_resonant`.
* Section 3.2 (, Table 2, combined forced+nonlinear oscillators, lines 570–637):
  `powerNonlinGauge` through `eulerLagrange1D_modified_forcedDuffing_iff`.
* Section 3.3 (inverse null Lagrangians / non-standard Lagrangians, lines 639–684):
  `invNullLagrangian` through `eulerLagrange1D_invNullLagrangian_cosForce_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_08144

open Filter Set TauCeti
open scoped ContDiff Topology

/-! ### 1. Altered Simple Harmonic Oscillator and Table 1 Driven Oscillators (Section 3.1) -/

section DrivenOscillators

private lemma hasDerivAt_sin_mul_const (k t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (k * s)) (k * Real.cos (k * t)) t :=
  ((Real.hasDerivAt_sin (k * t)).comp t ((hasDerivAt_id t).const_mul k)).congr_deriv (by ring)

private lemma hasDerivAt_cos_mul_const (k t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (k * s)) (-k * Real.sin (k * t)) t :=
  ((Real.hasDerivAt_cos (k * t)).comp t ((hasDerivAt_id t).const_mul k)).congr_deriv (by ring)

private lemma hasDerivAt_t_mul_sin (t : ℝ) :
    HasDerivAt (fun s ↦ s * Real.sin s) (Real.sin t + t * Real.cos t) t :=
  ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_sin t)).congr_deriv (by simp)

private lemma hasDerivAt_t_mul_cos (t : ℝ) :
    HasDerivAt (fun s ↦ s * Real.cos s) (Real.cos t - t * Real.sin t) t :=
  ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_cos t)).congr_deriv (by simp; ring)

private lemma partialFst_linear_sep {Φ : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ}
    (hΦ : ∀ x t, Φ (x, t) = x * ψ t) (x t : ℝ) :
    partialFst Φ (x, t) = ψ t := by
  have h : HasDerivAt (fun q : ℝ ↦ Φ (q, t)) (1 * ψ t) x :=
    ((hasDerivAt_id x).mul_const (ψ t)).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by simp [hΦ])
  rw [partialFst_def, h.deriv, one_mul]

private lemma partialSnd_linear_sep {Φ : ℝ × ℝ → ℝ} {ψ ψ' : ℝ → ℝ}
    (hΦ : ∀ x t, Φ (x, t) = x * ψ t) (hψ' : ∀ t, HasDerivAt ψ (ψ' t) t) (x t : ℝ) :
    partialSnd Φ (x, t) = x * ψ' t := by
  have h : HasDerivAt (fun s : ℝ ↦ Φ (x, s)) (x * ψ' t) t :=
    ((hψ' t).const_mul x).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp [hΦ])
  rw [partialSnd_def, h.deriv]

private lemma partialFst_partialSnd_linear_sep {Φ : ℝ × ℝ → ℝ} {ψ ψ' : ℝ → ℝ}
    (hΦ : ∀ x t, Φ (x, t) = x * ψ t) (hψ' : ∀ t, HasDerivAt ψ (ψ' t) t) (x t : ℝ) :
    partialFst (partialSnd Φ) (x, t) = ψ' t :=
  partialFst_linear_sep (fun q s ↦ partialSnd_linear_sep hΦ hψ' q s) x t

private lemma eulerLagrange1D_eq_zero_of_totalTimeDeriv_eq {Φ : ℝ × ℝ → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) {L : ℝ → ℝ → ℝ → ℝ} (hL : ∀ v q s, totalTimeDeriv Φ v q s = L v q s)
    {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) :
    eulerLagrange1D (fun (v, q, s) ↦ L v q s) x t = 0 := by
  have heq : (fun (v, q, s) ↦ L v q s) = nullLagrangianOfGauge Φ :=
    funext fun ⟨v, q, s⟩ ↦ (hL v q s).symm
  rw [heq]
  exact eulerLagrange1D_nullLagrangianOfGauge_eq_zero isOpen_univ
    (hΦ.contDiffOn.of_le (by simp)) hx (mem_univ _)

/-- Gauge function `Φ(x, t) = -(ε / 2) F₀ x² t` for the altered simple harmonic oscillator
with restoring perturbation `F(x) = -ε F₀ x`. -/
noncomputable def alteredSHOGauge (ε F₀ : ℝ) (p : ℝ × ℝ) : ℝ := -(ε / 2) * F₀ * p.1 ^ 2 * p.2

/-- Null Lagrangian `L_n(v, x, t) = -(1 / 2) ε F₀ (2 v t + x) x` generated by `alteredSHOGauge`. -/
noncomputable def alteredSHONullLag (ε F₀ v x t : ℝ) : ℝ :=
  -(1 / 2) * ε * F₀ * (2 * v * t + x) * x

/-- Definitional unfolding of `alteredSHOGauge`. -/
theorem alteredSHOGauge_def (ε F₀ : ℝ) (p : ℝ × ℝ) :
    alteredSHOGauge ε F₀ p = -(ε / 2) * F₀ * p.1 ^ 2 * p.2 := rfl
/-- Pointwise evaluation of `alteredSHOGauge`. -/
@[simp, grind =] theorem alteredSHOGauge_apply (ε F₀ x t : ℝ) :
    alteredSHOGauge ε F₀ (x, t) = -(ε / 2) * F₀ * x ^ 2 * t := rfl
/-- Definitional unfolding of `alteredSHONullLag`. -/
theorem alteredSHONullLag_def (ε F₀ v x t : ℝ) :
    alteredSHONullLag ε F₀ v x t = -(1 / 2) * ε * F₀ * (2 * v * t + x) * x := rfl

private lemma contDiff_alteredSHOGauge (ε F₀ : ℝ) : ContDiff ℝ ∞ (alteredSHOGauge ε F₀) :=
  (contDiff_const.mul (contDiff_fst.pow 2)).mul contDiff_snd

private lemma partialFst_alteredSHOGauge (ε F₀ x t : ℝ) :
    partialFst (alteredSHOGauge ε F₀) (x, t) = -ε * F₀ * x * t := by
  have h : HasDerivAt (fun q : ℝ ↦ -(ε / 2) * F₀ * q ^ 2 * t)
      (-(ε / 2) * F₀ * ((2 : ℕ) * x ^ 1) * t) x :=
    ((hasDerivAt_pow 2 x).const_mul (-(ε / 2) * F₀)).mul_const t
  rw [partialFst_def]; dsimp only [alteredSHOGauge_apply]; rw [h.deriv]; push_cast; ring

private lemma partialSnd_alteredSHOGauge (ε F₀ x t : ℝ) :
    partialSnd (alteredSHOGauge ε F₀) (x, t) = -(ε / 2) * F₀ * x ^ 2 := by
  have h : HasDerivAt (fun s : ℝ ↦ -(ε / 2) * F₀ * x ^ 2 * s)
      (-(ε / 2) * F₀ * x ^ 2 * 1) t :=
    (hasDerivAt_id t).const_mul (-(ε / 2) * F₀ * x ^ 2)
  rw [partialSnd_def]; dsimp only [alteredSHOGauge_apply]; rw [h.deriv, mul_one]

/-- Total time derivative of `alteredSHOGauge ε F₀` equals `alteredSHONullLag ε F₀`. -/
theorem totalTimeDeriv_alteredSHOGauge (ε F₀ v x t : ℝ) :
    totalTimeDeriv (alteredSHOGauge ε F₀) v x t = alteredSHONullLag ε F₀ v x t := by
  rw [totalTimeDeriv_def, partialFst_alteredSHOGauge, partialSnd_alteredSHOGauge,
    alteredSHONullLag_def]; ring

/-- `alteredSHONullLag ε F₀` identically annihilates `eulerLagrange1D` along every `C²` curve. -/
theorem eulerLagrange1D_alteredSHONullLag (ε F₀ : ℝ) {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) :
    eulerLagrange1D (fun (v, q, s) ↦ alteredSHONullLag ε F₀ v q s) x t = 0 :=
  eulerLagrange1D_eq_zero_of_totalTimeDeriv_eq (contDiff_alteredSHOGauge ε F₀)
    (totalTimeDeriv_alteredSHOGauge ε F₀) hx

/-- Mixed partial derivative `∂_x ∂_t Φ` of `alteredSHOGauge ε F₀` equals `-ε * F₀ * x`. -/
@[simp] theorem partialFst_partialSnd_alteredSHOGauge (ε F₀ x t : ℝ) :
    partialFst (partialSnd (alteredSHOGauge ε F₀)) (x, t) = -ε * F₀ * x := by
  have hsnd : partialSnd (alteredSHOGauge ε F₀) = fun p ↦ -(ε / 2) * F₀ * p.1 ^ 2 :=
    funext fun ⟨q, s⟩ ↦ partialSnd_alteredSHOGauge ε F₀ q s
  have h : HasDerivAt (fun q : ℝ ↦ -(ε / 2) * F₀ * q ^ 2)
      (-(ε / 2) * F₀ * ((2 : ℕ) * x ^ 1)) x :=
    (hasDerivAt_pow 2 x).const_mul (-(ε / 2) * F₀)
  rw [hsnd, partialFst_def]; dsimp only; rw [h.deriv]; push_cast; ring

/-- Modified harmonic Euler–Lagrange equivalence for the altered simple harmonic oscillator:
`EL(L_s - E_n) = 0 ↔ x''(t) + (1 + ε F₀) x(t) = 0`. -/
theorem eulerLagrange1D_modified_alteredSHO_iff (ε F₀ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    eulerLagrange1D (modifiedLagrangian stdHarmonicLagrangian (-1) (alteredSHOGauge ε F₀)) x t = 0 ↔
      deriv (deriv x) t + (1 + ε * F₀) * x t = 0 := by
  rw [eulerLagrange1D_modified_stdHarmonic_iff isOpen_univ
    ((contDiff_alteredSHOGauge ε F₀).contDiffOn.of_le (by simp)) x t (mem_univ _),
    partialFst_partialSnd_alteredSHOGauge]
  constructor <;> intro h <;> linarith

/-! #### Table 1, Row 1: `F(t) = F₀ cos t` -/

/-- Table 1 Row 1 gauge function `Φ₁(x, t) = x F₀ sin t` (`Φ₂ = 0`) for `F(t) = F₀ cos t`. -/
noncomputable def cosForceGauge (F₀ : ℝ) (p : ℝ × ℝ) : ℝ := p.1 * F₀ * Real.sin p.2

/-- Null Lagrangian `L_n(v, x, t) = F₀ (v sin t + x cos t)` generated by `cosForceGauge F₀`. -/
noncomputable def cosForceNullLag (F₀ v x t : ℝ) : ℝ :=
  F₀ * (v * Real.sin t + x * Real.cos t)

/-- Explicit resonant trajectory `x(t) = (1 / 2) F₀ t sin t` for `x''(t) + x(t) = F₀ cos t`. -/
noncomputable def cosForceResonantSol (F₀ t : ℝ) : ℝ := (1 / 2) * F₀ * t * Real.sin t

/-- Definitional unfolding of `cosForceGauge`. -/
theorem cosForceGauge_def (F₀ : ℝ) (p : ℝ × ℝ) :
    cosForceGauge F₀ p = p.1 * F₀ * Real.sin p.2 := rfl
/-- Pointwise evaluation of `cosForceGauge`. -/
@[simp, grind =] theorem cosForceGauge_apply (F₀ x t : ℝ) :
    cosForceGauge F₀ (x, t) = x * F₀ * Real.sin t := rfl
/-- Definitional unfolding of `cosForceNullLag`. -/
theorem cosForceNullLag_def (F₀ v x t : ℝ) :
    cosForceNullLag F₀ v x t = F₀ * (v * Real.sin t + x * Real.cos t) := rfl
/-- Definitional unfolding of `cosForceResonantSol`. -/
theorem cosForceResonantSol_def (F₀ t : ℝ) :
    cosForceResonantSol F₀ t = (1 / 2) * F₀ * t * Real.sin t := rfl

private lemma contDiff_cosForceGauge (F₀ : ℝ) : ContDiff ℝ ∞ (cosForceGauge F₀) :=
  (contDiff_fst.mul contDiff_const).mul (Real.contDiff_sin.comp contDiff_snd)

private lemma cosForceGauge_sep (F₀ x t : ℝ) :
    cosForceGauge F₀ (x, t) = x * (F₀ * Real.sin t) := by simp [mul_assoc]

private lemma hasDerivAt_cosForce_profile (F₀ t : ℝ) :
    HasDerivAt (fun s ↦ F₀ * Real.sin s) (F₀ * Real.cos t) t :=
  (Real.hasDerivAt_sin t).const_mul F₀

/-- Total time derivative of `cosForceGauge F₀` equals `cosForceNullLag F₀`. -/
theorem totalTimeDeriv_cosForceGauge (F₀ v x t : ℝ) :
    totalTimeDeriv (cosForceGauge F₀) v x t = cosForceNullLag F₀ v x t := by
  rw [totalTimeDeriv_def, partialFst_linear_sep (cosForceGauge_sep F₀),
    partialSnd_linear_sep (cosForceGauge_sep F₀) (hasDerivAt_cosForce_profile F₀),
    cosForceNullLag_def]; ring

/-- `cosForceNullLag F₀` identically annihilates `eulerLagrange1D` along every `C²` curve. -/
theorem eulerLagrange1D_cosForceNullLag (F₀ : ℝ) {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) :
    eulerLagrange1D (fun (v, q, s) ↦ cosForceNullLag F₀ v q s) x t = 0 :=
  eulerLagrange1D_eq_zero_of_totalTimeDeriv_eq (contDiff_cosForceGauge F₀)
    (totalTimeDeriv_cosForceGauge F₀) hx

/-- Force `∂_x ∂_t Φ` of `cosForceGauge F₀` equals `F₀ * Real.cos t`. -/
@[simp] theorem partialFst_partialSnd_cosForceGauge (F₀ x t : ℝ) :
    partialFst (partialSnd (cosForceGauge F₀)) (x, t) = F₀ * Real.cos t :=
  partialFst_partialSnd_linear_sep (cosForceGauge_sep F₀) (hasDerivAt_cosForce_profile F₀) x t

/-- Modified harmonic Euler–Lagrange equivalence for Table 1 Row 1:
`EL(L_s - E_n) = 0 ↔ x''(t) + x(t) = F₀ cos t`. -/
theorem eulerLagrange1D_modified_cosForce_iff (F₀ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    eulerLagrange1D (modifiedLagrangian stdHarmonicLagrangian (-1) (cosForceGauge F₀)) x t = 0 ↔
      deriv (deriv x) t + x t = F₀ * Real.cos t := by
  rw [eulerLagrange1D_modified_stdHarmonic_iff isOpen_univ
    ((contDiff_cosForceGauge F₀).contDiffOn.of_le (by simp)) x t (mem_univ _),
    partialFst_partialSnd_cosForceGauge]

/-- The resonant trajectory `cosForceResonantSol F₀` identically solves the cosine-forced
harmonic oscillator Euler–Lagrange equation. -/
theorem eulerLagrange1D_modified_cosForce_resonant (F₀ t : ℝ) :
    eulerLagrange1D (modifiedLagrangian stdHarmonicLagrangian (-1) (cosForceGauge F₀))
      (cosForceResonantSol F₀) t = 0 := by
  have h1 : ∀ s, HasDerivAt (cosForceResonantSol F₀)
      ((1 / 2) * F₀ * (Real.sin s + s * Real.cos s)) s := fun s ↦
    ((hasDerivAt_t_mul_sin s).const_mul ((1 / 2) * F₀)).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by simp [cosForceResonantSol_def, mul_assoc])
  have h2 : HasDerivAt (deriv (cosForceResonantSol F₀))
      ((1 / 2) * F₀ * (2 * Real.cos t - t * Real.sin t)) t := by
    rw [show deriv (cosForceResonantSol F₀) =
      fun s ↦ (1 / 2) * F₀ * (Real.sin s + s * Real.cos s) from funext fun s ↦ (h1 s).deriv]
    exact (((Real.hasDerivAt_sin t).fun_add
      ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_cos t))).const_mul ((1 / 2) * F₀)).congr_deriv
      (by simp only [id_eq]; ring)
  rw [eulerLagrange1D_modified_cosForce_iff, h2.deriv, cosForceResonantSol_def]; ring

/-! #### Table 1, Row 2: `F(t) = F₀ cos² t = (1 / 2) F₀ (1 + cos 2t)` -/

/-- Trigonometric double-angle identity `cos² t = (1 / 2) (1 + cos 2t)`. -/
theorem cos_sq_eq_half_one_add_cos_two_mul (t : ℝ) :
    Real.cos t ^ 2 = (1 / 2) * (1 + Real.cos (2 * t)) := by
  rw [Real.cos_two_mul]; ring

/-- First component `Φ₁(x, t) = (1 / 2) x t F₀` of Table 1 Row 2 gauge function. -/
noncomputable def cosSqForceGauge₁ (F₀ : ℝ) (p : ℝ × ℝ) : ℝ := (1 / 2) * p.1 * p.2 * F₀

/-- Second component `Φ₂(x, t) = (1 / 4) x F₀ sin 2t` of Table 1 Row 2 gauge function. -/
noncomputable def cosSqForceGauge₂ (F₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 4) * p.1 * F₀ * Real.sin (2 * p.2)

/-- Table 1 Row 2 gauge function `Φ(x, t) = Φ₁(x, t) + Φ₂(x, t)` for `F(t) = F₀ cos² t`. -/
noncomputable def cosSqForceGauge (F₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  cosSqForceGauge₁ F₀ p + cosSqForceGauge₂ F₀ p

/-- Null Lagrangian generated by `cosSqForceGauge F₀`. -/
noncomputable def cosSqForceNullLag (F₀ v x t : ℝ) : ℝ :=
  (1 / 2) * F₀ * (v * t + x) +
    (1 / 4) * F₀ * (v * Real.sin (2 * t) + 2 * x * Real.cos (2 * t))

/-- Explicit particular solution `x(t) = (1 / 2) F₀ - (1 / 6) F₀ cos 2t` for
`x''(t) + x(t) = F₀ cos² t`. -/
noncomputable def cosSqForceParticularSol (F₀ t : ℝ) : ℝ :=
  (1 / 2) * F₀ - (1 / 6) * F₀ * Real.cos (2 * t)

/-- Definitional unfolding of `cosSqForceGauge`. -/
theorem cosSqForceGauge_def (F₀ : ℝ) (p : ℝ × ℝ) :
    cosSqForceGauge F₀ p = cosSqForceGauge₁ F₀ p + cosSqForceGauge₂ F₀ p := rfl
/-- Pointwise evaluation of `cosSqForceGauge`. -/
@[simp, grind =] theorem cosSqForceGauge_apply (F₀ x t : ℝ) :
    cosSqForceGauge F₀ (x, t) =
      (1 / 2) * x * t * F₀ + (1 / 4) * x * F₀ * Real.sin (2 * t) := rfl
/-- Definitional unfolding of `cosSqForceNullLag`. -/
theorem cosSqForceNullLag_def (F₀ v x t : ℝ) :
    cosSqForceNullLag F₀ v x t =
      (1 / 2) * F₀ * (v * t + x) +
        (1 / 4) * F₀ * (v * Real.sin (2 * t) + 2 * x * Real.cos (2 * t)) := rfl
/-- Definitional unfolding of `cosSqForceParticularSol`. -/
theorem cosSqForceParticularSol_def (F₀ t : ℝ) :
    cosSqForceParticularSol F₀ t = (1 / 2) * F₀ - (1 / 6) * F₀ * Real.cos (2 * t) := rfl

private lemma contDiff_cosSqForceGauge (F₀ : ℝ) : ContDiff ℝ ∞ (cosSqForceGauge F₀) :=
  (((contDiff_const.mul contDiff_fst).mul contDiff_snd).mul contDiff_const).add
    (((contDiff_const.mul contDiff_fst).mul contDiff_const).mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)))

private lemma cosSqForceGauge_sep (F₀ x t : ℝ) :
    cosSqForceGauge F₀ (x, t) =
      x * ((1 / 2) * t * F₀ + (1 / 4) * F₀ * Real.sin (2 * t)) := by
  simp only [cosSqForceGauge_apply]; ring

private lemma hasDerivAt_cosSqForce_profile (F₀ t : ℝ) :
    HasDerivAt (fun s ↦ (1 / 2) * s * F₀ + (1 / 4) * F₀ * Real.sin (2 * s))
      (F₀ * Real.cos t ^ 2) t := by
  have h1 : HasDerivAt (fun s ↦ (1 / 2) * s * F₀) ((1 / 2) * F₀) t :=
    (((hasDerivAt_id t).const_mul (1 / 2)).mul_const F₀).congr_deriv (by simp)
  have h2 : HasDerivAt (fun s ↦ (1 / 4) * F₀ * Real.sin (2 * s))
      ((1 / 4) * F₀ * (2 * Real.cos (2 * t))) t :=
    (hasDerivAt_sin_mul_const 2 t).const_mul ((1 / 4) * F₀)
  refine (h1.fun_add h2).congr_deriv ?_
  rw [cos_sq_eq_half_one_add_cos_two_mul]; ring

/-- Total time derivative of `cosSqForceGauge F₀` equals `cosSqForceNullLag F₀`. -/
theorem totalTimeDeriv_cosSqForceGauge (F₀ v x t : ℝ) :
    totalTimeDeriv (cosSqForceGauge F₀) v x t = cosSqForceNullLag F₀ v x t := by
  rw [totalTimeDeriv_def, partialFst_linear_sep (cosSqForceGauge_sep F₀),
    partialSnd_linear_sep (cosSqForceGauge_sep F₀) (hasDerivAt_cosSqForce_profile F₀),
    cos_sq_eq_half_one_add_cos_two_mul, cosSqForceNullLag_def]; ring

/-- `cosSqForceNullLag F₀` identically annihilates `eulerLagrange1D` along every `C²` curve. -/
theorem eulerLagrange1D_cosSqForceNullLag (F₀ : ℝ) {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) :
    eulerLagrange1D (fun (v, q, s) ↦ cosSqForceNullLag F₀ v q s) x t = 0 :=
  eulerLagrange1D_eq_zero_of_totalTimeDeriv_eq (contDiff_cosSqForceGauge F₀)
    (totalTimeDeriv_cosSqForceGauge F₀) hx

/-- Force `∂_x ∂_t Φ` of `cosSqForceGauge F₀` equals `F₀ * Real.cos t ^ 2`. -/
@[simp] theorem partialFst_partialSnd_cosSqForceGauge (F₀ x t : ℝ) :
    partialFst (partialSnd (cosSqForceGauge F₀)) (x, t) = F₀ * Real.cos t ^ 2 :=
  partialFst_partialSnd_linear_sep (cosSqForceGauge_sep F₀) (hasDerivAt_cosSqForce_profile F₀) x t

/-- Modified harmonic Euler–Lagrange equivalence for Table 1 Row 2:
`EL(L_s - E_n) = 0 ↔ x''(t) + x(t) = F₀ cos² t`. -/
theorem eulerLagrange1D_modified_cosSqForce_iff (F₀ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    eulerLagrange1D (modifiedLagrangian stdHarmonicLagrangian (-1) (cosSqForceGauge F₀)) x t = 0 ↔
      deriv (deriv x) t + x t = F₀ * Real.cos t ^ 2 := by
  rw [eulerLagrange1D_modified_stdHarmonic_iff isOpen_univ
    ((contDiff_cosSqForceGauge F₀).contDiffOn.of_le (by simp)) x t (mem_univ _),
    partialFst_partialSnd_cosSqForceGauge]

/-- Explicit decomposition of `cosSqForceGauge` into the three general separated gauge families
`Φ_{g1}` (`m = n = 1`, `C_{1,1} = (1/2) F₀`), `Φ_{g2}` (`m = 1`, `c₁ = (1/4) F₀`,
`f₁(t) = sin 2t`), and `Φ_{g3}` (`c_{1,1} = (1/2) F₀`, `f₁(t) = t`, `g₁(x) = x`,
`c_{2,2} = (1/4) F₀`, `f₂(t) = sin 2t`, `g₂(x) = x`). -/
theorem cosSqForceGauge_general_identifications (F₀ x t : ℝ) :
    let C₁ : ℕ → ℕ → ℝ := fun _ _ ↦ (1 / 2) * F₀
    let c₂ : ℕ → ℝ := fun _ ↦ (1 / 4) * F₀
    let f₂ : ℕ → ℝ → ℝ := fun _ s ↦ Real.sin (2 * s)
    let C₃ : ℕ → ℕ → ℝ := fun m n ↦
      if m = 1 ∧ n = 1 then (1 / 2) * F₀ else if m = 2 ∧ n = 2 then (1 / 4) * F₀ else 0
    let f₃ : ℕ → ℝ → ℝ := fun m s ↦ if m = 1 then s else Real.sin (2 * s)
    let g₃ : ℕ → ℝ → ℝ := fun _ q ↦ q
    cosSqForceGauge₁ F₀ (x, t) =
      ∑ m ∈ Finset.Icc 1 1, ∑ n ∈ Finset.Icc 1 1, C₁ m n * x ^ m * t ^ n ∧
    cosSqForceGauge₂ F₀ (x, t) =
      ∑ m ∈ Finset.Icc 1 1, c₂ m * x ^ m * f₂ m t ∧
    cosSqForceGauge F₀ (x, t) =
      ∑ m ∈ Finset.Icc 1 2, ∑ n ∈ Finset.Icc 1 2, C₃ m n * f₃ m t * g₃ n x := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [cosSqForceGauge₁, Finset.Icc_self, Finset.sum_singleton, pow_one]; ring
  · simp only [cosSqForceGauge₂, Finset.Icc_self, Finset.sum_singleton, pow_one]; ring
  · rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
    simp [cosSqForceGauge_apply]; ring

/-- The particular trajectory `cosSqForceParticularSol F₀` identically solves the
`F₀ cos² t`-forced harmonic oscillator Euler–Lagrange equation. -/
theorem eulerLagrange1D_modified_cosSqForce_particular (F₀ t : ℝ) :
    eulerLagrange1D (modifiedLagrangian stdHarmonicLagrangian (-1) (cosSqForceGauge F₀))
      (cosSqForceParticularSol F₀) t = 0 := by
  have h1 : ∀ s, HasDerivAt (cosSqForceParticularSol F₀)
      ((1 / 3) * F₀ * Real.sin (2 * s)) s := fun s ↦
    ((hasDerivAt_const s ((1 / 2) * F₀)).fun_sub
      ((hasDerivAt_cos_mul_const 2 s).const_mul ((1 / 6) * F₀))).congr_deriv (by ring)
  have h2 : HasDerivAt (deriv (cosSqForceParticularSol F₀))
      ((2 / 3) * F₀ * Real.cos (2 * t)) t := by
    rw [show deriv (cosSqForceParticularSol F₀) = fun s ↦ (1 / 3) * F₀ * Real.sin (2 * s) from
      funext fun s ↦ (h1 s).deriv]
    exact ((hasDerivAt_sin_mul_const 2 t).const_mul ((1 / 3) * F₀)).congr_deriv (by ring)
  rw [eulerLagrange1D_modified_cosSqForce_iff, h2.deriv, cosSqForceParticularSol_def,
    cos_sq_eq_half_one_add_cos_two_mul]; ring

/-! #### Table 1, Row 3: `F(t) = F₀ cos³ t = (1 / 4) F₀ (3 cos t + cos 3t)` -/

/-- Trigonometric triple-angle identity `cos³ t = (1 / 4) (3 cos t + cos 3t)`. -/
theorem cos_cube_eq_quarter_three_cos_add_cos_three_mul (t : ℝ) :
    Real.cos t ^ 3 = (1 / 4) * (3 * Real.cos t + Real.cos (3 * t)) := by
  rw [Real.cos_three_mul]; ring

/-- First component `Φ₁(x, t) = (3 / 4) x F₀ sin t` of Table 1 Row 3 gauge function. -/
noncomputable def cosCubeForceGauge₁ (F₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (3 / 4) * p.1 * F₀ * Real.sin p.2

/-- Second component `Φ₂(x, t) = (1 / 12) x F₀ sin 3t` of Table 1 Row 3 gauge function. -/
noncomputable def cosCubeForceGauge₂ (F₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 12) * p.1 * F₀ * Real.sin (3 * p.2)

/-- Table 1 Row 3 gauge function `Φ(x, t) = Φ₁(x, t) + Φ₂(x, t)` for `F(t) = F₀ cos³ t`. -/
noncomputable def cosCubeForceGauge (F₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  cosCubeForceGauge₁ F₀ p + cosCubeForceGauge₂ F₀ p

/-- Null Lagrangian generated by `cosCubeForceGauge F₀`. -/
noncomputable def cosCubeForceNullLag (F₀ v x t : ℝ) : ℝ :=
  (3 / 4) * F₀ * (v * Real.sin t + x * Real.cos t) +
    (1 / 12) * F₀ * (v * Real.sin (3 * t) + 3 * x * Real.cos (3 * t))

/-- Explicit particular solution `x(t) = (3 / 8) F₀ t sin t - (1 / 32) F₀ cos 3t` for
`x''(t) + x(t) = F₀ cos³ t`. -/
noncomputable def cosCubeForceParticularSol (F₀ t : ℝ) : ℝ :=
  (3 / 8) * F₀ * t * Real.sin t - (1 / 32) * F₀ * Real.cos (3 * t)

/-- Definitional unfolding of `cosCubeForceGauge`. -/
theorem cosCubeForceGauge_def (F₀ : ℝ) (p : ℝ × ℝ) :
    cosCubeForceGauge F₀ p = cosCubeForceGauge₁ F₀ p + cosCubeForceGauge₂ F₀ p := rfl
/-- Pointwise evaluation of `cosCubeForceGauge`. -/
@[simp, grind =] theorem cosCubeForceGauge_apply (F₀ x t : ℝ) :
    cosCubeForceGauge F₀ (x, t) =
      (3 / 4) * x * F₀ * Real.sin t + (1 / 12) * x * F₀ * Real.sin (3 * t) := rfl
/-- Definitional unfolding of `cosCubeForceNullLag`. -/
theorem cosCubeForceNullLag_def (F₀ v x t : ℝ) :
    cosCubeForceNullLag F₀ v x t =
      (3 / 4) * F₀ * (v * Real.sin t + x * Real.cos t) +
        (1 / 12) * F₀ * (v * Real.sin (3 * t) + 3 * x * Real.cos (3 * t)) := rfl
/-- Definitional unfolding of `cosCubeForceParticularSol`. -/
theorem cosCubeForceParticularSol_def (F₀ t : ℝ) :
    cosCubeForceParticularSol F₀ t =
      (3 / 8) * F₀ * t * Real.sin t - (1 / 32) * F₀ * Real.cos (3 * t) := rfl

private lemma contDiff_cosCubeForceGauge (F₀ : ℝ) : ContDiff ℝ ∞ (cosCubeForceGauge F₀) :=
  (((contDiff_const.mul contDiff_fst).mul contDiff_const).mul
    (Real.contDiff_sin.comp contDiff_snd)).add
    (((contDiff_const.mul contDiff_fst).mul contDiff_const).mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)))

private lemma cosCubeForceGauge_sep (F₀ x t : ℝ) :
    cosCubeForceGauge F₀ (x, t) =
      x * ((3 / 4) * F₀ * Real.sin t + (1 / 12) * F₀ * Real.sin (3 * t)) := by
  simp only [cosCubeForceGauge_apply]; ring

private lemma hasDerivAt_cosCubeForce_profile (F₀ t : ℝ) :
    HasDerivAt (fun s ↦ (3 / 4) * F₀ * Real.sin s + (1 / 12) * F₀ * Real.sin (3 * s))
      (F₀ * Real.cos t ^ 3) t := by
  have h1 : HasDerivAt (fun s ↦ (3 / 4) * F₀ * Real.sin s)
      ((3 / 4) * F₀ * Real.cos t) t := (Real.hasDerivAt_sin t).const_mul ((3 / 4) * F₀)
  have h2 : HasDerivAt (fun s ↦ (1 / 12) * F₀ * Real.sin (3 * s))
      ((1 / 12) * F₀ * (3 * Real.cos (3 * t))) t :=
    (hasDerivAt_sin_mul_const 3 t).const_mul ((1 / 12) * F₀)
  refine (h1.fun_add h2).congr_deriv ?_
  rw [cos_cube_eq_quarter_three_cos_add_cos_three_mul]; ring

/-- Total time derivative of `cosCubeForceGauge F₀` equals `cosCubeForceNullLag F₀`. -/
theorem totalTimeDeriv_cosCubeForceGauge (F₀ v x t : ℝ) :
    totalTimeDeriv (cosCubeForceGauge F₀) v x t = cosCubeForceNullLag F₀ v x t := by
  rw [totalTimeDeriv_def, partialFst_linear_sep (cosCubeForceGauge_sep F₀),
    partialSnd_linear_sep (cosCubeForceGauge_sep F₀) (hasDerivAt_cosCubeForce_profile F₀),
    cos_cube_eq_quarter_three_cos_add_cos_three_mul, cosCubeForceNullLag_def]; ring

/-- `cosCubeForceNullLag F₀` identically annihilates `eulerLagrange1D` along every `C²` curve. -/
theorem eulerLagrange1D_cosCubeForceNullLag (F₀ : ℝ) {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) :
    eulerLagrange1D (fun (v, q, s) ↦ cosCubeForceNullLag F₀ v q s) x t = 0 :=
  eulerLagrange1D_eq_zero_of_totalTimeDeriv_eq (contDiff_cosCubeForceGauge F₀)
    (totalTimeDeriv_cosCubeForceGauge F₀) hx

/-- Force `∂_x ∂_t Φ` of `cosCubeForceGauge F₀` equals `F₀ * Real.cos t ^ 3`. -/
@[simp] theorem partialFst_partialSnd_cosCubeForceGauge (F₀ x t : ℝ) :
    partialFst (partialSnd (cosCubeForceGauge F₀)) (x, t) = F₀ * Real.cos t ^ 3 :=
  partialFst_partialSnd_linear_sep (cosCubeForceGauge_sep F₀) (hasDerivAt_cosCubeForce_profile F₀)
    x t

/-- Modified harmonic Euler–Lagrange equivalence for Table 1 Row 3:
`EL(L_s - E_n) = 0 ↔ x''(t) + x(t) = F₀ cos³ t`. -/
theorem eulerLagrange1D_modified_cosCubeForce_iff (F₀ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    eulerLagrange1D (modifiedLagrangian stdHarmonicLagrangian (-1) (cosCubeForceGauge F₀)) x t = 0 ↔
      deriv (deriv x) t + x t = F₀ * Real.cos t ^ 3 := by
  rw [eulerLagrange1D_modified_stdHarmonic_iff isOpen_univ
    ((contDiff_cosCubeForceGauge F₀).contDiffOn.of_le (by simp)) x t (mem_univ _),
    partialFst_partialSnd_cosCubeForceGauge]

/-- The particular trajectory `cosCubeForceParticularSol F₀` identically solves the
`F₀ cos³ t`-forced harmonic oscillator Euler–Lagrange equation. -/
theorem eulerLagrange1D_modified_cosCubeForce_particular (F₀ t : ℝ) :
    eulerLagrange1D (modifiedLagrangian stdHarmonicLagrangian (-1) (cosCubeForceGauge F₀))
      (cosCubeForceParticularSol F₀) t = 0 := by
  have h1 : ∀ s, HasDerivAt (cosCubeForceParticularSol F₀)
      ((3 / 8) * F₀ * (Real.sin s + s * Real.cos s) +
        (3 / 32) * F₀ * Real.sin (3 * s)) s := fun s ↦
    ((((hasDerivAt_t_mul_sin s).const_mul ((3 / 8) * F₀)).fun_sub
      ((hasDerivAt_cos_mul_const 3 s).const_mul ((1 / 32) * F₀))).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by simp [cosCubeForceParticularSol_def, mul_assoc])).congr_deriv
      (by ring)
  have h2 : HasDerivAt (deriv (cosCubeForceParticularSol F₀))
      ((3 / 8) * F₀ * (2 * Real.cos t - t * Real.sin t) +
        (9 / 32) * F₀ * Real.cos (3 * t)) t := by
    rw [show deriv (cosCubeForceParticularSol F₀) = fun s ↦
      (3 / 8) * F₀ * (Real.sin s + s * Real.cos s) + (3 / 32) * F₀ * Real.sin (3 * s) from
      funext fun s ↦ (h1 s).deriv]
    exact ((((Real.hasDerivAt_sin t).fun_add
      ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_cos t))).const_mul ((3 / 8) * F₀)).fun_add
      ((hasDerivAt_sin_mul_const 3 t).const_mul ((3 / 32) * F₀))).congr_deriv
      (by simp only [id_eq]; ring)
  rw [eulerLagrange1D_modified_cosCubeForce_iff, h2.deriv, cosCubeForceParticularSol_def,
    cos_cube_eq_quarter_three_cos_add_cos_three_mul]; ring

/-! #### Table 1, Row 4: `F(t) = F₀ e^{it}` (Complex Exponential Forcing) -/

/-- Summary of Table 1 Row 4 (`F(t) = F₀ e^{it}`, `Φ₁(x, t) = -i x F₀ e^{it}`, `Φ₂ = 0`):
total time derivative, null Lagrangian vanishing, modified Euler–Lagrange equation, and
resonant solution `expForceResonantSolC F₀`. -/
theorem table1_row4_expForce_summary (F₀ : ℂ) (x : ℝ → ℂ) (t : ℝ) (hx : DifferentiableAt ℝ x t) :
    totalTimeDerivC (expForceGaugeC F₀) (deriv x t) (x t) t =
      expForceNullLagC F₀ (deriv x t) (x t) t ∧
    eulerLagrange1DC (fun (v, q, s) ↦ expForceNullLagC F₀ v q s) x t = 0 ∧
    (eulerLagrange1DC (fun (v, q, s) ↦ stdHarmonicLagrangianC v q -
      energyGaugeTermC (expForceGaugeC F₀) (v, q, s)) x t = 0 ↔
      deriv (deriv x) t + x t = F₀ * Complex.exp (Complex.I * t)) ∧
    eulerLagrange1DC (fun (v, q, s) ↦ stdHarmonicLagrangianC v q -
      energyGaugeTermC (expForceGaugeC F₀) (v, q, s)) (expForceResonantSolC F₀) t = 0 :=
  ⟨totalTimeDerivC_expForceGaugeC F₀ (deriv x t) (x t) t,
    eulerLagrange1DC_expForceNullLagC F₀ hx,
    eulerLagrange1DC_modified_expForceC F₀ x t,
    eulerLagrange1DC_modified_expForceC_resonant F₀ t⟩

/-! #### Table 1, Row 5: `F(t) = F₁ cos t + F₂ sin t` -/

/-- First component `Φ₁(x, t) = x F₁ sin t` of Table 1 Row 5 gauge function. -/
noncomputable def trigCombForceGauge₁ (F₁ : ℝ) (p : ℝ × ℝ) : ℝ := p.1 * F₁ * Real.sin p.2

/-- Second component `Φ₂(x, t) = -x F₂ cos t` of Table 1 Row 5 gauge function. -/
noncomputable def trigCombForceGauge₂ (F₂ : ℝ) (p : ℝ × ℝ) : ℝ := -p.1 * F₂ * Real.cos p.2

/-- Table 1 Row 5 gauge function `Φ(x, t) = Φ₁(x, t) + Φ₂(x, t)` for
`F(t) = F₁ cos t + F₂ sin t`. -/
noncomputable def trigCombForceGauge (F₁ F₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  trigCombForceGauge₁ F₁ p + trigCombForceGauge₂ F₂ p

/-- Null Lagrangian generated by `trigCombForceGauge F₁ F₂`. -/
noncomputable def trigCombForceNullLag (F₁ F₂ v x t : ℝ) : ℝ :=
  F₁ * (v * Real.sin t + x * Real.cos t) + F₂ * (-v * Real.cos t + x * Real.sin t)

/-- Explicit resonant trajectory `x(t) = (1 / 2) F₁ t sin t - (1 / 2) F₂ t cos t` for
`x''(t) + x(t) = F₁ cos t + F₂ sin t`. -/
noncomputable def trigCombForceResonantSol (F₁ F₂ t : ℝ) : ℝ :=
  (1 / 2) * F₁ * t * Real.sin t - (1 / 2) * F₂ * t * Real.cos t

/-- Definitional unfolding of `trigCombForceGauge`. -/
theorem trigCombForceGauge_def (F₁ F₂ : ℝ) (p : ℝ × ℝ) :
    trigCombForceGauge F₁ F₂ p = trigCombForceGauge₁ F₁ p + trigCombForceGauge₂ F₂ p := rfl
/-- Pointwise evaluation of `trigCombForceGauge`. -/
@[simp, grind =] theorem trigCombForceGauge_apply (F₁ F₂ x t : ℝ) :
    trigCombForceGauge F₁ F₂ (x, t) = x * F₁ * Real.sin t + -x * F₂ * Real.cos t := rfl
/-- Definitional unfolding of `trigCombForceNullLag`. -/
theorem trigCombForceNullLag_def (F₁ F₂ v x t : ℝ) :
    trigCombForceNullLag F₁ F₂ v x t =
      F₁ * (v * Real.sin t + x * Real.cos t) + F₂ * (-v * Real.cos t + x * Real.sin t) := rfl
/-- Definitional unfolding of `trigCombForceResonantSol`. -/
theorem trigCombForceResonantSol_def (F₁ F₂ t : ℝ) :
    trigCombForceResonantSol F₁ F₂ t =
      (1 / 2) * F₁ * t * Real.sin t - (1 / 2) * F₂ * t * Real.cos t := rfl

private lemma contDiff_trigCombForceGauge (F₁ F₂ : ℝ) : ContDiff ℝ ∞ (trigCombForceGauge F₁ F₂) :=
  ((contDiff_fst.mul contDiff_const).mul (Real.contDiff_sin.comp contDiff_snd)).add
    ((contDiff_fst.neg.mul contDiff_const).mul (Real.contDiff_cos.comp contDiff_snd))

private lemma trigCombForceGauge_sep (F₁ F₂ x t : ℝ) :
    trigCombForceGauge F₁ F₂ (x, t) = x * (F₁ * Real.sin t - F₂ * Real.cos t) := by
  simp only [trigCombForceGauge_apply]; ring

private lemma hasDerivAt_trigCombForce_profile (F₁ F₂ t : ℝ) :
    HasDerivAt (fun s ↦ F₁ * Real.sin s - F₂ * Real.cos s)
      (F₁ * Real.cos t + F₂ * Real.sin t) t :=
  (((Real.hasDerivAt_sin t).const_mul F₁).fun_sub
    ((Real.hasDerivAt_cos t).const_mul F₂)).congr_deriv (by ring)

/-- Total time derivative of `trigCombForceGauge F₁ F₂` equals `trigCombForceNullLag F₁ F₂`. -/
theorem totalTimeDeriv_trigCombForceGauge (F₁ F₂ v x t : ℝ) :
    totalTimeDeriv (trigCombForceGauge F₁ F₂) v x t = trigCombForceNullLag F₁ F₂ v x t := by
  rw [totalTimeDeriv_def, partialFst_linear_sep (trigCombForceGauge_sep F₁ F₂),
    partialSnd_linear_sep (trigCombForceGauge_sep F₁ F₂) (hasDerivAt_trigCombForce_profile F₁ F₂),
    trigCombForceNullLag_def]; ring

/-- `trigCombForceNullLag F₁ F₂` identically annihilates `eulerLagrange1D` along every `C²`
curve. -/
theorem eulerLagrange1D_trigCombForceNullLag (F₁ F₂ : ℝ) {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) :
    eulerLagrange1D (fun (v, q, s) ↦ trigCombForceNullLag F₁ F₂ v q s) x t = 0 :=
  eulerLagrange1D_eq_zero_of_totalTimeDeriv_eq (contDiff_trigCombForceGauge F₁ F₂)
    (totalTimeDeriv_trigCombForceGauge F₁ F₂) hx

/-- Force `∂_x ∂_t Φ` of `trigCombForceGauge F₁ F₂` equals `F₁ * Real.cos t + F₂ * Real.sin t`. -/
@[simp] theorem partialFst_partialSnd_trigCombForceGauge (F₁ F₂ x t : ℝ) :
    partialFst (partialSnd (trigCombForceGauge F₁ F₂)) (x, t) =
      F₁ * Real.cos t + F₂ * Real.sin t :=
  partialFst_partialSnd_linear_sep (trigCombForceGauge_sep F₁ F₂)
    (hasDerivAt_trigCombForce_profile F₁ F₂) x t

/-- Modified harmonic Euler–Lagrange equivalence for Table 1 Row 5:
`EL(L_s - E_n) = 0 ↔ x''(t) + x(t) = F₁ cos t + F₂ sin t`. -/
theorem eulerLagrange1D_modified_trigCombForce_iff (F₁ F₂ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    eulerLagrange1D (modifiedLagrangian stdHarmonicLagrangian (-1)
      (trigCombForceGauge F₁ F₂)) x t = 0 ↔
      deriv (deriv x) t + x t = F₁ * Real.cos t + F₂ * Real.sin t := by
  rw [eulerLagrange1D_modified_stdHarmonic_iff isOpen_univ
    ((contDiff_trigCombForceGauge F₁ F₂).contDiffOn.of_le (by simp)) x t (mem_univ _),
    partialFst_partialSnd_trigCombForceGauge]

/-- The resonant trajectory `trigCombForceResonantSol F₁ F₂` identically solves the
`(F₁ cos t + F₂ sin t)`-forced harmonic oscillator Euler–Lagrange equation. -/
theorem eulerLagrange1D_modified_trigCombForce_resonant (F₁ F₂ t : ℝ) :
    eulerLagrange1D (modifiedLagrangian stdHarmonicLagrangian (-1) (trigCombForceGauge F₁ F₂))
      (trigCombForceResonantSol F₁ F₂) t = 0 := by
  have h1 : ∀ s, HasDerivAt (trigCombForceResonantSol F₁ F₂)
      ((1 / 2) * F₁ * (Real.sin s + s * Real.cos s) -
        (1 / 2) * F₂ * (Real.cos s - s * Real.sin s)) s := fun s ↦
    (((hasDerivAt_t_mul_sin s).const_mul ((1 / 2) * F₁)).fun_sub
      ((hasDerivAt_t_mul_cos s).const_mul ((1 / 2) * F₂))).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by simp [trigCombForceResonantSol_def, mul_assoc])
  have h2 : HasDerivAt (deriv (trigCombForceResonantSol F₁ F₂))
      ((1 / 2) * F₁ * (2 * Real.cos t - t * Real.sin t) -
        (1 / 2) * F₂ * (-2 * Real.sin t - t * Real.cos t)) t := by
    rw [show deriv (trigCombForceResonantSol F₁ F₂) = fun s ↦
      (1 / 2) * F₁ * (Real.sin s + s * Real.cos s) -
        (1 / 2) * F₂ * (Real.cos s - s * Real.sin s) from funext fun s ↦ (h1 s).deriv]
    exact ((((Real.hasDerivAt_sin t).fun_add
      ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_cos t))).const_mul ((1 / 2) * F₁)).fun_sub
      (((Real.hasDerivAt_cos t).fun_sub
        ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_sin t))).const_mul ((1 / 2) * F₂))).congr_deriv
      (by simp only [id_eq]; ring)
  rw [eulerLagrange1D_modified_trigCombForce_iff, h2.deriv, trigCombForceResonantSol_def]; ring

/-! #### Table 1, Row 6: RLC Circuit `E(t) = E₀ sin t` -/

/-- Table 1 Row 6 gauge function `Φ₁(x, t) = -x E₀ cos t` (`Φ₂ = 0`) for an RLC circuit driven
by `E(t) = E₀ sin t`. -/
noncomputable def rlcForceGauge (E₀ : ℝ) (p : ℝ × ℝ) : ℝ := -p.1 * E₀ * Real.cos p.2

/-- Null Lagrangian `L_n(v, x, t) = E₀ (-v cos t + x sin t)` generated by `rlcForceGauge E₀`. -/
noncomputable def rlcForceNullLag (E₀ v x t : ℝ) : ℝ := E₀ * (-v * Real.cos t + x * Real.sin t)

/-- Explicit resonant trajectory `x(t) = -(1 / 2) E₀ t cos t` for `x''(t) + x(t) = E₀ sin t`. -/
noncomputable def rlcForceResonantSol (E₀ t : ℝ) : ℝ := -(1 / 2) * E₀ * t * Real.cos t

/-- Definitional unfolding of `rlcForceGauge`. -/
theorem rlcForceGauge_def (E₀ : ℝ) (p : ℝ × ℝ) :
    rlcForceGauge E₀ p = -p.1 * E₀ * Real.cos p.2 := rfl
/-- Pointwise evaluation of `rlcForceGauge`. -/
@[simp, grind =] theorem rlcForceGauge_apply (E₀ x t : ℝ) :
    rlcForceGauge E₀ (x, t) = -x * E₀ * Real.cos t := rfl
/-- Definitional unfolding of `rlcForceNullLag`. -/
theorem rlcForceNullLag_def (E₀ v x t : ℝ) :
    rlcForceNullLag E₀ v x t = E₀ * (-v * Real.cos t + x * Real.sin t) := rfl
/-- Definitional unfolding of `rlcForceResonantSol`. -/
theorem rlcForceResonantSol_def (E₀ t : ℝ) :
    rlcForceResonantSol E₀ t = -(1 / 2) * E₀ * t * Real.cos t := rfl

private lemma contDiff_rlcForceGauge (E₀ : ℝ) : ContDiff ℝ ∞ (rlcForceGauge E₀) :=
  (contDiff_fst.neg.mul contDiff_const).mul (Real.contDiff_cos.comp contDiff_snd)

private lemma rlcForceGauge_sep (E₀ x t : ℝ) :
    rlcForceGauge E₀ (x, t) = x * (-E₀ * Real.cos t) := by simp [mul_assoc]

private lemma hasDerivAt_rlcForce_profile (E₀ t : ℝ) :
    HasDerivAt (fun s ↦ -E₀ * Real.cos s) (E₀ * Real.sin t) t :=
  ((Real.hasDerivAt_cos t).const_mul (-E₀)).congr_deriv (by ring)

/-- Total time derivative of `rlcForceGauge E₀` equals `rlcForceNullLag E₀`. -/
theorem totalTimeDeriv_rlcForceGauge (E₀ v x t : ℝ) :
    totalTimeDeriv (rlcForceGauge E₀) v x t = rlcForceNullLag E₀ v x t := by
  rw [totalTimeDeriv_def, partialFst_linear_sep (rlcForceGauge_sep E₀),
    partialSnd_linear_sep (rlcForceGauge_sep E₀) (hasDerivAt_rlcForce_profile E₀),
    rlcForceNullLag_def]; ring

/-- `rlcForceNullLag E₀` identically annihilates `eulerLagrange1D` along every `C²` curve. -/
theorem eulerLagrange1D_rlcForceNullLag (E₀ : ℝ) {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) :
    eulerLagrange1D (fun (v, q, s) ↦ rlcForceNullLag E₀ v q s) x t = 0 :=
  eulerLagrange1D_eq_zero_of_totalTimeDeriv_eq (contDiff_rlcForceGauge E₀)
    (totalTimeDeriv_rlcForceGauge E₀) hx

/-- Force `∂_x ∂_t Φ` of `rlcForceGauge E₀` equals `E₀ * Real.sin t`. -/
@[simp] theorem partialFst_partialSnd_rlcForceGauge (E₀ x t : ℝ) :
    partialFst (partialSnd (rlcForceGauge E₀)) (x, t) = E₀ * Real.sin t :=
  partialFst_partialSnd_linear_sep (rlcForceGauge_sep E₀) (hasDerivAt_rlcForce_profile E₀) x t

/-- Modified harmonic Euler–Lagrange equivalence for Table 1 Row 6 (RLC circuit):
`EL(L_s - E_n) = 0 ↔ x''(t) + x(t) = E₀ sin t`. -/
theorem eulerLagrange1D_modified_rlcForce_iff (E₀ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    eulerLagrange1D (modifiedLagrangian stdHarmonicLagrangian (-1) (rlcForceGauge E₀)) x t = 0 ↔
      deriv (deriv x) t + x t = E₀ * Real.sin t := by
  rw [eulerLagrange1D_modified_stdHarmonic_iff isOpen_univ
    ((contDiff_rlcForceGauge E₀).contDiffOn.of_le (by simp)) x t (mem_univ _),
    partialFst_partialSnd_rlcForceGauge]

/-- The resonant trajectory `rlcForceResonantSol E₀` identically solves the RLC circuit
Euler–Lagrange equation `x''(t) + x(t) = E₀ sin t`. -/
theorem eulerLagrange1D_modified_rlcForce_resonant (E₀ t : ℝ) :
    eulerLagrange1D (modifiedLagrangian stdHarmonicLagrangian (-1) (rlcForceGauge E₀))
      (rlcForceResonantSol E₀) t = 0 := by
  have h1 : ∀ s, HasDerivAt (rlcForceResonantSol E₀)
      (-(1 / 2) * E₀ * (Real.cos s - s * Real.sin s)) s := fun s ↦
    ((hasDerivAt_t_mul_cos s).const_mul (-(1 / 2) * E₀)).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by simp [rlcForceResonantSol_def, mul_assoc])
  have h2 : HasDerivAt (deriv (rlcForceResonantSol E₀))
      (-(1 / 2) * E₀ * (-2 * Real.sin t - t * Real.cos t)) t := by
    rw [show deriv (rlcForceResonantSol E₀) =
      fun s ↦ -(1 / 2) * E₀ * (Real.cos s - s * Real.sin s) from funext fun s ↦ (h1 s).deriv]
    exact (((Real.hasDerivAt_cos t).fun_sub
      ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_sin t))).const_mul (-(1 / 2) * E₀)).congr_deriv
      (by simp only [id_eq]; ring)
  rw [eulerLagrange1D_modified_rlcForce_iff, h2.deriv, rlcForceResonantSol_def]; ring

end DrivenOscillators

/-! ### 2. Nonlinear Oscillators (Table 2) and Combined Forced Nonlinear Systems (Section 3.2) -/

section NonlinearOscillators

/-- General power-nonlinearity gauge function `Φ(x, t) = -(ε / (k + 1)) x^{k + 1} t` generating
the nonlinear restoring term `H(x) = -ε x^k`. -/
noncomputable def powerNonlinGauge (ε : ℝ) (k : ℕ) (p : ℝ × ℝ) : ℝ :=
  -(ε / (k + 1 : ℝ)) * p.1 ^ (k + 1) * p.2

/-- Null Lagrangian `L_n(v, x, t) = -ε x^k v t - (ε / (k + 1)) x^{k + 1}` generated by
`powerNonlinGauge ε k`. -/
noncomputable def powerNonlinNullLag (ε : ℝ) (k : ℕ) (v x t : ℝ) : ℝ :=
  -ε * x ^ k * v * t - (ε / (k + 1 : ℝ)) * x ^ (k + 1)

/-- Definitional unfolding of `powerNonlinGauge`. -/
theorem powerNonlinGauge_def (ε : ℝ) (k : ℕ) (p : ℝ × ℝ) :
    powerNonlinGauge ε k p = -(ε / (k + 1 : ℝ)) * p.1 ^ (k + 1) * p.2 := rfl
/-- Pointwise evaluation of `powerNonlinGauge`. -/
@[simp, grind =] theorem powerNonlinGauge_apply (ε : ℝ) (k : ℕ) (x t : ℝ) :
    powerNonlinGauge ε k (x, t) = -(ε / (k + 1 : ℝ)) * x ^ (k + 1) * t := rfl
/-- Definitional unfolding of `powerNonlinNullLag`. -/
theorem powerNonlinNullLag_def (ε : ℝ) (k : ℕ) (v x t : ℝ) :
    powerNonlinNullLag ε k v x t = -ε * x ^ k * v * t - (ε / (k + 1 : ℝ)) * x ^ (k + 1) := rfl

private lemma contDiff_powerNonlinGauge (ε : ℝ) (k : ℕ) : ContDiff ℝ ∞ (powerNonlinGauge ε k) :=
  (contDiff_const.mul (contDiff_fst.pow (k + 1))).mul contDiff_snd

private lemma partialFst_powerNonlinGauge (ε : ℝ) (k : ℕ) (x t : ℝ) :
    partialFst (powerNonlinGauge ε k) (x, t) = -ε * x ^ k * t := by
  have hk : (k + 1 : ℝ) ≠ 0 := Nat.cast_add_one_ne_zero k
  have h : HasDerivAt (fun q : ℝ ↦ -(ε / (k + 1 : ℝ)) * q ^ (k + 1) * t)
      (-(ε / (k + 1 : ℝ)) * ((k + 1 : ℕ) * x ^ k) * t) x :=
    ((hasDerivAt_pow (k + 1) x).const_mul (-(ε / (k + 1 : ℝ)))).mul_const t
  rw [partialFst_def]; dsimp only [powerNonlinGauge_apply]; rw [h.deriv]; push_cast
  calc -(ε / (k + 1 : ℝ)) * ((k + 1 : ℝ) * x ^ k) * t
      = -((ε / (k + 1 : ℝ)) * (k + 1 : ℝ)) * x ^ k * t := by ring
    _ = -ε * x ^ k * t := by rw [div_mul_cancel₀ ε hk]

private lemma partialSnd_powerNonlinGauge (ε : ℝ) (k : ℕ) (x t : ℝ) :
    partialSnd (powerNonlinGauge ε k) (x, t) = -(ε / (k + 1 : ℝ)) * x ^ (k + 1) := by
  have h : HasDerivAt (fun s : ℝ ↦ -(ε / (k + 1 : ℝ)) * x ^ (k + 1) * s)
      (-(ε / (k + 1 : ℝ)) * x ^ (k + 1) * 1) t :=
    (hasDerivAt_id t).const_mul (-(ε / (k + 1 : ℝ)) * x ^ (k + 1))
  rw [partialSnd_def]; dsimp only [powerNonlinGauge_apply]; rw [h.deriv, mul_one]

/-- Total time derivative of `powerNonlinGauge ε k` equals `powerNonlinNullLag ε k`. -/
theorem totalTimeDeriv_powerNonlinGauge (ε : ℝ) (k : ℕ) (v x t : ℝ) :
    totalTimeDeriv (powerNonlinGauge ε k) v x t = powerNonlinNullLag ε k v x t := by
  rw [totalTimeDeriv_def, partialFst_powerNonlinGauge, partialSnd_powerNonlinGauge,
    powerNonlinNullLag_def]; ring

/-- `powerNonlinNullLag ε k` identically annihilates `eulerLagrange1D` along every `C²` curve. -/
theorem eulerLagrange1D_powerNonlinNullLag (ε : ℝ) (k : ℕ) {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) :
    eulerLagrange1D (fun (v, q, s) ↦ powerNonlinNullLag ε k v q s) x t = 0 :=
  eulerLagrange1D_eq_zero_of_totalTimeDeriv_eq (contDiff_powerNonlinGauge ε k)
    (totalTimeDeriv_powerNonlinGauge ε k) hx

/-- Nonlinear restoring term `∂_x ∂_t Φ` of `powerNonlinGauge ε k` equals `-ε * x ^ k`. -/
@[simp] theorem partialFst_partialSnd_powerNonlinGauge (ε : ℝ) (k : ℕ) (x t : ℝ) :
    partialFst (partialSnd (powerNonlinGauge ε k)) (x, t) = -ε * x ^ k := by
  have hk : (k + 1 : ℝ) ≠ 0 := Nat.cast_add_one_ne_zero k
  have hsnd : partialSnd (powerNonlinGauge ε k) =
      fun p ↦ -(ε / (k + 1 : ℝ)) * p.1 ^ (k + 1) :=
    funext fun ⟨q, s⟩ ↦ partialSnd_powerNonlinGauge ε k q s
  have h : HasDerivAt (fun q : ℝ ↦ -(ε / (k + 1 : ℝ)) * q ^ (k + 1))
      (-(ε / (k + 1 : ℝ)) * ((k + 1 : ℕ) * x ^ k)) x :=
    (hasDerivAt_pow (k + 1) x).const_mul (-(ε / (k + 1 : ℝ)))
  rw [hsnd, partialFst_def]; dsimp only; rw [h.deriv]; push_cast
  calc -(ε / (k + 1 : ℝ)) * ((k + 1 : ℝ) * x ^ k)
      = -((ε / (k + 1 : ℝ)) * (k + 1 : ℝ)) * x ^ k := by ring
    _ = -ε * x ^ k := by rw [div_mul_cancel₀ ε hk]

/-- Modified harmonic Euler–Lagrange equivalence for general power nonlinearity `H(x) = -ε x^k`:
`EL(L_s - E_n) = 0 ↔ x''(t) + x(t) = -ε x(t)^k`. -/
theorem eulerLagrange1D_modified_powerNonlin_iff (ε : ℝ) (k : ℕ) (x : ℝ → ℝ) (t : ℝ) :
    eulerLagrange1D (modifiedLagrangian stdHarmonicLagrangian (-1)
      (powerNonlinGauge ε k)) x t = 0 ↔
      deriv (deriv x) t + x t = -ε * x t ^ k := by
  rw [eulerLagrange1D_modified_stdHarmonic_iff isOpen_univ
    ((contDiff_powerNonlinGauge ε k).contDiffOn.of_le (by simp)) x t (mem_univ _),
    partialFst_partialSnd_powerNonlinGauge]

/-- Table 2 Row 1 gauge function `Φ(x, t) = -(1 / 3) ε x³ t` for quadratic nonlinearity
`H(x) = -ε x²`. -/
noncomputable def quadraticOscGauge (ε : ℝ) (p : ℝ × ℝ) : ℝ := -(1 / 3) * ε * p.1 ^ 3 * p.2

/-- Table 2 Row 2 gauge function `Φ(x, t) = -(1 / 4) ε x⁴ t` for the Duffing oscillator
`H(x) = -ε x³`. -/
noncomputable def duffingOscGauge (ε : ℝ) (p : ℝ × ℝ) : ℝ := -(1 / 4) * ε * p.1 ^ 4 * p.2

/-- Table 2 Row 3 gauge function `Φ(x, t) = -(ε / 3) x³ t - (ε / 4) x⁴ t` for quadratic and
cubic nonlinearity `H(x) = -ε (x² + x³)`. -/
noncomputable def quadCubicOscGauge (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  -(ε / 3) * p.1 ^ 3 * p.2 - (ε / 4) * p.1 ^ 4 * p.2

/-- Table 2 Row 4 gauge function `Φ(x, t) = -(1 / 5) ε x⁵ t` for quartic nonlinearity
`H(x) = -ε x⁴`. -/
noncomputable def quarticOscGauge (ε : ℝ) (p : ℝ × ℝ) : ℝ := -(1 / 5) * ε * p.1 ^ 5 * p.2

/-- Table 2 Row 5 gauge function `Φ(x, t) = -(1 / 6) ε x⁶ t` for quintic nonlinearity
`H(x) = -ε x⁵`. -/
noncomputable def quinticOscGauge (ε : ℝ) (p : ℝ × ℝ) : ℝ := -(1 / 6) * ε * p.1 ^ 6 * p.2

/-- Table 2 Row 6 gauge function `Φ(x, t) = -(ε / (2n + 2)) x^{2n + 2} t` for higher-order
odd nonlinearity `H(x) = -ε x^{2n + 1}`. -/
noncomputable def higherOrderOscGauge (ε : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  -(ε / (2 * n + 2 : ℝ)) * p.1 ^ (2 * n + 2) * p.2

/-- Identification of all six Table 2 gauge functions with `powerNonlinGauge`. -/
theorem table2_gauges_eq_powerNonlinGauge (ε : ℝ) (n : ℕ) :
    quadraticOscGauge ε = powerNonlinGauge ε 2 ∧
    duffingOscGauge ε = powerNonlinGauge ε 3 ∧
    quadCubicOscGauge ε = powerNonlinGauge ε 2 + powerNonlinGauge ε 3 ∧
    quarticOscGauge ε = powerNonlinGauge ε 4 ∧
    quinticOscGauge ε = powerNonlinGauge ε 5 ∧
    higherOrderOscGauge ε n = powerNonlinGauge ε (2 * n + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext ⟨x, t⟩; simp only [quadraticOscGauge, powerNonlinGauge_apply]; ring
  · ext ⟨x, t⟩; simp only [duffingOscGauge, powerNonlinGauge_apply]; ring
  · ext ⟨x, t⟩; simp only [quadCubicOscGauge, powerNonlinGauge_apply, Pi.add_apply]; ring
  · ext ⟨x, t⟩; simp only [quarticOscGauge, powerNonlinGauge_apply]; ring
  · ext ⟨x, t⟩; simp only [quinticOscGauge, powerNonlinGauge_apply]; ring
  · ext ⟨x, t⟩
    simp only [higherOrderOscGauge, powerNonlinGauge_apply, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    have hpow : x ^ (2 * n + 2) = x ^ (2 * n + 1 + 1) := by ring_nf
    rw [hpow]; ring

/-- Modified harmonic Euler–Lagrange equivalences for all six rows of Table 2:
quadratic, Duffing, quadratic+cubic, quartic, quintic, and higher-order `x^{2n+1}`. -/
theorem table2_eulerLagrange1D_modified_iff (ε : ℝ) (n : ℕ) (x : ℝ → ℝ) (t : ℝ) :
    (eulerLagrange1D (modifiedLagrangian stdHarmonicLagrangian (-1)
        (quadraticOscGauge ε)) x t = 0 ↔ deriv (deriv x) t + x t = -ε * x t ^ 2) ∧
    (eulerLagrange1D (modifiedLagrangian stdHarmonicLagrangian (-1)
        (duffingOscGauge ε)) x t = 0 ↔ deriv (deriv x) t + x t = -ε * x t ^ 3) ∧
    (eulerLagrange1D (modifiedLagrangian stdHarmonicLagrangian (-1)
        (quadCubicOscGauge ε)) x t = 0 ↔ deriv (deriv x) t + x t = -ε * (x t ^ 2 + x t ^ 3)) ∧
    (eulerLagrange1D (modifiedLagrangian stdHarmonicLagrangian (-1)
        (quarticOscGauge ε)) x t = 0 ↔ deriv (deriv x) t + x t = -ε * x t ^ 4) ∧
    (eulerLagrange1D (modifiedLagrangian stdHarmonicLagrangian (-1)
        (quinticOscGauge ε)) x t = 0 ↔ deriv (deriv x) t + x t = -ε * x t ^ 5) ∧
    (eulerLagrange1D (modifiedLagrangian stdHarmonicLagrangian (-1)
        (higherOrderOscGauge ε n)) x t = 0 ↔ deriv (deriv x) t + x t = -ε * x t ^ (2 * n + 1)) := by
  obtain ⟨h2, h3, h23, h4, h5, h2n⟩ := table2_gauges_eq_powerNonlinGauge ε n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h2]; exact eulerLagrange1D_modified_powerNonlin_iff ε 2 x t
  · rw [h3]; exact eulerLagrange1D_modified_powerNonlin_iff ε 3 x t
  · rw [h23, eulerLagrange1D_modified_stdHarmonic_add isOpen_univ
      ((contDiff_powerNonlinGauge ε 2).contDiffOn.of_le (by simp))
      ((contDiff_powerNonlinGauge ε 3).contDiffOn.of_le (by simp)) x t (mem_univ _),
      partialFst_partialSnd_powerNonlinGauge, partialFst_partialSnd_powerNonlinGauge]
    constructor <;> intro h <;> linarith
  · rw [h4]; exact eulerLagrange1D_modified_powerNonlin_iff ε 4 x t
  · rw [h5]; exact eulerLagrange1D_modified_powerNonlin_iff ε 5 x t
  · rw [h2n]; exact eulerLagrange1D_modified_powerNonlin_iff ε (2 * n + 1) x t

/-- Combined forced and power-nonlinear oscillator: adding a `C²` forcing gauge `Φ_F` and
`powerNonlinGauge ε k` yields `x''(t) + x(t) = ∂_x ∂_t Φ_F(x(t), t) - ε x(t)^k`. -/
theorem eulerLagrange1D_modified_forcedPowerNonlin_iff {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {Φ_F : ℝ × ℝ → ℝ} (hΦF : ContDiffOn ℝ 2 Φ_F Ω) (ε : ℝ) (k : ℕ) (x : ℝ → ℝ) (t : ℝ)
    (hp : (x t, t) ∈ Ω) :
    eulerLagrange1D (modifiedLagrangian stdHarmonicLagrangian (-1)
      (Φ_F + powerNonlinGauge ε k)) x t = 0 ↔
      deriv (deriv x) t + x t = partialFst (partialSnd Φ_F) (x t, t) - ε * x t ^ k := by
  rw [eulerLagrange1D_modified_stdHarmonic_add hΩ hΦF
    ((contDiff_powerNonlinGauge ε k).contDiffOn.of_le (by simp)) x t hp,
    partialFst_partialSnd_powerNonlinGauge]
  constructor <;> intro h <;> linarith

/-- Driven Duffing oscillator `x''(t) + x(t) = F₀ cos t - ε x(t)³` obtained by adding
`cosForceGauge F₀` and `duffingOscGauge ε`. -/
theorem eulerLagrange1D_modified_forcedDuffing_iff (F₀ ε : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    eulerLagrange1D (modifiedLagrangian stdHarmonicLagrangian (-1)
      (cosForceGauge F₀ + duffingOscGauge ε)) x t = 0 ↔
      deriv (deriv x) t + x t = F₀ * Real.cos t - ε * x t ^ 3 := by
  rw [(table2_gauges_eq_powerNonlinGauge ε 0).2.1,
    eulerLagrange1D_modified_forcedPowerNonlin_iff isOpen_univ
      ((contDiff_cosForceGauge F₀).contDiffOn.of_le (by simp)) ε 3 x t (mem_univ _),
    partialFst_partialSnd_cosForceGauge]

end NonlinearOscillators

/-! ### 3. Inverse Null Lagrangians and Non-Standard Lagrangians (Section 3.3) -/

section InverseNullLagrangians

/-- Inverse null Lagrangian `L_nsl(v, x, t) = (L_n(v, x, t))⁻¹` associated with a gauge
function `Φ : ℝ × ℝ → ℝ` (a non-standard Lagrangian of reciprocal type). -/
noncomputable def invNullLagrangian (Φ : ℝ × ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun p ↦ (nullLagrangianOfGauge Φ p)⁻¹

/-- Definitional unfolding of `invNullLagrangian`. -/
theorem invNullLagrangian_def (Φ : ℝ × ℝ → ℝ) :
    invNullLagrangian Φ = fun p ↦ (nullLagrangianOfGauge Φ p)⁻¹ := rfl
/-- Pointwise evaluation of `invNullLagrangian`. -/
@[simp, grind =] theorem invNullLagrangian_apply (Φ : ℝ × ℝ → ℝ) (v x t : ℝ) :
    invNullLagrangian Φ (v, x, t) = (nullLagrangianOfGauge Φ (v, x, t))⁻¹ := rfl

private lemma deriv_inv_eq {u₀ : ℝ} (hu₀ : u₀ ≠ 0) :
    deriv (fun u : ℝ ↦ u⁻¹) u₀ = -(u₀ ^ 2)⁻¹ :=
  (hasDerivAt_inv hu₀).deriv

private lemma deriv_deriv_inv_eq {u₀ : ℝ} (hu₀ : u₀ ≠ 0) :
    deriv (deriv (fun u : ℝ ↦ u⁻¹)) u₀ = 2 / u₀ ^ 3 := by
  have hev : deriv (fun u : ℝ ↦ u⁻¹) =ᶠ[𝓝 u₀] fun u : ℝ ↦ -(u ^ 2)⁻¹ :=
    (eventually_ne_nhds hu₀).mono fun _ hu ↦ deriv_inv_eq hu
  have hsq : HasDerivAt (fun u : ℝ ↦ (u ^ 2)⁻¹) (-(2 * u₀) / (u₀ ^ 2) ^ 2) u₀ := by
    have h1 : HasDerivAt (fun u : ℝ ↦ (u ^ 2)⁻¹) (-((2 : ℕ) * u₀ ^ 1) / (u₀ ^ 2) ^ 2) u₀ :=
      (hasDerivAt_pow 2 u₀).inv (pow_ne_zero 2 hu₀)
    exact h1.congr_deriv (by push_cast; ring)
  have hneg : HasDerivAt (fun u : ℝ ↦ -(u ^ 2)⁻¹) (-(-(2 * u₀) / (u₀ ^ 2) ^ 2)) u₀ :=
    hsq.neg
  rw [hev.deriv_eq, hneg.deriv]; field_simp

private lemma contDiffAt_nullLagrangianOfGauge {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ Ω) {x : ℝ → ℝ} {t : ℝ} (hp : (x t, t) ∈ Ω) :
    ContDiffAt ℝ 2 (nullLagrangianOfGauge Φ) (deriv x t, x t, t) := by
  have hFst := ((hΦ.partialFst (n := 2) hΩ).contDiffAt (hΩ.mem_nhds hp)).comp
    (deriv x t, x t, t) (contDiffAt_snd.fst.prodMk contDiffAt_snd.snd)
  have hSnd := ((hΦ.partialSnd (n := 2) hΩ).contDiffAt (hΩ.mem_nhds hp)).comp
    (deriv x t, x t, t) (contDiffAt_snd.fst.prodMk contDiffAt_snd.snd)
  simpa [nullLagrangianOfGauge_def, totalTimeDeriv_def] using (hFst.mul contDiffAt_fst).add hSnd

/-- Exact Euler–Lagrange formula for the inverse null Lagrangian `invNullLagrangian Φ = 1 / L_n`
for a `C³` gauge function `Φ` along a `C²` curve `x` where `L_n(x'(t), x(t), t) ≠ 0`:
`EL(1 / L_n) = (2 ∂_x Φ / L_n³) * d(L_n)/dt`. -/
theorem eulerLagrange1D_invNullLagrangian {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ Ω) {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (hp : (x t, t) ∈ Ω)
    (hL0 : nullLagrangianOfGauge Φ (deriv x t, x t, t) ≠ 0) :
    eulerLagrange1D (invNullLagrangian Φ) x t =
      2 * partialFst Φ (x t, t) / (nullLagrangianOfGauge Φ (deriv x t, x t, t)) ^ 3 *
        deriv (fun s ↦ nullLagrangianOfGauge Φ (deriv x s, x s, s)) t := by
  have hL_cd := contDiffAt_nullLagrangianOfGauge hΩ hΦ hp
  have hF_cd : ContDiffAt ℝ 2 (fun u : ℝ ↦ u⁻¹) (nullLagrangianOfGauge Φ (deriv x t, x t, t)) :=
    contDiffAt_id.inv hL0
  rw [invNullLagrangian_def, eulerLagrange1D_comp hL_cd hF_cd hx,
    eulerLagrange1D_nullLagrangianOfGauge_eq_zero hΩ (hΦ.of_le (by norm_num)) hx hp,
    mul_zero, zero_add, lagrangianVelDeriv_nullLagrangianOfGauge, deriv_deriv_inv_eq hL0]
  ring

/-- Vanishing equivalence for `eulerLagrange1D (invNullLagrangian Φ)`: whenever `∂_x Φ(x(t), t) ≠ 0`
and `L_n(x'(t), x(t), t) ≠ 0`, `EL(1 / L_n) = 0 ↔ d(L_n)/dt = 0`. -/
theorem eulerLagrange1D_invNullLagrangian_eq_zero_iff {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ Ω) {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (hp : (x t, t) ∈ Ω)
    (hFst : partialFst Φ (x t, t) ≠ 0)
    (hL0 : nullLagrangianOfGauge Φ (deriv x t, x t, t) ≠ 0) :
    eulerLagrange1D (invNullLagrangian Φ) x t = 0 ↔
      deriv (fun s ↦ nullLagrangianOfGauge Φ (deriv x s, x s, s)) t = 0 := by
  have hpre : 2 * partialFst Φ (x t, t) / (nullLagrangianOfGauge Φ (deriv x t, x t, t)) ^ 3 ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero hFst) (pow_ne_zero 3 hL0)
  rw [eulerLagrange1D_invNullLagrangian hΩ hΦ hx hp hL0, mul_eq_zero, or_iff_right hpre]

/-- Second-order ODE characterization for `invNullLagrangian Φ`: when `∂_x Φ(x(t), t) ≠ 0` and
`L_n(x'(t), x(t), t) ≠ 0`, `EL(1 / L_n) = 0` is equivalent to
`∂_x Φ * x'' + (∂_xx Φ * x' + 2 ∂_xt Φ) * x' + ∂_tt Φ = 0`. -/
theorem eulerLagrange1D_invNullLagrangian_eq_zero_iff_ode {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ Ω) {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (hp : (x t, t) ∈ Ω)
    (hFst : partialFst Φ (x t, t) ≠ 0)
    (hL0 : nullLagrangianOfGauge Φ (deriv x t, x t, t) ≠ 0) :
    eulerLagrange1D (invNullLagrangian Φ) x t = 0 ↔
      partialFst Φ (x t, t) * deriv (deriv x) t +
        (partialFst (partialFst Φ) (x t, t) * deriv x t +
          2 * partialSnd (partialFst Φ) (x t, t)) * deriv x t +
        partialSnd (partialSnd Φ) (x t, t) = 0 := by
  rw [eulerLagrange1D_invNullLagrangian_eq_zero_iff hΩ hΦ hx hp hFst hL0]
  have hd := hasDerivAt_totalTimeDeriv_eq hΩ (hΦ.of_le (by norm_num)) hx hp
  have heq : (fun s ↦ nullLagrangianOfGauge Φ (deriv x s, x s, s)) =
      fun s ↦ totalTimeDeriv Φ (deriv x s) (x s) s := rfl
  rw [heq, hd.deriv]

/-- Specialization of `eulerLagrange1D_invNullLagrangian_eq_zero_iff_ode` to the constant-force
gauge `constForceGauge c₁` (`Φ(x, t) = c₁ x t`): for `c₁ * t ≠ 0` and
`c₁ * (x'(t) * t + x(t)) ≠ 0`, `EL(1 / L_n) = 0 ↔ c₁ t x''(t) + 2 c₁ x'(t) = 0`. -/
theorem eulerLagrange1D_invNullLagrangian_constForce_iff (c₁ : ℝ) {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (hct : c₁ * t ≠ 0)
    (hL0 : c₁ * (deriv x t * t + x t) ≠ 0) :
    eulerLagrange1D (invNullLagrangian (constForceGauge c₁)) x t = 0 ↔
      c₁ * t * deriv (deriv x) t + 2 * c₁ * deriv x t = 0 := by
  have hΦ : ContDiffOn ℝ 3 (constForceGauge c₁) univ :=
    (((contDiff_const (c := c₁) : ContDiff ℝ ∞ _).mul contDiff_fst).mul
      contDiff_snd).contDiffOn.of_le (by norm_num)
  have hFst : ∀ a b, partialFst (constForceGauge c₁) (a, b) = c₁ * b := fun a b ↦ by
    simp [partialFst_def, constForceGauge_apply]
  have hSnd : ∀ a b, partialSnd (constForceGauge c₁) (a, b) = c₁ * a := fun a b ↦ by
    simp [partialSnd_def, constForceGauge_apply]
  have hFstEq : partialFst (constForceGauge c₁) = fun p ↦ c₁ * p.2 :=
    funext fun ⟨a, b⟩ ↦ hFst a b
  have hSndEq : partialSnd (constForceGauge c₁) = fun p ↦ c₁ * p.1 :=
    funext fun ⟨a, b⟩ ↦ hSnd a b
  have hL0' : nullLagrangianOfGauge (constForceGauge c₁) (deriv x t, x t, t) ≠ 0 := by
    rw [nullLagrangianOfGauge_apply, totalTimeDeriv_def, hFst, hSnd]
    convert hL0 using 1; ring
  rw [eulerLagrange1D_invNullLagrangian_eq_zero_iff_ode isOpen_univ hΦ hx (mem_univ _)
    (by rw [hFst]; exact hct) hL0', hFstEq, hSndEq]
  have hxx : partialFst (fun p : ℝ × ℝ ↦ c₁ * p.2) (x t, t) = 0 := by simp
  have hxt : partialSnd (fun p : ℝ × ℝ ↦ c₁ * p.2) (x t, t) = c₁ := by rw [partialSnd_def]; simp
  have htt : partialSnd (fun p : ℝ × ℝ ↦ c₁ * p.1) (x t, t) = 0 := by simp
  rw [hxx, hxt, htt]; constructor <;> intro h <;> linarith

/-- Specialization of `eulerLagrange1D_invNullLagrangian_eq_zero_iff_ode` to the cosine-force
gauge `cosForceGauge F₀` (`Φ(x, t) = x F₀ sin t`): for `F₀ sin t ≠ 0` and
`F₀ (x'(t) sin t + x(t) cos t) ≠ 0`,
`EL(1 / L_n) = 0 ↔ F₀ sin t x''(t) + 2 F₀ cos t x'(t) - x(t) F₀ sin t = 0`. -/
theorem eulerLagrange1D_invNullLagrangian_cosForce_iff (F₀ : ℝ) {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (hFt : F₀ * Real.sin t ≠ 0)
    (hL0 : F₀ * (deriv x t * Real.sin t + x t * Real.cos t) ≠ 0) :
    eulerLagrange1D (invNullLagrangian (cosForceGauge F₀)) x t = 0 ↔
      F₀ * Real.sin t * deriv (deriv x) t + 2 * F₀ * Real.cos t * deriv x t -
        x t * F₀ * Real.sin t = 0 := by
  have hΦ : ContDiffOn ℝ 3 (cosForceGauge F₀) univ :=
    (contDiff_cosForceGauge F₀).contDiffOn.of_le (by simp)
  have hFstEq : partialFst (cosForceGauge F₀) = fun p ↦ F₀ * Real.sin p.2 :=
    funext fun ⟨a, b⟩ ↦ partialFst_linear_sep (cosForceGauge_sep F₀) a b
  have hSndEq : partialSnd (cosForceGauge F₀) = fun p ↦ p.1 * F₀ * Real.cos p.2 :=
    funext fun ⟨a, b⟩ ↦ by
      rw [partialSnd_linear_sep (cosForceGauge_sep F₀) (hasDerivAt_cosForce_profile F₀)]; ring
  have hL0' : nullLagrangianOfGauge (cosForceGauge F₀) (deriv x t, x t, t) ≠ 0 := by
    rw [nullLagrangianOfGauge_apply, totalTimeDeriv_cosForceGauge, cosForceNullLag_def]
    exact hL0
  rw [eulerLagrange1D_invNullLagrangian_eq_zero_iff_ode isOpen_univ hΦ hx (mem_univ _)
    (by rw [partialFst_linear_sep (cosForceGauge_sep F₀)]; exact hFt) hL0', hFstEq, hSndEq]
  have hxx : partialFst (fun p : ℝ × ℝ ↦ F₀ * Real.sin p.2) (x t, t) = 0 := by
    rw [partialFst_def]; simp
  have hxt : partialSnd (fun p : ℝ × ℝ ↦ F₀ * Real.sin p.2) (x t, t) = F₀ * Real.cos t := by
    rw [partialSnd_def]; exact ((Real.hasDerivAt_sin t).const_mul F₀).deriv
  have htt : partialSnd (fun p : ℝ × ℝ ↦ p.1 * F₀ * Real.cos p.2) (x t, t) =
      -(x t * F₀ * Real.sin t) := by
    rw [partialSnd_def]; dsimp only
    simp
  rw [hxx, hxt, htt]; constructor <;> intro h <;> linarith

end InverseNullLagrangians

end Papers.arxiv_2210_08144

end
