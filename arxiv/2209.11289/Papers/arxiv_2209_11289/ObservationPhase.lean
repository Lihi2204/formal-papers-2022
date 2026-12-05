module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac E. Weintraub, Alexander Von Moll,
   Eloy Garcia, David W. Casbeer, Meir Pachter, "Surveillance of a Faster Fixed-Course Target",
   arXiv:2209.11289, https://arxiv.org/abs/2209.11289. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Papers.arxiv_2209_11289.ProblemFormulation

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Phase II: Pontryagin Necessary Conditions and Closed-Form Optimal Heading

This module formalizes the Pontryagin Minimum Principle derivation and closed-form optimal
control formulas of Section III (`Phase - II: Observation Phase`) of `arXiv:2209.11289v1`,
establishing control stationarity, costate constancy, terminal range-manifold transversality,
the closed-form optimal Phase-II observer heading `ψ*_{O,2}`, and the Phase-II observation
duration function `t_obs(α, R, λ)`.

## Main declarations

- `Papers.arxiv_2209_11289.phase2Hamiltonian`,
  `Papers.arxiv_2209_11289.terminalManifoldGrad`: Phase-II Pontryagin control Hamiltonian
  `p_{x_O} α cos ψ + p_{y_O} α sin ψ + p_{y_T}` and Riesz gradient
  `[2 x_O, 2(y_O - y_T), 2(y_T - y_O)]ᵀ` of `surveillanceTerminalManifold`.
- `Papers.arxiv_2209_11289.phase2Hamiltonian_eq_pontryaginHamiltonian`,
  `Papers.arxiv_2209_11289.hasDerivAt_phase2Hamiltonian`,
  `Papers.arxiv_2209_11289.deriv_phase2Hamiltonian_eq_zero_iff`,
  `Papers.arxiv_2209_11289.sin_cos_of_phase2_stationarity`,
  `Papers.arxiv_2209_11289.hasFDerivAt_phase2Hamiltonian_state`,
  `Papers.arxiv_2209_11289.costate_eq_of_hasDerivAt_zero`,
  `Papers.arxiv_2209_11289.hasFDerivAt_surveillanceTerminalManifold`,
  `Papers.arxiv_2209_11289.costate_terminal_transversality`,
  `Papers.arxiv_2209_11289.sin_sq_of_terminal_transversality`: Pontryagin necessary conditions
  for control stationarity, costate constancy, and terminal transversality on the range boundary.
- `Papers.arxiv_2209_11289.optimalHeadingPhase2`,
  `Papers.arxiv_2209_11289.phase2ObservationFormula`,
  `Papers.arxiv_2209_11289.phase2ObservationTime`: closed-form optimal Phase-II heading
  `arccos (((α² - 1) sin λ) / (α² + 2 α cos λ + 1))`, algebraic observation-time expression
  `2R(α + cos λ) / (1 - α²)`, and nonnegative Phase-II observation duration
  `max 0 (2R(α + cos λ) / (1 - α²))`.

## Source correspondence

Compiled TeX in `main.tex` (`arXiv:2209.11289v1`):
- `\label{sec:ObservationPhase}`, `\label{eq:optimalHeading2}`:
  `phase2Hamiltonian`, `phase2Hamiltonian_eq_pontryaginHamiltonian`,
  `hasDerivAt_phase2Hamiltonian`, `deriv_phase2Hamiltonian_eq_zero_iff`,
  `sin_cos_of_phase2_stationarity`, `hasFDerivAt_phase2Hamiltonian_state`,
  `costate_eq_of_hasDerivAt_zero`, `terminalManifoldGrad`,
  `hasFDerivAt_surveillanceTerminalManifold`, `costate_terminal_transversality`,
  `sin_sq_of_terminal_transversality`.
- `\label{lma:OptimalHeadingII}`, `\label{eq:observationTime}`:
  `optimalHeadingPhase2`, `phase2ObservationFormula`, `phase2ObservationTime`,
  `cos_optimalHeadingPhase2`, `sin_optimalHeadingPhase2_of_nonneg`,
  `optimalHeadingPhase2_of_contact`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_11289

open MeasureTheory Set
open scoped Real EuclideanSpace

/-! ### Pontryagin Minimum Principle necessary conditions and terminal transversality -/

/-- Phase-II kinematic Pontryagin Hamiltonian
`ℋ_II(p, ψ) = p_{x_O} α cos ψ + p_{y_O} α sin ψ + p_{y_T}`. -/
noncomputable def phase2Hamiltonian (α : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (ψ : ℝ) : ℝ :=
  p 0 * α * Real.cos ψ + p 1 * α * Real.sin ψ + p 2

/-- Definitional formula for `phase2Hamiltonian`. -/
lemma phase2Hamiltonian_def (α : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (ψ : ℝ) :
    phase2Hamiltonian α p ψ = p 0 * α * Real.cos ψ + p 1 * α * Real.sin ψ + p 2 := by
  rfl

@[simp, grind =]
lemma phase2Hamiltonian_apply (α : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (ψ : ℝ) :
    phase2Hamiltonian α p ψ = p 0 * α * Real.cos ψ + p 1 * α * Real.sin ψ + p 2 := by
  rfl

/-- Bridge identifying `phase2Hamiltonian` with the general normal `pontryaginHamiltonian` for
state-independent dynamics `surveillanceDynamics α` and zero running Lagrangian (pure kinematic
part; adding the constant Lagrangian `-1` shifts the Hamiltonian by `-1` without altering any
partial derivative). -/
lemma phase2Hamiltonian_eq_pontryaginHamiltonian (α : ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (ψ : ℝ) :
    phase2Hamiltonian α p ψ =
      Dynamics.pontryaginHamiltonian (fun _ _ u ↦ surveillanceDynamics α u) 0 0 0 p ψ := by
  rw [Dynamics.pontryaginHamiltonian_apply, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, zero_add,
    PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, surveillanceDynamics_apply_zero,
    surveillanceDynamics_apply_one, surveillanceDynamics_apply_two, phase2Hamiltonian_apply]
  ring

/-- Derivative of `phase2Hamiltonian α p` with respect to the observer heading `ψ`:
`∂ℋ_II / ∂ψ = α (p_{y_O} cos ψ - p_{x_O} sin ψ)`. -/
theorem hasDerivAt_phase2Hamiltonian (α : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (ψ : ℝ) :
    HasDerivAt (phase2Hamiltonian α p) (α * (p 1 * Real.cos ψ - p 0 * Real.sin ψ)) ψ := by
  have h₁ : HasDerivAt (fun u ↦ p 0 * α * Real.cos u) (p 0 * α * (-Real.sin ψ)) ψ :=
    (Real.hasDerivAt_cos ψ).const_mul (p 0 * α)
  have h₂ : HasDerivAt (fun u ↦ p 1 * α * Real.sin u) (p 1 * α * Real.cos ψ) ψ :=
    (Real.hasDerivAt_sin ψ).const_mul (p 1 * α)
  have h₃ : HasDerivAt (phase2Hamiltonian α p)
      (p 0 * α * (-Real.sin ψ) + p 1 * α * Real.cos ψ) ψ :=
    (h₁.add h₂).add_const (p 2)
  have hderiv_eq : p 0 * α * (-Real.sin ψ) + p 1 * α * Real.cos ψ =
      α * (p 1 * Real.cos ψ - p 0 * Real.sin ψ) := by ring
  rwa [hderiv_eq] at h₃

/-- For nonzero speed ratio `α ≠ 0`, Pontryagin control stationarity `∂ℋ_II / ∂ψ = 0` holds if and
only if `p_{y_O} cos ψ - p_{x_O} sin ψ = 0`. -/
theorem deriv_phase2Hamiltonian_eq_zero_iff {α : ℝ} (hα : α ≠ 0)
    (p : EuclideanSpace ℝ (Fin 3)) (ψ : ℝ) :
    deriv (phase2Hamiltonian α p) ψ = 0 ↔ p 1 * Real.cos ψ - p 0 * Real.sin ψ = 0 := by
  rw [(hasDerivAt_phase2Hamiltonian α p ψ).deriv, mul_eq_zero, or_iff_right hα]

/-- Solving the Phase-II stationarity equation `p_{y_O} cos ψ - p_{x_O} sin ψ = 0` on the branch
`0 ≤ p_{x_O} cos ψ + p_{y_O} sin ψ` with `(p_{x_O}, p_{y_O}) ≠ (0, 0)` uniquely determines
`sin ψ = p_{y_O} / √(p_{x_O}² + p_{y_O}²)` and `cos ψ = p_{x_O} / √(p_{x_O}² + p_{y_O}²)`. -/
theorem sin_cos_of_phase2_stationarity {p : EuclideanSpace ℝ (Fin 3)} {ψ : ℝ}
    (hp : p 0 ≠ 0 ∨ p 1 ≠ 0)
    (hstat : p 1 * Real.cos ψ - p 0 * Real.sin ψ = 0)
    (halign : 0 ≤ p 0 * Real.cos ψ + p 1 * Real.sin ψ) :
    Real.sin ψ = p 1 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ∧
      Real.cos ψ = p 0 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := by
  set r := Real.sqrt (p 0 ^ 2 + p 1 ^ 2)
  have hsq_pos : 0 < p 0 ^ 2 + p 1 ^ 2 := by
    rcases hp with hp0 | hp1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hp0) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hp1)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hsq_pos
  have hr_sq : r ^ 2 = p 0 ^ 2 + p 1 ^ 2 := Real.sq_sqrt hsq_pos.le
  have hprod_sq : (p 0 * Real.cos ψ + p 1 * Real.sin ψ) ^ 2 = r ^ 2 := by
    calc
      (p 0 * Real.cos ψ + p 1 * Real.sin ψ) ^ 2 =
          (p 0 * Real.cos ψ + p 1 * Real.sin ψ) ^ 2 +
            (p 1 * Real.cos ψ - p 0 * Real.sin ψ) ^ 2 := by rw [hstat]; ring
      _ = (p 0 ^ 2 + p 1 ^ 2) * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one, hr_sq]
  have hprod : p 0 * Real.cos ψ + p 1 * Real.sin ψ = r :=
    (sq_eq_sq₀ halign hr_pos.le).mp hprod_sq
  have hsin_mul : r ^ 2 * Real.sin ψ = p 1 * r := by
    calc
      r ^ 2 * Real.sin ψ = (p 0 ^ 2 + p 1 ^ 2) * Real.sin ψ := by rw [hr_sq]
      _ = p 1 * (p 0 * Real.cos ψ + p 1 * Real.sin ψ) -
            p 0 * (p 1 * Real.cos ψ - p 0 * Real.sin ψ) := by ring
      _ = p 1 * r := by rw [hprod, hstat]; ring
  have hcos_mul : r ^ 2 * Real.cos ψ = p 0 * r := by
    calc
      r ^ 2 * Real.cos ψ = (p 0 ^ 2 + p 1 ^ 2) * Real.cos ψ := by rw [hr_sq]
      _ = p 0 * (p 0 * Real.cos ψ + p 1 * Real.sin ψ) +
            p 1 * (p 1 * Real.cos ψ - p 0 * Real.sin ψ) := by ring
      _ = p 0 * r := by rw [hprod, hstat]; ring
  refine ⟨?_, ?_⟩
  · rw [eq_div_iff hr_pos.ne']
    nlinarith
  · rw [eq_div_iff hr_pos.ne']
    nlinarith

/-- Because the Phase-II Hamiltonian does not depend on the state `x`, its Fréchet derivative with
respect to `x` vanishes identically (`∂ℋ_II / ∂x = 0`). -/
theorem hasFDerivAt_phase2Hamiltonian_state (α : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (ψ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 3) ↦ phase2Hamiltonian α p ψ)
      (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x :=
  hasFDerivAt_const (phase2Hamiltonian α p ψ) x

/-- **Costate constancy**: any continuous costate trajectory `p : ℝ → EuclideanSpace ℝ (Fin 3)` on
`[t₂, t_f]` satisfying the adjoint equation `ṗ(t) = 0` outside a finite set `F` is constant across
`[t₂, t_f]`. -/
theorem costate_eq_of_hasDerivAt_zero {p : ℝ → EuclideanSpace ℝ (Fin 3)} {t₂ t_f : ℝ}
    (hp_cont : ContinuousOn p (Icc t₂ t_f)) {F : Finset ℝ}
    (hp_deriv : ∀ s ∈ Ioo t₂ t_f \ (F : Set ℝ), HasDerivAt p 0 s)
    {t : ℝ} (ht_mem : t ∈ Icc t₂ t_f) :
    p t = p t₂ := by
  have hcont_sub : ContinuousOn p (uIcc t₂ t) := by
    rw [uIcc_of_le ht_mem.1]
    exact hp_cont.mono (Icc_subset_Icc_right ht_mem.2)
  have hderiv_sub : ∀ s ∈ Ioo (min t₂ t) (max t₂ t) \ (F : Set ℝ), HasDerivAt p 0 s := by
    rw [min_eq_left ht_mem.1, max_eq_right ht_mem.1]
    exact fun s hs ↦ hp_deriv s ⟨⟨hs.1.1, hs.1.2.trans_le ht_mem.2⟩, hs.2⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F)
    hcont_sub hderiv_sub intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  exact sub_eq_zero.mp hftc.symm

/-- Euclidean gradient `∇m(x) = [2 x_O, 2(y_O - y_T), 2(y_T - y_O)]ᵀ` of the terminal range-boundary
function `surveillanceTerminalManifold R x = x_O² + (y_O - y_T)² - R²`. -/
noncomputable def terminalManifoldGrad (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  spaceState (2 * x 0) (2 * (x 1 - x 2)) (2 * (x 2 - x 1))

/-- Definitional formula for `terminalManifoldGrad`. -/
lemma terminalManifoldGrad_def (x : EuclideanSpace ℝ (Fin 3)) :
    terminalManifoldGrad x = spaceState (2 * x 0) (2 * (x 1 - x 2)) (2 * (x 2 - x 1)) := by
  rfl

@[simp, grind =]
lemma terminalManifoldGrad_apply_zero (x : EuclideanSpace ℝ (Fin 3)) :
    terminalManifoldGrad x 0 = 2 * x 0 := by
  rw [terminalManifoldGrad_def, spaceState_apply_zero]

@[simp, grind =]
lemma terminalManifoldGrad_apply_one (x : EuclideanSpace ℝ (Fin 3)) :
    terminalManifoldGrad x 1 = 2 * (x 1 - x 2) := by
  rw [terminalManifoldGrad_def, spaceState_apply_one]

@[simp, grind =]
lemma terminalManifoldGrad_apply_two (x : EuclideanSpace ℝ (Fin 3)) :
    terminalManifoldGrad x 2 = 2 * (x 2 - x 1) := by
  rw [terminalManifoldGrad_def, spaceState_apply_two]

/-- Fréchet derivative of `surveillanceTerminalManifold R` at `x`, represented via the Riesz inner
product against `terminalManifoldGrad x`. -/
theorem hasFDerivAt_surveillanceTerminalManifold (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (surveillanceTerminalManifold R) (innerSL ℝ (terminalManifoldGrad x)) x := by
  let L₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  let L₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 3)
  let L₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hd₀ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ 2)
      (((2 : ℕ) • (x 0) ^ (2 - 1)) • L₀) x :=
    L₀.hasFDerivAt.pow 2
  have hd₁₂ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 1 - y 2) ^ 2)
      (((2 : ℕ) • (x 1 - x 2) ^ (2 - 1)) • (L₁ - L₂)) x :=
    (L₁.hasFDerivAt.sub L₂.hasFDerivAt).pow 2
  have hd : HasFDerivAt (surveillanceTerminalManifold R)
      (((2 : ℕ) • (x 0) ^ (2 - 1)) • L₀ +
        ((2 : ℕ) • (x 1 - x 2) ^ (2 - 1)) • (L₁ - L₂)) x := by
    have heq : surveillanceTerminalManifold R =
        fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ 2 + (y 1 - y 2) ^ 2 - R ^ 2 := by
      ext y
      exact surveillanceTerminalManifold_apply R y
    rw [heq]
    exact (hd₀.add hd₁₂).sub_const (R ^ 2)
  refine hd.congr_fderiv ?_
  ext v
  have hinner : inner ℝ (terminalManifoldGrad x) v =
      2 * x 0 * v 0 + 2 * (x 1 - x 2) * v 1 + 2 * (x 2 - x 1) * v 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, terminalManifoldGrad_apply_zero,
      terminalManifoldGrad_apply_one, terminalManifoldGrad_apply_two]
    ring
  simp only [add_apply, smul_apply, sub_apply, EuclideanSpace.coe_proj, L₀, L₁, L₂,
    innerSL_apply_apply, hinner, Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat,
    smul_eq_mul]
  ring

/-- Componentwise terminal costate transversality formulas (`-p(t_f) = σ ∇m(x(t_f))`) for zero
terminal cost. -/
theorem costate_terminal_transversality {p_f x_f : EuclideanSpace ℝ (Fin 3)} {σ : ℝ}
    (htrans : -p_f = σ • terminalManifoldGrad x_f) :
    p_f 0 = -2 * σ * x_f 0 ∧
      p_f 1 = 2 * σ * (x_f 2 - x_f 1) ∧
      p_f 2 = 2 * σ * (x_f 1 - x_f 2) := by
  have h : p_f = -(σ • terminalManifoldGrad x_f) := neg_eq_iff_eq_neg.mp htrans
  refine ⟨?_, ?_, ?_⟩
  · have h₀ := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, terminalManifoldGrad_apply_zero] at h₀
    linarith
  · have h₁ := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
    simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, terminalManifoldGrad_apply_one] at h₁
    linarith
  · have h₂ := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, terminalManifoldGrad_apply_two] at h₂
    linarith

/-- Substituting the terminal transversality condition `-p_f = σ • terminalManifoldGrad x_f`
(`σ ≠ 0`) on the range boundary `dist (observerPos x_f) (targetPos x_f) = R` (`0 < R`) into the
stationarity condition `p_{y_O} cos ψ - p_{x_O} sin ψ = 0` yields
`sin² ψ = ((y_T(t_f) - y_O(t_f)) / R)²`, i.e., `sin ψ = ±(y_T(t_f) - y_O(t_f)) / R`. -/
theorem sin_sq_of_terminal_transversality {p_f x_f : EuclideanSpace ℝ (Fin 3)} {σ R ψ : ℝ}
    (htrans : -p_f = σ • terminalManifoldGrad x_f)
    (hstat : p_f 1 * Real.cos ψ - p_f 0 * Real.sin ψ = 0)
    (hbdy : dist (observerPos x_f) (targetPos x_f) = R)
    (hR : 0 < R) (hσ : σ ≠ 0) :
    Real.sin ψ ^ 2 = ((x_f 2 - x_f 1) / R) ^ 2 := by
  obtain ⟨hp₀, hp₁, -⟩ := costate_terminal_transversality htrans
  have hrel : (x_f 2 - x_f 1) * Real.cos ψ + x_f 0 * Real.sin ψ = 0 := by
    have hstat' : 2 * σ * ((x_f 2 - x_f 1) * Real.cos ψ + x_f 0 * Real.sin ψ) = 0 := by
      calc
        2 * σ * ((x_f 2 - x_f 1) * Real.cos ψ + x_f 0 * Real.sin ψ) =
            p_f 1 * Real.cos ψ - p_f 0 * Real.sin ψ := by rw [hp₀, hp₁]; ring
        _ = 0 := hstat
    rcases mul_eq_zero.mp hstat' with h2σ | h0
    · exact absurd (mul_eq_zero.mp h2σ |>.resolve_left two_ne_zero) hσ
    · exact h0
  have hR_sq : x_f 0 ^ 2 + (x_f 1 - x_f 2) ^ 2 = R ^ 2 := by
    rw [← dist_observerPos_targetPos_sq, hbdy]
  have hsin_eq : R ^ 2 * Real.sin ψ ^ 2 = (x_f 2 - x_f 1) ^ 2 := by
    calc
      R ^ 2 * Real.sin ψ ^ 2 = (x_f 0 ^ 2 + (x_f 2 - x_f 1) ^ 2) * Real.sin ψ ^ 2 := by
        rw [← hR_sq]; ring
      _ = (x_f 2 - x_f 1) ^ 2 * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) +
            ((x_f 2 - x_f 1) * Real.cos ψ + x_f 0 * Real.sin ψ) *
              (x_f 0 * Real.sin ψ - (x_f 2 - x_f 1) * Real.cos ψ) := by ring
      _ = (x_f 2 - x_f 1) ^ 2 := by rw [Real.sin_sq_add_cos_sq, hrel]; ring
  rw [div_pow, eq_div_iff (pow_ne_zero 2 hR.ne')]
  linarith

/-! ### Closed-form Phase-II optimal heading and observation duration -/

/-- Closed-form Phase-II optimal observer heading
`ψ*_{O,2}(α, λ) = arccos (((α² - 1) sin λ) / (α² + 2 α cos λ + 1))`. -/
noncomputable def optimalHeadingPhase2 (α lam : ℝ) : ℝ :=
  Real.arccos (((α ^ 2 - 1) * Real.sin lam) / (α ^ 2 + 2 * α * Real.cos lam + 1))

/-- Definitional formula for `optimalHeadingPhase2`. -/
lemma optimalHeadingPhase2_def (α lam : ℝ) :
    optimalHeadingPhase2 α lam =
      Real.arccos (((α ^ 2 - 1) * Real.sin lam) / (α ^ 2 + 2 * α * Real.cos lam + 1)) := by
  rfl

/-- Algebraic Phase-II observation duration formula `2R(α + cos λ) / (1 - α²)`. -/
noncomputable def phase2ObservationFormula (α R lam : ℝ) : ℝ :=
  2 * R * (α + Real.cos lam) / (1 - α ^ 2)

/-- Definitional formula for `phase2ObservationFormula`. -/
lemma phase2ObservationFormula_def (α R lam : ℝ) :
    phase2ObservationFormula α R lam = 2 * R * (α + Real.cos lam) / (1 - α ^ 2) := by
  rfl

/-- Nonnegative Phase-II observation duration `t_obs(α, R, λ) = max 0 (2R(α + cos λ) / (1 - α²))`,
accounting for zero observation time when `α + cos λ ≤ 0`. -/
noncomputable def phase2ObservationTime (α R lam : ℝ) : ℝ :=
  max 0 (phase2ObservationFormula α R lam)

/-- Definitional formula for `phase2ObservationTime`. -/
lemma phase2ObservationTime_def (α R lam : ℝ) :
    phase2ObservationTime α R lam = max 0 (phase2ObservationFormula α R lam) := by
  rfl

/-- Strict positivity of the Phase-II denominator `α² + 2 α cos λ + 1` for `0 ≤ α < 1`. -/
lemma phase2Denom_pos {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (lam : ℝ) :
    0 < α ^ 2 + 2 * α * Real.cos lam + 1 := by
  have hcos : -1 ≤ Real.cos lam := Real.neg_one_le_cos lam
  have h1 : (1 - α) ^ 2 ≤ α ^ 2 + 2 * α * Real.cos lam + 1 := by nlinarith
  have h2 : 0 < (1 - α) ^ 2 := sq_pos_of_pos (sub_pos.mpr hα₁)
  exact h2.trans_le h1

private lemma phase2Denom_sq_sub_num_sq (α lam : ℝ) :
    (α ^ 2 + 2 * α * Real.cos lam + 1) ^ 2 - ((α ^ 2 - 1) * Real.sin lam) ^ 2 =
      (2 * α + (1 + α ^ 2) * Real.cos lam) ^ 2 := by
  have hsc : Real.sin lam ^ 2 = 1 - Real.cos lam ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq lam]
  calc
    (α ^ 2 + 2 * α * Real.cos lam + 1) ^ 2 - ((α ^ 2 - 1) * Real.sin lam) ^ 2 =
        (α ^ 2 + 2 * α * Real.cos lam + 1) ^ 2 - (α ^ 2 - 1) ^ 2 * Real.sin lam ^ 2 := by ring
    _ = (α ^ 2 + 2 * α * Real.cos lam + 1) ^ 2 -
          (α ^ 2 - 1) ^ 2 * (1 - Real.cos lam ^ 2) := by rw [hsc]
    _ = (2 * α + (1 + α ^ 2) * Real.cos lam) ^ 2 := by ring

/-- The argument of `arccos` in `optimalHeadingPhase2` lies in `[-1, 1]` whenever `0 ≤ α < 1`. -/
lemma abs_optimalHeadingPhase2_arg_le_one {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (lam : ℝ) :
    |((α ^ 2 - 1) * Real.sin lam) / (α ^ 2 + 2 * α * Real.cos lam + 1)| ≤ 1 := by
  have hden : 0 < α ^ 2 + 2 * α * Real.cos lam + 1 := phase2Denom_pos hα₀ hα₁ lam
  rw [abs_div, abs_of_pos hden, div_le_one hden, abs_le]
  refine abs_le_of_sq_le_sq' ?_ hden.le
  rw [← sub_nonneg, phase2Denom_sq_sub_num_sq]
  exact sq_nonneg _

/-- Exact cosine of `optimalHeadingPhase2 α lam` for `0 ≤ α < 1`. -/
lemma cos_optimalHeadingPhase2 {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (lam : ℝ) :
    Real.cos (optimalHeadingPhase2 α lam) =
      ((α ^ 2 - 1) * Real.sin lam) / (α ^ 2 + 2 * α * Real.cos lam + 1) := by
  have habs := abs_le.mp (abs_optimalHeadingPhase2_arg_le_one hα₀ hα₁ lam)
  exact Real.cos_arccos habs.1 habs.2

/-- When `0 < α < 1` and `0 ≤ α + cos λ`, the vertical velocity numerator
`2 α + (1 + α²) cos λ` is strictly positive and determines `sin (optimalHeadingPhase2 α lam)`. -/
lemma sin_optimalHeadingPhase2_of_nonneg {α lam : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hlam : 0 ≤ α + Real.cos lam) :
    0 < 2 * α + (1 + α ^ 2) * Real.cos lam ∧
      Real.sin (optimalHeadingPhase2 α lam) =
        (2 * α + (1 + α ^ 2) * Real.cos lam) / (α ^ 2 + 2 * α * Real.cos lam + 1) := by
  have hnum_pos : 0 < 2 * α + (1 + α ^ 2) * Real.cos lam := by
    have hdecomp : 2 * α + (1 + α ^ 2) * Real.cos lam =
        (1 + α ^ 2) * (α + Real.cos lam) + α * (1 - α ^ 2) := by ring
    have h1 : 0 < 1 - α ^ 2 := by nlinarith
    have h2 : 0 ≤ (1 + α ^ 2) * (α + Real.cos lam) := mul_nonneg (by positivity) hlam
    linarith [mul_pos hα₀ h1]
  refine ⟨hnum_pos, ?_⟩
  have hden_pos : 0 < α ^ 2 + 2 * α * Real.cos lam + 1 := phase2Denom_pos hα₀.le hα₁ lam
  rw [optimalHeadingPhase2_def, Real.sin_arccos]
  have hrad : 1 - (((α ^ 2 - 1) * Real.sin lam) / (α ^ 2 + 2 * α * Real.cos lam + 1)) ^ 2 =
      ((2 * α + (1 + α ^ 2) * Real.cos lam) / (α ^ 2 + 2 * α * Real.cos lam + 1)) ^ 2 := by
    rw [div_pow, div_pow, one_sub_div (pow_ne_zero 2 hden_pos.ne'), phase2Denom_sq_sub_num_sq]
  rw [hrad, Real.sqrt_sq (div_pos hnum_pos hden_pos).le]

/-- At zero bearing `λ = 0` (observer directly ahead of the target along the `+y`-axis), the
optimal Phase-II heading is `π / 2` (due north along the target's course). -/
@[simp, grind =]
lemma optimalHeadingPhase2_zero (α : ℝ) : optimalHeadingPhase2 α 0 = Real.pi / 2 := by
  simp [optimalHeadingPhase2_def]

/-- Cartesian formula for `optimalHeadingPhase2 α (targetObserverBearing x₂)` at any contact state
`x₂` satisfying `dist (observerPos x₂) (targetPos x₂) = R` (`0 < R`, `0 ≤ α < 1`). -/
theorem optimalHeadingPhase2_of_contact {α R : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hR : 0 < R)
    {x₂ : EuclideanSpace ℝ (Fin 3)} (hbdy : dist (observerPos x₂) (targetPos x₂) = R) :
    optimalHeadingPhase2 α (targetObserverBearing x₂) =
      Real.arccos (((α ^ 2 - 1) * x₂ 0) / (R * (α ^ 2 + 1) + 2 * α * (x₂ 1 - x₂ 2))) := by
  rw [optimalHeadingPhase2_def, sin_targetObserverBearing hbdy hR,
    cos_targetObserverBearing hbdy hR]
  congr 1
  have hden_ne : α ^ 2 + 2 * α * ((x₂ 1 - x₂ 2) / R) + 1 ≠ 0 := by
    rw [← cos_targetObserverBearing hbdy hR]
    exact (phase2Denom_pos hα₀ hα₁ _).ne'
  field_simp [hR.ne', hden_ne]
  ring

/-- Nonnegativity of `phase2ObservationTime α R lam`. -/
lemma phase2ObservationTime_nonneg (α R lam : ℝ) : 0 ≤ phase2ObservationTime α R lam :=
  le_max_left 0 _

/-- When `0 ≤ R`, `0 ≤ α < 1`, and `0 ≤ α + cos λ`, `phase2ObservationTime` equals the algebraic
formula `phase2ObservationFormula`. -/
lemma phase2ObservationTime_of_nonneg {α R lam : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hR : 0 ≤ R)
    (hlam : 0 ≤ α + Real.cos lam) :
    phase2ObservationTime α R lam = phase2ObservationFormula α R lam := by
  rw [phase2ObservationTime_def, max_eq_right_iff, phase2ObservationFormula_def]
  refine div_nonneg (mul_nonneg (by linarith) hlam) ?_
  nlinarith

/-- When `0 ≤ R`, `0 ≤ α < 1`, and `α + cos λ ≤ 0`, `phase2ObservationTime` is zero. -/
lemma phase2ObservationTime_of_nonpos {α R lam : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hR : 0 ≤ R)
    (hlam : α + Real.cos lam ≤ 0) :
    phase2ObservationTime α R lam = 0 := by
  rw [phase2ObservationTime_def, max_eq_left_iff, phase2ObservationFormula_def]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) hlam)
    (by nlinarith)

end Papers.arxiv_2209_11289
end
