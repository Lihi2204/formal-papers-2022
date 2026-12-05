module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Rybczyński, Zbigniew Włodarczyk,
   "Non-exponential decay in classical stochastic processes with memory", arXiv:2205.13889 (v1),
   https://arxiv.org/abs/2205.13889, DOI: https://doi.org/10.5506/APhysPolB.54.2-A2. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DampedOscillation
public import PaperLib.Analysis.ODE.LinearScalar
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2205_13889.MemoryMaster

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Survival Probability Dynamics, Asymptotics, and Damping Regimes (Sections 3–4)

Formalizes Sections 3 (Part 2, lines 111–152, Figs. 1–2) and 4 (lines 157–176) of Rybczyński
and Włodarczyk (`arXiv:2205.13889v1`):

- Analytical solutions `survivalOverdamped` (Eq. (11)), `survivalCritical`, `survivalUnderdamped`,
  and `survivalUnified`, verified against `IsDampedDecayODEOn`, `IsMasterVolterraSol`, and
  `ODE.IsSecondOrderLinearSol`.
- Global uniqueness on $[0, \infty)$ via weighted energy, resolving the Line 113 erratum
  ($S(0) = 0$ vs. $S(0) = 1$).
- Large-time exponential asymptotic ($S(t) \sim \exp[-t(1-A)/(2\tau)]$) and short-time Taylor
  expansion $S(t) = 1 - \frac{1}{2}\gamma t^2 + O(|t|^3)$ (Eq. (12)).
- Monotonicity, positivity, parameter-$A$ ordering (Fig. 1), and global parabolic lower bound
  $S(t) > 1 - \frac{1}{2}\gamma t^2$ for $t > 0$ (Fig. 2).
- Superposition `survivalSuperposition` (Eq. (13)), quadratic expansion (Eq. (14)), and formal
  errata for L167 ($\tau_b = 2\tau(1+A)$ vs. $2\tau/(1+A)$) and L173 (linear sign flip and
  weight signs).
- Underdamped regime (`1 < 4 * γ * τ ^ 2`): envelope decay at rate $1/(2\tau)$, half-period sign
  changes, explicit zeros, Sturm oscillation bridge, and witnesses at $A = 0.3$ and $(1, 1)$.

Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2205_13889

open Asymptotics Filter Set Topology

/-! ### 1. Analytical Parameters and Damping-Regime Survival Functions -/

/-- Dimensionless damping parameter $A = \sqrt{1 - 4\gamma\tau^2}$ in Eq. (11). -/
noncomputable def decayParamA (γ τ : ℝ) : ℝ := Real.sqrt (1 - 4 * γ * τ ^ 2)
theorem decayParamA_def : decayParamA = fun γ τ : ℝ ↦ Real.sqrt (1 - 4 * γ * τ ^ 2) := (rfl)
@[simp, grind =]
theorem decayParamA_apply (γ τ : ℝ) : decayParamA γ τ = Real.sqrt (1 - 4 * γ * τ ^ 2) := (rfl)
theorem decayParamA_nonneg (γ τ : ℝ) : 0 ≤ decayParamA γ τ := Real.sqrt_nonneg _
theorem decayParamA_sq {γ τ : ℝ} (h : 4 * γ * τ ^ 2 ≤ 1) :
    decayParamA γ τ ^ 2 = 1 - 4 * γ * τ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr h)
theorem decayParamA_pos {γ τ : ℝ} (h : 4 * γ * τ ^ 2 < 1) : 0 < decayParamA γ τ :=
  Real.sqrt_pos.mpr (sub_pos.mpr h)
theorem decayParamA_lt_one {γ τ : ℝ} (hγ : 0 < γ) (hτ : 0 < τ) : decayParamA γ τ < 1 := by
  rw [decayParamA_apply, Real.sqrt_lt' one_pos, one_pow]
  linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hγ) (sq_pos_of_pos hτ)]
theorem gamma_eq_of_decayParamA {γ τ : ℝ} (hτ : τ ≠ 0) (h : 4 * γ * τ ^ 2 ≤ 1) :
    γ = (1 - decayParamA γ τ ^ 2) / (4 * τ ^ 2) := by rw [decayParamA_sq h]; field_simp; ring
theorem decayParamA_of_gamma {A τ : ℝ} (hA : 0 ≤ A) (hτ : τ ≠ 0) :
    decayParamA ((1 - A ^ 2) / (4 * τ ^ 2)) τ = A := by
  rw [decayParamA_apply, show 1 - 4 * ((1 - A ^ 2) / (4 * τ ^ 2)) * τ ^ 2 = A ^ 2 by
    field_simp; ring]
  exact Real.sqrt_sq hA

theorem dampedDiscriminant_eq_decayParamA {γ τ : ℝ} (hτ : τ ≠ 0) :
    ODE.dampedDiscriminant (1 / τ) γ = (1 - 4 * γ * τ ^ 2) / τ ^ 2 := by
  rw [ODE.dampedDiscriminant_apply]; field_simp
theorem dampedRoot1_eq_decayParamA {γ τ : ℝ} (hτ : 0 < τ) :
    ODE.dampedRoot1 (1 / τ) γ = -(1 - decayParamA γ τ) / (2 * τ) := by
  rw [ODE.dampedRoot1_apply, decayParamA_apply,
    show (1 / τ) ^ 2 - 4 * γ = (1 - 4 * γ * τ ^ 2) / τ ^ 2 by field_simp,
    Real.sqrt_div' _ (sq_nonneg τ), Real.sqrt_sq hτ.le]
  field_simp; ring
theorem dampedRoot2_eq_decayParamA {γ τ : ℝ} (hτ : 0 < τ) :
    ODE.dampedRoot2 (1 / τ) γ = -(1 + decayParamA γ τ) / (2 * τ) := by
  rw [ODE.dampedRoot2_apply, decayParamA_apply,
    show (1 / τ) ^ 2 - 4 * γ = (1 - 4 * γ * τ ^ 2) / τ ^ 2 by field_simp,
    Real.sqrt_div' _ (sq_nonneg τ), Real.sqrt_sq hτ.le]
  field_simp; ring

/-- Overdamped survival probability formula (Eq. (11)):
$S(t) = \frac{A-1}{2A} e^{-t(1+A)/(2\tau)} + \frac{1+A}{2A} e^{-t(1-A)/(2\tau)}$. -/
noncomputable def survivalOverdamped (γ τ t : ℝ) : ℝ :=
  ((decayParamA γ τ - 1) / (2 * decayParamA γ τ)) *
      Real.exp (-t * (1 + decayParamA γ τ) / (2 * τ)) +
    ((1 + decayParamA γ τ) / (2 * decayParamA γ τ)) *
      Real.exp (-t * (1 - decayParamA γ τ) / (2 * τ))
theorem survivalOverdamped_def (γ τ : ℝ) :
    survivalOverdamped γ τ = fun t : ℝ ↦
      ((decayParamA γ τ - 1) / (2 * decayParamA γ τ)) *
          Real.exp (-t * (1 + decayParamA γ τ) / (2 * τ)) +
        ((1 + decayParamA γ τ) / (2 * decayParamA γ τ)) *
          Real.exp (-t * (1 - decayParamA γ τ) / (2 * τ)) := (rfl)
@[simp, grind =]
theorem survivalOverdamped_apply (γ τ t : ℝ) :
    survivalOverdamped γ τ t =
      ((decayParamA γ τ - 1) / (2 * decayParamA γ τ)) *
          Real.exp (-t * (1 + decayParamA γ τ) / (2 * τ)) +
        ((1 + decayParamA γ τ) / (2 * decayParamA γ τ)) *
          Real.exp (-t * (1 - decayParamA γ τ) / (2 * τ)) := (rfl)
theorem survivalOverdamped_zero {γ τ : ℝ} (h : 4 * γ * τ ^ 2 < 1) :
    survivalOverdamped γ τ 0 = 1 := by
  have hA : decayParamA γ τ ≠ 0 := (decayParamA_pos h).ne'
  rw [survivalOverdamped_apply]; simp only [neg_zero, zero_mul, zero_div, Real.exp_zero, mul_one]
  field_simp; ring

/-- Critically damped survival probability ($4\gamma\tau^2 = 1$). -/
noncomputable def survivalCritical (τ t : ℝ) : ℝ := (1 + t / (2 * τ)) * Real.exp (-t / (2 * τ))
theorem survivalCritical_def (τ : ℝ) :
    survivalCritical τ = fun t : ℝ ↦ (1 + t / (2 * τ)) * Real.exp (-t / (2 * τ)) := (rfl)
@[simp, grind =]
theorem survivalCritical_apply (τ t : ℝ) :
    survivalCritical τ t = (1 + t / (2 * τ)) * Real.exp (-t / (2 * τ)) := (rfl)
theorem survivalCritical_zero (τ : ℝ) :
    survivalCritical τ 0 = 1 := by simp [survivalCritical_apply]

/-- Underdamped oscillation frequency $\omega = \sqrt{\gamma - (4\tau^2)^{-1}}$ (L175–176). -/
noncomputable def underdampedFreq (γ τ : ℝ) : ℝ := Real.sqrt (γ - (4 * τ ^ 2)⁻¹)
theorem underdampedFreq_def :
    underdampedFreq = fun γ τ : ℝ ↦ Real.sqrt (γ - (4 * τ ^ 2)⁻¹) := (rfl)
@[simp, grind =]
theorem underdampedFreq_apply (γ τ : ℝ) :
    underdampedFreq γ τ = Real.sqrt (γ - (4 * τ ^ 2)⁻¹) := (rfl)
theorem underdampedFreq_sq {γ τ : ℝ} (hτ : τ ≠ 0) (h : 1 ≤ 4 * γ * τ ^ 2) :
    underdampedFreq γ τ ^ 2 = γ - (4 * τ ^ 2)⁻¹ := by
  rw [underdampedFreq_apply]; refine Real.sq_sqrt (sub_nonneg.mpr ?_)
  rw [inv_le_iff_one_le_mul₀ (by positivity : 0 < 4 * τ ^ 2)]; linarith
theorem underdampedFreq_pos {γ τ : ℝ} (hτ : τ ≠ 0) (h : 1 < 4 * γ * τ ^ 2) :
    0 < underdampedFreq γ τ := by
  rw [underdampedFreq_apply, Real.sqrt_pos, sub_pos]
  rw [inv_lt_iff_one_lt_mul₀ (by positivity : 0 < 4 * τ ^ 2)]; linarith
theorem underdampedFreq_eq_dampedComplexRootPlus_im {γ τ : ℝ} :
    underdampedFreq γ τ = (ODE.dampedComplexRootPlus (1 / τ) γ).im := by
  rw [underdampedFreq_apply, ODE.dampedComplexRootPlus_im]
  have hrew : (4 * γ - (1 / τ) ^ 2) / 4 = γ - (4 * τ ^ 2)⁻¹ := by
    by_cases hτ : τ = 0
    · simp [hτ]
    · field_simp
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← hrew, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), h4]

/-- Underdamped oscillatory survival probability ($4\gamma\tau^2 > 1$). -/
noncomputable def survivalUnderdamped (γ τ t : ℝ) : ℝ :=
  Real.exp (-t / (2 * τ)) *
    (Real.cos (underdampedFreq γ τ * t) +
      (1 / (2 * τ * underdampedFreq γ τ)) * Real.sin (underdampedFreq γ τ * t))
theorem survivalUnderdamped_def (γ τ : ℝ) :
    survivalUnderdamped γ τ = fun t : ℝ ↦
      Real.exp (-t / (2 * τ)) * (Real.cos (underdampedFreq γ τ * t) +
        (1 / (2 * τ * underdampedFreq γ τ)) * Real.sin (underdampedFreq γ τ * t)) := (rfl)
@[simp, grind =]
theorem survivalUnderdamped_apply (γ τ t : ℝ) :
    survivalUnderdamped γ τ t =
      Real.exp (-t / (2 * τ)) * (Real.cos (underdampedFreq γ τ * t) +
        (1 / (2 * τ * underdampedFreq γ τ)) * Real.sin (underdampedFreq γ τ * t)) := (rfl)
theorem survivalUnderdamped_zero (γ τ : ℝ) : survivalUnderdamped γ τ 0 = 1 := by
  simp [survivalUnderdamped_apply]

/-- Unified survival probability across overdamped, critical, and underdamped regimes. -/
noncomputable def survivalUnified (γ τ t : ℝ) : ℝ :=
  if 4 * γ * τ ^ 2 < 1 then survivalOverdamped γ τ t
  else if 4 * γ * τ ^ 2 = 1 then survivalCritical τ t
  else survivalUnderdamped γ τ t
theorem survivalUnified_def (γ τ : ℝ) :
    survivalUnified γ τ = fun t : ℝ ↦
      if 4 * γ * τ ^ 2 < 1 then survivalOverdamped γ τ t
      else if 4 * γ * τ ^ 2 = 1 then survivalCritical τ t
      else survivalUnderdamped γ τ t := (rfl)
@[simp] theorem survivalUnified_of_overdamped {γ τ : ℝ} (h : 4 * γ * τ ^ 2 < 1) (t : ℝ) :
    survivalUnified γ τ t = survivalOverdamped γ τ t := by simp [survivalUnified, h]
@[simp] theorem survivalUnified_of_critical {γ τ : ℝ} (h : 4 * γ * τ ^ 2 = 1) (t : ℝ) :
    survivalUnified γ τ t = survivalCritical τ t := by simp [survivalUnified, h]
@[simp] theorem survivalUnified_of_underdamped {γ τ : ℝ} (h : 1 < 4 * γ * τ ^ 2) (t : ℝ) :
    survivalUnified γ τ t = survivalUnderdamped γ τ t := by
  simp [survivalUnified, h.not_gt, h.ne']
@[simp] theorem survivalUnified_zero (γ τ : ℝ) : survivalUnified γ τ 0 = 1 := by
  by_cases h1 : 4 * γ * τ ^ 2 < 1
  · rw [survivalUnified_of_overdamped h1, survivalOverdamped_zero h1]
  · by_cases h2 : 4 * γ * τ ^ 2 = 1
    · rw [survivalUnified_of_critical h2, survivalCritical_zero]
    · rw [survivalUnified_of_underdamped (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)),
        survivalUnderdamped_zero]

private lemma hasDerivAt_exp_lin (c t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (c * u)) (c * Real.exp (c * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id' t).const_mul c).exp

theorem hasDerivAt_survivalOverdamped {γ τ : ℝ} (hτ : τ ≠ 0) (h : 4 * γ * τ ^ 2 < 1) (t : ℝ) :
    HasDerivAt (survivalOverdamped γ τ)
      (-(1 - decayParamA γ τ ^ 2) / (4 * decayParamA γ τ * τ) *
        (Real.exp (-t * (1 - decayParamA γ τ) / (2 * τ)) -
          Real.exp (-t * (1 + decayParamA γ τ) / (2 * τ)))) t := by
  set A := decayParamA γ τ
  have hA : A ≠ 0 := (decayParamA_pos h).ne'
  have h1 : HasDerivAt (fun u ↦ Real.exp (-u * (1 + A) / (2 * τ)))
      ((-(1 + A) / (2 * τ)) * Real.exp (-t * (1 + A) / (2 * τ))) t := by
    convert hasDerivAt_exp_lin (-(1 + A) / (2 * τ)) t using 2 <;> ring
  have h2 : HasDerivAt (fun u ↦ Real.exp (-u * (1 - A) / (2 * τ)))
      ((-(1 - A) / (2 * τ)) * Real.exp (-t * (1 - A) / (2 * τ))) t := by
    convert hasDerivAt_exp_lin (-(1 - A) / (2 * τ)) t using 2 <;> ring
  refine (((h1.const_mul ((A - 1) / (2 * A))).fun_add
    (h2.const_mul ((1 + A) / (2 * A)))).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ (survivalOverdamped_apply γ τ u).symm)
  field_simp; ring

private lemma hasDerivAt_survivalOverdamped_deriv {γ τ : ℝ} (hτ : τ ≠ 0)
    (h : 4 * γ * τ ^ 2 < 1) (t : ℝ) :
    HasDerivAt (fun u ↦ -(1 - decayParamA γ τ ^ 2) / (4 * decayParamA γ τ * τ) *
      (Real.exp (-u * (1 - decayParamA γ τ) / (2 * τ)) -
        Real.exp (-u * (1 + decayParamA γ τ) / (2 * τ))))
      (-(1 / τ) * (-(1 - decayParamA γ τ ^ 2) / (4 * decayParamA γ τ * τ) *
        (Real.exp (-t * (1 - decayParamA γ τ) / (2 * τ)) -
          Real.exp (-t * (1 + decayParamA γ τ) / (2 * τ)))) -
        γ * survivalOverdamped γ τ t) t := by
  set A := decayParamA γ τ
  have hA : A ≠ 0 := (decayParamA_pos h).ne'
  have hA2 : 1 - A ^ 2 = 4 * γ * τ ^ 2 := by rw [decayParamA_sq h.le]; ring
  have h1 : HasDerivAt (fun u ↦ Real.exp (-u * (1 - A) / (2 * τ)))
      ((-(1 - A) / (2 * τ)) * Real.exp (-t * (1 - A) / (2 * τ))) t := by
    convert hasDerivAt_exp_lin (-(1 - A) / (2 * τ)) t using 2 <;> ring
  have h2 : HasDerivAt (fun u ↦ Real.exp (-u * (1 + A) / (2 * τ)))
      ((-(1 + A) / (2 * τ)) * Real.exp (-t * (1 + A) / (2 * τ))) t := by
    convert hasDerivAt_exp_lin (-(1 + A) / (2 * τ)) t using 2 <;> ring
  refine ((h1.fun_sub h2).const_mul (-(1 - A ^ 2) / (4 * A * τ))).congr_deriv ?_
  rw [survivalOverdamped_apply]; dsimp only [A] at *; rw [hA2]; field_simp; ring

theorem hasDerivAt_survivalCritical {τ : ℝ} (hτ : τ ≠ 0) (t : ℝ) :
    HasDerivAt (survivalCritical τ) (-(t / (4 * τ ^ 2)) * Real.exp (-t / (2 * τ))) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u / (2 * τ)) (1 / (2 * τ)) t := by
    simpa [div_eq_mul_inv] using
      (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id' t).div_const (2 * τ))
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u / (2 * τ)))
      (-(1 / (2 * τ)) * Real.exp (-t / (2 * τ))) t := by
    convert hasDerivAt_exp_lin (-(1 / (2 * τ))) t using 2 <;> ring
  refine ((h1.fun_mul h2).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ (survivalCritical_apply τ u).symm)
  field_simp; ring

private lemma hasDerivAt_survivalCritical_deriv {γ τ : ℝ} (hτ : τ ≠ 0)
    (h : 4 * γ * τ ^ 2 = 1) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ -(u / (4 * τ ^ 2)) * Real.exp (-u / (2 * τ)))
      (-(1 / τ) * (-(t / (4 * τ ^ 2)) * Real.exp (-t / (2 * τ))) -
        γ * survivalCritical τ t) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -(u / (4 * τ ^ 2))) (-(1 / (4 * τ ^ 2))) t := by
    convert (hasDerivAt_id' t).const_mul (-(1 / (4 * τ ^ 2))) using 1
    · ext u; ring
    · ring
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u / (2 * τ)))
      (-(1 / (2 * τ)) * Real.exp (-t / (2 * τ))) t := by
    convert hasDerivAt_exp_lin (-(1 / (2 * τ))) t using 2 <;> ring
  refine (h1.fun_mul h2).congr_deriv ?_
  have hγ : γ = 1 / (4 * τ ^ 2) := by field_simp; linarith
  rw [survivalCritical_apply, hγ]; field_simp; ring

theorem hasDerivAt_survivalUnderdamped {γ τ : ℝ} (hτ : τ ≠ 0) (h : 1 < 4 * γ * τ ^ 2) (t : ℝ) :
    HasDerivAt (survivalUnderdamped γ τ)
      (-(γ / underdampedFreq γ τ) * Real.exp (-t / (2 * τ)) *
        Real.sin (underdampedFreq γ τ * t)) t := by
  set ω := underdampedFreq γ τ
  have hω : ω ≠ 0 := (underdampedFreq_pos hτ h).ne'
  have hγ : ω ^ 2 + (4 * τ ^ 2)⁻¹ = γ := by linarith [underdampedFreq_sq hτ h.le]
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u / (2 * τ)))
      (-(1 / (2 * τ)) * Real.exp (-t / (2 * τ))) t := by
    convert hasDerivAt_exp_lin (-(1 / (2 * τ))) t using 2 <;> ring
  have harg : HasDerivAt (fun u : ℝ ↦ ω * u) ω t := by simpa using (hasDerivAt_id' t).const_mul ω
  have htrig := ((Real.hasDerivAt_cos (ω * t)).comp t harg).fun_add
    (((Real.hasDerivAt_sin (ω * t)).comp t harg).const_mul (1 / (2 * τ * ω)))
  refine ((hexp.fun_mul htrig).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ (survivalUnderdamped_apply γ τ u).symm)
  calc
    -(1 / (2 * τ)) * Real.exp (-t / (2 * τ)) *
          (Real.cos (ω * t) + 1 / (2 * τ * ω) * Real.sin (ω * t)) +
        Real.exp (-t / (2 * τ)) * (-Real.sin (ω * t) * ω +
          1 / (2 * τ * ω) * (Real.cos (ω * t) * ω))
      = -((ω ^ 2 + (4 * τ ^ 2)⁻¹) / ω) * Real.exp (-t / (2 * τ)) * Real.sin (ω * t) := by
          field_simp; ring
    _ = -(γ / ω) * Real.exp (-t / (2 * τ)) * Real.sin (ω * t) := by rw [hγ]

private lemma hasDerivAt_survivalUnderdamped_deriv {γ τ : ℝ} (hτ : τ ≠ 0)
    (h : 1 < 4 * γ * τ ^ 2) (t : ℝ) :
    HasDerivAt (fun u ↦ -(γ / underdampedFreq γ τ) * Real.exp (-u / (2 * τ)) *
        Real.sin (underdampedFreq γ τ * u))
      (-(1 / τ) * (-(γ / underdampedFreq γ τ) * Real.exp (-t / (2 * τ)) *
        Real.sin (underdampedFreq γ τ * t)) - γ * survivalUnderdamped γ τ t) t := by
  set ω := underdampedFreq γ τ
  have hω : ω ≠ 0 := (underdampedFreq_pos hτ h).ne'
  have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u / (2 * τ)))
      (-(1 / (2 * τ)) * Real.exp (-t / (2 * τ))) t := by
    convert hasDerivAt_exp_lin (-(1 / (2 * τ))) t using 2 <;> ring
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.sin (ω * u)) (Real.cos (ω * t) * ω) t :=
    (Real.hasDerivAt_sin (ω * t)).comp t (by simpa using (hasDerivAt_id' t).const_mul ω)
  refine (((h1.fun_mul h2).const_mul (-(γ / ω))).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ by dsimp only [ω]; ring)
  rw [survivalUnderdamped_apply]; dsimp only [ω]
  have hne : underdampedFreq γ τ ≠ 0 := hω
  field_simp [hne]
  ring

/-! ### 2. ODE & Volterra Verification, Global Uniqueness, and Line 113 Erratum -/

theorem survivalOverdamped_isDampedDecayODEOn {γ τ : ℝ} (hτ : 0 < τ) (h : 4 * γ * τ ^ 2 < 1) :
    IsDampedDecayODEOn γ τ (survivalOverdamped γ τ) := by
  rw [isDampedDecayODEOn_iff]
  refine ⟨_, fun t _ ↦ (hasDerivAt_survivalOverdamped hτ.ne' h t).hasDerivWithinAt,
    fun t _ ↦ (hasDerivAt_survivalOverdamped_deriv hτ.ne' h t).hasDerivWithinAt,
    survivalOverdamped_zero h, by simp⟩

theorem survivalOverdamped_isMasterVolterraSol {γ τ : ℝ} (hτ : 0 < τ) (h : 4 * γ * τ ^ 2 < 1) :
    IsMasterVolterraSol γ τ (survivalOverdamped γ τ) :=
  (isMasterVolterraSol_iff_isDampedDecayODEOn hτ).mpr (survivalOverdamped_isDampedDecayODEOn hτ h)

theorem survivalOverdamped_isSecondOrderLinearSol {γ τ : ℝ} (hτ : 0 < τ)
    (h : 4 * γ * τ ^ 2 < 1) :
    ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ 1 / τ) (fun _ ↦ γ) 0
      (survivalOverdamped γ τ) := by
  set A := decayParamA γ τ
  have hA_pos : 0 < A := decayParamA_pos h
  have hA2 : A ^ 2 = 1 - 4 * γ * τ ^ 2 := decayParamA_sq h.le
  let r₁ : ℝ := -(1 - A) / (2 * τ)
  let r₂ : ℝ := -(1 + A) / (2 * τ)
  have hne : r₁ ≠ r₂ := by
    intro heq; dsimp only [r₁, r₂] at heq
    have := congrArg (· * (2 * τ)) heq
    rw [div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)] at this; linarith
  have h1 : (fun _ : ℝ ↦ 1 / τ) = fun _ ↦ -(r₁ + r₂) := by
    ext _; dsimp only [r₁, r₂]; field_simp [hτ.ne']; ring
  have h2 : (fun _ : ℝ ↦ γ) = fun _ ↦ r₁ * r₂ := by
    ext _; dsimp only [r₁, r₂]; field_simp [hτ.ne']; nlinarith [hA2]
  rw [h1, h2, ODE.isSecondOrderLinearSol_const_distinctRoots_iff hne]
  refine ⟨(1 + A) / (2 * A), (A - 1) / (2 * A), fun t ↦ ?_⟩
  rw [survivalOverdamped_apply, show r₁ * t = -t * (1 - A) / (2 * τ) by dsimp only [r₁]; ring,
    show r₂ * t = -t * (1 + A) / (2 * τ) by dsimp only [r₂]; ring]
  ring

theorem survivalCritical_isDampedDecayODEOn {γ τ : ℝ} (hτ : 0 < τ) (h : 4 * γ * τ ^ 2 = 1) :
    IsDampedDecayODEOn γ τ (survivalCritical τ) := by
  rw [isDampedDecayODEOn_iff]
  refine ⟨_, fun t _ ↦ (hasDerivAt_survivalCritical hτ.ne' t).hasDerivWithinAt,
    fun t _ ↦ (hasDerivAt_survivalCritical_deriv hτ.ne' h t).hasDerivWithinAt,
    survivalCritical_zero τ, by simp⟩

theorem survivalCritical_isMasterVolterraSol {γ τ : ℝ} (hτ : 0 < τ) (h : 4 * γ * τ ^ 2 = 1) :
    IsMasterVolterraSol γ τ (survivalCritical τ) :=
  (isMasterVolterraSol_iff_isDampedDecayODEOn hτ).mpr (survivalCritical_isDampedDecayODEOn hτ h)

theorem survivalCritical_isSecondOrderLinearSol {γ τ : ℝ} (hτ : 0 < τ) (h : 4 * γ * τ ^ 2 = 1) :
    ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ 1 / τ) (fun _ ↦ γ) 0
      (survivalCritical τ) := by
  let r : ℝ := -(1 / (2 * τ))
  have h1 : (fun _ : ℝ ↦ 1 / τ) = fun _ ↦ -(2 * r) := by ext _; dsimp only [r]; ring
  have h2 : (fun _ : ℝ ↦ γ) = fun _ ↦ r ^ 2 := by
    ext _; dsimp only [r]; field_simp [hτ.ne']; linarith
  rw [h1, h2, ODE.isSecondOrderLinearSol_const_doubleRoot_iff]
  exact ⟨1, 1 / (2 * τ), fun t ↦ by rw [survivalCritical_apply]; dsimp only [r]; ring_nf⟩

theorem survivalUnderdamped_isDampedDecayODEOn {γ τ : ℝ} (hτ : 0 < τ)
    (h : 1 < 4 * γ * τ ^ 2) : IsDampedDecayODEOn γ τ (survivalUnderdamped γ τ) := by
  rw [isDampedDecayODEOn_iff]
  refine ⟨_, fun t _ ↦ (hasDerivAt_survivalUnderdamped hτ.ne' h t).hasDerivWithinAt,
    fun t _ ↦ (hasDerivAt_survivalUnderdamped_deriv hτ.ne' h t).hasDerivWithinAt,
    survivalUnderdamped_zero γ τ, by simp⟩

theorem survivalUnderdamped_isMasterVolterraSol {γ τ : ℝ} (hτ : 0 < τ)
    (h : 1 < 4 * γ * τ ^ 2) : IsMasterVolterraSol γ τ (survivalUnderdamped γ τ) :=
  (isMasterVolterraSol_iff_isDampedDecayODEOn hτ).mpr
    (survivalUnderdamped_isDampedDecayODEOn hτ h)

theorem survivalUnderdamped_isSecondOrderLinearSol {γ τ : ℝ} (hτ : 0 < τ)
    (h : 1 < 4 * γ * τ ^ 2) :
    ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ 1 / τ) (fun _ ↦ γ) 0
      (survivalUnderdamped γ τ) := by
  set ω := underdampedFreq γ τ
  have hω : ω ≠ 0 := (underdampedFreq_pos hτ.ne' h).ne'
  let α : ℝ := -(1 / (2 * τ))
  have h1 : (fun _ : ℝ ↦ 1 / τ) = fun _ ↦ -(2 * α) := by ext _; dsimp only [α]; ring
  have h2 : (fun _ : ℝ ↦ γ) = fun _ ↦ α ^ 2 + ω ^ 2 := by
    ext _; dsimp only [α]; rw [underdampedFreq_sq hτ.ne' h.le]; field_simp [hτ.ne']; ring
  rw [h1, h2, ODE.isSecondOrderLinearSol_const_complexRoots_iff α hω]
  exact ⟨1, 1 / (2 * τ * ω),
    fun t ↦ by rw [survivalUnderdamped_apply]; dsimp only [α, ω]; ring_nf⟩

theorem survivalUnified_isDampedDecayODEOn (γ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    IsDampedDecayODEOn γ τ (survivalUnified γ τ) := by
  by_cases h1 : 4 * γ * τ ^ 2 < 1
  · rw [show survivalUnified γ τ = survivalOverdamped γ τ from
      funext (survivalUnified_of_overdamped h1)]
    exact survivalOverdamped_isDampedDecayODEOn hτ h1
  · by_cases h2 : 4 * γ * τ ^ 2 = 1
    · rw [show survivalUnified γ τ = survivalCritical τ from
        funext (survivalUnified_of_critical h2)]
      exact survivalCritical_isDampedDecayODEOn hτ h2
    · have h3 : 1 < 4 * γ * τ ^ 2 := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      rw [show survivalUnified γ τ = survivalUnderdamped γ τ from
        funext (survivalUnified_of_underdamped h3)]
      exact survivalUnderdamped_isDampedDecayODEOn hτ h3

theorem survivalUnified_isMasterVolterraSol (γ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    IsMasterVolterraSol γ τ (survivalUnified γ τ) :=
  (isMasterVolterraSol_iff_isDampedDecayODEOn hτ).mpr (survivalUnified_isDampedDecayODEOn γ hτ)

/-- Weighted energy uniqueness: any solution on $[0, \infty)$ of
$y'' + \tau^{-1} y' + \gamma y = 0$ with $y(0) = 0$ and $y'(0) = 0$ vanishes identically on
$[0, \infty)$ for all $\gamma \in \mathbb{R}$ and $\tau > 0$. -/
theorem eq_zero_of_dampedDecay_zero_init_Ici {γ τ : ℝ} (hτ : 0 < τ) {y y' : ℝ → ℝ}
    (hy : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt y (y' t) (Set.Ici 0) t)
    (hy' : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt y' (-(1 / τ) * y' t - γ * y t) (Set.Ici 0) t)
    (hy0 : y 0 = 0) (hy'0 : y' 0 = 0) :
    ∀ t ∈ Set.Ici (0 : ℝ), y t = 0 := by
  let M : ℝ := |1 - γ|
  let E : ℝ → ℝ := fun t ↦ Real.exp (-M * t) * (y' t ^ 2 + y t ^ 2)
  let E' : ℝ → ℝ := fun t ↦ Real.exp (-M * t) *
    (-M * (y' t ^ 2 + y t ^ 2) - (2 / τ) * y' t ^ 2 + 2 * (1 - γ) * y t * y' t)
  have hE_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt E (E' t) (Set.Ici 0) t := fun t ht ↦ by
    have hexp : HasDerivWithinAt (fun u ↦ Real.exp (-M * u))
        (-M * Real.exp (-M * t)) (Set.Ici 0) t := (hasDerivAt_exp_lin (-M) t).hasDerivWithinAt
    have hsq : HasDerivWithinAt (fun u ↦ y' u ^ 2 + y u ^ 2)
        (2 * y' t * (-(1 / τ) * y' t - γ * y t) + 2 * y t * y' t) (Set.Ici 0) t := by
      convert ((hy' t ht).fun_pow 2).fun_add ((hy t ht).fun_pow 2) using 1; ring
    exact (hexp.fun_mul hsq).congr_deriv (by dsimp only [E']; ring)
  have hE_anti : AntitoneOn E (Set.Ici 0) := antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Ici 0) (fun t ht ↦ (hE_deriv t ht).continuousWithinAt)
    (fun t ht ↦ (hE_deriv t (interior_subset ht)).mono interior_subset) (fun t _ ↦ by
      dsimp only [E']
      have h1 : 2 * (1 - γ) * y t * y' t ≤ M * (y' t ^ 2 + y t ^ 2) := by
        dsimp only [M]
        rcases le_total 0 (1 - γ) with h | h
        · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (y' t - y t)]
        · rw [abs_of_nonpos h]; nlinarith [sq_nonneg (y' t + y t)]
      have h2 : 0 ≤ (2 / τ) * y' t ^ 2 := by positivity
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith))
  have hE0 : E 0 = 0 := by simp [E, hy0, hy'0]
  intro t ht
  have hEt_le : E t ≤ 0 := hE0 ▸ hE_anti (Set.mem_Ici.mpr le_rfl) ht ht
  have hsq_le : y' t ^ 2 + y t ^ 2 ≤ 0 := by
    nlinarith [show E t = Real.exp (-M * t) * (y' t ^ 2 + y t ^ 2) from rfl,
      Real.exp_pos (-M * t)]
  nlinarith [sq_nonneg (y' t), sq_nonneg (y t)]

/-- Uniqueness of solutions to Eq. (10) (`IsDampedDecayODEOn`) on $[0, \infty)$. -/
theorem isDampedDecayODEOn_unique_on_Ici {γ τ : ℝ} (hτ : 0 < τ) {S₁ S₂ : ℝ → ℝ}
    (h₁ : IsDampedDecayODEOn γ τ S₁) (h₂ : IsDampedDecayODEOn γ τ S₂) :
    ∀ t ∈ Set.Ici (0 : ℝ), S₁ t = S₂ t := by
  rw [isDampedDecayODEOn_iff] at h₁ h₂
  rcases h₁ with ⟨S₁', hS₁, hS₁', hS₁0, hS₁'0⟩
  rcases h₂ with ⟨S₂', hS₂, hS₂', hS₂0, hS₂'0⟩
  have hzero := eq_zero_of_dampedDecay_zero_init_Ici (γ := γ) hτ (y := S₁ - S₂) (y' := S₁' - S₂')
    (fun t ht ↦ (hS₁ t ht).sub (hS₂ t ht))
    (fun t ht ↦ ((hS₁' t ht).sub (hS₂' t ht)).congr_deriv (by dsimp; ring))
    (by simp [hS₁0, hS₂0]) (by simp [hS₁'0, hS₂'0])
  intro t ht; exact sub_eq_zero.mp (hzero t ht)

/-- Uniqueness of solutions to the Volterra equation (`IsMasterVolterraSol`) on $[0, \infty)$. -/
theorem isMasterVolterraSol_unique_on_Ici {γ τ : ℝ} (hτ : 0 < τ) {S₁ S₂ : ℝ → ℝ}
    (h₁ : IsMasterVolterraSol γ τ S₁) (h₂ : IsMasterVolterraSol γ τ S₂) :
    ∀ t ∈ Set.Ici (0 : ℝ), S₁ t = S₂ t :=
  isDampedDecayODEOn_unique_on_Ici hτ
    ((isMasterVolterraSol_iff_isDampedDecayODEOn hτ).mp h₁)
    ((isMasterVolterraSol_iff_isDampedDecayODEOn hτ).mp h₂)

theorem eq_survivalOverdamped_of_isDampedDecayODEOn {γ τ : ℝ} (hτ : 0 < τ)
    (h : 4 * γ * τ ^ 2 < 1) {S : ℝ → ℝ} (hS : IsDampedDecayODEOn γ τ S) :
    ∀ t ∈ Set.Ici (0 : ℝ), S t = survivalOverdamped γ τ t :=
  isDampedDecayODEOn_unique_on_Ici hτ hS (survivalOverdamped_isDampedDecayODEOn hτ h)

theorem eq_survivalOverdamped_of_isMasterVolterraSol {γ τ : ℝ} (hτ : 0 < τ)
    (h : 4 * γ * τ ^ 2 < 1) {S : ℝ → ℝ} (hS : IsMasterVolterraSol γ τ S) :
    ∀ t ∈ Set.Ici (0 : ℝ), S t = survivalOverdamped γ τ t :=
  eq_survivalOverdamped_of_isDampedDecayODEOn hτ h
    ((isMasterVolterraSol_iff_isDampedDecayODEOn hτ).mp hS)

theorem eq_survivalCritical_of_isDampedDecayODEOn {γ τ : ℝ} (hτ : 0 < τ)
    (h : 4 * γ * τ ^ 2 = 1) {S : ℝ → ℝ} (hS : IsDampedDecayODEOn γ τ S) :
    ∀ t ∈ Set.Ici (0 : ℝ), S t = survivalCritical τ t :=
  isDampedDecayODEOn_unique_on_Ici hτ hS (survivalCritical_isDampedDecayODEOn hτ h)

theorem eq_survivalUnderdamped_of_isDampedDecayODEOn {γ τ : ℝ} (hτ : 0 < τ)
    (h : 1 < 4 * γ * τ ^ 2) {S : ℝ → ℝ} (hS : IsDampedDecayODEOn γ τ S) :
    ∀ t ∈ Set.Ici (0 : ℝ), S t = survivalUnderdamped γ τ t :=
  isDampedDecayODEOn_unique_on_Ici hτ hS (survivalUnderdamped_isDampedDecayODEOn hτ h)

theorem eq_survivalUnified_of_isDampedDecayODEOn {γ τ : ℝ} (hτ : 0 < τ) {S : ℝ → ℝ}
    (hS : IsDampedDecayODEOn γ τ S) :
    ∀ t ∈ Set.Ici (0 : ℝ), S t = survivalUnified γ τ t :=
  isDampedDecayODEOn_unique_on_Ici hτ hS (survivalUnified_isDampedDecayODEOn γ hτ)

/-- **Line 113 Initial-Condition Erratum (`zeno_par_APPB.tex:113`)**:
If $S$ solves Eq. (10) on $[0, \infty)$ with the printed $S(0) = 0$ and $S'(0) = 0$, then
$S(t) = 0$ identically on $[0, \infty)$, contradicting `survivalOverdamped γ τ 0 = 1`. -/
theorem line113_erratum_contradicts_eq11 {γ τ : ℝ} (hτ : 0 < τ) (h : 4 * γ * τ ^ 2 < 1)
    {S S' : ℝ → ℝ} (hS : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt S (S' t) (Set.Ici 0) t)
    (hS' : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt S' (-(1 / τ) * S' t - γ * S t) (Set.Ici 0) t)
    (hS0 : S 0 = 0) (hS'0 : S' 0 = 0) :
    (∀ t ∈ Set.Ici (0 : ℝ), S t = 0) ∧ S 0 ≠ survivalOverdamped γ τ 0 :=
  ⟨eq_zero_of_dampedDecay_zero_init_Ici hτ hS hS' hS0 hS'0, by
    rw [hS0, survivalOverdamped_zero h]; exact zero_ne_one⟩

/-- Concrete counterexample for the Line 113 erratum at $A = 0.3$, $\tau = 1$,
$\gamma = 91/400$. -/
theorem line113_erratum_counterexample :
    survivalOverdamped (91 / 400) 1 0 = 1 ∧
      ∀ S S' : ℝ → ℝ,
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt S (S' t) (Set.Ici 0) t) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt S' (-(1 / (1 : ℝ)) * S' t - (91 / 400) * S t) (Set.Ici 0) t) →
        S 0 = 0 → S' 0 = 0 →
        (∀ t ∈ Set.Ici (0 : ℝ), S t = 0) ∧ S 0 ≠ survivalOverdamped (91 / 400) 1 0 :=
  ⟨survivalOverdamped_zero (by norm_num), fun _ _ hS hS' hS0 hS'0 ↦
    line113_erratum_contradicts_eq11 one_pos (by norm_num) hS hS' hS0 hS'0⟩

/-! ### 3. Large-$t$ Exponential Asymptotics and Short-Time Taylor Expansion (Eq. (12)) -/

private lemma tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp <|
    (Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_id.const_mul_atTop hc)).congr
      fun t ↦ by simp [neg_mul]

/-- For $0 < \gamma$, $0 < \tau$, and $4\gamma\tau^2 < 1$, $S(t) \to 0$ as $t \to \infty$. -/
theorem survivalOverdamped_tendsto_zero {γ τ : ℝ} (hγ : 0 < γ) (hτ : 0 < τ)
    (h : 4 * γ * τ ^ 2 < 1) : Tendsto (survivalOverdamped γ τ) atTop (𝓝 0) := by
  have hA_pos : 0 < decayParamA γ τ := decayParamA_pos h
  have hA_lt : decayParamA γ τ < 1 := decayParamA_lt_one hγ hτ
  have he1 : Tendsto (fun t : ℝ ↦ Real.exp (-t * (1 + decayParamA γ τ) / (2 * τ)))
      atTop (𝓝 0) :=
    (tendsto_exp_neg_mul_atTop (c := (1 + decayParamA γ τ) / (2 * τ))
      (div_pos (by linarith) (by positivity))).congr fun t ↦ by congr 1; ring
  have he2 : Tendsto (fun t : ℝ ↦ Real.exp (-t * (1 - decayParamA γ τ) / (2 * τ)))
      atTop (𝓝 0) :=
    (tendsto_exp_neg_mul_atTop (c := (1 - decayParamA γ τ) / (2 * τ))
      (div_pos (sub_pos.mpr hA_lt) (by positivity))).congr fun t ↦ by congr 1; ring
  simpa only [survivalOverdamped_def, mul_zero, add_zero] using
    (tendsto_const_nhds.mul he1).add (tendsto_const_nhds.mul he2)

/-- Large-$t$ exponential asymptotic behavior (L121–122):
$S(t) / \exp(-t(1 - A)/(2\tau)) \to (1 + A)/(2A)$ as $t \to \infty$. -/
theorem survivalOverdamped_asymptotic_exp {γ τ : ℝ} (hτ : 0 < τ) (h : 4 * γ * τ ^ 2 < 1) :
    Tendsto (fun t : ℝ ↦ survivalOverdamped γ τ t /
      Real.exp (-t * (1 - decayParamA γ τ) / (2 * τ)))
      atTop (𝓝 ((1 + decayParamA γ τ) / (2 * decayParamA γ τ))) := by
  have hA_pos : 0 < decayParamA γ τ := decayParamA_pos h
  have hrew : (fun t : ℝ ↦ survivalOverdamped γ τ t /
        Real.exp (-t * (1 - decayParamA γ τ) / (2 * τ))) =
      fun t : ℝ ↦ ((decayParamA γ τ - 1) / (2 * decayParamA γ τ)) *
        Real.exp (-(decayParamA γ τ / τ) * t) +
        ((1 + decayParamA γ τ) / (2 * decayParamA γ τ)) := by
    ext t; rw [survivalOverdamped_apply]; simp only [add_div, mul_div_assoc]
    rw [div_self (Real.exp_pos _).ne', mul_one, ← Real.exp_sub]; congr 2; ring_nf
  rw [hrew]
  simpa using (tendsto_const_nhds.mul (tendsto_exp_neg_mul_atTop (div_pos hA_pos hτ))).add
    tendsto_const_nhds

private lemma norm_taylor_two_le_Icc {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {f f' f'' f''' : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f (f' t) (Set.Icc a b) t)
    (hf' : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f' (f'' t) (Set.Icc a b) t)
    (hf'' : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f'' (f''' t) (Set.Icc a b) t)
    (hbd : ∀ t ∈ Set.Icc a b, |f''' t| ≤ M) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |f t - (f 0 + f' 0 * t + (1 / 2) * f'' 0 * t ^ 2)| ≤ M * |t| ^ 3 := by
  let s := Set.Icc a b
  have h0 : (0 : ℝ) ∈ s := ⟨ha, hb⟩
  let g : ℝ → ℝ := fun u ↦ f u - (f 0 + f' 0 * u + (1 / 2) * f'' 0 * u ^ 2)
  let g' : ℝ → ℝ := fun u ↦ f' u - f' 0 - f'' 0 * u
  let g'' : ℝ → ℝ := fun u ↦ f'' u - f'' 0
  have hg_d : ∀ u ∈ s, HasDerivWithinAt g (g' u) s u := fun u hu ↦ by
    have hp := ((hasDerivWithinAt_const u s (f 0)).fun_add
      ((hasDerivAt_id' u).hasDerivWithinAt.const_mul (f' 0))).fun_add
      ((((hasDerivAt_id' u).hasDerivWithinAt).fun_pow 2).const_mul ((1 / 2) * f'' 0))
    exact ((hf u hu).fun_sub hp).congr_deriv (by dsimp only [g']; ring)
  have hg'_d : ∀ u ∈ s, HasDerivWithinAt g' (g'' u) s u := fun u hu ↦ by
    have hl := (hasDerivWithinAt_const u s (f' 0)).fun_add
      ((hasDerivAt_id' u).hasDerivWithinAt.const_mul (f'' 0))
    exact ((hf' u hu).fun_sub hl).congr (fun _ _ ↦ by dsimp only [g']; ring)
      (by dsimp only [g']; ring) |>.congr_deriv (by dsimp only [g'']; ring)
  have hg''_bd : ∀ u ∈ s, |g'' u| ≤ M * |u| := fun u hu ↦ by
    simpa [g'', Real.norm_eq_abs] using
      (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
        hf'' (fun x hx ↦ by simpa [Real.norm_eq_abs] using hbd x hx) h0 hu
  have hmem_abs : ∀ {x y : ℝ}, x ∈ Set.uIcc 0 y → |x| ≤ |y| := fun {x y} hxy ↦ by
    cases le_total 0 y with
    | inl hy =>
      rw [Set.uIcc_of_le hy] at hxy; rw [abs_of_nonneg hxy.1, abs_of_nonneg hy]; exact hxy.2
    | inr hy =>
      rw [Set.uIcc_of_ge hy] at hxy; rw [abs_of_nonpos hxy.2, abs_of_nonpos hy]; linarith [hxy.1]
  have hs_t : Set.uIcc 0 t ⊆ s := Set.uIcc_subset_Icc h0 ht
  have hg'_bd : ∀ u ∈ Set.uIcc 0 t, |g' u| ≤ M * |t| ^ 2 := fun u hu ↦ by
    have hs_u : Set.uIcc 0 u ⊆ s := Set.uIcc_subset_Icc h0 (hs_t hu)
    have hle : ∀ x ∈ Set.uIcc 0 u, ‖g'' x‖ ≤ M * |t| := fun x hx ↦ by
      rw [Real.norm_eq_abs]
      exact (hg''_bd x (hs_u hx)).trans
        (mul_le_mul_of_nonneg_left ((hmem_abs hx).trans (hmem_abs hu)) hM)
    have hbd_u := (convex_uIcc 0 u).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ (hg'_d x (hs_u hx)).mono hs_u) hle Set.left_mem_uIcc Set.right_mem_uIcc
    rw [show g' 0 = 0 by simp [g'], sub_zero, sub_zero,
      Real.norm_eq_abs, Real.norm_eq_abs] at hbd_u
    calc |g' u| ≤ M * |t| * |u| := hbd_u
      _ ≤ M * |t| * |t| := mul_le_mul_of_nonneg_left (hmem_abs hu) (mul_nonneg hM (abs_nonneg t))
      _ = M * |t| ^ 2 := by ring
  have hfin := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu ↦ (hg_d u (hs_t hu)).mono hs_t)
    (fun u hu ↦ by simpa only [Real.norm_eq_abs] using hg'_bd u hu)
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [show g 0 = 0 by simp [g], sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hfin
  calc |f t - (f 0 + f' 0 * t + (1 / 2) * f'' 0 * t ^ 2)| = |g t| := rfl
    _ ≤ M * |t| ^ 2 * |t| := hfin
    _ = M * |t| ^ 3 := by ring

private lemma isBigO_taylor_two_Icc_unit {f f' f'' f''' : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt f' (f'' t) t)
    (hf'' : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt f'' (f''' t) t)
    (hf'''_cont : ContinuousOn f''' (Set.Icc (-1 : ℝ) 1)) :
    (fun t : ℝ ↦ f t - (f 0 + f' 0 * t + (1 / 2) * f'' 0 * t ^ 2)) =O[𝓝 0]
      (fun t : ℝ ↦ |t| ^ 3) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hf'''_cont.abs).bddAbove
  refine IsBigO.of_bound (max M 0) ?_
  filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with t ht
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact norm_taylor_two_le_Icc (by norm_num) (by norm_num) (le_max_right M 0)
    (fun u hu ↦ (hf u hu).hasDerivWithinAt) (fun u hu ↦ (hf' u hu).hasDerivWithinAt)
    (fun u hu ↦ (hf'' u hu).hasDerivWithinAt)
    (fun u hu ↦ (hM ⟨u, hu, rfl⟩).trans (le_max_left M 0)) ht

/-- Short-time quadratic Taylor expansion (Eq. (12)) for any solution $S$ of Eq. (10) on
$[0, \infty)$: $S(t) - (1 - \frac{1}{2}\gamma t^2) = O(|t|^3)$ as $t \to 0^+$. -/
theorem isDampedDecayODEOn_taylor_two {γ τ : ℝ} {S : ℝ → ℝ} (hS : IsDampedDecayODEOn γ τ S) :
    (fun t : ℝ ↦ S t - (1 - (1 / 2) * γ * t ^ 2)) =O[𝓝[Set.Ici 0] 0] (fun t : ℝ ↦ |t| ^ 3) := by
  rw [isDampedDecayODEOn_iff] at hS
  rcases hS with ⟨S', hS1, hS2, hS0, hS'0⟩
  let S'' : ℝ → ℝ := fun t ↦ -(1 / τ) * S' t - γ * S t
  let S''' : ℝ → ℝ := fun t ↦ -(1 / τ) * S'' t - γ * S' t
  have hS3 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt S'' (S''' t) (Set.Icc 0 1) t :=
    fun t ht ↦ (((hS2 t ht.1).mono Set.Icc_subset_Ici_self).const_mul (-(1 / τ))).fun_sub
      (((hS1 t ht.1).mono Set.Icc_subset_Ici_self).const_mul γ)
  have hS_c : ContinuousOn S (Set.Icc 0 1) :=
    fun t ht ↦ ((hS1 t ht.1).mono Set.Icc_subset_Ici_self).continuousWithinAt
  have hS'_c : ContinuousOn S' (Set.Icc 0 1) :=
    fun t ht ↦ ((hS2 t ht.1).mono Set.Icc_subset_Ici_self).continuousWithinAt
  have hS'''_c : ContinuousOn S''' (Set.Icc 0 1) :=
    (continuousOn_const.mul
      ((continuousOn_const.mul hS'_c).sub (continuousOn_const.mul hS_c))).sub
        (continuousOn_const.mul hS'_c)
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hS'''_c.abs).bddAbove
  refine IsBigO.of_bound (max M 0) ?_
  have hmem : Set.Icc (0 : ℝ) 1 ∈ 𝓝[Set.Ici (0 : ℝ)] 0 := Filter.mem_of_superset
    (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)))
    fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  filter_upwards [hmem] with t ht
  rw [show (1 - (1 / 2) * γ * t ^ 2) = S 0 + S' 0 * t + (1 / 2) * S'' 0 * t ^ 2 by
    dsimp only [S'']; rw [hS0, hS'0]; ring, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact norm_taylor_two_le_Icc le_rfl zero_le_one (le_max_right M 0)
    (fun u hu ↦ (hS1 u hu.1).mono Set.Icc_subset_Ici_self)
    (fun u hu ↦ (hS2 u hu.1).mono Set.Icc_subset_Ici_self) hS3
    (fun u hu ↦ (hM ⟨u, hu, rfl⟩).trans (le_max_left M 0)) ht

private lemma isBigO_taylor_two_of_damped_global (γ τ : ℝ) {S S' : ℝ → ℝ}
    (hS0 : S 0 = 1) (hS'0 : S' 0 = 0) (h1 : ∀ t : ℝ, HasDerivAt S (S' t) t)
    (h2 : ∀ t : ℝ, HasDerivAt S' (-(1 / τ) * S' t - γ * S t) t) :
    (fun t : ℝ ↦ S t - (1 - (1 / 2) * γ * t ^ 2)) =O[𝓝 0] (fun t : ℝ ↦ |t| ^ 3) := by
  let S'' : ℝ → ℝ := fun t ↦ -(1 / τ) * S' t - γ * S t
  let S''' : ℝ → ℝ := fun t ↦ -(1 / τ) * S'' t - γ * S' t
  have hS_c : Continuous S := continuous_iff_continuousAt.mpr fun t ↦ (h1 t).continuousAt
  have hS'_c : Continuous S' := continuous_iff_continuousAt.mpr fun t ↦ (h2 t).continuousAt
  have hS'''_c : Continuous S''' := by dsimp only [S''', S'']; fun_prop
  have hbd := isBigO_taylor_two_Icc_unit (fun t _ ↦ h1 t) (fun t _ ↦ h2 t)
    (fun t _ ↦ ((h2 t).const_mul (-(1 / τ))).fun_sub ((h1 t).const_mul γ)) hS'''_c.continuousOn
  refine hbd.congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
  dsimp only [S'']; rw [hS0, hS'0]; ring

/-- Short-time Taylor expansion Eq. (12) on $\mathcal{N}(0)$ for `survivalOverdamped`. -/
theorem survivalOverdamped_taylor_two {γ τ : ℝ} (hτ : 0 < τ) (h : 4 * γ * τ ^ 2 < 1) :
    (fun t : ℝ ↦ survivalOverdamped γ τ t - (1 - (1 / 2) * γ * t ^ 2)) =O[𝓝 0]
      (fun t : ℝ ↦ |t| ^ 3) :=
  isBigO_taylor_two_of_damped_global γ τ (survivalOverdamped_zero h) (by simp)
    (hasDerivAt_survivalOverdamped hτ.ne' h) (hasDerivAt_survivalOverdamped_deriv hτ.ne' h)

/-- Short-time Taylor expansion on $\mathcal{N}(0)$ for `survivalCritical`. -/
theorem survivalCritical_taylor_two {γ τ : ℝ} (hτ : 0 < τ) (h : 4 * γ * τ ^ 2 = 1) :
    (fun t : ℝ ↦ survivalCritical τ t - (1 - (1 / 2) * γ * t ^ 2)) =O[𝓝 0]
      (fun t : ℝ ↦ |t| ^ 3) :=
  isBigO_taylor_two_of_damped_global γ τ (survivalCritical_zero τ) (by simp)
    (hasDerivAt_survivalCritical hτ.ne') (hasDerivAt_survivalCritical_deriv hτ.ne' h)

/-- Short-time Taylor expansion on $\mathcal{N}(0)$ for `survivalUnderdamped`. -/
theorem survivalUnderdamped_taylor_two {γ τ : ℝ} (hτ : 0 < τ) (h : 1 < 4 * γ * τ ^ 2) :
    (fun t : ℝ ↦ survivalUnderdamped γ τ t - (1 - (1 / 2) * γ * t ^ 2)) =O[𝓝 0]
      (fun t : ℝ ↦ |t| ^ 3) :=
  isBigO_taylor_two_of_damped_global γ τ (survivalUnderdamped_zero γ τ) (by simp)
    (hasDerivAt_survivalUnderdamped hτ.ne' h) (hasDerivAt_survivalUnderdamped_deriv hτ.ne' h)

/-! ### 4. Monotonicity, Positivity, and Bounds for Figures 1 and 2 -/

private lemma overdamped_factor_eq (A τ t : ℝ) :
    ((A - 1) / (2 * A)) * Real.exp (-t * (1 + A) / (2 * τ)) +
      ((1 + A) / (2 * A)) * Real.exp (-t * (1 - A) / (2 * τ)) =
      Real.exp (-t / (2 * τ)) *
        (((1 + A) / (2 * A)) * Real.exp (A * (t / (2 * τ))) +
          ((A - 1) / (2 * A)) * Real.exp (-A * (t / (2 * τ)))) := by
  have h1 : Real.exp (-t / (2 * τ)) * Real.exp (-A * (t / (2 * τ))) =
      Real.exp (-t * (1 + A) / (2 * τ)) := by rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-t / (2 * τ)) * Real.exp (A * (t / (2 * τ))) =
      Real.exp (-t * (1 - A) / (2 * τ)) := by rw [← Real.exp_add]; congr 1; ring
  rw [← h1, ← h2]; ring

private lemma overdamped_factor_gt_one {A x : ℝ} (hA : 0 < A) (hx : 0 < x) :
    1 < ((1 + A) / (2 * A)) * Real.exp (A * x) + ((A - 1) / (2 * A)) * Real.exp (-A * x) := by
  let g : ℝ → ℝ := fun u ↦
    ((1 + A) / (2 * A)) * Real.exp (A * u) + ((A - 1) / (2 * A)) * Real.exp (-A * u)
  have hg0 : g 0 = 1 := by dsimp only [g]; simp; field_simp [hA.ne']; ring
  have hg_d : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g
      ((Real.exp (A * u) + Real.exp (-A * u)) / 2 +
        (A / 2) * (Real.exp (A * u) - Real.exp (-A * u))) (Set.Ici 0) u := fun u _ ↦ by
    refine ((((hasDerivAt_exp_lin A u).const_mul ((1 + A) / (2 * A))).fun_add
      ((hasDerivAt_exp_lin (-A) u).const_mul ((A - 1) / (2 * A)))).congr_deriv
      ?_).hasDerivWithinAt
    field_simp [hA.ne']; ring
  have hmono : StrictMonoOn g (Set.Ici 0) := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (fun u hu ↦ (hg_d u hu).continuousWithinAt)
    (fun u hu ↦ (hg_d u (interior_subset hu)).mono interior_subset) (fun u hu ↦ by
      have hu_pos : 0 < u := by simpa [interior_Ici] using hu
      have hdiff : 0 < Real.exp (A * u) - Real.exp (-A * u) :=
        sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))
      have hsum : 0 < Real.exp (A * u) + Real.exp (-A * u) :=
        add_pos (Real.exp_pos _) (Real.exp_pos _)
      nlinarith)
  calc (1 : ℝ) = g 0 := hg0.symm
    _ < g x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx

/-- **Fig. 1 (`FIG1_S-v3.pdf`) lower bound**: for $0 < A < 1$ and $\tau > 0$,
$S(t) > \exp(-t/(2\tau))$ for all $t > 0$. -/
theorem survivalOverdamped_gt_exp_half {γ τ t : ℝ} (hτ : 0 < τ) (h : 4 * γ * τ ^ 2 < 1)
    (ht : 0 < t) : Real.exp (-t / (2 * τ)) < survivalOverdamped γ τ t := by
  rw [survivalOverdamped_apply, overdamped_factor_eq]
  exact lt_mul_of_one_lt_right (Real.exp_pos _)
    (overdamped_factor_gt_one (decayParamA_pos h) (div_pos ht (by positivity : 0 < 2 * τ)))

theorem survivalOverdamped_strictAntiOn {γ τ : ℝ} (hγ : 0 < γ) (hτ : 0 < τ)
    (h : 4 * γ * τ ^ 2 < 1) : StrictAntiOn (survivalOverdamped γ τ) (Set.Ici 0) := by
  set A := decayParamA γ τ
  have hA_pos : 0 < A := decayParamA_pos h
  have h1A2 : 0 < 1 - A ^ 2 := by rw [decayParamA_sq h.le]; nlinarith [sq_pos_of_pos hτ]
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0)
    (fun t _ ↦ (hasDerivAt_survivalOverdamped hτ.ne' h t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hasDerivAt_survivalOverdamped hτ.ne' h t).hasDerivWithinAt) (fun t ht ↦ ?_)
  have ht_pos : 0 < t := by simpa [interior_Ici] using ht
  have hexp : Real.exp (-t * (1 + A) / (2 * τ)) < Real.exp (-t * (1 - A) / (2 * τ)) := by
    rw [Real.exp_lt_exp]; exact div_lt_div_of_pos_right (by nlinarith) (by positivity)
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_lt_zero.mpr h1A2) (by positivity))
    (sub_pos.mpr hexp)

theorem survivalOverdamped_pos {γ τ t : ℝ} (hτ : 0 < τ) (h : 4 * γ * τ ^ 2 < 1) (ht : 0 ≤ t) :
    0 < survivalOverdamped γ τ t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [survivalOverdamped_zero h]; exact one_pos
  · exact (Real.exp_pos _).trans (survivalOverdamped_gt_exp_half hτ h ht_pos)

theorem survivalOverdamped_lt_one {γ τ t : ℝ} (hγ : 0 < γ) (hτ : 0 < τ)
    (h : 4 * γ * τ ^ 2 < 1) (ht : 0 < t) : survivalOverdamped γ τ t < 1 :=
  survivalOverdamped_zero h ▸ survivalOverdamped_strictAntiOn hγ hτ h
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht

theorem survivalOverdamped_le_one {γ τ t : ℝ} (hγ : 0 < γ) (hτ : 0 < τ)
    (h : 4 * γ * τ ^ 2 < 1) (ht : 0 ≤ t) : survivalOverdamped γ τ t ≤ 1 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [survivalOverdamped_zero h]
  · exact (survivalOverdamped_lt_one hγ hτ h ht_pos).le

private lemma exp_deriv_A_pos_aux {u : ℝ} (hu : 0 < u) :
    0 < (u - 1) * Real.exp u + (u + 1) * Real.exp (-u) := by
  let k : ℝ → ℝ := fun r ↦ (r - 1) * Real.exp r + (r + 1) * Real.exp (-r)
  have hk0 : k 0 = 0 := by simp [k]
  have hk_d : ∀ r ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt k (r * (Real.exp r - Real.exp (-r))) (Set.Ici 0) r := fun r _ ↦ by
    have h1 := ((hasDerivAt_id' r).sub_const 1).fun_mul (Real.hasDerivAt_exp r)
    have hexp_neg : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-r)) r :=
      ((Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_id' r).neg).congr_deriv (by ring)
    have h2 := ((hasDerivAt_id' r).add_const 1).fun_mul hexp_neg
    refine ((h1.fun_add h2).congr_deriv (by ring)).hasDerivWithinAt
  have hmono : StrictMonoOn k (Set.Ici 0) := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (fun r hr ↦ (hk_d r hr).continuousWithinAt)
    (fun r hr ↦ (hk_d r (interior_subset hr)).mono interior_subset) (fun r hr ↦ by
      have hr_pos : 0 < r := by simpa [interior_Ici] using hr
      exact mul_pos hr_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))))
  exact hk0 ▸ hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu.le) hu

/-- **Fig. 1 (`FIG1_S-v3.pdf`) curve ordering in $A$**: for fixed $\tau > 0$ and $t > 0$,
$S(t)$ with $\gamma = (1 - A^2)/(4\tau^2)$ is strictly increasing in $A \in (0, \infty)$. -/
theorem survivalOverdamped_strictMono_in_A {τ t : ℝ} (hτ : 0 < τ) (ht : 0 < t) :
    StrictMonoOn (fun A : ℝ ↦ survivalOverdamped ((1 - A ^ 2) / (4 * τ ^ 2)) τ t)
      (Set.Ioi 0) := by
  let x : ℝ := t / (2 * τ)
  have hx : 0 < x := div_pos ht (by positivity)
  let F : ℝ → ℝ := fun A ↦ Real.exp (-x) *
    (((1 + A) / (2 * A)) * Real.exp (A * x) + ((A - 1) / (2 * A)) * Real.exp (-A * x))
  have hFeq :
      Set.EqOn (fun A ↦ survivalOverdamped ((1 - A ^ 2) / (4 * τ ^ 2)) τ t) F (Set.Ioi 0) := by
    intro A hA; dsimp only
    rw [survivalOverdamped_apply, decayParamA_of_gamma (Set.mem_Ioi.mp hA).le hτ.ne',
      overdamped_factor_eq, show -t / (2 * τ) = -x by dsimp only [x]; ring]
  refine StrictMonoOn.congr (fun A₁ hA₁ A₂ hA₂ hlt ↦ ?_) (fun A hA ↦ (hFeq hA).symm)
  let F' : ℝ → ℝ := fun A ↦ Real.exp (-x) / (2 * A ^ 2) *
    (A ^ 2 * x * (Real.exp (A * x) - Real.exp (-A * x)) +
      ((A * x - 1) * Real.exp (A * x) + (A * x + 1) * Real.exp (-A * x)))
  have hF_d : ∀ A ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt F (F' A) (Set.Ioi 0) A := fun A hA ↦ by
    have hA_pos : 0 < A := Set.mem_Ioi.mp hA
    have hc1 := ((hasDerivAt_const A (1 : ℝ)).fun_add (hasDerivAt_id' A)).fun_div
      ((hasDerivAt_id' A).const_mul 2) (by positivity)
    have hc2 := ((hasDerivAt_id' A).sub_const 1).fun_div
      ((hasDerivAt_id' A).const_mul 2) (by positivity)
    have he1 : HasDerivAt (fun a : ℝ ↦ Real.exp (a * x)) (x * Real.exp (A * x)) A := by
      convert hasDerivAt_exp_lin x A using 2 <;> ring
    have he2 : HasDerivAt (fun a : ℝ ↦ Real.exp (-a * x)) (-x * Real.exp (-A * x)) A := by
      convert hasDerivAt_exp_lin (-x) A using 2 <;> ring
    refine ((((hc1.fun_mul he1).fun_add (hc2.fun_mul he2)).const_mul (Real.exp (-x))).congr_deriv
      ?_).hasDerivWithinAt
    dsimp only [F']; field_simp [hA_pos.ne']; ring
  have hmono : StrictMonoOn F (Set.Ioi 0) := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0)
    (fun A hA ↦ (hF_d A hA).continuousWithinAt)
    (fun A hA ↦ (hF_d A (interior_subset hA)).mono interior_subset) (fun A hA ↦ by
      have hA_pos : 0 < A := by simpa [interior_Ioi] using hA
      have h2 : 0 < A ^ 2 * x * (Real.exp (A * x) - Real.exp (-A * x)) := mul_pos
        (mul_pos (sq_pos_of_pos hA_pos) hx) (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith)))
      have h3 := exp_deriv_A_pos_aux (mul_pos hA_pos hx)
      dsimp only [F']; exact mul_pos (div_pos (Real.exp_pos _) (by positivity))
        (add_pos h2 (by simpa only [← neg_mul] using h3)))
  exact hmono hA₁ hA₂ hlt

private lemma gt_parabola_of_neg_deriv {γ τ : ℝ} (hγ : 0 < γ) (hτ : 0 < τ) {S S' : ℝ → ℝ}
    (hS0 : S 0 = 1) (hS'0 : S' 0 = 0)
    (hS1 : ∀ u : ℝ, HasDerivAt S (S' u) u)
    (hS2 : ∀ u : ℝ, HasDerivAt S' (-(1 / τ) * S' u - γ * S u) u)
    (hneg : ∀ u : ℝ, 0 < u → S' u < 0) {t : ℝ} (ht : 0 < t) :
    1 - (1 / 2) * γ * t ^ 2 < S t := by
  have hS_lt : ∀ u : ℝ, 0 < u → S u < 1 := fun u hu ↦
    hS0 ▸ strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0)
      (fun r _ ↦ (hS1 r).continuousAt.continuousWithinAt) (fun r _ ↦ (hS1 r).hasDerivWithinAt)
      (fun r hr ↦ hneg r (by simpa [interior_Ici] using hr))
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu.le) hu
  let g : ℝ → ℝ := fun u ↦ S u - (1 - (1 / 2) * γ * u ^ 2)
  let g' : ℝ → ℝ := fun u ↦ S' u + γ * u
  let g'' : ℝ → ℝ := fun u ↦ -(1 / τ) * S' u + γ * (1 - S u)
  have hg_d : ∀ u : ℝ, HasDerivAt g (g' u) u := fun u ↦ by
    have hp := (hasDerivAt_const u (1 : ℝ)).fun_sub
      (((hasDerivAt_id' u).fun_pow 2).const_mul ((1 / 2) * γ))
    exact ((hS1 u).fun_sub hp).congr_deriv (by dsimp only [g']; ring)
  have hg'_d : ∀ u : ℝ, HasDerivAt g' (g'' u) u := fun u ↦
    ((hS2 u).fun_add ((hasDerivAt_id' u).const_mul γ)).congr_deriv (by dsimp only [g'']; ring)
  have hg'_mono : StrictMonoOn g' (Set.Ici 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (fun u _ ↦ (hg'_d u).continuousAt.continuousWithinAt) (fun u _ ↦ (hg'_d u).hasDerivWithinAt)
    (fun u hu ↦ by
      have hu_pos : 0 < u := by simpa [interior_Ici] using hu
      have h1 : 0 < -(1 / τ) * S' u :=
        mul_pos_of_neg_of_neg (neg_lt_zero.mpr (div_pos one_pos hτ)) (hneg u hu_pos)
      have h2 : 0 < γ * (1 - S u) := mul_pos hγ (sub_pos.mpr (hS_lt u hu_pos))
      dsimp only [g'']; exact add_pos h1 h2)
  have hg_mono : StrictMonoOn g (Set.Ici 0) := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (fun u _ ↦ (hg_d u).continuousAt.continuousWithinAt) (fun u _ ↦ (hg_d u).hasDerivWithinAt)
    (fun u hu ↦ by
      have hu_pos : 0 < u := by simpa [interior_Ici] using hu
      exact (show g' 0 = 0 by simp [g', hS'0]) ▸
        hg'_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu_pos.le) hu_pos)
  exact sub_pos.mp ((show g 0 = 0 by simp [g, hS0]) ▸
    hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht)

/-- **Fig. 2 (`FIG1_S-v3-add3.pdf`) global parabolic lower bound**:
for any $0 < \tau$, $0 < \gamma$, $4\gamma\tau^2 < 1$, and all $t > 0$,
$1 - \frac{1}{2}\gamma t^2 < S(t)$. -/
theorem survivalOverdamped_gt_parabola {γ τ t : ℝ} (hγ : 0 < γ) (hτ : 0 < τ)
    (h : 4 * γ * τ ^ 2 < 1) (ht : 0 < t) :
    1 - (1 / 2) * γ * t ^ 2 < survivalOverdamped γ τ t := by
  set A := decayParamA γ τ
  have h1A2 : 1 - A ^ 2 = 4 * γ * τ ^ 2 := by rw [decayParamA_sq h.le]; ring
  refine gt_parabola_of_neg_deriv hγ hτ (survivalOverdamped_zero h) (by simp)
    (hasDerivAt_survivalOverdamped hτ.ne' h) (hasDerivAt_survivalOverdamped_deriv hτ.ne' h)
    (fun u hu ↦ ?_) ht
  have hexp : Real.exp (-u * (1 + A) / (2 * τ)) < Real.exp (-u * (1 - A) / (2 * τ)) := by
    rw [Real.exp_lt_exp]
    exact div_lt_div_of_pos_right (by nlinarith [decayParamA_pos h]) (by positivity)
  have hA_pos : 0 < A := decayParamA_pos h
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos
    (by rw [h1A2]; nlinarith [sq_pos_of_pos hτ]) (by positivity)) (sub_pos.mpr hexp)

/-- Equivalence between the Fig. 2 legend parabola $1 - \frac{1 - A^2}{8}(t/\tau)^2$ and
$1 - \frac{1}{2}\gamma t^2$ when $\gamma = (1 - A^2)/(4\tau^2)$. -/
theorem fig2_parabola_eq {A τ t : ℝ} (hτ : τ ≠ 0) :
    1 - (1 - A ^ 2) / 8 * (t / τ) ^ 2 = 1 - (1 / 2) * ((1 - A ^ 2) / (4 * τ ^ 2)) * t ^ 2 := by
  field_simp; ring

/-- Properties of critically damped survival probability ($4\gamma\tau^2 = 1$). -/
theorem survivalCritical_bounds {γ τ t : ℝ} (hτ : 0 < τ) (h : 4 * γ * τ ^ 2 = 1) (ht : 0 < t) :
    Real.exp (-t / (2 * τ)) < survivalCritical τ t ∧
      1 - (1 / 2) * γ * t ^ 2 < survivalCritical τ t ∧ survivalCritical τ t < 1 := by
  have hγ : 0 < γ := by nlinarith [sq_pos_of_pos hτ]
  have hexp : Real.exp (-t / (2 * τ)) < survivalCritical τ t := by
    rw [survivalCritical_apply]; exact lt_mul_of_one_lt_left (Real.exp_pos _)
      (by linarith [div_pos ht (by positivity : 0 < 2 * τ)])
  have hanti : StrictAntiOn (survivalCritical τ) (Set.Ici 0) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0)
      (fun u _ ↦ (hasDerivAt_survivalCritical hτ.ne' u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hasDerivAt_survivalCritical hτ.ne' u).hasDerivWithinAt) (fun u hu ↦
        mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos (by simpa [interior_Ici] using hu)
          (by positivity))) (Real.exp_pos _))
  have hpara := gt_parabola_of_neg_deriv hγ hτ (survivalCritical_zero τ) (by simp)
    (hasDerivAt_survivalCritical hτ.ne') (hasDerivAt_survivalCritical_deriv hτ.ne' h)
    (fun u hu ↦ mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hu (by positivity)))
      (Real.exp_pos _)) ht
  exact ⟨hexp, hpara, survivalCritical_zero τ ▸ hanti (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr ht.le) ht⟩

/-! ### 5. Superposition Representation, Short-Time Regimes, and Section 4 Errata -/

/-- Superposition representation (Eq. (13)):
$S(t) = \omega_a \exp(-t/\tau_a) - \omega_b \exp(-t/\tau_b)$. -/
noncomputable def survivalSuperposition (ωa ωb τa τb t : ℝ) : ℝ :=
  ωa * Real.exp (-t / τa) - ωb * Real.exp (-t / τb)
theorem survivalSuperposition_def (ωa ωb τa τb : ℝ) :
    survivalSuperposition ωa ωb τa τb = fun t : ℝ ↦
      ωa * Real.exp (-t / τa) - ωb * Real.exp (-t / τb) := (rfl)
@[simp, grind =]
theorem survivalSuperposition_apply (ωa ωb τa τb t : ℝ) :
    survivalSuperposition ωa ωb τa τb t =
      ωa * Real.exp (-t / τa) - ωb * Real.exp (-t / τb) := (rfl)
theorem survivalSuperposition_zero_iff (ωa ωb τa τb : ℝ) :
    survivalSuperposition ωa ωb τa τb 0 = 1 ↔ ωa - ωb = 1 := by
  simp [survivalSuperposition_apply]

/-- Exact correspondence between Eq. (13) and Eq. (11) with corrected
$\tau_b = 2\tau / (1 + A)$. -/
theorem survivalSuperposition_eq_survivalOverdamped {γ τ : ℝ} (hγ : γ ≠ 0) (hτ : 0 < τ)
    (h : 4 * γ * τ ^ 2 < 1) (t : ℝ) :
    survivalSuperposition
      ((1 + decayParamA γ τ) / (2 * decayParamA γ τ))
      ((1 - decayParamA γ τ) / (2 * decayParamA γ τ))
      (2 * τ / (1 - decayParamA γ τ))
      (2 * τ / (1 + decayParamA γ τ)) t = survivalOverdamped γ τ t := by
  set A := decayParamA γ τ
  have hA1 : A ≠ 1 := fun heq ↦ by
    have hsq : A ^ 2 = 1 := by rw [heq, one_pow]
    rw [decayParamA_sq h.le] at hsq
    rcases mul_eq_zero.mp (by linarith : 4 * γ * τ ^ 2 = 0) with h4 | hτ2
    · exact hγ (by linarith)
    · exact hτ.ne' (sq_eq_zero_iff.mp hτ2)
  have h1A_pos : 0 < 1 + A := add_pos one_pos (decayParamA_pos h)
  rw [survivalSuperposition_apply, survivalOverdamped_apply,
    show -t / (2 * τ / (1 - A)) = -t * (1 - A) / (2 * τ) by field_simp [sub_ne_zero.mpr hA1.symm],
    show -t / (2 * τ / (1 + A)) = -t * (1 + A) / (2 * τ) by field_simp [h1A_pos.ne']]
  ring

/-- **Erratum L167 (`zeno_par_APPB.tex:167`)**: using printed $\tau_b = 2\tau(1 + A)$ instead of
$2\tau/(1+A)$ yields a strictly smaller value than Eq. (11) when $0 < A < 1$, $\tau > 0$,
and $t > 0$. -/
theorem erratum_L167_tau_b_discrepancy {γ τ t : ℝ} (hγ : 0 < γ) (hτ : 0 < τ)
    (h : 4 * γ * τ ^ 2 < 1) (ht : 0 < t) :
    survivalSuperposition
      ((1 + decayParamA γ τ) / (2 * decayParamA γ τ))
      ((1 - decayParamA γ τ) / (2 * decayParamA γ τ))
      (2 * τ / (1 - decayParamA γ τ))
      (2 * τ * (1 + decayParamA γ τ)) t < survivalOverdamped γ τ t := by
  set A := decayParamA γ τ
  have hA_pos : 0 < A := decayParamA_pos h
  have hA_lt : A < 1 := decayParamA_lt_one hγ hτ
  rw [← survivalSuperposition_eq_survivalOverdamped hγ.ne' hτ h t,
    survivalSuperposition_apply, survivalSuperposition_apply]
  have hωb : 0 < (1 - A) / (2 * A) := div_pos (sub_pos.mpr hA_lt) (by positivity)
  have hτ_lt : 2 * τ / (1 + A) < 2 * τ * (1 + A) := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith [mul_pos hτ hA_pos]
  have hexp : Real.exp (-t / (2 * τ / (1 + A))) < Real.exp (-t / (2 * τ * (1 + A))) := by
    rw [Real.exp_lt_exp, neg_div, neg_div]
    exact neg_lt_neg (div_lt_div_of_pos_left ht (div_pos (by positivity) (by linarith)) hτ_lt)
  linarith [mul_lt_mul_of_pos_left hexp hωb]

/-- Concrete L167 counterexample at $\tau = 1$, $A = 1/2$ ($\gamma = 3/16$), $t = 1$. -/
theorem erratum_L167_counterexample :
    survivalSuperposition (3 / 2) (1 / 2) 4 3 1 < survivalOverdamped (3 / 16) 1 1 ∧
      survivalSuperposition (3 / 2) (1 / 2) 4 3 1 ≠ survivalOverdamped (3 / 16) 1 1 := by
  have hA : decayParamA (3 / 16) 1 = 1 / 2 := by
    rw [decayParamA_apply, show (1 - 4 * (3 / 16 : ℝ) * 1 ^ 2) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hlt := erratum_L167_tau_b_discrepancy (γ := 3 / 16) (τ := 1) (t := 1)
    (by norm_num) one_pos (by norm_num) one_pos
  rw [hA] at hlt
  have hnorm : ((1 + (1 / 2 : ℝ)) / (2 * (1 / 2))) = 3 / 2 ∧
      ((1 - (1 / 2 : ℝ)) / (2 * (1 / 2))) = 1 / 2 ∧
      (2 * (1 : ℝ) / (1 - (1 / 2))) = 4 ∧ (2 * (1 : ℝ) * (1 + (1 / 2))) = 3 := by norm_num
  rw [hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2] at hlt
  exact ⟨hlt, hlt.ne⟩

/-- Short-time quadratic Taylor expansion of `survivalSuperposition` (Eq. (14)). -/
theorem survivalSuperposition_taylor_two (ωa ωb : ℝ) {τa τb : ℝ} (hτa : τa ≠ 0) (hτb : τb ≠ 0) :
    (fun t : ℝ ↦ survivalSuperposition ωa ωb τa τb t -
      ((ωa - ωb) + (ωb / τb - ωa / τa) * t +
        (ωa / (2 * τa ^ 2) - ωb / (2 * τb ^ 2)) * t ^ 2)) =O[𝓝 0]
      (fun t : ℝ ↦ |t| ^ 3) := by
  let f : ℝ → ℝ := survivalSuperposition ωa ωb τa τb
  let f' : ℝ → ℝ := fun t ↦ -(ωa / τa) * Real.exp (-t / τa) + (ωb / τb) * Real.exp (-t / τb)
  let f'' : ℝ → ℝ := fun t ↦
    (ωa / τa ^ 2) * Real.exp (-t / τa) - (ωb / τb ^ 2) * Real.exp (-t / τb)
  let f''' : ℝ → ℝ := fun t ↦
    -(ωa / τa ^ 3) * Real.exp (-t / τa) + (ωb / τb ^ 3) * Real.exp (-t / τb)
  have hf : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦ by
    have ha : HasDerivAt (fun u ↦ Real.exp (-u / τa)) (-(1 / τa) * Real.exp (-t / τa)) t := by
      convert hasDerivAt_exp_lin (-(1 / τa)) t using 2 <;> ring
    have hb : HasDerivAt (fun u ↦ Real.exp (-u / τb)) (-(1 / τb) * Real.exp (-t / τb)) t := by
      convert hasDerivAt_exp_lin (-(1 / τb)) t using 2 <;> ring
    refine (((ha.const_mul ωa).fun_sub (hb.const_mul ωb)).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ (survivalSuperposition_apply ωa ωb τa τb u).symm)
    dsimp only [f']; ring
  have hf' : ∀ t : ℝ, HasDerivAt f' (f'' t) t := fun t ↦ by
    have ha : HasDerivAt (fun u ↦ Real.exp (-u / τa)) (-(1 / τa) * Real.exp (-t / τa)) t := by
      convert hasDerivAt_exp_lin (-(1 / τa)) t using 2 <;> ring
    have hb : HasDerivAt (fun u ↦ Real.exp (-u / τb)) (-(1 / τb) * Real.exp (-t / τb)) t := by
      convert hasDerivAt_exp_lin (-(1 / τb)) t using 2 <;> ring
    refine ((ha.const_mul (-(ωa / τa))).fun_add (hb.const_mul (ωb / τb))).congr_deriv ?_
    dsimp only [f'']; field_simp; ring
  have hf'' : ∀ t : ℝ, HasDerivAt f'' (f''' t) t := fun t ↦ by
    have ha : HasDerivAt (fun u ↦ Real.exp (-u / τa)) (-(1 / τa) * Real.exp (-t / τa)) t := by
      convert hasDerivAt_exp_lin (-(1 / τa)) t using 2 <;> ring
    have hb : HasDerivAt (fun u ↦ Real.exp (-u / τb)) (-(1 / τb) * Real.exp (-t / τb)) t := by
      convert hasDerivAt_exp_lin (-(1 / τb)) t using 2 <;> ring
    refine ((ha.const_mul (ωa / τa ^ 2)).fun_sub (hb.const_mul (ωb / τb ^ 2))).congr_deriv ?_
    dsimp only [f''']; field_simp; ring
  have hbd := isBigO_taylor_two_Icc_unit (fun t _ ↦ hf t) (fun t _ ↦ hf' t)
    (fun t _ ↦ hf'' t) (by dsimp only [f''']; fun_prop : Continuous f''').continuousOn
  refine hbd.congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
  have hf0 : f 0 = ωa - ωb := by simp [f]
  have hf'0 : f' 0 = ωb / τb - ωa / τa := by simp [f']; ring
  have hf''0 : (1 / 2) * f'' 0 = ωa / (2 * τa ^ 2) - ωb / (2 * τb ^ 2) := by
    simp only [f'', neg_zero, zero_div, Real.exp_zero, mul_one]; ring
  rw [hf0, hf'0, hf''0]

/-- Quadratic initial decay regime in L173: when $\omega_a - \omega_b = 1$,
$\omega_a/\tau_a = \omega_b/\tau_b$, and $0 < \tau_b < \tau_a$, the linear term vanishes and
$S(t) = 1 - \frac{1}{2\tau_a\tau_b} t^2 + O(|t|^3)$ with $0 < \omega_b < \omega_a$. -/
theorem survivalSuperposition_quadratic_regime {ωa ωb τa τb : ℝ}
    (hnorm : ωa - ωb = 1) (hmatch : ωa / τa = ωb / τb) (hτb : 0 < τb) (hlt : τb < τa) :
    0 < ωb ∧ ωb < ωa ∧ ωb / τb - ωa / τa = 0 ∧
      ωa / (2 * τa ^ 2) - ωb / (2 * τb ^ 2) = -(1 / (2 * τa * τb)) ∧
      (fun t : ℝ ↦ survivalSuperposition ωa ωb τa τb t -
        (1 - (1 / (2 * τa * τb)) * t ^ 2)) =O[𝓝 0] (fun t : ℝ ↦ |t| ^ 3) := by
  have hτa : 0 < τa := hτb.trans hlt
  have hlin : ωb / τb - ωa / τa = 0 := sub_eq_zero.mpr hmatch.symm
  have hmul : ωa * τb = ωb * τa := by
    have := congrArg (· * (τa * τb)) hmatch; field_simp [hτa.ne', hτb.ne'] at this; linarith
  have h1 : ωb * (τa - τb) = τb := by
    calc ωb * (τa - τb) = ωb * τa - ωb * τb := by ring
      _ = ωa * τb - ωb * τb := by rw [hmul]
      _ = (ωa - ωb) * τb := by ring
      _ = τb := by rw [hnorm, one_mul]
  have hωb : ωb = τb / (τa - τb) := (eq_div_iff (sub_pos.mpr hlt).ne').mpr h1
  have hωa : ωa = τa / (τa - τb) := by
    rw [show ωa = ωb + 1 by linarith, hωb]; field_simp [(sub_pos.mpr hlt).ne']; ring
  have hquad : ωa / (2 * τa ^ 2) - ωb / (2 * τb ^ 2) = -(1 / (2 * τa * τb)) := by
    rw [hωa, hωb]; field_simp [hτa.ne', hτb.ne', (sub_pos.mpr hlt).ne']; ring
  have htaylor := survivalSuperposition_taylor_two ωa ωb hτa.ne' hτb.ne'
  rw [hnorm, hlin, hquad] at htaylor
  refine ⟨hωb ▸ div_pos hτb (sub_pos.mpr hlt), by linarith, hlin, hquad, ?_⟩
  simpa [sub_eq_add_neg, zero_mul, add_zero, neg_mul] using htaylor

/-- Exact algebraic identity under $\omega_a - \omega_b = 1$ and
$\omega_a / \tau_a^2 = \omega_b / \tau_b^2$:
$\omega_b/\tau_b - \omega_a/\tau_a = -1/(\tau_a + \tau_b)$. -/
theorem superposition_linear_rate_identity {ωa ωb τa τb : ℝ}
    (hnorm : ωa - ωb = 1) (hquad : ωa / τa ^ 2 = ωb / τb ^ 2)
    (hτa : τa ≠ 0) (hτb : τb ≠ 0) (hne : τa ≠ τb) (hsum : τa + τb ≠ 0) :
    ωb / τb - ωa / τa = -(1 / (τa + τb)) := by
  have hdiff : τa ^ 2 - τb ^ 2 ≠ 0 := fun hsq ↦ by
    rcases mul_eq_zero.mp (by linarith : (τa - τb) * (τa + τb) = 0) with h1 | h2
    · exact hne (sub_eq_zero.mp h1)
    · exact hsum h2
  have h1 : ωa * τb ^ 2 = ωb * τa ^ 2 := by
    have := congrArg (· * (τa ^ 2 * τb ^ 2)) hquad; field_simp at this; linarith
  have hωa_mul : ωa * (τa ^ 2 - τb ^ 2) = τa ^ 2 := by
    calc ωa * (τa ^ 2 - τb ^ 2) = ωa * τa ^ 2 - ωa * τb ^ 2 := by ring
      _ = ωa * τa ^ 2 - ωb * τa ^ 2 := by rw [h1]
      _ = (ωa - ωb) * τa ^ 2 := by ring
      _ = τa ^ 2 := by rw [hnorm, one_mul]
  have hωb_mul : ωb * (τa ^ 2 - τb ^ 2) = τb ^ 2 := by
    calc ωb * (τa ^ 2 - τb ^ 2) = ωb * τa ^ 2 - ωb * τb ^ 2 := by ring
      _ = ωa * τb ^ 2 - ωb * τb ^ 2 := by rw [← h1]
      _ = (ωa - ωb) * τb ^ 2 := by ring
      _ = τb ^ 2 := by rw [hnorm, one_mul]
  rw [(eq_div_iff hdiff).mpr hωa_mul, (eq_div_iff hdiff).mpr hωb_mul]; field_simp; ring

/-- **Erratum L173 (`zeno_par_APPB.tex:173`)**:
Under $\omega_a - \omega_b = 1$ and $\omega_a / \tau_a^2 = \omega_b / \tau_b^2$ with positive
$\tau_a < \tau_b$:
1. The true expansion is $S(t) = 1 - \frac{t}{\tau_a + \tau_b} + O(|t|^3)$, whereas the printed
   $1 - (\omega_b/\tau_b - \omega_a/\tau_a) t = 1 + \frac{t}{\tau_a + \tau_b} > 1$ for $t > 0$.
2. Both weights are forced strictly negative ($\omega_b < \omega_a < 0$). -/
theorem erratum_L173_sign_and_weights {ωa ωb τa τb : ℝ}
    (hnorm : ωa - ωb = 1) (hquad : ωa / τa ^ 2 = ωb / τb ^ 2)
    (hτa : 0 < τa) (hτb : 0 < τb) (hlt : τa < τb) :
    ωb < ωa ∧ ωa < 0 ∧
      (∀ t : ℝ, 0 < t → 1 < 1 - (ωb / τb - ωa / τa) * t) ∧
      (fun t : ℝ ↦ survivalSuperposition ωa ωb τa τb t - (1 - t / (τa + τb))) =O[𝓝 0]
        (fun t : ℝ ↦ |t| ^ 3) := by
  have hrate := superposition_linear_rate_identity hnorm hquad hτa.ne' hτb.ne' hlt.ne
    (add_pos hτa hτb).ne'
  have hωa_neg : ωa < 0 := by
    have h1 : ωa * τb ^ 2 = ωb * τa ^ 2 := by
      have := congrArg (· * (τa ^ 2 * τb ^ 2)) hquad
      field_simp [hτa.ne', hτb.ne'] at this; linarith
    have h2 : ωa * (τa ^ 2 - τb ^ 2) = τa ^ 2 := by
      calc ωa * (τa ^ 2 - τb ^ 2) = ωa * τa ^ 2 - ωa * τb ^ 2 := by ring
        _ = ωa * τa ^ 2 - ωb * τa ^ 2 := by rw [h1]
        _ = (ωa - ωb) * τa ^ 2 := by ring
        _ = τa ^ 2 := by rw [hnorm, one_mul]
    nlinarith [sq_pos_of_pos hτa, show τa ^ 2 - τb ^ 2 < 0 by nlinarith]
  have hquad0 : ωa / (2 * τa ^ 2) - ωb / (2 * τb ^ 2) = 0 := by
    rw [show ωa / (2 * τa ^ 2) = (1 / 2) * (ωa / τa ^ 2) by ring,
      show ωb / (2 * τb ^ 2) = (1 / 2) * (ωb / τb ^ 2) by ring, hquad, sub_self]
  have htaylor := survivalSuperposition_taylor_two ωa ωb hτa.ne' hτb.ne'
  rw [hnorm, hrate, hquad0] at htaylor
  refine ⟨by linarith, hωa_neg, fun t ht ↦ ?_, ?_⟩
  · rw [hrate, neg_mul, sub_neg_eq_add]
    exact lt_add_of_pos_right 1 (mul_pos (div_pos one_pos (add_pos hτa hτb)) ht)
  · simpa [sub_eq_add_neg, zero_mul, add_zero, div_eq_mul_inv, mul_comm] using htaylor

/-- Concrete L173 counterexample at $\tau_a = 1 < 2 = \tau_b$ with $\omega_a = -1/3$,
$\omega_b = -4/3$. -/
theorem erratum_L173_counterexample :
    ((-1 / 3 : ℝ) - (-4 / 3) = 1 ∧ (-1 / 3 : ℝ) / 1 ^ 2 = (-4 / 3) / 2 ^ 2 ∧
      (-1 / 3 : ℝ) < 0 ∧ (-4 / 3 : ℝ) < 0 ∧
      (1 : ℝ) < 1 - ((-4 / 3) / 2 - (-1 / 3) / 1) * 1) ∧
    ¬ ∃ ωa ωb : ℝ, 0 < ωa ∧ 0 < ωb ∧ ωa - ωb = 1 ∧ ωa / (1 : ℝ) ^ 2 = ωb / (2 : ℝ) ^ 2 := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨ωa, ωb, hpos, _, hnorm, hquad⟩
  linarith [(erratum_L173_sign_and_weights hnorm hquad one_pos (by norm_num) (by norm_num)).2.1]

/-! ### 6. Underdamped Oscillatory Regime (L175–176) and Joint Non-Vacuity Witnesses -/

/-- Amplitude envelope bound (L175–176):
$|S(t)| \le e^{-t/(2\tau)} \sqrt{1 + (2\tau\omega)^{-2}}$ (decay rate $1/(2\tau)$). -/
theorem survivalUnderdamped_envelope {γ τ : ℝ} (t : ℝ) :
    |survivalUnderdamped γ τ t| ≤
      Real.exp (-t / (2 * τ)) * Real.sqrt (1 + (1 / (2 * τ * underdampedFreq γ τ)) ^ 2) := by
  set ω := underdampedFreq γ τ
  rw [survivalUnderdamped_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left (Real.abs_le_sqrt ?_) (Real.exp_pos _).le
  have htrig := Real.cos_sq_add_sin_sq (ω * t)
  nlinarith [sq_nonneg ((1 / (2 * τ * ω)) * Real.cos (ω * t) - Real.sin (ω * t))]

theorem survivalUnderdamped_tendsto_zero {γ τ : ℝ} (hτ : 0 < τ) :
    Tendsto (survivalUnderdamped γ τ) atTop (𝓝 0) := by
  set C := Real.sqrt (1 + (1 / (2 * τ * underdampedFreq γ τ)) ^ 2)
  have hexp : Tendsto (fun t : ℝ ↦ C * Real.exp (-t / (2 * τ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-t / (2 * τ))) atTop (𝓝 0) :=
      (tendsto_exp_neg_mul_atTop (div_pos one_pos (by positivity : 0 < 2 * τ))).congr
        fun t ↦ by congr 1; ring
    simpa using (tendsto_const_nhds.mul h0 :
      Tendsto (fun t : ℝ ↦ C * Real.exp (-t / (2 * τ))) atTop (𝓝 (C * 0)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hexp.neg) hexp ?_ ?_
  · filter_upwards with t
    have := (abs_le.mp (survivalUnderdamped_envelope (γ := γ) (τ := τ) t)).1
    linarith [mul_comm (Real.exp (-t / (2 * τ))) C]
  · filter_upwards with t
    have := (abs_le.mp (survivalUnderdamped_envelope (γ := γ) (τ := τ) t)).2
    linarith [mul_comm (Real.exp (-t / (2 * τ))) C]

/-- At half-period instants $t_n = n \pi / \omega$, $S(t_n) = (-1)^n e^{-t_n/(2\tau)}$. -/
theorem survivalUnderdamped_halfPeriod_sign {γ τ : ℝ} (hτ : 0 < τ) (h : 1 < 4 * γ * τ ^ 2)
    (n : ℕ) :
    survivalUnderdamped γ τ (n * Real.pi / underdampedFreq γ τ) =
      (-1 : ℝ) ^ n * Real.exp (-(n * Real.pi / underdampedFreq γ τ) / (2 * τ)) := by
  have hω : underdampedFreq γ τ ≠ 0 := (underdampedFreq_pos hτ.ne' h).ne'
  rw [survivalUnderdamped_apply, mul_div_cancel₀ _ hω, Real.cos_nat_mul_pi,
    Real.sin_nat_mul_pi, mul_zero, add_zero, mul_comm]

/-- Explicit positive oscillatory zeros
$t_k = (\arctan(-2\tau\omega) + (k + 1)\pi)/\omega > 0$. -/
theorem survivalUnderdamped_zero_at {γ τ : ℝ} (hτ : 0 < τ) (h : 1 < 4 * γ * τ ^ 2) (k : ℕ) :
    let t := (Real.arctan (-2 * τ * underdampedFreq γ τ) + (k + 1 : ℕ) * Real.pi) /
      underdampedFreq γ τ
    0 < t ∧ survivalUnderdamped γ τ t = 0 := by
  set ω := underdampedFreq γ τ
  have hω_pos : 0 < ω := underdampedFreq_pos hτ.ne' h
  set θ := Real.arctan (-2 * τ * ω)
  have ht_pos : 0 < (θ + (k + 1 : ℕ) * Real.pi) / ω := by
    refine div_pos ?_ hω_pos
    have hk : Real.pi ≤ (k + 1 : ℕ) * Real.pi := by
      simpa using mul_le_mul_of_nonneg_right (by norm_cast; omega : (1 : ℝ) ≤ (k + 1 : ℕ))
        Real.pi_pos.le
    linarith [Real.neg_pi_div_two_lt_arctan (-2 * τ * ω), Real.pi_pos]
  refine ⟨ht_pos, ?_⟩
  rw [survivalUnderdamped_apply, mul_div_cancel₀ _ hω_pos.ne']
  have hcos : Real.cos (θ + (k + 1 : ℕ) * Real.pi) = (-1 : ℝ) ^ (k + 1) * Real.cos θ := by
    rw [Real.cos_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, mul_zero, sub_zero, mul_comm]
  have hsin : Real.sin (θ + (k + 1 : ℕ) * Real.pi) = (-1 : ℝ) ^ (k + 1) * Real.sin θ := by
    rw [Real.sin_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, mul_zero, add_zero, mul_comm]
  rw [hcos, hsin, Real.cos_arctan, Real.sin_arctan]
  have hsq : 0 < Real.sqrt (1 + (-2 * τ * ω) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h0 : (-1 : ℝ) ^ (k + 1) * (1 / Real.sqrt (1 + (-2 * τ * ω) ^ 2)) + 1 / (2 * τ * ω) *
      ((-1 : ℝ) ^ (k + 1) * (-2 * τ * ω / Real.sqrt (1 + (-2 * τ * ω) ^ 2))) = 0 := by
    field_simp [hτ.ne', hω_pos.ne', hsq.ne']; ring
  rw [h0, mul_zero]

/-- Bridge to `PaperLib.Analysis.ODE.DampedOscillation`: any solution of `IsDampedDecayODEOn`
in the underdamped regime vanishes in every interval $(a, b) \subseteq [0, \infty)$ of length
$> \pi / \omega$. -/
theorem exists_zero_of_isDampedDecayODEOn_underdamped {γ τ a b : ℝ} (hτ : 0 < τ)
    (h : 1 < 4 * γ * τ ^ 2) (ha : 0 ≤ a)
    (hlen : Real.pi / underdampedFreq γ τ < b - a) {S : ℝ → ℝ}
    (hS : IsDampedDecayODEOn γ τ S) : ∃ t ∈ Set.Ioo a b, S t = 0 := by
  rw [isDampedDecayODEOn_iff] at hS
  rcases hS with ⟨S', hS1, hS2, _, _⟩
  have hsub : Set.Icc a b ⊆ Set.Ici 0 := fun _ hx ↦ ha.trans hx.1
  have hm : (1 / τ) ^ 2 < 4 * γ := by
    rw [div_pow, one_pow, div_lt_iff₀ (sq_pos_of_pos hτ)]; linarith
  have hω : Real.sqrt (4 * γ - (1 / τ) ^ 2) / 2 = underdampedFreq γ τ := by
    rw [underdampedFreq_eq_dampedComplexRootPlus_im, ODE.dampedComplexRootPlus_im]
  exact ODE.exists_zero_of_underdamped_dampedSecondOrder (c := 1 / τ) (m := γ)
    (q := fun _ ↦ γ) hm (hω ▸ hlen) (fun _ _ ↦ le_rfl)
    (fun t ht ↦ (hS1 t (hsub ht)).mono hsub)
    (fun t ht ↦ ((hS2 t (hsub ht)).mono hsub).congr_deriv (by ring))

/-- **Joint Non-Vacuity Witness 1 (Fig. 2, $A = 0.3$, $\tau = 1$, $\gamma = 91/400$)**:
verifies Eq. (11), Eq. (10), Eq. (9), Fig. 1 curve ordering across $A = 0.1 < 0.3 < 0.5 < 0.7$,
and Fig. 2's global parabolic lower bound. -/
theorem witness_overdamped_A_three_tenths :
    let γ : ℝ := 91 / 400
    let τ : ℝ := 1
    0 < γ ∧ 0 < τ ∧ 4 * γ * τ ^ 2 < 1 ∧ decayParamA γ τ = 3 / 10 ∧
      IsDampedDecayODEOn γ τ (survivalOverdamped γ τ) ∧
      IsMasterVolterraSol γ τ (survivalOverdamped γ τ) ∧
      (∀ t : ℝ, 0 < t → Real.exp (-t / 2) < survivalOverdamped γ τ t ∧
        1 - (1 - (3 / 10 : ℝ) ^ 2) / 8 * t ^ 2 < survivalOverdamped γ τ t ∧
        survivalOverdamped ((1 - (1 / 10 : ℝ) ^ 2) / 4) 1 t < survivalOverdamped γ τ t ∧
        survivalOverdamped γ τ t < survivalOverdamped ((1 - (1 / 2 : ℝ) ^ 2) / 4) 1 t ∧
        survivalOverdamped ((1 - (1 / 2 : ℝ) ^ 2) / 4) 1 t <
          survivalOverdamped ((1 - (7 / 10 : ℝ) ^ 2) / 4) 1 t) := by
  have hA : decayParamA (91 / 400) 1 = 3 / 10 := by
    rw [decayParamA_apply, show (1 - 4 * (91 / 400 : ℝ) * 1 ^ 2) = (3 / 10) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  refine ⟨by norm_num, one_pos, by norm_num, hA,
    survivalOverdamped_isDampedDecayODEOn one_pos (by norm_num),
    survivalOverdamped_isMasterVolterraSol one_pos (by norm_num), fun t ht ↦ ?_⟩
  have hpara := survivalOverdamped_gt_parabola (γ := 91 / 400) (τ := 1)
    (by norm_num) one_pos (by norm_num) ht
  have hpara_rw : 1 - (1 - (3 / 10 : ℝ) ^ 2) / 8 * t ^ 2 = 1 - (1 / 2) * (91 / 400) * t ^ 2 := by
    norm_num
  have hmono := survivalOverdamped_strictMono_in_A one_pos ht
  have h91 : (91 / 400 : ℝ) = (1 - (3 / 10 : ℝ) ^ 2) / (4 * 1 ^ 2) := by norm_num
  refine ⟨by simpa using survivalOverdamped_gt_exp_half one_pos (by norm_num) ht,
    hpara_rw ▸ hpara, ?_, ?_, ?_⟩
  · simpa [h91] using hmono (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) < 3 / 10)
      (by norm_num)
  · simpa [h91] using hmono (by norm_num : (0 : ℝ) < 3 / 10) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
  · simpa using hmono (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 7 / 10)
      (by norm_num)

/-- **Joint Non-Vacuity Witness 2 (Underdamped, $\gamma = 1$, $\tau = 1$)**:
verifies $\omega = \sqrt{3}/2$, Eq. (10), Eq. (9), alternating half-period signs, and an
explicit positive zero at $4\pi/(3\sqrt{3})$. -/
theorem witness_underdamped_unit :
    (1 : ℝ) < 4 * 1 * 1 ^ 2 ∧ underdampedFreq 1 1 = Real.sqrt 3 / 2 ∧
      IsDampedDecayODEOn 1 1 (survivalUnderdamped 1 1) ∧
      IsMasterVolterraSol 1 1 (survivalUnderdamped 1 1) ∧
      0 < survivalUnderdamped 1 1 0 ∧
      survivalUnderdamped 1 1 (2 * Real.pi / Real.sqrt 3) < 0 ∧
      0 < survivalUnderdamped 1 1 (4 * Real.pi / Real.sqrt 3) ∧
      survivalUnderdamped 1 1 (4 * Real.pi / (3 * Real.sqrt 3)) = 0 := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hω : underdampedFreq 1 1 = Real.sqrt 3 / 2 := by
    rw [underdampedFreq_apply, show (1 : ℝ) - (4 * 1 ^ 2)⁻¹ = 3 / 4 by norm_num,
      Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), h4]
  have hsign1 := survivalUnderdamped_halfPeriod_sign (γ := 1) (τ := 1) one_pos (by norm_num) 1
  have hsign2 := survivalUnderdamped_halfPeriod_sign (γ := 1) (τ := 1) one_pos (by norm_num) 2
  rw [hω] at hsign1 hsign2
  have hz0 := (survivalUnderdamped_zero_at (γ := 1) (τ := 1) one_pos (by norm_num) 0).2
  have harctan : Real.arctan (-2 * 1 * (Real.sqrt 3 / 2)) = -(Real.pi / 3) := by
    rw [show (-2 * (1 : ℝ) * (Real.sqrt 3 / 2)) = -Real.sqrt 3 by ring, Real.arctan_neg,
      ← Real.tan_pi_div_three, Real.arctan_tan (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])]
  have ht0_eq : (Real.arctan (-2 * 1 * underdampedFreq 1 1) + ((0 + 1 : ℕ) * Real.pi)) /
      underdampedFreq 1 1 = 4 * Real.pi / (3 * Real.sqrt 3) := by
    rw [hω, harctan]; push_cast; field_simp; ring
  refine ⟨by norm_num, hω, survivalUnderdamped_isDampedDecayODEOn one_pos (by norm_num),
    survivalUnderdamped_isMasterVolterraSol one_pos (by norm_num), by simp, ?_, ?_, ?_⟩
  · rw [show (2 * Real.pi / Real.sqrt 3) = (1 : ℕ) * Real.pi / (Real.sqrt 3 / 2) by ring, hsign1]
    simp only [pow_one, neg_one_mul, neg_lt_zero]; exact Real.exp_pos _
  · rw [show (4 * Real.pi / Real.sqrt 3) = (2 : ℕ) * Real.pi / (Real.sqrt 3 / 2) by ring, hsign2]
    simp only [neg_one_sq, one_mul]; exact Real.exp_pos _
  · exact ht0_eq ▸ hz0

end Papers.arxiv_2205_13889
