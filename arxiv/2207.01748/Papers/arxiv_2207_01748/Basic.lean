module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonin Della Noce, Paul-Henry Cournède,
   "Analysis of the dynamics induced by a competition index in a heterogeneous population of
   plants: from an individual-based model to a macroscopic model", arXiv:2207.01748,
   https://arxiv.org/abs/2207.01748. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Gompertz Growth and Competition Potential

Foundational definitions and analytic properties for the individual-based plant competition model
of Della Noce and Cournède (`arXiv:2207.01748`, Sections 2.1–2.2):

## Main declarations

* `Papers.arxiv_2207_01748.ThetaSet` and `Papers.arxiv_2207_01748.OpenThetaSet` — parameter sets
  `Θ = ℝ² × [sₘ, sₘ e^{Rₘ}] × [0, γₘ]` and `ℝ² × (sₘ, sₘ e^{Rₘ}) × (0, ∞)`.
* `Papers.arxiv_2207_01748.gompertzDeriv` and `Papers.arxiv_2207_01748.gompertzSol` — the
  competition-free Gompertz vector field and its exact analytical solution, with uniqueness
  `Papers.arxiv_2207_01748.gompertzSol_unique`.
* `Papers.arxiv_2207_01748.competitionPotential` and
  `Papers.arxiv_2207_01748.logCompetitionPotential` — the pairwise competition potential
  `C(s, s', d)` and its logarithmic-size counterpart `C_r(r, r', d)`, with `[0, 1]` bounds.
* `Papers.arxiv_2207_01748.finiteCompetitionIndex` and
  `Papers.arxiv_2207_01748.plantSystemRhs` — the individual competition index `C_i^N` and the
  right-hand side of the coupled `N`-plant differential system.

## Source correspondence

* Section 2.1 (Eqs. (1)–(2)): `gompertzDeriv`, `gompertzSol`,
  `hasDerivAt_gompertzSol`, `gompertzSol_unique`.
* Section 2.2 (Eq. (3)): `competitionPotential`, `finiteCompetitionIndex`,
  `plantSystemRhs`, `competitionPotential_nonneg`, `competitionPotential_le_one`,
  `finiteCompetitionIndex_nonneg`, `finiteCompetitionIndex_le_one`.
* Section 3.2 (Eq. (24)): `logCompetitionPotential`,
  `competitionPotential_eq_logCompetitionPotential`.

## Formalization Notes

* Equation (2) in Section 2.1 (`schneider_article.tex:147`) states the analytical solution of the
  Gompertz equation as `s(t) = S (s⁰ / sₘ)^{e^{-γ t}}`, which evaluates to `S s⁰ / sₘ ≠ s⁰` at
  `t = 0` whenever `S ≠ sₘ`. The exact solution is `S (s⁰ / S)^{e^{-γ t}} = sₘ (s⁰ / sₘ)^{e^{-γ t}}
  (S / sₘ)^{1 - e^{-γ t}}`, formalized in `gompertzSol`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2207_01748

noncomputable section

/-- Closed parameter set `Θ = ℝ² × [sₘ, sₘ exp Rₘ] × [0, γₘ]` for individual plant traits
`(x, S, γ)`. -/
@[expose, nolint defsWithUnderscore]
def ThetaSet (sₘ Rₘ γₘ : ℝ) : Set (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) :=
  univ ×ˢ (Icc sₘ (sₘ * Real.exp Rₘ) ×ˢ Icc 0 γₘ)

lemma ThetaSet_def (sₘ Rₘ γₘ : ℝ) :
    ThetaSet sₘ Rₘ γₘ = univ ×ˢ (Icc sₘ (sₘ * Real.exp Rₘ) ×ˢ Icc 0 γₘ) :=
  rfl

/-- Strict interior parameter set `ℝ² × (sₘ, sₘ exp Rₘ) × (0, ∞)` used in the finite-population
well-posedness theorem. -/
@[expose, nolint defsWithUnderscore]
def OpenThetaSet (sₘ Rₘ : ℝ) : Set (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) :=
  univ ×ˢ (Ioo sₘ (sₘ * Real.exp Rₘ) ×ˢ Ioi 0)

@[simp]
lemma mem_thetaSet_iff {sₘ Rₘ γₘ : ℝ} {θ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ} :
    θ ∈ ThetaSet sₘ Rₘ γₘ ↔
      (sₘ ≤ θ.2.1 ∧ θ.2.1 ≤ sₘ * Real.exp Rₘ) ∧ (0 ≤ θ.2.2 ∧ θ.2.2 ≤ γₘ) := by
  simp only [ThetaSet, mem_prod, mem_univ, true_and, mem_Icc]

@[simp]
lemma mem_openThetaSet_iff {sₘ Rₘ : ℝ} {θ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ} :
    θ ∈ OpenThetaSet sₘ Rₘ ↔ (sₘ < θ.2.1 ∧ θ.2.1 < sₘ * Real.exp Rₘ) ∧ 0 < θ.2.2 := by
  simp [OpenThetaSet]

/-! ### Section 2.1: Competition-free Gompertz growth -/

/-- Right-hand side `γ s (log(S / sₘ) - log(s / sₘ))` of the competition-free Gompertz
differential equation. -/
@[expose, nolint defsWithUnderscore]
def gompertzDeriv (sₘ S γ s : ℝ) : ℝ :=
  γ * s * (Real.log (S / sₘ) - Real.log (s / sₘ))

lemma gompertzDeriv_def (sₘ S γ s : ℝ) :
    gompertzDeriv sₘ S γ s = γ * s * (Real.log (S / sₘ) - Real.log (s / sₘ)) := rfl

/-- Exact analytical solution `sₘ (s₀ / sₘ)^{e^{-γ t}} (S / sₘ)^{1 - e^{-γ t}}` of the
competition-free Gompertz initial-value problem with initial size `s₀`. -/
@[expose, nolint defsWithUnderscore]
def gompertzSol (sₘ S γ s₀ t : ℝ) : ℝ :=
  sₘ * (s₀ / sₘ) ^ Real.exp (-γ * t) * (S / sₘ) ^ (1 - Real.exp (-γ * t))

lemma gompertzSol_def (sₘ S γ s₀ t : ℝ) :
    gompertzSol sₘ S γ s₀ t =
      sₘ * (s₀ / sₘ) ^ Real.exp (-γ * t) * (S / sₘ) ^ (1 - Real.exp (-γ * t)) := rfl

/-- Equivalent single-base power form `S (s₀ / S)^{e^{-γ t}}` of the Gompertz solution for
positive `sₘ`, `S`, and `s₀`. -/
theorem gompertzSol_eq_rpow {sₘ S γ s₀ : ℝ} (hsₘ : 0 < sₘ) (hS : 0 < S) (hs₀ : 0 < s₀) (t : ℝ) :
    gompertzSol sₘ S γ s₀ t = S * (s₀ / S) ^ Real.exp (-γ * t) := by
  rw [gompertzSol_def]
  have h1 : 0 < s₀ / sₘ := div_pos hs₀ hsₘ
  have h2 : 0 < S / sₘ := div_pos hS hsₘ
  have h3 : 0 < s₀ / S := div_pos hs₀ hS
  rw [Real.rpow_def_of_pos h1, Real.rpow_def_of_pos h2, Real.rpow_def_of_pos h3,
    Real.log_div hs₀.ne' hsₘ.ne', Real.log_div hS.ne' hsₘ.ne', Real.log_div hs₀.ne' hS.ne']
  have hexp : Real.exp ((Real.log s₀ - Real.log sₘ) * Real.exp (-γ * t)) *
      Real.exp ((Real.log S - Real.log sₘ) * (1 - Real.exp (-γ * t))) =
      Real.exp (Real.log S - Real.log sₘ + (Real.log s₀ - Real.log S) * Real.exp (-γ * t)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [mul_assoc, hexp, Real.exp_add, Real.exp_sub, Real.exp_log hS, Real.exp_log hsₘ]
  field_simp [hsₘ.ne']

@[simp]
theorem gompertzSol_zero {sₘ S γ s₀ : ℝ} (hsₘ : 0 < sₘ) (hS : 0 < S) (hs₀ : 0 < s₀) :
    gompertzSol sₘ S γ s₀ 0 = s₀ := by
  rw [gompertzSol_eq_rpow hsₘ hS hs₀]
  simp [mul_div_cancel₀ _ hS.ne']

theorem gompertzSol_pos {sₘ S γ s₀ : ℝ} (hsₘ : 0 < sₘ) (hS : 0 < S) (hs₀ : 0 < s₀) (t : ℝ) :
    0 < gompertzSol sₘ S γ s₀ t := by
  rw [gompertzSol_eq_rpow hsₘ hS hs₀]
  exact mul_pos hS (Real.rpow_pos_of_pos (div_pos hs₀ hS) _)

/-- The exact Gompertz formula satisfies the differential equation
`s'(t) = γ s(t) (log(S / sₘ) - log(s(t) / sₘ))` for all `t ∈ ℝ`. -/
theorem hasDerivAt_gompertzSol {sₘ S γ s₀ : ℝ} (hsₘ : 0 < sₘ) (hS : 0 < S) (hs₀ : 0 < s₀)
    (t : ℝ) :
    HasDerivAt (gompertzSol sₘ S γ s₀) (gompertzDeriv sₘ S γ (gompertzSol sₘ S γ s₀ t)) t := by
  have hfun : gompertzSol sₘ S γ s₀ =
      fun τ ↦ S * Real.exp (Real.log (s₀ / S) * Real.exp (-γ * τ)) := by
    ext τ
    rw [gompertzSol_eq_rpow hsₘ hS hs₀, Real.rpow_def_of_pos (div_pos hs₀ hS)]
  rw [hfun]
  have hlin : HasDerivAt (fun τ ↦ -γ * τ) (-γ) t := by
    simpa using (hasDerivAt_id t).const_mul (-γ)
  have hexp1 : HasDerivAt (fun τ ↦ Real.exp (-γ * τ)) (Real.exp (-γ * t) * (-γ)) t :=
    (Real.hasDerivAt_exp (-γ * t)).comp t hlin
  have harg : HasDerivAt (fun τ ↦ Real.log (s₀ / S) * Real.exp (-γ * τ))
      (Real.log (s₀ / S) * (Real.exp (-γ * t) * (-γ))) t :=
    hexp1.const_mul (Real.log (s₀ / S))
  have hexp2 := ((Real.hasDerivAt_exp _).comp t harg).const_mul S
  have hval : S * (Real.exp (Real.log (s₀ / S) * Real.exp (-γ * t)) *
      (Real.log (s₀ / S) * (Real.exp (-γ * t) * -γ))) =
      gompertzDeriv sₘ S γ (S * Real.exp (Real.log (s₀ / S) * Real.exp (-γ * t))) := by
    rw [gompertzDeriv_def]
    have hpos : 0 < S * Real.exp (Real.log (s₀ / S) * Real.exp (-γ * t)) :=
      mul_pos hS (Real.exp_pos _)
    rw [Real.log_div hS.ne' hsₘ.ne', Real.log_div hpos.ne' hsₘ.ne',
      Real.log_mul hS.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [hval] at hexp2
  exact hexp2

/-- Any positive differentiable solution on `[0, ∞)` of the competition-free Gompertz equation
coincides with `gompertzSol`. -/
theorem gompertzSol_unique {sₘ S γ s₀ : ℝ} (hsₘ : 0 < sₘ) (hS : 0 < S) (hs₀ : 0 < s₀)
    {s : ℝ → ℝ} (hs0 : s 0 = s₀) (hspos : ∀ t ≥ 0, 0 < s t)
    (hderiv : ∀ t ≥ 0, HasDerivAt s (gompertzDeriv sₘ S γ (s t)) t) {t : ℝ} (ht : 0 ≤ t) :
    s t = gompertzSol sₘ S γ s₀ t := by
  let g : ℝ → ℝ := fun τ ↦ Real.exp (γ * τ) * (Real.log (s τ / sₘ) - Real.log (S / sₘ))
  have hg0 : g 0 = Real.log (s₀ / S) := by
    simp [g, hs0, Real.log_div hs₀.ne' hsₘ.ne', Real.log_div hS.ne' hsₘ.ne',
      Real.log_div hs₀.ne' hS.ne']
  have hdg : ∀ τ ∈ Icc (0 : ℝ) t, HasDerivAt g 0 τ := by
    intro τ hτ
    have hst : 0 < s τ := hspos τ hτ.1
    have hlog : HasDerivAt (fun u ↦ Real.log (s u / sₘ) - Real.log (S / sₘ))
        (gompertzDeriv sₘ S γ (s τ) / sₘ / (s τ / sₘ)) τ := by
      have hdiv : HasDerivAt (fun u ↦ s u / sₘ) (gompertzDeriv sₘ S γ (s τ) / sₘ) τ :=
        (hderiv τ hτ.1).div_const sₘ
      exact (hdiv.log (div_pos hst hsₘ).ne').sub_const _
    have hexp : HasDerivAt (fun u ↦ Real.exp (γ * u)) (Real.exp (γ * τ) * γ) τ :=
      (Real.hasDerivAt_exp (γ * τ)).comp τ (by simpa using (hasDerivAt_id τ).const_mul γ)
    have hprod := hexp.mul hlog
    convert hprod using 1
    rw [gompertzDeriv_def]
    field_simp [hst.ne', hsₘ.ne']
    ring
  have hconst : EqOn g (fun _ ↦ g 0) (Icc 0 t) :=
    ODE_solution_unique (v := fun _ _ ↦ (0 : ℝ)) (fun _ ↦ LipschitzWith.const 0)
      (HasDerivAt.continuousOn fun τ hτ ↦ hdg τ hτ)
      (fun τ hτ ↦ (hdg τ ⟨hτ.1, hτ.2.le⟩).hasDerivWithinAt)
      continuousOn_const (fun _ _ ↦ (hasDerivAt_const _ _).hasDerivWithinAt) rfl
  have hgt : g t = Real.log (s₀ / S) := (hconst ⟨ht, le_rfl⟩).trans hg0
  have hlog_eq : Real.log (s t / sₘ) =
      Real.log (S / sₘ) + Real.log (s₀ / S) * Real.exp (-γ * t) := by
    have hmul := congrArg (fun z ↦ Real.exp (-γ * t) * z) hgt
    dsimp [g] at hmul
    rw [← mul_assoc, ← Real.exp_add] at hmul
    have hzero : -γ * t + γ * t = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul] at hmul
    linarith
  rw [gompertzSol_eq_rpow hsₘ hS hs₀, Real.rpow_def_of_pos (div_pos hs₀ hS)]
  have hst : 0 < s t := hspos t ht
  have hexp := congrArg Real.exp hlog_eq
  rw [Real.exp_log (div_pos hst hsₘ), Real.exp_add, Real.exp_log (div_pos hS hsₘ)] at hexp
  have := (div_eq_iff hsₘ.ne').mp hexp
  calc s t = S / sₘ * Real.exp (Real.log (s₀ / S) * Real.exp (-γ * t)) * sₘ := this
    _ = S * Real.exp (Real.log (s₀ / S) * Real.exp (-γ * t)) := by field_simp [hsₘ.ne']

/-! ### Section 2.2: Pairwise competition potential and individual competition index -/

/-- Pairwise competition potential `C(s, s', d)` exerted by a plant of size `s'` on a plant of
size `s` separated by distance `d` (`schneider_article.tex`, Eq. (3)). -/
@[expose, nolint defsWithUnderscore] def competitionPotential (sₘ Rₘ σᵣ σₓ s s' d : ℝ) : ℝ :=
  (Real.log (s' / sₘ) / (2 * Rₘ * (1 + d ^ 2 / σₓ ^ 2))) *
    (1 + Real.tanh (Real.log (s' / s) / σᵣ))

lemma competitionPotential_def (sₘ Rₘ σᵣ σₓ s s' d : ℝ) :
    competitionPotential sₘ Rₘ σᵣ σₓ s s' d =
      (Real.log (s' / sₘ) / (2 * Rₘ * (1 + d ^ 2 / σₓ ^ 2))) *
        (1 + Real.tanh (Real.log (s' / s) / σᵣ)) := rfl

/-- Logarithmic-size competition potential `C_r(r, r', d)` (`schneider_article.tex`, Eq. (24)). -/
@[expose, nolint defsWithUnderscore] def logCompetitionPotential (Rₘ σᵣ σₓ r r' d : ℝ) : ℝ :=
  (r' / (2 * Rₘ * (1 + d ^ 2 / σₓ ^ 2))) * (1 + Real.tanh ((r' - r) / σᵣ))

lemma logCompetitionPotential_def (Rₘ σᵣ σₓ r r' d : ℝ) :
    logCompetitionPotential Rₘ σᵣ σₓ r r' d =
      (r' / (2 * Rₘ * (1 + d ^ 2 / σₓ ^ 2))) * (1 + Real.tanh ((r' - r) / σᵣ)) := rfl

/-- Change-of-variables identity `C(sₘ e^r, sₘ e^{r'}, d) = C_r(r, r', d)` for `sₘ > 0`. -/
theorem competitionPotential_eq_logCompetitionPotential {sₘ : ℝ} (hsₘ : 0 < sₘ)
    (Rₘ σᵣ σₓ r r' d : ℝ) :
    competitionPotential sₘ Rₘ σᵣ σₓ (sₘ * Real.exp r) (sₘ * Real.exp r') d =
      logCompetitionPotential Rₘ σᵣ σₓ r r' d := by
  rw [competitionPotential_def, logCompetitionPotential_def]
  have h1 : sₘ * Real.exp r' / sₘ = Real.exp r' := mul_div_cancel_left₀ _ hsₘ.ne'
  have h2 : sₘ * Real.exp r' / (sₘ * Real.exp r) = Real.exp (r' - r) := by
    rw [mul_div_mul_left _ _ hsₘ.ne', Real.exp_sub]
  rw [h1, Real.log_exp, h2, Real.log_exp]

/-- Self-interaction value `C(s, s, 0) = log(s / sₘ) / (2 Rₘ)`. -/
@[simp]
theorem competitionPotential_self_zero (sₘ Rₘ σᵣ σₓ s : ℝ) :
    competitionPotential sₘ Rₘ σᵣ σₓ s s 0 = Real.log (s / sₘ) / (2 * Rₘ) := by
  by_cases hs : s = 0
  · subst hs
    simp [competitionPotential_def]
  · simp [competitionPotential_def, div_self hs]

/-- Self-interaction value `C_r(r, r, 0) = r / (2 Rₘ)`. -/
@[simp]
theorem logCompetitionPotential_self_zero (Rₘ σᵣ σₓ r : ℝ) :
    logCompetitionPotential Rₘ σᵣ σₓ r r 0 = r / (2 * Rₘ) := by
  simp [logCompetitionPotential_def]

lemma one_add_tanh_nonneg (u : ℝ) : 0 ≤ 1 + Real.tanh u := by
  have h := Real.neg_one_lt_tanh u
  linarith

lemma one_add_tanh_le_two (u : ℝ) : 1 + Real.tanh u ≤ 2 := by
  have h := Real.tanh_lt_one u
  linarith

/-- Nonnegativity of the competition potential `C(s, s', d) ≥ 0` when `s' ≥ sₘ > 0` and `Rₘ > 0`. -/
theorem competitionPotential_nonneg {sₘ Rₘ σᵣ σₓ s s' d : ℝ}
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hs' : sₘ ≤ s') :
    0 ≤ competitionPotential sₘ Rₘ σᵣ σₓ s s' d := by
  rw [competitionPotential_def]
  have hlog : 0 ≤ Real.log (s' / sₘ) := Real.log_nonneg ((one_le_div hsₘ).mpr hs')
  have hden : 0 < 2 * Rₘ * (1 + d ^ 2 / σₓ ^ 2) := by positivity
  exact mul_nonneg (div_nonneg hlog hden.le) (one_add_tanh_nonneg _)

/-- Upper bound `C(s, s', d) ≤ 1` when `sₘ ≤ s' ≤ sₘ e^{Rₘ}` and `sₘ, Rₘ > 0`. -/
theorem competitionPotential_le_one {sₘ Rₘ σᵣ σₓ s s' d : ℝ}
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hs'1 : sₘ ≤ s') (hs'2 : s' ≤ sₘ * Real.exp Rₘ) :
    competitionPotential sₘ Rₘ σᵣ σₓ s s' d ≤ 1 := by
  rw [competitionPotential_def]
  have hs'pos : 0 < s' := hsₘ.trans_le hs'1
  have hlog_nonneg : 0 ≤ Real.log (s' / sₘ) := Real.log_nonneg ((one_le_div hsₘ).mpr hs'1)
  have hlog_le : Real.log (s' / sₘ) ≤ Rₘ := by
    rw [← Real.log_exp Rₘ]
    exact Real.log_le_log (div_pos hs'pos hsₘ)
      ((div_le_iff₀ hsₘ).mpr (by simpa [mul_comm] using hs'2))
  have hspatial : 1 ≤ 1 + d ^ 2 / σₓ ^ 2 := by
    have : 0 ≤ d ^ 2 / σₓ ^ 2 := by positivity
    linarith
  have hden : 2 * Rₘ ≤ 2 * Rₘ * (1 + d ^ 2 / σₓ ^ 2) := by
    nlinarith
  have hfrac : Real.log (s' / sₘ) / (2 * Rₘ * (1 + d ^ 2 / σₓ ^ 2)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have htan0 := one_add_tanh_nonneg (Real.log (s' / s) / σᵣ)
  have htan2 := one_add_tanh_le_two (Real.log (s' / s) / σᵣ)
  nlinarith

/-- Competition index `C_i^N = (N - 1)⁻¹ ∑_{j ≠ i} C(s_i, s_j, ‖x_i - x_j‖)` exerted on plant `i`
by the remaining `N - 1` plants in a population of size `N`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def finiteCompetitionIndex {N : ℕ} (sₘ Rₘ σᵣ σₓ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s : Fin N → ℝ) (i : Fin N) : ℝ :=
  ((N - 1 : ℝ)⁻¹) *
    ∑ j ∈ Finset.univ.erase i, competitionPotential sₘ Rₘ σᵣ σₓ (s i) (s j) ‖x i - x j‖

lemma finiteCompetitionIndex_def {N : ℕ} (sₘ Rₘ σᵣ σₓ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s : Fin N → ℝ) (i : Fin N) :
    finiteCompetitionIndex sₘ Rₘ σᵣ σₓ x s i =
      ((N - 1 : ℝ)⁻¹) *
        ∑ j ∈ Finset.univ.erase i, competitionPotential sₘ Rₘ σᵣ σₓ (s i) (s j) ‖x i - x j‖ := rfl

/-- Logarithmic-size version `C_{r,i}^N` of the finite-population competition index. -/
@[expose, nolint defsWithUnderscore]
noncomputable def logFiniteCompetitionIndex {N : ℕ} (Rₘ σᵣ σₓ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (r : Fin N → ℝ) (i : Fin N) : ℝ :=
  ((N - 1 : ℝ)⁻¹) *
    ∑ j ∈ Finset.univ.erase i, logCompetitionPotential Rₘ σᵣ σₓ (r i) (r j) ‖x i - x j‖

lemma logFiniteCompetitionIndex_def {N : ℕ} (Rₘ σᵣ σₓ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (r : Fin N → ℝ) (i : Fin N) :
    logFiniteCompetitionIndex Rₘ σᵣ σₓ x r i =
      ((N - 1 : ℝ)⁻¹) *
        ∑ j ∈ Finset.univ.erase i, logCompetitionPotential Rₘ σᵣ σₓ (r i) (r j) ‖x i - x j‖ := rfl

theorem finiteCompetitionIndex_eq_logFiniteCompetitionIndex {N : ℕ} {sₘ : ℝ} (hsₘ : 0 < sₘ)
    (Rₘ σᵣ σₓ : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2)) (r : Fin N → ℝ) (i : Fin N) :
    finiteCompetitionIndex sₘ Rₘ σᵣ σₓ x (fun j ↦ sₘ * Real.exp (r j)) i =
      logFiniteCompetitionIndex Rₘ σᵣ σₓ x r i := by
  simp only [finiteCompetitionIndex_def, logFiniteCompetitionIndex_def,
    competitionPotential_eq_logCompetitionPotential hsₘ]

/-- Nonnegativity `0 ≤ C_i^N` whenever `N ≥ 2` and `s_j ≥ sₘ` for all `j`. -/
theorem finiteCompetitionIndex_nonneg {N : ℕ} (hN : 2 ≤ N) {sₘ Rₘ σᵣ σₓ : ℝ}
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (x : Fin N → EuclideanSpace ℝ (Fin 2))
    {s : Fin N → ℝ} (hs : ∀ j, sₘ ≤ s j) (i : Fin N) :
    0 ≤ finiteCompetitionIndex sₘ Rₘ σᵣ σₓ x s i := by
  rw [finiteCompetitionIndex_def]
  have hN1 : (0 : ℝ) < N - 1 := by
    have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
    linarith
  refine mul_nonneg (inv_nonneg.mpr hN1.le) (Finset.sum_nonneg fun j _ ↦ ?_)
  exact competitionPotential_nonneg hsₘ hRₘ (hs j)

/-- Upper bound `C_i^N ≤ 1` whenever `N ≥ 2` and `sₘ ≤ s_j ≤ sₘ e^{Rₘ}` for all `j`. -/
theorem finiteCompetitionIndex_le_one {N : ℕ} (hN : 2 ≤ N) {sₘ Rₘ σᵣ σₓ : ℝ}
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (x : Fin N → EuclideanSpace ℝ (Fin 2))
    {s : Fin N → ℝ} (hs1 : ∀ j, sₘ ≤ s j) (hs2 : ∀ j, s j ≤ sₘ * Real.exp Rₘ) (i : Fin N) :
    finiteCompetitionIndex sₘ Rₘ σᵣ σₓ x s i ≤ 1 := by
  rw [finiteCompetitionIndex_def]
  have hN1 : (0 : ℝ) < N - 1 := by
    have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
    linarith
  have hcard : ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  have hsum : ∑ j ∈ Finset.univ.erase i, competitionPotential sₘ Rₘ σᵣ σₓ (s i) (s j) ‖x i - x j‖ ≤
      (N : ℝ) - 1 := by
    calc ∑ j ∈ Finset.univ.erase i, competitionPotential sₘ Rₘ σᵣ σₓ (s i) (s j) ‖x i - x j‖
        ≤ ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ competitionPotential_le_one hsₘ hRₘ (hs1 j) (hs2 j)
      _ = ((Finset.univ.erase i).card : ℝ) := by simp
      _ = (N : ℝ) - 1 := hcard
  rw [inv_mul_le_iff₀ hN1]
  linarith

/-- Right-hand side of the coupled `N`-plant differential system (`schneider_article.tex`,
Eq. (3) and Eq. (5)). -/
@[expose, nolint defsWithUnderscore] noncomputable def plantSystemRhs {N : ℕ} (sₘ Rₘ σᵣ σₓ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (S γ s : Fin N → ℝ) (i : Fin N) : ℝ :=
  γ i * s i * (Real.log (S i / sₘ) * (1 - finiteCompetitionIndex sₘ Rₘ σᵣ σₓ x s i) -
    Real.log (s i / sₘ))

lemma plantSystemRhs_def {N : ℕ} (sₘ Rₘ σᵣ σₓ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (S γ s : Fin N → ℝ) (i : Fin N) :
    plantSystemRhs sₘ Rₘ σᵣ σₓ x S γ s i =
      γ i * s i * (Real.log (S i / sₘ) * (1 - finiteCompetitionIndex sₘ Rₘ σᵣ σₓ x s i) -
        Real.log (s i / sₘ)) := rfl

/-- Logarithmic-size right-hand side `γ_i (R_i (1 - C_{r,i}^N(r)) - r_i)` corresponding to
`plantSystemRhs` under `s_i = sₘ e^{r_i}` and `R_i = log(S_i / sₘ)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def logPlantSystemRhs {N : ℕ} (Rₘ σᵣ σₓ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (R γ r : Fin N → ℝ) (i : Fin N) : ℝ :=
  γ i * (R i * (1 - logFiniteCompetitionIndex Rₘ σᵣ σₓ x r i) - r i)

lemma logPlantSystemRhs_def {N : ℕ} (Rₘ σᵣ σₓ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (R γ r : Fin N → ℝ) (i : Fin N) :
    logPlantSystemRhs Rₘ σᵣ σₓ x R γ r i =
      γ i * (R i * (1 - logFiniteCompetitionIndex Rₘ σᵣ σₓ x r i) - r i) := rfl

end

end Papers.arxiv_2207_01748
