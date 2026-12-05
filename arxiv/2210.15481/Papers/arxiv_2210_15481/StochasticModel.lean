module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Sanchez, Jorge Arroyo-Esquivel, and
   Juan Gabriel Calvo, "A mathematical model with nonlinear relapse: conditions for a
   forward-backward bifurcation", arXiv:2210.15481 (2022-10-17),
   https://arxiv.org/abs/2210.15481. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2210_15481.Model
public import TauCeti.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Process.MarkovChain

/-!
# Discrete-Time Poisson Markov Chain Model for Nonlinear Relapse

This module formalizes the discrete-time stochastic compartmental model of Section 4 (Table
) from *A mathematical model with nonlinear relapse: conditions for a
forward-backward bifurcation* (`arXiv:2210.15481`):

- **Discrete state space and 7-event transition table**: states `x : Fin 3 → ℤ` representing
  `(S, A, S̃)` with total population `Papers.arxiv_2210_15481.totalPop`, compartment increment
  vectors `Papers.arxiv_2210_15481.eventDelta : Fin 7 → Fin 3 → ℤ`, raw transition intensities
  `Papers.arxiv_2210_15481.rawEventRate`, and nonnegative Poisson rates
  `Papers.arxiv_2210_15481.eventRate`.
- **Markov transition kernel and path law**: independent Poisson event counts
  `Papers.arxiv_2210_15481.stepIncrementsMeasure`, deterministic state update
  `Papers.arxiv_2210_15481.stepUpdate`, Markov transition kernel
  `Papers.arxiv_2210_15481.stepKernel`, and the homogeneous discrete-time path law
  `Papers.arxiv_2210_15481.relapseChainLaw` on `ℕ → Fin 3 → ℤ`.
- **One-step expected drift and invariance properties**: exact coordinatewise expected drift
  `Papers.arxiv_2210_15481.integral_stepKernel_coord_sub_general` and its specialization at
  `Λ = p.μ * totalPop x` matching `Papers.arxiv_2210_15481.unscaledRHS`
  (`Papers.arxiv_2210_15481.integral_stepKernel_coord_sub`), exact expected total-population drift
  `Papers.arxiv_2210_15481.integral_stepKernel_totalPop_sub` and mean conservation
  `Papers.arxiv_2210_15481.integral_stepKernel_totalPop_eq_self`, and almost-sure forward
  invariance of the addiction-free subspace `x 1 = 0`
  (`Papers.arxiv_2210_15481.ae_stepKernel_addiction_free` and
  `Papers.arxiv_2210_15481.ae_relapseChainLaw_addiction_free`).
- **Benchmark witnesses**: non-vacuity and rate positivity on
  `Papers.arxiv_2210_15481.paperFig2Params` at `κ = 1 / 3` with `x₀ = ![8500, 1000, 500]`
  (`N = 10000`, `Λ = μ * 10000`), and an addiction-free witness.

## Main declarations

- `Papers.arxiv_2210_15481.totalPop`, `Papers.arxiv_2210_15481.eventDelta`,
  `Papers.arxiv_2210_15481.rawEventRate`, `Papers.arxiv_2210_15481.eventRate`,
  `Papers.arxiv_2210_15481.coe_eventRate_eq_of_nonneg`.
- `Papers.arxiv_2210_15481.stepIncrementsMeasure`, `Papers.arxiv_2210_15481.stepUpdate`,
  `Papers.arxiv_2210_15481.stepKernel`, `Papers.arxiv_2210_15481.relapseChainLaw`,
  `Papers.arxiv_2210_15481.isProbabilityMeasure_relapseChainLaw`,
  `Papers.arxiv_2210_15481.relapseChainLaw_map_eval_succ`,
  `Papers.arxiv_2210_15481.relapseChainLaw_dirac_eval_one`.
- `Papers.arxiv_2210_15481.integrable_stepKernel_coord_sub`,
  `Papers.arxiv_2210_15481.integral_stepKernel_coord_sub_general`,
  `Papers.arxiv_2210_15481.integral_stepKernel_coord_sub`,
  `Papers.arxiv_2210_15481.integral_stepKernel_totalPop_sub`,
  `Papers.arxiv_2210_15481.integral_stepKernel_totalPop_eq_self`,
  `Papers.arxiv_2210_15481.ae_stepKernel_addiction_free`,
  `Papers.arxiv_2210_15481.ae_relapseChainLaw_addiction_free`.
- `Papers.arxiv_2210_15481.paperFig2_stochastic_witness`,
  `Papers.arxiv_2210_15481.paperFig2_stochastic_rates_pos`,
  `Papers.arxiv_2210_15481.paperFig2_addictionFree_witness`.

## Source correspondence

- `JBD.tex`, Section  (lines 419–435):
  - Table  (lines 421–434): `Papers.arxiv_2210_15481.eventDelta`,
    `Papers.arxiv_2210_15481.rawEventRate`, `Papers.arxiv_2210_15481.eventRate`.
  - Discrete-time Poisson increment update (lines 419–420):
    `Papers.arxiv_2210_15481.stepIncrementsMeasure`, `Papers.arxiv_2210_15481.stepUpdate`,
    `Papers.arxiv_2210_15481.stepKernel`, `Papers.arxiv_2210_15481.relapseChainLaw`.
  - Comparison with ODE  and constant-mean recruitment `Λ = μ * N`:
    `Papers.arxiv_2210_15481.integral_stepKernel_coord_sub`,
    `Papers.arxiv_2210_15481.integral_stepKernel_totalPop_sub`.

## Formalization Notes

- In `JBD.tex` (`arXiv:2210.15481`, `2022-10-17`), Table
   (line 427) prints `\tilde{S} \leftarrow S-1` for the Relapse event, a
  display typo for `\tilde{S} \leftarrow \tilde{S}-1` matching the `d\tilde{S}/dt` equation in
   (line 118); `Papers.arxiv_2210_15481.eventDelta 1` accordingly uses
  `![0, 1, -1]`.
- Note also that the discrete-time tau-leaping Poisson increment model (`JBD.tex` lines 419–420)
  allows independent Poisson exit counts in a single time step `Δt` to exceed current compartment
  counts, so its natural state space is `Fin 3 → ℤ` rather than `Fin 3 → ℕ`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

namespace Papers.arxiv_2210_15481

/-! ### 1. State Space, Total Population, and Event Transition Table -/

/-- Total population `N = S + A + S̃` of a discrete compartmental state `x : Fin 3 → ℤ`, cast to
`ℝ`. -/
def totalPop (x : Fin 3 → ℤ) : ℝ :=
  (x 0 : ℝ) + (x 1 : ℝ) + (x 2 : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2210_15481.totalPop`. -/
theorem totalPop_def (x : Fin 3 → ℤ) :
    totalPop x = (x 0 : ℝ) + (x 1 : ℝ) + (x 2 : ℝ) := rfl

/-- Sum representation `totalPop x = ∑ i : Fin 3, (x i : ℝ)`. -/
theorem totalPop_eq_sum (x : Fin 3 → ℤ) :
    totalPop x = ∑ i : Fin 3, (x i : ℝ) := by
  rw [totalPop_def, Fin.sum_univ_three]

/-- Additivity of `totalPop` on `Fin 3 → ℤ`. -/
@[simp, grind =]
theorem totalPop_add (x y : Fin 3 → ℤ) :
    totalPop (x + y) = totalPop x + totalPop y := by
  simp only [totalPop_def, Pi.add_apply, Int.cast_add]
  ring

/-- Compatibility of `totalPop` with integer scalar multiplication on `Fin 3 → ℤ`. -/
@[grind =]
theorem totalPop_smul (n : ℤ) (x : Fin 3 → ℤ) :
    totalPop (n • x) = (n : ℝ) * totalPop x := by
  simp only [totalPop_def, Pi.smul_apply, smul_eq_mul, Int.cast_mul]
  ring

/-- If every compartment of `x : Fin 3 → ℤ` is nonnegative, then `0 ≤ totalPop x`. -/
theorem totalPop_nonneg {x : Fin 3 → ℤ} (hx : ∀ i, 0 ≤ x i) : 0 ≤ totalPop x := by
  rw [totalPop_def]
  have h0 : (0 : ℝ) ≤ (x 0 : ℝ) := Int.cast_nonneg (hx 0)
  have h1 : (0 : ℝ) ≤ (x 1 : ℝ) := Int.cast_nonneg (hx 1)
  have h2 : (0 : ℝ) ≤ (x 2 : ℝ) := Int.cast_nonneg (hx 2)
  linarith

/-- State increment vector in `Fin 3 → ℤ` for each of the seven stochastic compartment events:
`0` Addiction, `1` Relapse, `2` Recovery, `3` Recruitment, `4` Exit from `S`, `5` Exit from `A`,
`6` Exit from `S̃`. -/
def eventDelta : Fin 7 → Fin 3 → ℤ :=
  ![![-1, 1, 0],
    ![0, 1, -1],
    ![0, -1, 1],
    ![1, 0, 0],
    ![-1, 0, 0],
    ![0, -1, 0],
    ![0, 0, -1]]

/-- Definitional unfolding of `Papers.arxiv_2210_15481.eventDelta`. -/
theorem eventDelta_def :
    eventDelta =
      ![![-1, 1, 0], ![0, 1, -1], ![0, -1, 1], ![1, 0, 0], ![-1, 0, 0],
        ![0, -1, 0], ![0, 0, -1]] :=
  rfl

@[simp, grind =]
theorem eventDelta_zero : eventDelta 0 = ![-1, 1, 0] := rfl

@[simp, grind =]
theorem eventDelta_one : eventDelta 1 = ![0, 1, -1] := rfl

@[simp, grind =]
theorem eventDelta_two : eventDelta 2 = ![0, -1, 1] := rfl

@[simp, grind =]
theorem eventDelta_three : eventDelta 3 = ![1, 0, 0] := rfl

@[simp, grind =]
theorem eventDelta_four : eventDelta 4 = ![-1, 0, 0] := rfl

@[simp, grind =]
theorem eventDelta_five : eventDelta 5 = ![0, -1, 0] := rfl

@[simp, grind =]
theorem eventDelta_six : eventDelta 6 = ![0, 0, -1] := rfl

/-- Total-population change produced by a single occurrence of event `e : Fin 7`. -/
theorem totalPop_eventDelta (e : Fin 7) :
    totalPop (eventDelta e) = ![0, 0, 0, 1, -1, -1, -1] e := by
  fin_cases e <;> simp [totalPop_def]

/-- Real-valued Poisson mean increment `Δt * rate(e)` over a time step `Δt` for each of the seven
stochastic compartment events with recruitment rate `Λ`. -/
def rawEventRate (p : RelapseParams) (Λ Δt : ℝ) (x : Fin 3 → ℤ) : Fin 7 → ℝ :=
  ![Δt * (p.β * reducingFactor p.κ p.ν (totalPop x) (x 2) * (x 0 : ℝ) *
      ((x 1 : ℝ) / totalPop x)),
    Δt * (p.φ * (x 1 : ℝ) * (x 2 : ℝ) / totalPop x),
    Δt * (p.γ * (x 1 : ℝ)),
    Δt * Λ,
    Δt * (p.μ * (x 0 : ℝ)),
    Δt * (p.μ * (x 1 : ℝ)),
    Δt * (p.μ * (x 2 : ℝ))]

/-- Definitional unfolding of `Papers.arxiv_2210_15481.rawEventRate`. -/
theorem rawEventRate_def (p : RelapseParams) (Λ Δt : ℝ) (x : Fin 3 → ℤ) :
    rawEventRate p Λ Δt x =
      ![Δt * (p.β * reducingFactor p.κ p.ν (totalPop x) (x 2) * (x 0 : ℝ) *
          ((x 1 : ℝ) / totalPop x)),
        Δt * (p.φ * (x 1 : ℝ) * (x 2 : ℝ) / totalPop x),
        Δt * (p.γ * (x 1 : ℝ)),
        Δt * Λ,
        Δt * (p.μ * (x 0 : ℝ)),
        Δt * (p.μ * (x 1 : ℝ)),
        Δt * (p.μ * (x 2 : ℝ))] := rfl

@[simp, grind =]
theorem rawEventRate_zero (p : RelapseParams) (Λ Δt : ℝ) (x : Fin 3 → ℤ) :
    rawEventRate p Λ Δt x 0 =
      Δt * (p.β * reducingFactor p.κ p.ν (totalPop x) (x 2) * (x 0 : ℝ) *
        ((x 1 : ℝ) / totalPop x)) := rfl

@[simp, grind =]
theorem rawEventRate_one (p : RelapseParams) (Λ Δt : ℝ) (x : Fin 3 → ℤ) :
    rawEventRate p Λ Δt x 1 = Δt * (p.φ * (x 1 : ℝ) * (x 2 : ℝ) / totalPop x) := rfl

@[simp, grind =]
theorem rawEventRate_two (p : RelapseParams) (Λ Δt : ℝ) (x : Fin 3 → ℤ) :
    rawEventRate p Λ Δt x 2 = Δt * (p.γ * (x 1 : ℝ)) := rfl

@[simp, grind =]
theorem rawEventRate_three (p : RelapseParams) (Λ Δt : ℝ) (x : Fin 3 → ℤ) :
    rawEventRate p Λ Δt x 3 = Δt * Λ := rfl

@[simp, grind =]
theorem rawEventRate_four (p : RelapseParams) (Λ Δt : ℝ) (x : Fin 3 → ℤ) :
    rawEventRate p Λ Δt x 4 = Δt * (p.μ * (x 0 : ℝ)) := rfl

@[simp, grind =]
theorem rawEventRate_five (p : RelapseParams) (Λ Δt : ℝ) (x : Fin 3 → ℤ) :
    rawEventRate p Λ Δt x 5 = Δt * (p.μ * (x 1 : ℝ)) := rfl

@[simp, grind =]
theorem rawEventRate_six (p : RelapseParams) (Λ Δt : ℝ) (x : Fin 3 → ℤ) :
    rawEventRate p Λ Δt x 6 = Δt * (p.μ * (x 2 : ℝ)) := rfl

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma fin7_cases (e : Fin 7) :
    e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 := by
  fin_cases e <;> simp

/-- Nonnegativity of all seven raw event rates under `p.IsNonneg`, `0 ≤ Λ`, `0 ≤ Δt`, and
componentwise nonnegative `x`. -/
theorem rawEventRate_nonneg {p : RelapseParams} {Λ Δt : ℝ} {x : Fin 3 → ℤ}
    (hp : p.IsNonneg) (hΛ : 0 ≤ Λ) (hΔt : 0 ≤ Δt) (hx : ∀ i, 0 ≤ x i) (e : Fin 7) :
    0 ≤ rawEventRate p Λ Δt x e := by
  obtain ⟨hβ, hμ, hγ, hφ, hκ, hν⟩ := RelapseParams.isNonneg_iff.mp hp
  have h0 : (0 : ℝ) ≤ (x 0 : ℝ) := Int.cast_nonneg (hx 0)
  have h1 : (0 : ℝ) ≤ (x 1 : ℝ) := Int.cast_nonneg (hx 1)
  have h2 : (0 : ℝ) ≤ (x 2 : ℝ) := Int.cast_nonneg (hx 2)
  have hN : 0 ≤ totalPop x := totalPop_nonneg hx
  rcases fin7_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [rawEventRate_zero, reducingFactor_def]
    have hg : 0 ≤ p.κ / (1 + p.ν * ((x 2 : ℝ) / totalPop x)) :=
      div_nonneg hκ.1 (add_nonneg zero_le_one (mul_nonneg hν.1 (div_nonneg h2 hN)))
    exact mul_nonneg hΔt (mul_nonneg (mul_nonneg (mul_nonneg hβ hg) h0) (div_nonneg h1 hN))
  · rw [rawEventRate_one]
    exact mul_nonneg hΔt (div_nonneg (mul_nonneg (mul_nonneg hφ h1) h2) hN)
  · rw [rawEventRate_two]
    exact mul_nonneg hΔt (mul_nonneg hγ h1)
  · rw [rawEventRate_three]
    exact mul_nonneg hΔt hΛ
  · rw [rawEventRate_four]
    exact mul_nonneg hΔt (mul_nonneg hμ.le h0)
  · rw [rawEventRate_five]
    exact mul_nonneg hΔt (mul_nonneg hμ.le h1)
  · rw [rawEventRate_six]
    exact mul_nonneg hΔt (mul_nonneg hμ.le h2)

/-- Nonnegative (`ℝ≥0`) Poisson rate parameter for event `e : Fin 7`, obtained by clamping
`rawEventRate p Λ Δt x e` with `.toNNReal`. -/
def eventRate (p : RelapseParams) (Λ Δt : ℝ) (x : Fin 3 → ℤ) (e : Fin 7) : ℝ≥0 :=
  (rawEventRate p Λ Δt x e).toNNReal

/-- Definitional unfolding of `Papers.arxiv_2210_15481.eventRate`. -/
theorem eventRate_def (p : RelapseParams) (Λ Δt : ℝ) (x : Fin 3 → ℤ) (e : Fin 7) :
    eventRate p Λ Δt x e = (rawEventRate p Λ Δt x e).toNNReal := rfl

/-- When `p.IsNonneg`, `0 ≤ Λ`, `0 ≤ Δt`, and `∀ i, 0 ≤ x i`, `(eventRate p Λ Δt x e : ℝ)`
coincides with `rawEventRate p Λ Δt x e`. -/
theorem coe_eventRate_eq_of_nonneg {p : RelapseParams} {Λ Δt : ℝ} {x : Fin 3 → ℤ}
    (hp : p.IsNonneg) (hΛ : 0 ≤ Λ) (hΔt : 0 ≤ Δt) (hx : ∀ i, 0 ≤ x i) (e : Fin 7) :
    (eventRate p Λ Δt x e : ℝ) = rawEventRate p Λ Δt x e :=
  Real.coe_toNNReal _ (rawEventRate_nonneg hp hΛ hΔt hx e)

private theorem coe_eventRate_three_eq {p : RelapseParams} {Λ Δt : ℝ} {x : Fin 3 → ℤ}
    (hΛ : 0 ≤ Λ) (hΔt : 0 ≤ Δt) :
    (eventRate p Λ Δt x 3 : ℝ) = Δt * Λ := by
  rw [eventRate_def, rawEventRate_three, Real.coe_toNNReal _ (mul_nonneg hΔt hΛ)]

private theorem coe_eventRate_four_eq {p : RelapseParams} {Λ Δt : ℝ} {x : Fin 3 → ℤ}
    (hμ : 0 ≤ p.μ) (hΔt : 0 ≤ Δt) (hx : ∀ i, 0 ≤ x i) :
    (eventRate p Λ Δt x 4 : ℝ) = Δt * (p.μ * (x 0 : ℝ)) := by
  have h0 : (0 : ℝ) ≤ (x 0 : ℝ) := Int.cast_nonneg (hx 0)
  rw [eventRate_def, rawEventRate_four, Real.coe_toNNReal _ (mul_nonneg hΔt (mul_nonneg hμ h0))]

private theorem coe_eventRate_five_eq {p : RelapseParams} {Λ Δt : ℝ} {x : Fin 3 → ℤ}
    (hμ : 0 ≤ p.μ) (hΔt : 0 ≤ Δt) (hx : ∀ i, 0 ≤ x i) :
    (eventRate p Λ Δt x 5 : ℝ) = Δt * (p.μ * (x 1 : ℝ)) := by
  have h1 : (0 : ℝ) ≤ (x 1 : ℝ) := Int.cast_nonneg (hx 1)
  rw [eventRate_def, rawEventRate_five, Real.coe_toNNReal _ (mul_nonneg hΔt (mul_nonneg hμ h1))]

private theorem coe_eventRate_six_eq {p : RelapseParams} {Λ Δt : ℝ} {x : Fin 3 → ℤ}
    (hμ : 0 ≤ p.μ) (hΔt : 0 ≤ Δt) (hx : ∀ i, 0 ≤ x i) :
    (eventRate p Λ Δt x 6 : ℝ) = Δt * (p.μ * (x 2 : ℝ)) := by
  have h2 : (0 : ℝ) ≤ (x 2 : ℝ) := Int.cast_nonneg (hx 2)
  rw [eventRate_def, rawEventRate_six, Real.coe_toNNReal _ (mul_nonneg hΔt (mul_nonneg hμ h2))]

private lemma eventRate_zero_of_one_eq_zero {p : RelapseParams} {Λ Δt : ℝ} {x : Fin 3 → ℤ}
    (hx1 : x 1 = 0) : eventRate p Λ Δt x 0 = 0 := by
  simp [eventRate_def, hx1]

private lemma eventRate_one_of_one_eq_zero {p : RelapseParams} {Λ Δt : ℝ} {x : Fin 3 → ℤ}
    (hx1 : x 1 = 0) : eventRate p Λ Δt x 1 = 0 := by
  simp [eventRate_def, hx1]

private lemma eventRate_two_of_one_eq_zero {p : RelapseParams} {Λ Δt : ℝ} {x : Fin 3 → ℤ}
    (hx1 : x 1 = 0) : eventRate p Λ Δt x 2 = 0 := by
  simp [eventRate_def, hx1]

private lemma eventRate_five_of_one_eq_zero {p : RelapseParams} {Λ Δt : ℝ} {x : Fin 3 → ℤ}
    (hx1 : x 1 = 0) : eventRate p Λ Δt x 5 = 0 := by
  simp [eventRate_def, hx1]

/-! ### 2. One-Step Markov Kernel and Discrete-Time Path Law -/

/-- Product probability measure on `Fin 7 → ℕ` of independent Poisson event counts over one time
step `Δt` starting from state `x : Fin 3 → ℤ`. -/
def stepIncrementsMeasure (p : RelapseParams) (Λ Δt : ℝ) (x : Fin 3 → ℤ) :
    Measure (Fin 7 → ℕ) :=
  Measure.pi fun e ↦ poissonMeasure (eventRate p Λ Δt x e)

/-- Definitional unfolding of `Papers.arxiv_2210_15481.stepIncrementsMeasure`. -/
theorem stepIncrementsMeasure_def (p : RelapseParams) (Λ Δt : ℝ) (x : Fin 3 → ℤ) :
    stepIncrementsMeasure p Λ Δt x =
      Measure.pi fun e ↦ poissonMeasure (eventRate p Λ Δt x e) := rfl

/-- `stepIncrementsMeasure p Λ Δt x` is a probability measure for all parameters and states. -/
instance instIsProbabilityMeasureStepIncrementsMeasure
    (p : RelapseParams) (Λ Δt : ℝ) (x : Fin 3 → ℤ) :
    IsProbabilityMeasure (stepIncrementsMeasure p Λ Δt x) := by
  rw [stepIncrementsMeasure_def]
  infer_instance

/-- Deterministic state update applying the event count vector `k : Fin 7 → ℕ` to state
`x : Fin 3 → ℤ`. -/
def stepUpdate (x : Fin 3 → ℤ) (k : Fin 7 → ℕ) : Fin 3 → ℤ :=
  x + ∑ e : Fin 7, (k e : ℤ) • eventDelta e

/-- Definitional unfolding of `Papers.arxiv_2210_15481.stepUpdate`. -/
theorem stepUpdate_def (x : Fin 3 → ℤ) (k : Fin 7 → ℕ) :
    stepUpdate x k = x + ∑ e : Fin 7, (k e : ℤ) • eventDelta e := rfl

@[simp, grind =]
theorem stepUpdate_apply (x : Fin 3 → ℤ) (k : Fin 7 → ℕ) (i : Fin 3) :
    stepUpdate x k i = x i + ∑ e : Fin 7, (k e : ℤ) * eventDelta e i := by
  simp [stepUpdate_def, Finset.sum_apply]

/-- Measurability of `stepUpdate x` for every `x : Fin 3 → ℤ`. -/
@[fun_prop]
theorem measurable_stepUpdate (x : Fin 3 → ℤ) : Measurable (stepUpdate x) :=
  measurable_of_countable _

/-- One-step Markov transition kernel on `Fin 3 → ℤ` pushing `stepIncrementsMeasure p Λ Δt x`
forward along `stepUpdate x`. -/
def stepKernel (p : RelapseParams) (Λ Δt : ℝ) : Kernel (Fin 3 → ℤ) (Fin 3 → ℤ) :=
  Kernel.ofFunOfCountable fun x ↦ (stepIncrementsMeasure p Λ Δt x).map (stepUpdate x)

/-- Definitional unfolding of `Papers.arxiv_2210_15481.stepKernel`. -/
theorem stepKernel_def (p : RelapseParams) (Λ Δt : ℝ) :
    stepKernel p Λ Δt =
      Kernel.ofFunOfCountable fun x ↦ (stepIncrementsMeasure p Λ Δt x).map (stepUpdate x) := rfl

theorem stepKernel_apply (p : RelapseParams) (Λ Δt : ℝ) (x : Fin 3 → ℤ) :
    stepKernel p Λ Δt x = (stepIncrementsMeasure p Λ Δt x).map (stepUpdate x) := rfl

/-- `stepKernel p Λ Δt` is a Markov kernel for all parameters `p`, `Λ`, and `Δt`. -/
instance instIsMarkovKernelStepKernel (p : RelapseParams) (Λ Δt : ℝ) :
    IsMarkovKernel (stepKernel p Λ Δt) :=
  ⟨fun x ↦ by rw [stepKernel_apply]; infer_instance⟩

/-- Path law on `ℕ → Fin 3 → ℤ` of the discrete-time Poisson Markov chain with initial law `ν`
and transition kernel `stepKernel p Λ Δt`. -/
def relapseChainLaw (ν : Measure (Fin 3 → ℤ)) (p : RelapseParams) (Λ Δt : ℝ) :
    Measure (ℕ → Fin 3 → ℤ) :=
  TauCeti.Probability.markovChainLaw ν (stepKernel p Λ Δt)

/-- Definitional unfolding of `Papers.arxiv_2210_15481.relapseChainLaw`. -/
theorem relapseChainLaw_def (ν : Measure (Fin 3 → ℤ)) (p : RelapseParams) (Λ Δt : ℝ) :
    relapseChainLaw ν p Λ Δt = TauCeti.Probability.markovChainLaw ν (stepKernel p Λ Δt) := rfl

/-- When `ν` is a probability measure, `relapseChainLaw ν p Λ Δt` is a probability measure. -/
instance instIsProbabilityMeasureRelapseChainLaw
    (ν : Measure (Fin 3 → ℤ)) [IsProbabilityMeasure ν] (p : RelapseParams) (Λ Δt : ℝ) :
    IsProbabilityMeasure (relapseChainLaw ν p Λ Δt) := by
  rw [relapseChainLaw_def]
  infer_instance

/-- When `ν` is a probability measure, `relapseChainLaw ν p Λ Δt` is a probability measure. -/
theorem isProbabilityMeasure_relapseChainLaw
    (ν : Measure (Fin 3 → ℤ)) [IsProbabilityMeasure ν] (p : RelapseParams) (Λ Δt : ℝ) :
    IsProbabilityMeasure (relapseChainLaw ν p Λ Δt) :=
  inferInstance

@[simp]
theorem relapseChainLaw_map_eval_zero (ν : Measure (Fin 3 → ℤ)) (p : RelapseParams) (Λ Δt : ℝ) :
    (relapseChainLaw ν p Λ Δt).map (fun w ↦ w 0) = ν := by
  rw [relapseChainLaw_def, TauCeti.Probability.markovChainLaw_map_eval_zero]

@[simp]
theorem relapseChainLaw_map_eval_succ
    (ν : Measure (Fin 3 → ℤ)) (p : RelapseParams) (Λ Δt : ℝ) (n : ℕ) :
    (relapseChainLaw ν p Λ Δt).map (fun w ↦ w (n + 1)) =
      stepKernel p Λ Δt ∘ₘ ((relapseChainLaw ν p Λ Δt).map fun w ↦ w n) := by
  rw [relapseChainLaw_def, TauCeti.Probability.markovChainLaw_map_eval_succ]

/-- One-step marginal law of the chain started at deterministic state `x₀`. -/
theorem relapseChainLaw_dirac_eval_one (x₀ : Fin 3 → ℤ) (p : RelapseParams) (Λ Δt : ℝ) :
    (relapseChainLaw (Measure.dirac x₀) p Λ Δt).map (fun w ↦ w 1) = stepKernel p Λ Δt x₀ := by
  rw [relapseChainLaw_map_eval_succ, relapseChainLaw_map_eval_zero,
    Measure.dirac_bind (Kernel.measurable _)]

/-! ### 3. One-Step Expected Drift, Population Conservation, and Addiction-Free Invariance -/

/-- Each coordinate count `k ↦ (k e : ℝ)` is integrable under `stepIncrementsMeasure p Λ Δt x`. -/
theorem integrable_eval_stepIncrementsMeasure
    (p : RelapseParams) (Λ Δt : ℝ) (x : Fin 3 → ℤ) (e : Fin 7) :
    Integrable (fun k : Fin 7 → ℕ ↦ (k e : ℝ)) (stepIncrementsMeasure p Λ Δt x) := by
  rw [stepIncrementsMeasure_def]
  have mp := MeasureTheory.measurePreserving_eval
    (fun j : Fin 7 ↦ poissonMeasure (eventRate p Λ Δt x j)) e
  have hint : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure (eventRate p Λ Δt x e)) := by
    simpa only [Real.rpow_one] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure
        (eventRate p Λ Δt x e) zero_le_one
  exact mp.integrable_comp_of_integrable hint

/-- The expected count of event `e : Fin 7` in one step equals `(eventRate p Λ Δt x e : ℝ)`. -/
theorem integral_eval_stepIncrementsMeasure
    (p : RelapseParams) (Λ Δt : ℝ) (x : Fin 3 → ℤ) (e : Fin 7) :
    ∫ k : Fin 7 → ℕ, (k e : ℝ) ∂(stepIncrementsMeasure p Λ Δt x) =
      (eventRate p Λ Δt x e : ℝ) := by
  rw [stepIncrementsMeasure_def]
  have mp := MeasureTheory.measurePreserving_eval
    (fun j : Fin 7 ↦ poissonMeasure (eventRate p Λ Δt x j)) e
  have hint :
      ∫ k : Fin 7 → ℕ, (k e : ℝ) ∂(Measure.pi fun j ↦ poissonMeasure (eventRate p Λ Δt x j)) =
        ∫ n : ℕ, (n : ℝ) ∂((Measure.pi fun j ↦ poissonMeasure (eventRate p Λ Δt x j)).map
          (Function.eval e)) := by
    rw [integral_map (measurable_pi_apply e).aemeasurable
      (Measurable.of_discrete.aestronglyMeasurable)]
  rw [hint, mp.map_eq, TauCeti.Probability.integral_natCast_poissonMeasure]

/-- Integrability of the one-step compartment increment `y ↦ (y i : ℝ) - (x i : ℝ)` under
`stepKernel p Λ Δt x`. -/
theorem integrable_stepKernel_coord_sub
    (p : RelapseParams) (Λ Δt : ℝ) (x : Fin 3 → ℤ) (i : Fin 3) :
    Integrable (fun y : Fin 3 → ℤ ↦ (y i : ℝ) - (x i : ℝ)) (stepKernel p Λ Δt x) := by
  rw [stepKernel_apply, integrable_map_measure (Measurable.of_discrete.aestronglyMeasurable)
    (measurable_stepUpdate x).aemeasurable]
  have heq : (fun y : Fin 3 → ℤ ↦ (y i : ℝ) - (x i : ℝ)) ∘ stepUpdate x =
      fun k : Fin 7 → ℕ ↦ ∑ e : Fin 7, (k e : ℝ) * (eventDelta e i : ℝ) := by
    funext k
    simp only [Function.comp_apply, stepUpdate_apply, Int.cast_add, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast]
    ring
  rw [heq]
  exact integrable_finsetSum Finset.univ fun e _ ↦
    (integrable_eval_stepIncrementsMeasure p Λ Δt x e).mul_const (eventDelta e i : ℝ)

/-- Integrability of the compartment coordinate `y ↦ (y i : ℝ)` under `stepKernel p Λ Δt x`. -/
theorem integrable_stepKernel_coord
    (p : RelapseParams) (Λ Δt : ℝ) (x : Fin 3 → ℤ) (i : Fin 3) :
    Integrable (fun y : Fin 3 → ℤ ↦ (y i : ℝ)) (stepKernel p Λ Δt x) :=
  ((integrable_stepKernel_coord_sub p Λ Δt x i).add (integrable_const (x i : ℝ))).congr
    (Eventually.of_forall fun y ↦ sub_add_cancel (y i : ℝ) (x i : ℝ))

/-- Exact expansion of the expected one-step coordinate increment in terms of `eventRate`. -/
theorem integral_stepKernel_coord_sub_eq_sum
    (p : RelapseParams) (Λ Δt : ℝ) (x : Fin 3 → ℤ) (i : Fin 3) :
    ∫ y : Fin 3 → ℤ, ((y i : ℝ) - (x i : ℝ)) ∂(stepKernel p Λ Δt x) =
      ∑ e : Fin 7, (eventRate p Λ Δt x e : ℝ) * (eventDelta e i : ℝ) := by
  rw [stepKernel_apply, integral_map (measurable_stepUpdate x).aemeasurable
    (Measurable.of_discrete.aestronglyMeasurable)]
  have heq : (fun k : Fin 7 → ℕ ↦ ((stepUpdate x k i : ℤ) : ℝ) - (x i : ℝ)) =
      fun k : Fin 7 → ℕ ↦ ∑ e : Fin 7, (k e : ℝ) * (eventDelta e i : ℝ) := by
    funext k
    simp only [stepUpdate_apply, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    ring
  rw [heq, integral_finsetSum Finset.univ fun e _ ↦
    (integrable_eval_stepIncrementsMeasure p Λ Δt x e).mul_const (eventDelta e i : ℝ)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [integral_mul_const, integral_eval_stepIncrementsMeasure]

/-- General one-step expected drift for arbitrary nonnegative recruitment rate `Λ`: for
`p.IsNonneg`, `0 ≤ Λ`, `0 ≤ Δt`, and componentwise nonnegative `x`, the expected increment
equals `Δt` times `unscaledRHS` plus the recruitment excess `Λ - μ * N` in compartment `0`. -/
theorem integral_stepKernel_coord_sub_general {p : RelapseParams} {Λ Δt : ℝ} {x : Fin 3 → ℤ}
    (hp : p.IsNonneg) (hΛ : 0 ≤ Λ) (hΔt : 0 ≤ Δt) (hx : ∀ j, 0 ≤ x j) (i : Fin 3) :
    ∫ y : Fin 3 → ℤ, ((y i : ℝ) - (x i : ℝ)) ∂(stepKernel p Λ Δt x) =
      Δt * (unscaledRHS p (totalPop x) (WithLp.toLp 2 (fun j ↦ (x j : ℝ))) i +
        if i = 0 then Λ - p.μ * totalPop x else 0) := by
  rw [integral_stepKernel_coord_sub_eq_sum]
  simp_rw [coe_eventRate_eq_of_nonneg hp hΛ hΔt hx]
  rw [Fin.sum_univ_seven]
  rcases fin3_cases i with rfl | rfl | rfl
  · simp only [eventDelta_zero, eventDelta_one, eventDelta_two, eventDelta_three, eventDelta_four,
      eventDelta_five, eventDelta_six, Matrix.cons_val, rawEventRate_zero, rawEventRate_three,
      rawEventRate_four, unscaledRHS_apply_zero, ↓reduceIte]
    change _ = Δt * (p.μ * totalPop x -
      p.β * reducingFactor p.κ p.ν (totalPop x) (x 2) * (x 0 : ℝ) * ((x 1 : ℝ) / totalPop x) -
      p.μ * (x 0 : ℝ) + (Λ - p.μ * totalPop x))
    norm_num
    ring
  · simp only [eventDelta_zero, eventDelta_one, eventDelta_two, eventDelta_three, eventDelta_four,
      eventDelta_five, eventDelta_six, Matrix.cons_val, rawEventRate_zero, rawEventRate_one,
      rawEventRate_two, rawEventRate_five, unscaledRHS_apply_one, Fin.reduceEq, ↓reduceIte]
    change _ = Δt * (p.β * reducingFactor p.κ p.ν (totalPop x) (x 2) * (x 0 : ℝ) *
      ((x 1 : ℝ) / totalPop x) + p.φ * (x 2 : ℝ) * ((x 1 : ℝ) / totalPop x) -
      (p.μ + p.γ) * (x 1 : ℝ) + 0)
    norm_num
    ring
  · simp only [eventDelta_zero, eventDelta_one, eventDelta_two, eventDelta_three, eventDelta_four,
      eventDelta_five, eventDelta_six, Matrix.cons_val, rawEventRate_one, rawEventRate_two,
      rawEventRate_six, unscaledRHS_apply_two, Fin.reduceEq, ↓reduceIte]
    change _ = Δt * (p.γ * (x 1 : ℝ) - p.φ * (x 2 : ℝ) * ((x 1 : ℝ) / totalPop x) -
      p.μ * (x 2 : ℝ) + 0)
    norm_num
    ring

/-- One-step expected drift at constant-mean recruitment `Λ = p.μ * totalPop x`: for `p.IsNonneg`,
`0 ≤ Δt`, componentwise nonnegative `x`, and `0 < totalPop x`, the expected one-step increment
equals `Δt * unscaledRHS p (totalPop x) (WithLp.toLp 2 (fun j ↦ (x j : ℝ))) i`. -/
theorem integral_stepKernel_coord_sub {p : RelapseParams} {Δt : ℝ} {x : Fin 3 → ℤ}
    (hp : p.IsNonneg) (hΔt : 0 ≤ Δt) (hx : ∀ j, 0 ≤ x j) (hN : 0 < totalPop x) (i : Fin 3) :
    ∫ y : Fin 3 → ℤ, ((y i : ℝ) - (x i : ℝ)) ∂(stepKernel p (p.μ * totalPop x) Δt x) =
      Δt * unscaledRHS p (totalPop x) (WithLp.toLp 2 (fun j ↦ (x j : ℝ))) i := by
  have hμ : 0 < p.μ := (RelapseParams.isNonneg_iff.mp hp).2.1
  have hΛ : 0 ≤ p.μ * totalPop x := mul_nonneg hμ.le hN.le
  rw [integral_stepKernel_coord_sub_general hp hΛ hΔt hx i]
  simp

/-- Integrability of `y ↦ totalPop y - totalPop x` under `stepKernel p Λ Δt x`. -/
theorem integrable_stepKernel_totalPop_sub (p : RelapseParams) (Λ Δt : ℝ) (x : Fin 3 → ℤ) :
    Integrable (fun y : Fin 3 → ℤ ↦ totalPop y - totalPop x) (stepKernel p Λ Δt x) := by
  have heq : (fun y : Fin 3 → ℤ ↦ totalPop y - totalPop x) =
      fun y ↦ ∑ i : Fin 3, ((y i : ℝ) - (x i : ℝ)) := by
    funext y
    rw [totalPop_def, totalPop_def, Fin.sum_univ_three]
    ring
  rw [heq]
  exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_stepKernel_coord_sub p Λ Δt x i

/-- Integrability of `totalPop` under `stepKernel p Λ Δt x`. -/
theorem integrable_stepKernel_totalPop (p : RelapseParams) (Λ Δt : ℝ) (x : Fin 3 → ℤ) :
    Integrable totalPop (stepKernel p Λ Δt x) :=
  ((integrable_stepKernel_totalPop_sub p Λ Δt x).add (integrable_const (totalPop x))).congr
    (Eventually.of_forall fun y ↦ sub_add_cancel (totalPop y) (totalPop x))

/-- Exact one-step expected change in total population for all componentwise nonnegative
`x : Fin 3 → ℤ`, `0 ≤ p.μ`, `0 ≤ Λ`, `0 ≤ Δt`:
`∫ y, (totalPop y - totalPop x) ∂(stepKernel p Λ Δt x) = Δt * (Λ - p.μ * totalPop x)`. -/
theorem integral_stepKernel_totalPop_sub {p : RelapseParams} {Λ Δt : ℝ} {x : Fin 3 → ℤ}
    (hμ : 0 ≤ p.μ) (hΛ : 0 ≤ Λ) (hΔt : 0 ≤ Δt) (hx : ∀ i, 0 ≤ x i) :
    ∫ y : Fin 3 → ℤ, (totalPop y - totalPop x) ∂(stepKernel p Λ Δt x) =
      Δt * (Λ - p.μ * totalPop x) := by
  have heq : (fun y : Fin 3 → ℤ ↦ totalPop y - totalPop x) =
      fun y ↦ ∑ i : Fin 3, ((y i : ℝ) - (x i : ℝ)) := by
    funext y
    rw [totalPop_def, totalPop_def, Fin.sum_univ_three]
    ring
  rw [heq, integral_finsetSum Finset.univ fun i _ ↦ integrable_stepKernel_coord_sub p Λ Δt x i]
  simp_rw [integral_stepKernel_coord_sub_eq_sum]
  rw [Finset.sum_comm]
  have hsum : ∀ e : Fin 7,
      (∑ i : Fin 3, (eventRate p Λ Δt x e : ℝ) * (eventDelta e i : ℝ)) =
        (eventRate p Λ Δt x e : ℝ) * totalPop (eventDelta e) := fun e ↦ by
    rw [totalPop_def, Fin.sum_univ_three]
    ring
  simp_rw [hsum, totalPop_eventDelta, Fin.sum_univ_seven]
  simp only [Matrix.cons_val]
  rw [coe_eventRate_three_eq hΛ hΔt, coe_eventRate_four_eq hμ hΔt hx,
    coe_eventRate_five_eq hμ hΔt hx, coe_eventRate_six_eq hμ hΔt hx, totalPop_def]
  norm_num
  ring

/-- Constant-mean total population invariance: at `Λ = p.μ * totalPop x`, the expected total
population after one step equals `totalPop x`. -/
theorem integral_stepKernel_totalPop_eq_self {p : RelapseParams} {Δt : ℝ} {x : Fin 3 → ℤ}
    (hμ : 0 ≤ p.μ) (hΔt : 0 ≤ Δt) (hx : ∀ i, 0 ≤ x i) :
    ∫ y : Fin 3 → ℤ, totalPop y ∂(stepKernel p (p.μ * totalPop x) Δt x) = totalPop x := by
  have hΛ : 0 ≤ p.μ * totalPop x := mul_nonneg hμ (totalPop_nonneg hx)
  have hsub := integral_stepKernel_totalPop_sub hμ hΛ hΔt hx
  rw [sub_self, mul_zero,
    integral_sub (integrable_stepKernel_totalPop p (p.μ * totalPop x) Δt x) (integrable_const _),
    integral_const, probReal_univ, one_smul] at hsub
  linarith

private lemma ae_eval_eq_zero_of_rate_zero {p : RelapseParams} {Λ Δt : ℝ} {x : Fin 3 → ℤ}
    {e : Fin 7} (hr : eventRate p Λ Δt x e = 0) :
    ∀ᵐ k : Fin 7 → ℕ ∂(stepIncrementsMeasure p Λ Δt x), k e = 0 := by
  rw [stepIncrementsMeasure_def]
  have mp := MeasureTheory.measurePreserving_eval
    (fun j : Fin 7 ↦ poissonMeasure (eventRate p Λ Δt x j)) e
  have hdirac : ∀ᵐ n : ℕ ∂(poissonMeasure (eventRate p Λ Δt x e)), n = 0 := by
    rw [hr, TauCeti.Probability.poissonMeasure_zero, ae_dirac_iff (measurableSet_singleton 0)]
  exact mp.quasiMeasurePreserving.ae hdirac

/-- One-step almost-sure invariance of the addiction-free subspace `x 1 = 0`. -/
theorem ae_stepKernel_addiction_free {p : RelapseParams} {Λ Δt : ℝ} {x : Fin 3 → ℤ}
    (hx1 : x 1 = 0) :
    ∀ᵐ y : Fin 3 → ℤ ∂(stepKernel p Λ Δt x), y 1 = 0 := by
  have hm : MeasurableSet {z : Fin 3 → ℤ | z 1 = 0} :=
    (measurable_pi_apply 1) (measurableSet_singleton 0)
  rw [stepKernel_apply, ae_map_iff (measurable_stepUpdate x).aemeasurable hm]
  have hk0 := ae_eval_eq_zero_of_rate_zero (eventRate_zero_of_one_eq_zero (p := p) (Λ := Λ)
    (Δt := Δt) hx1)
  have hk1 := ae_eval_eq_zero_of_rate_zero (eventRate_one_of_one_eq_zero (p := p) (Λ := Λ)
    (Δt := Δt) hx1)
  have hk2 := ae_eval_eq_zero_of_rate_zero (eventRate_two_of_one_eq_zero (p := p) (Λ := Λ)
    (Δt := Δt) hx1)
  have hk5 := ae_eval_eq_zero_of_rate_zero (eventRate_five_of_one_eq_zero (p := p) (Λ := Λ)
    (Δt := Δt) hx1)
  filter_upwards [hk0, hk1, hk2, hk5] with k h0 h1 h2 h5
  simp only [stepUpdate_apply, hx1, zero_add, Fin.sum_univ_seven, eventDelta_zero,
    eventDelta_one, eventDelta_two, eventDelta_three, eventDelta_four, eventDelta_five,
    eventDelta_six, Matrix.cons_val, h0, h1, h2, h5]
  norm_num

/-- Multi-step almost-sure invariance of the addiction-free subspace along `relapseChainLaw`: if
the initial state satisfies `x 1 = 0` `ν`-almost surely, then `w n 1 = 0` almost surely at every
step `n : ℕ`. -/
theorem ae_relapseChainLaw_addiction_free {ν : Measure (Fin 3 → ℤ)} (p : RelapseParams)
    (Λ Δt : ℝ) (hν : ∀ᵐ x : Fin 3 → ℤ ∂ν, x 1 = 0) (n : ℕ) :
    ∀ᵐ w : ℕ → Fin 3 → ℤ ∂(relapseChainLaw ν p Λ Δt), w n 1 = 0 := by
  have hm : MeasurableSet {z : Fin 3 → ℤ | z 1 = 0} :=
    (measurable_pi_apply 1) (measurableSet_singleton 0)
  have hmap : ∀ m : ℕ, ∀ᵐ x : Fin 3 → ℤ ∂((relapseChainLaw ν p Λ Δt).map fun w ↦ w m),
      x 1 = 0 := by
    intro m
    induction m with
    | zero =>
      simpa only [relapseChainLaw_map_eval_zero] using hν
    | succ m ih =>
      rw [relapseChainLaw_map_eval_succ]
      refine Measure.ae_comp_of_ae_ae hm ?_
      filter_upwards [ih] with x hx
      exact ae_stepKernel_addiction_free hx
  exact (ae_map_iff (measurable_pi_apply n).aemeasurable hm).mp (hmap n)

/-! ### 4. Benchmark Witnesses -/

/-- Non-vacuity benchmark witness on `paperFig2Params (1 / 3)` starting at
`x₀ = ![8500, 1000, 500]` (`N = 10000`, `Λ = μ * 10000`), connecting the one-step Markov transition
drift directly to `unscaledRHS` and `rescaledRHS` at `![17 / 20, 1 / 10, 1 / 20]`. -/
theorem paperFig2_stochastic_witness {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    let p := paperFig2Params (1 / 3)
    let x₀ : Fin 3 → ℤ := ![8500, 1000, 500]
    let z₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![17 / 20, 1 / 10, 1 / 20]
    totalPop x₀ = 10000 ∧
      IsProbabilityMeasure (relapseChainLaw (Measure.dirac x₀) p (p.μ * 10000) Δt) ∧
      ∫ y, totalPop y ∂(stepKernel p (p.μ * 10000) Δt x₀) = 10000 ∧
      (∀ i : Fin 3,
        ∫ y, ((y i : ℝ) - (x₀ i : ℝ)) ∂(stepKernel p (p.μ * 10000) Δt x₀) =
          Δt * unscaledRHS p 10000 (WithLp.toLp 2 (fun j ↦ (x₀ j : ℝ))) i) ∧
      (∀ i : Fin 3,
        ∫ y, ((y i : ℝ) - (x₀ i : ℝ)) ∂(stepKernel p (p.μ * 10000) Δt x₀) =
          Δt * ((10000 : ℝ) • rescaledRHS p z₀) i) := by
  dsimp only
  set p := paperFig2Params (1 / 3)
  let x₀ : Fin 3 → ℤ := ![8500, 1000, 500]
  let z₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![17 / 20, 1 / 10, 1 / 20]
  have hp : p.IsNonneg :=
    (paperFig2Params_spec ⟨by norm_num, by norm_num⟩).1
  have hx₀ : ∀ i, 0 ≤ x₀ i := fun i ↦ by fin_cases i <;> norm_num [x₀]
  have hpop : totalPop x₀ = 10000 := by
    rw [totalPop_def]
    norm_num [x₀]
  have hNpos : 0 < totalPop x₀ := by linarith
  have hμ : 0 ≤ p.μ := (RelapseParams.isNonneg_iff.mp hp).2.1.le
  have hdrift : ∀ i : Fin 3,
      ∫ y, ((y i : ℝ) - (x₀ i : ℝ)) ∂(stepKernel p (p.μ * 10000) Δt x₀) =
        Δt * unscaledRHS p 10000 (WithLp.toLp 2 (fun j ↦ (x₀ j : ℝ))) i := by
    intro i
    simpa only [hpop] using integral_stepKernel_coord_sub hp hΔt hx₀ hNpos i
  have hscale : (WithLp.toLp 2 (fun j ↦ (x₀ j : ℝ))) = (10000 : ℝ) • z₀ := by
    ext j
    fin_cases j <;> norm_num [x₀, z₀]
  refine ⟨hpop, inferInstance, ?_, hdrift, fun i ↦ ?_⟩
  · simpa only [hpop] using integral_stepKernel_totalPop_eq_self hμ hΔt hx₀
  · rw [hdrift i, hscale, unscaledRHS_eq_smul_rescaledRHS p (by norm_num)]

/-- Every transition rate in `paperFig2Params (1 / 3)` at `x₀ = ![8500, 1000, 500]` and `Δt = 1`
is strictly positive. -/
theorem paperFig2_stochastic_rates_pos (e : Fin 7) :
    let p := paperFig2Params (1 / 3)
    let x₀ : Fin 3 → ℤ := ![8500, 1000, 500]
    0 < eventRate p (p.μ * 10000) 1 x₀ e := by
  dsimp only
  set p := paperFig2Params (1 / 3)
  let x₀ : Fin 3 → ℤ := ![8500, 1000, 500]
  have hp : p.IsNonneg := (paperFig2Params_spec ⟨by norm_num, by norm_num⟩).1
  have hx₀ : ∀ i, 0 ≤ x₀ i := fun i ↦ by fin_cases i <;> norm_num [x₀]
  have hpop : totalPop x₀ = 10000 := by rw [totalPop_def]; norm_num [x₀]
  have hμ : 0 ≤ p.μ := (RelapseParams.isNonneg_iff.mp hp).2.1.le
  have hp_eq : p = ⟨9 / 1000, 15 / 100000, 27 / 10000, 44 / 10000, 1 / 3, 4 / 5⟩ :=
    paperFig2Params_def (1 / 3)
  rw [← NNReal.coe_pos, coe_eventRate_eq_of_nonneg hp (mul_nonneg hμ (by norm_num)) zero_le_one hx₀]
  rcases fin7_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [rawEventRate_zero, reducingFactor_def, hpop, hp_eq]; norm_num [x₀]
  · rw [rawEventRate_one, hpop, hp_eq]; norm_num [x₀]
  · rw [rawEventRate_two, hp_eq]; norm_num [x₀]
  · rw [rawEventRate_three, hp_eq]; norm_num
  · rw [rawEventRate_four, hp_eq]; norm_num [x₀]
  · rw [rawEventRate_five, hp_eq]; norm_num [x₀]
  · rw [rawEventRate_six, hp_eq]; norm_num [x₀]

/-- Addiction-free benchmark witness on `paperFig2Params (1 / 3)` starting at `![9500, 0, 500]`. -/
theorem paperFig2_addictionFree_witness (Δt : ℝ) (n : ℕ) :
    let p := paperFig2Params (1 / 3)
    let x₀ : Fin 3 → ℤ := ![9500, 0, 500]
    totalPop x₀ = 10000 ∧
      ∀ᵐ w ∂(relapseChainLaw (Measure.dirac x₀) p (p.μ * 10000) Δt), w n 1 = 0 := by
  dsimp only
  refine ⟨by rw [totalPop_def]; norm_num, ?_⟩
  exact ae_relapseChainLaw_addiction_free (paperFig2Params (1 / 3)) _ Δt
    (by simp) n

end Papers.arxiv_2210_15481

end

end
