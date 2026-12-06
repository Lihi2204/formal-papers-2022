module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Rosenthal, Jeffrey S. Rosenthal,
   "Optimal Strategies and Rules for the Game of Horse", arXiv:2201.06560,
   https://arxiv.org/abs/2201.06560. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.Kernel.PMF
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Probabilistic Model of a Turn in the Game of Horse

This module formalizes the turn mechanics, shot-attempt scenarios `S1`, `S2`, `S3`, and turn
scoring probabilities `A(p₁, p₂)` (Traditional Rules) and `B(p₁, p₂)` (Pops Rules) for Horse.

## Main declarations

- `Papers.arxiv_2201_06560.Rule`: the two rulesets (`traditional` and `pops`).
- `Papers.arxiv_2201_06560.Scenario`: the three outcomes (`s1`, `s2`, `s3`) of a shot attempt.
- `Papers.arxiv_2201_06560.TurnState`: the state space (`active`, `scoredPoint`, `turnEnded`)
  of a single turn of Player One.
- `Papers.arxiv_2201_06560.shotPairPMF`: probability mass function on `Scenario` induced by
  independent Bernoulli shot attempts with success probabilities `p₁` and `p₂`.
- `Papers.arxiv_2201_06560.turnStepPMF`, `Papers.arxiv_2201_06560.turnKernel`,
  `Papers.arxiv_2201_06560.turnDist`: Markov transition kernel and `n`-step state distribution
  for a turn of Player One.
- `Papers.arxiv_2201_06560.turnScoreProb`: limiting absorption probability that Player One
  scores a point on their turn.
- `Papers.arxiv_2201_06560.trScoreProb`, `Papers.arxiv_2201_06560.prScoreProb`: closed-form
  scoring probabilities `A(p₁, p₂) = p₁(1 - p₂) / (1 - p₁ p₂)` and `B(p₁, p₂) = p₁(1 - p₂)`.
- `Papers.arxiv_2201_06560.trScoreProbEqual`, `Papers.arxiv_2201_06560.prScoreProbEqual`:
  equal-player specializations `A(p)` and `B(p)`.

## Source correspondence

- `horse.tex` (`arXiv:2201.06560`), Section "The Game of Horse"
  (lines 86–127): scenarios S1, S2, S3, Traditional Rules (TR), and Pops Rules (PR).
- `horse.tex`, Section "Q1: The Probability of Scoring a Point"
  (lines 128–173): scenario probabilities `1 - p`, `p(1 - p)`, `p^2`, `B(p) = p(1 - p)`,
  renewal identity `A(p) = p(1 - p) + p^2 A(p)`, `A(p) = p / (1 + p)`, and `A(p) ≥ B(p)`.
- `horse.tex`, Section "Q2: The Optimal Success Probability p"
  (lines 196–198): non-terminating turn at `p = 1` under TR.
- `horse.tex`, Section "Unequal Players" (lines 223–262):
  scenario probabilities `1 - p₁`, `p₁(1 - p₂)`, `p₁ p₂`, `B(p₁, p₂) = p₁(1 - p₂)`,
  `A(p₁, p₂) = p₁(1 - p₂) / (1 - p₁ p₂)`, monotonicity in `p₁, p₂`, and `A(p₁, p₂) ≥ B(p₁, p₂)`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2201_06560

open MeasureTheory ProbabilityTheory Filter Topology

public section

/-- The two rulesets for the game of Horse compared in the paper: Traditional Rules (TR), where
Player One's turn continues after both players make a shot (`S3`), and Pops Rules (PR), where
Player One's turn ends immediately after `S3`. -/
inductive Rule : Type
  | traditional
  | pops
  deriving DecidableEq, Repr

attribute [nolint defsWithUnderscore] instDecidableEqRule instReprRule instReprRule.repr

@[nolint defsWithUnderscore]
instance : Fintype Rule where
  elems := {.traditional, .pops}
  complete r := by cases r <;> simp

instance : Countable Rule := Finite.to_countable

/-- The three scenarios for a single shot pair on Player One's turn:
- `s1`: Player One misses the shot.
- `s2`: Player One makes the shot and Player Two misses.
- `s3`: Both Player One and Player Two make the shot. -/
inductive Scenario : Type
  | s1
  | s2
  | s3
  deriving DecidableEq, Repr

attribute [nolint defsWithUnderscore] instDecidableEqScenario instReprScenario
attribute [nolint defsWithUnderscore] instReprScenario.repr

@[nolint defsWithUnderscore]
instance : Fintype Scenario where
  elems := {.s1, .s2, .s3}
  complete s := by cases s <;> simp

instance : Countable Scenario := Finite.to_countable

/-- States of the Markov chain describing a single turn of Player One:
- `active`: the turn is still in progress before any point is scored or turn ends.
- `scoredPoint`: Player One has scored a point on this turn (absorbing state).
- `turnEnded`: Player One's turn has ended without scoring a point (absorbing state). -/
inductive TurnState : Type
  | active
  | scoredPoint
  | turnEnded
  deriving DecidableEq, Repr

attribute [nolint defsWithUnderscore] instDecidableEqTurnState instReprTurnState
attribute [nolint defsWithUnderscore] instReprTurnState.repr

@[nolint defsWithUnderscore]
instance : Fintype TurnState where
  elems := {.active, .scoredPoint, .turnEnded}
  complete s := by cases s <;> simp

instance : Countable TurnState := Finite.to_countable

@[nolint defsWithUnderscore]
noncomputable instance : MeasurableSpace TurnState := ⊤

/-- Discrete classification of two independent shot outcomes (`true` = made, `false` = missed)
into the three scenarios `S1`, `S2`, `S3`. -/
@[nolint defsWithUnderscore]
def classifyShots : Bool → Bool → Scenario
  | false, _ => .s1
  | true, false => .s2
  | true, true => .s3

@[simp]
theorem classifyShots_false (b₂ : Bool) : classifyShots false b₂ = .s1 := by rfl

@[simp]
theorem classifyShots_true_false : classifyShots true false = .s2 := by rfl

@[simp]
theorem classifyShots_true_true : classifyShots true true = .s3 := by rfl

private lemma sum_bool_prod (f : Bool × Bool → ENNReal) :
    ∑ b : Bool × Bool, f b =
      f (false, false) + f (false, true) + f (true, false) + f (true, true) := by
  have huniv : (Finset.univ : Finset (Bool × Bool)) =
      {(false, false), (false, true), (true, false), (true, true)} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- Joint distribution on `Bool × Bool` of two independent shot attempts where Player One succeeds
with probability `p₁ ∈ [0, 1]` and Player Two succeeds with probability `p₂ ∈ [0, 1]`. -/
@[nolint defsWithUnderscore]
noncomputable def independentShotsPMF (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) : PMF (Bool × Bool) :=
  PMF.ofFintype
    (fun b : Bool × Bool ↦
      ENNReal.ofReal ((if b.1 then p₁ else 1 - p₁) * (if b.2 then p₂ else 1 - p₂)))
    (by
      rw [sum_bool_prod]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h00 : 0 ≤ (1 - p₁) * (1 - p₂) :=
        mul_nonneg (sub_nonneg.mpr hp₁.2) (sub_nonneg.mpr hp₂.2)
      have h01 : 0 ≤ (1 - p₁) * p₂ := mul_nonneg (sub_nonneg.mpr hp₁.2) hp₂.1
      have h10 : 0 ≤ p₁ * (1 - p₂) := mul_nonneg hp₁.1 (sub_nonneg.mpr hp₂.2)
      have h11 : 0 ≤ p₁ * p₂ := mul_nonneg hp₁.1 hp₂.1
      rw [← ENNReal.ofReal_add h00 h01, ← ENNReal.ofReal_add (add_nonneg h00 h01) h10,
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg h00 h01) h10) h11]
      ring_nf
      exact ENNReal.ofReal_one)

/-- Probability mass function on `Scenario` induced by independent shot attempts where Player One
succeeds with probability `p₁ ∈ [0, 1]` and Player Two succeeds with probability `p₂ ∈ [0, 1]`. -/
@[nolint defsWithUnderscore]
noncomputable def shotPairPMF (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) : PMF Scenario :=
  (independentShotsPMF p₁ p₂ hp₁ hp₂).map (fun b ↦ classifyShots b.1 b.2)

theorem shotPairPMF_def (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) :
    shotPairPMF p₁ p₂ hp₁ hp₂ =
      (independentShotsPMF p₁ p₂ hp₁ hp₂).map (fun b ↦ classifyShots b.1 b.2) := by rfl

@[simp]
theorem shotPairPMF_apply_s1 (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) :
    shotPairPMF p₁ p₂ hp₁ hp₂ .s1 = ENNReal.ofReal (1 - p₁) := by
  simp only [shotPairPMF_def, PMF.map_apply, independentShotsPMF, PMF.ofFintype_apply]
  rw [tsum_fintype]
  have huniv : (Finset.univ : Finset (Bool × Bool)) =
      {(false, false), (false, true), (true, false), (true, true)} := by decide
  rw [huniv]
  simp only [Finset.mem_insert, Prod.mk.injEq, and_self, and_false, Finset.mem_singleton,
    false_and, or_self, not_false_eq_true, Finset.sum_insert, classifyShots_false, ↓reduceIte,
    Bool.false_eq, classifyShots_true_false, reduceCtorEq, Finset.sum_singleton,
    classifyShots_true_true, add_zero]
  rw [← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hp₁.2) (sub_nonneg.mpr hp₂.2))
    (mul_nonneg (sub_nonneg.mpr hp₁.2) hp₂.1)]
  ring_nf

@[simp]
theorem shotPairPMF_apply_s2 (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) :
    shotPairPMF p₁ p₂ hp₁ hp₂ .s2 = ENNReal.ofReal (p₁ * (1 - p₂)) := by
  simp only [shotPairPMF_def, PMF.map_apply, independentShotsPMF, PMF.ofFintype_apply]
  rw [tsum_fintype]
  have huniv : (Finset.univ : Finset (Bool × Bool)) =
      {(false, false), (false, true), (true, false), (true, true)} := by decide
  rw [huniv]
  simp

@[simp]
theorem shotPairPMF_apply_s3 (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) :
    shotPairPMF p₁ p₂ hp₁ hp₂ .s3 = ENNReal.ofReal (p₁ * p₂) := by
  simp only [shotPairPMF_def, PMF.map_apply, independentShotsPMF, PMF.ofFintype_apply]
  rw [tsum_fintype]
  have huniv : (Finset.univ : Finset (Bool × Bool)) =
      {(false, false), (false, true), (true, false), (true, true)} := by decide
  rw [huniv]
  simp

/-- Real-valued probability of scenario `S1` (`1 - p₁`). -/
theorem shotPairPMF_real_s1 (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) :
    (shotPairPMF p₁ p₂ hp₁ hp₂ .s1).toReal = 1 - p₁ := by
  simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hp₁.2)]

/-- Real-valued probability of scenario `S2` (`p₁ (1 - p₂)`). -/
theorem shotPairPMF_real_s2 (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) :
    (shotPairPMF p₁ p₂ hp₁ hp₂ .s2).toReal = p₁ * (1 - p₂) := by
  simp [ENNReal.toReal_ofReal (mul_nonneg hp₁.1 (sub_nonneg.mpr hp₂.2))]

/-- Real-valued probability of scenario `S3` (`p₁ p₂`). -/
theorem shotPairPMF_real_s3 (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) :
    (shotPairPMF p₁ p₂ hp₁ hp₂ .s3).toReal = p₁ * p₂ := by
  simp [ENNReal.toReal_ofReal (mul_nonneg hp₁.1 hp₂.1)]

/-- The three scenario probabilities sum to `1`. -/
theorem shotPairPMF_real_sum (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) :
    (shotPairPMF p₁ p₂ hp₁ hp₂ .s1).toReal + (shotPairPMF p₁ p₂ hp₁ hp₂ .s2).toReal +
      (shotPairPMF p₁ p₂ hp₁ hp₂ .s3).toReal = 1 := by
  rw [shotPairPMF_real_s1, shotPairPMF_real_s2, shotPairPMF_real_s3]
  ring

/-- Next turn state after a shot scenario under `rule`. -/
@[nolint defsWithUnderscore]
def nextTurnState (rule : Rule) : Scenario → TurnState
  | .s1 => .turnEnded
  | .s2 => .scoredPoint
  | .s3 => match rule with
    | .traditional => .active
    | .pops => .turnEnded

@[simp]
theorem nextTurnState_s1 (rule : Rule) : nextTurnState rule .s1 = .turnEnded := by rfl

@[simp]
theorem nextTurnState_s2 (rule : Rule) : nextTurnState rule .s2 = .scoredPoint := by rfl

@[simp]
theorem nextTurnState_s3_traditional : nextTurnState .traditional .s3 = .active := by rfl

@[simp]
theorem nextTurnState_s3_pops : nextTurnState .pops .s3 = .turnEnded := by rfl

/-- One-step transition PMF on `TurnState` under `rule` with shot probabilities `p₁, p₂`. -/
@[nolint defsWithUnderscore]
noncomputable def turnStepPMF (rule : Rule) (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) : TurnState → PMF TurnState
  | .active => (shotPairPMF p₁ p₂ hp₁ hp₂).map (nextTurnState rule)
  | .scoredPoint => PMF.pure .scoredPoint
  | .turnEnded => PMF.pure .turnEnded

theorem turnStepPMF_def (rule : Rule) (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (s : TurnState) :
    turnStepPMF rule p₁ p₂ hp₁ hp₂ s = match s with
      | .active => (shotPairPMF p₁ p₂ hp₁ hp₂).map (nextTurnState rule)
      | .scoredPoint => PMF.pure .scoredPoint
      | .turnEnded => PMF.pure .turnEnded := by
  cases s <;> rfl

@[simp]
theorem turnStepPMF_scoredPoint (rule : Rule) (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) :
    turnStepPMF rule p₁ p₂ hp₁ hp₂ .scoredPoint = PMF.pure .scoredPoint := by rfl

@[simp]
theorem turnStepPMF_turnEnded (rule : Rule) (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) :
    turnStepPMF rule p₁ p₂ hp₁ hp₂ .turnEnded = PMF.pure .turnEnded := by rfl

@[simp]
theorem turnStepPMF_active_scoredPoint (rule : Rule) (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) :
    turnStepPMF rule p₁ p₂ hp₁ hp₂ .active .scoredPoint = ENNReal.ofReal (p₁ * (1 - p₂)) := by
  simp only [turnStepPMF, PMF.map_apply]
  rw [tsum_fintype]
  have huniv : (Finset.univ : Finset Scenario) = {.s1, .s2, .s3} := by decide
  rw [huniv]
  cases rule <;> simp

@[simp]
theorem turnStepPMF_active_active_traditional (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) :
    turnStepPMF .traditional p₁ p₂ hp₁ hp₂ .active .active = ENNReal.ofReal (p₁ * p₂) := by
  simp only [turnStepPMF, PMF.map_apply]
  rw [tsum_fintype]
  have huniv : (Finset.univ : Finset Scenario) = {.s1, .s2, .s3} := by decide
  rw [huniv]
  simp

@[simp]
theorem turnStepPMF_active_active_pops (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) :
    turnStepPMF .pops p₁ p₂ hp₁ hp₂ .active .active = 0 := by
  simp only [turnStepPMF, PMF.map_apply]
  rw [tsum_fintype]
  have huniv : (Finset.univ : Finset Scenario) = {.s1, .s2, .s3} := by decide
  rw [huniv]
  simp

/-- Markov transition kernel for a single turn of Player One under `rule`. -/
@[nolint defsWithUnderscore]
noncomputable def turnKernel (rule : Rule) (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) : Kernel TurnState TurnState :=
  Kernel.ofPMF (turnStepPMF rule p₁ p₂ hp₁ hp₂)

/-- `n`-step distribution on `TurnState` starting from `active` under `rule`. -/
@[nolint defsWithUnderscore]
noncomputable def turnDist (rule : Rule) (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) : ℕ → PMF TurnState
  | 0 => PMF.pure .active
  | n + 1 => (turnDist rule p₁ p₂ hp₁ hp₂ n).bind (turnStepPMF rule p₁ p₂ hp₁ hp₂)

@[simp]
theorem turnDist_zero (rule : Rule) (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) :
    turnDist rule p₁ p₂ hp₁ hp₂ 0 = PMF.pure .active := by rfl

@[simp]
theorem turnDist_succ (rule : Rule) (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    turnDist rule p₁ p₂ hp₁ hp₂ (n + 1) =
      (turnDist rule p₁ p₂ hp₁ hp₂ n).bind (turnStepPMF rule p₁ p₂ hp₁ hp₂) := by rfl

/-- The `n`-step kernel `(turnKernel rule p₁ p₂ hp₁ hp₂) ^ n` evaluated at `active` agrees with
`turnDist rule p₁ p₂ hp₁ hp₂ n`. -/
theorem turnKernel_pow_active (rule : Rule) (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    ((turnKernel rule p₁ p₂ hp₁ hp₂) ^ n) .active = (turnDist rule p₁ p₂ hp₁ hp₂ n).toMeasure := by
  induction n with
  | zero =>
    rw [pow_zero, turnDist_zero, PMF.toMeasure_pure]
    rfl
  | succ n ih =>
    rw [Nat.add_comm n 1, Kernel.pow_add, pow_one, Kernel.comp_apply, ih, turnKernel,
      ← PMF.toMeasure_bind, Nat.add_comm 1 n, turnDist_succ]

/-- Limiting absorption probability that Player One scores a point on their turn under `rule`. -/
@[nolint defsWithUnderscore]
noncomputable def turnScoreProb (rule : Rule) (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) : ℝ :=
  (⨆ n : ℕ, turnDist rule p₁ p₂ hp₁ hp₂ n .scoredPoint).toReal

theorem turnScoreProb_def (rule : Rule) (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) :
    turnScoreProb rule p₁ p₂ hp₁ hp₂ =
      (⨆ n : ℕ, turnDist rule p₁ p₂ hp₁ hp₂ n .scoredPoint).toReal := by rfl

private lemma turnDist_apply_succ (rule : Rule) (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (y : TurnState) :
    turnDist rule p₁ p₂ hp₁ hp₂ (n + 1) y =
      ∑ x : TurnState, turnDist rule p₁ p₂ hp₁ hp₂ n x * turnStepPMF rule p₁ p₂ hp₁ hp₂ x y := by
  rw [turnDist_succ, PMF.bind_apply, tsum_fintype]

private lemma turnDist_pops_step (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    turnDist .pops p₁ p₂ hp₁ hp₂ (n + 1) .active = 0 ∧
      turnDist .pops p₁ p₂ hp₁ hp₂ (n + 1) .scoredPoint = ENNReal.ofReal (p₁ * (1 - p₂)) := by
  have huniv : (Finset.univ : Finset TurnState) = {.active, .scoredPoint, .turnEnded} := by
    decide
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [turnDist_apply_succ, huniv]
      simp
    · rw [turnDist_apply_succ, huniv]
      simp
  | succ n ih =>
    rcases ih with ⟨hact, hsc⟩
    refine ⟨?_, ?_⟩
    · rw [turnDist_apply_succ, huniv]
      simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_singleton, or_self, not_false_eq_true,
        Finset.sum_insert, turnStepPMF_active_active_pops, turnStepPMF_scoredPoint,
        PMF.pure_apply, ↓reduceIte, Finset.sum_singleton, turnStepPMF_turnEnded, mul_zero,
        add_zero, hact]
    · rw [turnDist_apply_succ, huniv]
      simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_singleton, or_self, not_false_eq_true,
        Finset.sum_insert, turnStepPMF_active_scoredPoint, turnStepPMF_scoredPoint,
        PMF.pure_apply, ↓reduceIte, mul_one, Finset.sum_singleton, turnStepPMF_turnEnded,
        mul_zero, add_zero, hact, zero_mul, zero_add, hsc]

/-- Under Pops Rules (PR), the probability of Player One scoring a point on their turn equals
`p₁ (1 - p₂)`. -/
theorem turnScoreProb_pops (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) :
    turnScoreProb .pops p₁ p₂ hp₁ hp₂ = p₁ * (1 - p₂) := by
  rw [turnScoreProb_def]
  have hsup : (⨆ n : ℕ, turnDist .pops p₁ p₂ hp₁ hp₂ n .scoredPoint) =
      ENNReal.ofReal (p₁ * (1 - p₂)) := by
    refine le_antisymm (iSup_le fun n ↦ ?_) ?_
    · cases n with
      | zero => simp
      | succ n => exact (turnDist_pops_step p₁ p₂ hp₁ hp₂ n).2.le
    · exact le_iSup_of_le 1 (turnDist_pops_step p₁ p₂ hp₁ hp₂ 0).2.ge
  rw [hsup, ENNReal.toReal_ofReal (mul_nonneg hp₁.1 (sub_nonneg.mpr hp₂.2))]

private lemma turnDist_traditional_step (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    turnDist .traditional p₁ p₂ hp₁ hp₂ n .active = ENNReal.ofReal ((p₁ * p₂) ^ n) ∧
      turnDist .traditional p₁ p₂ hp₁ hp₂ n .scoredPoint =
        ENNReal.ofReal (∑ k ∈ Finset.range n, (p₁ * p₂) ^ k * (p₁ * (1 - p₂))) := by
  have hprod_nn : 0 ≤ p₁ * p₂ := mul_nonneg hp₁.1 hp₂.1
  have hsc_nn : 0 ≤ p₁ * (1 - p₂) := mul_nonneg hp₁.1 (sub_nonneg.mpr hp₂.2)
  have huniv : (Finset.univ : Finset TurnState) = {.active, .scoredPoint, .turnEnded} := by
    decide
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rcases ih with ⟨hact, hsc⟩
    refine ⟨?_, ?_⟩
    · rw [turnDist_apply_succ, huniv]
      simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_singleton, or_self, not_false_eq_true,
        Finset.sum_insert, turnStepPMF_active_active_traditional, turnStepPMF_scoredPoint,
        PMF.pure_apply, ↓reduceIte, mul_zero, Finset.sum_singleton, turnStepPMF_turnEnded,
        add_zero, hact]
      rw [← ENNReal.ofReal_mul (pow_nonneg hprod_nn n), pow_succ]
    · rw [turnDist_apply_succ, huniv]
      simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_singleton, or_self, not_false_eq_true,
        Finset.sum_insert, turnStepPMF_active_scoredPoint, turnStepPMF_scoredPoint,
        PMF.pure_apply, ↓reduceIte, mul_one, Finset.sum_singleton, turnStepPMF_turnEnded,
        mul_zero, add_zero, hact, hsc]
      rw [← ENNReal.ofReal_mul (pow_nonneg hprod_nn n),
        ← ENNReal.ofReal_add (mul_nonneg (pow_nonneg hprod_nn n) hsc_nn)
          (Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hprod_nn k) hsc_nn),
        Finset.sum_range_succ, add_comm]

/-- Under Traditional Rules (TR), when `p₁ p₂ < 1`, the probability of Player One scoring a point
on their turn equals `p₁ (1 - p₂) / (1 - p₁ p₂)`. -/
theorem turnScoreProb_traditional (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (hlt : p₁ * p₂ < 1) :
    turnScoreProb .traditional p₁ p₂ hp₁ hp₂ = p₁ * (1 - p₂) / (1 - p₁ * p₂) := by
  have hprod_nn : 0 ≤ p₁ * p₂ := mul_nonneg hp₁.1 hp₂.1
  have hsc_nn : 0 ≤ p₁ * (1 - p₂) := mul_nonneg hp₁.1 (sub_nonneg.mpr hp₂.2)
  have hgeom : HasSum (fun k : ℕ ↦ (p₁ * p₂) ^ k * (p₁ * (1 - p₂)))
      (p₁ * (1 - p₂) / (1 - p₁ * p₂)) := by
    simpa [div_eq_mul_inv, mul_comm] using
      (hasSum_geometric_of_lt_one hprod_nn hlt).mul_right (p₁ * (1 - p₂))
  have htend : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (p₁ * p₂) ^ k * (p₁ * (1 - p₂)))
      atTop (nhds (p₁ * (1 - p₂) / (1 - p₁ * p₂))) := hgeom.tendsto_sum_nat
  have hmono_enn : Monotone (fun n : ℕ ↦
      ENNReal.ofReal (∑ k ∈ Finset.range n, (p₁ * p₂) ^ k * (p₁ * (1 - p₂)))) := by
    intro m n hmn
    exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
      (fun k _ _ ↦ mul_nonneg (pow_nonneg hprod_nn k) hsc_nn))
  have htend_enn : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (∑ k ∈ Finset.range n, (p₁ * p₂) ^ k * (p₁ * (1 - p₂))))
      atTop (nhds (ENNReal.ofReal (p₁ * (1 - p₂) / (1 - p₁ * p₂)))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp htend
  have hsup_enn : (⨆ n : ℕ, ENNReal.ofReal
      (∑ k ∈ Finset.range n, (p₁ * p₂) ^ k * (p₁ * (1 - p₂)))) =
      ENNReal.ofReal (p₁ * (1 - p₂) / (1 - p₁ * p₂)) :=
    tendsto_nhds_unique (tendsto_atTop_iSup hmono_enn) htend_enn
  rw [turnScoreProb_def]
  simp_rw [(turnDist_traditional_step p₁ p₂ hp₁ hp₂ _).2]
  rw [hsup_enn, ENNReal.toReal_ofReal (div_nonneg hsc_nn (sub_nonneg.mpr hlt.le))]

/-- Renewal / turn-restart equation for Traditional Rules (`horse.tex`, lines 157 and 249):
`A(p₁, p₂) = P(S₂) + P(S₃) A(p₁, p₂)`. -/
theorem turnScoreProb_traditional_renewal (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (hlt : p₁ * p₂ < 1) :
    turnScoreProb .traditional p₁ p₂ hp₁ hp₂ =
      (shotPairPMF p₁ p₂ hp₁ hp₂ .s2).toReal +
        (shotPairPMF p₁ p₂ hp₁ hp₂ .s3).toReal *
          turnScoreProb .traditional p₁ p₂ hp₁ hp₂ := by
  rw [turnScoreProb_traditional p₁ p₂ hp₁ hp₂ hlt, shotPairPMF_real_s2, shotPairPMF_real_s3]
  have hne : 1 - p₁ * p₂ ≠ 0 := sub_ne_zero.mpr hlt.ne'
  field_simp [hne]
  ring

/-- At `p₁ = 1, p₂ = 1`, a turn under Traditional Rules stays in `active` with probability `1`
at every step `n` and has scoring probability `0` (`horse.tex`, lines 196–198). -/
theorem turnDist_traditional_one_never_ends :
    (∀ n : ℕ, turnDist .traditional 1 1 ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩ n .active = 1) ∧
      turnScoreProb .traditional 1 1 ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩ = 0 := by
  have hp : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨fun n ↦ ?_, ?_⟩
  · simpa using (turnDist_traditional_step 1 1 hp hp n).1
  · change (⨆ n : ℕ, turnDist .traditional 1 1 hp hp n .scoredPoint).toReal = 0
    have hzero : (fun n : ℕ ↦ turnDist .traditional 1 1 hp hp n .scoredPoint) = fun _ ↦ 0 :=
      funext fun n ↦ by simpa using (turnDist_traditional_step 1 1 hp hp n).2
    rw [hzero]
    simp

/-- Closed-form probability `A(p₁, p₂) = p₁(1 - p₂) / (1 - p₁ p₂)` that Player One scores a point
on their turn under Traditional Rules (TR). -/
@[nolint defsWithUnderscore]
noncomputable def trScoreProb (p₁ p₂ : ℝ) : ℝ :=
  p₁ * (1 - p₂) / (1 - p₁ * p₂)

theorem trScoreProb_def (p₁ p₂ : ℝ) :
    trScoreProb p₁ p₂ = p₁ * (1 - p₂) / (1 - p₁ * p₂) := by rfl

/-- Closed-form probability `B(p₁, p₂) = p₁(1 - p₂)` that Player One scores a point on their turn
under Pops Rules (PR). -/
@[nolint defsWithUnderscore]
def prScoreProb (p₁ p₂ : ℝ) : ℝ :=
  p₁ * (1 - p₂)

theorem prScoreProb_def (p₁ p₂ : ℝ) :
    prScoreProb p₁ p₂ = p₁ * (1 - p₂) := by rfl

/-- Equal-player specialization `A(p) = A(p, p)` under Traditional Rules. -/
@[nolint defsWithUnderscore]
noncomputable def trScoreProbEqual (p : ℝ) : ℝ :=
  trScoreProb p p

theorem trScoreProbEqual_def (p : ℝ) :
    trScoreProbEqual p = trScoreProb p p := by rfl

/-- Equal-player specialization `B(p) = B(p, p)` under Pops Rules. -/
@[nolint defsWithUnderscore]
def prScoreProbEqual (p : ℝ) : ℝ :=
  prScoreProb p p

theorem prScoreProbEqual_def (p : ℝ) :
    prScoreProbEqual p = prScoreProb p p := by rfl

private lemma unit_prod_lt_one {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb1 : b ≤ 1) :
    a * b < 1 := by
  nlinarith

/-- On `(0, 1)²`, `turnScoreProb .traditional` agrees with `trScoreProb`. -/
theorem turnScoreProb_traditional_eq_trScoreProb {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Set.Ioo (0 : ℝ) 1) (hp₂ : p₂ ∈ Set.Ioo (0 : ℝ) 1) :
    turnScoreProb .traditional p₁ p₂ ⟨hp₁.1.le, hp₁.2.le⟩ ⟨hp₂.1.le, hp₂.2.le⟩ =
      trScoreProb p₁ p₂ :=
  turnScoreProb_traditional p₁ p₂ ⟨hp₁.1.le, hp₁.2.le⟩ ⟨hp₂.1.le, hp₂.2.le⟩
    (unit_prod_lt_one hp₁.1.le hp₁.2 hp₂.2.le)

/-- On `(0, 1)²`, `turnScoreProb .pops` agrees with `prScoreProb`. -/
theorem turnScoreProb_pops_eq_prScoreProb {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Set.Ioo (0 : ℝ) 1) (hp₂ : p₂ ∈ Set.Ioo (0 : ℝ) 1) :
    turnScoreProb .pops p₁ p₂ ⟨hp₁.1.le, hp₁.2.le⟩ ⟨hp₂.1.le, hp₂.2.le⟩ =
      prScoreProb p₁ p₂ :=
  turnScoreProb_pops p₁ p₂ ⟨hp₁.1.le, hp₁.2.le⟩ ⟨hp₂.1.le, hp₂.2.le⟩

/-- Simplified equal-player formula `A(p) = p / (1 + p)` for `p ≠ 1` (`horse.tex`, line 165). -/
theorem trScoreProbEqual_eq {p : ℝ} (hp : p ≠ 1) :
    trScoreProbEqual p = p / (1 + p) := by
  rw [trScoreProbEqual_def, trScoreProb_def]
  have h1 : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm
  have h2 : 1 - p * p = (1 - p) * (1 + p) := by ring
  have hnum : p * (1 - p) = (1 - p) * p := mul_comm _ _
  rw [h2, hnum, mul_div_mul_left _ _ h1]

/-- Equal-player formula `B(p) = p(1 - p)` (`horse.tex`, line 153). -/
theorem prScoreProbEqual_eq (p : ℝ) :
    prScoreProbEqual p = p * (1 - p) := by rfl

/-- For `p₁, p₂ ∈ (0, 1)`, Player One's scoring probability is strictly higher under Traditional
Rules than under Pops Rules (`horse.tex`, line 261). -/
theorem prScoreProb_lt_trScoreProb {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Set.Ioo (0 : ℝ) 1) (hp₂ : p₂ ∈ Set.Ioo (0 : ℝ) 1) :
    prScoreProb p₁ p₂ < trScoreProb p₁ p₂ := by
  rw [prScoreProb_def, trScoreProb_def]
  have hprod : p₁ * p₂ < 1 := unit_prod_lt_one hp₁.1.le hp₁.2 hp₂.2.le
  have hden : 0 < 1 - p₁ * p₂ := sub_pos.mpr hprod
  rw [lt_div_iff₀ hden]
  have hnum : 0 < p₁ * (1 - p₂) := mul_pos hp₁.1 (sub_pos.mpr hp₂.2)
  nlinarith [mul_pos hp₁.1 hp₂.1]

/-- Equal-player dominance `B(p) < A(p)` for `p ∈ (0, 1)` (`horse.tex`, lines 170–172). -/
theorem prScoreProbEqual_lt_trScoreProbEqual {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    prScoreProbEqual p < trScoreProbEqual p :=
  prScoreProb_lt_trScoreProb hp hp

/-- `A(p₁, p₂)` is strictly increasing in `p₁` for fixed `p₂ ∈ (0, 1)` (`horse.tex`, line 260). -/
theorem trScoreProb_strictMono_left {p₂ : ℝ} (hp₂ : p₂ ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMonoOn (fun p₁ ↦ trScoreProb p₁ p₂) (Set.Ioo 0 1) := by
  intro a ha b hb hab
  simp only [trScoreProb_def]
  have hda : 0 < 1 - a * p₂ := sub_pos.mpr (unit_prod_lt_one ha.1.le ha.2 hp₂.2.le)
  have hdb : 0 < 1 - b * p₂ := sub_pos.mpr (unit_prod_lt_one hb.1.le hb.2 hp₂.2.le)
  rw [div_lt_div_iff₀ hda hdb]
  have h2 : 0 < 1 - p₂ := sub_pos.mpr hp₂.2
  nlinarith

/-- `A(p₁, p₂)` is strictly decreasing in `p₂` for fixed `p₁ ∈ (0, 1)` (`horse.tex`, line 260). -/
theorem trScoreProb_strictAnti_right {p₁ : ℝ} (hp₁ : p₁ ∈ Set.Ioo (0 : ℝ) 1) :
    StrictAntiOn (fun p₂ ↦ trScoreProb p₁ p₂) (Set.Ioo 0 1) := by
  intro a ha b hb hab
  simp only [trScoreProb_def]
  have hda : 0 < 1 - p₁ * a := sub_pos.mpr (unit_prod_lt_one hp₁.1.le hp₁.2 ha.2.le)
  have hdb : 0 < 1 - p₁ * b := sub_pos.mpr (unit_prod_lt_one hp₁.1.le hp₁.2 hb.2.le)
  rw [div_lt_div_iff₀ hdb hda]
  have h1 : 0 < p₁ := hp₁.1
  have h1' : 0 < 1 - p₁ := sub_pos.mpr hp₁.2
  have hab' : 0 < b - a := sub_pos.mpr hab
  nlinarith [mul_pos h1 hab', mul_pos h1' hab']

/-- `B(p₁, p₂)` is strictly increasing in `p₁` for fixed `p₂ ∈ (0, 1)` (`horse.tex`, line 260). -/
theorem prScoreProb_strictMono_left {p₂ : ℝ} (hp₂ : p₂ ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMonoOn (fun p₁ ↦ prScoreProb p₁ p₂) (Set.Ioo 0 1) := by
  intro a _ b _ hab
  simp only [prScoreProb_def]
  exact mul_lt_mul_of_pos_right hab (sub_pos.mpr hp₂.2)

/-- `B(p₁, p₂)` is strictly decreasing in `p₂` for fixed `p₁ ∈ (0, 1)` (`horse.tex`, line 260). -/
theorem prScoreProb_strictAnti_right {p₁ : ℝ} (hp₁ : p₁ ∈ Set.Ioo (0 : ℝ) 1) :
    StrictAntiOn (fun p₂ ↦ prScoreProb p₁ p₂) (Set.Ioo 0 1) := by
  intro a _ b _ hab
  simp only [prScoreProb_def]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left hab 1) hp₁.1

end

end Papers.arxiv_2201_06560
