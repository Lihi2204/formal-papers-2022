module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zengjing Chen, Huaijin Liang, Wei Wang,
   Xiaodong Yan, "Long bet will lose: demystifying seemingly fair gambling via two-armed
   Futurity bandit", arXiv:2212.11766 (v1), https://arxiv.org/abs/2212.11766. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

/-!
# Definitions for the Two-Armed Futurity Bandit

This module defines the stochastic model, periodic and alternating strategy representations,
asymptotic Futurity award probabilities, profit factors, and sign-factorization primitives for
the two-armed Mills Futurity slot machine with consecutive-failure refund threshold $J = 2$.

## Main declarations

* `Papers.arxiv_2212_11766.Arm`: the two arms (`armA` and `armB`) of the slot machine.
* `Papers.arxiv_2212_11766.fairWinReward`, `Papers.arxiv_2212_11766.singleArmFuturityProb`,
  `Papers.arxiv_2212_11766.singleArmPlayerMeanRevenue`: single-arm fair reward
  $u(p) = (3 - 2p)/(2 - p)$, asymptotic Futurity award probability
  $p^\circ(p) = p(1 - p)^2 / (1 - (1 - p)^2)$, and player revenue $\mu^*(p, u)$.
* `Papers.arxiv_2212_11766.futurityGameMeasure`,
  `Papers.arxiv_2212_11766.randomStrategyMeasure`: canonical product probability measures on
  `ℕ → Bool` and `ℕ → Arm × Bool` for deterministic and i.i.d. random arm schedules.
* `Papers.arxiv_2212_11766.failurePointer`, `Papers.arxiv_2212_11766.futurityAwardEvent`,
  `Papers.arxiv_2212_11766.coupPlayerPayout`, `Papers.arxiv_2212_11766.coupCasinoProfit`:
  consecutive-failure counter with reset at $J = 2$ and per-coup payoffs on sample paths.
* `Papers.arxiv_2212_11766.patternFuturityProb`,
  `Papers.arxiv_2212_11766.patternCasinoProfit`: periodic-strategy asymptotic Futurity award
  rate $p^\circ_D$ and casino asymptotic profit expectation $R_D$.
* `Papers.arxiv_2212_11766.alternatingPattern`, `Papers.arxiv_2212_11766.swappedLastPattern`,
  `Papers.arxiv_2212_11766.blockTerm`, `Papers.arxiv_2212_11766.structureFactorQ`,
  `Papers.arxiv_2212_11766.parameterFactorS`: alternating run-length strategies
  $D(\boldsymbol{a}(h, r, s))$, block-swapped strategies $D'$, periodic signed powers $b_i$,
  structure factor $Q$, and parameter factor $S$.
* `Papers.arxiv_2212_11766.xiFactor`, `Papers.arxiv_2212_11766.negBlockCount`,
  `Papers.arxiv_2212_11766.negBlockIndex`, `Papers.arxiv_2212_11766.etaFactor`,
  `Papers.arxiv_2212_11766.IsMinimalBalancedNegPair`: negative-block enumeration $c_k$,
  adjacent product factors $\xi$ and $\eta$, and minimal balanced parity-excursion pairs.

## Source correspondence

* `arXiv:2212.11766v1`, Section "Results" and
  Section "Method" (, , `reconstruction.tex:250-293, 623-769`).

## Formalization Notes

* In `reconstruction.tex:629` and `reconstruction.tex:291`, the displayed differences reverse the
  sign between player net expectation and casino profit expectation; both the true casino profit
  (`patternCasinoProfit`, `randomStrategyCasinoProfit`) and the literal reversed expressions
  (`literalPeriodicProfitFormula`, `literalRandomStrategyFormula`) are defined here so downstream
  modules can verify both the positive casino profit and the sign discrepancy.
* In `reconstruction.tex:715-721`, the minimality condition for negative-endpoint
  factorizations is repaired via `IsMinimalBalancedNegPair`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2212_11766

open MeasureTheory ProbabilityTheory
open scoped unitInterval

/-- The two arms $A$ and $B$ of the two-armed Futurity slot machine. -/
inductive Arm : Type
  /-- Left arm $A$ of the two-armed Futurity bandit. -/
  | armA
  /-- Right arm $B$ of the two-armed Futurity bandit. -/
  | armB
  deriving DecidableEq, Repr

/-- Canonical default arm (`armA`). -/
instance instInhabitedArm : Inhabited Arm := ⟨Arm.armA⟩

/-- Finite enumeration of the two arms `{armA, armB}`. -/
instance instFintypeArm : Fintype Arm where
  elems := {Arm.armA, Arm.armB}
  complete x := by cases x <;> simp

/-- Discrete measurable space structure on the two-element type `Arm`. -/
instance instMeasurableSpaceArm : MeasurableSpace Arm := ⊤

/-- Every subset of `Arm` is measurable. -/
instance instDiscreteMeasurableSpaceArm : DiscreteMeasurableSpace Arm := ⟨fun _ ↦ trivial⟩

/-- Single-coup winning probability $p_A$ or $p_B$ associated with a chosen arm. -/
def armWinProb (pA pB : ℝ) : Arm → ℝ
  | .armA => pA
  | .armB => pB

theorem armWinProb_def (pA pB : ℝ) (a : Arm) :
    armWinProb pA pB a = match a with | .armA => pA | .armB => pB := by rfl

@[simp]
theorem armWinProb_armA (pA pB : ℝ) : armWinProb pA pB .armA = pA := by rfl

@[simp]
theorem armWinProb_armB (pA pB : ℝ) : armWinProb pA pB .armB = pB := by rfl

/-- If both arm win probabilities lie in $[0, 1]$, then `armWinProb pA pB a` lies in $[0, 1]$. -/
theorem armWinProb_mem_Icc {pA pB : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (a : Arm) : armWinProb pA pB a ∈ Set.Icc (0 : ℝ) 1 := by
  cases a <;> assumption

/-- Single-coup failure probability $q_A = 1 - p_A$ or $q_B = 1 - p_B$ of an arm. -/
def armFailProb (pA pB : ℝ) (a : Arm) : ℝ :=
  1 - armWinProb pA pB a

theorem armFailProb_def (pA pB : ℝ) (a : Arm) :
    armFailProb pA pB a = 1 - armWinProb pA pB a := by rfl

@[simp]
theorem armFailProb_armA (pA pB : ℝ) : armFailProb pA pB .armA = 1 - pA := by rfl

@[simp]
theorem armFailProb_armB (pA pB : ℝ) : armFailProb pA pB .armB = 1 - pB := by rfl

/-- Single-coup winning payout $u_A$ or $u_B$ paid to the player upon a win on the chosen arm. -/
def armReward (uA uB : ℝ) : Arm → ℝ
  | .armA => uA
  | .armB => uB

theorem armReward_def (uA uB : ℝ) (a : Arm) :
    armReward uA uB a = match a with | .armA => uA | .armB => uB := by rfl

@[simp]
theorem armReward_armA (uA uB : ℝ) : armReward uA uB .armA = uA := by rfl

@[simp]
theorem armReward_armB (uA uB : ℝ) : armReward uA uB .armB = uB := by rfl

/-- Fair single-arm win payout $u(p) = (3 - 2p)/(2 - p)$ under Futurity threshold $J = 2$. -/
noncomputable def fairWinReward (p : ℝ) : ℝ :=
  (3 - 2 * p) / (2 - p)

theorem fairWinReward_def (p : ℝ) : fairWinReward p = (3 - 2 * p) / (2 - p) := by rfl

/-- Asymptotic Futurity award probability $p^\circ(p) = p(1 - p)^2 / (1 - (1 - p)^2)$ per coup
when playing a single arm with winning probability $p$ under threshold $J = 2$. -/
noncomputable def singleArmFuturityProb (p : ℝ) : ℝ :=
  p * (1 - p) ^ 2 / (1 - (1 - p) ^ 2)

theorem singleArmFuturityProb_def (p : ℝ) :
    singleArmFuturityProb p = p * (1 - p) ^ 2 / (1 - (1 - p) ^ 2) := by rfl

/-- Player's asymptotic expected revenue $\mu^*(p, u) = p u + 2 p^\circ(p)$ per coup on a single
arm with winning probability $p$ and win payout $u$. -/
noncomputable def singleArmPlayerMeanRevenue (p u : ℝ) : ℝ :=
  p * u + 2 * singleArmFuturityProb p

theorem singleArmPlayerMeanRevenue_def (p u : ℝ) :
    singleArmPlayerMeanRevenue p u = p * u + 2 * singleArmFuturityProb p := by rfl

/-- Auxiliary convex function $f(z) = 2 z^2 / (1 + z)$ governing expected Futurity refunds under
random arm mixing as a function of the failure probability $z = 1 - p$. -/
noncomputable def futurityConvexFun (z : ℝ) : ℝ :=
  2 * z ^ 2 / (1 + z)

theorem futurityConvexFun_def (z : ℝ) : futurityConvexFun z = 2 * z ^ 2 / (1 + z) := by rfl

/-- Bernoulli probability measure on `Bool` assigning probability $p \in [0, 1]$ to `true` (win)
and $1 - p$ to `false` (failure). -/
noncomputable def coupBernoulliMeasure (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : Measure Bool :=
  bernoulliMeasure true false ⟨p, hp⟩

theorem coupBernoulliMeasure_def (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    coupBernoulliMeasure p hp = bernoulliMeasure true false ⟨p, hp⟩ := by rfl

/-- Every single-coup Bernoulli outcome law is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureCoupBernoulli (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (coupBernoulliMeasure p hp) := by
  rw [coupBernoulliMeasure_def]
  infer_instance

/-- Canonical infinite-product probability measure on `ℕ → Bool` for the sequence of independent
win/loss outcomes under deterministic arm schedule `D : ℕ → Arm` and arm win probabilities
`pA, pB ∈ [0, 1]`. -/
noncomputable def futurityGameMeasure (D : ℕ → Arm) (pA pB : ℝ)
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hpB : pB ∈ Set.Icc (0 : ℝ) 1) : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun n ↦
    coupBernoulliMeasure (armWinProb pA pB (D n)) (armWinProb_mem_Icc hpA hpB (D n)))

theorem futurityGameMeasure_def (D : ℕ → Arm) (pA pB : ℝ)
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hpB : pB ∈ Set.Icc (0 : ℝ) 1) :
    futurityGameMeasure D pA pB hpA hpB =
      Measure.infinitePi (fun n ↦
        coupBernoulliMeasure (armWinProb pA pB (D n)) (armWinProb_mem_Icc hpA hpB (D n))) := by rfl

/-- The path law `futurityGameMeasure` is a probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureFuturityGame (D : ℕ → Arm) (pA pB : ℝ)
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hpB : pB ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (futurityGameMeasure D pA pB hpA hpB) := by
  rw [futurityGameMeasure_def]
  infer_instance

/-- Single-coup probability measure on `Arm × Bool` for a random mixed strategy selecting `armA`
with probability `pGamma` and `armB` with probability `1 - pGamma`, followed by an independent
arm-dependent Bernoulli win/loss outcome. -/
noncomputable def randomCoupMeasure (pGamma pA pB : ℝ)
    (hpG : pGamma ∈ Set.Icc (0 : ℝ) 1) (hpA : pA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) : Measure (Arm × Bool) :=
  ((coupBernoulliMeasure pGamma hpG).prod
    ((coupBernoulliMeasure pA hpA).prod (coupBernoulliMeasure pB hpB))).map
      (fun x : Bool × Bool × Bool ↦ if x.1 then (Arm.armA, x.2.1) else (Arm.armB, x.2.2))

theorem randomCoupMeasure_def (pGamma pA pB : ℝ)
    (hpG : pGamma ∈ Set.Icc (0 : ℝ) 1) (hpA : pA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) :
    randomCoupMeasure pGamma pA pB hpG hpA hpB =
      ((coupBernoulliMeasure pGamma hpG).prod
        ((coupBernoulliMeasure pA hpA).prod (coupBernoulliMeasure pB hpB))).map
          (fun x : Bool × Bool × Bool ↦
            if x.1 then (Arm.armA, x.2.1) else (Arm.armB, x.2.2)) := by rfl

/-- Every single-coup random-strategy law is a probability measure on `Arm × Bool`. -/
instance instIsProbabilityMeasureRandomCoup (pGamma pA pB : ℝ)
    (hpG : pGamma ∈ Set.Icc (0 : ℝ) 1) (hpA : pA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (randomCoupMeasure pGamma pA pB hpG hpA hpB) := by
  rw [randomCoupMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
    inferInstance

/-- Canonical infinite-product probability measure on `ℕ → Arm × Bool` for an i.i.d. random
mixing strategy choosing `armA` with probability `pGamma` at each coup. -/
noncomputable def randomStrategyMeasure (pGamma pA pB : ℝ)
    (hpG : pGamma ∈ Set.Icc (0 : ℝ) 1) (hpA : pA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) : Measure (ℕ → Arm × Bool) :=
  Measure.infinitePi (fun _ ↦ randomCoupMeasure pGamma pA pB hpG hpA hpB)

theorem randomStrategyMeasure_def (pGamma pA pB : ℝ)
    (hpG : pGamma ∈ Set.Icc (0 : ℝ) 1) (hpA : pA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) :
    randomStrategyMeasure pGamma pA pB hpG hpA hpB =
      Measure.infinitePi (fun _ ↦ randomCoupMeasure pGamma pA pB hpG hpA hpB) := by rfl

/-- The path law `randomStrategyMeasure` is a probability measure on `ℕ → Arm × Bool`. -/
instance instIsProbabilityMeasureRandomStrategy (pGamma pA pB : ℝ)
    (hpG : pGamma ∈ Set.Icc (0 : ℝ) 1) (hpA : pA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (randomStrategyMeasure pGamma pA pB hpG hpA hpB) := by
  rw [randomStrategyMeasure_def]
  infer_instance

/-- Consecutive-failure pointer before coup `n` under Futurity threshold $J = 2$: starts at `0`,
resets to `0` on any win (`ω n = true`) or when a failure increments the count to `2`, and
otherwise increments by `1`. -/
def failurePointer (ω : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if ω n then 0
    else if failurePointer ω n + 1 = 2 then 0
    else failurePointer ω n + 1

@[simp]
theorem failurePointer_zero (ω : ℕ → Bool) : failurePointer ω 0 = 0 := by rfl

@[simp]
theorem failurePointer_succ (ω : ℕ → Bool) (n : ℕ) :
    failurePointer ω (n + 1) =
      if ω n then 0
      else if failurePointer ω n + 1 = 2 then 0
      else failurePointer ω n + 1 := by rfl

/-- Predicate recording that coup `n` triggers the $J = 2$ Futurity refund of $2$ coins: coup `n`
is a failure (`ω n = false`) and increments `failurePointer ω n` to `2`. -/
def futurityAwardAt (n : ℕ) (ω : ℕ → Bool) : Prop :=
  ω n = false ∧ failurePointer ω n + 1 = 2

@[simp]
theorem futurityAwardAt_iff (n : ℕ) (ω : ℕ → Bool) :
    futurityAwardAt n ω ↔ ω n = false ∧ failurePointer ω n + 1 = 2 := by rfl

/-- Sample-path event on `ℕ → Bool` where the $J = 2$ Futurity refund is paid at coup `n`. -/
def futurityAwardEvent (n : ℕ) : Set (ℕ → Bool) :=
  {ω | futurityAwardAt n ω}

theorem futurityAwardEvent_def (n : ℕ) :
    futurityAwardEvent n = {ω | futurityAwardAt n ω} := by rfl

@[simp]
theorem mem_futurityAwardEvent_iff (n : ℕ) (ω : ℕ → Bool) :
    ω ∈ futurityAwardEvent n ↔ ω n = false ∧ failurePointer ω n + 1 = 2 := by rfl

/-- Gross payout received by the player at coup `n` under deterministic arm schedule `D` and win
rewards `uA, uB`: single-coup win reward plus the $2$-coin Futurity refund when triggered. -/
noncomputable def coupPlayerPayout (D : ℕ → Arm) (uA uB : ℝ) (n : ℕ) (ω : ℕ → Bool) : ℝ :=
  (if ω n then armReward uA uB (D n) else 0) +
    (futurityAwardEvent n).indicator (fun _ ↦ (2 : ℝ)) ω

theorem coupPlayerPayout_def (D : ℕ → Arm) (uA uB : ℝ) (n : ℕ) (ω : ℕ → Bool) :
    coupPlayerPayout D uA uB n ω =
      (if ω n then armReward uA uB (D n) else 0) +
        (futurityAwardEvent n).indicator (fun _ ↦ (2 : ℝ)) ω := by rfl

/-- Net profit earned by the casino at coup `n` (`1` coin entry fee minus `coupPlayerPayout`). -/
noncomputable def coupCasinoProfit (D : ℕ → Arm) (uA uB : ℝ) (n : ℕ) (ω : ℕ → Bool) : ℝ :=
  1 - coupPlayerPayout D uA uB n ω

theorem coupCasinoProfit_def (D : ℕ → Arm) (uA uB : ℝ) (n : ℕ) (ω : ℕ → Bool) :
    coupCasinoProfit D uA uB n ω = 1 - coupPlayerPayout D uA uB n ω := by rfl

/-- Gross payout received by the player at coup `n` on a random-strategy sample path
`ω : ℕ → Arm × Bool`. -/
noncomputable def randomCoupPlayerPayout (uA uB : ℝ) (n : ℕ) (ω : ℕ → Arm × Bool) : ℝ :=
  (if (ω n).2 then armReward uA uB (ω n).1 else 0) +
    (futurityAwardEvent n).indicator (fun _ ↦ (2 : ℝ)) (fun k ↦ (ω k).2)

theorem randomCoupPlayerPayout_def (uA uB : ℝ) (n : ℕ) (ω : ℕ → Arm × Bool) :
    randomCoupPlayerPayout uA uB n ω =
      (if (ω n).2 then armReward uA uB (ω n).1 else 0) +
        (futurityAwardEvent n).indicator (fun _ ↦ (2 : ℝ)) (fun k ↦ (ω k).2) := by rfl

/-- Net profit earned by the casino at coup `n` on a random-strategy sample path
`ω : ℕ → Arm × Bool`. -/
noncomputable def randomCoupCasinoProfit (uA uB : ℝ) (n : ℕ) (ω : ℕ → Arm × Bool) : ℝ :=
  1 - randomCoupPlayerPayout uA uB n ω

theorem randomCoupCasinoProfit_def (uA uB : ℝ) (n : ℕ) (ω : ℕ → Arm × Bool) :
    randomCoupCasinoProfit uA uB n ω = 1 - randomCoupPlayerPayout uA uB n ω := by rfl

/-- Casino's asymptotic profit expectation $R_C$ per coup under random arm mixing with probability
`pGamma` on `armA` and `1 - pGamma` on `armB`. -/
noncomputable def randomStrategyCasinoProfit (pGamma pA pB : ℝ) : ℝ :=
  pGamma * futurityConvexFun (1 - pA) + (1 - pGamma) * futurityConvexFun (1 - pB) -
    futurityConvexFun (pGamma * (1 - pA) + (1 - pGamma) * (1 - pB))

theorem randomStrategyCasinoProfit_def (pGamma pA pB : ℝ) :
    randomStrategyCasinoProfit pGamma pA pB =
      pGamma * futurityConvexFun (1 - pA) + (1 - pGamma) * futurityConvexFun (1 - pB) -
        futurityConvexFun (pGamma * (1 - pA) + (1 - pGamma) * (1 - pB)) := by rfl

/-- Reversed difference $f(\bar q) - p_\gamma f(q_A) - (1 - p_\gamma) f(q_B)$ for random strategy
$C$, equal to `-randomStrategyCasinoProfit` (the player's asymptotic net expectation per coup). -/
noncomputable def literalRandomStrategyFormula (pGamma pA pB : ℝ) : ℝ :=
  futurityConvexFun (pGamma * (1 - pA) + (1 - pGamma) * (1 - pB)) -
    pGamma * futurityConvexFun (1 - pA) - (1 - pGamma) * futurityConvexFun (1 - pB)

theorem literalRandomStrategyFormula_def (pGamma pA pB : ℝ) :
    literalRandomStrategyFormula pGamma pA pB =
      futurityConvexFun (pGamma * (1 - pA) + (1 - pGamma) * (1 - pB)) -
        pGamma * futurityConvexFun (1 - pA) - (1 - pGamma) * futurityConvexFun (1 - pB) := by rfl

/-- Infinite periodic arm schedule generated by repeating a finite pattern `W : List Arm`
(defaulting to `armA` when `W = []`). -/
def periodicArm (W : List Arm) (n : ℕ) : Arm :=
  W.getD (n % W.length) Arm.armA

theorem periodicArm_def (W : List Arm) (n : ℕ) :
    periodicArm W n = W.getD (n % W.length) Arm.armA := by rfl

@[simp]
theorem periodicArm_eq_getElem {W : List Arm} (hW : W ≠ []) (n : ℕ) :
    periodicArm W n = W[n % W.length]'(Nat.mod_lt n (List.length_pos_of_ne_nil hW)) := by
  simp [periodicArm, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (Nat.mod_lt n (List.length_pos_of_ne_nil hW))]

@[simp]
theorem periodicArm_add_length (W : List Arm) (n : ℕ) :
    periodicArm W (n + W.length) = periodicArm W n := by
  simp [periodicArm, Nat.add_mod_right]

/-- One-indexed winning probability $p^D_i$ of the $i$-th coup ($i \ge 1$) under periodic pattern
`W`. -/
def stepWinProb (W : List Arm) (pA pB : ℝ) (i : ℕ) : ℝ :=
  armWinProb pA pB (periodicArm W (i - 1))

theorem stepWinProb_def (W : List Arm) (pA pB : ℝ) (i : ℕ) :
    stepWinProb W pA pB i = armWinProb pA pB (periodicArm W (i - 1)) := by rfl

/-- One-indexed failure probability $q^D_i = 1 - p^D_i$ of the $i$-th coup ($i \ge 1$) under
periodic pattern `W`. -/
def stepFailProb (W : List Arm) (pA pB : ℝ) (i : ℕ) : ℝ :=
  1 - stepWinProb W pA pB i

theorem stepFailProb_def (W : List Arm) (pA pB : ℝ) (i : ℕ) :
    stepFailProb W pA pB i = 1 - stepWinProb W pA pB i := by rfl

/-- Asymptotic Futurity award probability $p^\circ_D$ per coup under periodic pattern `W`. -/
noncomputable def patternFuturityProb (W : List Arm) (pA pB : ℝ) : ℝ :=
  let r := W.count Arm.armA
  let s := W.count Arm.armB
  (1 / ((r + s : ℕ) : ℝ)) *
    (∑ k ∈ Finset.Icc 1 (r + s),
      ∑ j ∈ Finset.Icc 1 (r + s),
        stepWinProb W pA pB j *
          ∏ i ∈ Finset.Icc (j + 1) (j + 2 * k), stepFailProb W pA pB i) *
    (1 / (1 - ((1 - pA) ^ r * (1 - pB) ^ s) ^ 2))

theorem patternFuturityProb_def (W : List Arm) (pA pB : ℝ) :
    patternFuturityProb W pA pB =
      let r := W.count Arm.armA
      let s := W.count Arm.armB
      (1 / ((r + s : ℕ) : ℝ)) *
        (∑ k ∈ Finset.Icc 1 (r + s),
          ∑ j ∈ Finset.Icc 1 (r + s),
            stepWinProb W pA pB j *
              ∏ i ∈ Finset.Icc (j + 1) (j + 2 * k), stepFailProb W pA pB i) *
        (1 / (1 - ((1 - pA) ^ r * (1 - pB) ^ s) ^ 2)) := by rfl

/-- Casino's asymptotic profit expectation $R_D$ per coup under periodic pattern `W` with fair
single-arm win payouts:
$R_D = 2 \left(\frac{r}{r+s} p^\circ_A + \frac{s}{r+s} p^\circ_B - p^\circ_D\right)$. -/
noncomputable def patternCasinoProfit (W : List Arm) (pA pB : ℝ) : ℝ :=
  let r := W.count Arm.armA
  let s := W.count Arm.armB
  2 * (((r : ℝ) / ((r + s : ℕ) : ℝ)) * singleArmFuturityProb pA +
    ((s : ℝ) / ((r + s : ℕ) : ℝ)) * singleArmFuturityProb pB -
    patternFuturityProb W pA pB)

theorem patternCasinoProfit_def (W : List Arm) (pA pB : ℝ) :
    patternCasinoProfit W pA pB =
      let r := W.count Arm.armA
      let s := W.count Arm.armB
      2 * (((r : ℝ) / ((r + s : ℕ) : ℝ)) * singleArmFuturityProb pA +
        ((s : ℝ) / ((r + s : ℕ) : ℝ)) * singleArmFuturityProb pB -
        patternFuturityProb W pA pB) := by rfl

/-- Reversed periodic profit difference
$2(p^\circ_D - \frac{r}{r+s} p^\circ_A - \frac{s}{r+s} p^\circ_B)$ (the player's asymptotic net
profit expectation per coup, equal to `-patternCasinoProfit W pA pB`). -/
noncomputable def literalPeriodicProfitFormula (W : List Arm) (pA pB : ℝ) : ℝ :=
  let r := W.count Arm.armA
  let s := W.count Arm.armB
  2 * (patternFuturityProb W pA pB -
    ((r : ℝ) / ((r + s : ℕ) : ℝ)) * singleArmFuturityProb pA -
    ((s : ℝ) / ((r + s : ℕ) : ℝ)) * singleArmFuturityProb pB)

theorem literalPeriodicProfitFormula_def (W : List Arm) (pA pB : ℝ) :
    literalPeriodicProfitFormula W pA pB =
      let r := W.count Arm.armA
      let s := W.count Arm.armB
      2 * (patternFuturityProb W pA pB -
        ((r : ℝ) / ((r + s : ℕ) : ℝ)) * singleArmFuturityProb pA -
        ((s : ℝ) / ((r + s : ℕ) : ℝ)) * singleArmFuturityProb pB) := by rfl

/-- Alternating run-length pattern
$D(\boldsymbol{a}(h, r, s)) = A^{r_1} B^{s_1} \cdots A^{r_h} B^{s_h}$. -/
def alternatingPattern (h : ℕ) (rRun sRun : Fin h → ℕ) : List Arm :=
  (List.finRange h).flatMap fun k ↦
    List.replicate (rRun k) Arm.armA ++ List.replicate (sRun k) Arm.armB

theorem alternatingPattern_def (h : ℕ) (rRun sRun : Fin h → ℕ) :
    alternatingPattern h rRun sRun =
      (List.finRange h).flatMap fun k ↦
        List.replicate (rRun k) Arm.armA ++ List.replicate (sRun k) Arm.armB := by rfl

/-- Adjacent-block-swapped pattern
$D' = A^{r_1} B^{s_1} \cdots A^{r_{h-1}} B^{s_{h-1}} B^{s_h} A^{r_h}$ obtained from
`alternatingPattern h rRun sRun` by exchanging the final $A$-block and final $B$-block. -/
def swappedLastPattern (h : ℕ) (rRun sRun : Fin h → ℕ) : List Arm :=
  (List.finRange h).flatMap fun k ↦
    if k.1 + 1 < h then
      List.replicate (rRun k) Arm.armA ++ List.replicate (sRun k) Arm.armB
    else
      List.replicate (sRun k) Arm.armB ++ List.replicate (rRun k) Arm.armA

theorem swappedLastPattern_def (h : ℕ) (rRun sRun : Fin h → ℕ) :
    swappedLastPattern h rRun sRun =
      (List.finRange h).flatMap fun k ↦
        if k.1 + 1 < h then
          List.replicate (rRun k) Arm.armA ++ List.replicate (sRun k) Arm.armB
        else
          List.replicate (sRun k) Arm.armB ++ List.replicate (rRun k) Arm.armA := by rfl

/-- Partially coalesced pattern
$D_k = A^{r_1} B^{s_1} \cdots A^{r_{k-1}} B^{s_{k-1}} A^{r_k + \dots + r_h} B^{s_k + \dots + s_h}$
for $1 \le k \le h$. -/
def partiallyMergedPattern (h : ℕ) (rRun sRun : Fin h → ℕ) (k : ℕ) : List Arm :=
  ((List.finRange h).filter (fun j : Fin h ↦ j.1 + 1 < k)).flatMap
      (fun j ↦ List.replicate (rRun j) Arm.armA ++ List.replicate (sRun j) Arm.armB) ++
    List.replicate (∑ j : Fin h with k ≤ j.1 + 1, rRun j) Arm.armA ++
    List.replicate (∑ j : Fin h with k ≤ j.1 + 1, sRun j) Arm.armB

theorem partiallyMergedPattern_def (h : ℕ) (rRun sRun : Fin h → ℕ) (k : ℕ) :
    partiallyMergedPattern h rRun sRun k =
      ((List.finRange h).filter (fun j : Fin h ↦ j.1 + 1 < k)).flatMap
          (fun j ↦ List.replicate (rRun j) Arm.armA ++ List.replicate (sRun j) Arm.armB) ++
        List.replicate (∑ j : Fin h with k ≤ j.1 + 1, rRun j) Arm.armA ++
        List.replicate (∑ j : Fin h with k ≤ j.1 + 1, sRun j) Arm.armB := by rfl

/-- Two-$h$-periodic sequence $b_i$ associated with alternating run lengths `(rRun, sRun)` and arm
probabilities `(pA, pB)`: for $1 \le j \le h$, $b_{2j-1} = (-1)^{r_j}(1 - p_A)^{r_j}$ and
$b_{2j} = (-1)^{s_j}(1 - p_B)^{s_j}$, extended periodically by $b_{i + 2h} = b_i$ for all
$i \in \mathbb{Z}$. -/
def blockTerm (h : ℕ) (rRun sRun : Fin h → ℕ) (pA pB : ℝ) (i : ℤ) : ℝ :=
  if hh : 0 < h then
    let m : ℕ := ((i - 1) % (2 * (h : ℤ))).toNat
    have hm : m / 2 < h := by
      have hpos : (0 : ℤ) < 2 * (h : ℤ) := by omega
      have hlt : (i - 1) % (2 * (h : ℤ)) < 2 * (h : ℤ) := Int.emod_lt_of_pos _ hpos
      have hnn : 0 ≤ (i - 1) % (2 * (h : ℤ)) := Int.emod_nonneg _ (by omega)
      omega
    if m % 2 = 0 then
      (-1 : ℝ) ^ rRun ⟨m / 2, hm⟩ * (1 - pA) ^ rRun ⟨m / 2, hm⟩
    else
      (-1 : ℝ) ^ sRun ⟨m / 2, hm⟩ * (1 - pB) ^ sRun ⟨m / 2, hm⟩
  else 0

@[simp]
theorem blockTerm_periodic (h : ℕ) (rRun sRun : Fin h → ℕ) (pA pB : ℝ) (i : ℤ) :
    blockTerm h rRun sRun pA pB (i + 2 * (h : ℤ)) = blockTerm h rRun sRun pA pB i := by
  by_cases hh : 0 < h
  · have hmod : (i + 2 * (h : ℤ) - 1) % (2 * (h : ℤ)) = (i - 1) % (2 * (h : ℤ)) := by
      rw [show i + 2 * (h : ℤ) - 1 = (i - 1) + 2 * (h : ℤ) by ring, Int.add_emod_right]
    simp only [blockTerm, hh, ↓reduceDIte, hmod]
  · simp [blockTerm, hh]

@[simp]
theorem blockTerm_sub_period (h : ℕ) (rRun sRun : Fin h → ℕ) (pA pB : ℝ) (i : ℤ) :
    blockTerm h rRun sRun pA pB (i - 2 * (h : ℤ)) = blockTerm h rRun sRun pA pB i := by
  have := blockTerm_periodic h rRun sRun pA pB (i - 2 * (h : ℤ))
  simpa using this.symm

@[simp]
theorem blockTerm_odd (h : ℕ) (rRun sRun : Fin h → ℕ) (pA pB : ℝ) (j : Fin h) :
    blockTerm h rRun sRun pA pB (2 * (j.1 : ℤ) + 1) =
      (-1 : ℝ) ^ rRun j * (1 - pA) ^ rRun j := by
  have hh : 0 < h := Nat.zero_lt_of_lt j.2
  have hnat : ((2 * (j.1 : ℤ) + 1 - 1) % (2 * (h : ℤ))).toNat = 2 * j.1 := by
    have : (2 * (j.1 : ℤ) + 1 - 1) % (2 * (h : ℤ)) = 2 * (j.1 : ℤ) := by
      rw [show 2 * (j.1 : ℤ) + 1 - 1 = 2 * (j.1 : ℤ) by ring]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    omega
  simp only [blockTerm, hh, ↓reduceDIte, hnat, Nat.mul_mod_right, ↓reduceIte]
  have hfin : (⟨2 * j.1 / 2, by omega⟩ : Fin h) = j := Fin.ext (by dsimp; omega)
  rw [hfin]

@[simp]
theorem blockTerm_even (h : ℕ) (rRun sRun : Fin h → ℕ) (pA pB : ℝ) (j : Fin h) :
    blockTerm h rRun sRun pA pB (2 * ((j.1 : ℤ) + 1)) =
      (-1 : ℝ) ^ sRun j * (1 - pB) ^ sRun j := by
  have hh : 0 < h := Nat.zero_lt_of_lt j.2
  have hnat : ((2 * ((j.1 : ℤ) + 1) - 1) % (2 * (h : ℤ))).toNat = 2 * j.1 + 1 := by
    have : (2 * ((j.1 : ℤ) + 1) - 1) % (2 * (h : ℤ)) = 2 * (j.1 : ℤ) + 1 := by
      rw [show 2 * ((j.1 : ℤ) + 1) - 1 = 2 * (j.1 : ℤ) + 1 by ring]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    omega
  simp only [blockTerm, hh, ↓reduceDIte, hnat, show (2 * j.1 + 1) % 2 = 1 by omega,
    one_ne_zero, ↓reduceIte]
  have hfin : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin h) = j := Fin.ext (by dsimp; omega)
  rw [hfin]

/-- Strategy structure factor
$Q = h + \sum_{m=1}^{2h} \sum_{j=1}^{2h-1} (-1)^j \prod_{i=m}^{m+j-1} b_i +
h \prod_{i=1}^{2h} b_i$. -/
def structureFactorQ (h : ℕ) (rRun sRun : Fin h → ℕ) (pA pB : ℝ) : ℝ :=
  let b := blockTerm h rRun sRun pA pB
  (h : ℝ) +
    ∑ m ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)),
      ∑ j ∈ Finset.Icc (1 : ℕ) (2 * h - 1),
        (-1 : ℝ) ^ j * ∏ i ∈ Finset.Icc m (m + (j : ℤ) - 1), b i +
    (h : ℝ) * ∏ i ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), b i

theorem structureFactorQ_def (h : ℕ) (rRun sRun : Fin h → ℕ) (pA pB : ℝ) :
    structureFactorQ h rRun sRun pA pB =
      let b := blockTerm h rRun sRun pA pB
      (h : ℝ) +
        ∑ m ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)),
          ∑ j ∈ Finset.Icc (1 : ℕ) (2 * h - 1),
            (-1 : ℝ) ^ j * ∏ i ∈ Finset.Icc m (m + (j : ℤ) - 1), b i +
        (h : ℝ) * ∏ i ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), b i := by rfl

/-- Parameter factor
$S(r, s, p_A, p_B) = \frac{(p_A - p_B)^2 (1 + (-1)^{r+s}(1 - p_A)^r(1 - p_B)^s)}
{(r + s)(2 - p_A)^2(2 - p_B)^2(1 - (1 - p_A)^{2r}(1 - p_B)^{2s})}$. -/
noncomputable def parameterFactorS (r s : ℕ) (pA pB : ℝ) : ℝ :=
  ((pA - pB) ^ 2 * (1 + (-1 : ℝ) ^ (r + s) * (1 - pA) ^ r * (1 - pB) ^ s)) /
    (((r + s : ℕ) : ℝ) * (2 - pA) ^ 2 * (2 - pB) ^ 2 *
      (1 - (1 - pA) ^ (2 * r) * (1 - pB) ^ (2 * s)))

theorem parameterFactorS_def (r s : ℕ) (pA pB : ℝ) :
    parameterFactorS r s pA pB =
      ((pA - pB) ^ 2 * (1 + (-1 : ℝ) ^ (r + s) * (1 - pA) ^ r * (1 - pB) ^ s)) /
        (((r + s : ℕ) : ℝ) * (2 - pA) ^ 2 * (2 - pB) ^ 2 *
          (1 - (1 - pA) ^ (2 * r) * (1 - pB) ^ (2 * s))) := by rfl

/-- Adjacent signed product factor $\xi(u, v) = (-1)^{v - u + 1} \prod_{k=u}^v b_k$ for $u \le v$,
with $\xi(u, u - 1) = 1$. -/
def xiFactor (b : ℤ → ℝ) (u v : ℤ) : ℝ :=
  if v = u - 1 then 1
  else if u ≤ v then (-1 : ℝ) ^ (v - u + 1).toNat * ∏ k ∈ Finset.Icc u v, b k
  else 0

theorem xiFactor_def (b : ℤ → ℝ) (u v : ℤ) :
    xiFactor b u v =
      if v = u - 1 then 1
      else if u ≤ v then (-1 : ℝ) ^ (v - u + 1).toNat * ∏ k ∈ Finset.Icc u v, b k
      else 0 := by rfl

@[simp]
theorem xiFactor_pred (b : ℤ → ℝ) (u : ℤ) : xiFactor b u (u - 1) = 1 := by
  simp [xiFactor]

theorem xiFactor_of_le (b : ℤ → ℝ) {u v : ℤ} (huv : u ≤ v) :
    xiFactor b u v = (-1 : ℝ) ^ (v - u + 1).toNat * ∏ k ∈ Finset.Icc u v, b k := by
  have hne : v ≠ u - 1 := by omega
  simp [xiFactor, hne, huv]

/-- Strictly increasing list of negative-point indices $i \in \{1, \dots, 2h\}$ satisfying
$b_i < 0$ within one fundamental period. -/
noncomputable def negBlockList (h : ℕ) (b : ℤ → ℝ) : List ℤ :=
  let _ := Classical.propDecidable
  ((List.range (2 * h)).map fun t : ℕ ↦ (t : ℤ) + 1).filter fun i ↦ decide (b i < 0)

theorem negBlockList_def (h : ℕ) (b : ℤ → ℝ) :
    negBlockList h b =
      let _ := Classical.propDecidable
      ((List.range (2 * h)).map fun t : ℕ ↦ (t : ℤ) + 1).filter fun i ↦ decide (b i < 0) := by rfl

/-- Count $\delta$ of negative points $i \in \{1, \dots, 2h\}$ with $b_i < 0$. -/
noncomputable def negBlockCount (h : ℕ) (b : ℤ → ℝ) : ℕ :=
  (negBlockList h b).length

theorem negBlockCount_def (h : ℕ) (b : ℤ → ℝ) :
    negBlockCount h b = (negBlockList h b).length := by rfl

/-- One-indexed enumeration $c_k$ ($k \ge 1$) of positive integers $i > 0$ with $b_i < 0$ for a
$2h$-periodic sequence `b`, extended across periods when `negBlockCount h b > 0`. -/
noncomputable def negBlockIndex (h : ℕ) (b : ℤ → ℝ) (k : ℕ) : ℤ :=
  let L := negBlockList h b
  if hL : 0 < L.length then
    (((k - 1) / L.length : ℕ) : ℤ) * (2 * (h : ℤ)) +
      L[(k - 1) % L.length]'(Nat.mod_lt _ hL)
  else 0

theorem negBlockIndex_def (h : ℕ) (b : ℤ → ℝ) (k : ℕ) :
    negBlockIndex h b k =
      let L := negBlockList h b
      if hL : 0 < L.length then
        (((k - 1) / L.length : ℕ) : ℤ) * (2 * (h : ℤ)) +
          L[(k - 1) % L.length]'(Nat.mod_lt _ hL)
      else 0 := by rfl

/-- Negative-endpoint product factor $\eta(u, v) = \xi(c_u, c_v)$. -/
noncomputable def etaFactor (h : ℕ) (b : ℤ → ℝ) (u v : ℕ) : ℝ :=
  xiFactor b (negBlockIndex h b u) (negBlockIndex h b v)

theorem etaFactor_def (h : ℕ) (b : ℤ → ℝ) (u v : ℕ) :
    etaFactor h b u v = xiFactor b (negBlockIndex h b u) (negBlockIndex h b v) := by rfl

/-- Nested alternating Horner polynomial
$1 - b_u (1 - b_{u+1} (\cdots (1 - b_v)\cdots))$ for $u \le v$ (returning $1$ when $v < u$). -/
def nestedBlockPoly (b : ℤ → ℝ) (u v : ℤ) : ℝ :=
  if u ≤ v then
    ((List.range (v - u + 1).toNat).map fun t : ℕ ↦ b (u + (t : ℤ))).foldr
      (fun x acc ↦ 1 - x * acc) 1
  else 1

theorem nestedBlockPoly_def (b : ℤ → ℝ) (u v : ℤ) :
    nestedBlockPoly b u v =
      if u ≤ v then
        ((List.range (v - u + 1).toNat).map fun t : ℕ ↦ b (u + (t : ℤ))).foldr
          (fun x acc ↦ 1 - x * acc) 1
      else 1 := by rfl

@[simp]
theorem nestedBlockPoly_of_lt (b : ℤ → ℝ) {u v : ℤ} (h : v < u) :
    nestedBlockPoly b u v = 1 := by
  have : ¬ u ≤ v := not_le.mpr h
  simp [nestedBlockPoly, this]

/-- Parity step $\pm 1$ recording whether $c_k - k$ is even (`+1`) or odd (`-1`) along the
sequence of negative points $c_k$. -/
def negParityStep (c : ℕ → ℤ) (k : ℕ) : ℤ :=
  if Even (c k - (k : ℤ)) then 1 else -1

theorem negParityStep_def (c : ℕ → ℤ) (k : ℕ) :
    negParityStep c k = if Even (c k - (k : ℤ)) then 1 else -1 := by rfl

/-- Minimal zero-sum parity-excursion relation between negative-point indices $u < v$: the
cumulative parity balance over $[u, v]$ vanishes and no proper prefix $[u, w]$ ($u \le w < v$)
has zero balance. -/
def IsMinimalBalancedNegPair (c : ℕ → ℤ) (u v : ℕ) : Prop :=
  u < v ∧
    ∑ k ∈ Finset.Icc u v, negParityStep c k = 0 ∧
    ∀ w ∈ Finset.Ico u v, ∑ k ∈ Finset.Icc u w, negParityStep c k ≠ 0

@[simp]
theorem isMinimalBalancedNegPair_iff (c : ℕ → ℤ) (u v : ℕ) :
    IsMinimalBalancedNegPair c u v ↔
      u < v ∧
        ∑ k ∈ Finset.Icc u v, negParityStep c k = 0 ∧
        ∀ w ∈ Finset.Ico u v, ∑ k ∈ Finset.Icc u w, negParityStep c k ≠ 0 := by rfl

end Papers.arxiv_2212_11766
