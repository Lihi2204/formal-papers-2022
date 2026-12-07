module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaap Storm, Wouter Kager, Michel Mandjes,
   Sem Borst, "Stability of a Stochastic Ring Network", arXiv:2206.07006 (v2),
   https://arxiv.org/abs/2206.07006, DOI: https://doi.org/10.1016/j.peva.2023.102355. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.StateDependentFoster
public import PaperLib.Probability.Queueing.SlottedBernoulli

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Probability.Kernel.ClosedClass.Invariance

/-!
# Stochastic Ring Network: Roundabout Cellular Automaton and Stationary Marginals

Formalization of Sections 2 and 3.1 of *Stability of a Stochastic Ring Network*
(`arXiv:2206.07006v2`, Pieter Jacob Storm, Wouter Kager, Michel Mandjes, Sem Borst).

## Main declarations

* `RingNetwork`: parameter bundle `(L, p, q)` with `p_i ∈ [0, 1)`,
  `q_{ij} ∈ [0, 1]`, and `∏_ℓ (1 - q_{ℓj}) < 1`.
* `RoundaboutState`, `emptyRoundaboutState`,
  `StepNoise`, `roundaboutStep`, `roundaboutKernel`:
  state space `S¹ = (ℤ_+ × {0, ..., L})^L` and discrete-time cellular-automaton Markov kernel `X¹`.
* `roundaboutKernel_reaches_empty`, `reachableRoundaboutSet`,
  `isIrreducible_roundaboutSubtype`, `isAperiodic_roundaboutSubtype`,
  `RingNetwork.IsStable`, `tfae_isStable`: reachability to the
  empty state, irreducibility and aperiodicity on the reachable closed class, and five-way
  characterization of stability (positive recurrence).
* `sojournProb`, `sojournPMF`, `visitsGivenSojourn`,
  `b`, `b_eq_piecewise`, `expectation_visits_eq_b`,
  `marginalStationaryProb`, `b_ring_equation`: sojourn-time
  distribution `T_j`, expected cell visit counts `b_{ij} = 𝔼[N_{ij}]`, and offered-load cell
  marginals `π_{ij}`.

## Source correspondence

In `arXiv:2206.07006`:
* `Stability1_9_sec2.tex` (`\label{sec:model}`): `RingNetwork`, `RoundaboutState`,
  `roundaboutStep`, `roundaboutKernel`.
* `Stability1_9_sec3.tex` (`\label{sec: preliminaries}`, `\label{sec: marg stat dist}`,
  `\label{Eqn: T_j}`, `\label{Eqn: pi_ij}`, `\label{Eqn: b_ij}`, `\label{Lemma: EN_ij}`):
  `reachableRoundaboutSet`, `isIrreducible_roundaboutSubtype`, `isAperiodic_roundaboutSubtype`,
  `RingNetwork.IsStable`, `tfae_isStable`, `sojournProb`, `sojournPMF`, `visitsGivenSojourn`, `b`,
  `b_eq_piecewise`, `expectation_visits_eq_b`, `marginalStationaryProb`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal BigOperators Topology Fin.NatCast

namespace Papers.arxiv_2206_07006

/-! ### 1. Ring network parameters -/

/-- Parameter setting for the `L`-cell stochastic ring network: arrival probabilities
`p_i ∈ [0, 1)` and departure probabilities `q_{ij} ∈ [0, 1]` with `∏_ℓ (1 - q_{ℓj}) < 1`. -/
@[ext]
structure RingNetwork (L : ℕ) where
  /-- External arrival probability `p_i ∈ [0, 1)` at queue/cell `i`. -/
  p : Fin L → ℝ
  /-- Departure probability `q_{ij} ∈ [0, 1]` for a type-`j` vehicle at cell `i`. -/
  q : Fin L → Fin L → ℝ
  /-- Nonnegativity of external arrival probabilities. -/
  p_nonneg : ∀ i, 0 ≤ p i
  /-- Strict sub-unit external arrival probabilities `p_i < 1`. -/
  p_lt_one : ∀ i, p i < 1
  /-- Nonnegativity of departure probabilities. -/
  q_nonneg : ∀ i j, 0 ≤ q i j
  /-- Upper bound `q_{ij} ≤ 1` on departure probabilities. -/
  q_le_one : ∀ i j, q i j ≤ 1
  /-- Every vehicle type has positive probability of eventually departing the ring. -/
  prod_one_sub_q_lt_one : ∀ j, ∏ l : Fin L, (1 - q l j) < 1

section BasicParams

variable {L : ℕ} (net : RingNetwork L)

/-- Every arrival probability satisfies `p_i ≤ 1`. -/
theorem RingNetwork.p_le_one (i : Fin L) : net.p i ≤ 1 := (net.p_lt_one i).le

/-- Every complement arrival probability `1 - p_i` is strictly positive. -/
theorem RingNetwork.one_sub_p_pos (i : Fin L) : 0 < 1 - net.p i := sub_pos.mpr (net.p_lt_one i)

/-- Every stay probability `1 - q_{ij}` is nonnegative. -/
theorem RingNetwork.one_sub_q_nonneg (i j : Fin L) : 0 ≤ 1 - net.q i j :=
  sub_nonneg.mpr (net.q_le_one i j)

/-- Every stay probability `1 - q_{ij}` is at most `1`. -/
theorem RingNetwork.one_sub_q_le_one (i j : Fin L) : 1 - net.q i j ≤ 1 :=
  sub_le_self 1 (net.q_nonneg i j)

/-- The full-cycle survival probability `∏_ℓ (1 - q_{ℓj})` is nonnegative. -/
theorem RingNetwork.prod_one_sub_q_nonneg (j : Fin L) :
    0 ≤ ∏ l : Fin L, (1 - net.q l j) :=
  Finset.prod_nonneg fun l _ ↦ net.one_sub_q_nonneg l j

/-- The full-cycle exit probability `1 - ∏_ℓ (1 - q_{ℓj})` is strictly positive. -/
theorem RingNetwork.one_sub_prod_pos (j : Fin L) :
    0 < 1 - ∏ l : Fin L, (1 - net.q l j) :=
  sub_pos.mpr (net.prod_one_sub_q_lt_one j)

/-- For every vehicle type `j`, there exists at least one cell `l` with `0 < q_{lj}`. -/
theorem RingNetwork.exists_q_pos (j : Fin L) : ∃ l : Fin L, 0 < net.q l j := by
  by_contra hnone
  push Not at hnone
  have h1 : ∏ l : Fin L, (1 - net.q l j) = 1 :=
    Finset.prod_eq_one fun l _ ↦ by
      have h0 : net.q l j = 0 := le_antisymm (hnone l) (net.q_nonneg l j)
      simp [h0]
  linarith [net.prod_one_sub_q_lt_one j]

end BasicParams

/-! ### 2. Roundabout state space and Markov transition kernel -/

/-- State space `S¹ = (ℤ_+ × {0, ..., L})^L` of the roundabout cellular automaton. At coordinate
`i : Fin L`, the first entry `(s i).1 : ℕ` is the length of queue `i` and the second entry
`(s i).2 : Fin (L + 1)` is `0` if cell `i` is empty or `j.succ` if occupied by type `j`. -/
abbrev RoundaboutState (L : ℕ) : Type := Fin L → ℕ × Fin (L + 1)

/-- The completely empty state in `RoundaboutState L` where every queue has length `0` and every
cell is empty (`0`). -/
def emptyRoundaboutState (L : ℕ) : RoundaboutState L := fun _ ↦ (0, 0)

/-- Coordinate evaluation of `emptyRoundaboutState L` is `(0, 0)` at every cell. -/
@[simp, grind =]
theorem emptyRoundaboutState_apply (L : ℕ) (i : Fin L) : emptyRoundaboutState L i = (0, 0) := rfl

/-- One-step Bernoulli noise space `(arr, stay)` for the ring network: `arr i` indicates an
exogenous arrival to queue `i`, and `stay i j` indicates a type-`j` vehicle at cell `i` stays
rather than departing. -/
abbrev StepNoise (L : ℕ) : Type := (Fin L → Bool) × (Fin L → Fin L → Bool)

section StepWeights

variable {L : ℕ}

/-- Product Bernoulli probability weight of a single step-noise outcome `η : StepNoise L`. -/
noncomputable def stepNoiseWeight (net : RingNetwork L) (η : StepNoise L) : ℝ :=
  (∏ i : Fin L, if η.1 i then net.p i else 1 - net.p i) *
    (∏ i : Fin L, ∏ j : Fin L, if η.2 i j then 1 - net.q i j else net.q i j)

/-- Unfolding identity for `stepNoiseWeight`. -/
theorem stepNoiseWeight_def (net : RingNetwork L) (η : StepNoise L) :
    stepNoiseWeight net η =
      (∏ i : Fin L, if η.1 i then net.p i else 1 - net.p i) *
        (∏ i : Fin L, ∏ j : Fin L, if η.2 i j then 1 - net.q i j else net.q i j) := rfl

/-- `stepNoiseWeight net η` is everywhere nonnegative. -/
theorem stepNoiseWeight_nonneg (net : RingNetwork L) (η : StepNoise L) :
    0 ≤ stepNoiseWeight net η := by
  dsimp [stepNoiseWeight]
  refine mul_nonneg (Finset.prod_nonneg fun i _ ↦ ?_) (Finset.prod_nonneg fun i _ ↦
    Finset.prod_nonneg fun j _ ↦ ?_)
  · split_ifs; exacts [net.p_nonneg i, (net.one_sub_p_pos i).le]
  · split_ifs; exacts [net.one_sub_q_nonneg i j, net.q_nonneg i j]

/-- The step-noise weights sum to `1` over `StepNoise L`. -/
theorem sum_stepNoiseWeight_eq_one (net : RingNetwork L) :
    ∑ η : StepNoise L, stepNoiseWeight net η = 1 := by
  dsimp only [stepNoiseWeight]
  rw [Fintype.sum_prod_type]
  dsimp only
  have hfactor :
      (∑ x : Fin L → Bool, ∑ y : Fin L → Fin L → Bool,
        (∏ i : Fin L, if x i then net.p i else 1 - net.p i) *
          (∏ i : Fin L, ∏ j : Fin L, if y i j then 1 - net.q i j else net.q i j)) =
      (∑ x : Fin L → Bool, ∏ i : Fin L, if x i then net.p i else 1 - net.p i) *
        (∑ y : Fin L → Fin L → Bool,
          ∏ i : Fin L, ∏ j : Fin L, if y i j then 1 - net.q i j else net.q i j) := by
    have hrow (x : Fin L → Bool) :
        (∑ y : Fin L → Fin L → Bool,
          (∏ i : Fin L, if x i then net.p i else 1 - net.p i) *
            (∏ i : Fin L, ∏ j : Fin L, if y i j then 1 - net.q i j else net.q i j)) =
        (∏ i : Fin L, if x i then net.p i else 1 - net.p i) *
          (∑ y : Fin L → Fin L → Bool,
            ∏ i : Fin L, ∏ j : Fin L, if y i j then 1 - net.q i j else net.q i j) :=
      (Finset.mul_sum Finset.univ _ _).symm
    simp_rw [hrow]
    exact (Finset.sum_mul Finset.univ _ _).symm
  rw [hfactor]
  have h1 : (∑ a : Fin L → Bool, ∏ i : Fin L, if a i then net.p i else 1 - net.p i) = 1 := by
    rw [← Fintype.prod_sum (fun i (b : Bool) ↦ if b then net.p i else 1 - net.p i)]
    exact Finset.prod_eq_one fun i _ ↦ by simp
  have h2 : (∑ d : Fin L → Fin L → Bool,
      ∏ i : Fin L, ∏ j : Fin L, if d i j then 1 - net.q i j else net.q i j) = 1 := by
    rw [← Fintype.prod_sum (fun i (di : Fin L → Bool) ↦
      ∏ j : Fin L, if di j then 1 - net.q i j else net.q i j)]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [← Fintype.prod_sum (fun j (b : Bool) ↦ if b then 1 - net.q i j else net.q i j)]
    exact Finset.prod_eq_one fun j _ ↦ by simp
  rw [h1, h2, mul_one]

end StepWeights

section Dynamics

variable {L : ℕ} [NeZero L]

-- `Stability1_9_sec2.tex:50-85` (Cases 1–3) and `Stability1_9_secA.tex`
-- (`\eqref{eq: CA update queue}`–`\eqref{eq: CA update cell}`).
/-- Deterministic one-step cellular automaton update `(s, η) ↦ s'` on `RoundaboutState L`. -/
def roundaboutStep (s : RoundaboutState L) (η : StepNoise L) : RoundaboutState L :=
  fun i ↦
    let q_i := (s i).1
    let c_i := (s i).2
    let q'_i := q_i - (if 0 < q_i ∧ c_i = 0 then 1 else 0) + (if η.1 i then 1 else 0)
    let k := i - 1
    let c'_i : Fin (L + 1) :=
      if 0 < (s k).1 ∧ (s k).2 = 0 then k.succ
      else Fin.cases 0 (fun j ↦ if η.2 k j then j.succ else 0) (s k).2
    (q'_i, c'_i)

/-- Coordinatewise unfolding of `roundaboutStep`. -/
theorem roundaboutStep_def (s : RoundaboutState L) (η : StepNoise L) (i : Fin L) :
    roundaboutStep s η i =
      ((s i).1 - (if 0 < (s i).1 ∧ (s i).2 = 0 then 1 else 0) + (if η.1 i then 1 else 0),
        if 0 < (s (i - 1)).1 ∧ (s (i - 1)).2 = 0 then (i - 1).succ
        else Fin.cases 0 (fun j ↦ if η.2 (i - 1) j then j.succ else 0) (s (i - 1)).2) := rfl

/-- First-coordinate (queue-length) evolution under `roundaboutStep`. -/
@[simp, grind =]
theorem roundaboutStep_fst (s : RoundaboutState L) (η : StepNoise L) (i : Fin L) :
    (roundaboutStep s η i).1 =
      (s i).1 - (if 0 < (s i).1 ∧ (s i).2 = 0 then 1 else 0) + (if η.1 i then 1 else 0) := rfl

/-- Second-coordinate (cell-state) evolution at cell `k + 1` under `roundaboutStep`. -/
@[simp, grind =]
theorem roundaboutStep_snd_add_one (s : RoundaboutState L) (η : StepNoise L) (k : Fin L) :
    (roundaboutStep s η (k + 1)).2 =
      if 0 < (s k).1 ∧ (s k).2 = 0 then k.succ
      else Fin.cases 0 (fun j ↦ if η.2 k j then j.succ else 0) (s k).2 := by
  simp [roundaboutStep_def]

/-- Markov transition kernel `X¹` of the roundabout cellular automaton on `RoundaboutState L`. -/
noncomputable def roundaboutKernel (net : RingNetwork L) :
    Kernel (RoundaboutState L) (RoundaboutState L) :=
  innovationKernel roundaboutStep (stepNoiseWeight net)
    ⟨stepNoiseWeight_nonneg net, sum_stepNoiseWeight_eq_one net⟩

/-- `roundaboutKernel net` is a Markov kernel on `RoundaboutState L`. -/
instance instIsMarkovKernelRoundaboutKernel (net : RingNetwork L) :
    IsMarkovKernel (roundaboutKernel net) :=
  inferInstanceAs (IsMarkovKernel (innovationKernel roundaboutStep (stepNoiseWeight net) _))

/-- Singleton transition probability of `roundaboutKernel` via `innovationTransition`. -/
@[simp, grind =]
theorem roundaboutKernel_apply_singleton (net : RingNetwork L) (s s' : RoundaboutState L) :
    roundaboutKernel net s {s'} =
      ENNReal.ofReal (innovationTransition roundaboutStep (stepNoiseWeight net) s s') :=
  innovationKernel_apply_singleton roundaboutStep (stepNoiseWeight net) _ s s'

/-- Positive-weight step outcomes produce positive one-step transition mass. -/
theorem roundaboutKernel_step_pos (net : RingNetwork L) (s : RoundaboutState L) {η : StepNoise L}
    (hη : 0 < stepNoiseWeight net η) :
    0 < roundaboutKernel net s {roundaboutStep s η} := by
  classical
  rw [roundaboutKernel_apply_singleton, ENNReal.ofReal_pos, innovationTransition_eq_sum_ite]
  refine lt_of_lt_of_le (by simpa using hη) (Finset.single_le_sum (fun a _ ↦ ?_)
    (Finset.mem_univ η))
  split_ifs
  · exact stepNoiseWeight_nonneg net a
  · exact le_rfl

/-- The empty state transitions to itself with strictly positive probability in one step. -/
theorem roundaboutKernel_empty_self_pos (net : RingNetwork L) :
    0 < roundaboutKernel net (emptyRoundaboutState L) {emptyRoundaboutState L} := by
  let η : StepNoise L := (fun _ ↦ false, fun i j ↦ decide (net.q i j ≤ 1 / 2))
  have hstep : roundaboutStep (emptyRoundaboutState L) η = emptyRoundaboutState L := by
    ext i
    · simp [roundaboutStep_def, η]
    · simp [roundaboutStep_def, η]
  rw [← hstep]
  refine roundaboutKernel_step_pos net (emptyRoundaboutState L) ?_
  dsimp [stepNoiseWeight, η]
  refine mul_pos (Finset.prod_pos fun i _ ↦ by simpa using net.one_sub_p_pos i)
    (Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ ?_)
  split_ifs with hq
  · rw [decide_eq_true_eq] at hq; linarith
  · rw [decide_eq_true_eq] at hq; linarith

/-! ### 3. Reachability to the empty state, closed class, and stability TFAE -/

private noncomputable def exitSteps (net : RingNetwork L) (i j : Fin L) : ℕ :=
  Nat.find (⟨((net.exists_q_pos j).choose - i).val, by
    have hl := (net.exists_q_pos j).choose_spec
    simpa [Fin.cast_val_eq_self, add_sub_cancel] using hl⟩ :
    ∃ m : ℕ, 0 < net.q (i + (m : Fin L)) j)

private lemma exitSteps_lt (net : RingNetwork L) (i j : Fin L) : exitSteps net i j < L := by
  have hex : ∃ m : ℕ, 0 < net.q (i + (m : Fin L)) j :=
    ⟨((net.exists_q_pos j).choose - i).val, by
      simpa [Fin.cast_val_eq_self, add_sub_cancel] using (net.exists_q_pos j).choose_spec⟩
  refine (Nat.find_min' hex (m := ((net.exists_q_pos j).choose - i).val) ?_).trans_lt ?_
  · simpa using (net.exists_q_pos j).choose_spec
  · exact Fin.isLt _

private lemma q_add_exitSteps_pos (net : RingNetwork L) (i j : Fin L) :
    0 < net.q (i + (exitSteps net i j : Fin L)) j :=
  Nat.find_spec (⟨((net.exists_q_pos j).choose - i).val, by
    simpa [Fin.cast_val_eq_self, add_sub_cancel] using (net.exists_q_pos j).choose_spec⟩ :
    ∃ m : ℕ, 0 < net.q (i + (m : Fin L)) j)

private lemma exitSteps_add_one_lt (net : RingNetwork L) {i j : Fin L} (hq0 : net.q i j = 0) :
    exitSteps net (i + 1) j < exitSteps net i j := by
  have hpos : 0 < exitSteps net i j := by
    by_contra h0
    have heq : exitSteps net i j = 0 := by omega
    have hq := q_add_exitSteps_pos net i j
    rw [heq, Nat.cast_zero, add_zero, hq0] at hq
    exact lt_irrefl 0 hq
  have hex : ∃ m : ℕ, 0 < net.q ((i + 1) + (m : Fin L)) j :=
    ⟨((net.exists_q_pos j).choose - (i + 1)).val, by
      simpa [Fin.cast_val_eq_self, add_sub_cancel] using (net.exists_q_pos j).choose_spec⟩
  have hle : Nat.find hex ≤ exitSteps net i j - 1 := by
    refine Nat.find_min' hex ?_
    have hq := q_add_exitSteps_pos net i j
    have hidx : (i + 1) + ((exitSteps net i j - 1 : ℕ) : Fin L) =
        i + (exitSteps net i j : Fin L) := by
      rw [add_assoc, add_comm 1]
      congr 1
      apply Fin.ext
      rw [Fin.val_add, Fin.val_natCast, Fin.val_natCast, Fin.val_one',
        Nat.mod_add_mod, Nat.add_mod_mod, Nat.sub_add_cancel hpos]
    rwa [hidx]
  exact hle.trans_lt (Nat.sub_lt hpos one_pos)

private noncomputable def drainPotential (net : RingNetwork L) (s : RoundaboutState L) : ℕ :=
  (L * (L + 1) + 1) * (∑ i : Fin L, (s i).1) +
    ∑ i : Fin L, Fin.cases 0 (fun j ↦ 1 + exitSteps net i j) (s i).2

/-- Every state in `RoundaboutState L` can reach the completely empty state in finitely many steps
with positive probability. -/
theorem roundaboutKernel_reaches_empty (net : RingNetwork L) (s : RoundaboutState L) :
    (roundaboutKernel net).Reaches s (emptyRoundaboutState L) := by
  classical
  suffices h : ∀ n : ℕ, ∀ s : RoundaboutState L,
      drainPotential net s = n → (roundaboutKernel net).Reaches s (emptyRoundaboutState L) from
    h (drainPotential net s) s rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hn
    by_cases hs0 : s = emptyRoundaboutState L
    · rw [hs0]; exact Kernel.Reaches.refl _
    · let η : StepNoise L :=
        (fun _ ↦ false,
         fun i j ↦ if (s i).2 = j.succ then decide (net.q i j = 0)
                   else decide (net.q i j ≤ 1 / 2))
      have hη_pos : 0 < stepNoiseWeight net η := by
        dsimp [stepNoiseWeight, η]
        refine mul_pos (Finset.prod_pos fun i _ ↦ by simpa using net.one_sub_p_pos i)
          (Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ ?_)
        by_cases hcell : (s i).2 = j.succ
        · simp only [hcell, ↓reduceIte]
          by_cases hq0 : net.q i j = 0
          · simp [hq0]
          · simp only [hq0, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact lt_of_le_of_ne (net.q_nonneg i j) (Ne.symm hq0)
        · simp only [hcell, ↓reduceIte]
          split_ifs with hq
          · rw [decide_eq_true_eq] at hq; linarith
          · rw [decide_eq_true_eq] at hq; linarith
      let s' := roundaboutStep s η
      have hstep : (roundaboutKernel net).Reaches s s' :=
        Kernel.reaches_of_pos (roundaboutKernel_step_pos net s hη_pos)
      have hq_le (i : Fin L) : (s' i).1 ≤ (s i).1 := by
        simp [s', roundaboutStep_def, η]
      have hq_sum_le : ∑ i : Fin L, (s' i).1 ≤ ∑ i : Fin L, (s i).1 :=
        Finset.sum_le_sum fun i _ ↦ hq_le i
      have hcell_bound :
          ∑ i : Fin L, Fin.cases 0 (fun j ↦ 1 + exitSteps net i j) (s' i).2 ≤ L * (L + 1) := by
        calc ∑ i : Fin L, Fin.cases 0 (fun j ↦ 1 + exitSteps net i j) (s' i).2
            ≤ ∑ _i : Fin L, (L + 1) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              induction hci : (s' i).2 using Fin.cases with
              | zero => simp
              | succ j =>
                simp only [Fin.cases_succ]
                have hlt := exitSteps_lt net i j
                omega
          _ = L * (L + 1) := by simp [Finset.card_univ, Fintype.card_fin]
      have hpot_lt : drainPotential net s' < drainPotential net s := by
        by_cases henter : ∃ i : Fin L, 0 < (s i).1 ∧ (s i).2 = 0
        · obtain ⟨i₀, hq0, hc0⟩ := henter
          have hq_lt : (s' i₀).1 < (s i₀).1 := by
            simp only [s', roundaboutStep_fst, η, hq0, hc0, and_self, ↓reduceIte,
              Bool.false_eq_true, add_zero]
            omega
          have hsum_lt : ∑ i : Fin L, (s' i).1 < ∑ i : Fin L, (s i).1 :=
            Finset.sum_lt_sum (fun i _ ↦ hq_le i) ⟨i₀, Finset.mem_univ i₀, hq_lt⟩
          have hmul : (L * (L + 1) + 1) * ∑ i : Fin L, (s' i).1 + (L * (L + 1) + 1) ≤
              (L * (L + 1) + 1) * ∑ i : Fin L, (s i).1 := by
            simpa [mul_add, mul_one] using Nat.mul_le_mul_left (L * (L + 1) + 1) hsum_lt
          dsimp only [drainPotential]
          omega
        · push Not at henter
          have hq_eq : ∑ i : Fin L, (s' i).1 = ∑ i : Fin L, (s i).1 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hne : ¬ (0 < (s i).1 ∧ (s i).2 = 0) := fun h ↦ henter i h.1 h.2
            simp [s', roundaboutStep_fst, η, hne]
          have hcell_ne : ∃ i : Fin L, (s i).2 ≠ 0 := by
            by_contra hall
            push Not at hall
            apply hs0
            funext i
            apply Prod.ext
            · by_contra hq0
              have hqpos : 0 < (s i).1 := Nat.pos_of_ne_zero (by simpa using hq0)
              exact henter i hqpos (hall i)
            · exact hall i
          let g : Fin L → ℕ := fun i ↦ Fin.cases 0 (fun j ↦ 1 + exitSteps net i j) (s' i).2
          have hshift :
              ∑ i : Fin L, g i = ∑ k : Fin L, g (k + 1) :=
            (Fintype.sum_equiv (Equiv.addRight (1 : Fin L)) (fun k ↦ g (k + 1)) g
              fun _ ↦ rfl).symm
          have hterm_le (k : Fin L) :
              g (k + 1) ≤ Fin.cases 0 (fun j ↦ 1 + exitSteps net k j) (s k).2 := by
            have hne : ¬ (0 < (s k).1 ∧ (s k).2 = 0) := fun h ↦ henter k h.1 h.2
            dsimp only [g]
            rw [show (s' (k + 1)).2 = Fin.cases 0 (fun j ↦ if η.2 k j then j.succ else 0) (s k).2
              by simp [s', roundaboutStep_snd_add_one, hne]]
            induction hck : (s k).2 using Fin.cases with
            | zero => simp
            | succ j =>
              simp only [Fin.cases_succ]
              have hηk : η.2 k j = decide (net.q k j = 0) := by simp [η, hck]
              rw [hηk]
              by_cases hq0 : net.q k j = 0
              · simp only [hq0, decide_true, ↓reduceIte, Fin.cases_succ]
                exact Nat.add_le_add_left (exitSteps_add_one_lt net hq0).le 1
              · simp only [hq0, decide_false, Bool.false_eq_true, ↓reduceIte, Fin.cases_zero]
                exact Nat.zero_le _
          obtain ⟨k₀, hk₀⟩ := hcell_ne
          have hterm_lt :
              g (k₀ + 1) < Fin.cases 0 (fun j ↦ 1 + exitSteps net k₀ j) (s k₀).2 := by
            have hne : ¬ (0 < (s k₀).1 ∧ (s k₀).2 = 0) := fun h ↦ henter k₀ h.1 h.2
            dsimp only [g]
            rw [show (s' (k₀ + 1)).2 =
                Fin.cases 0 (fun j ↦ if η.2 k₀ j then j.succ else 0) (s k₀).2
              by simp [s', roundaboutStep_snd_add_one, hne]]
            obtain ⟨j₀, hj₀⟩ := Fin.exists_succ_eq.mpr hk₀
            rw [← hj₀, Fin.cases_succ]
            have hηk : η.2 k₀ j₀ = decide (net.q k₀ j₀ = 0) := by simp [η, ← hj₀]
            rw [hηk]
            by_cases hq0 : net.q k₀ j₀ = 0
            · simp only [hq0, decide_true, ↓reduceIte, Fin.cases_succ]
              exact Nat.add_lt_add_left (exitSteps_add_one_lt net hq0) 1
            · simp only [hq0, decide_false, Bool.false_eq_true, ↓reduceIte,
                Fin.cases_zero, Fin.cases_succ]
              exact Nat.add_pos_left Nat.one_pos _
          dsimp only [drainPotential]
          change _ + ∑ i : Fin L, g i < _
          rw [hq_eq, hshift]
          exact Nat.add_lt_add_left
            (Finset.sum_lt_sum (fun k _ ↦ hterm_le k) ⟨k₀, Finset.mem_univ k₀, hterm_lt⟩) _
      exact hstep.trans (ih (drainPotential net s') (hn ▸ hpot_lt) s' rfl)

/-- The set of states reachable from `emptyRoundaboutState L` under `roundaboutKernel net`. -/
def reachableRoundaboutSet (net : RingNetwork L) : Set (RoundaboutState L) :=
  {s | (roundaboutKernel net).Reaches (emptyRoundaboutState L) s}

/-- Membership in `reachableRoundaboutSet net` unfolds to reachability from
`emptyRoundaboutState L`. -/
@[simp, grind =]
theorem mem_reachableRoundaboutSet_iff (net : RingNetwork L) (s : RoundaboutState L) :
    s ∈ reachableRoundaboutSet net ↔ (roundaboutKernel net).Reaches (emptyRoundaboutState L) s :=
  Iff.rfl

/-- The empty state always belongs to `reachableRoundaboutSet net`. -/
theorem emptyRoundaboutState_mem_reachableRoundaboutSet (net : RingNetwork L) :
    emptyRoundaboutState L ∈ reachableRoundaboutSet net :=
  Kernel.Reaches.refl _

/-- `reachableRoundaboutSet net` is measurable. -/
theorem measurableSet_reachableRoundaboutSet (net : RingNetwork L) :
    MeasurableSet (reachableRoundaboutSet net) :=
  (Set.to_countable _).measurableSet

/-- `reachableRoundaboutSet net` is closed under transitions of `roundaboutKernel net`. -/
theorem isClosedSet_reachableRoundaboutSet (net : RingNetwork L) :
    (roundaboutKernel net).IsClosedSet (reachableRoundaboutSet net) :=
  Kernel.isClosedSet_iff_forall_reaches_mem.mpr fun _ hx _ hy ↦ hx.trans hy

/-- The restriction of `roundaboutKernel net` to `reachableRoundaboutSet net` is a Markov kernel. -/
instance instIsMarkovKernelRoundaboutSubtype (net : RingNetwork L) :
    IsMarkovKernel ((roundaboutKernel net).subtype (measurableSet_reachableRoundaboutSet net)) :=
  (Kernel.isMarkovKernel_subtype_iff_isClosedSet (measurableSet_reachableRoundaboutSet net)).mpr
    (isClosedSet_reachableRoundaboutSet net)

/-- Restricted to `reachableRoundaboutSet net`, `roundaboutKernel net` is irreducible with respect
to counting measure. -/
theorem isIrreducible_roundaboutSubtype (net : RingNetwork L) :
    ((roundaboutKernel net).subtype
      (measurableSet_reachableRoundaboutSet net)).IsIrreducible Measure.count := by
  rw [Kernel.isIrreducible_subtype_iff (measurableSet_reachableRoundaboutSet net)
    (isClosedSet_reachableRoundaboutSet net)]
  intro x hx y hy
  exact (Kernel.communicates_def x y).mpr
    ⟨(roundaboutKernel_reaches_empty net x).trans hy,
     (roundaboutKernel_reaches_empty net y).trans hx⟩

/-- Restricted to `reachableRoundaboutSet net`, `roundaboutKernel net` is aperiodic. -/
theorem isAperiodic_roundaboutSubtype (net : RingNetwork L) :
    ((roundaboutKernel net).subtype (measurableSet_reachableRoundaboutSet net)).IsAperiodic := by
  have := isIrreducible_roundaboutSubtype net
  let e : reachableRoundaboutSet net :=
    ⟨emptyRoundaboutState L, emptyRoundaboutState_mem_reachableRoundaboutSet net⟩
  refine (Kernel.isAperiodic_iff_period_eq_one e).mpr (Kernel.period_eq_one_of_pos_apply ?_)
  rw [Kernel.subtype_apply_singleton]
  exact roundaboutKernel_empty_self_pos net

/-- Stability of the stochastic ring network `net`: positive recurrence of `X¹(·)` at the empty
state (equivalently on the entire irreducible reachable communicating class). -/
def RingNetwork.IsStable (net : RingNetwork L) : Prop :=
  (roundaboutKernel net).IsPositiveRecurrent (emptyRoundaboutState L)

/-- Unfolding equivalence for `RingNetwork.IsStable`. -/
theorem RingNetwork.isStable_iff (net : RingNetwork L) :
    net.IsStable ↔ (roundaboutKernel net).IsPositiveRecurrent (emptyRoundaboutState L) :=
  Iff.rfl

/-- Five-way equivalence for stability of `roundaboutKernel net`: positive recurrence at
`emptyRoundaboutState L`, positive recurrence on all of `reachableRoundaboutSet net`, positive
recurrence of the restricted irreducible chain, existence of an invariant probability measure, and
existence and uniqueness of an invariant probability measure. -/
theorem tfae_isStable (net : RingNetwork L) :
    [ net.IsStable,
      ∀ s ∈ reachableRoundaboutSet net, (roundaboutKernel net).IsPositiveRecurrent s,
      ∀ x : reachableRoundaboutSet net,
        ((roundaboutKernel net).subtype
          (measurableSet_reachableRoundaboutSet net)).IsPositiveRecurrent x,
      ∃ π : Measure (RoundaboutState L),
        IsProbabilityMeasure π ∧ (roundaboutKernel net).Invariant π,
      ∃! π : Measure (RoundaboutState L),
        IsProbabilityMeasure π ∧ (roundaboutKernel net).Invariant π ].TFAE := by
  have hR := measurableSet_reachableRoundaboutSet net
  have hclosed := isClosedSet_reachableRoundaboutSet net
  have hirr := isIrreducible_roundaboutSubtype net
  let K := (roundaboutKernel net).subtype hR
  let e : reachableRoundaboutSet net :=
    ⟨emptyRoundaboutState L, emptyRoundaboutState_mem_reachableRoundaboutSet net⟩
  tfae_have 1 → 3 := fun h1 x ↦ by
    have he : K.IsPositiveRecurrent e :=
      (Kernel.isPositiveRecurrent_subtype_iff (roundaboutKernel net) hR e).mpr h1
    have hcomm : K.Communicates e x :=
      Kernel.isIrreducible_count_iff_forall_communicates.mp hirr e x
    exact hcomm.isPositiveRecurrent_iff.mp he
  tfae_have 3 → 2 := fun h3 s hs ↦
    (Kernel.isPositiveRecurrent_subtype_iff (roundaboutKernel net) hR ⟨s, hs⟩).mp (h3 ⟨s, hs⟩)
  tfae_have 2 → 1 := fun h2 ↦ h2 _ (emptyRoundaboutState_mem_reachableRoundaboutSet net)
  tfae_have 3 → 5 := fun h3 ↦ by
    let πs := K.excursionProbMeasure e
    have hπs_prob : IsProbabilityMeasure πs := (h3 e).isProbabilityMeasure_excursionProbMeasure
    have hπs_inv : K.Invariant πs := (h3 e).invariant_excursionProbMeasure
    let π := πs.map Subtype.val
    have hπ_prob : IsProbabilityMeasure π := inferInstance
    have hπ_inv : (roundaboutKernel net).Invariant π :=
      (Kernel.invariant_subtype_iff (roundaboutKernel net) hR hclosed πs).mp hπs_inv
    refine ⟨π, ⟨hπ_prob, hπ_inv⟩, fun π' ⟨hπ'_prob, hπ'_inv⟩ ↦ ?_⟩
    have : IsProbabilityMeasure π' := hπ'_prob
    have hnull_c : π' (reachableRoundaboutSet net)ᶜ = 0 := by
      refine (measure_null_iff_singleton (Set.to_countable _)).mpr fun s hs ↦ ?_
      have htrans : (roundaboutKernel net).IsTransient s := by
        rw [Kernel.isTransient_iff]
        intro hrec
        exact hs (hrec.reaches_of_reaches (roundaboutKernel_reaches_empty net s))
      exact Kernel.Invariant.apply_singleton_eq_zero_of_isTransient _ hπ'_inv htrans
    let πs' : Measure (reachableRoundaboutSet net) := π'.comap Subtype.val
    have hmap_πs' : πs'.map Subtype.val = π' := by
      rw [map_comap_subtype_coe hR]
      exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hnull_c)
    have hae : ∀ᵐ x ∂π', x ∈ Set.range (Subtype.val : reachableRoundaboutSet net → _) := by
      simpa only [Subtype.range_coe] using
        (ae_iff.mpr hnull_c : ∀ᵐ x ∂π', x ∈ reachableRoundaboutSet net)
    have hπs'_prob : IsProbabilityMeasure πs' :=
      (MeasurableEmbedding.subtype_coe hR).isProbabilityMeasure_comap hae
    have hπs'_inv : K.Invariant πs' :=
      (Kernel.invariant_comap_subtype_iff (roundaboutKernel net) hR hclosed π' hnull_c).mpr hπ'_inv
    have heq : πs' = πs :=
      hπs'_inv.eq_of_isProbabilityMeasure (κ := K) hπs_inv
    rw [← hmap_πs', heq]
  tfae_have 5 → 4 := fun ⟨π, hπ, _⟩ ↦ ⟨π, hπ⟩
  tfae_have 4 → 1 := fun ⟨π, hprob, hinv⟩ ↦ by
    have : IsProbabilityMeasure π := hprob
    obtain ⟨s₀, hs₀⟩ : ∃ s₀, π {s₀} ≠ 0 := by
      by_contra h
      have h0 : π = 0 := Measure.ext_iff_singleton.mpr fun s ↦ by simpa using not_exists.mp h s
      have hone : π Set.univ = 1 := measure_univ
      simp [h0] at hone
    obtain ⟨r, hr⟩ := (Kernel.reaches_def _ _).mp (roundaboutKernel_reaches_empty net s₀)
    have hempty_pos : 0 < π {emptyRoundaboutState L} := by
      have hle : (roundaboutKernel net ^ r) s₀ {emptyRoundaboutState L} * π {s₀} ≤
          π {emptyRoundaboutState L} := by
        nth_rw 2 [← hinv.pow_comp r]
        rw [Measure.bind_apply (measurableSet_singleton _) (roundaboutKernel net ^ r).aemeasurable,
          ← lintegral_singleton'
            ((roundaboutKernel net ^ r).measurable_coe (measurableSet_singleton _))]
        exact setLIntegral_le_lintegral _ _
      exact (ENNReal.mul_pos hr.ne' hs₀).trans_le hle
    have hdom : π {emptyRoundaboutState L} *
        (roundaboutKernel net).meanReturnTime (emptyRoundaboutState L) ≤ 1 := by
      simpa only [smul_apply, smul_eq_mul, Kernel.excursionMeasure_univ, measure_univ] using
        Kernel.smul_excursionMeasure_le_of_invariant hinv (emptyRoundaboutState L) Set.univ
    rw [RingNetwork.isStable_iff, Kernel.isPositiveRecurrent_iff, lt_top_iff_ne_top]
    intro htop
    rw [htop, ENNReal.mul_top hempty_pos.ne'] at hdom
    exact ENNReal.one_ne_top (top_unique hdom)
  tfae_finish

end Dynamics

/-! ### 4. Sojourn time `T_j`, expected visits `b_{ij} = 𝔼[N_{ij}]`, and marginals `π_{ij}` -/

section SojournAndMarginals

variable {L : ℕ} [NeZero L]

/-- Partial survival probability `∏_{m=0}^{k-1} (1 - q_{j+1+m, j})`, i.e., `ℙ(T_j ≥ k + 1)`. -/
noncomputable def sojournSurv (net : RingNetwork L) (j : Fin L) (k : ℕ) : ℝ :=
  ∏ m ∈ Finset.range k, (1 - net.q (j + 1 + (m : Fin L)) j)

/-- Initial survival probability `sojournSurv net j 0 = 1`. -/
@[simp, grind =]
theorem sojournSurv_zero (net : RingNetwork L) (j : Fin L) : sojournSurv net j 0 = 1 := by
  simp [sojournSurv]

/-- One-step recursion for `sojournSurv`. -/
theorem sojournSurv_succ (net : RingNetwork L) (j : Fin L) (k : ℕ) :
    sojournSurv net j (k + 1) = sojournSurv net j k * (1 - net.q (j + 1 + (k : Fin L)) j) := by
  simp [sojournSurv, Finset.prod_range_succ]

/-- Nonnegativity of `sojournSurv`. -/
theorem sojournSurv_nonneg (net : RingNetwork L) (j : Fin L) (k : ℕ) :
    0 ≤ sojournSurv net j k :=
  Finset.prod_nonneg fun _ _ ↦ net.one_sub_q_nonneg _ j

/-- `sojournSurv net j` is nonincreasing in `k`. -/
theorem sojournSurv_antitone (net : RingNetwork L) (j : Fin L) :
    Antitone (sojournSurv net j) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [sojournSurv_succ]
  exact mul_le_of_le_one_right (sojournSurv_nonneg net j k) (net.one_sub_q_le_one _ j)

/-- Full-lap multiplicative decay
`sojournSurv net j (k + L) = sojournSurv net j k * ∏_l (1 - q_{lj})`. -/
theorem sojournSurv_add_len (net : RingNetwork L) (j : Fin L) (k : ℕ) :
    sojournSurv net j (k + L) = sojournSurv net j k * ∏ l : Fin L, (1 - net.q l j) := by
  dsimp only [sojournSurv]
  rw [Finset.prod_range_add]
  congr 1
  have hshift : ∏ m ∈ Finset.range L, (1 - net.q (j + 1 + ((k + m : ℕ) : Fin L)) j) =
      ∏ m : Fin L, (1 - net.q (j + 1 + (k : Fin L) + m) j) := by
    rw [← Fin.prod_univ_eq_prod_range
      (fun m : ℕ ↦ 1 - net.q (j + 1 + ((k + m : ℕ) : Fin L)) j) L]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [Nat.cast_add, Fin.cast_val_eq_self]
    congr 2; abel
  rw [hshift]
  exact Fintype.prod_equiv (Equiv.addLeft (j + 1 + (k : Fin L)))
    (fun m ↦ 1 - net.q (j + 1 + (k : Fin L) + m) j) (fun l ↦ 1 - net.q l j) fun _ ↦ rfl

/-- Survival probability after `n` full laps equals `(∏_l (1 - q_{lj}))^n`. -/
theorem sojournSurv_mul_len (net : RingNetwork L) (j : Fin L) (n : ℕ) :
    sojournSurv net j (n * L) = (∏ l : Fin L, (1 - net.q l j)) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, sojournSurv_add_len, ih, pow_succ]

/-- Survival probability at `d + n * L` factors into `sojournSurv net j d` times the `n`-lap
power. -/
theorem sojournSurv_add_mul_len (net : RingNetwork L) (j : Fin L) (d n : ℕ) :
    sojournSurv net j (d + n * L) =
      sojournSurv net j d * (∏ l : Fin L, (1 - net.q l j)) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_mul, one_mul, ← add_assoc, sojournSurv_add_len, ih, pow_succ, mul_assoc]

/-- `sojournSurv net j k` converges to `0` as `k → ∞`. -/
theorem tendsto_sojournSurv_atTop (net : RingNetwork L) (j : Fin L) :
    Tendsto (sojournSurv net j) atTop (𝓝 0) := by
  let r : ℝ := ∏ l : Fin L, (1 - net.q l j)
  have hr0 : 0 ≤ r := net.prod_one_sub_q_nonneg j
  have hr1 : r < 1 := net.prod_one_sub_q_lt_one j
  have hpow : Tendsto (fun N : ℕ ↦ r ^ (N / L)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
      (Nat.tendsto_div_const_atTop NeZero.out)
  refine squeeze_zero (sojournSurv_nonneg net j) (fun N ↦ ?_) hpow
  have hdiv : N / L * L ≤ N := Nat.div_mul_le_self N L
  exact (sojournSurv_antitone net j hdiv).trans_eq (sojournSurv_mul_len net j (N / L))

-- `\eqref{Eqn: T_j}` (`Stability1_9_sec3.tex:46-54`).
/-- Probability mass function of the sojourn time `T_j` of a type-`j` vehicle on the roundabout:
`ℙ(T_j = 0) = 0` and `ℙ(T_j = k) = (∏_{ℓ=j+1}^{j+k-1} (1 - q_{ℓj})) q_{j+k, j}` for `k ≥ 1`. -/
noncomputable def sojournProb (net : RingNetwork L) (j : Fin L) : ℕ → ℝ
  | 0 => 0
  | k + 1 => sojournSurv net j k * net.q (j + 1 + (k : Fin L)) j

/-- Zero sojourn probability at `k = 0`. -/
@[simp, grind =]
theorem sojournProb_zero (net : RingNetwork L) (j : Fin L) : sojournProb net j 0 = 0 := rfl

/-- Evaluation of `sojournProb` at `k + 1`. -/
theorem sojournProb_succ (net : RingNetwork L) (j : Fin L) (k : ℕ) :
    sojournProb net j (k + 1) = sojournSurv net j k * net.q (j + 1 + (k : Fin L)) j := rfl

/-- Telescoping difference identity
`sojournProb net j (k + 1) = sojournSurv net j k - sojournSurv net j (k + 1)`. -/
theorem sojournProb_succ_eq_sub (net : RingNetwork L) (j : Fin L) (k : ℕ) :
    sojournProb net j (k + 1) = sojournSurv net j k - sojournSurv net j (k + 1) := by
  rw [sojournProb_succ, sojournSurv_succ]
  ring

/-- Nonnegativity of `sojournProb`. -/
theorem sojournProb_nonneg (net : RingNetwork L) (j : Fin L) (k : ℕ) :
    0 ≤ sojournProb net j k := by
  cases k with
  | zero => simp
  | succ k => exact mul_nonneg (sojournSurv_nonneg net j k) (net.q_nonneg _ j)

/-- Partial sum `∑_{k=0}^N sojournProb net j k = 1 - sojournSurv net j N`. -/
theorem sum_sojournProb_range_succ (net : RingNetwork L) (j : Fin L) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), sojournProb net j k = 1 - sojournSurv net j N := by
  rw [Finset.sum_range_succ', sojournProb_zero, add_zero]
  simp_rw [sojournProb_succ_eq_sub]
  have h := Finset.sum_range_sub' (sojournSurv net j) N
  simpa using h

/-- `sojournProb net j` is a probability distribution on `ℕ` (`HasSum ... 1`). -/
theorem hasSum_sojournProb (net : RingNetwork L) (j : Fin L) :
    HasSum (sojournProb net j) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (sojournProb_nonneg net j)]
  have hsub : Tendsto (fun N : ℕ ↦ 1 - sojournSurv net j N) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_sojournSurv_atTop net j)
  have hshift : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), sojournProb net j k)
      atTop (𝓝 1) := by
    simpa only [sum_sojournProb_range_succ] using hsub
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- Canonical `PMF ℕ` for the sojourn time `T_j` of a type-`j` vehicle. -/
noncomputable def sojournPMF (net : RingNetwork L) (j : Fin L) : PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal (sojournProb net j k),
    CompleteLattice.summable.hasSum_iff.mpr (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (sojournProb_nonneg net j)
        (hasSum_sojournProb net j).summable,
        (hasSum_sojournProb net j).tsum_eq, ENNReal.ofReal_one])⟩

/-- Pointwise evaluation of `sojournPMF`. -/
@[simp, grind =]
theorem sojournPMF_apply (net : RingNetwork L) (j : Fin L) (k : ℕ) :
    sojournPMF net j k = ENNReal.ofReal (sojournProb net j k) := rfl

/-- Tail probability identity `ℙ(T_j ≥ k + 1) = sojournSurv net j k`. -/
theorem hasSum_sojournProb_tail (net : RingNetwork L) (j : Fin L) (k : ℕ) :
    HasSum (fun m : ℕ ↦ sojournProb net j (k + 1 + m)) (sojournSurv net j k) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun m ↦ sojournProb_nonneg net j _)]
  have hpart (N : ℕ) :
      ∑ m ∈ Finset.range N, sojournProb net j (k + 1 + m) =
        sojournSurv net j k - sojournSurv net j (k + N) := by
    have hstep (m : ℕ) :
        sojournProb net j (k + 1 + m) =
          sojournSurv net j (k + m) - sojournSurv net j (k + (m + 1)) := by
      rw [show k + 1 + m = k + m + 1 by omega, show k + (m + 1) = k + m + 1 by omega]
      exact sojournProb_succ_eq_sub net j (k + m)
    simp_rw [hstep]
    have h := Finset.sum_range_sub' (fun m ↦ sojournSurv net j (k + m)) N
    simpa [add_zero] using h
  simp_rw [hpart]
  have ht : Tendsto (fun n : ℕ ↦ sojournSurv net j k - sojournSurv net j (k + n))
      atTop (𝓝 (sojournSurv net j k - 0)) := by
    refine tendsto_const_nhds.sub ?_
    simpa only [Function.comp_def, add_comm] using
      (tendsto_sojournSurv_atTop net j).comp (tendsto_add_atTop_nat k)
  simpa only [sub_zero] using ht

/-- Number of visits `N_{ij}` to cell `i` by a type-`j` vehicle given sojourn time `t = T_j`. -/
def visitsGivenSojourn (i j : Fin L) (t : ℕ) : ℕ :=
  ((Finset.range t).filter fun m : ℕ ↦ j + 1 + (m : Fin L) = i).card

private lemma visitsGivenSojourn_eq_card_nat (i j : Fin L) (t : ℕ) :
    visitsGivenSojourn i j t =
      ((Finset.range t).filter fun m : ℕ ↦ m % L = (i - (j + 1) : Fin L).val).card := by
  dsimp [visitsGivenSojourn]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
  intro _
  constructor
  · intro hm
    have heq : (m : Fin L) = i - (j + 1) := eq_sub_of_add_eq' hm
    have hv := congrArg Fin.val heq
    simpa [Fin.val_natCast] using hv
  · intro hm
    have heq : (m : Fin L) = i - (j + 1) := Fin.ext (by simpa [Fin.val_natCast] using hm)
    exact add_eq_of_eq_sub' heq

private lemma visitsGivenSojourn_ennreal_eq_tsum (i j : Fin L) (t : ℕ) :
    (visitsGivenSojourn i j t : ℝ≥0∞) =
      ∑' n : ℕ, if (i - (j + 1) : Fin L).val + 1 + n * L ≤ t then (1 : ℝ≥0∞) else 0 := by
  rw [visitsGivenSojourn_eq_card_nat]
  let d : ℕ := (i - (j + 1) : Fin L).val
  have hd_lt : d < L := Fin.isLt _
  have hfin : (Finset.range t).filter (fun m : ℕ ↦ m % L = d) =
      ((Finset.range t).filter (fun n : ℕ ↦ d + 1 + n * L ≤ t)).image
        (fun n ↦ d + n * L) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hmt, hmod⟩
      refine ⟨m / L, ⟨(Nat.div_le_self m L).trans_lt hmt, ?_⟩, ?_⟩
      · have hdm : m = d + (m / L) * L := by
          have hd_eq := (Nat.div_add_mod m L).symm
          rw [hmod, add_comm, mul_comm] at hd_eq
          exact hd_eq
        omega
      · have hd_eq := (Nat.div_add_mod m L).symm
        rw [hmod, add_comm, mul_comm] at hd_eq
        exact hd_eq.symm
    · rintro ⟨n, ⟨_, hle⟩, rfl⟩
      refine ⟨by omega, ?_⟩
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd_lt]
  have hinj : Function.Injective (fun n : ℕ ↦ d + n * L) := fun a b hab ↦
    Nat.eq_of_mul_eq_mul_right (NeZero.pos L) (Nat.add_left_cancel hab)
  rw [hfin, Finset.card_image_of_injective _ hinj]
  have htsum : (∑' n : ℕ, if d + 1 + n * L ≤ t then (1 : ℝ≥0∞) else 0) =
      ∑ n ∈ (Finset.range t).filter (fun n : ℕ ↦ d + 1 + n * L ≤ t), (1 : ℝ≥0∞) := by
    have hhas : HasSum (fun n : ℕ ↦ if d + 1 + n * L ≤ t then (1 : ℝ≥0∞) else 0)
        (∑ n ∈ (Finset.range t).filter (fun n : ℕ ↦ d + 1 + n * L ≤ t),
          if d + 1 + n * L ≤ t then (1 : ℝ≥0∞) else 0) := by
      refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_range, not_and] at hn
      by_cases hlt : d + 1 + n * L ≤ t
      · exfalso
        have hnL : n < t := by
          have hpos : 0 < L := NeZero.pos L
          have : n ≤ n * L := Nat.le_mul_of_pos_right n hpos
          omega
        exact (hn hnL) hlt
      · simp [hlt]
    rw [hhas.tsum_eq]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    simp only [Finset.mem_filter] at hn
    simp [hn.2]
  rw [htsum, Finset.sum_const, nsmul_one]

-- `\eqref{Eqn: b_ij}` (`Stability1_9_sec3.tex:95-108`).
/-- Expected number of visits `b_{ij}` to cell `i` by a type-`j` vehicle. -/
noncomputable def b (net : RingNetwork L) (i j : Fin L) : ℝ :=
  sojournSurv net j (i - (j + 1) : Fin L).val / (1 - ∏ l : Fin L, (1 - net.q l j))

/-- Unfolding identity for `b`. -/
theorem b_def (net : RingNetwork L) (i j : Fin L) :
    b net i j = sojournSurv net j (i - (j + 1) : Fin L).val /
      (1 - ∏ l : Fin L, (1 - net.q l j)) := rfl

/-- Nonnegativity of `b net i j`. -/
theorem b_nonneg (net : RingNetwork L) (i j : Fin L) : 0 ≤ b net i j :=
  div_nonneg (sojournSurv_nonneg net j _) (net.one_sub_prod_pos j).le

/-- Strict positivity of `b net i j` when `sojournSurv` to cell `i` is positive. -/
theorem b_pos_of_mem_range {net : RingNetwork L} (i j : Fin L)
    (h : 0 < sojournSurv net j (i - (j + 1) : Fin L).val) : 0 < b net i j :=
  div_pos h (net.one_sub_prod_pos j)

private lemma val_sub_add_one_eq (i j : Fin L) :
    (i - (j + 1) : Fin L).val =
      if i ≤ j then i.val + L - j.val - 1 else i.val - j.val - 1 := by
  have hiL : i.val < L := i.isLt
  have hjL : j.val < L := j.isLt
  by_cases hj1 : j.val + 1 = L
  · have hj0 : j + 1 = 0 := by ext; simp [Fin.val_add, hj1]
    have hij : i ≤ j := Fin.le_def.mpr (by omega)
    rw [hj0, sub_zero]
    simp only [hij, ↓reduceIte]
    omega
  · have hj1_lt : j.val + 1 < L := by omega
    have hj1_val : (j + 1 : Fin L).val = j.val + 1 := by
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt hj1_lt]
    by_cases hij : i ≤ j
    · simp only [hij, ↓reduceIte]
      rw [Fin.val_sub, hj1_val]
      have hij' : i.val ≤ j.val := hij
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [hij, ↓reduceIte]
      rw [Fin.val_sub, hj1_val]
      have hij' : j.val < i.val := not_le.mp hij
      have hsub : L - (j.val + 1) + i.val = L + (i.val - (j.val + 1)) := by omega
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega

-- `\eqref{Eqn: b_ij}` (`Stability1_9_sec3.tex:95-108`).
/-- Explicit two-branch product formula for `b net i j` distinguishing `i ≤ j` vs `j < i`. -/
theorem b_eq_piecewise (net : RingNetwork L) (i j : Fin L) :
    b net i j =
      (if i ≤ j then
        ∏ m ∈ Finset.range (i.val + L - j.val - 1), (1 - net.q (j + 1 + (m : Fin L)) j)
      else
        ∏ m ∈ Finset.range (i.val - j.val - 1), (1 - net.q (j + 1 + (m : Fin L)) j)) /
        (1 - ∏ l : Fin L, (1 - net.q l j)) := by
  rw [b_def, sojournSurv, val_sub_add_one_eq]
  split_ifs <;> rfl

private lemma tsum_ite_ge_ennreal (g : ℕ → ℝ≥0∞) (m₀ : ℕ) :
    (∑' t : ℕ, if m₀ ≤ t then g t else 0) = ∑' m : ℕ, g (m₀ + m) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
  refine le_antisymm (iSup_le fun N ↦ ?_) (iSup_le fun N ↦ ?_)
  · refine le_iSup_of_le N ?_
    calc ∑ t ∈ Finset.range N, (if m₀ ≤ t then g t else 0)
        ≤ ∑ t ∈ Finset.range (m₀ + N), (if m₀ ≤ t then g t else 0) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left N m₀))
      _ = ∑ t ∈ Finset.range m₀, (if m₀ ≤ t then g t else 0) +
            ∑ m ∈ Finset.range N, (if m₀ ≤ m₀ + m then g (m₀ + m) else 0) :=
          Finset.sum_range_add _ m₀ N
      _ = ∑ m ∈ Finset.range N, g (m₀ + m) := by
          have h0 : ∑ t ∈ Finset.range m₀, (if m₀ ≤ t then g t else 0) = 0 :=
            Finset.sum_eq_zero fun t ht ↦ by simp [not_le.mpr (Finset.mem_range.mp ht)]
          rw [h0, zero_add]
          exact Finset.sum_congr rfl fun m _ ↦ by simp
  · refine le_iSup_of_le (m₀ + N) ?_
    rw [Finset.sum_range_add]
    have h0 : ∑ t ∈ Finset.range m₀, (if m₀ ≤ t then g t else 0) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by simp [not_le.mpr (Finset.mem_range.mp ht)]
    rw [h0, zero_add]
    exact le_of_eq (Finset.sum_congr rfl fun m _ ↦ by simp)

-- `\label{Lemma: EN_ij}` (`Stability1_9_sec3.tex:125-154`).
/-- Series identity `∑_{t ≥ 0} ℙ(T_j = t) · visitsGivenSojourn i j t = b_{ij}` for expected cell
visits. -/
theorem hasSum_sojournProb_mul_visits (net : RingNetwork L) (i j : Fin L) :
    HasSum (fun t : ℕ ↦ sojournProb net j t * (visitsGivenSojourn i j t : ℝ)) (b net i j) := by
  let d : ℕ := (i - (j + 1) : Fin L).val
  let r : ℝ := ∏ l : Fin L, (1 - net.q l j)
  have hr0 : 0 ≤ r := net.prod_one_sub_q_nonneg j
  have hr1 : r < 1 := net.prod_one_sub_q_lt_one j
  have htsum_enn :
      ∑' t : ℕ, ENNReal.ofReal (sojournProb net j t * (visitsGivenSojourn i j t : ℝ)) =
        ENNReal.ofReal (b net i j) := by
    have hsplit (t : ℕ) :
        ENNReal.ofReal (sojournProb net j t * (visitsGivenSojourn i j t : ℝ)) =
          ENNReal.ofReal (sojournProb net j t) * (visitsGivenSojourn i j t : ℝ≥0∞) := by
      rw [ENNReal.ofReal_mul (sojournProb_nonneg net j t), ENNReal.ofReal_natCast]
    simp_rw [hsplit, visitsGivenSojourn_ennreal_eq_tsum, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    have hinner (n : ℕ) :
        (∑' t : ℕ, ENNReal.ofReal (sojournProb net j t) *
          if d + 1 + n * L ≤ t then (1 : ℝ≥0∞) else 0) =
          ENNReal.ofReal (sojournSurv net j d * r ^ n) := by
      have hterm (t : ℕ) :
          (ENNReal.ofReal (sojournProb net j t) *
            if d + 1 + n * L ≤ t then (1 : ℝ≥0∞) else 0) =
            if d + 1 + n * L ≤ t then ENNReal.ofReal (sojournProb net j t) else 0 := by
        split_ifs <;> simp
      calc (∑' t : ℕ, ENNReal.ofReal (sojournProb net j t) *
            if d + 1 + n * L ≤ t then (1 : ℝ≥0∞) else 0)
          = ∑' t : ℕ, if d + 1 + n * L ≤ t then ENNReal.ofReal (sojournProb net j t) else 0 :=
            tsum_congr hterm
        _ = ∑' m : ℕ, ENNReal.ofReal (sojournProb net j (d + 1 + n * L + m)) :=
            tsum_ite_ge_ennreal (fun t ↦ ENNReal.ofReal (sojournProb net j t)) (d + 1 + n * L)
        _ = ∑' m : ℕ, ENNReal.ofReal (sojournProb net j (d + n * L + 1 + m)) := by
            refine tsum_congr fun m ↦ ?_
            rw [show d + 1 + n * L + m = d + n * L + 1 + m by omega]
        _ = ENNReal.ofReal (∑' m : ℕ, sojournProb net j (d + n * L + 1 + m)) :=
            (ENNReal.ofReal_tsum_of_nonneg (f := fun m ↦ sojournProb net j (d + n * L + 1 + m))
              (fun m ↦ sojournProb_nonneg net j _)
              (hasSum_sojournProb_tail net j (d + n * L)).summable).symm
        _ = ENNReal.ofReal (sojournSurv net j (d + n * L)) := by
            rw [(hasSum_sojournProb_tail net j (d + n * L)).tsum_eq]
        _ = ENNReal.ofReal (sojournSurv net j d * r ^ n) := by
            rw [sojournSurv_add_mul_len]
    calc (∑' n : ℕ, ∑' t : ℕ, ENNReal.ofReal (sojournProb net j t) *
          if d + 1 + n * L ≤ t then (1 : ℝ≥0∞) else 0)
        = ∑' n : ℕ, ENNReal.ofReal (sojournSurv net j d * r ^ n) := tsum_congr hinner
      _ = ENNReal.ofReal (∑' n : ℕ, sojournSurv net j d * r ^ n) :=
          (ENNReal.ofReal_tsum_of_nonneg (f := fun n ↦ sojournSurv net j d * r ^ n)
            (fun n ↦ mul_nonneg (sojournSurv_nonneg net j d) (pow_nonneg hr0 n))
            ((hasSum_geometric_of_lt_one hr0 hr1).mul_left _).summable).symm
      _ = ENNReal.ofReal (b net i j) := by
          rw [((hasSum_geometric_of_lt_one hr0 hr1).mul_left (sojournSurv net j d)).tsum_eq,
            ← div_eq_mul_inv]
          rfl
  have hs_ne : (∑' t : ℕ, ENNReal.ofReal (sojournProb net j t * (visitsGivenSojourn i j t : ℝ))) ≠
      ∞ := htsum_enn ▸ ENNReal.ofReal_ne_top
  have hs : Summable fun t : ℕ ↦ sojournProb net j t * (visitsGivenSojourn i j t : ℝ) :=
    (ENNReal.summable_toReal hs_ne).congr fun t ↦
      ENNReal.toReal_ofReal (mul_nonneg (sojournProb_nonneg net j t) (Nat.cast_nonneg _))
  have heq : ∑' t : ℕ, sojournProb net j t * (visitsGivenSojourn i j t : ℝ) = b net i j := by
    have hof : ENNReal.ofReal (∑' t : ℕ, sojournProb net j t * (visitsGivenSojourn i j t : ℝ)) =
        ENNReal.ofReal (b net i j) := by
      rw [ENNReal.ofReal_tsum_of_nonneg
        (fun t ↦ mul_nonneg (sojournProb_nonneg net j t) (Nat.cast_nonneg _)) hs]
      exact htsum_enn
    exact (ENNReal.ofReal_eq_ofReal_iff
      (tsum_nonneg fun t ↦ mul_nonneg (sojournProb_nonneg net j t) (Nat.cast_nonneg _))
      (b_nonneg net i j)).mp hof
  exact heq ▸ hs.hasSum

-- `\label{Lemma: EN_ij}` (`Stability1_9_sec3.tex:125-154`).
/-- Bochner integral form of expected cell visits:
`∫ t, N_{ij}(t) ∂(sojournPMF net j) = b_{ij}`. -/
theorem expectation_visits_eq_b (net : RingNetwork L) (i j : Fin L) :
    ∫ t, (visitsGivenSojourn i j t : ℝ) ∂(sojournPMF net j).toMeasure = b net i j := by
  have hsum := hasSum_sojournProb_mul_visits net i j
  have hpmf (t : ℕ) : (sojournPMF net j).toMeasure.real {t} = sojournProb net j t := by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton t),
      sojournPMF_apply, ENNReal.toReal_ofReal (sojournProb_nonneg net j t)]
  have hint : Integrable (fun t : ℕ ↦ (visitsGivenSojourn i j t : ℝ))
      (sojournPMF net j).toMeasure := by
    rw [← Measure.sum_smul_dirac (sojournPMF net j).toMeasure,
      integrable_sum_dirac_iff (fun t ↦ measure_ne_top _ _)]
    refine hsum.summable.congr fun t ↦ ?_
    rw [← Measure.real_def, hpmf t, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [integral_countable hint]
  simpa [hpmf, smul_eq_mul, mul_comm] using hsum.tsum_eq

/-- Ring recurrence for expected visit counts:
`b_{k+1, j} = 1_{k = j} + (1 - q_{kj}) b_{kj}`. -/
theorem b_ring_equation (net : RingNetwork L) (k j : Fin L) :
    b net (k + 1) j = (if k = j then 1 else 0) + (1 - net.q k j) * b net k j := by
  let r : ℝ := ∏ l : Fin L, (1 - net.q l j)
  have hden : 1 - r ≠ 0 := (net.one_sub_prod_pos j).ne'
  dsimp only [b]
  have h1r : (if k = j then 1 else 0) +
      (1 - net.q k j) * (sojournSurv net j (k - (j + 1) : Fin L).val / (1 - r)) =
      ((if k = j then 1 - r else 0) +
        (1 - net.q k j) * sojournSurv net j (k - (j + 1) : Fin L).val) / (1 - r) := by
    by_cases h : k = j
    · simp only [h, ↓reduceIte]
      rw [add_div, div_self hden, mul_div_assoc]
    · simp only [h, ↓reduceIte, zero_add, mul_div_assoc]
  rw [h1r]
  congr 1
  have hneg1 : (-1 : Fin L).val = L - 1 := by
    have hL : 1 ≤ L := NeZero.pos L
    rcases eq_or_ne L 1 with rfl | hL1
    · simp
    · have h10 : (1 : Fin L) ≠ 0 := by
        intro h
        have hv := congrArg Fin.val h
        rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < L)] at hv
        omega
      simp only [Fin.val_neg, h10, ↓reduceIte, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L)]
  by_cases hkj : k = j
  · subst hkj
    have hL : 1 ≤ L := NeZero.pos L
    have hsub1 : (k + 1 - (k + 1) : Fin L).val = 0 := by simp
    have hsub0 : (k - (k + 1) : Fin L).val = L - 1 := by
      have hk : k - (k + 1) = (-1 : Fin L) := by abel
      rw [hk, hneg1]
    have hsurvL : (1 - net.q k k) * sojournSurv net k (L - 1) = r := by
      have hsucc : sojournSurv net k L = sojournSurv net k (L - 1) * (1 - net.q k k) := by
        have hstep := sojournSurv_succ net k (L - 1)
        rw [Nat.sub_add_cancel hL] at hstep
        have hL1 : 1 + ((L - 1 : ℕ) : Fin L) = 0 := by
          apply Fin.ext
          rw [Fin.val_add, Fin.val_one', Fin.val_natCast, Nat.mod_add_mod, Nat.add_mod_mod,
            add_comm 1, Nat.sub_add_cancel hL, Fin.val_zero, Nat.mod_self]
        rwa [add_assoc, hL1, add_zero] at hstep
      have hL_eq : sojournSurv net k L = r := by
        simpa [sojournSurv_zero] using sojournSurv_add_len net k 0
      linarith
    simp only [↓reduceIte, hsub1, sojournSurv_zero, hsub0, hsurvL]
    ring
  · have hne : (k - (j + 1) : Fin L) ≠ -1 := fun h ↦ hkj <| by
      have hk : k = (-1 : Fin L) + (j + 1) := eq_add_of_sub_eq h
      rw [hk]; abel
    have hlt : (k - (j + 1) : Fin L).val + 1 < L := by
      have hle : (k - (j + 1) : Fin L).val < L := Fin.isLt _
      by_contra hge
      have heq : (k - (j + 1) : Fin L).val = L - 1 := by omega
      exact hne (Fin.ext (by rw [hneg1]; exact heq))
    have hsub1 : ((k + 1) - (j + 1) : Fin L).val = (k - (j + 1) : Fin L).val + 1 := by
      rw [show (k + 1) - (j + 1) = (k - (j + 1)) + 1 by abel, Fin.val_add, Fin.val_one',
        Nat.add_mod_mod, Nat.mod_eq_of_lt hlt]
    have hstep := sojournSurv_succ net j (k - (j + 1) : Fin L).val
    have hind : j + 1 + ((k - (j + 1) : Fin L).val : Fin L) = k := by
      rw [Fin.cast_val_eq_self, add_sub_cancel]
    simp only [hkj, ↓reduceIte, zero_add, hsub1, hstep, hind, mul_comm]

-- `\eqref{Eqn: pi_ij}` (`Stability1_9_sec3.tex:67-72`).
/-- Offered-load / marginal stationary cell distribution `π_{ij}`: `π_{ij} = b_{ij} p_j` for
`j ∈ {1, ..., L}` (`c = j.succ`) and `π_{i0} = 1 - ∑_j b_{ij} p_j` (`c = 0`). -/
noncomputable def marginalStationaryProb (net : RingNetwork L) (i : Fin L) (c : Fin (L + 1)) :
    ℝ :=
  Fin.cases (1 - ∑ j : Fin L, b net i j * net.p j) (fun j ↦ b net i j * net.p j) c

/-- Evaluation of `marginalStationaryProb` at `c = 0` (empty cell). -/
theorem marginalStationaryProb_zero (net : RingNetwork L) (i : Fin L) :
    marginalStationaryProb net i 0 = 1 - ∑ j : Fin L, b net i j * net.p j := rfl

/-- Evaluation of `marginalStationaryProb` at `c = j.succ` (cell occupied by type `j`). -/
@[simp, grind =]
theorem marginalStationaryProb_succ (net : RingNetwork L) (i j : Fin L) :
    marginalStationaryProb net i j.succ = b net i j * net.p j := rfl

/-- For every cell `i`, the marginal weights `π_{ic}` sum to `1` over `c ∈ {0, ..., L}`. -/
theorem sum_marginalStationaryProb (net : RingNetwork L) (i : Fin L) :
    ∑ c : Fin (L + 1), marginalStationaryProb net i c = 1 := by
  rw [Fin.sum_univ_succ, marginalStationaryProb_zero]
  simp

end SojournAndMarginals

end Papers.arxiv_2206_07006
