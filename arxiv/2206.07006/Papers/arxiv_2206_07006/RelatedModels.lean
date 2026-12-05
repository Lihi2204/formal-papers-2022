module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaap Storm, Wouter Kager, Michel Mandjes,
   Sem Borst, "Stability of a Stochastic Ring Network", arXiv:2206.07006 (v1),
   https://arxiv.org/abs/2206.07006, DOI: https://doi.org/10.1016/j.peva.2023.102355. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2206_07006.Model
public import TauCeti.Probability.Process.MarkovChain

import TauCeti.Probability.MarkovChain.Occupation

/-!
# Stochastic Ring Network: Related Models (`[storm2020]` Coupling & General Routing)

Formalization of Sections 6.2 (`\label{subsec: roundabout model}`), 6.3
(`\label{subsec: model extensions}`), and Appendix A (`\label{Prop: coupling old new model}`)
of *Stability of a Stochastic Ring Network* (`arXiv:2206.07006v1`, Pieter Jacob Storm, Wouter
Kager, Michel Mandjes, Sem Borst). Section 6.1 (slotted-ring model) is formalized in the sibling
module `Papers.«arxiv-2206.07006».SlottedRing`.

## Main declarations

* **Section 6.2 & Appendix A (`[storm2020]` roundabout model and coupling)**:
  `oldRoundaboutStep`, `oldRoundaboutKernel`,
  `oldRoundaboutKernel_reaches_empty`,
  `oldRoundaboutKernel_empty_self_pos`,
  `arrBox`, `finite_arrBox`,
  `roundaboutKernel_communicates_empty_of_arrBox`,
  `StormCouplingSpace`, `stormCouplingMeasure`,
  `stormArrivalNoise`, `stepNoiseOfSlice`,
  `oldCoupledChain`, `newCoupledChain`,
  `coupledInitMeasure`, `hasLaw_oldCoupledChain`,
  `hasLaw_newCoupledChain`, `coupling_old_new_model`,
  `coupling_old_new_model_queue_diff_le_one`,
  `isStable_iff_oldRoundaboutKernel_isPositiveRecurrent`.
* **Section 6.3 (General sojourn-time routing)**:
  `generalVisitsExpected`, `generalVisitsExpected_integrable`,
  `general_expectation_visits_eq`,
  `general_expectation_visits_eq_of_finite_support`,
  `general_expectation_visits_sojournPMF_eq_b`.

## Source correspondence

In `arXiv:2206.07006`:
* `Stability1_9_sec6.tex` (`\label{subsec: roundabout model}`,
  `\label{Prop: coupling old new model}`, `\label{subsec: model extensions}`).
* `Stability1_9_secA.tex` (`\label{Eqn: old model queue}`, `\label{Eqn: old model cell}`,
  `\label{Eqn: coupling 2 property}`).
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal BigOperators Topology Fin.NatCast unitInterval

namespace Papers.arxiv_2206_07006

/-! ### 1. Section 6.2 & Appendix A: `[storm2020]` roundabout model and sample-path coupling -/

section OldRoundabout

variable {L : ℕ} [NeZero L]

-- `Stability1_9_secA.tex` (`\label{Eqn: old model queue}`–`\label{Eqn: old model cell}`).
/-- Deterministic one-step cellular automaton update `(s, η) ↦ s'` for the immediate-entry
roundabout model. -/
def oldRoundaboutStep (s : RoundaboutState L) (η : StepNoise L) : RoundaboutState L :=
  fun i ↦
    let q_i := (s i).1; let c_i := (s i).2; let k := i - 1
    (q_i - (if 0 < q_i ∧ c_i = 0 ∧ ¬η.1 i then 1 else 0) + (if c_i ≠ 0 ∧ η.1 i then 1 else 0),
      if (0 < (s k).1 ∧ (s k).2 = 0) ∨ ((s k).1 = 0 ∧ (s k).2 = 0 ∧ η.1 k) then k.succ
      else Fin.cases 0 (fun j ↦ if η.2 k j then j.succ else 0) (s k).2)

/-- Coordinatewise unfolding of `oldRoundaboutStep`. -/
theorem oldRoundaboutStep_def (s : RoundaboutState L) (η : StepNoise L) (i : Fin L) :
    oldRoundaboutStep s η i =
      ((s i).1 - (if 0 < (s i).1 ∧ (s i).2 = 0 ∧ ¬η.1 i then 1 else 0) +
          (if (s i).2 ≠ 0 ∧ η.1 i then 1 else 0),
        if (0 < (s (i - 1)).1 ∧ (s (i - 1)).2 = 0) ∨
            ((s (i - 1)).1 = 0 ∧ (s (i - 1)).2 = 0 ∧ η.1 (i - 1)) then (i - 1).succ
        else Fin.cases 0 (fun j ↦ if η.2 (i - 1) j then j.succ else 0) (s (i - 1)).2) := rfl

/-- First-coordinate (queue-length) evolution under `oldRoundaboutStep`. -/
@[simp, grind =]
theorem oldRoundaboutStep_fst (s : RoundaboutState L) (η : StepNoise L) (i : Fin L) :
    (oldRoundaboutStep s η i).1 =
      (s i).1 - (if 0 < (s i).1 ∧ (s i).2 = 0 ∧ ¬η.1 i then 1 else 0) +
        (if (s i).2 ≠ 0 ∧ η.1 i then 1 else 0) := rfl

/-- Second-coordinate (cell-state) evolution at cell `k + 1` under `oldRoundaboutStep`. -/
@[simp, grind =]
theorem oldRoundaboutStep_snd_add_one (s : RoundaboutState L) (η : StepNoise L) (k : Fin L) :
    (oldRoundaboutStep s η (k + 1)).2 =
      if (0 < (s k).1 ∧ (s k).2 = 0) ∨ ((s k).1 = 0 ∧ (s k).2 = 0 ∧ η.1 k) then k.succ
      else Fin.cases 0 (fun j ↦ if η.2 k j then j.succ else 0) (s k).2 := by
  simp [oldRoundaboutStep_def]

private lemma oldRoundaboutStep_eq_roundaboutStep_of_no_arr (s : RoundaboutState L)
    (η : StepNoise L) (hη : ∀ i, η.1 i = false) :
    oldRoundaboutStep s η = roundaboutStep s η := by
  ext i <;> simp [oldRoundaboutStep_def, roundaboutStep_def, hη]

/-- Markov transition kernel `X̃` of the immediate-entry roundabout cellular automaton. -/
noncomputable def oldRoundaboutKernel (net : RingNetwork L) :
    Kernel (RoundaboutState L) (RoundaboutState L) :=
  innovationKernel oldRoundaboutStep (stepNoiseWeight net)
    ⟨stepNoiseWeight_nonneg net, sum_stepNoiseWeight_eq_one net⟩

/-- `oldRoundaboutKernel net` is a Markov kernel on `RoundaboutState L`. -/
instance instIsMarkovKernelOldRoundaboutKernel (net : RingNetwork L) :
    IsMarkovKernel (oldRoundaboutKernel net) :=
  inferInstanceAs (IsMarkovKernel (innovationKernel oldRoundaboutStep (stepNoiseWeight net) _))

/-- Singleton transition probability of `oldRoundaboutKernel` via `innovationTransition`. -/
@[simp, grind =]
theorem oldRoundaboutKernel_apply_singleton (net : RingNetwork L) (s s' : RoundaboutState L) :
    oldRoundaboutKernel net s {s'} =
      ENNReal.ofReal (innovationTransition oldRoundaboutStep (stepNoiseWeight net) s s') :=
  innovationKernel_apply_singleton oldRoundaboutStep (stepNoiseWeight net) _ s s'

/-- Positive-weight step outcomes produce positive one-step transition mass. -/
theorem oldRoundaboutKernel_step_pos (net : RingNetwork L) (s : RoundaboutState L) {η : StepNoise L}
    (hη : 0 < stepNoiseWeight net η) :
    0 < oldRoundaboutKernel net s {oldRoundaboutStep s η} := by
  classical
  rw [oldRoundaboutKernel_apply_singleton, ENNReal.ofReal_pos, innovationTransition_eq_sum_ite]
  exact lt_of_lt_of_le (by simpa using hη)
    (Finset.single_le_sum (fun a _ ↦ by split_ifs; exacts [stepNoiseWeight_nonneg net a, le_rfl])
      (Finset.mem_univ η))

/-- The empty state transitions to itself with strictly positive probability in one step. -/
theorem oldRoundaboutKernel_empty_self_pos (net : RingNetwork L) :
    0 < oldRoundaboutKernel net (emptyRoundaboutState L) {emptyRoundaboutState L} := by
  let η : StepNoise L := (fun _ ↦ false, fun i j ↦ decide (net.q i j ≤ 1 / 2))
  have hstep : oldRoundaboutStep (emptyRoundaboutState L) η = emptyRoundaboutState L := by
    ext i <;> simp [oldRoundaboutStep_def, η]
  rw [← hstep]; refine oldRoundaboutKernel_step_pos net _ ?_; rw [stepNoiseWeight_def]
  refine mul_pos (Finset.prod_pos fun i _ ↦ by simpa [η] using net.one_sub_p_pos i)
    (Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ ?_)
  dsimp only [η]; split_ifs with hq <;> rw [decide_eq_true_eq] at hq <;> linarith

private noncomputable def oldExitSteps (net : RingNetwork L) (i j : Fin L) : ℕ :=
  Nat.find (⟨((net.exists_q_pos j).choose - i).val, by
    simpa [Fin.cast_val_eq_self, add_sub_cancel] using (net.exists_q_pos j).choose_spec⟩ :
    ∃ m : ℕ, 0 < net.q (i + (m : Fin L)) j)

private lemma oldExitSteps_lt (net : RingNetwork L) (i j : Fin L) : oldExitSteps net i j < L :=
  (Nat.find_min' _ (m := ((net.exists_q_pos j).choose - i).val) (by
    simpa [Fin.cast_val_eq_self, add_sub_cancel] using (net.exists_q_pos j).choose_spec)).trans_lt
    (Fin.isLt _)

private lemma oldExitSteps_add_one_lt (net : RingNetwork L) {i j : Fin L} (hq0 : net.q i j = 0) :
    oldExitSteps net (i + 1) j < oldExitSteps net i j := by
  have hq := Nat.find_spec (⟨((net.exists_q_pos j).choose - i).val, by
    simpa [Fin.cast_val_eq_self, add_sub_cancel] using (net.exists_q_pos j).choose_spec⟩ :
    ∃ m : ℕ, 0 < net.q (i + (m : Fin L)) j)
  have hpos : 0 < oldExitSteps net i j := by
    by_contra h0; have heq : oldExitSteps net i j = 0 := by omega
    change 0 < net.q (i + (oldExitSteps net i j : Fin L)) j at hq
    rw [heq, Nat.cast_zero, add_zero, hq0] at hq; exact lt_irrefl 0 hq
  have hex : ∃ m : ℕ, 0 < net.q ((i + 1) + (m : Fin L)) j :=
    ⟨((net.exists_q_pos j).choose - (i + 1)).val, by
      simpa [Fin.cast_val_eq_self, add_sub_cancel] using (net.exists_q_pos j).choose_spec⟩
  refine (Nat.find_min' hex ?_).trans_lt (Nat.sub_lt hpos one_pos)
  have hidx : (i + 1) + ((oldExitSteps net i j - 1 : ℕ) : Fin L) =
      i + (oldExitSteps net i j : Fin L) := by
    rw [add_assoc, add_comm 1]; congr 1; apply Fin.ext
    rw [Fin.val_add, Fin.val_natCast, Fin.val_natCast, Fin.val_one',
      Nat.mod_add_mod, Nat.add_mod_mod, Nat.sub_add_cancel hpos]
  rwa [hidx]

private noncomputable def oldDrainPotential (net : RingNetwork L) (s : RoundaboutState L) : ℕ :=
  (L * (L + 1) + 1) * (∑ i : Fin L, (s i).1) +
    ∑ i : Fin L, Fin.cases 0 (fun j ↦ 1 + oldExitSteps net i j) (s i).2

private lemma oldDrainPotential_lt_of_drainStep (net : RingNetwork L) {s : RoundaboutState L}
    (hs0 : s ≠ emptyRoundaboutState L) :
    let η : StepNoise L := (fun _ ↦ false, fun i j ↦
      if (s i).2 = j.succ then decide (net.q i j = 0) else decide (net.q i j ≤ 1 / 2))
    0 < stepNoiseWeight net η ∧
      oldDrainPotential net (oldRoundaboutStep s η) < oldDrainPotential net s := by
  classical
  intro η
  have hη_pos : 0 < stepNoiseWeight net η := by
    rw [stepNoiseWeight_def]
    refine mul_pos (Finset.prod_pos fun i _ ↦ by simpa [η] using net.one_sub_p_pos i)
      (Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ ?_)
    dsimp only [η]; by_cases hcell : (s i).2 = j.succ
    · simp only [hcell, ↓reduceIte]; by_cases hq0 : net.q i j = 0
      · simp [hq0]
      · simp only [hq0, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact lt_of_le_of_ne (net.q_nonneg i j) (Ne.symm hq0)
    · simp only [hcell, ↓reduceIte]; split_ifs with hq <;> rw [decide_eq_true_eq] at hq <;> linarith
  refine ⟨hη_pos, ?_⟩; let s' := oldRoundaboutStep s η
  have hs'_eq : s' = roundaboutStep s η :=
    oldRoundaboutStep_eq_roundaboutStep_of_no_arr s η fun _ ↦ rfl
  have hq_le (i : Fin L) : (s' i).1 ≤ (s i).1 := by rw [hs'_eq]; simp [roundaboutStep_fst, η]
  have hcell_bound :
      ∑ i : Fin L, Fin.cases 0 (fun j ↦ 1 + oldExitSteps net i j) (s' i).2 ≤ L * (L + 1) := by
    calc ∑ i : Fin L, Fin.cases 0 (fun j ↦ 1 + oldExitSteps net i j) (s' i).2
        ≤ ∑ _i : Fin L, (L + 1) := Finset.sum_le_sum fun i _ ↦ by
          induction hci : (s' i).2 using Fin.cases with
          | zero => simp
          | succ j => simp only [Fin.cases_succ]; have := oldExitSteps_lt net i j; omega
      _ = L * (L + 1) := by simp [Finset.card_univ, Fintype.card_fin]
  by_cases henter : ∃ i : Fin L, 0 < (s i).1 ∧ (s i).2 = 0
  · obtain ⟨i₀, hq0, hc0⟩ := henter
    have hq_lt : (s' i₀).1 < (s i₀).1 := by rw [hs'_eq]; simp [roundaboutStep_fst, η, hq0, hc0]
    have hmul : (L * (L + 1) + 1) * ∑ i : Fin L, (s' i).1 + (L * (L + 1) + 1) ≤
        (L * (L + 1) + 1) * ∑ i : Fin L, (s i).1 := by
      simpa [mul_add, mul_one] using Nat.mul_le_mul_left (L * (L + 1) + 1)
        (Finset.sum_lt_sum (fun i _ ↦ hq_le i) ⟨i₀, Finset.mem_univ i₀, hq_lt⟩)
    change (L * (L + 1) + 1) * (∑ i : Fin L, (s' i).1) +
        ∑ i : Fin L, Fin.cases 0 (fun j ↦ 1 + oldExitSteps net i j) (s' i).2 <
      (L * (L + 1) + 1) * (∑ i : Fin L, (s i).1) +
        ∑ i : Fin L, Fin.cases 0 (fun j ↦ 1 + oldExitSteps net i j) (s i).2
    omega
  · push Not at henter
    have hq_eq : ∑ i : Fin L, (s' i).1 = ∑ i : Fin L, (s i).1 :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hne : ¬ (0 < (s i).1 ∧ (s i).2 = 0) := fun h ↦ henter i h.1 h.2
        rw [hs'_eq]; simp [roundaboutStep_fst, η, hne]
    have hcell_ne : ∃ i : Fin L, (s i).2 ≠ 0 := by
      by_contra hall; push Not at hall; apply hs0; funext i; apply Prod.ext
      · by_contra hq0; exact henter i (Nat.pos_of_ne_zero (by simpa using hq0)) (hall i)
      · exact hall i
    let g : Fin L → ℕ := fun i ↦ Fin.cases 0 (fun j ↦ 1 + oldExitSteps net i j) (s' i).2
    have hshift : ∑ i : Fin L, g i = ∑ k : Fin L, g (k + 1) :=
      (Fintype.sum_equiv (Equiv.addRight (1 : Fin L)) (fun k ↦ g (k + 1)) g fun _ ↦ rfl).symm
    have hterm_le (k : Fin L) :
        g (k + 1) ≤ Fin.cases 0 (fun j ↦ 1 + oldExitSteps net k j) (s k).2 := by
      have hne : ¬ (0 < (s k).1 ∧ (s k).2 = 0) := fun h ↦ henter k h.1 h.2
      dsimp only [g]
      rw [show (s' (k + 1)).2 = Fin.cases 0 (fun j ↦ if η.2 k j then j.succ else 0) (s k).2
        by rw [hs'_eq]; simp [roundaboutStep_snd_add_one, hne]]
      induction hck : (s k).2 using Fin.cases with
      | zero => simp
      | succ j =>
        simp only [Fin.cases_succ, show η.2 k j = decide (net.q k j = 0) by simp [η, hck]]
        by_cases hq0 : net.q k j = 0
        · simp only [hq0, decide_true, ↓reduceIte, Fin.cases_succ]
          exact Nat.add_le_add_left (oldExitSteps_add_one_lt net hq0).le 1
        · simp [hq0]
    obtain ⟨k₀, hk₀⟩ := hcell_ne
    have hterm_lt :
        g (k₀ + 1) < Fin.cases 0 (fun j ↦ 1 + oldExitSteps net k₀ j) (s k₀).2 := by
      have hne : ¬ (0 < (s k₀).1 ∧ (s k₀).2 = 0) := fun h ↦ henter k₀ h.1 h.2
      dsimp only [g]
      rw [show (s' (k₀ + 1)).2 = Fin.cases 0 (fun j ↦ if η.2 k₀ j then j.succ else 0) (s k₀).2
        by rw [hs'_eq]; simp [roundaboutStep_snd_add_one, hne]]
      obtain ⟨j₀, hj₀⟩ := Fin.exists_succ_eq.mpr hk₀
      rw [← hj₀, Fin.cases_succ, show η.2 k₀ j₀ = decide (net.q k₀ j₀ = 0) by simp [η, ← hj₀]]
      by_cases hq0 : net.q k₀ j₀ = 0
      · simp only [hq0, decide_true, ↓reduceIte, Fin.cases_succ]
        exact Nat.add_lt_add_left (oldExitSteps_add_one_lt net hq0) 1
      · simp [hq0]
    dsimp only [oldDrainPotential]; change _ + ∑ i : Fin L, g i < _; rw [hq_eq, hshift]
    exact Nat.add_lt_add_left
      (Finset.sum_lt_sum (fun k _ ↦ hterm_le k) ⟨k₀, Finset.mem_univ k₀, hterm_lt⟩) _

/-- Every state reaches `emptyRoundaboutState L` with positive probability under
`oldRoundaboutKernel`. -/
theorem oldRoundaboutKernel_reaches_empty (net : RingNetwork L) (s : RoundaboutState L) :
    (oldRoundaboutKernel net).Reaches s (emptyRoundaboutState L) := by
  suffices h : ∀ n : ℕ, ∀ s : RoundaboutState L, oldDrainPotential net s = n →
      (oldRoundaboutKernel net).Reaches s (emptyRoundaboutState L) from
    h (oldDrainPotential net s) s rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hn; by_cases hs0 : s = emptyRoundaboutState L
    · rw [hs0]; exact Kernel.Reaches.refl _
    · obtain ⟨hη_pos, hpot_lt⟩ := oldDrainPotential_lt_of_drainStep net hs0
      set η : StepNoise L := (fun _ ↦ false, fun i j ↦
        if (s i).2 = j.succ then decide (net.q i j = 0) else decide (net.q i j ≤ 1 / 2))
      exact (Kernel.reaches_of_pos (oldRoundaboutKernel_step_pos net s hη_pos)).trans
        (ih (oldDrainPotential net (oldRoundaboutStep s η)) (hn ▸ hpot_lt) _ rfl)

omit [NeZero L] in
/-- Finite box of roundabout states with empty cells and queue lengths at most `1`. -/
def arrBox (L : ℕ) : Set (RoundaboutState L) := {s | ∀ i, (s i).1 ≤ 1 ∧ (s i).2 = 0}

omit [NeZero L] in
/-- Membership characterization for `arrBox L`. -/
@[simp, grind =]
theorem mem_arrBox_iff (s : RoundaboutState L) :
    s ∈ arrBox L ↔ ∀ i, (s i).1 ≤ 1 ∧ (s i).2 = 0 := Iff.rfl

omit [NeZero L] in
/-- `arrBox L` is finite. -/
theorem finite_arrBox (L : ℕ) : (arrBox L).Finite := by
  let emb : arrBox L → (Fin L → Fin 2) := fun s i ↦ ⟨(s.1 i).1, Nat.lt_succ_of_le (s.2 i).1⟩
  exact Set.finite_coe_iff.mp (Finite.of_injective emb fun a b hab ↦ Subtype.ext <| funext fun i ↦
    Prod.ext (congrArg Fin.val (congrFun hab i)) ((a.2 i).2.trans (b.2 i).2.symm))

/-- Every state in `arrBox L` whose nonempty queues occur only at positive-arrival indices `p_i > 0`
communicates with `emptyRoundaboutState L` under `roundaboutKernel net`. -/
theorem roundaboutKernel_communicates_empty_of_arrBox (net : RingNetwork L)
    {s : RoundaboutState L} (hs : s ∈ arrBox L) (hp : ∀ i, (s i).1 = 1 → 0 < net.p i) :
    (roundaboutKernel net).Communicates s (emptyRoundaboutState L) := by
  refine (Kernel.communicates_def s (emptyRoundaboutState L)).mpr
    ⟨roundaboutKernel_reaches_empty net s, ?_⟩
  let η : StepNoise L := (fun i ↦ decide ((s i).1 = 1), fun i j ↦ decide (net.q i j ≤ 1 / 2))
  have hstep : roundaboutStep (emptyRoundaboutState L) η = s := by
    funext i; apply Prod.ext
    · have hle : (s i).1 ≤ 1 := (hs i).1
      simp only [roundaboutStep_fst, emptyRoundaboutState_apply, lt_self_iff_false, false_and,
        ↓reduceIte, Nat.sub_zero, zero_add, η]
      by_cases h1 : (s i).1 = 1
      · simp [h1]
      · have h0 : (s i).1 = 0 := by omega
        simp [h0]
    · simp only [roundaboutStep_def, emptyRoundaboutState_apply, lt_self_iff_false, false_and,
        ↓reduceIte, Fin.cases_zero]; exact (hs i).2.symm
  rw [← hstep]; refine Kernel.reaches_of_pos (roundaboutKernel_step_pos net _ ?_)
  rw [stepNoiseWeight_def]
  refine mul_pos (Finset.prod_pos fun i _ ↦ ?_)
    (Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ ?_)
  · dsimp only [η]; split_ifs with h1
    · rw [decide_eq_true_eq] at h1; exact hp i h1
    · exact net.one_sub_p_pos i
  · dsimp only [η]; split_ifs with hq <;> rw [decide_eq_true_eq] at hq <;> linarith

/-! #### Explicit coupling space and coupled chains `X̃` and `X¹` -/

omit [NeZero L] in
-- `Stability1_9_secA.tex:119-140`.
/-- Canonical probability space carrying the i.i.d. uniform `[0, 1]` random variables
`{U_{ij}(t) : t ∈ ℕ, i ∈ Fin L, j ∈ Fin (L + 1)}`. -/
abbrev StormCouplingSpace (L : ℕ) : Type := (ℕ × (Fin L × Fin (L + 1))) → unitInterval

/-- Product Lebesgue probability measure on `StormCouplingSpace L`. -/
noncomputable def stormCouplingMeasure (L : ℕ) : Measure (StormCouplingSpace L) :=
  Measure.infinitePi fun _ ↦ (volume : Measure unitInterval)

/-- `stormCouplingMeasure L` is a probability measure. -/
instance instIsProbabilityMeasureStormCouplingMeasure (L : ℕ) :
    IsProbabilityMeasure (stormCouplingMeasure L) :=
  inferInstanceAs
    (IsProbabilityMeasure (Measure.infinitePi fun _ ↦ (volume : Measure unitInterval)))

/-- Arrival indicators `1_{u_i ≤ p_i}` extracted from uniform `[0, 1]` variables. -/
noncomputable def stormArrivalNoise (net : RingNetwork L) (u : Fin L → unitInterval) :
    Fin L → Bool := by
  classical
  exact fun i ↦ decide ((u i : ℝ) ≤ net.p i)

omit [NeZero L] in
/-- `stormArrivalNoise` evaluates to `true` iff `u_i ≤ p_i`. -/
lemma stormArrivalNoise_eq_true_iff (net : RingNetwork L) (u : Fin L → unitInterval) (i : Fin L) :
    stormArrivalNoise net u i = true ↔ (u i : ℝ) ≤ net.p i := by
  classical
  simp [stormArrivalNoise]

omit [NeZero L] in
/-- `stormArrivalNoise` evaluates to `false` iff `p_i < u_i`. -/
lemma stormArrivalNoise_eq_false_iff (net : RingNetwork L) (u : Fin L → unitInterval) (i : Fin L) :
    stormArrivalNoise net u i = false ↔ net.p i < (u i : ℝ) := by
  classical
  simp [stormArrivalNoise]

/-- One-step Bernoulli noise `StepNoise L` realized from a slice of uniform `(0, 1)` variables. -/
noncomputable def stepNoiseOfSlice (net : RingNetwork L)
    (u : Fin L × Fin (L + 1) → unitInterval) : StepNoise L := by
  classical
  exact (stormArrivalNoise net (fun i ↦ u (i, 0)),
    fun i j ↦ decide (net.q i j < (u (i, j.succ) : ℝ)))

omit [NeZero L] in
private lemma measurable_stormArrivalNoise (net : RingNetwork L) :
    Measurable (stormArrivalNoise net) :=
  measurable_pi_iff.mpr fun i ↦ measurable_to_bool <| by
    have hset : (fun u : Fin L → unitInterval ↦ stormArrivalNoise net u i) ⁻¹' {true} =
        (fun u ↦ (u i : ℝ)) ⁻¹' Iic (net.p i) := by ext u; simp [stormArrivalNoise_eq_true_iff]
    rw [hset]; exact measurableSet_Iic.preimage
      (continuous_subtype_val.measurable.comp (measurable_pi_apply i))

omit [NeZero L] in
private lemma measurable_stepNoiseOfSlice (net : RingNetwork L) :
    Measurable (stepNoiseOfSlice net) := by
  classical
  refine ((measurable_stormArrivalNoise net).comp
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i, (0 : Fin (L + 1))))).prodMk
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_to_bool ?_)
  have hset : (fun u : Fin L × Fin (L + 1) → unitInterval ↦
      decide (net.q i j < (u (i, j.succ) : ℝ))) ⁻¹' {true} =
      (fun u ↦ (u (i, j.succ) : ℝ)) ⁻¹' Ioi (net.q i j) := by ext u; simp
  rw [hset]; exact measurableSet_Ioi.preimage
    (continuous_subtype_val.measurable.comp (measurable_pi_apply (i, j.succ)))

omit [NeZero L] in
private lemma pi_volume_preimage_stepNoiseOfSlice (net : RingNetwork L) (η : StepNoise L) :
    Measure.pi (fun _ : Fin L × Fin (L + 1) ↦ (volume : Measure unitInterval))
      (stepNoiseOfSlice net ⁻¹' {η}) = ENNReal.ofReal (stepNoiseWeight net η) := by
  classical
  let S : Fin L × Fin (L + 1) → Set unitInterval := fun ic ↦ Fin.cases
    (if η.1 ic.1 then Iic ⟨net.p ic.1, net.p_nonneg ic.1, (net.p_lt_one ic.1).le⟩
     else Ioi ⟨net.p ic.1, net.p_nonneg ic.1, (net.p_lt_one ic.1).le⟩)
    (fun j ↦ if η.2 ic.1 j then Ioi ⟨net.q ic.1 j, net.q_nonneg ic.1 j, net.q_le_one ic.1 j⟩
      else Iic ⟨net.q ic.1 j, net.q_nonneg ic.1 j, net.q_le_one ic.1 j⟩) ic.2
  have hpre : stepNoiseOfSlice net ⁻¹' {η} = Set.univ.pi S := by
    ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ,
      forall_const, Prod.forall, Fin.forall_fin_succ, stepNoiseOfSlice, Prod.ext_iff, funext_iff, S]
    refine ⟨fun ⟨h1, h2⟩ i ↦ ⟨?_, fun j ↦ ?_⟩, fun h ↦ ⟨fun i ↦ ?_, fun i j ↦ ?_⟩⟩
    · cases hb : η.1 i <;> [simpa [hb] using Subtype.coe_lt_coe.mp
        ((stormArrivalNoise_eq_false_iff net _ i).mp ((h1 i).trans hb));
        simpa [hb] using Subtype.coe_le_coe.mp
        ((stormArrivalNoise_eq_true_iff net _ i).mp ((h1 i).trans hb))]
    · cases hb : η.2 i j
      · simpa [hb] using Subtype.coe_le_coe.mp (by simpa [hb] using (h2 i j))
      · simpa [hb] using Subtype.coe_lt_coe.mp (by simpa [hb] using (h2 i j))
    · have hi := (h i).1; simp only [Fin.cases_zero] at hi
      cases hb : η.1 i <;> [simp only [hb, Bool.false_eq_true, ↓reduceIte] at hi;
        simp only [hb, ↓reduceIte] at hi]
      · exact (stormArrivalNoise_eq_false_iff net (fun k ↦ u (k, 0)) i).mpr
          (by simpa using Subtype.coe_lt_coe.mpr hi)
      · exact (stormArrivalNoise_eq_true_iff net (fun k ↦ u (k, 0)) i).mpr
          (by simpa using Subtype.coe_le_coe.mpr hi)
    · have hij := (h i).2 j; simp only [Fin.cases_succ] at hij
      cases hb : η.2 i j <;> [simp only [hb, Bool.false_eq_true, ↓reduceIte] at hij;
        simp only [hb, ↓reduceIte] at hij]
      · simpa [not_lt] using Subtype.coe_le_coe.mpr hij
      · simpa using Subtype.coe_lt_coe.mpr hij
  rw [hpre, Measure.pi_pi, Fintype.prod_prod_type]
  simp_rw [Fin.prod_univ_succ]; rw [Finset.prod_mul_distrib, stepNoiseWeight_def]
  have h1 : (∏ i : Fin L, (volume : Measure unitInterval) (S (i, 0))) =
      ENNReal.ofReal (∏ i : Fin L, if η.1 i then net.p i else 1 - net.p i) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by
      split_ifs; exacts [net.p_nonneg i, (net.one_sub_p_pos i).le])]
    exact Finset.prod_congr rfl fun i _ ↦ by
      dsimp only [S]; rw [Fin.cases_zero]; cases η.1 i <;> simp
  have h2 : (∏ i : Fin L, ∏ j : Fin L, (volume : Measure unitInterval) (S (i, j.succ))) =
      ENNReal.ofReal
        (∏ i : Fin L, ∏ j : Fin L, if η.2 i j then 1 - net.q i j else net.q i j) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ Finset.prod_nonneg fun j _ ↦ by
      split_ifs; exacts [net.one_sub_q_nonneg i j, net.q_nonneg i j])]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ by
      split_ifs; exacts [net.one_sub_q_nonneg i j, net.q_nonneg i j])]
    exact Finset.prod_congr rfl fun j _ ↦ by
      dsimp only [S]; rw [Fin.cases_succ]; cases η.2 i j <;> simp
  rw [h1, h2, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ by
    split_ifs; exacts [net.p_nonneg i, (net.one_sub_p_pos i).le])]

omit [NeZero L] in
private lemma map_pi_volume_innovationStep {Φ : RoundaboutState L → StepNoise L → RoundaboutState L}
    (net : RingNetwork L) (s : RoundaboutState L) :
    (Measure.pi (fun _ : Fin L × Fin (L + 1) ↦ (volume : Measure unitInterval))).map
        (fun u ↦ Φ s (stepNoiseOfSlice net u)) =
      innovationKernel Φ (stepNoiseWeight net)
        ⟨stepNoiseWeight_nonneg net, sum_stepNoiseWeight_eq_one net⟩ s := by
  classical
  refine Measure.ext_iff_singleton.mpr fun s' ↦ ?_
  have hm : Measurable (fun u ↦ Φ s (stepNoiseOfSlice net u)) :=
    (measurable_of_countable (Φ s)).comp (measurable_stepNoiseOfSlice net)
  rw [Measure.map_apply hm (measurableSet_singleton s'), innovationKernel_apply_singleton,
    innovationTransition_eq_sum_ite]
  have hpre : (fun u ↦ Φ s (stepNoiseOfSlice net u)) ⁻¹' {s'} =
      ⋃ η ∈ Finset.univ.filter (fun η : StepNoise L ↦ Φ s η = s'),
        stepNoiseOfSlice net ⁻¹' {η} := by
    ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, exists_prop]
    exact ⟨fun h ↦ ⟨stepNoiseOfSlice net u, h, rfl⟩, fun ⟨η, hη, hu⟩ ↦ hu ▸ hη⟩
  have hdisj :
      (Finset.univ.filter (fun η : StepNoise L ↦ Φ s η = s') : Set (StepNoise L)).PairwiseDisjoint
        (fun η ↦ stepNoiseOfSlice net ⁻¹' {η}) := fun _ _ _ _ hab ↦
    Set.disjoint_left.mpr fun _ ha hb ↦ hab (ha.symm.trans hb)
  rw [hpre, measure_biUnion_finset hdisj (fun η _ ↦
      (measurableSet_singleton η).preimage (measurable_stepNoiseOfSlice net))]
  simp_rw [pi_volume_preimage_stepNoiseOfSlice]
  rw [ENNReal.ofReal_sum_of_nonneg (fun η _ ↦ by
    split_ifs; exacts [stepNoiseWeight_nonneg net η, le_rfl]), Finset.sum_filter]
  refine Finset.sum_congr rfl fun η _ ↦ ?_; split_ifs <;> simp

/-- Coupled sample path of the immediate-entry roundabout chain `X̃` started from `x₀`, using
`U_{i0}(t)` and `U_{ij}(t)` at step `t → t + 1`. -/
noncomputable def oldCoupledChain (net : RingNetwork L) (x₀ : RoundaboutState L) :
    ℕ → StormCouplingSpace L → RoundaboutState L
  | 0, _ => x₀
  | t + 1, ω =>
    oldRoundaboutStep (oldCoupledChain net x₀ t ω) (stepNoiseOfSlice net (fun ic ↦ ω (t, ic)))

/-- Coupled sample path of the modified roundabout chain `X¹` started from
`Q¹_i(0) = (x₀ i).1 + 1_{U_{i0}(0) ≤ p_i}`, `C¹_i(0) = (x₀ i).2`, using `U_{i0}(t + 1)` and
`U_{ij}(t)` at step `t → t + 1`. -/
noncomputable def newCoupledChain (net : RingNetwork L) (x₀ : RoundaboutState L) :
    ℕ → StormCouplingSpace L → RoundaboutState L
  | 0, ω => fun i ↦
    ((x₀ i).1 + (if stormArrivalNoise net (fun k ↦ ω (0, (k, 0))) i then 1 else 0), (x₀ i).2)
  | t + 1, ω =>
    roundaboutStep (newCoupledChain net x₀ t ω)
      (stepNoiseOfSlice net (fun ic ↦ if ic.2 = 0 then ω (t + 1, (ic.1, 0)) else ω (t, ic)))

/-- Deterministic map producing the initial state of `newCoupledChain net x₀` from `U_{·,0}(0)`. -/
noncomputable def coupledInitMap (net : RingNetwork L) (x₀ : RoundaboutState L)
    (u : Fin L → unitInterval) : RoundaboutState L :=
  fun i ↦ ((x₀ i).1 + (if stormArrivalNoise net u i then 1 else 0), (x₀ i).2)

omit [NeZero L] in
private lemma measurable_coupledInitMap (net : RingNetwork L) (x₀ : RoundaboutState L) :
    Measurable (coupledInitMap net x₀) :=
  measurable_pi_iff.mpr fun i ↦
    Measurable.prodMk (Measurable.add measurable_const (Measurable.ite
      ((measurableSet_singleton true).preimage
        ((measurable_pi_apply i).comp (measurable_stormArrivalNoise net)))
      measurable_const measurable_const)) measurable_const

/-- Initial distribution of `newCoupledChain net x₀ 0`. -/
noncomputable def coupledInitMeasure (net : RingNetwork L) (x₀ : RoundaboutState L) :
    Measure (RoundaboutState L) :=
  (Measure.pi (fun _ : Fin L ↦ (volume : Measure unitInterval))).map (coupledInitMap net x₀)

/-- `coupledInitMeasure net x₀` is a probability measure on `RoundaboutState L`. -/
instance instIsProbabilityMeasureCoupledInitMeasure (net : RingNetwork L)
    (x₀ : RoundaboutState L) : IsProbabilityMeasure (coupledInitMeasure net x₀) :=
  ⟨by rw [coupledInitMeasure,
    Measure.map_apply (measurable_coupledInitMap net x₀) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

omit [NeZero L] in
/-- Starting from `emptyRoundaboutState L`, `coupledInitMeasure` assigns mass `∏ i, (1 - p_i) > 0`
to `{emptyRoundaboutState L}`. -/
theorem coupledInitMeasure_empty_singleton (net : RingNetwork L) :
    coupledInitMeasure net (emptyRoundaboutState L) {emptyRoundaboutState L} =
      ENNReal.ofReal (∏ i : Fin L, (1 - net.p i)) ∧
      0 < coupledInitMeasure net (emptyRoundaboutState L) {emptyRoundaboutState L} := by
  let p_ui (i : Fin L) : unitInterval := ⟨net.p i, ⟨net.p_nonneg i, (net.p_lt_one i).le⟩⟩
  have hpre : coupledInitMap net (emptyRoundaboutState L) ⁻¹' {emptyRoundaboutState L} =
      Set.univ.pi fun i : Fin L ↦ Ioi (p_ui i) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, forall_const]
    refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
    · have hi := congrArg Prod.fst (congrFun h i)
      change 0 + (if stormArrivalNoise net u i = true then 1 else 0) = 0 at hi
      by_cases ha : stormArrivalNoise net u i = true
      · simp [ha] at hi
      · exact (stormArrivalNoise_eq_false_iff net u i).mp (Bool.eq_false_iff.mpr ha)
    · funext i; apply Prod.ext
      · have hf : stormArrivalNoise net u i = false :=
          (stormArrivalNoise_eq_false_iff net u i).mpr (Subtype.coe_lt_coe.mpr (h i))
        change 0 + (if stormArrivalNoise net u i = true then 1 else 0) = 0; simp [hf]
      · rfl
  have hm : coupledInitMeasure net (emptyRoundaboutState L) {emptyRoundaboutState L} =
      ENNReal.ofReal (∏ i : Fin L, (1 - net.p i)) := by
    rw [coupledInitMeasure, Measure.map_apply (measurable_coupledInitMap net _)
      (measurableSet_singleton _), hpre, Measure.pi_pi]
    simp_rw [unitInterval.volume_Ioi]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (net.one_sub_p_pos i).le)]
  exact ⟨hm, hm ▸ ENNReal.ofReal_pos.mpr (Finset.prod_pos fun i _ ↦ net.one_sub_p_pos i)⟩

private lemma measurable_oldCoupledChain (net : RingNetwork L) (x₀ : RoundaboutState L) (t : ℕ) :
    Measurable (oldCoupledChain net x₀ t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hstep : Measurable (fun p : RoundaboutState L × StepNoise L ↦
        oldRoundaboutStep p.1 p.2) := measurable_of_countable _
    exact hstep.comp (ih.prodMk ((measurable_stepNoiseOfSlice net).comp
      (measurable_pi_iff.mpr fun ic ↦ measurable_pi_apply (t, ic))))

private lemma measurable_newCoupledChain (net : RingNetwork L) (x₀ : RoundaboutState L) (t : ℕ) :
    Measurable (newCoupledChain net x₀ t) := by
  induction t with
  | zero =>
    have h0 : Measurable (fun (ω : StormCouplingSpace L) (i : Fin L) ↦ ω (0, (i, 0))) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (0, (i, (0 : Fin (L + 1))))
    exact (measurable_coupledInitMap net x₀).comp h0
  | succ t ih =>
    have hslice : Measurable (fun ω : StormCouplingSpace L ↦ fun ic : Fin L × Fin (L + 1) ↦
        if ic.2 = 0 then ω (t + 1, (ic.1, 0)) else ω (t, ic)) :=
      measurable_pi_iff.mpr fun ic ↦ by
        by_cases h0 : ic.2 = 0 <;> [simp only [h0, ↓reduceIte]; simp only [h0, ↓reduceIte]]
        · exact measurable_pi_apply (t + 1, (ic.1, (0 : Fin (L + 1))))
        · exact measurable_pi_apply (t, ic)
    have hstep : Measurable (fun p : RoundaboutState L × StepNoise L ↦ roundaboutStep p.1 p.2) :=
      measurable_of_countable _
    exact hstep.comp (ih.prodMk ((measurable_stepNoiseOfSlice net).comp hslice))

omit [NeZero L] in
private lemma hasLaw_coupledStep
    (net : RingNetwork L) (Φ : RoundaboutState L → StepNoise L → RoundaboutState L)
    (X : ℕ → StormCouplingSpace L → RoundaboutState L) (hX : ∀ t, Measurable (X t))
    (n : ℕ) (S T : Set (ℕ × (Fin L × Fin (L + 1)))) [DecidablePred (· ∈ S)] (hdisj : Disjoint S T)
    (idx : Fin L × Fin (L + 1) → ℕ × (Fin L × Fin (L + 1)))
    (hidx_mem : ∀ ic, idx ic ∈ T) (hidx_inj : Function.Injective idx)
    (hX_step : ∀ ω, X (n + 1) ω = Φ (X n ω) (stepNoiseOfSlice net fun ic ↦ ω (idx ic)))
    (hX_loc : ∀ (v : StormCouplingSpace L) (i : Fin (n + 1)),
      X i v = X i (fun p ↦ if p ∈ S then v p else 0)) :
    (stormCouplingMeasure L).map (fun ω ↦ ((fun i : Fin (n + 1) ↦ X i ω), X (n + 1) ω)) =
      prefixLaw (stormCouplingMeasure L) X (n + 1) ⊗ₘ
        (innovationKernel Φ (stepNoiseWeight net)
          ⟨stepNoiseWeight_nonneg net, sum_stepNoiseWeight_eq_one net⟩).comap
          (fun w : Fin (n + 1) → RoundaboutState L ↦ w (Fin.last n))
          (measurable_pi_apply (Fin.last n)) := by
  let P := stormCouplingMeasure L
  have hind : IndepFun (fun (ω : StormCouplingSpace L) (p : S) ↦ ω p.1)
      (fun (ω : StormCouplingSpace L) (p : T) ↦ ω p.1) P :=
    (iIndepFun_infinitePi (X := fun _ (x : unitInterval) ↦ x)
      fun _ ↦ measurable_id).indepFun_set S T hdisj (fun _ ↦ measurable_pi_apply _)
  let extS (v : S → unitInterval) : StormCouplingSpace L :=
    fun p ↦ if h : p ∈ S then v (⟨p, h⟩ : S) else 0
  have hextS : Measurable extS := measurable_pi_iff.mpr fun p ↦ by
    by_cases hp : p ∈ S
    · simp only [extS, hp, ↓reduceDIte]; exact measurable_pi_apply (⟨p, hp⟩ : S)
    · simp only [extS, hp, ↓reduceDIte]; exact measurable_const
  let W (ω : StormCouplingSpace L) (i : Fin (n + 1)) : RoundaboutState L := X i ω
  let W_of (v : S → unitInterval) (i : Fin (n + 1)) : RoundaboutState L := X i (extS v)
  have hW_eq (ω : StormCouplingSpace L) : W ω = W_of (fun p : S ↦ ω p.1) := by
    funext i; change X i.1 ω = X i.1 (extS fun p : S ↦ ω p.1); rw [hX_loc ω i]
    have hfun : (fun p ↦ if p ∈ S then ω p else 0) = extS fun p : S ↦ ω p.1 := by
      funext p; by_cases hp : p ∈ S <;> simp [extS, hp]
    rw [hfun]
  let U (ω : StormCouplingSpace L) : Fin L × Fin (L + 1) → unitInterval := fun ic ↦ ω (idx ic)
  let U_of (v : T → unitInterval) : Fin L × Fin (L + 1) → unitInterval :=
    fun ic ↦ v ⟨idx ic, hidx_mem ic⟩
  have hindWU : IndepFun W U P := by
    rw [show W = W_of ∘ (fun ω (p : S) ↦ ω p.1) from funext hW_eq,
      show U = U_of ∘ (fun ω (p : T) ↦ ω p.1) from rfl]
    exact hind.comp (measurable_pi_iff.mpr fun i ↦ (hX i).comp hextS)
      (measurable_pi_iff.mpr fun ic ↦ measurable_pi_apply (⟨idx ic, hidx_mem ic⟩ : T))
  have hW : Measurable W := measurable_pi_iff.mpr fun i ↦ hX i
  have hU : Measurable U := measurable_pi_iff.mpr fun ic ↦ measurable_pi_apply (idx ic)
  let ρ : Measure (Fin L × Fin (L + 1) → unitInterval) :=
    Measure.pi (fun _ ↦ (volume : Measure unitInterval))
  have hlaw : P.map U = ρ := by
    rw [show P = stormCouplingMeasure L from rfl, stormCouplingMeasure,
      Measure.map_infinitePi_infinitePi_of_inj hidx_inj, Measure.infinitePi_eq_pi]
  let κ := (innovationKernel Φ (stepNoiseWeight net)
    ⟨stepNoiseWeight_nonneg net, sum_stepNoiseWeight_eq_one net⟩).comap
    (fun w : Fin (n + 1) → RoundaboutState L ↦ w (Fin.last n)) (measurable_pi_apply (Fin.last n))
  let f (w : Fin (n + 1) → RoundaboutState L)
      (u : Fin L × Fin (L + 1) → unitInterval) : RoundaboutState L :=
    Φ (w (Fin.last n)) (stepNoiseOfSlice net u)
  have hf : Measurable (Function.uncurry f) :=
    (measurable_of_countable (Function.uncurry Φ)).comp
      (((measurable_pi_apply (Fin.last n)).comp measurable_fst).prodMk
        ((measurable_stepNoiseOfSlice net).comp measurable_snd) :
        Measurable fun p : (Fin (n + 1) → RoundaboutState L) ×
            (Fin L × Fin (L + 1) → unitInterval) ↦
          (p.1 (Fin.last n), stepNoiseOfSlice net p.2))
  have hprod : P.map (fun ω ↦ (W ω, U ω)) = (P.map W).prod ρ := by
    rw [← hlaw]; exact hindWU.map_prod_eq_prod_map_map hW.aemeasurable hU.aemeasurable
  have hF : Measurable (fun p : (Fin (n + 1) → RoundaboutState L) ×
      (Fin L × Fin (L + 1) → unitInterval) ↦ (p.1, f p.1 p.2)) := measurable_fst.prodMk hf
  have hcomp : P.map (fun ω ↦ (W ω, f (W ω) (U ω))) = (P.map W) ⊗ₘ κ := by
    rw [show P.map (fun ω ↦ (W ω, f (W ω) (U ω))) =
        ((P.map W).prod ρ).map (fun p ↦ (p.1, f p.1 p.2)) by
      rw [← hprod, Measure.map_map hF (hW.prodMk hU)]; rfl]
    ext s hs
    rw [Measure.map_apply hF hs, Measure.prod_apply (hs.preimage hF), Measure.compProd_apply hs]
    congr with w
    rw [← (by rw [Kernel.comap_apply]; exact map_pi_volume_innovationStep net (w (Fin.last n)) :
      ρ.map (f w) = κ w), Measure.map_apply hf.of_uncurry_left (measurable_prodMk_left hs)]
    rfl
  simpa [W, U, f, κ, prefixLaw_def, blockLaw_def, hX_step] using hcomp

/-- Under `stormCouplingMeasure L`, `oldCoupledChain net x₀` has the path law of
`oldRoundaboutKernel net` started from `Measure.dirac x₀`. -/
theorem hasLaw_oldCoupledChain (net : RingNetwork L) (x₀ : RoundaboutState L) :
    HasLaw (fun ω t ↦ oldCoupledChain net x₀ t ω)
      (markovChainLaw (Measure.dirac x₀) (oldRoundaboutKernel net)) (stormCouplingMeasure L) := by
  rw [hasLaw_markovChainLaw_iff (Measure.dirac x₀) (oldRoundaboutKernel net)
    (fun t ↦ (measurable_oldCoupledChain net x₀ t).aemeasurable)]
  refine ⟨by rw [show oldCoupledChain net x₀ 0 = fun _ ↦ x₀ from rfl,
    Measure.map_const, measure_univ, one_smul], fun n ↦ ?_⟩
  refine hasLaw_coupledStep net oldRoundaboutStep (oldCoupledChain net x₀)
    (measurable_oldCoupledChain net x₀) n {p | p.1 < n} {p | p.1 = n}
    (Set.disjoint_left.mpr fun p h1 h2 ↦ by change p.1 < n at h1; change p.1 = n at h2; omega)
    (fun ic ↦ (n, ic)) (fun _ ↦ rfl) (fun _ _ h ↦ (Prod.ext_iff.mp h).2) (fun _ ↦ rfl) fun ω i ↦ ?_
  have hcongr (t : ℕ) (ht : t ≤ n) : oldCoupledChain net x₀ t ω =
      oldCoupledChain net x₀ t (fun p ↦ if p ∈ {p | p.1 < n} then ω p else 0) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      dsimp only [oldCoupledChain]; rw [ih (Nat.le_of_succ_le ht)]; congr 2; funext ic
      have hmem : (t, ic) ∈ {p : ℕ × (Fin L × Fin (L + 1)) | p.1 < n} := by change t < n; omega
      simp [hmem]
  exact hcongr i.1 (Nat.lt_succ_iff.mp i.2)

/-- Under `stormCouplingMeasure L`, `newCoupledChain net x₀` has the path law of
`roundaboutKernel net` started from `coupledInitMeasure net x₀`. -/
theorem hasLaw_newCoupledChain (net : RingNetwork L) (x₀ : RoundaboutState L) :
    HasLaw (fun ω t ↦ newCoupledChain net x₀ t ω)
      (markovChainLaw (coupledInitMeasure net x₀) (roundaboutKernel net))
      (stormCouplingMeasure L) := by
  rw [hasLaw_markovChainLaw_iff (coupledInitMeasure net x₀) (roundaboutKernel net)
    (fun t ↦ (measurable_newCoupledChain net x₀ t).aemeasurable)]
  refine ⟨?_, fun n ↦ ?_⟩
  · have h0 : newCoupledChain net x₀ 0 = coupledInitMap net x₀ ∘ (fun ω i ↦ ω (0, (i, 0))) := by
      funext ω i; rfl
    rw [h0, ← Measure.map_map (measurable_coupledInitMap net x₀)
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (0, (i, (0 : Fin (L + 1))))),
      stormCouplingMeasure, Measure.map_infinitePi_infinitePi_of_inj
        (fun (_ _ : Fin L) h ↦ congrArg Prod.fst (Prod.ext_iff.mp h).2),
      Measure.infinitePi_eq_pi]; rfl
  · let S : Set (ℕ × (Fin L × Fin (L + 1))) :=
      {p | (p.2.2 = 0 ∧ p.1 ≤ n) ∨ (p.2.2 ≠ 0 ∧ p.1 < n)}
    let T : Set (ℕ × (Fin L × Fin (L + 1))) :=
      {p | (p.2.2 = 0 ∧ p.1 = n + 1) ∨ (p.2.2 ≠ 0 ∧ p.1 = n)}
    have hdisj : Disjoint S T := Set.disjoint_left.mpr fun p hpS hpT ↦ by
      rcases hpS with ⟨h0, hle⟩ | ⟨hne, hlt⟩ <;> [rcases hpT with ⟨_, heq⟩ | ⟨hne', _⟩;
        rcases hpT with ⟨h0', _⟩ | ⟨_, heq⟩]
      · omega
      · exact hne' h0
      · exact hne h0'
      · omega
    let idx (ic : Fin L × Fin (L + 1)) : ℕ × (Fin L × Fin (L + 1)) :=
      if ic.2 = 0 then (n + 1, (ic.1, 0)) else (n, ic)
    have hidx_mem (ic : Fin L × Fin (L + 1)) : idx ic ∈ T := by
      by_cases h0 : ic.2 = 0 <;> simp [idx, h0, T]
    have hidx_inj : Function.Injective idx := by
      rintro ⟨ia, ca⟩ ⟨ib, cb⟩ hab; by_cases ha : ca = 0 <;> by_cases hb : cb = 0
      · simp only [idx, ha, hb, ↓reduceIte, Prod.mk.injEq, true_and] at hab
        exact Prod.ext hab.1 (ha.trans hb.symm)
      · simp [idx, ha, hb] at hab
      · simp [idx, ha, hb] at hab
      · simp only [idx, ha, hb, ↓reduceIte, Prod.mk.injEq] at hab; exact Prod.ext hab.2.1 hab.2.2
    refine hasLaw_coupledStep net roundaboutStep (newCoupledChain net x₀)
      (measurable_newCoupledChain net x₀) n S T hdisj idx hidx_mem hidx_inj
      (fun ω ↦ by
        dsimp only [newCoupledChain]; congr 2; funext ic
        by_cases h0 : ic.2 = 0 <;> simp [idx, h0])
      fun ω i ↦ ?_
    have hcongr (t : ℕ) (ht : t ≤ n) : newCoupledChain net x₀ t ω =
        newCoupledChain net x₀ t (fun p ↦ if p ∈ S then ω p else 0) := by
      induction t with
      | zero =>
        funext j
        have hmem (k : Fin L) : (0, (k, (0 : Fin (L + 1)))) ∈ S := Or.inl ⟨rfl, Nat.zero_le n⟩
        simp [newCoupledChain, hmem]
      | succ t ih =>
        dsimp only [newCoupledChain]; rw [ih (Nat.le_of_succ_le ht)]; congr 2; funext ic
        by_cases h0 : ic.2 = 0
        · have hmem : (t + 1, (ic.1, (0 : Fin (L + 1)))) ∈ S := Or.inl ⟨rfl, ht⟩; simp [h0, hmem]
        · have hmem : (t, ic) ∈ S := Or.inr ⟨h0, lt_of_lt_of_le (Nat.lt_succ_self t) ht⟩
          simp [h0, hmem]
    exact hcongr i.1 (Nat.lt_succ_iff.mp i.2)

private lemma coupling_old_new_model_aux (net : RingNetwork L) (x₀ : RoundaboutState L)
    (t : ℕ) (ω : StormCouplingSpace L) (i : Fin L) :
    (newCoupledChain net x₀ t ω i).1 =
      (oldCoupledChain net x₀ t ω i).1 +
        (if stormArrivalNoise net (fun k ↦ ω (t, (k, 0))) i then 1 else 0) ∧
    (newCoupledChain net x₀ t ω i).2 = (oldCoupledChain net x₀ t ω i).2 := by
  induction t generalizing i with
  | zero =>
    constructor <;> simp [newCoupledChain, oldCoupledChain]
  | succ t ih =>
    let ηOld := stepNoiseOfSlice net (fun ic ↦ ω (t, ic))
    let ηNew := stepNoiseOfSlice net (fun ic ↦
      if ic.2 = 0 then ω (t + 1, (ic.1, 0)) else ω (t, ic))
    have hη_arr (k : Fin L) :
        ηNew.1 k = stormArrivalNoise net (fun r ↦ ω (t + 1, (r, 0))) k := rfl
    have hη_stay (k j : Fin L) : ηNew.2 k j = ηOld.2 k j := by simp [ηNew, ηOld, stepNoiseOfSlice]
    have hq_pos (k : Fin L) : (0 < (newCoupledChain net x₀ t ω k).1) ↔
        (0 < (oldCoupledChain net x₀ t ω k).1 ∨ ηOld.1 k = true) := by
      rw [(ih k).1]; change 0 < (oldCoupledChain net x₀ t ω k).1 +
        (if ηOld.1 k = true then 1 else 0) ↔ _; cases ηOld.1 k <;> simp
    constructor
    · dsimp only [newCoupledChain, oldCoupledChain]
      change (roundaboutStep (newCoupledChain net x₀ t ω) ηNew i).1 =
        (oldRoundaboutStep (oldCoupledChain net x₀ t ω) ηOld i).1 +
          (if stormArrivalNoise net (fun k ↦ ω (t + 1, (k, 0))) i then 1 else 0)
      rw [roundaboutStep_fst, oldRoundaboutStep_fst, hη_arr i, (ih i).1, (ih i).2]
      change ((oldCoupledChain net x₀ t ω i).1 + (if ηOld.1 i = true then 1 else 0)) -
          (if 0 < (oldCoupledChain net x₀ t ω i).1 + (if ηOld.1 i = true then 1 else 0) ∧
              (oldCoupledChain net x₀ t ω i).2 = 0 then 1 else 0) +
          (if stormArrivalNoise net (fun k ↦ ω (t + 1, (k, 0))) i = true then 1 else 0) =
        ((oldCoupledChain net x₀ t ω i).1 -
          (if 0 < (oldCoupledChain net x₀ t ω i).1 ∧
              (oldCoupledChain net x₀ t ω i).2 = 0 ∧ ¬ηOld.1 i = true then 1 else 0) +
          (if (oldCoupledChain net x₀ t ω i).2 ≠ 0 ∧ ηOld.1 i = true then 1 else 0)) +
          (if stormArrivalNoise net (fun k ↦ ω (t + 1, (k, 0))) i = true then 1 else 0)
      by_cases hc : (oldCoupledChain net x₀ t ω i).2 = 0 <;> cases ηOld.1 i <;> simp [hc]
    · let k := i - 1; have hik : i = k + 1 := (sub_add_cancel i 1).symm; rw [hik]
      dsimp only [newCoupledChain, oldCoupledChain]
      change (roundaboutStep (newCoupledChain net x₀ t ω) ηNew (k + 1)).2 =
        (oldRoundaboutStep (oldCoupledChain net x₀ t ω) ηOld (k + 1)).2
      rw [roundaboutStep_snd_add_one, oldRoundaboutStep_snd_add_one, (ih k).2]; simp_rw [hq_pos k]
      by_cases hc : (oldCoupledChain net x₀ t ω k).2 = 0
      · simp only [hc, and_true, Fin.cases_zero]
        by_cases hq : 0 < (oldCoupledChain net x₀ t ω k).1
        · cases ηOld.1 k <;> simp [hq]
        · have hq0 : (oldCoupledChain net x₀ t ω k).1 = 0 := Nat.eq_zero_of_not_pos hq
          cases ηOld.1 k <;> simp [hq0]
      · simp only [hc, and_false, false_and, or_self, ↓reduceIte]
        obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hc; simp [← hj, hη_stay]

-- `\label{Prop: coupling old new model}`, `\label{Eqn: coupling 2 property}`
-- (`Stability1_9_sec6.tex:149-167`, `Stability1_9_secA.tex:119-169`).
/-- At every time `t`, the cell states of `newCoupledChain` and `oldCoupledChain` coincide
everywhere, while each queue length differs by `1_{U_{i0}(t) ≤ p_i}`. -/
theorem coupling_old_new_model (net : RingNetwork L) (x₀ : RoundaboutState L)
    (t : ℕ) (ω : StormCouplingSpace L) (i : Fin L) :
    (newCoupledChain net x₀ t ω i).1 =
      (oldCoupledChain net x₀ t ω i).1 +
        (Set.Iic (net.p i)).indicator (fun _ ↦ 1) (ω (t, (i, 0)) : ℝ) ∧
    (newCoupledChain net x₀ t ω i).2 = (oldCoupledChain net x₀ t ω i).2 := by
  refine ⟨(coupling_old_new_model_aux net x₀ t ω i).1.trans ?_,
    (coupling_old_new_model_aux net x₀ t ω i).2⟩
  congr 1; by_cases hle : (ω (t, (i, 0)) : ℝ) ≤ net.p i
  · simp [(stormArrivalNoise_eq_true_iff net (fun k ↦ ω (t, (k, 0))) i).mpr hle,
      Set.indicator_of_mem (Set.mem_Iic.mpr hle)]
  · simp [(stormArrivalNoise_eq_false_iff net (fun k ↦ ω (t, (k, 0))) i).mpr (not_le.mp hle),
      Set.indicator_of_notMem (Set.mem_Iic.not.mpr hle)]

/-- Corollary of `coupling_old_new_model`: at every time `t` and queue `i`, the queue lengths of
`newCoupledChain` and `oldCoupledChain` differ by at most `1`. -/
theorem coupling_old_new_model_queue_diff_le_one (net : RingNetwork L) (x₀ : RoundaboutState L)
    (t : ℕ) (ω : StormCouplingSpace L) (i : Fin L) :
    (oldCoupledChain net x₀ t ω i).1 ≤ (newCoupledChain net x₀ t ω i).1 ∧
      (newCoupledChain net x₀ t ω i).1 ≤ (oldCoupledChain net x₀ t ω i).1 + 1 := by
  have h := (coupling_old_new_model_aux net x₀ t ω i).1; split_ifs at h <;> omega

omit [NeZero L] in
private lemma ae_zero_arrival_false (net : RingNetwork L) :
    ∀ᵐ ω ∂(stormCouplingMeasure L),
      ∀ t : ℕ, ∀ i : Fin L, net.p i = 0 →
        stormArrivalNoise net (fun k ↦ ω (t, (k, 0))) i = false := by
  rw [ae_all_iff]; intro t; rw [ae_all_iff]; intro i
  by_cases hp0 : net.p i = 0
  · refine ae_iff.mpr ?_
    have hset : {ω : StormCouplingSpace L |
        ¬ (net.p i = 0 → stormArrivalNoise net (fun k ↦ ω (t, (k, 0))) i = false)} =
        (fun ω ↦ ω (t, (i, 0))) ⁻¹' {(0 : unitInterval)} := by
      ext ω; simp only [Set.mem_ofPred_eq, not_forall, Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun ⟨_, hne⟩ ↦ ?_, fun h0 ↦ ⟨hp0, ?_⟩⟩
      · have ht : stormArrivalNoise net (fun k ↦ ω (t, (k, 0))) i = true := by
          cases hb : stormArrivalNoise net (fun k ↦ ω (t, (k, 0))) i <;> simp_all
        have hle := (stormArrivalNoise_eq_true_iff net _ i).mp ht
        rw [hp0] at hle; exact Subtype.ext (le_antisymm hle (unitInterval.nonneg _))
      · have hle : (ω (t, (i, 0)) : ℝ) ≤ net.p i := by simp [h0, hp0]
        simp [(stormArrivalNoise_eq_true_iff net (fun k ↦ ω (t, (k, 0))) i).mpr hle]
    rw [hset, ← Measure.map_apply (measurable_pi_apply (t, (i, 0))) (measurableSet_singleton _),
      stormCouplingMeasure, Measure.infinitePi_map_eval, measure_singleton]
  · exact Eventually.of_forall fun _ h ↦ False.elim (hp0 h)

private lemma isPositiveRecurrent_iff_zero_lt_toReal_inv {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (x : S) :
    κ.IsPositiveRecurrent x ↔ 0 < (κ.meanReturnTime x)⁻¹.toReal := by
  rw [Kernel.isPositiveRecurrent_iff, ENNReal.toReal_pos_iff]
  have hne0 : κ.meanReturnTime x ≠ 0 := (zero_lt_one.trans_le Kernel.one_le_meanReturnTime).ne'
  exact ⟨fun h ↦ ⟨ENNReal.inv_pos.mpr h.ne, ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hne0)⟩,
    fun h ↦ lt_top_iff_ne_top.mpr (ENNReal.inv_pos.mp h.1)⟩

-- `\label{Prop: coupling old new model}` (`Stability1_9_sec6.tex:149-167`).
/-- Equivalence of stability between `X¹` and `X̃`: `net.IsStable` holds if and only if
`oldRoundaboutKernel net` is positive recurrent at `emptyRoundaboutState L`. -/
theorem isStable_iff_oldRoundaboutKernel_isPositiveRecurrent (net : RingNetwork L) :
    net.IsStable ↔ (oldRoundaboutKernel net).IsPositiveRecurrent (emptyRoundaboutState L) := by
  classical
  let e := emptyRoundaboutState L; let P := stormCouplingMeasure L
  let Xold := oldCoupledChain net e; let Xnew := newCoupledChain net e
  have hlawOld := hasLaw_oldCoupledChain net e; have hlawNew := hasLaw_newCoupledChain net e
  have hlimOld := hlawOld.tendsto_integral_visitCount_div_markovChainLaw_dirac
  have hlimNew (s : RoundaboutState L) : Tendsto (fun n : ℕ ↦
      ∫ ω, (visitCount (fun k ↦ Xnew (k + 1) ω) s n : ℝ) / n ∂P) atTop
      (𝓝 ((markovChainLaw (coupledInitMeasure net e) (roundaboutKernel net)).real
          {x | hittingAfter (fun n x ↦ x n) {s} 0 x ≠ ⊤} *
        ((roundaboutKernel net).meanReturnTime s)⁻¹.toReal)) := by
    have hm (n : ℕ) : Measurable (fun x : ℕ → RoundaboutState L ↦
        (visitCount (fun k ↦ x (k + 1)) s n : ℝ) / n) :=
      ((measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp
        (measurable_visitCount_comp s n (measurableSet_singleton s)
          (fun i _ ↦ measurable_pi_apply (i + 1)))).div_const n
    simp_rw [show ∀ n, (∫ ω, (visitCount (fun k ↦ Xnew (k + 1) ω) s n : ℝ) / n ∂P) =
        ∫ x, (visitCount (fun k ↦ x (k + 1)) s n : ℝ) / n
          ∂(markovChainLaw (coupledInitMeasure net e) (roundaboutKernel net)) from
      fun n ↦ hlawNew.integral_comp (hm n).aestronglyMeasurable]
    exact Measure.tendsto_integral_visitCount_div_markovChainLaw
      (coupledInitMeasure net e) (roundaboutKernel net) s
  have hint_vc (X : ℕ → StormCouplingSpace L → RoundaboutState L)
      (hX : ∀ t, Measurable (X t)) (s : RoundaboutState L) (n : ℕ) :
      Integrable (fun ω ↦ (visitCount (fun k ↦ X (k + 1) ω) s n : ℝ) / n) P := by
    have hm : Measurable (fun ω ↦ (visitCount (fun k ↦ X (k + 1) ω) s n : ℝ) / n) :=
      ((measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp
        (measurable_visitCount_comp s n (measurableSet_singleton s)
          (fun k _ ↦ hX (k + 1)))).div_const n
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    by_cases hn : n = 0 <;> [simp [hn]; exact (div_le_one (Nat.cast_pos.mpr
      (Nat.pos_of_ne_zero hn))).2 (by exact_mod_cast visitCount_le (fun k ↦ X (k + 1) ω) s n)]
  rw [RingNetwork.isStable_iff, isPositiveRecurrent_iff_zero_lt_toReal_inv,
    isPositiveRecurrent_iff_zero_lt_toReal_inv]
  constructor
  · intro hposNew
    have hle_int (n : ℕ) : (∫ ω, (visitCount (fun k ↦ Xnew (k + 1) ω) e n : ℝ) / n ∂P) ≤
        ∫ ω, (visitCount (fun k ↦ Xold (k + 1) ω) e n : ℝ) / n ∂P :=
      integral_mono (hint_vc Xnew (measurable_newCoupledChain net e) e n)
        (hint_vc Xold (measurable_oldCoupledChain net e) e n) fun ω ↦
        div_le_div_of_nonneg_right (by
          norm_cast; simp only [visitCount_eq_count, Nat.count_eq_card_filter_range]
          refine Finset.card_le_card (Finset.monotone_filter_right _ fun k _ hk ↦ ?_)
          funext i; have h1 := (coupling_old_new_model_aux net e (k + 1) ω i).1
          have h2 := (coupling_old_new_model_aux net e (k + 1) ω i).2
          have hni : newCoupledChain net e (k + 1) ω i = emptyRoundaboutState L i := congrFun hk i
          rw [emptyRoundaboutState_apply, Prod.mk.injEq] at hni
          rw [hni.1] at h1; rw [hni.2] at h2
          change oldCoupledChain net e (k + 1) ω i = emptyRoundaboutState L i
          rw [emptyRoundaboutState_apply]; exact Prod.ext (by omega) h2.symm)
          (Nat.cast_nonneg n)
    have hhit_pos : 0 < (markovChainLaw (coupledInitMeasure net e) (roundaboutKernel net)).real
        {x | hittingAfter (fun n x ↦ x n) {e} 0 x ≠ ⊤} := by
      have hm_le : (coupledInitMeasure net e) {e} ≤
          (markovChainLaw (coupledInitMeasure net e) (roundaboutKernel net))
            {x | hittingAfter (fun n x ↦ x n) {e} 0 x ≠ ⊤} := by
        nth_rw 1 [← markovChainLaw_map_eval_zero (coupledInitMeasure net e) (roundaboutKernel net)]
        rw [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton e)]
        exact measure_mono fun x hx ↦
          ne_top_of_le_ne_top WithTop.coe_ne_top (hittingAfter_le_of_mem le_rfl hx)
      rw [measureReal_def]
      exact ENNReal.toReal_pos
        (lt_of_lt_of_le (coupledInitMeasure_empty_singleton net).2 hm_le).ne' (measure_ne_top _ _)
    exact (mul_pos hhit_pos hposNew).trans_le
      (le_of_tendsto_of_tendsto (hlimNew e) hlimOld (Eventually.of_forall hle_int))
  · intro hposOld
    let B : Finset (RoundaboutState L) :=
      (finite_arrBox L).toFinset.filter (fun s ↦ ∀ i, (s i).1 = 1 → 0 < net.p i)
    have hle_int (n : ℕ) : (∫ ω, (visitCount (fun k ↦ Xold (k + 1) ω) e n : ℝ) / n ∂P) ≤
        ∑ s ∈ B, ∫ ω, (visitCount (fun k ↦ Xnew (k + 1) ω) s n : ℝ) / n ∂P := by
      rw [← integral_finsetSum _ (fun s _ ↦ hint_vc Xnew (measurable_newCoupledChain net e) s n)]
      refine integral_mono_ae (hint_vc Xold (measurable_oldCoupledChain net e) e n)
        (integrable_finsetSum _ fun s _ ↦ hint_vc Xnew (measurable_newCoupledChain net e) s n) ?_
      filter_upwards [ae_zero_arrival_false net] with ω hω
      rw [← Finset.sum_div]; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      norm_cast; simp only [visitCount_eq_count, Nat.count_eq_card_filter_range]
      refine (Finset.card_le_card (t := B.biUnion fun s ↦
          (Finset.range n).filter fun k ↦ Xnew (k + 1) ω = s) fun k hk ↦ ?_).trans
        Finset.card_biUnion_le
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      refine Finset.mem_biUnion.mpr
        ⟨Xnew (k + 1) ω, ?_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk.1, rfl⟩⟩
      simp only [B, Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨fun i ↦ ?_, fun i h1 ↦ ?_⟩
      · have h1' := (coupling_old_new_model_aux net e (k + 1) ω i).1
        have h2' := (coupling_old_new_model_aux net e (k + 1) ω i).2
        have hoi : oldCoupledChain net e (k + 1) ω i = (0, 0) := congrFun hk.2 i
        rw [hoi] at h1' h2'; refine ⟨?_, h2'⟩; rw [h1']; split_ifs <;> omega
      · by_contra hnp; have hp0 : net.p i = 0 := le_antisymm (not_lt.mp hnp) (net.p_nonneg i)
        have h1' := (coupling_old_new_model_aux net e (k + 1) ω i).1
        have he0 : (oldCoupledChain net e (k + 1) ω i).1 = 0 := congrArg Prod.fst (congrFun hk.2 i)
        change (newCoupledChain net e (k + 1) ω i).1 = 1 at h1
        rw [h1, he0, zero_add, hω (k + 1) i hp0] at h1'; simp at h1'
    have hlim_sum : Tendsto (fun n ↦
        ∑ s ∈ B, ∫ ω, (visitCount (fun k ↦ Xnew (k + 1) ω) s n : ℝ) / n ∂P) atTop
        (𝓝 (∑ s ∈ B, (markovChainLaw (coupledInitMeasure net e) (roundaboutKernel net)).real
            {x | hittingAfter (fun n x ↦ x n) {s} 0 x ≠ ⊤} *
          ((roundaboutKernel net).meanReturnTime s)⁻¹.toReal)) := by
      induction B using Finset.induction_on with
      | empty => simp
      | @insert a B' ha ih => simpa [Finset.sum_insert ha] using (hlimNew a).add ih
    have hpos_sum := hposOld.trans_le
      (le_of_tendsto_of_tendsto hlimOld hlim_sum (Eventually.of_forall hle_int))
    have hex_pos : ∃ s ∈ B, 0 < ((roundaboutKernel net).meanReturnTime s)⁻¹.toReal := by
      by_contra hnone; push Not at hnone
      have h0 : ∑ s ∈ B, (markovChainLaw (coupledInitMeasure net e) (roundaboutKernel net)).real
            {x | hittingAfter (fun n x ↦ x n) {s} 0 x ≠ ⊤} *
          ((roundaboutKernel net).meanReturnTime s)⁻¹.toReal ≤ 0 :=
        Finset.sum_nonpos fun s hs ↦ by simp [le_antisymm (hnone s hs) ENNReal.toReal_nonneg]
      linarith
    obtain ⟨s, hsB, hpos_s⟩ := hex_pos
    simp only [B, Finset.mem_filter, Set.Finite.mem_toFinset] at hsB
    exact (isPositiveRecurrent_iff_zero_lt_toReal_inv _ e).mp
      ((roundaboutKernel_communicates_empty_of_arrBox net hsB.1 hsB.2).isPositiveRecurrent_iff.mp
        ((isPositiveRecurrent_iff_zero_lt_toReal_inv _ s).mpr hpos_s))

end OldRoundabout

/-! ### 2. Section 6.3: General sojourn-time routing extensions -/

section GeneralSojourn

variable {L : ℕ} [NeZero L]

private lemma visitsGivenSojourn_eq_card (i j : Fin L) (t : ℕ) :
    visitsGivenSojourn i j t =
      ((Finset.range t).filter fun m : ℕ ↦ j + 1 + (m : Fin L) = i).card := rfl

-- `Stability1_9_sec6.tex:170-217` (`\label{subsec: model extensions}`).
/-- Expected number of visits to cell `i` by a vehicle entering at cell `j` under an arbitrary
sojourn-time distribution `μ : PMF ℕ`. -/
noncomputable def generalVisitsExpected (μ : PMF ℕ) (i j : Fin L) : ℝ :=
  ∫ t, (visitsGivenSojourn i j t : ℝ) ∂μ.toMeasure

/-- The number of visits `visitsGivenSojourn i j t` during a sojourn of length `t` is at most
`t`. -/
lemma visitsGivenSojourn_le (i j : Fin L) (t : ℕ) : visitsGivenSojourn i j t ≤ t := by
  rw [visitsGivenSojourn_eq_card]; exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range t)

/-- Whenever `μ` has finite mean sojourn time, the visit-count observable `visitsGivenSojourn i j`
is integrable against `μ.toMeasure`. -/
theorem generalVisitsExpected_integrable (μ : PMF ℕ) (i j : Fin L)
    (hμ : Integrable (fun t : ℕ ↦ (t : ℝ)) μ.toMeasure) :
    Integrable (fun t : ℕ ↦ (visitsGivenSojourn i j t : ℝ)) μ.toMeasure :=
  hμ.mono' Measurable.of_discrete.aestronglyMeasurable (Eventually.of_forall fun t ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (visitsGivenSojourn_le i j t))

private lemma visitsGivenSojourn_ennreal_tsum (i j : Fin L) (t : ℕ) :
    (visitsGivenSojourn i j t : ℝ≥0∞) =
      ∑' n : ℕ, {t' : ℕ | (i - (j + 1) : Fin L).val + 1 + n * L ≤ t'}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) t := by
  let d : ℕ := (i - (j + 1) : Fin L).val; have hd_lt : d < L := Fin.isLt _
  have hcard : visitsGivenSojourn i j t =
      ((Finset.range t).filter fun n : ℕ ↦ d + 1 + n * L ≤ t).card := by
    rw [visitsGivenSojourn_eq_card]
    have hfilt : ((Finset.range t).filter fun m : ℕ ↦ j + 1 + (m : Fin L) = i) =
        ((Finset.range t).filter fun n : ℕ ↦ d + 1 + n * L ≤ t).image (fun n ↦ d + n * L) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      refine ⟨fun ⟨hmt, hm⟩ ↦ ?_, fun ⟨n, ⟨_, hle⟩, h⟩ ↦ ⟨by omega, ?_⟩⟩
      · have hmod : m % L = d := by
          simpa [Fin.val_natCast, d] using congrArg Fin.val (eq_sub_of_add_eq' hm)
        have hdm : m = d + (m / L) * L := by
          have := (Nat.div_add_mod m L).symm; rw [hmod, add_comm, mul_comm] at this; exact this
        exact ⟨m / L, ⟨(Nat.div_le_self m L).trans_lt hmt, by omega⟩, hdm.symm⟩
      · subst h
        have hmod : (d + n * L) % L = d := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd_lt]
        exact add_eq_of_eq_sub' (Fin.ext (by rw [Fin.val_natCast]; exact hmod))
    rw [hfilt, Finset.card_image_of_injective _ fun a b hab ↦
      Nat.eq_of_mul_eq_mul_right (NeZero.pos L) (Nat.add_left_cancel hab)]
  rw [hcard]
  have hhas : HasSum (fun n : ℕ ↦ {t' : ℕ | d + 1 + n * L ≤ t'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) t)
      (∑ n ∈ (Finset.range t).filter (fun n : ℕ ↦ d + 1 + n * L ≤ t),
        {t' : ℕ | d + 1 + n * L ≤ t'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) t) := by
    refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_range, not_and] at hn
    by_cases hlt : d + 1 + n * L ≤ t
    · exfalso; have : n ≤ n * L := Nat.le_mul_of_pos_right n (NeZero.pos L)
      exact (hn (by omega)) hlt
    · simp [Set.indicator_of_notMem, hlt]
  rw [hhas.tsum_eq, show (∑ n ∈ (Finset.range t).filter (fun n : ℕ ↦ d + 1 + n * L ≤ t),
      {t' : ℕ | d + 1 + n * L ≤ t'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) t) =
      ∑ _n ∈ (Finset.range t).filter (fun n : ℕ ↦ d + 1 + n * L ≤ t), (1 : ℝ≥0∞) from
    Finset.sum_congr rfl fun n hn ↦ by simp [(Finset.mem_filter.mp hn).2]]
  simp

-- `Stability1_9_sec6.tex:170-217`.
/-- For any sojourn-time distribution `μ : PMF ℕ` with finite expectation,
`generalVisitsExpected μ i j = ∑' n, ℙ(T_j ≥ (i - (j + 1) mod L) + 1 + n L)`. -/
theorem general_expectation_visits_eq (μ : PMF ℕ) (i j : Fin L)
    (hμ : Integrable (fun t : ℕ ↦ (t : ℝ)) μ.toMeasure) :
    generalVisitsExpected μ i j =
      ∑' n : ℕ, μ.toMeasure.real {t : ℕ | (i - (j + 1) : Fin L).val + 1 + n * L ≤ t} := by
  have hint := generalVisitsExpected_integrable μ i j hμ
  have hlint : ∫⁻ t, (visitsGivenSojourn i j t : ℝ≥0∞) ∂μ.toMeasure =
      ∑' n : ℕ, μ.toMeasure {t : ℕ | (i - (j + 1) : Fin L).val + 1 + n * L ≤ t} := by
    simp_rw [visitsGivenSojourn_ennreal_tsum]
    rw [lintegral_tsum (fun n ↦ Measurable.of_discrete.aemeasurable)]
    exact tsum_congr fun n ↦ by rw [lintegral_indicator MeasurableSet.of_discrete, setLIntegral_one]
  have hfin : (∑' n : ℕ, μ.toMeasure {t : ℕ | (i - (j + 1) : Fin L).val + 1 + n * L ≤ t}) ≠ ⊤ := by
    rw [← hlint]
    have hle : ∫⁻ t, (visitsGivenSojourn i j t : ℝ≥0∞) ∂μ.toMeasure ≤
        ∫⁻ t, ENNReal.ofReal (t : ℝ) ∂μ.toMeasure :=
      lintegral_mono fun t ↦ by
        rw [ENNReal.ofReal_natCast]; exact Nat.cast_le.mpr (visitsGivenSojourn_le i j t)
    exact (lt_of_le_of_lt hle (by
      simpa [hasFiniteIntegral_iff_norm, Real.norm_eq_abs,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hμ.hasFiniteIntegral)).ne
  have heq_ofReal : (∫⁻ t, ENNReal.ofReal (visitsGivenSojourn i j t : ℝ) ∂μ.toMeasure).toReal =
      generalVisitsExpected μ i j :=
    (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun t ↦ Nat.cast_nonneg _)
      hint.aestronglyMeasurable).symm
  rw [← heq_ofReal]; simp_rw [ENNReal.ofReal_natCast]
  rw [hlint, ENNReal.tsum_toReal_eq (fun n ↦ measure_ne_top _ _)]; rfl

/-- Fixed-route / finite-support specialization of `general_expectation_visits_eq`. -/
theorem general_expectation_visits_eq_of_finite_support (μ : PMF ℕ) (i j : Fin L)
    (hfin : μ.support.Finite) :
    generalVisitsExpected μ i j =
      ∑' n : ℕ, μ.toMeasure.real {t : ℕ | (i - (j + 1) : Fin L).val + 1 + n * L ≤ t} := by
  refine general_expectation_visits_eq μ i j ?_
  let M : ℝ := ((hfin.toFinset.sup id : ℕ) : ℝ)
  refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable M ?_
  have hae : ∀ᵐ t ∂μ.toMeasure, t ∈ μ.support := by
    rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff (hs := MeasurableSet.of_discrete)]
    exact Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ h2 h1
  filter_upwards [hae] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (Finset.le_sup (f := id) (hfin.mem_toFinset.mpr ht))

/-- Compatibility check: when `μ = sojournPMF net j`, `generalVisitsExpected` recovers
`b net i j`. -/
theorem general_expectation_visits_sojournPMF_eq_b (net : RingNetwork L) (i j : Fin L) :
    generalVisitsExpected (sojournPMF net j) i j = b net i j := by
  dsimp only [generalVisitsExpected]; exact expectation_visits_eq_b net i j

end GeneralSojourn

end Papers.arxiv_2206_07006
