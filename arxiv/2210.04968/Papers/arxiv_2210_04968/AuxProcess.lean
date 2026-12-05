module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo O. de Carvalho, Fábio P. Machado,
   "The coverage ratio of the frog model on complete graphs", arXiv:2210.04968v1,
   https://arxiv.org/abs/2210.04968. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_04968.FrogModel

/-!
# Auxiliary Round-by-Round Frog Process

This module formalizes Section 2 of de Carvalho and Machado
(`arXiv:2210.04968v1`): the sequential auxiliary process on a finite rooted graph that evaluates
one active particle per round, replenishing an empty queue with an extra active particle at the
root `v₀`.

## Main declarations

- `Papers.arxiv_2210_04968.frogAuxMeasure`: product measure on `ℕ → Bool × (V → V)` of i.i.d.
  survival-and-jump draws.
- `Papers.arxiv_2210_04968.frogAuxStep`, `Papers.arxiv_2210_04968.frogAuxState`,
  `Papers.arxiv_2210_04968.auxVisitedSet`, `Papers.arxiv_2210_04968.auxActiveQueue`,
  `Papers.arxiv_2210_04968.auxActingVertex`, `Papers.arxiv_2210_04968.auxOffspring`:
  sequential state transition, acting particle position, and descendant count $X_k \in \{0, 1, 2\}$.
- `Papers.arxiv_2210_04968.auxPotActive`, `Papers.arxiv_2210_04968.auxExtinctionTime`,
  `Papers.arxiv_2210_04968.auxActive`, `Papers.arxiv_2210_04968.auxPotVisited`,
  `Papers.arxiv_2210_04968.auxVisited`, `Papers.arxiv_2210_04968.auxVisitedInfty`:
  potentially active counts $A'_k$, original extinction time $R$, active counts $A_k$, potentially
  visited counts $V'_k$, stopped visited counts $V_k$, and limit $V_\infty = V_R$.
- `Papers.arxiv_2210_04968.ae_auxExtinctionTime_lt_top_of_lt_one`,
  `Papers.arxiv_2210_04968.ae_auxVisitedInfty_eq_auxPotVisited_extinction`: almost-sure finite
  extinction $R < \infty$ when $p < 1$, and identification $V_\infty = V'_R$ a.s.

## Source correspondence

- `CovRatio-Out10.tex`:
  - Section 2 (, –):
    `frogAuxMeasure`, `frogAuxState`, `auxOffspring`, `auxPotActive`, `auxExtinctionTime`,
    `auxActive`, `auxPotVisited`, `auxVisited`, `auxVisitedInfty`,
    `ae_auxExtinctionTime_lt_top_of_lt_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_04968

open MeasureTheory ProbabilityTheory SimpleGraph Finset
open scoped ENNReal

section AuxiliaryProcess

variable {V : Type*}

/-- Round-by-round law for the auxiliary sequential process (`ξ k : Bool × (V → V)`). -/
noncomputable def frogAuxMeasure [Fintype V] [MeasurableSpace V] (G : SimpleGraph V)
    (p : unitInterval) : Measure (ℕ → Bool × (V → V)) :=
  Measure.infinitePi fun _ : ℕ ↦ frogLocalStepMeasure G p

theorem frogAuxMeasure_def [Fintype V] [MeasurableSpace V] (G : SimpleGraph V) (p : unitInterval) :
    frogAuxMeasure G p = Measure.infinitePi fun _ : ℕ ↦ frogLocalStepMeasure G p := rfl

instance isProbabilityMeasure_frogAuxMeasure [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (p : unitInterval) :
    IsProbabilityMeasure (frogAuxMeasure G p) := by
  rw [frogAuxMeasure_def]; infer_instance

theorem hasLaw_eval_frogAuxMeasure [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (p : unitInterval) (k : ℕ) :
    HasLaw (fun ξ : ℕ → Bool × (V → V) ↦ ξ k) (frogLocalStepMeasure G p) (frogAuxMeasure G p) where
  aemeasurable := (measurable_pi_apply k).aemeasurable
  map_eq := by rw [frogAuxMeasure_def]; exact (measurePreserving_eval_infinitePi _ k).map_eq

theorem iIndepFun_eval_frogAuxMeasure [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (p : unitInterval) :
    iIndepFun (fun k (ξ : ℕ → Bool × (V → V)) ↦ ξ k) (frogAuxMeasure G p) := by
  rw [frogAuxMeasure_def]; exact iIndepFun_infinitePi fun _ ↦ measurable_id

variable [DecidableEq V]

/-- Single round transition of the auxiliary sequential process, returning `(vis', queue', X)`
where `X ∈ {0, 1, 2}` is the descendant count produced in this round. When `st.2` is empty, a
fresh extra active particle is placed at `v₀` before acting. -/
def frogAuxStep (v₀ : V) (st : Finset V × List V) (step : Bool × (V → V)) :
    Finset V × List V × ℕ :=
  let q : List V := if st.2.isEmpty then [v₀] else st.2
  match q with
  | [] => (st.1, [], 0)
  | u :: rest =>
    if step.1 = false then (st.1, rest, 0)
    else
      let y : V := step.2 u
      if y ∈ st.1 then (st.1, rest ++ [y], 1)
      else (insert y st.1, rest ++ [y, y], 2)

/-- Auxiliary sequential state `(visited, activeQueue)` after `k` rounds (`k ≥ 0`), starting from
`({v₀}, [v₀])`. -/
def frogAuxState (v₀ : V) (ξ : ℕ → Bool × (V → V)) : ℕ → Finset V × List V
  | 0 => ({v₀}, [v₀])
  | k + 1 =>
    let res := frogAuxStep v₀ (frogAuxState v₀ ξ k) (ξ k)
    (res.1, res.2.1)

@[simp, grind =]
theorem frogAuxState_zero (v₀ : V) (ξ : ℕ → Bool × (V → V)) :
    frogAuxState v₀ ξ 0 = ({v₀}, [v₀]) := rfl

@[simp, grind =]
theorem frogAuxState_succ (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    frogAuxState v₀ ξ (k + 1) =
      let res := frogAuxStep v₀ (frogAuxState v₀ ξ k) (ξ k)
      (res.1, res.2.1) := rfl

/-- Set of vertices visited by the auxiliary process (including extra particles) after `k` rounds.
-/
def auxVisitedSet (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) : Finset V :=
  (frogAuxState v₀ ξ k).1

@[simp, grind =]
theorem auxVisitedSet_apply (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    auxVisitedSet v₀ ξ k = (frogAuxState v₀ ξ k).1 := rfl

@[simp, grind =]
theorem auxVisitedSet_zero (v₀ : V) (ξ : ℕ → Bool × (V → V)) :
    auxVisitedSet v₀ ξ 0 = {v₀} := rfl

/-- Active particle queue at the end of `k` rounds of the auxiliary process. -/
def auxActiveQueue (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) : List V :=
  (frogAuxState v₀ ξ k).2

@[simp, grind =]
theorem auxActiveQueue_apply (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    auxActiveQueue v₀ ξ k = (frogAuxState v₀ ξ k).2 := rfl

@[simp, grind =]
theorem auxActiveQueue_zero (v₀ : V) (ξ : ℕ → Bool × (V → V)) :
    auxActiveQueue v₀ ξ 0 = [v₀] := rfl

/-- Vertex currently occupied by the particle acting in round `k` (0-indexed). -/
def auxActingVertex (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) : V :=
  match auxActiveQueue v₀ ξ k with
  | [] => v₀
  | u :: _ => u

/-- Descendant count `X_{k+1} ∈ {0, 1, 2}` produced in round `k` (0-indexed) of the auxiliary
process. -/
def auxOffspring (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) : ℕ :=
  (frogAuxStep v₀ (frogAuxState v₀ ξ k) (ξ k)).2.2

theorem auxOffspring_eq (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    auxOffspring v₀ ξ k =
      if (ξ k).1 = false then 0
      else if (ξ k).2 (auxActingVertex v₀ ξ k) ∈ auxVisitedSet v₀ ξ k then 1 else 2 := by
  cases hq : (frogAuxState v₀ ξ k).2 with
  | nil =>
      simp only [auxOffspring, auxActingVertex, auxActiveQueue, auxVisitedSet, frogAuxStep, hq,
        List.isEmpty_nil, ↓reduceIte]
      split_ifs <;> rfl
  | cons u rest =>
      simp only [auxOffspring, auxActingVertex, auxActiveQueue, auxVisitedSet, frogAuxStep, hq,
        List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> rfl

theorem auxOffspring_le_two (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    auxOffspring v₀ ξ k ≤ 2 := by
  rw [auxOffspring_eq]; split_ifs <;> omega

theorem auxOffspring_eq_zero_iff (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    auxOffspring v₀ ξ k = 0 ↔ (ξ k).1 = false := by
  rw [auxOffspring_eq]; split_ifs with h1 <;> simp [h1]

theorem auxOffspring_eq_one_iff (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    auxOffspring v₀ ξ k = 1 ↔
      (ξ k).1 = true ∧ (ξ k).2 (auxActingVertex v₀ ξ k) ∈ auxVisitedSet v₀ ξ k := by
  rw [auxOffspring_eq, auxVisitedSet_apply]
  cases h1 : (ξ k).1 <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false, true_and]
  · simp
  · split_ifs with h2 <;> simp [h2]

theorem auxOffspring_eq_two_iff (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    auxOffspring v₀ ξ k = 2 ↔
      (ξ k).1 = true ∧ (ξ k).2 (auxActingVertex v₀ ξ k) ∉ auxVisitedSet v₀ ξ k := by
  rw [auxOffspring_eq, auxVisitedSet_apply]
  cases h1 : (ξ k).1 <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false, true_and]
  · simp
  · split_ifs with h2 <;> simp [h2]

theorem auxVisitedSet_subset_succ (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    auxVisitedSet v₀ ξ k ⊆ auxVisitedSet v₀ ξ (k + 1) := by
  simp only [auxVisitedSet, frogAuxState_succ, frogAuxStep]
  cases (frogAuxState v₀ ξ k).2 <;> dsimp <;> split_ifs <;> simp [Finset.subset_insert]

theorem auxVisitedSet_mono (v₀ : V) (ξ : ℕ → Bool × (V → V)) :
    Monotone (auxVisitedSet v₀ ξ) :=
  monotone_nat_of_le_succ fun k ↦ auxVisitedSet_subset_succ v₀ ξ k

theorem root_mem_auxVisitedSet (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    v₀ ∈ auxVisitedSet v₀ ξ k :=
  auxVisitedSet_mono v₀ ξ (Nat.zero_le k) (by simp)

theorem auxActiveQueue_mem_auxVisitedSet {v₀ : V} {ξ : ℕ → Bool × (V → V)} {k : ℕ} {w : V}
    (hw : w ∈ auxActiveQueue v₀ ξ k) : w ∈ auxVisitedSet v₀ ξ k := by
  induction k generalizing w with
  | zero => simp only [auxActiveQueue_zero, List.mem_singleton] at hw; simp [hw]
  | succ k ih =>
      simp only [auxActiveQueue, frogAuxState_succ, frogAuxStep] at hw
      simp only [auxVisitedSet, frogAuxState_succ, frogAuxStep]
      set q := if (frogAuxState v₀ ξ k).2.isEmpty then [v₀] else (frogAuxState v₀ ξ k).2
      have hq_mem : ∀ z ∈ q, z ∈ auxVisitedSet v₀ ξ k := fun z hz ↦ by
        cases hst : (frogAuxState v₀ ξ k).2 with
        | nil =>
            simp only [q, hst, List.isEmpty_nil, ↓reduceIte, List.mem_singleton] at hz
            subst hz; exact root_mem_auxVisitedSet z ξ k
        | cons u rest =>
            simp only [q, hst, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hz
            exact ih (by simpa [auxActiveQueue, hst] using hz)
      cases hq : q with
      | nil => simp [hq] at hw
      | cons u rest =>
          rw [hq] at hw; dsimp at hw
          by_cases hsurv : (ξ k).1 = false
          · simp only [hsurv, ↓reduceIte] at hw ⊢
            exact hq_mem w (by rw [hq]; exact List.mem_cons_of_mem u hw)
          · by_cases hy : (ξ k).2 u ∈ (frogAuxState v₀ ξ k).1
            · simp only [hsurv, ↓reduceIte, hy] at hw ⊢
              rcases List.mem_append.mp hw with hw' | hw'
              · exact hq_mem w (by rw [hq]; exact List.mem_cons_of_mem u hw')
              · simp only [List.mem_singleton] at hw'; subst hw'; exact hy
            · simp only [hsurv, ↓reduceIte, hy] at hw ⊢
              rcases List.mem_append.mp hw with hw' | hw'
              · exact Finset.mem_insert_of_mem
                  (hq_mem w (by rw [hq]; exact List.mem_cons_of_mem u hw'))
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
                rcases hw' with rfl | rfl <;> exact Finset.mem_insert_self _ _

theorem auxActingVertex_mem_auxVisitedSet (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    auxActingVertex v₀ ξ k ∈ auxVisitedSet v₀ ξ k := by
  simp only [auxActingVertex]
  cases hq : auxActiveQueue v₀ ξ k with
  | nil => exact root_mem_auxVisitedSet v₀ ξ k
  | cons u _ => exact auxActiveQueue_mem_auxVisitedSet (by rw [hq]; simp)

/-- Potentially active particle count $A'_k = 1 + \sum_{j=0}^{k-1} (X_{j+1} - 1)$
after `k` rounds. -/
def auxPotActive (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) : ℤ :=
  1 + ∑ j ∈ Finset.range k, ((auxOffspring v₀ ξ j : ℤ) - 1)

@[grind =]
theorem auxPotActive_apply (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    auxPotActive v₀ ξ k = 1 + ∑ j ∈ Finset.range k, ((auxOffspring v₀ ξ j : ℤ) - 1) := rfl

@[simp, grind =]
theorem auxPotActive_zero (v₀ : V) (ξ : ℕ → Bool × (V → V)) :
    auxPotActive v₀ ξ 0 = 1 := rfl

theorem auxPotActive_succ (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    auxPotActive v₀ ξ (k + 1) = auxPotActive v₀ ξ k + ((auxOffspring v₀ ξ k : ℤ) - 1) := by
  simp only [auxPotActive, Finset.sum_range_succ]; ring

/-- Extinction round $R = \inf \{k \ge 1 : A'_k = 0\} \in \mathbb{N} \cup \{\infty\}$ of the
original particles in the auxiliary process. -/
noncomputable def auxExtinctionTime (v₀ : V) (ξ : ℕ → Bool × (V → V)) : ℕ∞ :=
  sInf ((fun k : ℕ ↦ (k : ℕ∞)) '' {k : ℕ | 1 ≤ k ∧ auxPotActive v₀ ξ k = 0})

theorem auxExtinctionTime_def (v₀ : V) (ξ : ℕ → Bool × (V → V)) :
    auxExtinctionTime v₀ ξ =
      sInf ((fun k : ℕ ↦ (k : ℕ∞)) '' {k : ℕ | 1 ≤ k ∧ auxPotActive v₀ ξ k = 0}) := rfl

theorem auxExtinctionTime_eq_top_iff (v₀ : V) (ξ : ℕ → Bool × (V → V)) :
    auxExtinctionTime v₀ ξ = ⊤ ↔ ∀ k : ℕ, 1 ≤ k → auxPotActive v₀ ξ k ≠ 0 := by
  simp only [auxExtinctionTime, sInf_eq_top, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · intro h k hk h0; exact ENat.natCast_ne_top k (h (k : ℕ∞) ⟨k, ⟨hk, h0⟩, rfl⟩)
  · rintro h _ ⟨k, ⟨hk, h0⟩, rfl⟩; exact absurd h0 (h k hk)

theorem auxExtinctionTime_ne_zero (v₀ : V) (ξ : ℕ → Bool × (V → V)) :
    auxExtinctionTime v₀ ξ ≠ 0 := by
  intro h0
  have h1 : (1 : ℕ∞) ≤ auxExtinctionTime v₀ ξ :=
    le_sInf fun x ⟨k, ⟨hk, _⟩, hkx⟩ ↦ hkx ▸ Nat.cast_le.mpr hk
  rw [h0] at h1; exact absurd h1 (by decide)

theorem auxExtinctionTime_le_coe_iff (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    auxExtinctionTime v₀ ξ ≤ (k : ℕ∞) ↔ ∃ j ≤ k, 1 ≤ j ∧ auxPotActive v₀ ξ j = 0 := by
  constructor
  · intro hk; by_contra hnone; push Not at hnone
    have hle : ((k + 1 : ℕ) : ℕ∞) ≤ auxExtinctionTime v₀ ξ :=
      le_sInf fun x ⟨j, ⟨hj1, hj0⟩, hjx⟩ ↦ by
        rw [← hjx]; dsimp; rw [Nat.cast_le]
        by_contra hlt
        exact hnone j (Nat.le_of_lt_succ (not_le.mp hlt)) hj1 hj0
    have hlt : (k : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := Nat.cast_lt.mpr (Nat.lt_succ_self k)
    exact absurd (hlt.trans_le (hle.trans hk)) (lt_irrefl _)
  · rintro ⟨j, hj, hj1, hj0⟩
    have hj_le : auxExtinctionTime v₀ ξ ≤ (j : ℕ∞) :=
      sInf_le ⟨j, ⟨hj1, hj0⟩, rfl⟩
    exact hj_le.trans (Nat.cast_le.mpr hj)

theorem coe_lt_auxExtinctionTime_iff (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    (k : ℕ∞) < auxExtinctionTime v₀ ξ ↔ ∀ j ≤ k, 1 ≤ j → auxPotActive v₀ ξ j ≠ 0 := by
  rw [← not_le, auxExtinctionTime_le_coe_iff]; push Not; rfl

theorem auxPotActive_pos_of_le_auxExtinctionTime {v₀ : V} {ξ : ℕ → Bool × (V → V)} {k : ℕ}
    (hk : (k : ℕ∞) < auxExtinctionTime v₀ ξ) : 0 < auxPotActive v₀ ξ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hpos := ih (lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_succ k)) hk)
      have hne := (coe_lt_auxExtinctionTime_iff v₀ ξ (k + 1)).mp hk (k + 1) le_rfl (Nat.succ_pos k)
      have hstep := auxPotActive_succ v₀ ξ k
      have hge : 0 ≤ (auxOffspring v₀ ξ k : ℤ) := Int.natCast_nonneg _
      omega

theorem auxPotActive_eq_zero_of_auxExtinctionTime_eq {v₀ : V} {ξ : ℕ → Bool × (V → V)} {r : ℕ}
    (hr : auxExtinctionTime v₀ ξ = (r : ℕ∞)) : auxPotActive v₀ ξ r = 0 := by
  obtain ⟨j, hj, hj1, hj0⟩ := (auxExtinctionTime_le_coe_iff v₀ ξ r).mp hr.le
  have hjlt : ¬ j < r := fun hltj ↦ by
    have h1 : auxExtinctionTime v₀ ξ ≤ (j : ℕ∞) := sInf_le ⟨j, ⟨hj1, hj0⟩, rfl⟩
    rw [hr] at h1; exact absurd ((Nat.cast_lt.mpr hltj).trans_le h1) (lt_irrefl _)
  have hjeq : j = r := by omega
  rwa [← hjeq]

theorem auxPotActive_nonneg_of_le_auxExtinctionTime {v₀ : V} {ξ : ℕ → Bool × (V → V)} {k : ℕ}
    (hk : (k : ℕ∞) ≤ auxExtinctionTime v₀ ξ) : 0 ≤ auxPotActive v₀ ξ k := by
  rcases eq_or_lt_of_le hk with heq | hlt
  · rw [auxPotActive_eq_zero_of_auxExtinctionTime_eq heq.symm]
  · exact le_of_lt (auxPotActive_pos_of_le_auxExtinctionTime hlt)

theorem auxActiveQueue_length_eq_auxPotActive {v₀ : V} {ξ : ℕ → Bool × (V → V)} {k : ℕ}
    (hk : (k : ℕ∞) ≤ auxExtinctionTime v₀ ξ) :
    ((auxActiveQueue v₀ ξ k).length : ℤ) = auxPotActive v₀ ξ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hk_lt : (k : ℕ∞) < auxExtinctionTime v₀ ξ :=
        lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self k)) hk
      have hpos := auxPotActive_pos_of_le_auxExtinctionTime hk_lt
      have ih' := ih hk_lt.le
      cases hq : (frogAuxState v₀ ξ k).2 with
      | nil =>
          have hlen0 : (auxActiveQueue v₀ ξ k).length = 0 := by simp [auxActiveQueue, hq]
          omega
      | cons u rest =>
          have hlen_rest : (rest.length : ℤ) + 1 = auxPotActive v₀ ξ k := by
            simpa [auxActiveQueue, hq] using ih'
          rw [auxPotActive_succ]
          have hstep_len : ((auxActiveQueue v₀ ξ (k + 1)).length : ℤ) =
              (rest.length : ℤ) + (auxOffspring v₀ ξ k : ℤ) := by
            simp only [auxActiveQueue, frogAuxState_succ, auxOffspring, frogAuxStep, hq,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            by_cases hsurv : (ξ k).1 = false
            · simp [hsurv]
            · by_cases hy : (ξ k).2 u ∈ (frogAuxState v₀ ξ k).1 <;> simp [hsurv, hy]
          omega

/-- Effective number of active particles $A_k = A'_k \mathbf{1}_{k < R}$ at the end of round `k`.
-/
noncomputable def auxActive (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) : ℕ :=
  if (k : ℕ∞) < auxExtinctionTime v₀ ξ then (auxPotActive v₀ ξ k).toNat else 0

theorem auxActive_def (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    auxActive v₀ ξ k =
      if (k : ℕ∞) < auxExtinctionTime v₀ ξ then (auxPotActive v₀ ξ k).toNat else 0 := rfl

theorem coe_auxActive_of_lt {v₀ : V} {ξ : ℕ → Bool × (V → V)} {k : ℕ}
    (hk : (k : ℕ∞) < auxExtinctionTime v₀ ξ) : (auxActive v₀ ξ k : ℤ) = auxPotActive v₀ ξ k := by
  simp only [auxActive_def, ite_eq_left hk]
  exact Int.toNat_of_nonneg (le_of_lt (auxPotActive_pos_of_le_auxExtinctionTime hk))

theorem coe_auxActive_of_le {v₀ : V} {ξ : ℕ → Bool × (V → V)} {k : ℕ}
    (hk : (k : ℕ∞) ≤ auxExtinctionTime v₀ ξ) : (auxActive v₀ ξ k : ℤ) = auxPotActive v₀ ξ k := by
  rcases eq_or_lt_of_le hk with heq | hlt
  · simp only [auxActive_def, heq, lt_self_iff_false, ↓reduceIte, Int.ofNat_zero]
    exact (auxPotActive_eq_zero_of_auxExtinctionTime_eq heq.symm).symm
  · exact coe_auxActive_of_lt hlt

theorem auxActive_eq_zero_of_le {v₀ : V} {ξ : ℕ → Bool × (V → V)} {k : ℕ}
    (hk : auxExtinctionTime v₀ ξ ≤ (k : ℕ∞)) : auxActive v₀ ξ k = 0 := by
  simp [auxActive_def, not_lt.mpr hk]

theorem auxActive_pos_of_lt {v₀ : V} {ξ : ℕ → Bool × (V → V)} {k : ℕ}
    (hk : (k : ℕ∞) < auxExtinctionTime v₀ ξ) : 0 < auxActive v₀ ξ k := by
  have := coe_auxActive_of_lt hk; have := auxPotActive_pos_of_le_auxExtinctionTime hk; omega

/-- Potentially visited vertex count $V'_k = 1 + \sum_{j=0}^{k-1} \mathbf{1}_{X_{j+1} = 2}$
at the end of round `k`. -/
def auxPotVisited (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) : ℕ :=
  1 + ∑ j ∈ Finset.range k, if auxOffspring v₀ ξ j = 2 then 1 else 0

@[simp, grind =]
theorem auxPotVisited_apply (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    auxPotVisited v₀ ξ k = 1 + ∑ j ∈ Finset.range k, if auxOffspring v₀ ξ j = 2 then 1 else 0 :=
  rfl

@[simp, grind =]
theorem auxPotVisited_zero (v₀ : V) (ξ : ℕ → Bool × (V → V)) : auxPotVisited v₀ ξ 0 = 1 := rfl

theorem auxPotVisited_succ (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    auxPotVisited v₀ ξ (k + 1) =
      auxPotVisited v₀ ξ k + if auxOffspring v₀ ξ k = 2 then 1 else 0 := by
  simp only [auxPotVisited, Finset.sum_range_succ, add_assoc]

theorem auxPotVisited_mono (v₀ : V) (ξ : ℕ → Bool × (V → V)) : Monotone (auxPotVisited v₀ ξ) :=
  monotone_nat_of_le_succ fun k ↦ by rw [auxPotVisited_succ]; exact Nat.le_add_right _ _

theorem auxPotVisited_pos (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    1 ≤ auxPotVisited v₀ ξ k := by
  rw [auxPotVisited_apply]; exact Nat.le_add_right _ _

theorem auxPotVisited_eq_card_auxVisitedSet (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    auxPotVisited v₀ ξ k = (auxVisitedSet v₀ ξ k).card := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [auxPotVisited_succ, ih]
      simp only [auxVisitedSet, frogAuxState_succ, auxOffspring, frogAuxStep]
      cases hq : (frogAuxState v₀ ξ k).2 with
      | nil =>
          dsimp
          by_cases hsurv : (ξ k).1 = false
          · simp [hsurv]
          · by_cases hy : (ξ k).2 v₀ ∈ (frogAuxState v₀ ξ k).1
            · simp [hsurv, hy]
            · simp [hsurv, hy, Finset.card_insert_of_notMem hy]
      | cons u rest =>
          dsimp
          by_cases hsurv : (ξ k).1 = false
          · simp [hsurv]
          · by_cases hy : (ξ k).2 u ∈ (frogAuxState v₀ ξ k).1
            · simp [hsurv, hy]
            · simp [hsurv, hy, Finset.card_insert_of_notMem hy]

theorem auxPotVisited_le_card [Fintype V] (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    auxPotVisited v₀ ξ k ≤ Fintype.card V := by
  rw [auxPotVisited_eq_card_auxVisitedSet]; exact Finset.card_le_univ _

theorem auxPotVisited_le_succ (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    auxPotVisited v₀ ξ k ≤ k + 1 := by
  induction k with | zero => simp | succ k ih => rw [auxPotVisited_succ]; split_ifs <;> omega

theorem auxPotActive_le_auxPotVisited (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    auxPotActive v₀ ξ k ≤ (auxPotVisited v₀ ξ k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [auxPotActive_succ, auxPotVisited_succ]
      have hle := auxOffspring_le_two v₀ ξ k
      split_ifs <;> push_cast <;> omega

theorem auxPotVisited_le_of_auxExtinctionTime_eq {v₀ : V} {ξ : ℕ → Bool × (V → V)} {r : ℕ}
    (hr : auxExtinctionTime v₀ ξ = (r : ℕ∞)) : auxPotVisited v₀ ξ r ≤ r := by
  have hr_pos : 1 ≤ r := by
    by_contra h0; have hr0 : r = 0 := by omega
    rw [hr0] at hr; exact auxExtinctionTime_ne_zero v₀ ξ hr
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hpos := auxPotActive_pos_of_le_auxExtinctionTime
    (by rw [hr]; exact Nat.cast_lt.mpr (Nat.lt_succ_self r'))
  have hzero := auxPotActive_eq_zero_of_auxExtinctionTime_eq hr
  rw [auxPotActive_succ] at hzero
  have hnot2 : auxOffspring v₀ ξ r' ≠ 2 := by omega
  rw [auxPotVisited_succ, ite_eq_right hnot2, add_zero]
  exact auxPotVisited_le_succ v₀ ξ r'

/-- Number of vertices visited by the auxiliary process (stopping at extinction time `R`) by
the end of round `k`: $V_k = V'_k \mathbf{1}_{k < R} + V'_R \mathbf{1}_{k \ge R}$. -/
noncomputable def auxVisited (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) : ℕ :=
  if (k : ℕ∞) < auxExtinctionTime v₀ ξ then auxPotVisited v₀ ξ k
  else auxPotVisited v₀ ξ (auxExtinctionTime v₀ ξ).toNat

theorem auxVisited_def (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    auxVisited v₀ ξ k =
      if (k : ℕ∞) < auxExtinctionTime v₀ ξ then auxPotVisited v₀ ξ k
      else auxPotVisited v₀ ξ (auxExtinctionTime v₀ ξ).toNat := rfl

theorem auxVisited_eq_auxPotVisited_of_le {v₀ : V} {ξ : ℕ → Bool × (V → V)} {k : ℕ}
    (hk : (k : ℕ∞) ≤ auxExtinctionTime v₀ ξ) : auxVisited v₀ ξ k = auxPotVisited v₀ ξ k := by
  rcases eq_or_lt_of_le hk with heq | hlt
  · simp [auxVisited_def, ← heq]
  · simp [auxVisited_def, hlt]

theorem auxVisited_eq_of_ge {v₀ : V} {ξ : ℕ → Bool × (V → V)} {r k : ℕ}
    (hr : auxExtinctionTime v₀ ξ = (r : ℕ∞)) (hrk : r ≤ k) :
    auxVisited v₀ ξ k = auxPotVisited v₀ ξ r := by
  simp [auxVisited_def, hr, not_lt.mpr (Nat.cast_le.mpr hrk)]

theorem auxVisited_le_auxPotVisited (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    auxVisited v₀ ξ k ≤ auxPotVisited v₀ ξ k := by
  rw [auxVisited_def]; split_ifs with h
  · exact le_rfl
  · cases hR : auxExtinctionTime v₀ ξ with
    | top => rw [hR] at h; exact absurd (ENat.natCast_lt_top k) h
    | coe r =>
        rw [hR, not_lt, Nat.cast_le] at h; rw [ENat.toNat_natCast]
        exact auxPotVisited_mono v₀ ξ h

theorem auxVisited_mono (v₀ : V) (ξ : ℕ → Bool × (V → V)) : Monotone (auxVisited v₀ ξ) := by
  intro k₁ k₂ hk
  cases hR : auxExtinctionTime v₀ ξ with
  | top =>
      rw [auxVisited_eq_auxPotVisited_of_le (by rw [hR]; exact le_top),
        auxVisited_eq_auxPotVisited_of_le (by rw [hR]; exact le_top)]
      exact auxPotVisited_mono v₀ ξ hk
  | coe r =>
      by_cases h1 : k₁ ≤ r <;> by_cases h2 : k₂ ≤ r
      · rw [auxVisited_eq_auxPotVisited_of_le (by rw [hR, Nat.cast_le]; exact h1),
          auxVisited_eq_auxPotVisited_of_le (by rw [hR, Nat.cast_le]; exact h2)]
        exact auxPotVisited_mono v₀ ξ hk
      · rw [auxVisited_eq_auxPotVisited_of_le (by rw [hR, Nat.cast_le]; exact h1),
          auxVisited_eq_of_ge hR (by omega)]
        exact auxPotVisited_mono v₀ ξ h1
      · omega
      · rw [auxVisited_eq_of_ge hR (by omega), auxVisited_eq_of_ge hR (by omega)]

/-- Total number of vertices visited $V_\infty = \lim_{k \to \infty} V_k$ in the auxiliary
process. -/
noncomputable def auxVisitedInfty (v₀ : V) (ξ : ℕ → Bool × (V → V)) : ℕ :=
  sSup (Set.range fun k : ℕ ↦ auxVisited v₀ ξ k)

theorem auxVisitedInfty_def (v₀ : V) (ξ : ℕ → Bool × (V → V)) :
    auxVisitedInfty v₀ ξ = sSup (Set.range fun k : ℕ ↦ auxVisited v₀ ξ k) := rfl

theorem auxVisited_le_card [Fintype V] (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    auxVisited v₀ ξ k ≤ Fintype.card V :=
  (auxVisited_le_auxPotVisited v₀ ξ k).trans (auxPotVisited_le_card v₀ ξ k)

theorem auxVisitedInfty_le_card [Fintype V] (v₀ : V) (ξ : ℕ → Bool × (V → V)) :
    auxVisitedInfty v₀ ξ ≤ Fintype.card V :=
  csSup_le (Set.range_nonempty _) fun _ ⟨k, hk⟩ ↦ hk ▸ auxVisited_le_card v₀ ξ k

theorem auxVisited_le_auxVisitedInfty [Finite V] (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    auxVisited v₀ ξ k ≤ auxVisitedInfty v₀ ξ := by
  have : Fintype V := Fintype.ofFinite V
  exact le_csSup ⟨Fintype.card V, fun _ ⟨j, hj⟩ ↦ hj ▸ auxVisited_le_card v₀ ξ j⟩ ⟨k, rfl⟩

theorem auxPotVisited_le_auxVisitedInfty_of_le [Finite V] {v₀ : V} {ξ : ℕ → Bool × (V → V)}
    {k : ℕ} (hk : (k : ℕ∞) ≤ auxExtinctionTime v₀ ξ) :
    auxPotVisited v₀ ξ k ≤ auxVisitedInfty v₀ ξ := by
  rw [← auxVisited_eq_auxPotVisited_of_le hk]; exact auxVisited_le_auxVisitedInfty v₀ ξ k

theorem auxVisitedInfty_eq_auxPotVisited_of_eq [Finite V] {v₀ : V} {ξ : ℕ → Bool × (V → V)}
    {r : ℕ} (hr : auxExtinctionTime v₀ ξ = (r : ℕ∞)) :
    auxVisitedInfty v₀ ξ = auxPotVisited v₀ ξ r := by
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
  · rintro _ ⟨k, rfl⟩; dsimp only
    rcases le_total k r with hkr | hrk
    · rw [auxVisited_eq_auxPotVisited_of_le (by rw [hr, Nat.cast_le]; exact hkr)]
      exact auxPotVisited_mono v₀ ξ hkr
    · rw [auxVisited_eq_of_ge hr hrk]
  · rw [← auxVisited_eq_of_ge hr le_rfl]; exact auxVisited_le_auxVisitedInfty v₀ ξ r

theorem auxVisitedInfty_le_of_auxExtinctionTime_le [Finite V] {v₀ : V} {ξ : ℕ → Bool × (V → V)}
    {k : ℕ} (hk : auxExtinctionTime v₀ ξ ≤ (k : ℕ∞)) : auxVisitedInfty v₀ ξ ≤ k := by
  cases hR : auxExtinctionTime v₀ ξ with
  | top => rw [hR] at hk; exact absurd hk (by simp)
  | coe r =>
      rw [hR, Nat.cast_le] at hk; rw [auxVisitedInfty_eq_auxPotVisited_of_eq hR]
      exact (auxPotVisited_le_of_auxExtinctionTime_eq hR).trans hk

section AuxiliaryLocalityAndMeasurability

theorem frogAuxState_congr_of_lt {v₀ : V} {ξ₁ ξ₂ : ℕ → Bool × (V → V)} {k : ℕ}
    (h : ∀ j < k, ξ₁ j = ξ₂ j) : frogAuxState v₀ ξ₁ k = frogAuxState v₀ ξ₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [frogAuxState_succ, frogAuxState_succ,
        ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

theorem auxOffspring_congr_of_le {v₀ : V} {ξ₁ ξ₂ : ℕ → Bool × (V → V)} {k : ℕ}
    (h : ∀ j ≤ k, ξ₁ j = ξ₂ j) : auxOffspring v₀ ξ₁ k = auxOffspring v₀ ξ₂ k := by
  simp only [auxOffspring]
  rw [frogAuxState_congr_of_lt (fun j hj ↦ h j hj.le), h k le_rfl]

omit [DecidableEq V] in
private lemma measurable_aux_prefix_factor [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {α : Type*} [MeasurableSpace α]
    (k : ℕ) (f : (ℕ → Bool × (V → V)) → α)
    (hloc : ∀ ξ₁ ξ₂, (∀ j < k, ξ₁ j = ξ₂ j) → f ξ₁ = f ξ₂) : Measurable f := by
  let restrict : (ℕ → Bool × (V → V)) → (Fin k → Bool × (V → V)) := fun ξ j ↦ ξ j
  have hm : Measurable restrict := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1
  let extend : (Fin k → Bool × (V → V)) → (ℕ → Bool × (V → V)) :=
    fun g j ↦ if h : j < k then g ⟨j, h⟩ else (false, fun w ↦ w)
  have hcomp : f = (fun g ↦ f (extend g)) ∘ restrict := by
    funext ξ; exact hloc ξ (extend (restrict ξ)) fun j hj ↦ by simp [extend, restrict, hj]
  rw [hcomp]; exact (measurable_of_finite _).comp hm

variable [Finite V] [MeasurableSpace V] [MeasurableSingletonClass V]

theorem measurable_auxVisitedSet (v₀ : V) (k : ℕ) : Measurable (auxVisitedSet v₀ · k) :=
  measurable_finset_iff.mpr fun x ↦ measurable_aux_prefix_factor k
    (fun ξ ↦ x ∈ auxVisitedSet v₀ ξ k) fun _ _ h ↦ by
      simp [auxVisitedSet, frogAuxState_congr_of_lt h]

theorem measurable_auxActingVertex (v₀ : V) (k : ℕ) : Measurable (auxActingVertex v₀ · k) :=
  measurable_aux_prefix_factor k (auxActingVertex v₀ · k) fun _ _ h ↦ by
    simp [auxActingVertex, auxActiveQueue, frogAuxState_congr_of_lt h]

theorem measurable_auxOffspring (v₀ : V) (k : ℕ) : Measurable (auxOffspring v₀ · k) :=
  measurable_aux_prefix_factor (k + 1) (auxOffspring v₀ · k) fun _ _ h ↦
    auxOffspring_congr_of_le fun j hj ↦ h j (Nat.lt_succ_of_le hj)

theorem measurable_auxPotActive (v₀ : V) (k : ℕ) : Measurable (auxPotActive v₀ · k) :=
  measurable_aux_prefix_factor k (auxPotActive v₀ · k) fun _ _ h ↦ by
    simp only [auxPotActive]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [auxOffspring_congr_of_le fun i hi ↦ h i (lt_of_le_of_lt hi (Finset.mem_range.mp hj))]

theorem measurable_auxPotVisited (v₀ : V) (k : ℕ) : Measurable (auxPotVisited v₀ · k) :=
  measurable_aux_prefix_factor k (auxPotVisited v₀ · k) fun _ _ h ↦ by
    simp only [auxPotVisited]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [auxOffspring_congr_of_le fun i hi ↦ h i (lt_of_le_of_lt hi (Finset.mem_range.mp hj))]

theorem measurable_auxExtinctionTime (v₀ : V) : Measurable (auxExtinctionTime v₀) := by
  refine measurable_to_countable' fun a ↦ ?_
  rcases eq_or_ne a ⊤ with rfl | ha_top
  · have hset : auxExtinctionTime v₀ ⁻¹' {⊤} =
        ⋂ k : ℕ, ⋂ (_ : 1 ≤ k), {ξ | auxPotActive v₀ ξ k ≠ 0} := by
      ext ξ; simp [auxExtinctionTime_eq_top_iff]
    rw [hset]
    exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      (measurable_auxPotActive v₀ k) (measurableSet_singleton 0).compl
  · obtain ⟨r, rfl⟩ := ENat.ne_top_iff_exists.mp ha_top
    rcases eq_or_ne r 0 with rfl | hr0
    · have hset : auxExtinctionTime v₀ ⁻¹' {((0 : ℕ) : ℕ∞)} = ∅ := by
        ext ξ; simp [auxExtinctionTime_ne_zero]
      rw [hset]; exact MeasurableSet.empty
    · have hset : auxExtinctionTime v₀ ⁻¹' {(r : ℕ∞)} =
          (⋂ j ∈ Finset.Ico 1 r, {ξ | auxPotActive v₀ ξ j ≠ 0}) ∩
            {ξ | auxPotActive v₀ ξ r = 0} := by
        ext ξ
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
          Finset.mem_Ico, Set.mem_ofPred_eq]
        refine ⟨fun hR ↦ ⟨fun j ⟨hj1, hjr⟩ h0 ↦ ?_,
          auxPotActive_eq_zero_of_auxExtinctionTime_eq hR⟩,
          fun ⟨hprev, hr0_eq⟩ ↦ le_antisymm
            ((auxExtinctionTime_le_coe_iff v₀ ξ r).mpr ⟨r, le_rfl, by omega, hr0_eq⟩)
            (le_sInf fun _ ⟨j, ⟨hj1, hj0⟩, hjx⟩ ↦ hjx ▸ Nat.cast_le.mpr (by
              by_contra hlt; exact hprev j ⟨hj1, by omega⟩ hj0))⟩
        have hle := (auxExtinctionTime_le_coe_iff v₀ ξ j).mpr ⟨j, le_rfl, hj1, h0⟩
        rw [hR, Nat.cast_le] at hle; omega
      rw [hset]
      exact (MeasurableSet.biInter (Finset.countable_toSet (Finset.Ico 1 r)) fun j _ ↦
          (measurable_auxPotActive v₀ j) (measurableSet_singleton 0).compl).inter
        ((measurable_auxPotActive v₀ r) (measurableSet_singleton 0))

private lemma measurableSet_lt_auxExtinctionTime (v₀ : V) (k : ℕ) :
    MeasurableSet {ξ : ℕ → Bool × (V → V) | (k : ℕ∞) < auxExtinctionTime v₀ ξ} := by
  have hset : {ξ : ℕ → Bool × (V → V) | (k : ℕ∞) < auxExtinctionTime v₀ ξ} =
      ⋂ j ∈ Finset.Icc 1 k, {ξ | auxPotActive v₀ ξ j ≠ 0} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_Icc, coe_lt_auxExtinctionTime_iff]
    exact ⟨fun h j hj ↦ h j hj.2 hj.1, fun h j hj hj1 ↦ h j ⟨hj1, hj⟩⟩
  rw [hset]
  exact MeasurableSet.biInter (Finset.countable_toSet (Finset.Icc 1 k)) fun j _ ↦
    (measurable_auxPotActive v₀ j) (measurableSet_singleton 0).compl

theorem measurable_auxActive (v₀ : V) (k : ℕ) : Measurable (auxActive v₀ · k) := by
  have hlt := measurableSet_lt_auxExtinctionTime v₀ k
  have htoNat : Measurable fun ξ : ℕ → Bool × (V → V) ↦ (auxPotActive v₀ ξ k).toNat :=
    (measurable_of_countable (Int.toNat)).comp (measurable_auxPotActive v₀ k)
  exact Measurable.ite hlt htoNat measurable_const

theorem measurable_auxVisited (v₀ : V) (k : ℕ) : Measurable (auxVisited v₀ · k) := by
  refine measurable_nat_of_ge fun n ↦ ?_
  have hset : {ξ : ℕ → Bool × (V → V) | n ≤ auxVisited v₀ ξ k} =
      ({ξ | (k : ℕ∞) < auxExtinctionTime v₀ ξ} ∩ {ξ | n ≤ auxPotVisited v₀ ξ k}) ∪
        ⋃ r ∈ Finset.range (k + 1),
          ({ξ | auxExtinctionTime v₀ ξ = (r : ℕ∞)} ∩ {ξ | n ≤ auxPotVisited v₀ ξ r}) := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion,
      Finset.mem_range]
    constructor
    · intro hn
      by_cases hlt : (k : ℕ∞) < auxExtinctionTime v₀ ξ
      · left; exact ⟨hlt, by simpa [auxVisited_def, hlt] using hn⟩
      · right; rw [not_lt] at hlt
        cases hR : auxExtinctionTime v₀ ξ with
        | top => rw [hR] at hlt; exact absurd hlt (by simp)
        | coe r =>
            rw [hR, Nat.cast_le] at hlt
            refine ⟨r, by omega, rfl, ?_⟩
            simpa [auxVisited_eq_of_ge hR hlt] using hn
    · rintro (⟨hlt, hn⟩ | ⟨r, hr, hR, hn⟩)
      · simpa [auxVisited_def, hlt] using hn
      · rwa [auxVisited_eq_of_ge hR (by omega)]
  rw [hset]
  have hlt := measurableSet_lt_auxExtinctionTime v₀ k
  have heq : ∀ r : ℕ, MeasurableSet {ξ : ℕ → Bool × (V → V) | auxExtinctionTime v₀ ξ = (r : ℕ∞)} :=
    fun r ↦ (measurable_auxExtinctionTime v₀) (measurableSet_singleton (r : ℕ∞))
  refine (hlt.inter ((measurable_auxPotVisited v₀ k) measurableSet_Ici)).union
    (Finset.measurableSet_biUnion (Finset.range (k + 1)) fun r _ ↦
      (heq r).inter ((measurable_auxPotVisited v₀ r) measurableSet_Ici))

theorem measurable_auxVisitedInfty (v₀ : V) : Measurable (auxVisitedInfty v₀) := by
  have : Fintype V := Fintype.ofFinite V
  exact measurable_nat_sSup_range (Fintype.card V)
    (fun k ξ ↦ auxVisited_le_card v₀ ξ k) (fun k ↦ measurable_auxVisited v₀ k)

end AuxiliaryLocalityAndMeasurability

omit [DecidableEq V] in
private lemma ae_exists_death_block [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (v₀ : V) {p : unitInterval} (hp : (p : ℝ) < 1) :
    ∀ᵐ ξ ∂frogAuxMeasure G p,
      ∃ b : ℕ, ∀ r ∈ Finset.range (Fintype.card V), (ξ (b * Fintype.card V + r)).1 = false := by
  have : Nonempty V := ⟨v₀⟩
  let deathStep : Set (Bool × (V → V)) := {x : Bool × (V → V) | x.1 = false}
  have hdeath_meas : MeasurableSet deathStep :=
    measurable_fst (measurableSet_singleton false)
  have hdeath_pos : 0 < frogLocalStepMeasure G p deathStep := by
    have hset : deathStep = {x : Bool × (V → V) | x.1 = false ∧ x.2 v₀ ∈ Set.univ} := by
      ext x; simp [deathStep]
    rw [hset, frogLocalStepMeasure_prod_event, measure_univ, mul_one,
      bernoulliMeasure_apply_of_notMem_of_mem p (MeasurableSet.singleton false) (by simp) rfl,
      ENNReal.coe_pos]
    have hσ_pos : 0 < (unitInterval.symm p : ℝ) := by simp only [unitInterval.coe_symm_eq]; linarith
    exact NNReal.coe_pos.mp (by simpa [unitInterval.coe_toNNReal] using hσ_pos)
  rw [frogAuxMeasure_def]
  exact ae_exists_block_infinitePi (frogLocalStepMeasure G p) Fintype.card_pos
    hdeath_meas hdeath_pos

theorem ae_auxExtinctionTime_lt_top_of_lt_one [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (v₀ : V) {p : unitInterval}
    (hp : (p : ℝ) < 1) :
    ∀ᵐ ξ ∂frogAuxMeasure G p, auxExtinctionTime v₀ ξ < ⊤ := by
  let N : ℕ := Fintype.card V
  filter_upwards [ae_exists_death_block G v₀ hp] with ξ ⟨b, hb⟩
  rw [lt_top_iff_ne_top]; intro htop
  have hpos_all : ∀ k : ℕ, 0 < auxPotActive v₀ ξ k := fun k ↦
    auxPotActive_pos_of_le_auxExtinctionTime (by rw [htop]; exact ENat.natCast_lt_top k)
  have hle_N : auxPotActive v₀ ξ (b * N) ≤ (N : ℤ) :=
    (auxPotActive_le_auxPotVisited v₀ ξ (b * N)).trans
      (Int.ofNat_le.mpr (auxPotVisited_le_card v₀ ξ (b * N)))
  have hstep : ∀ r ≤ N, auxPotActive v₀ ξ (b * N + r) = auxPotActive v₀ ξ (b * N) - (r : ℤ) := by
    intro r hr; induction r with
    | zero => simp
    | succ r ih =>
        rw [← add_assoc, auxPotActive_succ]
        have hoff : auxOffspring v₀ ξ (b * N + r) = 0 :=
          (auxOffspring_eq_zero_iff v₀ ξ (b * N + r)).mpr (hb r (Finset.mem_range.mpr (by omega)))
        rw [hoff, ih (by omega)]; push_cast; ring
  let r₀ : ℕ := (auxPotActive v₀ ξ (b * N)).toNat
  have hr₀_pos := hpos_all (b * N)
  have hzero := hstep r₀ (by omega)
  rw [Int.toNat_of_nonneg hr₀_pos.le, sub_self] at hzero
  have := hpos_all (b * N + r₀); omega

theorem ae_auxVisitedInfty_eq_auxPotVisited_extinction [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (v₀ : V) {p : unitInterval}
    (hp : (p : ℝ) < 1) :
    ∀ᵐ ξ ∂frogAuxMeasure G p,
      auxVisitedInfty v₀ ξ = auxPotVisited v₀ ξ (auxExtinctionTime v₀ ξ).toNat := by
  filter_upwards [ae_auxExtinctionTime_lt_top_of_lt_one G v₀ hp] with ξ hR
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hR.ne
  rw [← hr, ENat.toNat_natCast]
  exact auxVisitedInfty_eq_auxPotVisited_of_eq hr.symm

end AuxiliaryProcess

end Papers.arxiv_2210_04968
