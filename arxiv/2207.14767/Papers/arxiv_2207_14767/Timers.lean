module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaap Eising, Shenyu Liu, Sonia Martinez,
   Jorge Cortes, "Using data informativity for online stabilization of unknown switched linear
   systems", arXiv:2207.14767, https://arxiv.org/abs/2207.14767. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Timers and Switching-Frequency Conditions

Formalization of the discrete-time mode-detection/stabilization phase schedules, switching-frequency
assumptions (average dwell time and average activation time), and discrete timer constructions from
Section 4 of Eising, Liu, Martínez, and Cortés (`arXiv:2207.14767v2`).

## Main declarations

- **Interval counts and durations**: `Papers.arxiv_2207_14767.switchCount`,
  `Papers.arxiv_2207_14767.activeDuration`,
  `Papers.arxiv_2207_14767.activeDuration_eq_switchCount`,
  `Papers.arxiv_2207_14767.activeDuration_eq_filter_card`,
  `Papers.arxiv_2207_14767.switchCount_add`,
  `Papers.arxiv_2207_14767.activeDuration_add`,
  `Papers.arxiv_2207_14767.switchCount_succ_right`,
  `Papers.arxiv_2207_14767.activeDuration_succ_right`,
  `Papers.arxiv_2207_14767.switchCount_le_card`,
  `Papers.arxiv_2207_14767.activeDuration_le_card`,
  `Papers.arxiv_2207_14767.switchCount_mul_le`,
  `Papers.arxiv_2207_14767.activeDuration_mod_lt_le`.
- **Phase schedule primitives**: `Papers.arxiv_2207_14767.mdPhaseSet`,
  `Papers.arxiv_2207_14767.mdStartSet`,
  `Papers.arxiv_2207_14767.stabStartSet`, `Papers.arxiv_2207_14767.IsAlternatingSchedule`,
  `Papers.arxiv_2207_14767.alternatingIsMD`,
  `Papers.arxiv_2207_14767.IsAlternatingSchedule.mdPhaseSet_eq_iUnion_iff_start_eq`.
- **Switching-frequency assumptions**: `Papers.arxiv_2207_14767.HasNoMDModeSwitch`,
  `Papers.arxiv_2207_14767.HasADT`, `Papers.arxiv_2207_14767.HasADTRaw`,
  `Papers.arxiv_2207_14767.HasAAT`.
- **Discrete timers and shifted triggers**: `Papers.arxiv_2207_14767.IsADTTimer`,
  `Papers.arxiv_2207_14767.IsAATTimer`, `Papers.arxiv_2207_14767.exists_adt_timer`,
  `Papers.arxiv_2207_14767.exists_aat_timer`, `Papers.arxiv_2207_14767.shiftedTriggerSet`,
  `Papers.arxiv_2207_14767.shiftedTriggerSet_hasADT`.
- **Counterexamples and joint non-vacuity**:
  `Papers.arxiv_2207_14767.aatTimer_range_N0_counterexample`,
  `Papers.arxiv_2207_14767.adtTimer_tau_lt_one_counterexample`,
  `Papers.arxiv_2207_14767.exists_alternating_adt_aat_witness`.

## Source correspondence

From `root.tex` (`arXiv:2207.14767v2`):
- Assumption 3 (`\label{ass:detection_after_exercution}`):
  - Item (i) (`\label{itm:asump 1}`): `Papers.arxiv_2207_14767.HasNoMDModeSwitch` and alternating
    phase schedules (`Papers.arxiv_2207_14767.IsAlternatingSchedule`,
    `Papers.arxiv_2207_14767.mdStartSet`,
    `Papers.arxiv_2207_14767.stabStartSet`, `Papers.arxiv_2207_14767.mdPhaseSet`).
  - Item (ii) (`\label{itm:asump adt}`, `\label{ADT_condition}`):
    `Papers.arxiv_2207_14767.switchCount`
    and `Papers.arxiv_2207_14767.HasADT` (with `1 ≤ τ`; raw version
    `Papers.arxiv_2207_14767.HasADTRaw`).
  - Item (iii) (`\label{itm:asump aat}`, `\label{AAT_condition}`):
    `Papers.arxiv_2207_14767.activeDuration`
    and `Papers.arxiv_2207_14767.HasAAT`.
- Discrete ADT and AAT timers supporting Section 4 (Theorem 4.1):
  `Papers.arxiv_2207_14767.IsADTTimer`, `Papers.arxiv_2207_14767.IsAATTimer`,
  `Papers.arxiv_2207_14767.exists_adt_timer`, `Papers.arxiv_2207_14767.exists_aat_timer`.

## Formalization notes

Two subtleties concerning the discrete ADT and AAT timers supporting Section 4 (Assumption 3 and
Theorem 4.1) in `arXiv:2207.14767v2` are resolved and documented with concrete counterexamples:
1. Under the AAT bound `M(t_a, t_b) ≤ T_0 + η (t_b - t_a)` (`\label{AAT_condition}`), the
   discrete AAT timer `IsAATTimer` takes values in `[0, T_0]` (`exists_aat_timer`), whereas
   `Papers.arxiv_2207_14767.aatTimer_range_N0_counterexample` shows that no `[0, N_0]`-valued AAT
   timer exists in general when `T_0 > N_0`.
2. Assumption 3 item (ii) (`\label{ADT_condition}`) omits a lower bound on `τ`, whereas
   boundedness of the discrete ADT timer `IsADTTimer` in `[0, N_0]` under the trigger-step update
   `τ_d (t + 1) = τ_d t + 1 / τ - 1` requires `1 ≤ τ`;
   `Papers.arxiv_2207_14767.adtTimer_tau_lt_one_counterexample` refutes existence of `IsADTTimer`
   for `τ = 1/2` under `HasADTRaw`, and `Papers.arxiv_2207_14767.HasADT` includes `1 ≤ τ`.
-/

@[expose] public section

namespace Papers.arxiv_2207_14767

/-! ### Switch counts and active durations on discrete intervals -/

/-- Number of elements of `T_m` in the half-open discrete interval `[t_a, t_b)`. -/
noncomputable def switchCount (T_m : Set ℕ) (t_a t_b : ℕ) : ℕ :=
  (@Finset.filter ℕ (· ∈ T_m) (Classical.decPred _) (Finset.Ico t_a t_b)).card

/-- Definitional expansion of `Papers.«arxiv-2207.14767».switchCount`. -/
theorem switchCount_def (T_m : Set ℕ) (t_a t_b : ℕ) :
    switchCount T_m t_a t_b =
      (@Finset.filter ℕ (· ∈ T_m) (Classical.decPred _) (Finset.Ico t_a t_b)).card := rfl

/-- Total number of time steps in `[t_a, t_b)` belonging to `M`, written as a sum of indicator
values `1` on `M` and `0` off `M`. -/
noncomputable def activeDuration (M : Set ℕ) (t_a t_b : ℕ) : ℕ :=
  ∑ t ∈ Finset.Ico t_a t_b, @ite ℕ (t ∈ M) (Classical.propDecidable _) 1 0

/-- Definitional expansion of `Papers.«arxiv-2207.14767».activeDuration`. -/
theorem activeDuration_def (M : Set ℕ) (t_a t_b : ℕ) :
    activeDuration M t_a t_b =
      ∑ t ∈ Finset.Ico t_a t_b, @ite ℕ (t ∈ M) (Classical.propDecidable _) 1 0 := rfl

/-- `Papers.«arxiv-2207.14767».activeDuration` agrees with `Papers.«arxiv-2207.14767».switchCount`.
-/
theorem activeDuration_eq_switchCount (M : Set ℕ) (t_a t_b : ℕ) :
    activeDuration M t_a t_b = switchCount M t_a t_b := by
  classical
  rw [activeDuration_def, switchCount_def, Finset.card_filter]

/-- `Papers.«arxiv-2207.14767».activeDuration` equals the cardinality of
  `(Finset.Ico t_a t_b).filter`
with respect to any `DecidablePred` instance for membership in `M`. -/
theorem activeDuration_eq_filter_card (M : Set ℕ) (t_a t_b : ℕ) [DecidablePred (· ∈ M)] :
    activeDuration M t_a t_b = ((Finset.Ico t_a t_b).filter (· ∈ M)).card := by
  rw [activeDuration_eq_switchCount, switchCount_def]
  congr 1
  ext t
  simp

/-- Whenever `t_b ≤ t_a`, `Papers.«arxiv-2207.14767».switchCount T_m t_a t_b = 0`. -/
@[simp, grind =]
lemma switchCount_of_le (T_m : Set ℕ) {t_a t_b : ℕ} (h : t_b ≤ t_a) :
    switchCount T_m t_a t_b = 0 := by
  rw [switchCount_def, Finset.Ico_eq_empty_of_le h, Finset.filter_empty, Finset.card_empty]

/-- On an empty interval `[t, t)`, `Papers.«arxiv-2207.14767».switchCount T_m t t = 0`. -/
lemma switchCount_self (T_m : Set ℕ) (t : ℕ) : switchCount T_m t t = 0 :=
  switchCount_of_le T_m le_rfl

/-- Whenever `t_b ≤ t_a`, `Papers.«arxiv-2207.14767».activeDuration M t_a t_b = 0`. -/
@[simp, grind =]
lemma activeDuration_of_le (M : Set ℕ) {t_a t_b : ℕ} (h : t_b ≤ t_a) :
    activeDuration M t_a t_b = 0 := by
  rw [activeDuration_eq_switchCount, switchCount_of_le M h]

/-- On an empty interval `[t, t)`, `Papers.«arxiv-2207.14767».activeDuration M t t = 0`. -/
lemma activeDuration_self (M : Set ℕ) (t : ℕ) : activeDuration M t t = 0 :=
  activeDuration_of_le M le_rfl

/-- For the empty set, `Papers.«arxiv-2207.14767».switchCount ∅ t_a t_b = 0`. -/
@[simp, grind =]
lemma switchCount_empty (t_a t_b : ℕ) : switchCount ∅ t_a t_b = 0 := by
  rw [switchCount_def]
  simp

/-- For the empty set, `Papers.«arxiv-2207.14767».activeDuration ∅ t_a t_b = 0`. -/
@[simp, grind =]
lemma activeDuration_empty (t_a t_b : ℕ) : activeDuration ∅ t_a t_b = 0 := by
  rw [activeDuration_eq_switchCount, switchCount_empty]

/-- For `Set.univ`, `Papers.«arxiv-2207.14767».switchCount Set.univ t_a t_b = t_b - t_a`. -/
@[simp, grind =]
lemma switchCount_univ (t_a t_b : ℕ) : switchCount Set.univ t_a t_b = t_b - t_a := by
  classical
  rw [switchCount_def]
  simp

/-- For `Set.univ`, `Papers.«arxiv-2207.14767».activeDuration Set.univ t_a t_b = t_b - t_a`. -/
@[simp, grind =]
lemma activeDuration_univ (t_a t_b : ℕ) : activeDuration Set.univ t_a t_b = t_b - t_a := by
  rw [activeDuration_eq_switchCount, switchCount_univ]

/-- `Papers.«arxiv-2207.14767».switchCount` is bounded by `(Finset.Ico t_a t_b).card`. -/
theorem switchCount_le_card (T_m : Set ℕ) (t_a t_b : ℕ) :
    switchCount T_m t_a t_b ≤ (Finset.Ico t_a t_b).card := by
  rw [switchCount_def]
  exact @Finset.card_filter_le ℕ (Finset.Ico t_a t_b) (· ∈ T_m) (Classical.decPred _)

/-- `Papers.«arxiv-2207.14767».switchCount` is bounded by the interval length `t_b - t_a`. -/
theorem switchCount_le_sub (T_m : Set ℕ) (t_a t_b : ℕ) :
    switchCount T_m t_a t_b ≤ t_b - t_a := by
  simpa using switchCount_le_card T_m t_a t_b

/-- `Papers.«arxiv-2207.14767».activeDuration` is bounded by `(Finset.Ico t_a t_b).card`. -/
theorem activeDuration_le_card (M : Set ℕ) (t_a t_b : ℕ) :
    activeDuration M t_a t_b ≤ (Finset.Ico t_a t_b).card := by
  rw [activeDuration_eq_switchCount]
  exact switchCount_le_card M t_a t_b

/-- `Papers.«arxiv-2207.14767».activeDuration` is bounded by the interval length `t_b - t_a`. -/
theorem activeDuration_le_sub (M : Set ℕ) (t_a t_b : ℕ) :
    activeDuration M t_a t_b ≤ t_b - t_a := by
  simpa using activeDuration_le_card M t_a t_b

/-- Set monotonicity for `Papers.«arxiv-2207.14767».switchCount`. -/
theorem switchCount_mono_set {S T : Set ℕ} (hST : S ⊆ T) (t_a t_b : ℕ) :
    switchCount S t_a t_b ≤ switchCount T t_a t_b := by
  rw [switchCount_def, switchCount_def]
  refine Finset.card_le_card fun x hx ↦ ?_
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, hST hx.2⟩

/-- Set monotonicity for `Papers.«arxiv-2207.14767».activeDuration`. -/
theorem activeDuration_mono_set {M N : Set ℕ} (hMN : M ⊆ N) (t_a t_b : ℕ) :
    activeDuration M t_a t_b ≤ activeDuration N t_a t_b := by
  simp_rw [activeDuration_eq_switchCount]
  exact switchCount_mono_set hMN t_a t_b

/-- Subadditivity of `Papers.«arxiv-2207.14767».switchCount` with respect to set unions. -/
theorem switchCount_union_le (S T : Set ℕ) (t_a t_b : ℕ) :
    switchCount (S ∪ T) t_a t_b ≤ switchCount S t_a t_b + switchCount T t_a t_b := by
  classical
  simp_rw [switchCount_def]
  have hsub :
      (@Finset.filter ℕ (· ∈ S ∪ T) (Classical.decPred _) (Finset.Ico t_a t_b)) ⊆
        (@Finset.filter ℕ (· ∈ S) (Classical.decPred _) (Finset.Ico t_a t_b)) ∪
          (@Finset.filter ℕ (· ∈ T) (Classical.decPred _) (Finset.Ico t_a t_b)) := by
    intro x hx
    simp only [Finset.mem_filter, Set.mem_union, Finset.mem_union] at hx ⊢
    rcases hx with ⟨hxI, hS | hT⟩
    · exact Or.inl ⟨hxI, hS⟩
    · exact Or.inr ⟨hxI, hT⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Subadditivity of `Papers.«arxiv-2207.14767».activeDuration` with respect to set unions. -/
theorem activeDuration_union_le (M N : Set ℕ) (t_a t_b : ℕ) :
    activeDuration (M ∪ N) t_a t_b ≤ activeDuration M t_a t_b + activeDuration N t_a t_b := by
  simp_rw [activeDuration_eq_switchCount]
  exact switchCount_union_le M N t_a t_b

/-- Additivity of `Papers.«arxiv-2207.14767».switchCount` over contiguous intervals `[t_a, t_m)` and
`[t_m, t_b)`. -/
theorem switchCount_add (T_m : Set ℕ) {t_a t_m t_b : ℕ} (h1 : t_a ≤ t_m) (h2 : t_m ≤ t_b) :
    switchCount T_m t_a t_m + switchCount T_m t_m t_b = switchCount T_m t_a t_b := by
  classical
  simp_rw [switchCount_def]
  have hdisj : Disjoint
      (@Finset.filter ℕ (· ∈ T_m) (Classical.decPred _) (Finset.Ico t_a t_m))
      (@Finset.filter ℕ (· ∈ T_m) (Classical.decPred _) (Finset.Ico t_m t_b)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2
    omega
  have hunion :
      (@Finset.filter ℕ (· ∈ T_m) (Classical.decPred _) (Finset.Ico t_a t_m)) ∪
          (@Finset.filter ℕ (· ∈ T_m) (Classical.decPred _) (Finset.Ico t_m t_b)) =
        (@Finset.filter ℕ (· ∈ T_m) (Classical.decPred _) (Finset.Ico t_a t_b)) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro (⟨⟨ha, hm⟩, hmem⟩ | ⟨⟨hm, hb⟩, hmem⟩)
      · exact ⟨⟨ha, lt_of_lt_of_le hm h2⟩, hmem⟩
      · exact ⟨⟨h1.trans hm, hb⟩, hmem⟩
    · rintro ⟨⟨ha, hb⟩, hmem⟩
      rcases lt_or_ge x t_m with hlt | hge
      · exact Or.inl ⟨⟨ha, hlt⟩, hmem⟩
      · exact Or.inr ⟨⟨hge, hb⟩, hmem⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Additivity of `Papers.«arxiv-2207.14767».activeDuration` over contiguous intervals `[t_a, t_m)`
  and
`[t_m, t_b)`. -/
theorem activeDuration_add (M : Set ℕ) {t_a t_m t_b : ℕ} (h1 : t_a ≤ t_m) (h2 : t_m ≤ t_b) :
    activeDuration M t_a t_m + activeDuration M t_m t_b = activeDuration M t_a t_b := by
  simp_rw [activeDuration_eq_switchCount]
  exact switchCount_add M h1 h2

/-- Right-endpoint step increment for `Papers.«arxiv-2207.14767».switchCount` when `t_a ≤ t_b`. -/
theorem switchCount_succ_right (T_m : Set ℕ) {t_a t_b : ℕ} (h : t_a ≤ t_b)
    [Decidable (t_b ∈ T_m)] :
    switchCount T_m t_a (t_b + 1) =
      switchCount T_m t_a t_b + if t_b ∈ T_m then 1 else 0 := by
  rw [← switchCount_add T_m h (Nat.le_add_right t_b 1)]
  simp_rw [switchCount_def]
  rw [Nat.Ico_succ_singleton, @Finset.filter_singleton _ _ (Classical.decPred _)]
  by_cases hm : t_b ∈ T_m <;> simp [hm]

/-- Right-endpoint step increment for `Papers.«arxiv-2207.14767».switchCount` when `t_b ∈ T_m`. -/
lemma switchCount_succ_right_of_mem (T_m : Set ℕ) {t_a t_b : ℕ} (h : t_a ≤ t_b)
    (hm : t_b ∈ T_m) :
    switchCount T_m t_a (t_b + 1) = switchCount T_m t_a t_b + 1 := by
  classical
  simpa [hm] using switchCount_succ_right T_m h

/-- Right-endpoint step invariance for `Papers.«arxiv-2207.14767».switchCount` when `t_b ∉ T_m`. -/
lemma switchCount_succ_right_of_notMem (T_m : Set ℕ) {t_a t_b : ℕ} (h : t_a ≤ t_b)
    (hm : t_b ∉ T_m) :
    switchCount T_m t_a (t_b + 1) = switchCount T_m t_a t_b := by
  classical
  simpa [hm] using switchCount_succ_right T_m h

/-- Right-endpoint step increment for `Papers.«arxiv-2207.14767».activeDuration` when `t_a ≤ t_b`.
-/
theorem activeDuration_succ_right (M : Set ℕ) {t_a t_b : ℕ} (h : t_a ≤ t_b)
    [Decidable (t_b ∈ M)] :
    activeDuration M t_a (t_b + 1) =
      activeDuration M t_a t_b + if t_b ∈ M then 1 else 0 := by
  rw [activeDuration_eq_switchCount, activeDuration_eq_switchCount]
  exact switchCount_succ_right M h

/-- Right-endpoint step increment for `Papers.«arxiv-2207.14767».activeDuration` when `t_b ∈ M`. -/
lemma activeDuration_succ_right_of_mem (M : Set ℕ) {t_a t_b : ℕ} (h : t_a ≤ t_b)
    (hm : t_b ∈ M) :
    activeDuration M t_a (t_b + 1) = activeDuration M t_a t_b + 1 := by
  classical
  simpa [hm] using activeDuration_succ_right M h

/-- Right-endpoint step invariance for `Papers.«arxiv-2207.14767».activeDuration` when `t_b ∉ M`. -/
lemma activeDuration_succ_right_of_notMem (M : Set ℕ) {t_a t_b : ℕ} (h : t_a ≤ t_b)
    (hm : t_b ∉ M) :
    activeDuration M t_a (t_b + 1) = activeDuration M t_a t_b := by
  classical
  simpa [hm] using activeDuration_succ_right M h

/-- Monotonicity of `Papers.«arxiv-2207.14767».switchCount` in the right endpoint. -/
theorem switchCount_mono_right (T_m : Set ℕ) (t_a : ℕ) {t_b t_c : ℕ} (h : t_b ≤ t_c) :
    switchCount T_m t_a t_b ≤ switchCount T_m t_a t_c := by
  rcases le_or_gt t_a t_b with hab | hba
  · rw [← switchCount_add T_m hab h]
    exact Nat.le_add_right _ _
  · rw [switchCount_of_le T_m hba.le]
    exact Nat.zero_le _

/-- Monotonicity of `Papers.«arxiv-2207.14767».activeDuration` in the right endpoint. -/
theorem activeDuration_mono_right (M : Set ℕ) (t_a : ℕ) {t_b t_c : ℕ} (h : t_b ≤ t_c) :
    activeDuration M t_a t_b ≤ activeDuration M t_a t_c := by
  simp_rw [activeDuration_eq_switchCount]
  exact switchCount_mono_right M t_a h

/-- Antitonicity of `Papers.«arxiv-2207.14767».switchCount` in the left endpoint. -/
theorem switchCount_antitone_left (T_m : Set ℕ) {t_a t_b : ℕ} (t_c : ℕ) (h : t_a ≤ t_b) :
    switchCount T_m t_b t_c ≤ switchCount T_m t_a t_c := by
  rcases le_or_gt t_b t_c with hbc | hcb
  · rw [← switchCount_add T_m h hbc]
    exact Nat.le_add_left _ _
  · rw [switchCount_of_le T_m hcb.le]
    exact Nat.zero_le _

/-- Antitonicity of `Papers.«arxiv-2207.14767».activeDuration` in the left endpoint. -/
theorem activeDuration_antitone_left (M : Set ℕ) {t_a t_b : ℕ} (t_c : ℕ) (h : t_a ≤ t_b) :
    activeDuration M t_b t_c ≤ activeDuration M t_a t_c := by
  simp_rw [activeDuration_eq_switchCount]
  exact switchCount_antitone_left M t_c h

private lemma switchCount_shift_le (S T : Set ℕ) (c t_a t_b : ℕ)
    (hshift : ∀ t, t ∈ S → t + c ∈ T) :
    switchCount S t_a t_b ≤ switchCount T (t_a + c) (t_b + c) := by
  classical
  simp_rw [switchCount_def]
  refine Finset.card_le_card_of_injOn (fun t ↦ t + c) ?_ ?_
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ht ⊢
    exact ⟨⟨by omega, by omega⟩, hshift t ht.2⟩
  · intro x _ y _ hxy
    dsimp only at hxy
    omega

/-- Counting multiples of a positive period `p` in `[t_a, t_b)` gives at most
`1 + (t_b - t_a) / p`. -/
theorem switchCount_mul_le (p : ℕ) (hp : 0 < p) (t_a t_b : ℕ) (hle : t_a ≤ t_b) :
    (switchCount {t | ∃ k : ℕ, t = p * k} t_a t_b : ℝ) ≤
      1 + ((t_b - t_a : ℕ) : ℝ) / (p : ℝ) := by
  classical
  let q_a := (t_a + p - 1) / p
  let q_b := (t_b + p - 1) / p
  have hcard : switchCount {t | ∃ k : ℕ, t = p * k} t_a t_b = q_b - q_a := by
    rw [switchCount_def]
    have hbij : (@Finset.filter ℕ (· ∈ {t | ∃ k : ℕ, t = p * k}) (Classical.decPred _)
        (Finset.Ico t_a t_b)).card = (Finset.Ico q_a q_b).card := by
      refine Finset.card_bij (fun t _ ↦ t / p) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at ht
        rcases ht with ⟨⟨hta, htb⟩, ⟨k, rfl⟩⟩
        rw [Nat.mul_div_right _ hp]
        refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
        · exact (Nat.div_le_iff_le_mul_add_pred hp).mpr (by omega)
        · by_contra hge
          rw [not_lt] at hge
          have hk := (Nat.div_le_iff_le_mul_add_pred hp).mp hge
          omega
      · intro x hx y hy hxy
        simp only [Finset.mem_filter, Set.mem_ofPred_eq] at hx hy
        rcases hx.2 with ⟨k, rfl⟩
        rcases hy.2 with ⟨l, rfl⟩
        rw [Nat.mul_div_right _ hp, Nat.mul_div_right _ hp] at hxy
        subst hxy
        rfl
      · intro k hk
        rw [Finset.mem_Ico] at hk
        refine ⟨p * k, ?_, Nat.mul_div_right k hp⟩
        simp only [Finset.mem_filter, Finset.mem_Ico, Set.mem_ofPred_eq]
        refine ⟨⟨?_, ?_⟩, k, rfl⟩
        · have h1 := (Nat.div_le_iff_le_mul_add_pred hp).mp hk.1
          omega
        · by_contra hge
          rw [not_lt] at hge
          have h2 : (t_b + p - 1) / p ≤ (p * k + p - 1) / p :=
            Nat.div_le_div_right (by omega)
          have h3 : (p * k + p - 1) / p = k := by
            have hadd : p * k + p - 1 = p * k + (p - 1) := by omega
            rw [hadd, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega), add_zero]
          omega
    rw [hbij, Nat.card_Ico]
  rw [hcard]
  have hqa_le : p * q_a ≤ t_a + p - 1 := Nat.mul_div_le (t_a + p - 1) p
  have hta_lt : t_a + p - 1 < p * q_a + p := by
    have hlt := Nat.lt_mul_div_succ (t_a + p - 1) hp
    omega
  have hqb_le : p * q_b ≤ t_b + p - 1 := Nat.mul_div_le (t_b + p - 1) p
  have hnat : p * (q_b - q_a) ≤ (t_b - t_a) + p := by
    rcases le_or_gt q_a q_b with hq | hq
    · rw [Nat.mul_sub_left_distrib]
      omega
    · rw [Nat.sub_eq_zero_of_le hq.le, Nat.mul_zero]
      exact Nat.zero_le _
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hreal : (p : ℝ) * ((q_b - q_a : ℕ) : ℝ) ≤ ((t_b - t_a : ℕ) : ℝ) + p := by
    exact_mod_cast hnat
  have hmul : ((q_b - q_a : ℕ) : ℝ) * (p : ℝ) ≤
      (1 + ((t_b - t_a : ℕ) : ℝ) / (p : ℝ)) * (p : ℝ) := by
    have hdiv : (1 + ((t_b - t_a : ℕ) : ℝ) / (p : ℝ)) * (p : ℝ) =
        (p : ℝ) + ((t_b - t_a : ℕ) : ℝ) := by
      rw [add_mul, one_mul, div_mul_cancel₀ _ hp_pos.ne']
    linarith
  exact le_of_mul_le_mul_right hmul hp_pos

/-- Counting residues `< r` modulo a positive period `p` (`r ≤ p`) in `[t_a, t_b)` gives at most
`r + (r / p) * (t_b - t_a)`. -/
theorem activeDuration_mod_lt_le (p r : ℕ) (hp : 0 < p) (hr : r ≤ p) (t_a t_b : ℕ)
    (hle : t_a ≤ t_b) :
    (activeDuration {t | t % p < r} t_a t_b : ℝ) ≤
      (r : ℝ) + ((r : ℝ) / (p : ℝ)) * ((t_b - t_a : ℕ) : ℝ) := by
  classical
  have hset : {t : ℕ | t % p < r} ⊆
      ⋃ j ∈ Finset.range r, {t : ℕ | ∃ k : ℕ, t = p * k + j} := by
    intro t ht
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop] at ht ⊢
    exact ⟨t % p, ht, t / p, (Nat.div_add_mod t p).symm⟩
  have hle_sum : activeDuration {t | t % p < r} t_a t_b ≤
      ∑ j ∈ Finset.range r, switchCount {t : ℕ | ∃ k : ℕ, t = p * k + j} t_a t_b := by
    rw [activeDuration_eq_switchCount]
    refine (switchCount_mono_set hset t_a t_b).trans ?_
    simp_rw [switchCount_def]
    have hsub :
        (@Finset.filter ℕ (· ∈ ⋃ j ∈ Finset.range r, {t : ℕ | ∃ k : ℕ, t = p * k + j})
          (Classical.decPred _) (Finset.Ico t_a t_b)) ⊆
        (Finset.range r).biUnion (fun j ↦
          @Finset.filter ℕ (· ∈ {t : ℕ | ∃ k : ℕ, t = p * k + j})
            (Classical.decPred _) (Finset.Ico t_a t_b)) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_biUnion, Finset.mem_range,
        Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at ht ⊢
      rcases ht with ⟨htI, ⟨j, hj, hk⟩⟩
      exact ⟨j, hj, htI, hk⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hterm : ∀ j ∈ Finset.range r,
      (switchCount {t : ℕ | ∃ k : ℕ, t = p * k + j} t_a t_b : ℝ) ≤
        1 + ((t_b - t_a : ℕ) : ℝ) / (p : ℝ) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hj_lt : j < p := hj.trans_le hr
    have hsh := switchCount_shift_le {t : ℕ | ∃ k : ℕ, t = p * k + j}
      {t : ℕ | ∃ k : ℕ, t = p * k} (p - j) t_a t_b (fun t ⟨k, hk⟩ ↦
        ⟨k + 1, by rw [hk, Nat.mul_add, mul_one]; omega⟩)
    have hmul := switchCount_mul_le p hp (t_a + (p - j)) (t_b + (p - j)) (by omega)
    have hsub_eq : (t_b + (p - j)) - (t_a + (p - j)) = t_b - t_a := by omega
    rw [hsub_eq] at hmul
    exact le_trans (Nat.cast_le.mpr hsh) hmul
  have hreal_le : (activeDuration {t | t % p < r} t_a t_b : ℝ) ≤
      ∑ _j ∈ Finset.range r, (1 + ((t_b - t_a : ℕ) : ℝ) / (p : ℝ)) := by
    calc
      (activeDuration {t | t % p < r} t_a t_b : ℝ)
          ≤ ((∑ j ∈ Finset.range r,
              switchCount {t : ℕ | ∃ k : ℕ, t = p * k + j} t_a t_b : ℕ) : ℝ) :=
            Nat.cast_le.mpr hle_sum
      _ = ∑ j ∈ Finset.range r,
            (switchCount {t : ℕ | ∃ k : ℕ, t = p * k + j} t_a t_b : ℝ) := by rw [Nat.cast_sum]
      _ ≤ ∑ _j ∈ Finset.range r, (1 + ((t_b - t_a : ℕ) : ℝ) / (p : ℝ)) :=
            Finset.sum_le_sum hterm
  refine hreal_le.trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-! ### Phase schedule primitives -/

/-- Set of time steps where the controller is in mode detection phase (`isMD t = true`). -/
def mdPhaseSet (isMD : ℕ → Bool) : Set ℕ :=
  {t | isMD t = true}

/-- Definitional expansion of `Papers.«arxiv-2207.14767».mdPhaseSet`. -/
theorem mdPhaseSet_def (isMD : ℕ → Bool) :
    mdPhaseSet isMD = {t | isMD t = true} := rfl

/-- Membership in `Papers.«arxiv-2207.14767».mdPhaseSet isMD` is equivalent to `isMD t = true`. -/
@[simp, grind =]
lemma mem_mdPhaseSet_iff (isMD : ℕ → Bool) (t : ℕ) :
    t ∈ mdPhaseSet isMD ↔ isMD t = true := Iff.rfl

/-- Non-membership in `Papers.«arxiv-2207.14767».mdPhaseSet isMD` is equivalent to `isMD t = false`.
-/
lemma notMem_mdPhaseSet_iff (isMD : ℕ → Bool) (t : ℕ) :
    t ∉ mdPhaseSet isMD ↔ isMD t = false := by
  rw [mem_mdPhaseSet_iff, Bool.not_eq_true]

/-- Set `𝕋ᵐ` of initial time instants of each mode-detection phase induced by `isMD`: `0` belongs
when `isMD 0 = true`, and `t' + 1` belongs when `isMD` transitions from `false` to `true`. -/
def mdStartSet (isMD : ℕ → Bool) : Set ℕ :=
  {t | (t = 0 ∧ isMD 0 = true) ∨
    ∃ t', t = t' + 1 ∧ isMD t' = false ∧ isMD (t' + 1) = true}

/-- Definitional expansion of `Papers.«arxiv-2207.14767».mdStartSet`. -/
theorem mdStartSet_def (isMD : ℕ → Bool) :
    mdStartSet isMD =
      {t | (t = 0 ∧ isMD 0 = true) ∨
        ∃ t', t = t' + 1 ∧ isMD t' = false ∧ isMD (t' + 1) = true} := rfl

/-- Membership characterization for `Papers.«arxiv-2207.14767».mdStartSet`. -/
@[simp, grind =]
lemma mem_mdStartSet_iff (isMD : ℕ → Bool) (t : ℕ) :
    t ∈ mdStartSet isMD ↔
      (t = 0 ∧ isMD 0 = true) ∨
        ∃ t', t = t' + 1 ∧ isMD t' = false ∧ isMD (t' + 1) = true := Iff.rfl

/-- `0` belongs to `Papers.«arxiv-2207.14767».mdStartSet isMD` if and only if `isMD 0 = true`. -/
lemma zero_mem_mdStartSet_iff (isMD : ℕ → Bool) :
    0 ∈ mdStartSet isMD ↔ isMD 0 = true := by
  simp

/-- `t + 1` belongs to `Papers.«arxiv-2207.14767».mdStartSet isMD` if and only if `isMD t = false`
  and
`isMD (t + 1) = true`. -/
lemma succ_mem_mdStartSet_iff (isMD : ℕ → Bool) (t : ℕ) :
    t + 1 ∈ mdStartSet isMD ↔ isMD t = false ∧ isMD (t + 1) = true := by
  simp

/-- Every start instant in `Papers.«arxiv-2207.14767».mdStartSet isMD` belongs to
`Papers.«arxiv-2207.14767».mdPhaseSet isMD`. -/
theorem mdStartSet_subset_mdPhaseSet (isMD : ℕ → Bool) :
    mdStartSet isMD ⊆ mdPhaseSet isMD := by
  rintro t (⟨rfl, h0⟩ | ⟨t', rfl, _, h1⟩) <;> assumption

/-- Membership in `mdPhaseSet isMD \ mdStartSet isMD` characterizes continuing mode-detection
steps `t' + 1` with `isMD t' = true` and `isMD (t' + 1) = true`. -/
theorem mem_mdPhaseSet_diff_mdStartSet_iff (isMD : ℕ → Bool) (t : ℕ) :
    t ∈ mdPhaseSet isMD ∧ t ∉ mdStartSet isMD ↔
      ∃ t', t = t' + 1 ∧ isMD t' = true ∧ isMD (t' + 1) = true := by
  cases t with
  | zero => simp
  | succ t' =>
    constructor
    · rintro ⟨h1, hnot⟩
      refine ⟨t', rfl, ?_, h1⟩
      by_contra hfalse
      have hbf : isMD t' = false := Bool.eq_false_iff.mpr hfalse
      exact hnot (Or.inr ⟨t', rfl, hbf, h1⟩)
    · rintro ⟨s, hs, h0, h1⟩
      have hst : s = t' := by omega
      subst hst
      refine ⟨h1, ?_⟩
      simp [h0]

/-- Set `𝕋ˢ` of initial time instants of each stabilization phase induced by `isMD`: `t' + 1`
belongs when `isMD` transitions from `true` to `false`. -/
def stabStartSet (isMD : ℕ → Bool) : Set ℕ :=
  {t | ∃ t', t = t' + 1 ∧ isMD t' = true ∧ isMD (t' + 1) = false}

/-- Definitional expansion of `Papers.«arxiv-2207.14767».stabStartSet`. -/
theorem stabStartSet_def (isMD : ℕ → Bool) :
    stabStartSet isMD =
      {t | ∃ t', t = t' + 1 ∧ isMD t' = true ∧ isMD (t' + 1) = false} := rfl

/-- Membership characterization for `Papers.«arxiv-2207.14767».stabStartSet`. -/
@[simp, grind =]
lemma mem_stabStartSet_iff (isMD : ℕ → Bool) (t : ℕ) :
    t ∈ stabStartSet isMD ↔
      ∃ t', t = t' + 1 ∧ isMD t' = true ∧ isMD (t' + 1) = false := Iff.rfl

/-- `0` never belongs to `Papers.«arxiv-2207.14767».stabStartSet isMD`. -/
lemma zero_notMem_stabStartSet (isMD : ℕ → Bool) : 0 ∉ stabStartSet isMD := by
  simp

/-- `t + 1` belongs to `Papers.«arxiv-2207.14767».stabStartSet isMD` if and only if `isMD t = true`
  and
`isMD (t + 1) = false`. -/
lemma succ_mem_stabStartSet_iff (isMD : ℕ → Bool) (t : ℕ) :
    t + 1 ∈ stabStartSet isMD ↔ isMD t = true ∧ isMD (t + 1) = false := by
  simp

/-- `Papers.«arxiv-2207.14767».stabStartSet isMD` is disjoint from
  `Papers.«arxiv-2207.14767».mdPhaseSet isMD`. -/
theorem stabStartSet_disjoint_mdPhaseSet (isMD : ℕ → Bool) :
    Disjoint (stabStartSet isMD) (mdPhaseSet isMD) := by
  rw [Set.disjoint_left]
  rintro t ⟨t', rfl, _, hfalse⟩ htrue
  simp [hfalse] at htrue

/-- Predicate stating that sequences `t_m, t_s : ℕ → ℕ` form an alternating schedule
`0 = t_m 0 < t_s 0 < t_m 1 < t_s 1 < ...` of mode-detection and stabilization start times. -/
def IsAlternatingSchedule (t_m t_s : ℕ → ℕ) : Prop :=
  t_m 0 = 0 ∧ (∀ i : ℕ, t_m i < t_s i) ∧ (∀ i : ℕ, t_s i < t_m (i + 1))

/-- Definitional expansion of `Papers.«arxiv-2207.14767».IsAlternatingSchedule`. -/
theorem isAlternatingSchedule_def (t_m t_s : ℕ → ℕ) :
    IsAlternatingSchedule t_m t_s =
      (t_m 0 = 0 ∧ (∀ i : ℕ, t_m i < t_s i) ∧ (∀ i : ℕ, t_s i < t_m (i + 1))) := rfl

/-- Characterization of `Papers.«arxiv-2207.14767».IsAlternatingSchedule`. -/
@[simp, grind =]
theorem isAlternatingSchedule_iff (t_m t_s : ℕ → ℕ) :
    IsAlternatingSchedule t_m t_s ↔
      t_m 0 = 0 ∧ (∀ i : ℕ, t_m i < t_s i) ∧ (∀ i : ℕ, t_s i < t_m (i + 1)) := Iff.rfl

namespace IsAlternatingSchedule

variable {t_m t_s : ℕ → ℕ}

/-- Mode-detection start times `t_m` in an alternating schedule are strictly increasing. -/
theorem strictMono_md (h : IsAlternatingSchedule t_m t_s) : StrictMono t_m :=
  strictMono_nat_of_lt_succ fun i ↦ (h.2.1 i).trans (h.2.2 i)

/-- Stabilization start times `t_s` in an alternating schedule are strictly increasing. -/
theorem strictMono_stab (h : IsAlternatingSchedule t_m t_s) : StrictMono t_s :=
  strictMono_nat_of_lt_succ fun i ↦ (h.2.2 i).trans (h.2.1 (i + 1))

/-- Every index `i` satisfies `i ≤ t_m i`. -/
theorem le_md (h : IsAlternatingSchedule t_m t_s) (i : ℕ) : i ≤ t_m i :=
  h.strictMono_md.id_le i

/-- Every index `i` satisfies `t_m i < t_s j` when `i ≤ j`. -/
theorem md_lt_stab_of_le (h : IsAlternatingSchedule t_m t_s) {i j : ℕ} (hij : i ≤ j) :
    t_m i < t_s j :=
  (h.strictMono_md.monotone hij).trans_lt (h.2.1 j)

/-- Every index `i < j` satisfies `t_s i < t_m j`. -/
theorem stab_lt_md_of_lt (h : IsAlternatingSchedule t_m t_s) {i j : ℕ} (hij : i < j) :
    t_s i < t_m j :=
  (h.2.2 i).trans_le (h.strictMono_md.monotone hij)

/-- The mode-detection intervals `Set.Ico (t_m i) (t_s i)` are pairwise disjoint. -/
theorem pairwiseDisjoint_mdIco (h : IsAlternatingSchedule t_m t_s) :
    Pairwise (fun i j ↦ Disjoint (Set.Ico (t_m i) (t_s i)) (Set.Ico (t_m j) (t_s j))) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro t ⟨hti1, hti2⟩ ⟨htj1, htj2⟩
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have hsm := h.stab_lt_md_of_lt hlt
    omega
  · have hsm := h.stab_lt_md_of_lt hlt
    omega

/-- Every time step `t : ℕ` lies either in some mode-detection interval `[t_m i, t_s i)` or in
some stabilization interval `[t_s i, t_m (i + 1))`. -/
theorem mem_mdIco_or_stabIco (h : IsAlternatingSchedule t_m t_s) (t : ℕ) :
    ∃ i : ℕ, t ∈ Set.Ico (t_m i) (t_s i) ∨ t ∈ Set.Ico (t_s i) (t_m (i + 1)) := by
  induction t with
  | zero =>
    refine ⟨0, Or.inl ?_⟩
    have hm0 := h.1
    have hs0 := h.2.1 0
    exact ⟨by omega, by omega⟩
  | succ t ih =>
    rcases ih with ⟨i, ⟨hti, hts⟩ | ⟨hts, htm⟩⟩
    · by_cases hlt : t + 1 < t_s i
      · exact ⟨i, Or.inl ⟨by omega, hlt⟩⟩
      · have heq : t + 1 = t_s i := by omega
        exact ⟨i, Or.inr ⟨heq.symm.le, heq ▸ h.2.2 i⟩⟩
    · by_cases hlt : t + 1 < t_m (i + 1)
      · exact ⟨i, Or.inr ⟨by omega, hlt⟩⟩
      · have heq : t + 1 = t_m (i + 1) := by omega
        exact ⟨i + 1, Or.inl ⟨heq.symm.le, heq ▸ h.2.1 (i + 1)⟩⟩

end IsAlternatingSchedule

/-- Boolean phase indicator built from alternating start-time sequences `t_m, t_s`, evaluating to
`true` on `[t_m i, t_s i)` (restricted to `i ≤ t`, which suffices whenever `t_m` is strictly
increasing). -/
def alternatingIsMD (t_m t_s : ℕ → ℕ) (t : ℕ) : Bool :=
  decide (0 < ((Finset.range (t + 1)).filter (fun i ↦ t_m i ≤ t ∧ t < t_s i)).card)

/-- Definitional expansion of `Papers.«arxiv-2207.14767».alternatingIsMD`. -/
theorem alternatingIsMD_def (t_m t_s : ℕ → ℕ) (t : ℕ) :
    alternatingIsMD t_m t_s t =
      decide (0 < ((Finset.range (t + 1)).filter (fun i ↦ t_m i ≤ t ∧ t < t_s i)).card) := rfl

namespace IsAlternatingSchedule

variable {t_m t_s : ℕ → ℕ}

/-- Under `Papers.«arxiv-2207.14767».IsAlternatingSchedule`, `alternatingIsMD t_m t_s t = true`
  holds if
and only if `t` lies in `[t_m i, t_s i)` for some `i`. -/
theorem alternatingIsMD_eq_true_iff (h : IsAlternatingSchedule t_m t_s) (t : ℕ) :
    alternatingIsMD t_m t_s t = true ↔ ∃ i : ℕ, t ∈ Set.Ico (t_m i) (t_s i) := by
  rw [alternatingIsMD_def, decide_eq_true_eq, Finset.card_pos]
  constructor
  · rintro ⟨i, hi⟩
    rw [Finset.mem_filter] at hi
    exact ⟨i, hi.2⟩
  · rintro ⟨i, hti, hts⟩
    refine ⟨i, Finset.mem_filter.mpr ⟨?_, hti, hts⟩⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((h.le_md i).trans hti))

/-- The mode-detection phase set of `alternatingIsMD t_m t_s` equals
`⋃ i, Set.Ico (t_m i) (t_s i)`. -/
theorem mdPhaseSet_alternatingIsMD (h : IsAlternatingSchedule t_m t_s) :
    mdPhaseSet (alternatingIsMD t_m t_s) = ⋃ i : ℕ, Set.Ico (t_m i) (t_s i) := by
  ext t
  simp [h.alternatingIsMD_eq_true_iff]

/-- If `mdPhaseSet isMD = ⋃ i, Set.Ico (t_m i) (t_s i)` under an alternating schedule, then
`mdStartSet isMD = Set.range t_m`. -/
theorem mdStartSet_eq_range_of_phase_eq (h : IsAlternatingSchedule t_m t_s) {isMD : ℕ → Bool}
    (hphase : mdPhaseSet isMD = ⋃ i : ℕ, Set.Ico (t_m i) (t_s i)) :
    mdStartSet isMD = Set.range t_m := by
  have his : ∀ t : ℕ, isMD t = true ↔ ∃ i : ℕ, t_m i ≤ t ∧ t < t_s i := by
    intro t
    have ht := congrArg (t ∈ ·) hphase
    simpa [mdPhaseSet] using ht
  ext t
  constructor
  · rintro (⟨rfl, h0⟩ | ⟨t', rfl, hf, ht⟩)
    · exact ⟨0, h.1⟩
    · obtain ⟨i, hi1, hi2⟩ := (his (t' + 1)).mp ht
      by_cases heq : t_m i = t' + 1
      · exact ⟨i, heq⟩
      · have hle : t_m i ≤ t' := by omega
        have hf' : isMD t' = true := (his t').mpr ⟨i, hle, by omega⟩
        simp [hf] at hf'
  · rintro ⟨i, rfl⟩
    cases i with
    | zero =>
      have hm0 := h.1
      have hs0 := h.2.1 0
      rw [hm0]
      exact Or.inl ⟨rfl, (his 0).mpr ⟨0, by omega, by omega⟩⟩
    | succ j =>
      have hpos : 0 < t_m (j + 1) := lt_of_le_of_lt (Nat.zero_le _) (h.2.2 j)
      refine Or.inr ⟨t_m (j + 1) - 1, by omega, ?_, ?_⟩
      · rw [Bool.eq_false_iff]
        intro hmem
        obtain ⟨k, hk1, hk2⟩ := (his (t_m (j + 1) - 1)).mp hmem
        rcases le_or_gt k j with hkj | hjk
        · have hts : t_s k ≤ t_s j := h.strictMono_stab.monotone hkj
          have hjm := h.2.2 j
          omega
        · have hkm : t_m (j + 1) ≤ t_m k := h.strictMono_md.monotone hjk
          omega
      · exact (his (t_m (j + 1) - 1 + 1)).mpr
          ⟨j + 1, by omega, by have := h.2.1 (j + 1); omega⟩

/-- If `mdPhaseSet isMD = ⋃ i, Set.Ico (t_m i) (t_s i)` under an alternating schedule, then
`stabStartSet isMD = Set.range t_s`. -/
theorem stabStartSet_eq_range_of_phase_eq (h : IsAlternatingSchedule t_m t_s) {isMD : ℕ → Bool}
    (hphase : mdPhaseSet isMD = ⋃ i : ℕ, Set.Ico (t_m i) (t_s i)) :
    stabStartSet isMD = Set.range t_s := by
  have his : ∀ t : ℕ, isMD t = true ↔ ∃ i : ℕ, t_m i ≤ t ∧ t < t_s i := by
    intro t
    have ht := congrArg (t ∈ ·) hphase
    simpa [mdPhaseSet] using ht
  ext t
  constructor
  · rintro ⟨t', rfl, ht, hf⟩
    obtain ⟨i, hi1, hi2⟩ := (his t').mp ht
    by_cases heq : t' + 1 = t_s i
    · exact ⟨i, heq.symm⟩
    · have hlt : t' + 1 < t_s i := by omega
      have hf' : isMD (t' + 1) = true := (his (t' + 1)).mpr ⟨i, by omega, hlt⟩
      simp [hf] at hf'
  · rintro ⟨i, rfl⟩
    have hpos : 0 < t_s i := lt_of_le_of_lt (Nat.zero_le _) (h.2.1 i)
    refine ⟨t_s i - 1, by omega, ?_, ?_⟩
    · exact (his (t_s i - 1)).mpr ⟨i, by have := h.2.1 i; omega, by omega⟩
    · rw [Bool.eq_false_iff]
      intro hmem
      obtain ⟨k, hk1, hk2⟩ := (his (t_s i - 1 + 1)).mp hmem
      have heq : t_s i - 1 + 1 = t_s i := by omega
      rw [heq] at hk1 hk2
      rcases le_or_gt k i with hki | hik
      · have hts : t_s k ≤ t_s i := h.strictMono_stab.monotone hki
        omega
      · have hkm : t_m (i + 1) ≤ t_m k := h.strictMono_md.monotone hik
        have him := h.2.2 i
        omega

/-- Conversely, if `mdStartSet isMD = Set.range t_m` and `stabStartSet isMD = Set.range t_s` under
an alternating schedule, then `mdPhaseSet isMD = ⋃ i, Set.Ico (t_m i) (t_s i)`. -/
theorem mdPhaseSet_eq_iUnion_of_start_eq (h : IsAlternatingSchedule t_m t_s) {isMD : ℕ → Bool}
    (hm : mdStartSet isMD = Set.range t_m) (hs : stabStartSet isMD = Set.range t_s) :
    mdPhaseSet isMD = ⋃ i : ℕ, Set.Ico (t_m i) (t_s i) := by
  have hmem_m : ∀ i, isMD (t_m i) = true := fun i ↦
    mdStartSet_subset_mdPhaseSet isMD (hm ▸ ⟨i, rfl⟩)
  have hnot_s : ∀ i, isMD (t_s i) = false := fun i ↦ by
    have hsi : t_s i ∈ stabStartSet isMD := hs ▸ ⟨i, rfl⟩
    rcases hsi with ⟨t', ht', _, hf⟩
    rw [ht']
    exact hf
  have hmd_on : ∀ i d, t_m i + d < t_s i → isMD (t_m i + d) = true := by
    intro i d
    induction d with
    | zero =>
      intro _
      simpa using hmem_m i
    | succ d ih =>
      intro hlt
      have ih' := ih (by omega)
      by_contra hfalse
      have hbf : isMD (t_m i + d + 1) = false := Bool.eq_false_iff.mpr hfalse
      have hst : t_m i + d + 1 ∈ stabStartSet isMD := ⟨t_m i + d, rfl, ih', hbf⟩
      rw [hs] at hst
      obtain ⟨k, hk⟩ := hst
      rcases lt_trichotomy k i with hki | rfl | hik
      · have hsm := h.stab_lt_md_of_lt hki
        omega
      · omega
      · have hss := h.strictMono_stab hik
        omega
  have hstab_off : ∀ i d, t_s i + d < t_m (i + 1) → isMD (t_s i + d) = false := by
    intro i d
    induction d with
    | zero =>
      intro _
      simpa using hnot_s i
    | succ d ih =>
      intro hlt
      have ih' := ih (by omega)
      by_contra hne
      have htrue : isMD (t_s i + d + 1) = true := Bool.eq_true_of_not_eq_false hne
      have hmd : t_s i + d + 1 ∈ mdStartSet isMD := Or.inr ⟨t_s i + d, rfl, ih', htrue⟩
      rw [hm] at hmd
      obtain ⟨k, hk⟩ := hmd
      rcases le_or_gt k i with hki | hik
      · have hms := h.md_lt_stab_of_le hki
        omega
      · have hle : i + 1 ≤ k := hik
        have hmm := h.strictMono_md.monotone hle
        omega
  have his : ∀ t : ℕ, isMD t = true ↔ ∃ i : ℕ, t ∈ Set.Ico (t_m i) (t_s i) := by
    intro t
    rcases h.mem_mdIco_or_stabIco t with ⟨i, ⟨hti, hts⟩ | ⟨hts, htm⟩⟩
    · refine ⟨fun _ ↦ ⟨i, hti, hts⟩, fun _ ↦ ?_⟩
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hti
      rw [hd] at hts ⊢
      exact hmd_on i d hts
    · constructor
      · intro htrue
        exfalso
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hts
        rw [hd] at htm htrue
        have hfalse := hstab_off i d htm
        simp [htrue] at hfalse
      · rintro ⟨k, hk1, hk2⟩
        exfalso
        rcases le_or_gt k i with hki | hik
        · have hss := h.strictMono_stab.monotone hki
          omega
        · have hle : i + 1 ≤ k := hik
          have hmm := h.strictMono_md.monotone hle
          omega
  ext t
  simp [his t]

/-- Exact equivalence between the mode-detection phase set being `⋃ i, [t_m i, t_s i)` and the
start sets matching `Set.range t_m` and `Set.range t_s` under an alternating schedule. -/
theorem mdPhaseSet_eq_iUnion_iff_start_eq (h : IsAlternatingSchedule t_m t_s) {isMD : ℕ → Bool} :
    mdPhaseSet isMD = ⋃ i : ℕ, Set.Ico (t_m i) (t_s i) ↔
      mdStartSet isMD = Set.range t_m ∧ stabStartSet isMD = Set.range t_s :=
  ⟨fun hp ↦ ⟨h.mdStartSet_eq_range_of_phase_eq hp, h.stabStartSet_eq_range_of_phase_eq hp⟩,
    fun ⟨hm, hs⟩ ↦ h.mdPhaseSet_eq_iUnion_of_start_eq hm hs⟩

/-- Start set `Papers.«arxiv-2207.14767».mdStartSet` of `alternatingIsMD t_m t_s` equals
  `Set.range t_m`. -/
theorem mdStartSet_alternatingIsMD (h : IsAlternatingSchedule t_m t_s) :
    mdStartSet (alternatingIsMD t_m t_s) = Set.range t_m :=
  h.mdStartSet_eq_range_of_phase_eq h.mdPhaseSet_alternatingIsMD

/-- Start set `Papers.«arxiv-2207.14767».stabStartSet` of `alternatingIsMD t_m t_s` equals
`Set.range t_s`. -/
theorem stabStartSet_alternatingIsMD (h : IsAlternatingSchedule t_m t_s) :
    stabStartSet (alternatingIsMD t_m t_s) = Set.range t_s :=
  h.stabStartSet_eq_range_of_phase_eq h.mdPhaseSet_alternatingIsMD

end IsAlternatingSchedule

/-! ### Switching-frequency assumptions -/

/-- No mode switch occurs while the controller stays in mode detection phase: whenever `isMD t`
and `isMD (t + 1)` are both `true`, `σ (t + 1) = σ t`. -/
def HasNoMDModeSwitch {p : ℕ} (σ : ℕ → Fin p) (isMD : ℕ → Bool) : Prop :=
  ∀ t : ℕ, isMD t = true → isMD (t + 1) = true → σ (t + 1) = σ t

/-- Definitional expansion of `Papers.«arxiv-2207.14767».HasNoMDModeSwitch`. -/
theorem hasNoMDModeSwitch_def {p : ℕ} (σ : ℕ → Fin p) (isMD : ℕ → Bool) :
    HasNoMDModeSwitch σ isMD =
      (∀ t : ℕ, isMD t = true → isMD (t + 1) = true → σ (t + 1) = σ t) := rfl

/-- Characterization of `Papers.«arxiv-2207.14767».HasNoMDModeSwitch`. -/
@[simp, grind =]
theorem hasNoMDModeSwitch_iff {p : ℕ} (σ : ℕ → Fin p) (isMD : ℕ → Bool) :
    HasNoMDModeSwitch σ isMD ↔
      ∀ t : ℕ, isMD t = true → isMD (t + 1) = true → σ (t + 1) = σ t := Iff.rfl

/-- Under `Papers.«arxiv-2207.14767».HasNoMDModeSwitch`, the system mode `σ` is constant across any
interval `[a, b]` contained in the mode-detection phase. -/
theorem HasNoMDModeSwitch.const_on_Icc {p : ℕ} {σ : ℕ → Fin p} {isMD : ℕ → Bool}
    (h : HasNoMDModeSwitch σ isMD) {a b : ℕ} (hab : a ≤ b)
    (hmd : ∀ t, a ≤ t → t ≤ b → isMD t = true) :
    σ b = σ a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => rfl
  | succ d ih =>
    have ih' := ih (by omega) (fun t ht1 ht2 ↦ hmd t ht1 (by omega))
    have hstep := h (a + d) (hmd (a + d) (by omega) (by omega)) (hmd (a + d + 1) (by omega) le_rfl)
    exact hstep.trans ih'

/-- Average dwell-time (ADT) condition on a switch-instant set `T_m` with chatter bound `N₀ ≥ 1`
and dwell time `τ ≥ 1`. -/
def HasADT (T_m : Set ℕ) (N₀ τ : ℝ) : Prop :=
  1 ≤ N₀ ∧ 1 ≤ τ ∧
    ∀ t_a t_b : ℕ, t_a < t_b →
      (switchCount T_m t_a t_b : ℝ) ≤ N₀ + ((t_b - t_a : ℕ) : ℝ) / τ

/-- Definitional expansion of `Papers.«arxiv-2207.14767».HasADT`. -/
theorem hasADT_def (T_m : Set ℕ) (N₀ τ : ℝ) :
    HasADT T_m N₀ τ =
      (1 ≤ N₀ ∧ 1 ≤ τ ∧
        ∀ t_a t_b : ℕ, t_a < t_b →
          (switchCount T_m t_a t_b : ℝ) ≤ N₀ + ((t_b - t_a : ℕ) : ℝ) / τ) := rfl

/-- Characterization of `Papers.«arxiv-2207.14767».HasADT`. -/
@[simp, grind =]
theorem hasADT_iff (T_m : Set ℕ) (N₀ τ : ℝ) :
    HasADT T_m N₀ τ ↔
      1 ≤ N₀ ∧ 1 ≤ τ ∧
        ∀ t_a t_b : ℕ, t_a < t_b →
          (switchCount T_m t_a t_b : ℝ) ≤ N₀ + ((t_b - t_a : ℕ) : ℝ) / τ := Iff.rfl

/-- Raw average dwell-time condition requiring only `0 < τ` rather than `1 ≤ τ`. -/
def HasADTRaw (T_m : Set ℕ) (N₀ τ : ℝ) : Prop :=
  1 ≤ N₀ ∧ 0 < τ ∧
    ∀ t_a t_b : ℕ, t_a < t_b →
      (switchCount T_m t_a t_b : ℝ) ≤ N₀ + ((t_b - t_a : ℕ) : ℝ) / τ

/-- Definitional expansion of `Papers.«arxiv-2207.14767».HasADTRaw`. -/
theorem hasADTRaw_def (T_m : Set ℕ) (N₀ τ : ℝ) :
    HasADTRaw T_m N₀ τ =
      (1 ≤ N₀ ∧ 0 < τ ∧
        ∀ t_a t_b : ℕ, t_a < t_b →
          (switchCount T_m t_a t_b : ℝ) ≤ N₀ + ((t_b - t_a : ℕ) : ℝ) / τ) := rfl

/-- Characterization of `Papers.«arxiv-2207.14767».HasADTRaw`. -/
@[simp, grind =]
theorem hasADTRaw_iff (T_m : Set ℕ) (N₀ τ : ℝ) :
    HasADTRaw T_m N₀ τ ↔
      1 ≤ N₀ ∧ 0 < τ ∧
        ∀ t_a t_b : ℕ, t_a < t_b →
          (switchCount T_m t_a t_b : ℝ) ≤ N₀ + ((t_b - t_a : ℕ) : ℝ) / τ := Iff.rfl

/-- `Papers.«arxiv-2207.14767».HasADT` implies `Papers.«arxiv-2207.14767».HasADTRaw`. -/
theorem HasADT.hasADTRaw {T_m : Set ℕ} {N₀ τ : ℝ} (h : HasADT T_m N₀ τ) :
    HasADTRaw T_m N₀ τ :=
  ⟨h.1, lt_of_lt_of_le zero_lt_one h.2.1, h.2.2⟩

/-- `Papers.«arxiv-2207.14767».HasADT` bound extends to all `t_a ≤ t_b`. -/
theorem HasADT.bound_of_le {T_m : Set ℕ} {N₀ τ : ℝ} (h : HasADT T_m N₀ τ)
    {t_a t_b : ℕ} (hle : t_a ≤ t_b) :
    (switchCount T_m t_a t_b : ℝ) ≤ N₀ + ((t_b - t_a : ℕ) : ℝ) / τ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rw [switchCount_self]
    simp only [Nat.cast_zero, Nat.sub_self, zero_div, add_zero]
    linarith [h.1]
  · exact h.2.2 t_a t_b hlt

/-- Average activation-time (AAT) condition on an active set `M` with offset `T₀ ≥ 0` and
duty-cycle fraction `η ∈ [0, 1]`. -/
def HasAAT (M : Set ℕ) (T₀ η : ℝ) : Prop :=
  0 ≤ T₀ ∧ η ∈ Set.Icc 0 1 ∧
    ∀ t_a t_b : ℕ, t_a < t_b →
      (activeDuration M t_a t_b : ℝ) ≤ T₀ + η * ((t_b - t_a : ℕ) : ℝ)

/-- Definitional expansion of `Papers.«arxiv-2207.14767».HasAAT`. -/
theorem hasAAT_def (M : Set ℕ) (T₀ η : ℝ) :
    HasAAT M T₀ η =
      (0 ≤ T₀ ∧ η ∈ Set.Icc 0 1 ∧
        ∀ t_a t_b : ℕ, t_a < t_b →
          (activeDuration M t_a t_b : ℝ) ≤ T₀ + η * ((t_b - t_a : ℕ) : ℝ)) := rfl

/-- Characterization of `Papers.«arxiv-2207.14767».HasAAT`. -/
@[simp, grind =]
theorem hasAAT_iff (M : Set ℕ) (T₀ η : ℝ) :
    HasAAT M T₀ η ↔
      0 ≤ T₀ ∧ η ∈ Set.Icc 0 1 ∧
        ∀ t_a t_b : ℕ, t_a < t_b →
          (activeDuration M t_a t_b : ℝ) ≤ T₀ + η * ((t_b - t_a : ℕ) : ℝ) := Iff.rfl

/-- `Papers.«arxiv-2207.14767».HasAAT` bound extends to all `t_a ≤ t_b`. -/
theorem HasAAT.bound_of_le {M : Set ℕ} {T₀ η : ℝ} (h : HasAAT M T₀ η)
    {t_a t_b : ℕ} (hle : t_a ≤ t_b) :
    (activeDuration M t_a t_b : ℝ) ≤ T₀ + η * ((t_b - t_a : ℕ) : ℝ) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rw [activeDuration_self]
    simp only [Nat.cast_zero, Nat.sub_self, mul_zero, add_zero]
    exact h.1
  · exact h.2.2 t_a t_b hlt

/-! ### Discrete ADT and AAT timers -/

/-- Discrete ADT timer specification for `T_m` with range `[0, N₀]`, jump `τ_d t + 1 / τ - 1` on
`t ∈ T_m`, and flow `τ_d (t + 1) ∈ [τ_d t, τ_d t + 1 / τ]` otherwise. -/
def IsADTTimer (T_m : Set ℕ) (N₀ τ : ℝ) (τ_d : ℕ → ℝ) : Prop :=
  (∀ t : ℕ, τ_d t ∈ Set.Icc 0 N₀) ∧
    (∀ t : ℕ, t ∈ T_m → τ_d (t + 1) = τ_d t + 1 / τ - 1) ∧
    (∀ t : ℕ, t ∉ T_m → τ_d (t + 1) ∈ Set.Icc (τ_d t) (τ_d t + 1 / τ))

/-- Definitional expansion of `Papers.«arxiv-2207.14767».IsADTTimer`. -/
theorem isADTTimer_def (T_m : Set ℕ) (N₀ τ : ℝ) (τ_d : ℕ → ℝ) :
    IsADTTimer T_m N₀ τ τ_d =
      ((∀ t : ℕ, τ_d t ∈ Set.Icc 0 N₀) ∧
        (∀ t : ℕ, t ∈ T_m → τ_d (t + 1) = τ_d t + 1 / τ - 1) ∧
        (∀ t : ℕ, t ∉ T_m → τ_d (t + 1) ∈ Set.Icc (τ_d t) (τ_d t + 1 / τ))) := rfl

/-- Characterization of `Papers.«arxiv-2207.14767».IsADTTimer`. -/
@[simp, grind =]
theorem isADTTimer_iff (T_m : Set ℕ) (N₀ τ : ℝ) (τ_d : ℕ → ℝ) :
    IsADTTimer T_m N₀ τ τ_d ↔
      (∀ t : ℕ, τ_d t ∈ Set.Icc 0 N₀) ∧
        (∀ t : ℕ, t ∈ T_m → τ_d (t + 1) = τ_d t + 1 / τ - 1) ∧
        (∀ t : ℕ, t ∉ T_m → τ_d (t + 1) ∈ Set.Icc (τ_d t) (τ_d t + 1 / τ)) := Iff.rfl

/-- Discrete AAT timer specification for `M` with range `[0, T₀]`, jump `τ_a t + η - 1` on
`t ∈ M`, and flow `τ_a (t + 1) ∈ [τ_a t, τ_a t + η]` otherwise. -/
def IsAATTimer (M : Set ℕ) (T₀ η : ℝ) (τ_a : ℕ → ℝ) : Prop :=
  (∀ t : ℕ, τ_a t ∈ Set.Icc 0 T₀) ∧
    (∀ t : ℕ, t ∈ M → τ_a (t + 1) = τ_a t + η - 1) ∧
    (∀ t : ℕ, t ∉ M → τ_a (t + 1) ∈ Set.Icc (τ_a t) (τ_a t + η))

/-- Definitional expansion of `Papers.«arxiv-2207.14767».IsAATTimer`. -/
theorem isAATTimer_def (M : Set ℕ) (T₀ η : ℝ) (τ_a : ℕ → ℝ) :
    IsAATTimer M T₀ η τ_a =
      ((∀ t : ℕ, τ_a t ∈ Set.Icc 0 T₀) ∧
        (∀ t : ℕ, t ∈ M → τ_a (t + 1) = τ_a t + η - 1) ∧
        (∀ t : ℕ, t ∉ M → τ_a (t + 1) ∈ Set.Icc (τ_a t) (τ_a t + η))) := rfl

/-- Characterization of `Papers.«arxiv-2207.14767».IsAATTimer`. -/
@[simp, grind =]
theorem isAATTimer_iff (M : Set ℕ) (T₀ η : ℝ) (τ_a : ℕ → ℝ) :
    IsAATTimer M T₀ η τ_a ↔
      (∀ t : ℕ, τ_a t ∈ Set.Icc 0 T₀) ∧
        (∀ t : ℕ, t ∈ M → τ_a (t + 1) = τ_a t + η - 1) ∧
        (∀ t : ℕ, t ∉ M → τ_a (t + 1) ∈ Set.Icc (τ_a t) (τ_a t + η)) := Iff.rfl

/-- Range bound `τ_d t ∈ [0, N₀]` extracted from `Papers.«arxiv-2207.14767».IsADTTimer`. -/
theorem IsADTTimer.mem_Icc {T_m : Set ℕ} {N₀ τ : ℝ} {τ_d : ℕ → ℝ}
    (h : IsADTTimer T_m N₀ τ τ_d) (t : ℕ) : τ_d t ∈ Set.Icc 0 N₀ :=
  h.1 t

/-- Jump identity `τ_d (t + 1) = τ_d t + 1 / τ - 1` at `t ∈ T_m` from
`Papers.«arxiv-2207.14767».IsADTTimer`. -/
theorem IsADTTimer.jump {T_m : Set ℕ} {N₀ τ : ℝ} {τ_d : ℕ → ℝ}
    (h : IsADTTimer T_m N₀ τ τ_d) {t : ℕ} (ht : t ∈ T_m) :
    τ_d (t + 1) = τ_d t + 1 / τ - 1 :=
  h.2.1 t ht

/-- Flow interval `τ_d (t + 1) ∈ [τ_d t, τ_d t + 1 / τ]` when `t ∉ T_m` from
`Papers.«arxiv-2207.14767».IsADTTimer`. -/
theorem IsADTTimer.flow {T_m : Set ℕ} {N₀ τ : ℝ} {τ_d : ℕ → ℝ}
    (h : IsADTTimer T_m N₀ τ τ_d) {t : ℕ} (ht : t ∉ T_m) :
    τ_d (t + 1) ∈ Set.Icc (τ_d t) (τ_d t + 1 / τ) :=
  h.2.2 t ht

/-- Range bound `τ_a t ∈ [0, T₀]` extracted from `Papers.«arxiv-2207.14767».IsAATTimer`. -/
theorem IsAATTimer.mem_Icc {M : Set ℕ} {T₀ η : ℝ} {τ_a : ℕ → ℝ}
    (h : IsAATTimer M T₀ η τ_a) (t : ℕ) : τ_a t ∈ Set.Icc 0 T₀ :=
  h.1 t

/-- Jump identity `τ_a (t + 1) = τ_a t + η - 1` at `t ∈ M` from
`Papers.«arxiv-2207.14767».IsAATTimer`. -/
theorem IsAATTimer.jump {M : Set ℕ} {T₀ η : ℝ} {τ_a : ℕ → ℝ}
    (h : IsAATTimer M T₀ η τ_a) {t : ℕ} (ht : t ∈ M) :
    τ_a (t + 1) = τ_a t + η - 1 :=
  h.2.1 t ht

/-- Flow interval `τ_a (t + 1) ∈ [τ_a t, τ_a t + η]` when `t ∉ M` from
`Papers.«arxiv-2207.14767».IsAATTimer`. -/
theorem IsAATTimer.flow {M : Set ℕ} {T₀ η : ℝ} {τ_a : ℕ → ℝ}
    (h : IsAATTimer M T₀ η τ_a) {t : ℕ} (ht : t ∉ M) :
    τ_a (t + 1) ∈ Set.Icc (τ_a t) (τ_a t + η) :=
  h.2.2 t ht

private lemma exists_linear_timer (S : Set ℕ) {B α : ℝ} (hB : 0 ≤ B) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1)
    (hbound : ∀ t_a t_b : ℕ, t_a < t_b →
      (switchCount S t_a t_b : ℝ) ≤ B + α * ((t_b - t_a : ℕ) : ℝ)) :
    ∃ τ_f : ℕ → ℝ,
      (∀ t : ℕ, τ_f t ∈ Set.Icc 0 B) ∧
        (∀ t : ℕ, t ∈ S → τ_f (t + 1) = τ_f t + α - 1) ∧
        (∀ t : ℕ, t ∉ S → τ_f (t + 1) ∈ Set.Icc (τ_f t) (τ_f t + α)) := by
  let f : ℕ → ℝ := fun s ↦ (switchCount S 0 s : ℝ) - α * (s : ℝ)
  let hne : ∀ t : ℕ, (Finset.range (t + 1)).Nonempty :=
    fun t ↦ ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ t)⟩
  let n_f : ℕ → ℝ := fun t ↦ (Finset.range (t + 1)).inf' (hne t) f
  let τ_f : ℕ → ℝ := fun t ↦ B + n_f t - f t
  have hstep : ∀ t : ℕ, n_f (t + 1) = min (f (t + 1)) (n_f t) := by
    intro t
    refine le_antisymm ?_ ?_
    · exact le_min
        (Finset.inf'_le f (Finset.mem_range.mpr (Nat.lt_succ_self (t + 1))))
        ((Finset.le_inf'_iff _ _).mpr fun s hs ↦
          Finset.inf'_le f (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hs))))
    · refine (Finset.le_inf'_iff _ _).mpr fun s hs ↦ ?_
      rw [Finset.mem_range, Nat.lt_succ_iff] at hs
      rcases eq_or_lt_of_le hs with rfl | hlt
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (Finset.inf'_le f (Finset.mem_range.mpr hlt))
  refine ⟨τ_f, ?_, ?_, ?_⟩
  · intro t
    have hupper : τ_f t ≤ B := by
      have hle : n_f t ≤ f t := Finset.inf'_le f (Finset.mem_range.mpr (Nat.lt_succ_self t))
      dsimp only [τ_f]
      linarith
    have hlower : 0 ≤ τ_f t := by
      have hle_all : ∀ s ∈ Finset.range (t + 1), f t - B ≤ f s := by
        intro s hs
        rw [Finset.mem_range, Nat.lt_succ_iff] at hs
        rcases eq_or_lt_of_le hs with rfl | hst
        · linarith
        · have hadd := switchCount_add S (Nat.zero_le s) hs
          have hsub :
              (switchCount S s t : ℝ) =
                (switchCount S 0 t : ℝ) - (switchCount S 0 s : ℝ) := by
            have haddR : (switchCount S 0 s : ℝ) + (switchCount S s t : ℝ) =
                (switchCount S 0 t : ℝ) := by exact_mod_cast hadd
            linarith
          have hdiff : ((t - s : ℕ) : ℝ) = (t : ℝ) - (s : ℝ) := by
            rw [Nat.cast_sub hs]
          have hbd := hbound s t hst
          rw [hsub, hdiff] at hbd
          dsimp only [f]
          linarith
      have hinf : f t - B ≤ n_f t := (Finset.le_inf'_iff _ _).mpr hle_all
      dsimp only [τ_f]
      linarith
    exact ⟨hlower, hupper⟩
  · intro t ht
    have hsc : switchCount S 0 (t + 1) = switchCount S 0 t + 1 :=
      switchCount_succ_right_of_mem S (Nat.zero_le t) ht
    have hf_step : f (t + 1) = f t + 1 - α := by
      dsimp only [f]
      rw [hsc]
      push_cast
      ring
    have hn_le : n_f t ≤ f (t + 1) := by
      have hnt : n_f t ≤ f t := Finset.inf'_le f (Finset.mem_range.mpr (Nat.lt_succ_self t))
      linarith
    have hn_eq : n_f (t + 1) = n_f t := (hstep t).trans (min_eq_right hn_le)
    dsimp only [τ_f]
    rw [hn_eq, hf_step]
    ring
  · intro t ht
    have hsc : switchCount S 0 (t + 1) = switchCount S 0 t :=
      switchCount_succ_right_of_notMem S (Nat.zero_le t) ht
    have hf_step : f (t + 1) = f t - α := by
      dsimp only [f]
      rw [hsc]
      push_cast
      ring
    have hn_eq : n_f (t + 1) = min (f (t + 1)) (n_f t) := hstep t
    have hupper : τ_f (t + 1) ≤ τ_f t + α := by
      have hn_le : n_f (t + 1) ≤ n_f t := hn_eq ▸ min_le_right _ _
      dsimp only [τ_f]
      linarith
    have hlower : τ_f t ≤ τ_f (t + 1) := by
      have hnt : n_f t ≤ f t := Finset.inf'_le f (Finset.mem_range.mpr (Nat.lt_succ_self t))
      have h1 : n_f t - α ≤ f (t + 1) := by linarith
      have h2 : n_f t - α ≤ n_f t := by linarith
      have hn_ge : n_f t - α ≤ n_f (t + 1) := hn_eq ▸ le_min h1 h2
      dsimp only [τ_f]
      linarith
    exact ⟨hlower, hupper⟩

/-- Existence of a discrete ADT timer `τ_d : ℕ → [0, N₀]` under `Papers.«arxiv-2207.14767».HasADT`.
-/
theorem exists_adt_timer {T_m : Set ℕ} {N₀ τ : ℝ} (h : HasADT T_m N₀ τ) :
    ∃ τ_d : ℕ → ℝ, IsADTTimer T_m N₀ τ τ_d := by
  have hN0 : 0 ≤ N₀ := by linarith [h.1]
  have hτ : 0 < τ := lt_of_lt_of_le zero_lt_one h.2.1
  have hα0 : 0 ≤ 1 / τ := div_nonneg zero_le_one hτ.le
  have hα1 : 1 / τ ≤ 1 := (div_le_one hτ).mpr h.2.1
  have hbd : ∀ t_a t_b : ℕ, t_a < t_b →
      (switchCount T_m t_a t_b : ℝ) ≤ N₀ + (1 / τ) * ((t_b - t_a : ℕ) : ℝ) := by
    intro t_a t_b hlt
    simpa [one_div, mul_comm, div_eq_mul_inv] using h.2.2 t_a t_b hlt
  obtain ⟨τ_d, hmem, hjump, hflow⟩ := exists_linear_timer T_m hN0 hα0 hα1 hbd
  exact ⟨τ_d, hmem, hjump, hflow⟩

/-- Existence of a discrete AAT timer `τ_a : ℕ → [0, T₀]` under `Papers.«arxiv-2207.14767».HasAAT`.
-/
theorem exists_aat_timer {M : Set ℕ} {T₀ η : ℝ} (h : HasAAT M T₀ η) :
    ∃ τ_a : ℕ → ℝ, IsAATTimer M T₀ η τ_a := by
  have hbd : ∀ t_a t_b : ℕ, t_a < t_b →
      (switchCount M t_a t_b : ℝ) ≤ T₀ + η * ((t_b - t_a : ℕ) : ℝ) := by
    intro t_a t_b hlt
    rw [← activeDuration_eq_switchCount]
    exact h.2.2 t_a t_b hlt
  obtain ⟨τ_a, hmem, hjump, hflow⟩ := exists_linear_timer M h.1 h.2.1.1 h.2.1.2 hbd
  exact ⟨τ_a, hmem, hjump, hflow⟩

/-! ### Shifted trigger set -/

/-- One-step backward shift `{t | t + 1 ∈ T_m}` representing switch-trigger steps whose resulting
mode-detection phase begins at `t + 1 ∈ T_m`. -/
def shiftedTriggerSet (T_m : Set ℕ) : Set ℕ :=
  {t | t + 1 ∈ T_m}

/-- Definitional expansion of `Papers.«arxiv-2207.14767».shiftedTriggerSet`. -/
theorem shiftedTriggerSet_def (T_m : Set ℕ) :
    shiftedTriggerSet T_m = {t | t + 1 ∈ T_m} := rfl

/-- Membership in `Papers.«arxiv-2207.14767».shiftedTriggerSet T_m` at `t` is `t + 1 ∈ T_m`. -/
@[simp, grind =]
lemma mem_shiftedTriggerSet_iff (T_m : Set ℕ) (t : ℕ) :
    t ∈ shiftedTriggerSet T_m ↔ t + 1 ∈ T_m := Iff.rfl

/-- `Papers.«arxiv-2207.14767».switchCount` on `shiftedTriggerSet T_m` over `[t_a, t_b)` equals
`switchCount T_m (t_a + 1) (t_b + 1)`. -/
@[simp, grind =]
theorem switchCount_shiftedTriggerSet (T_m : Set ℕ) (t_a t_b : ℕ) :
    switchCount (shiftedTriggerSet T_m) t_a t_b = switchCount T_m (t_a + 1) (t_b + 1) := by
  classical
  simp_rw [switchCount_def]
  refine Finset.card_bij (fun t _ ↦ t + 1) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_Ico, mem_shiftedTriggerSet_iff] at ht ⊢
    exact ⟨⟨by omega, by omega⟩, ht.2⟩
  · intro x _ y _ hxy
    omega
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_Ico] at ht
    refine ⟨t - 1, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Ico, mem_shiftedTriggerSet_iff]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have heq : t - 1 + 1 = t := by omega
    rw [heq]
    exact ht.2

/-- The average dwell-time condition is preserved by `Papers.«arxiv-2207.14767».shiftedTriggerSet`.
-/
theorem shiftedTriggerSet_hasADT {T_m : Set ℕ} {N₀ τ : ℝ} (h : HasADT T_m N₀ τ) :
    HasADT (shiftedTriggerSet T_m) N₀ τ := by
  refine ⟨h.1, h.2.1, fun t_a t_b hlt ↦ ?_⟩
  rw [switchCount_shiftedTriggerSet]
  have hbd := h.2.2 (t_a + 1) (t_b + 1) (by omega)
  simpa [Nat.succ_sub_succ_eq_sub] using hbd

/-! ### Counterexamples to errata and alternating schedule witness -/

/-- Counterexample showing that under `HasADT` and `HasAAT` on a genuine periodic alternating
schedule with `N₀ = 1` and `T₀ = 2`, no AAT timer can take values in `[0, N₀]`. -/
theorem aatTimer_range_N0_counterexample :
    let isMD : ℕ → Bool := fun t ↦ decide (t % 10 < 2)
    let t_m : ℕ → ℕ := fun i ↦ 10 * i
    let t_s : ℕ → ℕ := fun i ↦ 10 * i + 2
    let σ : ℕ → Fin 2 := fun t ↦ Fin.ofNat 2 (t / 10)
    let N₀ : ℝ := 1
    let τ : ℝ := 5
    let T₀ : ℝ := 2
    let η : ℝ := 1 / 4
    IsAlternatingSchedule t_m t_s ∧
      mdPhaseSet isMD = ⋃ i, Set.Ico (t_m i) (t_s i) ∧
      HasNoMDModeSwitch σ isMD ∧
      HasADT (mdStartSet isMD) N₀ τ ∧
      HasAAT (mdPhaseSet isMD) T₀ η ∧
      ¬ ∃ τ_a : ℕ → ℝ,
        (∀ t : ℕ, τ_a t ∈ Set.Icc 0 N₀) ∧
        (∀ t ∈ mdPhaseSet isMD, τ_a (t + 1) = τ_a t + η - 1) ∧
        (∀ t ∉ mdPhaseSet isMD, τ_a (t + 1) ∈ Set.Icc (τ_a t) (τ_a t + η)) := by
  dsimp only
  have hsched : IsAlternatingSchedule (fun i ↦ 10 * i) (fun i ↦ 10 * i + 2) :=
    ⟨rfl, fun i ↦ by dsimp only; omega, fun i ↦ by dsimp only; omega⟩
  have hphase : mdPhaseSet (fun t ↦ decide (t % 10 < 2)) =
      ⋃ i : ℕ, Set.Ico (10 * i) (10 * i + 2) := by
    ext t
    simp only [mem_mdPhaseSet_iff, decide_eq_true_eq, Set.mem_iUnion, Set.mem_Ico]
    constructor
    · intro ht
      exact ⟨t / 10, by omega, by omega⟩
    · rintro ⟨i, hi1, hi2⟩
      omega
  have hstart : mdStartSet (fun t ↦ decide (t % 10 < 2)) = Set.range (fun i ↦ 10 * i) :=
    hsched.mdStartSet_eq_range_of_phase_eq hphase
  have hnomd : HasNoMDModeSwitch (fun t ↦ Fin.ofNat 2 (t / 10)) (fun t ↦ decide (t % 10 < 2)) := by
    intro t ht0 ht1
    simp only [decide_eq_true_eq] at ht0 ht1
    have hdiv : (t + 1) / 10 = t / 10 := by omega
    dsimp only
    rw [hdiv]
  have hadt : HasADT (mdStartSet (fun t ↦ decide (t % 10 < 2))) 1 5 := by
    refine ⟨le_rfl, by norm_num, fun t_a t_b hlt ↦ ?_⟩
    rw [hstart]
    have hset : Set.range (fun i : ℕ ↦ 10 * i) = {t : ℕ | ∃ k : ℕ, t = 10 * k} := by
      ext t
      simp [eq_comm]
    rw [hset]
    have hmul := switchCount_mul_le 10 (by omega) t_a t_b hlt.le
    have hpos : (0 : ℝ) ≤ ((t_b - t_a : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have haat : HasAAT (mdPhaseSet (fun t ↦ decide (t % 10 < 2))) 2 (1 / 4) := by
    refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, fun t_a t_b hlt ↦ ?_⟩
    have hset : mdPhaseSet (fun t ↦ decide (t % 10 < 2)) = {t : ℕ | t % 10 < 2} := by
      ext t
      simp
    rw [hset]
    have hmod := activeDuration_mod_lt_le 10 2 (by omega) (by omega) t_a t_b hlt.le
    have hpos : (0 : ℝ) ≤ ((t_b - t_a : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  refine ⟨hsched, hphase, hnomd, hadt, haat, ?_⟩
  rintro ⟨τ_a, hmem, hjump, _⟩
  have h0 : τ_a 0 ≤ 1 := (hmem 0).2
  have h2 : 0 ≤ τ_a 2 := (hmem 2).1
  have hj0 : τ_a 1 = τ_a 0 + (1 / 4 : ℝ) - 1 := hjump 0 (by simp)
  have hj1 : τ_a 2 = τ_a 1 + (1 / 4 : ℝ) - 1 := hjump 1 (by simp)
  linarith

/-- Counterexample showing that if the dwell-time bound `1 ≤ τ` is weakened to `0 < τ`
(`Papers.«arxiv-2207.14767».HasADTRaw`), no `Papers.«arxiv-2207.14767».IsADTTimer` need exist even
on a genuine
alternating schedule satisfying `HasNoMDModeSwitch` and `HasAAT`. -/
theorem adtTimer_tau_lt_one_counterexample :
    let isMD : ℕ → Bool := fun t ↦ decide (t % 2 = 0)
    let t_m : ℕ → ℕ := fun i ↦ 2 * i
    let t_s : ℕ → ℕ := fun i ↦ 2 * i + 1
    let σ : ℕ → Fin 2 := fun t ↦ Fin.ofNat 2 (t / 2)
    let T_m : Set ℕ := {t | ∃ k : ℕ, t = 2 * k}
    let N₀ : ℝ := 1
    let τ : ℝ := 1 / 2
    IsAlternatingSchedule t_m t_s ∧
      mdPhaseSet isMD = ⋃ i, Set.Ico (t_m i) (t_s i) ∧
      mdStartSet isMD = T_m ∧
      HasNoMDModeSwitch σ isMD ∧
      HasADTRaw T_m N₀ τ ∧
      HasAAT (mdPhaseSet isMD) 1 (1 / 2) ∧
      ¬ ∃ τ_d : ℕ → ℝ, IsADTTimer T_m N₀ τ τ_d := by
  dsimp only
  have hsched : IsAlternatingSchedule (fun i ↦ 2 * i) (fun i ↦ 2 * i + 1) :=
    ⟨rfl, fun i ↦ by dsimp only; omega, fun i ↦ by dsimp only; omega⟩
  have hphase : mdPhaseSet (fun t ↦ decide (t % 2 = 0)) =
      ⋃ i : ℕ, Set.Ico (2 * i) (2 * i + 1) := by
    ext t
    simp only [mem_mdPhaseSet_iff, decide_eq_true_eq, Set.mem_iUnion, Set.mem_Ico]
    constructor
    · intro ht
      exact ⟨t / 2, by omega, by omega⟩
    · rintro ⟨i, hi1, hi2⟩
      omega
  have hstart : mdStartSet (fun t ↦ decide (t % 2 = 0)) = {t | ∃ k : ℕ, t = 2 * k} := by
    rw [hsched.mdStartSet_eq_range_of_phase_eq hphase]
    ext t
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, rfl⟩
  have hnomd : HasNoMDModeSwitch (fun t ↦ Fin.ofNat 2 (t / 2)) (fun t ↦ decide (t % 2 = 0)) := by
    intro t ht0 ht1
    simp only [decide_eq_true_eq] at ht0 ht1
    omega
  have hadtraw : HasADTRaw {t | ∃ k : ℕ, t = 2 * k} 1 (1 / 2) := by
    refine ⟨le_rfl, by norm_num, fun t_a t_b hlt ↦ ?_⟩
    have hle : (switchCount {t | ∃ k : ℕ, t = 2 * k} t_a t_b : ℝ) ≤
        ((t_b - t_a : ℕ) : ℝ) := by
      exact_mod_cast switchCount_le_sub {t | ∃ k : ℕ, t = 2 * k} t_a t_b
    have hpos : (0 : ℝ) ≤ ((t_b - t_a : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have haat : HasAAT (mdPhaseSet (fun t ↦ decide (t % 2 = 0))) 1 (1 / 2) := by
    refine ⟨zero_le_one, ⟨by norm_num, by norm_num⟩, fun t_a t_b hlt ↦ ?_⟩
    have hset : mdPhaseSet (fun t ↦ decide (t % 2 = 0)) = {t : ℕ | t % 2 < 1} := by
      ext t
      simp [Nat.lt_one_iff]
    rw [hset]
    simpa using activeDuration_mod_lt_le 2 1 (by omega) (by omega) t_a t_b hlt.le
  refine ⟨hsched, hphase, hstart, hnomd, hadtraw, haat, ?_⟩
  rintro ⟨τ_d, hmem, hjump, hflow⟩
  have h0 : 0 ≤ τ_d 0 := (hmem 0).1
  have h3 : τ_d 3 ≤ 1 := (hmem 3).2
  have hj0 : τ_d 1 = τ_d 0 + 1 / (1 / 2 : ℝ) - 1 := hjump 0 ⟨0, rfl⟩
  have hf1 : τ_d 1 ≤ τ_d 2 := (hflow 1 (fun ⟨k, hk⟩ ↦ by omega)).1
  have hj2 : τ_d 3 = τ_d 2 + 1 / (1 / 2 : ℝ) - 1 := hjump 2 ⟨1, rfl⟩
  linarith

/-- Non-vacuity witness: the periodic alternating schedule `t % 5 < 2` satisfies
`IsAlternatingSchedule`, `HasNoMDModeSwitch`, `HasADT`, and `HasAAT`, and admits both discrete
ADT and AAT timers. -/
theorem exists_alternating_adt_aat_witness :
    ∃ (isMD : ℕ → Bool) (t_m t_s : ℕ → ℕ) (σ : ℕ → Fin 2) (N₀ τ T₀ η : ℝ),
      IsAlternatingSchedule t_m t_s ∧
        mdPhaseSet isMD = ⋃ i, Set.Ico (t_m i) (t_s i) ∧
        mdStartSet isMD = Set.range t_m ∧
        stabStartSet isMD = Set.range t_s ∧
        HasNoMDModeSwitch σ isMD ∧
        HasADT (mdStartSet isMD) N₀ τ ∧
        HasAAT (mdPhaseSet isMD) T₀ η ∧
        (∃ τ_d : ℕ → ℝ, IsADTTimer (mdStartSet isMD) N₀ τ τ_d) ∧
        (∃ τ_a : ℕ → ℝ, IsAATTimer (mdPhaseSet isMD) T₀ η τ_a) := by
  let isMD : ℕ → Bool := fun t ↦ decide (t % 5 < 2)
  let t_m : ℕ → ℕ := fun i ↦ 5 * i
  let t_s : ℕ → ℕ := fun i ↦ 5 * i + 2
  let σ : ℕ → Fin 2 := fun t ↦ Fin.ofNat 2 (t / 5)
  have hsched : IsAlternatingSchedule t_m t_s :=
    ⟨rfl, fun i ↦ by dsimp only [t_m, t_s]; omega, fun i ↦ by dsimp only [t_m, t_s]; omega⟩
  have hphase : mdPhaseSet isMD = ⋃ i : ℕ, Set.Ico (t_m i) (t_s i) := by
    ext t
    simp only [isMD, t_m, t_s, mem_mdPhaseSet_iff, decide_eq_true_eq, Set.mem_iUnion, Set.mem_Ico]
    constructor
    · intro ht
      exact ⟨t / 5, by omega, by omega⟩
    · rintro ⟨i, hi1, hi2⟩
      omega
  have hstart : mdStartSet isMD = Set.range t_m := hsched.mdStartSet_eq_range_of_phase_eq hphase
  have hstab : stabStartSet isMD = Set.range t_s := hsched.stabStartSet_eq_range_of_phase_eq hphase
  have hnomd : HasNoMDModeSwitch σ isMD := by
    intro t ht0 ht1
    simp only [isMD, decide_eq_true_eq] at ht0 ht1
    have hdiv : (t + 1) / 5 = t / 5 := by omega
    dsimp only [σ]
    rw [hdiv]
  have hadt : HasADT (mdStartSet isMD) 1 5 := by
    refine ⟨le_rfl, by norm_num, fun t_a t_b hlt ↦ ?_⟩
    rw [hstart]
    have hset : Set.range t_m = {t : ℕ | ∃ k : ℕ, t = 5 * k} := by
      ext t
      simp [t_m, eq_comm]
    rw [hset]
    simpa using switchCount_mul_le 5 (by omega) t_a t_b hlt.le
  have haat : HasAAT (mdPhaseSet isMD) 2 (2 / 5) := by
    refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, fun t_a t_b hlt ↦ ?_⟩
    have hset : mdPhaseSet isMD = {t : ℕ | t % 5 < 2} := by
      ext t
      simp [isMD]
    rw [hset]
    simpa using activeDuration_mod_lt_le 5 2 (by omega) (by omega) t_a t_b hlt.le
  exact ⟨isMD, t_m, t_s, σ, 1, 5, 2, 2 / 5, hsched, hphase, hstart, hstab, hnomd,
    hadt, haat, exists_adt_timer hadt, exists_aat_timer haat⟩

end Papers.arxiv_2207_14767
