module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nodari Vakhania, "On Preemptive Scheduling
   of Unrelated Machines Using Linear Programming", arXiv:2205.02351,
   https://arxiv.org/abs/2205.02351. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Half-Open Interval Packing and Coalescing

This module provides elementary packing, zero-idle covering, clipping, and endpoint-coalescing
lemmas for finite lists of pairwise-disjoint half-open real intervals `[start, stop)`. These
lemmas underpin the schedule feasibility, no-split (`Set.OrdConnected`), preemption-count,
and makespan lower-bound proofs in the formalization of `arXiv:2205.02351`.

## Main definitions

* `Papers.«arxiv-2205.02351».IntervalListDisjoint`: pairwise disjointness of a list of
  positive-length half-open intervals.
* `Papers.«arxiv-2205.02351».intervalListDuration`, `intervalListUnion`: total length and
  union of a list of half-open intervals.
* `Papers.«arxiv-2205.02351».clipIntervals`: restriction of intervals to a subinterval `[A, B)`.
* `Papers.«arxiv-2205.02351».coalesceIntervals`: sorting and merging touching intervals into
  maximal strictly separated components.

## Main results

* `interval_pack_sum_le`: pairwise-disjoint intervals in `[A, B]` have total duration `≤ B - A`.
* `interval_pack_covers_of_sum_eq`: attaining duration `B - A` forces the union to equal `[A, B)`.
* `intervalListDuration_clip_add`: additivity of clipped duration across a cut point `T`.
* `ordConnected_intervalListUnion_iff`, `exists_eq_Ico_of_ordConnected`: equivalence between
  order-connectedness of the union and having at most one coalesced interval.
-/

public section

namespace Papers.arxiv_2205_02351

/-- Two half-open intervals `[s₁, e₁)` and `[s₂, e₂)` with `s₁ < e₁` and `s₂ < e₂` are disjoint
iff one ends no later than the other starts. -/
theorem disjoint_Ico_iff {s₁ e₁ s₂ e₂ : ℝ} (h₁ : s₁ < e₁) (h₂ : s₂ < e₂) :
    Disjoint (Set.Ico s₁ e₁) (Set.Ico s₂ e₂) ↔ e₁ ≤ s₂ ∨ e₂ ≤ s₁ := by
  rw [Set.disjoint_iff]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    obtain ⟨h12, h21⟩ := h'
    have hx : max s₁ s₂ ∈ Set.Ico s₁ e₁ ∩ Set.Ico s₂ e₂ :=
      ⟨⟨le_max_left _ _, max_lt h₁ h12⟩, ⟨le_max_right _ _, max_lt h21 h₂⟩⟩
    exact h hx
  · intro h x ⟨⟨hs₁, he₁⟩, ⟨hs₂, he₂⟩⟩
    rcases h with h12 | h21 <;> linarith

/-- Pairwise disjointness of a list of positive-length half-open real intervals `(start, stop)`. -/
def IntervalListDisjoint (L : List (ℝ × ℝ)) : Prop :=
  (∀ p ∈ L, p.1 < p.2) ∧
  ∀ i j : Fin L.length, i ≠ j →
    Disjoint (Set.Ico (L[i]).1 (L[i]).2) (Set.Ico (L[j]).1 (L[j]).2)

/-- Total duration of a list of `(start, stop)` intervals. -/
def intervalListDuration (L : List (ℝ × ℝ)) : ℝ :=
  (L.map fun p => p.2 - p.1).sum

/-- Union of half-open intervals in a list. -/
def intervalListUnion (L : List (ℝ × ℝ)) : Set ℝ :=
  ⋃ p ∈ L, Set.Ico p.1 p.2

theorem mem_intervalListUnion_iff {L : List (ℝ × ℝ)} {x : ℝ} :
    x ∈ intervalListUnion L ↔ ∃ p ∈ L, x ∈ Set.Ico p.1 p.2 := by
  simp only [intervalListUnion, Set.mem_iUnion, exists_prop]

@[simp]
theorem intervalListDuration_nil : intervalListDuration [] = 0 := by
  simp [intervalListDuration]

@[simp]
theorem intervalListDuration_cons (p : ℝ × ℝ) (L : List (ℝ × ℝ)) :
    intervalListDuration (p :: L) = (p.2 - p.1) + intervalListDuration L := by
  simp [intervalListDuration]

@[simp]
theorem intervalListDuration_append (L₁ L₂ : List (ℝ × ℝ)) :
    intervalListDuration (L₁ ++ L₂) = intervalListDuration L₁ + intervalListDuration L₂ := by
  simp [intervalListDuration]

theorem intervalListDuration_nonneg {L : List (ℝ × ℝ)} (hL : ∀ p ∈ L, p.1 < p.2) :
    0 ≤ intervalListDuration L := by
  induction L with
  | nil => simp
  | cons p tl ih =>
    simp only [intervalListDuration_cons]
    have hp : 0 ≤ p.2 - p.1 := by linarith [hL p List.mem_cons_self]
    have htl : 0 ≤ intervalListDuration tl := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    linarith

theorem intervalListDuration_perm {L₁ L₂ : List (ℝ × ℝ)} (h : L₁.Perm L₂) :
    intervalListDuration L₁ = intervalListDuration L₂ := by
  induction h with
  | nil => rfl
  | cons p _ ih => simp only [intervalListDuration_cons, ih]
  | swap p q _ => simp only [intervalListDuration_cons]; linarith
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem intervalListUnion_perm {L₁ L₂ : List (ℝ × ℝ)} (h : L₁.Perm L₂) :
    intervalListUnion L₁ = intervalListUnion L₂ := by
  ext x
  simp only [intervalListUnion, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨p, hp, hx⟩ => ⟨p, h.subset hp, hx⟩, fun ⟨p, hp, hx⟩ => ⟨p, h.symm.subset hp, hx⟩⟩

@[simp]
theorem intervalListDisjoint_nil : IntervalListDisjoint [] :=
  ⟨by simp, fun i => Fin.elim0 i⟩

theorem intervalListDisjoint_cons_iff {p : ℝ × ℝ} {L : List (ℝ × ℝ)} :
    IntervalListDisjoint (p :: L) ↔
      p.1 < p.2 ∧ (∀ q ∈ L, Disjoint (Set.Ico p.1 p.2) (Set.Ico q.1 q.2)) ∧
      IntervalListDisjoint L := by
  constructor
  · rintro ⟨hlt, hdisj⟩
    refine ⟨hlt p List.mem_cons_self, fun q hq => ?_,
      fun r hr => hlt r (List.mem_cons_of_mem _ hr), fun i j hij => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
      exact hdisj ⟨0, by simp⟩ ⟨k + 1, by simp [hk]⟩ (by simp [Fin.ext_iff])
    · exact hdisj i.succ j.succ fun h => hij (Fin.succ_inj.mp h)
  · rintro ⟨hp, hpL, hltL, hdisjL⟩
    refine ⟨fun q hq => ?_, fun i j hij => ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact hp
      · exact hltL q hq'
    · induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j' => exact hpL L[j'] (List.getElem_mem _)
      | succ i' =>
        induction j using Fin.cases with
        | zero => exact (hpL L[i'] (List.getElem_mem _)).symm
        | succ j' => exact hdisjL i' j' fun h => hij (congrArg Fin.succ h)

theorem intervalListDisjoint_perm {L₁ L₂ : List (ℝ × ℝ)} (h : L₁.Perm L₂)
    (h₁ : IntervalListDisjoint L₁) : IntervalListDisjoint L₂ := by
  induction h with
  | nil => exact h₁
  | cons x hperm ih =>
    rw [intervalListDisjoint_cons_iff] at h₁ ⊢
    exact ⟨h₁.1, fun q hq => h₁.2.1 q (hperm.symm.subset hq), ih h₁.2.2⟩
  | swap x y l =>
    rw [intervalListDisjoint_cons_iff, intervalListDisjoint_cons_iff] at h₁ ⊢
    refine ⟨h₁.2.2.1, fun q hq => ?_, h₁.1, fun q hq => h₁.2.1 q (List.mem_cons_of_mem _ hq),
      h₁.2.2.2.2⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact (h₁.2.1 x List.mem_cons_self).symm
    · exact h₁.2.2.2.1 q hq'
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ h₁)

private lemma exists_min_start {L : List (ℝ × ℝ)} (hne : L ≠ []) :
    ∃ p ∈ L, ∀ q ∈ L, p.1 ≤ q.1 := by
  induction L with
  | nil => exact absurd rfl hne
  | cons a tl ih =>
    rcases eq_or_ne tl [] with rfl | htl
    · exact ⟨a, List.mem_cons_self, fun q hq => by simp_all⟩
    · obtain ⟨b, hb, hmin⟩ := ih htl
      by_cases hab : a.1 ≤ b.1
      · refine ⟨a, List.mem_cons_self, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact le_rfl
        · exact hab.trans (hmin q hq')
      · refine ⟨b, List.mem_cons_of_mem _ hb, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · linarith
        · exact hmin q hq'

/-- **Interval packing lemma**: pairwise-disjoint half-open intervals inside `[A, B]` have total
duration at most `B - A`. -/
theorem interval_pack_sum_le {L : List (ℝ × ℝ)} {A B : ℝ} (hAB : A ≤ B)
    (hdisj : IntervalListDisjoint L) (hsub : ∀ p ∈ L, A ≤ p.1 ∧ p.2 ≤ B) :
    intervalListDuration L ≤ B - A := by
  classical
  induction hn : L.length generalizing L A with
  | zero =>
    have hnil : L = [] := List.eq_nil_of_length_eq_zero hn
    subst hnil
    simp only [intervalListDuration_nil]
    linarith
  | succ n ih =>
    have hne : L ≠ [] := by intro h; simp [h] at hn
    obtain ⟨p, hp, hmin⟩ := exists_min_start hne
    have hperm : L.Perm (p :: L.erase p) := List.perm_cons_erase hp
    have hdisj' := intervalListDisjoint_perm hperm hdisj
    rw [intervalListDisjoint_cons_iff] at hdisj'
    obtain ⟨hp_lt, hpL', hdisjL'⟩ := hdisj'
    have hlen : (L.erase p).length = n := by
      have := hperm.length_eq
      simp only [List.length_cons] at this
      omega
    have hAp : A ≤ p.1 := (hsub p hp).1
    have hpB : p.2 ≤ B := (hsub p hp).2
    have hsub' : ∀ q ∈ L.erase p, p.2 ≤ q.1 ∧ q.2 ≤ B := by
      intro q hq
      have hqL : q ∈ L := hperm.symm.subset (List.mem_cons_of_mem _ hq)
      have hq_lt : q.1 < q.2 := hdisjL'.1 q hq
      have hminq : p.1 ≤ q.1 := hmin q hqL
      have hdisjq := (disjoint_Ico_iff hp_lt hq_lt).mp (hpL' q hq)
      refine ⟨?_, (hsub q hqL).2⟩
      rcases hdisjq with h1 | h2
      · exact h1
      · linarith
    have hrec := ih hpB hdisjL' hsub' hlen
    rw [intervalListDuration_perm hperm, intervalListDuration_cons]
    linarith

/-- **Zero-idle covering lemma**: if pairwise-disjoint half-open intervals inside `[A, B]` have
total duration equal to `B - A`, their union is all of `[A, B)`. -/
theorem interval_pack_covers_of_sum_eq {L : List (ℝ × ℝ)} {A B : ℝ} (hAB : A ≤ B)
    (hdisj : IntervalListDisjoint L) (hsub : ∀ p ∈ L, A ≤ p.1 ∧ p.2 ≤ B)
    (heq : intervalListDuration L = B - A) :
    intervalListUnion L = Set.Ico A B := by
  classical
  induction hn : L.length generalizing L A with
  | zero =>
    have hnil : L = [] := List.eq_nil_of_length_eq_zero hn
    subst hnil
    simp only [intervalListDuration_nil] at heq
    have hABeq : A = B := by linarith
    subst hABeq
    simp [intervalListUnion]
  | succ n ih =>
    have hne : L ≠ [] := by intro h; simp [h] at hn
    obtain ⟨p, hp, hmin⟩ := exists_min_start hne
    have hperm : L.Perm (p :: L.erase p) := List.perm_cons_erase hp
    have hdisj' := intervalListDisjoint_perm hperm hdisj
    rw [intervalListDisjoint_cons_iff] at hdisj'
    obtain ⟨hp_lt, hpL', hdisjL'⟩ := hdisj'
    have hlen : (L.erase p).length = n := by
      have := hperm.length_eq
      simp only [List.length_cons] at this
      omega
    have hAp : A ≤ p.1 := (hsub p hp).1
    have hpB : p.2 ≤ B := (hsub p hp).2
    have hsub' : ∀ q ∈ L.erase p, p.2 ≤ q.1 ∧ q.2 ≤ B := by
      intro q hq
      have hqL : q ∈ L := hperm.symm.subset (List.mem_cons_of_mem _ hq)
      have hq_lt : q.1 < q.2 := hdisjL'.1 q hq
      have hminq : p.1 ≤ q.1 := hmin q hqL
      have hdisjq := (disjoint_Ico_iff hp_lt hq_lt).mp (hpL' q hq)
      refine ⟨?_, (hsub q hqL).2⟩
      rcases hdisjq with h1 | h2
      · exact h1
      · linarith
    have hrec_le := interval_pack_sum_le hpB hdisjL' hsub'
    rw [intervalListDuration_perm hperm, intervalListDuration_cons] at heq
    have hpA : p.1 = A := by linarith
    have hrec_eq : intervalListDuration (L.erase p) = B - p.2 := by linarith
    have hcov := ih hpB hdisjL' hsub' hrec_eq hlen
    rw [intervalListUnion_perm hperm]
    ext x
    simp only [intervalListUnion, List.mem_cons, Set.mem_iUnion, exists_prop,
      exists_eq_or_imp, Set.mem_Ico]
    constructor
    · rintro (⟨hx1, hx2⟩ | ⟨q, hq, hx1, hx2⟩)
      · exact ⟨by linarith, by linarith⟩
      · have hmem : x ∈ intervalListUnion (L.erase p) :=
          Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hq, hx1, hx2⟩⟩
        rw [hcov] at hmem
        exact ⟨by linarith [hmem.1], hmem.2⟩
    · rintro ⟨hxA, hxB⟩
      by_cases hxp : x < p.2
      · exact Or.inl ⟨by linarith, hxp⟩
      · push Not at hxp
        have hmem : x ∈ Set.Ico p.2 B := ⟨hxp, hxB⟩
        rw [← hcov] at hmem
        simp only [intervalListUnion, Set.mem_iUnion, exists_prop] at hmem
        exact Or.inr hmem

/-- Clip a list of intervals to `[A, B)`, dropping empty intersections. -/
noncomputable def clipIntervals (A B : ℝ) (L : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  L.filterMap fun p =>
    let s := max p.1 A
    let e := min p.2 B
    if s < e then some (s, e) else none

@[simp]
theorem clipIntervals_nil (A B : ℝ) : clipIntervals A B [] = [] := by
  simp [clipIntervals]

theorem clipIntervals_cons (A B : ℝ) (p : ℝ × ℝ) (tl : List (ℝ × ℝ)) :
    clipIntervals A B (p :: tl) =
      if max p.1 A < min p.2 B then (max p.1 A, min p.2 B) :: clipIntervals A B tl
      else clipIntervals A B tl := by
  unfold clipIntervals
  simp only [List.filterMap_cons]
  split_ifs <;> rfl

theorem clipIntervals_append (A B : ℝ) (L₁ L₂ : List (ℝ × ℝ)) :
    clipIntervals A B (L₁ ++ L₂) = clipIntervals A B L₁ ++ clipIntervals A B L₂ := by
  unfold clipIntervals
  exact List.filterMap_append

theorem clipIntervals_perm {A B : ℝ} {L₁ L₂ : List (ℝ × ℝ)} (h : L₁.Perm L₂) :
    (clipIntervals A B L₁).Perm (clipIntervals A B L₂) := by
  unfold clipIntervals
  exact h.filterMap _

theorem mem_clipIntervals_iff {A B : ℝ} {L : List (ℝ × ℝ)} {p : ℝ × ℝ} :
    p ∈ clipIntervals A B L ↔
      ∃ q ∈ L, max q.1 A < min q.2 B ∧ (max q.1 A, min q.2 B) = p := by
  unfold clipIntervals
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨q, hq, h⟩
    split_ifs at h with hlt
    injection h with hp
    exact ⟨q, hq, hlt, hp⟩
  · rintro ⟨q, hq, hlt, rfl⟩
    exact ⟨q, hq, by simp [hlt]⟩

theorem intervalListDisjoint_clip {A B : ℝ} {L : List (ℝ × ℝ)}
    (hdisj : IntervalListDisjoint L) : IntervalListDisjoint (clipIntervals A B L) := by
  induction L with
  | nil => exact ⟨by simp [clipIntervals], fun i => Fin.elim0 i⟩
  | cons p tl ih =>
    rw [intervalListDisjoint_cons_iff] at hdisj
    obtain ⟨hp_lt, hp_tl, htl⟩ := hdisj
    simp only [clipIntervals, List.filterMap_cons]
    split_ifs with hse
    · rw [intervalListDisjoint_cons_iff]
      refine ⟨hse, fun q hq => ?_, ih htl⟩
      simp only [List.mem_filterMap] at hq
      obtain ⟨r, hr, hreq⟩ := hq
      split_ifs at hreq with hre
      injection hreq with hq_eq
      subst hq_eq
      refine (hp_tl r hr).mono ?_ ?_
      · intro x hx
        exact ⟨(le_max_left _ _).trans hx.1, hx.2.trans_le (min_le_left _ _)⟩
      · intro x hx
        exact ⟨(le_max_left _ _).trans hx.1, hx.2.trans_le (min_le_left _ _)⟩
    · exact ih htl

theorem clipIntervals_subset {A B : ℝ} {L : List (ℝ × ℝ)} :
    ∀ p ∈ clipIntervals A B L, A ≤ p.1 ∧ p.2 ≤ B := by
  intro p hp
  simp only [clipIntervals, List.mem_filterMap] at hp
  obtain ⟨r, _, hreq⟩ := hp
  split_ifs at hreq with hre
  injection hreq with hp_eq
  subst hp_eq
  exact ⟨le_max_right _ _, min_le_right _ _⟩

/-- Splitting total duration at a cut time `T` when all intervals lie in `[A, B]`. -/
theorem intervalListDuration_clip_add {A T B : ℝ} {L : List (ℝ × ℝ)}
    (hsub : ∀ p ∈ L, A ≤ p.1 ∧ p.2 ≤ B)
    (hlt : ∀ p ∈ L, p.1 < p.2) :
    intervalListDuration (clipIntervals A T L) + intervalListDuration (clipIntervals T B L) =
      intervalListDuration L := by
  induction L with
  | nil => simp [clipIntervals]
  | cons p tl ih =>
    have hA : A ≤ p.1 := (hsub p List.mem_cons_self).1
    have hB : p.2 ≤ B := (hsub p List.mem_cons_self).2
    have hp : p.1 < p.2 := hlt p List.mem_cons_self
    have hrec := ih (fun q hq => hsub q (List.mem_cons_of_mem _ hq))
      (fun q hq => hlt q (List.mem_cons_of_mem _ hq))
    have hmaxA : max p.1 A = p.1 := max_eq_left hA
    have hminB : min p.2 B = p.2 := min_eq_left hB
    have hstep1 : intervalListDuration (clipIntervals A T (p :: tl)) =
        (if max p.1 A < min p.2 T then min p.2 T - max p.1 A else 0) +
          intervalListDuration (clipIntervals A T tl) := by
      simp only [clipIntervals, List.filterMap_cons]
      split_ifs <;> simp
    have hstep2 : intervalListDuration (clipIntervals T B (p :: tl)) =
        (if max p.1 T < min p.2 B then min p.2 B - max p.1 T else 0) +
          intervalListDuration (clipIntervals T B tl) := by
      simp only [clipIntervals, List.filterMap_cons]
      split_ifs <;> simp
    rw [hstep1, hstep2, intervalListDuration_cons, hmaxA, hminB]
    by_cases h1 : p.2 ≤ T
    · have hnot2 : ¬ max p.1 T < p.2 := by push Not; exact h1.trans (le_max_right _ _)
      simp only [min_eq_left h1, hp, hnot2, ↓reduceIte]
      linarith
    · push Not at h1
      by_cases h2 : p.1 < T
      · simp only [min_eq_right h1.le, max_eq_right h2.le, h2, h1, ↓reduceIte]
        linarith
      · push Not at h2
        have hnot1 : ¬ p.1 < min p.2 T := by push Not; exact (min_le_right _ _).trans h2
        simp only [max_eq_left h2, hnot1, hp, ↓reduceIte]
        linarith

/-- Merge adjacent touching sorted intervals `(s₁, e₁)` and `(s₂, e₂)` when `e₁ = s₂`. -/
noncomputable def mergeTouching : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | [p] => [p]
  | p :: q :: rest =>
    if p.2 = q.1 then
      mergeTouching ((p.1, q.2) :: rest)
    else
      p :: mergeTouching (q :: rest)
termination_by L => L.length

/-- Coalesce a list of pairwise-disjoint half-open intervals by sorting by start time and
merging touching endpoints. -/
noncomputable def coalesceIntervals (L : List (ℝ × ℝ)) : List (ℝ × ℝ) := by
  classical
  exact mergeTouching (L.mergeSort fun a b => decide (a.1 ≤ b.1))

private def IsOrderedIntervals : List (ℝ × ℝ) → Prop
  | [] => True
  | [p] => p.1 < p.2
  | p :: q :: rest => p.1 < p.2 ∧ p.2 ≤ q.1 ∧ IsOrderedIntervals (q :: rest)

private def IsStrictlySeparated : List (ℝ × ℝ) → Prop
  | [] => True
  | [p] => p.1 < p.2
  | p :: q :: rest => p.1 < p.2 ∧ p.2 < q.1 ∧ IsStrictlySeparated (q :: rest)

private lemma isOrderedIntervals_of_sorted_disjoint {L : List (ℝ × ℝ)}
    (hdisj : IntervalListDisjoint L) (hpair : L.Pairwise fun a b => a.1 ≤ b.1) :
    IsOrderedIntervals L := by
  induction L with
  | nil => trivial
  | cons p tl ih =>
    rw [intervalListDisjoint_cons_iff] at hdisj
    rw [List.pairwise_cons] at hpair
    cases tl with
    | nil => exact hdisj.1
    | cons q rest =>
      refine ⟨hdisj.1, ?_, ih hdisj.2.2 hpair.2⟩
      have hpq_le : p.1 ≤ q.1 := hpair.1 q List.mem_cons_self
      have hq_lt : q.1 < q.2 := hdisj.2.2.1 q List.mem_cons_self
      have hdisj_pq := (disjoint_Ico_iff hdisj.1 hq_lt).mp (hdisj.2.1 q List.mem_cons_self)
      rcases hdisj_pq with h1 | h2
      · exact h1
      · linarith

private lemma isOrderedIntervals_merge_head {p q : ℝ × ℝ} {rest : List (ℝ × ℝ)}
    (hord : IsOrderedIntervals (p :: q :: rest)) :
    p.1 < p.2 ∧ p.2 ≤ q.1 ∧ q.1 < q.2 ∧ IsOrderedIntervals (q :: rest) ∧
    IsOrderedIntervals ((p.1, q.2) :: rest) := by
  obtain ⟨hp, hpq, htail⟩ := hord
  cases rest with
  | nil =>
    have hq : q.1 < q.2 := htail
    exact ⟨hp, hpq, hq, htail, by dsimp [IsOrderedIntervals]; linarith⟩
  | cons r rs =>
    have hq : q.1 < q.2 := htail.1
    exact ⟨hp, hpq, hq, htail, ⟨by dsimp; linarith, htail.2.1, htail.2.2⟩⟩

private lemma mergeTouching_union {L : List (ℝ × ℝ)} (hord : IsOrderedIntervals L) :
    intervalListUnion (mergeTouching L) = intervalListUnion L := by
  match L with
  | [] => simp [mergeTouching]
  | [_] => simp [mergeTouching]
  | p :: q :: rest =>
    obtain ⟨hp, hpq, hq, htail, hord'⟩ := isOrderedIntervals_merge_head hord
    simp only [mergeTouching]
    split_ifs with htouch
    · rw [mergeTouching_union hord']
      ext x
      simp only [intervalListUnion, List.mem_cons, Set.mem_iUnion, exists_prop,
        exists_eq_or_imp, Set.mem_Ico]
      constructor
      · rintro (⟨hx1, hx2⟩ | hrest)
        · by_cases hxp : x < p.2
          · exact Or.inl ⟨hx1, hxp⟩
          · push Not at hxp
            exact Or.inr (Or.inl ⟨by linarith, hx2⟩)
        · exact Or.inr (Or.inr hrest)
      · rintro (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ | hrest)
        · exact Or.inl ⟨hx1, by linarith⟩
        · exact Or.inl ⟨by linarith, hx2⟩
        · exact Or.inr hrest
    · have hrec := mergeTouching_union htail
      ext x
      have hmem : (∃ a ∈ mergeTouching (q :: rest), x ∈ Set.Ico a.1 a.2) ↔
          (∃ a ∈ q :: rest, x ∈ Set.Ico a.1 a.2) := by
        have := Set.ext_iff.mp hrec x
        simpa only [intervalListUnion, Set.mem_iUnion, exists_prop] using this
      simp only [intervalListUnion, List.mem_cons, Set.mem_iUnion, exists_prop,
        exists_eq_or_imp] at hmem ⊢
      exact or_congr_right hmem
termination_by L.length

private lemma mergeTouching_head_fst {p : ℝ × ℝ} {rest : List (ℝ × ℝ)}
    (hord : IsOrderedIntervals (p :: rest)) :
    ∃ q rest', mergeTouching (p :: rest) = q :: rest' ∧ q.1 = p.1 ∧ p.2 ≤ q.2 := by
  match rest with
  | [] => exact ⟨p, [], by simp [mergeTouching], rfl, le_rfl⟩
  | r :: rs =>
    obtain ⟨_, hpr, hr, _, hord'⟩ := isOrderedIntervals_merge_head hord
    simp only [mergeTouching]
    split_ifs with htouch
    · obtain ⟨q, rest', heq, hq1, hq2⟩ := mergeTouching_head_fst hord'
      exact ⟨q, rest', heq, hq1, by linarith⟩
    · exact ⟨p, mergeTouching (r :: rs), rfl, rfl, le_rfl⟩
termination_by rest.length

private lemma mergeTouching_strictlySeparated {L : List (ℝ × ℝ)} (hord : IsOrderedIntervals L) :
    IsStrictlySeparated (mergeTouching L) := by
  match L with
  | [] => simp [mergeTouching, IsStrictlySeparated]
  | [p] => simpa [mergeTouching, IsStrictlySeparated, IsOrderedIntervals] using hord
  | p :: q :: rest =>
    obtain ⟨hp, hpq, _, htail, hord'⟩ := isOrderedIntervals_merge_head hord
    simp only [mergeTouching]
    split_ifs with htouch
    · exact mergeTouching_strictlySeparated hord'
    · have hrec := mergeTouching_strictlySeparated htail
      obtain ⟨r, rs, hmr, hr1, _⟩ := mergeTouching_head_fst htail
      rw [hmr] at hrec ⊢
      refine ⟨hp, ?_, hrec⟩
      have hne : p.2 ≠ q.1 := htouch
      rw [hr1]
      exact lt_of_le_of_ne hpq hne
termination_by L.length

private lemma mergeTouching_duration {L : List (ℝ × ℝ)} (hord : IsOrderedIntervals L) :
    intervalListDuration (mergeTouching L) = intervalListDuration L := by
  match L with
  | [] => simp [mergeTouching]
  | [_] => simp [mergeTouching]
  | p :: q :: rest =>
    obtain ⟨_, _, _, htail, hord'⟩ := isOrderedIntervals_merge_head hord
    simp only [mergeTouching]
    split_ifs with htouch
    · rw [mergeTouching_duration hord']
      simp only [intervalListDuration_cons]
      linarith
    · simp only [intervalListDuration_cons, mergeTouching_duration htail]
termination_by L.length

private lemma mergeTouching_length_le (L : List (ℝ × ℝ)) :
    (mergeTouching L).length ≤ L.length := by
  match L with
  | [] => simp [mergeTouching]
  | [_] => simp [mergeTouching]
  | p :: q :: rest =>
    simp only [mergeTouching]
    split_ifs
    · exact (mergeTouching_length_le ((p.1, q.2) :: rest)).trans (by simp)
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (mergeTouching_length_le (q :: rest))
termination_by L.length

private lemma strictlySeparated_ge_of_mem {p : ℝ × ℝ} {L : List (ℝ × ℝ)}
    (hsep : IsStrictlySeparated (p :: L)) : ∀ q ∈ L, p.2 < q.1 ∧ q.1 < q.2 := by
  induction L generalizing p with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨_, hpr, htail⟩ := hsep
    have hr : r.1 < r.2 := by
      cases rs with
      | nil => exact htail
      | cons _ _ => exact htail.1
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨hpr, hr⟩
    · obtain ⟨h1, h2⟩ := ih htail q hq'
      exact ⟨by linarith, h2⟩

private lemma pairwise_mergeSort_start (L : List (ℝ × ℝ)) :
    (L.mergeSort fun a b => decide (a.1 ≤ b.1)).Pairwise (fun a b => a.1 ≤ b.1) := by
  classical
  have hp := List.pairwise_mergeSort (le := fun a b : ℝ × ℝ => decide (a.1 ≤ b.1))
    (fun _ _ _ h1 h2 => decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
    (fun a b => by
      rw [Bool.or_eq_true]
      rcases le_total a.1 b.1 with h | h
      · exact Or.inl (decide_eq_true h)
      · exact Or.inr (decide_eq_true h)) L
  exact hp.imp fun h => of_decide_eq_true h

theorem coalesceIntervals_union {L : List (ℝ × ℝ)} (hdisj : IntervalListDisjoint L) :
    intervalListUnion (coalesceIntervals L) = intervalListUnion L := by
  classical
  unfold coalesceIntervals
  have hperm := List.mergeSort_perm L (fun a b : ℝ × ℝ => decide (a.1 ≤ b.1))
  have hdisj' := intervalListDisjoint_perm hperm.symm hdisj
  rw [mergeTouching_union (isOrderedIntervals_of_sorted_disjoint hdisj'
    (pairwise_mergeSort_start L))]
  exact intervalListUnion_perm hperm

theorem coalesceIntervals_duration {L : List (ℝ × ℝ)} (hdisj : IntervalListDisjoint L) :
    intervalListDuration (coalesceIntervals L) = intervalListDuration L := by
  classical
  unfold coalesceIntervals
  have hperm := List.mergeSort_perm L (fun a b : ℝ × ℝ => decide (a.1 ≤ b.1))
  have hdisj' := intervalListDisjoint_perm hperm.symm hdisj
  rw [mergeTouching_duration (isOrderedIntervals_of_sorted_disjoint hdisj'
    (pairwise_mergeSort_start L))]
  exact intervalListDuration_perm hperm

theorem coalesceIntervals_length_le (L : List (ℝ × ℝ)) :
    (coalesceIntervals L).length ≤ L.length := by
  classical
  unfold coalesceIntervals
  exact (mergeTouching_length_le _).trans (by simp)

/-- The union of pairwise-disjoint half-open intervals is order-connected (no gap between parts)
iff coalescing touching intervals leaves at most one interval. -/
theorem ordConnected_intervalListUnion_iff {L : List (ℝ × ℝ)} (hdisj : IntervalListDisjoint L) :
    (intervalListUnion L).OrdConnected ↔ (coalesceIntervals L).length ≤ 1 := by
  classical
  have hperm := List.mergeSort_perm L (fun a b : ℝ × ℝ => decide (a.1 ≤ b.1))
  have hdisj' := intervalListDisjoint_perm hperm.symm hdisj
  have hsep : IsStrictlySeparated (coalesceIntervals L) :=
    mergeTouching_strictlySeparated
      (isOrderedIntervals_of_sorted_disjoint hdisj' (pairwise_mergeSort_start L))
  rw [← coalesceIntervals_union hdisj]
  generalize hC : coalesceIntervals L = C at hsep ⊢
  constructor
  · intro hord
    cases C with
    | nil => simp
    | cons p tl =>
      cases tl with
      | nil => simp
      | cons q rs =>
        exfalso
        have hsep' : IsStrictlySeparated (p :: q :: rs) := hsep
        obtain ⟨hp, hpq, htail⟩ := hsep
        have hq : q.1 < q.2 := by
          cases rs with
          | nil => exact htail
          | cons _ _ => exact htail.1
        have hp_mem : p.1 ∈ intervalListUnion (p :: q :: rs) := by
          simp only [intervalListUnion, List.mem_cons, Set.mem_iUnion, exists_prop]
          exact ⟨p, Or.inl rfl, le_rfl, hp⟩
        have hq_mem : q.1 ∈ intervalListUnion (p :: q :: rs) := by
          simp only [intervalListUnion, List.mem_cons, Set.mem_iUnion, exists_prop]
          exact ⟨q, Or.inr (Or.inl rfl), le_rfl, hq⟩
        have hmid : p.2 ∈ intervalListUnion (p :: q :: rs) :=
          hord.out hp_mem hq_mem ⟨hp.le, hpq.le⟩
        simp only [intervalListUnion, List.mem_cons, Set.mem_iUnion, exists_prop,
          Set.mem_Ico] at hmid
        rcases hmid with ⟨r, hr, hr1, hr2⟩
        rcases hr with rfl | hr'
        · linarith
        · have hge := (strictlySeparated_ge_of_mem hsep' r (List.mem_cons.mpr hr')).1
          linarith
  · intro hlen
    cases C with
    | nil =>
      have hEq : intervalListUnion [] = ∅ := by
        ext x
        simp [intervalListUnion]
      rw [hEq]
      exact Set.ordConnected_empty
    | cons p tl =>
      cases tl with
      | nil =>
        have hEq : intervalListUnion [p] = Set.Ico p.1 p.2 := by
          ext x
          simp [intervalListUnion]
        rw [hEq]
        exact Set.ordConnected_Ico
      | cons _ _ => simp at hlen

/-- If an order-connected union of pairwise-disjoint half-open intervals has positive total
duration `d`, then it equals a single interval `[a, a + d)`. -/
theorem exists_eq_Ico_of_ordConnected {L : List (ℝ × ℝ)} (hdisj : IntervalListDisjoint L)
    (hord : (intervalListUnion L).OrdConnected) (hpos : 0 < intervalListDuration L) :
    ∃ a : ℝ, intervalListUnion L = Set.Ico a (a + intervalListDuration L) := by
  have hlen := (ordConnected_intervalListUnion_iff hdisj).mp hord
  have hdur := coalesceIntervals_duration hdisj
  have hunion := coalesceIntervals_union hdisj
  cases hC : coalesceIntervals L with
  | nil =>
    rw [hC, intervalListDuration_nil] at hdur
    linarith
  | cons p tl =>
    cases tl with
    | nil =>
      refine ⟨p.1, ?_⟩
      rw [← hunion, hC]
      rw [hC, intervalListDuration_cons, intervalListDuration_nil, add_zero] at hdur
      ext x
      simp only [intervalListUnion, List.mem_singleton, Set.iUnion_iUnion_eq_left, Set.mem_Ico]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
    | cons _ _ =>
      rw [hC] at hlen
      simp at hlen

/-- If a list of pairwise-disjoint intervals has positive duration, its coalesced form has
length at least `1`. -/
theorem one_le_coalesceIntervals_length {L : List (ℝ × ℝ)} (hdisj : IntervalListDisjoint L)
    (hpos : 0 < intervalListDuration L) : 1 ≤ (coalesceIntervals L).length := by
  have hdur := coalesceIntervals_duration hdisj
  cases hC : coalesceIntervals L with
  | nil =>
    rw [hC, intervalListDuration_nil] at hdur
    linarith
  | cons _ _ => simp

end Papers.arxiv_2205_02351
