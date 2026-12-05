module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Löding, Max Philip Stachon, "On
   Minimization and Learning of Deterministic $ω$-Automata in the Presence of Don't Care Words",
   arXiv:2211.08787, https://arxiv.org/abs/2211.08787, DOI: https://doi.org/10.46298/fi.10322.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08787.ActiveLearningCore
public import Papers.arxiv_2211_08787.Congruence
public import Papers.arxiv_2211_08787.Defs
import Mathlib.Tactic.Linarith

/-!
# Active Learning Subroutines: Table Closure and Conflict Resolution (`main.tex:749-772`)

Formalizes the table-maintenance and conflict-resolution subroutines used in Section 5 of Löding &
Stachon (`arXiv:2211.08787`):

* `initTable`, `addSuffixesToE`, `rowEqBool`, `closeTable`, `closeTable_spec`: observation table
  initialization, suffix-closed experiment insertion, and teacher-driven closure.
* `resolveConflict`, `resolveConflict_spec`: the conflict-resolution procedure (`main.tex:750-763`)
  searching $k = 1, 2, \dots$ via membership queries (`≤ 2n^2 + 4n`) to find a distinguishing
  experiment of length polynomial in $(n, \mathrm{maxPeriod}(E))$ without growing
  $\mathrm{maxPeriod}(E)$.
-/

public section

namespace Papers.arxiv_2211_08787

open Cslib Cslib.Automata Cslib.Automata.ωAcceptor
open scoped Cslib.ωSequence

universe u

section TableOperations

variable {Alph : Type u} {U D : ωLanguage Alph}

/-- Initial observation table with $S = \{\varepsilon\}$ and $E = \emptyset$ (`main.tex:767`). -/
@[expose]
def initTable (Alph : Type u) (U D : ωLanguage Alph) : ObsTable Alph U D where
  S := [[]]
  E := []
  S_nodup := List.nodup_singleton []
  S_head_nil := rfl
  S_prefix_closed := fun s hs p hp => by
    rw [List.mem_singleton] at hs; subst hs
    rw [List.prefix_nil.1 hp]; exact List.mem_singleton.2 rfl
  E_nodup := List.nodup_nil
  E_disjoint_D := fun _ h => (List.not_mem_nil h).elim
  E_suffix_closed := fun _ h => (List.not_mem_nil h).elim
  reduced := fun s₁ hs₁ s₂ hs₂ _ => by
    rw [List.mem_singleton] at hs₁ hs₂; rw [hs₁, hs₂]

/-- The initial observation table has prefix list `[[]]`. -/
@[simp]
theorem initTable_S (Alph : Type u) (U D : ωLanguage Alph) :
    (initTable Alph U D).S = [[]] :=
  rfl

/-- The initial observation table has empty experiment list `[]`. -/
@[simp]
theorem initTable_E (Alph : Type u) (U D : ωLanguage Alph) :
    (initTable Alph U D).E = [] :=
  rfl

/-- The initial observation table with $E = \emptyset$ is trivially closed (`main.tex:778`). -/
theorem initTable_isClosed (Alph : Type u) (U D : ωLanguage Alph) :
    (initTable Alph U D).IsClosed := by
  rw [ObsTable.isClosed_iff]
  intro s _ a
  exact ⟨[], List.mem_singleton.2 rfl, ObsTable.rowEq_iff.2 fun _ h => (List.not_mem_nil h).elim⟩

/-- The initial observation table has `maxPeriod = 1`. -/
theorem maxPeriod_initTable (Alph : Type u) (U D : ωLanguage Alph) :
    maxPeriod (initTable Alph U D).E = 1 :=
  rfl

/-- Append elements of `add` to `base` without introducing duplicates. -/
@[expose]
def appendUnique {α : Type*} [DecidableEq α] (base add : List α) : List α :=
  add.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) base

private theorem mem_appendUnique {α : Type*} [DecidableEq α] (base add : List α) (y : α) :
    y ∈ appendUnique base add ↔ y ∈ base ∨ y ∈ add := by
  unfold appendUnique
  induction add generalizing base with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    by_cases hx : x ∈ base
    · simp only [hx, ↓reduceIte]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hx
        · exact Or.inr h
    · simp only [hx, ↓reduceIte, List.mem_append, List.mem_singleton]
      tauto

private theorem nodup_appendUnique {α : Type*} [DecidableEq α] (base add : List α)
    (h : base.Nodup) : (appendUnique base add).Nodup := by
  unfold appendUnique
  induction add generalizing base with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    by_cases hx : x ∈ base
    · simp only [hx, ↓reduceIte]; exact h
    · simp only [hx, ↓reduceIte]
      rw [List.nodup_append]
      exact ⟨h, List.nodup_singleton x, fun a ha b hb => by
        rw [List.mem_singleton] at hb; subst hb; intro heq; subst heq; exact hx ha⟩

private theorem length_appendUnique_le {α : Type*} [DecidableEq α] (base add : List α) :
    (appendUnique base add).length ≤ base.length + add.length := by
  unfold appendUnique
  induction add generalizing base with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    by_cases hx : x ∈ base
    · simp only [hx, ↓reduceIte]
      have h1 := ih base
      omega
    · simp only [hx, ↓reduceIte]
      have h1 := ih (base ++ [x])
      simp only [List.length_append, List.length_singleton] at h1
      omega

/-- Adding `e` and all its suffixes to `T.E` preserves all `ObsTable` invariants whenever
`e.toWord ∉ D` and `D` has trivial right-congruence. -/
@[expose]
def addSuffixesToE [DecidableEq Alph] (hD : HasTrivialRightCongruence D)
    (T : ObsTable Alph U D) (e : UPWord Alph) (he_notD : e.toWord ∉ D) :
    ObsTable Alph U D where
  S := T.S
  E := appendUnique T.E e.suffixes
  S_nodup := T.S_nodup
  S_head_nil := T.S_head_nil
  S_prefix_closed := T.S_prefix_closed
  E_nodup := by exact nodup_appendUnique T.E e.suffixes T.E_nodup
  E_disjoint_D := fun x hx => by
    rcases (mem_appendUnique T.E e.suffixes x).1 hx with hT | hsuf
    · exact T.E_disjoint_D x hT
    · obtain ⟨k, _, rfl⟩ := UPWord.mem_suffixes_iff.1 hsuf
      intro hmemD
      apply he_notD
      have hsplit : e.toWord = e.toWord.take k ++ω (UPWord.dropOne^[k] e).toWord := by
        rw [UPWord.toWord_dropOne_iter]
        apply ωSequence.ext; intro i
        by_cases hi : i < k
        · rw [ωSequence.get_append_left i _ _ (by rw [ωSequence.length_take]; exact hi),
            ωSequence.take_get]
        · have hsub : i = (e.toWord.take k).length + (i - k) := by
            rw [ωSequence.length_take]; omega
          conv_rhs => rw [hsub, ωSequence.get_append_right]
          rw [ωSequence.get_drop, show k + (i - k) = i by omega]
      rw [hsplit, (hasTrivialRightCongruence_iff_prefix_invariant D).1 hD]
      exact hmemD
  E_suffix_closed := fun x hx => by
    rw [mem_appendUnique] at hx ⊢
    rcases hx with hT | hsuf
    · exact Or.inl (T.E_suffix_closed x hT)
    · exact Or.inr (UPWord.dropOne_mem_suffixes hsuf)
  reduced := fun s₁ hs₁ s₂ hs₂ h => by
    exact T.reduced s₁ hs₁ s₂ hs₂ fun col hcol => h col ((mem_appendUnique _ _ _).2 (Or.inl hcol))

/-- `addSuffixesToE` leaves `S` unchanged. -/
theorem addSuffixesToE_S [DecidableEq Alph] (hD : HasTrivialRightCongruence D)
    (T : ObsTable Alph U D) (e : UPWord Alph) (he_notD : e.toWord ∉ D) :
    (addSuffixesToE hD T e he_notD).S = T.S := by
  rfl

/-- `addSuffixesToE` retains all existing columns in `T.E`. -/
theorem mem_E_addSuffixesToE_of_mem [DecidableEq Alph] (hD : HasTrivialRightCongruence D)
    (T : ObsTable Alph U D) (e : UPWord Alph) (he_notD : e.toWord ∉ D)
    {x : UPWord Alph} (hx : x ∈ T.E) :
    x ∈ (addSuffixesToE hD T e he_notD).E :=
  (mem_appendUnique T.E e.suffixes x).2 (Or.inl hx)

/-- `e` belongs to `(addSuffixesToE hD T e he_notD).E`. -/
theorem self_mem_E_addSuffixesToE [DecidableEq Alph] (hD : HasTrivialRightCongruence D)
    (T : ObsTable Alph U D) (e : UPWord Alph) (he_notD : e.toWord ∉ D) :
    e ∈ (addSuffixesToE hD T e he_notD).E :=
  (mem_appendUnique T.E e.suffixes e).2 (Or.inr (UPWord.self_mem_suffixes e))

/-- `addSuffixesToE` adds at most `e.len` columns to `E`. -/
theorem length_E_addSuffixesToE_le [DecidableEq Alph] (hD : HasTrivialRightCongruence D)
    (T : ObsTable Alph U D) (e : UPWord Alph) (he_notD : e.toWord ∉ D) :
    (addSuffixesToE hD T e he_notD).E.length ≤ T.E.length + e.len := by
  change (appendUnique T.E e.suffixes).length ≤ T.E.length + e.len
  have h := length_appendUnique_le T.E e.suffixes
  have hsuf : e.suffixes.length = e.len := UPWord.length_suffixes e
  omega

/-- `addSuffixesToE` keeps `maxPeriod` bounded by `max (maxPeriod T.E) e.periodLen`. -/
theorem maxPeriod_addSuffixesToE_le [DecidableEq Alph] (hD : HasTrivialRightCongruence D)
    (T : ObsTable Alph U D) (e : UPWord Alph) (he_notD : e.toWord ∉ D) :
    maxPeriod (addSuffixesToE hD T e he_notD).E ≤ max (maxPeriod T.E) e.periodLen := by
  rw [maxPeriod_le_iff (le_trans (one_le_maxPeriod T.E) (le_max_left _ _))]
  intro x hx
  rcases (mem_appendUnique T.E e.suffixes x).1 hx with hT | hsuf
  · exact (periodLen_le_maxPeriod hT).trans (le_max_left _ _)
  · rw [(UPWord.suffixes_bounds hsuf).1]; exact le_max_right _ _

/-- Every column in `addSuffixesToE` has `len ≤ max M e.len` if every column of `T.E` has
`len ≤ M`. -/
theorem len_le_of_mem_E_addSuffixesToE [DecidableEq Alph] (hD : HasTrivialRightCongruence D)
    (T : ObsTable Alph U D) (e : UPWord Alph) (he_notD : e.toWord ∉ D) {M : ℕ}
    (hM : ∀ x ∈ T.E, x.len ≤ M) {x : UPWord Alph}
    (hx : x ∈ (addSuffixesToE hD T e he_notD).E) :
    x.len ≤ max M e.len := by
  rcases (mem_appendUnique T.E e.suffixes x).1 hx with hT | hsuf
  · exact (hM x hT).trans (le_max_left _ _)
  · exact (UPWord.suffixes_bounds hsuf).2.trans (le_max_right _ _)

/-- Boolean row-equality test implemented using only membership queries to `teacher`. -/
@[expose]
def rowEqBool (teacher : MATTeacher Alph U D) (E : List (UPWord Alph))
    (u v : List Alph) : Bool :=
  E.all fun e => (teacher.member (e.prepend u) == .yes) == (teacher.member (e.prepend v) == .yes)

/-- `rowEqBool` faithfully decides `T.RowEq` whenever `D` has trivial right-congruence. -/
theorem rowEqBool_eq_true_iff (teacher : MATTeacher Alph U D)
    (hD : HasTrivialRightCongruence D) (T : ObsTable Alph U D) (u v : List Alph) :
    rowEqBool teacher T.E u v = true ↔ T.RowEq u v := by
  have hinv := (hasTrivialRightCongruence_iff_prefix_invariant D).1 hD
  rw [rowEqBool, ObsTable.rowEq_iff, List.all_eq_true]
  constructor
  · intro h e he
    have he' := h e he
    have hnotDu : (e.prepend u).toWord ∉ D := by
      rw [UPWord.toWord_prepend, hinv]; exact T.E_disjoint_D e he
    have hnotDv : (e.prepend v).toWord ∉ D := by
      rw [UPWord.toWord_prepend, hinv]; exact T.E_disjoint_D e he
    have hu : teacher.member (e.prepend u) = .yes ↔ u ++ω e.toWord ∈ U := by
      simpa [UPWord.toWord_prepend] using teacher.member_eq_yes_iff hnotDu
    have hv : teacher.member (e.prepend v) = .yes ↔ v ++ω e.toWord ∈ U := by
      simpa [UPWord.toWord_prepend] using teacher.member_eq_yes_iff hnotDv
    simp only [beq_iff_eq] at he'
    rw [← hu, ← hv, ← beq_iff_eq, he', beq_iff_eq]
  · intro h e he
    have hnotDu : (e.prepend u).toWord ∉ D := by
      rw [UPWord.toWord_prepend, hinv]; exact T.E_disjoint_D e he
    have hnotDv : (e.prepend v).toWord ∉ D := by
      rw [UPWord.toWord_prepend, hinv]; exact T.E_disjoint_D e he
    have hu : teacher.member (e.prepend u) = .yes ↔ u ++ω e.toWord ∈ U := by
      simpa [UPWord.toWord_prepend] using teacher.member_eq_yes_iff hnotDu
    have hv : teacher.member (e.prepend v) = .yes ↔ v ++ω e.toWord ∈ U := by
      simpa [UPWord.toWord_prepend] using teacher.member_eq_yes_iff hnotDv
    have hiff : teacher.member (e.prepend u) = .yes ↔ teacher.member (e.prepend v) = .yes :=
      hu.trans ((h e he).trans hv.symm)
    cases h1 : teacher.member (e.prepend u) <;> cases h2 : teacher.member (e.prepend v) <;>
      simp_all

private def findUnclosedPair (teacher : MATTeacher Alph U D) (alph : List Alph)
    (T : ObsTable Alph U D) : Option (List Alph × Alph) :=
  (T.S.flatMap fun s => alph.map fun a => (s, a)).find? fun p =>
    T.S.all fun t => !rowEqBool teacher T.E (p.1 ++ [p.2]) t

private theorem findUnclosedPair_none_iff (teacher : MATTeacher Alph U D)
    (hD : HasTrivialRightCongruence D) {alph : List Alph} (halph : ∀ a : Alph, a ∈ alph)
    (T : ObsTable Alph U D) :
    findUnclosedPair teacher alph T = none ↔ T.IsClosed := by
  rw [findUnclosedPair, ObsTable.isClosed_iff, List.find?_eq_none]
  simp only [List.mem_flatMap, List.mem_map, List.all_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, rowEqBool_eq_true_iff teacher hD T]
  constructor
  · intro h s hs a
    have hna := h (s, a) ⟨s, hs, a, halph a, rfl⟩
    push Not at hna
    exact hna
  · intro h p ⟨s, hs, a, _, hp⟩
    subst hp
    push Not
    exact h s hs a

private theorem findUnclosedPair_some_spec (teacher : MATTeacher Alph U D)
    (hD : HasTrivialRightCongruence D) (alph : List Alph) (T : ObsTable Alph U D)
    {s : List Alph} {a : Alph} (h : findUnclosedPair teacher alph T = some (s, a)) :
    s ∈ T.S ∧ ∀ t ∈ T.S, ¬ T.RowEq (s ++ [a]) t := by
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hmem
  obtain ⟨s', hs', _, _, rfl, _⟩ := hmem
  simp only [List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    rowEqBool_eq_true_iff teacher hD T] at hpred
  exact ⟨hs', hpred⟩

private def addRowToS (T : ObsTable Alph U D) (s : List Alph) (hs : s ∈ T.S) (a : Alph)
    (hdiff : ∀ t ∈ T.S, ¬ T.RowEq (s ++ [a]) t) : ObsTable Alph U D where
  S := T.S ++ [s ++ [a]]
  E := T.E
  S_nodup := by
    rw [List.nodup_append]
    refine ⟨T.S_nodup, List.nodup_singleton _, fun x hx y hy => ?_⟩
    rw [List.mem_singleton] at hy; subst hy
    intro hxy; subst hxy
    exact hdiff _ hx (ObsTable.RowEq.refl T _)
  S_head_nil := by
    cases hS : T.S with
    | nil => have := T.S_head_nil; rw [hS] at this; cases this
    | cons h t =>
      have := T.S_head_nil; rw [hS] at this; exact this
  S_prefix_closed := fun w hw p hp => by
    rw [List.mem_append, List.mem_singleton] at hw ⊢
    rcases hw with hwT | rfl
    · exact Or.inl (T.S_prefix_closed w hwT p hp)
    · by_cases hlen : p.length ≤ s.length
      · have hps : p <+: s := by
          obtain ⟨r, hr⟩ := hp
          refine ⟨s.drop p.length, ?_⟩
          apply List.ext_getElem (by simp; omega)
          intro i hi _
          by_cases h1 : i < p.length
          · rw [List.getElem_append_left h1]
            have hget : (p ++ r)[i]'(by rw [hr]; simp; omega) =
                (s ++ [a])[i]'(by simp; omega) := by simp [hr]
            rw [List.getElem_append_left h1, List.getElem_append_left (by omega)] at hget
            exact hget
          · rw [List.getElem_append_right (Nat.le_of_not_lt h1), List.getElem_drop]
            congr 1; omega
        exact Or.inl (T.S_prefix_closed s hs p hps)
      · obtain ⟨r, hr⟩ := hp
        have hrlen : r.length = 0 := by
          have := congrArg List.length hr
          simp only [List.length_append, List.length_singleton] at this
          omega
        have hrnil : r = [] := List.eq_nil_of_length_eq_zero hrlen
        rw [hrnil, List.append_nil] at hr
        exact Or.inr hr
  E_nodup := T.E_nodup
  E_disjoint_D := T.E_disjoint_D
  E_suffix_closed := T.E_suffix_closed
  reduced := fun s₁ hs₁ s₂ hs₂ hrow => by
    rw [List.mem_append, List.mem_singleton] at hs₁ hs₂
    rcases hs₁ with h1 | rfl <;> rcases hs₂ with h2 | rfl
    · exact T.reduced s₁ h1 s₂ h2 hrow
    · exact (hdiff s₁ h1 (ObsTable.RowEq.symm (ObsTable.rowEq_iff.2 hrow))).elim
    · exact (hdiff s₂ h2 (ObsTable.rowEq_iff.2 hrow)).elim
    · rfl

private def closeStepMQs (T : ObsTable Alph U D) (alph : List Alph) : ℕ :=
  2 * T.S.length * T.S.length * alph.length * T.E.length

/-- Teacher-driven observation-table closure loop (`main.tex:769`). Returns the closed table
together with the number of closure scans and membership queries performed. -/
def closeTable (teacher : MATTeacher Alph U D) (hD : HasTrivialRightCongruence D)
    (alph : List Alph) : ℕ → ObsTable Alph U D → ℕ → ℕ → ObsTable Alph U D × ℕ × ℕ
  | 0, T, scans, mqs => (T, scans + 1, mqs + closeStepMQs T alph)
  | fuel + 1, T, scans, mqs =>
    match hfind : findUnclosedPair teacher alph T with
    | none => (T, scans + 1, mqs + closeStepMQs T alph)
    | some (s, a) =>
      let hspec := findUnclosedPair_some_spec teacher hD alph T hfind
      let T' := addRowToS T s hspec.1 a hspec.2
      closeTable teacher hD alph fuel T' (scans + 1) (mqs + closeStepMQs T alph)

/-- Specification of `closeTable`: whenever `fuel ≥ n - T.S.length`, `closeTable` produces a closed
extension preserving `E` and bounding scans and MQs. -/
theorem closeTable_spec (teacher : MATTeacher Alph U D) (hD : HasTrivialRightCongruence D)
    {alph : List Alph} (halph : ∀ a : Alph, a ∈ alph)
    (hfin : Finite (Quotient (dCongruence U D hD).eq)) :
    let n := dCongruenceIndex U D hD
    ∀ (fuel : ℕ) (T : ObsTable Alph U D) (scans mqs : ℕ),
      n - T.S.length ≤ fuel →
      let res := closeTable teacher hD alph fuel T scans mqs
      res.1.IsClosed ∧
      res.1.E = T.E ∧
      (∀ s ∈ T.S, s ∈ res.1.S) ∧
      T.S.length ≤ res.1.S.length ∧
      (T.IsClosed → res.1 = T) ∧
      (¬ T.IsClosed → T.S.length < res.1.S.length) ∧
      res.2.1 = scans + (res.1.S.length - T.S.length) + 1 ∧
      res.2.2 ≤ mqs + (res.1.S.length - T.S.length + 1) *
        (2 * n * n * alph.length * T.E.length) := by
  intro n fuel
  induction fuel with
  | zero =>
    intro T scans mqs hfuel
    have hTle : T.S.length ≤ n := T.length_S_le_dCongruenceIndex hD hfin
    have hC : T.IsClosed := by
      by_contra hnotC
      have hne : findUnclosedPair teacher alph T ≠ none := by
        rwa [ne_eq, findUnclosedPair_none_iff teacher hD halph T]
      cases hfind : findUnclosedPair teacher alph T with
      | none => exact hne hfind
      | some p =>
        obtain ⟨hs, hdiff⟩ := findUnclosedPair_some_spec teacher hD alph T hfind
        let T' := addRowToS T p.1 hs p.2 hdiff
        have hT'le : T'.S.length ≤ n := T'.length_S_le_dCongruenceIndex hD hfin
        have hlen : T'.S.length = T.S.length + 1 := by simp [T', addRowToS]
        omega
    refine ⟨hC, rfl, fun _ h => h, le_rfl, fun _ => rfl, fun h => (h hC).elim,
      by simp [closeTable], ?_⟩
    simp only [closeTable, Nat.sub_self, Nat.zero_add, one_mul, closeStepMQs]
    have hmul : 2 * T.S.length * T.S.length ≤ 2 * n * n := by nlinarith
    have hmul2 : 2 * T.S.length * T.S.length * alph.length * T.E.length ≤
        2 * n * n * alph.length * T.E.length :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmul)
    omega
  | succ fuel ih =>
    intro T scans mqs hfuel
    have hTle : T.S.length ≤ n := T.length_S_le_dCongruenceIndex hD hfin
    dsimp only [closeTable]
    split
    · rename_i hfind
      have hC : T.IsClosed := (findUnclosedPair_none_iff teacher hD halph T).1 hfind
      refine ⟨hC, rfl, fun _ h => h, le_rfl, fun _ => rfl, fun h => (h hC).elim, by simp, ?_⟩
      simp only [Nat.sub_self, Nat.zero_add, one_mul, closeStepMQs]
      have hmul : 2 * T.S.length * T.S.length ≤ 2 * n * n := by nlinarith
      have hmul2 : 2 * T.S.length * T.S.length * alph.length * T.E.length ≤
          2 * n * n * alph.length * T.E.length :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmul)
      omega
    · rename_i s a hfind
      have hnotC : ¬ T.IsClosed := by
        intro hC
        have := (findUnclosedPair_none_iff teacher hD halph T).2 hC
        rw [hfind] at this; cases this
      set hspec := findUnclosedPair_some_spec teacher hD alph T hfind
      set T' := addRowToS T s hspec.1 a hspec.2
      have hlen' : T'.S.length = T.S.length + 1 := by simp [T', addRowToS]
      have hfuel' : n - T'.S.length ≤ fuel := by omega
      obtain ⟨hC', hE', hsub', hle', _, _, hscans', hmqs'⟩ :=
        ih T' (scans + 1) (mqs + closeStepMQs T alph) hfuel'
      have hsubT : ∀ w ∈ T.S, w ∈ T'.S := fun w hw => List.mem_append_left _ hw
      have hmq_step : closeStepMQs T alph ≤ 2 * n * n * alph.length * T.E.length := by
        dsimp only [closeStepMQs]
        have hmul : 2 * T.S.length * T.S.length ≤ 2 * n * n := by nlinarith
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmul)
      have hEeq : T'.E.length = T.E.length := rfl
      rw [hEeq] at hmqs'
      refine ⟨hC', hE', fun w hw => hsub' w (hsubT w hw), by omega, fun h => (hnotC h).elim,
        fun _ => by omega, ?_, ?_⟩
      · omega
      · have hdiff_eq : (closeTable teacher hD alph fuel T' (scans + 1)
            (mqs + closeStepMQs T alph)).1.S.length - T.S.length + 1 =
            ((closeTable teacher hD alph fuel T' (scans + 1)
              (mqs + closeStepMQs T alph)).1.S.length - T'.S.length + 1) + 1 := by omega
        rw [hdiff_eq, Nat.add_mul, Nat.one_mul]
        omega

end TableOperations

/-! ### Conflict Resolution Procedure (`main.tex:750-763`) -/

section ConflictResolution

variable {Alph : Type u} {U D : ωLanguage Alph}

private def checkConflictI (teacher : MATTeacher Alph U D) (T : ObsTable Alph U D)
    (hC : T.IsClosed) (cw : ConflictWitness T hC) (z' w' : List Alph) :
    ℕ → ℕ → ℕ → Option (UPWord Alph × ℕ)
  | _, 0, _ => none
  | i, rem + 1, acc =>
    let s := T.S[cw.sIdx.1]'cw.sIdx.2
    let t := T.S[cw.tIdx.1]'cw.tIdx.2
    if teacher.member (cw.ex.prepend (s ++ repeatWord (z' ++ w') i)) != .yes then
      some (cw.ex.prepend (repeatWord (z' ++ w') i), acc + 1)
    else if teacher.member (cw.ex.prepend (t ++ repeatWord (w' ++ z') i ++ w')) != .yes then
      some (cw.ex.prepend (repeatWord (w' ++ z') i ++ w'), acc + 2)
    else if teacher.member (cw.ey.prepend (s ++ repeatWord (z' ++ w') i ++ z')) == .yes then
      some (cw.ey.prepend (repeatWord (z' ++ w') i ++ z'), acc + 3)
    else if teacher.member (cw.ey.prepend (t ++ repeatWord (w' ++ z') i)) == .yes then
      some (cw.ey.prepend (repeatWord (w' ++ z') i), acc + 4)
    else
      checkConflictI teacher T hC cw z' w' (i + 1) rem (acc + 4)

private def checkConflictK (teacher : MATTeacher Alph U D) (T : ObsTable Alph U D)
    (hC : T.IsClosed) (cw : ConflictWitness T hC) (k : ℕ) : Option (UPWord Alph × ℕ) :=
  let s := T.S[cw.sIdx.1]'cw.sIdx.2
  let t := T.S[cw.tIdx.1]'cw.tIdx.2
  let z' := repeatWord cw.x k ++ cw.z
  let w' := repeatWord cw.y k ++ cw.w
  if teacher.member (cw.ey.prepend (s ++ z')) == .yes then
    some (cw.ey.prepend z', 1)
  else if teacher.member (cw.ex.prepend (t ++ w')) != .yes then
    some (cw.ex.prepend w', 2)
  else
    checkConflictI teacher T hC cw z' w' 1 k 2

/-- Conflict-resolution search loop (`main.tex:750-763`) iterating `k = 1, 2, ...` and returning
the distinguishing experiment together with the exact number of membership queries asked. -/
def resolveConflictLoop (teacher : MATTeacher Alph U D) (T : ObsTable Alph U D)
    (hC : T.IsClosed) (cw : ConflictWitness T hC) :
    ℕ → ℕ → ℕ → Option (UPWord Alph × ℕ)
  | _, 0, _ => none
  | k, rem + 1, acc =>
    match checkConflictK teacher T hC cw k with
    | some (eDist, q) => some (eDist, acc + q)
    | none => resolveConflictLoop teacher T hC cw (k + 1) rem (acc + (2 + 4 * k))

/-- Conflict-resolution procedure (`main.tex:750-763`) with search budget `budget`. -/
@[expose]
def resolveConflict (teacher : MATTeacher Alph U D) (T : ObsTable Alph U D)
    (hC : T.IsClosed) (cw : ConflictWitness T hC) (budget : ℕ) : Option (UPWord Alph × ℕ) :=
  resolveConflictLoop teacher T hC cw 1 budget 0

private theorem checkConflictI_sound (teacher : MATTeacher Alph U D)
    (hD : HasTrivialRightCongruence D) (T : ObsTable Alph U D) (hC : T.IsClosed)
    (cw : ConflictWitness T hC) (k : ℕ) :
    let z' := repeatWord cw.x k ++ cw.z
    let w' := repeatWord cw.y k ++ cw.w
    ∀ i rem acc eDist q,
      checkConflictI teacher T hC cw z' w' i rem acc = some (eDist, q) →
      q ≤ acc + 4 * rem ∧
      eDist.toWord ∉ D ∧
      eDist.periodLen ≤ maxPeriod T.E ∧
      eDist.len ≤ (2 * (i + rem) + 1) * ((k + 1) * T.S.length * maxPeriod T.E) + maxPeriod T.E ∧
      ∃ rIdx v e₀, eDist = e₀.prepend v ∧ IsDistinguishingExperiment T hC rIdx v e₀ := by
  intro z' w' i rem
  have hinv := (hasTrivialRightCongruence_iff_prefix_invariant D).1 hD
  have hx_notD : cw.ex.toWord ∉ D := T.E_disjoint_D cw.ex cw.ex_mem
  have hy_notD : cw.ey.toWord ∉ D := T.E_disjoint_D cw.ey cw.ey_mem
  have hP : 1 ≤ maxPeriod T.E := one_le_maxPeriod T.E
  have hz'_len : z'.length ≤ (k + 1) * T.S.length * maxPeriod T.E := by
    have hz1 : cw.z.length ≤ T.S.length * maxPeriod T.E :=
      cw.hz_len.trans (Nat.le_mul_of_pos_right _ hP)
    simp only [z', List.length_append, length_repeatWord]
    have hkx : k * cw.x.length ≤ k * (T.S.length * maxPeriod T.E) :=
      Nat.mul_le_mul_left k cw.hx_len
    nlinarith
  have hw'_len : w'.length ≤ (k + 1) * T.S.length * maxPeriod T.E := by
    have hw1 : cw.w.length ≤ T.S.length * maxPeriod T.E :=
      cw.hw_len.trans (Nat.le_mul_of_pos_right _ hP)
    simp only [w', List.length_append, length_repeatWord]
    have hky : k * cw.y.length ≤ k * (T.S.length * maxPeriod T.E) :=
      Nat.mul_le_mul_left k cw.hy_len
    nlinarith
  have hmtr_z' : (T.tableDA hC).mtr cw.sIdx z' = cw.tIdx := by
    rw [FLTS.mtr_append_eq, da_mtr_repeatWord_of_fixed cw.hloop_x, cw.hz]
  have hmtr_w' : (T.tableDA hC).mtr cw.tIdx w' = cw.sIdx := by
    rw [FLTS.mtr_append_eq, da_mtr_repeatWord_of_fixed cw.hloop_y, cw.hw]
  have hmtr_zw : ∀ j, (T.tableDA hC).mtr cw.sIdx (repeatWord (z' ++ w') j) = cw.sIdx :=
    da_mtr_repeatWord_of_fixed (by rw [FLTS.mtr_append_eq, hmtr_z', hmtr_w'])
  have hmtr_wz : ∀ j, (T.tableDA hC).mtr cw.tIdx (repeatWord (w' ++ z') j) = cw.tIdx :=
    da_mtr_repeatWord_of_fixed (by rw [FLTS.mtr_append_eq, hmtr_w', hmtr_z'])
  have hex_per : cw.ex.periodLen ≤ maxPeriod T.E := periodLen_le_maxPeriod cw.ex_mem
  have hey_per : cw.ey.periodLen ≤ maxPeriod T.E := periodLen_le_maxPeriod cw.ey_mem
  induction rem generalizing i with
  | zero => intro acc eDist q h; cases h
  | succ rem ih =>
    intro acc eDist q h
    dsimp only [checkConflictI] at h
    split_ifs at h with h1 h2 h3 h4
    · rcases Option.some.inj h with ⟨rfl, rfl⟩
      have hnotU : (T.S[cw.sIdx.1]'cw.sIdx.2 ++ repeatWord (z' ++ w') i) ++ω cw.ex.toWord ∉ U := by
        have hnotD : (cw.ex.prepend (T.S[cw.sIdx.1]'cw.sIdx.2 ++
            repeatWord (z' ++ w') i)).toWord ∉ D := by
          rw [UPWord.toWord_prepend, hinv]; exact hx_notD
        simp only [bne_iff_ne, ne_eq] at h1
        rw [← UPWord.toWord_prepend]
        exact fun hm => h1 ((teacher.member_eq_yes_iff hnotD).2 hm)
      refine ⟨by omega, by rw [UPWord.toWord_prepend, hinv]; exact hx_notD, hex_per, ?_,
        cw.sIdx, repeatWord (z' ++ w') i, cw.ex, rfl, ?_⟩
      · rw [UPWord.len_prepend, UPWord.len_eq_periodLen_of_u_nil cw.ex_u, length_repeatWord,
          List.length_append]
        have hzw : z'.length + w'.length ≤ 2 * ((k + 1) * T.S.length * maxPeriod T.E) := by omega
        have hi_le : i ≤ i + (rem + 1) := by omega
        have hmul : i * (z'.length + w'.length) ≤
            (2 * (i + (rem + 1)) + 1) * ((k + 1) * T.S.length * maxPeriod T.E) := by nlinarith
        omega
      · rw [isDistinguishingExperiment_iff]
        refine ⟨hx_notD, ?_⟩
        rw [hmtr_zw i, cw.ex_toWord]
        exact iff_of_false (not_not.2 cw.hsx_in) (by simpa [cw.ex_toWord] using hnotU)
    · rcases Option.some.inj h with ⟨rfl, rfl⟩
      have hnotU : (T.S[cw.tIdx.1]'cw.tIdx.2 ++ (repeatWord (w' ++ z') i ++ w')) ++ω
          cw.ex.toWord ∉ U := by
        have hnotD : (cw.ex.prepend (T.S[cw.tIdx.1]'cw.tIdx.2 ++
            repeatWord (w' ++ z') i ++ w')).toWord ∉ D := by
          rw [UPWord.toWord_prepend, hinv]; exact hx_notD
        simp only [bne_iff_ne, ne_eq] at h2
        rw [← List.append_assoc, ← UPWord.toWord_prepend]
        exact fun hm => h2 ((teacher.member_eq_yes_iff hnotD).2 hm)
      refine ⟨by omega, by rw [UPWord.toWord_prepend, hinv]; exact hx_notD, hex_per, ?_,
        cw.tIdx, repeatWord (w' ++ z') i ++ w', cw.ex, rfl, ?_⟩
      · rw [UPWord.len_prepend, UPWord.len_eq_periodLen_of_u_nil cw.ex_u, List.length_append,
          length_repeatWord, List.length_append]
        have hzw : w'.length + z'.length ≤ 2 * ((k + 1) * T.S.length * maxPeriod T.E) := by omega
        have hmul : i * (w'.length + z'.length) + w'.length ≤
            (2 * (i + (rem + 1)) + 1) * ((k + 1) * T.S.length * maxPeriod T.E) := by nlinarith
        omega
      · rw [isDistinguishingExperiment_iff]
        refine ⟨hx_notD, ?_⟩
        rw [FLTS.mtr_append_eq, hmtr_wz i, hmtr_w', cw.ex_toWord]
        exact iff_of_false (not_not.2 cw.hsx_in) (by simpa [cw.ex_toWord] using hnotU)
    · rcases Option.some.inj h with ⟨rfl, rfl⟩
      have hinU : (T.S[cw.sIdx.1]'cw.sIdx.2 ++ (repeatWord (z' ++ w') i ++ z')) ++ω
          cw.ey.toWord ∈ U := by
        have hnotD : (cw.ey.prepend (T.S[cw.sIdx.1]'cw.sIdx.2 ++
            repeatWord (z' ++ w') i ++ z')).toWord ∉ D := by
          rw [UPWord.toWord_prepend, hinv]; exact hy_notD
        simp only [beq_iff_eq] at h3
        rw [← List.append_assoc, ← UPWord.toWord_prepend]
        exact (teacher.member_eq_yes_iff hnotD).1 h3
      refine ⟨by omega, by rw [UPWord.toWord_prepend, hinv]; exact hy_notD, hey_per, ?_,
        cw.sIdx, repeatWord (z' ++ w') i ++ z', cw.ey, rfl, ?_⟩
      · rw [UPWord.len_prepend, UPWord.len_eq_periodLen_of_u_nil cw.ey_u, List.length_append,
          length_repeatWord, List.length_append]
        have hzw : z'.length + w'.length ≤ 2 * ((k + 1) * T.S.length * maxPeriod T.E) := by omega
        have hmul : i * (z'.length + w'.length) + z'.length ≤
            (2 * (i + (rem + 1)) + 1) * ((k + 1) * T.S.length * maxPeriod T.E) := by nlinarith
        omega
      · rw [isDistinguishingExperiment_iff]
        refine ⟨hy_notD, ?_⟩
        rw [FLTS.mtr_append_eq, hmtr_zw i, hmtr_z', cw.ey_toWord]
        exact iff_of_true cw.hty_out (by simpa [cw.ey_toWord] using hinU)
    · rcases Option.some.inj h with ⟨rfl, rfl⟩
      have hinU : (T.S[cw.tIdx.1]'cw.tIdx.2 ++ repeatWord (w' ++ z') i) ++ω cw.ey.toWord ∈ U := by
        have hnotD : (cw.ey.prepend (T.S[cw.tIdx.1]'cw.tIdx.2 ++
            repeatWord (w' ++ z') i)).toWord ∉ D := by
          rw [UPWord.toWord_prepend, hinv]; exact hy_notD
        simp only [beq_iff_eq] at h4
        rw [← UPWord.toWord_prepend]
        exact (teacher.member_eq_yes_iff hnotD).1 h4
      refine ⟨by omega, by rw [UPWord.toWord_prepend, hinv]; exact hy_notD, hey_per, ?_,
        cw.tIdx, repeatWord (w' ++ z') i, cw.ey, rfl, ?_⟩
      · rw [UPWord.len_prepend, UPWord.len_eq_periodLen_of_u_nil cw.ey_u, length_repeatWord,
          List.length_append]
        have hzw : w'.length + z'.length ≤ 2 * ((k + 1) * T.S.length * maxPeriod T.E) := by omega
        have hmul : i * (w'.length + z'.length) ≤
            (2 * (i + (rem + 1)) + 1) * ((k + 1) * T.S.length * maxPeriod T.E) := by nlinarith
        omega
      · rw [isDistinguishingExperiment_iff]
        refine ⟨hy_notD, ?_⟩
        rw [hmtr_wz i, cw.ey_toWord]
        exact iff_of_true cw.hty_out (by simpa [cw.ey_toWord] using hinU)
    · obtain ⟨hq, hD', hper, hlen, hex⟩ := ih (i + 1) (acc + 4) eDist q h
      refine ⟨by omega, hD', hper, ?_, hex⟩
      have heq : i + 1 + rem = i + (rem + 1) := by omega
      rwa [heq] at hlen

private theorem checkConflictI_none_spec (teacher : MATTeacher Alph U D)
    (T : ObsTable Alph U D) (hC : T.IsClosed) (cw : ConflictWitness T hC) (z' w' : List Alph) :
    ∀ i rem acc,
      checkConflictI teacher T hC cw z' w' i rem acc = none →
      ∀ j, i ≤ j → j < i + rem →
        teacher.member (cw.ex.prepend (T.S[cw.sIdx.1]'cw.sIdx.2 ++
          repeatWord (z' ++ w') j)) = .yes ∧
        teacher.member (cw.ex.prepend (T.S[cw.tIdx.1]'cw.tIdx.2 ++
          repeatWord (w' ++ z') j ++ w')) = .yes ∧
        teacher.member (cw.ey.prepend (T.S[cw.sIdx.1]'cw.sIdx.2 ++
          repeatWord (z' ++ w') j ++ z')) ≠ .yes ∧
        teacher.member (cw.ey.prepend (T.S[cw.tIdx.1]'cw.tIdx.2 ++
          repeatWord (w' ++ z') j)) ≠ .yes := by
  intro i rem
  induction rem generalizing i with
  | zero => intro _ _ j h1 h2; omega
  | succ rem ih =>
    intro acc h j hj1 hj2
    dsimp only [checkConflictI] at h
    split_ifs at h with h1 h2 h3 h4
    by_cases hjeq : j = i
    · subst hjeq
      simp only [bne_iff_ne, ne_eq, not_not, beq_iff_eq] at h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    · exact ih (i + 1) (acc + 4) h j (by omega) (by omega)

private theorem checkConflictK_sound (teacher : MATTeacher Alph U D)
    (hD : HasTrivialRightCongruence D) (T : ObsTable Alph U D) (hC : T.IsClosed)
    (cw : ConflictWitness T hC) {k : ℕ} {eDist : UPWord Alph} {q : ℕ}
    (h : checkConflictK teacher T hC cw k = some (eDist, q)) :
    q ≤ 2 + 4 * k ∧
    eDist.toWord ∉ D ∧
    eDist.periodLen ≤ maxPeriod T.E ∧
    eDist.len ≤ (2 * k + 3) * ((k + 1) * T.S.length * maxPeriod T.E) + maxPeriod T.E ∧
    ∃ rIdx v e₀, eDist = e₀.prepend v ∧ IsDistinguishingExperiment T hC rIdx v e₀ := by
  have hinv := (hasTrivialRightCongruence_iff_prefix_invariant D).1 hD
  have hx_notD : cw.ex.toWord ∉ D := T.E_disjoint_D cw.ex cw.ex_mem
  have hy_notD : cw.ey.toWord ∉ D := T.E_disjoint_D cw.ey cw.ey_mem
  have hP : 1 ≤ maxPeriod T.E := one_le_maxPeriod T.E
  let z' := repeatWord cw.x k ++ cw.z
  let w' := repeatWord cw.y k ++ cw.w
  have hz'_len : z'.length ≤ (k + 1) * T.S.length * maxPeriod T.E := by
    have hz1 : cw.z.length ≤ T.S.length * maxPeriod T.E :=
      cw.hz_len.trans (Nat.le_mul_of_pos_right _ hP)
    simp only [z', List.length_append, length_repeatWord]
    have hkx : k * cw.x.length ≤ k * (T.S.length * maxPeriod T.E) :=
      Nat.mul_le_mul_left k cw.hx_len
    nlinarith
  have hw'_len : w'.length ≤ (k + 1) * T.S.length * maxPeriod T.E := by
    have hw1 : cw.w.length ≤ T.S.length * maxPeriod T.E :=
      cw.hw_len.trans (Nat.le_mul_of_pos_right _ hP)
    simp only [w', List.length_append, length_repeatWord]
    have hky : k * cw.y.length ≤ k * (T.S.length * maxPeriod T.E) :=
      Nat.mul_le_mul_left k cw.hy_len
    nlinarith
  have hmtr_z' : (T.tableDA hC).mtr cw.sIdx z' = cw.tIdx := by
    rw [FLTS.mtr_append_eq, da_mtr_repeatWord_of_fixed cw.hloop_x, cw.hz]
  have hmtr_w' : (T.tableDA hC).mtr cw.tIdx w' = cw.sIdx := by
    rw [FLTS.mtr_append_eq, da_mtr_repeatWord_of_fixed cw.hloop_y, cw.hw]
  have hex_per : cw.ex.periodLen ≤ maxPeriod T.E := periodLen_le_maxPeriod cw.ex_mem
  have hey_per : cw.ey.periodLen ≤ maxPeriod T.E := periodLen_le_maxPeriod cw.ey_mem
  dsimp only [checkConflictK] at h
  split_ifs at h with h1 h2
  · rcases Option.some.inj h with ⟨rfl, rfl⟩
    have hinU : (T.S[cw.sIdx.1]'cw.sIdx.2 ++ z') ++ω cw.ey.toWord ∈ U := by
      have hnotD : (cw.ey.prepend (T.S[cw.sIdx.1]'cw.sIdx.2 ++ z')).toWord ∉ D := by
        rw [UPWord.toWord_prepend, hinv]; exact hy_notD
      simp only [beq_iff_eq] at h1
      rw [← UPWord.toWord_prepend]
      exact (teacher.member_eq_yes_iff hnotD).1 h1
    refine ⟨by omega, by rw [UPWord.toWord_prepend, hinv]; exact hy_notD, hey_per, ?_,
      cw.sIdx, z', cw.ey, rfl, ?_⟩
    · rw [UPWord.len_prepend, UPWord.len_eq_periodLen_of_u_nil cw.ey_u]
      nlinarith
    · rw [isDistinguishingExperiment_iff]
      refine ⟨hy_notD, ?_⟩
      rw [hmtr_z', cw.ey_toWord]
      exact iff_of_true cw.hty_out (by simpa [cw.ey_toWord] using hinU)
  · rcases Option.some.inj h with ⟨rfl, rfl⟩
    have hnotU : (T.S[cw.tIdx.1]'cw.tIdx.2 ++ w') ++ω cw.ex.toWord ∉ U := by
      have hnotD : (cw.ex.prepend (T.S[cw.tIdx.1]'cw.tIdx.2 ++ w')).toWord ∉ D := by
        rw [UPWord.toWord_prepend, hinv]; exact hx_notD
      simp only [bne_iff_ne, ne_eq] at h2
      rw [← UPWord.toWord_prepend]
      exact fun hm => h2 ((teacher.member_eq_yes_iff hnotD).2 hm)
    refine ⟨by omega, by rw [UPWord.toWord_prepend, hinv]; exact hx_notD, hex_per, ?_,
      cw.tIdx, w', cw.ex, rfl, ?_⟩
    · rw [UPWord.len_prepend, UPWord.len_eq_periodLen_of_u_nil cw.ex_u]
      nlinarith
    · rw [isDistinguishingExperiment_iff]
      refine ⟨hx_notD, ?_⟩
      rw [hmtr_w', cw.ex_toWord]
      exact iff_of_false (not_not.2 cw.hsx_in) (by simpa [cw.ex_toWord] using hnotU)
  · obtain ⟨hq, hD', hper, hlen, hex⟩ := checkConflictI_sound teacher hD T hC cw k 1 k 2 eDist q h
    refine ⟨hq, hD', hper, ?_, hex⟩
    have heq : 2 * (1 + k) + 1 = 2 * k + 3 := by omega
    rwa [heq] at hlen

private theorem checkConflictK_ne_none_at_index (teacher : MATTeacher Alph U D)
    (hD : HasTrivialRightCongruence D) (T : ObsTable Alph U D) (hC : T.IsClosed)
    {m₀ : ℕ} {A₀ : DA.Buchi (Fin m₀) Alph} (hW₀ : IsWeak A₀) (hU₀ : language A₀ = U)
    (cw : ConflictWitness T hC) :
    checkConflictK teacher T hC cw (dCongruenceIndex U D hD) ≠ none := by
  intro hnone
  let n := dCongruenceIndex U D hD
  let z' := repeatWord cw.x n ++ cw.z
  let w' := repeatWord cw.y n ++ cw.w
  have hinv := (hasTrivialRightCongruence_iff_prefix_invariant D).1 hD
  have hx_notD : cw.ex.toWord ∉ D := T.E_disjoint_D cw.ex cw.ex_mem
  have hy_notD : cw.ey.toWord ∉ D := T.E_disjoint_D cw.ey cw.ey_mem
  have hmtr_z' : (T.tableDA hC).mtr cw.sIdx z' = cw.tIdx := by
    rw [FLTS.mtr_append_eq, da_mtr_repeatWord_of_fixed cw.hloop_x, cw.hz]
  have hmtr_w' : (T.tableDA hC).mtr cw.tIdx w' = cw.sIdx := by
    rw [FLTS.mtr_append_eq, da_mtr_repeatWord_of_fixed cw.hloop_y, cw.hw]
  have hmtr_zw : ∀ j, (T.tableDA hC).mtr cw.sIdx (repeatWord (z' ++ w') j) = cw.sIdx :=
    da_mtr_repeatWord_of_fixed (by rw [FLTS.mtr_append_eq, hmtr_z', hmtr_w'])
  have hmtr_wz : ∀ j, (T.tableDA hC).mtr cw.tIdx (repeatWord (w' ++ z') j) = cw.tIdx :=
    da_mtr_repeatWord_of_fixed (by rw [FLTS.mtr_append_eq, hmtr_w', hmtr_z'])
  dsimp only [checkConflictK] at hnone
  split_ifs at hnone with h1 h2
  simp only [beq_iff_eq, bne_iff_ne, ne_eq, not_not] at h1 h2
  have hall := checkConflictI_none_spec teacher T hC cw z' w' 1 n 2 hnone
  obtain ⟨i, hi_le, hcase⟩ := exists_distinguishing_experiment T hC hD hW₀ hU₀ cw
  change (1 ≤ i ∧ IsDistinguishingExperiment T hC cw.sIdx (repeatWord (z' ++ w') i) cw.ex) ∨
    IsDistinguishingExperiment T hC cw.sIdx (repeatWord (z' ++ w') i ++ z') cw.ey ∨
    (1 ≤ i ∧ IsDistinguishingExperiment T hC cw.tIdx (repeatWord (w' ++ z') i) cw.ey) ∨
    IsDistinguishingExperiment T hC cw.tIdx (repeatWord (w' ++ z') i ++ w') cw.ex at hcase
  rcases hcase with ⟨hi1, hdist⟩ | hdist | ⟨hi1, hdist⟩ | hdist
  · have hmem := (hall i hi1 (by omega)).1
    have hnotD : (cw.ex.prepend (T.S[cw.sIdx.1]'cw.sIdx.2 ++
        repeatWord (z' ++ w') i)).toWord ∉ D := by
      rw [UPWord.toWord_prepend, hinv]; exact hx_notD
    have hinU : (T.S[cw.sIdx.1]'cw.sIdx.2 ++ repeatWord (z' ++ w') i) ++ω cw.ex.toWord ∈ U := by
      simpa [UPWord.toWord_prepend] using (teacher.member_eq_yes_iff hnotD).1 hmem
    have hd := (isDistinguishingExperiment_iff.1 hdist).2
    rw [hmtr_zw i, cw.ex_toWord] at hd
    exact hd.2 (by simpa [cw.ex_toWord] using hinU) cw.hsx_in
  · rcases Nat.eq_zero_or_pos i with rfl | hi1
    · have hnotD : (cw.ey.prepend (T.S[cw.sIdx.1]'cw.sIdx.2 ++ z')).toWord ∉ D := by
        rw [UPWord.toWord_prepend, hinv]; exact hy_notD
      have hd := (isDistinguishingExperiment_iff.1 hdist).2
      simp only [repeatWord_zero, List.nil_append, hmtr_z', cw.ey_toWord] at hd
      have hinU : (T.S[cw.sIdx.1]'cw.sIdx.2 ++ z') ++ω cw.ey.toWord ∈ U := by
        simpa [cw.ey_toWord] using hd.1 cw.hty_out
      exact h1 ((teacher.member_eq_yes_iff hnotD).2
        (by simpa [UPWord.toWord_prepend] using hinU))
    · have hmem := (hall i hi1 (by omega)).2.2.1
      have hnotD : (cw.ey.prepend (T.S[cw.sIdx.1]'cw.sIdx.2 ++
          repeatWord (z' ++ w') i ++ z')).toWord ∉ D := by
        rw [UPWord.toWord_prepend, hinv]; exact hy_notD
      have hd := (isDistinguishingExperiment_iff.1 hdist).2
      rw [FLTS.mtr_append_eq, hmtr_zw i, hmtr_z', cw.ey_toWord] at hd
      have hinU : (T.S[cw.sIdx.1]'cw.sIdx.2 ++ (repeatWord (z' ++ w') i ++ z')) ++ω
          cw.ey.toWord ∈ U := by
        simpa [cw.ey_toWord] using hd.1 cw.hty_out
      exact hmem ((teacher.member_eq_yes_iff hnotD).2
        (by simpa [UPWord.toWord_prepend, List.append_assoc] using hinU))
  · have hmem := (hall i hi1 (by omega)).2.2.2
    have hnotD : (cw.ey.prepend (T.S[cw.tIdx.1]'cw.tIdx.2 ++
        repeatWord (w' ++ z') i)).toWord ∉ D := by
      rw [UPWord.toWord_prepend, hinv]; exact hy_notD
    have hd := (isDistinguishingExperiment_iff.1 hdist).2
    rw [hmtr_wz i, cw.ey_toWord] at hd
    have hinU : (T.S[cw.tIdx.1]'cw.tIdx.2 ++ repeatWord (w' ++ z') i) ++ω cw.ey.toWord ∈ U := by
      simpa [cw.ey_toWord] using hd.1 cw.hty_out
    exact hmem ((teacher.member_eq_yes_iff hnotD).2
      (by simpa [UPWord.toWord_prepend] using hinU))
  · rcases Nat.eq_zero_or_pos i with rfl | hi1
    · have hnotD : (cw.ex.prepend (T.S[cw.tIdx.1]'cw.tIdx.2 ++ w')).toWord ∉ D := by
        rw [UPWord.toWord_prepend, hinv]; exact hx_notD
      have hinU : (T.S[cw.tIdx.1]'cw.tIdx.2 ++ w') ++ω cw.ex.toWord ∈ U := by
        simpa [UPWord.toWord_prepend] using (teacher.member_eq_yes_iff hnotD).1 h2
      have hd := (isDistinguishingExperiment_iff.1 hdist).2
      simp only [repeatWord_zero, List.nil_append, hmtr_w', cw.ex_toWord] at hd
      exact hd.2 (by simpa [cw.ex_toWord] using hinU) cw.hsx_in
    · have hmem := (hall i hi1 (by omega)).2.1
      have hnotD : (cw.ex.prepend (T.S[cw.tIdx.1]'cw.tIdx.2 ++
          repeatWord (w' ++ z') i ++ w')).toWord ∉ D := by
        rw [UPWord.toWord_prepend, hinv]; exact hx_notD
      have hinU : (T.S[cw.tIdx.1]'cw.tIdx.2 ++ (repeatWord (w' ++ z') i ++ w')) ++ω
          cw.ex.toWord ∈ U := by
        simpa [UPWord.toWord_prepend, List.append_assoc] using
          (teacher.member_eq_yes_iff hnotD).1 hmem
      have hd := (isDistinguishingExperiment_iff.1 hdist).2
      rw [FLTS.mtr_append_eq, hmtr_wz i, hmtr_w', cw.ex_toWord] at hd
      exact hd.2 (by simpa [cw.ex_toWord] using hinU) cw.hsx_in

/-- Complete specification of `resolveConflict`: for any WDBA-recognizable language `U` with
$n = \mathrm{ind}(\sim_{U, D})$, `resolveConflict` succeeds within budget $n$, asks at most
$2n^2 + 4n$ membership queries, preserves `maxPeriod T.E`, and returns a distinguishing experiment
of length polynomial in $(n, \mathrm{maxPeriod}(E))$. -/
theorem resolveConflict_spec (teacher : MATTeacher Alph U D) (hD : HasTrivialRightCongruence D)
    (T : ObsTable Alph U D) (hC : T.IsClosed)
    {m₀ : ℕ} {A₀ : DA.Buchi (Fin m₀) Alph} (hW₀ : IsWeak A₀) (hU₀ : language A₀ = U)
    (cw : ConflictWitness T hC) :
    let n := dCongruenceIndex U D hD
    ∃ eDist q,
      resolveConflict teacher T hC cw n = some (eDist, q) ∧
      q ≤ 2 * n * n + 4 * n ∧
      eDist.toWord ∉ D ∧
      eDist.periodLen ≤ maxPeriod T.E ∧
      eDist.len ≤ (2 * n + 3) * ((n + 1) * n * maxPeriod T.E) + maxPeriod T.E ∧
      ∃ rIdx v e₀, eDist = e₀.prepend v ∧ IsDistinguishingExperiment T hC rIdx v e₀ := by
  intro n
  have hfin : Finite (Quotient (dCongruence U D hD).eq) := by
    rw [← hU₀]
    exact (finite_dCongruence_and_index_le_card hD (dbaToMuller A₀)
      (by rw [language_dbaToMuller]; exact DEquiv.refl _ _)).1
  have hTle : T.S.length ≤ n := T.length_S_le_dCongruenceIndex hD hfin
  have hnpos : 1 ≤ n := le_trans T.length_S_pos hTle
  have hloop : ∀ k rem acc,
      1 ≤ k → 1 ≤ rem → k + rem = n + 1 → acc ≤ 2 * (k - 1) * (k - 1) + 4 * (k - 1) →
      ∃ eDist q,
        resolveConflictLoop teacher T hC cw k rem acc = some (eDist, q) ∧
        q ≤ 2 * n * n + 4 * n ∧
        eDist.toWord ∉ D ∧
        eDist.periodLen ≤ maxPeriod T.E ∧
        eDist.len ≤ (2 * n + 3) * ((n + 1) * n * maxPeriod T.E) + maxPeriod T.E ∧
        ∃ rIdx v e₀, eDist = e₀.prepend v ∧ IsDistinguishingExperiment T hC rIdx v e₀ := by
    intro k rem
    induction rem generalizing k with
    | zero => intro _ _ hrem _ _; omega
    | succ rem ih =>
      intro acc hk _ hsum hacc
      dsimp only [resolveConflictLoop]
      cases hck : checkConflictK teacher T hC cw k with
      | some res =>
        obtain ⟨eDist, q⟩ := res
        obtain ⟨hq, hD', hper, hlen, hex⟩ := checkConflictK_sound teacher hD T hC cw hck
        have hkn : k ≤ n := by omega
        set m := k - 1
        have hkm : k = m + 1 := by omega
        have hq_bound : acc + q ≤ 2 * n * n + 4 * n := by nlinarith
        have hlen_bound :
            eDist.len ≤ (2 * n + 3) * ((n + 1) * n * maxPeriod T.E) + maxPeriod T.E := by
          have h1 : (k + 1) * T.S.length ≤ (n + 1) * n := Nat.mul_le_mul (by omega) hTle
          have h2 : (k + 1) * T.S.length * maxPeriod T.E ≤ (n + 1) * n * maxPeriod T.E :=
            Nat.mul_le_mul_right _ h1
          have h3 : (2 * k + 3) * ((k + 1) * T.S.length * maxPeriod T.E) ≤
              (2 * n + 3) * ((n + 1) * n * maxPeriod T.E) :=
            Nat.mul_le_mul (by omega) h2
          omega
        exact ⟨eDist, acc + q, rfl, hq_bound, hD', hper, hlen_bound, hex⟩
      | none =>
        rcases Nat.eq_zero_or_pos rem with rfl | hrem
        · have hkn : k = n := by omega
          subst hkn
          exact (checkConflictK_ne_none_at_index teacher hD T hC hW₀ hU₀ cw hck).elim
        · apply ih (k + 1) (acc + (2 + 4 * k)) (by omega) hrem (by omega)
          set m := k - 1
          have hkm : k = m + 1 := by omega
          have hsub : k + 1 - 1 = k := by omega
          rw [hsub]
          nlinarith
  exact hloop 1 n 0 le_rfl hnpos (by omega) (by simp)

end ConflictResolution

end Papers.arxiv_2211_08787
