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

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.DA.Prod
public import Cslib.Computability.Languages.OmegaLanguage
public import Cslib.Foundations.Data.OmegaSequence.InfOcc
public import Cslib.Foundations.Data.OmegaSequence.Init
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Iterate
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Core Definitions for Deterministic $\omega$-Automata

Core definitions and foundational lemmas for Löding & Stachon (`arXiv:2211.08787`),
Section 2 (Preliminaries): deterministic co-Büchi (`DCA`) and parity (`DPA`) automata extending
`Cslib.Automata.DA`, reachability, MSCCs, weak deterministic Büchi automata (`IsWeak`),
transition-system homomorphisms/isomorphisms (`DAHom`, `DAIso`), ultimately periodic words
(`omegaRepeat`, `upWord`, `repeatWord`), and nontrivial strongly connected subsets.

## Main definitions

* `DCA`, `DPA`: deterministic co-Büchi and deterministic parity automata extending `DA`.
* `ReachableFrom`, `AllReachable`, `StronglyConnected`, `mscc`, `IsWeak`.
* `DAHom`, `DAIso`, `daEquivMap`: homomorphisms, isomorphisms, and transport of `DA`s.
* `omegaRepeat`, `upWord`, `repeatWord`: periodic and ultimately periodic $\omega$-words.
* `NonemptyPathIn`, `IsNontrivialSCC`: nontrivial strongly connected subsets.

## Main results

* `mem_infOcc_iff`, `mem_infOcc_iff_frequently`: membership characterizations for
  `ωSequence.infOcc`.
* `DAHom.infOcc_run_eq`: homomorphisms map infinity sets of runs by image.
* `infOcc_isNontrivialSCC`: the infinity set of any run in a finite `DA` is a nontrivial SCC.
* `exists_upWord_infOcc_eq`: every reachable nontrivial SCC in a finite `DA` is the exact infinity
  set of some ultimately periodic word.
-/

public section

namespace Papers.arxiv_2211_08787

open Cslib Cslib.Automata Cslib.Automata.ωAcceptor Filter Set
open scoped Cslib.ωSequence

universe u v w

/-! ### Deterministic co-Büchi and Parity Automata -/

/-- A deterministic co-Büchi automaton (DCA) extends a deterministic transition system `DA` with a
set of accepting states `accept`. An $\omega$-word is accepted iff its infinity set is contained in
`accept`. -/
@[ext]
structure DCA (State : Type u) (Symbol : Type v) extends DA State Symbol where
  /-- The set of accepting states. -/
  accept : Set State

/-- Co-Büchi acceptance: an $\omega$-word is accepted iff every state visited infinitely often lies
in `accept`. -/
instance {State : Type u} {Symbol : Type v} : ωAcceptor (DCA State Symbol) Symbol where
  Accepts a xs := (a.run xs).infOcc ⊆ a.accept

/-- Acceptance characterization for `DCA`. -/
theorem DCA.mem_language_iff {State : Type u} {Symbol : Type v}
    (a : DCA State Symbol) (xs : ωSequence Symbol) :
    xs ∈ language a ↔ (a.run xs).infOcc ⊆ a.accept :=
  Iff.rfl

/-- A deterministic parity automaton (DPA) extends a deterministic transition system `DA` with a
priority function `prio : State → ℕ`. An $\omega$-word is accepted iff the highest priority visited
infinitely often is even. -/
@[ext]
structure DPA (State : Type u) (Symbol : Type v) extends DA State Symbol where
  /-- The priority assignment on states. -/
  prio : State → ℕ

/-- Parity acceptance: an $\omega$-word is accepted iff the infinity set achieves a maximum priority
that is even. -/
instance {State : Type u} {Symbol : Type v} : ωAcceptor (DPA State Symbol) Symbol where
  Accepts a xs :=
    ∃ m : ℕ, Even m ∧
      (∃ q ∈ (a.run xs).infOcc, a.prio q = m) ∧
      (∀ q ∈ (a.run xs).infOcc, a.prio q ≤ m)

/-- Acceptance characterization for `DPA`. -/
theorem DPA.mem_language_iff {State : Type u} {Symbol : Type v}
    (a : DPA State Symbol) (xs : ωSequence Symbol) :
    xs ∈ language a ↔
      ∃ m : ℕ, Even m ∧
        (∃ q ∈ (a.run xs).infOcc, a.prio q = m) ∧
        (∀ q ∈ (a.run xs).infOcc, a.prio q ≤ m) :=
  Iff.rfl

/-- The number of distinct priorities used by a finite `DPA`. -/
@[expose]
def DPA.numPriorities {State : Type u} {Symbol : Type v} [Fintype State]
    (a : DPA State Symbol) : ℕ :=
  (Finset.univ.image a.prio).card

/-- View a deterministic Büchi automaton as a `DPA` with priorities `2` (accepting) and `1`
(non-accepting). -/
@[expose]
noncomputable def dbaToDPA {State : Type u} {Symbol : Type v}
    (a : DA.Buchi State Symbol) : DPA State Symbol where
  toDA := a.toDA
  prio q := by classical exact if q ∈ a.accept then 2 else 1

/-- The underlying transition system of `dbaToDPA a` is `a.toDA`. -/
@[simp]
theorem dbaToDPA_toDA {State : Type u} {Symbol : Type v} (a : DA.Buchi State Symbol) :
    (dbaToDPA a).toDA = a.toDA :=
  rfl

/-- Priority of a state in `dbaToDPA a`: `2` on accepting states and `1` otherwise. -/
theorem dbaToDPA_prio {State : Type u} {Symbol : Type v} (a : DA.Buchi State Symbol) (q : State) :
    (dbaToDPA a).prio q = by classical exact if q ∈ a.accept then 2 else 1 :=
  rfl

/-- View a deterministic co-Büchi automaton as a `DPA` with priorities `0` (accepting) and `1`
(non-accepting). -/
@[expose]
noncomputable def dcaToDPA {State : Type u} {Symbol : Type v}
    (a : DCA State Symbol) : DPA State Symbol where
  toDA := a.toDA
  prio q := by classical exact if q ∈ a.accept then 0 else 1

/-- The underlying transition system of `dcaToDPA a` is `a.toDA`. -/
@[simp]
theorem dcaToDPA_toDA {State : Type u} {Symbol : Type v} (a : DCA State Symbol) :
    (dcaToDPA a).toDA = a.toDA :=
  rfl

/-- Priority of a state in `dcaToDPA a`: `0` on accepting states and `1` otherwise. -/
theorem dcaToDPA_prio {State : Type u} {Symbol : Type v} (a : DCA State Symbol) (q : State) :
    (dcaToDPA a).prio q = by classical exact if q ∈ a.accept then 0 else 1 :=
  rfl

/-- The dual DCA of a DBA, obtained by complementing the accepting state set. -/
@[expose]
def dbaComplDCA {State : Type u} {Symbol : Type v}
    (a : DA.Buchi State Symbol) : DCA State Symbol where
  toDA := a.toDA
  accept := a.acceptᶜ

/-- The dual DBA of a DCA, obtained by complementing the accepting state set. -/
@[expose]
def dcaComplDBA {State : Type u} {Symbol : Type v}
    (a : DCA State Symbol) : DA.Buchi State Symbol where
  toDA := a.toDA
  accept := a.acceptᶜ

/-- The underlying transition system of `dcaComplDBA a` is `a.toDA`. -/
@[simp]
theorem dcaComplDBA_toDA {State : Type u} {Symbol : Type v} (a : DCA State Symbol) :
    (dcaComplDBA a).toDA = a.toDA :=
  rfl

/-- Accepting states of `dcaComplDBA a` are the complement of `a.accept`. -/
@[simp]
theorem dcaComplDBA_accept {State : Type u} {Symbol : Type v} (a : DCA State Symbol) :
    (dcaComplDBA a).accept = a.acceptᶜ :=
  rfl

/-- View a `DPA` as a deterministic Muller automaton. -/
@[expose]
def dpaToMuller {State : Type u} {Symbol : Type v}
    (a : DPA State Symbol) : DA.Muller State Symbol where
  toDA := a.toDA
  accept := { S | ∃ m : ℕ, Even m ∧ (∃ q ∈ S, a.prio q = m) ∧ (∀ q ∈ S, a.prio q ≤ m) }

/-- View a `DA.Buchi` automaton as a deterministic Muller automaton. -/
@[expose]
def dbaToMuller {State : Type u} {Symbol : Type v}
    (a : DA.Buchi State Symbol) : DA.Muller State Symbol where
  toDA := a.toDA
  accept := { S | (S ∩ a.accept).Nonempty }

/-- View a `DCA` as a deterministic Muller automaton. -/
@[expose]
def dcaToMuller {State : Type u} {Symbol : Type v}
    (a : DCA State Symbol) : DA.Muller State Symbol where
  toDA := a.toDA
  accept := { S | S ⊆ a.accept }

/-- Membership in `ωSequence.infOcc` in terms of `Filter.Frequently`. -/
theorem mem_infOcc_iff_frequently {α : Type u} {xs : ωSequence α} {x : α} :
    x ∈ xs.infOcc ↔ ∃ᶠ k in atTop, xs k = x :=
  Iff.rfl

/-- Membership in `ωSequence.infOcc` in terms of arbitrarily large indices. -/
theorem mem_infOcc_iff {α : Type u} {xs : ωSequence α} {x : α} :
    x ∈ xs.infOcc ↔ ∀ N : ℕ, ∃ k ≥ N, xs k = x :=
  Filter.frequently_atTop

/-- In a finite state space, the infinity set of any $\omega$-sequence is nonempty. -/
theorem infOcc_nonempty_of_finite {α : Type u} [Finite α] (xs : ωSequence α) :
    xs.infOcc.Nonempty := by
  have h : ∃ᶠ k in atTop, xs k ∈ (Set.univ : Set α) := Filter.Frequently.of_forall fun _ => trivial
  rw [ωSequence.frequently_in_finite_type] at h
  obtain ⟨x, -, hx⟩ := h
  exact ⟨x, hx⟩

/-- In a finite state space, every $\omega$-sequence eventually stays inside its infinity set. -/
theorem eventually_mem_infOcc {α : Type u} [Finite α] (xs : ωSequence α) :
    ∀ᶠ k in atTop, xs k ∈ xs.infOcc := by
  by_contra h
  rw [Filter.not_eventually] at h
  have h' : ∃ᶠ k in atTop, xs k ∈ xs.infOccᶜ := h
  rw [ωSequence.frequently_in_finite_type] at h'
  obtain ⟨x, hxnot, hfreq⟩ := h'
  exact hxnot hfreq

/-- Dropping a finite prefix does not change the infinity set of an $\omega$-sequence. -/
theorem infOcc_drop {α : Type u} (xs : ωSequence α) (n : ℕ) :
    (xs.drop n).infOcc = xs.infOcc := by
  ext x
  simp only [mem_infOcc_iff, ωSequence.get_drop]
  constructor
  · intro h N
    obtain ⟨k, hk, hkx⟩ := h N
    exact ⟨n + k, by omega, hkx⟩
  · intro h N
    obtain ⟨k, hk, hkx⟩ := h (n + N)
    refine ⟨k - n, by omega, ?_⟩
    have : n + (k - n) = k := by omega
    rwa [this]

/-- Prepending a finite prefix does not change the infinity set of an $\omega$-sequence. -/
theorem infOcc_append {α : Type u} (w : List α) (xs : ωSequence α) :
    (w ++ω xs).infOcc = xs.infOcc := by
  rw [← infOcc_drop (w ++ω xs) w.length, ωSequence.drop_append_ωSequence]

/-- Mapping an $\omega$-sequence over a finite type maps its infinity set by image. -/
theorem infOcc_map_of_finite {α : Type u} {β : Type v} [Finite α]
    (f : α → β) (xs : ωSequence α) :
    (xs.map f).infOcc = f '' xs.infOcc := by
  ext y
  simp only [mem_infOcc_iff_frequently, Set.mem_image]
  constructor
  · intro hy
    have h : ∃ᶠ k in atTop, xs k ∈ f ⁻¹' {y} := by
      simpa only [Set.mem_preimage, Set.mem_singleton_iff, ωSequence.get_map] using hy
    rw [ωSequence.frequently_in_finite_type] at h
    obtain ⟨x, hx, hfreq⟩ := h
    exact ⟨x, hfreq, hx⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx.mono fun k hk => by simp only [ωSequence.get_map, hk]

/-- For a finite `DA.Buchi`, acceptance is equivalent to the infinity set intersecting `accept`. -/
theorem buchi_mem_language_iff_infOcc {State : Type u} {Symbol : Type v} [Finite State]
    (a : DA.Buchi State Symbol) (xs : ωSequence Symbol) :
    xs ∈ language a ↔ ((a.run xs).infOcc ∩ a.accept).Nonempty := by
  change (∃ᶠ k in atTop, a.run xs k ∈ a.accept) ↔ _
  rw [ωSequence.frequently_in_finite_type]
  constructor
  · rintro ⟨q, hq, hfreq⟩
    exact ⟨q, hfreq, hq⟩
  · rintro ⟨q, hfreq, hq⟩
    exact ⟨q, hq, hfreq⟩

/-- A finite `DA.Buchi` and its dual `DCA` recognize complementary languages. -/
theorem language_dbaComplDCA {State : Type u} {Symbol : Type v} [Finite State]
    (a : DA.Buchi State Symbol) :
    language (dbaComplDCA a) = (language a)ᶜ := by
  apply Cslib.ωLanguage.mem_ext
  intro xs
  rw [Cslib.ωLanguage.mem_compl, buchi_mem_language_iff_infOcc, DCA.mem_language_iff]
  change (a.run xs).infOcc ⊆ a.acceptᶜ ↔ ¬ ((a.run xs).infOcc ∩ a.accept).Nonempty
  rw [Set.subset_compl_iff_disjoint_right, Set.disjoint_iff_inter_eq_empty,
    Set.not_nonempty_iff_eq_empty]

/-- A finite `DCA` and its dual `DA.Buchi` recognize complementary languages. -/
theorem language_dcaComplDBA {State : Type u} {Symbol : Type v} [Finite State]
    (a : DCA State Symbol) :
    language (dcaComplDBA a) = (language a)ᶜ := by
  apply Cslib.ωLanguage.mem_ext
  intro xs
  rw [Cslib.ωLanguage.mem_compl, buchi_mem_language_iff_infOcc, DCA.mem_language_iff]
  change ((a.run xs).infOcc ∩ a.acceptᶜ).Nonempty ↔ ¬ ((a.run xs).infOcc ⊆ a.accept)
  rw [Set.not_subset]
  constructor
  · rintro ⟨q, hq, hqn⟩; exact ⟨q, hq, hqn⟩
  · rintro ⟨q, hq, hqn⟩; exact ⟨q, hq, hqn⟩

/-- Converting a finite `DA.Buchi` to a `DPA` preserves the recognized language. -/
theorem language_dbaToDPA {State : Type u} {Symbol : Type v} [Finite State]
    (a : DA.Buchi State Symbol) :
    language (dbaToDPA a) = language a := by
  classical
  apply Cslib.ωLanguage.mem_ext
  intro xs
  rw [DPA.mem_language_iff, buchi_mem_language_iff_infOcc]
  change (∃ m, Even m ∧ (∃ q ∈ (a.run xs).infOcc, (if q ∈ a.accept then 2 else 1) = m) ∧
    (∀ q ∈ (a.run xs).infOcc, (if q ∈ a.accept then 2 else 1) ≤ m)) ↔ _
  constructor
  · rintro ⟨m, hm, ⟨q, hq, hqm⟩, -⟩
    by_cases hqa : q ∈ a.accept
    · exact ⟨q, hq, hqa⟩
    · simp only [hqa, ↓reduceIte] at hqm
      subst hqm
      exact (Nat.not_even_one hm).elim
  · rintro ⟨q, hq, hqa⟩
    refine ⟨2, even_two, ⟨q, hq, by simp [hqa]⟩, fun p _ => ?_⟩
    split_ifs <;> omega

/-- Converting a finite `DCA` to a `DPA` preserves the recognized language. -/
theorem language_dcaToDPA {State : Type u} {Symbol : Type v} [Finite State]
    (a : DCA State Symbol) :
    language (dcaToDPA a) = language a := by
  classical
  apply Cslib.ωLanguage.mem_ext
  intro xs
  rw [DPA.mem_language_iff, DCA.mem_language_iff]
  change (∃ m, Even m ∧ (∃ q ∈ (a.run xs).infOcc, (if q ∈ a.accept then 0 else 1) = m) ∧
    (∀ q ∈ (a.run xs).infOcc, (if q ∈ a.accept then 0 else 1) ≤ m)) ↔ _
  constructor
  · rintro ⟨m, hm, ⟨q, hq, hqm⟩, hle⟩ p hp
    by_contra hpa
    have h1 : 1 ≤ m := by simpa [hpa] using hle p hp
    have hmle : m ≤ 1 := by
      rw [← hqm]; split_ifs <;> omega
    have hm1 : m = 1 := by omega
    subst hm1
    exact Nat.not_even_one hm
  · intro hsub
    obtain ⟨q, hq⟩ := infOcc_nonempty_of_finite (a.run xs)
    refine ⟨0, Even.zero, ⟨q, hq, by simp [hsub hq]⟩, fun p hp => ?_⟩
    simp [hsub hp]

/-- Converting a `DPA` to a Muller automaton preserves its language. -/
theorem language_dpaToMuller {State : Type u} {Symbol : Type v}
    (a : DPA State Symbol) :
    language (dpaToMuller a) = language a :=
  rfl

/-- Converting a finite `DA.Buchi` to a Muller automaton preserves its language. -/
theorem language_dbaToMuller {State : Type u} {Symbol : Type v} [Finite State]
    (a : DA.Buchi State Symbol) :
    language (dbaToMuller a) = language a := by
  apply Cslib.ωLanguage.mem_ext
  intro xs
  exact (buchi_mem_language_iff_infOcc a xs).symm

/-- Converting a `DCA` to a Muller automaton preserves its language. -/
theorem language_dcaToMuller {State : Type u} {Symbol : Type v}
    (a : DCA State Symbol) :
    language (dcaToMuller a) = language a :=
  rfl

/-- In a finite `DPA`, rejection is equivalent to the maximum infinity-set priority being odd. -/
theorem DPA.notMem_language_iff {State : Type u} {Symbol : Type v} [Finite State]
    (a : DPA State Symbol) (xs : ωSequence Symbol) :
    xs ∉ language a ↔
      ∃ m : ℕ, Odd m ∧
        (∃ q ∈ (a.run xs).infOcc, a.prio q = m) ∧
        (∀ q ∈ (a.run xs).infOcc, a.prio q ≤ m) := by
  classical
  have hne : ((a.run xs).infOcc.toFinite.toFinset.image a.prio).Nonempty := by
    obtain ⟨q, hq⟩ := infOcc_nonempty_of_finite (a.run xs)
    exact ⟨a.prio q, Finset.mem_image.2 ⟨q, (Set.Finite.mem_toFinset _).2 hq, rfl⟩⟩
  set M := ((a.run xs).infOcc.toFinite.toFinset.image a.prio).max' hne
  have hM_mem : ∃ q ∈ (a.run xs).infOcc, a.prio q = M := by
    have hm := Finset.max'_mem _ hne
    rw [Finset.mem_image] at hm
    obtain ⟨q, hq, hqM⟩ := hm
    exact ⟨q, (Set.Finite.mem_toFinset _).1 hq, hqM⟩
  have hM_le : ∀ q ∈ (a.run xs).infOcc, a.prio q ≤ M := fun q hq =>
    Finset.le_max' _ _ (Finset.mem_image.2 ⟨q, (Set.Finite.mem_toFinset _).2 hq, rfl⟩)
  rw [DPA.mem_language_iff]
  constructor
  · intro hnot
    refine ⟨M, ?_, hM_mem, hM_le⟩
    rw [← Nat.not_even_iff_odd]
    intro heven
    exact hnot ⟨M, heven, hM_mem, hM_le⟩
  · rintro ⟨m, hm_odd, ⟨q₁, hq₁, hqm⟩, hm_le⟩ ⟨m', hm'_even, ⟨q₂, hq₂, hqm'⟩, hm'_le⟩
    have h1 : m ≤ m' := hqm ▸ hm'_le q₁ hq₁
    have h2 : m' ≤ m := hqm' ▸ hm_le q₂ hq₂
    have heq : m = m' := le_antisymm h1 h2
    subst heq
    exact (Nat.not_even_iff_odd.2 hm_odd) hm'_even

/-- In a finite `DPA`, the maximum priority of the infinity set is unique. -/
theorem DPA.exists_unique_max_prio {State : Type u} {Symbol : Type v} [Finite State]
    (a : DPA State Symbol) (xs : ωSequence Symbol) :
    ∃! m : ℕ, (∃ q ∈ (a.run xs).infOcc, a.prio q = m) ∧
      (∀ q ∈ (a.run xs).infOcc, a.prio q ≤ m) := by
  classical
  have hne : ((a.run xs).infOcc.toFinite.toFinset.image a.prio).Nonempty := by
    obtain ⟨q, hq⟩ := infOcc_nonempty_of_finite (a.run xs)
    exact ⟨a.prio q, Finset.mem_image.2 ⟨q, (Set.Finite.mem_toFinset _).2 hq, rfl⟩⟩
  refine ⟨((a.run xs).infOcc.toFinite.toFinset.image a.prio).max' hne, ?_, ?_⟩
  · refine ⟨?_, fun q hq => Finset.le_max' _ _
      (Finset.mem_image.2 ⟨q, (Set.Finite.mem_toFinset _).2 hq, rfl⟩)⟩
    obtain ⟨q, hq, hqm⟩ := Finset.mem_image.1 (Finset.max'_mem _ hne)
    exact ⟨q, (Set.Finite.mem_toFinset _).1 hq, hqm⟩
  · rintro m ⟨⟨q₁, hq₁, hqm⟩, hle⟩
    obtain ⟨q₂, hq₂, hq₂m⟩ := Finset.mem_image.1 (Finset.max'_mem _ hne)
    have h1 : m ≤ ((a.run xs).infOcc.toFinite.toFinset.image a.prio).max' hne :=
      hqm ▸ Finset.le_max' _ _ (Finset.mem_image.2 ⟨q₁, (Set.Finite.mem_toFinset _).2 hq₁, rfl⟩)
    have h2 : ((a.run xs).infOcc.toFinite.toFinset.image a.prio).max' hne ≤ m :=
      hq₂m ▸ hle q₂ ((Set.Finite.mem_toFinset _).1 hq₂)
    exact le_antisymm h1 h2

/-! ### Transition System Reachability, MSCCs, WDBAs, and Homomorphisms -/

section TransitionSystems

variable {State : Type u} {State' : Type w} {Symbol : Type v}

/-- State `q` is reachable from `p` in `T` via some finite word. -/
def ReachableFrom (T : DA State Symbol) (p q : State) : Prop :=
  ∃ w : List Symbol, T.mtr p w = q

/-- Characterization of `ReachableFrom`. -/
theorem reachableFrom_iff {T : DA State Symbol} {p q : State} :
    ReachableFrom T p q ↔ ∃ w : List Symbol, T.mtr p w = q :=
  Iff.rfl

/-- All states of `T` are reachable from its initial state. -/
def AllReachable (T : DA State Symbol) : Prop :=
  ∀ q : State, ReachableFrom T T.start q

/-- Characterization of `AllReachable`. -/
theorem allReachable_iff {T : DA State Symbol} :
    AllReachable T ↔ ∀ q : State, ReachableFrom T T.start q :=
  Iff.rfl

/-- Extract a witnessing word from `AllReachable`. -/
theorem AllReachable.exists_word {T : DA State Symbol} (h : AllReachable T) (q : State) :
    ∃ w : List Symbol, T.mtr T.start w = q :=
  h q

/-- Two states `p` and `q` are strongly connected in `T` if each is reachable from the other. -/
def StronglyConnected (T : DA State Symbol) (p q : State) : Prop :=
  ReachableFrom T p q ∧ ReachableFrom T q p

/-- Characterization of `StronglyConnected`. -/
theorem stronglyConnected_iff {T : DA State Symbol} {p q : State} :
    StronglyConnected T p q ↔ ReachableFrom T p q ∧ ReachableFrom T q p :=
  Iff.rfl

/-- The maximal strongly connected component (MSCC) of a state `q` in `T`. -/
def mscc (T : DA State Symbol) (q : State) : Set State :=
  { p | StronglyConnected T q p }

/-- Reachability is reflexive. -/
theorem reachableFrom_refl (T : DA State Symbol) (p : State) :
    ReachableFrom T p p :=
  ⟨[], rfl⟩

/-- Reachability is transitive. -/
theorem reachableFrom_trans {T : DA State Symbol} {p q r : State}
    (hpq : ReachableFrom T p q) (hqr : ReachableFrom T q r) :
    ReachableFrom T p r := by
  obtain ⟨u, rfl⟩ := hpq
  obtain ⟨v, rfl⟩ := hqr
  exact ⟨u ++ v, by rw [FLTS.mtr_append_eq]⟩

/-- One-step reachability along a transition. -/
theorem reachableFrom_tr (T : DA State Symbol) (p : State) (a : Symbol) :
    ReachableFrom T p (T.tr p a) :=
  ⟨[a], rfl⟩

/-- Strong connectivity is reflexive. -/
theorem stronglyConnected_refl (T : DA State Symbol) (p : State) :
    StronglyConnected T p p :=
  ⟨reachableFrom_refl T p, reachableFrom_refl T p⟩

/-- Strong connectivity is symmetric. -/
theorem stronglyConnected_symm {T : DA State Symbol} {p q : State}
    (h : StronglyConnected T p q) : StronglyConnected T q p :=
  ⟨h.2, h.1⟩

/-- Strong connectivity is transitive. -/
theorem stronglyConnected_trans {T : DA State Symbol} {p q r : State}
    (hpq : StronglyConnected T p q) (hqr : StronglyConnected T q r) :
    StronglyConnected T p r :=
  ⟨reachableFrom_trans hpq.1 hqr.1, reachableFrom_trans hqr.2 hpq.2⟩

/-- Membership in an MSCC. -/
theorem mem_mscc_iff {T : DA State Symbol} {p q : State} :
    p ∈ mscc T q ↔ StronglyConnected T q p :=
  Iff.rfl

/-- Every state belongs to its own MSCC. -/
theorem mem_mscc_self (T : DA State Symbol) (q : State) :
    q ∈ mscc T q :=
  stronglyConnected_refl T q

/-- Two strongly connected states have the same MSCC. -/
theorem mscc_eq_of_stronglyConnected {T : DA State Symbol} {p q : State}
    (h : StronglyConnected T p q) : mscc T p = mscc T q := by
  ext r
  exact ⟨fun hr => stronglyConnected_trans (stronglyConnected_symm h) hr,
    fun hr => stronglyConnected_trans h hr⟩

/-- A deterministic Büchi automaton is weak (a WDBA) iff every MSCC is either contained in the
accepting set or disjoint from it. -/
def IsWeak (a : DA.Buchi State Symbol) : Prop :=
  ∀ q : State, mscc a.toDA q ⊆ a.accept ∨ Disjoint (mscc a.toDA q) a.accept

/-- Equivalent pairwise formulation of weakness: strongly connected states agree on acceptance. -/
theorem isWeak_iff (a : DA.Buchi State Symbol) :
    IsWeak a ↔ ∀ p q : State, StronglyConnected a.toDA p q → (p ∈ a.accept ↔ q ∈ a.accept) := by
  constructor
  · intro hw p q hpq
    rcases hw p with hsub | hdisj
    · exact ⟨fun _ => hsub hpq, fun _ => hsub (mem_mscc_self a.toDA p)⟩
    · have hp : p ∉ a.accept := Set.disjoint_left.1 hdisj (mem_mscc_self a.toDA p)
      have hq : q ∉ a.accept := Set.disjoint_left.1 hdisj hpq
      exact ⟨fun h => (hp h).elim, fun h => (hq h).elim⟩
  · intro h q
    by_cases hq : q ∈ a.accept
    · left
      intro p hp
      exact (h q p hp).1 hq
    · right
      rw [Set.disjoint_left]
      intro p hp hpa
      exact hq ((h q p hp).2 hpa)

/-- A homomorphism of deterministic transition systems preserves the initial state and all
transitions. -/
@[ext]
structure DAHom (T₁ : DA State Symbol) (T₂ : DA State' Symbol) where
  /-- The underlying map on states. -/
  toFun : State → State'
  /-- Preservation of the initial state. -/
  map_start : toFun T₁.start = T₂.start
  /-- Preservation of transitions. -/
  map_tr : ∀ q a, toFun (T₁.tr q a) = T₂.tr (toFun q) a

instance {T₁ : DA State Symbol} {T₂ : DA State' Symbol} :
    FunLike (DAHom T₁ T₂) State State' where
  coe := DAHom.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
theorem DAHom.coe_mk {T₁ : DA State Symbol} {T₂ : DA State' Symbol}
    (f : State → State') (hs : f T₁.start = T₂.start)
    (ht : ∀ q a, f (T₁.tr q a) = T₂.tr (f q) a) (q : State) :
    (DAHom.mk f hs ht : DAHom T₁ T₂) q = f q :=
  rfl

@[simp]
theorem DAHom.apply_start {T₁ : DA State Symbol} {T₂ : DA State' Symbol}
    (h : DAHom T₁ T₂) : h T₁.start = T₂.start :=
  h.map_start

@[simp]
theorem DAHom.apply_tr {T₁ : DA State Symbol} {T₂ : DA State' Symbol}
    (h : DAHom T₁ T₂) (q : State) (a : Symbol) :
    h (T₁.tr q a) = T₂.tr (h q) a :=
  h.map_tr q a

/-- The identity homomorphism on a transition system. -/
@[expose]
def DAHom.id (T : DA State Symbol) : DAHom T T where
  toFun := _root_.id
  map_start := rfl
  map_tr _ _ := rfl

/-- Composition of transition-system homomorphisms. -/
@[expose]
def DAHom.comp {Q₃ : Type*} {T₁ : DA State Symbol} {T₂ : DA State' Symbol}
    {T₃ : DA Q₃ Symbol} (g : DAHom T₂ T₃) (f : DAHom T₁ T₂) : DAHom T₁ T₃ where
  toFun q := g (f q)
  map_start := by rw [f.apply_start, g.apply_start]
  map_tr q a := by rw [f.apply_tr, g.apply_tr]

/-- Homomorphisms commute with the extended transition function `mtr`. -/
theorem DAHom.map_mtr {T₁ : DA State Symbol} {T₂ : DA State' Symbol}
    (h : DAHom T₁ T₂) (q : State) (w : List Symbol) :
    h (T₁.mtr q w) = T₂.mtr (h q) w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    change h (T₁.mtr (T₁.tr q a) w) = T₂.mtr (T₂.tr (h q) a) w
    rw [ih, h.apply_tr]

/-- Homomorphisms map runs in `T₁` to runs in `T₂`. -/
theorem DAHom.map_run {T₁ : DA State Symbol} {T₂ : DA State' Symbol}
    (h : DAHom T₁ T₂) (xs : ωSequence Symbol) :
    (T₁.run xs).map h = T₂.run xs := by
  ext n
  induction n with
  | zero => exact h.apply_start
  | succ n ih =>
    simp only [ωSequence.get_map, DA.run_succ] at ih ⊢
    rw [h.apply_tr, ih]

/-- For finite `State`, homomorphisms map infinity sets of runs by image. -/
theorem DAHom.infOcc_run_eq {T₁ : DA State Symbol} {T₂ : DA State' Symbol} [Finite State]
    (h : DAHom T₁ T₂) (xs : ωSequence Symbol) :
    (T₂.run xs).infOcc = h '' (T₁.run xs).infOcc := by
  rw [← h.map_run xs, infOcc_map_of_finite]

/-- An isomorphism of deterministic transition systems is a bijective homomorphism. -/
@[ext]
structure DAIso (T₁ : DA State Symbol) (T₂ : DA State' Symbol) where
  /-- The underlying bijection on states. -/
  toEquiv : State ≃ State'
  /-- Preservation of the initial state. -/
  map_start : toEquiv T₁.start = T₂.start
  /-- Preservation of transitions. -/
  map_tr : ∀ q a, toEquiv (T₁.tr q a) = T₂.tr (toEquiv q) a

/-- Underlying homomorphism of a transition-system isomorphism. -/
@[expose]
def DAIso.toHom {T₁ : DA State Symbol} {T₂ : DA State' Symbol}
    (e : DAIso T₁ T₂) : DAHom T₁ T₂ where
  toFun := e.toEquiv
  map_start := e.map_start
  map_tr := e.map_tr

@[simp]
theorem DAIso.toHom_apply {T₁ : DA State Symbol} {T₂ : DA State' Symbol}
    (e : DAIso T₁ T₂) (q : State) : e.toHom q = e.toEquiv q :=
  rfl

/-- Isomorphisms commute with the extended transition function `mtr`. -/
theorem DAIso.map_mtr {T₁ : DA State Symbol} {T₂ : DA State' Symbol}
    (e : DAIso T₁ T₂) (q : State) (w : List Symbol) :
    e.toEquiv (T₁.mtr q w) = T₂.mtr (e.toEquiv q) w :=
  e.toHom.map_mtr q w

/-- Reflexivity of transition-system isomorphism. -/
@[expose]
def DAIso.refl (T : DA State Symbol) : DAIso T T where
  toEquiv := Equiv.refl State
  map_start := rfl
  map_tr _ _ := rfl

/-- Symmetry of transition-system isomorphism. -/
@[expose]
def DAIso.symm {T₁ : DA State Symbol} {T₂ : DA State' Symbol}
    (e : DAIso T₁ T₂) : DAIso T₂ T₁ where
  toEquiv := e.toEquiv.symm
  map_start := e.toEquiv.symm_apply_eq.2 e.map_start.symm
  map_tr q a := by
    apply e.toEquiv.injective
    rw [e.toEquiv.apply_symm_apply, e.map_tr, e.toEquiv.apply_symm_apply]

/-- Transitivity of transition-system isomorphism. -/
@[expose]
def DAIso.trans {Q₃ : Type*} {T₁ : DA State Symbol} {T₂ : DA State' Symbol}
    {T₃ : DA Q₃ Symbol} (e₁ : DAIso T₁ T₂) (e₂ : DAIso T₂ T₃) : DAIso T₁ T₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_start := by simp [e₁.map_start, e₂.map_start]
  map_tr q a := by simp [e₁.map_tr, e₂.map_tr]

/-- A bijective homomorphism induces an isomorphism. -/
@[expose]
noncomputable def DAIso.ofBijective {T₁ : DA State Symbol} {T₂ : DA State' Symbol}
    (h : DAHom T₁ T₂) (hb : Function.Bijective h) : DAIso T₁ T₂ where
  toEquiv := Equiv.ofBijective h hb
  map_start := h.apply_start
  map_tr := h.apply_tr

/-- Transport a `DA` along a state equivalence. -/
@[expose]
def daEquivMap (T : DA State Symbol) (e : State ≃ State') : DA State' Symbol where
  tr q a := e (T.tr (e.symm q) a)
  start := e T.start

/-- The canonical isomorphism between `T` and `daEquivMap T e`. -/
@[expose]
def daEquivMapIso (T : DA State Symbol) (e : State ≃ State') : DAIso T (daEquivMap T e) where
  toEquiv := e
  map_start := rfl
  map_tr q a := by simp [daEquivMap]

/-- The underlying equivalence of `daEquivMapIso T e` is `e`. -/
@[simp]
theorem daEquivMapIso_toEquiv (T : DA State Symbol) (e : State ≃ State') :
    (daEquivMapIso T e).toEquiv = e :=
  rfl

/-- Runs of a `DA` after a finite prefix `w` start at `T.mtr T.start w`. -/
theorem da_run_append_add (T : DA State Symbol) (w : List Symbol) (xs : ωSequence Symbol) :
    ∀ n : ℕ, T.run (w ++ω xs) (w.length + n) = T.mtr (T.mtr T.start w) (xs.extract 0 n) := by
  intro n
  rw [← DA.mtr_extract_eq_run, ωSequence.extract_append_zero_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, FLTS.mtr_append_eq]

/-- Runs from two words leading to the same state agree after those prefixes. -/
theorem da_run_append_eq_of_mtr_eq {T : DA State Symbol} {u v : List Symbol}
    (huv : T.mtr T.start u = T.mtr T.start v) (xs : ωSequence Symbol) (n : ℕ) :
    T.run (u ++ω xs) (u.length + n) = T.run (v ++ω xs) (v.length + n) := by
  rw [da_run_append_add, da_run_append_add, huv]

/-- Infinity sets of `u ++ω xs` and `v ++ω xs` agree when `u` and `v` reach the same state. -/
theorem da_infOcc_run_append_eq_of_mtr_eq {T : DA State Symbol} {u v : List Symbol}
    (huv : T.mtr T.start u = T.mtr T.start v) (xs : ωSequence Symbol) :
    (T.run (u ++ω xs)).infOcc = (T.run (v ++ω xs)).infOcc := by
  rw [← infOcc_drop (T.run (u ++ω xs)) u.length, ← infOcc_drop (T.run (v ++ω xs)) v.length]
  congr 1
  ext n
  simp only [ωSequence.get_drop]
  exact da_run_append_eq_of_mtr_eq huv xs n

/-- In a product `DA`, the run is the zipped pair of component runs. -/
theorem da_prod_run (T₁ : DA State Symbol) (T₂ : DA State' Symbol)
    (xs : ωSequence Symbol) (n : ℕ) :
    (T₁.prod T₂).run xs n = (T₁.run xs n, T₂.run xs n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [DA.run_succ, ih]
    rfl

/-- First projection homomorphism from a product transition system. -/
@[expose]
def prodFstHom (T₁ : DA State Symbol) (T₂ : DA State' Symbol) :
    DAHom (T₁.prod T₂) T₁ where
  toFun := Prod.fst
  map_start := rfl
  map_tr _ _ := rfl

/-- Second projection homomorphism from a product transition system. -/
@[expose]
def prodSndHom (T₁ : DA State Symbol) (T₂ : DA State' Symbol) :
    DAHom (T₁.prod T₂) T₂ where
  toFun := Prod.snd
  map_start := rfl
  map_tr _ _ := rfl

/-- In a finite product `DA`, the first projection of the infinity set is the first infinity set. -/
theorem da_prod_infOcc_fst [Finite State] [Finite State']
    (T₁ : DA State Symbol) (T₂ : DA State' Symbol) (xs : ωSequence Symbol) :
    Prod.fst '' ((T₁.prod T₂).run xs).infOcc = (T₁.run xs).infOcc :=
  ((prodFstHom T₁ T₂).infOcc_run_eq xs).symm

/-- In a finite product `DA`, the second projection of the infinity set is the second infinity
set. -/
theorem da_prod_infOcc_snd [Finite State] [Finite State']
    (T₁ : DA State Symbol) (T₂ : DA State' Symbol) (xs : ωSequence Symbol) :
    Prod.snd '' ((T₁.prod T₂).run xs).infOcc = (T₂.run xs).infOcc :=
  ((prodSndHom T₁ T₂).infOcc_run_eq xs).symm

/-! ### Ultimately Periodic Words -/

/-- The purely periodic $\omega$-word $v^\omega$ for a nonempty finite word `v`. -/
@[expose]
def omegaRepeat (v : List Symbol) (hv : v ≠ []) : ωSequence Symbol :=
  fun i => v[i % v.length]'(Nat.mod_lt i (List.length_pos_of_ne_nil hv))

/-- The ultimately periodic $\omega$-word $u v^\omega$ for `u : List Symbol` and nonempty `v`. -/
@[expose]
def upWord (u v : List Symbol) (hv : v ≠ []) : ωSequence Symbol :=
  u ++ω omegaRepeat v hv

/-- Indexing into `omegaRepeat v hv`. -/
@[simp]
theorem omegaRepeat_apply (v : List Symbol) (hv : v ≠ []) (i : ℕ) :
    omegaRepeat v hv i = v[i % v.length]'(Nat.mod_lt i (List.length_pos_of_ne_nil hv)) :=
  rfl

/-- Prepending a finite word `w` to `upWord u v hv`. -/
theorem append_upWord (w u v : List Symbol) (hv : v ≠ []) :
    w ++ω upWord u v hv = upWord (w ++ u) v hv := by
  simp only [upWord, ωSequence.append_append_ωSequence]

/-- Indexing into `upWord u v hv` inside the prefix `u`. -/
theorem upWord_get_lt (u v : List Symbol) (hv : v ≠ []) {i : ℕ} (hi : i < u.length) :
    upWord u v hv i = u[i] :=
  ωSequence.get_append_left i u (omegaRepeat v hv) hi

/-- Indexing into `upWord u v hv` at or past the prefix `u`. -/
theorem upWord_get_ge (u v : List Symbol) (hv : v ≠ []) {i : ℕ} (hi : u.length ≤ i) :
    upWord u v hv i =
      v[(i - u.length) % v.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hv)) := by
  rw [upWord, ωSequence.get_append_right' hi, omegaRepeat_apply]

/-- Indexing into `upWord [] v hv`. -/
theorem upWord_nil_apply (v : List Symbol) (hv : v ≠ []) (i : ℕ) :
    upWord [] v hv i = v[i % v.length]'(Nat.mod_lt i (List.length_pos_of_ne_nil hv)) := by
  simpa using upWord_get_ge [] v hv (Nat.zero_le i)

/-- `upWord [] v hv` equals `omegaRepeat v hv`. -/
theorem upWord_nil_eq (v : List Symbol) (hv : v ≠ []) :
    upWord [] v hv = omegaRepeat v hv :=
  rfl

/-- Indexing into `upWord u v hv` at offset `u.length + j` reads `omegaRepeat v hv j`. -/
theorem upWord_get_add (u v : List Symbol) (hv : v ≠ []) (j : ℕ) :
    upWord u v hv (u.length + j) = omegaRepeat v hv j := by
  rw [upWord, ωSequence.get_append_right]

/-- Dropping one symbol from `upWord (a :: u) v hv` strips `a` from the prefix. -/
theorem upWord_cons_drop_one (a : Symbol) (u v : List Symbol) (hv : v ≠ []) :
    (upWord (a :: u) v hv).drop 1 = upWord u v hv := by
  ext i
  rw [ωSequence.get_drop]
  change ((a :: u) ++ω omegaRepeat v hv) (1 + i) = (u ++ω omegaRepeat v hv) i
  rw [Nat.add_comm]
  rfl

/-- Dropping one symbol from `upWord [] (a :: v) _` rotates the period to `v ++ [a]`. -/
theorem upWord_nil_cons_drop_one (a : Symbol) (v : List Symbol) :
    (upWord [] (a :: v) (List.cons_ne_nil a v)).drop 1 =
      upWord [] (v ++ [a]) (List.append_ne_nil_of_right_ne_nil v (List.cons_ne_nil a [])) := by
  ext i
  rw [ωSequence.get_drop, upWord_nil_apply, upWord_nil_apply]
  have hlen1 : (a :: v).length = v.length + 1 := rfl
  have hlen2 : (v ++ [a]).length = v.length + 1 := by simp
  have hadd : (1 + i) % (v.length + 1) = (1 + i % (v.length + 1)) % (v.length + 1) := by
    rw [Nat.add_mod]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
  by_cases hmod : i % (v ++ [a]).length < v.length
  · rw [List.getElem_append_left hmod]
    have hm2 : (1 + i) % (a :: v).length = i % (v ++ [a]).length + 1 := by
      rw [hlen2] at hmod ⊢; rw [hlen1, hadd, Nat.mod_eq_of_lt (by omega)]; omega
    simp only [hm2, List.getElem_cons_succ]
  · have hmod_eq : i % (v ++ [a]).length = v.length := by
      have hlt := Nat.mod_lt i (show 0 < (v ++ [a]).length by omega)
      omega
    rw [List.getElem_append_right (by omega)]
    have hm2 : (1 + i) % (v.length + 1) = 0 := by
      rw [hlen2] at hmod_eq
      rw [hadd, hmod_eq, Nat.add_comm, Nat.mod_self]
    simp [hm2]

/-- Running a `DA` on `upWord u v hv` for `u.length + n` steps equals running from
`T.mtr T.start u` on `(omegaRepeat v hv).extract 0 n`. -/
theorem da_run_upWord_add (T : DA State Symbol) (u v : List Symbol) (hv : v ≠ []) (n : ℕ) :
    T.run (upWord u v hv) (u.length + n) =
      T.mtr (T.mtr T.start u) ((omegaRepeat v hv).extract 0 n) :=
  da_run_append_add T u (omegaRepeat v hv) n

/-- Prepending `v` to `v^ω` yields `v^ω`. -/
theorem append_omegaRepeat (v : List Symbol) (hv : v ≠ []) :
    v ++ω omegaRepeat v hv = omegaRepeat v hv := by
  ext i
  by_cases hi : i < v.length
  · rw [ωSequence.get_append_left i v _ hi, omegaRepeat_apply]
    simp [Nat.mod_eq_of_lt hi]
  · rw [ωSequence.get_append_right' (Nat.le_of_not_lt hi), omegaRepeat_apply, omegaRepeat_apply]
    have hmod : (i - v.length) % v.length = i % v.length := by
      have hle : v.length ≤ i := Nat.le_of_not_lt hi
      have h1 : i = (i - v.length) + v.length := (Nat.sub_add_cancel hle).symm
      conv_rhs => rw [h1, Nat.add_mod_right]
    simp [hmod]

/-- Shifting `omegaRepeat v hv` by `v.length` leaves it unchanged. -/
theorem drop_omegaRepeat_length (v : List Symbol) (hv : v ≠ []) :
    (omegaRepeat v hv).drop v.length = omegaRepeat v hv := by
  ext i
  simp [ωSequence.get_drop, Nat.add_mod_left]

/-- Extracting the first `v.length` letters of `omegaRepeat v hv` recovers `v`. -/
theorem take_omegaRepeat_length (v : List Symbol) (hv : v ≠ []) :
    (omegaRepeat v hv).take v.length = v := by
  apply List.ext_getElem (by simp)
  intro i hi _
  rw [ωSequence.take_get, omegaRepeat_apply]
  have hi' : i < v.length := by simpa using hi
  simp [Nat.mod_eq_of_lt hi']

/-- Repeating a list `k` times by concatenation. -/
@[expose]
def repeatWord (v : List Symbol) : ℕ → List Symbol
  | 0 => []
  | k + 1 => v ++ repeatWord v k

/-- Repeating a list `0` times yields `[]`. -/
@[simp]
theorem repeatWord_zero (v : List Symbol) : repeatWord v 0 = [] :=
  rfl

/-- Repeating a list `k + 1` times prepends `v` to `repeatWord v k`. -/
@[simp]
theorem repeatWord_succ (v : List Symbol) (k : ℕ) :
    repeatWord v (k + 1) = v ++ repeatWord v k :=
  rfl

/-- Length of `repeatWord v k`. -/
@[simp]
theorem length_repeatWord (v : List Symbol) (k : ℕ) :
    (repeatWord v k).length = k * v.length := by
  induction k with
  | zero => simp [repeatWord]
  | succ k ih => simp [repeatWord, ih, Nat.succ_mul, Nat.add_comm]

/-- `repeatWord v (k + 1) = repeatWord v k ++ v`. -/
theorem repeatWord_succ_right (v : List Symbol) (k : ℕ) :
    repeatWord v (k + 1) = repeatWord v k ++ v := by
  induction k with
  | zero => simp [repeatWord]
  | succ k ih =>
    change v ++ repeatWord v (k + 1) = (v ++ repeatWord v k) ++ v
    rw [ih, List.append_assoc]

/-- Concatenating `repeatWord v a` and `repeatWord v b`. -/
theorem repeatWord_add (v : List Symbol) (a b : ℕ) :
    repeatWord v (a + b) = repeatWord v a ++ repeatWord v b := by
  induction a with
  | zero => simp [repeatWord]
  | succ a ih =>
    rw [Nat.succ_add]
    change v ++ repeatWord v (a + b) = (v ++ repeatWord v a) ++ repeatWord v b
    rw [ih, List.append_assoc]

/-- Prepending `repeatWord v k` to `omegaRepeat v hv` yields `omegaRepeat v hv`. -/
theorem repeatWord_append_omegaRepeat (v : List Symbol) (hv : v ≠ []) (k : ℕ) :
    repeatWord v k ++ω omegaRepeat v hv = omegaRepeat v hv := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (v ++ repeatWord v k) ++ω omegaRepeat v hv = omegaRepeat v hv
    rw [ωSequence.append_append_ωSequence, ih, append_omegaRepeat]

/-- Iterating `mtr` along `repeatWord v k`. -/
theorem da_mtr_repeatWord (T : DA State Symbol) (q : State) (v : List Symbol) (k : ℕ) :
    T.mtr q (repeatWord v k) = (fun s => T.mtr s v)^[k] q := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    change T.mtr q (v ++ repeatWord v k) = _
    rw [FLTS.mtr_append_eq, ih, Function.iterate_succ_apply]

/-- If `T.mtr q v = q`, then `T.mtr q (repeatWord v k) = q` for every `k`. -/
theorem da_mtr_repeatWord_of_fixed {T : DA State Symbol} {q : State} {v : List Symbol}
    (h : T.mtr q v = q) (k : ℕ) :
    T.mtr q (repeatWord v k) = q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change T.mtr q (v ++ repeatWord v k) = q
    rw [FLTS.mtr_append_eq, h, ih]

/-- If `T.mtr T.start u = q` and `T.mtr q v = q` with `v ≠ []`, then the infinity set of
`upWord u v hv` is the set of states visited along one cycle `v` from `q`. -/
theorem infOcc_run_upWord_of_loop {T : DA State Symbol} {u v : List Symbol}
    (hv : v ≠ []) {q : State} (hu : T.mtr T.start u = q) (hloop : T.mtr q v = q) :
    (T.run (upWord u v hv)).infOcc = { s | ∃ k < v.length, T.mtr q (v.take k) = s } := by
  have hvpos : 0 < v.length := List.length_pos_of_ne_nil hv
  have hrun_step : ∀ m r, r < v.length →
      T.run (upWord u v hv) (u.length + (m * v.length + r)) = T.mtr q (v.take r) := by
    intro m r hr
    rw [upWord, da_run_append_add, hu]
    have hex : (omegaRepeat v hv).extract 0 (m * v.length + r) =
        repeatWord v m ++ v.take r := by
      rw [ωSequence.extract_eq_take]
      apply List.ext_getElem
      · simp [Nat.le_of_lt hr]
      · intro i hi _
        rw [ωSequence.take_get, omegaRepeat_apply]
        by_cases hlt : i < (repeatWord v m).length
        · rw [List.getElem_append_left hlt]
          have hm_get : ∀ m' i' (hi' : i' < (repeatWord v m').length),
              (repeatWord v m')[i'] = v[i' % v.length]'(Nat.mod_lt _ hvpos) := by
            intro m'
            induction m' with
            | zero => intro i' hi'; simp at hi'
            | succ m' ih =>
              intro i' hi'
              change (v ++ repeatWord v m')[i']'(by simpa [repeatWord] using hi') = _
              by_cases h1 : i' < v.length
              · rw [List.getElem_append_left h1]
                simp [Nat.mod_eq_of_lt h1]
              · rw [List.getElem_append_right (Nat.le_of_not_lt h1)]
                have hi'' : i' - v.length < (repeatWord v m').length := by
                  simp only [length_repeatWord, Nat.add_mul, Nat.one_mul] at hi' ⊢
                  omega
                rw [ih (i' - v.length) hi'']
                have hmod : (i' - v.length) % v.length = i' % v.length := by
                  have h1' : i' = (i' - v.length) + v.length :=
                    (Nat.sub_add_cancel (Nat.le_of_not_lt h1)).symm
                  conv_rhs => rw [h1', Nat.add_mod_right]
                simp [hmod]
          exact (hm_get m i hlt).symm
        · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
          simp only [length_repeatWord] at hlt ⊢
          rw [List.getElem_take]
          have hsub : i - m * v.length < v.length := by
            simp only [ωSequence.length_take] at hi; omega
          have hmod : i % v.length = i - m * v.length := by
            have h1 : i = (i - m * v.length) + m * v.length :=
              (Nat.sub_add_cancel (Nat.le_of_not_lt hlt)).symm
            conv_lhs => rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub]
          simp [hmod]
    rw [hex, FLTS.mtr_append_eq, da_mtr_repeatWord_of_fixed hloop m]
  ext s
  simp only [mem_infOcc_iff]
  constructor
  · intro hfreq
    obtain ⟨N, hN, hNs⟩ := hfreq u.length
    set d := N - u.length
    have hN' : N = u.length + (d / v.length * v.length + d % v.length) := by
      have hdm := Nat.div_add_mod d v.length
      have hcomm : v.length * (d / v.length) = d / v.length * v.length := Nat.mul_comm _ _
      omega
    refine ⟨d % v.length, Nat.mod_lt d hvpos, ?_⟩
    rw [← hrun_step (d / v.length) (d % v.length) (Nat.mod_lt d hvpos), ← hN', hNs]
  · rintro ⟨r, hr, rfl⟩ N
    refine ⟨u.length + (N * v.length + r), ?_, hrun_step N r hr⟩
    have : N ≤ N * v.length := Nat.le_mul_of_pos_right N hvpos
    omega

/-! ### Nontrivial Strongly Connected Subsets and Realization by Runs -/

/-- Reachability inside a subset `S` via a nonempty word (every intermediate state stays in `S`). -/
def NonemptyPathIn (T : DA State Symbol) (S : Set State) (p q : State) : Prop :=
  ∃ w : List Symbol, w ≠ [] ∧ T.mtr p w = q ∧
    ∀ k ≤ w.length, T.mtr p (w.take k) ∈ S

/-- Characterization of `NonemptyPathIn`. -/
theorem nonemptyPathIn_iff {T : DA State Symbol} {S : Set State} {p q : State} :
    NonemptyPathIn T S p q ↔
      ∃ w : List Symbol, w ≠ [] ∧ T.mtr p w = q ∧
        ∀ k ≤ w.length, T.mtr p (w.take k) ∈ S :=
  Iff.rfl

/-- A subset `S` is a nontrivial strongly connected set in `T` if it is nonempty and every pair of
states in `S` is connected by a nonempty path staying inside `S`. -/
def IsNontrivialSCC (T : DA State Symbol) (S : Set State) : Prop :=
  S.Nonempty ∧ ∀ p ∈ S, ∀ q ∈ S, NonemptyPathIn T S p q

/-- Characterization of `IsNontrivialSCC`. -/
theorem isNontrivialSCC_iff {T : DA State Symbol} {S : Set State} :
    IsNontrivialSCC T S ↔ S.Nonempty ∧ ∀ p ∈ S, ∀ q ∈ S, NonemptyPathIn T S p q :=
  Iff.rfl

/-- Concatenation of nonempty paths inside `S` stays inside `S`. -/
theorem nonemptyPathIn_trans {T : DA State Symbol} {S : Set State} {p q r : State}
    (h1 : NonemptyPathIn T S p q) (h2 : NonemptyPathIn T S q r) :
    NonemptyPathIn T S p r := by
  obtain ⟨w₁, hw₁, hmq, hin₁⟩ := h1
  obtain ⟨w₂, hw₂, hmr, hin₂⟩ := h2
  refine ⟨w₁ ++ w₂, by simp [hw₁], by rw [FLTS.mtr_append_eq, hmq, hmr], fun k hk => ?_⟩
  by_cases hle : k ≤ w₁.length
  · rw [List.take_append_of_le_length hle]
    exact hin₁ k hle
  · rw [List.take_append, List.take_of_length_le (by omega), FLTS.mtr_append_eq, hmq]
    exact hin₂ (k - w₁.length) (by simp only [List.length_append] at hk; omega)

/-- For any infinite run in a finite `DA`, its infinity set is a nontrivial SCC of reachable
states. -/
theorem infOcc_isNontrivialSCC [Finite State] (T : DA State Symbol) (xs : ωSequence Symbol) :
    IsNontrivialSCC T (T.run xs).infOcc := by
  refine ⟨infOcc_nonempty_of_finite (T.run xs), fun p hp q hq => ?_⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (eventually_mem_infOcc (T.run xs))
  obtain ⟨i, hi, hip⟩ := Filter.frequently_atTop.1 hp N₀
  obtain ⟨j, hj, hjq⟩ := Filter.frequently_atTop.1 hq (i + 1)
  refine ⟨xs.extract i j, ?_, ?_, ?_⟩
  · rw [ne_eq, ωSequence.extract_eq_nil_iff]; omega
  · have hcat : xs.extract 0 i ++ xs.extract i j = xs.extract 0 j :=
      ωSequence.append_extract_extract (Nat.zero_le i) (by omega)
    have hrun := DA.mtr_extract_eq_run (da := T) (xs := xs) (n := j)
    rw [← hcat, FLTS.mtr_append_eq, DA.mtr_extract_eq_run, hip] at hrun
    exact hrun.trans hjq
  · intro k hk
    rw [ωSequence.length_extract] at hk
    rw [ωSequence.take_extract hk]
    have hcat : xs.extract 0 i ++ xs.extract i (i + k) = xs.extract 0 (i + k) :=
      ωSequence.append_extract_extract (Nat.zero_le i) (Nat.le_add_right i k)
    have hrun := DA.mtr_extract_eq_run (da := T) (xs := xs) (n := i + k)
    rw [← hcat, FLTS.mtr_append_eq, DA.mtr_extract_eq_run, hip] at hrun
    rw [hrun]
    exact hN₀ (i + k) (by omega)

/-- Every state in the infinity set of a run is reachable from `T.start`. -/
theorem reachableFrom_of_mem_infOcc (T : DA State Symbol) (xs : ωSequence Symbol)
    {q : State} (hq : q ∈ (T.run xs).infOcc) :
    ReachableFrom T T.start q := by
  obtain ⟨n, -, hn⟩ := Filter.frequently_atTop.1 hq 0
  exact ⟨xs.extract 0 n, by rw [DA.mtr_extract_eq_run, hn]⟩

/-- Any finite nontrivial SCC `S` containing a state reachable from `T.start` is the exact infinity
set of some ultimately periodic word. -/
theorem exists_upWord_infOcc_eq [Finite State] (T : DA State Symbol) {S : Set State}
    (hS : IsNontrivialSCC T S) (hreach : ∃ q ∈ S, ReachableFrom T T.start q) :
    ∃ (u v : List Symbol) (hv : v ≠ []), (T.run (upWord u v hv)).infOcc = S := by
  classical
  obtain ⟨q₀, hq₀S, u, hu⟩ := hreach
  have hSfin : S.Finite := Set.toFinite S
  set L : List State := hSfin.toFinset.toList
  have hmemL : ∀ x, x ∈ L ↔ x ∈ S := fun x => by
    simp [L, Set.Finite.mem_toFinset]
  have hcycle : ∀ (xs : List State), (∀ x ∈ xs, x ∈ S) →
      ∃ v : List Symbol, v ≠ [] ∧ T.mtr q₀ v = q₀ ∧
        (∀ k ≤ v.length, T.mtr q₀ (v.take k) ∈ S) ∧
        (∀ x ∈ xs, ∃ k < v.length, T.mtr q₀ (v.take k) = x) := by
    intro xs
    induction xs with
    | nil =>
      intro _
      obtain ⟨v, hv, hmv, hin⟩ := hS.2 q₀ hq₀S q₀ hq₀S
      exact ⟨v, hv, hmv, hin, fun _ h => (List.not_mem_nil h).elim⟩
    | cons x xs ih =>
      intro hxs
      have hxS : x ∈ S := hxs x List.mem_cons_self
      obtain ⟨v₁, hv₁, hmv₁, hin₁, hvis₁⟩ := ih (fun y hy => hxs y (List.mem_cons_of_mem x hy))
      obtain ⟨w₁, hw₁, hmw₁, hinw₁⟩ := hS.2 q₀ hq₀S x hxS
      obtain ⟨w₂, hw₂, hmw₂, hinw₂⟩ := hS.2 x hxS q₀ hq₀S
      refine ⟨v₁ ++ (w₁ ++ w₂), by simp [hv₁], ?_, ?_, ?_⟩
      · rw [FLTS.mtr_append_eq, hmv₁, FLTS.mtr_append_eq, hmw₁, hmw₂]
      · intro k hk
        by_cases h1 : k ≤ v₁.length
        · rw [List.take_append_of_le_length h1]; exact hin₁ k h1
        · rw [List.take_append, List.take_of_length_le (by omega),
            FLTS.mtr_append_eq, hmv₁]
          by_cases h2 : k - v₁.length ≤ w₁.length
          · rw [List.take_append_of_le_length h2]; exact hinw₁ _ h2
          · rw [List.take_append, List.take_of_length_le (by omega),
              FLTS.mtr_append_eq, hmw₁]
            exact hinw₂ _ (by simp only [List.length_append] at hk; omega)
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hyxs
        · refine ⟨v₁.length + w₁.length, ?_, ?_⟩
          · have : 0 < w₂.length := List.length_pos_of_ne_nil hw₂
            simp only [List.length_append]; omega
          · rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left, List.take_append_of_le_length le_rfl, List.take_length,
              FLTS.mtr_append_eq, hmv₁, hmw₁]
        · obtain ⟨k, hk, hky⟩ := hvis₁ y hyxs
          refine ⟨k, by simp only [List.length_append]; omega, ?_⟩
          rw [List.take_append_of_le_length (Nat.le_of_lt hk), hky]
  obtain ⟨v, hv, hloop, hin, hvis⟩ := hcycle L (fun x hx => (hmemL x).1 hx)
  refine ⟨u, v, hv, ?_⟩
  rw [infOcc_run_upWord_of_loop hv hu hloop]
  ext s
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact hin k (Nat.le_of_lt hk)
  · intro hs
    exact hvis s ((hmemL s).2 hs)

end TransitionSystems

end Papers.arxiv_2211_08787
