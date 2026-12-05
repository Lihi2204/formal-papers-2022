module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Kozachinskiy, "Energy Games over Totally Ordered Groups", arXiv:2205.04508,
https://arxiv.org/abs/2205.04508. Original paper copyright (c) 2022 Alexander Kozachinskiy,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Algebra.Order.LeftOrderable
public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2205_04508.GimbertZielonka

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-!
# Energy Conditions over Totally Ordered Groups and Fairly Mixing Decomposition

This module formalizes Sections 3 and 4 of Alexander Kozachinskiy's paper *Energy Games over
Totally Ordered Groups* (`arXiv:2205.04508`):

* **Section 3 (Energy Conditions over Totally Ordered Groups)**: finite word valuations `wordVal`,
  prefix partial sums `prefixVal`, the energy winning condition `EnergyCondition val`, its
  prefix-independence `energyCondition_prefixIndependent`, and the embedding of the parity
  condition `parityCondition d` into an energy condition over `Lex (Fin d → ℤ)` via
  `parityValuation d`.
* **Section 4 (Fairly Mixing Decomposition and Bi-Positionality)**: closure predicates
  `IsClosedUnderConcat` and `IsClosedUnderCyclicShift`, the infinite-concatenation winning
  condition `wordLanguage P`, its prefix-independence, the period characterization
  `periods_wordLanguage`, the cut-and-delete fairly mixing theorem `wordLanguage_fairlyMixing`,
  `energyCondition_eq_wordLanguage`, `energyCondition_fairlyMixing`, and bi-positionality of every
  energy condition over a totally ordered group (`energyCondition_biPositional`).

## Main declarations

* `Papers.arxiv_2205_04508.wordVal`, `prefixVal`, `EnergyCondition`,
  `energyCondition_prefixIndependent`: energy valuations and winning conditions over bi-ordered
  groups.
* `Papers.arxiv_2205_04508.parityCondition`, `mem_parityCondition_iff_odd_limsup`,
  `parityValuation`, `parityCondition_eq_energyCondition`: parity conditions as lexicographic
  energy conditions.
* `Papers.arxiv_2205_04508.IsClosedUnderConcat`, `IsClosedUnderCyclicShift`, `wordLanguage`,
  `wordLanguage_prefixIndependent`, `periods_wordLanguage`, `wordLanguage_fairlyMixing`,
  `energyCondition_eq_wordLanguage`, `energyCondition_fairlyMixing`,
  `energyCondition_biPositional`: technical decomposition, fairly mixing property, and
  bi-positionality for all energy conditions over totally ordered groups.

## Source correspondence

* `main.tex` (`arXiv:2205.04508`, Sections 3 and 4):
  * Section 3: `wordVal`, `prefixVal`, `EnergyCondition`, `energyCondition_prefixIndependent`,
    `parityCondition`, `parityValuation`, `parityCondition_eq_energyCondition`
  * Section 4: `wordLanguage`,
    `periods_wordLanguage`, `wordLanguage_fairlyMixing`, `energyCondition_eq_wordLanguage`,
    `energyCondition_fairlyMixing`, `energyCondition_biPositional`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_04508

/-! ### 1. Valuations and Energy Conditions over Totally Ordered Groups -/

section EnergyConditions

variable {C G : Type*} [AddGroup G]

/-- Homomorphic extension of a color valuation `val : C → G` to finite words `x : List C`. -/
def wordVal (val : C → G) (x : List C) : G := (x.map val).sum

/-- Definitional unfolding of `wordVal`. -/
lemma wordVal_def (val : C → G) (x : List C) : wordVal val x = (x.map val).sum := rfl

/-- Valuation of the empty word is `0`. -/
@[simp, grind =] lemma wordVal_nil (val : C → G) : wordVal val [] = 0 := rfl

/-- Valuation of a cons word `c :: x`. -/
@[simp, grind =] lemma wordVal_cons (val : C → G) (c : C) (x : List C) :
    wordVal val (c :: x) = val c + wordVal val x := by simp [wordVal]

/-- Valuation is a monoid homomorphism with respect to word concatenation. -/
@[simp, grind =] lemma wordVal_append (val : C → G) (x y : List C) :
    wordVal val (x ++ y) = wordVal val x + wordVal val y := by simp [wordVal]

/-- Valuation of a single-letter word `[c]`. -/
lemma wordVal_singleton (val : C → G) (c : C) :
    wordVal val [c] = val c := by simp [wordVal]

/-- Valuation of `n` copies of a single letter `c`. -/
@[simp, grind =] lemma wordVal_replicate (val : C → G) (n : ℕ) (c : C) :
    wordVal val (List.replicate n c) = n • val c := by simp [wordVal]

/-- Partial sum `val(α 0) + val(α 1) + ... + val(α n)` of the first `n + 1` letters of `α`. -/
def prefixVal (val : C → G) (α : ℕ → C) (n : ℕ) : G := wordVal val (takeWord (n + 1) α)

/-- Definitional unfolding of `prefixVal`. -/
lemma prefixVal_def (val : C → G) (α : ℕ → C) (n : ℕ) :
    prefixVal val α n = wordVal val (takeWord (n + 1) α) := rfl

/-- The `0`-th prefix valuation equals `val (α 0)`. -/
@[simp, grind =] lemma prefixVal_zero (val : C → G) (α : ℕ → C) :
    prefixVal val α 0 = val (α 0) := by simp [prefixVal, takeWord_def]

/-- Step recurrence for `prefixVal`. -/
@[simp, grind =] lemma prefixVal_succ (val : C → G) (α : ℕ → C) (n : ℕ) :
    prefixVal val α (n + 1) = prefixVal val α n + val (α (n + 1)) := by
  simp [prefixVal, takeWord_def, List.range_succ, List.map_append, add_assoc]

/-- The energy winning condition defined by a valuation `val : C → G` into an ordered group
`(G, +, ≤)`: the set of infinite color words whose sequence of prefix partial sums admits an
infinite strictly decreasing subsequence. -/
def EnergyCondition [LinearOrder G] (val : C → G) : Set (ℕ → C) :=
  {α | ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictAnti (fun k ↦ prefixVal val α (φ k))}

/-- Definitional unfolding of `EnergyCondition`. -/
lemma energyCondition_def [LinearOrder G] (val : C → G) :
    EnergyCondition val =
      {α | ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictAnti (fun k ↦ prefixVal val α (φ k))} := rfl

/-- Membership characterization for `EnergyCondition`. -/
@[simp, grind =] lemma mem_energyCondition_iff [LinearOrder G]
    (val : C → G) (α : ℕ → C) :
    α ∈ EnergyCondition val ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictAnti (fun k ↦ prefixVal val α (φ k)) := Iff.rfl

private lemma takeWord_prependWord_add (x : List C) (α : ℕ → C) (m : ℕ) :
    takeWord (x.length + m) (prependWord x α) = x ++ takeWord m α := by
  apply List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
  simp only [length_takeWord] at hi1; rw [getElem_takeWord (by simp; omega)]
  by_cases hix : i < x.length
  · rw [prependWord_lt hix, List.getElem_append_left hix]
  · have hge := Nat.not_lt.mp hix
    rw [prependWord_ge hge, List.getElem_append_right hge, getElem_takeWord (by simp; omega)]

private lemma prefixVal_prependWord_add (val : C → G) (x : List C) (α : ℕ → C) (n : ℕ) :
    prefixVal val (prependWord x α) (x.length + n) = wordVal val x + prefixVal val α n := by
  rw [prefixVal_def, prefixVal_def, Nat.add_assoc, takeWord_prependWord_add, wordVal_append]

/-- Every energy condition over an ordered group is prefix-independent. -/
theorem energyCondition_prefixIndependent [LinearOrder G] [AddLeftMono G]
    (val : C → G) : PrefixIndependent (EnergyCondition val) := by
  intro x α; refine ⟨fun ⟨φ, hφ_mono, hφ_anti⟩ ↦ ?_, fun ⟨ψ, hψ_mono, hψ_anti⟩ ↦ ?_⟩
  · refine ⟨fun k ↦ x.length + φ k, fun a b hab ↦ Nat.add_lt_add_left (hφ_mono hab) _, ?_⟩
    intro a b hab; dsimp only; rw [prefixVal_prependWord_add, prefixVal_prependWord_add]
    exact add_lt_add_right (hφ_anti hab) _
  · refine ⟨fun k ↦ ψ (x.length + k) - x.length, fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
    · dsimp only; have h1 := hψ_mono (Nat.add_lt_add_left hab x.length)
      have h2 : x.length ≤ ψ (x.length + a) := le_trans (Nat.le_add_right _ _) (hψ_mono.id_le _)
      omega
    · have hlt : prefixVal val (prependWord x α) (ψ (x.length + b)) <
          prefixVal val (prependWord x α) (ψ (x.length + a)) :=
        hψ_anti (Nat.add_lt_add_left hab x.length)
      have ha : x.length + (ψ (x.length + a) - x.length) = ψ (x.length + a) :=
        Nat.add_sub_of_le (le_trans (Nat.le_add_right _ _) (hψ_mono.id_le _))
      have hb : x.length + (ψ (x.length + b) - x.length) = ψ (x.length + b) :=
        Nat.add_sub_of_le (le_trans (Nat.le_add_right _ _) (hψ_mono.id_le _))
      rw [← ha, ← hb, prefixVal_prependWord_add, prefixVal_prependWord_add] at hlt
      exact lt_of_add_lt_add_left hlt

end EnergyConditions

/-! ### 2. Parity Conditions as Lexicographic Energy Conditions -/

section ParityIllustration

/-- The max-parity winning condition over `d` priorities `{1, ..., d}` represented by `Fin d`
(where `p : Fin d` encodes priority `p.val + 1`): an infinite word `α : ℕ → Fin d` wins iff its
limit superior priority `p.val + 1` is odd. -/
def parityCondition (d : ℕ) : Set (ℕ → Fin d) :=
  {α | ∃ p : Fin d, Odd (p.val + 1) ∧
    (∃ᶠ n in Filter.atTop, α n = p) ∧ (∀ᶠ n in Filter.atTop, α n ≤ p)}

/-- Definitional unfolding of `parityCondition`. -/
lemma parityCondition_def (d : ℕ) :
    parityCondition d = {α | ∃ p : Fin d, Odd (p.val + 1) ∧
      (∃ᶠ n in Filter.atTop, α n = p) ∧ (∀ᶠ n in Filter.atTop, α n ≤ p)} := rfl

/-- Membership characterization for `parityCondition`. -/
@[simp, grind =] lemma mem_parityCondition_iff (d : ℕ) (α : ℕ → Fin d) :
    α ∈ parityCondition d ↔ ∃ p : Fin d, Odd (p.val + 1) ∧
      (∃ᶠ n in Filter.atTop, α n = p) ∧ (∀ᶠ n in Filter.atTop, α n ≤ p) := Iff.rfl

/-- Characterization of `parityCondition d` via `Filter.limsup` when `1 ≤ d`. -/
theorem mem_parityCondition_iff_odd_limsup {d : ℕ} (hd : 1 ≤ d) (α : ℕ → Fin d) :
    α ∈ parityCondition d ↔
      have : NeZero d := ⟨by omega⟩
      Odd ((Filter.limsup α Filter.atTop).val + 1) := by
  have : NeZero d := ⟨by omega⟩; refine ⟨?_, ?_⟩
  · rintro ⟨p, hp_odd, hp_freq, hp_ev⟩
    have hle : Filter.limsup α Filter.atTop ≤ p :=
      Filter.limsup_le_of_le (by isBoundedDefault) hp_ev
    have hge : p ≤ Filter.limsup α Filter.atTop :=
      Filter.le_limsup_of_le (by isBoundedDefault) fun b hb ↦ by
        obtain ⟨n, hn1, hn2⟩ := (hp_freq.and_eventually hb).exists; exact hn1 ▸ hn2
    dsimp only; rwa [le_antisymm hle hge]
  · intro hodd; set p : Fin d := Filter.limsup α Filter.atTop
    have hne : {a : Fin d | ∀ᶠ n in Filter.atTop, α n ≤ a}.Nonempty :=
      ⟨⟨d - 1, by omega⟩, Filter.Eventually.of_forall fun n ↦ Nat.le_sub_one_of_lt (α n).isLt⟩
    have hev : ∀ᶠ n in Filter.atTop, α n ≤ p := by
      simpa [p, Filter.limsup_eq] using Set.Nonempty.csInf_mem hne (Set.toFinite _)
    have hfreq : ∃ᶠ n in Filter.atTop, α n = p := by
      rw [Filter.frequently_iff_forall_eventually_exists_and]; intro q hq; by_contra hno
      push Not at hno
      have hlt : ∀ᶠ n in Filter.atTop, α n < p := by
        filter_upwards [hev, hq] with n hle hqn; exact lt_of_le_of_ne hle fun h ↦ hno n h hqn
      rcases Nat.eq_zero_or_pos p.val with hp0 | hppos
      · obtain ⟨n, hn⟩ := hlt.exists; have : (α n).val < 0 := hp0 ▸ hn; omega
      · let p' : Fin d := ⟨p.val - 1, by omega⟩
        have hev' : ∀ᶠ n in Filter.atTop, α n ≤ p' := by
          filter_upwards [hlt] with n hn
          change (α n).val ≤ p.val - 1; have : (α n).val < p.val := hn; omega
        have hle' : p ≤ p' := Filter.limsup_le_of_le (by isBoundedDefault) hev'
        have : p.val ≤ p.val - 1 := hle'; omega
    exact ⟨p, hodd, hfreq, hev⟩

/-- Valuation `Fin d → Lex (Fin d → ℤ)` mapping priority `c` (encoding `c.val + 1`) to
`(-1)^(c.val + 1)` at coordinate `Fin.rev c` and `0` elsewhere. -/
def parityValuation (d : ℕ) : Fin d → Lex (Fin d → ℤ) :=
  fun c ↦ toLex (Pi.single (Fin.rev c) (if Odd (c.val + 1) then (-1 : ℤ) else 1))

/-- Definitional unfolding of `parityValuation`. -/
lemma parityValuation_def (d : ℕ) (c : Fin d) :
    parityValuation d c =
      toLex (Pi.single (Fin.rev c) (if Odd (c.val + 1) then (-1 : ℤ) else 1)) := rfl

private lemma ofLex_parityValuation_apply (d : ℕ) (c j : Fin d) :
    ofLex (parityValuation d c) j =
      if j = Fin.rev c then (if Odd (c.val + 1) then (-1 : ℤ) else 1) else 0 := by
  rw [parityValuation_def, ofLex_toLex, Pi.single_apply]

private lemma ofLex_prefixVal_parityValuation (d : ℕ) (α : ℕ → Fin d) (n : ℕ) (j : Fin d) :
    ofLex (prefixVal (parityValuation d) α n) j =
      (if Odd ((Fin.rev j).val + 1) then (-1 : ℤ) else 1) *
        (((Finset.range (n + 1)).filter (fun k ↦ α k = Fin.rev j)).card : ℤ) := by
  induction n with
  | zero =>
    rw [prefixVal_zero, ofLex_parityValuation_apply]
    by_cases hj : j = Fin.rev (α 0)
    · have hrev : α 0 = Fin.rev j := by rw [hj, Fin.rev_rev]
      have hcard : ((Finset.range 1).filter (fun k ↦ α k = Fin.rev j)).card = 1 := by
        rw [Finset.range_one, Finset.filter_singleton,
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hrev)), Finset.card_singleton]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hj)), hcard, ← hrev]; simp
    · have hrev : α 0 ≠ Fin.rev j := fun h ↦ hj (by rw [h, Fin.rev_rev])
      have hcard : ((Finset.range 1).filter (fun k ↦ α k = Fin.rev j)).card = 0 := by
        rw [Finset.range_one, Finset.filter_singleton,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hrev h)), Finset.card_empty]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hj h)), hcard]; simp
  | succ m ih =>
    rw [prefixVal_succ]; change ofLex (prefixVal (parityValuation d) α m) j +
      ofLex (parityValuation d (α (m + 1))) j = _
    rw [ih, ofLex_parityValuation_apply]
    by_cases hj : j = Fin.rev (α (m + 1))
    · have hrev : α (m + 1) = Fin.rev j := by rw [hj, Fin.rev_rev]
      have hcard : ((Finset.range (m + 2)).filter (fun k ↦ α k = Fin.rev j)).card =
          ((Finset.range (m + 1)).filter (fun k ↦ α k = Fin.rev j)).card + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert,
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hrev)), Finset.card_insert_of_notMem (by simp)]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hj)), hcard, ← hrev,
        Nat.cast_add, Nat.cast_one]; ring
    · have hrev : α (m + 1) ≠ Fin.rev j := fun h ↦ hj (by rw [h, Fin.rev_rev])
      have hcard : ((Finset.range (m + 2)).filter (fun k ↦ α k = Fin.rev j)).card =
          ((Finset.range (m + 1)).filter (fun k ↦ α k = Fin.rev j)).card := by
        rw [Finset.range_add_one, Finset.filter_insert,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hrev h))]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hj h)), hcard, add_zero]

private lemma filter_range_card_le_of_le {α : Type*} [DecidableEq α] (f : ℕ → α) (c : α)
    {a b : ℕ} (hab : a ≤ b) :
    ((Finset.range (a + 1)).filter (fun k ↦ f k = c)).card ≤
      ((Finset.range (b + 1)).filter (fun k ↦ f k = c)).card :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_succ hab)))

private lemma filter_range_card_eq_iff {α : Type*} [DecidableEq α] (f : ℕ → α) (c : α)
    {a b : ℕ} (hab : a ≤ b) :
    ((Finset.range (a + 1)).filter (fun k ↦ f k = c)).card =
        ((Finset.range (b + 1)).filter (fun k ↦ f k = c)).card ↔
      ∀ k, a < k → k ≤ b → f k ≠ c := by
  refine ⟨fun hcard k hka hkb hfc ↦ ?_, fun hno ↦ ?_⟩
  · have hsub : (Finset.range (a + 1)).filter (fun t ↦ f t = c) ⊂
        (Finset.range (b + 1)).filter (fun t ↦ f t = c) := by
      refine ⟨Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_succ hab)), ?_⟩
      rw [Finset.not_subset]
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hfc⟩, by simp; omega⟩
    exact (Finset.card_lt_card hsub).ne hcard
  · congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨hk, hfc⟩ ↦ ⟨by omega, hfc⟩, fun ⟨hk, hfc⟩ ↦ ⟨?_, hfc⟩⟩
    by_contra hge; exact hno k (by omega) (by omega) hfc

private lemma prefixVal_parityValuation_lt_iff (d : ℕ) (α : ℕ → Fin d) {n₁ n₂ : ℕ}
    (hn : n₁ < n₂) :
    prefixVal (parityValuation d) α n₂ < prefixVal (parityValuation d) α n₁ ↔
      ∃ c : Fin d, Odd (c.val + 1) ∧
        (∃ k, n₁ < k ∧ k ≤ n₂ ∧ α k = c) ∧ (∀ k, n₁ < k → k ≤ n₂ → α k ≤ c) := by
  change Pi.Lex (· < ·) (· < ·) (ofLex (prefixVal (parityValuation d) α n₂))
      (ofLex (prefixVal (parityValuation d) α n₁)) ↔ _
  simp only [Pi.Lex, ofLex_prefixVal_parityValuation]; refine ⟨?_, ?_⟩
  · rintro ⟨j, hj_eq, hj_lt⟩; have hcard_le := filter_range_card_le_of_le α (Fin.rev j) hn.le
    by_cases hodd : Odd ((Fin.rev j).val + 1)
    · simp only [hodd, ↓reduceIte] at hj_lt
      have hcard_lt : ((Finset.range (n₁ + 1)).filter (fun k ↦ α k = Fin.rev j)).card <
          ((Finset.range (n₂ + 1)).filter (fun k ↦ α k = Fin.rev j)).card := by omega
      have hk_ex : ∃ k, n₁ < k ∧ k ≤ n₂ ∧ α k = Fin.rev j := by
        by_contra hno; push Not at hno
        exact hcard_lt.ne ((filter_range_card_eq_iff α (Fin.rev j) hn.le).mpr hno)
      refine ⟨Fin.rev j, hodd, hk_ex, fun k hk1 hk2 ↦ ?_⟩; by_contra hgt
      have hrev_lt : Fin.rev (α k) < j := by
        rw [Fin.lt_def, Fin.val_rev]; have h1 : (Fin.rev j).val < (α k).val := lt_of_not_ge hgt
        rw [Fin.val_rev] at h1; have := j.isLt; omega
      have heq := hj_eq (Fin.rev (α k)) hrev_lt; rw [Fin.rev_rev] at heq
      have hcard_le_k := filter_range_card_le_of_le α (α k) hn.le
      split_ifs at heq with hodd'
      · have hceq : ((Finset.range (n₂ + 1)).filter (fun t ↦ α t = α k)).card =
            ((Finset.range (n₁ + 1)).filter (fun t ↦ α t = α k)).card := by omega
        exact (filter_range_card_eq_iff α (α k) hn.le).mp hceq.symm k hk1 hk2 rfl
      · have hceq : ((Finset.range (n₂ + 1)).filter (fun t ↦ α t = α k)).card =
            ((Finset.range (n₁ + 1)).filter (fun t ↦ α t = α k)).card := by omega
        exact (filter_range_card_eq_iff α (α k) hn.le).mp hceq.symm k hk1 hk2 rfl
    · simp only [hodd, ↓reduceIte] at hj_lt; omega
  · rintro ⟨c, hodd, ⟨k₀, hk0_1, hk0_2, hk0_eq⟩, hle_c⟩; refine ⟨Fin.rev c, fun i hi ↦ ?_, ?_⟩
    · have hrev_gt : c < Fin.rev i := by
        rw [Fin.lt_def, Fin.val_rev]; have hi_lt : i.val < (Fin.rev c).val := hi
        rw [Fin.val_rev] at hi_lt; have := c.isLt; omega
      have hno : ∀ k, n₁ < k → k ≤ n₂ → α k ≠ Fin.rev i := fun k hk1 hk2 hfk ↦
        not_lt_of_ge (hle_c k hk1 hk2) (hfk ▸ hrev_gt)
      rw [(filter_range_card_eq_iff α (Fin.rev i) hn.le).mpr hno]
    · rw [Fin.rev_rev]; simp only [hodd, ↓reduceIte]
      have hne : ((Finset.range (n₁ + 1)).filter (fun k ↦ α k = c)).card ≠
          ((Finset.range (n₂ + 1)).filter (fun k ↦ α k = c)).card := fun h ↦
        (filter_range_card_eq_iff α c hn.le).mp h k₀ hk0_1 hk0_2 hk0_eq
      have hle := filter_range_card_le_of_le α c hn.le; omega

/-- The parity condition on `d` priorities coincides with the energy condition over
`Lex (Fin d → ℤ)` induced by `parityValuation d`. -/
theorem parityCondition_eq_energyCondition (d : ℕ) :
    parityCondition d = EnergyCondition (parityValuation d) := by
  ext α; rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Fin.elim0 (α 0)
  · refine ⟨?_, ?_⟩
    · rintro ⟨p, hp_odd, hp_freq, hp_ev⟩
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hp_ev; rw [Filter.frequently_atTop] at hp_freq
      have hstep : ∀ n : ℕ, ∃ k > n, α k = p := fun n ↦ by
        obtain ⟨k, hk1, hk2⟩ := hp_freq (n + 1); exact ⟨k, by omega, hk2⟩
      choose next hnext_gt hnext_eq using hstep
      let φ : ℕ → ℕ := Nat.rec (next N₀) (fun _ prev ↦ next prev)
      have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦ hnext_gt (φ m)
      have hφ_ge : ∀ m, N₀ ≤ φ m := fun m ↦ by
        induction m with
        | zero => exact le_of_lt (hnext_gt N₀)
        | succ m ih => exact le_trans ih (le_of_lt (hnext_gt (φ m)))
      have hφ_eq : ∀ m, α (φ m) = p := fun m ↦ by
        cases m with | zero => exact hnext_eq N₀ | succ m => exact hnext_eq (φ m)
      refine ⟨φ, hφ_mono, strictAnti_nat_of_succ_lt fun m ↦ ?_⟩
      exact (prefixVal_parityValuation_lt_iff d α (hφ_mono (Nat.lt_succ_self m))).mpr
        ⟨p, hp_odd, ⟨φ (m + 1), hφ_mono (Nat.lt_succ_self m), le_rfl, hφ_eq (m + 1)⟩,
          fun k _ _ ↦ hN₀ k (by have := hφ_ge m; omega)⟩
    · classical
      rintro ⟨φ, hφ_mono, hφ_anti⟩
      have hex : ∀ m : ℕ, ∃ c : Fin d, Odd (c.val + 1) ∧
          (∃ k, φ m < k ∧ k ≤ φ (m + 1) ∧ α k = c) ∧
          (∀ k, φ m < k → k ≤ φ (m + 1) → α k ≤ c) := fun m ↦
        (prefixVal_parityValuation_lt_iff d α (hφ_mono (Nat.lt_succ_self m))).mp
          (hφ_anti (Nat.lt_succ_self m))
      choose c hc_odd hc_occ hc_max using hex
      let S : Finset (Fin d) := Finset.univ.filter (fun p ↦ ∃ᶠ m in Filter.atTop, c m = p)
      have hS_ne : S.Nonempty := by
        by_contra hS_empty; rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
        have hall : ∀ᶠ m in Filter.atTop, ∀ p ∈ (Finset.univ : Finset (Fin d)), c m ≠ p :=
          (Filter.eventually_all_finset Finset.univ).mpr fun p _ ↦ by
            have hp : p ∉ S := by simp [hS_empty]
            simpa [S, Filter.not_frequently] using hp
        obtain ⟨m, hm⟩ := hall.exists; exact hm (c m) (Finset.mem_univ _) rfl
      let p : Fin d := S.max' hS_ne
      have hp_freq_c : ∃ᶠ m in Filter.atTop, c m = p :=
        (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
      have hp_odd : Odd (p.val + 1) := by obtain ⟨m, hm⟩ := hp_freq_c.exists; exact hm ▸ hc_odd m
      have hp_freq_α : ∃ᶠ k in Filter.atTop, α k = p := by
        rw [Filter.frequently_atTop] at hp_freq_c ⊢
        intro N; obtain ⟨m, hmN, hcm⟩ := hp_freq_c N; obtain ⟨k, hk1, _, hαk⟩ := hc_occ m
        have hφm : m ≤ φ m := hφ_mono.id_le m; exact ⟨k, by omega, hcm ▸ hαk⟩
      have hp_ev_c : ∀ᶠ m in Filter.atTop, c m ≤ p := by
        have hall : ∀ᶠ m in Filter.atTop, ∀ q ∈ (Finset.univ : Finset (Fin d)),
            p < q → c m ≠ q := by
          refine (Filter.eventually_all_finset Finset.univ).mpr fun q _ ↦ ?_
          by_cases hpq : p < q
          · have hq_not_S : q ∉ S := fun hqS ↦ not_lt_of_ge (Finset.le_max' S q hqS) hpq
            have hne : ∀ᶠ m in Filter.atTop, c m ≠ q := by
              simpa [S, Filter.not_frequently] using hq_not_S
            filter_upwards [hne] with m hm _ using hm
          · exact Filter.Eventually.of_forall fun _ hlt ↦ False.elim (hpq hlt)
        filter_upwards [hall] with m hm; by_contra hnot
        exact hm (c m) (Finset.mem_univ _) (lt_of_not_ge hnot) rfl
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hp_ev_c
      refine ⟨p, hp_odd, hp_freq_α, Filter.eventually_atTop.mpr ⟨φ M + 1, fun k hk ↦ ?_⟩⟩
      have hex_m : ∃ m ≥ M, φ m < k ∧ k ≤ φ (m + 1) := by
        induction k, hk using Nat.le_induction with
        | base => exact ⟨M, le_rfl, Nat.lt_succ_self _, hφ_mono (Nat.lt_succ_self M)⟩
        | succ k' _ ih =>
          obtain ⟨m, hmM, hk1, hk2⟩ := ih
          rcases lt_or_eq_of_le hk2 with hlt | rfl
          · exact ⟨m, hmM, by omega, hlt⟩
          · exact ⟨m + 1, by omega, Nat.lt_succ_self _, hφ_mono (Nat.lt_succ_self (m + 1))⟩
      obtain ⟨m, hmM, hk1, hk2⟩ := hex_m; exact le_trans (hc_max m k hk1 hk2) (hM m hmM)

end ParityIllustration

/-! ### 3. Word-Language Decomposition and Fairly Mixing Proof -/

section WordLanguage

variable {C : Type*}

/-- A set `P ⊆ C^+` is closed under concatenation if `x ++ y ∈ P` whenever `x, y ∈ P`. -/
def IsClosedUnderConcat (P : Set (List C)) : Prop := ∀ x y, x ∈ P → y ∈ P → x ++ y ∈ P

/-- Definitional unfolding of `IsClosedUnderConcat`. -/
lemma isClosedUnderConcat_def (P : Set (List C)) :
    IsClosedUnderConcat P = ∀ x y, x ∈ P → y ∈ P → x ++ y ∈ P := rfl

/-- Characterization of `IsClosedUnderConcat`. -/
@[simp, grind =] lemma isClosedUnderConcat_iff (P : Set (List C)) :
    IsClosedUnderConcat P ↔ ∀ x y, x ∈ P → y ∈ P → x ++ y ∈ P := Iff.rfl

/-- A set `P ⊆ C^+` is closed under cyclic shifts if `y ∈ P` whenever `x ∈ P` and
`IsCyclicShift x y`. -/
def IsClosedUnderCyclicShift (P : Set (List C)) : Prop := ∀ x y, x ∈ P → IsCyclicShift x y → y ∈ P

/-- Definitional unfolding of `IsClosedUnderCyclicShift`. -/
lemma isClosedUnderCyclicShift_def (P : Set (List C)) :
    IsClosedUnderCyclicShift P = ∀ x y, x ∈ P → IsCyclicShift x y → y ∈ P := rfl

/-- Characterization of `IsClosedUnderCyclicShift`. -/
@[simp, grind =] lemma isClosedUnderCyclicShift_iff (P : Set (List C)) :
    IsClosedUnderCyclicShift P ↔ ∀ x y, x ∈ P → IsCyclicShift x y → y ∈ P := Iff.rfl

/-- The winning condition `W_P = {x y_1 y_2 ... | x ∈ C^*, y_i ∈ P}` generated by a set of
nonempty finite words `P`. -/
def wordLanguage (P : Set (List C)) : Set (ℕ → C) :=
  {α | ∃ (x : List C) (ys : ℕ → List C) (hys : ∀ n, ys n ≠ []),
    (∀ n, ys n ∈ P) ∧ α = prependWord x (flattenInf ys hys)}

/-- Definitional unfolding of `wordLanguage`. -/
lemma wordLanguage_def (P : Set (List C)) :
    wordLanguage P = {α | ∃ (x : List C) (ys : ℕ → List C) (hys : ∀ n, ys n ≠ []),
      (∀ n, ys n ∈ P) ∧ α = prependWord x (flattenInf ys hys)} := rfl

/-- Membership characterization for `wordLanguage`. -/
@[simp, grind =] lemma mem_wordLanguage_iff (P : Set (List C)) (α : ℕ → C) :
    α ∈ wordLanguage P ↔ ∃ (x : List C) (ys : ℕ → List C) (hys : ∀ n, ys n ≠ []),
      (∀ n, ys n ∈ P) ∧ α = prependWord x (flattenInf ys hys) := Iff.rfl

private lemma length_le_flatten_map_range (ys : ℕ → List C) (hys : ∀ n, ys n ≠ []) (n : ℕ) :
    n ≤ ((List.range n).map ys).flatten.length := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.length_append]
    have hpos : 1 ≤ (ys k).length := List.length_pos_of_ne_nil (hys k); omega

/-- The infinite-concatenation winning condition `wordLanguage P` is prefix-independent. -/
theorem wordLanguage_prefixIndependent (P : Set (List C)) :
    PrefixIndependent (wordLanguage P) := by
  intro x₀ α; refine ⟨?_, ?_⟩
  · rintro ⟨x, ys, hys, hyP, rfl⟩
    exact ⟨x₀ ++ x, ys, hys, hyP, (prependWord_append x₀ x _).symm⟩
  · rintro ⟨x, ys, hys, hyP, hα⟩
    let L₀ := x₀.length; have hsplit := flattenInf_split ys hys L₀
    let z := x ++ ((List.range L₀).map ys).flatten
    have hLz : L₀ ≤ z.length := by
      simp only [z, List.length_append]
      exact le_trans (length_le_flatten_map_range ys hys L₀) (Nat.le_add_left _ _)
    have heq : prependWord x₀ α =
        prependWord z (flattenInf (fun k ↦ ys (L₀ + k)) (fun k ↦ hys (L₀ + k))) := by
      rw [hα, ← hsplit, ← prependWord_append]
    have htake_len : (z.take L₀).length = L₀ := List.length_take_of_le hLz
    have hz_eq : z = z.take L₀ ++ z.drop L₀ := (List.take_append_drop L₀ z).symm
    rw [hz_eq, prependWord_append] at heq
    refine ⟨z.drop L₀, fun k ↦ ys (L₀ + k), fun k ↦ hys (L₀ + k), fun k ↦ hyP (L₀ + k), ?_⟩
    funext m; have hm := congrFun heq (L₀ + m)
    have h1 : prependWord x₀ α (L₀ + m) = α m := prependWord_add_length x₀ α m
    have h2 : prependWord (z.take L₀)
        (prependWord (z.drop L₀) (flattenInf (fun k ↦ ys (L₀ + k)) (fun k ↦ hys (L₀ + k))))
        (L₀ + m) =
        prependWord (z.drop L₀) (flattenInf (fun k ↦ ys (L₀ + k)) (fun k ↦ hys (L₀ + k))) m := by
      rw [prependWord_ge (by omega), htake_len, Nat.add_sub_cancel_left]
    exact h1.symm.trans (hm.trans h2)

private lemma isClosedUnderConcat_flatten_range {P : Set (List C)}
    (hCat : IsClosedUnderConcat P) {ys : ℕ → List C} (hyP : ∀ n, ys n ∈ P)
    {k : ℕ} (hk : 1 ≤ k) : ((List.range k).map ys).flatten ∈ P := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  induction m with
  | zero => simpa using hyP 0
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton]
    exact hCat _ _ (ih (Nat.succ_pos m)) (hyP (m + 1))

private lemma isClosedUnderConcat_flatten_replicate {P : Set (List C)}
    (hCat : IsClosedUnderConcat P) {z : List C} (hz : z ∈ P) {q : ℕ} (hq : 1 ≤ q) :
    (List.replicate q z).flatten ∈ P := by
  simpa [List.map_const'] using
    isClosedUnderConcat_flatten_range hCat (ys := fun _ ↦ z) (fun _ ↦ hz) hq

private lemma getElem_flatten_replicate {z : List C} (hz : z ≠ []) :
    ∀ (q m : ℕ) (hm : m < (List.replicate q z).flatten.length),
      (List.replicate q z).flatten[m] =
        z[m % z.length]'(Nat.mod_lt m (List.length_pos_of_ne_nil hz))
  | 0, m, hm => by simp at hm
  | q + 1, m, hm => by
    have hstep : (List.replicate (q + 1) z).flatten = z ++ (List.replicate q z).flatten := rfl
    have hlen_rep : (List.replicate q z).flatten.length = q * z.length := by
      simp [List.length_flatten, List.map_replicate, List.sum_replicate]
    have hlen_succ : (List.replicate (q + 1) z).flatten.length = (q + 1) * z.length := by
      simp [List.length_flatten, List.map_replicate, List.sum_replicate]
    have hopt := congrArg (fun l : List C ↦ l[m]?) hstep
    by_cases hmz : m < z.length
    · have h1 : m < (z ++ (List.replicate q z).flatten).length := by simp; omega
      rw [List.getElem?_eq_getElem hm, List.getElem?_eq_getElem h1, Option.some.injEq,
        List.getElem_append_left hmz] at hopt
      rw [hopt]; congr 1; exact (Nat.mod_eq_of_lt hmz).symm
    · have hge := Nat.not_lt.mp hmz
      have hm' : m - z.length < (List.replicate q z).flatten.length := by
        rw [hlen_rep]; rw [hlen_succ, Nat.succ_mul] at hm; omega
      have h1 : m < (z ++ (List.replicate q z).flatten).length := by
        rw [List.length_append, hlen_rep]; omega
      rw [List.getElem?_eq_getElem hm, List.getElem?_eq_getElem h1, Option.some.injEq,
        List.getElem_append_right (by omega)] at hopt
      rw [hopt, getElem_flatten_replicate hz q (m - z.length) hm']; congr 1
      have hmod : (m - z.length + z.length) % z.length = (m - z.length) % z.length :=
        Nat.add_mod_right _ _
      rw [← hmod, Nat.sub_add_cancel hge]

private lemma eq_flatten_replicate_of_getElem {w z : List C} (hz : z ≠ []) {q : ℕ}
    (hlen : w.length = q * z.length)
    (hget : ∀ (m : ℕ) (hm : m < w.length),
      w[m] = z[m % z.length]'(Nat.mod_lt m (List.length_pos_of_ne_nil hz))) :
    w = (List.replicate q z).flatten := by
  have hlen_rep : ((List.replicate q z).flatten).length = q * z.length := by
    simp [List.length_flatten, List.map_replicate, List.sum_replicate]
  exact List.ext_getElem (hlen.trans hlen_rep.symm) fun m hm1 hm2 ↦ by
    rw [hget m hm1, getElem_flatten_replicate hz q m hm2]

/-- The period set of `wordLanguage P` equals `P` whenever `P ⊆ C^+` is closed under
concatenations and cyclic shifts and `C^+ \ P` is closed under concatenations. -/
theorem periods_wordLanguage {P : Set (List C)} (hNe : ∀ x ∈ P, x ≠ [])
    (hCatP : IsClosedUnderConcat P) (hShiftP : IsClosedUnderCyclicShift P)
    (hCatCompl : IsClosedUnderConcat ({x : List C | x ≠ []} \ P)) :
    periods (wordLanguage P) = P := by
  ext z
  refine ⟨?_, fun hzP ↦ ⟨hNe z hzP, [], fun _ ↦ z, fun _ ↦ hNe z hzP, fun _ ↦ hzP, by simp⟩⟩
  rintro ⟨hz, x, ys, hys, hyP, hper⟩
  have hzpos : 0 < z.length := List.length_pos_of_ne_nil hz
  let pos : ℕ → ℕ := fun n ↦ x.length + ((List.range n).map ys).flatten.length
  have hpos_mono : StrictMono pos := strictMono_nat_of_lt_succ fun n ↦ by
    simp only [pos, List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.length_append]
    have : 0 < (ys n).length := List.length_pos_of_ne_nil (hys n); omega
  let f : Fin (z.length + 1) → Fin z.length := fun n ↦ ⟨pos n % z.length, Nat.mod_lt _ hzpos⟩
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hmod_eq_ab : pos a % z.length = pos b % z.length := congrArg Fin.val hfab
  have hex_ij : ∃ i j : ℕ, i < j ∧ pos i % z.length = pos j % z.length := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact ⟨a.val, b.val, hlt, hmod_eq_ab⟩
    · exact ⟨b.val, a.val, hgt, hmod_eq_ab.symm⟩
  obtain ⟨i, j, hij, hmod_eq⟩ := hex_ij
  let ys' : ℕ → List C := fun k ↦ ys (i + k); have hys' : ∀ k, ys' k ≠ [] := fun k ↦ hys (i + k)
  let w : List C := ((List.range (j - i)).map ys').flatten
  have hwP : w ∈ P := isClosedUnderConcat_flatten_range hCatP (fun k ↦ hyP (i + k)) (by omega)
  have hpos_j : pos j = pos i + w.length := by
    have hj_eq : j = i + (j - i) := (Nat.add_sub_of_le hij.le).symm
    have hrange : List.range j = List.range i ++ (List.range (j - i)).map (fun k ↦ i + k) := by
      conv_lhs => rw [hj_eq, List.range_add]
    simp only [pos, w, ys', hrange, List.map_append, List.flatten_append, List.length_append,
      List.map_map, Function.comp_def, Nat.add_assoc]
  have hdvd : z.length ∣ w.length := by
    have hdiv_i := Nat.div_add_mod (pos i) z.length; have hdiv_j := Nat.div_add_mod (pos j) z.length
    refine ⟨pos j / z.length - pos i / z.length, ?_⟩
    have hmul : z.length * (pos j / z.length - pos i / z.length) =
        z.length * (pos j / z.length) - z.length * (pos i / z.length) := Nat.mul_sub _ _ _
    omega
  obtain ⟨q, hq_mul⟩ := hdvd
  have hw_pos : 0 < w.length := by have : pos i < pos j := hpos_mono hij; omega
  have hq_pos : 1 ≤ q := by rw [hq_mul] at hw_pos; exact Nat.pos_of_mul_pos_left hw_pos
  let r : ℕ := pos i % z.length; have hr_lt : r < z.length := Nat.mod_lt _ hzpos
  let z' : List C := z.drop r ++ z.take r
  have hz'_shift : IsCyclicShift z z' := ⟨z.take r, z.drop r, (List.take_append_drop r z).symm, rfl⟩
  have hz'_len : z'.length = z.length := hz'_shift.length_eq.symm
  have hz'_ne : z' ≠ [] := hz'_shift.ne_nil hz
  have hshift_eq : flattenInf ys' hys' =
      prependWord w (flattenInf (fun k ↦ ys' (j - i + k)) (fun k ↦ hys' (j - i + k))) :=
    (flattenInf_split ys' hys' (j - i)).symm
  have hper_pos : ∀ m : ℕ, periodicWord z hz (pos i + m) = flattenInf ys' hys' m := by
    intro m; have h1 := congrFun hper (pos i + m); have hsplit_i := flattenInf_split ys hys i
    have heq_i : prependWord x (flattenInf ys hys) =
        prependWord (x ++ ((List.range i).map ys).flatten) (flattenInf ys' hys') := by
      rw [← hsplit_i, ← prependWord_append]
    rw [heq_i] at h1
    have hlen_i : (x ++ ((List.range i).map ys).flatten).length = pos i := by simp [pos]
    rw [← hlen_i, prependWord_add_length, hlen_i] at h1; exact h1
  have hw_rep : w = (List.replicate q z').flatten := by
    apply eq_flatten_replicate_of_getElem hz'_ne (by rw [hq_mul, hz'_len, Nat.mul_comm])
    intro m hm; have hm_w : w[m] = flattenInf ys' hys' m := by rw [hshift_eq, prependWord_lt hm]
    rw [hm_w, ← hper_pos m, periodicWord_def]
    have hz'_get : z'[m % z'.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hz'_ne)) =
        z[(r + m) % z.length]'(Nat.mod_lt _ hzpos) := by
      have hrm : (r + m) % z.length = (r + m % z.length) % z.length := by simp [Nat.add_mod]
      by_cases hlt : r + m % z.length < z.length
      · have h1 : m % z'.length < (z.drop r).length := by simp [hz'_len]; omega
        rw [List.getElem_append_left h1, List.getElem_drop]; congr 1
        rw [hrm, Nat.mod_eq_of_lt hlt, hz'_len]
      · have hge := Nat.not_lt.mp hlt
        have h1 : (z.drop r).length ≤ m % z'.length := by simp [hz'_len]; omega
        rw [List.getElem_append_right h1, List.getElem_take]; congr 1
        have hsub : r + m % z.length - z.length < z.length := by
          have : m % z.length < z.length := Nat.mod_lt _ hzpos; omega
        rw [hrm, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub, hz'_len, List.length_drop]; omega
    rw [hz'_get]; congr 1; simp [r, Nat.add_mod]
  have hz'P : z' ∈ P := by
    by_contra hz'notP
    have hcompl : w ∈ {u : List C | u ≠ []} \ P := by
      rw [hw_rep]; exact isClosedUnderConcat_flatten_replicate hCatCompl ⟨hz'_ne, hz'notP⟩ hq_pos
    exact hcompl.2 hwP
  exact hShiftP z' z hz'P hz'_shift.symm

/-! #### Interval slices and cut-and-delete machinery for `wordLanguage_fairlyMixing` -/

private def wordSlice (α : ℕ → C) (a b : ℕ) : List C := takeWord (b - a) (dropWord a α)

@[simp] private lemma length_wordSlice (α : ℕ → C) (a b : ℕ) :
    (wordSlice α a b).length = b - a := length_takeWord (b - a) (dropWord a α)

@[simp] private lemma getElem_wordSlice {α : ℕ → C} {a b i : ℕ}
    (hi : i < (wordSlice α a b).length) : (wordSlice α a b)[i] = α (a + i) := by simp [wordSlice]

private lemma wordSlice_ne_nil {α : ℕ → C} {a b : ℕ} (hab : a < b) : wordSlice α a b ≠ [] := by
  intro h; have hlen := congrArg List.length h; simp at hlen; omega

private lemma wordSlice_append (α : ℕ → C) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    wordSlice α a b ++ wordSlice α b c = wordSlice α a c := by
  apply List.ext_getElem (by simp; omega)
  intro i hi1 hi2; simp only [List.length_append, length_wordSlice] at hi1 hi2
  by_cases hi : i < b - a
  · rw [List.getElem_append_left (by simpa using hi),
      getElem_wordSlice (by simp; omega), getElem_wordSlice (by simp; omega)]
  · have hge := Nat.not_lt.mp hi
    rw [List.getElem_append_right (by simpa using hge),
      getElem_wordSlice (by simp; omega), getElem_wordSlice (by simp; omega)]
    simp only [length_wordSlice]; congr 1; omega

private lemma wordSlice_prependWord_flattenInf (x : List C) (ys : ℕ → List C)
    (hys : ∀ n, ys n ≠ []) (n : ℕ) :
    wordSlice (prependWord x (flattenInf ys hys))
      (x.length + ((List.range n).map ys).flatten.length)
      (x.length + ((List.range (n + 1)).map ys).flatten.length) = ys n := by
  have hsplit := flattenInf_split ys hys n
  have heq : prependWord x (flattenInf ys hys) =
      prependWord (x ++ ((List.range n).map ys).flatten)
        (flattenInf (fun k ↦ ys (n + k)) (fun k ↦ hys (n + k))) := by
    rw [← hsplit, ← prependWord_append]
  have hlen_step : x.length + ((List.range (n + 1)).map ys).flatten.length -
      (x.length + ((List.range n).map ys).flatten.length) = (ys n).length := by
    simp [List.range_succ, List.map_append, List.flatten_append]; omega
  apply List.ext_getElem (by rw [length_wordSlice, hlen_step])
  intro i hi1 hi2; rw [getElem_wordSlice hi1, heq]
  have hlen_pre : (x ++ ((List.range n).map ys).flatten).length =
      x.length + ((List.range n).map ys).flatten.length := List.length_append
  rw [← hlen_pre, prependWord_add_length, flattenInf_eq_prependWord]
  have hi_ys : i < ((fun k ↦ ys (n + k)) 0).length := by simpa using hi2
  rw [prependWord_lt hi_ys]; simp

private lemma wordSlice_flattenInf (xs : ℕ → List C) (hxs : ∀ n, xs n ≠ []) (n : ℕ) :
    wordSlice (flattenInf xs hxs)
      (((List.range n).map xs).flatten.length)
      (((List.range (n + 1)).map xs).flatten.length) = xs n := by
  simpa using wordSlice_prependWord_flattenInf [] xs hxs n

private lemma prependWord_flattenInf_of_cuts (α : ℕ → C) (c : ℕ → ℕ) (hc : StrictMono c) :
    prependWord (wordSlice α 0 (c 0))
      (flattenInf (fun r ↦ wordSlice α (c r) (c (r + 1)))
        (fun r ↦ wordSlice_ne_nil (hc (Nat.lt_succ_self r)))) = α := by
  let ys : ℕ → List C := fun r ↦ wordSlice α (c r) (c (r + 1))
  have hys : ∀ r, ys r ≠ [] := fun r ↦ wordSlice_ne_nil (hc (Nat.lt_succ_self r))
  have hpref : ∀ R : ℕ,
      wordSlice α 0 (c 0) ++ ((List.range R).map ys).flatten = wordSlice α 0 (c R) := by
    intro R; induction R with
    | zero => simp
    | succ r ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton, ← List.append_assoc, ih]
      exact wordSlice_append α (Nat.zero_le _) (hc (Nat.lt_succ_self r)).le
  funext n; have hsplit := flattenInf_split ys hys (n + 1)
  rw [← hsplit, ← prependWord_append, hpref (n + 1)]
  have hn_lt : n < (wordSlice α 0 (c (n + 1))).length := by
    rw [length_wordSlice, Nat.sub_zero]
    exact lt_of_lt_of_le (Nat.lt_succ_self n) (hc.id_le (n + 1))
  rw [prependWord_lt hn_lt, getElem_wordSlice hn_lt, Nat.zero_add]

private lemma prependWord_flattenInf_eq_of_prefixes (x : List C) (ys : ℕ → List C)
    (hys : ∀ n, ys n ≠ []) (β : ℕ → C)
    (hpref : ∀ R : ℕ, x ++ ((List.range R).map ys).flatten = wordSlice β 0
      ((x ++ ((List.range R).map ys).flatten).length))
    (hunb : ∀ N : ℕ, ∃ R : ℕ, N < (x ++ ((List.range R).map ys).flatten).length) :
    prependWord x (flattenInf ys hys) = β := by
  funext n; obtain ⟨R, hNR⟩ := hunb n; have hsplit := flattenInf_split ys hys R
  rw [← hsplit, ← prependWord_append, prependWord_lt hNR]
  have hopt := congrArg (fun l : List C ↦ l[n]?) (hpref R)
  have hlen_slice : n < (wordSlice β 0 (x ++ ((List.range R).map ys).flatten).length).length := by
    simpa using hNR
  rw [List.getElem?_eq_getElem hNR, List.getElem?_eq_getElem hlen_slice, Option.some.injEq,
    getElem_wordSlice hlen_slice, Nat.zero_add] at hopt
  exact hopt

private lemma wordSlice_block_split (xs : ℕ → List C) (hxs : ∀ n, xs n ≠ []) (n d : ℕ)
    (hd : d ≤ (xs n).length) :
    let X : ℕ → ℕ := fun m ↦ ((List.range m).map xs).flatten.length
    wordSlice (flattenInf xs hxs) (X n) (X n + d) = (xs n).take d ∧
    wordSlice (flattenInf xs hxs) (X n + d) (X (n + 1)) = (xs n).drop d := by
  intro X
  have hX_succ : X (n + 1) = X n + (xs n).length := by simp [X, List.range_succ, List.map_append]
  have hsplit := wordSlice_append (flattenInf xs hxs)
    (show X n ≤ X n + d by omega) (show X n + d ≤ X (n + 1) by omega)
  rw [wordSlice_flattenInf xs hxs n] at hsplit
  have htake : wordSlice (flattenInf xs hxs) (X n) (X n + d) = (xs n).take d := by
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2; rw [getElem_wordSlice hi1, List.getElem_take]
    have hopt := congrArg (fun l : List C ↦ l[i]?) hsplit
    have h1 : i < (wordSlice (flattenInf xs hxs) (X n) (X n + d)).length := hi1
    have h2 : i < (xs n).length := by simp at hi2; omega
    rw [List.getElem?_append_left h1, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2, Option.some.injEq, getElem_wordSlice h1] at hopt
    exact hopt
  refine ⟨htake, ?_⟩
  have hdrop := congrArg (List.drop d) hsplit
  rw [htake, List.drop_append_of_le_length (by simp [hd]), List.drop_take] at hdrop
  simp only [Nat.sub_self, List.take_zero, List.nil_append] at hdrop
  exact hdrop

private lemma flattenInf_funext {xs₁ xs₂ : ℕ → List C} (hxy : ∀ n, xs₁ n = xs₂ n)
    (h₁ : ∀ n, xs₁ n ≠ []) (h₂ : ∀ n, xs₂ n ≠ []) :
    flattenInf xs₁ h₁ = flattenInf xs₂ h₂ := by
  funext m; induction m using Nat.strong_induction_on generalizing xs₁ xs₂ with
  | ind m ih =>
    by_cases hm : m < (xs₁ 0).length
    · have hm₂ : m < (xs₂ 0).length := by simpa [hxy 0] using hm
      rw [flattenInf_eq_prependWord xs₁ h₁, prependWord_lt hm,
        flattenInf_eq_prependWord xs₂ h₂, prependWord_lt hm₂]; simp [hxy 0]
    · have hge := Nat.not_lt.mp hm; have hge₂ : (xs₂ 0).length ≤ m := by simpa [hxy 0] using hge
      have hpos : 0 < (xs₁ 0).length := List.length_pos_of_ne_nil (h₁ 0)
      have hsub : m - (xs₁ 0).length < m := by omega
      rw [flattenInf_eq_prependWord xs₁ h₁, prependWord_ge hge,
        flattenInf_eq_prependWord xs₂ h₂, prependWord_ge hge₂]
      have hlen0 : (xs₁ 0).length = (xs₂ 0).length := congrArg List.length (hxy 0)
      rw [← hlen0]
      exact ih (m - (xs₁ 0).length) hsub (fun n ↦ hxy (n + 1))
        (fun n ↦ h₁ (n + 1)) (fun n ↦ h₂ (n + 1))

private lemma delete_opp_parity_mem {P : Set (List C)}
    (hCatCompl : IsClosedUnderConcat ({x : List C | x ≠ []} \ P))
    (hShiftCompl : IsClosedUnderCyclicShift ({x : List C | x ≠ []} \ P))
    {xs : ℕ → List C} (hxs : ∀ n, xs n ≠ []) (hx_notP : ∀ n, xs n ∉ P)
    (p k K d₀ d₁ : ℕ) (hkK : k < K) (hd₀ : d₀ < (xs (2 * k + p)).length)
    (hd₁ : d₁ < (xs (2 * K + p)).length)
    (hsliceP : wordSlice (flattenInf xs hxs)
      (((List.range (2 * k + p)).map xs).flatten.length + d₀)
      (((List.range (2 * K + p)).map xs).flatten.length + d₁) ∈ P) :
    (xs (2 * k + p)).drop d₀ ++
      (((List.range' (k + 1) (K - (k + 1))).map (fun m ↦ xs (2 * m + p))).flatten ++
        (xs (2 * K + p)).take d₁) ∈ P := by
  by_contra hnotP; let α : ℕ → C := flattenInf xs hxs
  let X : ℕ → ℕ := fun n ↦ ((List.range n).map xs).flatten.length
  have hX_succ : ∀ n, X (n + 1) = X n + (xs n).length := fun n ↦ by
    simp [X, List.range_succ, List.map_append]
  have hX_mono : StrictMono X := strictMono_nat_of_lt_succ fun n ↦ by
    rw [hX_succ]; have := List.length_pos_of_ne_nil (hxs n); omega
  let a : List C := (xs (2 * k + p)).drop d₀; let b : List C := (xs (2 * K + p)).take d₁
  have ha_ne : a ≠ [] := fun h ↦ by
    have hlen := congrArg List.length h; simp only [a, List.length_drop, List.length_nil] at hlen
    omega
  let pre : ℕ → List C := fun s ↦
    ((List.range s).map (fun j ↦ xs (2 * (k + j) + p + 1) ++ xs (2 * (k + j + 1) + p))).flatten
  let rest : ℕ → List C := fun s ↦
    ((List.range' (k + s + 1) (K - (k + s + 1))).map (fun m ↦ xs (2 * m + p))).flatten ++ b
  let Q : ℕ → List C := fun s ↦ a ++ pre s ++ rest s
  have hQ0 : Q 0 = a ++
      (((List.range' (k + 1) (K - (k + 1))).map (fun m ↦ xs (2 * m + p))).flatten ++ b) := by
    simp [Q, pre, rest, List.append_assoc]
  have hQ_ne : ∀ s, Q s ≠ [] := fun s h ↦
    ha_ne (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1).1
  have hQ_inv : ∀ s < K - k, Q s ∉ P := by
    intro s; induction s with
    | zero => intro _; rwa [hQ0]
    | succ s ih =>
      intro hs
      have h1 : rest s ++ a ++ pre s ∈ {u : List C | u ≠ []} \ P :=
        hShiftCompl (Q s) _ ⟨hQ_ne s, ih (by omega)⟩
          ⟨a ++ pre s, rest s, rfl, by simp [List.append_assoc]⟩
      have h2 := hCatCompl _ _ ⟨hxs (2 * (k + s) + p + 1), hx_notP _⟩ h1
      have hrest_step : rest s = xs (2 * (k + s + 1) + p) ++ rest (s + 1) := by
        have hsub : K - (k + s + 1) = (K - (k + s + 2)) + 1 := by omega
        have hadd : k + s + 1 + 1 = k + (s + 1) + 1 := by omega
        dsimp only [rest]
        rw [hsub, List.range'_succ, List.map_cons, List.flatten_cons, hadd, List.append_assoc]
      have h3 : xs (2 * (k + s) + p + 1) ++ (rest s ++ a ++ pre s) =
          (xs (2 * (k + s) + p + 1) ++ xs (2 * (k + s + 1) + p)) ++ rest (s + 1) ++ a ++ pre s := by
        rw [hrest_step]; simp [List.append_assoc]
      rw [h3] at h2
      have h4 : Q (s + 1) ∈ {u : List C | u ≠ []} \ P := by
        apply hShiftCompl _ _ h2
        refine ⟨(xs (2 * (k + s) + p + 1) ++ xs (2 * (k + s + 1) + p)) ++ rest (s + 1),
          a ++ pre s, by simp [List.append_assoc], ?_⟩
        simp [Q, pre, List.range_succ, List.map_append, List.flatten_append, List.append_assoc]
      exact h4.2
  have h1 : rest (K - k - 1) ++ a ++ pre (K - k - 1) ∈ {u : List C | u ≠ []} \ P :=
    hShiftCompl (Q (K - k - 1)) _ ⟨hQ_ne _, hQ_inv (K - k - 1) (by omega)⟩
      ⟨a ++ pre (K - k - 1), rest (K - k - 1), rfl, by simp [List.append_assoc]⟩
  have h2 := hCatCompl _ _ ⟨hxs (2 * (k + (K - k - 1)) + p + 1), hx_notP _⟩ h1
  have hrest_last : rest (K - k - 1) = b := by
    have hzero : K - (k + (K - k - 1) + 1) = 0 := by omega
    simp [rest, hzero]
  rw [hrest_last] at h2
  have ha_slice : a = wordSlice α (X (2 * k + p) + d₀) (X (2 * k + p + 1)) :=
    (wordSlice_block_split xs hxs (2 * k + p) d₀ hd₀.le).2.symm
  have hb_slice : b = wordSlice α (X (2 * K + p)) (X (2 * K + p) + d₁) :=
    (wordSlice_block_split xs hxs (2 * K + p) d₁ hd₁.le).1.symm
  have hmid_slice : ∀ t ≤ K - k - 1,
      pre (t + 1) = wordSlice α (X (2 * k + p + 1)) (X (2 * (k + t + 1) + p + 1)) := by
    intro t; induction t with
    | zero =>
      intro _; dsimp only [pre]; rw [List.range_one, List.map_singleton, List.flatten_singleton]
      simp only [Nat.add_zero]
      have s1 := wordSlice_flattenInf xs hxs (2 * k + p + 1)
      have s2 := wordSlice_flattenInf xs hxs (2 * (k + 1) + p)
      have heq_idx : 2 * k + p + 1 + 1 = 2 * (k + 1) + p := by omega
      rw [← s1, ← s2, ← heq_idx,
        wordSlice_append α (hX_mono.monotone (by omega)) (hX_mono.monotone (by omega))]
    | succ t iht =>
      intro ht; have hprev := iht (by omega); dsimp only [pre] at hprev ⊢
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton, hprev]
      have s1 := wordSlice_flattenInf xs hxs (2 * (k + (t + 1)) + p + 1)
      have s2 := wordSlice_flattenInf xs hxs (2 * (k + (t + 1) + 1) + p)
      have heq1 : 2 * (k + t + 1) + p + 1 = 2 * (k + (t + 1)) + p + 1 := by omega
      have heq2 : 2 * (k + (t + 1)) + p + 1 + 1 = 2 * (k + (t + 1) + 1) + p := by omega
      rw [heq1, ← s1, ← s2, ← heq2,
        wordSlice_append α (hX_mono.monotone (by omega)) (hX_mono.monotone (by omega)),
        wordSlice_append α (hX_mono.monotone (by omega)) (hX_mono.monotone (by omega))]
  have hslice_eq : a ++ pre (K - k - 1) ++ xs (2 * (k + (K - k - 1)) + p + 1) ++ b =
      wordSlice α (X (2 * k + p) + d₀) (X (2 * K + p) + d₁) := by
    have hcr_le : X (2 * k + p) + d₀ ≤ X (2 * k + p + 1) := by rw [hX_succ]; omega
    rcases Nat.eq_zero_or_pos (K - k - 1) with h0 | hpos_diff
    · have hK_eq : K = k + 1 := by omega
      have hpre0 : pre (K - k - 1) = [] := by simp [h0, pre]
      rw [hpre0, List.append_nil, h0]; simp only [Nat.add_zero]
      rw [ha_slice, hb_slice, ← wordSlice_flattenInf xs hxs (2 * k + p + 1)]
      have heq_idx : 2 * k + p + 1 + 1 = 2 * K + p := by omega
      change wordSlice α (X (2 * k + p) + d₀) (X (2 * k + p + 1)) ++
        wordSlice α (X (2 * k + p + 1)) (X (2 * k + p + 1 + 1)) ++
        wordSlice α (X (2 * K + p)) (X (2 * K + p) + d₁) =
        wordSlice α (X (2 * k + p) + d₀) (X (2 * K + p) + d₁)
      rw [heq_idx, wordSlice_append α hcr_le (hX_mono.monotone (by omega)),
        wordSlice_append α (le_trans hcr_le (hX_mono.monotone (by omega))) (by omega)]
    · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K - k - 1 ≠ 0)
      have hm := hmid_slice t (by omega); have ht' : K - k - 1 = t + 1 := ht
      have hassoc : a ++ pre (t + 1) ++ xs (2 * (k + (t + 1)) + p + 1) ++ b =
          (a ++ (pre (t + 1) ++ xs (2 * (k + (t + 1)) + p + 1))) ++ b := by simp [List.append_assoc]
      rw [ht', hassoc, hm, ha_slice, hb_slice]
      have heq_idx : 2 * (k + t + 1) + p + 1 + 1 = 2 * K + p := by omega
      change wordSlice α (X (2 * k + p) + d₀) (X (2 * k + p + 1)) ++
        (wordSlice α (X (2 * k + p + 1)) (X (2 * (k + t + 1) + p + 1)) ++
          xs (2 * (k + t + 1) + p + 1)) ++
        wordSlice α (X (2 * K + p)) (X (2 * K + p) + d₁) =
        wordSlice α (X (2 * k + p) + d₀) (X (2 * K + p) + d₁)
      rw [← wordSlice_flattenInf xs hxs (2 * (k + t + 1) + p + 1),
        wordSlice_append α (hX_mono.monotone (by omega)) (hX_mono.monotone (by omega)),
        heq_idx, wordSlice_append α hcr_le (hX_mono.monotone (by omega)),
        wordSlice_append α (le_trans hcr_le (hX_mono.monotone (by omega))) (by omega)]
  have h3 : wordSlice α (X (2 * k + p) + d₀) (X (2 * K + p) + d₁) ∈
      {u : List C | u ≠ []} \ P := by
    apply hShiftCompl _ _ h2
    refine ⟨xs (2 * (k + (K - k - 1)) + p + 1) ++ b, a ++ pre (K - k - 1),
      by simp [List.append_assoc], ?_⟩
    rw [← hslice_eq]; simp [List.append_assoc]
  exact h3.2 hsliceP

/-- Every `wordLanguage P` satisfying the closure hypotheses of the technical decomposition is
fairly mixing. -/
theorem wordLanguage_fairlyMixing {P : Set (List C)} (hNe : ∀ x ∈ P, x ≠ [])
    (hCatP : IsClosedUnderConcat P) (hShiftP : IsClosedUnderCyclicShift P)
    (hCatCompl : IsClosedUnderConcat ({x : List C | x ≠ []} \ P))
    (hShiftCompl : IsClosedUnderCyclicShift ({x : List C | x ≠ []} \ P)) :
    FairlyMixing (wordLanguage P) := by
  have hpi := wordLanguage_prefixIndependent P
  refine ⟨fun x α β ⟨hα, hβ⟩ ↦ ⟨fun h ↦ hα ((hpi x α).mp h), (hpi x β).mpr hβ⟩, ?_, ?_⟩
  · intro S hS x _ α ⟨_, hα⟩
    rcases hS with rfl | rfl
    · exact (hpi x α).mp hα
    · exact fun h ↦ hα ((hpi x α).mpr h)
  · intro S hS xs hxs ⟨heven, hodd, hper⟩
    have hperP : ∀ n, xs n ∈ P ↔ periodicWord (xs n) (hxs n) ∈ wordLanguage P := by
      intro n; have hmem_per : xs n ∈ periods (wordLanguage P) ↔ xs n ∈ P := by
        rw [periods_wordLanguage hNe hCatP hShiftP hCatCompl]
      exact ⟨fun h ↦ (hmem_per.mpr h).2, fun h ↦ hmem_per.mp ⟨hxs n, h⟩⟩
    rcases hS with rfl | rfl
    · refine ⟨[], xs, hxs, fun n ↦ (hperP n).mpr (hper n), (prependWord_nil _).symm⟩
    · intro hmem; obtain ⟨x, ys, hys, hyP, hα_eq⟩ := hmem
      set α : ℕ → C := flattenInf xs hxs
      let X : ℕ → ℕ := fun n ↦ ((List.range n).map xs).flatten.length
      let Y : ℕ → ℕ := fun i ↦ x.length + ((List.range i).map ys).flatten.length
      have hX_succ : ∀ n, X (n + 1) = X n + (xs n).length := fun n ↦ by
        simp [X, List.range_succ, List.map_append]
      have hX_mono : StrictMono X := strictMono_nat_of_lt_succ fun n ↦ by
        rw [hX_succ]; have := List.length_pos_of_ne_nil (hxs n); omega
      have hY_succ : ∀ i, Y (i + 1) = Y i + (ys i).length := fun i ↦ by
        simp [Y, List.range_succ, List.map_append, Nat.add_assoc]
      have hY_mono : StrictMono Y := strictMono_nat_of_lt_succ fun i ↦ by
        rw [hY_succ]; have := List.length_pos_of_ne_nil (hys i); omega
      have hslice_Y : ∀ {i j : ℕ}, i < j → wordSlice α (Y i) (Y j) ∈ P := by
        intro i j hij; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
        induction d with
        | zero =>
          have hs : wordSlice α (Y i) (Y (i + 1)) = ys i := by
            rw [hα_eq]; exact wordSlice_prependWord_flattenInf x ys hys i
          simpa [hs] using hyP i
        | succ d ih =>
          rw [← wordSlice_append α (hY_mono (by omega : i < i + d + 1)).le
            (hY_mono (by omega : i + d + 1 < i + (d + 1) + 1)).le]
          have hs : wordSlice α (Y (i + d + 1)) (Y (i + (d + 1) + 1)) = ys (i + d + 1) := by
            rw [hα_eq]; exact wordSlice_prependWord_flattenInf x ys hys (i + d + 1)
          exact hCatP _ _ (ih (by omega)) (hs ▸ hyP (i + d + 1))
      have hblk_ex : ∀ t : ℕ, ∃ n : ℕ, X n ≤ t ∧ t < X (n + 1) := fun t ↦ by
        induction t with
        | zero =>
          refine ⟨0, le_rfl, ?_⟩; have h1 : X (0 + 1) = (xs 0).length := by simp [X]
          have := List.length_pos_of_ne_nil (hxs 0); omega
        | succ t ih =>
          obtain ⟨n, hn1, hn2⟩ := ih
          rcases lt_or_eq_of_le (Nat.succ_le_of_lt hn2) with hlt | heq
          · exact ⟨n, by omega, hlt⟩
          · refine ⟨n + 1, by omega, ?_⟩
            rw [hX_succ]; have := List.length_pos_of_ne_nil (hxs (n + 1)); omega
      choose blk hblk_le hblk_lt using hblk_ex
      have hblk_mono : Monotone blk := fun t₁ t₂ ht ↦ by
        by_contra hnot; have hlt_blk : blk t₂ < blk t₁ := Nat.lt_of_not_ge hnot
        have h1 : X (blk t₂ + 1) ≤ X (blk t₁) := hX_mono.monotone (Nat.succ_le_of_lt hlt_blk)
        have := hblk_lt t₂; have := hblk_le t₁; omega
      have hparity_inf : ∃ p < 2, ∀ N : ℕ, ∃ m > N, ∃ i : ℕ, blk (Y i) = 2 * m + p := by
        by_contra hno; push Not at hno
        obtain ⟨N0, hN0⟩ := hno 0 (by decide); obtain ⟨N1, hN1⟩ := hno 1 (by decide)
        let B := 2 * max N0 N1 + 2; let i := X B
        have hYi : X B ≤ Y i := le_trans (Nat.le_refl (X B)) (hY_mono.id_le i)
        have hblki : B ≤ blk (Y i) := by
          by_contra hlt; have hlt' : blk (Y i) < B := Nat.lt_of_not_ge hlt
          have := lt_of_lt_of_le (hblk_lt (Y i)) (hX_mono.monotone (by omega : blk (Y i) + 1 ≤ B))
          omega
        have hmod : blk (Y i) % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
        have hdiv : 2 * (blk (Y i) / 2) + blk (Y i) % 2 = blk (Y i) := Nat.div_add_mod _ _
        rcases Nat.le_succ_iff.mp hmod with hle0 | heq1
        · exact hN0 (blk (Y i) / 2) (by omega) i (by omega)
        · exact hN1 (blk (Y i) / 2) (by omega) i (by omega)
      obtain ⟨p, hp2, hinf_p⟩ := hparity_inf
      choose nextM hnextM_gt nextI hnextI_eq using hinf_p
      let M : ℕ → ℕ := Nat.rec (nextM 0) (fun _ prev ↦ nextM prev)
      let idx : ℕ → ℕ := Nat.rec (nextI 0) (fun r _ ↦ nextI (M r))
      have hM_mono : StrictMono M := strictMono_nat_of_lt_succ fun r ↦ hnextM_gt (M r)
      have hidx_blk : ∀ r, blk (Y (idx r)) = 2 * M r + p := fun r ↦ by
        cases r with | zero => exact hnextI_eq 0 | succ r => exact hnextI_eq (M r)
      have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun r ↦ by
        have hM_lt : M r < M (r + 1) := hM_mono (Nat.lt_succ_self r)
        have hlt_blk : blk (Y (idx r)) < blk (Y (idx (r + 1))) := by
          rw [hidx_blk r, hidx_blk (r + 1)]; omega
        by_contra hnot
        exact not_lt_of_ge (hblk_mono (hY_mono.monotone (Nat.not_lt.mp hnot))) hlt_blk
      let xsP : ℕ → List C := fun m ↦ xs (2 * m + p)
      have hxsP_ne : ∀ m, xsP m ≠ [] := fun m ↦ hxs (2 * m + p)
      have hβ_not : flattenInf xsP hxsP_ne ∉ wordLanguage P := by
        rcases Nat.eq_zero_or_pos p with hp0 | hppos
        · have hflat : flattenInf xsP hxsP_ne =
              flattenInf (fun m ↦ xs (2 * m)) (fun m ↦ hxs (2 * m)) :=
            flattenInf_funext (fun m ↦ congrArg xs (by omega)) _ _
          intro ⟨x₀, ys₀, hys₀, hyP₀, hα₀⟩
          exact heven ⟨x₀, ys₀, hys₀, hyP₀, hflat.symm.trans hα₀⟩
        · have hp1 : p = 1 := by omega
          have hflat : flattenInf xsP hxsP_ne =
              flattenInf (fun m ↦ xs (2 * m + 1)) (fun m ↦ hxs (2 * m + 1)) :=
            flattenInf_funext (fun m ↦ congrArg xs (by omega)) _ _
          intro ⟨x₀, ys₀, hys₀, hyP₀, hα₀⟩
          exact hodd ⟨x₀, ys₀, hys₀, hyP₀, hflat.symm.trans hα₀⟩
      let d : ℕ → ℕ := fun r ↦ Y (idx r) - X (2 * M r + p)
      have hY_eq : ∀ r, Y (idx r) = X (2 * M r + p) + d r := fun r ↦ by
        have hle := hblk_le (Y (idx r)); rw [hidx_blk r] at hle; dsimp only [d]; omega
      have hd_lt : ∀ r, d r < (xs (2 * M r + p)).length := fun r ↦ by
        have hlt := hblk_lt (Y (idx r)); have := hY_eq r; rw [hidx_blk r, hX_succ] at hlt; omega
      let x' : List C := ((List.range (M 0)).map xsP).flatten ++ (xs (2 * M 0 + p)).take (d 0)
      let y' : ℕ → List C := fun r ↦
        (xs (2 * M r + p)).drop (d r) ++
          (((List.range' (M r + 1) (M (r + 1) - (M r + 1))).map xsP).flatten ++
            (xs (2 * M (r + 1) + p)).take (d (r + 1)))
      have hy'_ne : ∀ r, y' r ≠ [] := fun r h ↦ by
        have hlen := congrArg List.length h
        simp only [y', List.length_append, List.length_drop, List.length_nil] at hlen
        have := hd_lt r; omega
      have hy'_in_P : ∀ r, y' r ∈ P := fun r ↦ by
        have hsliceP : wordSlice (flattenInf xs hxs)
            (X (2 * M r + p) + d r) (X (2 * M (r + 1) + p) + d (r + 1)) ∈ P := by
          rw [← hY_eq r, ← hY_eq (r + 1)]; exact hslice_Y (hidx_mono (Nat.lt_succ_self r))
        exact delete_opp_parity_mem hCatCompl hShiftCompl hxs (fun n h ↦ hper n ((hperP n).mp h))
          p (M r) (M (r + 1)) (d r) (d (r + 1)) (hM_mono (Nat.lt_succ_self r))
          (hd_lt r) (hd_lt (r + 1)) hsliceP
      have hβ_mem : flattenInf xsP hxsP_ne ∈ wordLanguage P := by
        refine ⟨x', y', hy'_ne, hy'_in_P, Eq.symm ?_⟩
        let YP : ℕ → ℕ := fun m ↦ ((List.range m).map xsP).flatten.length
        have hrange'_last : ∀ (a k : ℕ), List.range' a (k + 1) = List.range' a k ++ [a + k] := by
          intro a k; induction k generalizing a with
          | zero => simp
          | succ k ihk =>
            calc List.range' a (k + 1 + 1)
              _ = a :: List.range' (a + 1) (k + 1) := List.range'_succ
              _ = a :: (List.range' (a + 1) k ++ [a + 1 + k]) := by rw [ihk]
              _ = (a :: List.range' (a + 1) k) ++ [a + (k + 1)] := by
                rw [List.cons_append]; simp only [Nat.add_assoc, Nat.add_comm 1 k]
              _ = List.range' a (k + 1) ++ [a + (k + 1)] := by rw [← List.range'_succ]
        have hrange_add : ∀ a k : ℕ, List.range (a + k) = List.range a ++ List.range' a k := by
          intro a k; induction k with
          | zero => simp
          | succ k ihk =>
            rw [← Nat.add_assoc, List.range_succ, ihk, hrange'_last, List.append_assoc]
        have hpref_R : ∀ R : ℕ,
            x' ++ ((List.range R).map y').flatten =
              ((List.range (M R)).map xsP).flatten ++ (xs (2 * M R + p)).take (d R) := by
          intro R; induction R with
          | zero => simp [x']
          | succ r ih =>
            have hM_lt : M r < M (r + 1) := hM_mono (Nat.lt_succ_self r)
            have hsucc : r.succ = r + 1 := rfl
            rw [hsucc] at *
            rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
              List.flatten_singleton, ← List.append_assoc, ih]
            have hrange_split : List.range (M (r + 1)) =
                List.range (M r) ++ (M r :: List.range' (M r + 1) (M (r + 1) - (M r + 1))) := by
              have hsub : M (r + 1) - M r = (M (r + 1) - (M r + 1)) + 1 := by omega
              have h1 : List.range' (M r) (M (r + 1) - M r) =
                  M r :: List.range' (M r + 1) (M (r + 1) - (M r + 1)) := by
                rw [hsub, List.range'_succ]
              have hM_eq : M (r + 1) = M r + (M (r + 1) - M r) := (Nat.add_sub_of_le hM_lt.le).symm
              rw [← h1]; conv_lhs => rw [hM_eq, hrange_add]
            dsimp only [y']
            rw [hrange_split, List.map_append, List.map_cons, List.flatten_append,
              List.flatten_cons]
            dsimp only [xsP]; simp only [List.append_assoc]; congr 1
            rw [← List.append_assoc, List.take_append_drop]
        apply prependWord_flattenInf_eq_of_prefixes x' y' hy'_ne (flattenInf xsP hxsP_ne)
        · intro R; rw [hpref_R R]
          apply List.ext_getElem (by simp)
          intro i hi1 hi2; rw [getElem_wordSlice hi2, Nat.zero_add]
          by_cases hi : i < YP (M R)
          · rw [List.getElem_append_left (by simpa [YP] using hi)]
            have hsplit := flattenInf_split xsP hxsP_ne (M R)
            rw [← hsplit, prependWord_lt (by simpa [YP] using hi)]
          · have hge := Nat.not_lt.mp hi
            rw [List.getElem_append_right (by simpa [YP] using hge), List.getElem_take]
            have hsplit := flattenInf_split xsP hxsP_ne (M R)
            rw [← hsplit, prependWord_ge (by simpa [YP] using hge), flattenInf_eq_prependWord]
            have hi_sub : i - YP (M R) < ((fun k ↦ xsP (M R + k)) 0).length := by
              simp only [List.length_append, List.length_take] at hi1
              have := hd_lt R; simp only [YP, xsP, Nat.add_zero] at hi1 ⊢; omega
            rw [prependWord_lt hi_sub]; simp [YP, xsP]
        · intro N; refine ⟨N + 1, ?_⟩
          have hlen := length_le_flatten_map_range y' hy'_ne (N + 1)
          simp only [List.length_append]; omega
      exact hβ_not hβ_mem

/-- Characterization of `EnergyCondition val` as `wordLanguage {y | y ≠ [] ∧ wordVal val y < 0}`. -/
theorem energyCondition_eq_wordLanguage {G : Type*} [AddGroup G] [LinearOrder G]
    [AddLeftMono G] (val : C → G) :
    EnergyCondition val = wordLanguage {y : List C | y ≠ [] ∧ wordVal val y < 0} := by
  ext α; have hdrop0 : dropWord 0 α = α := funext fun n ↦ by simp
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, hφ_mono, hφ_anti⟩
    let x := takeWord (φ 0 + 1) α
    let ys : ℕ → List C := fun k ↦ wordSlice α (φ k + 1) (φ (k + 1) + 1)
    have hys : ∀ k, ys k ≠ [] := fun k ↦
      wordSlice_ne_nil (Nat.succ_lt_succ (hφ_mono (Nat.lt_succ_self k)))
    have hyP : ∀ k, ys k ∈ {y : List C | y ≠ [] ∧ wordVal val y < 0} := by
      intro k; refine ⟨hys k, ?_⟩
      have htake : takeWord (φ (k + 1) + 1) α = takeWord (φ k + 1) α ++ ys k := by
        have h1 : wordSlice α 0 (φ k + 1) = takeWord (φ k + 1) α := by simp [wordSlice, hdrop0]
        have h2 : wordSlice α 0 (φ (k + 1) + 1) = takeWord (φ (k + 1) + 1) α := by
          simp [wordSlice, hdrop0]
        rw [← h1, ← h2]
        exact (wordSlice_append α (Nat.zero_le _)
          (Nat.succ_le_succ (hφ_mono (Nat.lt_succ_self k)).le)).symm
      have hval : prefixVal val α (φ (k + 1)) = prefixVal val α (φ k) + wordVal val (ys k) := by
        rw [prefixVal_def, prefixVal_def, htake, wordVal_append]
      have hlt := hφ_anti (Nat.lt_succ_self k); dsimp only at hlt; rw [hval] at hlt
      exact lt_of_add_lt_add_left (a := prefixVal val α (φ k)) (by simpa using hlt)
    refine ⟨x, ys, hys, hyP, ?_⟩
    have hc_mono : StrictMono (fun k ↦ φ k + 1) := fun a b hab ↦ Nat.succ_lt_succ (hφ_mono hab)
    have hcuts := prependWord_flattenInf_of_cuts α (fun k ↦ φ k + 1) hc_mono
    have hx_eq : wordSlice α 0 (φ 0 + 1) = x := by simp [wordSlice, hdrop0, x]
    rw [hx_eq] at hcuts; exact hcuts.symm
  · rintro ⟨x, ys, hys, hyP, rfl⟩
    let L : ℕ → ℕ := fun k ↦ x.length + ((List.range (k + 1)).map ys).flatten.length
    have hL_pos : ∀ k, 1 ≤ L k := fun k ↦
      le_trans (Nat.le_add_left 1 k)
        (le_trans (length_le_flatten_map_range ys hys (k + 1)) (Nat.le_add_left _ _))
    have hL_succ : ∀ k, L (k + 1) = L k + (ys (k + 1)).length := fun k ↦ by
      simp [L, List.range_succ, List.map_append, List.flatten_append, Nat.add_assoc]
    let φ : ℕ → ℕ := fun k ↦ L k - 1
    have hφ_succ : ∀ k, φ k + 1 = L k := fun k ↦ Nat.sub_add_cancel (hL_pos k)
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
      have := hφ_succ k; have := hφ_succ (k + 1); have := hL_succ k
      have := List.length_pos_of_ne_nil (hys (k + 1)); omega
    have hpref_L : ∀ k, prefixVal val (prependWord x (flattenInf ys hys)) (φ k) =
        wordVal val x + wordVal val ((List.range (k + 1)).map ys).flatten := by
      intro k; rw [prefixVal_def, hφ_succ k]
      have hsplit := flattenInf_split ys hys (k + 1)
      have heq : prependWord x (flattenInf ys hys) =
          prependWord (x ++ ((List.range (k + 1)).map ys).flatten)
            (flattenInf (fun r ↦ ys (k + 1 + r)) (fun r ↦ hys (k + 1 + r))) := by
        rw [← hsplit, ← prependWord_append]
      have htake : takeWord (L k) (prependWord x (flattenInf ys hys)) =
          x ++ ((List.range (k + 1)).map ys).flatten := by
        rw [heq]
        have hlen : (x ++ ((List.range (k + 1)).map ys).flatten).length = L k := List.length_append
        rw [← hlen]
        exact List.ext_getElem (by simp) fun i hi1 hi2 ↦ by
          rw [getElem_takeWord hi1, prependWord_lt hi2]
      rw [htake, wordVal_append]
    refine ⟨φ, hφ_mono, strictAnti_nat_of_succ_lt fun k ↦ ?_⟩
    rw [hpref_L (k + 1), hpref_L k, List.range_succ, List.map_append, List.map_singleton,
      List.flatten_append, List.flatten_singleton, wordVal_append, ← add_assoc]
    have hneg : wordVal val (ys (k + 1)) < 0 := (hyP (k + 1)).2
    have h1 : wordVal val ((List.range (k + 1)).map ys).flatten + wordVal val (ys (k + 1)) <
        wordVal val ((List.range (k + 1)).map ys).flatten := by
      simpa using add_lt_add_right hneg (wordVal val ((List.range (k + 1)).map ys).flatten)
    simpa only [add_assoc] using add_lt_add_right h1 (wordVal val x)

/-- Every energy condition over a totally ordered group is fairly mixing. -/
theorem energyCondition_fairlyMixing {G : Type*} [AddGroup G] [LinearOrder G]
    [AddLeftMono G] [AddRightMono G] (val : C → G) :
    FairlyMixing (EnergyCondition val) := by
  rw [energyCondition_eq_wordLanguage val]
  have hshift_iff : ∀ u v : List C, wordVal val (u ++ v) < 0 ↔ wordVal val (v ++ u) < 0 := by
    suffices h : ∀ u v : List C, wordVal val (u ++ v) < 0 → wordVal val (v ++ u) < 0 from
      fun u v ↦ ⟨h u v, h v u⟩
    intro u v huv; rw [wordVal_append] at huv ⊢
    simpa [add_assoc] using
      add_lt_add_right (add_lt_add_left huv (wordVal val u)) (-(wordVal val u))
  have hcomm_ne : ∀ u v : List C, u ++ v ≠ [] → v ++ u ≠ [] := fun u v h ↦ by
    simp only [ne_eq, List.append_eq_nil_iff, not_and] at h ⊢; exact fun hv hu ↦ h hu hv
  refine wordLanguage_fairlyMixing (fun _ hy ↦ hy.1)
    (fun x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ ↦ ⟨List.append_ne_nil_of_left_ne_nil hx1 y, by
      rw [wordVal_append]; simpa using add_lt_add hx2 hy2⟩)
    (fun x y ⟨hx1, hx2⟩ ⟨u, v, hu, hv⟩ ↦ by
      subst hu hv; exact ⟨hcomm_ne u v hx1, (hshift_iff u v).mp hx2⟩)
    (fun x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ ↦ ?_)
    (fun x y ⟨hx1, hx2⟩ ⟨u, v, hu, hv⟩ ↦ ?_)
  · simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_lt] at hx2 hy2 ⊢
    refine ⟨List.append_ne_nil_of_left_ne_nil hx1 y, fun _ ↦ ?_⟩
    rw [wordVal_append]; exact add_nonneg (hx2 hx1) (hy2 hy1)
  · subst hu hv
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_lt] at hx2 ⊢
    refine ⟨hcomm_ne u v hx1, fun _ ↦ ?_⟩
    by_contra hlt; exact not_lt_of_ge (hx2 hx1) ((hshift_iff u v).mpr (lt_of_not_ge hlt))

/-- Every energy condition over a totally ordered group is bi-positional (Theorem 2,
). -/
theorem energyCondition_biPositional {G : Type*} [Finite C] [AddGroup G] [LinearOrder G]
    [AddLeftMono G] [AddRightMono G] (val : C → G) :
    BiPositional (EnergyCondition val) :=
  (energyCondition_fairlyMixing val).biPositional

end WordLanguage

end Papers.arxiv_2205_04508
