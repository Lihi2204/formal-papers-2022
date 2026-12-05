module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Noah Kravitz, "Cats in cubes",
   arXiv:2211.14887, https://arxiv.org/abs/2211.14887. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2211_14887.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2211_14887.CatsInCubes
import Papers.arxiv_2211_14887.PatchellSpiro

/-!
# General words, Theorem 2, and repeated-letter examples

General parity-partition and unique-pair bounds on word occurrences in discrete tori, Theorem 2 of
`arXiv:2211.14887` characterizing extremal labelings for distinct-letter words (together with its
`zmodStepVectors` form for `w.length ≤ n`), and applications to `LION`, `TIGER`, `FELINE`, and
`ELEPHANT`.

## Main declarations

- `Papers.arxiv_2211_14887.oddIdxPred`, `evenIdxPred`, `DisjointParityIndices`, `oePair`:
  parity-index predicates and consecutive odd--even pairs of a word.
- `Papers.arxiv_2211_14887.wordOccurrences_mul_le_countSetPair`, `countWord_le_asymm`,
  `countWord_le_symm`: upper bounds under disjoint parity indices and injective `oePair`.
- `Papers.arxiv_2211_14887.thm_word_le`, `thm_word_eq_iff`, `thm_word_zmod`: Theorem 2 and
  its `zmodStepVectors` form for distinct-letter words.
- `Papers.arxiv_2211_14887.lionWord`, `tigerWord`, `felineWord`, `elephantWord` and their
  corresponding bounds and obstructions.

## Source correspondence

Formalizes `main.tex` (Section 3, lines 203--216), proved under
standard Lean axioms.

## Formalization Notes

See `README.md#formalization-notes` for the minor factor-of-2 proof-step discrepancy at
`main.tex:163`.
-/

public section

namespace Papers.arxiv_2211_14887

/-! ### Parity-partition predicates and unique-pair word bounds (`main.tex:210-215`) -/

/-- Predicate holding of letters appearing at even 0-based (odd 1-based) indices of `w`. -/
def oddIdxPred {α : Type*} (w : List α) (a : α) : Prop :=
  ∃ i : Fin w.length, Even i.1 ∧ w[i] = a

theorem oddIdxPred_def {α : Type*} (w : List α) (a : α) :
    oddIdxPred w a ↔ ∃ i : Fin w.length, Even i.1 ∧ w[i] = a :=
  Iff.rfl

@[simp]
theorem oddIdxPred_iff {α : Type*} (w : List α) (a : α) :
    oddIdxPred w a ↔ ∃ i : Fin w.length, Even i.1 ∧ w[i] = a :=
  Iff.rfl

/-- Decidability of `oddIdxPred w` when `α` has decidable equality. -/
instance instDecidablePredOddIdxPred {α : Type*} [DecidableEq α] (w : List α) :
    DecidablePred (oddIdxPred w) := fun a ↦ by
  rw [oddIdxPred_def]
  exact inferInstance

/-- Predicate holding of letters appearing at odd 0-based (even 1-based) indices of `w`. -/
def evenIdxPred {α : Type*} (w : List α) (a : α) : Prop :=
  ∃ i : Fin w.length, Odd i.1 ∧ w[i] = a

theorem evenIdxPred_def {α : Type*} (w : List α) (a : α) :
    evenIdxPred w a ↔ ∃ i : Fin w.length, Odd i.1 ∧ w[i] = a :=
  Iff.rfl

@[simp]
theorem evenIdxPred_iff {α : Type*} (w : List α) (a : α) :
    evenIdxPred w a ↔ ∃ i : Fin w.length, Odd i.1 ∧ w[i] = a :=
  Iff.rfl

/-- Decidability of `evenIdxPred w` when `α` has decidable equality. -/
instance instDecidablePredEvenIdxPred {α : Type*} [DecidableEq α] (w : List α) :
    DecidablePred (evenIdxPred w) := fun a ↦ by
  rw [evenIdxPred_def]
  exact inferInstance

/-- Condition (1) of `main.tex:215`: no letter appears at both even and odd indices of `w`. -/
def DisjointParityIndices {α : Type*} (w : List α) : Prop :=
  ∀ a, ¬ (oddIdxPred w a ∧ evenIdxPred w a)

theorem disjointParityIndices_iff {α : Type*} (w : List α) :
    DisjointParityIndices w ↔ ∀ a, ¬ (oddIdxPred w a ∧ evenIdxPred w a) :=
  Iff.rfl

/-- Oriented `(O, E)` letter pair at consecutive indices `(k, k + 1)` of `w`. -/
def oePair {α : Type*} (w : List α) (k : Fin (w.length - 1)) : α × α :=
  if Even k.1 then (w[k.1]'(by omega), w[k.1 + 1]'(by omega))
  else (w[k.1 + 1]'(by omega), w[k.1]'(by omega))

theorem oePair_def {α : Type*} (w : List α) (k : Fin (w.length - 1)) :
    oePair w k =
      if Even k.1 then (w[k.1]'(by omega), w[k.1 + 1]'(by omega))
      else (w[k.1 + 1]'(by omega), w[k.1]'(by omega)) := by
  rw [oePair]

/-- Every duplicate-free word `w` has disjoint even- and odd-index letter sets. -/
theorem disjointParityIndices_of_nodup {α : Type*} {w : List α} (hw : w.Nodup) :
    DisjointParityIndices w := by
  rintro a ⟨⟨i, hi, hia⟩, ⟨j, hj, hja⟩⟩
  have hij : i.1 = j.1 := hw.getElem_inj_iff.1 (hia.trans hja.symm)
  rw [hij] at hi
  exact Nat.not_odd_iff_even.2 hi hj

/-- Every duplicate-free word `w` has an injective consecutive-pair map `oePair w`. -/
theorem oePair_injective_of_nodup {α : Type*} {w : List α} (hw : w.Nodup) :
    Function.Injective (oePair w) := by
  intro k₁ k₂ h
  rw [oePair_def, oePair_def] at h
  by_cases h1 : Even k₁.1 <;> by_cases h2 : Even k₂.1
  · simp only [h1, h2, ↓reduceIte] at h
    exact Fin.ext (hw.getElem_inj_iff.1 (congrArg Prod.fst h))
  · simp only [h1, h2, ↓reduceIte] at h
    have ha : k₁.1 = k₂.1 + 1 := hw.getElem_inj_iff.1 (congrArg Prod.fst h)
    have hb : k₁.1 + 1 = k₂.1 := hw.getElem_inj_iff.1 (congrArg Prod.snd h)
    omega
  · simp only [h1, h2, ↓reduceIte] at h
    have ha : k₁.1 + 1 = k₂.1 := hw.getElem_inj_iff.1 (congrArg Prod.fst h)
    have hb : k₁.1 = k₂.1 + 1 := hw.getElem_inj_iff.1 (congrArg Prod.snd h)
    omega
  · simp only [h1, h2, ↓reduceIte] at h
    have ha : k₁.1 + 1 = k₂.1 + 1 := hw.getElem_inj_iff.1 (congrArg Prod.fst h)
    exact Fin.ext (by omega)

private def edgeOfWordOcc {d : ℕ} {n : Fin d → ℕ} {α : Type*} (w : List α)
    (x : (i : Fin d) → ZMod (n i)) (y : Fin d → ℤ) (k : Fin (w.length - 1)) :
    ((i : Fin d) → ZMod (n i)) × (Fin d → ℤ) :=
  if Even k.1 then (x + (k.1 : ℤ) • castStep n y, y)
  else (x + ((k.1 + 1 : ℕ) : ℤ) • castStep n y, -y)

private lemma edgeOfWordOcc_mem {d : ℕ} {n : Fin d → ℕ} {α : Type*} (w : List α)
    (L : ((i : Fin d) → ZMod (n i)) → α) {x : (i : Fin d) → ZMod (n i)} {y : Fin d → ℤ}
    (hxy : IsWordAt w L x y) (k : Fin (w.length - 1)) :
    (edgeOfWordOcc w x y k).2 ∈ stepVectors d ∧
      oddIdxPred w (L (edgeOfWordOcc w x y k).1) ∧
      evenIdxPred w (L ((edgeOfWordOcc w x y k).1 + castStep n (edgeOfWordOcc w x y k).2)) := by
  rw [isWordAt_def] at hxy
  rcases hxy with ⟨hy, hword⟩
  by_cases hk : Even k.1
  · simp only [edgeOfWordOcc, hk, ↓reduceIte]
    have hstep : x + (k.1 : ℤ) • castStep n y + castStep n y =
        x + ((k.1 + 1 : ℕ) : ℤ) • castStep n y := by
      push_cast; rw [add_smul, one_smul, add_assoc]
    have hk0 : w[k.1]'(by omega) = L (x + (k.1 : ℤ) • castStep n y) :=
      (hword ⟨k.1, by omega⟩).symm
    have hk1 : w[k.1 + 1]'(by omega) = L (x + ((k.1 + 1 : ℕ) : ℤ) • castStep n y) :=
      (hword ⟨k.1 + 1, by omega⟩).symm
    refine ⟨hy, ⟨⟨k.1, by omega⟩, hk, hk0⟩, ?_⟩
    rw [hstep]
    exact ⟨⟨k.1 + 1, by omega⟩, hk.add_one, hk1⟩
  · simp only [edgeOfWordOcc, hk, ↓reduceIte]
    have hstep : x + ((k.1 + 1 : ℕ) : ℤ) • castStep n y + castStep n (-y) =
        x + (k.1 : ℤ) • castStep n y := by
      rw [castStep_neg]; push_cast; rw [add_smul, one_smul]; abel
    have hk1 : w[k.1 + 1]'(by omega) = L (x + ((k.1 + 1 : ℕ) : ℤ) • castStep n y) :=
      (hword ⟨k.1 + 1, by omega⟩).symm
    have hk0 : w[k.1]'(by omega) = L (x + (k.1 : ℤ) • castStep n y) :=
      (hword ⟨k.1, by omega⟩).symm
    refine ⟨neg_mem_stepVectors.2 hy, ⟨⟨k.1 + 1, by omega⟩, Nat.even_add_one.2 hk, hk1⟩, ?_⟩
    rw [hstep]
    exact ⟨⟨k.1, by omega⟩, Nat.not_even_iff_odd.1 hk, hk0⟩

private lemma edgeOfWordOcc_pair {d : ℕ} {n : Fin d → ℕ} {α : Type*} (w : List α)
    (L : ((i : Fin d) → ZMod (n i)) → α) {x : (i : Fin d) → ZMod (n i)} {y : Fin d → ℤ}
    (hxy : IsWordAt w L x y) (k : Fin (w.length - 1)) :
    (L (edgeOfWordOcc w x y k).1,
      L ((edgeOfWordOcc w x y k).1 + castStep n (edgeOfWordOcc w x y k).2)) = oePair w k := by
  rw [isWordAt_def] at hxy
  rcases hxy with ⟨_, hword⟩
  rw [oePair_def]
  by_cases hk : Even k.1
  · simp only [edgeOfWordOcc, hk, ↓reduceIte]
    have hstep : x + (k.1 : ℤ) • castStep n y + castStep n y =
        x + ((k.1 + 1 : ℕ) : ℤ) • castStep n y := by
      push_cast; rw [add_smul, one_smul, add_assoc]
    rw [hstep]
    exact Prod.ext (hword ⟨k.1, by omega⟩) (hword ⟨k.1 + 1, by omega⟩)
  · simp only [edgeOfWordOcc, hk, ↓reduceIte]
    have hstep : x + ((k.1 + 1 : ℕ) : ℤ) • castStep n y + castStep n (-y) =
        x + (k.1 : ℤ) • castStep n y := by
      rw [castStep_neg]; push_cast; rw [add_smul, one_smul]; abel
    rw [hstep]
    exact Prod.ext (hword ⟨k.1 + 1, by omega⟩) (hword ⟨k.1, by omega⟩)

private lemma edgeOfWordOcc_injOn {d : ℕ} {n : Fin d → ℕ} {α : Type*} [DecidableEq α]
    [∀ i, NeZero (n i)] (w : List α) (L : ((i : Fin d) → ZMod (n i)) → α)
    (hinj : Function.Injective (oePair w)) :
    Set.InjOn (fun q : (((i : Fin d) → ZMod (n i)) × (Fin d → ℤ)) × Fin (w.length - 1) ↦
        edgeOfWordOcc w q.1.1 q.1.2 q.2)
      ((wordOccurrences w L) ×ˢ (Finset.univ : Finset (Fin (w.length - 1)))) := by
  rintro ⟨⟨x₁, y₁⟩, k₁⟩ h₁ ⟨⟨x₂, y₂⟩, k₂⟩ h₂ heq
  simp only [Set.mem_prod, Finset.mem_coe, mem_wordOccurrences, Finset.mem_univ,
    and_true] at h₁ h₂
  dsimp only at heq
  have hpair : oePair w k₁ = oePair w k₂ := by
    rw [← edgeOfWordOcc_pair w L h₁ k₁, ← edgeOfWordOcc_pair w L h₂ k₂, heq]
  have hk : k₁ = k₂ := hinj hpair
  subst hk
  by_cases hke : Even k₁.1
  · simp only [edgeOfWordOcc, hke, ↓reduceIte] at heq
    have hy : y₁ = y₂ := congrArg Prod.snd heq
    subst hy
    have hx : x₁ = x₂ := add_right_cancel (congrArg Prod.fst heq)
    subst hx
    rfl
  · simp only [edgeOfWordOcc, hke, ↓reduceIte] at heq
    have hy : y₁ = y₂ := neg_inj.1 (congrArg Prod.snd heq)
    subst hy
    have hx : x₁ = x₂ := add_right_cancel (congrArg Prod.fst heq)
    subst hx
    rfl

/-- Under `DisjointParityIndices w` and injective `oePair w`, `(w.length - 1) * countWord w L` is
at most `countSetPair L (oddIdxPred w) (evenIdxPred w)`. -/
theorem wordOccurrences_mul_le_countSetPair {d : ℕ} {n : Fin d → ℕ} {α : Type*} [DecidableEq α]
    [∀ i, NeZero (n i)] {w : List α} (hinj : Function.Injective (oePair w))
    (L : ((i : Fin d) → ZMod (n i)) → α) :
    (w.length - 1) * countWord w L ≤ countSetPair L (oddIdxPred w) (evenIdxPred w) := by
  rw [countWord_def, countSetPair_def]
  have hcard : ((wordOccurrences w L) ×ˢ (Finset.univ : Finset (Fin (w.length - 1)))).card =
      (w.length - 1) * (wordOccurrences w L).card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun q ↦ edgeOfWordOcc w q.1.1 q.1.2 q.2) ?_
    fun p hp q hq heq ↦ edgeOfWordOcc_injOn w L hinj (by simpa using hp) (by simpa using hq) heq
  rintro ⟨⟨x, y⟩, k⟩ hq
  simp only [Finset.mem_coe, Finset.mem_product, mem_wordOccurrences, Finset.mem_univ,
    and_true] at hq
  have hm := edgeOfWordOcc_mem w L hq k
  exact Finset.mem_coe.2 (Finset.mem_filter.2
    ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, hm.1⟩, hm.2⟩)

/-- Upper bound `(3^(d-1) / (w.length - 1)) ∏ n_i` on `countWord w L` on an asymmetric discrete
torus whenever `w` has length `≥ 2`, disjoint parity-index sets, and injective `oePair w`. -/
theorem countWord_le_asymm {d : ℕ} {n : Fin d → ℕ} {α : Type*} [DecidableEq α]
    [∀ i, NeZero (n i)] {w : List α} (hw2 : 2 ≤ w.length) (hdisj : DisjointParityIndices w)
    (hinj : Function.Injective (oePair w)) (L : ((i : Fin d) → ZMod (n i)) → α) :
    (countWord w L : ℝ) ≤
      (3 : ℝ) ^ ((d : ℤ) - 1) / ((w.length : ℝ) - 1) * ∏ i, (n i : ℝ) := by
  have hmul : ((w.length : ℝ) - 1) * (countWord w L : ℝ) ≤
      (countSetPair L (oddIdxPred w) (evenIdxPred w) : ℝ) := by
    have hnat := Nat.cast_le (α := ℝ).2 (wordOccurrences_mul_le_countSetPair hinj L)
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ w.length), Nat.cast_one] at hnat
    exact hnat
  have hspec := countSetPair_disjoint_le L hdisj
  have hpos : (0 : ℝ) < (w.length : ℝ) - 1 := by
    have : (2 : ℝ) ≤ w.length := by exact_mod_cast hw2
    linarith
  have hle : ((w.length : ℝ) - 1) * (countWord w L : ℝ) ≤
      (3 : ℝ) ^ ((d : ℤ) - 1) * ∏ i, (n i : ℝ) := le_trans hmul hspec
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  linarith

/-- Symmetric torus version of `countWord_le_asymm` on `(Fin d → ZMod n)`. -/
theorem countWord_le_symm {d n : ℕ} {α : Type*} [DecidableEq α] [NeZero n] {w : List α}
    (hw2 : 2 ≤ w.length) (hdisj : DisjointParityIndices w)
    (hinj : Function.Injective (oePair w)) (L : (Fin d → ZMod n) → α) :
    (countWord w L : ℝ) ≤ (3 : ℝ) ^ ((d : ℤ) - 1) / ((w.length : ℝ) - 1) * (n : ℝ) ^ d := by
  simpa [Finset.prod_const, Finset.card_fin] using
    countWord_le_asymm (n := fun _ : Fin d ↦ n) hw2 hdisj hinj L

/-! ### Theorem 2 (`main.tex:206-208`): distinct-letter words -/

/-- Upper-bound half of Theorem 2 (`main.tex:206-208`) for distinct-letter words `w`. -/
theorem thm_word_le {d n : ℕ} {α : Type*} [DecidableEq α] [NeZero n] {w : List α}
    (hw2 : 2 ≤ w.length) (hwnodup : w.Nodup) (L : (Fin d → ZMod n) → α) :
    (countWord w L : ℝ) ≤ (3 : ℝ) ^ ((d : ℤ) - 1) / ((w.length : ℝ) - 1) * (n : ℝ) ^ d :=
  countWord_le_symm hw2 (disjointParityIndices_of_nodup hwnodup)
    (oePair_injective_of_nodup hwnodup) L

private lemma countWord_dim_zero {d : ℕ} {n : Fin d → ℕ} {α : Type*} [DecidableEq α]
    [∀ i, NeZero (n i)] (w : List α) (L : ((i : Fin d) → ZMod (n i)) → α) (hd : d = 0) :
    countWord w L = 0 := by
  rw [countWord_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  have hcard : stepVectors d = ∅ := by rw [← Finset.card_eq_zero, card_stepVectors, hd]; simp
  intro p hp
  rw [mem_wordOccurrences, isWordAt_def, hcard] at hp
  exact absurd hp.1 (Finset.notMem_empty _)

private lemma zmod_add_pm1_mod2_ne {n : ℕ} [NeZero n] (hn : Even n) (a : ZMod n) {t : ℤ}
    (ht : t = -1 ∨ t = 1) :
    (a + (t : ZMod n)).val % 2 ≠ a.val % 2 := by
  obtain ⟨k, hk⟩ := hn
  have hm : 2 ∣ n := ⟨k, by omega⟩
  rcases ht with rfl | rfl
  · have h := val_add_natCast_mod_of_dvd hm (a + ((-1 : ℤ) : ZMod n)) 1
    have hadd : a + ((-1 : ℤ) : ZMod n) + (1 : ℕ) = a := by
      push_cast; ring
    rw [hadd, Nat.add_mod] at h
    omega
  · have h := val_add_natCast_mod_of_dvd hm a 1
    rw [Nat.add_mod] at h
    rw [Int.cast_one, ← Nat.cast_one (R := ZMod n)]
    omega

private lemma stepVec_basis_mem {d : ℕ} (i : Fin d) :
    (fun k : Fin d ↦ if k = i then (1 : ℤ) else 0) ∈ stepVectors d := by
  rw [mem_stepVectors]
  refine ⟨fun k ↦ by by_cases hk : k = i <;> simp [hk],
    fun h0 ↦ by simpa using congrFun h0 i⟩

private lemma stepVec_add_basis_mem {d : ℕ} {r j : Fin d} (hj : j ≠ r) :
    ((fun k : Fin d ↦ if k = r then (1 : ℤ) else 0) +
      fun k : Fin d ↦ if k = j then (1 : ℤ) else 0) ∈ stepVectors d := by
  rw [mem_stepVectors]
  refine ⟨fun k ↦ ?_, fun h0 ↦ by
    have h := congrFun h0 r
    simp [hj.symm] at h⟩
  rcases eq_or_ne k r with rfl | hkr
  · simp [hj.symm]
  · rcases eq_or_ne k j with rfl | hkj
    · simp [hkr]
    · simp [hkr, hkj]

private lemma stepVec_sub_basis_mem {d : ℕ} {r j : Fin d} (hj : j ≠ r) :
    ((fun k : Fin d ↦ if k = r then (1 : ℤ) else 0) -
      fun k : Fin d ↦ if k = j then (1 : ℤ) else 0) ∈ stepVectors d := by
  rw [mem_stepVectors]
  refine ⟨fun k ↦ ?_, fun h0 ↦ by
    have h := congrFun h0 r
    simp [hj.symm] at h⟩
  rcases eq_or_ne k r with rfl | hkr
  · simp [hj.symm]
  · rcases eq_or_ne k j with rfl | hkj
    · simp [hkr]
    · simp [hkr, hkj]

private lemma foldIndex_ge_sub_one {r t : ℕ} (hr : r ≤ t) :
    foldIndex r t = 2 * r - 2 - t := by
  rw [foldIndex_def, ite_eq_right_iff.2 (fun h ↦ absurd h (by omega))]

private lemma thm_word_eq_len2 {d n : ℕ} {α : Type*} [DecidableEq α] [NeZero n] {w : List α}
    (hw2 : w.length = 2) (hwnodup : w.Nodup) {L : (Fin d → ZMod n) → α}
    (heq : (countWord w L : ℝ) =
      (3 : ℝ) ^ ((d : ℤ) - 1) / ((w.length : ℝ) - 1) * (n : ℝ) ^ d) :
    IsGenPatchellSpiroWord w L := by
  have hne : w[0]'(by omega) ≠ w[1]'(by omega) := fun h ↦ by
    have := hwnodup.getElem_inj_iff.1 h
    omega
  have hcount : countWord w L = countSetPair L (· = w[0]'(by omega)) (· = w[1]'(by omega)) := by
    rw [countWord_def, countSetPair_def]
    congr 1
    ext ⟨x, y⟩
    simp only [mem_wordOccurrences, isWordAt_def, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, and_congr_right_iff]
    intro _
    constructor
    · intro h
      exact ⟨by simpa using h ⟨0, by omega⟩, by simpa using h ⟨1, by omega⟩⟩
    · rintro ⟨h0, h1⟩ k
      have hk : k.1 = 0 ∨ k.1 = 1 := by omega
      rcases hk with hk0 | hk1
      · simpa [hk0] using h0
      · simpa [hk1] using h1
  have hpair_eq : (countSetPair L (· = w[0]'(by omega)) (· = w[1]'(by omega)) : ℝ) =
      (3 : ℝ) ^ ((d : ℤ) - 1) * ∏ _i : Fin d, (n : ℝ) := by
    rw [← hcount, heq, hw2]
    norm_num [Finset.prod_const, Finset.card_fin]
  have hdisj : ∀ a, ¬ (a = w[0]'(by omega) ∧ a = w[1]'(by omega)) := fun a ⟨h0, h1⟩ ↦
    hne (h0.symm.trans h1)
  obtain ⟨r, ε, hr_even, h0, h1⟩ := (countSetPair_disjoint_eq_iff L hdisj).1 hpair_eq
  obtain ⟨k, hk⟩ := hr_even
  have hm : (2 * w.length - 2) ∣ n := by rw [hw2]; exact ⟨k, by omega⟩
  have hn2 : 2 ∣ n := by rwa [hw2] at hm
  rw [isGenPatchellSpiroWord_iff]
  refine ⟨hm, ?_⟩
  rw [dite_eq_right_iff.2 (fun h ↦ absurd h (by omega))]
  refine ⟨by omega, r, (ε.val : ZMod n), fun x ↦ ?_⟩
  have hval_mod : (x r - (ε.val : ZMod n)).val % 2 = 0 ↔ (x r).val % 2 = ε.val := by
    have hadd := val_add_natCast_mod_of_dvd hn2 (x r - (ε.val : ZMod n)) ε.val
    rw [sub_add_cancel] at hadd
    have hε := ZMod.val_lt ε
    rw [hadd, Nat.add_mod]
    omega
  have hm_eq : 2 * w.length - 2 = 2 := by omega
  have hval_cast :
      (ZMod.castHom hm (ZMod (2 * w.length - 2)) (x r - (ε.val : ZMod n))).val =
        (x r - (ε.val : ZMod n)).val % 2 := by
    rw [val_castHom_of_dvd hm, hm_eq]
  by_cases hpar : (x r).val % 2 = ε.val
  · have hidx : foldIndex w.length
        (ZMod.castHom hm (ZMod (2 * w.length - 2)) (x r - (ε.val : ZMod n))).val = 0 := by
      rw [hval_cast, hval_mod.2 hpar, foldIndex_of_lt (by omega)]
    simp only [hidx]
    exact (h0 x).2 hpar
  · have hnz : (x r - (ε.val : ZMod n)).val % 2 ≠ 0 := mt hval_mod.1 hpar
    have hmod1 : (x r - (ε.val : ZMod n)).val % 2 = 1 := by omega
    have hidx : foldIndex w.length
        (ZMod.castHom hm (ZMod (2 * w.length - 2)) (x r - (ε.val : ZMod n))).val = 1 := by
      rw [hval_cast, hmod1, foldIndex_of_lt (by omega)]
    simp only [hidx]
    exact h1 x hpar

private lemma thm_word_eq_len3 {d n : ℕ} {α : Type*} [DecidableEq α] [NeZero n] {w : List α}
    (hw3 : w.length = 3) (hwnodup : w.Nodup) {L : (Fin d → ZMod n) → α}
    (heq : (countWord w L : ℝ) =
      (3 : ℝ) ^ ((d : ℤ) - 1) / ((w.length : ℝ) - 1) * (n : ℝ) ^ d) :
    IsGenPatchellSpiroWord w L := by
  have hdisj := disjointParityIndices_of_nodup hwnodup
  have hinj := oePair_injective_of_nodup hwnodup
  have hmul : (countSetPair L (oddIdxPred w) (evenIdxPred w) : ℝ) =
      (3 : ℝ) ^ ((d : ℤ) - 1) * ∏ _i : Fin d, (n : ℝ) := by
    have h1 := Nat.cast_le (α := ℝ).2
      (wordOccurrences_mul_le_countSetPair (n := fun _ : Fin d ↦ n) hinj L)
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ w.length), Nat.cast_one, heq, hw3] at h1
    have h1' : (3 : ℝ) ^ ((d : ℤ) - 1) * (n : ℝ) ^ d ≤
        (countSetPair L (oddIdxPred w) (evenIdxPred w) : ℝ) := by
      have hrhs : (((3 : ℕ) : ℝ) - 1) *
          ((3 : ℝ) ^ ((d : ℤ) - 1) / (((3 : ℕ) : ℝ) - 1) * (n : ℝ) ^ d) =
          (3 : ℝ) ^ ((d : ℤ) - 1) * (n : ℝ) ^ d := by
        norm_num
        ring
      linarith
    have h2 := countSetPair_disjoint_le (n := fun _ : Fin d ↦ n) L hdisj
    have h3 : (∏ _i : Fin d, (n : ℝ)) = (n : ℝ) ^ d := by simp
    rw [h3] at h2 ⊢
    exact le_antisymm h2 h1'
  obtain ⟨r, ε, _, hO, hE⟩ := (countSetPair_disjoint_eq_iff L hdisj).1 hmul
  have hrange : ∀ x, L x = w[0]'(by omega) ∨ L x = w[1]'(by omega) ∨ L x = w[2]'(by omega) := by
    intro x
    by_cases hx : (x r).val % 2 = ε.val
    · obtain ⟨i, hi, hia⟩ := (oddIdxPred_def w (L x)).1 ((hO x).2 hx)
      have hi02 : i.1 = 0 ∨ i.1 = 2 := by
        have hlt : i.1 < 3 := hw3 ▸ i.isLt
        rcases hi with ⟨m, hm⟩
        omega
      rcases hi02 with hi0 | hi2
      · left; exact hia.symm.trans (by simp [hi0])
      · right; right; exact hia.symm.trans (by simp [hi2])
    · obtain ⟨i, hi, hia⟩ := (evenIdxPred_def w (L x)).1 (hE x hx)
      have hi1 : i.1 = 1 := by
        have hlt : i.1 < 3 := hw3 ▸ i.isLt
        rcases hi with ⟨m, hm⟩
        omega
      right; left; exact hia.symm.trans (by simp [hi1])
  let Lcat : (Fin d → ZMod n) → Letter := fun x ↦
    if L x = w[0]'(by omega) then Letter.C
    else if L x = w[1]'(by omega) then Letter.A
    else Letter.T
  have h01 : w[0]'(by omega) ≠ w[1]'(by omega) := fun h ↦ by
    have := hwnodup.getElem_inj_iff.1 h; omega
  have h02 : w[0]'(by omega) ≠ w[2]'(by omega) := fun h ↦ by
    have := hwnodup.getElem_inj_iff.1 h; omega
  have h12 : w[1]'(by omega) ≠ w[2]'(by omega) := fun h ↦ by
    have := hwnodup.getElem_inj_iff.1 h; omega
  have hL_match : ∀ x, L x = match Lcat x with
      | Letter.C => w[0]'(by omega)
      | Letter.A => w[1]'(by omega)
      | Letter.T => w[2]'(by omega) := by
    intro x
    dsimp only [Lcat]
    rcases hrange x with h | h | h
    · simp [h]
    · simp [h, h01.symm]
    · simp [h, h02.symm, h12.symm]
  have hcat_count : countCat Lcat = countWord w L := by
    rw [countCat_def, countWord_def, countWord_def]
    congr 1
    ext ⟨x, y⟩
    simp only [mem_wordOccurrences, isWordAt_def, and_congr_right_iff]
    intro _
    have hletter (z) (k : Fin 3) :
        Lcat z = [Letter.C, Letter.A, Letter.T][k.1] ↔
          L z = w[k.1]'(by rw [hw3]; exact k.isLt) := by
      rw [hL_match z]
      fin_cases k <;> cases Lcat z <;> simp [h01, h02, h12, h01.symm, h02.symm, h12.symm]
    constructor
    · intro h k
      have hk3 : k.1 < [Letter.C, Letter.A, Letter.T].length := by
        simp only [List.length_cons, List.length_nil]
        omega
      have hk := h ⟨k.1, hk3⟩
      simp only [Fin.getElem_fin] at hk ⊢
      exact (hletter _ ⟨k.1, by omega⟩).1 hk
    · intro h k
      have hk := h ⟨k.1, by rw [hw3]; exact k.isLt⟩
      simp only [Fin.getElem_fin] at hk ⊢
      exact (hletter _ k).2 hk
  have hcat_eq : (countCat Lcat : ℝ) = (3 : ℝ) ^ ((d : ℤ) - 1) / 2 * (n : ℝ) ^ d := by
    rw [hcat_count, heq, hw3]; norm_num
  obtain ⟨hn4, r', s, ε', hLcat⟩ := (isGenPatchellSpiroCAT_iff Lcat).1
    ((thm_multi_eq_iff Lcat).1 hcat_eq)
  have hm : (2 * w.length - 2) ∣ n := by rwa [hw3]
  rw [isGenPatchellSpiroWord_iff]
  refine ⟨hm, ?_⟩
  split_ifs
  refine ⟨r', s, ε', fun x ↦ ?_⟩
  rw [hL_match x, hLcat]
  cases genPatchellSpiroCAT hn4 r' s ε' x <;> simp

private lemma thm_word_eq_ge4 {d n : ℕ} {α : Type*} [DecidableEq α] [NeZero n] {w : List α}
    (hw4 : 4 ≤ w.length) (hwnodup : w.Nodup) {L : (Fin d → ZMod n) → α}
    (heq : (countWord w L : ℝ) =
      (3 : ℝ) ^ ((d : ℤ) - 1) / ((w.length : ℝ) - 1) * (n : ℝ) ^ d) :
    IsGenPatchellSpiroWord w L := by
  have hdisj := disjointParityIndices_of_nodup hwnodup
  have hinj := oePair_injective_of_nodup hwnodup
  have hpos_rhs : (0 : ℝ) < (3 : ℝ) ^ ((d : ℤ) - 1) / ((w.length : ℝ) - 1) * (n : ℝ) ^ d := by
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
    have hrpos : (0 : ℝ) < (w.length : ℝ) - 1 := by
      have : (4 : ℝ) ≤ w.length := by exact_mod_cast hw4
      linarith
    positivity
  have hword_pos : 0 < countWord w L := by
    exact_mod_cast (show (0 : ℝ) < countWord w L by linarith)
  have hd : 1 ≤ d := by
    by_contra hd0
    have h0 := countWord_dim_zero w L (by omega)
    omega
  have hpair_eq : (countSetPair L (oddIdxPred w) (evenIdxPred w) : ℝ) =
      (3 : ℝ) ^ ((d : ℤ) - 1) * ∏ _i : Fin d, (n : ℝ) := by
    have h1 := Nat.cast_le (α := ℝ).2
      (wordOccurrences_mul_le_countSetPair (n := fun _ : Fin d ↦ n) hinj L)
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ w.length), Nat.cast_one, heq] at h1
    have h1' : (3 : ℝ) ^ ((d : ℤ) - 1) * (n : ℝ) ^ d ≤
        (countSetPair L (oddIdxPred w) (evenIdxPred w) : ℝ) := by
      have hrne : ((w.length : ℝ) - 1) ≠ 0 := by
        have : (4 : ℝ) ≤ w.length := by exact_mod_cast hw4
        linarith
      calc (3 : ℝ) ^ ((d : ℤ) - 1) * (n : ℝ) ^ d
          = ((w.length : ℝ) - 1) *
              ((3 : ℝ) ^ ((d : ℤ) - 1) / ((w.length : ℝ) - 1) * (n : ℝ) ^ d) := by
            field_simp [hrne]
        _ ≤ (countSetPair L (oddIdxPred w) (evenIdxPred w) : ℝ) := h1
    have h2 := countSetPair_disjoint_le (n := fun _ : Fin d ↦ n) L hdisj
    have h3 : (∏ _i : Fin d, (n : ℝ)) = (n : ℝ) ^ d := by simp
    rw [h3] at h2 ⊢
    exact le_antisymm h2 h1'
  have hpair_nat : (w.length - 1) * countWord w L =
      countSetPair L (oddIdxPred w) (evenIdxPred w) := by
    have hreal : (((w.length - 1) * countWord w L : ℕ) : ℝ) =
        (countSetPair L (oddIdxPred w) (evenIdxPred w) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ w.length), Nat.cast_one, heq, hpair_eq]
      have hrne : ((w.length : ℝ) - 1) ≠ 0 := by
        have : (4 : ℝ) ≤ w.length := by exact_mod_cast hw4
        linarith
      simp only [Finset.prod_const, Finset.card_fin]
      field_simp [hrne]
    exact_mod_cast hreal
  obtain ⟨r, ε, hr_even, hO, hE⟩ := (countSetPair_disjoint_eq_iff L hdisj).1 hpair_eq
  let U := (Finset.univ : Finset (Fin d → ZMod n)) ×ˢ stepVectors d
  let S_OE := U.filter fun p ↦
    oddIdxPred w (L p.1) ∧ evenIdxPred w (L (p.1 + castStep (fun _ ↦ n) p.2))
  have hsurj_set : ((wordOccurrences w L) ×ˢ (Finset.univ : Finset (Fin (w.length - 1)))).image
      (fun q ↦ edgeOfWordOcc w q.1.1 q.1.2 q.2) = S_OE := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro q hq
      rcases Finset.mem_image.1 hq with ⟨⟨⟨x, y⟩, k⟩, hmem, rfl⟩
      simp only [Finset.mem_product, mem_wordOccurrences, Finset.mem_univ, and_true] at hmem
      have hm := edgeOfWordOcc_mem w L hmem k
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, hm.1⟩, hm.2⟩
    · rw [Finset.card_image_of_injOn (fun p hp q hq heq ↦
          edgeOfWordOcc_injOn w L hinj (by simpa using hp) (by simpa using hq) heq),
        Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← countWord_def]
      have hcard : S_OE.card = countSetPair L (oddIdxPred w) (evenIdxPred w) := by
        rw [countSetPair_def]
      rw [hcard, hpair_nat]
  have hsurj : ∀ p v, v ∈ stepVectors d → oddIdxPred w (L p) →
      evenIdxPred w (L (p + castStep (fun _ ↦ n) v)) →
      ∃ x' y' k, IsWordAt w L x' y' ∧ edgeOfWordOcc w x' y' k = (p, v) := by
    intro p v hv hpO hpE
    have hmem : (p, v) ∈ S_OE := Finset.mem_filter.2
      ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, hv⟩, hpO, hpE⟩
    rw [← hsurj_set, Finset.mem_image] at hmem
    rcases hmem with ⟨⟨⟨x', y'⟩, k⟩, hocc, heq_pv⟩
    simp only [Finset.mem_product, mem_wordOccurrences, Finset.mem_univ, and_true] at hocc
    exact ⟨x', y', k, hocc, heq_pv⟩
  have hflip : ∀ p v, v ∈ stepVectors d → v r ≠ 0 →
      (oddIdxPred w (L p) → evenIdxPred w (L (p + castStep (fun _ ↦ n) v))) ∧
      (evenIdxPred w (L p) → oddIdxPred w (L (p + castStep (fun _ ↦ n) v))) := by
    intro p v hv hvr
    have hvr1 : v r = -1 ∨ v r = 1 := by
      rcases (mem_stepVectors.1 hv).1 r with h | h | h <;>
        [exact Or.inl h; exact absurd h hvr; exact Or.inr h]
    have hne : ((p + castStep (fun _ ↦ n) v) r).val % 2 ≠ (p r).val % 2 := by
      simpa [castStep_apply] using zmod_add_pm1_mod2_ne hr_even (p r) hvr1
    constructor
    · intro hpO
      apply hE
      rw [hO] at hpO
      omega
    · intro hpE
      rw [hO]
      have hp_ne : (p r).val % 2 ≠ ε.val := fun h ↦ hdisj (L p) ⟨(hO p).2 h, hpE⟩
      have hp2 : (p r).val % 2 < 2 := Nat.mod_lt _ (by decide)
      have hq2 : ((p + castStep (fun _ ↦ n) v) r).val % 2 < 2 := Nat.mod_lt _ (by decide)
      have hε : ε.val < 2 := ZMod.val_lt ε
      omega
  have hprop0 : ∀ p v, v ∈ stepVectors d → v r ≠ 0 → L p = w[0]'(by omega) →
      IsWordAt w L p v := by
    intro p v hv hvr hp0
    have hpO : oddIdxPred w (L p) := ⟨⟨0, by omega⟩, ⟨0, rfl⟩, hp0.symm⟩
    have hqE := (hflip p v hv hvr).1 hpO
    obtain ⟨x', y', k, hx'y', heq_pv⟩ := hsurj p v hv hpO hqE
    have hpair := edgeOfWordOcc_pair w L hx'y' k
    rw [heq_pv] at hpair
    have hke : Even k.1 := by
      by_contra hodd
      have hfst : w[k.1 + 1]'(by omega) = w[0]'(by omega) := by
        simpa [oePair_def, hodd, hp0] using (congrArg Prod.fst hpair).symm
      have := hwnodup.getElem_inj_iff.1 hfst
      omega
    have hk0 : k.1 = 0 := by
      have hfst : w[k.1]'(by omega) = w[0]'(by omega) := by
        simpa [oePair_def, hke, hp0] using (congrArg Prod.fst hpair).symm
      exact hwnodup.getElem_inj_iff.1 hfst
    have heq' : (x' + (0 : ℤ) • castStep (fun _ ↦ n) y', y') = (p, v) := by
      simpa [edgeOfWordOcc, hke, hk0] using heq_pv
    simp only [zero_smul, add_zero] at heq'
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 heq'
    exact hx'y'
  have hprop_last : ∀ q v, v ∈ stepVectors d → v r ≠ 0 → L q = w[w.length - 1]'(by omega) →
      ∃ x', IsWordAt w L x' (-v) ∧
        q = x' + ((w.length - 1 : ℕ) : ℤ) • castStep (fun _ ↦ n) (-v) := by
    intro q v hv hvr hqlast
    by_cases hpar : Even (w.length - 1)
    · have hqO : oddIdxPred w (L q) := ⟨⟨w.length - 1, by omega⟩, hpar, hqlast.symm⟩
      have hqvE := (hflip q v hv hvr).1 hqO
      obtain ⟨x', y', k, hx'y', heq_qv⟩ := hsurj q v hv hqO hqvE
      have hpair := edgeOfWordOcc_pair w L hx'y' k
      rw [heq_qv] at hpair
      have hkodd : ¬ Even k.1 := by
        intro hke
        have hfst : w[k.1]'(by omega) = w[w.length - 1]'(by omega) := by
          simpa [oePair_def, hke, hqlast] using (congrArg Prod.fst hpair).symm
        have := hwnodup.getElem_inj_iff.1 hfst
        omega
      have hk_last : k.1 + 1 = w.length - 1 := by
        have hfst : w[k.1 + 1]'(by omega) = w[w.length - 1]'(by omega) := by
          simpa [oePair_def, hkodd, hqlast] using (congrArg Prod.fst hpair).symm
        exact hwnodup.getElem_inj_iff.1 hfst
      have heq' : (x' + ((w.length - 1 : ℕ) : ℤ) • castStep (fun _ ↦ n) y', -y') = (q, v) := by
        simpa [edgeOfWordOcc, hkodd, hk_last] using heq_qv
      have hq_eq : x' + ((w.length - 1 : ℕ) : ℤ) • castStep (fun _ ↦ n) y' = q :=
        congrArg Prod.fst heq'
      have hy' : y' = -v := neg_eq_iff_eq_neg.1 (congrArg Prod.snd heq')
      subst hy'
      exact ⟨x', hx'y', hq_eq.symm⟩
    · have hqE : evenIdxPred w (L q) :=
        ⟨⟨w.length - 1, by omega⟩, Nat.not_even_iff_odd.1 hpar, hqlast.symm⟩
      have hqvO := (hflip q v hv hvr).2 hqE
      have hneg_v : -v ∈ stepVectors d := neg_mem_stepVectors.2 hv
      have hback_E :
          evenIdxPred w (L (q + castStep (fun _ ↦ n) v + castStep (fun _ ↦ n) (-v))) := by
        simpa [castStep_neg, add_assoc] using hqE
      obtain ⟨x', y', k, hx'y', heq_qv⟩ :=
        hsurj (q + castStep (fun _ ↦ n) v) (-v) hneg_v hqvO hback_E
      have hpair := edgeOfWordOcc_pair w L hx'y' k
      rw [heq_qv] at hpair
      have hke : Even k.1 := by
        by_contra hkodd
        have hsnd : w[k.1]'(by omega) = w[w.length - 1]'(by omega) := by
          simpa [oePair_def, hkodd, hqlast, castStep_neg] using (congrArg Prod.snd hpair).symm
        have := hwnodup.getElem_inj_iff.1 hsnd
        omega
      have hk_last : k.1 + 1 = w.length - 1 := by
        have hsnd : w[k.1 + 1]'(by omega) = w[w.length - 1]'(by omega) := by
          simpa [oePair_def, hke, hqlast, castStep_neg] using (congrArg Prod.snd hpair).symm
        exact hwnodup.getElem_inj_iff.1 hsnd
      have heq' : (x' + (k.1 : ℤ) • castStep (fun _ ↦ n) y', y') =
          (q + castStep (fun _ ↦ n) v, -v) := by
        simpa [edgeOfWordOcc, hke] using heq_qv
      have hq_eq : x' + (k.1 : ℤ) • castStep (fun _ ↦ n) y' = q + castStep (fun _ ↦ n) v :=
        congrArg Prod.fst heq'
      have hv_eq : y' = -v := congrArg Prod.snd heq'
      subst hv_eq
      refine ⟨x', hx'y', ?_⟩
      have hq_sub : q = x' + (k.1 : ℤ) • castStep (fun _ ↦ n) (-v) - castStep (fun _ ↦ n) v :=
        eq_sub_iff_add_eq.2 hq_eq.symm
      rw [hq_sub, show ((w.length - 1 : ℕ) : ℤ) = (k.1 : ℤ) + 1 by omega, add_smul, one_smul,
        castStep_neg]
      abel
  let e : Fin d → Fin d → ℤ := fun i k ↦ if k = i then 1 else 0
  have he_step : ∀ j ≠ r, ∀ p, L p = w[0]'(by omega) →
      L (p + castStep (fun _ ↦ n) (e j)) = w[0]'(by omega) := by
    intro j hj p hp0
    let q := p + castStep (fun _ ↦ n) (e j)
    let v₁ := e r - e j
    have hv₁_mem : v₁ ∈ stepVectors d := stepVec_sub_basis_mem hj
    have hv₁_r : v₁ r ≠ 0 := by simp [v₁, e, hj.symm]
    have her_mem : e r ∈ stepVectors d := stepVec_basis_mem r
    have her_r : e r r ≠ 0 := by simp [e]
    have hword_p := (isWordAt_def w L p (e r)).1 (hprop0 p (e r) her_mem her_r hp0)
    have hp1 : L (p + castStep (fun _ ↦ n) (e r)) = w[1]'(by omega) := by
      simpa using hword_p.2 ⟨1, by omega⟩
    have hp3 : L (p + (3 : ℤ) • castStep (fun _ ↦ n) (e r)) = w[3]'(by omega) := by
      simpa using hword_p.2 ⟨3, by omega⟩
    have hq_step : q + castStep (fun _ ↦ n) v₁ = p + castStep (fun _ ↦ n) (e r) := by
      ext i
      simp only [q, v₁, Pi.add_apply, Pi.sub_apply, castStep_apply, e]
      push_cast
      ring
    have hqr : (q r).val % 2 = ε.val := by
      have hpO : oddIdxPred w (L p) := ⟨⟨0, by omega⟩, ⟨0, rfl⟩, hp0.symm⟩
      rw [hO] at hpO
      simpa [q, castStep_apply, e, hj.symm] using hpO
    have hqO : oddIdxPred w (L q) := (hO q).2 hqr
    have hqE := (hflip q v₁ hv₁_mem hv₁_r).1 hqO
    obtain ⟨x', y', k, hx'y', heq_qv⟩ := hsurj q v₁ hv₁_mem hqO hqE
    have hpair := edgeOfWordOcc_pair w L hx'y' k
    rw [heq_qv, hq_step, hp1] at hpair
    by_cases hke : Even k.1
    · have hk1 : k.1 + 1 = 1 := by
        have hsnd : w[k.1 + 1]'(by omega) = w[1]'(by omega) := by
          simpa [oePair_def, hke] using (congrArg Prod.snd hpair).symm
        exact hwnodup.getElem_inj_iff.1 hsnd
      have hk0 : k.1 = 0 := by omega
      simpa [oePair_def, hke, hk0] using congrArg Prod.fst hpair
    · exfalso
      have hk1 : k.1 = 1 := by
        have hsnd : w[k.1]'(by omega) = w[1]'(by omega) := by
          simpa [oePair_def, hke] using (congrArg Prod.snd hpair).symm
        exact hwnodup.getElem_inj_iff.1 hsnd
      have heq' : (x' + (2 : ℤ) • castStep (fun _ ↦ n) y', -y') = (q, v₁) := by
        simpa [edgeOfWordOcc, hke, hk1] using heq_qv
      have hx'_eq : x' + (2 : ℤ) • castStep (fun _ ↦ n) y' = q := congrArg Prod.fst heq'
      have hv₁_eq : -y' = v₁ := congrArg Prod.snd heq'
      have hy' : y' = -v₁ := neg_eq_iff_eq_neg.1 hv₁_eq
      have hx'0 : L x' = w[0]'(by omega) := by
        simpa using ((isWordAt_def w L x' y').1 hx'y').2 ⟨0, by omega⟩
      have hx'2_step : x' + castStep (fun _ ↦ n) (e r + e j) =
          p + (3 : ℤ) • castStep (fun _ ↦ n) (e r) := by
        have hx'val : x' = q - (2 : ℤ) • castStep (fun _ ↦ n) (-v₁) := by
          rw [← hx'_eq, hy']; abel
        rw [hx'val]
        dsimp only [q, v₁]
        simp_rw [sub_eq_add_neg, castStep_neg, castStep_add, castStep_neg]
        abel
      have hbad := ((isWordAt_def w L x' (e r + e j)).1
        (hprop0 x' (e r + e j) (stepVec_add_basis_mem hj) (by simp [e, hj.symm]) hx'0)).2
        ⟨1, by omega⟩
      simp only [Fin.getElem_fin, Nat.cast_one, one_smul] at hbad
      rw [hx'2_step, hp3] at hbad
      have := hwnodup.getElem_inj_iff.1 hbad
      omega
  have he_step_nat : ∀ j ≠ r, ∀ (m : ℕ) (p : Fin d → ZMod n), L p = w[0]'(by omega) →
      L (p + (m : ℤ) • castStep (fun _ ↦ n) (e j)) = w[0]'(by omega) := by
    intro j hj m
    induction m with
    | zero => intro p hp; simpa using hp
    | succ m ih =>
      intro p hp
      rw [show p + ((m + 1 : ℕ) : ℤ) • castStep (fun _ ↦ n) (e j) =
          (p + (m : ℤ) • castStep (fun _ ↦ n) (e j)) + castStep (fun _ ↦ n) (e j) by
        push_cast; rw [add_smul, one_smul, add_assoc]]
      exact he_step j hj _ (ih p hp)
  rw [countWord_def] at hword_pos
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.1 hword_pos
  rw [mem_wordOccurrences, isWordAt_def] at hp₀
  let x₀ := p₀.1
  have hx₀ : L x₀ = w[0]'(by omega) := by
    simpa using hp₀.2 ⟨0, by omega⟩
  have hhyper : ∀ z : Fin d → ZMod n, z r = x₀ r → L z = w[0]'(by omega) := by
    intro z hz
    have hpref : ∀ k : ℕ, k ≤ d →
        L (fun i : Fin d ↦ if i.1 < k then z i else x₀ i) = w[0]'(by omega) := by
      intro k hk
      induction k with
      | zero => simpa using hx₀
      | succ k ih =>
        let i₀ : Fin d := ⟨k, hk⟩
        let u : Fin d → ZMod n := fun i ↦ if i.1 < k then z i else x₀ i
        by_cases hir : i₀ = r
        · have hu_eq : (fun i : Fin d ↦ if i.1 < k + 1 then z i else x₀ i) = u := by
            ext i
            by_cases hi : i = i₀
            · subst hi; simp [u, i₀, hir, hz]
            · have hne : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
              simp [u, show i.1 < k + 1 ↔ i.1 < k by omega]
          rw [hu_eq]
          exact ih (by omega)
        · have hu_eq : (fun i : Fin d ↦ if i.1 < k + 1 then z i else x₀ i) =
              u + ((z i₀ - x₀ i₀).val : ℤ) • castStep (fun _ ↦ n) (e i₀) := by
            ext i
            by_cases hi : i = i₀
            · subst hi
              rw [Pi.add_apply, Pi.smul_apply, castStep_apply, zsmul_eq_mul]
              dsimp only [u, i₀, e]
              rw [ite_eq_left_iff.2 (fun h ↦ absurd (Nat.lt_succ_self k) h),
                ite_eq_right_iff.2 (fun h ↦ absurd h (Nat.lt_irrefl k)),
                ite_eq_left_iff.2 (fun h ↦ absurd rfl h),
                Int.cast_one, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel]
            · have hne : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
              simp [u, castStep_apply, e, hi, show i.1 < k + 1 ↔ i.1 < k by omega]
          rw [hu_eq]
          exact he_step_nat i₀ hir (z i₀ - x₀ i₀).val u (ih (by omega))
    simpa [Fin.isLt] using hpref d le_rfl
  let M := 2 * w.length - 2
  have hperiod : ∀ z : Fin d → ZMod n, L z = w[0]'(by omega) →
      (∀ t : ℕ, t < M →
        L (z + (t : ℤ) • castStep (fun _ ↦ n) (e r)) =
          w[foldIndex w.length t]'(foldIndex_lt (by omega))) ∧
      L (z + (M : ℤ) • castStep (fun _ ↦ n) (e r)) = w[0]'(by omega) := by
    intro z hz0
    have hword_z := (isWordAt_def w L z (e r)).1
      (hprop0 z (e r) (stepVec_basis_mem r) (by simp [e]) hz0)
    let q := z + ((w.length - 1 : ℕ) : ℤ) • castStep (fun _ ↦ n) (e r)
    have hqlast : L q = w[w.length - 1]'(by omega) := by
      simpa [q] using hword_z.2 ⟨w.length - 1, by omega⟩
    obtain ⟨x', hx', hq_eq⟩ := hprop_last q (e r) (stepVec_basis_mem r) (by simp [e]) hqlast
    have hback (t : ℕ) (ht1 : w.length - 1 ≤ t) (ht2 : t ≤ M) :
        L (z + (t : ℤ) • castStep (fun _ ↦ n) (e r)) = w[M - t]'(by omega) := by
      have hstep : z + (t : ℤ) • castStep (fun _ ↦ n) (e r) =
          x' + ((M - t : ℕ) : ℤ) • castStep (fun _ ↦ n) (-e r) := by
        have h1 : z + (t : ℤ) • castStep (fun _ ↦ n) (e r) =
            q + ((t - (w.length - 1) : ℕ) : ℤ) • castStep (fun _ ↦ n) (e r) := by
          dsimp only [q]
          rw [add_assoc, ← add_smul, ← Int.natCast_add,
            show w.length - 1 + (t - (w.length - 1)) = t by omega]
        rw [h1, hq_eq, add_assoc, castStep_neg, smul_neg, ← neg_smul, ← add_smul,
          show -((w.length - 1 : ℕ) : ℤ) + ((t - (w.length - 1) : ℕ) : ℤ) =
            -((M - t : ℕ) : ℤ) by omega,
          neg_smul, ← smul_neg]
      rw [hstep]
      simpa using ((isWordAt_def w L x' (-e r)).1 hx').2 ⟨M - t, by omega⟩
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · by_cases hlt : t < w.length
      · simp only [foldIndex_of_lt hlt]
        simpa using hword_z.2 ⟨t, hlt⟩
      · simp only [foldIndex_ge_sub_one (by omega : w.length ≤ t)]
        exact hback t (by omega) (by omega)
    · simpa [M] using hback M (by omega) le_rfl
  have hfold_nat : ∀ z : Fin d → ZMod n, L z = w[0]'(by omega) → ∀ m : ℕ,
      L (z + (m : ℤ) • castStep (fun _ ↦ n) (e r)) =
        w[foldIndex w.length (m % M)]'(foldIndex_lt (by omega)) := by
    intro z hz0 m
    have hmul : ∀ q : ℕ,
        L (z + ((M * q : ℕ) : ℤ) • castStep (fun _ ↦ n) (e r)) = w[0]'(by omega) := by
      intro q
      induction q with
      | zero => simpa using hz0
      | succ q ih =>
        rw [show z + ((M * (q + 1) : ℕ) : ℤ) • castStep (fun _ ↦ n) (e r) =
            (z + ((M * q : ℕ) : ℤ) • castStep (fun _ ↦ n) (e r)) +
              (M : ℤ) • castStep (fun _ ↦ n) (e r) by
          push_cast; rw [mul_add, mul_one, add_smul, add_assoc]]
        exact (hperiod _ ih).2
    have hsplit : z + (m : ℤ) • castStep (fun _ ↦ n) (e r) =
        (z + ((M * (m / M) : ℕ) : ℤ) • castStep (fun _ ↦ n) (e r)) +
          ((m % M : ℕ) : ℤ) • castStep (fun _ ↦ n) (e r) := by
      rw [add_assoc, ← add_smul, ← Int.natCast_add, Nat.div_add_mod]
    rw [hsplit]
    exact (hperiod _ (hmul (m / M))).1 (m % M) (Nat.mod_lt m (by omega))
  have hm_dvd : M ∣ n := by
    have hwrap : x₀ + (n : ℤ) • castStep (fun _ ↦ n) (e r) = x₀ := by
      ext i
      simp [castStep_apply, e]
    have hn_eq : w[0]'(by omega) =
        w[foldIndex w.length (n % M)]'(foldIndex_lt (by omega)) := by
      have h := hfold_nat x₀ hx₀ n
      rwa [hwrap, hx₀] at h
    have hidx : foldIndex w.length (n % M) = 0 := (hwnodup.getElem_inj_iff.1 hn_eq).symm
    have hmod0 : n % M = 0 :=
      (foldIndex_eq_zero_iff (by omega : 2 ≤ w.length) (Nat.mod_lt n (by omega))).1 hidx
    exact Nat.dvd_of_mod_eq_zero hmod0
  have : NeZero M := ⟨by omega⟩
  rw [isGenPatchellSpiroWord_iff]
  refine ⟨hm_dvd, ?_⟩
  rw [dite_eq_right_iff.2 (fun h ↦ absurd h (by omega))]
  refine ⟨by omega, r, x₀ r, fun x ↦ ?_⟩
  let z₀ := Function.update x r (x₀ r)
  have hz₀ : L z₀ = w[0]'(by omega) := hhyper z₀ (by simp [z₀])
  have hx_eq : x = z₀ + ((x r - x₀ r).val : ℤ) • castStep (fun _ ↦ n) (e r) := by
    ext i
    by_cases hi : i = r
    · subst hi
      rw [Pi.add_apply, Pi.smul_apply, castStep_apply, zsmul_eq_mul]
      dsimp only [z₀, e]
      rw [Function.update_self, ite_eq_left_iff.2 (fun h ↦ absurd rfl h),
        Int.cast_one, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel]
    · simp [z₀, hi, castStep_apply, e]
  conv_lhs => rw [hx_eq]
  rw [hfold_nat z₀ hz₀ (x r - x₀ r).val, val_castHom_of_dvd hm_dvd]

/-- Equality characterization in Theorem 2 (`main.tex:206-208`) for distinct-letter words `w`. -/
theorem thm_word_eq_iff {d n : ℕ} {α : Type*} [DecidableEq α] [NeZero n] {w : List α}
    (hw2 : 2 ≤ w.length) (hwnodup : w.Nodup) (L : (Fin d → ZMod n) → α) :
    (countWord w L : ℝ) = (3 : ℝ) ^ ((d : ℤ) - 1) / ((w.length : ℝ) - 1) * (n : ℝ) ^ d ↔
      IsGenPatchellSpiroWord w L := by
  constructor
  · intro heq
    have hd : 1 ≤ d := by
      by_contra hd0
      have h0 := countWord_dim_zero w L (by omega)
      have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
      have hrpos : (0 : ℝ) < (w.length : ℝ) - 1 := by
        have : (2 : ℝ) ≤ w.length := by exact_mod_cast hw2
        linarith
      have hpos : (0 : ℝ) < (3 : ℝ) ^ ((d : ℤ) - 1) / ((w.length : ℝ) - 1) * (n : ℝ) ^ d := by
        positivity
      rw [h0, Nat.cast_zero] at heq
      linarith
    rcases lt_trichotomy w.length 3 with hlt | heq3 | hgt
    · exact thm_word_eq_len2 (by omega) hwnodup heq
    · exact thm_word_eq_len3 heq3 hwnodup heq
    · exact thm_word_eq_ge4 hgt hwnodup heq
  · exact genPatchellSpiroWord_countWord hw2 hwnodup

/-- Equality between `countWord` and the `zmodStepVectors` count when every side length is
at least `3`. -/
theorem countWord_eq_zmod {d : ℕ} {n : Fin d → ℕ} {α : Type*} [DecidableEq α] [∀ i, NeZero (n i)]
    (hn : ∀ i, 3 ≤ n i) (w : List α) (L : ((i : Fin d) → ZMod (n i)) → α) :
    countWord w L =
      (((Finset.univ : Finset ((i : Fin d) → ZMod (n i))) ×ˢ zmodStepVectors n).filter
        fun p ↦ ∀ k : Fin w.length, L (p.1 + (k : ℤ) • p.2) = w[k]).card := by
  rw [countWord_def]
  refine Finset.card_bij (fun p _ ↦ (p.1, castStep n p.2)) ?_ ?_ ?_
  · intro p hp
    rw [mem_wordOccurrences, isWordAt_def] at hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    refine ⟨?_, hp.2⟩
    rw [← image_castStep_stepVectors hn]
    exact Finset.mem_image_of_mem _ hp.1
  · intro p₁ hp₁ p₂ hp₂ h
    rw [mem_wordOccurrences, isWordAt_def] at hp₁ hp₂
    have h' := Prod.ext_iff.1 h
    exact Prod.ext h'.1 (castStep_injOn_stepVectors hn hp₁.1 hp₂.1 h'.2)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq
    have hmem : q.2 ∈ (stepVectors d).image (castStep n) := by
      rw [image_castStep_stepVectors hn]
      exact hq.1
    rcases Finset.mem_image.1 hmem with ⟨y, hy, hyq⟩
    refine ⟨(q.1, y), ?_, Prod.ext rfl hyq⟩
    rw [mem_wordOccurrences, isWordAt_def, hyq]
    exact ⟨hy, hq.2⟩

/-- Literal `zmodStepVectors` form of Theorem 2 (`main.tex:206-208`) for distinct-letter words of
length `r ≥ 3` and `n ≥ r`. -/
theorem thm_word_zmod {d n : ℕ} {α : Type*} [DecidableEq α] [NeZero n] {w : List α}
    (hw3 : 3 ≤ w.length) (hwnodup : w.Nodup) (hn : w.length ≤ n)
    (L : (Fin d → ZMod n) → α) :
    let occs : ℕ :=
      (((Finset.univ : Finset (Fin d → ZMod n)) ×ˢ zmodStepVectors (fun _ ↦ n)).filter
        fun p ↦ ∀ k : Fin w.length, L (p.1 + (k : ℤ) • p.2) = w[k]).card
    (occs : ℝ) ≤ (3 : ℝ) ^ ((d : ℤ) - 1) / ((w.length : ℝ) - 1) * (n : ℝ) ^ d ∧
      ((occs : ℝ) = (3 : ℝ) ^ ((d : ℤ) - 1) / ((w.length : ℝ) - 1) * (n : ℝ) ^ d ↔
        IsGenPatchellSpiroWord w L) := by
  dsimp only
  rw [← countWord_eq_zmod (fun _ ↦ le_trans hw3 hn) w L]
  exact ⟨thm_word_le (by omega) hwnodup L, thm_word_eq_iff (by omega) hwnodup L⟩

/-! ### Concrete words: `LION`, `TIGER`, `FELINE`, `ELEPHANT` (`main.tex:204, 215`) -/

/-- The word `LION` as a `List Char`. -/
def lionWord : List Char := ['L', 'I', 'O', 'N']

theorem lionWord_def : lionWord = ['L', 'I', 'O', 'N'] := by
  rw [lionWord]

/-- Upper bound for `LION` (`main.tex:204`): at most `(3^(d - 1) / 3) n^d`. -/
theorem lion_le {d n : ℕ} [NeZero n] (L : (Fin d → ZMod n) → Char) :
    (countWord lionWord L : ℝ) ≤ (3 : ℝ) ^ ((d : ℤ) - 1) / 3 * (n : ℝ) ^ d := by
  have hlen : 2 ≤ lionWord.length := by rw [lionWord_def]; decide
  have hnd : lionWord.Nodup := by rw [lionWord_def]; decide
  have h := thm_word_le hlen hnd L
  rwa [show (lionWord.length : ℝ) - 1 = 3 by rw [lionWord_def]; norm_num] at h

/-- Equality characterization for `LION` (`main.tex:204`). -/
theorem lion_eq_iff {d n : ℕ} [NeZero n] (L : (Fin d → ZMod n) → Char) :
    (countWord lionWord L : ℝ) = (3 : ℝ) ^ ((d : ℤ) - 1) / 3 * (n : ℝ) ^ d ↔
      IsGenPatchellSpiroWord lionWord L := by
  have hlen : 2 ≤ lionWord.length := by rw [lionWord_def]; decide
  have hnd : lionWord.Nodup := by rw [lionWord_def]; decide
  have h := thm_word_eq_iff hlen hnd L
  rwa [show (lionWord.length : ℝ) - 1 = 3 by rw [lionWord_def]; norm_num] at h

/-- The word `TIGER` as a `List Char`. -/
def tigerWord : List Char := ['T', 'I', 'G', 'E', 'R']

theorem tigerWord_def : tigerWord = ['T', 'I', 'G', 'E', 'R'] := by
  rw [tigerWord]

/-- Upper bound for `TIGER` (`main.tex:204`): at most `(3^(d - 1) / 4) n^d`. -/
theorem tiger_le {d n : ℕ} [NeZero n] (L : (Fin d → ZMod n) → Char) :
    (countWord tigerWord L : ℝ) ≤ (3 : ℝ) ^ ((d : ℤ) - 1) / 4 * (n : ℝ) ^ d := by
  have hlen : 2 ≤ tigerWord.length := by rw [tigerWord_def]; decide
  have hnd : tigerWord.Nodup := by rw [tigerWord_def]; decide
  have h := thm_word_le hlen hnd L
  rwa [show (tigerWord.length : ℝ) - 1 = 4 by rw [tigerWord_def]; norm_num] at h

/-- Equality characterization for `TIGER` (`main.tex:204`). -/
theorem tiger_eq_iff {d n : ℕ} [NeZero n] (L : (Fin d → ZMod n) → Char) :
    (countWord tigerWord L : ℝ) = (3 : ℝ) ^ ((d : ℤ) - 1) / 4 * (n : ℝ) ^ d ↔
      IsGenPatchellSpiroWord tigerWord L := by
  have hlen : 2 ≤ tigerWord.length := by rw [tigerWord_def]; decide
  have hnd : tigerWord.Nodup := by rw [tigerWord_def]; decide
  have h := thm_word_eq_iff hlen hnd L
  rwa [show (tigerWord.length : ℝ) - 1 = 4 by rw [tigerWord_def]; norm_num] at h

/-- The word `FELINE` as a `List Char` (repeated letter `E`, satisfies conditions (1) and (2)). -/
def felineWord : List Char := ['F', 'E', 'L', 'I', 'N', 'E']

theorem felineWord_def : felineWord = ['F', 'E', 'L', 'I', 'N', 'E'] := by
  rw [felineWord]

/-- `FELINE` has disjoint even-index and odd-index letter sets. -/
theorem feline_disjointParityIndices : DisjointParityIndices felineWord := by
  rintro a ⟨⟨⟨i, hi_lt⟩, hi, rfl⟩, ⟨⟨j, hj_lt⟩, hj, hja⟩⟩
  simp only [felineWord_def, List.length_cons, List.length_nil] at hi_lt hj_lt
  simp only [felineWord_def, Fin.getElem_fin, Nat.even_iff, Nat.odd_iff] at hi hj hja
  interval_cases i <;> first | (exfalso; omega) |
    (interval_cases j <;> first | (exfalso; omega) | simp at hja)

/-- `FELINE` has no repeated consecutive odd--even letter pair. -/
theorem feline_oePair_injective : Function.Injective (oePair felineWord) := by
  rintro ⟨k₁, h1⟩ ⟨k₂, h2⟩ h
  simp only [felineWord_def, List.length_cons, List.length_nil] at h1 h2
  interval_cases k₁ <;> interval_cases k₂ <;>
    first | rfl | exact absurd h (by simp [oePair_def, felineWord_def, Nat.even_iff])

/-- Upper bound for `FELINE` (`main.tex:215`): at most `(3^(d - 1) / 5) n^d`. -/
theorem feline_le {d n : ℕ} [NeZero n] (L : (Fin d → ZMod n) → Char) :
    (countWord felineWord L : ℝ) ≤ (3 : ℝ) ^ ((d : ℤ) - 1) / 5 * (n : ℝ) ^ d := by
  have hlen : 2 ≤ felineWord.length := by rw [felineWord_def]; decide
  have h := countWord_le_symm hlen feline_disjointParityIndices feline_oePair_injective L
  rwa [show (felineWord.length : ℝ) - 1 = 5 by rw [felineWord_def]; norm_num] at h

private lemma card_stepVectors_coord_ne_zero (d : ℕ) (r : Fin d) :
    ((stepVectors d).filter fun y ↦ y r ≠ 0).card = 2 * 3 ^ (d - 1) := by
  let S' : Finset ({j : Fin d // j ≠ r} → ℤ) := Fintype.piFinset fun _ ↦ ({-1, 0, 1} : Finset ℤ)
  have hne_card : Fintype.card {j : Fin d // j ≠ r} = d - 1 := by
    have : Unique {j : Fin d // j = r} := ⟨⟨r, rfl⟩, fun ⟨_, hj⟩ ↦ Subtype.ext hj⟩
    rw [Fintype.card_subtype_compl (p := fun j : Fin d ↦ j = r), Fintype.card_fin,
      Fintype.card_unique]
  have hprod : (({-1, 1} : Finset ℤ) ×ˢ S').card = 2 * 3 ^ (d - 1) := by
    rw [Finset.card_product]
    simp [S', Fintype.card_piFinset, hne_card]
  rw [← hprod]
  refine Finset.card_bij (fun (y : Fin d → ℤ) _ ↦ (y r, fun j ↦ y j.1)) ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_filter, mem_stepVectors] at hy
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Fintype.mem_piFinset,
      S']
    refine ⟨?_, fun j ↦ hy.1.1 j.1⟩
    rcases hy.1.1 r with h | h | h <;> [exact Or.inl h; exact absurd h hy.2; exact Or.inr h]
  · intro y₁ _ y₂ _ h
    ext i
    by_cases hi : i = r
    · exact hi ▸ congrArg Prod.fst h
    · exact congrFun (congrArg Prod.snd h) ⟨i, hi⟩
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Fintype.mem_piFinset,
      S'] at hp
    refine ⟨fun i ↦ if h : i = r then p.1 else p.2 ⟨i, h⟩, ?_,
      Prod.ext (by simp) (funext fun j ↦ by simp [j.2])⟩
    rw [Finset.mem_filter, mem_stepVectors]
    have hpr : p.1 ≠ 0 := by rcases hp.1 with h | h <;> omega
    refine ⟨⟨fun i ↦ ?_, fun h0 ↦ hpr (by simpa using congrFun h0 r)⟩, by simpa⟩
    by_cases hi : i = r
    · subst hi
      simp only [↓reduceDIte]
      rcases hp.1 with h | h <;> simp [h]
    · simp only [hi, ↓reduceDIte]
      exact hp.2 ⟨i, hi⟩

private lemma card_filter_castHom10_eq_zero {d n : ℕ} [NeZero n] (hn : 10 ∣ n)
    (r : Fin d) (c : ZMod n) :
    10 * ((Finset.univ : Finset (Fin d → ZMod n)).filter
      fun x ↦ ZMod.castHom hn (ZMod 10) (x r - c) = 0).card = n ^ d := by
  let mod10 := ZMod.castHom hn (ZMod 10)
  let S (m : ZMod 10) : Finset (Fin d → ZMod n) := Finset.univ.filter fun x ↦ mod10 (x r - c) = m
  have hsum : (∑ m : ZMod 10, (S m).card) = Fintype.card (Fin d → ZMod n) := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp [S]
    · intro a _ b _ hab
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hxa hxb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hxa hxb
      exact hab (hxa.symm.trans hxb)
  have hconst (m : ZMod 10) : (S m).card = (S 0).card := by
    obtain ⟨t, ht⟩ := ZMod.castHom_surjective hn m
    refine Finset.card_bij (fun x _ ↦ Function.update x r (x r - t)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hx ⊢
      rw [Function.update_self, show x r - t - c = (x r - c) - t by ring,
        map_sub, hx, ht, sub_self]
    · intro x₁ _ x₂ _ h
      ext i
      by_cases hi : i = r
      · subst hi
        have := congrFun h i
        simp only [Function.update_self] at this
        exact sub_left_inj.1 this
      · simpa [Function.update_of_ne hi] using congrFun h i
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hy
      refine ⟨Function.update y r (y r + t), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
        rw [Function.update_self, show y r + t - c = (y r - c) + t by ring,
          map_add, hy, ht, zero_add]
      · ext i
        by_cases hi : i = r <;> simp [hi]
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_fin, ZMod.card] at hsum
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hsum
  exact hsum

/-- When `10 ∣ n` and `1 ≤ d` (witnessed by `r : Fin d`), the `foldIndex 6` labeling attains the
sharp bound `(3^(d - 1) / 5) n^d` for `FELINE`. -/
theorem feline_fold_countWord {d n : ℕ} [NeZero n] (hn : 10 ∣ n) (r : Fin d) (c : ZMod n) :
    let L : (Fin d → ZMod n) → Char := fun x ↦
      felineWord[foldIndex 6 (ZMod.castHom hn (ZMod 10) (x r - c)).val]'(by
        rw [felineWord_def]; exact foldIndex_lt (by decide))
    (countWord felineWord L : ℝ) = (3 : ℝ) ^ ((d : ℤ) - 1) / 5 * (n : ℝ) ^ d := by
  intro L
  have hL_0 : ∀ x, L x = 'F' ↔ ZMod.castHom hn (ZMod 10) (x r - c) = 0 := by
    intro x
    dsimp only [L]
    have hlt : foldIndex 6 (ZMod.castHom hn (ZMod 10) (x r - c)).val < 6 :=
      foldIndex_lt (by decide)
    have h0 : foldIndex 6 (ZMod.castHom hn (ZMod 10) (x r - c)).val = 0 ↔
        ZMod.castHom hn (ZMod 10) (x r - c) = 0 := by
      rw [foldIndex_eq_zero_iff (by decide) (ZMod.val_lt _), ZMod.val_eq_zero]
    rw [← h0]
    simp only [felineWord_def]
    have hchar (idx : ℕ) (hidx : idx < 6) :
        ['F', 'E', 'L', 'I', 'N', 'E'][idx] = 'F' ↔ idx = 0 := by
      interval_cases idx <;> simp
    exact hchar _ hlt
  have hstep (x : Fin d → ZMod n) (y : Fin d → ℤ) (k : ℕ) :
      ZMod.castHom hn (ZMod 10) ((x + (k : ℤ) • castStep (fun _ ↦ n) y) r - c) =
        ZMod.castHom hn (ZMod 10) (x r - c) + (k : ZMod 10) * (y r : ZMod 10) := by
    rw [Pi.add_apply, Pi.smul_apply, castStep_apply, zsmul_eq_mul,
      show x r + (k : ℤ) * (y r : ZMod n) - c = (x r - c) + (k : ℤ) * (y r : ZMod n) by ring,
      map_add, map_mul, map_intCast, map_intCast, Int.cast_natCast]
  have hocc_iff (x : Fin d → ZMod n) (y : Fin d → ℤ) :
      IsWordAt felineWord L x y ↔
        ZMod.castHom hn (ZMod 10) (x r - c) = 0 ∧ y ∈ stepVectors d ∧ y r ≠ 0 := by
    rw [isWordAt_def]
    constructor
    · rintro ⟨hy, hk⟩
      have hlen0 : 0 < felineWord.length := by rw [felineWord_def]; decide
      have hlen1 : 1 < felineWord.length := by rw [felineWord_def]; decide
      have hk0 : L x = 'F' := by
        simpa [felineWord_def] using hk ⟨0, hlen0⟩
      have hx0 := (hL_0 x).1 hk0
      have hk1 := hk ⟨1, hlen1⟩
      refine ⟨hx0, hy, fun hyr0 ↦ ?_⟩
      simp only [Fin.getElem_fin, Nat.cast_one, one_smul] at hk1
      have hx1 : L (x + castStep (fun _ ↦ n) y) = 'F' := (hL_0 _).2 (by simp [hx0, hyr0])
      rw [hx1] at hk1
      simp only [felineWord_def, List.getElem_cons_succ, List.getElem_cons_zero] at hk1
      exact absurd hk1 (by decide)
    · rintro ⟨hx0, hy, hyr0⟩
      refine ⟨hy, fun k ↦ ?_⟩
      have hyr1 : y r = -1 ∨ y r = 1 := by
        rcases (mem_stepVectors.1 hy).1 r with h | h | h <;>
          [exact Or.inl h; exact absurd h hyr0; exact Or.inr h]
      dsimp only [L]
      have hcast : ZMod.castHom hn (ZMod 10) ((x + (k : ℤ) • castStep (fun _ ↦ n) y) r - c) =
          ((k.1 : ZMod 10) * (y r : ZMod 10)) := by
        simpa [hx0] using hstep x y k.1
      have hlen : felineWord.length = 6 := by rw [felineWord_def]; rfl
      have hlt6 : k.1 < 6 := hlen ▸ k.isLt
      have hidx : foldIndex 6
          (ZMod.castHom hn (ZMod 10) ((x + (k : ℤ) • castStep (fun _ ↦ n) y) r - c)).val =
          k.1 := by
        rw [hcast]
        rcases hyr1 with hr | hr
        · rw [hr, Int.cast_neg, Int.cast_one, mul_neg_one]
          by_cases hk0 : k.1 = 0
          · simp [hk0]
          · have hsub : -((k.1 : ℕ) : ZMod 10) = ((10 - k.1 : ℕ) : ZMod 10) := by
              rw [Nat.cast_sub (by omega : k.1 ≤ 10), ZMod.natCast_self, zero_sub]
            rw [hsub, ZMod.val_natCast_of_lt (by omega : 10 - k.1 < 10), foldIndex_def]
            split_ifs <;> omega
        · rw [hr, Int.cast_one, mul_one, ZMod.val_natCast_of_lt (by omega : k.1 < 10),
            foldIndex_of_lt hlt6]
      simp only [hidx]; rfl
  have hocc : wordOccurrences felineWord L =
      (Finset.univ.filter fun x ↦ ZMod.castHom hn (ZMod 10) (x r - c) = 0) ×ˢ
        ((stepVectors d).filter fun y ↦ y r ≠ 0) := by
    ext ⟨x, y⟩
    simp only [mem_wordOccurrences, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact hocc_iff x y
  have hnat : 5 * countWord felineWord L = 3 ^ (d - 1) * n ^ d := by
    rw [countWord_def, hocc, Finset.card_product, card_stepVectors_coord_ne_zero]
    calc 5 * ((Finset.univ.filter fun x : Fin d → ZMod n ↦
            ZMod.castHom hn (ZMod 10) (x r - c) = 0).card * (2 * 3 ^ (d - 1)))
        = (10 * (Finset.univ.filter fun x : Fin d → ZMod n ↦
            ZMod.castHom hn (ZMod 10) (x r - c) = 0).card) * 3 ^ (d - 1) := by ring
      _ = 3 ^ (d - 1) * n ^ d := by rw [card_filter_castHom10_eq_zero hn r c, mul_comm]
  have hd : 1 ≤ d := by have := r.isLt; omega
  have hreal := congrArg (Nat.cast (R := ℝ)) hnat
  push_cast at hreal
  rw [show (d : ℤ) - 1 = ((d - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  linarith

/-- The word `ELEPHANT` as a `List Char`. -/
def elephantWord : List Char := ['E', 'L', 'E', 'P', 'H', 'A', 'N', 'T']

theorem elephantWord_def : elephantWord = ['E', 'L', 'E', 'P', 'H', 'A', 'N', 'T'] := by
  rw [elephantWord]

/-- `ELEPHANT` satisfies condition (1): disjoint even-index and odd-index letter sets. -/
theorem elephant_disjointParityIndices : DisjointParityIndices elephantWord := by
  rintro a ⟨⟨⟨i, hi_lt⟩, hi, rfl⟩, ⟨⟨j, hj_lt⟩, hj, hja⟩⟩
  simp only [elephantWord_def, List.length_cons, List.length_nil] at hi_lt hj_lt
  simp only [elephantWord_def, Fin.getElem_fin, Nat.even_iff, Nat.odd_iff] at hi hj hja
  interval_cases i <;> first | (exfalso; omega) |
    (interval_cases j <;> first | (exfalso; omega) | simp at hja)

/-- `ELEPHANT` violates condition (2) (`main.tex:215`): the pair `('E', 'L')` appears twice. -/
theorem elephant_not_oePair_injective : ¬ Function.Injective (oePair elephantWord) := by
  intro h
  have hlen : elephantWord.length - 1 = 7 := by rw [elephantWord_def]; rfl
  have heq : oePair elephantWord ⟨0, by omega⟩ = oePair elephantWord ⟨1, by omega⟩ := by
    simp [oePair_def, elephantWord_def]
  have h01 := congrArg Fin.val (h heq)
  simp at h01

end Papers.arxiv_2211_14887
