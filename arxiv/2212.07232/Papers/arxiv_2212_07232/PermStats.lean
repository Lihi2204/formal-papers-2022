module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Deb, Alan D. Sokal, "Classical
   continued fractions for some multivariate polynomials generalizing the Genocchi and median
   Genocchi numbers", arXiv:2212.07232, https://arxiv.org/abs/2212.07232, DOI:
   https://doi.org/10.1016/j.aam.2024.102756. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.Excedance
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Permutation Statistics: Parity, Record-and-Cycle Classifications, Crossings, and Nestings

This module formalizes the general permutation statistics and `(p, q)`-integers of Subsections
2.7, 2.8, 3.1 (Lemma 3.1), 3.3, 3.5, and 4.1 of Deb and Sokal (`arXiv:2212.07232v1`) on canonical
symmetric-group carriers `Equiv.Perm (Fin N)`:

* **1-based index parity on `Fin N`**: `IsOddPos` (`Even i.val`, representing `1, 3, ...`),
  `IsEvenPos` (`Odd i.val`, representing `2, 4, ...`), `oddIdx`, `evenIdx`, and interaction with
  `Fin.rev`.
* **Record-and-cycle classifications (§2.7)**: reuse of `Equiv.Perm.IsExcedanceAt` and
  `Equiv.Perm.IsDeficiencyAt` from `PaperLib.Combinatorics.Derangements.Excedance`, cycle
  peaks/valleys/double rises/double falls/fixed points, records/antirecords/exclusive
  records/exclusive antirecords/record-antirecords (`IsRecordAntirecord`), **Lemma 3.1**
  (`isRecordAntirecord_iff_mapsTo`), the 12 parity-refined record-and-cycle statistics, the
  variant record-value statistics (`'`), total cycle count `cycCount` (including singleton cycles),
  and cycle valley minima/non-minima (`minval`, `nminval`) and cycle peak maxima/non-maxima
  (`maxpeak`, `nmaxpeak`).
* **Crossings, nestings, and pseudo-nestings (§2.8)**: 4-tuple crossing/nesting finsets,
  index-refined statistics `ucrossAt`, `unestAt`, `lcrossAt`, `lnestAt`, `psnestAt`, variant
  index-refined statistics
  `ucrossAt'`, `unestAt'`, `lcrossAt'`, `lnestAt'`, refined
  crossing/nesting totals, and inversion count `invCount`.
* **Homogeneous `(p, q)`-integers (§3.3)**: `pqInt`, symmetry, recurrences, geometric identity,
  and `pqInt_one_left` bridging to
  `QAnalogue.qInt`.
-/

namespace Papers.arxiv_2212_07232

open Equiv

public section

/-! ### 1-based index parity on `Fin N` -/

/-- `i : Fin N` represents a 1-based odd position in `{1, ..., N}` (`1, 3, 5, ...`), i.e.,
`Even i.val`. -/
def IsOddPos {N : ℕ} (i : Fin N) : Prop :=
  Even i.val

/-- `i : Fin N` represents a 1-based even position in `{1, ..., N}` (`2, 4, 6, ...`), i.e.,
`Odd i.val`. -/
def IsEvenPos {N : ℕ} (i : Fin N) : Prop :=
  Odd i.val

@[simp]
theorem isOddPos_iff {N : ℕ} (i : Fin N) : IsOddPos i ↔ Even i.val := by rfl

@[simp]
theorem isEvenPos_iff {N : ℕ} (i : Fin N) : IsEvenPos i ↔ Odd i.val := by rfl

instance instDecidableIsOddPos {N : ℕ} (i : Fin N) : Decidable (IsOddPos i) :=
  inferInstanceAs (Decidable (Even i.val))

instance instDecidableIsEvenPos {N : ℕ} (i : Fin N) : Decidable (IsEvenPos i) :=
  inferInstanceAs (Decidable (Odd i.val))

theorem not_isOddPos_iff_isEvenPos {N : ℕ} (i : Fin N) : ¬ IsOddPos i ↔ IsEvenPos i := by
  rw [isOddPos_iff, isEvenPos_iff, Nat.not_even_iff_odd]

theorem not_isEvenPos_iff_isOddPos {N : ℕ} (i : Fin N) : ¬ IsEvenPos i ↔ IsOddPos i := by
  rw [isOddPos_iff, isEvenPos_iff, Nat.not_odd_iff_even]

theorem isOddPos_or_isEvenPos {N : ℕ} (i : Fin N) : IsOddPos i ∨ IsEvenPos i := by
  rw [isOddPos_iff, isEvenPos_iff]
  exact Nat.even_or_odd i.val

theorem not_isOddPos_and_isEvenPos {N : ℕ} (i : Fin N) : ¬ (IsOddPos i ∧ IsEvenPos i) := by
  rintro ⟨ho, he⟩
  exact (not_isEvenPos_iff_isOddPos i).mpr ho he

/-- The `k`-th odd 1-based position `2k - 1` in `[2n]`, represented as
`⟨2 * k.val, _⟩ : Fin (2 * n)` for `k : Fin n`. -/
def oddIdx {n : ℕ} (k : Fin n) : Fin (2 * n) :=
  ⟨2 * k.val, by omega⟩

/-- The `k`-th even 1-based position `2k` in `[2n]`, represented as
`⟨2 * k.val + 1, _⟩ : Fin (2 * n)` for `k : Fin n`. -/
def evenIdx {n : ℕ} (k : Fin n) : Fin (2 * n) :=
  ⟨2 * k.val + 1, by omega⟩

@[simp]
theorem val_oddIdx {n : ℕ} (k : Fin n) : (oddIdx k).val = 2 * k.val := by rfl

@[simp]
theorem val_evenIdx {n : ℕ} (k : Fin n) : (evenIdx k).val = 2 * k.val + 1 := by rfl

theorem isOddPos_oddIdx {n : ℕ} (k : Fin n) : IsOddPos (oddIdx k) := by
  rw [isOddPos_iff, val_oddIdx]
  exact ⟨k.val, by ring⟩

theorem isEvenPos_evenIdx {n : ℕ} (k : Fin n) : IsEvenPos (evenIdx k) := by
  rw [isEvenPos_iff, val_evenIdx]
  exact ⟨k.val, rfl⟩

theorem oddIdx_lt_evenIdx {n : ℕ} (k : Fin n) : oddIdx k < evenIdx k := by
  simp [Fin.lt_def]

theorem isOddPos_rev {n : ℕ} (i : Fin (2 * n)) : IsOddPos i.rev ↔ IsEvenPos i := by
  rw [isOddPos_iff, isEvenPos_iff, Fin.val_rev, Nat.even_iff, Nat.odd_iff]
  omega

theorem isEvenPos_rev {n : ℕ} (i : Fin (2 * n)) : IsEvenPos i.rev ↔ IsOddPos i := by
  rw [← not_isOddPos_iff_isEvenPos, isOddPos_rev, not_isEvenPos_iff_isOddPos]

/-! ### Section 2.7: Cycle and record classifications on `Equiv.Perm (Fin N)` -/

section PermStats

variable {N : ℕ} (σ : Perm (Fin N))

/-- Fixed-point predicate `σ i = i` at `i : Fin N`. -/
def IsFixedPtAt (i : Fin N) : Prop :=
  σ i = i

/-- Cycle peak (`cpeak`): `σ⁻¹(i) < i` and `σ(i) < i`. -/
def IsCyclePeak (i : Fin N) : Prop :=
  σ.symm i < i ∧ σ i < i

/-- Cycle valley (`cval`): `i < σ⁻¹(i)` and `i < σ(i)`. -/
def IsCycleValley (i : Fin N) : Prop :=
  i < σ.symm i ∧ i < σ i

/-- Cycle double rise (`cdrise`): `σ⁻¹(i) < i < σ(i)`. -/
def IsCycleDoubleRise (i : Fin N) : Prop :=
  σ.symm i < i ∧ i < σ i

/-- Cycle double fall (`cdfall`): `σ(i) < i < σ⁻¹(i)`. -/
def IsCycleDoubleFall (i : Fin N) : Prop :=
  i < σ.symm i ∧ σ i < i

/-- Record (`rec`, left-to-right maximum): `∀ j < i, σ(j) < σ(i)`. -/
def IsRecord (i : Fin N) : Prop :=
  ∀ j : Fin N, j < i → σ j < σ i

/-- Antirecord (`arec`, right-to-left minimum): `∀ j > i, σ(i) < σ(j)`. -/
def IsAntirecord (i : Fin N) : Prop :=
  ∀ j : Fin N, i < j → σ i < σ j

/-- Exclusive record (`erec`): record and not antirecord. -/
def IsExclRecord (i : Fin N) : Prop :=
  IsRecord σ i ∧ ¬ IsAntirecord σ i

/-- Exclusive antirecord (`earec`): antirecord and not record. -/
def IsExclAntirecord (i : Fin N) : Prop :=
  IsAntirecord σ i ∧ ¬ IsRecord σ i

/-- Record-antirecord (`rar`, pivot): both record and antirecord. -/
def IsRecordAntirecord (i : Fin N) : Prop :=
  IsRecord σ i ∧ IsAntirecord σ i

/-- Neither-record-antirecord (`nrar`): neither record nor antirecord. -/
def IsNeitherRecordAntirecord (i : Fin N) : Prop :=
  ¬ IsRecord σ i ∧ ¬ IsAntirecord σ i

@[simp] theorem isFixedPtAt_iff (i : Fin N) : IsFixedPtAt σ i ↔ σ i = i := by rfl
@[simp] theorem isCyclePeak_iff (i : Fin N) : IsCyclePeak σ i ↔ σ.symm i < i ∧ σ i < i := by rfl
@[simp] theorem isCycleValley_iff (i : Fin N) : IsCycleValley σ i ↔ i < σ.symm i ∧ i < σ i := by rfl
@[simp] theorem isCycleDoubleRise_iff (i : Fin N) :
    IsCycleDoubleRise σ i ↔ σ.symm i < i ∧ i < σ i := by rfl
@[simp] theorem isCycleDoubleFall_iff (i : Fin N) :
    IsCycleDoubleFall σ i ↔ i < σ.symm i ∧ σ i < i := by rfl
@[simp] theorem isRecord_iff (i : Fin N) : IsRecord σ i ↔ ∀ j : Fin N, j < i → σ j < σ i := by rfl
@[simp] theorem isAntirecord_iff (i : Fin N) :
    IsAntirecord σ i ↔ ∀ j : Fin N, i < j → σ i < σ j := by rfl
@[simp] theorem isExclRecord_iff (i : Fin N) :
    IsExclRecord σ i ↔ IsRecord σ i ∧ ¬ IsAntirecord σ i := by rfl
@[simp] theorem isExclAntirecord_iff (i : Fin N) :
    IsExclAntirecord σ i ↔ IsAntirecord σ i ∧ ¬ IsRecord σ i := by rfl
@[simp] theorem isRecordAntirecord_iff (i : Fin N) :
    IsRecordAntirecord σ i ↔ IsRecord σ i ∧ IsAntirecord σ i := by rfl
@[simp] theorem isNeitherRecordAntirecord_iff (i : Fin N) :
    IsNeitherRecordAntirecord σ i ↔ ¬ IsRecord σ i ∧ ¬ IsAntirecord σ i := by rfl

instance instDecidableIsFixedPtAt (i : Fin N) : Decidable (IsFixedPtAt σ i) :=
  inferInstanceAs (Decidable (σ i = i))
instance instDecidableIsCyclePeak (i : Fin N) : Decidable (IsCyclePeak σ i) :=
  inferInstanceAs (Decidable (σ.symm i < i ∧ σ i < i))
instance instDecidableIsCycleValley (i : Fin N) : Decidable (IsCycleValley σ i) :=
  inferInstanceAs (Decidable (i < σ.symm i ∧ i < σ i))
instance instDecidableIsCycleDoubleRise (i : Fin N) : Decidable (IsCycleDoubleRise σ i) :=
  inferInstanceAs (Decidable (σ.symm i < i ∧ i < σ i))
instance instDecidableIsCycleDoubleFall (i : Fin N) : Decidable (IsCycleDoubleFall σ i) :=
  inferInstanceAs (Decidable (i < σ.symm i ∧ σ i < i))
instance instDecidableIsRecord (i : Fin N) : Decidable (IsRecord σ i) :=
  inferInstanceAs (Decidable (∀ j : Fin N, j < i → σ j < σ i))
instance instDecidableIsAntirecord (i : Fin N) : Decidable (IsAntirecord σ i) :=
  inferInstanceAs (Decidable (∀ j : Fin N, i < j → σ i < σ j))
instance instDecidableIsExclRecord (i : Fin N) : Decidable (IsExclRecord σ i) :=
  inferInstanceAs (Decidable (IsRecord σ i ∧ ¬ IsAntirecord σ i))
instance instDecidableIsExclAntirecord (i : Fin N) : Decidable (IsExclAntirecord σ i) :=
  inferInstanceAs (Decidable (IsAntirecord σ i ∧ ¬ IsRecord σ i))
instance instDecidableIsRecordAntirecord (i : Fin N) : Decidable (IsRecordAntirecord σ i) :=
  inferInstanceAs (Decidable (IsRecord σ i ∧ IsAntirecord σ i))
instance instDecidableIsNeitherRecordAntirecord (i : Fin N) :
    Decidable (IsNeitherRecordAntirecord σ i) :=
  inferInstanceAs (Decidable (¬ IsRecord σ i ∧ ¬ IsAntirecord σ i))

private theorem card_filter_lt_val (i : Fin N) :
    (Finset.univ.filter (· < i)).card = i.val := by
  have h : Finset.univ.filter (· < i) = Finset.Iio i := by ext x; simp
  rw [h, Fin.card_Iio]

/-- Every record `i` is a weak excedance (`i ≤ σ(i)`, §2.7(a)). -/
theorem le_apply_of_isRecord {i : Fin N} (h : IsRecord σ i) : i ≤ σ i := by
  have hsub : Finset.univ.filter (· < i) ⊆
      (Finset.univ.filter (· < σ i)).map ⟨σ.symm, σ.symm.injective⟩ := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk] at hj ⊢
    exact ⟨σ j, h j hj, by simp⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map, card_filter_lt_val, card_filter_lt_val] at hcard
  exact Fin.le_def.mpr hcard

/-- Every antirecord `i` is a weak anti-excedance (`σ(i) ≤ i`, §2.7(b)). -/
theorem apply_le_of_isAntirecord {i : Fin N} (h : IsAntirecord σ i) : σ i ≤ i := by
  have hsub : Finset.univ.filter (i < ·) ⊆
      (Finset.univ.filter (σ i < ·)).map ⟨σ.symm, σ.symm.injective⟩ := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk] at hj ⊢
    exact ⟨σ j, h j hj, by simp⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map] at hcard
  have hc : ∀ x : Fin N, (Finset.univ.filter (x < ·)).card = N - 1 - x.val := fun x ↦ by
    have hpart : (Finset.univ.filter (· ≤ x)).card + (Finset.univ.filter (x < ·)).card = N := by
      simpa using Finset.card_filter_add_card_filter_not (p := (· ≤ x))
        (s := (Finset.univ : Finset (Fin N)))
    have hle : (Finset.univ.filter (· ≤ x)).card = x.val + 1 := by
      have : Finset.univ.filter (· ≤ x) = Finset.Iic x := by ext y; simp
      rw [this, Fin.card_Iic]
    omega
  rw [hc i, hc (σ i)] at hcard
  exact Fin.le_def.mpr (by omega)

/-- Every record-antirecord is a fixed point (`σ(i) = i`, §2.7(c)). -/
theorem apply_eq_of_isRecordAntirecord {i : Fin N} (h : IsRecordAntirecord σ i) : σ i = i :=
  le_antisymm (apply_le_of_isAntirecord σ h.2) (le_apply_of_isRecord σ h.1)

/-- **Lemma 3.1**: an index `i : Fin N` is a record-antirecord of `σ`
if and only if `σ` maps `{j | j < i}`, `{i}`, and `{j | i < j}` into (hence onto) themselves. -/
theorem isRecordAntirecord_iff_mapsTo (i : Fin N) :
    IsRecordAntirecord σ i ↔
      (∀ j : Fin N, j < i → σ j < i) ∧ σ i = i ∧ (∀ j : Fin N, i < j → i < σ j) := by
  constructor
  · intro h
    have hfix := apply_eq_of_isRecordAntirecord σ h
    exact ⟨fun j hj ↦ hfix ▸ h.1 j hj, hfix, fun j hj ↦ hfix ▸ h.2 j hj⟩
  · rintro ⟨hlt, hfix, hgt⟩
    exact ⟨fun j hj ↦ hfix.symm ▸ hlt j hj, fun j hj ↦ hfix.symm ▸ hgt j hj⟩

/-- Every exclusive record is a strict excedance (`i < σ(i)`, §2.7(a)). -/
theorem lt_apply_of_isExclRecord {i : Fin N} (h : IsExclRecord σ i) : i < σ i := by
  rcases lt_or_eq_of_le (le_apply_of_isRecord σ h.1) with hlt | heq
  · exact hlt
  · exfalso
    apply h.2
    let f : {j : Fin N // j < i} → {k : Fin N // k < i} :=
      fun ⟨j, hj⟩ ↦ ⟨σ j, heq ▸ h.1 j hj⟩
    have hf_inj : Function.Injective f := fun ⟨j₁, _⟩ ⟨j₂, _⟩ h' ↦
      Subtype.ext (σ.injective (congrArg Subtype.val h'))
    have hf_surj : Function.Surjective f := Finite.surjective_of_injective hf_inj
    intro j hj
    rw [← heq]
    rcases lt_trichotomy i (σ j) with hgt | hmid | hlt
    · exact hgt
    · exact absurd (σ.injective (heq.symm.trans hmid)) (ne_of_lt hj)
    · obtain ⟨⟨j', hj'⟩, hj'eq⟩ := hf_surj ⟨σ j, hlt⟩
      have : j' = j := σ.injective (congrArg Subtype.val hj'eq)
      subst this
      exact absurd hj (not_lt.mpr (le_of_lt hj'))

/-- Every exclusive antirecord is a strict anti-excedance (`σ(i) < i`, §2.7(b)). -/
theorem apply_lt_of_isExclAntirecord {i : Fin N} (h : IsExclAntirecord σ i) : σ i < i := by
  rcases lt_or_eq_of_le (apply_le_of_isAntirecord σ h.1) with hlt | heq
  · exact hlt
  · exfalso
    apply h.2
    let f : {j : Fin N // i < j} → {k : Fin N // i < k} :=
      fun ⟨j, hj⟩ ↦ ⟨σ j, heq ▸ h.1 j hj⟩
    have hf_inj : Function.Injective f := fun ⟨j₁, _⟩ ⟨j₂, _⟩ h' ↦
      Subtype.ext (σ.injective (congrArg Subtype.val h'))
    have hf_surj : Function.Surjective f := Finite.surjective_of_injective hf_inj
    intro j hj
    rw [heq]
    rcases lt_trichotomy (σ j) i with hlt | hmid | hgt
    · exact hlt
    · exact absurd (σ.injective (hmid.trans heq.symm)) (ne_of_lt hj)
    · obtain ⟨⟨j', hj'⟩, hj'eq⟩ := hf_surj ⟨σ j, hgt⟩
      have : j' = j := σ.injective (congrArg Subtype.val hj'eq)
      subst this
      exact absurd hj (not_lt.mpr (le_of_lt hj'))

/-- Finset of cycle peaks of `σ`. -/
def cpeakSet : Finset (Fin N) := Finset.univ.filter (IsCyclePeak σ)
/-- Finset of cycle valleys of `σ`. -/
def cvalSet : Finset (Fin N) := Finset.univ.filter (IsCycleValley σ)
/-- Finset of cycle double rises of `σ`. -/
def cdriseSet : Finset (Fin N) := Finset.univ.filter (IsCycleDoubleRise σ)
/-- Finset of cycle double falls of `σ`. -/
def cdfallSet : Finset (Fin N) := Finset.univ.filter (IsCycleDoubleFall σ)
/-- Finset of fixed points of `σ`. -/
def fixSet : Finset (Fin N) := Finset.univ.filter (IsFixedPtAt σ)
/-- Finset of even-position fixed points of `σ`. -/
def evenFixSet : Finset (Fin N) := Finset.univ.filter fun i ↦ IsFixedPtAt σ i ∧ IsEvenPos i
/-- Finset of odd-position fixed points of `σ`. -/
def oddFixSet : Finset (Fin N) := Finset.univ.filter fun i ↦ IsFixedPtAt σ i ∧ IsOddPos i

@[simp] theorem mem_cpeakSet (i : Fin N) : i ∈ cpeakSet σ ↔ IsCyclePeak σ i := by simp [cpeakSet]
@[simp] theorem mem_cvalSet (i : Fin N) : i ∈ cvalSet σ ↔ IsCycleValley σ i := by simp [cvalSet]
@[simp] theorem mem_cdriseSet (i : Fin N) : i ∈ cdriseSet σ ↔ IsCycleDoubleRise σ i := by
  simp [cdriseSet]
@[simp] theorem mem_cdfallSet (i : Fin N) : i ∈ cdfallSet σ ↔ IsCycleDoubleFall σ i := by
  simp [cdfallSet]
@[simp] theorem mem_fixSet (i : Fin N) : i ∈ fixSet σ ↔ σ i = i := by simp [fixSet]
@[simp] theorem mem_evenFixSet (i : Fin N) : i ∈ evenFixSet σ ↔ σ i = i ∧ IsEvenPos i := by
  simp [evenFixSet]
@[simp] theorem mem_oddFixSet (i : Fin N) : i ∈ oddFixSet σ ↔ σ i = i ∧ IsOddPos i := by
  simp [oddFixSet]

theorem cpeakSet_def : cpeakSet σ = Finset.univ.filter (IsCyclePeak σ) := by rfl
theorem cvalSet_def : cvalSet σ = Finset.univ.filter (IsCycleValley σ) := by rfl
theorem cdriseSet_def : cdriseSet σ = Finset.univ.filter (IsCycleDoubleRise σ) := by rfl
theorem cdfallSet_def : cdfallSet σ = Finset.univ.filter (IsCycleDoubleFall σ) := by rfl
theorem fixSet_def : fixSet σ = Finset.univ.filter (IsFixedPtAt σ) := by rfl
theorem evenFixSet_def :
    evenFixSet σ = Finset.univ.filter fun i ↦ IsFixedPtAt σ i ∧ IsEvenPos i := by rfl
theorem oddFixSet_def :
    oddFixSet σ = Finset.univ.filter fun i ↦ IsFixedPtAt σ i ∧ IsOddPos i := by rfl

/-- Number of cycle peaks `cpeak(σ)`. -/
def cpeak : ℕ := (cpeakSet σ).card
/-- Number of cycle valleys `cval(σ)`. -/
def cval : ℕ := (cvalSet σ).card
/-- Number of cycle double rises `cdrise(σ)`. -/
def cdrise : ℕ := (cdriseSet σ).card
/-- Number of cycle double falls `cdfall(σ)`. -/
def cdfall : ℕ := (cdfallSet σ).card
/-- Total number of fixed points `fix(σ)`. -/
def fixCount : ℕ := (fixSet σ).card
/-- Number of even-position fixed points `evenfix(σ)`. -/
def evenfix : ℕ := (evenFixSet σ).card
/-- Number of odd-position fixed points `oddfix(σ)`. -/
def oddfix : ℕ := (oddFixSet σ).card
/-- Total number of records `rec(σ)`. -/
def recCount : ℕ := (Finset.univ.filter (IsRecord σ)).card
/-- Total number of antirecords `arec(σ)`. -/
def arecCount : ℕ := (Finset.univ.filter (IsAntirecord σ)).card
/-- Number of exclusive records `erec(σ)`. -/
def erecCount : ℕ := (Finset.univ.filter (IsExclRecord σ)).card
/-- Number of exclusive antirecords `earec(σ)`. -/
def earecCount : ℕ := (Finset.univ.filter (IsExclAntirecord σ)).card
/-- Number of record-antirecords `rar(σ)`. -/
def rarCount : ℕ := (Finset.univ.filter (IsRecordAntirecord σ)).card
/-- Number of neither-record-antirecord indices `nrar(σ)`. -/
def nrarCount : ℕ := (Finset.univ.filter (IsNeitherRecordAntirecord σ)).card

theorem cpeak_def : cpeak σ = (cpeakSet σ).card := by rfl
theorem cval_def : cval σ = (cvalSet σ).card := by rfl
theorem cdrise_def : cdrise σ = (cdriseSet σ).card := by rfl
theorem cdfall_def : cdfall σ = (cdfallSet σ).card := by rfl
theorem fixCount_def : fixCount σ = (fixSet σ).card := by rfl
theorem evenfix_def : evenfix σ = (evenFixSet σ).card := by rfl
theorem oddfix_def : oddfix σ = (oddFixSet σ).card := by rfl
theorem recCount_def : recCount σ = (Finset.univ.filter (IsRecord σ)).card := by rfl
theorem arecCount_def : arecCount σ = (Finset.univ.filter (IsAntirecord σ)).card := by rfl
theorem erecCount_def : erecCount σ = (Finset.univ.filter (IsExclRecord σ)).card := by rfl
theorem earecCount_def : earecCount σ = (Finset.univ.filter (IsExclAntirecord σ)).card := by rfl
theorem rarCount_def : rarCount σ = (Finset.univ.filter (IsRecordAntirecord σ)).card := by rfl
theorem nrarCount_def : nrarCount σ = (Finset.univ.filter (IsNeitherRecordAntirecord σ)).card := by
  rfl

/-- Number of exclusive-record cycle valleys `ereccval(σ)` (§2.7, L1873). -/
def ereccval : ℕ := (Finset.univ.filter fun i ↦ IsExclRecord σ i ∧ IsCycleValley σ i).card
/-- Number of exclusive-record cycle double rises `ereccdrise(σ)` (§2.7, L1874). -/
def ereccdrise : ℕ := (Finset.univ.filter fun i ↦ IsExclRecord σ i ∧ IsCycleDoubleRise σ i).card
/-- Number of exclusive-antirecord cycle peaks `eareccpeak(σ)` (§2.7, L1875). -/
def eareccpeak : ℕ := (Finset.univ.filter fun i ↦ IsExclAntirecord σ i ∧ IsCyclePeak σ i).card
/-- Number of exclusive-antirecord cycle double falls `eareccdfall(σ)` (§2.7, L1876). -/
def eareccdfall : ℕ :=
  (Finset.univ.filter fun i ↦ IsExclAntirecord σ i ∧ IsCycleDoubleFall σ i).card
/-- Number of neither-record-antirecord cycle peaks `nrcpeak(σ)` (§2.7, L1877). -/
def nrcpeak : ℕ :=
  (Finset.univ.filter fun i ↦ IsNeitherRecordAntirecord σ i ∧ IsCyclePeak σ i).card
/-- Number of neither-record-antirecord cycle valleys `nrcval(σ)` (§2.7, L1878). -/
def nrcval : ℕ :=
  (Finset.univ.filter fun i ↦ IsNeitherRecordAntirecord σ i ∧ IsCycleValley σ i).card
/-- Number of neither-record-antirecord cycle double rises `nrcdrise(σ)` (§2.7, L1879). -/
def nrcdrise : ℕ :=
  (Finset.univ.filter fun i ↦ IsNeitherRecordAntirecord σ i ∧ IsCycleDoubleRise σ i).card
/-- Number of neither-record-antirecord cycle double falls `nrcdfall(σ)` (§2.7, L1880). -/
def nrcdfall : ℕ :=
  (Finset.univ.filter fun i ↦ IsNeitherRecordAntirecord σ i ∧ IsCycleDoubleFall σ i).card
/-- Number of even-position record-antirecords `evenrar(σ)` (§2.7, L1881). -/
def evenrar : ℕ := (Finset.univ.filter fun i ↦ IsRecordAntirecord σ i ∧ IsEvenPos i).card
/-- Number of odd-position record-antirecords `oddrar(σ)` (§2.7, L1882). -/
def oddrar : ℕ := (Finset.univ.filter fun i ↦ IsRecordAntirecord σ i ∧ IsOddPos i).card
/-- Number of even non-record-antirecord fixed points `evennrfix(σ)` (§2.7, L1883). -/
def evennrfix : ℕ :=
  (Finset.univ.filter fun i ↦ IsNeitherRecordAntirecord σ i ∧ IsFixedPtAt σ i ∧ IsEvenPos i).card
/-- Number of odd non-record-antirecord fixed points `oddnrfix(σ)` (§2.7, L1884). -/
def oddnrfix : ℕ :=
  (Finset.univ.filter fun i ↦ IsNeitherRecordAntirecord σ i ∧ IsFixedPtAt σ i ∧ IsOddPos i).card

theorem ereccval_def :
    ereccval σ = (Finset.univ.filter fun i ↦ IsExclRecord σ i ∧ IsCycleValley σ i).card := by rfl
theorem ereccdrise_def :
    ereccdrise σ = (Finset.univ.filter fun i ↦ IsExclRecord σ i ∧ IsCycleDoubleRise σ i).card := by
  rfl
theorem eareccpeak_def :
    eareccpeak σ = (Finset.univ.filter fun i ↦ IsExclAntirecord σ i ∧ IsCyclePeak σ i).card := by
  rfl
theorem eareccdfall_def : eareccdfall σ =
    (Finset.univ.filter fun i ↦ IsExclAntirecord σ i ∧ IsCycleDoubleFall σ i).card := by rfl
theorem nrcpeak_def : nrcpeak σ =
    (Finset.univ.filter fun i ↦ IsNeitherRecordAntirecord σ i ∧ IsCyclePeak σ i).card := by rfl
theorem nrcval_def : nrcval σ =
    (Finset.univ.filter fun i ↦ IsNeitherRecordAntirecord σ i ∧ IsCycleValley σ i).card := by rfl
theorem nrcdrise_def : nrcdrise σ =
    (Finset.univ.filter fun i ↦ IsNeitherRecordAntirecord σ i ∧ IsCycleDoubleRise σ i).card := by
  rfl
theorem nrcdfall_def : nrcdfall σ =
    (Finset.univ.filter fun i ↦ IsNeitherRecordAntirecord σ i ∧ IsCycleDoubleFall σ i).card := by
  rfl
theorem evenrar_def :
    evenrar σ = (Finset.univ.filter fun i ↦ IsRecordAntirecord σ i ∧ IsEvenPos i).card := by rfl
theorem oddrar_def :
    oddrar σ = (Finset.univ.filter fun i ↦ IsRecordAntirecord σ i ∧ IsOddPos i).card := by rfl
theorem evennrfix_def : evennrfix σ =
    (Finset.univ.filter fun i ↦
      IsNeitherRecordAntirecord σ i ∧ IsFixedPtAt σ i ∧ IsEvenPos i).card := by rfl
theorem oddnrfix_def : oddnrfix σ =
    (Finset.univ.filter fun i ↦
      IsNeitherRecordAntirecord σ i ∧ IsFixedPtAt σ i ∧ IsOddPos i).card := by rfl

/-- Variant cycle-peak count with `σ⁻¹(i)` a record (`ereccpeak'`, §3.5 L4024). -/
def ereccpeak' : ℕ := (Finset.univ.filter fun i ↦ IsCyclePeak σ i ∧ IsRecord σ (σ.symm i)).card
/-- Variant cycle-peak count with `σ⁻¹(i)` not a record (`nrcpeak'`, §3.5 L4025). -/
def nrcpeak' : ℕ := (Finset.univ.filter fun i ↦ IsCyclePeak σ i ∧ ¬ IsRecord σ (σ.symm i)).card
/-- Variant cycle-double-fall count with `σ⁻¹(i)` an antirecord (`eareccdfall'`, §3.5 L4026). -/
def eareccdfall' : ℕ :=
  (Finset.univ.filter fun i ↦ IsCycleDoubleFall σ i ∧ IsAntirecord σ (σ.symm i)).card
/-- Variant cycle-double-fall count with `σ⁻¹(i)` not an antirecord (`nrcdfall'`, §3.5 L4027). -/
def nrcdfall' : ℕ :=
  (Finset.univ.filter fun i ↦ IsCycleDoubleFall σ i ∧ ¬ IsAntirecord σ (σ.symm i)).card
/-- Variant cycle-valley count with `σ⁻¹(i)` an antirecord (`eareccval'`, §3.5 L4028). -/
def eareccval' : ℕ :=
  (Finset.univ.filter fun i ↦ IsCycleValley σ i ∧ IsAntirecord σ (σ.symm i)).card
/-- Variant cycle-valley count with `σ⁻¹(i)` not an antirecord (`nrcval'`, §3.5 L4029). -/
def nrcval' : ℕ :=
  (Finset.univ.filter fun i ↦ IsCycleValley σ i ∧ ¬ IsAntirecord σ (σ.symm i)).card
/-- Variant cycle-double-rise count with `σ⁻¹(i)` a record (`ereccdrise'`, §4.1 L4345). -/
def ereccdrise' : ℕ :=
  (Finset.univ.filter fun i ↦ IsCycleDoubleRise σ i ∧ IsRecord σ (σ.symm i)).card
/-- Variant cycle-double-rise count with `σ⁻¹(i)` not a record (`nrcdrise'`, §4.1 L4346). -/
def nrcdrise' : ℕ :=
  (Finset.univ.filter fun i ↦ IsCycleDoubleRise σ i ∧ ¬ IsRecord σ (σ.symm i)).card

theorem ereccpeak'_def :
    ereccpeak' σ = (Finset.univ.filter fun i ↦ IsCyclePeak σ i ∧ IsRecord σ (σ.symm i)).card := by
  rfl
theorem nrcpeak'_def :
    nrcpeak' σ = (Finset.univ.filter fun i ↦ IsCyclePeak σ i ∧ ¬ IsRecord σ (σ.symm i)).card := by
  rfl
theorem eareccdfall'_def : eareccdfall' σ =
    (Finset.univ.filter fun i ↦ IsCycleDoubleFall σ i ∧ IsAntirecord σ (σ.symm i)).card := by rfl
theorem nrcdfall'_def : nrcdfall' σ =
    (Finset.univ.filter fun i ↦ IsCycleDoubleFall σ i ∧ ¬ IsAntirecord σ (σ.symm i)).card := by rfl
theorem eareccval'_def : eareccval' σ =
    (Finset.univ.filter fun i ↦ IsCycleValley σ i ∧ IsAntirecord σ (σ.symm i)).card := by rfl
theorem nrcval'_def : nrcval' σ =
    (Finset.univ.filter fun i ↦ IsCycleValley σ i ∧ ¬ IsAntirecord σ (σ.symm i)).card := by rfl
theorem ereccdrise'_def : ereccdrise' σ =
    (Finset.univ.filter fun i ↦ IsCycleDoubleRise σ i ∧ IsRecord σ (σ.symm i)).card := by rfl
theorem nrcdrise'_def : nrcdrise' σ =
    (Finset.univ.filter fun i ↦ IsCycleDoubleRise σ i ∧ ¬ IsRecord σ (σ.symm i)).card := by rfl

/-- Total number of cycles `cyc(σ)` of `σ : Perm (Fin N)`, counting singleton cycles (fixed points)
as well as non-singleton cycles: `σ.cycleType.card + fixCount σ`. -/
def cycCount : ℕ :=
  σ.cycleType.card + fixCount σ

theorem cycCount_def : cycCount σ = σ.cycleType.card + fixCount σ := by rfl

/-- Predicate for a cycle valley that is the minimum element of its cycle (§4.1.3, L4569). -/
def IsCycleValleyMin (i : Fin N) : Prop :=
  IsCycleValley σ i ∧ ∀ j : Fin N, σ.SameCycle i j → i ≤ j

/-- Predicate for a cycle valley that is not the minimum of its cycle (§4.1.3, L4570). -/
def IsCycleValleyNonMin (i : Fin N) : Prop :=
  IsCycleValley σ i ∧ ¬ (∀ j : Fin N, σ.SameCycle i j → i ≤ j)

/-- Predicate for a cycle peak that is the maximum element of its cycle (§4.1.3, L4571). -/
def IsCyclePeakMax (i : Fin N) : Prop :=
  IsCyclePeak σ i ∧ ∀ j : Fin N, σ.SameCycle i j → j ≤ i

/-- Predicate for a cycle peak that is not the maximum of its cycle (§4.1.3, L4572). -/
def IsCyclePeakNonMax (i : Fin N) : Prop :=
  IsCyclePeak σ i ∧ ¬ (∀ j : Fin N, σ.SameCycle i j → j ≤ i)

@[simp] theorem isCycleValleyMin_iff (i : Fin N) :
    IsCycleValleyMin σ i ↔ IsCycleValley σ i ∧ ∀ j : Fin N, σ.SameCycle i j → i ≤ j := by rfl
@[simp] theorem isCycleValleyNonMin_iff (i : Fin N) :
    IsCycleValleyNonMin σ i ↔ IsCycleValley σ i ∧ ¬ (∀ j : Fin N, σ.SameCycle i j → i ≤ j) := by
  rfl
@[simp] theorem isCyclePeakMax_iff (i : Fin N) :
    IsCyclePeakMax σ i ↔ IsCyclePeak σ i ∧ ∀ j : Fin N, σ.SameCycle i j → j ≤ i := by rfl
@[simp] theorem isCyclePeakNonMax_iff (i : Fin N) :
    IsCyclePeakNonMax σ i ↔ IsCyclePeak σ i ∧ ¬ (∀ j : Fin N, σ.SameCycle i j → j ≤ i) := by rfl

/-- Number of cycle-valley minima `minval(σ)` (§4.1.3, L4569). -/
noncomputable def minval : ℕ :=
  (@Finset.filter (Fin N) (IsCycleValleyMin σ) (Classical.decPred _) Finset.univ).card

/-- Number of non-minimum cycle valleys `nminval(σ)` (§4.1.3, L4570). -/
noncomputable def nminval : ℕ :=
  (@Finset.filter (Fin N) (IsCycleValleyNonMin σ) (Classical.decPred _) Finset.univ).card

/-- Number of cycle-peak maxima `maxpeak(σ)` (§4.1.3, L4571). -/
noncomputable def maxpeak : ℕ :=
  (@Finset.filter (Fin N) (IsCyclePeakMax σ) (Classical.decPred _) Finset.univ).card

/-- Number of non-maximum cycle peaks `nmaxpeak(σ)` (§4.1.3, L4572). -/
noncomputable def nmaxpeak : ℕ :=
  (@Finset.filter (Fin N) (IsCyclePeakNonMax σ) (Classical.decPred _) Finset.univ).card

theorem minval_def : minval σ =
    (@Finset.filter (Fin N) (IsCycleValleyMin σ) (Classical.decPred _) Finset.univ).card := by rfl
theorem nminval_def : nminval σ =
    (@Finset.filter (Fin N) (IsCycleValleyNonMin σ) (Classical.decPred _) Finset.univ).card := by
  rfl
theorem maxpeak_def : maxpeak σ =
    (@Finset.filter (Fin N) (IsCyclePeakMax σ) (Classical.decPred _) Finset.univ).card := by rfl
theorem nmaxpeak_def : nmaxpeak σ =
    (@Finset.filter (Fin N) (IsCyclePeakNonMax σ) (Classical.decPred _) Finset.univ).card := by rfl

/-! ### Section 2.8: Crossings, nestings, pseudo-nestings, and inversions -/

/-- Exact 4-tuple finset of upper crossings `{(i, j, k, l) | i < j < k < l, k = σ i, l = σ j}`
(§2.8, L2087). -/
def ucrossQuadSet : Finset (Fin N × Fin N × Fin N × Fin N) :=
  Finset.univ.filter fun q ↦
    q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ q.2.2.1 = σ q.1 ∧ q.2.2.2 = σ q.2.1

/-- Exact 4-tuple finset of lower crossings `{(i, j, k, l) | i < j < k < l, i = σ k, j = σ l}`
(§2.8, L2088). -/
def lcrossQuadSet : Finset (Fin N × Fin N × Fin N × Fin N) :=
  Finset.univ.filter fun q ↦
    q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ q.1 = σ q.2.2.1 ∧ q.2.1 = σ q.2.2.2

/-- Exact 4-tuple finset of upper nestings `{(i, j, k, l) | i < j < k < l, l = σ i, k = σ j}`
(§2.8, L2089). -/
def unestQuadSet : Finset (Fin N × Fin N × Fin N × Fin N) :=
  Finset.univ.filter fun q ↦
    q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ q.2.2.2 = σ q.1 ∧ q.2.2.1 = σ q.2.1

/-- Exact 4-tuple finset of lower nestings `{(i, j, k, l) | i < j < k < l, i = σ l, j = σ k}`
(§2.8, L2090). -/
def lnestQuadSet : Finset (Fin N × Fin N × Fin N × Fin N) :=
  Finset.univ.filter fun q ↦
    q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ q.1 = σ q.2.2.2 ∧ q.2.1 = σ q.2.2.1

/-- Index-refined upper crossing count `ucross(j, σ)` (, L2494). -/
def ucrossAt (j : Fin N) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ i < j ∧ j < σ i ∧ σ i < σ j).card

/-- Index-refined upper nesting count `unest(j, σ)` (, L2495). -/
def unestAt (j : Fin N) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ i < j ∧ j < σ j ∧ σ j < σ i).card

/-- Index-refined lower crossing count `lcross(k, σ)` (, L2496). -/
def lcrossAt (k : Fin N) : ℕ :=
  (Finset.univ.filter fun l : Fin N ↦ k < l ∧ σ k < σ l ∧ σ l < k).card

/-- Index-refined lower nesting count `lnest(k, σ)` (, L2497). -/
def lnestAt (k : Fin N) : ℕ :=
  (Finset.univ.filter fun l : Fin N ↦ k < l ∧ σ l < σ k ∧ σ k < k).card

/-- Pseudo-nesting level of an index `j` (, L2551--2556):
`#{i < j : σ i > j}`. -/
def psnestAt (j : Fin N) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ i < j ∧ j < σ i).card

/-- Variant upper crossing count `ucross'(k, σ)` (, L2570). -/
def ucrossAt' (k : Fin N) : ℕ :=
  (Finset.univ.filter fun j : Fin N ↦ σ.symm k < j ∧ j < k ∧ k < σ j).card

/-- Variant upper nesting count `unest'(k, σ)` (, L2571). -/
def unestAt' (k : Fin N) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ i < σ.symm k ∧ σ.symm k < k ∧ k < σ i).card

/-- Variant lower crossing count `lcross'(j, σ)` (, L2572). -/
def lcrossAt' (j : Fin N) : ℕ :=
  (Finset.univ.filter fun k : Fin N ↦ j < k ∧ k < σ.symm j ∧ σ k < j).card

/-- Variant lower nesting count `lnest'(j, σ)` (, L2573). -/
def lnestAt' (j : Fin N) : ℕ :=
  (Finset.univ.filter fun l : Fin N ↦ σ.symm j < l ∧ σ l < j ∧ j < σ.symm j).card

/-- Equation (2.26): `unest'(k, σ) = unest(σ⁻¹(k), σ)` and
`lnest'(j, σ) = lnest(σ⁻¹(j), σ)`. -/
@[simp]
theorem unestAt'_eq_unestAt_symm (k : Fin N) : unestAt' σ k = unestAt σ (σ.symm k) := by
  simp [unestAt', unestAt]

@[simp]
theorem lnestAt'_eq_lnestAt_symm (j : Fin N) : lnestAt' σ j = lnestAt σ (σ.symm j) := by
  simp only [lnestAt', lnestAt]
  congr 1
  ext l
  simp [and_comm]

/-- Symmetry of pseudo-nestings at a fixed point (, L2551--2560):
when `σ j = j`, `#{i < j : σ i > j} = #{l > j : σ l < j}`. -/
theorem psnestAt_eq_card_gt_of_fixedPt {j : Fin N} (hj : σ j = j) :
    psnestAt σ j = (Finset.univ.filter fun l : Fin N ↦ j < l ∧ σ l < j).card := by
  have h1 : (Finset.univ.filter fun i : Fin N ↦ i < j ∧ σ i < j).card +
      (Finset.univ.filter fun i : Fin N ↦ i < j ∧ j < σ i).card = j.val := by
    have hpart : Finset.univ.filter (· < j) =
        (Finset.univ.filter fun i : Fin N ↦ i < j ∧ σ i < j) ∪
          (Finset.univ.filter fun i : Fin N ↦ i < j ∧ j < σ i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hi
        rcases lt_trichotomy (σ i) j with hlt | heq | hgt
        · exact Or.inl ⟨hi, hlt⟩
        · exact absurd (σ.injective (heq.trans hj.symm)) (ne_of_lt hi)
        · exact Or.inr ⟨hi, hgt⟩
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin N ↦ i < j ∧ σ i < j)
        (Finset.univ.filter fun i : Fin N ↦ i < j ∧ j < σ i) := by
      rw [Finset.disjoint_filter]
      intro _ _ h₁ h₂
      exact lt_asymm h₁.2 h₂.2
    rw [← Finset.card_union_of_disjoint hdisj, ← hpart, card_filter_lt_val]
  have h2 : (Finset.univ.filter fun i : Fin N ↦ i < j ∧ σ i < j).card +
      (Finset.univ.filter fun l : Fin N ↦ j < l ∧ σ l < j).card = j.val := by
    have himg : Finset.univ.filter (fun i : Fin N ↦ σ i < j) =
        (Finset.univ.filter fun i : Fin N ↦ i < j ∧ σ i < j) ∪
          (Finset.univ.filter fun l : Fin N ↦ j < l ∧ σ l < j) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hi
        rcases lt_trichotomy i j with hlt | heq | hgt
        · exact Or.inl ⟨hlt, hi⟩
        · subst heq; rw [hj] at hi; exact absurd hi (lt_irrefl i)
        · exact Or.inr ⟨hgt, hi⟩
      · rintro (⟨_, hi⟩ | ⟨_, hi⟩) <;> exact hi
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin N ↦ i < j ∧ σ i < j)
        (Finset.univ.filter fun l : Fin N ↦ j < l ∧ σ l < j) := by
      rw [Finset.disjoint_filter]
      intro _ _ h₁ h₂
      exact lt_asymm h₁.1 h₂.1
    have hcard : (Finset.univ.filter fun i : Fin N ↦ σ i < j).card = j.val := by
      have hmap : Finset.univ.filter (fun i : Fin N ↦ σ i < j) =
          (Finset.univ.filter (· < j)).map ⟨σ.symm, σ.symm.injective⟩ := by
        ext i; simp
      rw [hmap, Finset.card_map, card_filter_lt_val]
    rw [← Finset.card_union_of_disjoint hdisj, ← himg, hcard]
  unfold psnestAt
  omega

theorem ucrossAt_def (j : Fin N) :
    ucrossAt σ j = (Finset.univ.filter fun i : Fin N ↦ i < j ∧ j < σ i ∧ σ i < σ j).card := by rfl
theorem unestAt_def (j : Fin N) :
    unestAt σ j = (Finset.univ.filter fun i : Fin N ↦ i < j ∧ j < σ j ∧ σ j < σ i).card := by rfl
theorem lcrossAt_def (k : Fin N) :
    lcrossAt σ k = (Finset.univ.filter fun l : Fin N ↦ k < l ∧ σ k < σ l ∧ σ l < k).card := by rfl
theorem lnestAt_def (k : Fin N) :
    lnestAt σ k = (Finset.univ.filter fun l : Fin N ↦ k < l ∧ σ l < σ k ∧ σ k < k).card := by rfl
theorem psnestAt_def (j : Fin N) :
    psnestAt σ j = (Finset.univ.filter fun i : Fin N ↦ i < j ∧ j < σ i).card := by rfl
theorem ucrossAt'_def (k : Fin N) : ucrossAt' σ k =
    (Finset.univ.filter fun j : Fin N ↦ σ.symm k < j ∧ j < k ∧ k < σ j).card := by rfl
theorem unestAt'_def (k : Fin N) : unestAt' σ k =
    (Finset.univ.filter fun i : Fin N ↦ i < σ.symm k ∧ σ.symm k < k ∧ k < σ i).card := by rfl
theorem lcrossAt'_def (j : Fin N) : lcrossAt' σ j =
    (Finset.univ.filter fun k : Fin N ↦ j < k ∧ k < σ.symm j ∧ σ k < j).card := by rfl
theorem lnestAt'_def (j : Fin N) : lnestAt' σ j =
    (Finset.univ.filter fun l : Fin N ↦ σ.symm j < l ∧ σ l < j ∧ j < σ.symm j).card := by rfl

/-- Total upper crossing count `ucross(σ)` (§2.8). -/
def ucross : ℕ := ∑ j : Fin N, ucrossAt σ j
/-- Total lower crossing count `lcross(σ)` (§2.8). -/
def lcross : ℕ := ∑ k : Fin N, lcrossAt σ k
/-- Total upper nesting count `unest(σ)` (§2.8). -/
def unest : ℕ := ∑ j : Fin N, unestAt σ j
/-- Total lower nesting count `lnest(σ)` (§2.8). -/
def lnest : ℕ := ∑ k : Fin N, lnestAt σ k
/-- Total pseudo-nesting count `psnest(σ)` over fixed points (§2.8). -/
def psnest : ℕ := ∑ j ∈ fixSet σ, psnestAt σ j
/-- Total even-fixed-point pseudo-nesting count `epsnest(σ)` (§2.8). -/
def epsnest : ℕ := ∑ j ∈ evenFixSet σ, psnestAt σ j
/-- Total odd-fixed-point pseudo-nesting count `opsnest(σ)` (§2.8). -/
def opsnest : ℕ := ∑ j ∈ oddFixSet σ, psnestAt σ j

theorem ucross_def : ucross σ = ∑ j : Fin N, ucrossAt σ j := by rfl
theorem lcross_def : lcross σ = ∑ k : Fin N, lcrossAt σ k := by rfl
theorem unest_def : unest σ = ∑ j : Fin N, unestAt σ j := by rfl
theorem lnest_def : lnest σ = ∑ k : Fin N, lnestAt σ k := by rfl
theorem psnest_def : psnest σ = ∑ j ∈ fixSet σ, psnestAt σ j := by rfl
theorem epsnest_def : epsnest σ = ∑ j ∈ evenFixSet σ, psnestAt σ j := by rfl
theorem opsnest_def : opsnest σ = ∑ j ∈ oddFixSet σ, psnestAt σ j := by rfl

/-- Total upper crossing count at cycle valleys (`ucrosscval`, §2.8). -/
def ucrosscval : ℕ := ∑ j ∈ cvalSet σ, ucrossAt σ j
/-- Total upper crossing count at cycle double rises (`ucrosscdrise`, §2.8). -/
def ucrosscdrise : ℕ := ∑ j ∈ cdriseSet σ, ucrossAt σ j
/-- Total lower crossing count at cycle peaks (`lcrosscpeak`, §2.8). -/
def lcrosscpeak : ℕ := ∑ k ∈ cpeakSet σ, lcrossAt σ k
/-- Total lower crossing count at cycle double falls (`lcrosscdfall`, §2.8). -/
def lcrosscdfall : ℕ := ∑ k ∈ cdfallSet σ, lcrossAt σ k
/-- Total upper nesting count at cycle valleys (`unestcval`, §2.8). -/
def unestcval : ℕ := ∑ j ∈ cvalSet σ, unestAt σ j
/-- Total upper nesting count at cycle double rises (`unestcdrise`, §2.8). -/
def unestcdrise : ℕ := ∑ j ∈ cdriseSet σ, unestAt σ j
/-- Total lower nesting count at cycle peaks (`lnestcpeak`, §2.8). -/
def lnestcpeak : ℕ := ∑ k ∈ cpeakSet σ, lnestAt σ k
/-- Total lower nesting count at cycle double falls (`lnestcdfall`, §2.8). -/
def lnestcdfall : ℕ := ∑ k ∈ cdfallSet σ, lnestAt σ k

theorem ucrosscval_def : ucrosscval σ = ∑ j ∈ cvalSet σ, ucrossAt σ j := by rfl
theorem ucrosscdrise_def : ucrosscdrise σ = ∑ j ∈ cdriseSet σ, ucrossAt σ j := by rfl
theorem lcrosscpeak_def : lcrosscpeak σ = ∑ k ∈ cpeakSet σ, lcrossAt σ k := by rfl
theorem lcrosscdfall_def : lcrosscdfall σ = ∑ k ∈ cdfallSet σ, lcrossAt σ k := by rfl
theorem unestcval_def : unestcval σ = ∑ j ∈ cvalSet σ, unestAt σ j := by rfl
theorem unestcdrise_def : unestcdrise σ = ∑ j ∈ cdriseSet σ, unestAt σ j := by rfl
theorem lnestcpeak_def : lnestcpeak σ = ∑ k ∈ cpeakSet σ, lnestAt σ k := by rfl
theorem lnestcdfall_def : lnestcdfall σ = ∑ k ∈ cdfallSet σ, lnestAt σ k := by rfl

/-- Variant total upper crossing count at cycle peaks (`ucrosscpeak'`, §2.8). -/
def ucrosscpeak' : ℕ := ∑ k ∈ cpeakSet σ, ucrossAt' σ k
/-- Variant total lower crossing count at cycle double falls (`lcrosscdfall'`, §2.8). -/
def lcrosscdfall' : ℕ := ∑ j ∈ cdfallSet σ, lcrossAt' σ j
/-- Variant total lower crossing count at cycle valleys (`lcrosscval'`, §2.8). -/
def lcrosscval' : ℕ := ∑ j ∈ cvalSet σ, lcrossAt' σ j
/-- Variant total upper crossing count at cycle double rises (`ucrosscdrise'`, §2.8). -/
def ucrosscdrise' : ℕ := ∑ k ∈ cdriseSet σ, ucrossAt' σ k
/-- Variant total upper nesting count at cycle peaks (`unestcpeak'`, §2.8). -/
def unestcpeak' : ℕ := ∑ k ∈ cpeakSet σ, unestAt' σ k
/-- Variant total lower nesting count at cycle double falls (`lnestcdfall'`, §2.8). -/
def lnestcdfall' : ℕ := ∑ j ∈ cdfallSet σ, lnestAt' σ j
/-- Variant total lower nesting count at cycle valleys (`lnestcval'`, §2.8). -/
def lnestcval' : ℕ := ∑ j ∈ cvalSet σ, lnestAt' σ j
/-- Variant total upper nesting count at cycle double rises (`unestcdrise'`, §2.8). -/
def unestcdrise' : ℕ := ∑ k ∈ cdriseSet σ, unestAt' σ k

theorem ucrosscpeak'_def : ucrosscpeak' σ = ∑ k ∈ cpeakSet σ, ucrossAt' σ k := by rfl
theorem lcrosscdfall'_def : lcrosscdfall' σ = ∑ j ∈ cdfallSet σ, lcrossAt' σ j := by rfl
theorem lcrosscval'_def : lcrosscval' σ = ∑ j ∈ cvalSet σ, lcrossAt' σ j := by rfl
theorem ucrosscdrise'_def : ucrosscdrise' σ = ∑ k ∈ cdriseSet σ, ucrossAt' σ k := by rfl
theorem unestcpeak'_def : unestcpeak' σ = ∑ k ∈ cpeakSet σ, unestAt' σ k := by rfl
theorem lnestcdfall'_def : lnestcdfall' σ = ∑ j ∈ cdfallSet σ, lnestAt' σ j := by rfl
theorem lnestcval'_def : lnestcval' σ = ∑ j ∈ cvalSet σ, lnestAt' σ j := by rfl
theorem unestcdrise'_def : unestcdrise' σ = ∑ k ∈ cdriseSet σ, unestAt' σ k := by rfl

/-- Number of inversions `inv(σ) = #{(i, j) | i < j ∧ σ j < σ i}` (§3.3 Remark 2, L3730). -/
def invCount : ℕ :=
  (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card

theorem invCount_def :
    invCount σ = (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card := by
  rfl

/-- Exact equality between the 4-tuple crossing/nesting counts and the index-refined sums. -/
theorem card_ucrossQuadSet : (ucrossQuadSet σ).card = ucross σ := by
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun q : Fin N × Fin N × Fin N × Fin N ↦ q.2.1) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _), ucross]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  symm
  refine Finset.card_bij (fun i _ ↦ (i, j, σ i, σ j)) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [ucrossQuadSet, hi.1, hi.2.1, hi.2.2]
  · intro i₁ _ i₂ _ h
    exact congrArg Prod.fst h
  · rintro ⟨i, j', k, l⟩ hq
    simp only [ucrossQuadSet, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨⟨hij, hjk, hkl, rfl, rfl⟩, rfl⟩
    exact ⟨i, by simp [hij, hjk, hkl], rfl⟩

theorem card_lcrossQuadSet : (lcrossQuadSet σ).card = lcross σ := by
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun q : Fin N × Fin N × Fin N × Fin N ↦ q.2.2.1) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _), lcross]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  symm
  refine Finset.card_bij (fun l _ ↦ (σ k, σ l, k, l)) ?_ ?_ ?_
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    simp [lcrossQuadSet, hl.1, hl.2.1, hl.2.2]
  · intro l₁ _ l₂ _ h
    exact congrArg (fun q ↦ q.2.2.2) h
  · rintro ⟨i, j, k', l⟩ hq
    simp only [lcrossQuadSet, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨⟨hij, hjk, hkl, rfl, rfl⟩, rfl⟩
    exact ⟨l, by simp [hij, hjk, hkl], rfl⟩

theorem card_unestQuadSet : (unestQuadSet σ).card = unest σ := by
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun q : Fin N × Fin N × Fin N × Fin N ↦ q.2.1) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _), unest]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  symm
  refine Finset.card_bij (fun i _ ↦ (i, j, σ j, σ i)) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [unestQuadSet, hi.1, hi.2.1, hi.2.2]
  · intro i₁ _ i₂ _ h
    exact congrArg Prod.fst h
  · rintro ⟨i, j', k, l⟩ hq
    simp only [unestQuadSet, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨⟨hij, hjk, hkl, rfl, rfl⟩, rfl⟩
    exact ⟨i, by simp [hij, hjk, hkl], rfl⟩

theorem card_lnestQuadSet : (lnestQuadSet σ).card = lnest σ := by
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun q : Fin N × Fin N × Fin N × Fin N ↦ q.2.2.1) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _), lnest]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  symm
  refine Finset.card_bij (fun l _ ↦ (σ l, σ k, k, l)) ?_ ?_ ?_
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    simp [lnestQuadSet, hl.1, hl.2.1, hl.2.2]
  · intro l₁ _ l₂ _ h
    exact congrArg (fun q ↦ q.2.2.2) h
  · rintro ⟨i, j, k', l⟩ hq
    simp only [lnestQuadSet, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨⟨hij, hjk, hkl, rfl, rfl⟩, rfl⟩
    exact ⟨l, by simp [hij, hjk, hkl], rfl⟩

end PermStats

end

end Papers.arxiv_2212_07232
