module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, George E. Andrews,
   Cristina Ballantine, "Refinements of Beck-type partition identities", arXiv:2204.00105,
   https://arxiv.org/abs/2204.00105. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2204_00105.FranklinBeck
public import Papers.arxiv_2204_00105.PerimeterPartition
/-!
# Perimeter-Restricted Partition Identities, Fu--Tang Bijection, and Beck-Type Recurrences
Formalizes fixed-perimeter partition sets, bivariate generating series, the non-recursive Fu--Tang
bijection, Straub's Fibonacci enumeration theorem, combinatorial recurrences, Fibonacci convolution
formulas, and the fixed-perimeter Beck-type companion identity on `Nat.Partition`.
## Main declarations
- **Sets & totals**: `Nat.Partition.oddWithPerimeter`, `Nat.Partition.distinctWithPerimeter`,
  `Nat.Partition.sumOddWithPerimeterParts`, `Nat.Partition.sumDistinctWithPerimeterParts`,
  `Nat.Partition.oddExceptOneEvenWithPerimeter`,
  `Nat.Partition.distinctExceptOneRepeatedWithPerimeter`,
  `Nat.Partition.cardOddExceptOneEvenWithPerimeter`,
  `Nat.Partition.cardDistinctExceptOneRepeatedWithPerimeter`.
- **Series & Fu--Tang bijection**: `Nat.Partition.withPerimeterSize_five_examples`,
  `Nat.Partition.powerSeries_bivariate_withPerimeterSize_eq`, `Nat.Partition.isDistinctInterior`,
  `Nat.Partition.isOddInterior`, `Nat.Partition.fuTangInterior`, `Nat.Partition.fuTangInteriorInv`,
  `Nat.Partition.fuTangEquiv`, `Nat.Partition.card_distinctWithPerimeter_eq_card_oddWithPerimeter`,
  `Nat.Partition.card_distinctWithPerimeter_eq_fib`, `Nat.Partition.card_oddWithPerimeter_eq_fib`.
- **Recurrences, convolutions & Beck identity**: `Nat.Partition.sumOddWithPerimeterParts_rec`,
  `Nat.Partition.sumDistinctWithPerimeterParts_rec`,
  `Nat.Partition.cardOddExceptOneEvenWithPerimeter_rec`,
  `Nat.Partition.cardDistinctExceptOneRepeatedWithPerimeter_rec`,
  `Nat.Partition.sumOddWithPerimeterParts_eq_fib_add_sum`,
  `Nat.Partition.sumDistinctWithPerimeterParts_eq_fib_add_sum`,
  `Nat.Partition.cardOddExceptOneEvenWithPerimeter_eq_sum`,
  `Nat.Partition.cardDistinctExceptOneRepeatedWithPerimeter_eq_sum`,
  `Nat.Partition.cardOddExceptOneEvenWithPerimeter_eq_cardDistinctExceptOneRepeatedWithPerimeter`,
  `Nat.Partition.sumDistinctWithPerimeterParts_le_sumOddWithPerimeterParts`,
  `Nat.Partition.cardOddExceptOneEvenWithPerimeter_pred_le`,
  `Nat.Partition.cardDistinctExceptOneRepeatedWithPerimeter_pred_le`,
  `Nat.Partition.sumOddWithPerimeterParts_sub_eq_nat`,
  `Nat.Partition.sumOddWithPerimeterParts_sub_eq`, `Nat.Partition.oddExceptOneEvenWithOneEquiv`,
  `Nat.Partition.sumOddWithPerimeterParts_sub_eq_card_not_one_nat`,
  `Nat.Partition.sumOddWithPerimeterParts_sub_eq_card_not_one`,
  `Nat.Partition.perimeter_beck_sequence_examples`.
## Source correspondence

Source: `main.tex` (Amdeberhan--Andrews--Ballantine):
- Sec. 1 `\label{euler}` [Straub] (98): `card_distinctWithPerimeter_eq_card_oddWithPerimeter`,
  `card_distinctWithPerimeter_eq_fib`, `card_oddWithPerimeter_eq_fib`.
- Sec. 1 (105--106) & Ex. 1 (107--114): `oddWithPerimeter`, `distinctWithPerimeter`,
  `sumOddWithPerimeterParts`, `sumDistinctWithPerimeterParts`, `oddExceptOneEvenWithPerimeter`,
  `distinctExceptOneRepeatedWithPerimeter`, `cardOddExceptOneEvenWithPerimeter`,
  `cardDistinctExceptOneRepeatedWithPerimeter`, `perimeter_beck_sequence_examples`.
- Sec. 1 `\label{T5}` (`\label{r1}`--`\label{r4}`, 137--144) & Sec. 5 (322--404):
  `sumOddWithPerimeterParts_rec`, `sumDistinctWithPerimeterParts_rec`,
  `cardOddExceptOneEvenWithPerimeter_rec`, `cardDistinctExceptOneRepeatedWithPerimeter_rec`.
- Sec. 1 `\label{Cfib}` (151--158), Remark (167), & `\label{g-h}` (164):
  `sumOddWithPerimeterParts_eq_fib_add_sum`, `sumDistinctWithPerimeterParts_eq_fib_add_sum`,
  `cardOddExceptOneEvenWithPerimeter_eq_sum`, `cardDistinctExceptOneRepeatedWithPerimeter_eq_sum`,
  `cardOddExceptOneEvenWithPerimeter_eq_cardDistinctExceptOneRepeatedWithPerimeter`,
  `sumOddWithPerimeterParts_sub_eq_nat`, `sumOddWithPerimeterParts_sub_eq`,
  `oddExceptOneEvenWithOneEquiv`, `sumOddWithPerimeterParts_sub_eq_card_not_one_nat`,
  `sumOddWithPerimeterParts_sub_eq_card_not_one`.
- Sec. 2 Ex. 2 (184--185), unlabelled Theorem (190--191), & Fu--Tang (202--215):
  `withPerimeterSize_five_examples`, `powerSeries_bivariate_withPerimeterSize_eq`,
  `isDistinctInterior`, `isOddInterior`, `fuTangInterior`, `fuTangInteriorInv`, `fuTangEquiv`.
-/

@[expose] public section

namespace Papers.arxiv_2204_00105

namespace Nat.Partition

open _root_.Nat.Partition
open Finset

/-! ### Section 1: Fixed-Perimeter Partition Sets and Part-Count Totals -/

/-- Positive partitions with perimeter `M` whose parts are all odd. -/
def oddWithPerimeter (M : ℕ) : Finset (Σ n : ℕ, n.Partition) :=
  (withPerimeter M).filter fun p ↦ p.2 ∈ odds p.1
/-- Definitional unfolding of `Nat.Partition.oddWithPerimeter`. -/
theorem oddWithPerimeter_def (M : ℕ) :
    oddWithPerimeter M = (withPerimeter M).filter fun p ↦ p.2 ∈ odds p.1 := rfl
@[simp] theorem oddWithPerimeter_zero : oddWithPerimeter 0 = ∅ := by simp [oddWithPerimeter_def]
/-- Membership characterization for `Nat.Partition.oddWithPerimeter`. -/
@[simp, grind =] theorem mem_oddWithPerimeter {M : ℕ} {p : Σ n : ℕ, n.Partition} :
    p ∈ oddWithPerimeter M ↔ p ∈ withPerimeter M ∧ ∀ a ∈ p.2.parts, Odd a := by
  simp [oddWithPerimeter_def, odds, restricted, Nat.not_even_iff_odd]

/-- Positive partitions with perimeter `M` whose parts are pairwise distinct. -/
def distinctWithPerimeter (M : ℕ) : Finset (Σ n : ℕ, n.Partition) :=
  (withPerimeter M).filter fun p ↦ p.2 ∈ distincts p.1
/-- Definitional unfolding of `Nat.Partition.distinctWithPerimeter`. -/
theorem distinctWithPerimeter_def (M : ℕ) :
    distinctWithPerimeter M = (withPerimeter M).filter fun p ↦ p.2 ∈ distincts p.1 := rfl
@[simp] theorem distinctWithPerimeter_zero :
    distinctWithPerimeter 0 = ∅ := by simp [distinctWithPerimeter_def]
/-- Membership characterization for `Nat.Partition.distinctWithPerimeter`. -/
@[simp, grind =] theorem mem_distinctWithPerimeter {M : ℕ} {p : Σ n : ℕ, n.Partition} :
    p ∈ distinctWithPerimeter M ↔ p ∈ withPerimeter M ∧ p.2.parts.Nodup := by
  simp [distinctWithPerimeter_def, distincts]

/-- Total number of parts in all odd-part partitions with perimeter `M`. -/
def sumOddWithPerimeterParts (M : ℕ) : ℕ := ∑ p ∈ oddWithPerimeter M, p.2.parts.card
/-- Definitional unfolding of `Nat.Partition.sumOddWithPerimeterParts`. -/
theorem sumOddWithPerimeterParts_def (M : ℕ) :
    sumOddWithPerimeterParts M = ∑ p ∈ oddWithPerimeter M, p.2.parts.card := rfl
@[simp] theorem sumOddWithPerimeterParts_zero :
    sumOddWithPerimeterParts 0 = 0 := by simp [sumOddWithPerimeterParts_def]

/-- Total number of parts in all distinct-part partitions with perimeter `M`. -/
def sumDistinctWithPerimeterParts (M : ℕ) : ℕ :=
  ∑ p ∈ distinctWithPerimeter M, p.2.parts.card
/-- Definitional unfolding of `Nat.Partition.sumDistinctWithPerimeterParts`. -/
theorem sumDistinctWithPerimeterParts_def (M : ℕ) :
    sumDistinctWithPerimeterParts M = ∑ p ∈ distinctWithPerimeter M, p.2.parts.card := rfl
@[simp] theorem sumDistinctWithPerimeterParts_zero :
    sumDistinctWithPerimeterParts 0 = 0 := by simp [sumDistinctWithPerimeterParts_def]

/-- Positive partitions with perimeter `M` having a unique even part size. -/
def oddExceptOneEvenWithPerimeter (M : ℕ) : Finset (Σ n : ℕ, n.Partition) :=
  (withPerimeter M).filter fun p ↦ p.2 ∈ divPartFinset p.1 2 1
/-- Definitional unfolding of `Nat.Partition.oddExceptOneEvenWithPerimeter`. -/
theorem oddExceptOneEvenWithPerimeter_def (M : ℕ) :
    oddExceptOneEvenWithPerimeter M =
      (withPerimeter M).filter fun p ↦ p.2 ∈ divPartFinset p.1 2 1 := rfl
@[simp] theorem oddExceptOneEvenWithPerimeter_zero :
    oddExceptOneEvenWithPerimeter 0 = ∅ := by simp [oddExceptOneEvenWithPerimeter_def]
/-- Membership characterization for `Nat.Partition.oddExceptOneEvenWithPerimeter`. -/
@[simp, grind =] theorem mem_oddExceptOneEvenWithPerimeter {M : ℕ} {p : Σ n : ℕ, n.Partition} :
    p ∈ oddExceptOneEvenWithPerimeter M ↔
      p ∈ withPerimeter M ∧ (p.2.parts.toFinset.filter (2 ∣ ·)).card = 1 := by
  simp [oddExceptOneEvenWithPerimeter_def]

/-- Positive partitions with perimeter `M` having a unique repeated part size. -/
def distinctExceptOneRepeatedWithPerimeter (M : ℕ) : Finset (Σ n : ℕ, n.Partition) :=
  (withPerimeter M).filter fun p ↦ p.2 ∈ repeatedPartFinset p.1 2 1
/-- Definitional unfolding of `Nat.Partition.distinctExceptOneRepeatedWithPerimeter`. -/
theorem distinctExceptOneRepeatedWithPerimeter_def (M : ℕ) :
    distinctExceptOneRepeatedWithPerimeter M =
      (withPerimeter M).filter fun p ↦ p.2 ∈ repeatedPartFinset p.1 2 1 := rfl
@[simp] theorem distinctExceptOneRepeatedWithPerimeter_zero :
    distinctExceptOneRepeatedWithPerimeter 0 = ∅ := by
  simp [distinctExceptOneRepeatedWithPerimeter_def]
/-- Membership characterization for `Nat.Partition.distinctExceptOneRepeatedWithPerimeter`. -/
@[simp, grind =] theorem mem_distinctExceptOneRepeatedWithPerimeter {M : ℕ}
    {p : Σ n : ℕ, n.Partition} : p ∈ distinctExceptOneRepeatedWithPerimeter M ↔
      p ∈ withPerimeter M ∧
        (p.2.parts.toFinset.filter fun a ↦ 2 ≤ p.2.parts.count a).card = 1 := by
  simp [distinctExceptOneRepeatedWithPerimeter_def]

/-- Number of positive partitions with perimeter `M` having a unique even part size. -/
def cardOddExceptOneEvenWithPerimeter (M : ℕ) : ℕ := #(oddExceptOneEvenWithPerimeter M)
/-- Definitional unfolding of `Nat.Partition.cardOddExceptOneEvenWithPerimeter`. -/
theorem cardOddExceptOneEvenWithPerimeter_def (M : ℕ) :
    cardOddExceptOneEvenWithPerimeter M = #(oddExceptOneEvenWithPerimeter M) := rfl
@[simp] theorem cardOddExceptOneEvenWithPerimeter_zero :
    cardOddExceptOneEvenWithPerimeter 0 = 0 := by simp [cardOddExceptOneEvenWithPerimeter_def]

/-- Number of positive partitions with perimeter `M` having a unique repeated part size. -/
def cardDistinctExceptOneRepeatedWithPerimeter (M : ℕ) : ℕ :=
  #(distinctExceptOneRepeatedWithPerimeter M)
/-- Definitional unfolding of `Nat.Partition.cardDistinctExceptOneRepeatedWithPerimeter`. -/
theorem cardDistinctExceptOneRepeatedWithPerimeter_def (M : ℕ) :
    cardDistinctExceptOneRepeatedWithPerimeter M =
      #(distinctExceptOneRepeatedWithPerimeter M) := rfl
@[simp] theorem cardDistinctExceptOneRepeatedWithPerimeter_zero :
    cardDistinctExceptOneRepeatedWithPerimeter 0 = 0 := by
  simp [cardDistinctExceptOneRepeatedWithPerimeter_def]

/-! ### Border-Bit Utilities and Interior Words -/

private lemma parts_eq_partsOfBitsFrom_borderBits {M : ℕ} {p : Σ n : ℕ, n.Partition}
    (hp : p ∈ withPerimeter M) : p.2.parts = ↑(partsOfBitsFrom 0 (borderBits p.2)) := by
  have hleft := congrArg (fun x : withPerimeter M ↦ x.1.2.parts)
    ((withPerimeterEquivBorderBits M).left_inv ⟨p, hp⟩)
  simpa using hleft.symm

/-- Border-bit string of `(withPerimeterEquivBorderBits M).symm l`. -/
theorem borderBits_symm_withPerimeterEquivBorderBits (M : ℕ) (l : borderBitStrings M) :
    borderBits ((withPerimeterEquivBorderBits M).symm l).1.2 = l.1 := by
  have hr : ((withPerimeterEquivBorderBits M ((withPerimeterEquivBorderBits M).symm l) :
      borderBitStrings M) : List Bool) = l.1 :=
    congrArg (fun x : borderBitStrings M ↦ (x : List Bool))
      ((withPerimeterEquivBorderBits M).apply_symm_apply l)
  rwa [withPerimeterEquivBorderBits_apply_coe] at hr

private lemma partsOfBitsFrom_add (x y : ℕ) (bs : List Bool) :
    partsOfBitsFrom (x + y) bs = (partsOfBitsFrom x bs).map (· + y) := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [show x + y + 1 = (x + 1) + y by omega, ih]

/-- Any `mid : List Bool` of length `M - 1` (`1 ≤ M`) wraps into `borderBitStrings M`. -/
theorem mem_borderBitStrings_of_length {M : ℕ} (hM : 1 ≤ M) {mid : List Bool}
    (hlen : mid.length = M - 1) : true :: mid ++ [false] ∈ borderBitStrings M := by
  rw [mem_borderBitStrings]; refine ⟨by simp [hlen]; omega, rfl, ?_⟩
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl

/-- Border-bit decomposition `p.2.borderBits = true :: p.2.borderBits.tail.dropLast ++ [false]`. -/
theorem borderBits_eq_cons_tail_dropLast {M : ℕ} {p : Σ n : ℕ, n.Partition}
    (hp : p ∈ withPerimeter M) :
    borderBits p.2 = true :: (borderBits p.2).tail.dropLast ++ [false] ∧
      (borderBits p.2).tail.dropLast.length = M - 1 := by
  have hl := mem_borderBitStrings.mp (withPerimeterEquivBorderBits M ⟨p, hp⟩).2
  rw [withPerimeterEquivBorderBits_apply_coe] at hl
  cases hbs : borderBits p.2 with
  | nil => simp [hbs] at hl
  | cons a t =>
    rw [hbs] at hl; have ha : a = true := by simpa using hl.2.1
    subst ha
    have ht_ne : t ≠ [] := fun ht ↦ by subst ht; simp at hl
    have hlast_t : t.getLast? = some false := by
      cases htl : t.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp htl) ht_ne
      | some c => have h22 := hl.2.2; rw [List.getLast?_cons, htl] at h22; simpa using h22
    have hdrop : t.dropLast ++ [false] = t :=
      List.dropLast_append_getLast? false (Option.mem_def.mpr hlast_t)
    have hlen : t.dropLast.length = M - 1 := by
      have h1 := congrArg List.length hdrop
      simp only [List.length_append, List.length_singleton] at h1
      have h2 := hl.1; simp only [List.length_cons] at h2; omega
    exact ⟨by simp [hdrop], by simpa using hlen⟩

/-- Every positive partition `p` with perimeter `M` has border bit string `true :: mid ++ [false]`
with `mid.length = M - 1`. -/
theorem borderBits_eq_cons_append_of_mem_withPerimeter {M : ℕ} {p : Σ n : ℕ, n.Partition}
    (hp : p ∈ withPerimeter M) :
    ∃ mid : List Bool, mid.length = M - 1 ∧ borderBits p.2 = true :: mid ++ [false] :=
  ⟨_, (borderBits_eq_cons_tail_dropLast hp).2, (borderBits_eq_cons_tail_dropLast hp).1⟩

private def bitWordsList : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (bitWordsList n).map (true :: ·) ++ (bitWordsList n).map (false :: ·)

private lemma mem_bitWordsList {n : ℕ} {l : List Bool} : l ∈ bitWordsList n ↔ l.length = n := by
  induction n generalizing l with
  | zero => simp [bitWordsList, List.length_eq_zero_iff]
  | succ n ih =>
    simp only [bitWordsList, List.mem_append, List.mem_map]
    exact ⟨by rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) <;> simp [ih.mp hr],
      fun h ↦ by cases l with | nil => simp at h | cons b r =>
        cases b <;> [exact Or.inr ⟨r, ih.mpr (by simpa using h), rfl⟩;
          exact Or.inl ⟨r, ih.mpr (by simpa using h), rfl⟩]⟩

private lemma nodup_bitWordsList (n : ℕ) : (bitWordsList n).Nodup := by
  induction n with
  | zero => simp [bitWordsList]
  | succ n ih =>
    rw [bitWordsList, List.nodup_append]
    refine ⟨ih.map (fun _ _ h ↦ (List.cons.inj h).2),
      ih.map (fun _ _ h ↦ (List.cons.inj h).2), fun x hx y hy heq ↦ ?_⟩
    simp only [List.mem_map] at hx hy; obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, rfl⟩ := hy; cases heq

private def interiorWords (L : ℕ) : Finset (List Bool) := (bitWordsList L).toFinset
private lemma mem_interiorWords {L : ℕ} {mid : List Bool} :
    mid ∈ interiorWords L ↔ mid.length = L := by
  rw [interiorWords, List.mem_toFinset, mem_bitWordsList]
private lemma interiorWords_zero : interiorWords 0 = {[]} := by simp [interiorWords, bitWordsList]
private lemma interiorWords_one : interiorWords 1 = {[true], [false]} := by
  ext m; simp [interiorWords, bitWordsList, or_comm]

private lemma sum_filter_eq_of_iff {α : Type*} (s : Finset α) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ x ∈ s, P x ↔ Q x) (f : α → ℕ) :
    ∑ x ∈ s.filter P, f x = ∑ x ∈ s.filter Q, f x :=
  Finset.sum_congr (by ext x; simp only [Finset.mem_filter]; exact and_congr_right (h x))
    fun _ _ ↦ rfl

private lemma card_filter_eq_of_iff {α : Type*} (s : Finset α) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ x ∈ s, P x ↔ Q x) : #(s.filter P) = #(s.filter Q) :=
  congrArg Finset.card (by ext x; simp only [Finset.mem_filter]; exact and_congr_right (h x))

private lemma sum_interiorWords_succ {L : ℕ} (P : List Bool → Prop) [DecidablePred P]
    (f : List Bool → ℕ) :
    ∑ mid ∈ (interiorWords (L + 1)).filter P, f mid =
      (∑ rest ∈ (interiorWords L).filter (fun r ↦ P (true :: r)), f (true :: rest)) +
        ∑ rest ∈ (interiorWords L).filter (fun r ↦ P (false :: r)), f (false :: rest) := by
  classical
  have hdisj : ((interiorWords (L + 1)).filter P) =
      ((interiorWords L).filter (fun r ↦ P (true :: r))).image (true :: ·) ∪
        ((interiorWords L).filter (fun r ↦ P (false :: r))).image (false :: ·) := by
    ext mid; simp only [Finset.mem_filter, mem_interiorWords, Finset.mem_union, Finset.mem_image]
    exact ⟨fun ⟨hlen, hP⟩ ↦ by cases mid with | nil => simp at hlen | cons b r =>
        cases b <;> [exact Or.inr ⟨r, ⟨by simpa using hlen, hP⟩, rfl⟩;
          exact Or.inl ⟨r, ⟨by simpa using hlen, hP⟩, rfl⟩],
      by rintro (⟨r, ⟨hr, hP⟩, rfl⟩ | ⟨r, ⟨hr, hP⟩, rfl⟩) <;> simp [hr, hP]⟩
  have hd : Disjoint (((interiorWords L).filter (fun r ↦ P (true :: r))).image (true :: ·))
      (((interiorWords L).filter (fun r ↦ P (false :: r))).image (false :: ·)) := by
    rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_image] at hx hy
    obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, h⟩ := hy; cases h
  rw [hdisj, Finset.sum_union hd, Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2),
    Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)]

private lemma card_interiorWords_succ {L : ℕ} (P : List Bool → Prop) [DecidablePred P] :
    #((interiorWords (L + 1)).filter P) =
      #((interiorWords L).filter fun r ↦ P (true :: r)) +
        #((interiorWords L).filter fun r ↦ P (false :: r)) := by
  simpa using sum_interiorWords_succ P (fun _ ↦ 1)

private lemma sum_withPerimeter_filter_eq_interior {M : ℕ} (hM : 1 ≤ M)
    (P : (Σ n : ℕ, n.Partition) → Prop) [DecidablePred P]
    (Q : List Bool → Prop) [DecidablePred Q]
    (w : (Σ n : ℕ, n.Partition) → ℕ) (v : List Bool → ℕ)
    (hPQ : ∀ p ∈ withPerimeter M, ∀ mid, borderBits p.2 = true :: mid ++ [false] → (P p ↔ Q mid))
    (hwv : ∀ p ∈ withPerimeter M, ∀ mid, borderBits p.2 = true :: mid ++ [false] → w p = v mid) :
    ∑ p ∈ (withPerimeter M).filter P, w p = ∑ mid ∈ (interiorWords (M - 1)).filter Q, v mid := by
  refine Finset.sum_bij (fun p _ ↦ (borderBits p.2).tail.dropLast) ?_ ?_ ?_ ?_
  · intro p hp; rw [Finset.mem_filter] at hp; have hdec := borderBits_eq_cons_tail_dropLast hp.1
    exact Finset.mem_filter.mpr ⟨mem_interiorWords.mpr hdec.2, (hPQ p hp.1 _ hdec.1).mp hp.2⟩
  · intro p₁ hp₁ p₂ hp₂ heq; rw [Finset.mem_filter] at hp₁ hp₂
    have hbits : borderBits p₁.2 = borderBits p₂.2 := by
      rw [(borderBits_eq_cons_tail_dropLast hp₁.1).1,
        (borderBits_eq_cons_tail_dropLast hp₂.1).1, heq]
    have h1 := parts_eq_partsOfBitsFrom_borderBits hp₁.1
    have h2 := parts_eq_partsOfBitsFrom_borderBits hp₂.1
    have hsum : p₁.1 = p₂.1 := by rw [← p₁.2.parts_sum, ← p₂.2.parts_sum, h1, h2, hbits]
    rcases p₁ with ⟨n₁, q₁⟩; rcases p₂ with ⟨n₂, q₂⟩
    dsimp only at hsum h1 h2 hbits; subst hsum; congr 1
    exact _root_.Nat.Partition.ext (by rw [h1, h2, hbits])
  · intro mid hmid; rw [Finset.mem_filter, mem_interiorWords] at hmid
    let l : borderBitStrings M := ⟨true :: mid ++ [false], mem_borderBitStrings_of_length hM hmid.1⟩
    let p := (withPerimeterEquivBorderBits M).symm l
    have hp_bits : borderBits p.1.2 = true :: mid ++ [false] :=
      borderBits_symm_withPerimeterEquivBorderBits M l
    refine ⟨p.1, Finset.mem_filter.mpr ⟨p.2, (hPQ p.1 p.2 mid hp_bits).mpr hmid.2⟩, ?_⟩
    rw [hp_bits]; simp
  · intro p hp; rw [Finset.mem_filter] at hp
    exact hwv p hp.1 _ (borderBits_eq_cons_tail_dropLast hp.1).1

private lemma card_withPerimeter_filter_eq_interior {M : ℕ} (hM : 1 ≤ M)
    (P : (Σ n : ℕ, n.Partition) → Prop) [DecidablePred P]
    (Q : List Bool → Prop) [DecidablePred Q]
    (hPQ : ∀ p ∈ withPerimeter M, ∀ mid, borderBits p.2 = true :: mid ++ [false] → (P p ↔ Q mid)) :
    #((withPerimeter M).filter P) = #((interiorWords (M - 1)).filter Q) := by
  rw [Finset.card_eq_sum_ones,
    sum_withPerimeter_filter_eq_interior hM P Q _ _ hPQ (fun _ _ _ _ ↦ rfl),
    ← Finset.card_eq_sum_ones]

/-! ### Section 2: Examples and Bivariate Power-Series Identity -/

private lemma card_withPerimeterSize_eq_countP (n M : ℕ) (hn : 0 < n) (hM : 1 ≤ M) :
    #(withPerimeterSize n M) =
      (bitWordsList (M - 1)).countP
        fun mid ↦ decide ((partsOfBitsFrom 1 (mid ++ [false])).sum = n) := by
  rw [List.countP_eq_length_filter, ← ((nodup_bitWordsList (M - 1)).filter _).dedup,
    ← List.card_toFinset]
  have hto : ((bitWordsList (M - 1)).filter
      fun mid ↦ decide ((partsOfBitsFrom 1 (mid ++ [false])).sum = n)).toFinset =
      (interiorWords (M - 1)).filter
        fun mid ↦ (partsOfBitsFrom 1 (mid ++ [false])).sum = n := by ext mid; simp [interiorWords]
  rw [hto, ← card_withPerimeter_filter_eq_interior hM (fun p ↦ p.1 = n) _
    fun p hp mid hbits ↦ by
      have hp' := parts_eq_partsOfBitsFrom_borderBits hp
      rw [hbits, List.cons_append, partsOfBitsFrom_cons_true] at hp'
      rw [← p.2.parts_sum, hp', Multiset.sum_coe]]
  refine Finset.card_bij (fun p _ ↦ ⟨n, p⟩) ?_ (fun _ _ _ _ h ↦ by simpa using h) ?_
  · intro p hp; exact Finset.mem_filter.mpr
      ⟨mem_withPerimeter.mpr ⟨hn, (mem_withPerimeterSize.mp (Finset.mem_coe.mp hp)).2⟩, rfl⟩
  · rintro ⟨m, p⟩ hp; simp only [Finset.mem_filter, mem_withPerimeter] at hp
    rcases hp with ⟨⟨_, hperim⟩, rfl⟩
    exact ⟨p, Finset.mem_coe.mpr (mem_withPerimeterSize.mpr ⟨hn, hperim⟩), rfl⟩

/-- Size counts for partitions of perimeter `5`: `5, 3, 4, 3, 1` for `n = 5, 6, 7, 8, 9`, `0` for
`n ≥ 10`, and `16` in total. -/
theorem withPerimeterSize_five_examples :
    #(withPerimeterSize 5 5) = 5 ∧ #(withPerimeterSize 6 5) = 3 ∧
      #(withPerimeterSize 7 5) = 4 ∧ #(withPerimeterSize 8 5) = 3 ∧
      #(withPerimeterSize 9 5) = 1 ∧ (∀ n ≥ 10, #(withPerimeterSize n 5) = 0) ∧
      #(withPerimeter 5) = 16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun n hn ↦ ?_, ?_⟩
  · rw [card_withPerimeterSize_eq_countP 5 5 (by decide) (by decide)]; decide
  · rw [card_withPerimeterSize_eq_countP 6 5 (by decide) (by decide)]; decide
  · rw [card_withPerimeterSize_eq_countP 7 5 (by decide) (by decide)]; decide
  · rw [card_withPerimeterSize_eq_countP 8 5 (by decide) (by decide)]; decide
  · rw [card_withPerimeterSize_eq_countP 9 5 (by decide) (by decide)]; decide
  · rw [withPerimeterSize_eq_empty_of_sq_add_one_div_four_lt (by omega), Finset.card_empty]
  · rw [card_withPerimeter (by decide)]; norm_num

/-- **Bivariate generating series for fixed-perimeter partitions**: over any semiring `R`, the
double formal power series enumerating `withPerimeterSize n M` equals the $q$-binomial sum series
in `PowerSeries (PowerSeries R)`. -/
theorem powerSeries_bivariate_withPerimeterSize_eq (R : Type*) [Semiring R] :
    PowerSeries.mk (fun M : ℕ ↦ PowerSeries.mk (fun n : ℕ ↦ (#(withPerimeterSize n M) : R))) =
      PowerSeries.mk (fun M : ℕ ↦ PowerSeries.X ^ M *
        ∑ j ∈ Finset.range M, (_root_.QAnalogue.polyQBinom R (M - 1) j).toPowerSeries) := by
  refine congrArg PowerSeries.mk (funext fun M ↦ ?_)
  have hpoly := congrArg (Polynomial.coeToPowerSeries.ringHom (R := R))
    (sum_Iic_card_withPerimeterSize_mul_X_pow R M)
  have hlhs : Polynomial.coeToPowerSeries.ringHom (∑ m ∈ Finset.Iic (M * M),
      Polynomial.C (#(withPerimeterSize m M) : R) * Polynomial.X ^ m) =
      PowerSeries.mk (fun n : ℕ ↦ (#(withPerimeterSize n M) : R)) := by
    ext n; simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, PowerSeries.coeff_mk,
      eq_comm (a := n), Finset.sum_ite_eq', Finset.mem_Iic]
    split_ifs with hn
    · rfl
    · have hemp : withPerimeterSize n M = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
        have := le_mul_self_of_perimeter (mem_withPerimeterSize.mp hp).2; omega
      rw [hemp, Finset.card_empty, Nat.cast_zero]
  have hrhs : Polynomial.coeToPowerSeries.ringHom
      (Polynomial.X ^ M * ∑ j ∈ Finset.range M, _root_.QAnalogue.polyQBinom R (M - 1) j) =
      PowerSeries.X ^ M *
        ∑ j ∈ Finset.range M, (_root_.QAnalogue.polyQBinom R (M - 1) j).toPowerSeries := by
    simp only [map_mul, map_pow, map_sum, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_X]
  exact hlhs.symm.trans (hpoly.trans hrhs)

/-! ### Border-Bit Characterizations, Fu--Tang Bijection, and Straub's Theorem -/

/-- Decider for valid interior words of distinct-part partitions. -/
def isDistinctInterior : List Bool → Bool
  | [] => true | true :: r => isDistinctInterior r
  | false :: true :: r => isDistinctInterior r | false :: _ => false
@[simp] theorem isDistinctInterior_nil : isDistinctInterior [] = true := rfl
@[simp] theorem isDistinctInterior_cons_true (r : List Bool) :
    isDistinctInterior (true :: r) = isDistinctInterior r := rfl
@[simp] theorem isDistinctInterior_cons_false_true (r : List Bool) :
    isDistinctInterior (false :: true :: r) = isDistinctInterior r := rfl
@[simp] theorem isDistinctInterior_singleton_false : isDistinctInterior [false] = false := rfl
@[simp] theorem isDistinctInterior_cons_false_false (r : List Bool) :
    isDistinctInterior (false :: false :: r) = false := rfl

/-- Decider for valid interior words of odd-part partitions. -/
def isOddInterior : List Bool → Bool
  | [] => true | false :: r => isOddInterior r
  | true :: true :: r => isOddInterior r | true :: _ => false
@[simp] theorem isOddInterior_nil : isOddInterior [] = true := rfl
@[simp] theorem isOddInterior_cons_false (r : List Bool) :
    isOddInterior (false :: r) = isOddInterior r := rfl
@[simp] theorem isOddInterior_cons_true_true (r : List Bool) :
    isOddInterior (true :: true :: r) = isOddInterior r := rfl
@[simp] theorem isOddInterior_singleton_true : isOddInterior [true] = false := rfl
@[simp] theorem isOddInterior_cons_true_false (r : List Bool) :
    isOddInterior (true :: false :: r) = false := rfl

/-- Recursive Fu--Tang interior bijection from distinct-part to odd-part interior words. -/
def fuTangInterior : List Bool → List Bool
  | [] => [] | true :: r => false :: fuTangInterior r
  | false :: true :: r => true :: true :: fuTangInterior r | false :: r => false :: r
@[simp] theorem fuTangInterior_nil : fuTangInterior [] = [] := rfl
@[simp] theorem fuTangInterior_cons_true (r : List Bool) :
    fuTangInterior (true :: r) = false :: fuTangInterior r := rfl
@[simp] theorem fuTangInterior_cons_false_true (r : List Bool) :
    fuTangInterior (false :: true :: r) = true :: true :: fuTangInterior r := rfl

/-- Inverse of `Nat.Partition.fuTangInterior`. -/
def fuTangInteriorInv : List Bool → List Bool
  | [] => [] | false :: r => true :: fuTangInteriorInv r
  | true :: true :: r => false :: true :: fuTangInteriorInv r | true :: r => true :: r
@[simp] theorem fuTangInteriorInv_nil : fuTangInteriorInv [] = [] := rfl
@[simp] theorem fuTangInteriorInv_cons_false (r : List Bool) :
    fuTangInteriorInv (false :: r) = true :: fuTangInteriorInv r := rfl
@[simp] theorem fuTangInteriorInv_cons_true_true (r : List Bool) :
    fuTangInteriorInv (true :: true :: r) = false :: true :: fuTangInteriorInv r := rfl

private lemma nodup_partsOfBitsFrom_iff_no_adj_false (x : ℕ) (bs : List Bool) :
    (partsOfBitsFrom x bs).Nodup ↔
      ∀ i (hi : i + 1 < bs.length), ¬ (bs[i] = false ∧ bs[i + 1] = false) := by
  induction bs using List.twoStepInduction generalizing x with
  | nil => simp
  | singleton b => cases b <;> simp
  | cons_cons a b rest ih1 ih2 =>
    cases a with
    | false =>
      cases b with
      | false =>
        simp only [partsOfBitsFrom_cons_false, List.nodup_cons, List.mem_cons, true_or,
          not_true_eq_false, false_and, false_iff, not_forall, not_not]
        exact ⟨0, by simp, rfl, rfl⟩
      | true =>
        have hge : x ∉ partsOfBitsFrom (x + 1) rest := fun h ↦ by
          have := mem_partsOfBitsFrom_ge h; omega
        simp only [partsOfBitsFrom_cons_false, partsOfBitsFrom_cons_true, List.nodup_cons, hge,
          not_false_eq_true, true_and, ih1 (x + 1)]
        refine ⟨fun h i hi ↦ ?_,
          fun h i hi ↦ h (i + 2) (by simp only [List.length_cons] at hi ⊢; omega)⟩
        rcases i with _ | _ | i
        · simp
        · exact fun ⟨h1, _⟩ ↦ by simp at h1
        · exact h i (by simp only [List.length_cons] at hi ⊢; omega)
    | true =>
      rw [partsOfBitsFrom_cons_true, ih2 b (x + 1)]
      refine ⟨fun h i hi ↦ ?_,
        fun h i hi ↦ h (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)⟩
      rcases i with _ | i
      · exact fun ⟨h1, _⟩ ↦ by simp at h1
      · exact h i (by simp only [List.length_cons] at hi ⊢; omega)

private lemma forall_odd_partsOfBitsFrom_iff (x : ℕ) (bs : List Bool) :
    (∀ a ∈ partsOfBitsFrom x bs, Odd a) ↔
      ∀ pfx, pfx <+: bs → pfx.getLast? = some false → Odd (x + pfx.count true) := by
  induction bs generalizing x with
  | nil => simp
  | cons b bs ih =>
    cases b with
    | true =>
      rw [partsOfBitsFrom_cons_true, ih (x + 1)]
      refine ⟨fun h pfx hpfx hlast ↦ ?_, fun h pfx hpfx hlast ↦ ?_⟩
      · cases pfx with | nil => simp at hlast | cons _ pfx' =>
        obtain ⟨rfl, hpfx'⟩ := List.cons_prefix_cons.mp hpfx
        cases pfx' with | nil => simp at hlast | cons d pfx'' =>
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            h (d :: pfx'') hpfx' (by simpa using hlast)
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          h (true :: pfx) (List.cons_prefix_cons.mpr ⟨rfl, hpfx⟩) (by cases pfx <;> simp_all)
    | false =>
      rw [partsOfBitsFrom_cons_false, List.forall_mem_cons, ih x]
      refine ⟨fun ⟨hx, hrest⟩ pfx hpfx hlast ↦ ?_,
        fun h ↦ ⟨by simpa using h [false] (by simp) rfl, fun pfx hpfx hlast ↦ by
          simpa using h (false :: pfx) (List.cons_prefix_cons.mpr ⟨rfl, hpfx⟩)
            (by cases pfx <;> simp_all)⟩⟩
      cases pfx with
      | nil => simp at hlast
      | cons _ pfx' =>
        obtain ⟨rfl, hpfx'⟩ := List.cons_prefix_cons.mp hpfx
        cases pfx' with
        | nil => simpa using hx
        | cons d pfx'' => simpa using hrest (d :: pfx'') hpfx' (by simpa using hlast)

private lemma nodup_partsOfBitsFrom_append_false_iff (x : ℕ) (mid : List Bool) :
    (partsOfBitsFrom x (mid ++ [false])).Nodup ↔ isDistinctInterior mid = true := by
  induction mid using List.twoStepInduction generalizing x with
  | nil => simp
  | singleton b => cases b <;> simp
  | cons_cons a b rest ih1 ih2 =>
    cases a <;> cases b
    · simp
    · have hge : x ∉ partsOfBitsFrom (x + 1) (rest ++ [false]) := fun h ↦ by
        have := mem_partsOfBitsFrom_ge h; omega
      simp [hge, ih1 (x + 1)]
    · rw [List.cons_append, partsOfBitsFrom_cons_true, isDistinctInterior_cons_true]
      exact ih2 false (x + 1)
    · rw [List.cons_append, partsOfBitsFrom_cons_true, isDistinctInterior_cons_true]
      exact ih2 true (x + 1)

private lemma forall_odd_partsOfBitsFrom_append_false_iff {x : ℕ} (hx : Odd x) (mid : List Bool) :
    (∀ a ∈ partsOfBitsFrom x (mid ++ [false]), Odd a) ↔ isOddInterior mid = true := by
  induction mid using List.twoStepInduction generalizing x with
  | nil => simpa using hx
  | singleton b =>
    have hx1 : ¬ Odd (x + 1) := by rw [Nat.odd_iff] at hx ⊢; omega
    cases b <;> [simpa using hx; simp [hx1]]
  | cons_cons a b rest ih1 ih2 =>
    cases a with
    | false =>
      rw [List.cons_append, partsOfBitsFrom_cons_false, List.forall_mem_cons,
        isOddInterior_cons_false, and_iff_right hx]
      exact ih2 b hx
    | true =>
      cases b with
      | false =>
        have hx1 : ¬ Odd (x + 1) := by rw [Nat.odd_iff] at hx ⊢; omega
        simp only [List.cons_append, partsOfBitsFrom_cons_true, partsOfBitsFrom_cons_false,
          List.mem_cons, forall_eq_or_imp, isOddInterior_cons_true_false, Bool.false_eq_true,
          iff_false, not_and]
        exact fun h1 _ ↦ hx1 h1
      | true =>
        simp only [List.cons_append, partsOfBitsFrom_cons_true, isOddInterior_cons_true_true]
        exact ih1 (by obtain ⟨k, rfl⟩ := hx; exact ⟨k + 1, by omega⟩)

/-- A perimeter-`M` partition has distinct parts iff its border bit string has no adjacent
`(false, false)`. -/
theorem mem_distinctWithPerimeter_iff_no_adj_false {M : ℕ} {p : Σ n : ℕ, n.Partition} :
    p ∈ distinctWithPerimeter M ↔ p ∈ withPerimeter M ∧
      ∀ i (hi : i + 1 < (borderBits p.2).length),
        ¬ ((borderBits p.2)[i] = false ∧ (borderBits p.2)[i + 1] = false) := by
  rw [mem_distinctWithPerimeter]
  refine ⟨fun ⟨hp, hn⟩ ↦ ⟨hp, (nodup_partsOfBitsFrom_iff_no_adj_false 0 (borderBits p.2)).mp
      (by rwa [parts_eq_partsOfBitsFrom_borderBits hp, Multiset.coe_nodup] at hn)⟩,
    fun ⟨hp, ha⟩ ↦ ⟨hp, by
      rw [parts_eq_partsOfBitsFrom_borderBits hp, Multiset.coe_nodup]
      exact (nodup_partsOfBitsFrom_iff_no_adj_false 0 (borderBits p.2)).mpr ha⟩⟩

/-- Under `p.2.borderBits = true :: mid ++ [false]`, `p ∈ distinctWithPerimeter M` iff
`isDistinctInterior mid = true`. -/
theorem mem_distinctWithPerimeter_iff_isDistinctInterior {M : ℕ} {p : Σ n : ℕ, n.Partition}
    (hp : p ∈ withPerimeter M) {mid : List Bool}
    (hbits : borderBits p.2 = true :: mid ++ [false]) :
    p ∈ distinctWithPerimeter M ↔ isDistinctInterior mid = true := by
  rw [mem_distinctWithPerimeter, and_iff_right hp, parts_eq_partsOfBitsFrom_borderBits hp,
    hbits, List.cons_append, partsOfBitsFrom_cons_true, Multiset.coe_nodup]
  exact nodup_partsOfBitsFrom_append_false_iff 1 mid

/-- A perimeter-`M` partition has all odd parts iff every prefix of its border bit string ending
in `false` contains an odd number of `true` entries. -/
theorem mem_oddWithPerimeter_iff_odd_prefix_true {M : ℕ} {p : Σ n : ℕ, n.Partition} :
    p ∈ oddWithPerimeter M ↔ p ∈ withPerimeter M ∧
      ∀ pfx, pfx <+: borderBits p.2 → pfx.getLast? = some false → Odd (pfx.count true) := by
  rw [mem_oddWithPerimeter]
  constructor
  · rintro ⟨hp, hodd⟩; refine ⟨hp, fun pfx hpfx hlast ↦ ?_⟩
    have hodd' : ∀ a ∈ partsOfBitsFrom 0 (borderBits p.2), Odd a := fun a ha ↦
      hodd a (by rw [parts_eq_partsOfBitsFrom_borderBits hp]; exact Multiset.mem_coe.mpr ha)
    simpa using (forall_odd_partsOfBitsFrom_iff 0 (borderBits p.2)).mp hodd' pfx hpfx hlast
  · rintro ⟨hp, hpfx⟩; refine ⟨hp, fun a ha ↦ ?_⟩
    rw [parts_eq_partsOfBitsFrom_borderBits hp, Multiset.mem_coe] at ha
    exact (forall_odd_partsOfBitsFrom_iff 0 (borderBits p.2)).mpr
      (fun pfx h1 h2 ↦ by simpa using hpfx pfx h1 h2) a ha

/-- Under `p.2.borderBits = true :: mid ++ [false]`, `p ∈ oddWithPerimeter M` iff
`isOddInterior mid = true`. -/
theorem mem_oddWithPerimeter_iff_isOddInterior {M : ℕ} {p : Σ n : ℕ, n.Partition}
    (hp : p ∈ withPerimeter M) {mid : List Bool}
    (hbits : borderBits p.2 = true :: mid ++ [false]) :
    p ∈ oddWithPerimeter M ↔ isOddInterior mid = true := by
  rw [mem_oddWithPerimeter, and_iff_right hp, parts_eq_partsOfBitsFrom_borderBits hp,
    hbits, List.cons_append, partsOfBitsFrom_cons_true]
  simp only [Multiset.mem_coe]
  exact forall_odd_partsOfBitsFrom_append_false_iff odd_one mid

/-- Specification of `Nat.Partition.fuTangInterior`. -/
theorem fuTangInterior_spec (mid : List Bool) (h : isDistinctInterior mid = true) :
    (fuTangInterior mid).length = mid.length ∧ isOddInterior (fuTangInterior mid) = true ∧
      fuTangInteriorInv (fuTangInterior mid) = mid := by
  induction mid using List.twoStepInduction with
  | nil => simp
  | singleton b => cases b <;> simp at h ⊢
  | cons_cons a b rest ih1 ih2 =>
    cases a with
    | true =>
      obtain ⟨hlen, hodd, hinv⟩ := ih2 b (by simpa using h)
      rw [fuTangInterior_cons_true, List.length_cons, hlen, List.length_cons,
        isOddInterior_cons_false, hodd, fuTangInteriorInv_cons_false, hinv]
      exact ⟨rfl, rfl, rfl⟩
    | false =>
      cases b with
      | false => simp at h
      | true => obtain ⟨hlen, hodd, hinv⟩ := ih1 (by simpa using h); simp [hlen, hodd, hinv]

/-- Specification of `Nat.Partition.fuTangInteriorInv`. -/
theorem fuTangInteriorInv_spec (mid : List Bool) (h : isOddInterior mid = true) :
    (fuTangInteriorInv mid).length = mid.length ∧
      isDistinctInterior (fuTangInteriorInv mid) = true ∧
      fuTangInterior (fuTangInteriorInv mid) = mid := by
  induction mid using List.twoStepInduction with
  | nil => simp
  | singleton b => cases b <;> simp at h ⊢
  | cons_cons a b rest ih1 ih2 =>
    cases a with
    | false =>
      obtain ⟨hlen, hdist, hinv⟩ := ih2 b (by simpa using h)
      rw [fuTangInteriorInv_cons_false, List.length_cons, hlen, List.length_cons,
        isDistinctInterior_cons_true, hdist, fuTangInterior_cons_true, hinv]
      exact ⟨rfl, rfl, rfl⟩
    | true =>
      cases b with
      | false => simp at h
      | true => obtain ⟨hlen, hdist, hinv⟩ := ih1 (by simpa using h); simp [hlen, hdist, hinv]

/-- Roundtrip helper for `withPerimeterEquivBorderBits` on reconstructed border words. -/
theorem symm_borderBits_roundtrip {M : ℕ} {p : Σ n : ℕ, n.Partition} (hp : p ∈ withPerimeter M)
    {mid : List Bool} (hmem : true :: mid ++ [false] ∈ borderBitStrings M)
    (hmid : mid = (borderBits p.2).tail.dropLast) :
    ((withPerimeterEquivBorderBits M).symm ⟨true :: mid ++ [false], hmem⟩).1 = p := by
  have hdec := borderBits_eq_cons_tail_dropLast hp
  have hsub : (⟨true :: mid ++ [false], hmem⟩ : borderBitStrings M) =
      withPerimeterEquivBorderBits M ⟨p, hp⟩ := by
    subst hmid
    exact Subtype.ext (by rw [withPerimeterEquivBorderBits_apply_coe]; exact hdec.1.symm)
  exact congrArg (fun x : withPerimeter M ↦ x.1)
    ((congrArg (withPerimeterEquivBorderBits M).symm hsub).trans
      ((withPerimeterEquivBorderBits M).left_inv ⟨p, hp⟩))

/-- **Fu--Tang bijection**: explicit non-recursive bijection between distinct-part partitions of
perimeter `M` and odd-part partitions of perimeter `M` via border-bit interior rewriting. -/
def fuTangEquiv (M : ℕ) : distinctWithPerimeter M ≃ oddWithPerimeter M where
  toFun p :=
    have hp := (mem_distinctWithPerimeter.mp p.2).1
    have hM : 1 ≤ M := by
      have hp0 := perimeter_pos (mem_withPerimeter.mp hp).1 p.1.2
      rw [(mem_withPerimeter.mp hp).2] at hp0; omega
    have hdec := borderBits_eq_cons_tail_dropLast hp
    have hspec := fuTangInterior_spec _
      ((mem_distinctWithPerimeter_iff_isDistinctInterior hp hdec.1).mp p.2)
    let l : borderBitStrings M :=
      ⟨true :: fuTangInterior (borderBits p.1.2).tail.dropLast ++ [false],
        mem_borderBitStrings_of_length hM (hspec.1.trans hdec.2)⟩
    let q := (withPerimeterEquivBorderBits M).symm l
    ⟨q.1, (mem_oddWithPerimeter_iff_isOddInterior q.2
      (borderBits_symm_withPerimeterEquivBorderBits M l)).mpr hspec.2.1⟩
  invFun q :=
    have hq := (mem_oddWithPerimeter.mp q.2).1
    have hM : 1 ≤ M := by
      have hq0 := perimeter_pos (mem_withPerimeter.mp hq).1 q.1.2
      rw [(mem_withPerimeter.mp hq).2] at hq0; omega
    have hdec := borderBits_eq_cons_tail_dropLast hq
    have hspec := fuTangInteriorInv_spec _
      ((mem_oddWithPerimeter_iff_isOddInterior hq hdec.1).mp q.2)
    let l : borderBitStrings M :=
      ⟨true :: fuTangInteriorInv (borderBits q.1.2).tail.dropLast ++ [false],
        mem_borderBitStrings_of_length hM (hspec.1.trans hdec.2)⟩
    let p := (withPerimeterEquivBorderBits M).symm l
    ⟨p.1, (mem_distinctWithPerimeter_iff_isDistinctInterior p.2
      (borderBits_symm_withPerimeterEquivBorderBits M l)).mpr hspec.2.1⟩
  left_inv p := Subtype.ext <| by
    have hp := (mem_distinctWithPerimeter.mp p.2).1
    have hM : 1 ≤ M := by
      have hp0 := perimeter_pos (mem_withPerimeter.mp hp).1 p.1.2
      rw [(mem_withPerimeter.mp hp).2] at hp0; omega
    have hdec := borderBits_eq_cons_tail_dropLast hp
    have hspec := fuTangInterior_spec _
      ((mem_distinctWithPerimeter_iff_isDistinctInterior hp hdec.1).mp p.2)
    have hbits := borderBits_symm_withPerimeterEquivBorderBits M
      ⟨true :: fuTangInterior (borderBits p.1.2).tail.dropLast ++ [false],
        mem_borderBitStrings_of_length hM (hspec.1.trans hdec.2)⟩
    dsimp only at hbits
    exact symm_borderBits_roundtrip hp _ (by rw [hbits]; simp [hspec.2.2])
  right_inv q := Subtype.ext <| by
    have hq := (mem_oddWithPerimeter.mp q.2).1
    have hM : 1 ≤ M := by
      have hq0 := perimeter_pos (mem_withPerimeter.mp hq).1 q.1.2
      rw [(mem_withPerimeter.mp hq).2] at hq0; omega
    have hdec := borderBits_eq_cons_tail_dropLast hq
    have hspec := fuTangInteriorInv_spec _
      ((mem_oddWithPerimeter_iff_isOddInterior hq hdec.1).mp q.2)
    have hbits := borderBits_symm_withPerimeterEquivBorderBits M
      ⟨true :: fuTangInteriorInv (borderBits q.1.2).tail.dropLast ++ [false],
        mem_borderBitStrings_of_length hM (hspec.1.trans hdec.2)⟩
    dsimp only at hbits
    exact symm_borderBits_roundtrip hq _ (by rw [hbits]; simp [hspec.2.2])

/-- Border-bit string of `(fuTangEquiv M p).1`. -/
@[simp] theorem fuTangEquiv_apply_borderBits (M : ℕ) (p : distinctWithPerimeter M) :
    borderBits (fuTangEquiv M p).1.2 =
      true :: fuTangInterior (borderBits p.1.2).tail.dropLast ++ [false] :=
  borderBits_symm_withPerimeterEquivBorderBits M _

/-- Border-bit string of `((fuTangEquiv M).symm q).1`. -/
@[simp] theorem fuTangEquiv_symm_apply_borderBits (M : ℕ) (q : oddWithPerimeter M) :
    borderBits ((fuTangEquiv M).symm q).1.2 =
      true :: fuTangInteriorInv (borderBits q.1.2).tail.dropLast ++ [false] :=
  borderBits_symm_withPerimeterEquivBorderBits M _

/-- Evaluation of `withPerimeterEquivBorderBits M` on `Nat.Partition.fuTangEquiv`. -/
theorem withPerimeterEquivBorderBits_fuTangEquiv (M : ℕ) (p : distinctWithPerimeter M) :
    ((withPerimeterEquivBorderBits M ⟨(fuTangEquiv M p).1,
        (mem_oddWithPerimeter.mp (fuTangEquiv M p).2).1⟩ : borderBitStrings M) : List Bool) =
      true :: fuTangInterior (borderBits p.1.2).tail.dropLast ++ [false] := by simp

private lemma card_distinctInteriors (L : ℕ) :
    #((interiorWords L).filter fun mid ↦ isDistinctInterior mid = true) = Nat.fib (L + 1) := by
  induction L using Nat.twoStepInduction with
  | zero => rw [interiorWords_zero]; decide
  | one => rw [interiorWords_one]; decide
  | more L ih1 ih2 =>
    have h3 : #((interiorWords L).filter fun r ↦
        isDistinctInterior (false :: false :: r) = true) = 0 := by
      rw [Finset.filter_eq_empty_iff.mpr fun r _ ↦ by simp, Finset.card_empty]
    rw [card_interiorWords_succ,
      card_interiorWords_succ (fun r ↦ isDistinctInterior (false :: r) = true),
      card_filter_eq_of_iff (interiorWords (L + 1)) (fun r ↦ isDistinctInterior (true :: r) = true)
        (fun r ↦ isDistinctInterior r = true) (fun _ _ ↦ by simp),
      card_filter_eq_of_iff (interiorWords L)
        (fun r ↦ isDistinctInterior (false :: true :: r) = true)
        (fun r ↦ isDistinctInterior r = true) (fun _ _ ↦ by simp),
      h3, ih2, ih1, add_zero, add_comm, ← Nat.fib_add_two (n := L + 1)]

/-- **Straub's Euler-type bijection equality**: for every `M : ℕ`, `#(distinctWithPerimeter M) =
#(oddWithPerimeter M)`. -/
theorem card_distinctWithPerimeter_eq_card_oddWithPerimeter (M : ℕ) :
    #(distinctWithPerimeter M) = #(oddWithPerimeter M) := by
  rw [← Fintype.card_coe, Fintype.card_congr (fuTangEquiv M), Fintype.card_coe]

/-- **Straub's theorem (distinct parts)**: `#(distinctWithPerimeter M) = Nat.fib M`. -/
theorem card_distinctWithPerimeter_eq_fib (M : ℕ) : #(distinctWithPerimeter M) = Nat.fib M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hfilt : distinctWithPerimeter M = (withPerimeter M).filter (fun p ↦ p.2.parts.Nodup) := by
      ext p; simp
    rw [hfilt, card_withPerimeter_filter_eq_interior hM (fun p ↦ p.2.parts.Nodup)
      (fun mid ↦ isDistinctInterior mid = true) (fun p hp mid hbits ↦ by
        simpa [hp] using mem_distinctWithPerimeter_iff_isDistinctInterior hp hbits),
      card_distinctInteriors (M - 1), Nat.sub_add_cancel hM]

/-- **Straub's theorem (odd parts)**: `#(oddWithPerimeter M) = Nat.fib M`. -/
theorem card_oddWithPerimeter_eq_fib (M : ℕ) : #(oddWithPerimeter M) = Nat.fib M := by
  rw [← card_distinctWithPerimeter_eq_card_oddWithPerimeter, card_distinctWithPerimeter_eq_fib]

/-! ### Section 5: Combinatorial Recurrences -/

private lemma cardOddInteriors (L : ℕ) :
    #((interiorWords L).filter fun mid ↦ isOddInterior mid = true) = Nat.fib (L + 1) := by
  have hfib := card_oddWithPerimeter_eq_fib (L + 1)
  have hfilt : oddWithPerimeter (L + 1) =
      (withPerimeter (L + 1)).filter (fun p ↦ ∀ a ∈ p.2.parts, Odd a) := by ext p; simp
  rw [hfilt, card_withPerimeter_filter_eq_interior (Nat.succ_pos L) _
    (fun mid ↦ isOddInterior mid = true) (fun p hp mid hbits ↦ by
      simpa [hp] using mem_oddWithPerimeter_iff_isOddInterior hp hbits)] at hfib
  exact hfib

private lemma sumOddWithPerimeterParts_eq_interior {M : ℕ} (hM : 1 ≤ M) :
    sumOddWithPerimeterParts M = ∑ mid ∈ (interiorWords (M - 1)).filter
      (fun mid ↦ isOddInterior mid = true), (mid.count false + 1) := by
  have hfilt : oddWithPerimeter M =
      (withPerimeter M).filter (fun p ↦ ∀ a ∈ p.2.parts, Odd a) := by ext p; simp
  rw [sumOddWithPerimeterParts_def, hfilt]
  exact sum_withPerimeter_filter_eq_interior hM _ _ _ _
    (fun p hp mid hbits ↦ by simpa [hp] using mem_oddWithPerimeter_iff_isOddInterior hp hbits)
    (fun p _ _ hbits ↦ by rw [← count_false_borderBits p.2, hbits]; simp [List.count_append])

private lemma sumDistinctWithPerimeterParts_eq_interior {M : ℕ} (hM : 1 ≤ M) :
    sumDistinctWithPerimeterParts M = ∑ mid ∈ (interiorWords (M - 1)).filter
      (fun mid ↦ isDistinctInterior mid = true), (mid.count false + 1) := by
  have hfilt : distinctWithPerimeter M =
      (withPerimeter M).filter (fun p ↦ p.2.parts.Nodup) := by ext p; simp
  rw [sumDistinctWithPerimeterParts_def, hfilt]
  exact sum_withPerimeter_filter_eq_interior hM _ _ _ _
    (fun p hp mid hbits ↦ by
      simpa [hp] using mem_distinctWithPerimeter_iff_isDistinctInterior hp hbits)
    (fun p _ _ hbits ↦ by rw [← count_false_borderBits p.2, hbits]; simp [List.count_append])

private lemma sumOddWithPerimeterParts_one : sumOddWithPerimeterParts 1 = 1 := by
  rw [sumOddWithPerimeterParts_eq_interior le_rfl, interiorWords_zero]; decide
private lemma sumOddWithPerimeterParts_two : sumOddWithPerimeterParts 2 = 2 := by
  rw [sumOddWithPerimeterParts_eq_interior (by decide), interiorWords_one]; decide
private lemma sumDistinctWithPerimeterParts_one : sumDistinctWithPerimeterParts 1 = 1 := by
  rw [sumDistinctWithPerimeterParts_eq_interior le_rfl, interiorWords_zero]; decide
private lemma sumDistinctWithPerimeterParts_two : sumDistinctWithPerimeterParts 2 = 1 := by
  rw [sumDistinctWithPerimeterParts_eq_interior (by decide), interiorWords_one]; decide

/-- Combinatorial recurrence for `g(M)` when `M ≥ 2`:
`g(M) = g(M - 1) + g(M - 2) + Nat.fib (M - 1)`. -/
theorem sumOddWithPerimeterParts_rec {M : ℕ} (hM : 2 ≤ M) :
    sumOddWithPerimeterParts M =
      sumOddWithPerimeterParts (M - 1) + sumOddWithPerimeterParts (M - 2) + Nat.fib (M - 1) := by
  rcases eq_or_lt_of_le hM with rfl | hM3
  · rw [sumOddWithPerimeterParts_two, sumOddWithPerimeterParts_one,
      sumOddWithPerimeterParts_zero]; rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ M by omega)
    rw [sumOddWithPerimeterParts_eq_interior (by omega),
      sumOddWithPerimeterParts_eq_interior (by omega),
      sumOddWithPerimeterParts_eq_interior (by omega)]
    simp only [show 3 + k - 1 = k + 2 by omega, show 3 + k - 2 = k + 1 by omega,
      show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega]
    rw [sum_interiorWords_succ, sum_interiorWords_succ]
    have h1 : ∑ r ∈ (interiorWords (k + 1)).filter (fun r ↦ isOddInterior (false :: r) = true),
        ((false :: r).count false + 1) = (∑ r ∈ (interiorWords (k + 1)).filter
          (fun r ↦ isOddInterior r = true), (r.count false + 1)) + Nat.fib (k + 2) := by
      rw [sum_filter_eq_of_iff (interiorWords (k + 1)) _ (fun r ↦ isOddInterior r = true)
        (fun _ _ ↦ by simp)]
      simp_rw [show ∀ r : List Bool, (false :: r).count false + 1 = (r.count false + 1) + 1 from
        fun _ ↦ by simp, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        cardOddInteriors (k + 1)]
    have h2 : ∑ r ∈ (interiorWords k).filter (fun r ↦ isOddInterior (true :: true :: r) = true),
        ((true :: true :: r).count false + 1) =
        ∑ r ∈ (interiorWords k).filter (fun r ↦ isOddInterior r = true), (r.count false + 1) := by
      rw [sum_filter_eq_of_iff (interiorWords k) _ (fun r ↦ isOddInterior r = true)
        (fun _ _ ↦ by simp)]
      exact Finset.sum_congr rfl fun r _ ↦ by simp
    have h3 : ∑ r ∈ (interiorWords k).filter (fun r ↦ isOddInterior (true :: false :: r) = true),
        ((true :: false :: r).count false + 1) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by simp at hr
    rw [h1, h2, h3]; omega

/-- Combinatorial recurrence for `h(M)` when `M ≥ 2`:
`h(M) = h(M - 1) + h(M - 2) + Nat.fib (M - 2)`. -/
theorem sumDistinctWithPerimeterParts_rec {M : ℕ} (hM : 2 ≤ M) :
    sumDistinctWithPerimeterParts M =
      sumDistinctWithPerimeterParts (M - 1) + sumDistinctWithPerimeterParts (M - 2) +
        Nat.fib (M - 2) := by
  rcases eq_or_lt_of_le hM with rfl | hM3
  · rw [sumDistinctWithPerimeterParts_two, sumDistinctWithPerimeterParts_one,
      sumDistinctWithPerimeterParts_zero]; rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ M by omega)
    rw [sumDistinctWithPerimeterParts_eq_interior (by omega),
      sumDistinctWithPerimeterParts_eq_interior (by omega),
      sumDistinctWithPerimeterParts_eq_interior (by omega)]
    simp only [show 3 + k - 1 = k + 2 by omega, show 3 + k - 2 = k + 1 by omega,
      show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega]
    rw [sum_interiorWords_succ,
      sum_interiorWords_succ (fun r ↦ isDistinctInterior (false :: r) = true)]
    have h1 : ∑ r ∈ (interiorWords (k + 1)).filter
        (fun r ↦ isDistinctInterior (true :: r) = true), ((true :: r).count false + 1) =
        ∑ r ∈ (interiorWords (k + 1)).filter (fun r ↦ isDistinctInterior r = true),
          (r.count false + 1) := by
      rw [sum_filter_eq_of_iff (interiorWords (k + 1)) _ (fun r ↦ isDistinctInterior r = true)
        (fun _ _ ↦ by simp)]
      exact Finset.sum_congr rfl fun r _ ↦ by simp
    have h2 : ∑ r ∈ (interiorWords k).filter
        (fun r ↦ isDistinctInterior (false :: true :: r) = true),
        ((false :: true :: r).count false + 1) = (∑ r ∈ (interiorWords k).filter
          (fun r ↦ isDistinctInterior r = true), (r.count false + 1)) + Nat.fib (k + 1) := by
      rw [sum_filter_eq_of_iff (interiorWords k) _ (fun r ↦ isDistinctInterior r = true)
        (fun _ _ ↦ by simp)]
      simp_rw [show ∀ r : List Bool, (false :: true :: r).count false + 1 =
        (r.count false + 1) + 1 from fun _ ↦ by simp, Finset.sum_add_distrib,
        Finset.sum_const, smul_eq_mul, mul_one, card_distinctInteriors k]
    have h3 : ∑ r ∈ (interiorWords k).filter
        (fun r ↦ isDistinctInterior (false :: false :: r) = true),
        ((false :: false :: r).count false + 1) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by simp at hr
    rw [h1, h2, h3]; omega

private lemma card_filter_two_dvd_cons_one (l : List ℕ) :
    ((1 :: l).toFinset.filter (2 ∣ ·)).card = (l.toFinset.filter (2 ∣ ·)).card := by
  congr 1; ext a; simp only [Finset.mem_filter, List.mem_toFinset, List.mem_cons]
  exact ⟨fun ⟨ha, h⟩ ↦ ⟨ha.elim (fun h1 ↦ by subst h1; omega) id, h⟩, fun ⟨ha, h⟩ ↦ ⟨Or.inr ha, h⟩⟩

private lemma card_filter_two_dvd_map_add_two (l : List ℕ) :
    ((l.map (· + 2)).toFinset.filter (2 ∣ ·)).card = (l.toFinset.filter (2 ∣ ·)).card := by
  have himg : ((l.map (· + 2)).toFinset.filter (2 ∣ ·)) =
      (l.toFinset.filter (2 ∣ ·)).image (· + 2) := by
    ext b; simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, Finset.mem_image]
    exact ⟨fun ⟨⟨a, ha, h⟩, _⟩ ↦ ⟨a, ⟨ha, by omega⟩, h⟩,
      fun ⟨a, ⟨ha, _⟩, h⟩ ↦ ⟨⟨a, ha, h⟩, by omega⟩⟩
  rw [himg, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]

private lemma card_filter_two_dvd_cons_two_iff (l : List ℕ) :
    ((2 :: l).toFinset.filter (2 ∣ ·)).card = 1 ↔ ∀ a ∈ l, 2 ∣ a → a = 2 := by
  have hmem2 : 2 ∈ (2 :: l).toFinset.filter (2 ∣ ·) := by simp
  constructor
  · intro hcard a ha hdvd
    have ha_mem : a ∈ (2 :: l).toFinset.filter (2 ∣ ·) := by simp [ha, hdvd]
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcard
    rw [hd, Finset.mem_singleton] at hmem2 ha_mem; exact ha_mem.trans hmem2.symm
  · intro hall
    have heq : (2 :: l).toFinset.filter (2 ∣ ·) = {2} := by
      ext a; simp only [Finset.mem_filter, List.mem_toFinset, List.mem_cons, Finset.mem_singleton]
      exact ⟨fun ⟨ha, hd⟩ ↦ ha.elim id fun hal ↦ hall a hal hd, by rintro rfl; simp⟩
    rw [heq, Finset.card_singleton]

private lemma card_evenTail_eq_fib (k : ℕ) :
    #((interiorWords k).filter fun rest ↦ ∀ a ∈ partsOfBitsFrom 2 (rest ++ [false]),
        2 ∣ a → a = 2) = Nat.fib (k + 2) := by
  induction k with
  | zero => rw [interiorWords_zero]; decide
  | succ k ih =>
    rw [card_interiorWords_succ]
    have h1 : #((interiorWords k).filter fun u ↦
        ∀ a ∈ partsOfBitsFrom 2 ((true :: u) ++ [false]), 2 ∣ a → a = 2) = Nat.fib (k + 1) := by
      rw [← cardOddInteriors k]
      refine card_filter_eq_of_iff (interiorWords k) _ _ fun u _ ↦ ?_
      rw [← forall_odd_partsOfBitsFrom_append_false_iff odd_one u]
      simp only [List.cons_append, partsOfBitsFrom_cons_true,
        partsOfBitsFrom_add 1 2 (u ++ [false]), List.mem_map]
      refine ⟨fun h a ha ↦ ?_, fun h b ⟨a, ha, hab⟩ hd ↦ by
        obtain ⟨m, hm⟩ := h a ha; rw [Nat.dvd_iff_mod_eq_zero] at hd; omega⟩
      by_contra hne
      have ha1 := mem_partsOfBitsFrom_ge ha
      have hd : 2 ∣ a + 2 := dvd_add (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hne)) dvd_rfl
      have := h (a + 2) ⟨a, ha, rfl⟩ hd; omega
    have h2 : #((interiorWords k).filter fun r ↦
        ∀ a ∈ partsOfBitsFrom 2 ((false :: r) ++ [false]), 2 ∣ a → a = 2) = Nat.fib (k + 2) := by
      rw [← ih]; exact card_filter_eq_of_iff (interiorWords k) _ _ fun r _ ↦ by simp
    rw [h1, h2, ← Nat.fib_add_two (n := k + 1)]

private lemma cardOddExceptOneEvenWithPerimeter_eq_interior {M : ℕ} (hM : 1 ≤ M) :
    cardOddExceptOneEvenWithPerimeter M = #((interiorWords (M - 1)).filter
      fun mid ↦ ((partsOfBitsFrom 1 (mid ++ [false])).toFinset.filter (2 ∣ ·)).card = 1) := by
  have hfilt : oddExceptOneEvenWithPerimeter M =
      (withPerimeter M).filter fun p ↦ (p.2.parts.toFinset.filter (2 ∣ ·)).card = 1 := by
    ext p; simp
  rw [cardOddExceptOneEvenWithPerimeter_def, hfilt]
  exact card_withPerimeter_filter_eq_interior hM _ _ fun p hp mid hbits ↦ by
    have hp' : p.2.parts = ↑(partsOfBitsFrom 1 (mid ++ [false])) := by
      rw [parts_eq_partsOfBitsFrom_borderBits hp, hbits, List.cons_append,
        partsOfBitsFrom_cons_true]
    have htf : p.2.parts.toFinset = (partsOfBitsFrom 1 (mid ++ [false])).toFinset := by
      ext x; simp [hp']
    rw [htf]

private lemma cardOddExceptOneEvenWithPerimeter_one : cardOddExceptOneEvenWithPerimeter 1 = 0 := by
  rw [cardOddExceptOneEvenWithPerimeter_eq_interior le_rfl, interiorWords_zero]; decide
private lemma cardOddExceptOneEvenWithPerimeter_two : cardOddExceptOneEvenWithPerimeter 2 = 1 := by
  rw [cardOddExceptOneEvenWithPerimeter_eq_interior (by decide), interiorWords_one]; decide

/-- Combinatorial recurrence for `g_1(M)` when `M ≥ 2`:
`g_1(M) = g_1(M - 1) + g_1(M - 2) + Nat.fib (M - 1)`. -/
theorem cardOddExceptOneEvenWithPerimeter_rec {M : ℕ} (hM : 2 ≤ M) :
    cardOddExceptOneEvenWithPerimeter M =
      cardOddExceptOneEvenWithPerimeter (M - 1) + cardOddExceptOneEvenWithPerimeter (M - 2) +
        Nat.fib (M - 1) := by
  rcases eq_or_lt_of_le hM with rfl | hM3
  · rw [cardOddExceptOneEvenWithPerimeter_two, cardOddExceptOneEvenWithPerimeter_one,
      cardOddExceptOneEvenWithPerimeter_zero]; rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ M by omega)
    rw [cardOddExceptOneEvenWithPerimeter_eq_interior (by omega),
      cardOddExceptOneEvenWithPerimeter_eq_interior (by omega),
      cardOddExceptOneEvenWithPerimeter_eq_interior (by omega)]
    simp only [show 3 + k - 1 = k + 2 by omega, show 3 + k - 2 = k + 1 by omega,
      show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega]
    rw [card_interiorWords_succ, card_interiorWords_succ]
    have h1 : #((interiorWords (k + 1)).filter fun r ↦
        ((partsOfBitsFrom 1 ((false :: r) ++ [false])).toFinset.filter (2 ∣ ·)).card = 1) =
        #((interiorWords (k + 1)).filter fun r ↦
          ((partsOfBitsFrom 1 (r ++ [false])).toFinset.filter (2 ∣ ·)).card = 1) :=
      card_filter_eq_of_iff _ _ _ fun r _ ↦ by
        rw [List.cons_append, partsOfBitsFrom_cons_false, card_filter_two_dvd_cons_one]
    have h2 : #((interiorWords k).filter fun r ↦
        ((partsOfBitsFrom 1 ((true :: true :: r) ++ [false])).toFinset.filter (2 ∣ ·)).card = 1) =
        #((interiorWords k).filter fun r ↦
          ((partsOfBitsFrom 1 (r ++ [false])).toFinset.filter (2 ∣ ·)).card = 1) :=
      card_filter_eq_of_iff _ _ _ fun r _ ↦ by
        rw [List.cons_append, partsOfBitsFrom_cons_true, List.cons_append,
          partsOfBitsFrom_cons_true, show (1 + 1 + 1 : ℕ) = 1 + 2 by rfl,
          partsOfBitsFrom_add 1 2 (r ++ [false]), card_filter_two_dvd_map_add_two]
    have h3 : #((interiorWords k).filter fun r ↦
        ((partsOfBitsFrom 1 ((true :: false :: r) ++ [false])).toFinset.filter (2 ∣ ·)).card = 1) =
        Nat.fib (k + 2) := by
      rw [← card_evenTail_eq_fib k]
      exact card_filter_eq_of_iff _ _ _ fun r _ ↦ by
        rw [List.cons_append, partsOfBitsFrom_cons_true, List.cons_append,
          partsOfBitsFrom_cons_false]
        exact card_filter_two_dvd_cons_two_iff _
    rw [h1, h2, h3]; omega

private lemma card_filter_repeated_map_add_one (l : List ℕ) :
    ((l.map (· + 1)).toFinset.filter fun b ↦ 2 ≤ (l.map (· + 1)).count b).card =
      (l.toFinset.filter fun a ↦ 2 ≤ l.count a).card := by
  have himg : ((l.map (· + 1)).toFinset.filter fun b ↦ 2 ≤ (l.map (· + 1)).count b) =
      (l.toFinset.filter fun a ↦ 2 ≤ l.count a).image (· + 1) := by
    ext b; simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, Finset.mem_image]
    exact ⟨by rintro ⟨⟨a, ha, rfl⟩, hc⟩
              rw [List.count_map_of_injective _ _ Nat.succ_injective] at hc
              exact ⟨a, ⟨ha, hc⟩, rfl⟩,
      by rintro ⟨a, ⟨ha, hc⟩, rfl⟩
         rw [List.count_map_of_injective _ _ Nat.succ_injective]; exact ⟨⟨a, ha, rfl⟩, hc⟩⟩
  rw [himg, Finset.card_image_of_injective _ Nat.succ_injective]

private lemma card_filter_repeated_cons_one (l : List ℕ) (h1 : 1 ∉ l) :
    ((1 :: l).toFinset.filter fun b ↦ 2 ≤ (1 :: l).count b).card =
      (l.toFinset.filter fun b ↦ 2 ≤ l.count b).card := by
  congr 1; ext b; simp only [Finset.mem_filter, List.mem_toFinset, List.mem_cons]
  by_cases hb1 : b = 1
  · subst hb1; simp [List.count_eq_zero.mpr h1]
  · simp [hb1, List.count_cons_of_ne (Ne.symm hb1)]

private lemma card_filter_repeated_cons_one_cons_one_iff (l : List ℕ) :
    ((1 :: 1 :: l).toFinset.filter fun a ↦ 2 ≤ (1 :: 1 :: l).count a).card = 1 ↔
      ∀ a ∈ l, a ≠ 1 → l.count a ≤ 1 := by
  have hmem1 : 1 ∈ (1 :: 1 :: l).toFinset.filter fun a ↦ 2 ≤ (1 :: 1 :: l).count a := by
    simp [List.count_cons_self]
  constructor
  · intro hcard a ha hne; by_contra hge
    have hcnt : 2 ≤ (1 :: 1 :: l).count a := by
      rw [List.count_cons_of_ne (Ne.symm hne), List.count_cons_of_ne (Ne.symm hne)]; omega
    have ha_mem : a ∈ (1 :: 1 :: l).toFinset.filter fun b ↦ 2 ≤ (1 :: 1 :: l).count b := by
      simp [ha, hcnt]
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcard
    rw [hd, Finset.mem_singleton] at hmem1 ha_mem; exact hne (ha_mem.trans hmem1.symm)
  · intro hall
    have heq : ((1 :: 1 :: l).toFinset.filter fun a ↦ 2 ≤ (1 :: 1 :: l).count a) = {1} := by
      ext a; simp only [Finset.mem_filter, List.mem_toFinset, List.mem_cons, Finset.mem_singleton]
      constructor
      · rintro ⟨ha, hc⟩; by_contra hne
        have hal : a ∈ l := ha.elim (fun h ↦ absurd h hne) (·.elim (fun h ↦ absurd h hne) id)
        have := hall a hal hne
        rw [List.count_cons_of_ne (Ne.symm hne), List.count_cons_of_ne (Ne.symm hne)] at hc; omega
      · rintro rfl; simp [List.count_cons_self]
    rw [heq, Finset.card_singleton]

private lemma card_nodupTail_eq_fib (k : ℕ) :
    #((interiorWords k).filter fun rest ↦ ∀ a ∈ partsOfBitsFrom 1 (rest ++ [false]),
        a ≠ 1 → (partsOfBitsFrom 1 (rest ++ [false])).count a ≤ 1) = Nat.fib (k + 2) := by
  induction k with
  | zero => rw [interiorWords_zero]; decide
  | succ k ih =>
    rw [card_interiorWords_succ]
    have h1 : #((interiorWords k).filter fun u ↦
        ∀ a ∈ partsOfBitsFrom 1 ((true :: u) ++ [false]), a ≠ 1 →
          (partsOfBitsFrom 1 ((true :: u) ++ [false])).count a ≤ 1) = Nat.fib (k + 1) := by
      rw [← card_distinctInteriors k]
      refine card_filter_eq_of_iff (interiorWords k) _ _ fun u _ ↦ ?_
      rw [← nodup_partsOfBitsFrom_append_false_iff 1 u, List.nodup_iff_count_le_one]
      simp only [List.cons_append, partsOfBitsFrom_cons_true,
        partsOfBitsFrom_add 1 1 (u ++ [false]), List.mem_map]
      refine ⟨fun h a ↦ ?_, fun h b ⟨a, ha, hab⟩ _ ↦ by
        subst hab; rw [List.count_map_of_injective _ _ Nat.succ_injective]; exact h a⟩
      by_cases ha : a ∈ partsOfBitsFrom 1 (u ++ [false])
      · have := h (a + 1) ⟨a, ha, rfl⟩ (by have := mem_partsOfBitsFrom_ge ha; omega)
        rwa [List.count_map_of_injective _ _ Nat.succ_injective] at this
      · rw [List.count_eq_zero.mpr ha]; exact Nat.zero_le 1
    have h2 : #((interiorWords k).filter fun r ↦
        ∀ a ∈ partsOfBitsFrom 1 ((false :: r) ++ [false]), a ≠ 1 →
          (partsOfBitsFrom 1 ((false :: r) ++ [false])).count a ≤ 1) = Nat.fib (k + 2) := by
      rw [← ih]; refine card_filter_eq_of_iff (interiorWords k) _ _ fun r _ ↦ ?_
      simp only [List.cons_append, partsOfBitsFrom_cons_false, List.mem_cons]
      exact ⟨fun h a ha hn ↦ by
          have := h a (Or.inr ha) hn; rwa [List.count_cons_of_ne (Ne.symm hn)] at this,
        fun h a ha hn ↦ ha.elim (fun h1 ↦ absurd h1 hn)
          fun hr ↦ by rw [List.count_cons_of_ne (Ne.symm hn)]; exact h a hr hn⟩
    rw [h1, h2, ← Nat.fib_add_two (n := k + 1)]

private lemma cardDistinctExceptOneRepeatedWithPerimeter_eq_interior {M : ℕ} (hM : 1 ≤ M) :
    cardDistinctExceptOneRepeatedWithPerimeter M = #((interiorWords (M - 1)).filter fun mid ↦
      ((partsOfBitsFrom 1 (mid ++ [false])).toFinset.filter
        fun a ↦ 2 ≤ (partsOfBitsFrom 1 (mid ++ [false])).count a).card = 1) := by
  have hfilt : distinctExceptOneRepeatedWithPerimeter M = (withPerimeter M).filter
      fun p ↦ (p.2.parts.toFinset.filter fun a ↦ 2 ≤ p.2.parts.count a).card = 1 := by ext p; simp
  rw [cardDistinctExceptOneRepeatedWithPerimeter_def, hfilt]
  exact card_withPerimeter_filter_eq_interior hM _ _ fun p hp mid hbits ↦ by
    have hp' : p.2.parts = ↑(partsOfBitsFrom 1 (mid ++ [false])) := by
      rw [parts_eq_partsOfBitsFrom_borderBits hp, hbits, List.cons_append,
        partsOfBitsFrom_cons_true]
    have htf : p.2.parts.toFinset = (partsOfBitsFrom 1 (mid ++ [false])).toFinset := by
      ext x; simp [hp']
    have hcnt : ∀ a, p.2.parts.count a = (partsOfBitsFrom 1 (mid ++ [false])).count a := fun a ↦ by
      simp [hp']
    simp_rw [htf, hcnt]

private lemma cardDistinctExceptOneRepeatedWithPerimeter_one :
    cardDistinctExceptOneRepeatedWithPerimeter 1 = 0 := by
  rw [cardDistinctExceptOneRepeatedWithPerimeter_eq_interior le_rfl, interiorWords_zero]; decide
private lemma cardDistinctExceptOneRepeatedWithPerimeter_two :
    cardDistinctExceptOneRepeatedWithPerimeter 2 = 1 := by
  rw [cardDistinctExceptOneRepeatedWithPerimeter_eq_interior (by decide), interiorWords_one]; decide

/-- Combinatorial recurrence for `h_1(M)` when `M ≥ 2`:
`h_1(M) = h_1(M - 1) + h_1(M - 2) + Nat.fib (M - 1)`. -/
theorem cardDistinctExceptOneRepeatedWithPerimeter_rec {M : ℕ} (hM : 2 ≤ M) :
    cardDistinctExceptOneRepeatedWithPerimeter M =
      cardDistinctExceptOneRepeatedWithPerimeter (M - 1) +
        cardDistinctExceptOneRepeatedWithPerimeter (M - 2) + Nat.fib (M - 1) := by
  rcases eq_or_lt_of_le hM with rfl | hM3
  · rw [cardDistinctExceptOneRepeatedWithPerimeter_two,
      cardDistinctExceptOneRepeatedWithPerimeter_one,
      cardDistinctExceptOneRepeatedWithPerimeter_zero]; rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ M by omega)
    rw [cardDistinctExceptOneRepeatedWithPerimeter_eq_interior (by omega),
      cardDistinctExceptOneRepeatedWithPerimeter_eq_interior (by omega),
      cardDistinctExceptOneRepeatedWithPerimeter_eq_interior (by omega)]
    simp only [show 3 + k - 1 = k + 2 by omega, show 3 + k - 2 = k + 1 by omega,
      show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega]
    rw [card_interiorWords_succ,
      card_interiorWords_succ fun r ↦ ((partsOfBitsFrom 1 ((false :: r) ++ [false])).toFinset.filter
        fun a ↦ 2 ≤ (partsOfBitsFrom 1 ((false :: r) ++ [false])).count a).card = 1]
    have h1 : #((interiorWords (k + 1)).filter fun r ↦
        ((partsOfBitsFrom 1 ((true :: r) ++ [false])).toFinset.filter fun a ↦
          2 ≤ (partsOfBitsFrom 1 ((true :: r) ++ [false])).count a).card = 1) =
        #((interiorWords (k + 1)).filter fun r ↦
          ((partsOfBitsFrom 1 (r ++ [false])).toFinset.filter fun a ↦
            2 ≤ (partsOfBitsFrom 1 (r ++ [false])).count a).card = 1) :=
      card_filter_eq_of_iff _ _ _ fun r _ ↦ by
        rw [List.cons_append, partsOfBitsFrom_cons_true, show (1 + 1 : ℕ) = 1 + 1 by rfl,
          partsOfBitsFrom_add 1 1 (r ++ [false]), card_filter_repeated_map_add_one]
    have h2 : #((interiorWords k).filter fun r ↦
        ((partsOfBitsFrom 1 ((false :: true :: r) ++ [false])).toFinset.filter fun a ↦
          2 ≤ (partsOfBitsFrom 1 ((false :: true :: r) ++ [false])).count a).card = 1) =
        #((interiorWords k).filter fun r ↦
          ((partsOfBitsFrom 1 (r ++ [false])).toFinset.filter fun a ↦
            2 ≤ (partsOfBitsFrom 1 (r ++ [false])).count a).card = 1) :=
      card_filter_eq_of_iff _ _ _ fun r _ ↦ by
        rw [List.cons_append, partsOfBitsFrom_cons_false, List.cons_append,
          partsOfBitsFrom_cons_true, partsOfBitsFrom_add 1 1 (r ++ [false])]
        have h1not : 1 ∉ (partsOfBitsFrom 1 (r ++ [false])).map (· + 1) := by
          simp only [List.mem_map]; rintro ⟨a, ha, heq⟩; have := mem_partsOfBitsFrom_ge ha; omega
        rw [card_filter_repeated_cons_one _ h1not, card_filter_repeated_map_add_one]
    have h3 : #((interiorWords k).filter fun r ↦
        ((partsOfBitsFrom 1 ((false :: false :: r) ++ [false])).toFinset.filter fun a ↦
          2 ≤ (partsOfBitsFrom 1 ((false :: false :: r) ++ [false])).count a).card = 1) =
        Nat.fib (k + 2) := by
      rw [← card_nodupTail_eq_fib k]
      exact card_filter_eq_of_iff _ _ _ fun r _ ↦ by
        rw [List.cons_append, partsOfBitsFrom_cons_false, List.cons_append,
          partsOfBitsFrom_cons_false]
        exact card_filter_repeated_cons_one_cons_one_iff _
    rw [h1, h2, h3]; omega

/-! ### Fibonacci Convolution Formulas, Beck-Type Companion Identity, and Examples -/

private def fibConv (M : ℕ) : ℕ := ∑ k ∈ Finset.Ioo 0 M, Nat.fib k * Nat.fib (M - k)
private lemma fibConv_zero : fibConv 0 = 0 := by decide
private lemma fibConv_one : fibConv 1 = 0 := by decide

private lemma fibConv_add_two (M : ℕ) :
    fibConv (M + 2) = fibConv (M + 1) + fibConv M + Nat.fib (M + 1) := by
  have hsplit : Finset.Ioo 0 (M + 2) = insert (M + 1) (Finset.Ioo 0 (M + 1)) := by
    ext k; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
  rw [fibConv, hsplit, Finset.sum_insert (by simp)]
  have htop : Nat.fib (M + 1) * Nat.fib (M + 2 - (M + 1)) = Nat.fib (M + 1) := by simp
  have hinner : ∑ k ∈ Finset.Ioo 0 (M + 1), Nat.fib k * Nat.fib (M + 2 - k) =
      ∑ k ∈ Finset.Ioo 0 (M + 1),
        (Nat.fib k * Nat.fib (M - k) + Nat.fib k * Nat.fib (M + 1 - k)) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have := Finset.mem_Ioo.mp hk
      rw [show M + 2 - k = (M - k) + 2 by omega, show M + 1 - k = (M - k) + 1 by omega,
        Nat.fib_add_two, mul_add]
  have hM : ∑ k ∈ Finset.Ioo 0 (M + 1), Nat.fib k * Nat.fib (M - k) = fibConv M := by
    cases M with
    | zero => simp [fibConv]
    | succ m =>
      have hI : Finset.Ioo 0 (m + 2) = insert (m + 1) (Finset.Ioo 0 (m + 1)) := by
        ext k; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp), Nat.sub_self, Nat.fib_zero, mul_zero, zero_add]; rfl
  have hM1 : ∑ k ∈ Finset.Ioo 0 (M + 1), Nat.fib k * Nat.fib (M + 1 - k) = fibConv (M + 1) := rfl
  rw [htop, hinner, Finset.sum_add_distrib, hM, hM1]; omega

private lemma fibConv_mono : Monotone fibConv :=
  monotone_nat_of_le_succ fun M ↦ by
    cases M with | zero => simp [fibConv_zero, fibConv_one] | succ m => rw [fibConv_add_two]; omega

private lemma sumOddWithPerimeterParts_eq_fib_add_fibConv (M : ℕ) :
    sumOddWithPerimeterParts M = Nat.fib M + fibConv M := by
  induction M using Nat.twoStepInduction with
  | zero => simp [fibConv_zero]
  | one => rw [sumOddWithPerimeterParts_one, fibConv_one]; simp
  | more M ih1 ih2 =>
    rw [sumOddWithPerimeterParts_rec (by omega), show M + 2 - 1 = M + 1 by omega,
      show M + 2 - 2 = M by omega, ih1, ih2, Nat.fib_add_two, fibConv_add_two]; omega

private lemma sumDistinctWithPerimeterParts_eq_fib_add_fibConv (M : ℕ) :
    sumDistinctWithPerimeterParts M = Nat.fib M + fibConv (M - 1) := by
  induction M using Nat.twoStepInduction with
  | zero => simp [fibConv_zero]
  | one => rw [sumDistinctWithPerimeterParts_one, fibConv_zero]; simp
  | more M ih1 ih2 =>
    cases M with
    | zero =>
      rw [sumDistinctWithPerimeterParts_two, show 0 + 2 - 1 = 1 by rfl, fibConv_one]; simp
    | succ m =>
      rw [sumDistinctWithPerimeterParts_rec (by omega),
        show m + 1 + 2 - 1 = m + 2 by omega, show m + 1 + 2 - 2 = m + 1 by omega]
      simp only [Nat.add_sub_cancel, show m + 1 + 1 = m + 2 by omega] at ih1 ih2
      rw [ih1, ih2, show m + 2 - 1 = m + 1 by omega, show m + 1 + 2 = (m + 1) + 2 by rfl,
        Nat.fib_add_two (n := m + 1), show m + 1 + 1 = m + 2 by omega, fibConv_add_two]; omega

private lemma cardOddExceptOneEvenWithPerimeter_eq_fibConv (M : ℕ) :
    cardOddExceptOneEvenWithPerimeter M = fibConv M := by
  induction M using Nat.twoStepInduction with
  | zero => simp [fibConv_zero]
  | one => rw [cardOddExceptOneEvenWithPerimeter_one, fibConv_one]
  | more M ih1 ih2 =>
    rw [cardOddExceptOneEvenWithPerimeter_rec (by omega), show M + 2 - 1 = M + 1 by omega,
      show M + 2 - 2 = M by omega, ih1, ih2, fibConv_add_two]

private lemma cardDistinctExceptOneRepeatedWithPerimeter_eq_fibConv (M : ℕ) :
    cardDistinctExceptOneRepeatedWithPerimeter M = fibConv M := by
  induction M using Nat.twoStepInduction with
  | zero => simp [fibConv_zero]
  | one => rw [cardDistinctExceptOneRepeatedWithPerimeter_one, fibConv_one]
  | more M ih1 ih2 =>
    rw [cardDistinctExceptOneRepeatedWithPerimeter_rec (by omega), show M + 2 - 1 = M + 1 by omega,
      show M + 2 - 2 = M by omega, ih1, ih2, fibConv_add_two]

/-- Closed-form Fibonacci convolution formula for `g(M)`. -/
theorem sumOddWithPerimeterParts_eq_fib_add_sum (M : ℕ) :
    sumOddWithPerimeterParts M = Nat.fib M + ∑ k ∈ Finset.Ioo 0 M, Nat.fib k * Nat.fib (M - k) :=
  sumOddWithPerimeterParts_eq_fib_add_fibConv M

/-- Closed-form Fibonacci convolution formula for `h(M)`. -/
theorem sumDistinctWithPerimeterParts_eq_fib_add_sum (M : ℕ) :
    sumDistinctWithPerimeterParts M =
      Nat.fib M + ∑ k ∈ Finset.Ioo 0 (M - 1), Nat.fib k * Nat.fib (M - 1 - k) :=
  sumDistinctWithPerimeterParts_eq_fib_add_fibConv M

/-- Closed-form Fibonacci convolution formula for `g_1(M)`. -/
theorem cardOddExceptOneEvenWithPerimeter_eq_sum (M : ℕ) :
    cardOddExceptOneEvenWithPerimeter M = ∑ k ∈ Finset.Ioo 0 M, Nat.fib k * Nat.fib (M - k) :=
  cardOddExceptOneEvenWithPerimeter_eq_fibConv M

/-- Closed-form Fibonacci convolution formula for `h_1(M)`. -/
theorem cardDistinctExceptOneRepeatedWithPerimeter_eq_sum (M : ℕ) :
    cardDistinctExceptOneRepeatedWithPerimeter M =
      ∑ k ∈ Finset.Ioo 0 M, Nat.fib k * Nat.fib (M - k) :=
  cardDistinctExceptOneRepeatedWithPerimeter_eq_fibConv M

/-- Fixed-perimeter Franklin identity ($j = 1, r = 2$): for every `M : ℕ`, `g_1(M) = h_1(M)`. -/
theorem cardOddExceptOneEvenWithPerimeter_eq_cardDistinctExceptOneRepeatedWithPerimeter (M : ℕ) :
    cardOddExceptOneEvenWithPerimeter M = cardDistinctExceptOneRepeatedWithPerimeter M := by
  rw [cardOddExceptOneEvenWithPerimeter_eq_fibConv,
    cardDistinctExceptOneRepeatedWithPerimeter_eq_fibConv]

/-- For every `M : ℕ`, `h(M) ≤ g(M)`. -/
theorem sumDistinctWithPerimeterParts_le_sumOddWithPerimeterParts (M : ℕ) :
    sumDistinctWithPerimeterParts M ≤ sumOddWithPerimeterParts M := by
  rw [sumDistinctWithPerimeterParts_eq_fib_add_fibConv,
    sumOddWithPerimeterParts_eq_fib_add_fibConv]
  exact Nat.add_le_add_left (fibConv_mono (Nat.sub_le M 1)) _

/-- For every `M : ℕ`, `g_1(M - 1) ≤ g_1(M)`. -/
theorem cardOddExceptOneEvenWithPerimeter_pred_le (M : ℕ) :
    cardOddExceptOneEvenWithPerimeter (M - 1) ≤ cardOddExceptOneEvenWithPerimeter M := by
  rw [cardOddExceptOneEvenWithPerimeter_eq_fibConv, cardOddExceptOneEvenWithPerimeter_eq_fibConv]
  exact fibConv_mono (Nat.sub_le M 1)

/-- For every `M : ℕ`, `h_1(M - 1) ≤ h_1(M)`. -/
theorem cardDistinctExceptOneRepeatedWithPerimeter_pred_le (M : ℕ) :
    cardDistinctExceptOneRepeatedWithPerimeter (M - 1) ≤
      cardDistinctExceptOneRepeatedWithPerimeter M := by
  rw [cardDistinctExceptOneRepeatedWithPerimeter_eq_fibConv,
    cardDistinctExceptOneRepeatedWithPerimeter_eq_fibConv]
  exact fibConv_mono (Nat.sub_le M 1)

/-- Natural-number identity relating `g(M) - h(M)`, `g_1(M) - g_1(M - 1)`, `h_1(M) - h_1(M - 1)`,
and the shifted Fibonacci convolution for `M ≥ 2`. -/
theorem sumOddWithPerimeterParts_sub_eq_nat {M : ℕ} (hM : 2 ≤ M) :
    sumOddWithPerimeterParts M - sumDistinctWithPerimeterParts M =
        cardOddExceptOneEvenWithPerimeter M - cardOddExceptOneEvenWithPerimeter (M - 1) ∧
      cardOddExceptOneEvenWithPerimeter M - cardOddExceptOneEvenWithPerimeter (M - 1) =
        cardDistinctExceptOneRepeatedWithPerimeter M -
          cardDistinctExceptOneRepeatedWithPerimeter (M - 1) ∧
      cardDistinctExceptOneRepeatedWithPerimeter M -
          cardDistinctExceptOneRepeatedWithPerimeter (M - 1) =
        Nat.fib (M - 1) + ∑ k ∈ Finset.Ioo 0 (M - 2), Nat.fib k * Nat.fib (M - 2 - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hM
  rw [show 2 + m = m + 2 by omega, sumOddWithPerimeterParts_eq_fib_add_fibConv,
    sumDistinctWithPerimeterParts_eq_fib_add_fibConv,
    cardOddExceptOneEvenWithPerimeter_eq_fibConv, cardOddExceptOneEvenWithPerimeter_eq_fibConv,
    cardDistinctExceptOneRepeatedWithPerimeter_eq_fibConv,
    cardDistinctExceptOneRepeatedWithPerimeter_eq_fibConv]
  simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
  have hconv := fibConv_add_two m
  refine ⟨by omega, trivial, ?_⟩
  change fibConv (m + 2) - fibConv (m + 1) = Nat.fib (m + 1) + fibConv m; omega

/-- Integer identity relating `g(M) - h(M)`, `g_1(M) - g_1(M - 1)`, `h_1(M) - h_1(M - 1)`, and the
shifted Fibonacci convolution for `M ≥ 2`. -/
theorem sumOddWithPerimeterParts_sub_eq {M : ℕ} (hM : 2 ≤ M) :
    (sumOddWithPerimeterParts M : ℤ) - (sumDistinctWithPerimeterParts M : ℤ) =
        (cardOddExceptOneEvenWithPerimeter M : ℤ) -
          (cardOddExceptOneEvenWithPerimeter (M - 1) : ℤ) ∧
      (cardOddExceptOneEvenWithPerimeter M : ℤ) -
          (cardOddExceptOneEvenWithPerimeter (M - 1) : ℤ) =
        (cardDistinctExceptOneRepeatedWithPerimeter M : ℤ) -
          (cardDistinctExceptOneRepeatedWithPerimeter (M - 1) : ℤ) ∧
      (cardDistinctExceptOneRepeatedWithPerimeter M : ℤ) -
          (cardDistinctExceptOneRepeatedWithPerimeter (M - 1) : ℤ) =
        (Nat.fib (M - 1) : ℤ) +
          ∑ k ∈ Finset.Ioo 0 (M - 2), (Nat.fib k : ℤ) * (Nat.fib (M - 2 - k) : ℤ) := by
  obtain ⟨h1, h2, h3⟩ := sumOddWithPerimeterParts_sub_eq_nat hM
  have hl1 := sumDistinctWithPerimeterParts_le_sumOddWithPerimeterParts M
  have hl2 := cardOddExceptOneEvenWithPerimeter_pred_le M
  have hl3 := cardDistinctExceptOneRepeatedWithPerimeter_pred_le M
  have hz3 : (Nat.fib (M - 1) +
      ∑ k ∈ Finset.Ioo 0 (M - 2), Nat.fib k * Nat.fib (M - 2 - k) : ℕ) =
      (Nat.fib (M - 1) : ℤ) +
        ∑ k ∈ Finset.Ioo 0 (M - 2), (Nat.fib k : ℤ) * (Nat.fib (M - 2 - k) : ℤ) := by
    push_cast; rfl
  omega

/-- Any partition in `oddExceptOneEvenWithPerimeter M` has largest part at least `2`. -/
theorem largestPart_ge_two_of_mem_oddExceptOneEven {M : ℕ} {p : Σ n : ℕ, n.Partition}
    (hp : p ∈ oddExceptOneEvenWithPerimeter M) : 2 ≤ p.2.largestPart := by
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (mem_oddExceptOneEvenWithPerimeter.mp hp).2
  have hdm : d ∈ p.2.parts.toFinset.filter (2 ∣ ·) := hd ▸ Finset.mem_singleton_self d
  simp only [Finset.mem_filter, Multiset.mem_toFinset] at hdm
  exact (Nat.le_of_dvd (p.2.parts_pos hdm.1) hdm.2).trans (le_largestPart_of_mem hdm.1)

/-- Any perimeter containing an element of `oddExceptOneEvenWithPerimeter` is at least `2`. -/
theorem two_le_perimeter_of_mem_oddExceptOneEven {M : ℕ} {p : Σ n : ℕ, n.Partition}
    (hp : p ∈ oddExceptOneEvenWithPerimeter M) : 2 ≤ M := by
  have h1 := mem_withPerimeter.mp (mem_oddExceptOneEvenWithPerimeter.mp hp).1
  exact (largestPart_ge_two_of_mem_oddExceptOneEven hp).trans (h1.2 ▸ largestPart_le_perimeter p.2)

/-- Removing a part equal to `1` gives an equivalence between partitions in
`oddExceptOneEvenWithPerimeter M` containing `1` and `oddExceptOneEvenWithPerimeter (M - 1)`. -/
def oddExceptOneEvenWithOneEquiv (M : ℕ) :
    ((oddExceptOneEvenWithPerimeter M).filter fun p ↦ 1 ∈ p.2.parts) ≃
      oddExceptOneEvenWithPerimeter (M - 1) where
  toFun p :=
    have hp := Finset.mem_filter.mp p.2
    have hmem := mem_oddExceptOneEvenWithPerimeter.mp hp.1
    have hw := mem_withPerimeter.mp hmem.1
    let q : (p.1.1 - 1).Partition :=
      ⟨p.1.2.parts.erase 1, fun hi ↦ p.1.2.parts_pos (p.1.2.parts.erase_subset 1 hi),
        by have hs : 1 + (p.1.2.parts.erase 1).sum = p.1.1 := by
            simpa [p.1.2.parts_sum] using congrArg Multiset.sum (Multiset.cons_erase hp.2)
           omega⟩
    have hmax := largestPart_ge_two_of_mem_oddExceptOneEven hp.1
    have hq_max_mem : p.1.2.largestPart ∈ q.parts :=
      (Multiset.mem_erase_of_ne (by omega)).mpr (largestPart_mem_parts hw.1 p.1.2)
    have hq_pos : 0 < p.1.1 - 1 := by
      have := Multiset.le_sum_of_mem hq_max_mem; rw [q.parts_sum] at this; omega
    have hq_max : q.largestPart = p.1.2.largestPart :=
      (largestPart_eq_iff (largestPart_pos hw.1 p.1.2)).mpr
        ⟨hq_max_mem, fun a ha ↦ le_largestPart_of_mem (p.1.2.parts.erase_subset 1 ha)⟩
    have hq_perim : perimeter q = M - 1 := by
      have hp_perim : p.1.2.largestPart + p.1.2.parts.card - 1 = M := hw.2
      have hpos : 0 < (p.1.2.parts.erase 1).card :=
        Multiset.card_pos_iff_exists_mem.mpr ⟨_, hq_max_mem⟩
      rw [Multiset.card_erase_of_mem hp.2, Nat.pred_eq_sub_one] at hpos
      rw [perimeter_def, hq_max, show q.parts.card = p.1.2.parts.card - 1 from by
        rw [show q.parts = p.1.2.parts.erase 1 from rfl, Multiset.card_erase_of_mem hp.2,
          Nat.pred_eq_sub_one]]; omega
    have hfilt : (q.parts.toFinset.filter (2 ∣ ·)) = p.1.2.parts.toFinset.filter (2 ∣ ·) := by
      ext a; simp only [Finset.mem_filter, Multiset.mem_toFinset, q]
      exact ⟨fun ⟨ha, hd⟩ ↦ ⟨p.1.2.parts.erase_subset 1 ha, hd⟩,
        fun ⟨ha, hd⟩ ↦ ⟨(Multiset.mem_erase_of_ne (by omega)).mpr ha, hd⟩⟩
    ⟨⟨p.1.1 - 1, q⟩, mem_oddExceptOneEvenWithPerimeter.mpr
      ⟨mem_withPerimeter.mpr ⟨hq_pos, hq_perim⟩, by rw [hfilt]; exact hmem.2⟩⟩
  invFun r :=
    have hmem := mem_oddExceptOneEvenWithPerimeter.mp r.2
    have hw := mem_withPerimeter.mp hmem.1
    let p : (r.1.1 + 1).Partition :=
      ⟨1 ::ₘ r.1.2.parts,
        fun ha ↦ (Multiset.mem_cons.mp ha).elim (fun h ↦ h ▸ one_pos) (r.1.2.parts_pos ·),
        by simp [r.1.2.parts_sum, Nat.add_comm]⟩
    have hr_max := largestPart_ge_two_of_mem_oddExceptOneEven r.2
    have hp_max : p.largestPart = r.1.2.largestPart :=
      (largestPart_eq_iff (by omega)).mpr
        ⟨Multiset.mem_cons_of_mem (largestPart_mem_parts hw.1 r.1.2), fun a ha ↦
          (Multiset.mem_cons.mp ha).elim (fun h ↦ by omega) le_largestPart_of_mem⟩
    have hp_perim : perimeter p = M := by
      have hM2 : 2 ≤ M - 1 := two_le_perimeter_of_mem_oddExceptOneEven r.2
      have hr_perim : r.1.2.largestPart + r.1.2.parts.card - 1 = M - 1 := hw.2
      have hrcard : 1 ≤ r.1.2.parts.card :=
        Multiset.card_pos_iff_exists_mem.mpr ⟨_, largestPart_mem_parts hw.1 r.1.2⟩
      rw [perimeter_def, hp_max, show p.parts.card = r.1.2.parts.card + 1 from
        Multiset.card_cons _ _]; omega
    have hfilt : (p.parts.toFinset.filter (2 ∣ ·)) = r.1.2.parts.toFinset.filter (2 ∣ ·) := by
      ext a; simp only [Finset.mem_filter, Multiset.mem_toFinset, p, Multiset.mem_cons]
      exact ⟨fun ⟨ha, hd⟩ ↦ ⟨ha.elim (fun h ↦ by subst h; omega) id, hd⟩,
        fun ⟨ha, hd⟩ ↦ ⟨Or.inr ha, hd⟩⟩
    ⟨⟨r.1.1 + 1, p⟩, Finset.mem_filter.mpr ⟨mem_oddExceptOneEvenWithPerimeter.mpr
      ⟨mem_withPerimeter.mpr ⟨Nat.succ_pos _, hp_perim⟩, by rw [hfilt]; exact hmem.2⟩,
      by simp [p]⟩⟩
  left_inv p := by
    apply Subtype.ext
    have h1 : 1 ∈ p.1.2.parts := (Finset.mem_filter.mp p.2).2
    have hsum : p.1.1 - 1 + 1 = p.1.1 := Nat.sub_add_cancel (p.1.2.le_of_mem_parts h1)
    refine Sigma.ext hsum ?_
    exact (by rintro _ rfl a ha; exact heq_of_eq (_root_.Nat.Partition.ext ha) :
      ∀ {m : ℕ}, m = p.1.1 → ∀ (a : _root_.Nat.Partition m), a.parts = p.1.2.parts → HEq a p.1.2)
      hsum _ (Multiset.cons_erase h1)
  right_inv r := by
    apply Subtype.ext
    have hsum : r.1.1 + 1 - 1 = r.1.1 := Nat.add_sub_cancel _ _
    refine Sigma.ext hsum ?_
    exact (by rintro _ rfl a ha; exact heq_of_eq (_root_.Nat.Partition.ext ha) :
      ∀ {m : ℕ}, m = r.1.1 → ∀ (a : _root_.Nat.Partition m), a.parts = r.1.2.parts → HEq a r.1.2)
      hsum _ (Multiset.erase_cons_head 1 r.1.2.parts)

/-- Forward parts multiset of `Nat.Partition.oddExceptOneEvenWithOneEquiv`. -/
@[simp] theorem oddExceptOneEvenWithOneEquiv_apply_parts (M : ℕ)
    (p : ((oddExceptOneEvenWithPerimeter M).filter fun p ↦ 1 ∈ p.2.parts)) :
    (oddExceptOneEvenWithOneEquiv M p).1.2.parts = p.1.2.parts.erase 1 := rfl

/-- Inverse parts multiset of `Nat.Partition.oddExceptOneEvenWithOneEquiv`. -/
@[simp] theorem oddExceptOneEvenWithOneEquiv_symm_apply_parts (M : ℕ)
    (r : oddExceptOneEvenWithPerimeter (M - 1)) :
    ((oddExceptOneEvenWithOneEquiv M).symm r).1.2.parts = 1 ::ₘ r.1.2.parts := rfl

/-- **Fixed-perimeter Beck-type companion identity (natural-number form)**: for every `M : ℕ`,
`g(M) - h(M)` equals `#((oddExceptOneEvenWithPerimeter M).filter fun p ↦ 1 ∉ p.2.parts)`. -/
theorem sumOddWithPerimeterParts_sub_eq_card_not_one_nat (M : ℕ) :
    sumOddWithPerimeterParts M - sumDistinctWithPerimeterParts M =
      #((oddExceptOneEvenWithPerimeter M).filter fun p ↦ 1 ∉ p.2.parts) := by
  rcases Nat.lt_or_ge M 2 with hlt | hM2
  · rcases (by omega : M = 0 ∨ M = 1) with rfl | rfl
    · simp
    · rw [sumOddWithPerimeterParts_one, sumDistinctWithPerimeterParts_one, Nat.sub_self,
        show oddExceptOneEvenWithPerimeter 1 = ∅ from
          Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
            have := two_le_perimeter_of_mem_oddExceptOneEven hp; omega,
        Finset.filter_empty, Finset.card_empty]
  · have hsplit := Finset.card_filter_add_card_filter_not (s := oddExceptOneEvenWithPerimeter M)
      (fun p ↦ 1 ∈ p.2.parts)
    have hbij : #((oddExceptOneEvenWithPerimeter M).filter fun p ↦ 1 ∈ p.2.parts) =
        cardOddExceptOneEvenWithPerimeter (M - 1) := by
      rw [cardOddExceptOneEvenWithPerimeter_def, ← Fintype.card_coe,
        Fintype.card_congr (oddExceptOneEvenWithOneEquiv M), Fintype.card_coe]
    have hsub := (sumOddWithPerimeterParts_sub_eq_nat hM2).1
    rw [cardOddExceptOneEvenWithPerimeter_def] at hsub; omega

/-- **Fixed-perimeter Beck-type companion identity**: for every `M : ℕ`, `(g(M) : ℤ) - h(M)`
equals `#((oddExceptOneEvenWithPerimeter M).filter fun p ↦ 1 ∉ p.2.parts)`. -/
theorem sumOddWithPerimeterParts_sub_eq_card_not_one (M : ℕ) :
    (sumOddWithPerimeterParts M : ℤ) - (sumDistinctWithPerimeterParts M : ℤ) =
      (#((oddExceptOneEvenWithPerimeter M).filter fun p ↦ 1 ∉ p.2.parts) : ℤ) := by
  have hle := sumDistinctWithPerimeterParts_le_sumOddWithPerimeterParts M
  have hnat := sumOddWithPerimeterParts_sub_eq_card_not_one_nat M; omega

private lemma g_succ2 (n : ℕ) : sumOddWithPerimeterParts (n + 2) =
    sumOddWithPerimeterParts (n + 1) + sumOddWithPerimeterParts n + Nat.fib (n + 1) :=
  sumOddWithPerimeterParts_rec (by omega)
private lemma h_succ2 (n : ℕ) : sumDistinctWithPerimeterParts (n + 2) =
    sumDistinctWithPerimeterParts (n + 1) + sumDistinctWithPerimeterParts n + Nat.fib n :=
  sumDistinctWithPerimeterParts_rec (by omega)
private lemma g1_succ2 (n : ℕ) : cardOddExceptOneEvenWithPerimeter (n + 2) =
    cardOddExceptOneEvenWithPerimeter (n + 1) + cardOddExceptOneEvenWithPerimeter n +
      Nat.fib (n + 1) := cardOddExceptOneEvenWithPerimeter_rec (by omega)

/-- Initial values of `g(M)`, `h(M)`, `g_1(M)`, `h_1(M)`, and `g(M) - h(M)` for `M = 1, ..., 8`. -/
theorem perimeter_beck_sequence_examples :
    [1, 2, 3, 4, 5, 6, 7, 8].map sumOddWithPerimeterParts = [1, 2, 4, 8, 15, 28, 51, 92] ∧
    [1, 2, 3, 4, 5, 6, 7, 8].map sumDistinctWithPerimeterParts = [1, 1, 3, 5, 10, 18, 33, 59] ∧
    [1, 2, 3, 4, 5, 6, 7, 8].map cardOddExceptOneEvenWithPerimeter = [0, 1, 2, 5, 10, 20, 38, 71] ∧
    [1, 2, 3, 4, 5, 6, 7, 8].map cardDistinctExceptOneRepeatedWithPerimeter =
      [0, 1, 2, 5, 10, 20, 38, 71] ∧
    [1, 2, 3, 4, 5, 6, 7, 8].map
        (fun M ↦ sumOddWithPerimeterParts M - sumDistinctWithPerimeterParts M) =
      [0, 1, 1, 3, 5, 10, 18, 33] := by
  simp only [List.map_cons, List.map_nil,
    ← cardOddExceptOneEvenWithPerimeter_eq_cardDistinctExceptOneRepeatedWithPerimeter,
    g_succ2, h_succ2, g1_succ2, Nat.zero_add, sumOddWithPerimeterParts_zero,
    sumOddWithPerimeterParts_one, sumDistinctWithPerimeterParts_zero,
    sumDistinctWithPerimeterParts_one, cardOddExceptOneEvenWithPerimeter_zero,
    cardOddExceptOneEvenWithPerimeter_one, Nat.fib_add_two, Nat.fib_zero, Nat.fib_one]
  norm_num

end Nat.Partition

end Papers.arxiv_2204_00105
