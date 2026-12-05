module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darlison Nyirenda, Molatelo Rapudi, "Some
   consequences of Glaisher's map and a generalization of Sylvester's theorem",
   arXiv:2209.10274 (v1), https://arxiv.org/abs/2209.10274. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.Combinatorics.Enumerative.PartitionStats

/-!
# Partition Sets, Order, and $(\mu, \gamma)$-Symmetric Partitions

Core partition sets, enumerative counts, 1-indexed part accessors, partition order, and
$(\mu, \gamma)$-symmetric partitions for Nyirenda and Rapudi, *Some consequences of Glaisher's
map and a generalization of Sylvester's theorem* (`arXiv:2209.10274v1`). All declarations hold
under standard Lean axioms.

## Main declarations

* `BSet`, `bCount`, `CSet`, `cCount`, `RSet`, `rCount`, `dCount`: regular and
  multiplicity-restricted partition sets and counts.
* `FSet`, `fCount`, `numDistinctEvenParts`, `FeSet`, `FoSet`, `fEven`, `fOdd`, `CModNineSet`,
  `cModNine`, `SelfConjugateSet`, `selfConjugateCount`: subpartition classes, parity-split
  counts, modulo-9 restricted partitions, and self-conjugate partitions.
* `partAt`, `count_parts_eq_count_sort`, `order`, `order_eq_sSup`, `tailList`, `expectedTail`,
  `IsMuGammaSymmetric`, `muGammaSymmetrics`, `gCount`, `gEven`, `gOdd`: 1-indexed parts,
  partition order, tail lists, and $(\mu, \gamma)$-symmetric partitions.
* `DistinctCongrSet`, `distinctCongrCount`, `mem_DistinctCongrSet_iff_smallestPart`,
  `CModSixteenEvenSet`, `cModSixteenEven`, `CModSixteenOddSet`, `cModSixteenOdd`:
  congruence-restricted target partition classes.

## Source correspondence

* Section 1 (`main.tex`, L46–56): $B(n, p, k)$, $b(n, p, k)$, $C(n, k, p)$, $c(n, k, p)$,
  $R(n, k)$, $r(n, k)$, and $d(n)$.
* Section 2 (`main.tex`, L74–212): $F(n, p, t)$, $f(n, p, t)$, $f_e(n, t)$, $f_o(n, t)$,
  $c(n, i)$ modulo $9$, and self-conjugate partitions.
* Section 3 (`main.tex`, , L214–367): Definition 3.1,
  Definition 3.2, $g(n, \mu, \gamma)$, $g_e(n, \mu, \gamma)$,
  $g_o(n, \mu, \gamma)$, target distinct congruence partitions, and modulo-16
  restricted partitions.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_10274

open scoped Finset

/-! ### Partition Sets and Counts (`BSet`, `CSet`, `RSet`, `dCount`) -/

/-- Partitions of `n` into parts not divisible by `p` and occurring `< k` times. -/
def BSet (n p k : ℕ) : Finset n.Partition :=
  Nat.Partition.restricted n (¬ p ∣ ·) ∩ Nat.Partition.countRestricted n k
theorem BSet_def (n p k : ℕ) :
    BSet n p k = Nat.Partition.restricted n (¬ p ∣ ·) ∩ Nat.Partition.countRestricted n k := by rfl

@[simp] theorem mem_BSet {n p k : ℕ} {lam : n.Partition} : lam ∈ BSet n p k ↔
    (∀ m ∈ lam.parts, ¬ p ∣ m) ∧ ∀ m ∈ lam.parts, lam.parts.count m < k := by
  simp [BSet_def, Nat.Partition.restricted, Nat.Partition.countRestricted]

/-- The count `b(n, p, k) = #(BSet n p k)`. -/
def bCount (n p k : ℕ) : ℕ := #(BSet n p k)
theorem bCount_def (n p k : ℕ) : bCount n p k = #(BSet n p k) := by rfl

@[simp] theorem bCount_zero_left (p k : ℕ) : bCount 0 p k = 1 := by
  have h : BSet 0 p k = {default} := by ext lam; simp [eq_iff_true_of_subsingleton]
  rw [bCount_def, h, Finset.card_singleton]

theorem BSet_two_eq_restricted_inter_distincts (n p : ℕ) :
    BSet n p 2 = Nat.Partition.restricted n (¬ p ∣ ·) ∩ Nat.Partition.distincts n := by
  rw [BSet_def, Nat.Partition.countRestricted_two]

theorem BSet_two_two_eq_oddDistincts (n : ℕ) : BSet n 2 2 = Nat.Partition.oddDistincts n := by
  rw [BSet_two_eq_restricted_inter_distincts, Nat.Partition.oddDistincts, Nat.Partition.odds]
  congr 1; ext lam; simp [Nat.Partition.restricted, even_iff_two_dvd]

@[simp] theorem bCount_two_two (n : ℕ) : bCount n 2 2 = #(Nat.Partition.oddDistincts n) := by
  rw [bCount_def, BSet_two_two_eq_oddDistincts]

theorem bCount_three_two_def (n : ℕ) :
    bCount n 3 2 = #(Nat.Partition.restricted n (¬ 3 ∣ ·) ∩ Nat.Partition.distincts n) := by
  rw [bCount_def, BSet_two_eq_restricted_inter_distincts]

/-- Partitions of `n` into parts not divisible by `k` and occurring `< p` times. -/
def CSet (n k p : ℕ) : Finset n.Partition :=
  Nat.Partition.restricted n (¬ k ∣ ·) ∩ Nat.Partition.countRestricted n p
theorem CSet_def (n k p : ℕ) :
    CSet n k p = Nat.Partition.restricted n (¬ k ∣ ·) ∩ Nat.Partition.countRestricted n p := by rfl

@[simp] theorem mem_CSet {n k p : ℕ} {lam : n.Partition} : lam ∈ CSet n k p ↔
    (∀ m ∈ lam.parts, ¬ k ∣ m) ∧ ∀ m ∈ lam.parts, lam.parts.count m < p := by
  simp [CSet_def, Nat.Partition.restricted, Nat.Partition.countRestricted]

/-- The count `c(n, k, p) = #(CSet n k p)`. -/
def cCount (n k p : ℕ) : ℕ := #(CSet n k p)
theorem cCount_def (n k p : ℕ) : cCount n k p = #(CSet n k p) := by rfl
theorem CSet_eq_BSet (n k p : ℕ) : CSet n k p = BSet n k p := by rfl
theorem cCount_eq_bCount (n k p : ℕ) : cCount n k p = bCount n k p := by rfl

/-- Partitions of `n` in which every part appears strictly fewer than `k` times. -/
def RSet (n k : ℕ) : Finset n.Partition := Nat.Partition.countRestricted n k
theorem RSet_def (n k : ℕ) : RSet n k = Nat.Partition.countRestricted n k := by rfl

@[simp] theorem mem_RSet {n k : ℕ} {lam : n.Partition} :
    lam ∈ RSet n k ↔ ∀ m ∈ lam.parts, lam.parts.count m < k := by
  simp [RSet_def, Nat.Partition.countRestricted]

/-- The count `r(n, k) = #(RSet n k)`. -/
def rCount (n k : ℕ) : ℕ := #(RSet n k)
theorem rCount_def (n k : ℕ) : rCount n k = #(RSet n k) := by rfl

theorem RSet_two_eq_distincts (n : ℕ) : RSet n 2 = Nat.Partition.distincts n := by
  rw [RSet_def, Nat.Partition.countRestricted_two]

/-- The number `d(n)` of partitions of `n` into distinct parts. -/
def dCount (n : ℕ) : ℕ := #(Nat.Partition.distincts n)
theorem dCount_def (n : ℕ) : dCount n = #(Nat.Partition.distincts n) := by rfl

@[simp] theorem rCount_two (n : ℕ) : rCount n 2 = dCount n := by
  rw [rCount_def, RSet_two_eq_distincts, dCount_def]

@[simp] theorem dCount_zero : dCount 0 = 1 := by
  have h : Nat.Partition.distincts 0 = {default} := by
    ext lam; simp [Nat.Partition.distincts, eq_iff_true_of_subsingleton]
  rw [dCount_def, h, Finset.card_singleton]

/-! ### `FSet`, Parity-Split Counts, `CModNineSet`, and `SelfConjugateSet` -/

/-- Partitions of `n` with `p`-multiples occurring `j * t` times (`1 ≤ j ≤ p - 1`) and
non-`p`-multiples occurring `< p * t` times. -/
def FSet (n p t : ℕ) : Finset n.Partition := Finset.univ.filter fun lam ↦ ∀ m ∈ lam.parts,
  (p ∣ m → ∃ j < p, 1 ≤ j ∧ lam.parts.count m = j * t) ∧ (¬ p ∣ m → lam.parts.count m < p * t)
theorem FSet_def (n p t : ℕ) : FSet n p t = Finset.univ.filter fun lam ↦ ∀ m ∈ lam.parts,
    (p ∣ m → ∃ j < p, 1 ≤ j ∧ lam.parts.count m = j * t) ∧
    (¬ p ∣ m → lam.parts.count m < p * t) := by rfl

@[simp] theorem mem_FSet {n p t : ℕ} {lam : n.Partition} : lam ∈ FSet n p t ↔
    ∀ m ∈ lam.parts, (p ∣ m → ∃ j, 1 ≤ j ∧ j ≤ p - 1 ∧ lam.parts.count m = j * t) ∧
      (¬ p ∣ m → lam.parts.count m < p * t) := by
  rw [FSet_def, Finset.mem_filter]
  refine (and_iff_right (Finset.mem_univ _)).trans (forall₂_congr fun _ _ ↦
    and_congr_left' (imp_congr_right fun _ ↦
      ⟨fun ⟨j, h1, h2, hc⟩ ↦ ⟨j, h2, by omega, hc⟩, fun ⟨j, h1, h2, hc⟩ ↦ ⟨j, by omega, h1, hc⟩⟩))

theorem mem_FSet_iff_forall_count {n p t : ℕ} (hp : 2 ≤ p) (ht : 1 ≤ t) {lam : n.Partition} :
    lam ∈ FSet n p t ↔ ∀ m : ℕ,
      (p ∣ m → ∃ j < p, lam.parts.count m = j * t) ∧ (¬ p ∣ m → lam.parts.count m < p * t) := by
  rw [mem_FSet]; refine ⟨fun h m ↦ ?_, fun h m hm ↦ ?_⟩
  · by_cases hm : m ∈ lam.parts
    · obtain ⟨h1, h2⟩ := h m hm
      exact ⟨fun hd ↦ let ⟨j, _, hj, hc⟩ := h1 hd; ⟨j, by omega, hc⟩, h2⟩
    · have hc : lam.parts.count m = 0 := Multiset.count_eq_zero.mpr hm
      exact ⟨fun _ ↦ ⟨0, by omega, by simp [hc]⟩, fun _ ↦ hc ▸ Nat.mul_pos (by omega) ht⟩
  · obtain ⟨h1, h2⟩ := h m; refine ⟨fun hd ↦ ?_, h2⟩
    obtain ⟨j, hjlt, hc⟩ := h1 hd
    have hpos : 0 < lam.parts.count m := Multiset.count_pos.mpr hm
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp only [zero_mul] at hc; omega
    · exact ⟨j, hj0, by omega, hc⟩

/-- The count `f(n, p, t) = #(FSet n p t)`. -/
def fCount (n p t : ℕ) : ℕ := #(FSet n p t)
theorem fCount_def (n p t : ℕ) : fCount n p t = #(FSet n p t) := by rfl

@[simp] theorem fCount_zero_left (p t : ℕ) : fCount 0 p t = 1 := by
  have h : FSet 0 p t = {default} := by ext lam; simp [eq_iff_true_of_subsingleton]
  rw [fCount_def, h, Finset.card_singleton]

/-- Number of distinct even part sizes in `lam`. -/
def numDistinctEvenParts {n : ℕ} (lam : n.Partition) : ℕ := (lam.parts.toFinset.filter Even).card
theorem numDistinctEvenParts_def {n : ℕ} (lam : n.Partition) :
    numDistinctEvenParts lam = (lam.parts.toFinset.filter Even).card := by rfl
@[simp] theorem numDistinctEvenParts_zero (lam : (0 : ℕ).Partition) :
    numDistinctEvenParts lam = 0 := by simp [numDistinctEvenParts_def]

/-- Partitions in `FSet n 2 t` with an even number of distinct even parts. -/
def FeSet (n t : ℕ) : Finset n.Partition :=
  (FSet n 2 t).filter fun lam ↦ Even (numDistinctEvenParts lam)
theorem FeSet_def (n t : ℕ) :
    FeSet n t = (FSet n 2 t).filter fun lam ↦ Even (numDistinctEvenParts lam) := by rfl
theorem mem_FeSet_iff {n t : ℕ} {lam : n.Partition} :
    lam ∈ FeSet n t ↔ lam ∈ FSet n 2 t ∧ Even (numDistinctEvenParts lam) := by simp [FeSet_def]

@[simp] theorem mem_FeSet {n t : ℕ} {lam : n.Partition} : lam ∈ FeSet n t ↔
    (∀ m ∈ lam.parts, (2 ∣ m → lam.parts.count m = t) ∧ (¬ 2 ∣ m → lam.parts.count m < 2 * t)) ∧
      Even (numDistinctEvenParts lam) := by
  rw [mem_FeSet_iff, mem_FSet]
  refine and_congr_left' (forall₂_congr fun m _ ↦ and_congr_left' (imp_congr_right fun _ ↦
    ⟨fun ⟨j, hj1, hj2, hc⟩ ↦ by simpa [(by omega : j = 1)] using hc,
      fun hc ↦ ⟨1, le_rfl, le_rfl, by simpa using hc⟩⟩))

/-- Partitions in `FSet n 2 t` with an odd number of distinct even parts. -/
def FoSet (n t : ℕ) : Finset n.Partition :=
  (FSet n 2 t).filter fun lam ↦ Odd (numDistinctEvenParts lam)
theorem FoSet_def (n t : ℕ) :
    FoSet n t = (FSet n 2 t).filter fun lam ↦ Odd (numDistinctEvenParts lam) := by rfl
theorem mem_FoSet_iff {n t : ℕ} {lam : n.Partition} :
    lam ∈ FoSet n t ↔ lam ∈ FSet n 2 t ∧ Odd (numDistinctEvenParts lam) := by simp [FoSet_def]

@[simp] theorem mem_FoSet {n t : ℕ} {lam : n.Partition} : lam ∈ FoSet n t ↔
    (∀ m ∈ lam.parts, (2 ∣ m → lam.parts.count m = t) ∧ (¬ 2 ∣ m → lam.parts.count m < 2 * t)) ∧
      Odd (numDistinctEvenParts lam) := by
  rw [mem_FoSet_iff, mem_FSet]
  refine and_congr_left' (forall₂_congr fun m _ ↦ and_congr_left' (imp_congr_right fun _ ↦
    ⟨fun ⟨j, hj1, hj2, hc⟩ ↦ by simpa [(by omega : j = 1)] using hc,
      fun hc ↦ ⟨1, le_rfl, le_rfl, by simpa using hc⟩⟩))

/-- The count `f_e(n, t) = #(FeSet n t)`. -/
def fEven (n t : ℕ) : ℕ := #(FeSet n t)
theorem fEven_def (n t : ℕ) : fEven n t = #(FeSet n t) := by rfl

/-- The count `f_o(n, t) = #(FoSet n t)`. -/
def fOdd (n t : ℕ) : ℕ := #(FoSet n t)
theorem fOdd_def (n t : ℕ) : fOdd n t = #(FoSet n t) := by rfl

theorem disjoint_FeSet_FoSet (n t : ℕ) : Disjoint (FeSet n t) (FoSet n t) := by
  rw [Finset.disjoint_left]
  exact fun _ h1 h2 ↦ Nat.not_odd_iff_even.mpr (mem_FeSet_iff.mp h1).2 (mem_FoSet_iff.mp h2).2

theorem FeSet_union_FoSet (n t : ℕ) : FeSet n t ∪ FoSet n t = FSet n 2 t := by
  ext lam; simp only [Finset.mem_union, mem_FeSet_iff, mem_FoSet_iff]
  exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦
    (Nat.even_or_odd (numDistinctEvenParts lam)).elim (fun he ↦ Or.inl ⟨h, he⟩)
      (fun ho ↦ Or.inr ⟨h, ho⟩)⟩

theorem fEven_add_fOdd (n t : ℕ) : fEven n t + fOdd n t = fCount n 2 t := by
  rw [fEven_def, fOdd_def, fCount_def, ← Finset.card_union_of_disjoint (disjoint_FeSet_FoSet n t),
    FeSet_union_FoSet]

theorem sum_neg_one_pow_numDistinctEvenParts {R : Type*} [Ring R] (n t : ℕ) :
    ∑ lam ∈ FSet n 2 t, (-1 : R) ^ numDistinctEvenParts lam = (fEven n t : R) - (fOdd n t : R) := by
  rw [← FeSet_union_FoSet, Finset.sum_union (disjoint_FeSet_FoSet n t), fEven_def, fOdd_def]
  have he : ∑ lam ∈ FeSet n t, (-1 : R) ^ numDistinctEvenParts lam = #(FeSet n t) := by
    rw [Finset.sum_congr rfl fun _ h ↦ ((mem_FeSet_iff.mp h).2).neg_one_pow,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have ho : ∑ lam ∈ FoSet n t, (-1 : R) ^ numDistinctEvenParts lam = -(#(FoSet n t) : R) := by
    rw [Finset.sum_congr rfl fun _ h ↦ ((mem_FoSet_iff.mp h).2).neg_one_pow,
      Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  rw [he, ho, sub_eq_add_neg]

/-- Partitions of `n` into parts not congruent to `0, ±i (mod 9)`. -/
def CModNineSet (n i : ℕ) : Finset n.Partition := Nat.Partition.restricted n fun m ↦
  (m : ZMod 9) ≠ 0 ∧ (m : ZMod 9) ≠ (i : ZMod 9) ∧ (m : ZMod 9) ≠ -(i : ZMod 9)
theorem CModNineSet_def (n i : ℕ) : CModNineSet n i = Nat.Partition.restricted n fun m ↦
    (m : ZMod 9) ≠ 0 ∧ (m : ZMod 9) ≠ (i : ZMod 9) ∧ (m : ZMod 9) ≠ -(i : ZMod 9) := by rfl

@[simp] theorem mem_CModNineSet {n i : ℕ} {lam : n.Partition} : lam ∈ CModNineSet n i ↔
    ∀ m ∈ lam.parts, (m : ZMod 9) ≠ 0 ∧ (m : ZMod 9) ≠ (i : ZMod 9) ∧
      (m : ZMod 9) ≠ -(i : ZMod 9) := by simp [CModNineSet_def, Nat.Partition.restricted]

/-- The count `c(n, i) = #(CModNineSet n i)`. -/
def cModNine (n i : ℕ) : ℕ := #(CModNineSet n i)
theorem cModNine_def (n i : ℕ) : cModNine n i = #(CModNineSet n i) := by rfl

@[simp] theorem cModNine_zero (i : ℕ) : cModNine 0 i = 1 := by
  have h : CModNineSet 0 i = {default} := by ext lam; simp [eq_iff_true_of_subsingleton]
  rw [cModNine_def, h, Finset.card_singleton]

/-- Self-conjugate partitions of `n`. -/
def SelfConjugateSet (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun lam ↦ lam.conjugate = lam
theorem SelfConjugateSet_def (n : ℕ) :
    SelfConjugateSet n = Finset.univ.filter fun lam ↦ lam.conjugate = lam := by rfl
@[simp] theorem mem_SelfConjugateSet {n : ℕ} {lam : n.Partition} :
    lam ∈ SelfConjugateSet n ↔ lam.conjugate = lam := by simp [SelfConjugateSet_def]

/-- Number of self-conjugate partitions of `n`. -/
def selfConjugateCount (n : ℕ) : ℕ := #(SelfConjugateSet n)
theorem selfConjugateCount_def (n : ℕ) : selfConjugateCount n = #(SelfConjugateSet n) := by rfl

@[simp] theorem selfConjugateCount_zero : selfConjugateCount 0 = 1 := by
  have h : SelfConjugateSet 0 = {default} := by ext lam; simp [eq_iff_true_of_subsingleton]
  rw [selfConjugateCount_def, h, Finset.card_singleton]

/-! ### 1-Indexed Parts, Order, Tail Lists, and $(\mu, \gamma)$-Symmetric Partitions -/

/-- The 1-indexed `i`-th largest part `λᵢ` of `lam` (`partAt lam 0 = 0`). -/
def partAt {n : ℕ} (lam : n.Partition) (i : ℕ) : ℕ :=
  if i = 0 then 0 else (YoungDiagram.ofPartition lam).rowLen (i - 1)
theorem partAt_def {n : ℕ} (lam : n.Partition) (i : ℕ) :
    partAt lam i = if i = 0 then 0 else (YoungDiagram.ofPartition lam).rowLen (i - 1) := by rfl
@[simp] theorem partAt_zero {n : ℕ} (lam : n.Partition) : partAt lam 0 = 0 := by rfl
@[simp] theorem partAt_succ {n : ℕ} (lam : n.Partition) (i : ℕ) :
    partAt lam (i + 1) = (lam.parts.sort (· ≥ ·)).getD i 0 := by
  simp [partAt_def, YoungDiagram.rowLen_ofPartition]

theorem partAt_eq_rowLen {n : ℕ} (lam : n.Partition) {i : ℕ} (hi : 1 ≤ i) :
    partAt lam i = (YoungDiagram.ofPartition lam).rowLen (i - 1) := by
  rw [partAt_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

theorem partAt_antitone {n : ℕ} (lam : n.Partition) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    partAt lam j ≤ partAt lam i := by
  rw [partAt_eq_rowLen lam hi, partAt_eq_rowLen lam (hi.trans hij)]
  exact (YoungDiagram.ofPartition lam).rowLen_anti (i - 1) (j - 1) (by omega)

theorem partAt_eq_zero_of_gt {n : ℕ} (lam : n.Partition) {i : ℕ} (hi : lam.parts.card < i) :
    partAt lam i = 0 := by
  rcases i with _ | k
  · omega
  · rw [partAt_succ, List.getD_eq_default _ _ (by rw [Multiset.length_sort]; omega)]

theorem partAt_pos_iff {n : ℕ} (lam : n.Partition) {i : ℕ} (hi : 1 ≤ i) :
    0 < partAt lam i ↔ i ≤ lam.parts.card := by
  rw [partAt_eq_rowLen lam hi, ← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen,
    YoungDiagram.colLen_zero_ofPartition]; omega

theorem partAt_conjugate {n : ℕ} (lam : n.Partition) {m : ℕ} (hm : 1 ≤ m) :
    partAt lam.conjugate m = (lam.parts.filter (m ≤ ·)).card := by
  rw [partAt_eq_rowLen lam.conjugate hm, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.rowLen_transpose, YoungDiagram.colLen_ofPartition]
  congr 1; exact Multiset.filter_congr fun _ _ ↦ by omega

theorem le_partAt_iff {n : ℕ} (lam : n.Partition) {i m : ℕ} (hi : 1 ≤ i) (hm : 1 ≤ m) :
    m ≤ partAt lam i ↔ i ≤ (lam.parts.filter (m ≤ ·)).card := by
  rw [partAt_eq_rowLen lam hi]
  have hmem : m - 1 < (YoungDiagram.ofPartition lam).rowLen (i - 1) ↔
      i - 1 < (YoungDiagram.ofPartition lam).colLen (m - 1) := by
    rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
  have hflt : lam.parts.filter (m - 1 < ·) = lam.parts.filter (m ≤ ·) :=
    Multiset.filter_congr fun _ _ ↦ by omega
  rw [YoungDiagram.colLen_ofPartition, hflt] at hmem; omega

theorem sum_partAt {n : ℕ} (lam : n.Partition) :
    ∑ i ∈ Finset.Icc 1 lam.parts.card, partAt lam i = n := by
  have h : ∑ i ∈ Finset.Icc 1 lam.parts.card, partAt lam i =
      ∑ i ∈ Finset.range lam.parts.card, (YoungDiagram.ofPartition lam).rowLen i := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [add_comm 1 i, partAt_eq_rowLen lam (by omega), Nat.add_sub_cancel]
  rw [h, ← YoungDiagram.colLen_zero_ofPartition lam,
    ← YoungDiagram.card_eq_sum_range_rowLen _ le_rfl, YoungDiagram.card_ofPartition]

theorem count_parts_eq_count_sort {n : ℕ} (lam : n.Partition) (m : ℕ) :
    lam.parts.count m = (lam.parts.sort (· ≥ ·)).count m := by
  rw [← Multiset.coe_count m (lam.parts.sort (· ≥ ·)), Multiset.sort_eq]

private theorem count_list_eq_card_range_getD (l : List ℕ) (m : ℕ) :
    l.count m = #{i ∈ Finset.range l.length | l.getD i 0 = m} := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, Finset.card_filter, Finset.sum_range_succ',
      List.getD_cons_zero, List.getD_cons_succ, List.count_cons, beq_iff_eq] at ih ⊢
    rw [ih]

theorem count_parts_eq_card_filter_partAt {n : ℕ} (lam : n.Partition) (m : ℕ) :
    lam.parts.count m = #{i ∈ Finset.Icc 1 lam.parts.card | partAt lam i = m} := by
  rw [count_parts_eq_count_sort, count_list_eq_card_range_getD, Multiset.length_sort]
  refine Finset.card_bij (fun i _ ↦ i + 1)
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hi ⊢
      exact ⟨⟨by omega, by omega⟩, by simpa [partAt_succ] using hi.2⟩)
    (fun _ _ _ _ h ↦ by omega) (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hi
      exact ⟨i - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by rw [← partAt_succ, Nat.sub_add_cancel hi.1.1]; exact hi.2⟩, by omega⟩)

/-- The order (Durfee square side length) of a partition `lam`. -/
def order {n : ℕ} (lam : n.Partition) : ℕ := lam.durfee
theorem order_def {n : ℕ} (lam : n.Partition) : order lam = lam.durfee := by rfl
@[simp] theorem order_eq_zero_iff {n : ℕ} (lam : n.Partition) : order lam = 0 ↔ n = 0 :=
  Nat.Partition.durfee_eq_zero_iff lam
theorem le_order_iff {n d : ℕ} {lam : n.Partition} :
    d ≤ order lam ↔ d ≤ (lam.parts.filter (d ≤ ·)).card := Nat.Partition.le_durfee_iff
@[simp] theorem order_conjugate {n : ℕ} (lam : n.Partition) : order lam.conjugate = order lam :=
  Nat.Partition.durfee_conjugate lam
theorem order_sq_le {n : ℕ} (lam : n.Partition) : order lam ^ 2 ≤ n :=
  Nat.Partition.durfee_sq_le lam
theorem order_le_card_parts {n : ℕ} (lam : n.Partition) : order lam ≤ lam.parts.card :=
  (le_order_iff.mp le_rfl).trans (Multiset.card_le_card (Multiset.filter_le _ _))

theorem le_order_iff_le_partAt {n : ℕ} {lam : n.Partition} {i : ℕ} (hi : 1 ≤ i) :
    i ≤ order lam ↔ i ≤ partAt lam i := by
  rw [order_def, Nat.Partition.durfee_def, partAt_eq_rowLen lam hi]
  have h : i - 1 < (YoungDiagram.ofPartition lam).durfee ↔
      i - 1 < (YoungDiagram.ofPartition lam).rowLen (i - 1) := by
    rw [YoungDiagram.lt_durfee_iff, YoungDiagram.mem_iff_lt_rowLen]
  omega

theorem partAt_order_ge {n : ℕ} {lam : n.Partition} (hs : 1 ≤ order lam) :
    order lam ≤ partAt lam (order lam) := (le_order_iff_le_partAt hs).mp le_rfl

theorem partAt_succ_order_le {n : ℕ} (lam : n.Partition) :
    partAt lam (order lam + 1) ≤ order lam := by
  by_contra! hgt; have := (le_order_iff_le_partAt (by omega)).mpr hgt; omega

/-- For `n > 0`, the order of `lam` equals the supremum of `{i : ℕ | 1 ≤ i ∧ i ≤ partAt lam i}`. -/
theorem order_eq_sSup {n : ℕ} (hn : 0 < n) (lam : n.Partition) :
    order lam = sSup {i : ℕ | 1 ≤ i ∧ i ≤ partAt lam i} := by
  have hs : 1 ≤ order lam := by
    by_contra! h0; have hz : order lam = 0 := by omega
    rw [order_eq_zero_iff] at hz; omega
  have hset : {i : ℕ | 1 ≤ i ∧ i ≤ partAt lam i} = Set.Icc 1 (order lam) := by
    ext i; simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, (le_order_iff_le_partAt h1).mpr h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, (le_order_iff_le_partAt h1).mp h2⟩⟩
  rw [hset]
  exact le_antisymm (le_csSup ⟨order lam, fun _ h ↦ h.2⟩ ⟨hs, le_rfl⟩)
    (csSup_le ⟨1, ⟨le_rfl, hs⟩⟩ fun _ h ↦ h.2)

/-- Tail list `(λ_{s+1}, λ_{s+2}, ...)` of sorted parts beyond `s = order lam`. -/
def tailList {n : ℕ} (lam : n.Partition) : List ℕ := (lam.parts.sort (· ≥ ·)).drop (order lam)
theorem tailList_def {n : ℕ} (lam : n.Partition) :
    tailList lam = (lam.parts.sort (· ≥ ·)).drop (order lam) := by rfl

theorem take_order_sort_parts {n : ℕ} (lam : n.Partition) :
    (lam.parts.sort (· ≥ ·)).take (order lam) =
      (List.range (order lam)).map fun i ↦ partAt lam (i + 1) := by
  refine List.ext_getElem (by simp [order_le_card_parts lam]) fun i _ _ ↦ ?_
  simp only [List.getElem_take, List.getElem_map, List.getElem_range, partAt_succ]
  rw [List.getD_eq_getElem]

theorem take_order_append_tailList {n : ℕ} (lam : n.Partition) :
    (lam.parts.sort (· ≥ ·)).take (order lam) ++ tailList lam = lam.parts.sort (· ≥ ·) := by
  rw [tailList_def, List.take_append_drop]

theorem tailList_sortedGE {n : ℕ} (lam : n.Partition) : (tailList lam).SortedGE := by
  rw [tailList_def]; exact (List.Pairwise.drop (Multiset.pairwise_sort lam.parts (· ≥ ·))).sortedGE

theorem mem_tailList_bounds {n : ℕ} {lam : n.Partition} {m : ℕ} (hm : m ∈ tailList lam) :
    1 ≤ m ∧ m ≤ order lam := by
  rw [tailList_def] at hm
  have hm_pos : 1 ≤ m := lam.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.mem_of_mem_drop hm))
  obtain ⟨k, hklt, rfl⟩ := List.mem_iff_getElem.mp hm
  have hk_sum : order lam + k < (lam.parts.sort (· ≥ ·)).length := by
    rw [List.length_drop] at hklt; omega
  rw [List.getElem_drop] at hm_pos ⊢
  have hle : (lam.parts.sort (· ≥ ·))[order lam + k] ≤ (lam.parts.sort (· ≥ ·))[order lam] :=
    (Multiset.pairwise_sort lam.parts (· ≥ ·)).sortedGE.getElem_ge_getElem_of_le (by omega)
  have hhead : (lam.parts.sort (· ≥ ·))[order lam] = partAt lam (order lam + 1) := by
    rw [partAt_succ, List.getD_eq_getElem]
  exact ⟨hm_pos, hle.trans (hhead ▸ partAt_succ_order_le lam)⟩

theorem count_tailList_of_order_lt {n : ℕ} (lam : n.Partition) {m : ℕ} (hm : order lam < m) :
    (tailList lam).count m = 0 :=
  List.count_eq_zero.mpr fun hmem ↦ hm.not_ge (mem_tailList_bounds hmem).2

theorem count_tailList_of_lt_order {n : ℕ} (lam : n.Partition) {m : ℕ} (hm : m < order lam) :
    (tailList lam).count m = lam.parts.count m := by
  have htake : ((lam.parts.sort (· ≥ ·)).take (order lam)).count m = 0 := by
    rw [take_order_sort_parts, List.count_eq_zero, List.mem_map]
    rintro ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
    have hge : order lam ≤ partAt lam (i + 1) :=
      (partAt_order_ge (by omega)).trans (partAt_antitone lam (by omega) (by omega))
    omega
  have hsplit := congrArg (List.count m) (take_order_append_tailList lam)
  rw [List.count_append, htake, zero_add, ← count_parts_eq_count_sort] at hsplit; exact hsplit

/-- Expected sorted tail list beyond row `s` for parameters `(μ, γ)` and part-size function `f`. -/
def expectedTail (μ γ s : ℕ) (f : ℕ → ℕ) : List ℕ :=
  if s = 0 then [] else if s = 1 then List.replicate ((μ - 1) * (f 1 - 1) + γ) 1
  else List.replicate ((μ - 1) * (f s - s) + γ) s ++
    ((List.range' 1 (s - 1)).reverse).flatMap fun j ↦
      List.replicate ((μ - 1) * (f j - f (j + 1) + 1) - 1) j
theorem expectedTail_def (μ γ s : ℕ) (f : ℕ → ℕ) : expectedTail μ γ s f =
    if s = 0 then [] else if s = 1 then List.replicate ((μ - 1) * (f 1 - 1) + γ) 1
    else List.replicate ((μ - 1) * (f s - s) + γ) s ++
      ((List.range' 1 (s - 1)).reverse).flatMap fun j ↦
        List.replicate ((μ - 1) * (f j - f (j + 1) + 1) - 1) j := by rfl
@[simp] theorem expectedTail_zero (μ γ : ℕ) (f : ℕ → ℕ) : expectedTail μ γ 0 f = [] := by
  simp [expectedTail_def]
@[simp] theorem expectedTail_one (μ γ : ℕ) (f : ℕ → ℕ) :
    expectedTail μ γ 1 f = List.replicate ((μ - 1) * (f 1 - 1) + γ) 1 := by simp [expectedTail_def]

theorem expectedTail_pos (μ γ : ℕ) {s : ℕ} (hs : 1 ≤ s) (f : ℕ → ℕ) :
    expectedTail μ γ s f = List.replicate ((μ - 1) * (f s - s) + γ) s ++
      ((List.range' 1 (s - 1)).reverse).flatMap fun j ↦
        List.replicate ((μ - 1) * (f j - f (j + 1) + 1) - 1) j := by
  rcases eq_or_lt_of_le hs with rfl | hgt
  · simp
  · rw [expectedTail_def, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

private theorem count_flatMap_replicate {α : Type*} [DecidableEq α]
    (l : List α) (hl : l.Nodup) (c : α → ℕ) (m : α) :
    (l.flatMap fun j ↦ List.replicate (c j) j).count m = if m ∈ l then c m else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.flatMap_cons, List.count_append, List.count_replicate, List.mem_cons]
    rw [ih hl.2]; by_cases hma : m = a
    · subst hma; simp [hl.1]
    · simp [hma, Ne.symm hma]

private theorem count_expectedTail_pos_aux (μ γ : ℕ) {s : ℕ} (hs : 1 ≤ s) (f : ℕ → ℕ) (m : ℕ) :
    (expectedTail μ γ s f).count m = (if m = s then (μ - 1) * (f s - s) + γ else 0) +
      if m ∈ (List.range' 1 (s - 1)).reverse then
        (μ - 1) * (f m - f (m + 1) + 1) - 1 else 0 := by
  rw [expectedTail_pos μ γ hs, List.count_append, List.count_replicate,
    count_flatMap_replicate _ (List.nodup_reverse.mpr List.nodup_range')]
  congr 1; by_cases h : m = s
  · subst h; simp
  · simp [h, Ne.symm h]

theorem count_expectedTail_zero (μ γ s : ℕ) (f : ℕ → ℕ) : (expectedTail μ γ s f).count 0 = 0 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · rw [count_expectedTail_pos_aux _ _ hs]; simp only [List.mem_reverse, List.mem_range'_1]
    split_ifs <;> omega

theorem count_expectedTail_of_lt (μ γ s : ℕ) (f : ℕ → ℕ) {m : ℕ} (hm : s < m) :
    (expectedTail μ γ s f).count m = 0 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · rw [count_expectedTail_pos_aux _ _ hs]; simp only [List.mem_reverse, List.mem_range'_1]
    split_ifs <;> omega

theorem count_expectedTail_self (μ γ : ℕ) {s : ℕ} (hs : 1 ≤ s) (f : ℕ → ℕ) :
    (expectedTail μ γ s f).count s = (μ - 1) * (f s - s) + γ := by
  rw [count_expectedTail_pos_aux _ _ hs]; simp only [List.mem_reverse, List.mem_range'_1]
  split_ifs <;> omega

theorem count_expectedTail_of_pos_of_lt (μ γ s : ℕ) (f : ℕ → ℕ) {m : ℕ}
    (hm1 : 1 ≤ m) (hms : m < s) :
    (expectedTail μ γ s f).count m = (μ - 1) * (f m - f (m + 1) + 1) - 1 := by
  rw [count_expectedTail_pos_aux _ _ (by omega)]
  simp only [List.mem_reverse, List.mem_range'_1]; split_ifs <;> omega

private theorem sortedGE_replicate (k a : ℕ) : (List.replicate k a).SortedGE := by
  induction k with
  | zero => exact List.sortedGE_nil
  | succ k ih =>
    rw [List.replicate_succ, List.sortedGE_cons]
    exact ⟨fun _ hb ↦ by rw [List.eq_of_mem_replicate hb], ih⟩

private theorem sortedGE_flatMap_replicate {l : List ℕ} (hl : l.SortedGE) (c : ℕ → ℕ) :
    (l.flatMap fun j ↦ List.replicate (c j) j).SortedGE := by
  induction l with
  | nil => exact List.sortedGE_nil
  | cons a l ih =>
    rw [List.flatMap_cons, List.sortedGE_append]
    refine ⟨sortedGE_replicate (c a) a, ih hl.pairwise.tail.sortedGE, fun x hx y hy ↦ ?_⟩
    rw [List.eq_of_mem_replicate hx]; obtain ⟨b, hb, hyb⟩ := List.mem_flatMap.mp hy
    rw [List.eq_of_mem_replicate hyb]; exact hl.pairwise.rel_head_tail hb

theorem expectedTail_sortedGE (μ γ s : ℕ) (f : ℕ → ℕ) : (expectedTail μ γ s f).SortedGE := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [expectedTail_zero]; exact List.sortedGE_nil
  · have hrev : ((List.range' 1 (s - 1)).reverse).SortedGE := by
      rw [List.sortedGE_iff_pairwise, List.pairwise_reverse]
      exact (List.pairwise_lt_range' (s := 1) (n := s - 1) (step := 1) (by omega)).imp fun h ↦ h.le
    rw [expectedTail_pos μ γ hs, List.sortedGE_append]
    refine ⟨sortedGE_replicate _ s, sortedGE_flatMap_replicate hrev _, fun x hx y hy ↦ ?_⟩
    rw [List.eq_of_mem_replicate hx]; obtain ⟨j, hj, hyj⟩ := List.mem_flatMap.mp hy
    rw [List.eq_of_mem_replicate hyj]; simp only [List.mem_reverse, List.mem_range'_1] at hj; omega

theorem sum_expectedTail (μ γ : ℕ) {s : ℕ} (hs : 1 ≤ s) (f : ℕ → ℕ) :
    (expectedTail μ γ s f).sum = s * ((μ - 1) * (f s - s) + γ) +
      ∑ j ∈ Finset.Ico 1 s, j * ((μ - 1) * (f j - f (j + 1) + 1) - 1) := by
  rw [expectedTail_pos μ γ hs, List.sum_append, List.sum_replicate, smul_eq_mul, mul_comm _ s]
  congr 1
  have hflat (l : List ℕ) (c : ℕ → ℕ) :
      (l.flatMap fun j ↦ List.replicate (c j) j).sum = (l.map fun j ↦ j * c j).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp [List.flatMap_cons, List.sum_append, List.sum_replicate, smul_eq_mul, ih, mul_comm _ a]
  rw [hflat, List.map_reverse, List.sum_reverse, ← List.sum_toFinset _ List.nodup_range']
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j; simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_Ico]; omega

/-- A partition `lam` is `(μ, γ)`-symmetric if its tail equals
`expectedTail μ γ (order lam) (partAt lam)`. -/
def IsMuGammaSymmetric (μ γ : ℕ) {n : ℕ} (lam : n.Partition) : Prop :=
  tailList lam = expectedTail μ γ (order lam) (partAt lam)
theorem isMuGammaSymmetric_def (μ γ : ℕ) {n : ℕ} (lam : n.Partition) :
    IsMuGammaSymmetric μ γ lam ↔ tailList lam = expectedTail μ γ (order lam) (partAt lam) := by rfl

/-- Decidability of `IsMuGammaSymmetric μ γ`. -/
instance decidablePred_isMuGammaSymmetric (μ γ n : ℕ) :
    DecidablePred (IsMuGammaSymmetric μ γ (n := n)) :=
  fun lam ↦ inferInstanceAs (Decidable (tailList lam = expectedTail μ γ (order lam) (partAt lam)))

theorem count_tailList_self_of_isMuGammaSymmetric {μ γ n : ℕ} {lam : n.Partition}
    (h : IsMuGammaSymmetric μ γ lam) (hs : 1 ≤ order lam) :
    (tailList lam).count (order lam) = (μ - 1) * (partAt lam (order lam) - order lam) + γ := by
  rw [(isMuGammaSymmetric_def μ γ lam).mp h, count_expectedTail_self μ γ hs]

theorem count_tailList_of_lt_of_isMuGammaSymmetric {μ γ n : ℕ} {lam : n.Partition}
    (h : IsMuGammaSymmetric μ γ lam) {m : ℕ} (hm1 : 1 ≤ m) (hms : m < order lam) :
    (tailList lam).count m = (μ - 1) * (partAt lam m - partAt lam (m + 1) + 1) - 1 := by
  rw [(isMuGammaSymmetric_def μ γ lam).mp h, count_expectedTail_of_pos_of_lt μ γ _ _ hm1 hms]

theorem count_parts_lt_order_of_isMuGammaSymmetric {μ γ n : ℕ} {lam : n.Partition}
    (h : IsMuGammaSymmetric μ γ lam) {m : ℕ} (hm1 : 1 ≤ m) (hms : m < order lam) :
    lam.parts.count m = (μ - 1) * (partAt lam m - partAt lam (m + 1) + 1) - 1 := by
  rw [← count_tailList_of_lt_order lam hms, count_tailList_of_lt_of_isMuGammaSymmetric h hm1 hms]

theorem isMuGammaSymmetric_iff_count_tailList {μ γ n : ℕ} {lam : n.Partition}
    (hs : 1 ≤ order lam) : IsMuGammaSymmetric μ γ lam ↔
      (tailList lam).count (order lam) = (μ - 1) * (partAt lam (order lam) - order lam) + γ ∧
      ∀ m ∈ Finset.Ico 1 (order lam),
        (tailList lam).count m = (μ - 1) * (partAt lam m - partAt lam (m + 1) + 1) - 1 := by
  refine ⟨fun h ↦ ⟨count_tailList_self_of_isMuGammaSymmetric h hs, fun m hm ↦
    count_tailList_of_lt_of_isMuGammaSymmetric h (Finset.mem_Ico.mp hm).1
      (Finset.mem_Ico.mp hm).2⟩, fun ⟨hself, hlt⟩ ↦ ?_⟩
  rw [isMuGammaSymmetric_def]
  refine List.Perm.eq_of_sortedGE (tailList_sortedGE lam) (expectedTail_sortedGE μ γ _ _)
    (List.perm_iff_count.mpr fun m ↦ ?_)
  rcases lt_trichotomy m (order lam) with hm_lt | rfl | hm_gt
  · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [count_expectedTail_zero, List.count_eq_zero]
      exact fun hmem ↦ (by omega : ¬ 1 ≤ 0) (mem_tailList_bounds hmem).1
    · rw [hlt m (Finset.mem_Ico.mpr ⟨hm_pos, hm_lt⟩),
        count_expectedTail_of_pos_of_lt μ γ _ _ hm_pos hm_lt]
  · rw [hself, count_expectedTail_self μ γ hs]
  · rw [count_tailList_of_order_lt lam hm_gt, count_expectedTail_of_lt _ _ _ _ hm_gt]

/-- The finset of `(μ, γ)`-symmetric partitions of `n`. -/
def muGammaSymmetrics (n μ γ : ℕ) : Finset n.Partition :=
  Finset.univ.filter (IsMuGammaSymmetric μ γ)
theorem muGammaSymmetrics_def (n μ γ : ℕ) :
    muGammaSymmetrics n μ γ = Finset.univ.filter (IsMuGammaSymmetric μ γ) := by rfl
@[simp] theorem mem_muGammaSymmetrics {n μ γ : ℕ} {lam : n.Partition} :
    lam ∈ muGammaSymmetrics n μ γ ↔ IsMuGammaSymmetric μ γ lam := by simp [muGammaSymmetrics_def]

/-- The count `g(n, μ, γ) = #(muGammaSymmetrics n μ γ)`. -/
def gCount (n μ γ : ℕ) : ℕ := #(muGammaSymmetrics n μ γ)
theorem gCount_def (n μ γ : ℕ) : gCount n μ γ = #(muGammaSymmetrics n μ γ) := by rfl

/-- The count `g_e(n, μ, γ)` of `(μ, γ)`-symmetric partitions of `n` with even order. -/
def gEven (n μ γ : ℕ) : ℕ := #((muGammaSymmetrics n μ γ).filter fun lam ↦ Even (order lam))
theorem gEven_def (n μ γ : ℕ) :
    gEven n μ γ = #((muGammaSymmetrics n μ γ).filter fun lam ↦ Even (order lam)) := by rfl

/-- The count `g_o(n, μ, γ)` of `(μ, γ)`-symmetric partitions of `n` with odd order. -/
def gOdd (n μ γ : ℕ) : ℕ := #((muGammaSymmetrics n μ γ).filter fun lam ↦ Odd (order lam))
theorem gOdd_def (n μ γ : ℕ) :
    gOdd n μ γ = #((muGammaSymmetrics n μ γ).filter fun lam ↦ Odd (order lam)) := by rfl

theorem gCount_eq_gEven_add_gOdd (n μ γ : ℕ) : gCount n μ γ = gEven n μ γ + gOdd n μ γ := by
  rw [gCount_def, gEven_def, gOdd_def]
  have hdisj : Disjoint ((muGammaSymmetrics n μ γ).filter fun lam ↦ Even (order lam))
      ((muGammaSymmetrics n μ γ).filter fun lam ↦ Odd (order lam)) := by
    rw [Finset.disjoint_left]
    exact fun _ h1 h2 ↦
      Nat.not_odd_iff_even.mpr (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext lam; simp only [Finset.mem_union, Finset.mem_filter]
  exact ⟨fun h ↦ (Nat.even_or_odd (order lam)).elim (fun he ↦ Or.inl ⟨h, he⟩)
    (fun ho ↦ Or.inr ⟨h, ho⟩), fun h ↦ h.elim And.left And.left⟩

/-- Partitions of `n` into distinct parts congruent to `1 + γ (mod μ)` and at least `γ + 1`. -/
def DistinctCongrSet (n μ γ : ℕ) : Finset n.Partition := Nat.Partition.distincts n ∩
  Nat.Partition.restricted n fun m ↦ (m : ZMod μ) = (1 + γ : ZMod μ) ∧ γ + 1 ≤ m
theorem DistinctCongrSet_def (n μ γ : ℕ) : DistinctCongrSet n μ γ = Nat.Partition.distincts n ∩
    Nat.Partition.restricted n fun m ↦ (m : ZMod μ) = (1 + γ : ZMod μ) ∧ γ + 1 ≤ m := by rfl

@[simp] theorem mem_DistinctCongrSet {n μ γ : ℕ} {lam : n.Partition} :
    lam ∈ DistinctCongrSet n μ γ ↔
      lam.parts.Nodup ∧ ∀ m ∈ lam.parts, (m : ZMod μ) = (1 + γ : ZMod μ) ∧ γ + 1 ≤ m := by
  simp [DistinctCongrSet_def, Nat.Partition.distincts, Nat.Partition.restricted]

/-- For `n > 0`, membership in `DistinctCongrSet n μ γ` is equivalent to distinct parts congruent
to `1 + γ (mod μ)` whose smallest part is at least `γ + 1`. -/
theorem mem_DistinctCongrSet_iff_smallestPart {n μ γ : ℕ} (hn : 0 < n) {lam : n.Partition} :
    lam ∈ DistinctCongrSet n μ γ ↔
      lam.parts.Nodup ∧ (∀ m ∈ lam.parts, (m : ZMod μ) = (1 + γ : ZMod μ)) ∧
        γ + 1 ≤ lam.smallestPart := by
  rw [mem_DistinctCongrSet]
  refine and_congr_right' ⟨fun h ↦ ⟨fun m hm ↦ (h m hm).1,
    (h _ (lam.smallestPart_mem_parts hn)).2⟩, fun ⟨h1, h2⟩ m hm ↦
    ⟨h1 m hm, h2.trans (lam.smallestPart_le_of_mem hm)⟩⟩

theorem part_congr_iff_exists {μ γ m : ℕ} :
    ((m : ZMod μ) = (1 + γ : ZMod μ) ∧ γ + 1 ≤ m) ↔ ∃ k : ℕ, m = μ * k + γ + 1 := by
  refine ⟨fun ⟨hmod, hle⟩ ↦ ?_, fun ⟨k, h⟩ ↦ ?_⟩
  · rw [← Nat.cast_one, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff] at hmod
    have hmod' : γ + 1 ≡ m [MOD μ] := by rw [add_comm 1 γ] at hmod; exact hmod.symm
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp hmod'; exact ⟨k, by omega⟩
  · subst h; refine ⟨?_, by omega⟩
    have hm : ((μ * k + γ + 1 : ℕ) : ZMod μ) = (μ : ZMod μ) * k + (1 + γ : ZMod μ) := by
      push_cast; ring
    rw [hm, ZMod.natCast_self, zero_mul, zero_add]

theorem mem_distinctCongrSet_iff_exists {n μ γ : ℕ} {lam : n.Partition} :
    lam ∈ DistinctCongrSet n μ γ ↔
      lam.parts.Nodup ∧ ∀ m ∈ lam.parts, ∃ k : ℕ, m = μ * k + γ + 1 := by
  rw [mem_DistinctCongrSet]
  exact and_congr_right' (forall₂_congr fun _ _ ↦ part_congr_iff_exists)

/-- The count `#(DistinctCongrSet n μ γ)`. -/
def distinctCongrCount (n μ γ : ℕ) : ℕ := #(DistinctCongrSet n μ γ)
theorem distinctCongrCount_def (n μ γ : ℕ) :
    distinctCongrCount n μ γ = #(DistinctCongrSet n μ γ) := by rfl

/-- Partitions of `n` into parts not congruent to `0, ±1, ±6, ±7, 8 (mod 16)`. -/
def CModSixteenEvenSet (n : ℕ) : Finset n.Partition := Nat.Partition.restricted n fun m ↦
  ¬ (m : ZMod 16) ∈ ({0, 1, -1, 6, -6, 7, -7, 8} : Finset (ZMod 16))
theorem CModSixteenEvenSet_def (n : ℕ) : CModSixteenEvenSet n = Nat.Partition.restricted n fun m ↦
    ¬ (m : ZMod 16) ∈ ({0, 1, -1, 6, -6, 7, -7, 8} : Finset (ZMod 16)) := by rfl
theorem mem_CModSixteenEvenSet_iff {n : ℕ} {lam : n.Partition} : lam ∈ CModSixteenEvenSet n ↔
    ∀ m ∈ lam.parts, ¬ (m : ZMod 16) ∈ ({0, 1, -1, 6, -6, 7, -7, 8} : Finset (ZMod 16)) := by
  simp [CModSixteenEvenSet_def, Nat.Partition.restricted]

@[simp] theorem mem_CModSixteenEvenSet {n : ℕ} {lam : n.Partition} : lam ∈ CModSixteenEvenSet n ↔
    ∀ m ∈ lam.parts, (m : ZMod 16) ≠ 0 ∧ (m : ZMod 16) ≠ 1 ∧ (m : ZMod 16) ≠ -1 ∧
      (m : ZMod 16) ≠ 6 ∧ (m : ZMod 16) ≠ -6 ∧ (m : ZMod 16) ≠ 7 ∧
      (m : ZMod 16) ≠ -7 ∧ (m : ZMod 16) ≠ 8 := by
  rw [mem_CModSixteenEvenSet_iff]; exact forall₂_congr fun m _ ↦ by simp [not_or]

/-- The count `#(CModSixteenEvenSet n)`. -/
def cModSixteenEven (n : ℕ) : ℕ := #(CModSixteenEvenSet n)
theorem cModSixteenEven_def (n : ℕ) : cModSixteenEven n = #(CModSixteenEvenSet n) := by rfl

/-- Partitions of `n` into parts not congruent to `0, ±2, ±3, ±5, 8 (mod 16)`. -/
def CModSixteenOddSet (n : ℕ) : Finset n.Partition := Nat.Partition.restricted n fun m ↦
  ¬ (m : ZMod 16) ∈ ({0, 2, -2, 3, -3, 5, -5, 8} : Finset (ZMod 16))
theorem CModSixteenOddSet_def (n : ℕ) : CModSixteenOddSet n = Nat.Partition.restricted n fun m ↦
    ¬ (m : ZMod 16) ∈ ({0, 2, -2, 3, -3, 5, -5, 8} : Finset (ZMod 16)) := by rfl
theorem mem_CModSixteenOddSet_iff {n : ℕ} {lam : n.Partition} : lam ∈ CModSixteenOddSet n ↔
    ∀ m ∈ lam.parts, ¬ (m : ZMod 16) ∈ ({0, 2, -2, 3, -3, 5, -5, 8} : Finset (ZMod 16)) := by
  simp [CModSixteenOddSet_def, Nat.Partition.restricted]

@[simp] theorem mem_CModSixteenOddSet {n : ℕ} {lam : n.Partition} : lam ∈ CModSixteenOddSet n ↔
    ∀ m ∈ lam.parts, (m : ZMod 16) ≠ 0 ∧ (m : ZMod 16) ≠ 2 ∧ (m : ZMod 16) ≠ -2 ∧
      (m : ZMod 16) ≠ 3 ∧ (m : ZMod 16) ≠ -3 ∧ (m : ZMod 16) ≠ 5 ∧
      (m : ZMod 16) ≠ -5 ∧ (m : ZMod 16) ≠ 8 := by
  rw [mem_CModSixteenOddSet_iff]; exact forall₂_congr fun m _ ↦ by simp [not_or]

/-- The count `#(CModSixteenOddSet n)`. -/
def cModSixteenOdd (n : ℕ) : ℕ := #(CModSixteenOddSet n)
theorem cModSixteenOdd_def (n : ℕ) : cModSixteenOdd n = #(CModSixteenOddSet n) := by rfl

end Papers.arxiv_2209_10274
