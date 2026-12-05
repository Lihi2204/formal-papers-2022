module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiyou Li, Sicheng Zhao, "Combinatorial
   meaning of the number of the even parts in a partition of $n$ into distinct parts",
   arXiv:2207.03661, https://arxiv.org/abs/2207.03661. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import PaperLib.Combinatorics.Enumerative.GlaisherBijection

import Mathlib.Algebra.BigOperators.Ring.Multiset

/-!
# Definitions and Parity Correspondence (`arXiv:2207.03661`)

This module formalizes Definitions 1.1–1.4, Definition 2.2, and Lemma 2.3 from:

- **Title**: *Combinatorial meaning of the number of the even parts in a partition of $n$ into
  distinct parts*
- **Authors**: Jiyou Li, Sicheng Zhao
- **Source**: `arXiv:2207.03661` (2022)

## Main declarations

- `Papers.arxiv_2207_03661.distinctCount`, `Papers.arxiv_2207_03661.distinctCountInt`,
  `Papers.arxiv_2207_03661.distinctAvoids`, `Papers.arxiv_2207_03661.distinctAvoidCount`,
  `Papers.arxiv_2207_03661.distinctAvoidCountInt`: $N(n)$ and $N_{\hat{m}}(n)$ (Definition 1.1).
- `Papers.arxiv_2207_03661.evenPartsInDistincts`,
  `Papers.arxiv_2207_03661.distinctEvenPartPairs`: $a(n)$ and $A(n)$ (Definition 1.2).
- `Papers.arxiv_2207_03661.HasUniqueEvenPart`, `Papers.arxiv_2207_03661.uniqueEvenPart`,
  `Papers.arxiv_2207_03661.uniqueEvenOddLen`, `Papers.arxiv_2207_03661.uniqueEvenEvenLen`,
  `Papers.arxiv_2207_03661.bOdd`, `Papers.arxiv_2207_03661.bEven`,
  `Papers.arxiv_2207_03661.bDiff`: $B_o(n)$, $B_e(n)$, $b_o(n)$, $b_e(n)$, and $b(n)$
  (Definition 1.3).
- `Papers.arxiv_2207_03661.HasUniqueRepeatedPart`,
  `Papers.arxiv_2207_03661.uniqueRepeatedPart`,
  `Papers.arxiv_2207_03661.uniqueRepeatedOdd`,
  `Papers.arxiv_2207_03661.uniqueRepeatedEven`, `Papers.arxiv_2207_03661.cOdd`,
  `Papers.arxiv_2207_03661.cEven`, `Papers.arxiv_2207_03661.cDiff`: $C_o(n)$, $C_e(n)$,
  $c_o(n)$, $c_e(n)$, and $c(n)$ (Definition 1.4).
- `Papers.arxiv_2207_03661.uniqueEvenOddMult`,
  `Papers.arxiv_2207_03661.uniqueEvenEvenMult`, `Papers.arxiv_2207_03661.bPrimeOdd`,
  `Papers.arxiv_2207_03661.bPrimeEven`, `Papers.arxiv_2207_03661.bPrimeDiff`: $B_o'(n)$,
  $B_e'(n)$, $b_o'(n)$, $b_e'(n)$, and $b'(n)$ (Definition 2.2).
- `Papers.arxiv_2207_03661.uniqueEvenOddLen_eq_of_even`,
  `Papers.arxiv_2207_03661.uniqueEvenOddLen_eq_of_odd`,
  `Papers.arxiv_2207_03661.uniqueEvenEvenLen_eq_of_even`,
  `Papers.arxiv_2207_03661.uniqueEvenEvenLen_eq_of_odd`,
  `Papers.arxiv_2207_03661.neg_one_pow_mul_bDiff_eq_bPrimeDiff`: Lemma 2.3 and parity
  relations.

## Source correspondence

- `main.tex:144-149`: `distinctCount`, `distinctCountInt`, `distinctAvoids`,
  `distinctAvoidCount`, `distinctAvoidCountInt`.
- `main.tex:152-155, 360`: `evenPartsInDistincts`, `distinctEvenPartPairs`,
  `card_distinctEvenPartPairs`.
- `main.tex:159-167`: `HasUniqueEvenPart`, `uniqueEvenPart`,
  `uniqueEvenOddLen`, `uniqueEvenEvenLen`, `bOdd`, `bEven`, `bDiff`.
- `main.tex:171-179`: `HasUniqueRepeatedPart`, `uniqueRepeatedPart`,
  `uniqueRepeatedOdd`, `uniqueRepeatedEven`, `cOdd`, `cEven`, `cDiff`.
- `main.tex:226-234`: `uniqueEvenOddMult`, `uniqueEvenEvenMult`,
  `bPrimeOdd`, `bPrimeEven`, `bPrimeDiff`.
- `main.tex:241-265`: `uniqueEvenOddLen_eq_of_even`,
  `uniqueEvenOddLen_eq_of_odd`, `uniqueEvenEvenLen_eq_of_even`,
  `uniqueEvenEvenLen_eq_of_odd`, `neg_one_pow_mul_bDiff_eq_bPrimeDiff`.
- `main.tex:157, 169, 181, 206-212, 236`: Section 1 & Definition 2.2 worked examples at $n = 6$
  and $n = 7$.

## Formalization Notes

None for the definitions and Lemma 2.3 in this module.
-/

@[expose] public section

namespace Papers.arxiv_2207_03661

open scoped Finset

/-! ### Definition 1.1: Distinct Partitions and Part Avoidance -/

/-- The number `N(n)` of partitions of `n` into distinct parts. -/
def distinctCount (n : ℕ) : ℕ :=
  #(Nat.Partition.distincts n)

/-- Unfolding equation for `distinctCount`. -/
theorem distinctCount_def (n : ℕ) : distinctCount n = #(Nat.Partition.distincts n) := rfl

@[simp]
theorem distinctCount_zero : distinctCount 0 = 1 := by
  simp [distinctCount, Nat.Partition.distincts]

/-- Integer-indexed extension of `N(n)` that returns `0` when `n < 0`. -/
def distinctCountInt (n : ℤ) : ℕ :=
  if 0 ≤ n then distinctCount n.toNat else 0

/-- Unfolding equation for `distinctCountInt`. -/
theorem distinctCountInt_def (n : ℤ) :
    distinctCountInt n = if 0 ≤ n then distinctCount n.toNat else 0 := rfl

@[simp]
theorem distinctCountInt_ofNat (n : ℕ) : distinctCountInt (n : ℤ) = distinctCount n := by
  simp [distinctCountInt]

@[simp]
theorem distinctCountInt_of_neg {n : ℤ} (hn : n < 0) : distinctCountInt n = 0 := by
  simp [distinctCountInt, hn.not_ge]

/-- The finset of distinct partitions of `n` avoiding the part `m`. -/
def distinctAvoids (n m : ℕ) : Finset n.Partition :=
  (Nat.Partition.distincts n).filter (fun p ↦ m ∉ p.parts)

/-- Unfolding equation for `distinctAvoids`. -/
theorem distinctAvoids_def (n m : ℕ) :
    distinctAvoids n m = (Nat.Partition.distincts n).filter (fun p ↦ m ∉ p.parts) := rfl

@[simp]
theorem mem_distinctAvoids {n m : ℕ} {p : n.Partition} :
    p ∈ distinctAvoids n m ↔ p ∈ Nat.Partition.distincts n ∧ m ∉ p.parts := by
  simp [distinctAvoids]

/-- The number `N_{\hat{m}}(n)` of partitions of `n` into distinct parts avoiding `m`. -/
def distinctAvoidCount (n m : ℕ) : ℕ :=
  #(distinctAvoids n m)

/-- Unfolding equation for `distinctAvoidCount`. -/
theorem distinctAvoidCount_def (n m : ℕ) : distinctAvoidCount n m = #(distinctAvoids n m) := rfl

@[simp]
theorem distinctAvoidCount_zero (m : ℕ) : distinctAvoidCount 0 m = 1 := by
  have huniv : distinctAvoids 0 m = Finset.univ := by
    ext p
    simp [Nat.Partition.distincts]
  simp [distinctAvoidCount, huniv]

/-- Integer-indexed extension of `N_{\hat{m}}(n)` that returns `0` when `n < 0`. -/
def distinctAvoidCountInt (n : ℤ) (m : ℕ) : ℕ :=
  if 0 ≤ n then distinctAvoidCount n.toNat m else 0

/-- Unfolding equation for `distinctAvoidCountInt`. -/
theorem distinctAvoidCountInt_def (n : ℤ) (m : ℕ) :
    distinctAvoidCountInt n m = if 0 ≤ n then distinctAvoidCount n.toNat m else 0 := rfl

@[simp]
theorem distinctAvoidCountInt_ofNat (n m : ℕ) :
    distinctAvoidCountInt (n : ℤ) m = distinctAvoidCount n m := by
  simp [distinctAvoidCountInt]

@[simp]
theorem distinctAvoidCountInt_of_neg {n : ℤ} (hn : n < 0) (m : ℕ) :
    distinctAvoidCountInt n m = 0 := by
  simp [distinctAvoidCountInt, hn.not_ge]

/-! ### Even Parts in Distinct Partitions -/

/-- The total number `a(n)` of even parts across all distinct partitions of `n`. -/
def evenPartsInDistincts (n : ℕ) : ℕ :=
  ∑ p ∈ Nat.Partition.distincts n, (p.parts.filter Even).card

/-- Unfolding equation for `evenPartsInDistincts`. -/
theorem evenPartsInDistincts_def (n : ℕ) :
    evenPartsInDistincts n = ∑ p ∈ Nat.Partition.distincts n, (p.parts.filter Even).card := rfl

@[simp]
theorem evenPartsInDistincts_zero : evenPartsInDistincts 0 = 0 := by
  simp [evenPartsInDistincts]

/-- The finset `A(n)` of pairs `(λ, 2k)` where `λ` is a distinct partition of `n` and `2k` is an
even part of `λ`. -/
def distinctEvenPartPairs (n : ℕ) : Finset (n.Partition × ℕ) :=
  (Nat.Partition.distincts n).biUnion fun p ↦ (p.parts.toFinset.filter Even).image (p, ·)

/-- Unfolding equation for `distinctEvenPartPairs`. -/
theorem distinctEvenPartPairs_def (n : ℕ) :
    distinctEvenPartPairs n =
      (Nat.Partition.distincts n).biUnion fun p ↦ (p.parts.toFinset.filter Even).image (p, ·) :=
  rfl

@[simp]
theorem mem_distinctEvenPartPairs {n : ℕ} {x : n.Partition × ℕ} :
    x ∈ distinctEvenPartPairs n ↔
      x.1 ∈ Nat.Partition.distincts n ∧ Even x.2 ∧ x.2 ∈ x.1.parts := by
  simp only [distinctEvenPartPairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Multiset.mem_toFinset]
  constructor
  · rintro ⟨p, hp, e, ⟨hemem, heeven⟩, rfl⟩
    exact ⟨hp, heeven, hemem⟩
  · rintro ⟨hp, heeven, hemem⟩
    exact ⟨x.1, hp, x.2, ⟨hemem, heeven⟩, Prod.ext rfl rfl⟩

/-- `|A(n)| = a(n)`: the number of pairs `(λ, 2k)` with `λ` distinct and `2k ∈ λ` equals
`evenPartsInDistincts n`. -/
@[simp]
theorem card_distinctEvenPartPairs (n : ℕ) :
    #(distinctEvenPartPairs n) = evenPartsInDistincts n := by
  rw [distinctEvenPartPairs_def, Finset.card_biUnion]
  · rw [evenPartsInDistincts_def]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).2)]
    have hnodup : p.parts.Nodup := by
      simp only [Nat.Partition.distincts, Finset.mem_filter] at hp
      exact hp.2
    have hfnodup : (p.parts.filter Even).Nodup := hnodup.filter Even
    rw [← Multiset.toFinset_card_of_nodup hfnodup]
    congr 1
    ext x
    simp
  · intro p _ q _ hpq
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxp hxq
    simp only [Finset.mem_image] at hxp hxq
    rcases hxp with ⟨a, _, rfl⟩
    rcases hxq with ⟨b, _, hb⟩
    exact hpq (Prod.mk.inj hb).1.symm

/-! ### Partitions with a Unique Even Part Value -/

/-- Predicate holding when the set of distinct even part sizes appearing in `p` has cardinality
exactly `1`. -/
def HasUniqueEvenPart {n : ℕ} (p : n.Partition) : Prop :=
  (p.parts.toFinset.filter Even).card = 1

/-- Decidability instance for `HasUniqueEvenPart`. -/
instance instDecidableHasUniqueEvenPart {n : ℕ} (p : n.Partition) :
    Decidable (HasUniqueEvenPart p) :=
  inferInstanceAs (Decidable ((p.parts.toFinset.filter Even).card = 1))

/-- Unfolding equation for `HasUniqueEvenPart`. -/
theorem hasUniqueEvenPart_def {n : ℕ} (p : n.Partition) :
    HasUniqueEvenPart p ↔ (p.parts.toFinset.filter Even).card = 1 :=
  Iff.rfl

/-- Existential characterization of `HasUniqueEvenPart`. -/
theorem hasUniqueEvenPart_iff_exists {n : ℕ} {p : n.Partition} :
    HasUniqueEvenPart p ↔ ∃ e ∈ p.parts, Even e ∧ ∀ x ∈ p.parts, Even x → x = e := by
  rw [HasUniqueEvenPart, Finset.card_eq_one]
  constructor
  · rintro ⟨e, he⟩
    have hmem : e ∈ p.parts.toFinset.filter Even := by rw [he]; simp
    simp only [Finset.mem_filter, Multiset.mem_toFinset] at hmem
    refine ⟨e, hmem.1, hmem.2, fun x hx hxe ↦ ?_⟩
    have hxmem : x ∈ p.parts.toFinset.filter Even := by
      simp only [Finset.mem_filter, Multiset.mem_toFinset]
      exact ⟨hx, hxe⟩
    rw [he, Finset.mem_singleton] at hxmem
    exact hxmem
  · rintro ⟨e, hemem, heeven, huniq⟩
    refine ⟨e, ?_⟩
    ext x
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Finset.mem_singleton]
    exact ⟨fun ⟨hx, hxe⟩ ↦ huniq x hx hxe, fun h ↦ h ▸ ⟨hemem, heeven⟩⟩

/-- When `HasUniqueEvenPart p` holds, extracts the unique even part value of `p` computably as
the sum over the singleton set `p.parts.toFinset.filter Even`. -/
def uniqueEvenPart {n : ℕ} (p : n.Partition) : ℕ :=
  (p.parts.toFinset.filter Even).sum id

/-- If `e` is the unique even part value occurring in `p`, then `uniqueEvenPart p = e`. -/
theorem uniqueEvenPart_eq_of {n : ℕ} {p : n.Partition} {e : ℕ} (he : e ∈ p.parts)
    (heven : Even e) (huniq : ∀ x ∈ p.parts, Even x → x = e) :
    uniqueEvenPart p = e := by
  have hsing : p.parts.toFinset.filter Even = {e} := by
    ext x
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Finset.mem_singleton]
    exact ⟨fun ⟨hx, hxe⟩ ↦ huniq x hx hxe, fun h ↦ h ▸ ⟨he, heven⟩⟩
  simp [uniqueEvenPart, hsing]

/-- Under `HasUniqueEvenPart p`, `uniqueEvenPart p` belongs to `p.parts`. -/
theorem uniqueEvenPart_mem_parts {n : ℕ} {p : n.Partition} (hp : HasUniqueEvenPart p) :
    uniqueEvenPart p ∈ p.parts := by
  rcases hasUniqueEvenPart_iff_exists.mp hp with ⟨e, he, heven, huniq⟩
  rwa [uniqueEvenPart_eq_of he heven huniq]

/-- Under `HasUniqueEvenPart p`, `uniqueEvenPart p` is even. -/
theorem even_uniqueEvenPart {n : ℕ} {p : n.Partition} (hp : HasUniqueEvenPart p) :
    Even (uniqueEvenPart p) := by
  rcases hasUniqueEvenPart_iff_exists.mp hp with ⟨e, he, heven, huniq⟩
  rwa [uniqueEvenPart_eq_of he heven huniq]

/-- Under `HasUniqueEvenPart p`, `uniqueEvenPart p` is positive. -/
theorem uniqueEvenPart_pos {n : ℕ} {p : n.Partition} (hp : HasUniqueEvenPart p) :
    0 < uniqueEvenPart p :=
  p.parts_pos (uniqueEvenPart_mem_parts hp)

/-- Under `HasUniqueEvenPart p`, every even part of `p` equals `uniqueEvenPart p`. -/
theorem eq_uniqueEvenPart_of_mem_of_even {n : ℕ} {p : n.Partition} (hp : HasUniqueEvenPart p)
    {x : ℕ} (hx : x ∈ p.parts) (hxe : Even x) : x = uniqueEvenPart p := by
  rcases hasUniqueEvenPart_iff_exists.mp hp with ⟨e, he, heven, huniq⟩
  rw [uniqueEvenPart_eq_of he heven huniq]
  exact huniq x hx hxe

/-- The finset `B_o(n)` of partitions of `n` into an odd number of parts whose set of even parts
has cardinality `1`. -/
def uniqueEvenOddLen (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ HasUniqueEvenPart p ∧ Odd p.parts.card

/-- The finset `B_e(n)` of partitions of `n` into an even number of parts whose set of even parts
has cardinality `1`. -/
def uniqueEvenEvenLen (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ HasUniqueEvenPart p ∧ Even p.parts.card

@[simp]
theorem mem_uniqueEvenOddLen {n : ℕ} {p : n.Partition} :
    p ∈ uniqueEvenOddLen n ↔ HasUniqueEvenPart p ∧ Odd p.parts.card := by
  simp [uniqueEvenOddLen]

@[simp]
theorem mem_uniqueEvenEvenLen {n : ℕ} {p : n.Partition} :
    p ∈ uniqueEvenEvenLen n ↔ HasUniqueEvenPart p ∧ Even p.parts.card := by
  simp [uniqueEvenEvenLen]

/-- `b_o(n) = |B_o(n)|`, the number of partitions of `n` into an odd number of parts having a
unique even part value. -/
def bOdd (n : ℕ) : ℕ := #(uniqueEvenOddLen n)

/-- `b_e(n) = |B_e(n)|`, the number of partitions of `n` into an even number of parts having a
unique even part value. -/
def bEven (n : ℕ) : ℕ := #(uniqueEvenEvenLen n)

/-- `b(n) = b_o(n) - b_e(n)` as an integer. -/
def bDiff (n : ℕ) : ℤ := (bOdd n : ℤ) - (bEven n : ℤ)

theorem bOdd_def (n : ℕ) : bOdd n = #(uniqueEvenOddLen n) := rfl
theorem bEven_def (n : ℕ) : bEven n = #(uniqueEvenEvenLen n) := rfl
theorem bDiff_def (n : ℕ) : bDiff n = (bOdd n : ℤ) - (bEven n : ℤ) := rfl

/-! ### Partitions with a Unique Repeated Part -/

/-- Predicate holding when `p` has exactly one repeated part value. -/
def HasUniqueRepeatedPart {n : ℕ} (p : n.Partition) : Prop :=
  (p.parts.toFinset.filter fun x ↦ 2 ≤ p.parts.count x).card = 1

/-- Decidability instance for `HasUniqueRepeatedPart`. -/
instance instDecidableHasUniqueRepeatedPart {n : ℕ} (p : n.Partition) :
    Decidable (HasUniqueRepeatedPart p) :=
  inferInstanceAs (Decidable ((p.parts.toFinset.filter fun x ↦ 2 ≤ p.parts.count x).card = 1))

/-- Unfolding equation for `HasUniqueRepeatedPart`. -/
theorem hasUniqueRepeatedPart_def {n : ℕ} (p : n.Partition) :
    HasUniqueRepeatedPart p ↔
      (p.parts.toFinset.filter fun x ↦ 2 ≤ p.parts.count x).card = 1 :=
  Iff.rfl

/-- Existential characterization of `HasUniqueRepeatedPart`. -/
theorem hasUniqueRepeatedPart_iff_exists {n : ℕ} {p : n.Partition} :
    HasUniqueRepeatedPart p ↔
      ∃ r ∈ p.parts, 2 ≤ p.parts.count r ∧ ∀ y ∈ p.parts, 2 ≤ p.parts.count y → y = r := by
  rw [HasUniqueRepeatedPart, Finset.card_eq_one]
  constructor
  · rintro ⟨r, hr⟩
    have hmem : r ∈ p.parts.toFinset.filter (fun x ↦ 2 ≤ p.parts.count x) := by rw [hr]; simp
    simp only [Finset.mem_filter, Multiset.mem_toFinset] at hmem
    refine ⟨r, hmem.1, hmem.2, fun y hy hy2 ↦ ?_⟩
    have hymem : y ∈ p.parts.toFinset.filter (fun x ↦ 2 ≤ p.parts.count x) := by
      simp only [Finset.mem_filter, Multiset.mem_toFinset]
      exact ⟨hy, hy2⟩
    rw [hr, Finset.mem_singleton] at hymem
    exact hymem
  · rintro ⟨r, hrmem, hr2, huniq⟩
    refine ⟨r, ?_⟩
    ext y
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Finset.mem_singleton]
    exact ⟨fun ⟨hy, hy2⟩ ↦ huniq y hy hy2, fun h ↦ h ▸ ⟨hrmem, hr2⟩⟩

/-- When `HasUniqueRepeatedPart p` holds, extracts the unique repeated part value of `p`
computably as the sum over the singleton set `p.parts.toFinset.filter (2 ≤ p.parts.count ·)`. -/
def uniqueRepeatedPart {n : ℕ} (p : n.Partition) : ℕ :=
  (p.parts.toFinset.filter fun x ↦ 2 ≤ p.parts.count x).sum id

/-- If `r` is the unique repeated part value occurring in `p`, then `uniqueRepeatedPart p = r`. -/
theorem uniqueRepeatedPart_eq_of {n : ℕ} {p : n.Partition} {r : ℕ} (hr : r ∈ p.parts)
    (hr2 : 2 ≤ p.parts.count r) (huniq : ∀ y ∈ p.parts, 2 ≤ p.parts.count y → y = r) :
    uniqueRepeatedPart p = r := by
  have hsing : p.parts.toFinset.filter (fun x ↦ 2 ≤ p.parts.count x) = {r} := by
    ext y
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Finset.mem_singleton]
    exact ⟨fun ⟨hy, hy2⟩ ↦ huniq y hy hy2, fun h ↦ h ▸ ⟨hr, hr2⟩⟩
  simp [uniqueRepeatedPart, hsing]

/-- Under `HasUniqueRepeatedPart p`, `uniqueRepeatedPart p` belongs to `p.parts`. -/
theorem uniqueRepeatedPart_mem_parts {n : ℕ} {p : n.Partition} (hp : HasUniqueRepeatedPart p) :
    uniqueRepeatedPart p ∈ p.parts := by
  rcases hasUniqueRepeatedPart_iff_exists.mp hp with ⟨r, hr, hr2, huniq⟩
  rwa [uniqueRepeatedPart_eq_of hr hr2 huniq]

/-- Under `HasUniqueRepeatedPart p`, `uniqueRepeatedPart p` occurs with multiplicity at least `2`.
-/
theorem two_le_count_uniqueRepeatedPart {n : ℕ} {p : n.Partition}
    (hp : HasUniqueRepeatedPart p) : 2 ≤ p.parts.count (uniqueRepeatedPart p) := by
  rcases hasUniqueRepeatedPart_iff_exists.mp hp with ⟨r, hr, hr2, huniq⟩
  rwa [uniqueRepeatedPart_eq_of hr hr2 huniq]

/-- Under `HasUniqueRepeatedPart p`, every part occurring at least twice equals
`uniqueRepeatedPart p`. -/
theorem eq_uniqueRepeatedPart_of_two_le_count {n : ℕ} {p : n.Partition}
    (hp : HasUniqueRepeatedPart p) {y : ℕ} (hy2 : 2 ≤ p.parts.count y) :
    y = uniqueRepeatedPart p := by
  have hy : y ∈ p.parts := Multiset.count_pos.mp (by omega)
  rcases hasUniqueRepeatedPart_iff_exists.mp hp with ⟨r, hr, hr2, huniq⟩
  rw [uniqueRepeatedPart_eq_of hr hr2 huniq]
  exact huniq y hy hy2

/-- The finset `C_o(n)` of partitions of `n` in which exactly one part is repeated and that
repeated part is odd. -/
def uniqueRepeatedOdd (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ HasUniqueRepeatedPart p ∧ Odd (uniqueRepeatedPart p)

/-- The finset `C_e(n)` of partitions of `n` in which exactly one part is repeated and that
repeated part is even. -/
def uniqueRepeatedEven (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ HasUniqueRepeatedPart p ∧ Even (uniqueRepeatedPart p)

@[simp]
theorem mem_uniqueRepeatedOdd {n : ℕ} {p : n.Partition} :
    p ∈ uniqueRepeatedOdd n ↔ HasUniqueRepeatedPart p ∧ Odd (uniqueRepeatedPart p) := by
  simp [uniqueRepeatedOdd]

@[simp]
theorem mem_uniqueRepeatedEven {n : ℕ} {p : n.Partition} :
    p ∈ uniqueRepeatedEven n ↔ HasUniqueRepeatedPart p ∧ Even (uniqueRepeatedPart p) := by
  simp [uniqueRepeatedEven]

theorem mem_uniqueRepeatedOdd_iff_exists {n : ℕ} {p : n.Partition} :
    p ∈ uniqueRepeatedOdd n ↔
      ∃ r ∈ p.parts, 2 ≤ p.parts.count r ∧ Odd r ∧ ∀ y ∈ p.parts, 2 ≤ p.parts.count y → y = r := by
  rw [mem_uniqueRepeatedOdd]
  constructor
  · rintro ⟨hp, hodd⟩
    exact ⟨uniqueRepeatedPart p, uniqueRepeatedPart_mem_parts hp,
      two_le_count_uniqueRepeatedPart hp, hodd,
      fun y _ hy2 ↦ eq_uniqueRepeatedPart_of_two_le_count hp hy2⟩
  · rintro ⟨r, hr, hr2, hodd, huniq⟩
    refine ⟨hasUniqueRepeatedPart_iff_exists.mpr ⟨r, hr, hr2, huniq⟩, ?_⟩
    rwa [uniqueRepeatedPart_eq_of hr hr2 huniq]

theorem mem_uniqueRepeatedEven_iff_exists {n : ℕ} {p : n.Partition} :
    p ∈ uniqueRepeatedEven n ↔
      ∃ r ∈ p.parts, 2 ≤ p.parts.count r ∧ Even r ∧ ∀ y ∈ p.parts, 2 ≤ p.parts.count y → y = r := by
  rw [mem_uniqueRepeatedEven]
  constructor
  · rintro ⟨hp, heven⟩
    exact ⟨uniqueRepeatedPart p, uniqueRepeatedPart_mem_parts hp,
      two_le_count_uniqueRepeatedPart hp, heven,
      fun y _ hy2 ↦ eq_uniqueRepeatedPart_of_two_le_count hp hy2⟩
  · rintro ⟨r, hr, hr2, heven, huniq⟩
    refine ⟨hasUniqueRepeatedPart_iff_exists.mpr ⟨r, hr, hr2, huniq⟩, ?_⟩
    rwa [uniqueRepeatedPart_eq_of hr hr2 huniq]

/-- `c_o(n) = |C_o(n)|`, the number of partitions of `n` with a unique repeated part that is odd.
-/
def cOdd (n : ℕ) : ℕ := #(uniqueRepeatedOdd n)

/-- `c_e(n) = |C_e(n)|`, the number of partitions of `n` with a unique repeated part that is even.
-/
def cEven (n : ℕ) : ℕ := #(uniqueRepeatedEven n)

/-- `c(n) = c_o(n) - c_e(n)` as an integer. -/
def cDiff (n : ℕ) : ℤ := (cOdd n : ℤ) - (cEven n : ℤ)

theorem cOdd_def (n : ℕ) : cOdd n = #(uniqueRepeatedOdd n) := rfl
theorem cEven_def (n : ℕ) : cEven n = #(uniqueRepeatedEven n) := rfl
theorem cDiff_def (n : ℕ) : cDiff n = (cOdd n : ℤ) - (cEven n : ℤ) := rfl

/-! ### Multiplicity-Parity Variants `B_o'(n)` and `B_e'(n)` -/

/-- The finset `B_o'(n)` of partitions of `n` in which the set of even parts has cardinality `1`
and that unique even part occurs an odd number of times. -/
def uniqueEvenOddMult (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ HasUniqueEvenPart p ∧ Odd (p.parts.count (uniqueEvenPart p))

/-- The finset `B_e'(n)` of partitions of `n` in which the set of even parts has cardinality `1`
and that unique even part occurs an even number of times. -/
def uniqueEvenEvenMult (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ HasUniqueEvenPart p ∧ Even (p.parts.count (uniqueEvenPart p))

@[simp]
theorem mem_uniqueEvenOddMult {n : ℕ} {p : n.Partition} :
    p ∈ uniqueEvenOddMult n ↔
      HasUniqueEvenPart p ∧ Odd (p.parts.count (uniqueEvenPart p)) := by
  simp [uniqueEvenOddMult]

@[simp]
theorem mem_uniqueEvenEvenMult {n : ℕ} {p : n.Partition} :
    p ∈ uniqueEvenEvenMult n ↔
      HasUniqueEvenPart p ∧ Even (p.parts.count (uniqueEvenPart p)) := by
  simp [uniqueEvenEvenMult]

theorem mem_uniqueEvenOddMult_iff_exists {n : ℕ} {p : n.Partition} :
    p ∈ uniqueEvenOddMult n ↔
      ∃ e ∈ p.parts, Even e ∧ Odd (p.parts.count e) ∧ ∀ x ∈ p.parts, Even x → x = e := by
  rw [mem_uniqueEvenOddMult]
  constructor
  · rintro ⟨hp, hodd⟩
    exact ⟨uniqueEvenPart p, uniqueEvenPart_mem_parts hp, even_uniqueEvenPart hp, hodd,
      fun x hx hxe ↦ eq_uniqueEvenPart_of_mem_of_even hp hx hxe⟩
  · rintro ⟨e, he, heven, hodd, huniq⟩
    refine ⟨hasUniqueEvenPart_iff_exists.mpr ⟨e, he, heven, huniq⟩, ?_⟩
    rwa [uniqueEvenPart_eq_of he heven huniq]

theorem mem_uniqueEvenEvenMult_iff_exists {n : ℕ} {p : n.Partition} :
    p ∈ uniqueEvenEvenMult n ↔
      ∃ e ∈ p.parts, Even e ∧ Even (p.parts.count e) ∧ ∀ x ∈ p.parts, Even x → x = e := by
  rw [mem_uniqueEvenEvenMult]
  constructor
  · rintro ⟨hp, heven⟩
    exact ⟨uniqueEvenPart p, uniqueEvenPart_mem_parts hp, even_uniqueEvenPart hp, heven,
      fun x hx hxe ↦ eq_uniqueEvenPart_of_mem_of_even hp hx hxe⟩
  · rintro ⟨e, he, heven, heven_cnt, huniq⟩
    refine ⟨hasUniqueEvenPart_iff_exists.mpr ⟨e, he, heven, huniq⟩, ?_⟩
    rwa [uniqueEvenPart_eq_of he heven huniq]

/-- `b_o'(n) = |B_o'(n)|`, the number of partitions of `n` with a unique even part value occurring
an odd number of times. -/
def bPrimeOdd (n : ℕ) : ℕ := #(uniqueEvenOddMult n)

/-- `b_e'(n) = |B_e'(n)|`, the number of partitions of `n` with a unique even part value occurring
an even number of times. -/
def bPrimeEven (n : ℕ) : ℕ := #(uniqueEvenEvenMult n)

/-- `b'(n) = b_o'(n) - b_e'(n)` as an integer. -/
def bPrimeDiff (n : ℕ) : ℤ := (bPrimeOdd n : ℤ) - (bPrimeEven n : ℤ)

theorem bPrimeOdd_def (n : ℕ) : bPrimeOdd n = #(uniqueEvenOddMult n) := rfl
theorem bPrimeEven_def (n : ℕ) : bPrimeEven n = #(uniqueEvenEvenMult n) := rfl
theorem bPrimeDiff_def (n : ℕ) : bPrimeDiff n = (bPrimeOdd n : ℤ) - (bPrimeEven n : ℤ) := rfl

/-! ### Parity Identification of `B_o, B_e` with `B_o', B_e'` -/

private theorem even_sum_iff_even_card_of_odd_parts {s : Multiset ℕ} (hs : ∀ x ∈ s, Odd x) :
    Even s.sum ↔ Even s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : Odd a := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ x ∈ s, Odd x := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.even_add, Nat.even_add_one]
    rw [ih hs']
    have hnot : ¬ Even a := Nat.not_even_iff_odd.mpr ha
    tauto

private theorem even_parts_split_of_hasUniqueEvenPart {n : ℕ} {p : n.Partition}
    (hp : HasUniqueEvenPart p) :
    p.parts.filter Even =
      Multiset.replicate (p.parts.count (uniqueEvenPart p)) (uniqueEvenPart p) := by
  ext x
  rw [Multiset.count_filter, Multiset.count_replicate]
  split_ifs with hxe hx_eq1 hx_eq2
  · subst hx_eq1; rfl
  · by_cases hmem : x ∈ p.parts
    · exact absurd (eq_uniqueEvenPart_of_mem_of_even hp hmem hxe).symm hx_eq1
    · exact Multiset.count_eq_zero.mpr hmem
  · exact absurd (hx_eq2 ▸ even_uniqueEvenPart hp) hxe
  · rfl

private theorem even_n_iff_even_oddCard_of_hasUniqueEvenPart {n : ℕ} {p : n.Partition}
    (hp : HasUniqueEvenPart p) :
    Even n ↔ Even (p.parts.filter (fun x ↦ ¬ Even x)).card := by
  have hsum_split : n = (p.parts.filter Even).sum + (p.parts.filter (fun x ↦ ¬ Even x)).sum := by
    rw [← Multiset.sum_add, Multiset.filter_add_not Even p.parts, p.parts_sum]
  have heven_part : Even (p.parts.filter Even).sum := by
    rw [even_parts_split_of_hasUniqueEvenPart hp, Multiset.sum_replicate, smul_eq_mul]
    exact (even_uniqueEvenPart hp).mul_left _
  have hodd_part : Even (p.parts.filter (fun x ↦ ¬ Even x)).sum ↔
      Even (p.parts.filter (fun x ↦ ¬ Even x)).card :=
    even_sum_iff_even_card_of_odd_parts fun x hx ↦
      Nat.not_even_iff_odd.mp (Multiset.mem_filter.mp hx).2
  conv_lhs => rw [hsum_split]
  rw [Nat.even_add, iff_true_intro heven_part, true_iff, hodd_part]

private theorem card_parts_eq_count_add_oddCard {n : ℕ} {p : n.Partition}
    (hp : HasUniqueEvenPart p) :
    p.parts.card =
      p.parts.count (uniqueEvenPart p) + (p.parts.filter (fun x ↦ ¬ Even x)).card := by
  have hsplit : p.parts = p.parts.filter Even + p.parts.filter (fun x ↦ ¬ Even x) :=
    (Multiset.filter_add_not Even p.parts).symm
  conv_lhs => rw [hsplit]
  rw [Multiset.card_add, even_parts_split_of_hasUniqueEvenPart hp, Multiset.card_replicate]

/-- When `n` is even, `B_o(n) = B_o'(n)`: a partition of `n` with a unique even part value has
an odd total number of parts iff that even part occurs an odd number of times. -/
theorem uniqueEvenOddLen_eq_of_even {n : ℕ} (hn : Even n) :
    uniqueEvenOddLen n = uniqueEvenOddMult n := by
  ext p
  simp only [mem_uniqueEvenOddLen, mem_uniqueEvenOddMult, and_congr_right_iff]
  intro hp
  have hodd_card : Even (p.parts.filter (fun x ↦ ¬ Even x)).card :=
    (even_n_iff_even_oddCard_of_hasUniqueEvenPart hp).mp hn
  rw [card_parts_eq_count_add_oddCard hp, ← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd,
    Nat.even_add, iff_true_intro hodd_card, iff_true]

/-- When `n` is odd, `B_o(n) = B_e'(n)`: a partition of `n` with a unique even part value has an
odd total number of parts iff that even part occurs an even number of times. -/
theorem uniqueEvenOddLen_eq_of_odd {n : ℕ} (hn : Odd n) :
    uniqueEvenOddLen n = uniqueEvenEvenMult n := by
  ext p
  simp only [mem_uniqueEvenOddLen, mem_uniqueEvenEvenMult, and_congr_right_iff]
  intro hp
  have hodd_card : ¬ Even (p.parts.filter (fun x ↦ ¬ Even x)).card := by
    rw [← even_n_iff_even_oddCard_of_hasUniqueEvenPart hp]
    exact Nat.not_even_iff_odd.mpr hn
  rw [card_parts_eq_count_add_oddCard hp, ← Nat.not_even_iff_odd, Nat.even_add,
    iff_false_intro hodd_card]
  tauto

/-- When `n` is even, `B_e(n) = B_e'(n)`: a partition of `n` with a unique even part value has an
even total number of parts iff that even part occurs an even number of times. -/
theorem uniqueEvenEvenLen_eq_of_even {n : ℕ} (hn : Even n) :
    uniqueEvenEvenLen n = uniqueEvenEvenMult n := by
  ext p
  simp only [mem_uniqueEvenEvenLen, mem_uniqueEvenEvenMult, and_congr_right_iff]
  intro hp
  have hodd_card : Even (p.parts.filter (fun x ↦ ¬ Even x)).card :=
    (even_n_iff_even_oddCard_of_hasUniqueEvenPart hp).mp hn
  rw [card_parts_eq_count_add_oddCard hp, Nat.even_add, iff_true_intro hodd_card, iff_true]

/-- When `n` is odd, `B_e(n) = B_o'(n)`: a partition of `n` with a unique even part value has an
even total number of parts iff that even part occurs an odd number of times. -/
theorem uniqueEvenEvenLen_eq_of_odd {n : ℕ} (hn : Odd n) :
    uniqueEvenEvenLen n = uniqueEvenOddMult n := by
  ext p
  simp only [mem_uniqueEvenEvenLen, mem_uniqueEvenOddMult, and_congr_right_iff]
  intro hp
  have hodd_card : ¬ Even (p.parts.filter (fun x ↦ ¬ Even x)).card := by
    rw [← even_n_iff_even_oddCard_of_hasUniqueEvenPart hp]
    exact Nat.not_even_iff_odd.mpr hn
  rw [card_parts_eq_count_add_oddCard hp, Nat.even_add, iff_false_intro hodd_card,
    ← Nat.not_even_iff_odd]
  tauto

/-- When `n` is even, `b_o(n) = b_o'(n)`. -/
theorem bOdd_eq_of_even {n : ℕ} (hn : Even n) : bOdd n = bPrimeOdd n := by
  rw [bOdd_def, bPrimeOdd_def, uniqueEvenOddLen_eq_of_even hn]

/-- When `n` is odd, `b_o(n) = b_e'(n)`. -/
theorem bOdd_eq_of_odd {n : ℕ} (hn : Odd n) : bOdd n = bPrimeEven n := by
  rw [bOdd_def, bPrimeEven_def, uniqueEvenOddLen_eq_of_odd hn]

/-- When `n` is even, `b_e(n) = b_e'(n)`. -/
theorem bEven_eq_of_even {n : ℕ} (hn : Even n) : bEven n = bPrimeEven n := by
  rw [bEven_def, bPrimeEven_def, uniqueEvenEvenLen_eq_of_even hn]

/-- When `n` is odd, `b_e(n) = b_o'(n)`. -/
theorem bEven_eq_of_odd {n : ℕ} (hn : Odd n) : bEven n = bPrimeOdd n := by
  rw [bEven_def, bPrimeOdd_def, uniqueEvenEvenLen_eq_of_odd hn]

/-- Parity relation between `b(n)` and `b'(n)`: `(-1)^n b(n) = b'(n)`. -/
theorem neg_one_pow_mul_bDiff_eq_bPrimeDiff (n : ℕ) :
    (-1 : ℤ) ^ n * bDiff n = bPrimeDiff n := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [hn.neg_one_pow, one_mul, bDiff_def, bOdd_eq_of_even hn, bEven_eq_of_even hn,
      ← bPrimeDiff_def]
  · rw [hn.neg_one_pow, bDiff_def, bOdd_eq_of_odd hn, bEven_eq_of_odd hn, bPrimeDiff_def]
    ring

/-- Equivalent parity relation: `b(n) = (-1)^n b'(n)`. -/
theorem bDiff_eq_neg_one_pow_mul_bPrimeDiff (n : ℕ) :
    bDiff n = (-1 : ℤ) ^ n * bPrimeDiff n := by
  rw [← neg_one_pow_mul_bDiff_eq_bPrimeDiff n, ← mul_assoc, ← pow_add,
    ← two_mul, Even.neg_one_pow (even_two_mul n), one_mul]

/-! ### Non-Vacuity & Small-Value Examples (`n = 6` and `n = 7`) -/

private theorem sort_parts_six (μ : Nat.Partition 6) :
    μ.parts.sort (· ≥ ·) = [6] ∨ μ.parts.sort (· ≥ ·) = [5, 1] ∨
      μ.parts.sort (· ≥ ·) = [4, 2] ∨ μ.parts.sort (· ≥ ·) = [4, 1, 1] ∨
      μ.parts.sort (· ≥ ·) = [3, 3] ∨ μ.parts.sort (· ≥ ·) = [3, 2, 1] ∨
      μ.parts.sort (· ≥ ·) = [3, 1, 1, 1] ∨ μ.parts.sort (· ≥ ·) = [2, 2, 2] ∨
      μ.parts.sort (· ≥ ·) = [2, 2, 1, 1] ∨ μ.parts.sort (· ≥ ·) = [2, 1, 1, 1, 1] ∨
      μ.parts.sort (· ≥ ·) = [1, 1, 1, 1, 1, 1] := by
  have hs := Multiset.pairwise_sort μ.parts (· ≥ ·)
  have hp : ∀ x ∈ μ.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ μ.parts_pos (by simpa using hx)
  have hsum : (μ.parts.sort (· ≥ ·)).sum = 6 := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, μ.parts_sum]
  generalize μ.parts.sort (· ≥ ·) = w at hs hp hsum ⊢
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, t⟩⟩⟩⟩⟩⟩⟩
  all_goals simp_all
  all_goals omega

private theorem sort_parts_seven (μ : Nat.Partition 7) :
    μ.parts.sort (· ≥ ·) = [7] ∨ μ.parts.sort (· ≥ ·) = [6, 1] ∨
      μ.parts.sort (· ≥ ·) = [5, 2] ∨ μ.parts.sort (· ≥ ·) = [5, 1, 1] ∨
      μ.parts.sort (· ≥ ·) = [4, 3] ∨ μ.parts.sort (· ≥ ·) = [4, 2, 1] ∨
      μ.parts.sort (· ≥ ·) = [4, 1, 1, 1] ∨ μ.parts.sort (· ≥ ·) = [3, 3, 1] ∨
      μ.parts.sort (· ≥ ·) = [3, 2, 2] ∨ μ.parts.sort (· ≥ ·) = [3, 2, 1, 1] ∨
      μ.parts.sort (· ≥ ·) = [3, 1, 1, 1, 1] ∨ μ.parts.sort (· ≥ ·) = [2, 2, 2, 1] ∨
      μ.parts.sort (· ≥ ·) = [2, 2, 1, 1, 1] ∨ μ.parts.sort (· ≥ ·) = [2, 1, 1, 1, 1, 1] ∨
      μ.parts.sort (· ≥ ·) = [1, 1, 1, 1, 1, 1, 1] := by
  have hs := Multiset.pairwise_sort μ.parts (· ≥ ·)
  have hp : ∀ x ∈ μ.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ μ.parts_pos (by simpa using hx)
  have hsum : (μ.parts.sort (· ≥ ·)).sum = 7 := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, μ.parts_sum]
  generalize μ.parts.sort (· ≥ ·) = w at hs hp hsum ⊢
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨h, t⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp_all
  all_goals omega

private def mkPart {n : ℕ} (l : List ℕ) (hl : l.sum = n) (hpos : ∀ x ∈ l, 0 < x) :
    n.Partition where
  parts := (l : Multiset ℕ)
  parts_pos hx := hpos _ hx
  parts_sum := by simpa using hl

private theorem eq_mkPart_of_sort {n : ℕ} {μ : n.Partition} {l : List ℕ}
    (hs : μ.parts.sort (· ≥ ·) = l) (hl : l.sum = n) (hpos : ∀ x ∈ l, 0 < x) :
    μ = mkPart l hl hpos := by
  apply Nat.Partition.ext
  rw [← Multiset.sort_eq μ.parts (· ≥ ·), hs]
  rfl

private theorem list_eq_finset_card {α : Type*} {S : Finset α}
    (L : List α) (hnd : L.Nodup) (hmem : ∀ x, x ∈ S ↔ x ∈ L) : S.card = L.length := by
  classical
  have heq : S = L.toFinset := by
    ext x
    rw [hmem, List.mem_toFinset]
  rw [heq, List.toFinset_card_of_nodup hnd]

/-- Concrete verification of all partition counts at `n = 6`:
`a(6) = 4`, `b_o(6) = 5`, `b_e(6) = 1`, `b(6) = 4`, `c_o(6) = 5`, `c_e(6) = 1`, `c(6) = 4`,
`b_o'(6) = 5`, `b_e'(6) = 1`, and `b'(6) = 4`. -/
theorem section1_examples_six :
    evenPartsInDistincts 6 = 4 ∧
      bOdd 6 = 5 ∧ bEven 6 = 1 ∧ bDiff 6 = 4 ∧
      cOdd 6 = 5 ∧ cEven 6 = 1 ∧ cDiff 6 = 4 ∧
      bPrimeOdd 6 = 5 ∧ bPrimeEven 6 = 1 ∧ bPrimeDiff 6 = 4 := by
  let p6 : Nat.Partition 6 := mkPart [6] rfl (by decide)
  let p51 : Nat.Partition 6 := mkPart [5, 1] rfl (by decide)
  let p42 : Nat.Partition 6 := mkPart [4, 2] rfl (by decide)
  let p411 : Nat.Partition 6 := mkPart [4, 1, 1] rfl (by decide)
  let p33 : Nat.Partition 6 := mkPart [3, 3] rfl (by decide)
  let p321 : Nat.Partition 6 := mkPart [3, 2, 1] rfl (by decide)
  let p3111 : Nat.Partition 6 := mkPart [3, 1, 1, 1] rfl (by decide)
  let p222 : Nat.Partition 6 := mkPart [2, 2, 2] rfl (by decide)
  let p2211 : Nat.Partition 6 := mkPart [2, 2, 1, 1] rfl (by decide)
  let p21111 : Nat.Partition 6 := mkPart [2, 1, 1, 1, 1] rfl (by decide)
  let p111111 : Nat.Partition 6 := mkPart [1, 1, 1, 1, 1, 1] rfl (by decide)
  have hcases (μ : Nat.Partition 6) :
      μ = p6 ∨ μ = p51 ∨ μ = p42 ∨ μ = p411 ∨ μ = p33 ∨ μ = p321 ∨
        μ = p3111 ∨ μ = p222 ∨ μ = p2211 ∨ μ = p21111 ∨ μ = p111111 := by
    rcases sort_parts_six μ with h | h | h | h | h | h | h | h | h | h | h
    · exact Or.inl (eq_mkPart_of_sort h rfl (by decide))
    · exact Or.inr (Or.inl (eq_mkPart_of_sort h rfl (by decide)))
    · exact Or.inr (Or.inr (Or.inl (eq_mkPart_of_sort h rfl (by decide))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (eq_mkPart_of_sort h rfl (by decide)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq_mkPart_of_sort h rfl (by decide))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (eq_mkPart_of_sort h rfl (by decide)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (eq_mkPart_of_sort h rfl (by decide))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (eq_mkPart_of_sort h rfl (by decide)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (eq_mkPart_of_sort h rfl (by decide))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (eq_mkPart_of_sort h rfl (by decide)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (eq_mkPart_of_sort h rfl (by decide)))))))))))
  have hdist :
      Nat.Partition.distincts 6 =
        ([p6, p51, p42, p321] : List (Nat.Partition 6)).toFinset := by
    ext μ
    simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro hnd
      rcases hcases μ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try simp
      all_goals exact absurd hnd (by decide)
    · rintro (rfl | rfl | rfl | rfl) <;> decide
  have ha : evenPartsInDistincts 6 = 4 := by
    rw [evenPartsInDistincts_def, hdist]
    rw [List.toFinset_cons, Finset.sum_insert (by decide), List.toFinset_cons,
      Finset.sum_insert (by decide), List.toFinset_cons, Finset.sum_insert (by decide),
      List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (by decide), Finset.sum_empty]
    decide
  have hbo : bOdd 6 = 5 := by
    rw [bOdd_def]
    refine list_eq_finset_card [p6, p411, p321, p222, p21111] (by decide) fun μ ↦ ?_
    rw [mem_uniqueEvenOddLen]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h
      rcases hcases μ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try simp
      all_goals exact absurd h (by decide)
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide
  have hbe : bEven 6 = 1 := by
    rw [bEven_def]
    refine list_eq_finset_card [p2211] (by decide) fun μ ↦ ?_
    rw [mem_uniqueEvenEvenLen]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h
      rcases hcases μ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try simp
      all_goals exact absurd h (by decide)
    · rintro rfl; decide
  have hco : cOdd 6 = 5 := by
    rw [cOdd_def]
    refine list_eq_finset_card [p411, p33, p3111, p21111, p111111] (by decide) fun μ ↦ ?_
    rw [mem_uniqueRepeatedOdd]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h
      rcases hcases μ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try simp
      all_goals exact absurd h (by decide)
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide
  have hce : cEven 6 = 1 := by
    rw [cEven_def]
    refine list_eq_finset_card [p222] (by decide) fun μ ↦ ?_
    rw [mem_uniqueRepeatedEven]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h
      rcases hcases μ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try simp
      all_goals exact absurd h (by decide)
    · rintro rfl; decide
  have h6even : Even (6 : ℕ) := by decide
  refine ⟨ha, hbo, hbe, ?_, hco, hce, ?_, ?_, ?_, ?_⟩
  · simp [bDiff_def, hbo, hbe]
  · simp [cDiff_def, hco, hce]
  · rw [← bOdd_eq_of_even h6even, hbo]
  · rw [← bEven_eq_of_even h6even, hbe]
  · rw [bPrimeDiff_def, ← bOdd_eq_of_even h6even, ← bEven_eq_of_even h6even, hbo, hbe]
    norm_num

/-- Concrete verification of all partition counts at `n = 7`:
`a(7) = 5`, `b_o(7) = 2`, `b_e(7) = 7`, `b(7) = -5`, `c_o(7) = 7`, `c_e(7) = 2`, `c(7) = 5`. -/
theorem section1_examples_seven :
    evenPartsInDistincts 7 = 5 ∧
      bOdd 7 = 2 ∧ bEven 7 = 7 ∧ bDiff 7 = -5 ∧
      cOdd 7 = 7 ∧ cEven 7 = 2 ∧ cDiff 7 = 5 := by
  let p7 : Nat.Partition 7 := mkPart [7] rfl (by decide)
  let p61 : Nat.Partition 7 := mkPart [6, 1] rfl (by decide)
  let p52 : Nat.Partition 7 := mkPart [5, 2] rfl (by decide)
  let p511 : Nat.Partition 7 := mkPart [5, 1, 1] rfl (by decide)
  let p43 : Nat.Partition 7 := mkPart [4, 3] rfl (by decide)
  let p421 : Nat.Partition 7 := mkPart [4, 2, 1] rfl (by decide)
  let p4111 : Nat.Partition 7 := mkPart [4, 1, 1, 1] rfl (by decide)
  let p331 : Nat.Partition 7 := mkPart [3, 3, 1] rfl (by decide)
  let p322 : Nat.Partition 7 := mkPart [3, 2, 2] rfl (by decide)
  let p3211 : Nat.Partition 7 := mkPart [3, 2, 1, 1] rfl (by decide)
  let p31111 : Nat.Partition 7 := mkPart [3, 1, 1, 1, 1] rfl (by decide)
  let p2221 : Nat.Partition 7 := mkPart [2, 2, 2, 1] rfl (by decide)
  let p22111 : Nat.Partition 7 := mkPart [2, 2, 1, 1, 1] rfl (by decide)
  let p211111 : Nat.Partition 7 := mkPart [2, 1, 1, 1, 1, 1] rfl (by decide)
  let p1111111 : Nat.Partition 7 := mkPart [1, 1, 1, 1, 1, 1, 1] rfl (by decide)
  have hcases (μ : Nat.Partition 7) :
      μ = p7 ∨ μ = p61 ∨ μ = p52 ∨ μ = p511 ∨ μ = p43 ∨ μ = p421 ∨
        μ = p4111 ∨ μ = p331 ∨ μ = p322 ∨ μ = p3211 ∨ μ = p31111 ∨
        μ = p2221 ∨ μ = p22111 ∨ μ = p211111 ∨ μ = p1111111 := by
    rcases sort_parts_seven μ with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact Or.inl (eq_mkPart_of_sort h rfl (by decide))
    · exact Or.inr (Or.inl (eq_mkPart_of_sort h rfl (by decide)))
    · exact Or.inr (Or.inr (Or.inl (eq_mkPart_of_sort h rfl (by decide))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (eq_mkPart_of_sort h rfl (by decide)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq_mkPart_of_sort h rfl (by decide))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (eq_mkPart_of_sort h rfl (by decide)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (eq_mkPart_of_sort h rfl (by decide))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (eq_mkPart_of_sort h rfl (by decide)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (eq_mkPart_of_sort h rfl (by decide))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (eq_mkPart_of_sort h rfl (by decide)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (eq_mkPart_of_sort h rfl (by decide))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl (eq_mkPart_of_sort h rfl (by decide)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl (eq_mkPart_of_sort h rfl (by decide))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl (eq_mkPart_of_sort h rfl (by decide)))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (eq_mkPart_of_sort h rfl (by decide)))))))))))))))
  have hdist :
      Nat.Partition.distincts 7 =
        ([p7, p61, p52, p43, p421] : List (Nat.Partition 7)).toFinset := by
    ext μ
    simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro hnd
      rcases hcases μ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl
      all_goals try simp
      all_goals exact absurd hnd (by decide)
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide
  have ha : evenPartsInDistincts 7 = 5 := by
    rw [evenPartsInDistincts_def, hdist]
    rw [List.toFinset_cons, Finset.sum_insert (by decide), List.toFinset_cons,
      Finset.sum_insert (by decide), List.toFinset_cons, Finset.sum_insert (by decide),
      List.toFinset_cons, Finset.sum_insert (by decide), List.toFinset_cons,
      List.toFinset_nil, Finset.sum_insert (by decide), Finset.sum_empty]
    decide
  have hbo : bOdd 7 = 2 := by
    rw [bOdd_def]
    refine list_eq_finset_card [p322, p22111] (by decide) fun μ ↦ ?_
    rw [mem_uniqueEvenOddLen]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h
      rcases hcases μ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl
      all_goals try simp
      all_goals exact absurd h (by decide)
    · rintro (rfl | rfl) <;> decide
  have hbe : bEven 7 = 7 := by
    rw [bEven_def]
    refine list_eq_finset_card [p61, p52, p43, p4111, p3211, p2221, p211111] (by decide)
      fun μ ↦ ?_
    rw [mem_uniqueEvenEvenLen]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h
      rcases hcases μ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl
      all_goals try simp
      all_goals exact absurd h (by decide)
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
  have hco : cOdd 7 = 7 := by
    rw [cOdd_def]
    refine list_eq_finset_card [p331, p511, p3211, p4111, p31111, p211111, p1111111] (by decide)
      fun μ ↦ ?_
    rw [mem_uniqueRepeatedOdd]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h
      rcases hcases μ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl
      all_goals try simp
      all_goals exact absurd h (by decide)
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
  have hce : cEven 7 = 2 := by
    rw [cEven_def]
    refine list_eq_finset_card [p2221, p322] (by decide) fun μ ↦ ?_
    rw [mem_uniqueRepeatedEven]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h
      rcases hcases μ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl
      all_goals try simp
      all_goals exact absurd h (by decide)
    · rintro (rfl | rfl) <;> decide
  refine ⟨ha, hbo, hbe, ?_, hco, hce, ?_⟩
  · simp [bDiff_def, hbo, hbe]
  · simp [cDiff_def, hco, hce]

end Papers.arxiv_2207_03661
