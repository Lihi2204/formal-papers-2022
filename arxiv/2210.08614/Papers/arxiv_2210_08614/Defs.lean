module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suyash Garg, "Prime Counting Function
   identity", arXiv:2210.08614 (2022-10-16), https://arxiv.org/abs/2210.08614. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement
   by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.AlmostPrime
public import TauCeti.NumberTheory.PrimeCounting

import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Semiprimes, Prime Counting, and Real Cutoffs

Foundational definitions and API lemmas for semiprimes (`Nat.IsSemiprime`), distinct-factor
semiprimes (`IsDistinctSemiprime`, OEIS A006881), counting finsets (`semiprimesLE`,
`semiprimeCounting`, `distinctSemiprimesLE`, `distinctSemiprimeCounting`, `primePairsLE`),
real-cutoff extensions (`realPrimeCounting`, `realSemiprimeCounting`), and index/boundary helpers
for prime-counting identities over `ℕ` and `ℝ`.

## Main declarations

- **Semiprime characterizations**: `isSemiprime_iff_exists_prime_mul`,
  `isSemiprime_iff_exists_prime_mul_le`, `eq_of_prime_mul_le_eq`,
  `existsUnique_prime_mul_le_of_isSemiprime`, `four_le_of_isSemiprime`, `one_lt_of_isSemiprime`,
  `not_prime_of_isSemiprime`.
- **Distinct-factor semiprimes (OEIS A006881)**: `IsDistinctSemiprime`,
  `instDecidablePredIsDistinctSemiprime`, `isDistinctSemiprime_def`,
  `isDistinctSemiprime_iff_exists_prime_lt`, `isDistinctSemiprime_iff_cardDistinctFactors_eq_two`,
  `isDistinctSemiprime_iff_isSemiprime_and_cardDistinctFactors_eq_two`,
  `six_le_of_isDistinctSemiprime`.
- **Counting finsets and functions**: `semiprimesLE`, `semiprimeCounting`,
  `distinctSemiprimesLE`, `distinctSemiprimeCounting`, `primePairsLE`, and their membership,
  monotonicity, emptiness/vanishing, and comparison lemmas.
- **Real-cutoff extensions and boundary helpers**: `realPrimeCounting`, `realSemiprimeCounting`,
  `real_floor_sqrt_eq_nat_sqrt`, `realPrimeCounting_sqrt`,
  `primeCounting_sqrt_le_primeCounting_div_two`, `realPrimeCounting_sqrt_le_primeCounting_div_two`,
  `lt_primeCounting_iff_nth_le`, `le_primeCounting_iff_nth_le`, `primeCounting_le_iff_lt_nth`,
  `add_one_le_primeCounting_div_of_lt_primeCounting_sqrt`,
  `le_primeCounting_div_of_le_primeCounting_sqrt`, `primeCounting_div_eq_zero_of_div_two_lt`,
  `primeCounting_div_nth_eq_zero_of_le`.
- **Finite OEIS witnesses**: `semiprimesLE_22`, `semiprimeCounting_22`, `semiprimesLE_25`,
  `semiprimeCounting_25`, `distinctSemiprimesLE_26`, `distinctSemiprimeCounting_26`.

## Source correspondence

- `conference_101719.tex`, `arXiv:2210.08614`:
  - Abstract & §1 Introduction (lines 29, 37–43): `IsDistinctSemiprime`, `semiprimesLE`,
    `semiprimeCounting`, `distinctSemiprimesLE`, `distinctSemiprimeCounting`,
    `realPrimeCounting`, `realSemiprimeCounting`, `semiprimesLE_22`, `semiprimeCounting_22`,
    `distinctSemiprimesLE_26`.
  - §2 Semi-Prime Counting function (lines 46–84): `primePairsLE`,
    `primeCounting_sqrt_le_primeCounting_div_two`,
    `realPrimeCounting_sqrt_le_primeCounting_div_two`,
    `le_primeCounting_div_of_le_primeCounting_sqrt`, `primeCounting_div_eq_zero_of_div_two_lt`.
  - §3 Example (lines 88–109): `semiprimesLE_25`, `semiprimeCounting_25`.
-/

public section

namespace Papers.arxiv_2210_08614

open Finset

section Semiprimes

/-- A natural number `n` is semiprime if and only if it is a product of two primes. -/
theorem isSemiprime_iff_exists_prime_mul {n : ℕ} :
    n.IsSemiprime ↔ ∃ p q, p.Prime ∧ q.Prime ∧ n = p * q := by
  constructor
  · rintro ⟨hn0, hΩ⟩
    rw [ArithmeticFunction.cardFactors_apply, List.length_eq_two] at hΩ
    rcases hΩ with ⟨p, q, hpq⟩
    have hmem : ∀ x ∈ [p, q], x.Prime := fun x hx ↦
      Nat.prime_of_mem_primeFactorsList (hpq ▸ hx)
    have hp : p.Prime := hmem p (by simp)
    have hq : q.Prime := hmem q (by simp)
    refine ⟨p, q, hp, hq, ?_⟩
    have hprod := Nat.prod_primeFactorsList hn0
    rw [hpq] at hprod
    simpa [mul_one] using hprod.symm
  · rintro ⟨p, q, hp, hq, rfl⟩
    exact hp.mul_isAlmostPrime_two hq

/-- A natural number `n` is semiprime if and only if `n = p * q` for primes `p ≤ q`. -/
theorem isSemiprime_iff_exists_prime_mul_le {n : ℕ} :
    n.IsSemiprime ↔ ∃ p q, p.Prime ∧ q.Prime ∧ p ≤ q ∧ n = p * q := by
  rw [isSemiprime_iff_exists_prime_mul]
  constructor
  · rintro ⟨p, q, hp, hq, rfl⟩
    rcases le_total p q with hpq | hqp
    · exact ⟨p, q, hp, hq, hpq, rfl⟩
    · exact ⟨q, p, hq, hp, hqp, mul_comm p q⟩
  · rintro ⟨p, q, hp, hq, _, rfl⟩
    exact ⟨p, q, hp, hq, rfl⟩

/-- An ordered prime product `p * q` with `p ≤ q` determines `(p, q)` uniquely. -/
theorem eq_of_prime_mul_le_eq {p₁ q₁ p₂ q₂ : ℕ} (hp₁ : p₁.Prime) (hq₁ : q₁.Prime) (hle₁ : p₁ ≤ q₁)
    (hp₂ : p₂.Prime) (hq₂ : q₂.Prime) (hle₂ : p₂ ≤ q₂) (h : p₁ * q₁ = p₂ * q₂) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  have hdvd₁ : p₁ ∣ p₂ * q₂ := ⟨q₁, h.symm⟩
  rcases hp₁.dvd_mul.mp hdvd₁ with hp₁p₂ | hp₁q₂
  · have h12 : p₁ = p₂ := (Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp hp₁p₂
    exact ⟨h12, Nat.eq_of_mul_eq_mul_left hp₁.pos (h12 ▸ h)⟩
  · have h12 : p₁ = q₂ := (Nat.prime_dvd_prime_iff_eq hp₁ hq₂).mp hp₁q₂
    have hdvd₂ : p₂ ∣ p₁ * q₁ := ⟨q₂, h⟩
    rcases hp₂.dvd_mul.mp hdvd₂ with hp₂p₁ | hp₂q₁
    · have h21 : p₂ = p₁ := (Nat.prime_dvd_prime_iff_eq hp₂ hp₁).mp hp₂p₁
      exact ⟨h21.symm, Nat.eq_of_mul_eq_mul_left hp₁.pos (h21 ▸ h)⟩
    · have h21 : p₂ = q₁ := (Nat.prime_dvd_prime_iff_eq hp₂ hq₁).mp hp₂q₁
      have heq : p₁ = p₂ := le_antisymm (hle₁.trans h21.symm.le) (hle₂.trans h12.symm.le)
      exact ⟨heq, Nat.eq_of_mul_eq_mul_left hp₁.pos (heq ▸ h)⟩

/-- Every semiprime `n` has a unique ordered prime pair `(p, q)` with `p ≤ q` and `n = p * q`. -/
theorem existsUnique_prime_mul_le_of_isSemiprime {n : ℕ} (hn : n.IsSemiprime) :
    ∃! pq : ℕ × ℕ, pq.1.Prime ∧ pq.2.Prime ∧ pq.1 ≤ pq.2 ∧ n = pq.1 * pq.2 := by
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := isSemiprime_iff_exists_prime_mul_le.mp hn
  refine ⟨(p, q), ⟨hp, hq, hpq, rfl⟩, ?_⟩
  rintro ⟨p', q'⟩ ⟨hp', hq', hpq', heq⟩
  obtain ⟨rfl, rfl⟩ := eq_of_prime_mul_le_eq hp' hq' hpq' hp hq hpq heq.symm
  rfl

/-- Every semiprime is at least `4`. -/
theorem four_le_of_isSemiprime {n : ℕ} (hn : n.IsSemiprime) : 4 ≤ n := by
  obtain ⟨p, q, hp, hq, rfl⟩ := isSemiprime_iff_exists_prime_mul.mp hn
  exact le_trans (by decide : 4 ≤ 2 * 2) (Nat.mul_le_mul hp.two_le hq.two_le)

/-- Every semiprime is strictly greater than `1`. -/
theorem one_lt_of_isSemiprime {n : ℕ} (hn : n.IsSemiprime) : 1 < n :=
  lt_of_lt_of_le (by decide : 1 < 4) (four_le_of_isSemiprime hn)

/-- No semiprime is prime. -/
theorem not_prime_of_isSemiprime {n : ℕ} (hn : n.IsSemiprime) : ¬ n.Prime := by
  intro hp
  have h1 : ArithmeticFunction.cardFactors n = 1 :=
    ArithmeticFunction.cardFactors_apply_prime hp
  have h2 : ArithmeticFunction.cardFactors n = 2 := hn.2
  omega

end Semiprimes

section DistinctSemiprimes

/-- `IsDistinctSemiprime n` holds when `n` is a squarefree semiprime, that is, the product of two
distinct primes (OEIS A006881). -/
def IsDistinctSemiprime (n : ℕ) : Prop :=
  n.IsSemiprime ∧ Squarefree n

/-- Unfolding identity for `IsDistinctSemiprime`. -/
theorem isDistinctSemiprime_def (n : ℕ) :
    IsDistinctSemiprime n ↔ n.IsSemiprime ∧ Squarefree n := by
  rfl

/-- Decidability of `IsDistinctSemiprime`. -/
instance instDecidablePredIsDistinctSemiprime : DecidablePred IsDistinctSemiprime :=
  fun n ↦ decidable_of_iff (n.IsSemiprime ∧ Squarefree n) (isDistinctSemiprime_def n).symm

/-- A natural number `n` is a distinct-factor semiprime if and only if `n = p * q` for primes
`p < q`. -/
theorem isDistinctSemiprime_iff_exists_prime_lt {n : ℕ} :
    IsDistinctSemiprime n ↔ ∃ p q, p.Prime ∧ q.Prime ∧ p < q ∧ n = p * q := by
  constructor
  · rintro ⟨hn, hsq⟩
    obtain ⟨p, q, hp, hq, hpq, rfl⟩ := isSemiprime_iff_exists_prime_mul_le.mp hn
    refine ⟨p, q, hp, hq, lt_of_le_of_ne hpq ?_, rfl⟩
    rintro rfl
    exact hp.not_isUnit (hsq p dvd_rfl)
  · rintro ⟨p, q, hp, hq, hpq, rfl⟩
    refine ⟨hp.mul_isAlmostPrime_two hq, ?_⟩
    rw [Nat.squarefree_mul ((Nat.coprime_primes hp hq).mpr hpq.ne)]
    exact ⟨hp.squarefree, hq.squarefree⟩

/-- A natural number `n` is a distinct-factor semiprime if and only if it is squarefree with
exactly two distinct prime factors. -/
theorem isDistinctSemiprime_iff_cardDistinctFactors_eq_two {n : ℕ} :
    IsDistinctSemiprime n ↔
      Squarefree n ∧ ArithmeticFunction.cardDistinctFactors n = 2 := by
  rw [isDistinctSemiprime_iff_exists_prime_lt,
    ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
    Nat.squarefree_and_primeFactors_card_eq_two_iff]
  constructor
  · rintro ⟨p, q, hp, hq, hpq, rfl⟩
    exact ⟨p, q, hpq, hp, hq, rfl⟩
  · rintro ⟨p, q, hpq, hp, hq, rfl⟩
    exact ⟨p, q, hp, hq, hpq, rfl⟩

/-- A natural number `n` is a distinct-factor semiprime if and only if it is semiprime with
exactly two distinct prime factors. -/
theorem isDistinctSemiprime_iff_isSemiprime_and_cardDistinctFactors_eq_two {n : ℕ} :
    IsDistinctSemiprime n ↔
      n.IsSemiprime ∧ ArithmeticFunction.cardDistinctFactors n = 2 := by
  constructor
  · intro hn
    exact ⟨hn.1, (isDistinctSemiprime_iff_cardDistinctFactors_eq_two.mp hn).2⟩
  · rintro ⟨hn, hω⟩
    refine ⟨hn,
      (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hn.1).mp ?_⟩
    rw [hω, hn.2]

/-- Every distinct-factor semiprime is at least `6`. -/
theorem six_le_of_isDistinctSemiprime {n : ℕ} (hn : IsDistinctSemiprime n) : 6 ≤ n := by
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := isDistinctSemiprime_iff_exists_prime_lt.mp hn
  have hp2 : 2 ≤ p := hp.two_le
  have hq3 : 3 ≤ q := lt_of_le_of_lt hp2 hpq
  exact le_trans (by decide : 6 ≤ 2 * 3) (Nat.mul_le_mul hp2 hq3)

end DistinctSemiprimes

section Counting

/-- The finset of semiprimes in `[1, N]`. -/
def semiprimesLE (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter Nat.IsSemiprime

/-- Definitional expansion of `semiprimesLE`. -/
theorem semiprimesLE_def (N : ℕ) :
    semiprimesLE N = (Finset.Icc 1 N).filter Nat.IsSemiprime := by
  rfl

@[simp, grind =]
theorem mem_semiprimesLE {n N : ℕ} : n ∈ semiprimesLE N ↔ n ≤ N ∧ n.IsSemiprime := by
  rw [semiprimesLE_def, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨_, hnN⟩, hn⟩ ↦ ⟨hnN, hn⟩,
    fun ⟨hnN, hn⟩ ↦ ⟨⟨one_lt_of_isSemiprime hn |>.le, hnN⟩, hn⟩⟩

/-- `semiprimesLE` is monotone. -/
theorem semiprimesLE_mono : Monotone semiprimesLE := by
  intro m n hmn k hk
  rw [mem_semiprimesLE] at hk ⊢
  exact ⟨hk.1.trans hmn, hk.2⟩

@[simp]
theorem semiprimesLE_eq_empty_iff {N : ℕ} : semiprimesLE N = ∅ ↔ N ≤ 3 := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h
    by_contra! hN
    exact h 4 (mem_semiprimesLE.mpr
      ⟨hN, by simpa using Nat.prime_two.mul_isAlmostPrime_two Nat.prime_two⟩)
  · intro hN n hn
    rw [mem_semiprimesLE] at hn
    have h4 : 4 ≤ n := four_le_of_isSemiprime hn.2
    omega

/-- The semiprime counting function `π⁽²⁾(N)`, giving the number of semiprimes `≤ N`. -/
def semiprimeCounting (N : ℕ) : ℕ :=
  (semiprimesLE N).card

/-- Definitional expansion of `semiprimeCounting`. -/
theorem semiprimeCounting_def (N : ℕ) : semiprimeCounting N = (semiprimesLE N).card := by
  rfl

@[simp]
theorem semiprimesLE_card_eq_semiprimeCounting (N : ℕ) :
    (semiprimesLE N).card = semiprimeCounting N := by
  rfl

/-- `semiprimeCounting` is monotone. -/
theorem semiprimeCounting_mono : Monotone semiprimeCounting :=
  fun _ _ h ↦ Finset.card_le_card (semiprimesLE_mono h)

@[simp]
theorem semiprimeCounting_eq_zero_iff {N : ℕ} : semiprimeCounting N = 0 ↔ N ≤ 3 := by
  rw [semiprimeCounting_def, Finset.card_eq_zero, semiprimesLE_eq_empty_iff]

/-- `semiprimeCounting N` is positive if and only if `4 ≤ N`. -/
theorem semiprimeCounting_pos_iff {N : ℕ} : 0 < semiprimeCounting N ↔ 4 ≤ N := by
  rw [Nat.pos_iff_ne_zero, ne_eq, semiprimeCounting_eq_zero_iff]
  omega

/-- The finset of squarefree (distinct-factor) semiprimes in `[1, N]`. -/
def distinctSemiprimesLE (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter IsDistinctSemiprime

/-- Definitional expansion of `distinctSemiprimesLE`. -/
theorem distinctSemiprimesLE_def (N : ℕ) :
    distinctSemiprimesLE N = (Finset.Icc 1 N).filter IsDistinctSemiprime := by
  rfl

@[simp, grind =]
theorem mem_distinctSemiprimesLE {n N : ℕ} :
    n ∈ distinctSemiprimesLE N ↔ n ≤ N ∧ IsDistinctSemiprime n := by
  rw [distinctSemiprimesLE_def, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨_, hnN⟩, hn⟩ ↦ ⟨hnN, hn⟩,
    fun ⟨hnN, hn⟩ ↦ ⟨⟨(by omega : 1 ≤ 6).trans (six_le_of_isDistinctSemiprime hn), hnN⟩, hn⟩⟩

/-- `distinctSemiprimesLE` is monotone. -/
theorem distinctSemiprimesLE_mono : Monotone distinctSemiprimesLE := by
  intro m n hmn k hk
  rw [mem_distinctSemiprimesLE] at hk ⊢
  exact ⟨hk.1.trans hmn, hk.2⟩

@[simp]
theorem distinctSemiprimesLE_eq_empty_iff {N : ℕ} : distinctSemiprimesLE N = ∅ ↔ N ≤ 5 := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h
    by_contra! hN
    refine h 6 (mem_distinctSemiprimesLE.mpr ⟨hN, ?_⟩)
    exact isDistinctSemiprime_iff_exists_prime_lt.mpr
      ⟨2, 3, Nat.prime_two, Nat.prime_three, by decide, rfl⟩
  · intro hN n hn
    rw [mem_distinctSemiprimesLE] at hn
    have h6 : 6 ≤ n := six_le_of_isDistinctSemiprime hn.2
    omega

/-- The distinct-factor semiprime counting function: number of squarefree semiprimes `≤ N`. -/
def distinctSemiprimeCounting (N : ℕ) : ℕ :=
  (distinctSemiprimesLE N).card

/-- Definitional expansion of `distinctSemiprimeCounting`. -/
theorem distinctSemiprimeCounting_def (N : ℕ) :
    distinctSemiprimeCounting N = (distinctSemiprimesLE N).card := by
  rfl

@[simp]
theorem distinctSemiprimesLE_card_eq_distinctSemiprimeCounting (N : ℕ) :
    (distinctSemiprimesLE N).card = distinctSemiprimeCounting N := by
  rfl

/-- `distinctSemiprimeCounting` is monotone. -/
theorem distinctSemiprimeCounting_mono : Monotone distinctSemiprimeCounting :=
  fun _ _ h ↦ Finset.card_le_card (distinctSemiprimesLE_mono h)

@[simp]
theorem distinctSemiprimeCounting_eq_zero_iff {N : ℕ} :
    distinctSemiprimeCounting N = 0 ↔ N ≤ 5 := by
  rw [distinctSemiprimeCounting_def, Finset.card_eq_zero, distinctSemiprimesLE_eq_empty_iff]

/-- Every distinct-factor semiprime up to `N` is a semiprime up to `N`. -/
theorem distinctSemiprimesLE_subset_semiprimesLE (N : ℕ) :
    distinctSemiprimesLE N ⊆ semiprimesLE N := by
  intro n hn
  rw [mem_distinctSemiprimesLE] at hn
  exact mem_semiprimesLE.mpr ⟨hn.1, hn.2.1⟩

/-- The distinct-factor semiprime count does not exceed the total semiprime count. -/
theorem distinctSemiprimeCounting_le_semiprimeCounting (N : ℕ) :
    distinctSemiprimeCounting N ≤ semiprimeCounting N :=
  Finset.card_le_card (distinctSemiprimesLE_subset_semiprimesLE N)

/-- Ordered pairs `(p, q)` of primes satisfying `p * q ≤ N`. -/
def primePairsLE (N : ℕ) : Finset (ℕ × ℕ) :=
  (Nat.primesLE N ×ˢ Nat.primesLE N).filter fun pq ↦ pq.1 * pq.2 ≤ N

/-- Definitional expansion of `primePairsLE`. -/
theorem primePairsLE_def (N : ℕ) :
    primePairsLE N = (Nat.primesLE N ×ˢ Nat.primesLE N).filter fun pq ↦ pq.1 * pq.2 ≤ N := by
  rfl

@[simp, grind =]
theorem mem_primePairsLE {pq : ℕ × ℕ} {N : ℕ} :
    pq ∈ primePairsLE N ↔ pq.1.Prime ∧ pq.2.Prime ∧ pq.1 * pq.2 ≤ N := by
  rw [primePairsLE_def, Finset.mem_filter, Finset.mem_product, Nat.mem_primesLE,
    Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨⟨_, hp⟩, ⟨_, hq⟩⟩, hmul⟩
    exact ⟨hp, hq, hmul⟩
  · rintro ⟨hp, hq, hmul⟩
    have hpN : pq.1 ≤ N := (Nat.le_mul_of_pos_right pq.1 hq.pos).trans hmul
    have hqN : pq.2 ≤ N := (Nat.le_mul_of_pos_left pq.2 hp.pos).trans hmul
    exact ⟨⟨⟨hpN, hp⟩, ⟨hqN, hq⟩⟩, hmul⟩

/-- `primePairsLE` is monotone. -/
theorem primePairsLE_mono : Monotone primePairsLE := by
  intro m n hmn pq hpq
  rw [mem_primePairsLE] at hpq ⊢
  exact ⟨hpq.1, hpq.2.1, hpq.2.2.trans hmn⟩

@[simp]
theorem primePairsLE_eq_empty_iff {N : ℕ} : primePairsLE N = ∅ ↔ N ≤ 3 := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h
    by_contra! hN
    exact h (2, 2) (mem_primePairsLE.mpr ⟨Nat.prime_two, Nat.prime_two, hN⟩)
  · intro hN pq hpq
    rw [mem_primePairsLE] at hpq
    have h4 : 4 ≤ pq.1 * pq.2 := Nat.mul_le_mul hpq.1.two_le hpq.2.1.two_le
    omega

end Counting

section RealCutoffs

/-- Real-cutoff prime counting function `π(x) = Nat.primeCounting ⌊x⌋₊` (zero for `x < 2`). -/
noncomputable def realPrimeCounting (x : ℝ) : ℕ :=
  Nat.primeCounting ⌊x⌋₊

/-- Definitional expansion of `realPrimeCounting`. -/
theorem realPrimeCounting_def (x : ℝ) : realPrimeCounting x = Nat.primeCounting ⌊x⌋₊ := by
  rfl

@[simp, grind =]
theorem realPrimeCounting_natCast (n : ℕ) : realPrimeCounting n = Nat.primeCounting n := by
  rw [realPrimeCounting_def, Nat.floor_natCast]

/-- `realPrimeCounting` at a rational quotient `(N : ℝ) / d` equals `Nat.primeCounting (N / d)`. -/
theorem realPrimeCounting_nat_div (N d : ℕ) :
    realPrimeCounting ((N : ℝ) / d) = Nat.primeCounting (N / d) := by
  rw [realPrimeCounting_def, Nat.floor_div_eq_div]

/-- `realPrimeCounting` at `x / d` equals `Nat.primeCounting (⌊x⌋₊ / d)`. -/
theorem realPrimeCounting_div_natCast (x : ℝ) (d : ℕ) :
    realPrimeCounting (x / d) = Nat.primeCounting (⌊x⌋₊ / d) := by
  rw [realPrimeCounting_def, Nat.floor_div_natCast]

/-- `realPrimeCounting` at `Real.sqrt N` equals `Nat.primeCounting (Nat.sqrt N)`. -/
theorem realPrimeCounting_sqrt_natCast (N : ℕ) :
    realPrimeCounting (Real.sqrt N) = Nat.primeCounting (Nat.sqrt N) := by
  rw [realPrimeCounting_def, Real.nat_floor_real_sqrt_eq_nat_sqrt]

/-- For any real `x`, the natural floor of `Real.sqrt x` equals `Nat.sqrt ⌊x⌋₊`. -/
theorem real_floor_sqrt_eq_nat_sqrt (x : ℝ) : ⌊Real.sqrt x⌋₊ = Nat.sqrt ⌊x⌋₊ := by
  rcases le_total 0 x with hx | hx
  · refine eq_of_forall_le_iff fun n ↦ ?_
    rw [Nat.le_floor_iff (Real.sqrt_nonneg x), Real.le_sqrt (Nat.cast_nonneg n) hx,
      Nat.le_sqrt', Nat.le_floor_iff hx, Nat.cast_pow]
  · rw [Real.sqrt_eq_zero_of_nonpos hx, Nat.floor_zero, Nat.floor_of_nonpos hx, Nat.sqrt_zero]

/-- `realPrimeCounting` at `Real.sqrt x` equals `Nat.primeCounting (Nat.sqrt ⌊x⌋₊)`. -/
theorem realPrimeCounting_sqrt (x : ℝ) :
    realPrimeCounting (Real.sqrt x) = Nat.primeCounting (Nat.sqrt ⌊x⌋₊) := by
  rw [realPrimeCounting_def, real_floor_sqrt_eq_nat_sqrt]

/-- `realPrimeCounting x` equals the cardinality of primes `p` with `(p : ℝ) ≤ x`. -/
theorem realPrimeCounting_eq_ncard (x : ℝ) :
    realPrimeCounting x = ({p : ℕ | p.Prime ∧ (p : ℝ) ≤ x}).ncard := by
  have hset : {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x} = (Nat.primesLE ⌊x⌋₊ : Set ℕ) := by
    ext p
    rw [Set.mem_ofPred_eq, Finset.mem_coe, Nat.mem_primesLE, and_comm (a := p ≤ ⌊x⌋₊)]
    refine and_congr_right fun hp ↦ ?_
    constructor
    · intro hpx
      exact Nat.le_floor hpx
    · intro hpfl
      have hpos : 0 < ⌊x⌋₊ := lt_of_lt_of_le hp.pos hpfl
      have hx : 0 ≤ x := (Nat.pos_of_floor_pos hpos).le
      exact (Nat.cast_le.mpr hpfl).trans (Nat.floor_le hx)
  rw [hset, Set.ncard_coe_finset, Nat.primesLE_card_eq_primeCounting, realPrimeCounting_def]

/-- `realPrimeCounting` is monotone. -/
theorem realPrimeCounting_mono : Monotone realPrimeCounting :=
  fun _ _ h ↦ Nat.monotone_primeCounting (Nat.floor_mono h)

/-- `realPrimeCounting x = 0` if and only if `x < 2`. -/
theorem realPrimeCounting_eq_zero_iff {x : ℝ} : realPrimeCounting x = 0 ↔ x < 2 := by
  rw [realPrimeCounting_def, Nat.primeCounting_eq_zero_iff, ← Nat.lt_add_one_iff]
  simpa using Nat.floor_lt' (R := ℝ) (a := x) (n := 2) (by decide)

/-- `realPrimeCounting x = 0` whenever `x < 2`. -/
theorem realPrimeCounting_eq_zero_of_lt_two {x : ℝ} (hx : x < 2) : realPrimeCounting x = 0 :=
  realPrimeCounting_eq_zero_iff.mpr hx

/-- Real-cutoff semiprime counting function `π⁽²⁾(x) = semiprimeCounting ⌊x⌋₊`. -/
noncomputable def realSemiprimeCounting (x : ℝ) : ℕ :=
  semiprimeCounting ⌊x⌋₊

/-- Definitional expansion of `realSemiprimeCounting`. -/
theorem realSemiprimeCounting_def (x : ℝ) :
    realSemiprimeCounting x = semiprimeCounting ⌊x⌋₊ := by
  rfl

@[simp, grind =]
theorem realSemiprimeCounting_natCast (n : ℕ) :
    realSemiprimeCounting n = semiprimeCounting n := by
  rw [realSemiprimeCounting_def, Nat.floor_natCast]

/-- `realSemiprimeCounting x` equals the cardinality of semiprimes `n` with `(n : ℝ) ≤ x`. -/
theorem realSemiprimeCounting_eq_ncard (x : ℝ) :
    realSemiprimeCounting x = ({n : ℕ | n.IsSemiprime ∧ (n : ℝ) ≤ x}).ncard := by
  have hset : {n : ℕ | n.IsSemiprime ∧ (n : ℝ) ≤ x} = (semiprimesLE ⌊x⌋₊ : Set ℕ) := by
    ext n
    rw [Set.mem_ofPred_eq, Finset.mem_coe, mem_semiprimesLE, and_comm (a := n ≤ ⌊x⌋₊)]
    refine and_congr_right fun hn ↦ ?_
    constructor
    · intro hnx
      exact Nat.le_floor hnx
    · intro hnfl
      have hpos : 0 < ⌊x⌋₊ :=
        lt_of_lt_of_le (lt_trans zero_lt_one (one_lt_of_isSemiprime hn)) hnfl
      have hx : 0 ≤ x := (Nat.pos_of_floor_pos hpos).le
      exact (Nat.cast_le.mpr hnfl).trans (Nat.floor_le hx)
  rw [hset, Set.ncard_coe_finset, semiprimesLE_card_eq_semiprimeCounting,
    realSemiprimeCounting_def]

/-- `realSemiprimeCounting` is monotone. -/
theorem realSemiprimeCounting_mono : Monotone realSemiprimeCounting :=
  fun _ _ h ↦ semiprimeCounting_mono (Nat.floor_mono h)

/-- `realSemiprimeCounting x = 0` if and only if `x < 4`. -/
theorem realSemiprimeCounting_eq_zero_iff {x : ℝ} : realSemiprimeCounting x = 0 ↔ x < 4 := by
  rw [realSemiprimeCounting_def, semiprimeCounting_eq_zero_iff, ← Nat.lt_add_one_iff]
  simpa using Nat.floor_lt' (R := ℝ) (a := x) (n := 4) (by decide)

end RealCutoffs

section IndexAndBoundaryHelpers

/-- `π(⌊√N⌋) ≤ π(⌊N/2⌋)` for every natural number `N`. -/
theorem primeCounting_sqrt_le_primeCounting_div_two (N : ℕ) :
    Nat.primeCounting (Nat.sqrt N) ≤ Nat.primeCounting (N / 2) := by
  by_cases hN : N ≤ 3
  · have hsqrt : Nat.sqrt N ≤ 1 := Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (show N < 2 ^ 2 by omega))
    rw [Nat.primeCounting_eq_zero_iff.mpr hsqrt]
    exact Nat.zero_le _
  · have h2 : 2 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    have hmul : 2 * Nat.sqrt N ≤ N := (Nat.mul_le_mul_right (Nat.sqrt N) h2).trans (Nat.sqrt_le N)
    exact Nat.monotone_primeCounting
      (Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr (by omega))

/-- `realPrimeCounting (Real.sqrt x) ≤ realPrimeCounting (x / 2)` for every real number `x`. -/
theorem realPrimeCounting_sqrt_le_primeCounting_div_two (x : ℝ) :
    realPrimeCounting (Real.sqrt x) ≤ realPrimeCounting (x / 2) := by
  rcases lt_or_ge x 4 with hx | hx
  · have hsqrt : Real.sqrt x < 2 :=
      (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num; linarith)
    rw [realPrimeCounting_eq_zero_of_lt_two hsqrt]
    exact Nat.zero_le _
  · have h2 : (2 : ℝ) ≤ Real.sqrt x :=
      (Real.le_sqrt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num; linarith)
    have hmul : 2 * Real.sqrt x ≤ x := by
      calc 2 * Real.sqrt x ≤ Real.sqrt x * Real.sqrt x :=
            mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg x)
        _ = x := Real.mul_self_sqrt (by linarith)
    exact realPrimeCounting_mono (by linarith)

/-- Strictly `k < π(n)` if and only if the `k`-th prime (0-indexed) satisfies `p_k ≤ n`. -/
theorem lt_primeCounting_iff_nth_le {k n : ℕ} :
    k < Nat.primeCounting n ↔ Nat.nth Nat.Prime k ≤ n := by
  rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting',
    Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime, Nat.lt_add_one_iff]

/-- For `1 ≤ k`, `k ≤ π(n)` if and only if the `k`-th prime (1-indexed,
`Nat.nth Nat.Prime (k - 1)`) satisfies `p_{k-1} ≤ n`. -/
theorem le_primeCounting_iff_nth_le {k n : ℕ} (hk : 1 ≤ k) :
    k ≤ Nat.primeCounting n ↔ Nat.nth Nat.Prime (k - 1) ≤ n := by
  rw [← lt_primeCounting_iff_nth_le]
  omega

/-- `π(n) ≤ k` if and only if `n < Nat.nth Nat.Prime k`. -/
theorem primeCounting_le_iff_lt_nth {n k : ℕ} :
    Nat.primeCounting n ≤ k ↔ n < Nat.nth Nat.Prime k := by
  rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting',
    Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime, Nat.add_one_le_iff]

/-- If `k < π(⌊√N⌋)`, then `k + 1 ≤ π(N / p_k)` (0-indexed). -/
theorem add_one_le_primeCounting_div_of_lt_primeCounting_sqrt {N k : ℕ}
    (hk : k < Nat.primeCounting (Nat.sqrt N)) :
    k + 1 ≤ Nat.primeCounting (N / Nat.nth Nat.Prime k) := by
  rw [lt_primeCounting_iff_nth_le] at hk
  have hsq : Nat.nth Nat.Prime k * Nat.nth Nat.Prime k ≤ N := Nat.le_sqrt.mp hk
  have hdiv : Nat.nth Nat.Prime k ≤ N / Nat.nth Nat.Prime k :=
    (Nat.le_div_iff_mul_le (Nat.prime_nth_prime k).pos).mpr hsq
  exact Nat.add_one_le_iff.mpr (lt_primeCounting_iff_nth_le.mpr hdiv)

/-- If `1 ≤ k ≤ π(⌊√N⌋)`, then `k ≤ π(N / p_{k-1})` (1-indexed). -/
theorem le_primeCounting_div_of_le_primeCounting_sqrt {N k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ Nat.primeCounting (Nat.sqrt N)) :
    k ≤ Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1)) := by
  have h0 : k - 1 < Nat.primeCounting (Nat.sqrt N) := by omega
  have hres := add_one_le_primeCounting_div_of_lt_primeCounting_sqrt h0
  omega

/-- Whenever `N / 2 < p`, `N / p ≤ 1` and hence `π(N / p) = 0`. -/
theorem primeCounting_div_eq_zero_of_div_two_lt {N p : ℕ} (hp : N / 2 < p) :
    Nat.primeCounting (N / p) = 0 := by
  have hp_pos : 0 < p := Nat.zero_le (N / 2) |>.trans_lt hp
  have hlt : N < 2 * p := by omega
  have hdiv : N / p < 2 := (Nat.div_lt_iff_lt_mul hp_pos).mpr hlt
  exact Nat.primeCounting_eq_zero_iff.mpr (by omega)

/-- Whenever `π(N / 2) ≤ k`, we have `π(N / Nat.nth Nat.Prime k) = 0`. -/
theorem primeCounting_div_nth_eq_zero_of_le {N k : ℕ} (hk : Nat.primeCounting (N / 2) ≤ k) :
    Nat.primeCounting (N / Nat.nth Nat.Prime k) = 0 :=
  primeCounting_div_eq_zero_of_div_two_lt (primeCounting_le_iff_lt_nth.mp hk)

end IndexAndBoundaryHelpers

section Witnesses

private lemma prime_mem_of_le_thirteen {q : ℕ} (hq : q.Prime) (hq13 : q ≤ 13) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 := by
  have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨
      q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;> first | exact absurd hq (by decide) | simp

private lemma isSemiprime_of_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    Nat.IsSemiprime (p * q) :=
  hp.mul_isAlmostPrime_two hq

private lemma isDistinctSemiprime_of_primes_lt (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) : IsDistinctSemiprime (p * q) :=
  isDistinctSemiprime_iff_exists_prime_lt.mpr ⟨p, q, hp, hq, hpq, rfl⟩

/-- The semiprimes up to `25` are `{4, 6, 9, 10, 14, 15, 21, 22, 25}` (OEIS A001358). -/
theorem semiprimesLE_25 : semiprimesLE 25 = {4, 6, 9, 10, 14, 15, 21, 22, 25} := by
  ext n
  rw [mem_semiprimesLE]
  constructor
  · rintro ⟨hn25, hn⟩
    obtain ⟨p, q, hp, hq, hpq, rfl⟩ := isSemiprime_iff_exists_prime_mul_le.mp hn
    have hp_sq : p * p ≤ 25 := (Nat.mul_le_mul_left p hpq).trans hn25
    have hpc := prime_mem_of_le_thirteen hp (by nlinarith)
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl
    · have hqc := prime_mem_of_le_thirteen hq (by omega)
      rcases hqc with rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | simp
    · have hqc := prime_mem_of_le_thirteen hq (by omega)
      rcases hqc with rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | simp
    · have hq5 : q = 5 := by nlinarith
      subst hq5
      simp
    · omega
    · omega
    · omega
  · intro hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, isSemiprime_of_primes 2 2 (by decide) (by decide)⟩
    · exact ⟨by decide, isSemiprime_of_primes 2 3 (by decide) (by decide)⟩
    · exact ⟨by decide, isSemiprime_of_primes 3 3 (by decide) (by decide)⟩
    · exact ⟨by decide, isSemiprime_of_primes 2 5 (by decide) (by decide)⟩
    · exact ⟨by decide, isSemiprime_of_primes 2 7 (by decide) (by decide)⟩
    · exact ⟨by decide, isSemiprime_of_primes 3 5 (by decide) (by decide)⟩
    · exact ⟨by decide, isSemiprime_of_primes 3 7 (by decide) (by decide)⟩
    · exact ⟨by decide, isSemiprime_of_primes 2 11 (by decide) (by decide)⟩
    · exact ⟨by decide, isSemiprime_of_primes 5 5 (by decide) (by decide)⟩

/-- There are `9` semiprimes not exceeding `25`. -/
theorem semiprimeCounting_25 : semiprimeCounting 25 = 9 := by
  rw [semiprimeCounting_def, semiprimesLE_25]
  decide

/-- The semiprimes up to `22` are `{4, 6, 9, 10, 14, 15, 21, 22}` (OEIS A001358). -/
theorem semiprimesLE_22 : semiprimesLE 22 = {4, 6, 9, 10, 14, 15, 21, 22} := by
  ext n
  have h25 : n ≤ 25 ∧ n.IsSemiprime ↔
      n = 4 ∨ n = 6 ∨ n = 9 ∨ n = 10 ∨ n = 14 ∨ n = 15 ∨ n = 21 ∨ n = 22 ∨ n = 25 := by
    rw [← mem_semiprimesLE, semiprimesLE_25]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [mem_semiprimesLE]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hn22, hn⟩
    have := h25.mp ⟨by omega, hn⟩
    omega
  · intro hn
    refine ⟨by omega, (h25.mpr ?_).2⟩
    omega

/-- There are `8` semiprimes not exceeding `22`. -/
theorem semiprimeCounting_22 : semiprimeCounting 22 = 8 := by
  rw [semiprimeCounting_def, semiprimesLE_22]
  decide

/-- The distinct-factor semiprimes up to `26` are `{6, 10, 14, 15, 21, 22, 26}` (OEIS A006881). -/
theorem distinctSemiprimesLE_26 :
    distinctSemiprimesLE 26 = {6, 10, 14, 15, 21, 22, 26} := by
  ext n
  rw [mem_distinctSemiprimesLE]
  constructor
  · rintro ⟨hn26, hn⟩
    obtain ⟨p, q, hp, hq, hpq, rfl⟩ := isDistinctSemiprime_iff_exists_prime_lt.mp hn
    have hp_sq : p * p < 26 := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hpq hp.pos) hn26
    have hpc := prime_mem_of_le_thirteen hp (by nlinarith)
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl
    · have hqc := prime_mem_of_le_thirteen hq (by omega)
      rcases hqc with rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | simp
    · have hqc := prime_mem_of_le_thirteen hq (by omega)
      rcases hqc with rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | simp
    · omega
    · omega
    · omega
    · omega
  · intro hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, isDistinctSemiprime_of_primes_lt 2 3 (by decide) (by decide) (by decide)⟩
    · exact ⟨by decide, isDistinctSemiprime_of_primes_lt 2 5 (by decide) (by decide) (by decide)⟩
    · exact ⟨by decide, isDistinctSemiprime_of_primes_lt 2 7 (by decide) (by decide) (by decide)⟩
    · exact ⟨by decide, isDistinctSemiprime_of_primes_lt 3 5 (by decide) (by decide) (by decide)⟩
    · exact ⟨by decide, isDistinctSemiprime_of_primes_lt 3 7 (by decide) (by decide) (by decide)⟩
    · exact ⟨by decide, isDistinctSemiprime_of_primes_lt 2 11 (by decide) (by decide) (by decide)⟩
    · exact ⟨by decide, isDistinctSemiprime_of_primes_lt 2 13 (by decide) (by decide) (by decide)⟩

/-- There are `7` distinct-factor semiprimes not exceeding `26`. -/
theorem distinctSemiprimeCounting_26 : distinctSemiprimeCounting 26 = 7 := by
  rw [distinctSemiprimeCounting_def, distinctSemiprimesLE_26]
  decide

end Witnesses

end Papers.arxiv_2210_08614
