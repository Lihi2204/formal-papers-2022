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

public import Papers.arxiv_2210_08614.Defs

/-!
# Semi-Prime Counting Function Formulas

Formalizes the classical semiprime counting formula, the prime-multiple counting lemmas, the
ordered prime-pair counting formula, the squarefree/diagonal decomposition, the resulting additive
semiprime counting formula, and the `N = 25` numerical verification over `ℕ`, `ℤ`, and `ℝ`.

## Main declarations

- **Classical semiprime counting formula**:
  - `semiprimeCounting_eq_sum_range`, `semiprimeCounting_eq_sum_Icc`,
    `semiprimeCounting_cast_eq_sum_Icc_int`, `realSemiprimeCounting_eq_sum_Icc`,
    `realSemiprimeCounting_cast_eq_sum_Icc`.
- **Prime-multiple counting and counterexample**:
  - `card_filter_exists_two_mul_prime`, `ncard_exists_two_mul_prime`,
    `real_ncard_exists_two_mul_prime`: counting numbers of the form `2 * p` up to a bound.
  - `card_filter_exists_mul_prime`, `ncard_exists_mul_prime`, `real_ncard_exists_mul_prime`:
    counting numbers of the form `p * q` for fixed prime `p`.
  - `erratum1_corollary1_counterexample`, `erratum1_corollary1_not_forall`: counterexample at
    `N = 6`, `p = 2`, `q = 3` and universal negation disproving the misprinted bound `π(N / q)`.
- **Ordered prime pairs**:
  - `sum_Icc_primeCounting_div_full_eq`, `card_primePairsLE_eq_sum_range`,
    `card_primePairsLE_eq_sum_Icc`, `ncard_primePairs_eq_sum_Icc`,
    `real_ncard_primePairs_eq_sum_Icc`.
- **Distinct-factor and diagonal decompositions**:
  - `card_primePairsLE_lt_eq_distinctSemiprimeCounting`, `card_primePairsLE_gt_eq_lt`,
    `card_primePairsLE_eq_two_mul_distinct_add_diag`, `semiprimeCounting_eq_distinct_add_diag`.
  - `card_filter_prime_sq_le`, `ncard_prime_sq_le`, `card_primePairsLE_diag`,
    `real_ncard_prime_sq_le`.
- **Additive semiprime counting formula**:
  - `two_mul_semiprimeCounting_eq_sum_Icc`, `semiprimeCounting_eq_add_div_two`,
    `semiprimeCounting_eq_sum_range_add_div_two`, `semiprimeCounting_cast_eq_add_div_two`,
    `realSemiprimeCounting_eq_add_div_two`, `realSemiprimeCounting_cast_eq_add_div_two`.
- **Numerical verification at `N = 25`**:
  - `example1_eq1_25`, `example1_eq3_25`, `real_example1_values_25`,
    `real_example1_decimal_values_25`.

## Source correspondence

- `conference_101719.tex`, `arXiv:2210.08614`:
  - §1 Introduction, Eq. (1) (lines 39–42): `semiprimeCounting_eq_sum_range`,
    `semiprimeCounting_eq_sum_Icc`, `semiprimeCounting_cast_eq_sum_Icc_int`,
    `realSemiprimeCounting_eq_sum_Icc`, `realSemiprimeCounting_cast_eq_sum_Icc`.
  - §2 Lemma 1 (lines 46–49): `card_filter_exists_two_mul_prime`, `ncard_exists_two_mul_prime`,
    `real_ncard_exists_two_mul_prime`.
  - §2 Corollary 1 (lines 51–55): `card_filter_exists_mul_prime`, `ncard_exists_mul_prime`,
    `real_ncard_exists_mul_prime`, `erratum1_corollary1_counterexample`,
    `erratum1_corollary1_not_forall`.
  - §2 Lemma 2 & Eq. (2) (lines 57–64): `sum_Icc_primeCounting_div_full_eq`,
    `card_primePairsLE_eq_sum_range`, `card_primePairsLE_eq_sum_Icc`,
    `ncard_primePairs_eq_sum_Icc`, `real_ncard_primePairs_eq_sum_Icc`.
  - §2 Note (line 66): `card_primePairsLE_lt_eq_distinctSemiprimeCounting`,
    `card_primePairsLE_gt_eq_lt`, `card_primePairsLE_eq_two_mul_distinct_add_diag`,
    `semiprimeCounting_eq_distinct_add_diag`.
  - §2 Lemma 3 (lines 68–72): `card_filter_prime_sq_le`, `ncard_prime_sq_le`,
    `card_primePairsLE_diag`, `real_ncard_prime_sq_le`.
  - §2 Theorem 1, Eqs. (3)–(4) (lines 74–84): `two_mul_semiprimeCounting_eq_sum_Icc`,
    `semiprimeCounting_eq_add_div_two`, `semiprimeCounting_eq_sum_range_add_div_two`,
    `semiprimeCounting_cast_eq_add_div_two`, `realSemiprimeCounting_eq_add_div_two`,
    `realSemiprimeCounting_cast_eq_add_div_two`.
  - §3 Example 1, Eqs. (5)–(7) (lines 88–109): `example1_eq1_25`, `example1_eq3_25`,
    `real_example1_values_25`, `real_example1_decimal_values_25`.
-/

public section

namespace Papers.arxiv_2210_08614

open Finset

section Helpers

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (M : ℕ) (f : ℕ → α) :
    ∑ k ∈ Icc 1 M, f (k - 1) = ∑ k ∈ range M, f k := by
  refine sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro k hk
    rw [mem_Icc] at hk
    rw [mem_range]
    omega
  · intro k₁ hk₁ k₂ hk₂ h
    rw [mem_Icc] at hk₁ hk₂
    omega
  · intro j hj
    rw [mem_range] at hj
    exact ⟨j + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

end Helpers

section ClassicalFormula

/-- The number of semiprimes `≤ N` equals `∑ k < π(⌊√N⌋), (π(N / p_k) - k)`. -/
theorem semiprimeCounting_eq_sum_range (N : ℕ) :
    semiprimeCounting N =
      ∑ k ∈ range (Nat.primeCounting (Nat.sqrt N)),
        (Nat.primeCounting (N / Nat.nth Nat.Prime k) - k) := by
  let S : Finset ((_ : ℕ) × ℕ) :=
    (range (Nat.primeCounting (Nat.sqrt N))).sigma fun k ↦
      Nat.primesLE (N / Nat.nth Nat.Prime k) \ Nat.primesBelow (Nat.nth Nat.Prime k)
  have hS :
      S.card =
        ∑ k ∈ range (Nat.primeCounting (Nat.sqrt N)),
          (Nat.primeCounting (N / Nat.nth Nat.Prime k) - k) := by
    rw [Finset.card_sigma]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_range] at hk
    have hle : Nat.nth Nat.Prime k ≤ Nat.sqrt N := lt_primeCounting_iff_nth_le.mp hk
    have hsq : Nat.nth Nat.Prime k * Nat.nth Nat.Prime k ≤ N := Nat.le_sqrt.mp hle
    have hdiv : Nat.nth Nat.Prime k ≤ N / Nat.nth Nat.Prime k :=
      (Nat.le_div_iff_mul_le (Nat.prime_nth_prime k).pos).mpr hsq
    have hsub :
        Nat.primesBelow (Nat.nth Nat.Prime k) ⊆ Nat.primesLE (N / Nat.nth Nat.Prime k) := by
      intro q hq
      rw [Nat.mem_primesBelow] at hq
      exact Nat.mem_primesLE.mpr ⟨hq.1.le.trans hdiv, hq.2⟩
    rw [card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
      Nat.primesBelow_card_eq_primeCounting', Nat.primeCounting'_nth_eq]
  rw [← hS, ← semiprimesLE_card_eq_semiprimeCounting]
  refine (card_bij (fun x _ ↦ Nat.nth Nat.Prime x.1 * x.2) ?_ ?_ ?_).symm
  · rintro ⟨k, q⟩ hkq
    rw [mem_sigma, mem_range, mem_sdiff, Nat.mem_primesLE, Nat.mem_primesBelow] at hkq
    rcases hkq with ⟨_, ⟨hqdiv, hq⟩, _⟩
    have hp : (Nat.nth Nat.Prime k).Prime := Nat.prime_nth_prime k
    have hmul : Nat.nth Nat.Prime k * q ≤ N := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hp.pos).mp hqdiv
    exact mem_semiprimesLE.mpr ⟨hmul, hp.mul_isAlmostPrime_two hq⟩
  · rintro ⟨k₁, q₁⟩ h₁ ⟨k₂, q₂⟩ h₂ heq
    rw [mem_sigma, mem_range, mem_sdiff, Nat.mem_primesLE, Nat.mem_primesBelow] at h₁ h₂
    rcases h₁ with ⟨_, ⟨_, hq₁⟩, hn₁⟩
    rcases h₂ with ⟨_, ⟨_, hq₂⟩, hn₂⟩
    have hle₁ : Nat.nth Nat.Prime k₁ ≤ q₁ := by
      by_contra! hlt
      exact hn₁ ⟨hlt, hq₁⟩
    have hle₂ : Nat.nth Nat.Prime k₂ ≤ q₂ := by
      by_contra! hlt
      exact hn₂ ⟨hlt, hq₂⟩
    obtain ⟨hp_eq, hq_eq⟩ := eq_of_prime_mul_le_eq (Nat.prime_nth_prime k₁) hq₁ hle₁
      (Nat.prime_nth_prime k₂) hq₂ hle₂ heq
    have hk_eq : k₁ = k₂ := Nat.nth_injective Nat.infinite_setOfPred_prime hp_eq
    subst hk_eq hq_eq
    rfl
  · intro n hn
    rw [mem_semiprimesLE] at hn
    obtain ⟨hnN, hsemi⟩ := hn
    obtain ⟨p, q, hp, hq, hpq, rfl⟩ := isSemiprime_iff_exists_prime_mul_le.mp hsemi
    have hpsq : p * p ≤ N := (Nat.mul_le_mul_left p hpq).trans hnN
    have hpsqrt : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr hpsq
    have hp_mem : p ∈ Nat.primesLE (Nat.sqrt N) := Nat.mem_primesLE.mpr ⟨hpsqrt, hp⟩
    rw [Nat.primesLE_eq_image_nth, mem_image] at hp_mem
    obtain ⟨k, hk, rfl⟩ := hp_mem
    have hqdiv : q ≤ N / Nat.nth Nat.Prime k :=
      (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [mul_comm] using hnN)
    have hq_not : q ∉ Nat.primesBelow (Nat.nth Nat.Prime k) := by
      intro hmem
      rw [Nat.mem_primesBelow] at hmem
      omega
    refine ⟨⟨k, q⟩,
      mem_sigma.mpr ⟨hk, mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hqdiv, hq⟩, hq_not⟩⟩, rfl⟩

/-- The number of semiprimes `≤ N` equals `∑ k ∈ Icc 1 (π(⌊√N⌋)), (π(N / p_{k-1}) - k + 1)`. -/
theorem semiprimeCounting_eq_sum_Icc (N : ℕ) :
    semiprimeCounting N =
      ∑ k ∈ Icc 1 (Nat.primeCounting (Nat.sqrt N)),
        (Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1)) - k + 1) := by
  rw [semiprimeCounting_eq_sum_range,
    ← sum_Icc_one_eq_sum_range (Nat.primeCounting (Nat.sqrt N))
      fun k ↦ Nat.primeCounting (N / Nat.nth Nat.Prime k) - k]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_Icc] at hk
  have hle : k ≤ Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1)) :=
    le_primeCounting_div_of_le_primeCounting_sqrt hk.1 hk.2
  omega

/-- Integer-cast form of the classical semiprime counting formula. -/
theorem semiprimeCounting_cast_eq_sum_Icc_int (N : ℕ) :
    (semiprimeCounting N : ℤ) =
      ∑ k ∈ Icc 1 (Nat.primeCounting (Nat.sqrt N)),
        ((Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1)) : ℤ) - k + 1) := by
  rw [semiprimeCounting_eq_sum_Icc, Nat.cast_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_Icc] at hk
  have hle : k ≤ Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1)) :=
    le_primeCounting_div_of_le_primeCounting_sqrt hk.1 hk.2
  omega

end ClassicalFormula

section PrimeMultiples

/-- For a prime `p`, the number of integers `n ∈ [1, N]` of the form `p * q` with `q ∈ [1, N]`
prime equals `π(N / p)`. -/
theorem card_filter_exists_mul_prime (N : ℕ) {p : ℕ} (hp : p.Prime) :
    ((Icc 1 N).filter fun n ↦ ∃ q ∈ (Icc 1 N : Finset ℕ), q.Prime ∧ n = p * q).card =
      Nat.primeCounting (N / p) := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  refine (card_bij (fun q _ ↦ p * q) ?_ ?_ ?_).symm
  · intro q hq
    rw [Nat.mem_primesLE] at hq
    have hmul : p * q ≤ N := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hp.pos).mp hq.1
    have hqN : q ≤ N := (Nat.le_mul_of_pos_left q hp.pos).trans hmul
    have hpq1 : 1 ≤ p * q := Nat.mul_le_mul hp.one_le hq.2.one_le
    exact mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hpq1, hmul⟩, ⟨q, mem_Icc.mpr ⟨hq.2.one_le, hqN⟩, hq.2, rfl⟩⟩
  · intro q₁ _ q₂ _ h
    exact Nat.mul_left_cancel hp.pos h
  · intro n hn
    rw [mem_filter, mem_Icc] at hn
    rcases hn with ⟨⟨_, hnN⟩, q, _, hq, rfl⟩
    have hqdiv : q ≤ N / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [mul_comm] using hnN)
    exact ⟨q, Nat.mem_primesLE.mpr ⟨hqdiv, hq⟩, rfl⟩

/-- For a prime `p`, the cardinality of `{n : ℕ | n ≤ N ∧ ∃ q, q.Prime ∧ n = p * q}` equals
`π(N / p)`. -/
theorem ncard_exists_mul_prime (N : ℕ) {p : ℕ} (hp : p.Prime) :
    ({n : ℕ | n ≤ N ∧ ∃ q, q.Prime ∧ n = p * q}).ncard = Nat.primeCounting (N / p) := by
  have hset :
      {n : ℕ | n ≤ N ∧ ∃ q, q.Prime ∧ n = p * q} =
        (((Icc 1 N).filter fun n ↦ ∃ q ∈ (Icc 1 N : Finset ℕ), q.Prime ∧ n = p * q) :
          Set ℕ) := by
    ext n
    rw [Set.mem_ofPred_eq, mem_coe, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hnN, q, hq, rfl⟩
      have hqN : q ≤ N := (Nat.le_mul_of_pos_left q hp.pos).trans hnN
      exact ⟨⟨Nat.mul_le_mul hp.one_le hq.one_le, hnN⟩,
        ⟨q, mem_Icc.mpr ⟨hq.one_le, hqN⟩, hq, rfl⟩⟩
    · rintro ⟨⟨_, hnN⟩, q, _, hq, rfl⟩
      exact ⟨hnN, q, hq, rfl⟩
  rw [hset, Set.ncard_coe_finset]
  exact card_filter_exists_mul_prime N hp

/-- The number of integers `n ∈ [1, N]` of the form `2 * p` with `p ∈ [1, N]` prime equals
`π(N / 2)`. -/
theorem card_filter_exists_two_mul_prime (N : ℕ) :
    ((Icc 1 N).filter fun n ↦ ∃ p ∈ (Icc 1 N : Finset ℕ), p.Prime ∧ n = 2 * p).card =
      Nat.primeCounting (N / 2) :=
  card_filter_exists_mul_prime N Nat.prime_two

/-- The cardinality of `{n : ℕ | n ≤ N ∧ ∃ p, p.Prime ∧ n = 2 * p}` equals `π(N / 2)`. -/
theorem ncard_exists_two_mul_prime (N : ℕ) :
    ({n : ℕ | n ≤ N ∧ ∃ p, p.Prime ∧ n = 2 * p}).ncard = Nat.primeCounting (N / 2) :=
  ncard_exists_mul_prime N Nat.prime_two

/-- Counterexample at `N = 6`, `p = 2`, `q = 3` showing that the count of prime multiples
`2 * q' ≤ 6` equals `π(6 / 2)` and differs from `π(6 / 3)`. -/
theorem erratum1_corollary1_counterexample :
    let N := 6
    let p := 2
    let q := 3
    p.Prime ∧ q.Prime ∧
      ((Icc 1 N).filter fun n ↦ ∃ q' ∈ (Icc 1 N : Finset ℕ), q'.Prime ∧ n = p * q').card =
        Nat.primeCounting (N / p) ∧
      ((Icc 1 N).filter fun n ↦ ∃ q' ∈ (Icc 1 N : Finset ℕ), q'.Prime ∧ n = p * q').card ≠
        Nat.primeCounting (N / q) := by
  refine ⟨Nat.prime_two, Nat.prime_three, card_filter_exists_mul_prime 6 Nat.prime_two, ?_⟩
  rw [card_filter_exists_mul_prime 6 Nat.prime_two, ← Nat.primesLE_card_eq_primeCounting,
    ← Nat.primesLE_card_eq_primeCounting]
  decide

/-- Universal negation of the misprinted Corollary 1 bound `π(N / q)`. -/
theorem erratum1_corollary1_not_forall :
    ¬ ∀ (N p q : ℕ), p.Prime → q.Prime →
      ({n : ℕ | n ≤ N ∧ ∃ q', q'.Prime ∧ n = p * q'}).ncard = Nat.primeCounting (N / q) := by
  intro h
  have h6 := h 6 2 3 Nat.prime_two Nat.prime_three
  rw [ncard_exists_mul_prime 6 Nat.prime_two, ← Nat.primesLE_card_eq_primeCounting,
    ← Nat.primesLE_card_eq_primeCounting] at h6
  revert h6
  decide

end PrimeMultiples

section PrimePairs

/-- Truncating the sum `∑ k ∈ Icc 1 (π(N)), π(N / p_{k-1})` at `π(N / 2)` leaves the sum
unchanged. -/
theorem sum_Icc_primeCounting_div_full_eq (N : ℕ) :
    ∑ k ∈ Icc 1 (Nat.primeCounting N), Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1)) =
      ∑ k ∈ Icc 1 (Nat.primeCounting (N / 2)),
        Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1)) := by
  have hsub : Icc 1 (Nat.primeCounting (N / 2)) ⊆ Icc 1 (Nat.primeCounting N) :=
    Icc_subset_Icc_right (Nat.monotone_primeCounting (Nat.div_le_self N 2))
  refine (sum_subset hsub ?_).symm
  intro k hk hnot
  rw [mem_Icc] at hk hnot
  have hk_gt : Nat.primeCounting (N / 2) < k := by omega
  exact primeCounting_div_nth_eq_zero_of_le (by omega)

/-- The number of ordered prime pairs `(p, q)` with `p * q ≤ N` equals
`∑ k < π(N / 2), π(N / p_k)`. -/
theorem card_primePairsLE_eq_sum_range (N : ℕ) :
    (primePairsLE N).card =
      ∑ k ∈ range (Nat.primeCounting (N / 2)), Nat.primeCounting (N / Nat.nth Nat.Prime k) := by
  have hpart :
      (primePairsLE N).card = ∑ p ∈ Nat.primesLE N, Nat.primeCounting (N / p) := by
    have hsigma :
        ((Nat.primesLE N).sigma fun p ↦ Nat.primesLE (N / p)).card =
          ∑ p ∈ Nat.primesLE N, Nat.primeCounting (N / p) := by
      rw [Finset.card_sigma]
      refine sum_congr rfl fun p _ ↦ Nat.primesLE_card_eq_primeCounting (N / p)
    rw [← hsigma]
    refine (card_bij (fun x _ ↦ (x.1, x.2)) ?_ ?_ ?_).symm
    · rintro ⟨p, q⟩ hmem
      rw [mem_sigma, Nat.mem_primesLE, Nat.mem_primesLE] at hmem
      rcases hmem with ⟨⟨_, hp⟩, ⟨hqdiv, hq⟩⟩
      have hmul : p * q ≤ N := by
        rw [Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le hp.pos).mp hqdiv
      exact mem_primePairsLE.mpr ⟨hp, hq, hmul⟩
    · rintro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ heq
      rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
      rfl
    · rintro ⟨p, q⟩ hmem
      rw [mem_primePairsLE] at hmem
      rcases hmem with ⟨hp, hq, hmul⟩
      dsimp only at hp hq hmul
      have hpN : p ≤ N := (Nat.le_mul_of_pos_right p hq.pos).trans hmul
      have hqdiv : q ≤ N / p :=
        (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [mul_comm] using hmul)
      exact ⟨⟨p, q⟩,
        mem_sigma.mpr ⟨Nat.mem_primesLE.mpr ⟨hpN, hp⟩, Nat.mem_primesLE.mpr ⟨hqdiv, hq⟩⟩, rfl⟩
  rw [hpart, Nat.sum_primesLE_eq_sum_range_nth,
    ← sum_Icc_one_eq_sum_range (Nat.primeCounting N)
      fun k ↦ Nat.primeCounting (N / Nat.nth Nat.Prime k),
    sum_Icc_primeCounting_div_full_eq,
    sum_Icc_one_eq_sum_range (Nat.primeCounting (N / 2))
      fun k ↦ Nat.primeCounting (N / Nat.nth Nat.Prime k)]

/-- The number of ordered prime pairs `(p, q)` with `p * q ≤ N` equals
`∑ k ∈ Icc 1 (π(N / 2)), π(N / p_{k-1})`. -/
theorem card_primePairsLE_eq_sum_Icc (N : ℕ) :
    (primePairsLE N).card =
      ∑ k ∈ Icc 1 (Nat.primeCounting (N / 2)),
        Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1)) := by
  rw [card_primePairsLE_eq_sum_range,
    sum_Icc_one_eq_sum_range (Nat.primeCounting (N / 2))
      fun k ↦ Nat.primeCounting (N / Nat.nth Nat.Prime k)]

/-- Set-cardinality form of the ordered prime-pair counting formula over `ℕ`. -/
theorem ncard_primePairs_eq_sum_Icc (N : ℕ) :
    ({pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ pq.1 * pq.2 ≤ N}).ncard =
      ∑ k ∈ Icc 1 (Nat.primeCounting (N / 2)),
        Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1)) := by
  have hset :
      {pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ pq.1 * pq.2 ≤ N} =
        (primePairsLE N : Set (ℕ × ℕ)) := by
    ext pq
    rw [Set.mem_ofPred_eq, mem_coe, mem_primePairsLE]
  rw [hset, Set.ncard_coe_finset, card_primePairsLE_eq_sum_Icc]

end PrimePairs

section NoteAndLemma3

/-- The number of ordered prime pairs `(p, q)` with `p < q` and `p * q ≤ N` equals the number of
distinct-factor semiprimes `≤ N`. -/
theorem card_primePairsLE_lt_eq_distinctSemiprimeCounting (N : ℕ) :
    ((primePairsLE N).filter fun pq ↦ pq.1 < pq.2).card = distinctSemiprimeCounting N := by
  rw [← distinctSemiprimesLE_card_eq_distinctSemiprimeCounting]
  refine card_bij (fun pq _ ↦ pq.1 * pq.2) ?_ ?_ ?_
  · rintro ⟨p, q⟩ hpq
    rw [mem_filter, mem_primePairsLE] at hpq
    rcases hpq with ⟨⟨hp, hq, hmul⟩, hlt⟩
    exact mem_distinctSemiprimesLE.mpr
      ⟨hmul, isDistinctSemiprime_iff_exists_prime_lt.mpr ⟨p, q, hp, hq, hlt, rfl⟩⟩
  · rintro ⟨p₁, q₁⟩ h₁ ⟨p₂, q₂⟩ h₂ heq
    rw [mem_filter, mem_primePairsLE] at h₁ h₂
    obtain ⟨rfl, rfl⟩ :=
      eq_of_prime_mul_le_eq h₁.1.1 h₁.1.2.1 h₁.2.le h₂.1.1 h₂.1.2.1 h₂.2.le heq
    rfl
  · intro n hn
    rw [mem_distinctSemiprimesLE] at hn
    obtain ⟨p, q, hp, hq, hlt, rfl⟩ := isDistinctSemiprime_iff_exists_prime_lt.mp hn.2
    exact ⟨(p, q), mem_filter.mpr ⟨mem_primePairsLE.mpr ⟨hp, hq, hn.1⟩, hlt⟩, rfl⟩

/-- Reversing pairs shows that ordered prime pairs `(p, q)` with `q < p` and `p * q ≤ N` are
equinumerous with those satisfying `p < q`. -/
theorem card_primePairsLE_gt_eq_lt (N : ℕ) :
    ((primePairsLE N).filter fun pq ↦ pq.2 < pq.1).card =
      ((primePairsLE N).filter fun pq ↦ pq.1 < pq.2).card := by
  refine card_bij (fun pq _ ↦ (pq.2, pq.1)) ?_ ?_ ?_
  · rintro ⟨p, q⟩ hpq
    rw [mem_filter, mem_primePairsLE] at hpq
    rw [mem_filter, mem_primePairsLE]
    exact ⟨⟨hpq.1.2.1, hpq.1.1, by simpa [mul_comm] using hpq.1.2.2⟩, hpq.2⟩
  · rintro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ heq
    rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
    rfl
  · rintro ⟨p, q⟩ hpq
    rw [mem_filter, mem_primePairsLE] at hpq
    exact ⟨(q, p),
      mem_filter.mpr ⟨mem_primePairsLE.mpr
        ⟨hpq.1.2.1, hpq.1.1, by simpa [mul_comm] using hpq.1.2.2⟩, hpq.2⟩,
      rfl⟩

/-- The total number of ordered prime pairs `(p, q)` with `p * q ≤ N` equals twice the
distinct-factor semiprime count plus the number of diagonal pairs `(p, p)`. -/
theorem card_primePairsLE_eq_two_mul_distinct_add_diag (N : ℕ) :
    (primePairsLE N).card =
      2 * distinctSemiprimeCounting N + ((primePairsLE N).filter fun pq ↦ pq.1 = pq.2).card := by
  have hsplit1 :
      ((primePairsLE N).filter fun pq ↦ pq.1 ≠ pq.2).card +
          ((primePairsLE N).filter fun pq ↦ pq.1 = pq.2).card =
        (primePairsLE N).card := by
    rw [add_comm]
    exact card_filter_add_card_filter_not (fun pq : ℕ × ℕ ↦ pq.1 = pq.2)
  have hne_eq :
      ((primePairsLE N).filter fun pq ↦ pq.1 ≠ pq.2) =
        ((primePairsLE N).filter fun pq ↦ pq.1 < pq.2) ∪
          ((primePairsLE N).filter fun pq ↦ pq.2 < pq.1) := by
    ext ⟨p, q⟩
    simp only [mem_filter, mem_union, ne_iff_lt_or_gt, and_or_left]
  have hdisj :
      Disjoint ((primePairsLE N).filter fun pq ↦ pq.1 < pq.2)
        ((primePairsLE N).filter fun pq ↦ pq.2 < pq.1) := by
    rw [disjoint_left]
    intro ⟨p, q⟩ h₁ h₂
    rw [mem_filter] at h₁ h₂
    dsimp only at h₁ h₂
    omega
  rw [← hsplit1, hne_eq, card_union_of_disjoint hdisj, card_primePairsLE_gt_eq_lt,
    card_primePairsLE_lt_eq_distinctSemiprimeCounting, two_mul]

/-- The number of semiprimes `≤ N` equals the distinct-factor semiprime count plus the number of
primes `p ≤ N` satisfying `p ^ 2 ≤ N`. -/
theorem semiprimeCounting_eq_distinct_add_diag (N : ℕ) :
    semiprimeCounting N =
      distinctSemiprimeCounting N + ((Nat.primesLE N).filter fun p ↦ p ^ 2 ≤ N).card := by
  have hsub := distinctSemiprimesLE_subset_semiprimesLE N
  have hsdiff :
      (semiprimesLE N \ distinctSemiprimesLE N).card =
        ((Nat.primesLE N).filter fun p ↦ p ^ 2 ≤ N).card := by
    refine (card_bij (fun p _ ↦ p ^ 2) ?_ ?_ ?_).symm
    · intro p hp
      rw [mem_filter, Nat.mem_primesLE] at hp
      have hsemi : (p ^ 2).IsSemiprime := by
        rw [sq]
        exact hp.1.2.mul_isAlmostPrime_two hp.1.2
      have hndist : ¬ IsDistinctSemiprime (p ^ 2) := by
        intro hd
        rw [isDistinctSemiprime_def] at hd
        exact hp.1.2.not_isUnit (hd.2 p (by rw [sq]))
      exact mem_sdiff.mpr ⟨mem_semiprimesLE.mpr ⟨hp.2, hsemi⟩, fun hmem ↦
        hndist (mem_distinctSemiprimesLE.mp hmem).2⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [mem_filter, Nat.mem_primesLE] at hp₁ hp₂
      have hsq : p₁ * p₁ = p₂ * p₂ := by simpa [sq] using heq
      exact (eq_of_prime_mul_le_eq hp₁.1.2 hp₁.1.2 le_rfl hp₂.1.2 hp₂.1.2 le_rfl hsq).1
    · intro n hn
      rw [mem_sdiff, mem_semiprimesLE, mem_distinctSemiprimesLE] at hn
      rcases hn with ⟨⟨hnN, hsemi⟩, hnot⟩
      obtain ⟨p, q, hp, hq, hpq, rfl⟩ := isSemiprime_iff_exists_prime_mul_le.mp hsemi
      have heq : p = q := by
        by_contra hne
        have hlt : p < q := lt_of_le_of_ne hpq hne
        exact hnot ⟨hnN, isDistinctSemiprime_iff_exists_prime_lt.mpr ⟨p, q, hp, hq, hlt, rfl⟩⟩
      subst heq
      have hpN : p ≤ N := (Nat.le_mul_of_pos_right p hp.pos).trans hnN
      refine ⟨p, mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpN, hp⟩, by simpa [sq] using hnN⟩, ?_⟩
      simp [sq]
  rw [← semiprimesLE_card_eq_semiprimeCounting,
    ← distinctSemiprimesLE_card_eq_distinctSemiprimeCounting,
    ← hsdiff, add_comm, card_sdiff_add_card_eq_card hsub]

/-- The number of primes `p ≤ N` satisfying `p ^ 2 ≤ N` equals `π(⌊√N⌋)`. -/
theorem card_filter_prime_sq_le (N : ℕ) :
    ((Nat.primesLE N).filter fun p ↦ p ^ 2 ≤ N).card = Nat.primeCounting (Nat.sqrt N) := by
  have hset : (Nat.primesLE N).filter (fun p ↦ p ^ 2 ≤ N) = Nat.primesLE (Nat.sqrt N) := by
    ext p
    rw [mem_filter, Nat.mem_primesLE, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_, hp⟩, hsq⟩
      exact ⟨Nat.le_sqrt'.mpr hsq, hp⟩
    · rintro ⟨hsqrt, hp⟩
      exact ⟨⟨hsqrt.trans (Nat.sqrt_le_self N), hp⟩, Nat.le_sqrt'.mp hsqrt⟩
  rw [hset, Nat.primesLE_card_eq_primeCounting]

/-- The cardinality of `{p : ℕ | p.Prime ∧ p ^ 2 ≤ N}` equals `π(⌊√N⌋)`. -/
theorem ncard_prime_sq_le (N : ℕ) :
    ({p : ℕ | p.Prime ∧ p ^ 2 ≤ N}).ncard = Nat.primeCounting (Nat.sqrt N) := by
  have hset : {p : ℕ | p.Prime ∧ p ^ 2 ≤ N} = (Nat.primesLE (Nat.sqrt N) : Set ℕ) := by
    ext p
    rw [Set.mem_ofPred_eq, mem_coe, Nat.mem_primesLE, and_comm (a := p ≤ Nat.sqrt N)]
    exact and_congr_right fun _ ↦ (Nat.le_sqrt').symm
  rw [hset, Set.ncard_coe_finset, Nat.primesLE_card_eq_primeCounting]

/-- The number of diagonal prime pairs `(p, p)` with `p * p ≤ N` equals `π(⌊√N⌋)`. -/
theorem card_primePairsLE_diag (N : ℕ) :
    ((primePairsLE N).filter fun pq ↦ pq.1 = pq.2).card = Nat.primeCounting (Nat.sqrt N) := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  refine (card_bij (fun p _ ↦ (p, p)) ?_ ?_ ?_).symm
  · intro p hp
    rw [Nat.mem_primesLE] at hp
    rw [mem_filter, mem_primePairsLE]
    exact ⟨⟨hp.2, hp.2, Nat.le_sqrt.mp hp.1⟩, rfl⟩
  · intro p₁ _ p₂ _ heq
    exact (Prod.ext_iff.mp heq).1
  · rintro ⟨p, q⟩ hpq
    rw [mem_filter, mem_primePairsLE] at hpq
    rcases hpq with ⟨⟨hp, _, hmul⟩, heq⟩
    dsimp only at hp hmul heq
    subst heq
    exact ⟨p, Nat.mem_primesLE.mpr ⟨Nat.le_sqrt.mpr hmul, hp⟩, rfl⟩

end NoteAndLemma3

section Theorem1

/-- Twice the semiprime counting function at `N` equals
`(∑ k ∈ Icc 1 (π(N / 2)), π(N / p_{k-1})) + π(⌊√N⌋)`. -/
theorem two_mul_semiprimeCounting_eq_sum_Icc (N : ℕ) :
    2 * semiprimeCounting N =
      (∑ k ∈ Icc 1 (Nat.primeCounting (N / 2)),
        Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1))) +
        Nat.primeCounting (Nat.sqrt N) := by
  have h1 := semiprimeCounting_eq_distinct_add_diag N
  have h2 := card_filter_prime_sq_le N
  have h3 := card_primePairsLE_eq_two_mul_distinct_add_diag N
  have h4 := card_primePairsLE_diag N
  have h5 := card_primePairsLE_eq_sum_Icc N
  omega

/-- Additive semiprime counting formula over `ℕ`:
`π⁽²⁾(N) = ((∑ k ∈ Icc 1 (π(N / 2)), π(N / p_{k-1})) + π(⌊√N⌋)) / 2`. -/
theorem semiprimeCounting_eq_add_div_two (N : ℕ) :
    semiprimeCounting N =
      ((∑ k ∈ Icc 1 (Nat.primeCounting (N / 2)),
          Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1))) +
        Nat.primeCounting (Nat.sqrt N)) / 2 := by
  have h := two_mul_semiprimeCounting_eq_sum_Icc N
  omega

/-- Zero-indexed `Finset.range` version of the additive semiprime counting formula over `ℕ`. -/
theorem semiprimeCounting_eq_sum_range_add_div_two (N : ℕ) :
    semiprimeCounting N =
      ((∑ k ∈ range (Nat.primeCounting (N / 2)), Nat.primeCounting (N / Nat.nth Nat.Prime k)) +
        Nat.primeCounting (Nat.sqrt N)) / 2 := by
  rw [semiprimeCounting_eq_add_div_two,
    sum_Icc_one_eq_sum_range (Nat.primeCounting (N / 2))
      fun k ↦ Nat.primeCounting (N / Nat.nth Nat.Prime k)]

/-- Real-cast form of the additive semiprime counting formula for `N : ℕ`. -/
theorem semiprimeCounting_cast_eq_add_div_two (N : ℕ) :
    (semiprimeCounting N : ℝ) =
      ((∑ k ∈ Icc 1 (Nat.primeCounting (N / 2)),
          (Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1)) : ℝ)) +
        Nat.primeCounting (Nat.sqrt N)) / 2 := by
  have h2r :
      (2 : ℝ) * (semiprimeCounting N : ℝ) =
        (∑ k ∈ Icc 1 (Nat.primeCounting (N / 2)),
          (Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1)) : ℝ)) +
          (Nat.primeCounting (Nat.sqrt N) : ℝ) := by
    exact_mod_cast two_mul_semiprimeCounting_eq_sum_Icc N
  linarith

end Theorem1

section Example1

/-- Verification of the classical semiprime counting formula at `N = 25`. -/
theorem example1_eq1_25 :
    ∑ k ∈ Icc 1 (Nat.primeCounting (Nat.sqrt 25)),
      (Nat.primeCounting (25 / Nat.nth Nat.Prime (k - 1)) - k + 1) = 9 := by
  rw [← semiprimeCounting_eq_sum_Icc, semiprimeCounting_25]

/-- Verification of the additive semiprime counting formula at `N = 25`. -/
theorem example1_eq3_25 :
    ((∑ k ∈ Icc 1 (Nat.primeCounting (25 / 2)),
        Nat.primeCounting (25 / Nat.nth Nat.Prime (k - 1))) +
      Nat.primeCounting (Nat.sqrt 25)) / 2 = 9 := by
  rw [← semiprimeCounting_eq_add_div_two, semiprimeCounting_25]

end Example1

section RealCutoffs

/-- Real-cutoff form of the classical semiprime counting formula (`ℕ`-valued). -/
theorem realSemiprimeCounting_eq_sum_Icc (x : ℝ) :
    realSemiprimeCounting x =
      ∑ k ∈ Icc 1 (realPrimeCounting (Real.sqrt x)),
        (realPrimeCounting (x / Nat.nth Nat.Prime (k - 1)) - k + 1) := by
  rw [realSemiprimeCounting_def, realPrimeCounting_sqrt, semiprimeCounting_eq_sum_Icc]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [realPrimeCounting_div_natCast]

/-- Real-cutoff form of the classical semiprime counting formula (`ℝ`-valued). -/
theorem realSemiprimeCounting_cast_eq_sum_Icc (x : ℝ) :
    (realSemiprimeCounting x : ℝ) =
      ∑ k ∈ Icc 1 (realPrimeCounting (Real.sqrt x)),
        ((realPrimeCounting (x / Nat.nth Nat.Prime (k - 1)) : ℝ) - k + 1) := by
  have hint :
      ((realSemiprimeCounting x : ℕ) : ℤ) =
        ∑ k ∈ Icc 1 (realPrimeCounting (Real.sqrt x)),
          (((realPrimeCounting (x / Nat.nth Nat.Prime (k - 1)) : ℕ) : ℤ) - k + 1) := by
    rw [realSemiprimeCounting_def, realPrimeCounting_sqrt,
      semiprimeCounting_cast_eq_sum_Icc_int ⌊x⌋₊]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [realPrimeCounting_div_natCast]
  have hreal := congrArg (Int.cast (R := ℝ)) hint
  simpa using hreal

/-- The number of integers `n` with `(n : ℝ) ≤ x` of the form `p * q` for fixed prime `p` and
varying prime `q` equals `realPrimeCounting (x / p)`. -/
theorem real_ncard_exists_mul_prime (x : ℝ) {p : ℕ} (hp : p.Prime) :
    ({n : ℕ | (n : ℝ) ≤ x ∧ ∃ q, q.Prime ∧ n = p * q}).ncard =
      realPrimeCounting (x / p) := by
  rcases le_or_gt 0 x with hx | hx
  · have hset :
        {n : ℕ | (n : ℝ) ≤ x ∧ ∃ q, q.Prime ∧ n = p * q} =
          {n : ℕ | n ≤ ⌊x⌋₊ ∧ ∃ q, q.Prime ∧ n = p * q} := by
      ext n
      simp only [Set.mem_ofPred_eq, Nat.le_floor_iff hx]
    rw [hset, ncard_exists_mul_prime ⌊x⌋₊ hp, realPrimeCounting_div_natCast]
  · have hset : {n : ℕ | (n : ℝ) ≤ x ∧ ∃ q, q.Prime ∧ n = p * q} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hnx, _⟩
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv : x / p < 2 := by
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
      have : x / p < 0 := div_neg_of_neg_of_pos hx hp_pos
      linarith
    rw [hset, Set.ncard_empty, realPrimeCounting_eq_zero_of_lt_two hdiv]

/-- The number of integers `n` with `(n : ℝ) ≤ x` of the form `2 * p` with `p` prime equals
`realPrimeCounting (x / 2)`. -/
theorem real_ncard_exists_two_mul_prime (x : ℝ) :
    ({n : ℕ | (n : ℝ) ≤ x ∧ ∃ p, p.Prime ∧ n = 2 * p}).ncard =
      realPrimeCounting (x / 2) := by
  simpa using real_ncard_exists_mul_prime x Nat.prime_two

/-- Real-cutoff form of the ordered prime-pair counting formula. -/
theorem real_ncard_primePairs_eq_sum_Icc (x : ℝ) :
    ({pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ (pq.1 * pq.2 : ℝ) ≤ x}).ncard =
      ∑ k ∈ Icc 1 (realPrimeCounting (x / 2)),
        realPrimeCounting (x / Nat.nth Nat.Prime (k - 1)) := by
  have hdiv2 : realPrimeCounting (x / 2) = Nat.primeCounting (⌊x⌋₊ / 2) := by
    simpa using realPrimeCounting_div_natCast x 2
  rcases le_or_gt 0 x with hx | hx
  · have hset :
        {pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ (pq.1 * pq.2 : ℝ) ≤ x} =
          (primePairsLE ⌊x⌋₊ : Set (ℕ × ℕ)) := by
      ext ⟨p, q⟩
      simp only [Set.mem_ofPred_eq, mem_coe, mem_primePairsLE, ← Nat.cast_mul,
        Nat.le_floor_iff hx]
    rw [hset, Set.ncard_coe_finset, card_primePairsLE_eq_sum_Icc, hdiv2]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [realPrimeCounting_div_natCast]
  · have hset : {pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ (pq.1 * pq.2 : ℝ) ≤ x} = ∅ := by
      ext ⟨p, q⟩
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, _, hmul⟩
      have hnn : (0 : ℝ) ≤ p * q := mul_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg q)
      linarith
    have hdiv : x / 2 < 2 := by linarith
    rw [hset, Set.ncard_empty, realPrimeCounting_eq_zero_of_lt_two hdiv,
      Icc_eq_empty (by decide), sum_empty]

/-- The number of primes `p` satisfying `(p : ℝ) ^ 2 ≤ x` equals
`realPrimeCounting (Real.sqrt x)`. -/
theorem real_ncard_prime_sq_le (x : ℝ) :
    ({p : ℕ | p.Prime ∧ (p : ℝ) ^ 2 ≤ x}).ncard = realPrimeCounting (Real.sqrt x) := by
  rcases le_or_gt 0 x with hx | hx
  · have hset :
        {p : ℕ | p.Prime ∧ (p : ℝ) ^ 2 ≤ x} =
          {p : ℕ | p.Prime ∧ (p : ℝ) ≤ Real.sqrt x} := by
      ext p
      simp only [Set.mem_ofPred_eq]
      refine and_congr_right fun _ ↦ ?_
      exact (Real.le_sqrt (Nat.cast_nonneg p) hx).symm
    rw [hset, realPrimeCounting_eq_ncard]
  · have hset : {p : ℕ | p.Prime ∧ (p : ℝ) ^ 2 ≤ x} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hsq⟩
      linarith [sq_nonneg (p : ℝ)]
    rw [hset, Set.ncard_empty, Real.sqrt_eq_zero_of_nonpos hx.le,
      realPrimeCounting_eq_zero_of_lt_two (by norm_num)]

/-- Real-cutoff additive semiprime counting formula (`ℕ`-valued). -/
theorem realSemiprimeCounting_eq_add_div_two (x : ℝ) :
    realSemiprimeCounting x =
      ((∑ k ∈ Icc 1 (realPrimeCounting (x / 2)),
          realPrimeCounting (x / Nat.nth Nat.Prime (k - 1))) +
        realPrimeCounting (Real.sqrt x)) / 2 := by
  have hdiv2 : realPrimeCounting (x / 2) = Nat.primeCounting (⌊x⌋₊ / 2) := by
    simpa using realPrimeCounting_div_natCast x 2
  rw [realSemiprimeCounting_def, hdiv2, realPrimeCounting_sqrt,
    semiprimeCounting_eq_add_div_two]
  congr 2
  refine sum_congr rfl fun k _ ↦ ?_
  rw [realPrimeCounting_div_natCast]

/-- Real-cutoff additive semiprime counting formula (`ℝ`-valued). -/
theorem realSemiprimeCounting_cast_eq_add_div_two (x : ℝ) :
    (realSemiprimeCounting x : ℝ) =
      ((∑ k ∈ Icc 1 (realPrimeCounting (x / 2)),
          (realPrimeCounting (x / Nat.nth Nat.Prime (k - 1)) : ℝ)) +
        realPrimeCounting (Real.sqrt x)) / 2 := by
  have hdiv2 : realPrimeCounting (x / 2) = Nat.primeCounting (⌊x⌋₊ / 2) := by
    simpa using realPrimeCounting_div_natCast x 2
  have h2 :
      2 * realSemiprimeCounting x =
        (∑ k ∈ Icc 1 (realPrimeCounting (x / 2)),
          realPrimeCounting (x / Nat.nth Nat.Prime (k - 1))) +
          realPrimeCounting (Real.sqrt x) := by
    rw [realSemiprimeCounting_def, hdiv2, realPrimeCounting_sqrt,
      two_mul_semiprimeCounting_eq_sum_Icc]
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    rw [realPrimeCounting_div_natCast]
  have h2r :
      (2 : ℝ) * (realSemiprimeCounting x : ℝ) =
        (∑ k ∈ Icc 1 (realPrimeCounting (x / 2)),
          (realPrimeCounting (x / Nat.nth Nat.Prime (k - 1)) : ℝ)) +
          (realPrimeCounting (Real.sqrt x) : ℝ) := by
    exact_mod_cast h2
  linarith

/-- Explicit prime-counting values at `12.5`, `25 / 3`, `5`, `25 / 7`, and `25 / 11`. -/
theorem real_example1_values_25 :
    realPrimeCounting 12.5 = 5 ∧ realPrimeCounting ((25 : ℝ) / 3) = 4 ∧
      realPrimeCounting 5 = 3 ∧ realPrimeCounting ((25 : ℝ) / 7) = 2 ∧
      realPrimeCounting ((25 : ℝ) / 11) = 1 := by
  have h12 : realPrimeCounting 12.5 = Nat.primeCounting (25 / 2) := by
    have heq : (12.5 : ℝ) = (25 : ℝ) / 2 := by norm_num
    rw [heq]
    exact realPrimeCounting_nat_div 25 2
  have h3 : realPrimeCounting ((25 : ℝ) / 3) = Nat.primeCounting (25 / 3) :=
    realPrimeCounting_nat_div 25 3
  have h5 : realPrimeCounting 5 = Nat.primeCounting 5 := realPrimeCounting_natCast 5
  have h7 : realPrimeCounting ((25 : ℝ) / 7) = Nat.primeCounting (25 / 7) :=
    realPrimeCounting_nat_div 25 7
  have h11 : realPrimeCounting ((25 : ℝ) / 11) = Nat.primeCounting (25 / 11) :=
    realPrimeCounting_nat_div 25 11
  rw [h12, h3, h5, h7, h11]
  simp only [← Nat.primesLE_card_eq_primeCounting]
  decide

/-- Literal decimal prime-counting cutoffs `12.5`, `8.33`, `5`, `3.57`, and `2.27` from
Example 1. -/
theorem real_example1_decimal_values_25 :
    realPrimeCounting 12.5 = 5 ∧ realPrimeCounting 8.33 = 4 ∧ realPrimeCounting 5 = 3 ∧
      realPrimeCounting 3.57 = 2 ∧ realPrimeCounting 2.27 = 1 := by
  have hf12 : ⌊(12.5 : ℝ)⌋₊ = 12 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hf8 : ⌊(8.33 : ℝ)⌋₊ = 8 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hf5 : ⌊(5 : ℝ)⌋₊ = 5 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hf3 : ⌊(3.57 : ℝ)⌋₊ = 3 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hf2 : ⌊(2.27 : ℝ)⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  rw [realPrimeCounting_def, realPrimeCounting_def, realPrimeCounting_def,
    realPrimeCounting_def, realPrimeCounting_def, hf12, hf8, hf5, hf3, hf2]
  simp only [← Nat.primesLE_card_eq_primeCounting]
  decide

end RealCutoffs

end Papers.arxiv_2210_08614
