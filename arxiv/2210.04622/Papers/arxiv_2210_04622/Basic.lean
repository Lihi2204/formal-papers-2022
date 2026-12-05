module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Raghavendra N. Bhat, "Sequences, Series and Uniform distribution of Square-Prime numbers",
arXiv:2210.04622, https://arxiv.org/abs/2210.04622. Original paper copyright (c) 2022
Raghavendra N. Bhat, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Square-Prime (SP) Numbers: Foundations, Counting Functions, and SP Twins

This module defines Square-Prime (SP) numbers—positive integers of the form $p \cdot a^2$ with
$p$ prime and $a > 1$—together with their finite sets, counting functions (`spCountLT`,
`spCountLE`), increasing enumeration (`spNth`), unique representation theorem, double-sum
reduction to `Nat.primeCounting`, concrete first-25 verification, and infinitude of SP twins.

## Main declarations

- `IsSquarePrime`: predicate characterizing integers $n = p a^2$ ($p$ prime, $1 < a$).
- `IsSquarePrime.eq_of_prime_mul_sq`: uniqueness of $(p, a)$ via $q$-adic valuation parity.
- `spBelowFinset`, `spLEFinset`, `spCountLT`, `spCountLE`: finite sets and counts of SP numbers
  below or at most a real cutoff.
- `spCountLE_eq_sum_primeCounting`: exact identity
  $SP_{\le}(x) = \sum_{2 \le a \le \sqrt{x/2}} \pi(\lfloor x / a^2 \rfloor)$.
- `spNth`, `infinite_setOf_isSquarePrime`, `spBelowFinset_eq_image_spNth`,
  `spLEFinset_eq_image_spNth`: increasing enumeration of SP numbers.
- `spLEFinset_117_eq`, `isSquarePrime_twin_27`, `infinite_setOf_isSquarePrime_twin`: first 25 SP
  numbers and infinitude of consecutive SP twin pairs $(s, s+1)$.

## Source correspondence

- `main.tex` (arXiv:2210.04622): Abstract and Section 1
  (definition of SP numbers, examples $75, 108, 45$, first 25 SP numbers up to $117$, SP twin
  $(27, 28)$ and infinitude of SP twins).

## Formalization Notes

None in this module.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2210_04622

/-! ### 1. Definition, Decidability, and Unique Representation -/

/-- A natural number `n` is a **Square-Prime (SP) number** if `n = p * a ^ 2` for some prime `p`
and integer `a > 1`. -/
def IsSquarePrime (n : ℕ) : Prop :=
  ∃ p a : ℕ, p.Prime ∧ 1 < a ∧ n = p * a ^ 2

/-- Definitional unfolding of `IsSquarePrime`. -/
theorem isSquarePrime_def (n : ℕ) :
    IsSquarePrime n ↔ ∃ p a : ℕ, p.Prime ∧ 1 < a ∧ n = p * a ^ 2 :=
  Iff.rfl

/-- Equivalent bounded-square characterization of `IsSquarePrime` used for fast decidability. -/
theorem isSquarePrime_iff_exists_mem_Icc (n : ℕ) :
    IsSquarePrime n ↔
      ∃ a ∈ Finset.Icc 2 (n / 4), a ^ 2 ∣ n ∧ (n / a ^ 2).Prime := by
  constructor
  · rintro ⟨p, a, hp, ha, rfl⟩
    have hp2 : 2 ≤ p := hp.two_le
    have h4a : 4 * a ≤ p * a ^ 2 := by nlinarith
    have ha_div : a ≤ (p * a ^ 2) / 4 := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    refine ⟨a, Finset.mem_Icc.mpr ⟨ha, ha_div⟩, dvd_mul_left _ _, ?_⟩
    have ha0 : 0 < a ^ 2 := by positivity
    simpa [Nat.mul_div_cancel _ ha0] using hp
  · rintro ⟨a, ha, hdvd, hp⟩
    rw [Finset.mem_Icc] at ha
    exact ⟨n / a ^ 2, a, hp, ha.1, (Nat.div_mul_cancel hdvd).symm⟩

/-- Decidability of `IsSquarePrime` via bounded square-divisor search over `[2, n / 4]`. -/
instance instDecidablePredIsSquarePrime : DecidablePred IsSquarePrime := fun n ↦
  decidable_of_iff
    (∃ a ∈ Finset.Icc 2 (n / 4), a ^ 2 ∣ n ∧ (n / a ^ 2).Prime)
    (isSquarePrime_iff_exists_mem_Icc n).symm

/-- Every SP number is at least `8 = 2 * 2^2`. -/
theorem IsSquarePrime.eight_le {n : ℕ} (hn : IsSquarePrime n) : 8 ≤ n := by
  rcases hn with ⟨p, a, hp, ha, rfl⟩
  have hp2 : 2 ≤ p := hp.two_le
  have ha2 : 2 ≤ a := ha
  nlinarith

/-- Every SP number is strictly positive. -/
theorem IsSquarePrime.pos {n : ℕ} (hn : IsSquarePrime n) : 0 < n :=
  lt_of_lt_of_le (by omega) hn.eight_le

/-- Every SP number is nonzero. -/
theorem IsSquarePrime.ne_zero {n : ℕ} (hn : IsSquarePrime n) : n ≠ 0 :=
  hn.pos.ne'

/-- No SP number is prime, since `a ^ 2 ≥ 4` gives a nontrivial factorization. -/
theorem IsSquarePrime.not_prime {n : ℕ} (hn : IsSquarePrime n) : ¬ n.Prime := by
  rcases hn with ⟨p, a, hp, ha, rfl⟩
  intro hpr
  rcases hpr.eq_one_or_self_of_dvd p (dvd_mul_right p (a ^ 2)) with h1 | hself
  · exact hp.ne_one h1
  · have ha4 : 4 ≤ a ^ 2 := by nlinarith
    have hp0 : 0 < p := hp.pos
    nlinarith

@[simp]
theorem not_isSquarePrime_zero : ¬ IsSquarePrime 0 := fun h ↦ h.ne_zero rfl

@[simp]
theorem not_isSquarePrime_one : ¬ IsSquarePrime 1 := fun h ↦ by
  have := h.eight_le
  omega

/-- Constructive introduction of an SP number `p * a ^ 2` from `p.Prime` and `1 < a`. -/
theorem prime_mul_sq_isSquarePrime {p a : ℕ} (hp : p.Prime) (ha : 1 < a) :
    IsSquarePrime (p * a ^ 2) :=
  ⟨p, a, hp, ha, rfl⟩

/-- `4 * p` is an SP number for every prime `p`. -/
theorem four_mul_prime_isSquarePrime {p : ℕ} (hp : p.Prime) : IsSquarePrime (4 * p) :=
  ⟨p, 2, hp, by decide, by ring⟩

/-- **Unique SP representation**: if `p₁ * a₁ ^ 2 = p₂ * a₂ ^ 2` with `p₁, p₂` prime and
`0 < a₁, a₂`, then `p₁ = p₂` and `a₁ = a₂`. Proof via parity of the `q`-adic valuation. -/
theorem IsSquarePrime.eq_of_prime_mul_sq {p₁ a₁ p₂ a₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (heq : p₁ * a₁ ^ 2 = p₂ * a₂ ^ 2) :
    p₁ = p₂ ∧ a₁ = a₂ := by
  have hfac := congrArg (fun m ↦ m.factorization p₁) heq
  have ha₁_sq : a₁ ^ 2 ≠ 0 := pow_ne_zero 2 ha₁.ne'
  have ha₂_sq : a₂ ^ 2 ≠ 0 := pow_ne_zero 2 ha₂.ne'
  rw [Nat.factorization_mul hp₁.ne_zero ha₁_sq, Nat.factorization_mul hp₂.ne_zero ha₂_sq,
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
    Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
    hp₁.factorization_self] at hfac
  have hp_eq : p₁ = p₂ := by
    by_contra hne
    have hndvd : ¬ p₁ ∣ p₂ := fun hdvd ↦ hne ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp hdvd)
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd] at hfac
    omega
  subst hp_eq
  refine ⟨rfl, ?_⟩
  have hsq : a₁ ^ 2 = a₂ ^ 2 := mul_left_cancel₀ hp₁.ne_zero heq
  nlinarith

/-! ### 2. Concrete Examples and First 25 SP Numbers -/

/-- `8 = 2 * 2^2` is the smallest Square-Prime number. -/
theorem isSquarePrime_8 : IsSquarePrime 8 := ⟨2, 2, Nat.prime_two, by decide, by norm_num⟩

/-- `45 = 5 * 3^2` is a Square-Prime number. -/
theorem isSquarePrime_45 : IsSquarePrime 45 := ⟨5, 3, by decide, by decide, by norm_num⟩

/-- `75 = 3 * 5^2` is a Square-Prime number. -/
theorem isSquarePrime_75 : IsSquarePrime 75 := ⟨3, 5, by decide, by decide, by norm_num⟩

/-- `108 = 3 * 6^2` is a Square-Prime number. -/
theorem isSquarePrime_108 : IsSquarePrime 108 := ⟨3, 6, by decide, by decide, by norm_num⟩

/-! ### 3. SP Finite Sets, Counting Functions, and Double-Sum Identity -/

/-- The finite set of SP numbers strictly less than `n : ℕ`. -/
def spBelowFinset (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter IsSquarePrime

/-- The finite set of SP numbers at most `n : ℕ`. -/
def spLEFinset (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter IsSquarePrime

lemma spBelowFinset_def (n : ℕ) :
    spBelowFinset n = (Finset.range n).filter IsSquarePrime :=
  rfl

lemma spLEFinset_def (n : ℕ) :
    spLEFinset n = (Finset.Icc 1 n).filter IsSquarePrime :=
  rfl

@[simp, grind =]
theorem mem_spBelowFinset {n m : ℕ} :
    m ∈ spBelowFinset n ↔ m < n ∧ IsSquarePrime m := by
  simp [spBelowFinset]

@[simp, grind =]
theorem mem_spLEFinset {n m : ℕ} :
    m ∈ spLEFinset n ↔ m ≤ n ∧ IsSquarePrime m := by
  simp only [spLEFinset, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨_, h2⟩, hsp⟩ ↦ ⟨h2, hsp⟩, fun ⟨h2, hsp⟩ ↦ ⟨⟨hsp.pos, h2⟩, hsp⟩⟩

@[simp]
theorem spBelowFinset_zero : spBelowFinset 0 = ∅ := by simp [spBelowFinset]

@[simp]
theorem spLEFinset_zero : spLEFinset 0 = ∅ := by simp [spLEFinset]

theorem spBelowFinset_mono : Monotone spBelowFinset := fun _ _ hmn ↦
  Finset.filter_subset_filter _ (Finset.range_mono hmn)

theorem spLEFinset_mono : Monotone spLEFinset := fun _ _ hmn ↦
  Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hmn)

theorem spLEFinset_eq_spBelowFinset_succ (n : ℕ) :
    spLEFinset n = spBelowFinset (n + 1) := by
  ext m
  simp

/-- Explicit enumeration of the first 25 SP numbers (all SP numbers at most `117`). -/
theorem spLEFinset_117_eq :
    spLEFinset 117 = {8, 12, 18, 20, 27, 28, 32, 44, 45, 48, 50, 52, 63, 68, 72, 75, 76, 80,
      92, 98, 99, 108, 112, 116, 117} := by
  decide

/-- There are exactly 25 SP numbers at most `117`. -/
theorem card_spLEFinset_117 : (spLEFinset 117).card = 25 := by
  decide

/-- The count $SP(x) = \#\{m \in \mathbb{N} : m < x,\ m \text{ SP}\}$ of SP numbers strictly
below a real threshold `x`. -/
noncomputable def spCountLT (x : ℝ) : ℕ :=
  (spBelowFinset ⌈x⌉₊).card

/-- The inclusive count $SP_{\le}(x) = \#\{m \in \mathbb{N} : m \le x,\ m \text{ SP}\}$ of SP
numbers at most a real threshold `x`. -/
noncomputable def spCountLE (x : ℝ) : ℕ :=
  (spLEFinset ⌊x⌋₊).card

lemma spCountLT_def (x : ℝ) : spCountLT x = (spBelowFinset ⌈x⌉₊).card := rfl

lemma spCountLE_def (x : ℝ) : spCountLE x = (spLEFinset ⌊x⌋₊).card := rfl

@[simp]
theorem spCountLT_natCast (n : ℕ) : spCountLT (n : ℝ) = (spBelowFinset n).card := by
  simp [spCountLT]

@[simp]
theorem spCountLE_natCast (n : ℕ) : spCountLE (n : ℝ) = (spLEFinset n).card := by
  simp [spCountLE]

theorem spCountLT_eq_zero_of_le_eight {x : ℝ} (hx : x ≤ 8) : spCountLT x = 0 := by
  rw [spCountLT_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro m hm
  rw [mem_spBelowFinset] at hm
  have hm8 : (8 : ℝ) ≤ m := by exact_mod_cast hm.2.eight_le
  have hmx : (m : ℝ) < x := Nat.lt_ceil.mp hm.1
  linarith

theorem spCountLE_eq_zero_of_lt_eight {x : ℝ} (hx : x < 8) : spCountLE x = 0 := by
  rw [spCountLE_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro m hm
  rw [mem_spLEFinset] at hm
  have hm8 : 8 ≤ m := hm.2.eight_le
  rcases le_or_gt 0 x with hx0 | hx0
  · have hmx : (m : ℝ) ≤ x := (Nat.le_floor_iff hx0).mp hm.1
    have : (8 : ℝ) ≤ m := by exact_mod_cast hm8
    linarith
  · rw [Nat.floor_of_nonpos hx0.le] at hm
    omega

theorem spCountLT_mono : Monotone spCountLT := fun _ _ hxy ↦
  Finset.card_le_card (spBelowFinset_mono (Nat.ceil_mono hxy))

theorem spCountLE_mono : Monotone spCountLE := fun _ _ hxy ↦
  Finset.card_le_card (spLEFinset_mono (Nat.floor_mono hxy))

/-- For every real `x`, `spCountLT x ≤ spCountLE x`. -/
theorem spCountLT_le_spCountLE (x : ℝ) : spCountLT x ≤ spCountLE x := by
  rw [spCountLT_def, spCountLE_def]
  refine Finset.card_le_card fun m hm ↦ ?_
  rw [mem_spBelowFinset] at hm
  rw [mem_spLEFinset]
  refine ⟨?_, hm.2⟩
  have hmx : (m : ℝ) < x := Nat.lt_ceil.mp hm.1
  exact Nat.le_floor hmx.le

/-- For every real `x`, `spCountLE x ≤ spCountLT x + 1`. -/
theorem spCountLE_le_spCountLT_add_one (x : ℝ) : spCountLE x ≤ spCountLT x + 1 := by
  rcases lt_or_ge x 0 with hx0 | hx0
  · rw [spCountLE_eq_zero_of_lt_eight (by linarith)]
    omega
  · rw [spCountLE_def, spCountLT_def]
    have hsub : spLEFinset ⌊x⌋₊ ⊆ insert ⌊x⌋₊ (spBelowFinset ⌈x⌉₊) := by
      intro m hm
      rw [mem_spLEFinset] at hm
      rw [Finset.mem_insert, mem_spBelowFinset]
      rcases eq_or_lt_of_le hm.1 with rfl | hlt
      · exact Or.inl rfl
      · refine Or.inr ⟨Nat.lt_ceil.mpr ?_, hm.2⟩
        have h1 : (m : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast hlt
        exact lt_of_lt_of_le h1 (Nat.floor_le hx0)
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- Exact double-sum formula for `spLEFinset n`:
`spLEFinset n` is the disjoint union over `2 ≤ a ≤ Nat.sqrt (n / 2)` of
`{p * a ^ 2 | p ≤ n / a ^ 2}`. -/
theorem spLEFinset_eq_biUnion (n : ℕ) :
    spLEFinset n =
      (Finset.Icc 2 (Nat.sqrt (n / 2))).biUnion fun a ↦
        (Nat.primesLE (n / a ^ 2)).image (fun p ↦ p * a ^ 2) := by
  ext m
  simp only [mem_spLEFinset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
    Nat.mem_primesLE]
  constructor
  · rintro ⟨hmn, p, a, hp, ha, rfl⟩
    have hp2 : 2 ≤ p := hp.two_le
    have ha_sq : a ^ 2 ≤ n / 2 := by
      rw [Nat.le_div_iff_mul_le two_pos]
      nlinarith
    have ha_sqrt : a ≤ Nat.sqrt (n / 2) := Nat.le_sqrt.mpr (by simpa [sq] using ha_sq)
    have hp_div : p ≤ n / a ^ 2 := (Nat.le_div_iff_mul_le (by positivity)).mpr hmn
    exact ⟨a, ⟨ha, ha_sqrt⟩, p, ⟨hp_div, hp⟩, rfl⟩
  · rintro ⟨a, ⟨ha2, _⟩, p, ⟨hp_div, hp⟩, rfl⟩
    refine ⟨?_, p, a, hp, ha2, rfl⟩
    exact (Nat.le_div_iff_mul_le (by positivity)).mp hp_div

/-- Exact double-sum formula for the cardinality of `spLEFinset n`:
`(spLEFinset n).card = ∑ a ∈ Icc 2 (Nat.sqrt (n / 2)), π(n / a ^ 2)`. -/
theorem card_spLEFinset_eq_sum_primeCounting (n : ℕ) :
    (spLEFinset n).card =
      ∑ a ∈ Finset.Icc 2 (Nat.sqrt (n / 2)), Nat.primeCounting (n / a ^ 2) := by
  rw [spLEFinset_eq_biUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha_pos : 0 < a := by rw [Finset.mem_Icc] at ha; omega
    rw [Finset.card_image_of_injective _ (mul_left_injective₀ (pow_ne_zero 2 ha_pos.ne')),
      Nat.primesLE_card_eq_primeCounting]
  · intro a₁ ha₁ a₂ ha₂ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    rw [Finset.mem_image] at hm₁ hm₂
    rcases hm₁ with ⟨p₁, hp₁, rfl⟩
    rcases hm₂ with ⟨p₂, hp₂, heq⟩
    rw [Nat.mem_primesLE] at hp₁ hp₂
    rw [Finset.mem_coe, Finset.mem_Icc] at ha₁ ha₂
    have huniq := IsSquarePrime.eq_of_prime_mul_sq hp₂.2 hp₁.2 (by omega) (by omega) heq
    exact hne huniq.2.symm

/-- Exact real-cutoff double-sum formula for `spCountLE x`:
`(spCountLE x : ℝ) = ∑ a ∈ Icc 2 ⌊√(x / 2)⌋₊, (π(⌊x / a ^ 2⌋₊) : ℝ)`. -/
theorem spCountLE_eq_sum_primeCounting (x : ℝ) :
    (spCountLE x : ℝ) =
      ∑ a ∈ Finset.Icc 2 ⌊Real.sqrt (x / 2)⌋₊,
        (Nat.primeCounting ⌊x / (a : ℝ) ^ 2⌋₊ : ℝ) := by
  rcases lt_or_ge x 0 with hx0 | hx0
  · have hfl : ⌊x⌋₊ = 0 := Nat.floor_of_nonpos hx0.le
    have hsq : Real.sqrt (x / 2) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
    simp [spCountLE_def, hfl, hsq]
  · rw [spCountLE_def, card_spLEFinset_eq_sum_primeCounting]
    have hsqrt_eq : Nat.sqrt (⌊x⌋₊ / 2) = ⌊Real.sqrt (x / 2)⌋₊ := by
      have hdiv : ⌊x⌋₊ / 2 = ⌊x / 2⌋₊ := by
        simpa using (Nat.floor_div_natCast x 2).symm
      rw [hdiv]
      refine Nat.eq_iff_le_and_ge.mpr ⟨?_, ?_⟩
      · rw [Nat.le_floor_iff (Real.sqrt_nonneg _), Real.le_sqrt (by positivity) (by positivity)]
        have h1 : ((Nat.sqrt ⌊x / 2⌋₊ : ℕ) : ℝ) ^ 2 ≤ (⌊x / 2⌋₊ : ℝ) := by
          exact_mod_cast Nat.sqrt_le' ⌊x / 2⌋₊
        exact h1.trans (Nat.floor_le (by positivity))
      · rw [Nat.le_sqrt]
        have h1 : (⌊Real.sqrt (x / 2)⌋₊ : ℝ) ≤ Real.sqrt (x / 2) :=
          Nat.floor_le (Real.sqrt_nonneg _)
        have h2 : (⌊Real.sqrt (x / 2)⌋₊ : ℝ) ^ 2 ≤ x / 2 := by
          calc (⌊Real.sqrt (x / 2)⌋₊ : ℝ) ^ 2
              ≤ (Real.sqrt (x / 2)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
            _ = x / 2 := Real.sq_sqrt (by linarith)
        have h3 : ⌊Real.sqrt (x / 2)⌋₊ * ⌊Real.sqrt (x / 2)⌋₊ ≤ ⌊x / 2⌋₊ :=
          Nat.le_floor (by simpa [sq] using h2)
        exact h3
    rw [hsqrt_eq, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hdiv : ⌊x⌋₊ / a ^ 2 = ⌊x / (a : ℝ) ^ 2⌋₊ := by
      have h := Nat.floor_div_natCast x (a ^ 2)
      push_cast at h
      exact h.symm
    rw [hdiv]

/-! ### 4. Infinitude and Increasing Enumeration of SP Numbers -/

/-- There are infinitely many SP numbers (since `4 * p` is SP for every prime `p`). -/
theorem infinite_setOf_isSquarePrime : {n : ℕ | IsSquarePrime n}.Infinite := by
  refine (Nat.infinite_setOfPred_prime.image (f := fun p ↦ 4 * p) ?_).mono ?_
  · intro p _ q _ h
    exact mul_left_cancel₀ (by decide) h
  · rintro _ ⟨p, hp, rfl⟩
    exact four_mul_prime_isSquarePrime hp

/-- The 0-indexed increasing enumeration `spNth i` of SP numbers (`spNth 0 = 8`). -/
noncomputable def spNth (i : ℕ) : ℕ :=
  Nat.nth IsSquarePrime i

lemma spNth_def (i : ℕ) : spNth i = Nat.nth IsSquarePrime i := rfl

theorem spNth_strictMono : StrictMono spNth :=
  Nat.nth_strictMono infinite_setOf_isSquarePrime

theorem spNth_injective : Function.Injective spNth :=
  spNth_strictMono.injective

theorem isSquarePrime_spNth (i : ℕ) : IsSquarePrime (spNth i) :=
  Nat.nth_mem_of_infinite infinite_setOf_isSquarePrime i

theorem spNth_pos (i : ℕ) : 0 < spNth i :=
  (isSquarePrime_spNth i).pos

theorem count_isSquarePrime_spNth (i : ℕ) : Nat.count IsSquarePrime (spNth i) = i :=
  Nat.count_nth_of_infinite infinite_setOf_isSquarePrime i

theorem spNth_count_of_isSquarePrime {n : ℕ} (hn : IsSquarePrime n) :
    spNth (Nat.count IsSquarePrime n) = n :=
  Nat.nth_count hn

theorem spNth_zero : spNth 0 = 8 := by
  rw [spNth_def, Nat.nth_zero]
  refine le_antisymm ?_ ?_
  · exact Nat.sInf_le isSquarePrime_8
  · exact le_csInf ⟨8, isSquarePrime_8⟩ fun n hn ↦ hn.eight_le

/-- `spBelowFinset n` is the image of `Finset.range (Nat.count IsSquarePrime n)` under `spNth`. -/
theorem spBelowFinset_eq_image_spNth (n : ℕ) :
    spBelowFinset n = (Finset.range (Nat.count IsSquarePrime n)).image spNth := by
  ext m
  simp only [mem_spBelowFinset, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hmn, hm⟩
    exact ⟨Nat.count IsSquarePrime m, Nat.count_strict_mono hm hmn, spNth_count_of_isSquarePrime hm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Nat.nth_lt_of_lt_count hi, isSquarePrime_spNth i⟩

/-- `(spBelowFinset n).card = Nat.count IsSquarePrime n`. -/
theorem card_spBelowFinset_eq_count (n : ℕ) :
    (spBelowFinset n).card = Nat.count IsSquarePrime n := by
  rw [spBelowFinset_eq_image_spNth, Finset.card_image_of_injective _ spNth_injective,
    Finset.card_range]

/-- `spLEFinset n` is the image of `Finset.range (spLEFinset n).card` under `spNth`. -/
theorem spLEFinset_eq_image_spNth (n : ℕ) :
    spLEFinset n = (Finset.range (spLEFinset n).card).image spNth := by
  rw [spLEFinset_eq_spBelowFinset_succ, card_spBelowFinset_eq_count,
    spBelowFinset_eq_image_spNth]

/-- `spCountLT x` equals `Nat.count IsSquarePrime ⌈x⌉₊`. -/
theorem spCountLT_eq_count (x : ℝ) : spCountLT x = Nat.count IsSquarePrime ⌈x⌉₊ := by
  rw [spCountLT_def, card_spBelowFinset_eq_count]

/-! ### 5. SP Twins and Their Infinitude -/

/-- `(27, 28)` is the smallest SP twin pair (`27 = 3 * 3^2`, `28 = 7 * 2^2`). -/
theorem isSquarePrime_twin_27 : IsSquarePrime 27 ∧ IsSquarePrime 28 :=
  ⟨⟨3, 3, by decide, by decide, by norm_num⟩, ⟨7, 2, by decide, by decide, by norm_num⟩⟩

/-- Auxiliary Pell recurrence generating infinitely many pairs `(b_k, a_k)` satisfying
`3 * b_k ^ 2 - 2 * a_k ^ 2 = 1` with `9 ≤ b_k` and `11 ≤ a_k`, corresponding to powers
`(√3 + √2) ^ (2k + 3)`. -/
private def spTwinPell : ℕ → ℕ × ℕ
  | 0 => (9, 11)
  | k + 1 =>
    let (b, a) := spTwinPell k
    (5 * b + 4 * a, 6 * b + 5 * a)

private lemma spTwinPell_spec (k : ℕ) :
    let (b, a) := spTwinPell k
    9 ≤ b ∧ 11 ≤ a ∧ 3 * b ^ 2 = 2 * a ^ 2 + 1 := by
  induction k with
  | zero =>
    simp [spTwinPell]
  | succ k ih =>
    rcases ih with ⟨hb, ha, hpel⟩
    dsimp only [spTwinPell]
    refine ⟨by omega, by omega, ?_⟩
    nlinarith

private lemma spTwinPell_snd_strictMono : StrictMono (fun k ↦ (spTwinPell k).2) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have h := spTwinPell_spec k
  dsimp only [spTwinPell]
  omega

/-- Infinitely many pairs `(s, s + 1)` of consecutive natural numbers are both SP numbers
(witnessed explicitly by the Pell family `s_k = 2 * a_k ^ 2`, `s_k + 1 = 3 * b_k ^ 2`). -/
theorem infinite_setOf_isSquarePrime_twin :
    {s : ℕ | IsSquarePrime s ∧ IsSquarePrime (s + 1)}.Infinite := by
  let f : ℕ → ℕ := fun k ↦ 2 * (spTwinPell k).2 ^ 2
  have hinj : Function.Injective f := fun i j hij ↦ by
    dsimp only [f] at hij
    have hsq : (spTwinPell i).2 ^ 2 = (spTwinPell j).2 ^ 2 := mul_left_cancel₀ two_ne_zero hij
    have heq : (spTwinPell i).2 = (spTwinPell j).2 := by nlinarith
    exact spTwinPell_snd_strictMono.injective heq
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨k, rfl⟩
  rcases spTwinPell_spec k with ⟨hb, ha, hpel⟩
  dsimp only [f]
  refine ⟨prime_mul_sq_isSquarePrime Nat.prime_two (by omega), ?_⟩
  rw [← hpel]
  exact prime_mul_sq_isSquarePrime (by decide : Nat.Prime 3) (by omega)

end Papers.arxiv_2210_04622
