module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elchin Hasanalizade, "On a conjecture of
   Deaconescu", arXiv:2206.10355, https://arxiv.org/abs/2206.10355. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.UnitShiftTotient
public import PaperLib.NumberTheory.UnitEquation.ExceptionalUnit
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Definitions and Preliminary Lemmas on Deaconescu's Conjecture

This module formalizes the foundational definitions and Section 2 preliminary results from
Elchin Hasanalizade, *On a conjecture of Deaconescu* (`arXiv:2206.10355`):

- Deaconescu's conjecture (`DeaconescuConjecture`), the family of sets
  $D_M = \{n \ge 2 : M S_2(n) = \phi(n) - 1\}$ (`DeaconescuSet`), and Deaconescu numbers
  (`IsDeaconescuNumber`), stated directly on `Nat.totient` and `Nat.unitShiftTotient`.
- The modular arithmetic characterization of exceptional units in $\mathbb{Z}/n\mathbb{Z}$ and
  Harrington--Jones's cardinality identity $|\mathbb{Z}_n^{**}| = S_2(n)$ on
  `Ring.exceptionalUnitSet (ZMod n)`.
- Parity constraints on $M$ and $S_2(n)$ for $n > 2$, the characterization $n \in D_1 \iff n$ is
  prime, and the lower bound $\phi(n) / S_2(n) > M \ge 3$ for $n > 2$ and $M > 1$.
- Concrete boundary and proof-step witnesses documented in `README.md#formalization-notes`.

## Main declarations

- `DeaconescuConjecture`: Deaconescu's conjecture that for $n \ge 2$, $S_2(n) \mid \phi(n) - 1$ if
  and only if $n$ is prime.
- `DeaconescuSet`: the set $D_M = \{n \in \mathbb{N} \mid 2 \le n \wedge M S_2(n) = \phi(n) - 1\}$.
- `IsDeaconescuNumber`: predicate characterizing composite integers $n \ge 2$ with
  $S_2(n) \mid \phi(n) - 1$.
- `mem_exceptionalUnitSet_zmod_iff`, `natCard_exceptionalUnitSet_zmod`: gcd characterization of
  $\mathbb{Z}_n^{**}$ and Harrington--Jones's identity $|\mathbb{Z}_n^{**}| = S_2(n)$.
- `odd_of_mem_deaconescuSet`, `mem_deaconescuSet_one_iff`,
  `three_le_and_lt_totient_div_unitShiftTotient`: parity of $M$, characterization of $D_1$, and
  the totient ratio inequality $\phi(n) / S_2(n) > M \ge 3$.

## Source correspondence

- `main.tex` (`arXiv:2206.10355`, Sections 1 and 2):
  - Section 1, `\label{Eq1}`: `DeaconescuConjecture`, `DeaconescuSet`, `IsDeaconescuNumber`,
    `deaconescuConjecture_iff_forall_deaconescuSet`,
    `isDeaconescuNumber_iff_exists_mem_deaconescuSet`.
  - Section 2, Definition 1 & Harrington--Jones identity: `mem_exceptionalUnitSet_zmod_iff`,
    `natCard_exceptionalUnitSet_zmod`, `unitShiftTotient_eq_mul_prod_real`.
  - Section 2, parity remark, Lemma 2.1, and `\label{Eq2}`: `odd_of_mem_deaconescuSet`,
    `mem_deaconescuSet_one_iff`, `exists_three_le_mem_deaconescuSet_of_isDeaconescuNumber`,
    `three_le_and_lt_totient_div_unitShiftTotient`.
-/

public section

namespace Papers.arxiv_2206_10355

/-! ### 1. Deaconescu's Conjecture, $D_M$, and Deaconescu Numbers -/

/-- Deaconescu's conjecture (2000): for every integer $n \ge 2$, Schemmel's totient $S_2(n)$
divides $\phi(n) - 1$ if and only if $n$ is prime. -/
def DeaconescuConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → (n.unitShiftTotient ∣ n.totient - 1 ↔ n.Prime)

/-- Definitional unfolding of `DeaconescuConjecture`. -/
theorem deaconescuConjecture_def :
    DeaconescuConjecture ↔ ∀ n : ℕ, 2 ≤ n → (n.unitShiftTotient ∣ n.totient - 1 ↔ n.Prime) :=
  Iff.rfl

/-- Simplification characterization of `DeaconescuConjecture`. -/
@[simp, grind =]
theorem deaconescuConjecture_iff :
    DeaconescuConjecture ↔ ∀ n : ℕ, 2 ≤ n → (n.unitShiftTotient ∣ n.totient - 1 ↔ n.Prime) :=
  Iff.rfl

/-- The set $D_M = \{n \ge 2 : M S_2(n) = \phi(n) - 1\}$ of integers $n \ge 2$ satisfying
equation `(1.1)` for a multiplier $M \in \mathbb{N}$. -/
def DeaconescuSet (M : ℕ) : Set ℕ :=
  {n : ℕ | 2 ≤ n ∧ M * n.unitShiftTotient = n.totient - 1}

/-- Set-builder definition of `DeaconescuSet`. -/
theorem deaconescuSet_def (M : ℕ) :
    DeaconescuSet M = {n : ℕ | 2 ≤ n ∧ M * n.unitShiftTotient = n.totient - 1} := by
  rfl

/-- Membership characterization for `DeaconescuSet M`. -/
@[simp, grind =]
theorem mem_deaconescuSet {M n : ℕ} :
    n ∈ DeaconescuSet M ↔ 2 ≤ n ∧ M * n.unitShiftTotient = n.totient - 1 :=
  Iff.rfl

/-- A composite integer $n \ge 2$ is a *Deaconescu number* (or has the *Deaconescu property*) if
$S_2(n) \mid \phi(n) - 1$. -/
def IsDeaconescuNumber (n : ℕ) : Prop :=
  2 ≤ n ∧ ¬ n.Prime ∧ n.unitShiftTotient ∣ n.totient - 1

/-- Definitional characterization of `IsDeaconescuNumber`. -/
theorem isDeaconescuNumber_def (n : ℕ) :
    IsDeaconescuNumber n ↔ 2 ≤ n ∧ ¬ n.Prime ∧ n.unitShiftTotient ∣ n.totient - 1 :=
  Iff.rfl

/-- Simplification characterization of `IsDeaconescuNumber`. -/
@[simp, grind =]
theorem isDeaconescuNumber_iff {n : ℕ} :
    IsDeaconescuNumber n ↔ 2 ≤ n ∧ ¬ n.Prime ∧ n.unitShiftTotient ∣ n.totient - 1 :=
  Iff.rfl

/-- Deaconescu's conjecture is equivalent to the statement that for every $M \ge 1$, every element
of $D_M$ is prime. -/
theorem deaconescuConjecture_iff_forall_deaconescuSet :
    DeaconescuConjecture ↔ ∀ M : ℕ, 1 ≤ M → ∀ n ∈ DeaconescuSet M, n.Prime := by
  constructor
  · intro hconj M _ n hmem
    rw [mem_deaconescuSet] at hmem
    refine (hconj n hmem.1).mp ?_
    exact ⟨M, by rw [mul_comm]; exact hmem.2.symm⟩
  · intro hall n hn2
    refine ⟨fun hdvd ↦ ?_, fun hp ↦ ?_⟩
    · rcases hdvd with ⟨M, hM_eq⟩
      rcases eq_or_ne M 0 with rfl | hM0
      · simp only [mul_zero] at hM_eq
        have htot_le : n.totient ≤ 1 := Nat.sub_eq_zero_iff_le.mp hM_eq
        have hn_eq2 : n = 2 := by
          by_contra hne2
          have hn2' : 2 < n := lt_of_le_of_ne hn2 (Ne.symm hne2)
          obtain ⟨k, hk⟩ := even_iff_two_dvd.mp (Nat.totient_even hn2')
          have hpos := Nat.totient_pos.mpr (by omega : 0 < n)
          omega
        subst hn_eq2
        exact Nat.prime_two
      · refine hall M (Nat.pos_of_ne_zero hM0) n ?_
        rw [mem_deaconescuSet]
        exact ⟨hn2, by rw [mul_comm]; exact hM_eq.symm⟩
    · refine ⟨1, ?_⟩
      rw [mul_one, Nat.unitShiftTotient_prime hp, Nat.totient_prime hp]
      omega

/-- A natural number $n$ is a Deaconescu number if and only if $n$ is not prime and belongs to
$D_M$ for some $M \ge 1$. -/
theorem isDeaconescuNumber_iff_exists_mem_deaconescuSet {n : ℕ} :
    IsDeaconescuNumber n ↔ ¬ n.Prime ∧ ∃ M : ℕ, 1 ≤ M ∧ n ∈ DeaconescuSet M := by
  constructor
  · rintro ⟨hn2, hnp, k, hk⟩
    refine ⟨hnp, ?_⟩
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [mul_zero] at hk
      have htot_le : n.totient ≤ 1 := Nat.sub_eq_zero_iff_le.mp hk
      have hn_eq2 : n = 2 := by
        by_contra hne2
        have hn2' : 2 < n := lt_of_le_of_ne hn2 (Ne.symm hne2)
        obtain ⟨m, hm⟩ := even_iff_two_dvd.mp (Nat.totient_even hn2')
        have hpos := Nat.totient_pos.mpr (by omega : 0 < n)
        omega
      exact False.elim (hnp (hn_eq2 ▸ Nat.prime_two))
    · refine ⟨k, Nat.pos_of_ne_zero hk0, hn2, ?_⟩
      rw [mul_comm]
      exact hk.symm
  · rintro ⟨hnp, M, _, hn2, hMeq⟩
    exact ⟨hn2, hnp, M, by rw [mul_comm]; exact hMeq.symm⟩

/-! ### 2. Exceptional Units in $\mathbb{Z}/n\mathbb{Z}$ and Harrington--Jones's Identity -/

/-- For $n > 0$, a residue class $a \in \mathbb{Z}/n\mathbb{Z}$ is an exceptional unit
(`a ∈ Ring.exceptionalUnitSet (ZMod n)`) if and only if $\gcd(a.\mathrm{val}, n) = 1$ and
$\gcd((a - 1).\mathrm{val}, n) = 1$. -/
theorem mem_exceptionalUnitSet_zmod_iff {n : ℕ} [NeZero n] {a : ZMod n} :
    a ∈ Ring.exceptionalUnitSet (ZMod n) ↔
      Nat.gcd a.val n = 1 ∧ Nat.gcd (a - 1).val n = 1 := by
  rw [Ring.mem_exceptionalUnitSet, Ring.isExceptionalUnit_iff]
  have h1 : IsUnit a ↔ Nat.gcd a.val n = 1 := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_iff_gcd_eq_one]
  have h2 : IsUnit (1 - a) ↔ Nat.gcd (a - 1).val n = 1 := by
    have hneg : IsUnit (1 - a) ↔ IsUnit (a - 1) := by
      have : 1 - a = -(a - 1) := by ring
      rw [this, IsUnit.neg_iff]
    rw [hneg]
    conv_lhs => rw [← ZMod.natCast_zmod_val (a - 1)]
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_iff_gcd_eq_one]
  exact and_congr h1 h2

/-- Harrington--Jones's cardinality identity: for every $n \in \mathbb{N}$, the number of
exceptional units in $\mathbb{Z}/n\mathbb{Z}$ equals Schemmel's totient $S_2(n)$. -/
theorem natCard_exceptionalUnitSet_zmod (n : ℕ) :
    Nat.card (Ring.exceptionalUnitSet (ZMod n)) = n.unitShiftTotient := by
  rw [Nat.unitShiftTotient_def]
  refine Nat.card_congr
    { toFun := fun ⟨a, ha⟩ ↦
        ⟨ha.isUnit.unit, by
          have h1 : 1 - a = -((ha.isUnit.unit : ZMod n) - 1) := by
            rw [IsUnit.unit_spec]
            ring
          have h2 := ha.isUnit_one_sub
          rw [h1, IsUnit.neg_iff] at h2
          exact h2⟩
      invFun := fun ⟨u, hu⟩ ↦
        ⟨(u : ZMod n), u.isUnit, by
          have h1 : 1 - (u : ZMod n) = -((u : ZMod n) - 1) := by ring
          rw [h1, IsUnit.neg_iff]
          exact hu⟩
      left_inv := fun ⟨a, ha⟩ ↦ by
        ext1
        exact ha.isUnit.unit_spec
      right_inv := fun ⟨u, _⟩ ↦ Subtype.ext (Units.ext (IsUnit.unit_spec u.isUnit)) }

/-- Euler product formula for Schemmel's totient over $\mathbb{R}$:
$(S_2(n) : \mathbb{R}) = n \prod_{p \mid n} (1 - 2 / p)$. -/
theorem unitShiftTotient_eq_mul_prod_real (n : ℕ) :
    (n.unitShiftTotient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - 2 / (p : ℝ)) :=
  Nat.cast_unitShiftTotient_eq_mul_prod n

/-! ### 3. Parity, Characterization of $D_1$, and Totient Ratio Bound -/

/-- If $n > 2$ and $n \in D_M$, then both $M$ and $S_2(n)$ are odd. -/
theorem odd_of_mem_deaconescuSet {M n : ℕ} (hn : 2 < n) (hmem : n ∈ DeaconescuSet M) :
    Odd M ∧ Odd n.unitShiftTotient := by
  obtain ⟨k, hk⟩ := even_iff_two_dvd.mp (Nat.totient_even hn)
  have hpos : 1 ≤ n.totient := Nat.totient_pos.mpr (by omega)
  have hodd_sub : Odd (n.totient - 1) := ⟨k - 1, by omega⟩
  rw [← hmem.2, Nat.odd_mul] at hodd_sub
  exact hodd_sub

/-- Lower bound comparing $\prod_{p \in s} (p - 2) + |s|$ with $\prod_{p \in s} (p - 1)$ for a
finite set $s$ of primes $\ge 3$. -/
private lemma prod_sub_two_add_card_le_prod_sub_one {s : Finset ℕ}
    (hs : ∀ p ∈ s, 3 ≤ p) :
    (∏ p ∈ s, (p - 2)) + s.card ≤ ∏ p ∈ s, (p - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have ha3 : 3 ≤ a := hs a (Finset.mem_insert_self a t)
    have ht : ∀ p ∈ t, 3 ≤ p := fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have ih' := ih ht
    have hprod_pos : 1 ≤ ∏ p ∈ t, (p - 1) :=
      Finset.one_le_prod fun p hp ↦ by have := ht p hp; omega
    have hle_prod : ∏ p ∈ t, (p - 2) ≤ ∏ p ∈ t, (p - 1) :=
      Finset.prod_le_prod fun p _ ↦ by omega
    have hmul_le : (a - 2) * ∏ p ∈ t, (p - 2) ≤ (a - 2) * ∏ p ∈ t, (p - 1) :=
      Nat.mul_le_mul_left _ hle_prod
    have hmul2 : (∏ p ∈ t, (p - 1)) - (∏ p ∈ t, (p - 2)) ≤
        (a - 2) * (∏ p ∈ t, (p - 1)) - (a - 2) * (∏ p ∈ t, (p - 2)) := by
      rw [← Nat.mul_sub_left_distrib]
      exact Nat.le_mul_of_pos_left _ (by omega)
    have ha_sub : a - 1 = (a - 2) + 1 := by omega
    rw [ha_sub, add_mul, one_mul]
    zify [hle_prod, hmul_le] at hmul2 ⊢
    linarith

/-- Characterization of $D_1$ (Lemma 2.1): $n \in D_1$ if and only if $n$ is prime. -/
theorem mem_deaconescuSet_one_iff {n : ℕ} :
    n ∈ DeaconescuSet 1 ↔ n.Prime := by
  constructor
  · rintro ⟨hn2, h1eq⟩
    rw [one_mul] at h1eq
    by_contra hnp
    have hn_gt2 : 2 < n := lt_of_le_of_ne hn2 fun h ↦ hnp (h ▸ Nat.prime_two)
    by_cases heven : Even n
    · have hzero : n.unitShiftTotient = 0 := Nat.unitShiftTotient_eq_zero_iff.mpr heven
      obtain ⟨k, hk⟩ := even_iff_two_dvd.mp (Nat.totient_even hn_gt2)
      have hpos : 1 ≤ n.totient := Nat.totient_pos.mpr (by omega)
      rw [hzero, hk] at h1eq
      rw [hk] at hpos
      omega
    · have hodd : Odd n := Nat.not_even_iff_odd.mp heven
      have hodd_pf : ∀ p ∈ n.primeFactors, 3 ≤ p := by
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hdvd := Nat.dvd_of_mem_primeFactors hp
        have hp2 := hpp.two_le
        have hp_ne2 : p ≠ 2 := fun h2 ↦ heven (even_iff_two_dvd.mpr (h2 ▸ hdvd))
        omega
      rcases lt_trichotomy n.primeFactors.card 1 with hlt1 | heq1 | hgt1
      · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
        have hprod1 : n = 1 := by
          calc n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
                Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)
            _ = 1 := by simp [hemp]
        omega
      · obtain ⟨p, hp_singleton⟩ := Finset.card_eq_one.mp heq1
        have hp_mem : p ∈ n.primeFactors := by simp [hp_singleton]
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        have hp3 : 3 ≤ p := hodd_pf p hp_mem
        have hn_eq : n = p ^ n.factorization p := by
          calc n = ∏ q ∈ n.primeFactors, q ^ n.factorization q :=
                Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)
            _ = p ^ n.factorization p := by rw [hp_singleton, Finset.prod_singleton]
        set k := n.factorization p
        have hk_ge2 : 2 ≤ k := by
          by_contra hk_lt2
          rcases (by omega : k = 0 ∨ k = 1) with hk0 | hk1
          · rw [hn_eq, hk0, pow_zero] at hn2
            omega
          · rw [hn_eq, hk1, pow_one] at hnp
            exact hnp hpp
        have hψ : n.unitShiftTotient = p ^ (k - 1) * (p - 2) := by
          rw [hn_eq, Nat.unitShiftTotient_prime_pow hpp (by omega : 1 ≤ k)]
        have hφ : n.totient = p ^ (k - 1) * (p - 1) := by
          rw [hn_eq, Nat.totient_prime_pow hpp (by omega : 1 ≤ k)]
        have hpow_ge3 : 3 ≤ p ^ (k - 1) := by
          calc 3 ≤ p := hp3
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ (k - 1) := Nat.pow_le_pow_right hpp.pos (by omega)
        rw [hψ, hφ] at h1eq
        have hdiff : p ^ (k - 1) * (p - 1) = p ^ (k - 1) * (p - 2) + p ^ (k - 1) := by
          have : p - 1 = (p - 2) + 1 := by omega
          rw [this, mul_add, mul_one]
        omega
      · have hcard2 : 2 ≤ n.primeFactors.card := hgt1
        set A := ∏ p ∈ n.primeFactors, (p - 1)
        set B := ∏ p ∈ n.primeFactors, (p - 2)
        have hAB : B + 2 ≤ A :=
          (Nat.add_le_add_left hcard2 B).trans (prod_sub_two_add_card_le_prod_sub_one hodd_pf)
        have hB_pos : 1 ≤ B :=
          Finset.one_le_prod fun p hp ↦ by have := hodd_pf p hp; omega
        have hcross : n.unitShiftTotient * A = n.totient * B :=
          Nat.unitShiftTotient_mul_prod_primeFactors_sub_one n
        have hψ_ge_B : B ≤ n.unitShiftTotient := by
          rw [Nat.unitShiftTotient_eq_prod_factorization (by omega : n ≠ 0)]
          have hprod_eq : n.factorization.prod (fun p m ↦ p ^ (m - 1) * (p - 2)) =
              (∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1)) * B := by
            rw [Finsupp.prod, Nat.support_factorization, Finset.prod_mul_distrib]
          rw [hprod_eq]
          have h1 : 1 ≤ ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) :=
            Finset.one_le_prod fun p hp ↦
              Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
          nlinarith
        have htot_eq : n.totient = n.unitShiftTotient + 1 := by
          have hpos := Nat.totient_pos.mpr (by omega : 0 < n)
          omega
        rw [htot_eq] at hcross
        nlinarith
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rw [one_mul, Nat.unitShiftTotient_prime hp, Nat.totient_prime hp]
    omega

/-- Every Deaconescu number $n$ belongs to $D_M$ for some odd integer $M \ge 3$. -/
theorem exists_three_le_mem_deaconescuSet_of_isDeaconescuNumber {n : ℕ}
    (hn : IsDeaconescuNumber n) :
    ∃ M : ℕ, 3 ≤ M ∧ Odd M ∧ n ∈ DeaconescuSet M := by
  obtain ⟨hnp, M, _, hmem⟩ := isDeaconescuNumber_iff_exists_mem_deaconescuSet.mp hn
  have hn_gt2 : 2 < n := lt_of_le_of_ne hn.1 fun h ↦ hnp (h ▸ Nat.prime_two)
  have hM_ne1 : M ≠ 1 := fun h1 ↦ hnp (mem_deaconescuSet_one_iff.mp (h1 ▸ hmem))
  have hodd : Odd M := (odd_of_mem_deaconescuSet hn_gt2 hmem).1
  refine ⟨M, ?_, hodd, hmem⟩
  obtain ⟨k, hk⟩ := hodd
  omega

/-- Inequality `(2.1)`: if $n > 2$, $M > 1$, and $n \in D_M$, then $M \ge 3$ and
$\phi(n) / S_2(n) > M$. -/
theorem three_le_and_lt_totient_div_unitShiftTotient {M n : ℕ}
    (hn : 2 < n) (hM : 1 < M) (hmem : n ∈ DeaconescuSet M) :
    3 ≤ M ∧ (M : ℝ) < (n.totient : ℝ) / (n.unitShiftTotient : ℝ) := by
  obtain ⟨hoddM, hoddψ⟩ := odd_of_mem_deaconescuSet hn hmem
  have hM3 : 3 ≤ M := by
    obtain ⟨k, hk⟩ := hoddM
    omega
  have hψ_pos : 0 < n.unitShiftTotient := hoddψ.pos
  have hφ_pos : 1 ≤ n.totient := Nat.totient_pos.mpr (by omega)
  have hlt_nat : M * n.unitShiftTotient < n.totient := by
    rw [hmem.2]
    omega
  refine ⟨hM3, ?_⟩
  rw [lt_div_iff₀ (Nat.cast_pos.mpr hψ_pos)]
  exact_mod_cast hlt_nat

/-! ### 4. Boundary and Proof-Step Counterexample Witnesses (`README.md#formalization-notes`) -/

/-- Counterexample showing why $n > 2$ (rather than $n > 1$) is required in `\label{Eq2}`:
$2 \in D_2$ satisfies $2 > 1$ and $M = 2 > 1$, yet $M < 3$ and $S_2(2) = 0$. -/
theorem two_mem_deaconescuSet_two_and_not_three_le :
    2 ∈ DeaconescuSet 2 ∧ ¬ (3 ≤ 2) ∧ (2 : ℕ).unitShiftTotient = 0 := by
  refine ⟨⟨le_rfl, ?_⟩, by omega, ?_⟩
  · simp
  · simp

/-- Counterexample to the proof step $p_1 + 1 \in \mathbb{Z}_n^*$ in Lemma 2.1 when $p_1 = 2$:
for $n = 6 = 2 \cdot 3$, the smallest prime factor is $p_1 = 2$, and $p_1 + 1 = 3$ is not a unit
in $\mathbb{Z}/6\mathbb{Z}$. -/
theorem not_isUnit_prime_add_one_zmod_six :
    ¬ IsUnit (((2 : ℕ) + 1 : ℕ) : ZMod 6) := by
  decide

/-- Witness for the prime-power case $r = 1, \alpha_1 = 2$ omitted in the proof of Lemma 2.1:
$n = 9 = 3^2$ is composite with a single distinct prime factor and $9 \notin D_1$. -/
theorem nine_not_prime_and_primeFactors_card_eq_one :
    2 ≤ 9 ∧ ¬ Nat.Prime 9 ∧ (9 : ℕ).primeFactors.card = 1 ∧ 9 ∉ DeaconescuSet 1 := by
  refine ⟨by omega, by decide, ?_, ?_⟩
  · have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
    rw [h9, Nat.primeFactors_pow _ (by decide), Nat.Prime.primeFactors (by decide),
      Finset.card_singleton]
  · rw [mem_deaconescuSet_one_iff]
    decide

end Papers.arxiv_2206_10355

end
