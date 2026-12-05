module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Aserrar and Elhoucien Elqorachi,
   "A generalization of the cosine addition law on semigroups", arXiv:2210.08133 (v1),
   https://arxiv.org/abs/2210.08133. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/
public import Mathlib.Data.Nat.Factorization.Basic
public import Papers.arxiv_2210_08133.Defs

import Mathlib.Tactic.LinearCombination
import Papers.arxiv_2210_08133.MainTheorem
import Papers.arxiv_2210_08133.StetkaerEbanks

/-!
# Prime-Factorization Example on the Multiplicative Semigroup `ℕ \ {0, 1}`

This module formalizes the multiplicative semigroup example on integers `n ≥ 2` from Section 4 of
Youssef Aserrar and Elhoucien Elqorachi, *A generalization of the cosine addition law on
semigroups* (`arXiv:2210.08133v1`), where the paper's convention `ℕ = {1, 2, 3, ...}` identifies
`(ℕ \ {1}, ·)` with the subsemigroup `Papers.arxiv_2210_08133.natGeTwo` of `(ℕ, ·)` having
carrier `{n : ℕ | 2 ≤ n}`.

We construct the odd-integer indicator character `Papers.arxiv_2210_08133.natGeTwoOddChar` and
its bundled semigroup homomorphism `Papers.arxiv_2210_08133.natGeTwoOddCharHom`, compute its
null ideal `MulHom.nullIdeal`, ideal square `Semigroup.sqSet`, and prime layer `MulHom.primeLayer`
explicitly, define the `5`-adic valuation additive function
`Papers.arxiv_2210_08133.natGeTwoFiveVal` on `MulHom.nonNullSubsemigroup`, prove that Condition
`(I)` (`MulHom.IsPrimeLayerMultiplier`) forces constancy on `{x | 2 ∣ x.1 ∧ ¬ 4 ∣ x.1}` while
Condition `(II)` (`MulHom.IsNonPrimeAnnihilated`) holds for every constant profile, classify all
solutions of `Papers.arxiv_2210_08133.IsSpecialSineLaw` via `MulHom.idealLayerExt`, assemble the
resulting generalized cosine solutions and `Papers.arxiv_2210_08133.natGeTwoSineFn c`, and
establish the structural properties of `Papers.arxiv_2210_08133.natGeTwo` together with explicit
witnesses demonstrating that Families (2), (3), and (7) of
`Papers.arxiv_2210_08133.isGenCosineLaw_iff_ebanks` are non-redundant.

## Main declarations

- **Multiplicative subsemigroup `n ≥ 2` and odd parity character**:
  - `Papers.arxiv_2210_08133.natGeTwo`, `Papers.arxiv_2210_08133.natGeTwo_def`,
    `Papers.arxiv_2210_08133.mem_natGeTwo_iff`,
    `Papers.arxiv_2210_08133.instNonemptyNatGeTwo`.
  - `Papers.arxiv_2210_08133.natGeTwoOddChar`, `Papers.arxiv_2210_08133.natGeTwoOddChar_def`,
    `Papers.arxiv_2210_08133.natGeTwoOddChar_of_dvd`,
    `Papers.arxiv_2210_08133.natGeTwoOddChar_of_not_dvd`.
  - `Papers.arxiv_2210_08133.isMultiplicative_natGeTwoOddChar`,
    `Papers.arxiv_2210_08133.natGeTwoOddChar_ne_zero`,
    `Papers.arxiv_2210_08133.isInvEven_natGeTwoOddChar`,
    `Papers.arxiv_2210_08133.natGeTwoOddCharHom`,
    `Papers.arxiv_2210_08133.natGeTwoOddCharHom_def`,
    `Papers.arxiv_2210_08133.natGeTwoOddCharHom_apply`,
    `Papers.arxiv_2210_08133.natGeTwoOddCharHom_ne_zero`.
  - `Papers.arxiv_2210_08133.nullIdeal_natGeTwoOddChar`,
    `Papers.arxiv_2210_08133.sqSet_nullIdeal_natGeTwoOddChar`,
    `Papers.arxiv_2210_08133.primeLayer_natGeTwoOddChar`,
    `Papers.arxiv_2210_08133.nullIdeal_diff_primeLayer_natGeTwoOddChar`.
- **`5`-adic valuation, prime-layer constancy, and special sine-addition solutions**:
  - `Papers.arxiv_2210_08133.natGeTwoFiveVal`, `Papers.arxiv_2210_08133.natGeTwoFiveVal_def`,
    `Papers.arxiv_2210_08133.natGeTwoFiveVal_apply`,
    `Papers.arxiv_2210_08133.isAdditive_natGeTwoFiveVal`.
  - `Papers.arxiv_2210_08133.natGeTwoOddChar_primeLayer_cond_iff`.
  - `Papers.arxiv_2210_08133.natGeTwoSineFn`, `Papers.arxiv_2210_08133.natGeTwoSineFn_def`,
    `Papers.arxiv_2210_08133.natGeTwoSineFn_of_not_dvd_two`,
    `Papers.arxiv_2210_08133.natGeTwoSineFn_of_dvd_four`,
    `Papers.arxiv_2210_08133.natGeTwoSineFn_of_dvd_two_of_not_dvd_four`.
  - `Papers.arxiv_2210_08133.natGeTwoSineFn_eq_idealLayerExt`,
    `Papers.arxiv_2210_08133.natGeTwoSineFn_mul_eq_zero`,
    `Papers.arxiv_2210_08133.isNonPrimeAnnihilated_natGeTwoOddChar_const`,
    `Papers.arxiv_2210_08133.isSpecialSineLaw_natGeTwoOddChar_iff`,
    `Papers.arxiv_2210_08133.isGenCosineLaw_natGeTwo_of_additive_add`,
    `Papers.arxiv_2210_08133.isGenCosineLaw_natGeTwo_of_additive_sub`,
    `Papers.arxiv_2210_08133.isSpecialSineLaw_natGeTwoSineFn`,
    `Papers.arxiv_2210_08133.isGenCosineLaw_natGeTwo_add`,
    `Papers.arxiv_2210_08133.isGenCosineLaw_natGeTwo_sub`.
- **Semigroup structure and non-redundancy of Families (2), (3), and (7)**:
  - `Papers.arxiv_2210_08133.sqSet_univ_natGeTwo`,
    `Papers.arxiv_2210_08133.not_exists_mul_one_natGeTwo`,
    `Papers.arxiv_2210_08133.closure_sqSet_univ_natGeTwo_ne_top`.
  - `Papers.arxiv_2210_08133.natGeTwoPrimeTwoInd`,
    `Papers.arxiv_2210_08133.natGeTwoPrimeTwoInd_def`,
    `Papers.arxiv_2210_08133.natGeTwoPrimeTwoInd_of_eq_two`,
    `Papers.arxiv_2210_08133.natGeTwoPrimeTwoInd_of_ne_two`,
    `Papers.arxiv_2210_08133.natGeTwoPrimeTwoInd_ne_zero`,
    `Papers.arxiv_2210_08133.natGeTwoPrimeTwoInd_eq_zero_of_mem_sqSet_univ`,
    `Papers.arxiv_2210_08133.isGenCosineLaw_natGeTwoPrimeTwoInd_self`,
    `Papers.arxiv_2210_08133.isGenCosineLaw_natGeTwoPrimeTwoInd_neg`.
  - `Papers.arxiv_2210_08133.natGeTwoPrimeTwoInd_self_not_other_ebanks_families`,
    `Papers.arxiv_2210_08133.natGeTwoPrimeTwoInd_neg_not_other_ebanks_families`,
    `Papers.arxiv_2210_08133.natGeTwoSineFn_one_not_other_ebanks_families`.

## Source correspondence

- **Section 4, Example 4.3** (lines 565–572): `Papers.arxiv_2210_08133.natGeTwo`,
  `Papers.arxiv_2210_08133.natGeTwoOddChar`,
  `Papers.arxiv_2210_08133.isMultiplicative_natGeTwoOddChar`,
  `Papers.arxiv_2210_08133.natGeTwoOddChar_ne_zero`,
  `Papers.arxiv_2210_08133.isInvEven_natGeTwoOddChar`,
  `Papers.arxiv_2210_08133.natGeTwoOddCharHom`,
  `Papers.arxiv_2210_08133.nullIdeal_natGeTwoOddChar`,
  `Papers.arxiv_2210_08133.sqSet_nullIdeal_natGeTwoOddChar`,
  `Papers.arxiv_2210_08133.primeLayer_natGeTwoOddChar`,
  `Papers.arxiv_2210_08133.nullIdeal_diff_primeLayer_natGeTwoOddChar`.
- **Section 4, Example 4.3** (lines 573–588): `Papers.arxiv_2210_08133.natGeTwoFiveVal`,
  `Papers.arxiv_2210_08133.isAdditive_natGeTwoFiveVal`,
  `Papers.arxiv_2210_08133.natGeTwoOddChar_primeLayer_cond_iff`,
  `Papers.arxiv_2210_08133.natGeTwoSineFn`,
  `Papers.arxiv_2210_08133.natGeTwoSineFn_eq_idealLayerExt`,
  `Papers.arxiv_2210_08133.natGeTwoSineFn_mul_eq_zero`,
  `Papers.arxiv_2210_08133.isNonPrimeAnnihilated_natGeTwoOddChar_const`,
  `Papers.arxiv_2210_08133.isSpecialSineLaw_natGeTwoOddChar_iff`,
  `Papers.arxiv_2210_08133.isGenCosineLaw_natGeTwo_of_additive_add`,
  `Papers.arxiv_2210_08133.isGenCosineLaw_natGeTwo_of_additive_sub`,
  `Papers.arxiv_2210_08133.isSpecialSineLaw_natGeTwoSineFn`,
  `Papers.arxiv_2210_08133.isGenCosineLaw_natGeTwo_add`,
  `Papers.arxiv_2210_08133.isGenCosineLaw_natGeTwo_sub`.
- **Section 4, Example 4.3** (lines 589–590): `Papers.arxiv_2210_08133.sqSet_univ_natGeTwo`,
  `Papers.arxiv_2210_08133.not_exists_mul_one_natGeTwo`,
  `Papers.arxiv_2210_08133.closure_sqSet_univ_natGeTwo_ne_top`,
  `Papers.arxiv_2210_08133.natGeTwoPrimeTwoInd`,
  `Papers.arxiv_2210_08133.natGeTwoPrimeTwoInd_ne_zero`,
  `Papers.arxiv_2210_08133.natGeTwoPrimeTwoInd_eq_zero_of_mem_sqSet_univ`,
  `Papers.arxiv_2210_08133.isGenCosineLaw_natGeTwoPrimeTwoInd_self`,
  `Papers.arxiv_2210_08133.isGenCosineLaw_natGeTwoPrimeTwoInd_neg`,
  `Papers.arxiv_2210_08133.natGeTwoPrimeTwoInd_self_not_other_ebanks_families`,
  `Papers.arxiv_2210_08133.natGeTwoPrimeTwoInd_neg_not_other_ebanks_families`,
  `Papers.arxiv_2210_08133.natGeTwoSineFn_one_not_other_ebanks_families`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_08133

open Semigroup

section CarrierAndOddChar

/-- The multiplicative subsemigroup `{n : ℕ | 2 ≤ n}` of `(ℕ, ·)` consisting of natural numbers at
least `2`. -/
@[expose] def natGeTwo : Subsemigroup ℕ where
  carrier := {n : ℕ | 2 ≤ n}
  mul_mem' {a b} ha hb := le_trans (by decide : 2 ≤ 2 * 2) (Nat.mul_le_mul ha hb)

theorem natGeTwo_def : (natGeTwo : Set ℕ) = {n : ℕ | 2 ≤ n} := by rfl

@[simp, grind =] theorem mem_natGeTwo_iff {n : ℕ} : n ∈ natGeTwo ↔ 2 ≤ n := Iff.rfl

/-- The subsemigroup `natGeTwo` is nonempty, witnessed by `2`. -/
instance instNonemptyNatGeTwo : Nonempty ↥natGeTwo := ⟨⟨2, mem_natGeTwo_iff.2 (by decide)⟩⟩

/-- The parity multiplicative character on `natGeTwo`, taking value `0` on even integers and `1` on
odd integers. -/
def natGeTwoOddChar : ↥natGeTwo → ℂ := fun x ↦ if 2 ∣ x.1 then 0 else 1

theorem natGeTwoOddChar_def : natGeTwoOddChar = fun x ↦ if 2 ∣ x.1 then 0 else 1 := by rfl

@[simp, grind =] theorem natGeTwoOddChar_of_dvd {x : ↥natGeTwo} (hx : 2 ∣ x.1) :
    natGeTwoOddChar x = 0 := by
  simp [natGeTwoOddChar_def, hx]

@[simp, grind =] theorem natGeTwoOddChar_of_not_dvd {x : ↥natGeTwo} (hx : ¬ 2 ∣ x.1) :
    natGeTwoOddChar x = 1 := by
  simp [natGeTwoOddChar_def, hx]

/-- The odd-integer indicator `natGeTwoOddChar` is multiplicative on `natGeTwo`. -/
theorem isMultiplicative_natGeTwoOddChar : IsMultiplicative natGeTwoOddChar := by
  rw [isMultiplicative_iff]
  intro x y
  by_cases hx : 2 ∣ x.1
  · have hxy : 2 ∣ (x * y).1 := dvd_mul_of_dvd_left hx y.1
    rw [natGeTwoOddChar_of_dvd hxy, natGeTwoOddChar_of_dvd hx, zero_mul]
  · by_cases hy : 2 ∣ y.1
    · have hxy : 2 ∣ (x * y).1 := dvd_mul_of_dvd_right hy x.1
      rw [natGeTwoOddChar_of_dvd hxy, natGeTwoOddChar_of_not_dvd hx, natGeTwoOddChar_of_dvd hy,
        mul_zero]
    · have hxy : ¬ 2 ∣ (x * y).1 := fun h ↦ (Nat.prime_two.dvd_mul.1 h).elim hx hy
      rw [natGeTwoOddChar_of_not_dvd hxy, natGeTwoOddChar_of_not_dvd hx,
        natGeTwoOddChar_of_not_dvd hy, mul_one]

/-- The multiplicative function `natGeTwoOddChar` is non-zero, since it evaluates to `1` at `3`. -/
theorem natGeTwoOddChar_ne_zero : natGeTwoOddChar ≠ 0 := by
  intro h0
  have h3 := congrFun h0 ⟨3, mem_natGeTwo_iff.2 (by decide)⟩
  rw [natGeTwoOddChar_of_not_dvd (by decide), Pi.zero_apply] at h3
  exact one_ne_zero h3

/-- The multiplicative function `natGeTwoOddChar` is even under the identity automorphism
`MulEquiv.refl ↥natGeTwo`. -/
theorem isInvEven_natGeTwoOddChar : IsInvEven (MulEquiv.refl ↥natGeTwo) natGeTwoOddChar :=
  isInvEven_iff.2 fun _ ↦ rfl

/-- Bundled semigroup homomorphism `↥natGeTwo →ₙ* ℂ` corresponding to `natGeTwoOddChar`. -/
def natGeTwoOddCharHom : ↥natGeTwo →ₙ* ℂ := isMultiplicative_natGeTwoOddChar.toMulHom

theorem natGeTwoOddCharHom_def :
    natGeTwoOddCharHom = isMultiplicative_natGeTwoOddChar.toMulHom := by rfl

@[simp, grind =] theorem natGeTwoOddCharHom_apply (x : ↥natGeTwo) :
    natGeTwoOddCharHom x = natGeTwoOddChar x := by
  exact toMulHom_apply isMultiplicative_natGeTwoOddChar x

private lemma coe_natGeTwoOddCharHom :
    (natGeTwoOddCharHom : ↥natGeTwo → ℂ) = natGeTwoOddChar :=
  funext natGeTwoOddCharHom_apply

/-- The bundled character `natGeTwoOddCharHom` is non-zero. -/
theorem natGeTwoOddCharHom_ne_zero : (natGeTwoOddCharHom : ↥natGeTwo → ℂ) ≠ 0 := by
  rw [coe_natGeTwoOddCharHom]
  exact natGeTwoOddChar_ne_zero

/-- The null ideal `natGeTwoOddCharHom.nullIdeal` consists precisely of the even elements of
`natGeTwo`. -/
theorem nullIdeal_natGeTwoOddChar :
    natGeTwoOddCharHom.nullIdeal = {x : ↥natGeTwo | 2 ∣ x.1} := by
  ext x
  rw [MulHom.mem_nullIdeal_iff, natGeTwoOddCharHom_apply, Set.mem_ofPred_eq]
  by_cases hx : 2 ∣ x.1
  · simp [hx]
  · simp [hx]

/-- The ideal square `sqSet natGeTwoOddCharHom.nullIdeal` consists precisely of the elements of
`natGeTwo` divisible by `4`. -/
theorem sqSet_nullIdeal_natGeTwoOddChar :
    sqSet natGeTwoOddCharHom.nullIdeal = {x : ↥natGeTwo | 4 ∣ x.1} := by
  ext x
  rw [mem_sqSet_iff, nullIdeal_natGeTwoOddChar, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ⟨k, hk⟩, b, ⟨m, hm⟩, rfl⟩
    refine ⟨k * m, ?_⟩
    change a.1 * b.1 = 4 * (k * m)
    rw [hk, hm]
    ring
  · rintro ⟨k, hk⟩
    have hx2 : 2 ≤ x.1 := mem_natGeTwo_iff.1 x.2
    have h2k : 2 ≤ 2 * k := by omega
    refine ⟨⟨2, mem_natGeTwo_iff.2 (by decide)⟩, dvd_refl 2,
      ⟨2 * k, mem_natGeTwo_iff.2 h2k⟩, ⟨k, rfl⟩, Subtype.ext ?_⟩
    change 2 * (2 * k) = x.1
    omega

private lemma dvd_two_and_not_dvd_four_mul_right {a b : ℕ}
    (ha2 : 2 ∣ a) (ha4 : ¬ 4 ∣ a) (hb2 : ¬ 2 ∣ b) : 2 ∣ a * b ∧ ¬ 4 ∣ a * b := by
  refine ⟨dvd_mul_of_dvd_left ha2 b, ?_⟩
  obtain ⟨k, rfl⟩ := ha2
  have hk2 : ¬ 2 ∣ k := fun ⟨j, hj⟩ ↦ ha4 ⟨j, by omega⟩
  have hkb2 : ¬ 2 ∣ k * b := fun h ↦ (Nat.prime_two.dvd_mul.1 h).elim hk2 hb2
  rintro ⟨m, hm⟩
  have hm' : 2 * (k * b) = 4 * m := by
    rw [← mul_assoc]
    exact hm
  exact hkb2 ⟨m, by omega⟩

private lemma dvd_two_and_not_dvd_four_mul_left {a b : ℕ}
    (ha2 : ¬ 2 ∣ a) (hb2 : 2 ∣ b) (hb4 : ¬ 4 ∣ b) : 2 ∣ a * b ∧ ¬ 4 ∣ a * b := by
  rw [mul_comm]
  exact dvd_two_and_not_dvd_four_mul_right hb2 hb4 ha2

/-- The prime layer `natGeTwoOddCharHom.primeLayer` consists of the elements of `natGeTwo`
that are divisible by `2` but not divisible by `4`. -/
theorem primeLayer_natGeTwoOddChar :
    natGeTwoOddCharHom.primeLayer = {x : ↥natGeTwo | 2 ∣ x.1 ∧ ¬ 4 ∣ x.1} := by
  ext p
  rw [MulHom.mem_primeLayer_iff, sqSet_nullIdeal_natGeTwoOddChar, nullIdeal_natGeTwoOddChar]
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
  refine ⟨fun hp ↦ hp.1, fun hp ↦ ⟨hp, fun u hu v hv ↦ ?_⟩⟩
  have hup : 2 ∣ (u * p).1 ∧ ¬ 4 ∣ (u * p).1 :=
    dvd_two_and_not_dvd_four_mul_left hu hp.1 hp.2
  have hpv : 2 ∣ (p * v).1 ∧ ¬ 4 ∣ (p * v).1 :=
    dvd_two_and_not_dvd_four_mul_right hp.1 hp.2 hv
  have hupv : 2 ∣ (u * p * v).1 ∧ ¬ 4 ∣ (u * p * v).1 :=
    dvd_two_and_not_dvd_four_mul_right hup.1 hup.2 hv
  exact ⟨hup, hpv, hupv⟩

/-- The set difference `natGeTwoOddCharHom.nullIdeal \ natGeTwoOddCharHom.primeLayer` consists of
the elements of `natGeTwo` divisible by `4`. -/
theorem nullIdeal_diff_primeLayer_natGeTwoOddChar :
    natGeTwoOddCharHom.nullIdeal \ natGeTwoOddCharHom.primeLayer =
      {x : ↥natGeTwo | 4 ∣ x.1} := by
  ext x
  rw [Set.mem_sdiff, nullIdeal_natGeTwoOddChar, primeLayer_natGeTwoOddChar]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx2, hnot⟩
    by_contra hx4
    exact hnot ⟨hx2, hx4⟩
  · rintro ⟨k, hk⟩
    exact ⟨⟨2 * k, by omega⟩, fun h ↦ h.2 ⟨k, hk⟩⟩

end CarrierAndOddChar

section FiveValuationAndSineSolution

/-- The `5`-adic valuation on the odd subsemigroup `natGeTwoOddCharHom.nonNullSubsemigroup`,
mapping each element `u` to the multiplicity of `5` in the prime factorization of `u.1`. -/
def natGeTwoFiveVal : ↥natGeTwoOddCharHom.nonNullSubsemigroup → ℂ :=
  fun u ↦ (Nat.factorization u.1 5 : ℂ)

theorem natGeTwoFiveVal_def :
    natGeTwoFiveVal = fun u ↦ (Nat.factorization u.1 5 : ℂ) := by rfl

@[simp, grind =] theorem natGeTwoFiveVal_apply
    (u : ↥natGeTwoOddCharHom.nonNullSubsemigroup) :
    natGeTwoFiveVal u = (Nat.factorization u.1 5 : ℂ) := by rfl

/-- The `5`-adic valuation `natGeTwoFiveVal` is additive on
`natGeTwoOddCharHom.nonNullSubsemigroup`. -/
theorem isAdditive_natGeTwoFiveVal : IsAdditive natGeTwoFiveVal := by
  rw [isAdditive_iff]
  intro u v
  have hu2 : 2 ≤ (u.1 : ℕ) := mem_natGeTwo_iff.1 u.1.2
  have hv2 : 2 ≤ (v.1 : ℕ) := mem_natGeTwo_iff.1 v.1.2
  have hu0 : (u.1 : ℕ) ≠ 0 := by omega
  have hv0 : (v.1 : ℕ) ≠ 0 := by omega
  simp only [natGeTwoFiveVal_apply]
  change (Nat.factorization ((u.1 : ℕ) * (v.1 : ℕ)) 5 : ℂ) =
    (Nat.factorization (u.1 : ℕ) 5 : ℂ) + (Nat.factorization (v.1 : ℕ) 5 : ℂ)
  rw [Nat.factorization_mul hu0 hv0, Finsupp.add_apply, Nat.cast_add]

private lemma oddChar_apply_nonNullSubsemigroup
    (u : ↥natGeTwoOddCharHom.nonNullSubsemigroup) :
    natGeTwoOddChar u.1 = 1 := by
  have hu : u.1 ∉ natGeTwoOddCharHom.nullIdeal := u.2
  rw [nullIdeal_natGeTwoOddChar, Set.mem_ofPred_eq] at hu
  exact natGeTwoOddChar_of_not_dvd hu

/-- A function `ρ` on `natGeTwoOddCharHom.primeLayer` satisfies Condition `(I)`
(`MulHom.IsPrimeLayerMultiplier`) with respect to `natGeTwoOddCharHom` if and only if `ρ` is
constant. -/
theorem natGeTwoOddChar_primeLayer_cond_iff
    (ρ : ↥natGeTwoOddCharHom.primeLayer → ℂ) :
    natGeTwoOddCharHom.IsPrimeLayerMultiplier ρ ↔
      ∃ c : ℂ, ∀ p : ↥natGeTwoOddCharHom.primeLayer, ρ p = c := by
  rw [MulHom.isPrimeLayerMultiplier_iff]
  constructor
  · intro hcond
    let x₂ : ↥natGeTwo := ⟨2, mem_natGeTwo_iff.2 (by decide)⟩
    have hp₂ : x₂ ∈ natGeTwoOddCharHom.primeLayer := by
      rw [primeLayer_natGeTwoOddChar, Set.mem_ofPred_eq]
      exact ⟨dvd_refl 2, by decide⟩
    let p₂ : ↥natGeTwoOddCharHom.primeLayer := ⟨x₂, hp₂⟩
    refine ⟨ρ p₂, fun p ↦ ?_⟩
    have hp_mem : 2 ∣ p.1.1 ∧ ¬ 4 ∣ p.1.1 := by
      let q : ↥natGeTwo := p.1
      have hp' : q ∈ natGeTwoOddCharHom.primeLayer := p.2
      rwa [primeLayer_natGeTwoOddChar, Set.mem_ofPred_eq] at hp'
    obtain ⟨m, hm⟩ := hp_mem.1
    have hp_ge : 2 ≤ p.1.1 := mem_natGeTwo_iff.1 p.1.2
    have hm_odd : ¬ 2 ∣ m := fun ⟨k, hk⟩ ↦ hp_mem.2 ⟨k, by omega⟩
    by_cases hm1 : m = 1
    · have hp_eq : p = p₂ := Subtype.ext (Subtype.ext (by change p.1.1 = 2; omega))
      rw [hp_eq]
    · have hm2 : 2 ≤ m := by omega
      have hum : (⟨m, mem_natGeTwo_iff.2 hm2⟩ : ↥natGeTwo) ∈
          natGeTwoOddCharHom.nonNullSubsemigroup := by
        rw [MulHom.mem_nonNullSubsemigroup_iff, natGeTwoOddCharHom_apply,
          natGeTwoOddChar_of_not_dvd hm_odd]
        exact one_ne_zero
      let um : ↥natGeTwoOddCharHom.nonNullSubsemigroup :=
        ⟨⟨m, mem_natGeTwo_iff.2 hm2⟩, hum⟩
      have hp_eq :
          p = ⟨p₂.1 * um.1, natGeTwoOddCharHom.mul_right_mem_primeLayer p₂.2 um.2⟩ :=
        Subtype.ext (Subtype.ext hm)
      rw [hp_eq, (hcond p₂ um um).2.1, natGeTwoOddCharHom_apply,
        oddChar_apply_nonNullSubsemigroup um, mul_one]
  · rintro ⟨c, hc⟩ p u v
    have hu : natGeTwoOddChar u.1 = 1 := oddChar_apply_nonNullSubsemigroup u
    have hv : natGeTwoOddChar v.1 = 1 := oddChar_apply_nonNullSubsemigroup v
    have huv : natGeTwoOddChar (u.1 * v.1) = 1 := by
      rw [isMultiplicative_iff.1 isMultiplicative_natGeTwoOddChar, hu, hv, mul_one]
    simp only [hc, natGeTwoOddCharHom_apply, hu, hv, huv, mul_one, and_self]

/-- The piecewise function on `natGeTwo` equal to the `5`-adic valuation on odd integers, `0` on
multiples of `4`, and `c` on integers divisible by `2` but not `4`. -/
def natGeTwoSineFn (c : ℂ) : ↥natGeTwo → ℂ :=
  fun x ↦ if ¬ 2 ∣ x.1 then (Nat.factorization x.1 5 : ℂ) else if 4 ∣ x.1 then 0 else c

theorem natGeTwoSineFn_def (c : ℂ) :
    natGeTwoSineFn c =
      fun x ↦ if ¬ 2 ∣ x.1 then (Nat.factorization x.1 5 : ℂ) else if 4 ∣ x.1 then 0 else c := by
  rfl

@[simp, grind =] theorem natGeTwoSineFn_of_not_dvd_two (c : ℂ) {x : ↥natGeTwo} (hx : ¬ 2 ∣ x.1) :
    natGeTwoSineFn c x = (Nat.factorization x.1 5 : ℂ) := by
  simp [natGeTwoSineFn_def, hx]

@[simp, grind =] theorem natGeTwoSineFn_of_dvd_four (c : ℂ) {x : ↥natGeTwo} (hx : 4 ∣ x.1) :
    natGeTwoSineFn c x = 0 := by
  have hx2 : 2 ∣ x.1 := dvd_trans (by decide : 2 ∣ 4) hx
  simp [natGeTwoSineFn_def, hx2, hx]

@[simp, grind =] theorem natGeTwoSineFn_of_dvd_two_of_not_dvd_four (c : ℂ) {x : ↥natGeTwo}
    (hx2 : 2 ∣ x.1) (hx4 : ¬ 4 ∣ x.1) : natGeTwoSineFn c x = c := by
  simp [natGeTwoSineFn_def, hx2, hx4]

/-- `natGeTwoSineFn c` coincides with
`natGeTwoOddCharHom.idealLayerExt natGeTwoFiveVal (fun _ ↦ c)`. -/
theorem natGeTwoSineFn_eq_idealLayerExt (c : ℂ) :
    natGeTwoSineFn c = natGeTwoOddCharHom.idealLayerExt natGeTwoFiveVal (fun _ ↦ c) := by
  ext x
  by_cases hx2 : 2 ∣ x.1
  · by_cases hx4 : 4 ∣ x.1
    · have hxdiff : x ∈ natGeTwoOddCharHom.nullIdeal \ natGeTwoOddCharHom.primeLayer := by
        rwa [nullIdeal_diff_primeLayer_natGeTwoOddChar, Set.mem_ofPred_eq]
      rw [natGeTwoSineFn_of_dvd_four c hx4,
        MulHom.idealLayerExt_of_mem_nullIdeal_diff_primeLayer _ _ _ hxdiff]
    · have hxp : x ∈ natGeTwoOddCharHom.primeLayer := by
        rw [primeLayer_natGeTwoOddChar, Set.mem_ofPred_eq]
        exact ⟨hx2, hx4⟩
      rw [natGeTwoSineFn_of_dvd_two_of_not_dvd_four c hx2 hx4,
        MulHom.idealLayerExt_of_mem_primeLayer _ _ _ hxp]
  · have hxnot : x ∉ natGeTwoOddCharHom.nullIdeal := by
      rwa [nullIdeal_natGeTwoOddChar, Set.mem_ofPred_eq]
    rw [natGeTwoSineFn_of_not_dvd_two c hx2,
      MulHom.idealLayerExt_of_not_mem_nullIdeal _ _ _ hxnot,
      natGeTwoOddCharHom_apply, natGeTwoOddChar_of_not_dvd hx2, one_mul, natGeTwoFiveVal_apply]

/-- `natGeTwoSineFn c` vanishes on products `x * y` and `y * x` whenever
`x ∈ natGeTwoOddCharHom.nullIdeal \ natGeTwoOddCharHom.primeLayer` and
`y ∉ natGeTwoOddCharHom.nullIdeal`. -/
theorem natGeTwoSineFn_mul_eq_zero (c : ℂ) :
    ∀ x ∈ natGeTwoOddCharHom.nullIdeal \ natGeTwoOddCharHom.primeLayer,
      ∀ y ∉ natGeTwoOddCharHom.nullIdeal,
        natGeTwoSineFn c (x * y) = 0 ∧ natGeTwoSineFn c (y * x) = 0 := by
  intro x hx y _
  rw [nullIdeal_diff_primeLayer_natGeTwoOddChar, Set.mem_ofPred_eq] at hx
  exact ⟨natGeTwoSineFn_of_dvd_four c (dvd_mul_of_dvd_left hx y.1),
    natGeTwoSineFn_of_dvd_four c (dvd_mul_of_dvd_right hx y.1)⟩

/-- Every constant profile `fun _ ↦ c` on `natGeTwoOddCharHom.primeLayer` satisfies Condition
`(II)` (`MulHom.IsNonPrimeAnnihilated`) with respect to `natGeTwoOddCharHom`. -/
theorem isNonPrimeAnnihilated_natGeTwoOddChar_const (c : ℂ) :
    natGeTwoOddCharHom.IsNonPrimeAnnihilated (fun _ ↦ c) := by
  rw [MulHom.isNonPrimeAnnihilated_iff_idealLayerExt natGeTwoOddCharHom natGeTwoFiveVal
    (fun _ ↦ c), ← natGeTwoSineFn_eq_idealLayerExt c]
  exact natGeTwoSineFn_mul_eq_zero c

/-- General Example 4.3 special-sine classification: a function `h : ↥natGeTwo → ℂ` satisfies
`IsSpecialSineLaw natGeTwoOddChar h` if and only if
`h = natGeTwoOddCharHom.idealLayerExt A (fun _ ↦ c)` for some additive function
`A : ↥natGeTwoOddCharHom.nonNullSubsemigroup → ℂ` and `c : ℂ`. -/
theorem isSpecialSineLaw_natGeTwoOddChar_iff (h : ↥natGeTwo → ℂ) :
    IsSpecialSineLaw natGeTwoOddChar h ↔
      ∃ (A : ↥natGeTwoOddCharHom.nonNullSubsemigroup → ℂ) (c : ℂ),
        IsAdditive A ∧ h = natGeTwoOddCharHom.idealLayerExt A (fun _ ↦ c) := by
  have hχ_even :
      natGeTwoOddCharHom.comp (MulEquiv.refl ↥natGeTwo).toMulHom = natGeTwoOddCharHom := rfl
  have hev : IsInvEven (MulEquiv.refl ↥natGeTwo) h := isInvEven_iff.2 fun _ ↦ rfl
  have heq :=
    isInvEven_and_isSpecialSineLaw_iff_ebanks (MulEquiv.refl ↥natGeTwo) hχ_even (h := h)
  rw [coe_natGeTwoOddCharHom] at heq
  constructor
  · intro hh
    obtain ⟨A, ρ, hh_eq, hA, _, _, hρ, _⟩ := heq.1 ⟨hev, hh⟩
    obtain ⟨c, hc⟩ := (natGeTwoOddChar_primeLayer_cond_iff ρ).1 hρ
    have hρ_eq : ρ = fun _ ↦ c := funext hc
    exact ⟨A, c, hA, hρ_eq ▸ hh_eq⟩
  · rintro ⟨A, c, hA, rfl⟩
    refine (heq.2 ⟨A, fun _ ↦ c, rfl, hA, fun _ ↦ rfl, fun _ ↦ rfl,
      (natGeTwoOddChar_primeLayer_cond_iff _).2 ⟨c, fun _ ↦ rfl⟩, ?_⟩).2
    exact (MulHom.isNonPrimeAnnihilated_iff_idealLayerExt natGeTwoOddCharHom A
      (fun _ ↦ c)).1 (isNonPrimeAnnihilated_natGeTwoOddChar_const c)

/-- For any additive function `A : ↥natGeTwoOddCharHom.nonNullSubsemigroup → ℂ` and all
`α, c : ℂ`, setting `h = natGeTwoOddCharHom.idealLayerExt A (fun _ ↦ c)` yields a generalized
cosine addition solution `(natGeTwoOddChar + h, α • natGeTwoOddChar + h)` on `natGeTwo` with the
identity automorphism. -/
theorem isGenCosineLaw_natGeTwo_of_additive_add (α c : ℂ)
    {A : ↥natGeTwoOddCharHom.nonNullSubsemigroup → ℂ} (hA : IsAdditive A) :
    IsGenCosineLaw (MulEquiv.refl ↥natGeTwo) α
      (natGeTwoOddChar + natGeTwoOddCharHom.idealLayerExt A (fun _ ↦ c))
      (α • natGeTwoOddChar + natGeTwoOddCharHom.idealLayerExt A (fun _ ↦ c)) := by
  refine (isGenCosineLaw_iff_ebanks (MulEquiv.refl ↥natGeTwo) (fun _ ↦ rfl) α _ _).2 ?_
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨natGeTwoOddCharHom, natGeTwoOddCharHom.idealLayerExt A (fun _ ↦ c), rfl,
      natGeTwoOddCharHom_ne_zero, ⟨A, fun _ ↦ c, rfl, hA, fun _ ↦ rfl, fun _ ↦ rfl,
        (natGeTwoOddChar_primeLayer_cond_iff _).2 ⟨c, fun _ ↦ rfl⟩,
        (MulHom.isNonPrimeAnnihilated_iff_idealLayerExt natGeTwoOddCharHom A (fun _ ↦ c)).1
          (isNonPrimeAnnihilated_natGeTwoOddChar_const c)⟩,
      by rw [coe_natGeTwoOddCharHom], Or.inl (by rw [coe_natGeTwoOddCharHom])⟩))))))

/-- For any additive function `A : ↥natGeTwoOddCharHom.nonNullSubsemigroup → ℂ` and all
`α, c : ℂ`, setting `h = natGeTwoOddCharHom.idealLayerExt A (fun _ ↦ c)` yields a generalized
cosine addition solution `(natGeTwoOddChar - h, α • natGeTwoOddChar + h)` on `natGeTwo` with the
identity automorphism. -/
theorem isGenCosineLaw_natGeTwo_of_additive_sub (α c : ℂ)
    {A : ↥natGeTwoOddCharHom.nonNullSubsemigroup → ℂ} (hA : IsAdditive A) :
    IsGenCosineLaw (MulEquiv.refl ↥natGeTwo) α
      (natGeTwoOddChar - natGeTwoOddCharHom.idealLayerExt A (fun _ ↦ c))
      (α • natGeTwoOddChar + natGeTwoOddCharHom.idealLayerExt A (fun _ ↦ c)) := by
  refine (isGenCosineLaw_iff_ebanks (MulEquiv.refl ↥natGeTwo) (fun _ ↦ rfl) α _ _).2 ?_
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨natGeTwoOddCharHom, natGeTwoOddCharHom.idealLayerExt A (fun _ ↦ c), rfl,
      natGeTwoOddCharHom_ne_zero, ⟨A, fun _ ↦ c, rfl, hA, fun _ ↦ rfl, fun _ ↦ rfl,
        (natGeTwoOddChar_primeLayer_cond_iff _).2 ⟨c, fun _ ↦ rfl⟩,
        (MulHom.isNonPrimeAnnihilated_iff_idealLayerExt natGeTwoOddCharHom A (fun _ ↦ c)).1
          (isNonPrimeAnnihilated_natGeTwoOddChar_const c)⟩,
      by rw [coe_natGeTwoOddCharHom], Or.inr (by rw [coe_natGeTwoOddCharHom])⟩))))))

/-- For every `c : ℂ`, `natGeTwoSineFn c` satisfies the special sine addition law associated with
`natGeTwoOddChar`. -/
theorem isSpecialSineLaw_natGeTwoSineFn (c : ℂ) :
    IsSpecialSineLaw natGeTwoOddChar (natGeTwoSineFn c) := by
  rw [natGeTwoSineFn_eq_idealLayerExt c]
  exact (isSpecialSineLaw_natGeTwoOddChar_iff _).2
    ⟨natGeTwoFiveVal, c, isAdditive_natGeTwoFiveVal, rfl⟩

/-- For all `α, c : ℂ`, the pair `(natGeTwoOddChar + natGeTwoSineFn c,
α • natGeTwoOddChar + natGeTwoSineFn c)` satisfies the generalized cosine addition law on
`natGeTwo` with the identity automorphism. -/
theorem isGenCosineLaw_natGeTwo_add (α c : ℂ) :
    IsGenCosineLaw (MulEquiv.refl ↥natGeTwo) α
      (natGeTwoOddChar + natGeTwoSineFn c) (α • natGeTwoOddChar + natGeTwoSineFn c) := by
  rw [natGeTwoSineFn_eq_idealLayerExt c]
  exact isGenCosineLaw_natGeTwo_of_additive_add α c isAdditive_natGeTwoFiveVal

/-- For all `α, c : ℂ`, the pair `(natGeTwoOddChar - natGeTwoSineFn c,
α • natGeTwoOddChar + natGeTwoSineFn c)` satisfies the generalized cosine addition law on
`natGeTwo` with the identity automorphism. -/
theorem isGenCosineLaw_natGeTwo_sub (α c : ℂ) :
    IsGenCosineLaw (MulEquiv.refl ↥natGeTwo) α
      (natGeTwoOddChar - natGeTwoSineFn c) (α • natGeTwoOddChar + natGeTwoSineFn c) := by
  rw [natGeTwoSineFn_eq_idealLayerExt c]
  exact isGenCosineLaw_natGeTwo_of_additive_sub α c isAdditive_natGeTwoFiveVal

end FiveValuationAndSineSolution

section SemigroupStructureAndNonRedundancy

/-- The square `sqSet Set.univ` of the semigroup `natGeTwo` consists precisely of the composite
elements `{x : ↥natGeTwo | ¬ Nat.Prime x.1}`. -/
theorem sqSet_univ_natGeTwo :
    sqSet (Set.univ : Set ↥natGeTwo) = {x : ↥natGeTwo | ¬ Nat.Prime x.1} := by
  ext x
  rw [mem_sqSet_univ_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, rfl⟩ hp
    have ha : 2 ≤ a.1 := mem_natGeTwo_iff.1 a.2
    have hb : 2 ≤ b.1 := mem_natGeTwo_iff.1 b.2
    rcases hp.eq_one_or_self_of_dvd a.1 ⟨b.1, rfl⟩ with ha1 | hab
    · omega
    · change a.1 = a.1 * b.1 at hab
      have hb1 : a.1 * b.1 = a.1 * 1 := by rw [← hab, mul_one]
      have : b.1 = 1 := mul_left_cancel₀ (by omega : a.1 ≠ 0) hb1
      omega
  · intro hnp
    have hx2 : 2 ≤ x.1 := mem_natGeTwo_iff.1 x.2
    have hmin_prime : Nat.Prime x.1.minFac := Nat.minFac_prime (by omega : x.1 ≠ 1)
    have hmin_ge : 2 ≤ x.1.minFac := hmin_prime.two_le
    obtain ⟨k, hk⟩ := Nat.minFac_dvd x.1
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hk
      omega
    have hk1 : k ≠ 1 := fun h1 ↦ hnp (by rw [hk, h1, mul_one]; exact hmin_prime)
    have hk2 : 2 ≤ k := by omega
    exact ⟨⟨x.1.minFac, mem_natGeTwo_iff.2 hmin_ge⟩, ⟨k, mem_natGeTwo_iff.2 hk2⟩,
      Subtype.ext hk.symm⟩

/-- The semigroup `natGeTwo` has no two-sided multiplicative identity element, so it is not a
monoid. -/
theorem not_exists_mul_one_natGeTwo :
    ¬ ∃ e : ↥natGeTwo, ∀ x : ↥natGeTwo, e * x = x ∧ x * e = x := by
  rintro ⟨e, he⟩
  have he2 : 2 ≤ e.1 := mem_natGeTwo_iff.1 e.2
  have hmul : e.1 * 2 = 2 := congrArg Subtype.val (he ⟨2, mem_natGeTwo_iff.2 (by decide)⟩).1
  omega

/-- The subsemigroup of `natGeTwo` generated by its squares `sqSet Set.univ` is a proper
subsemigroup (`≠ ⊤`), since every element in the closure is at least `4`. -/
theorem closure_sqSet_univ_natGeTwo_ne_top :
    Subsemigroup.closure (sqSet (Set.univ : Set ↥natGeTwo)) ≠ ⊤ := by
  have hge4 : ∀ x ∈ Subsemigroup.closure (sqSet (Set.univ : Set ↥natGeTwo)), 4 ≤ x.1 := by
    intro x hx
    refine Subsemigroup.closure_induction ?_ ?_ hx
    · intro z hz
      obtain ⟨a, b, rfl⟩ := mem_sqSet_univ_iff.1 hz
      exact le_trans (by decide : 4 ≤ 2 * 2)
        (Nat.mul_le_mul (mem_natGeTwo_iff.1 a.2) (mem_natGeTwo_iff.1 b.2))
    · intro a b _ _ ha hb
      exact le_trans (by decide : 4 ≤ 4 * 4) (Nat.mul_le_mul ha hb)
  intro htop
  let x₂ : ↥natGeTwo := ⟨2, mem_natGeTwo_iff.2 (by decide)⟩
  have h2mem : x₂ ∈ Subsemigroup.closure (sqSet (Set.univ : Set ↥natGeTwo)) := by
    rw [htop]
    exact Subsemigroup.mem_top _
  have h4le2 : 4 ≤ 2 := hge4 x₂ h2mem
  omega

/-- Indicator function of the prime `2` inside `natGeTwo`, taking value `1` at `2` and `0` on all
integers `n ≥ 3`. -/
def natGeTwoPrimeTwoInd : ↥natGeTwo → ℂ := fun x ↦ if x.1 = 2 then 1 else 0

theorem natGeTwoPrimeTwoInd_def :
    natGeTwoPrimeTwoInd = fun x ↦ if x.1 = 2 then 1 else 0 := by rfl

@[simp, grind =] theorem natGeTwoPrimeTwoInd_of_eq_two {x : ↥natGeTwo} (hx : x.1 = 2) :
    natGeTwoPrimeTwoInd x = 1 := by
  simp [natGeTwoPrimeTwoInd_def, hx]

@[simp, grind =] theorem natGeTwoPrimeTwoInd_of_ne_two {x : ↥natGeTwo} (hx : x.1 ≠ 2) :
    natGeTwoPrimeTwoInd x = 0 := by
  simp [natGeTwoPrimeTwoInd_def, hx]

/-- The indicator `natGeTwoPrimeTwoInd` is non-zero, since it evaluates to `1` at `2`. -/
theorem natGeTwoPrimeTwoInd_ne_zero : natGeTwoPrimeTwoInd ≠ 0 := by
  intro h0
  have h2 := congrFun h0 ⟨2, mem_natGeTwo_iff.2 (by decide)⟩
  rw [natGeTwoPrimeTwoInd_of_eq_two rfl, Pi.zero_apply] at h2
  exact one_ne_zero h2

/-- The indicator `natGeTwoPrimeTwoInd` vanishes identically on `sqSet Set.univ`. -/
theorem natGeTwoPrimeTwoInd_eq_zero_of_mem_sqSet_univ :
    ∀ z ∈ sqSet (Set.univ : Set ↥natGeTwo), natGeTwoPrimeTwoInd z = 0 := by
  intro z hz
  obtain ⟨a, b, rfl⟩ := mem_sqSet_univ_iff.1 hz
  have ha : 2 ≤ a.1 := mem_natGeTwo_iff.1 a.2
  have hb : 2 ≤ b.1 := mem_natGeTwo_iff.1 b.2
  have hge4 : 4 ≤ (a * b).1 := le_trans (by decide : 4 ≤ 2 * 2) (Nat.mul_le_mul ha hb)
  exact natGeTwoPrimeTwoInd_of_ne_two (by omega)

/-- For every `α : ℂ`, the pair `(natGeTwoPrimeTwoInd, natGeTwoPrimeTwoInd)` satisfies the
generalized cosine addition law on `natGeTwo` with the identity automorphism. -/
theorem isGenCosineLaw_natGeTwoPrimeTwoInd_self (α : ℂ) :
    IsGenCosineLaw (MulEquiv.refl ↥natGeTwo) α natGeTwoPrimeTwoInd natGeTwoPrimeTwoInd := by
  rw [isGenCosineLaw_iff]
  intro x y
  simp only [MulEquiv.refl_apply,
    natGeTwoPrimeTwoInd_eq_zero_of_mem_sqSet_univ (x * y) (mul_mem_sqSet_univ x y)]
  ring

/-- For every `α : ℂ`, the pair `(natGeTwoPrimeTwoInd, -natGeTwoPrimeTwoInd)` satisfies the
generalized cosine addition law on `natGeTwo` with the identity automorphism. -/
theorem isGenCosineLaw_natGeTwoPrimeTwoInd_neg (α : ℂ) :
    IsGenCosineLaw (MulEquiv.refl ↥natGeTwo) α natGeTwoPrimeTwoInd (-natGeTwoPrimeTwoInd) := by
  rw [isGenCosineLaw_iff]
  intro x y
  simp only [MulEquiv.refl_apply, Pi.neg_apply,
    natGeTwoPrimeTwoInd_eq_zero_of_mem_sqSet_univ (x * y) (mul_mem_sqSet_univ x y)]
  ring

private lemma not_combo_two_isMultiplicative_of_eval_one_zero_zero {S : Type*} [Semigroup S]
    {k χ₁ χ₂ : S → ℂ} {a₁ a₂ : ℂ} (hχ₁ : IsMultiplicative χ₁) (hχ₂ : IsMultiplicative χ₂)
    (hk : k = a₁ • χ₁ + a₂ • χ₂) {x : S}
    (hx1 : k x = 1) (hx2 : k (x * x) = 0) (hx3 : k (x * x * x) = 0) : False := by
  let r₁ : ℂ := χ₁ x
  let r₂ : ℂ := χ₂ x
  have h1 : a₁ * r₁ + a₂ * r₂ = 1 := by
    rw [hk] at hx1
    simpa [r₁, r₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hx1
  have h2 : a₁ * r₁ ^ 2 + a₂ * r₂ ^ 2 = 0 := by
    rw [hk] at hx2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      isMultiplicative_iff.1 hχ₁ x x, isMultiplicative_iff.1 hχ₂ x x] at hx2
    linear_combination hx2
  have h3 : a₁ * r₁ ^ 3 + a₂ * r₂ ^ 3 = 0 := by
    rw [hk] at hx3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      isMultiplicative_iff.1 hχ₁ (x * x) x, isMultiplicative_iff.1 hχ₁ x x,
      isMultiplicative_iff.1 hχ₂ (x * x) x, isMultiplicative_iff.1 hχ₂ x x] at hx3
    linear_combination hx3
  have hr12 : r₁ * r₂ = 0 := by linear_combination -h3 + (r₁ + r₂) * h2 - (r₁ * r₂) * h1
  rcases mul_eq_zero.1 hr12 with hr1 | hr2
  · rw [hr1] at h1 h2
    have hr2 : r₂ = 0 := by linear_combination -r₂ * h1 + h2
    rw [hr2] at h1
    exact one_ne_zero (by linear_combination -h1 : (1 : ℂ) = 0)
  · rw [hr2] at h1 h2
    have hr1 : r₁ = 0 := by linear_combination -r₁ * h1 + h2
    rw [hr1] at h1
    exact one_ne_zero (by linear_combination -h1 : (1 : ℂ) = 0)

private lemma not_natGeTwoPrimeTwoInd_combo_two_isMultiplicative {χ₁ χ₂ : ↥natGeTwo → ℂ}
    {a₁ a₂ : ℂ} (hχ₁ : IsMultiplicative χ₁) (hχ₂ : IsMultiplicative χ₂)
    (hk : natGeTwoPrimeTwoInd = a₁ • χ₁ + a₂ • χ₂) : False := by
  let x₂ : ↥natGeTwo := ⟨2, mem_natGeTwo_iff.2 (by decide)⟩
  refine not_combo_two_isMultiplicative_of_eval_one_zero_zero hχ₁ hχ₂ hk
    (x := x₂) (natGeTwoPrimeTwoInd_of_eq_two rfl) ?_ ?_
  · exact natGeTwoPrimeTwoInd_of_ne_two (by decide)
  · exact natGeTwoPrimeTwoInd_of_ne_two (by decide)

private lemma not_combo_two_isMultiplicative_of_eval_two_three_four_five {S : Type*} [Semigroup S]
    {k χ₁ χ₂ : S → ℂ} {a₁ a₂ : ℂ} (hχ₁ : IsMultiplicative χ₁) (hχ₂ : IsMultiplicative χ₂)
    (hk : k = a₁ • χ₁ + a₂ • χ₂) {x : S}
    (hx1 : k x = 2) (hx2 : k (x * x) = 3) (hx3 : k (x * x * x) = 4)
    (hx4 : k (x * x * x * x) = 5) : False := by
  let r₁ : ℂ := χ₁ x
  let r₂ : ℂ := χ₂ x
  have h1 : a₁ * r₁ + a₂ * r₂ = 2 := by
    rw [hk] at hx1
    simpa [r₁, r₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hx1
  have h2 : a₁ * r₁ ^ 2 + a₂ * r₂ ^ 2 = 3 := by
    rw [hk] at hx2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      isMultiplicative_iff.1 hχ₁ x x, isMultiplicative_iff.1 hχ₂ x x] at hx2
    linear_combination hx2
  have h3 : a₁ * r₁ ^ 3 + a₂ * r₂ ^ 3 = 4 := by
    rw [hk] at hx3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      isMultiplicative_iff.1 hχ₁ (x * x) x, isMultiplicative_iff.1 hχ₁ x x,
      isMultiplicative_iff.1 hχ₂ (x * x) x, isMultiplicative_iff.1 hχ₂ x x] at hx3
    linear_combination hx3
  have h4 : a₁ * r₁ ^ 4 + a₂ * r₂ ^ 4 = 5 := by
    rw [hk] at hx4
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      isMultiplicative_iff.1 hχ₁ (x * x * x) x, isMultiplicative_iff.1 hχ₁ (x * x) x,
      isMultiplicative_iff.1 hχ₁ x x, isMultiplicative_iff.1 hχ₂ (x * x * x) x,
      isMultiplicative_iff.1 hχ₂ (x * x) x, isMultiplicative_iff.1 hχ₂ x x] at hx4
    linear_combination hx4
  have heq1 : 4 - (r₁ + r₂) * 3 + r₁ * r₂ * 2 = 0 := by
    linear_combination -h3 + (r₁ + r₂) * h2 - (r₁ * r₂) * h1
  have heq2 : 5 - (r₁ + r₂) * 4 + r₁ * r₂ * 3 = 0 := by
    linear_combination -h4 + (r₁ + r₂) * h3 - (r₁ * r₂) * h2
  have hs : r₁ + r₂ = 2 := by linear_combination -3 * heq1 + 2 * heq2
  have hp : r₁ * r₂ = 1 := by linear_combination -4 * heq1 + 3 * heq2
  have hr1_sq : (r₁ - 1) ^ 2 = 0 := by linear_combination r₁ * hs - hp
  have hr2_sq : (r₂ - 1) ^ 2 = 0 := by linear_combination r₂ * hs - hp
  have hr1 : r₁ = 1 := sub_eq_zero.1 (sq_eq_zero_iff.1 hr1_sq)
  have hr2 : r₂ = 1 := sub_eq_zero.1 (sq_eq_zero_iff.1 hr2_sq)
  rw [hr1, hr2] at h1 h2
  exact one_ne_zero (by linear_combination h1 - h2 : (1 : ℂ) = 0)

private lemma natGeTwoOddChar_add_sineFn_one_powers_five :
    let x₅ : ↥natGeTwo := ⟨5, mem_natGeTwo_iff.2 (by decide)⟩
    (natGeTwoOddChar + natGeTwoSineFn 1) x₅ = 2 ∧
    (natGeTwoOddChar + natGeTwoSineFn 1) (x₅ * x₅) = 3 ∧
    (natGeTwoOddChar + natGeTwoSineFn 1) (x₅ * x₅ * x₅) = 4 ∧
    (natGeTwoOddChar + natGeTwoSineFn 1) (x₅ * x₅ * x₅ * x₅) = 5 := by
  intro x₅
  have hx₅_mem : x₅ ∈ natGeTwoOddCharHom.nonNullSubsemigroup := by
    rw [MulHom.mem_nonNullSubsemigroup_iff, natGeTwoOddCharHom_apply,
      natGeTwoOddChar_of_not_dvd (by decide)]
    exact one_ne_zero
  let u₁ : ↥natGeTwoOddCharHom.nonNullSubsemigroup := ⟨x₅, hx₅_mem⟩
  let u₂ := u₁ * u₁
  let u₃ := u₂ * u₁
  let u₄ := u₃ * u₁
  have hval : ∀ u : ↥natGeTwoOddCharHom.nonNullSubsemigroup,
      (natGeTwoOddChar + natGeTwoSineFn 1) u.1 = 1 + natGeTwoFiveVal u := by
    intro u
    have hu_not_dvd : ¬ 2 ∣ u.1.1 := by
      have hu : u.1 ∉ natGeTwoOddCharHom.nullIdeal := u.2
      rwa [nullIdeal_natGeTwoOddChar, Set.mem_ofPred_eq] at hu
    simp only [Pi.add_apply, natGeTwoOddChar_of_not_dvd hu_not_dvd,
      natGeTwoSineFn_of_not_dvd_two 1 hu_not_dvd, natGeTwoFiveVal_apply]
  have hf1 : natGeTwoFiveVal u₁ = 1 := by
    rw [natGeTwoFiveVal_apply]
    change (Nat.factorization 5 5 : ℂ) = 1
    rw [Nat.Prime.factorization_self Nat.prime_five, Nat.cast_one]
  have hf2 : natGeTwoFiveVal u₂ = 2 := by
    rw [isAdditive_natGeTwoFiveVal u₁ u₁, hf1]
    norm_num
  have hf3 : natGeTwoFiveVal u₃ = 3 := by
    rw [isAdditive_natGeTwoFiveVal u₂ u₁, hf2, hf1]
    norm_num
  have hf4 : natGeTwoFiveVal u₄ = 4 := by
    rw [isAdditive_natGeTwoFiveVal u₃ u₁, hf3, hf1]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (natGeTwoOddChar + natGeTwoSineFn 1) u₁.1 = 2
    rw [hval u₁, hf1]; norm_num
  · change (natGeTwoOddChar + natGeTwoSineFn 1) u₂.1 = 3
    rw [hval u₂, hf2]; norm_num
  · change (natGeTwoOddChar + natGeTwoSineFn 1) u₃.1 = 4
    rw [hval u₃, hf3]; norm_num
  · change (natGeTwoOddChar + natGeTwoSineFn 1) u₄.1 = 5
    rw [hval u₄, hf4]; norm_num

private lemma not_natGeTwoSineFn_combo_two_isMultiplicative {χ₁ χ₂ : ↥natGeTwo → ℂ}
    {a₁ a₂ : ℂ} (hχ₁ : IsMultiplicative χ₁) (hχ₂ : IsMultiplicative χ₂)
    (hk : natGeTwoOddChar + natGeTwoSineFn 1 = a₁ • χ₁ + a₂ • χ₂) : False := by
  obtain ⟨h1, h2, h3, h4⟩ := natGeTwoOddChar_add_sineFn_one_powers_five
  exact not_combo_two_isMultiplicative_of_eval_two_three_four_five hχ₁ hχ₂ hk h1 h2 h3 h4

private lemma not_ebanks_family_four_five_six_eight_of_not_combo {α : ℂ} {g f : ↥natGeTwo → ℂ}
    (hnot : ∀ (χ₁ χ₂ : ↥natGeTwo → ℂ) (a₁ a₂ : ℂ),
      IsMultiplicative χ₁ → IsMultiplicative χ₂ → g = a₁ • χ₁ + a₂ • χ₂ → False) :
    ¬ ((∃ (q c : ℂ) (χ : ↥natGeTwo → ℂ), IsMultiplicative χ ∧ χ ≠ 0 ∧
          IsInvEven (MulEquiv.refl ↥natGeTwo) χ ∧ c ^ 2 = 1 + q ^ 2 - α ^ 2 ∧
          f = ((q + α) / 2) • χ ∧ g = ((1 + c) / 2) • χ) ∨
        (∃ (q c : ℂ) (χ₁ χ₂ : ↥natGeTwo → ℂ), IsMultiplicative χ₁ ∧ IsMultiplicative χ₂ ∧
          χ₁ ≠ 0 ∧ χ₂ ≠ 0 ∧ χ₁ ≠ χ₂ ∧ IsInvEven (MulEquiv.refl ↥natGeTwo) χ₁ ∧
          IsInvEven (MulEquiv.refl ↥natGeTwo) χ₂ ∧ q ≠ α ∧ q ≠ -α ∧
          c ^ 2 = 1 + q ^ 2 - α ^ 2 ∧
          f = α • ((χ₁ + χ₂) / 2) + q • ((χ₁ - χ₂) / 2) ∧
          g = (χ₁ + χ₂) / 2 + c • ((χ₁ - χ₂) / 2)) ∨
        (α ≠ 0 ∧ ∃ χ₁ χ₂ : ↥natGeTwo → ℂ, IsMultiplicative χ₁ ∧ IsMultiplicative χ₂ ∧
          χ₁ ≠ 0 ∧ χ₂ ≠ 0 ∧ χ₁ ≠ χ₂ ∧ IsInvEven (MulEquiv.refl ↥natGeTwo) χ₁ ∧
          IsInvEven (MulEquiv.refl ↥natGeTwo) χ₂ ∧ f = α • χ₁ ∧ g = χ₂) ∨
        (α ≠ 1 ∧ α ≠ -1 ∧ ∃ χ : ↥natGeTwo → ℂ, IsMultiplicative χ ∧
          χ ≠ invDual (MulEquiv.refl ↥natGeTwo) χ ∧
          f = ((1 + α) / 2) • χ - ((1 - α) / 2) • invDual (MulEquiv.refl ↥natGeTwo) χ ∧
          g = ((1 + α) / 2) • χ + ((1 - α) / 2) • invDual (MulEquiv.refl ↥natGeTwo) χ)) := by
  rintro (⟨_, c, χ, hχ, _, _, _, _, hg⟩ | ⟨_, c, χ₁, χ₂, hχ₁, hχ₂, _, _, _, _, _, _, _, _, _, hg⟩ |
    ⟨_, _, χ₂, _, hχ₂, _, _, _, _, _, _, hg⟩ | ⟨_, _, χ, _, hne, _, _⟩)
  · refine hnot χ χ ((1 + c) / 2) 0 hχ hχ ?_
    rw [zero_smul, add_zero]
    exact hg
  · refine hnot χ₁ χ₂ ((1 + c) / 2) ((1 - c) / 2) hχ₁ hχ₂ ?_
    rw [hg]
    ext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.div_apply, Pi.ofNat_apply,
      smul_eq_mul]
    ring
  · refine hnot χ₂ χ₂ 1 0 hχ₂ hχ₂ ?_
    rw [one_smul, zero_smul, add_zero]
    exact hg
  · exact hne (by ext x; simp)

/-- For every `α ≠ 1`, the pair `(natGeTwoPrimeTwoInd, natGeTwoPrimeTwoInd)` solves
`IsGenCosineLaw (MulEquiv.refl ↥natGeTwo) α` via the second family of
`isGenCosineLaw_iff_ebanks` while belonging to none of the remaining seven families. -/
theorem natGeTwoPrimeTwoInd_self_not_other_ebanks_families {α : ℂ} (hα : α ≠ 1) :
    IsGenCosineLaw (MulEquiv.refl ↥natGeTwo) α natGeTwoPrimeTwoInd natGeTwoPrimeTwoInd ∧
    ¬ (((α = 1 ∨ α = -1) ∧ natGeTwoPrimeTwoInd ≠ 0 ∧
          natGeTwoPrimeTwoInd = α • natGeTwoPrimeTwoInd) ∨
        (α ≠ -1 ∧ natGeTwoPrimeTwoInd = -natGeTwoPrimeTwoInd ∧ natGeTwoPrimeTwoInd ≠ 0 ∧
          ∀ z ∈ sqSet (Set.univ : Set ↥natGeTwo), natGeTwoPrimeTwoInd z = 0) ∨
        (∃ (q c : ℂ) (χ : ↥natGeTwo → ℂ), IsMultiplicative χ ∧ χ ≠ 0 ∧
          IsInvEven (MulEquiv.refl ↥natGeTwo) χ ∧ c ^ 2 = 1 + q ^ 2 - α ^ 2 ∧
          natGeTwoPrimeTwoInd = ((q + α) / 2) • χ ∧ natGeTwoPrimeTwoInd = ((1 + c) / 2) • χ) ∨
        (∃ (q c : ℂ) (χ₁ χ₂ : ↥natGeTwo → ℂ), IsMultiplicative χ₁ ∧ IsMultiplicative χ₂ ∧
          χ₁ ≠ 0 ∧ χ₂ ≠ 0 ∧ χ₁ ≠ χ₂ ∧ IsInvEven (MulEquiv.refl ↥natGeTwo) χ₁ ∧
          IsInvEven (MulEquiv.refl ↥natGeTwo) χ₂ ∧ q ≠ α ∧ q ≠ -α ∧
          c ^ 2 = 1 + q ^ 2 - α ^ 2 ∧
          natGeTwoPrimeTwoInd = α • ((χ₁ + χ₂) / 2) + q • ((χ₁ - χ₂) / 2) ∧
          natGeTwoPrimeTwoInd = (χ₁ + χ₂) / 2 + c • ((χ₁ - χ₂) / 2)) ∨
        (α ≠ 0 ∧ ∃ χ₁ χ₂ : ↥natGeTwo → ℂ, IsMultiplicative χ₁ ∧ IsMultiplicative χ₂ ∧
          χ₁ ≠ 0 ∧ χ₂ ≠ 0 ∧ χ₁ ≠ χ₂ ∧ IsInvEven (MulEquiv.refl ↥natGeTwo) χ₁ ∧
          IsInvEven (MulEquiv.refl ↥natGeTwo) χ₂ ∧
          natGeTwoPrimeTwoInd = α • χ₁ ∧ natGeTwoPrimeTwoInd = χ₂) ∨
        (∃ (χ : ↥natGeTwo →ₙ* ℂ) (h : ↥natGeTwo → ℂ)
            (hχ_even : χ.comp (MulEquiv.refl ↥natGeTwo).toMulHom = χ),
          (χ : ↥natGeTwo → ℂ) ≠ 0 ∧
          (∃ (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
            h = χ.idealLayerExt A ρ ∧ IsAdditive A ∧
            (∀ u : ↥χ.nonNullSubsemigroup,
              A (χ.nonNullEquiv (MulEquiv.refl ↥natGeTwo) hχ_even u) = A u) ∧
            (∀ p : ↥χ.primeLayer,
              ρ (χ.primeLayerEquiv (MulEquiv.refl ↥natGeTwo) hχ_even p) = ρ p) ∧
            χ.IsPrimeLayerMultiplier ρ ∧
            (∀ x ∈ χ.nullIdeal \ χ.primeLayer, ∀ y ∉ χ.nullIdeal,
              h (x * y) = 0 ∧ h (y * x) = 0)) ∧
          natGeTwoPrimeTwoInd = α • (χ : ↥natGeTwo → ℂ) + h ∧
          (natGeTwoPrimeTwoInd = (χ : ↥natGeTwo → ℂ) + h ∨
            natGeTwoPrimeTwoInd = (χ : ↥natGeTwo → ℂ) - h)) ∨
        (α ≠ 1 ∧ α ≠ -1 ∧ ∃ χ : ↥natGeTwo → ℂ, IsMultiplicative χ ∧
          χ ≠ invDual (MulEquiv.refl ↥natGeTwo) χ ∧
          natGeTwoPrimeTwoInd =
            ((1 + α) / 2) • χ - ((1 - α) / 2) • invDual (MulEquiv.refl ↥natGeTwo) χ ∧
          natGeTwoPrimeTwoInd =
            ((1 + α) / 2) • χ + ((1 - α) / 2) • invDual (MulEquiv.refl ↥natGeTwo) χ)) := by
  refine ⟨isGenCosineLaw_natGeTwoPrimeTwoInd_self α, ?_⟩
  let x₂ : ↥natGeTwo := ⟨2, mem_natGeTwo_iff.2 (by decide)⟩
  have hnot4568 := not_ebanks_family_four_five_six_eight_of_not_combo
    (α := α) (g := natGeTwoPrimeTwoInd) (f := natGeTwoPrimeTwoInd)
    fun _ _ _ _ hχ₁ hχ₂ hk ↦ not_natGeTwoPrimeTwoInd_combo_two_isMultiplicative hχ₁ hχ₂ hk
  rintro (⟨hα1, _, heq⟩ | ⟨_, heq, _, _⟩ | h4 | h5 | h6 |
    ⟨χ, h, _, hχ0, _, hf_eq, hg_cases⟩ | h8)
  · rcases hα1 with rfl | rfl
    · exact hα rfl
    · have h2 := congrFun heq x₂
      simp only [Pi.smul_apply, smul_eq_mul, natGeTwoPrimeTwoInd_of_eq_two (x := x₂) rfl] at h2
      norm_num at h2
  · have h2 := congrFun heq x₂
    simp only [Pi.neg_apply, natGeTwoPrimeTwoInd_of_eq_two (x := x₂) rfl] at h2
    norm_num at h2
  · exact hnot4568 (Or.inl h4)
  · exact hnot4568 (Or.inr (Or.inl h5))
  · exact hnot4568 (Or.inr (Or.inr (Or.inl h6)))
  · rcases hg_cases with hg_add | hg_sub
    · apply hχ0
      ext x
      have hx1 := congrFun hf_eq x
      have hx2 := congrFun hg_add x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx1 hx2 ⊢
      have hsub : (α - 1) * χ x = 0 := by linear_combination hx2 - hx1
      exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hα)
    · refine not_natGeTwoPrimeTwoInd_combo_two_isMultiplicative
        (isMultiplicative_mulHom χ) (isMultiplicative_mulHom χ)
        (a₁ := (α + 1) / 2) (a₂ := 0) ?_
      ext x
      have hx1 := congrFun hf_eq x
      have hx2 := congrFun hg_sub x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx2 ⊢
      linear_combination (hx1 + hx2) / 2
  · exact hnot4568 (Or.inr (Or.inr (Or.inr h8)))

/-- For every `α ≠ -1`, the pair `(natGeTwoPrimeTwoInd, -natGeTwoPrimeTwoInd)` solves
`IsGenCosineLaw (MulEquiv.refl ↥natGeTwo) α` via the third family of
`isGenCosineLaw_iff_ebanks` while belonging to none of the remaining seven families. -/
theorem natGeTwoPrimeTwoInd_neg_not_other_ebanks_families {α : ℂ} (hα : α ≠ -1) :
    IsGenCosineLaw (MulEquiv.refl ↥natGeTwo) α natGeTwoPrimeTwoInd (-natGeTwoPrimeTwoInd) ∧
    ¬ (((α = 1 ∨ α = -1) ∧ -natGeTwoPrimeTwoInd ≠ 0 ∧
          natGeTwoPrimeTwoInd = α • -natGeTwoPrimeTwoInd) ∨
        (α ≠ 1 ∧ -natGeTwoPrimeTwoInd = natGeTwoPrimeTwoInd ∧ natGeTwoPrimeTwoInd ≠ 0 ∧
          ∀ z ∈ sqSet (Set.univ : Set ↥natGeTwo), natGeTwoPrimeTwoInd z = 0) ∨
        (∃ (q c : ℂ) (χ : ↥natGeTwo → ℂ), IsMultiplicative χ ∧ χ ≠ 0 ∧
          IsInvEven (MulEquiv.refl ↥natGeTwo) χ ∧ c ^ 2 = 1 + q ^ 2 - α ^ 2 ∧
          -natGeTwoPrimeTwoInd = ((q + α) / 2) • χ ∧ natGeTwoPrimeTwoInd = ((1 + c) / 2) • χ) ∨
        (∃ (q c : ℂ) (χ₁ χ₂ : ↥natGeTwo → ℂ), IsMultiplicative χ₁ ∧ IsMultiplicative χ₂ ∧
          χ₁ ≠ 0 ∧ χ₂ ≠ 0 ∧ χ₁ ≠ χ₂ ∧ IsInvEven (MulEquiv.refl ↥natGeTwo) χ₁ ∧
          IsInvEven (MulEquiv.refl ↥natGeTwo) χ₂ ∧ q ≠ α ∧ q ≠ -α ∧
          c ^ 2 = 1 + q ^ 2 - α ^ 2 ∧
          -natGeTwoPrimeTwoInd = α • ((χ₁ + χ₂) / 2) + q • ((χ₁ - χ₂) / 2) ∧
          natGeTwoPrimeTwoInd = (χ₁ + χ₂) / 2 + c • ((χ₁ - χ₂) / 2)) ∨
        (α ≠ 0 ∧ ∃ χ₁ χ₂ : ↥natGeTwo → ℂ, IsMultiplicative χ₁ ∧ IsMultiplicative χ₂ ∧
          χ₁ ≠ 0 ∧ χ₂ ≠ 0 ∧ χ₁ ≠ χ₂ ∧ IsInvEven (MulEquiv.refl ↥natGeTwo) χ₁ ∧
          IsInvEven (MulEquiv.refl ↥natGeTwo) χ₂ ∧
          -natGeTwoPrimeTwoInd = α • χ₁ ∧ natGeTwoPrimeTwoInd = χ₂) ∨
        (∃ (χ : ↥natGeTwo →ₙ* ℂ) (h : ↥natGeTwo → ℂ)
            (hχ_even : χ.comp (MulEquiv.refl ↥natGeTwo).toMulHom = χ),
          (χ : ↥natGeTwo → ℂ) ≠ 0 ∧
          (∃ (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
            h = χ.idealLayerExt A ρ ∧ IsAdditive A ∧
            (∀ u : ↥χ.nonNullSubsemigroup,
              A (χ.nonNullEquiv (MulEquiv.refl ↥natGeTwo) hχ_even u) = A u) ∧
            (∀ p : ↥χ.primeLayer,
              ρ (χ.primeLayerEquiv (MulEquiv.refl ↥natGeTwo) hχ_even p) = ρ p) ∧
            χ.IsPrimeLayerMultiplier ρ ∧
            (∀ x ∈ χ.nullIdeal \ χ.primeLayer, ∀ y ∉ χ.nullIdeal,
              h (x * y) = 0 ∧ h (y * x) = 0)) ∧
          -natGeTwoPrimeTwoInd = α • (χ : ↥natGeTwo → ℂ) + h ∧
          (natGeTwoPrimeTwoInd = (χ : ↥natGeTwo → ℂ) + h ∨
            natGeTwoPrimeTwoInd = (χ : ↥natGeTwo → ℂ) - h)) ∨
        (α ≠ 1 ∧ α ≠ -1 ∧ ∃ χ : ↥natGeTwo → ℂ, IsMultiplicative χ ∧
          χ ≠ invDual (MulEquiv.refl ↥natGeTwo) χ ∧
          -natGeTwoPrimeTwoInd =
            ((1 + α) / 2) • χ - ((1 - α) / 2) • invDual (MulEquiv.refl ↥natGeTwo) χ ∧
          natGeTwoPrimeTwoInd =
            ((1 + α) / 2) • χ + ((1 - α) / 2) • invDual (MulEquiv.refl ↥natGeTwo) χ)) := by
  refine ⟨isGenCosineLaw_natGeTwoPrimeTwoInd_neg α, ?_⟩
  let x₂ : ↥natGeTwo := ⟨2, mem_natGeTwo_iff.2 (by decide)⟩
  have hnot4568 := not_ebanks_family_four_five_six_eight_of_not_combo
    (α := α) (g := natGeTwoPrimeTwoInd) (f := -natGeTwoPrimeTwoInd)
    fun _ _ _ _ hχ₁ hχ₂ hk ↦ not_natGeTwoPrimeTwoInd_combo_two_isMultiplicative hχ₁ hχ₂ hk
  rintro (⟨hα1, _, heq⟩ | ⟨_, heq, _, _⟩ | h4 | h5 | h6 |
    ⟨χ, h, _, hχ0, _, hf_eq, hg_cases⟩ | h8)
  · rcases hα1 with rfl | rfl
    · have h2 := congrFun heq x₂
      simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
        natGeTwoPrimeTwoInd_of_eq_two (x := x₂) rfl] at h2
      norm_num at h2
    · exact hα rfl
  · have h2 := congrFun heq x₂
    simp only [Pi.neg_apply, natGeTwoPrimeTwoInd_of_eq_two (x := x₂) rfl] at h2
    norm_num at h2
  · exact hnot4568 (Or.inl h4)
  · exact hnot4568 (Or.inr (Or.inl h5))
  · exact hnot4568 (Or.inr (Or.inr (Or.inl h6)))
  · rcases hg_cases with hg_add | hg_sub
    · refine not_natGeTwoPrimeTwoInd_combo_two_isMultiplicative
        (isMultiplicative_mulHom χ) (isMultiplicative_mulHom χ)
        (a₁ := -(α - 1) / 2) (a₂ := 0) ?_
      ext x
      have hx1 := congrFun hf_eq x
      have hx2 := congrFun hg_add x
      simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx2 ⊢
      linear_combination -(hx1 - hx2) / 2
    · apply hχ0
      ext x
      have hx1 := congrFun hf_eq x
      have hx2 := congrFun hg_sub x
      simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hx1 hx2 ⊢
      have hsum : (α + 1) * χ x = 0 := by linear_combination -(hx1 + hx2)
      have hα1_ne : α + 1 ≠ 0 := fun h0 ↦ hα (by linear_combination h0)
      exact (mul_eq_zero.1 hsum).resolve_left hα1_ne
  · exact hnot4568 (Or.inr (Or.inr (Or.inr h8)))

/-- For every `α ≠ 1`, the pair `(natGeTwoOddChar + natGeTwoSineFn 1,
α • natGeTwoOddChar + natGeTwoSineFn 1)` solves `IsGenCosineLaw (MulEquiv.refl ↥natGeTwo) α` via
the seventh family of `isGenCosineLaw_iff_ebanks` while belonging to none of the remaining seven
families. -/
theorem natGeTwoSineFn_one_not_other_ebanks_families {α : ℂ} (hα : α ≠ 1) :
    IsGenCosineLaw (MulEquiv.refl ↥natGeTwo) α
      (natGeTwoOddChar + natGeTwoSineFn 1) (α • natGeTwoOddChar + natGeTwoSineFn 1) ∧
    ¬ (((α = 1 ∨ α = -1) ∧ α • natGeTwoOddChar + natGeTwoSineFn 1 ≠ 0 ∧
          natGeTwoOddChar + natGeTwoSineFn 1 = α • (α • natGeTwoOddChar + natGeTwoSineFn 1)) ∨
        (α ≠ 1 ∧ α • natGeTwoOddChar + natGeTwoSineFn 1 = natGeTwoOddChar + natGeTwoSineFn 1 ∧
          natGeTwoOddChar + natGeTwoSineFn 1 ≠ 0 ∧
          ∀ z ∈ sqSet (Set.univ : Set ↥natGeTwo), (natGeTwoOddChar + natGeTwoSineFn 1) z = 0) ∨
        (α ≠ -1 ∧ α • natGeTwoOddChar + natGeTwoSineFn 1 = -(natGeTwoOddChar + natGeTwoSineFn 1) ∧
          natGeTwoOddChar + natGeTwoSineFn 1 ≠ 0 ∧
          ∀ z ∈ sqSet (Set.univ : Set ↥natGeTwo), (natGeTwoOddChar + natGeTwoSineFn 1) z = 0) ∨
        (∃ (q c : ℂ) (χ : ↥natGeTwo → ℂ), IsMultiplicative χ ∧ χ ≠ 0 ∧
          IsInvEven (MulEquiv.refl ↥natGeTwo) χ ∧ c ^ 2 = 1 + q ^ 2 - α ^ 2 ∧
          α • natGeTwoOddChar + natGeTwoSineFn 1 = ((q + α) / 2) • χ ∧
          natGeTwoOddChar + natGeTwoSineFn 1 = ((1 + c) / 2) • χ) ∨
        (∃ (q c : ℂ) (χ₁ χ₂ : ↥natGeTwo → ℂ), IsMultiplicative χ₁ ∧ IsMultiplicative χ₂ ∧
          χ₁ ≠ 0 ∧ χ₂ ≠ 0 ∧ χ₁ ≠ χ₂ ∧ IsInvEven (MulEquiv.refl ↥natGeTwo) χ₁ ∧
          IsInvEven (MulEquiv.refl ↥natGeTwo) χ₂ ∧ q ≠ α ∧ q ≠ -α ∧
          c ^ 2 = 1 + q ^ 2 - α ^ 2 ∧
          α • natGeTwoOddChar + natGeTwoSineFn 1 =
            α • ((χ₁ + χ₂) / 2) + q • ((χ₁ - χ₂) / 2) ∧
          natGeTwoOddChar + natGeTwoSineFn 1 =
            (χ₁ + χ₂) / 2 + c • ((χ₁ - χ₂) / 2)) ∨
        (α ≠ 0 ∧ ∃ χ₁ χ₂ : ↥natGeTwo → ℂ, IsMultiplicative χ₁ ∧ IsMultiplicative χ₂ ∧
          χ₁ ≠ 0 ∧ χ₂ ≠ 0 ∧ χ₁ ≠ χ₂ ∧ IsInvEven (MulEquiv.refl ↥natGeTwo) χ₁ ∧
          IsInvEven (MulEquiv.refl ↥natGeTwo) χ₂ ∧
          α • natGeTwoOddChar + natGeTwoSineFn 1 = α • χ₁ ∧
          natGeTwoOddChar + natGeTwoSineFn 1 = χ₂) ∨
        (α ≠ 1 ∧ α ≠ -1 ∧ ∃ χ : ↥natGeTwo → ℂ, IsMultiplicative χ ∧
          χ ≠ invDual (MulEquiv.refl ↥natGeTwo) χ ∧
          α • natGeTwoOddChar + natGeTwoSineFn 1 =
            ((1 + α) / 2) • χ - ((1 - α) / 2) • invDual (MulEquiv.refl ↥natGeTwo) χ ∧
          natGeTwoOddChar + natGeTwoSineFn 1 =
            ((1 + α) / 2) • χ + ((1 - α) / 2) • invDual (MulEquiv.refl ↥natGeTwo) χ)) := by
  refine ⟨isGenCosineLaw_natGeTwo_add α 1, ?_⟩
  let x₂ : ↥natGeTwo := ⟨2, mem_natGeTwo_iff.2 (by decide)⟩
  let x₃ : ↥natGeTwo := ⟨3, mem_natGeTwo_iff.2 (by decide)⟩
  have hnot4568 := not_ebanks_family_four_five_six_eight_of_not_combo
    (α := α) (g := natGeTwoOddChar + natGeTwoSineFn 1)
    (f := α • natGeTwoOddChar + natGeTwoSineFn 1)
    fun _ _ _ _ hχ₁ hχ₂ hk ↦ not_natGeTwoSineFn_combo_two_isMultiplicative hχ₁ hχ₂ hk
  have hg9 : (natGeTwoOddChar + natGeTwoSineFn 1) (x₃ * x₃) ≠ 0 := by
    have hnot2 : ¬ 2 ∣ (x₃ * x₃).1 := by decide
    have hf9 : Nat.factorization 9 5 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    simp only [Pi.add_apply, natGeTwoOddChar_of_not_dvd hnot2,
      natGeTwoSineFn_of_not_dvd_two 1 hnot2]
    change (1 : ℂ) + (Nat.factorization 9 5 : ℂ) ≠ 0
    rw [hf9, Nat.cast_zero, add_zero]
    exact one_ne_zero
  rintro (⟨hα1, _, heq⟩ | ⟨_, _, _, hsq⟩ | ⟨_, _, _, hsq⟩ | h4 | h5 | h6 | h8)
  · rcases hα1 with rfl | rfl
    · exact hα rfl
    · have h2 := congrFun heq x₂
      have h2_two : 2 ∣ x₂.1 := dvd_refl 2
      have h2_four : ¬ 4 ∣ x₂.1 := by decide
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, natGeTwoOddChar_of_dvd h2_two,
        natGeTwoSineFn_of_dvd_two_of_not_dvd_four 1 h2_two h2_four] at h2
      norm_num at h2
  · exact hg9 (hsq _ (mul_mem_sqSet_univ x₃ x₃))
  · exact hg9 (hsq _ (mul_mem_sqSet_univ x₃ x₃))
  · exact hnot4568 (Or.inl h4)
  · exact hnot4568 (Or.inr (Or.inl h5))
  · exact hnot4568 (Or.inr (Or.inr (Or.inl h6)))
  · exact hnot4568 (Or.inr (Or.inr (Or.inr h8)))

end SemigroupStructureAndNonRedundancy

end Papers.arxiv_2210_08133
