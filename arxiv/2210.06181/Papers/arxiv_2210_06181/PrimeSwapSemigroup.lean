module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Aserrar and Elhoucien Elqorachi,
   "Five trigonometric addition laws on semigroups", arXiv:2210.06181 (v1),
   https://arxiv.org/abs/2210.06181. Original paper copyright (c) 2022 Youssef Aserrar and
   Elhoucien Elqorachi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.Data.Nat.Factorization.Basic
public import Papers.arxiv_2210_06181.Defs

/-!
# Prime-Swap Example: Semigroup, Involution, and Prime Layer (`arXiv:2210.06181v1`)

Formalization of the carrier `geTwoSubsemigroup = {n : ℕ | 2 ≤ n}`, the prime-swapping involutive
automorphism `swapEquiv` exchanging distinct primes `p` and `q`, the prime-pair ideal
`primePairIdeal`, indicator character `indicatorChar`, non-generation by squares, and prime-layer
characterizations `primeLayer_indicatorChar` and `P_χ = I \ I²`
(`primeLayer_indicatorChar_eq_sdiff`) from Section 9, Example 1 of `arXiv:2210.06181v1`.

## Main declarations

- `PrimeSwapExample.geTwoSubsemigroup`, `PrimeSwapExample.swapNat`,
  `PrimeSwapExample.swapNat_involutive`, `PrimeSwapExample.swapEquiv`,
  `PrimeSwapExample.swapEquiv_involutive`.
- `PrimeSwapExample.primePairIdeal`, `PrimeSwapExample.indicatorChar`,
  `PrimeSwapExample.indicatorChar_ne_zero`, `PrimeSwapExample.nullIdeal_indicatorChar`,
  `PrimeSwapExample.comp_swapEquiv`, `PrimeSwapExample.sqSet_univ_eq`,
  `PrimeSwapExample.not_generated_by_squares`, `PrimeSwapExample.sqSet_nullIdeal_indicatorChar`,
  `PrimeSwapExample.primeLayer_indicatorChar`,
  `PrimeSwapExample.primeLayer_indicatorChar_eq_sdiff`.

## Source correspondence

Corresponds to Section 9, Example 1 of
`Levi_Civita_with_involutive.tex` (`arXiv:2210.06181v1`).

All declarations in this module live in `namespace Papers.arxiv_2210_06181.PrimeSwapExample`.

## Formalization notes

None in the carrier and prime-layer setup (sharpness notes and counterexamples appear in
`Papers.arxiv_2210_06181.PrimeSwapProfiles` and `Papers.arxiv_2210_06181.PrimeSwapExample`).
-/

@[expose] public section

namespace Papers.arxiv_2210_06181

open Semigroup MulHom

namespace PrimeSwapExample

section SemigroupAndInvolution

/-- Multiplicative subsemigroup `{n : ℕ | 2 ≤ n}` of `ℕ`. -/
def geTwoSubsemigroup : Subsemigroup ℕ where
  carrier := {n : ℕ | 2 ≤ n}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    nlinarith

/-- Underlying carrier set `{n : ℕ | 2 ≤ n}` of `geTwoSubsemigroup`. -/
theorem coe_geTwoSubsemigroup : (geTwoSubsemigroup : Set ℕ) = {n : ℕ | 2 ≤ n} := rfl

@[simp, grind =]
theorem mem_geTwoSubsemigroup_iff {n : ℕ} : n ∈ geTwoSubsemigroup ↔ 2 ≤ n := Iff.rfl

/-- Every element of `geTwoSubsemigroup` is nonzero. -/
theorem val_ne_zero (x : ↥geTwoSubsemigroup) : x.1 ≠ 0 := by
  have hx : 2 ≤ x.1 := x.2
  omega

private lemma finsupp_erase_add (f g : ℕ →₀ ℕ) (a : ℕ) :
    (f + g).erase a = f.erase a + g.erase a := by
  ext x
  by_cases hx : x = a <;> simp [hx]

/-- Swap the exponents of `p` and `q` in the prime factorization of `n : ℕ` (sending `0` to `0`
and fixing `n` when `p = q`). -/
noncomputable def swapNat (p q n : ℕ) : ℕ :=
  if n = 0 then 0 else if p = q then n else
    p ^ n.factorization q * q ^ n.factorization p *
      ((n.factorization.erase p).erase q).prod (· ^ ·)

/-- Definitional equality for `swapNat`. -/
theorem swapNat_def (p q n : ℕ) :
    swapNat p q n =
      if n = 0 then 0 else if p = q then n else
        p ^ n.factorization q * q ^ n.factorization p *
          ((n.factorization.erase p).erase q).prod (· ^ ·) := rfl

@[simp]
theorem swapNat_zero (p q : ℕ) : swapNat p q 0 = 0 := by
  rw [swapNat_def, ite_eq_left rfl]

@[simp]
theorem swapNat_one (p q : ℕ) : swapNat p q 1 = 1 := by
  rw [swapNat_def, ite_eq_right one_ne_zero]
  by_cases hpq : p = q
  · rw [ite_eq_left hpq]
  · rw [ite_eq_right hpq]; simp

private lemma swapNat_of_ne_zero_of_ne {p q n : ℕ} (hn : n ≠ 0) (hpq : p ≠ q) :
    swapNat p q n =
      p ^ n.factorization q * q ^ n.factorization p *
        ((n.factorization.erase p).erase q).prod (· ^ ·) := by
  rw [swapNat_def, ite_eq_right hn, ite_eq_right hpq]

/-- `swapNat p q` preserves multiplication on `ℕ`. -/
theorem swapNat_mul (p q a b : ℕ) : swapNat p q (a * b) = swapNat p q a * swapNat p q b := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  by_cases hpq : p = q
  · simp [swapNat_def, ha, hb, hab, hpq]
  rw [swapNat_of_ne_zero_of_ne hab hpq, swapNat_of_ne_zero_of_ne ha hpq,
    swapNat_of_ne_zero_of_ne hb hpq, Nat.factorization_mul ha hb,
    finsupp_erase_add, finsupp_erase_add,
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ ↦ pow_add _)]
  simp only [Finsupp.add_apply, pow_add]
  ring

private lemma prod_erase_erase_ne_zero (p q n : ℕ) :
    ((n.factorization.erase p).erase q).prod (· ^ ·) ≠ 0 := by
  refine Finsupp.prod_ne_zero_iff.mpr fun r hr ↦ ?_
  rw [Finsupp.support_erase, Finsupp.support_erase] at hr
  have hr_supp : r ∈ n.factorization.support :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hr_supp).ne_zero

private lemma factorization_prod_erase_erase (p q n : ℕ) :
    (((n.factorization.erase p).erase q).prod (· ^ ·)).factorization =
      (n.factorization.erase p).erase q := by
  refine Nat.factorization_prod_pow_eq_self fun r hr ↦ ?_
  rw [Finsupp.support_erase, Finsupp.support_erase] at hr
  exact Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))

private lemma swapNat_ne_zero {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hn : n ≠ 0) :
    swapNat p q n ≠ 0 := by
  by_cases hpq : p = q
  · rwa [swapNat_def, ite_eq_right hn, ite_eq_left hpq]
  rw [swapNat_of_ne_zero_of_ne hn hpq]
  exact mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero))
    (prod_erase_erase_ne_zero p q n)

/-- Prime factorization of `swapNat p q n` for primes `p ≠ q` and `n ≠ 0`. -/
theorem factorization_swapNat {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hn : n ≠ 0) :
    (swapNat p q n).factorization =
      Finsupp.single p (n.factorization q) + Finsupp.single q (n.factorization p) +
        (n.factorization.erase p).erase q := by
  rw [swapNat_of_ne_zero_of_ne hn hpq]
  have hp_pow : p ^ n.factorization q ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hq_pow : q ^ n.factorization p ≠ 0 := pow_ne_zero _ hq.ne_zero
  have hm : ((n.factorization.erase p).erase q).prod (· ^ ·) ≠ 0 := prod_erase_erase_ne_zero p q n
  rw [Nat.factorization_mul (mul_ne_zero hp_pow hq_pow) hm,
    Nat.factorization_mul hp_pow hq_pow,
    hp.factorization_pow, hq.factorization_pow, factorization_prod_erase_erase]

/-- The multiplicity of `p` in `swapNat p q n` equals the multiplicity of `q` in `n`. -/
theorem factorization_swapNat_left {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (swapNat p q n).factorization p = n.factorization q := by
  by_cases hn : n = 0
  · subst hn; simp
  rw [factorization_swapNat hp hq hpq hn]
  simp [hpq]

/-- The multiplicity of `q` in `swapNat p q n` equals the multiplicity of `p` in `n`. -/
theorem factorization_swapNat_right {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (swapNat p q n).factorization q = n.factorization p := by
  by_cases hn : n = 0
  · subst hn; simp
  rw [factorization_swapNat hp hq hpq hn]
  simp [hpq]

/-- `swapNat p q n` preserves exponents of primes `r ∉ {p, q}`. -/
theorem factorization_swapNat_of_ne {p q n r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hrp : r ≠ p) (hrq : r ≠ q) :
    (swapNat p q n).factorization r = n.factorization r := by
  by_cases hn : n = 0
  · subst hn; simp
  rw [factorization_swapNat hp hq hpq hn]
  simp [hrp, hrq]

/-- `swapNat p q` is an involution on `ℕ` when `p, q` are distinct primes. -/
theorem swapNat_involutive {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (n : ℕ) :
    swapNat p q (swapNat p q n) = n := by
  by_cases hn : n = 0
  · subst hn; simp
  have hsn : swapNat p q n ≠ 0 := swapNat_ne_zero hp hq hn
  have hssn : swapNat p q (swapNat p q n) ≠ 0 := swapNat_ne_zero hp hq hsn
  refine Nat.eq_of_factorization_eq hssn hn fun r ↦ ?_
  by_cases hrp : r = p
  · subst hrp
    rw [factorization_swapNat_left hp hq hpq, factorization_swapNat_right hp hq hpq]
  · by_cases hrq : r = q
    · subst hrq
      rw [factorization_swapNat_right hp hq hpq, factorization_swapNat_left hp hq hpq]
    · rw [factorization_swapNat_of_ne hp hq hpq hrp hrq,
        factorization_swapNat_of_ne hp hq hpq hrp hrq]

/-- `swapNat p q` preserves `{n : ℕ | 2 ≤ n}` when `p, q` are distinct primes. -/
theorem two_le_swapNat {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hn : 2 ≤ n) :
    2 ≤ swapNat p q n := by
  have hn0 : n ≠ 0 := by omega
  have hsn0 : swapNat p q n ≠ 0 := swapNat_ne_zero hp hq hn0
  have hsn1 : swapNat p q n ≠ 1 := by
    intro h1
    have hfac : n.factorization = 0 := by
      ext r
      by_cases hrp : r = p
      · subst hrp
        have h := factorization_swapNat_right hp hq hpq (n := n)
        rw [h1, Nat.factorization_one] at h
        exact h.symm
      · by_cases hrq : r = q
        · subst hrq
          have h := factorization_swapNat_left hp hq hpq (n := n)
          rw [h1, Nat.factorization_one] at h
          exact h.symm
        · have h := factorization_swapNat_of_ne hp hq hpq hrp hrq (n := n)
          rw [h1, Nat.factorization_one] at h
          exact h.symm
    rcases (Nat.factorization_eq_zero_iff' n).mp hfac with rfl | rfl <;> omega
  omega

/-- `swapNat p q n` fixes any `n : ℕ` not divisible by `p` or `q`. -/
theorem swapNat_eq_self_of_not_dvd {p q n : ℕ} (hpn : ¬ p ∣ n) (hqn : ¬ q ∣ n) :
    swapNat p q n = n := by
  have hn0 : n ≠ 0 := fun h0 ↦ hpn (h0 ▸ dvd_zero p)
  by_cases hpq : p = q
  · rw [swapNat_def, ite_eq_right hn0, ite_eq_left hpq]
  have hfp : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpn
  have hfq : n.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqn
  have hep : n.factorization.erase p = n.factorization :=
    Finsupp.erase_of_notMem_support (Finsupp.notMem_support_iff.mpr hfp)
  have heq : n.factorization.erase q = n.factorization :=
    Finsupp.erase_of_notMem_support (Finsupp.notMem_support_iff.mpr hfq)
  rw [swapNat_of_ne_zero_of_ne hn0 hpq, hfp, hfq, hep, heq, pow_zero, pow_zero, one_mul, one_mul,
    Nat.prod_factorization_pow_eq_self hn0]

@[simp]
theorem swapNat_prime_left {p q : ℕ} (hp : p.Prime) (hpq : p ≠ q) :
    swapNat p q p = q := by
  rw [swapNat_of_ne_zero_of_ne hp.ne_zero hpq, hp.factorization]
  simp [hpq.symm]

@[simp]
theorem swapNat_prime_right {p q : ℕ} (hq : q.Prime) (hpq : p ≠ q) :
    swapNat p q q = p := by
  rw [swapNat_of_ne_zero_of_ne hq.ne_zero hpq, hq.factorization]
  simp [hpq]

/-- Involutive semigroup automorphism of `↥geTwoSubsemigroup` exchanging exponents of two
distinct primes `p` and `q`. -/
noncomputable def swapEquiv {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ↥geTwoSubsemigroup ≃* ↥geTwoSubsemigroup where
  toFun x := ⟨swapNat p q x.1, two_le_swapNat hp hq hpq x.2⟩
  invFun x := ⟨swapNat p q x.1, two_le_swapNat hp hq hpq x.2⟩
  left_inv x := Subtype.ext (swapNat_involutive hp hq hpq x.1)
  right_inv x := Subtype.ext (swapNat_involutive hp hq hpq x.1)
  map_mul' x y := Subtype.ext (swapNat_mul p q x.1 y.1)

@[simp]
theorem coe_swapEquiv_apply {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (x : ↥geTwoSubsemigroup) : (swapEquiv hp hq hpq x).1 = swapNat p q x.1 := rfl

@[simp]
theorem swapEquiv_symm {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (swapEquiv hp hq hpq).symm = swapEquiv hp hq hpq := rfl

/-- `swapEquiv hp hq hpq` is an involutive automorphism of `↥geTwoSubsemigroup`. -/
theorem swapEquiv_involutive {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Function.Involutive (swapEquiv hp hq hpq) :=
  fun x ↦ Subtype.ext (swapNat_involutive hp hq hpq x.1)

end SemigroupAndInvolution

section IdealCharacterAndPrimeLayer

/-- The prime-pair ideal `{x : ↥geTwoSubsemigroup | p ∣ x.1 ∨ q ∣ x.1}`. -/
def primePairIdeal (p q : ℕ) : Set ↥geTwoSubsemigroup :=
  {x : ↥geTwoSubsemigroup | p ∣ x.1 ∨ q ∣ x.1}

/-- Definitional equality for `primePairIdeal`. -/
theorem primePairIdeal_def (p q : ℕ) :
    primePairIdeal p q = {x : ↥geTwoSubsemigroup | p ∣ x.1 ∨ q ∣ x.1} := rfl

@[simp, grind =]
theorem mem_primePairIdeal_iff {p q : ℕ} {x : ↥geTwoSubsemigroup} :
    x ∈ primePairIdeal p q ↔ p ∣ x.1 ∨ q ∣ x.1 := Iff.rfl

/-- Primality of `primePairIdeal p q` when `p` and `q` are primes. -/
theorem mul_mem_primePairIdeal_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {x y : ↥geTwoSubsemigroup} :
    x * y ∈ primePairIdeal p q ↔ x ∈ primePairIdeal p q ∨ y ∈ primePairIdeal p q := by
  rw [mem_primePairIdeal_iff, mem_primePairIdeal_iff, mem_primePairIdeal_iff,
    MulMemClass.coe_mul, hp.dvd_mul, hq.dvd_mul]
  tauto

/-- `swapEquiv` preserves membership in `primePairIdeal p q`. -/
theorem swapEquiv_mem_primePairIdeal_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {x : ↥geTwoSubsemigroup} :
    swapEquiv hp hq hpq x ∈ primePairIdeal p q ↔ x ∈ primePairIdeal p q := by
  have hx0 : x.1 ≠ 0 := val_ne_zero x
  have hs0 : swapNat p q x.1 ≠ 0 := val_ne_zero (swapEquiv hp hq hpq x)
  rw [mem_primePairIdeal_iff, coe_swapEquiv_apply, mem_primePairIdeal_iff,
    hp.dvd_iff_one_le_factorization hs0, hq.dvd_iff_one_le_factorization hs0,
    hp.dvd_iff_one_le_factorization hx0, hq.dvd_iff_one_le_factorization hx0,
    factorization_swapNat_left hp hq hpq, factorization_swapNat_right hp hq hpq, or_comm]

/-- Multiplicative indicator character `χ : ↥geTwoSubsemigroup →ₙ* ℂ` equal to `0` on
`primePairIdeal p q` and `1` outside `primePairIdeal p q`. -/
def indicatorChar {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : ↥geTwoSubsemigroup →ₙ* ℂ where
  toFun x := if p ∣ x.1 ∨ q ∣ x.1 then 0 else 1
  map_mul' x y := by
    have hmul : (p ∣ (x * y).1 ∨ q ∣ (x * y).1) ↔
        (p ∣ x.1 ∨ q ∣ x.1) ∨ (p ∣ y.1 ∨ q ∣ y.1) :=
      mul_mem_primePairIdeal_iff hp hq
    by_cases hx : p ∣ x.1 ∨ q ∣ x.1 <;> by_cases hy : p ∣ y.1 ∨ q ∣ y.1
    · have hxy : p ∣ (x * y).1 ∨ q ∣ (x * y).1 := hmul.mpr (Or.inl hx)
      rw [ite_eq_left hxy, ite_eq_left hx, ite_eq_left hy, mul_zero]
    · have hxy : p ∣ (x * y).1 ∨ q ∣ (x * y).1 := hmul.mpr (Or.inl hx)
      rw [ite_eq_left hxy, ite_eq_left hx, ite_eq_right hy, zero_mul]
    · have hxy : p ∣ (x * y).1 ∨ q ∣ (x * y).1 := hmul.mpr (Or.inr hy)
      rw [ite_eq_left hxy, ite_eq_right hx, ite_eq_left hy, mul_zero]
    · have hxy : ¬ (p ∣ (x * y).1 ∨ q ∣ (x * y).1) := fun h ↦
        (hmul.mp h).elim hx hy
      rw [ite_eq_right hxy, ite_eq_right hx, ite_eq_right hy, mul_one]

/-- Definitional equality for `indicatorChar`. -/
theorem indicatorChar_def {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (x : ↥geTwoSubsemigroup) :
    indicatorChar hp hq x = if p ∣ x.1 ∨ q ∣ x.1 then 0 else 1 := rfl

@[simp]
theorem indicatorChar_of_mem {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {x : ↥geTwoSubsemigroup}
    (hx : x ∈ primePairIdeal p q) : indicatorChar hp hq x = 0 := by
  rw [mem_primePairIdeal_iff] at hx
  rw [indicatorChar_def, ite_eq_left hx]

@[simp]
theorem indicatorChar_of_notMem {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {x : ↥geTwoSubsemigroup}
    (hx : x ∉ primePairIdeal p q) : indicatorChar hp hq x = 1 := by
  rw [mem_primePairIdeal_iff] at hx
  rw [indicatorChar_def, ite_eq_right hx]

/-- There exists a prime distinct from both `p` and `q`. -/
theorem exists_prime_ne_ne (p q : ℕ) : ∃ r : ℕ, r.Prime ∧ r ≠ p ∧ r ≠ q := by
  obtain ⟨r, hr_ge, hr_prime⟩ := Nat.exists_infinite_primes (max p q + 1)
  refine ⟨r, hr_prime, ?_, ?_⟩ <;> omega

/-- `indicatorChar hp hq` is a nonzero semigroup character on `↥geTwoSubsemigroup`. -/
theorem indicatorChar_ne_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (indicatorChar hp hq : ↥geTwoSubsemigroup → ℂ) ≠ 0 := by
  obtain ⟨r, hr, hrp, hrq⟩ := exists_prime_ne_ne p q
  have hnot : (⟨r, hr.two_le⟩ : ↥geTwoSubsemigroup) ∉ primePairIdeal p q := by
    rw [mem_primePairIdeal_iff]
    rintro (hpr | hqr)
    · exact hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp hpr).symm
    · exact hrq ((Nat.prime_dvd_prime_iff_eq hq hr).mp hqr).symm
  intro h0
  have hval := congrFun h0 ⟨r, hr.two_le⟩
  rw [Pi.zero_apply, indicatorChar_of_notMem hp hq hnot] at hval
  exact one_ne_zero hval

/-- The null ideal of `indicatorChar hp hq` equals `primePairIdeal p q`. -/
theorem nullIdeal_indicatorChar {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (indicatorChar hp hq).nullIdeal = primePairIdeal p q := by
  ext x
  rw [MulHom.mem_nullIdeal_iff]
  by_cases hx : x ∈ primePairIdeal p q
  · simp [hx]
  · simp [hx]

/-- `indicatorChar hp hq` is invariant under `swapEquiv hp hq hpq` (`χ* = χ`). -/
theorem comp_swapEquiv {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (indicatorChar hp hq).comp (swapEquiv hp hq hpq).toMulHom = indicatorChar hp hq := by
  ext x
  simp only [MulHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMulHom]
  by_cases hx : x ∈ primePairIdeal p q
  · have hsx : swapEquiv hp hq hpq x ∈ primePairIdeal p q :=
      (swapEquiv_mem_primePairIdeal_iff hp hq hpq).mpr hx
    rw [indicatorChar_of_mem hp hq hsx, indicatorChar_of_mem hp hq hx]
  · have hsx : swapEquiv hp hq hpq x ∉ primePairIdeal p q := fun h ↦
      hx ((swapEquiv_mem_primePairIdeal_iff hp hq hpq).mp h)
    rw [indicatorChar_of_notMem hp hq hsx, indicatorChar_of_notMem hp hq hx]

/-- `indicatorChar hp hq` is `swapEquiv`-even. -/
theorem isEvenUnder_indicatorChar {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    IsEvenUnder (swapEquiv hp hq hpq) (indicatorChar hp hq : ↥geTwoSubsemigroup → ℂ) :=
  (comp_toMulHom_eq_iff_isEvenUnder (swapEquiv hp hq hpq) (indicatorChar hp hq)).mp
    (comp_swapEquiv hp hq hpq)

/-- The square set `S² = sqSet Set.univ` of `↥geTwoSubsemigroup` consists exactly of the
composite elements `{x : ↥geTwoSubsemigroup | ¬ x.1.Prime}`. -/
theorem sqSet_univ_eq :
    sqSet (Set.univ : Set ↥geTwoSubsemigroup) = {x : ↥geTwoSubsemigroup | ¬ x.1.Prime} := by
  ext x
  rw [mem_sqSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, -, b, -, rfl⟩ hprime
    rcases hprime.eq_one_or_self_of_dvd a.1 ⟨b.1, rfl⟩ with ha1 | hab
    · have ha2 : 2 ≤ a.1 := a.2; omega
    · have hb1 : b.1 = 1 := by
        have ha0 : a.1 ≠ 0 := val_ne_zero a
        exact mul_left_cancel₀ ha0 (hab.symm.trans (mul_one a.1).symm)
      have hb2 : 2 ≤ b.1 := b.2; omega
  · intro hnot
    have hx2 : 2 ≤ x.1 := x.2
    let d := x.1.minFac
    have hd_prime : d.Prime := Nat.minFac_prime (by omega)
    have hd_dvd : d ∣ x.1 := x.1.minFac_dvd
    have hq_ne1 : x.1 / d ≠ 1 := by
      intro h1
      apply hnot
      have hxeq : x.1 = d := by
        calc x.1 = d * (x.1 / d) := (Nat.mul_div_cancel' hd_dvd).symm
          _ = d * 1 := by rw [h1]
          _ = d := mul_one d
      rwa [hxeq]
    have hq_ne0 : x.1 / d ≠ 0 := by
      intro h0
      have hx0 : x.1 = 0 := by
        calc x.1 = d * (x.1 / d) := (Nat.mul_div_cancel' hd_dvd).symm
          _ = d * 0 := by rw [h0]
          _ = 0 := mul_zero d
      omega
    have hq_ge2 : 2 ≤ x.1 / d := by
      have : 0 < x.1 / d := Nat.pos_of_ne_zero hq_ne0
      omega
    refine ⟨⟨d, hd_prime.two_le⟩, trivial, ⟨x.1 / d, hq_ge2⟩, trivial, ?_⟩
    exact Subtype.ext (Nat.mul_div_cancel' hd_dvd)

/-- `↥geTwoSubsemigroup` is not generated by `sqSet Set.univ`; no prime belongs to the closure
of `sqSet Set.univ`. -/
theorem not_generated_by_squares {p : ℕ} (hp : p.Prime) :
    Subsemigroup.closure (sqSet (Set.univ : Set ↥geTwoSubsemigroup)) ≠ ⊤ ∧
      (⟨p, hp.two_le⟩ : ↥geTwoSubsemigroup) ∉
        Subsemigroup.closure (sqSet (Set.univ : Set ↥geTwoSubsemigroup)) := by
  have hnot_prime : ∀ x ∈ Subsemigroup.closure (sqSet (Set.univ : Set ↥geTwoSubsemigroup)),
      ¬ x.1.Prime := by
    intro x hx
    induction hx using Subsemigroup.closure_induction with
    | mem z hz =>
      rw [sqSet_univ_eq, Set.mem_ofPred_eq] at hz
      exact hz
    | mul a b _ _ _ _ =>
      have hsq : a * b ∈ sqSet (Set.univ : Set ↥geTwoSubsemigroup) := mul_mem_sqSet trivial trivial
      rw [sqSet_univ_eq, Set.mem_ofPred_eq] at hsq
      exact hsq
  have hp_not : (⟨p, hp.two_le⟩ : ↥geTwoSubsemigroup) ∉
      Subsemigroup.closure (sqSet (Set.univ : Set ↥geTwoSubsemigroup)) :=
    fun hmem ↦ hnot_prime ⟨p, hp.two_le⟩ hmem hp
  refine ⟨fun htop ↦ hp_not ?_, hp_not⟩
  rw [htop]
  exact Subsemigroup.mem_top _

/-- Membership in `primePairIdeal p q` via prime factorization exponents. -/
theorem mem_primePairIdeal_iff_one_le_sum {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {x : ↥geTwoSubsemigroup} :
    x ∈ primePairIdeal p q ↔ 1 ≤ x.1.factorization p + x.1.factorization q := by
  have hx0 : x.1 ≠ 0 := val_ne_zero x
  rw [mem_primePairIdeal_iff, hp.dvd_iff_one_le_factorization hx0,
    hq.dvd_iff_one_le_factorization hx0]
  omega

private lemma sqSet_div_prime_of_two_le {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {x : ↥geTwoSubsemigroup} (hx_ge : 2 ≤ x.1.factorization p) :
    x ∈ sqSet (primePairIdeal p q) := by
  have hx0 : x.1 ≠ 0 := val_ne_zero x
  have hpd : p ∣ x.1 := (hp.dvd_iff_one_le_factorization hx0).mpr (by omega)
  have hfacp : 1 ≤ (x.1 / p).factorization p := by
    rw [Nat.factorization_div hpd, Finsupp.tsub_apply, hp.factorization_self]
    omega
  have hdiv0 : x.1 / p ≠ 0 := by
    intro h0
    rw [h0, Nat.factorization_zero, Finsupp.coe_zero, Pi.zero_apply] at hfacp
    omega
  have hpd2 : p ∣ x.1 / p := (hp.dvd_iff_one_le_factorization hdiv0).mpr hfacp
  have hdiv_ge : 2 ≤ x.1 / p := le_trans hp.two_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hdiv0) hpd2)
  refine ⟨⟨p, hp.two_le⟩, ?_, ⟨x.1 / p, hdiv_ge⟩, ?_, Subtype.ext (Nat.mul_div_cancel' hpd)⟩
  · rw [mem_primePairIdeal_iff]; exact Or.inl dvd_rfl
  · rw [mem_primePairIdeal_iff_one_le_sum hp hq, Nat.factorization_div hpd,
      Finsupp.tsub_apply, hp.factorization_self]
    omega

/-- The square set `I²` of the null ideal of `indicatorChar hp hq` consists of elements where
the combined multiplicity of `p` and `q` is at least `2`. -/
theorem sqSet_nullIdeal_indicatorChar {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    sqSet (indicatorChar hp hq).nullIdeal =
      {x : ↥geTwoSubsemigroup | 2 ≤ x.1.factorization p + x.1.factorization q} := by
  rw [nullIdeal_indicatorChar hp hq]
  ext x
  rw [mem_sqSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [mem_primePairIdeal_iff_one_le_sum hp hq] at ha hb
    simp only [MulMemClass.coe_mul, Nat.factorization_mul (val_ne_zero a) (val_ne_zero b),
      Finsupp.add_apply]
    omega
  · intro hge
    have hx0 : x.1 ≠ 0 := val_ne_zero x
    by_cases hp2 : 2 ≤ x.1.factorization p
    · exact sqSet_div_prime_of_two_le hp hq hp2
    · by_cases hq2 : 2 ≤ x.1.factorization q
      · obtain ⟨a, ha, b, hb, hab⟩ := sqSet_div_prime_of_two_le hq hp hq2
        refine ⟨a, ?_, b, ?_, hab⟩ <;>
          rwa [mem_primePairIdeal_iff, or_comm, ← mem_primePairIdeal_iff]
      · have hfp1 : x.1.factorization p = 1 := by omega
        have hfq1 : x.1.factorization q = 1 := by omega
        have hpd : p ∣ x.1 := (hp.dvd_iff_one_le_factorization hx0).mpr (by omega)
        have hfacq_div : (x.1 / p).factorization q = 1 := by
          rw [Nat.factorization_div hpd, Finsupp.tsub_apply, hp.factorization,
            Finsupp.single_apply, ite_eq_right hpq, tsub_zero, hfq1]
        have hdiv0 : x.1 / p ≠ 0 := by
          intro h0
          rw [h0, Nat.factorization_zero, Finsupp.coe_zero, Pi.zero_apply] at hfacq_div
          omega
        have hqd_div : q ∣ x.1 / p := (hq.dvd_iff_one_le_factorization hdiv0).mpr (by omega)
        have hdiv_ge : 2 ≤ x.1 / p :=
          le_trans hq.two_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hdiv0) hqd_div)
        refine ⟨⟨p, hp.two_le⟩, ?_, ⟨x.1 / p, hdiv_ge⟩, ?_, Subtype.ext (Nat.mul_div_cancel' hpd)⟩
        · rw [mem_primePairIdeal_iff]; exact Or.inl dvd_rfl
        · rw [mem_primePairIdeal_iff]; exact Or.inr hqd_div

/-- The prime layer `P_χ` of `indicatorChar hp hq` equals `{x | x.1.factorization p +
x.1.factorization q = 1}` (which coincides with `I \ I²`). -/
theorem primeLayer_indicatorChar {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (indicatorChar hp hq).primeLayer =
      {x : ↥geTwoSubsemigroup | x.1.factorization p + x.1.factorization q = 1} := by
  ext x
  rw [MulHom.mem_primeLayer_iff, Set.mem_sdiff, sqSet_nullIdeal_indicatorChar hp hq hpq,
    nullIdeal_indicatorChar hp hq, mem_primePairIdeal_iff_one_le_sum hp hq,
    Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hge1, hnot2⟩, -⟩
    omega
  · intro heq1
    refine ⟨⟨by omega, by omega⟩, fun u hu v hv ↦ ?_⟩
    rw [mem_primePairIdeal_iff_one_le_sum hp hq] at hu hv
    have hu0 : u.1.factorization p = 0 ∧ u.1.factorization q = 0 := by omega
    have hv0 : v.1.factorization p = 0 ∧ v.1.factorization q = 0 := by omega
    have hux : (u * x).1.factorization p + (u * x).1.factorization q = 1 := by
      simp only [MulMemClass.coe_mul, Nat.factorization_mul (val_ne_zero u) (val_ne_zero x),
        Finsupp.add_apply]
      omega
    have hxv : (x * v).1.factorization p + (x * v).1.factorization q = 1 := by
      simp only [MulMemClass.coe_mul, Nat.factorization_mul (val_ne_zero x) (val_ne_zero v),
        Finsupp.add_apply]
      omega
    have huxv : (u * x * v).1.factorization p + (u * x * v).1.factorization q = 1 := by
      simp only [MulMemClass.coe_mul,
        Nat.factorization_mul (mul_ne_zero (val_ne_zero u) (val_ne_zero x)) (val_ne_zero v),
        Nat.factorization_mul (val_ne_zero u) (val_ne_zero x), Finsupp.add_apply]
      omega
    simp only [Set.mem_sdiff, mem_primePairIdeal_iff_one_le_sum hp hq, Set.mem_ofPred_eq]
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- The prime layer `P_χ` of `indicatorChar hp hq` equals `I_χ \ I_χ²`. -/
theorem primeLayer_indicatorChar_eq_sdiff {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    (indicatorChar hp hq).primeLayer =
      (indicatorChar hp hq).nullIdeal \ sqSet (indicatorChar hp hq).nullIdeal := by
  ext x
  rw [primeLayer_indicatorChar hp hq hpq, Set.mem_sdiff,
    sqSet_nullIdeal_indicatorChar hp hq hpq, nullIdeal_indicatorChar hp hq,
    mem_primePairIdeal_iff_one_le_sum hp hq, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  omega

@[simp]
theorem p_mem_primeLayer {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (⟨p, hp.two_le⟩ : ↥geTwoSubsemigroup) ∈ (indicatorChar hp hq).primeLayer := by
  rw [primeLayer_indicatorChar hp hq hpq, Set.mem_ofPred_eq, hp.factorization,
    Finsupp.single_apply, Finsupp.single_apply, ite_eq_left rfl, ite_eq_right hpq]
  norm_num

@[simp]
theorem q_mem_primeLayer {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (⟨q, hq.two_le⟩ : ↥geTwoSubsemigroup) ∈ (indicatorChar hp hq).primeLayer := by
  rw [primeLayer_indicatorChar hp hq hpq, Set.mem_ofPred_eq, hq.factorization,
    Finsupp.single_apply, Finsupp.single_apply, ite_eq_right hpq.symm, ite_eq_left rfl]

end IdealCharacterAndPrimeLayer

end PrimeSwapExample

end Papers.arxiv_2210_06181

end
