module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bianca Sosnovski, "Semi-primitive roots and
   the discrete logarithm module $2^k$", arXiv:2211.09163, https://arxiv.org/abs/2211.09163.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bianca Sosnovski,
"Semi-Primitive Roots and the Discrete Logarithm Modulo 2^k", arXiv:2211.09163 (v2),
https://arxiv.org/abs/2211.09163. Original paper copyright (c) 2022 Bianca Sosnovski,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.SemiPrimitiveRoot.Basic
public import PaperLib.NumberTheory.ArithmeticFunction.SemiPrimitiveRoot.TwoPow
public import Papers.arxiv_2211_09163.Defs
public import Papers.arxiv_2211_09163.ModularArithmetic

/-!
# Positive and Negative Powers of Semi-Primitive Roots Modulo `2^k`

This module formalizes the signed-power API (`IsPosPowerModTwoPow` and `IsNegPowerModTwoPow`),
closure under multiplication and modular inversion, the disjoint partition of odd integers modulo
`2^k`, and the exact `2^{k-2}` half-cardinalities of positive and negative powers of a
semi-primitive root `h` modulo `2^k` from Bianca Sosnovski, *Semi-Primitive Roots and the
Discrete Logarithm Modulo 2^k* (`arXiv:2211.09163v2`), strictly scoped inside
`namespace Papers.arxiv_2211_09163`.

## Main declarations

* Signed-power API: `isPosPowerModTwoPow_iff_zmod`, `isNegPowerModTwoPow_iff_zmod`,
  `isPosPowerModTwoPow_congr`, `isNegPowerModTwoPow_congr`,
  `IsPosPowerModTwoPow.congr_arg`, `IsNegPowerModTwoPow.congr_arg`,
  `IsPosPowerModTwoPow.congr_base`, `IsNegPowerModTwoPow.congr_base`,
  `isPosPowerModTwoPow_neg_iff`, `isNegPowerModTwoPow_neg_iff`, `isNegPowerModTwoPow_iff_neg`.
* Multiplicative and inverse closure: `isPosPowerModTwoPow_pow`, `IsPosPowerModTwoPow.mul`,
  `IsPosPowerModTwoPow.invModTwoPow`, `IsPosPowerModTwoPow.odd_of_one_le`,
  `IsPosPowerModTwoPow.odd`, `IsNegPowerModTwoPow.odd`.
* Disjoint odd-residue partition and exact `2^{k-2}` half-cardinalities:
  `isPosPowerModTwoPow_or_isNegPowerModTwoPow`,
  `not_isPosPowerModTwoPow_and_isNegPowerModTwoPow`,
  `isNegPowerModTwoPow_iff_not_isPosPowerModTwoPow`,
  `isPosPowerModTwoPow_iff_not_isNegPowerModTwoPow`,
  `card_odd_residues_isPosPowerModTwoPow`,
  `card_odd_residues_isNegPowerModTwoPow`.
-/

public section

namespace Papers.arxiv_2211_09163

open ZMod PaperLib.ZMod

/-- Decidability of `IsPosPowerModTwoPow h k A` via bounded search over `e < 2 ^ (k - 2)`. -/
local instance instDecidableIsPosPowerModTwoPow (h : ℤ) (k : ℕ) (A : ℤ) :
    Decidable (IsPosPowerModTwoPow h k A) :=
  decidable_of_iff' _ (isPosPowerModTwoPow_def h k A)

/-- Decidability of `IsNegPowerModTwoPow h k A` via bounded search over `e < 2 ^ (k - 2)`. -/
local instance instDecidableIsNegPowerModTwoPow (h : ℤ) (k : ℕ) (A : ℤ) :
    Decidable (IsNegPowerModTwoPow h k A) :=
  decidable_of_iff' _ (isNegPowerModTwoPow_def h k A)

/-! ### 1. Positive and Negative Powers Modulo `2 ^ k` -/

/-- Characterization of `IsPosPowerModTwoPow` as an equality in `ZMod (2 ^ k)`. -/
theorem isPosPowerModTwoPow_iff_zmod (h : ℤ) (k : ℕ) (A : ℤ) :
    IsPosPowerModTwoPow h k A ↔ ∃ e < 2 ^ (k - 2), (A : ZMod (2 ^ k)) = (h : ZMod (2 ^ k)) ^ e := by
  simp_rw [isPosPowerModTwoPow_def, modTwoPow_eq_iff_zmod_eq, Int.cast_pow]

/-- Characterization of `IsNegPowerModTwoPow` as an equality in `ZMod (2 ^ k)`. -/
theorem isNegPowerModTwoPow_iff_zmod (h : ℤ) (k : ℕ) (A : ℤ) :
    IsNegPowerModTwoPow h k A ↔
      ∃ e < 2 ^ (k - 2), (A : ZMod (2 ^ k)) = -((h : ZMod (2 ^ k)) ^ e) := by
  simp_rw [isNegPowerModTwoPow_def, modTwoPow_eq_iff_zmod_eq, Int.cast_neg, Int.cast_pow]

/-- `IsPosPowerModTwoPow` depends only on the `2 ^ k`-residues of `h` and `A`. -/
theorem isPosPowerModTwoPow_congr {h₁ h₂ : ℤ} {k : ℕ} {A₁ A₂ : ℤ}
    (hh : modTwoPow k h₁ = modTwoPow k h₂) (hA : modTwoPow k A₁ = modTwoPow k A₂) :
    IsPosPowerModTwoPow h₁ k A₁ ↔ IsPosPowerModTwoPow h₂ k A₂ := by
  rw [isPosPowerModTwoPow_iff_zmod, isPosPowerModTwoPow_iff_zmod,
    (modTwoPow_eq_iff_zmod_eq k h₁ h₂).mp hh, (modTwoPow_eq_iff_zmod_eq k A₁ A₂).mp hA]

/-- `IsNegPowerModTwoPow` depends only on the `2 ^ k`-residues of `h` and `A`. -/
theorem isNegPowerModTwoPow_congr {h₁ h₂ : ℤ} {k : ℕ} {A₁ A₂ : ℤ}
    (hh : modTwoPow k h₁ = modTwoPow k h₂) (hA : modTwoPow k A₁ = modTwoPow k A₂) :
    IsNegPowerModTwoPow h₁ k A₁ ↔ IsNegPowerModTwoPow h₂ k A₂ := by
  rw [isNegPowerModTwoPow_iff_zmod, isNegPowerModTwoPow_iff_zmod,
    (modTwoPow_eq_iff_zmod_eq k h₁ h₂).mp hh, (modTwoPow_eq_iff_zmod_eq k A₁ A₂).mp hA]

/-- Transfer `IsPosPowerModTwoPow` across equal `2 ^ k`-residues of the argument. -/
theorem IsPosPowerModTwoPow.congr_arg {h : ℤ} {k : ℕ} {A₁ A₂ : ℤ}
    (hA : IsPosPowerModTwoPow h k A₁) (heq : modTwoPow k A₁ = modTwoPow k A₂) :
    IsPosPowerModTwoPow h k A₂ :=
  (isPosPowerModTwoPow_congr rfl heq).mp hA

/-- Transfer `IsNegPowerModTwoPow` across equal `2 ^ k`-residues of the argument. -/
theorem IsNegPowerModTwoPow.congr_arg {h : ℤ} {k : ℕ} {A₁ A₂ : ℤ}
    (hA : IsNegPowerModTwoPow h k A₁) (heq : modTwoPow k A₁ = modTwoPow k A₂) :
    IsNegPowerModTwoPow h k A₂ :=
  (isNegPowerModTwoPow_congr rfl heq).mp hA

/-- Transfer `IsPosPowerModTwoPow` across equal `2 ^ k`-residues of the base. -/
theorem IsPosPowerModTwoPow.congr_base {h₁ h₂ : ℤ} {k : ℕ} {A : ℤ}
    (hA : IsPosPowerModTwoPow h₁ k A) (heq : modTwoPow k h₁ = modTwoPow k h₂) :
    IsPosPowerModTwoPow h₂ k A :=
  (isPosPowerModTwoPow_congr heq rfl).mp hA

/-- Transfer `IsNegPowerModTwoPow` across equal `2 ^ k`-residues of the base. -/
theorem IsNegPowerModTwoPow.congr_base {h₁ h₂ : ℤ} {k : ℕ} {A : ℤ}
    (hA : IsNegPowerModTwoPow h₁ k A) (heq : modTwoPow k h₁ = modTwoPow k h₂) :
    IsNegPowerModTwoPow h₂ k A :=
  (isNegPowerModTwoPow_congr heq rfl).mp hA

@[simp, grind =]
theorem isPosPowerModTwoPow_modTwoPow (h : ℤ) (k : ℕ) (A : ℤ) :
    IsPosPowerModTwoPow h k (modTwoPow k A) ↔ IsPosPowerModTwoPow h k A :=
  isPosPowerModTwoPow_congr rfl (modTwoPow_self k A)

@[simp, grind =]
theorem isNegPowerModTwoPow_modTwoPow (h : ℤ) (k : ℕ) (A : ℤ) :
    IsNegPowerModTwoPow h k (modTwoPow k A) ↔ IsNegPowerModTwoPow h k A :=
  isNegPowerModTwoPow_congr rfl (modTwoPow_self k A)

@[simp, grind =]
theorem isPosPowerModTwoPow_modTwoPow_base (h : ℤ) (k : ℕ) (A : ℤ) :
    IsPosPowerModTwoPow (modTwoPow k h) k A ↔ IsPosPowerModTwoPow h k A :=
  isPosPowerModTwoPow_congr (modTwoPow_self k h) rfl

@[simp, grind =]
theorem isNegPowerModTwoPow_modTwoPow_base (h : ℤ) (k : ℕ) (A : ℤ) :
    IsNegPowerModTwoPow (modTwoPow k h) k A ↔ IsNegPowerModTwoPow h k A :=
  isNegPowerModTwoPow_congr (modTwoPow_self k h) rfl

@[simp, grind =]
theorem isPosPowerModTwoPow_neg_iff (h : ℤ) (k : ℕ) (A : ℤ) :
    IsPosPowerModTwoPow h k (-A) ↔ IsNegPowerModTwoPow h k A := by
  rw [isPosPowerModTwoPow_iff_zmod, isNegPowerModTwoPow_iff_zmod]
  refine exists_congr fun e ↦ and_congr_right fun _ ↦ ?_
  rw [Int.cast_neg, neg_eq_iff_eq_neg]

@[simp, grind =]
theorem isNegPowerModTwoPow_neg_iff (h : ℤ) (k : ℕ) (A : ℤ) :
    IsNegPowerModTwoPow h k (-A) ↔ IsPosPowerModTwoPow h k A := by
  rw [← isPosPowerModTwoPow_neg_iff, neg_neg]

/-- `A` is a negative power of `h` modulo `2 ^ k` if and only if `-A` is a positive power of `h`
modulo `2 ^ k`. -/
theorem isNegPowerModTwoPow_iff_neg (h : ℤ) (k : ℕ) (A : ℤ) :
    IsNegPowerModTwoPow h k A ↔ IsPosPowerModTwoPow h k (-A) :=
  (isPosPowerModTwoPow_neg_iff h k A).symm

@[simp]
theorem isPosPowerModTwoPow_one' (h : ℤ) (k : ℕ) : IsPosPowerModTwoPow h k 1 :=
  (isPosPowerModTwoPow_def h k 1).mpr ⟨0, Nat.two_pow_pos (k - 2), by rw [pow_zero]⟩

/-- For `3 ≤ k`, `1 = h ^ 0` is a positive power of `h` modulo `2 ^ k`. -/
theorem isPosPowerModTwoPow_one {h : ℤ} {k : ℕ} (hk : 3 ≤ k) : IsPosPowerModTwoPow h k 1 :=
  (isPosPowerModTwoPow_def h k 1).mpr
    ⟨0, Nat.lt_trans zero_lt_one (Nat.one_lt_pow (Nat.sub_ne_zero_of_lt hk) one_lt_two),
      by rw [pow_zero]⟩

/-- For `3 ≤ k`, the base `h = h ^ 1` itself is a positive power of `h` modulo `2 ^ k`. -/
theorem isPosPowerModTwoPow_self {h : ℤ} {k : ℕ} (hk : 3 ≤ k) : IsPosPowerModTwoPow h k h :=
  (isPosPowerModTwoPow_def h k h).mpr
    ⟨1, Nat.one_lt_pow (Nat.sub_ne_zero_of_lt hk) one_lt_two, by rw [pow_one]⟩

/-- Any integer semi-primitive root modulo `2 ^ k` is odd. -/
theorem IsSemiPrimitiveRootMod.odd_two_pow {k : ℕ} {h : ℤ}
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) : Odd h := by
  have h3 : 3 ≤ 2 ^ k := hspr.three_le
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    rw [hk0'] at h3
    omega
  exact hspr.odd_of_even (Even.pow_of_ne_zero even_two (by omega))

/-- For `3 < k` (`k ≥ 4`), every integer semi-primitive root `h` modulo `2 ^ k` automatically
satisfies `(h : ZMod (2 ^ k)) ≠ -1`. -/
theorem IsSemiPrimitiveRootMod.ne_neg_one_of_three_lt {k : ℕ} {h : ℤ}
    (hk : 3 < k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) :
    (h : ZMod (2 ^ k)) ≠ -1 := by
  intro heq
  apply hspr.isSemiPrimitiveRoot_unit.ne_neg_one_of_three_lt hk
  apply Units.ext
  rw [hspr.coe_unit, heq, Units.val_neg, Units.val_one]

private lemma totient_two_pow_div_two_eq {k : ℕ} (hk : 3 ≤ k) :
    (2 ^ k).totient / 2 = 2 ^ (k - 2) := by
  rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
  have hp : 2 ^ (d + 3 - 1) * (2 - 1) = 2 * 2 ^ (d + 1) := by
    rw [show d + 3 - 1 = (d + 1) + 1 by omega, pow_succ']
    omega
  rw [hp, show d + 3 - 2 = d + 1 by omega]
  omega

private lemma zmod_pow_two_pow_sub_two_eq_one {k : ℕ} {h : ℤ} (hk : 3 ≤ k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) :
    (h : ZMod (2 ^ k)) ^ 2 ^ (k - 2) = 1 := by
  have hu : hspr.unit ^ 2 ^ (k - 2) = 1 := by
    rw [← totient_two_pow_div_two_eq hk]
    exact hspr.isSemiPrimitiveRoot_unit.pow_totient_div_two
  have hcoe := congrArg (Units.val : (ZMod (2 ^ k))ˣ → ZMod (2 ^ k)) hu
  rwa [Units.val_pow_eq_pow_val, hspr.coe_unit, Units.val_one] at hcoe

/-- For `3 ≤ k` and a semi-primitive root `h` modulo `2 ^ k`, every natural power `h ^ n` is a
positive power of `h` modulo `2 ^ k` (reduced modulo the period `2 ^ (k - 2)`). -/
theorem isPosPowerModTwoPow_pow {k : ℕ} {h : ℤ} (hk : 3 ≤ k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (n : ℕ) :
    IsPosPowerModTwoPow h k (h ^ n) := by
  rw [isPosPowerModTwoPow_iff_zmod]
  refine ⟨n % 2 ^ (k - 2), Nat.mod_lt n (Nat.two_pow_pos (k - 2)), ?_⟩
  rw [Int.cast_pow]
  conv_lhs => rw [← Nat.mod_add_div n (2 ^ (k - 2))]
  rw [pow_add, pow_mul, zmod_pow_two_pow_sub_two_eq_one hk hspr, one_pow, mul_one]

/-- Positive powers of a semi-primitive root `h` modulo `2 ^ k` (`3 ≤ k`) are closed under
multiplication. -/
theorem IsPosPowerModTwoPow.mul {k : ℕ} {h A B : ℤ} (hk : 3 ≤ k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k))
    (hA : IsPosPowerModTwoPow h k A) (hB : IsPosPowerModTwoPow h k B) :
    IsPosPowerModTwoPow h k (A * B) := by
  obtain ⟨e₁, _, he₁⟩ := (isPosPowerModTwoPow_iff_zmod h k A).mp hA
  obtain ⟨e₂, _, he₂⟩ := (isPosPowerModTwoPow_iff_zmod h k B).mp hB
  have hmul : modTwoPow k (A * B) = modTwoPow k (h ^ (e₁ + e₂)) := by
    rw [modTwoPow_eq_iff_zmod_eq, Int.cast_mul, he₁, he₂, ← pow_add, Int.cast_pow]
  exact (isPosPowerModTwoPow_pow hk hspr (e₁ + e₂)).congr_arg hmul.symm

/-- Positive powers of a semi-primitive root `h` modulo `2 ^ k` (`3 ≤ k`) are closed under
`invModTwoPow k`. -/
theorem IsPosPowerModTwoPow.invModTwoPow {k : ℕ} {h A : ℤ} (hk : 3 ≤ k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hA : IsPosPowerModTwoPow h k A) :
    IsPosPowerModTwoPow h k (Papers.arxiv_2211_09163.invModTwoPow k A) := by
  obtain ⟨e, he, heq⟩ := (isPosPowerModTwoPow_iff_zmod h k A).mp hA
  have hprod : ((A : ZMod (2 ^ k)) * ((h : ZMod (2 ^ k)) ^ (2 ^ (k - 2) - e))) = 1 := by
    rw [heq, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt he),
      zmod_pow_two_pow_sub_two_eq_one hk hspr]
  have hinv : ((A : ZMod (2 ^ k))⁻¹) = (h : ZMod (2 ^ k)) ^ (2 ^ (k - 2) - e) :=
    ZMod.inv_eq_of_mul_eq_one (2 ^ k) _ _ hprod
  have hmod :
      modTwoPow k (Papers.arxiv_2211_09163.invModTwoPow k A) =
        modTwoPow k (h ^ (2 ^ (k - 2) - e)) := by
    rw [modTwoPow_eq_iff_zmod_eq, Int.cast_natCast, natCast_invModTwoPow_zmod, hinv, Int.cast_pow]
  exact (isPosPowerModTwoPow_pow hk hspr (2 ^ (k - 2) - e)).congr_arg hmod.symm

/-- When `1 ≤ k` and `Odd h`, every positive power of `h` modulo `2 ^ k` is odd. -/
theorem IsPosPowerModTwoPow.odd_of_one_le {k : ℕ} {h A : ℤ} (hk : 1 ≤ k) (hh : Odd h)
    (hA : IsPosPowerModTwoPow h k A) : Odd A := by
  obtain ⟨e, _, heq⟩ := (isPosPowerModTwoPow_def h k A).mp hA
  rw [← odd_modTwoPow_iff hk, heq, odd_modTwoPow_iff hk]
  exact hh.pow

/-- When `3 ≤ k` and `Odd h`, every positive power of `h` modulo `2 ^ k` is odd. -/
theorem IsPosPowerModTwoPow.odd {k : ℕ} {h A : ℤ} (hk : 3 ≤ k) (hh : Odd h)
    (hA : IsPosPowerModTwoPow h k A) : Odd A := by
  obtain ⟨e, _, heq⟩ := (isPosPowerModTwoPow_def h k A).mp hA
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 3) hk
  have hbit := modTwoPowBit_congr heq 0
  rw [modTwoPowBit_zero_of_odd hk1 hh.pow] at hbit
  exact (modTwoPowBit_zero_eq_one_iff_odd hk1 A).mp hbit

/-- When `3 ≤ k` and `Odd h`, every negative power of `h` modulo `2 ^ k` is odd. -/
theorem IsNegPowerModTwoPow.odd {k : ℕ} {h A : ℤ} (hk : 3 ≤ k) (hh : Odd h)
    (hA : IsNegPowerModTwoPow h k A) : Odd A := by
  rw [← odd_neg]
  exact ((isNegPowerModTwoPow_iff_neg h k A).mp hA).odd hk hh

private lemma isCoprime_two_pow_of_odd_int (k : ℕ) {A : ℤ} (hA : Odd A) :
    IsCoprime A (2 ^ k : ℕ) := by
  obtain ⟨q, rfl⟩ := hA
  have h2 : IsCoprime (2 * q + 1 : ℤ) (2 : ℤ) := ⟨1, -q, by ring⟩
  simpa using h2.pow_right (n := k)

private lemma unit_ne_neg_one_of_coe_ne {k : ℕ} {h : ℤ}
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1) :
    hspr.unit ≠ -1 := fun heq ↦ by
  apply hne
  have hval := congrArg (Units.val : (ZMod (2 ^ k))ˣ → ZMod (2 ^ k)) heq
  rwa [hspr.coe_unit, Units.val_neg, Units.val_one] at hval

/-- **Partition of odd integers (existence)**: for `3 ≤ k`, any semi-primitive root `h` modulo
`2 ^ k` with `(h : ZMod (2 ^ k)) ≠ -1`, and any odd integer `A`, `A` is either a positive power or
a negative power of `h` modulo `2 ^ k`. -/
theorem isPosPowerModTwoPow_or_isNegPowerModTwoPow {k : ℕ} {h A : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hA : Odd A) :
    IsPosPowerModTwoPow h k A ∨ IsNegPowerModTwoPow h k A := by
  let uA : (ZMod (2 ^ k))ˣ := unitOfIsCoprime A (isCoprime_two_pow_of_odd_int k hA)
  have hu_ne := unit_ne_neg_one_of_coe_ne hspr hne
  obtain ⟨⟨s, e⟩, hp, _⟩ :=
    existsUnique_sign_exp_two_pow hk hspr.isSemiPrimitiveRoot_unit hu_ne uA
  have hcoe := congrArg (Units.val : (ZMod (2 ^ k))ˣ → ZMod (2 ^ k)) hp
  simp only [uA, coe_unitOfIsCoprime, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one, hspr.coe_unit] at hcoe
  rcases (by omega : s.val = 0 ∨ s.val = 1) with hs0 | hs1
  · left
    rw [isPosPowerModTwoPow_iff_zmod]
    refine ⟨e.val, e.isLt, ?_⟩
    simpa [hs0] using hcoe
  · right
    rw [isNegPowerModTwoPow_iff_zmod]
    refine ⟨e.val, e.isLt, ?_⟩
    simpa [hs1] using hcoe

/-- Unconditional existence half of the signed-power partition for `3 < k`. -/
theorem isPosPowerModTwoPow_or_isNegPowerModTwoPow_of_three_lt {k : ℕ} {h A : ℤ}
    (hk : 3 < k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hA : Odd A) :
    IsPosPowerModTwoPow h k A ∨ IsNegPowerModTwoPow h k A :=
  isPosPowerModTwoPow_or_isNegPowerModTwoPow (by omega) hspr
    (IsSemiPrimitiveRootMod.ne_neg_one_of_three_lt hk hspr) hA

/-- **Partition of odd integers (disjointness)**: for `3 ≤ k` and any semi-primitive root `h`
modulo `2 ^ k` with `(h : ZMod (2 ^ k)) ≠ -1`, no integer `A` is simultaneously a positive power
and a negative power of `h` modulo `2 ^ k`. -/
theorem not_isPosPowerModTwoPow_and_isNegPowerModTwoPow {k : ℕ} {h A : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1) :
    ¬ (IsPosPowerModTwoPow h k A ∧ IsNegPowerModTwoPow h k A) := by
  rintro ⟨hpos, hneg⟩
  obtain ⟨e₁, he₁, h1⟩ := (isPosPowerModTwoPow_iff_zmod h k A).mp hpos
  obtain ⟨e₂, he₂, h2⟩ := (isNegPowerModTwoPow_iff_zmod h k A).mp hneg
  have hu_ne := unit_ne_neg_one_of_coe_ne hspr hne
  have heq_u :
      (-1 : (ZMod (2 ^ k))ˣ) ^ (0 : Fin 2).val * hspr.unit ^ (⟨e₁, he₁⟩ : Fin (2 ^ (k - 2))).val =
        (-1 : (ZMod (2 ^ k))ˣ) ^ (1 : Fin 2).val *
          hspr.unit ^ (⟨e₂, he₂⟩ : Fin (2 ^ (k - 2))).val := by
    apply Units.ext
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_one_mul,
      Units.val_neg, Units.val_pow_eq_pow_val, hspr.coe_unit]
    exact h1.symm.trans h2
  obtain ⟨p, _, hp_uniq⟩ :=
    existsUnique_sign_exp_two_pow hk hspr.isSemiPrimitiveRoot_unit hu_ne (hspr.unit ^ e₁)
  have hp0 : ((0 : Fin 2), (⟨e₁, he₁⟩ : Fin (2 ^ (k - 2)))) = p :=
    hp_uniq _ (by simp)
  have hp1 : ((1 : Fin 2), (⟨e₂, he₂⟩ : Fin (2 ^ (k - 2)))) = p :=
    hp_uniq _ (by simpa using heq_u)
  have h01 : (0 : Fin 2) = 1 := congrArg Prod.fst (hp0.trans hp1.symm)
  exact Fin.zero_ne_one h01

/-- Unconditional disjointness of positive and negative powers for `3 < k`. -/
theorem not_isPosPowerModTwoPow_and_isNegPowerModTwoPow_of_three_lt {k : ℕ} {h A : ℤ}
    (hk : 3 < k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) :
    ¬ (IsPosPowerModTwoPow h k A ∧ IsNegPowerModTwoPow h k A) :=
  not_isPosPowerModTwoPow_and_isNegPowerModTwoPow (by omega) hspr
    (IsSemiPrimitiveRootMod.ne_neg_one_of_three_lt hk hspr)

/-- For `3 ≤ k`, a semi-primitive root `h` modulo `2 ^ k` with `(h : ZMod (2 ^ k)) ≠ -1`, and any
odd integer `A`, `A` is a negative power of `h` if and only if it is not a positive power of `h`. -/
theorem isNegPowerModTwoPow_iff_not_isPosPowerModTwoPow {k : ℕ} {h A : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hA : Odd A) :
    IsNegPowerModTwoPow h k A ↔ ¬ IsPosPowerModTwoPow h k A :=
  ⟨fun hneg hpos ↦ not_isPosPowerModTwoPow_and_isNegPowerModTwoPow hk hspr hne ⟨hpos, hneg⟩,
    fun hnot ↦ (isPosPowerModTwoPow_or_isNegPowerModTwoPow hk hspr hne hA).resolve_left hnot⟩

/-- Unconditional `3 < k` form of `isNegPowerModTwoPow_iff_not_isPosPowerModTwoPow`. -/
theorem isNegPowerModTwoPow_iff_not_isPosPowerModTwoPow_of_three_lt {k : ℕ} {h A : ℤ}
    (hk : 3 < k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hA : Odd A) :
    IsNegPowerModTwoPow h k A ↔ ¬ IsPosPowerModTwoPow h k A :=
  isNegPowerModTwoPow_iff_not_isPosPowerModTwoPow (by omega) hspr
    (IsSemiPrimitiveRootMod.ne_neg_one_of_three_lt hk hspr) hA

/-- For `3 ≤ k`, a semi-primitive root `h` modulo `2 ^ k` with `(h : ZMod (2 ^ k)) ≠ -1`, and any
odd integer `A`, `A` is a positive power of `h` if and only if it is not a negative power of `h`. -/
theorem isPosPowerModTwoPow_iff_not_isNegPowerModTwoPow {k : ℕ} {h A : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hA : Odd A) :
    IsPosPowerModTwoPow h k A ↔ ¬ IsNegPowerModTwoPow h k A :=
  ⟨fun hpos hneg ↦ not_isPosPowerModTwoPow_and_isNegPowerModTwoPow hk hspr hne ⟨hpos, hneg⟩,
    fun hnot ↦ (isPosPowerModTwoPow_or_isNegPowerModTwoPow hk hspr hne hA).resolve_right hnot⟩

/-- Unconditional `3 < k` form of `isPosPowerModTwoPow_iff_not_isNegPowerModTwoPow`. -/
theorem isPosPowerModTwoPow_iff_not_isNegPowerModTwoPow_of_three_lt {k : ℕ} {h A : ℤ}
    (hk : 3 < k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hA : Odd A) :
    IsPosPowerModTwoPow h k A ↔ ¬ IsNegPowerModTwoPow h k A :=
  isPosPowerModTwoPow_iff_not_isNegPowerModTwoPow (by omega) hspr
    (IsSemiPrimitiveRootMod.ne_neg_one_of_three_lt hk hspr) hA

/-- **Half-cardinality of positive powers (Section 2, line 136)**: for `3 ≤ k` and any
semi-primitive root `h` modulo `2 ^ k` with `(h : ZMod (2 ^ k)) ≠ -1`, exactly `2 ^ (k - 2)` of
the `2 ^ (k - 1)` odd residues in `{0, …, 2 ^ k - 1}` are positive powers of `h`. -/
theorem card_odd_residues_isPosPowerModTwoPow {k : ℕ} {h : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1) :
    {r ∈ Finset.range (2 ^ k) | Odd (r : ℕ) ∧ IsPosPowerModTwoPow h k r}.card = 2 ^ (k - 2) := by
  classical
  let f : ℕ → ℕ := fun i ↦ modTwoPow k (h ^ i)
  have hset :
      {r ∈ Finset.range (2 ^ k) | Odd (r : ℕ) ∧ IsPosPowerModTwoPow h k r} =
        (Finset.range (2 ^ (k - 2))).image f := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, isPosPowerModTwoPow_def, f]
    constructor
    · rintro ⟨hr_lt, _, e, he_lt, heq⟩
      refine ⟨e, he_lt, ?_⟩
      rw [← heq, modTwoPow_of_lt hr_lt]
    · rintro ⟨e, he_lt, rfl⟩
      have hodd_pow : Odd (h ^ e) := (IsSemiPrimitiveRootMod.odd_two_pow hspr).pow
      have hodd_r : Odd (modTwoPow k (h ^ e)) :=
        (odd_modTwoPow_iff (by omega : 1 ≤ k) (h ^ e)).mpr hodd_pow
      exact ⟨modTwoPow_lt k (h ^ e), hodd_r, e, he_lt, modTwoPow_self k (h ^ e)⟩
  have hinj : Set.InjOn f (Finset.range (2 ^ (k - 2))) := by
    intro e₁ he₁ e₂ he₂ hfeq
    simp only [Finset.coe_range, Set.mem_Iio] at he₁ he₂
    have hz : ((h ^ e₁ : ℤ) : ZMod (2 ^ k)) = ((h ^ e₂ : ℤ) : ZMod (2 ^ k)) :=
      (modTwoPow_eq_iff_zmod_eq k (h ^ e₁) (h ^ e₂)).mp hfeq
    have hu_eq : hspr.unit ^ e₁ = hspr.unit ^ e₂ := by
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, hspr.coe_unit]
      simpa using hz
    have hu_ne := unit_ne_neg_one_of_coe_ne hspr hne
    obtain ⟨p, _, hp_uniq⟩ :=
      existsUnique_sign_exp_two_pow hk hspr.isSemiPrimitiveRoot_unit hu_ne (hspr.unit ^ e₁)
    have hp1 : ((0 : Fin 2), (⟨e₁, he₁⟩ : Fin (2 ^ (k - 2)))) = p := hp_uniq _ (by simp)
    have hp2 : ((0 : Fin 2), (⟨e₂, he₂⟩ : Fin (2 ^ (k - 2)))) = p :=
      hp_uniq _ (by simpa using hu_eq)
    have hfin : (⟨e₁, he₁⟩ : Fin (2 ^ (k - 2))) = ⟨e₂, he₂⟩ :=
      congrArg Prod.snd (hp1.trans hp2.symm)
    exact congrArg Fin.val hfin
  rw [hset, Finset.card_image_of_injOn hinj, Finset.card_range]

/-- Unconditional `3 < k` half-cardinality of positive powers of `h` modulo `2 ^ k`. -/
theorem card_odd_residues_isPosPowerModTwoPow_of_three_lt {k : ℕ} {h : ℤ}
    (hk : 3 < k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) :
    {r ∈ Finset.range (2 ^ k) | Odd (r : ℕ) ∧ IsPosPowerModTwoPow h k r}.card = 2 ^ (k - 2) := by
  classical
  exact card_odd_residues_isPosPowerModTwoPow (by omega) hspr
    (IsSemiPrimitiveRootMod.ne_neg_one_of_three_lt hk hspr)

/-- **Half-cardinality of negative powers (Section 2, line 136)**: for `3 ≤ k` and any
semi-primitive root `h` modulo `2 ^ k` with `(h : ZMod (2 ^ k)) ≠ -1`, exactly `2 ^ (k - 2)` of
the `2 ^ (k - 1)` odd residues in `{0, …, 2 ^ k - 1}` are negative powers of `h`. -/
theorem card_odd_residues_isNegPowerModTwoPow {k : ℕ} {h : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1) :
    {r ∈ Finset.range (2 ^ k) | Odd (r : ℕ) ∧ IsNegPowerModTwoPow h k r}.card = 2 ^ (k - 2) := by
  classical
  let g : ℕ → ℕ := fun i ↦ modTwoPow k (-(h ^ i))
  have hset :
      {r ∈ Finset.range (2 ^ k) | Odd (r : ℕ) ∧ IsNegPowerModTwoPow h k r} =
        (Finset.range (2 ^ (k - 2))).image g := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, isNegPowerModTwoPow_def, g]
    constructor
    · rintro ⟨hr_lt, _, e, he_lt, heq⟩
      refine ⟨e, he_lt, ?_⟩
      rw [← heq, modTwoPow_of_lt hr_lt]
    · rintro ⟨e, he_lt, rfl⟩
      have hodd_neg : Odd (-(h ^ e)) :=
        odd_neg.mpr (IsSemiPrimitiveRootMod.odd_two_pow hspr).pow
      have hodd_r : Odd (modTwoPow k (-(h ^ e))) :=
        (odd_modTwoPow_iff (by omega : 1 ≤ k) (-(h ^ e))).mpr hodd_neg
      exact ⟨modTwoPow_lt k (-(h ^ e)), hodd_r, e, he_lt, modTwoPow_self k (-(h ^ e))⟩
  have hinj : Set.InjOn g (Finset.range (2 ^ (k - 2))) := by
    intro e₁ he₁ e₂ he₂ hgeq
    simp only [Finset.coe_range, Set.mem_Iio] at he₁ he₂
    have hz : ((-(h ^ e₁) : ℤ) : ZMod (2 ^ k)) = ((-(h ^ e₂) : ℤ) : ZMod (2 ^ k)) :=
      (modTwoPow_eq_iff_zmod_eq k (-(h ^ e₁)) (-(h ^ e₂))).mp hgeq
    have hu_eq :
        (-1 : (ZMod (2 ^ k))ˣ) ^ (1 : Fin 2).val *
            hspr.unit ^ (⟨e₁, he₁⟩ : Fin (2 ^ (k - 2))).val =
          (-1 : (ZMod (2 ^ k))ˣ) ^ (1 : Fin 2).val *
            hspr.unit ^ (⟨e₂, he₂⟩ : Fin (2 ^ (k - 2))).val := by
      apply Units.ext
      simp only [Fin.val_one, pow_one, neg_one_mul, Units.val_neg, Units.val_pow_eq_pow_val,
        hspr.coe_unit]
      simpa using hz
    have hu_ne := unit_ne_neg_one_of_coe_ne hspr hne
    obtain ⟨p, _, hp_uniq⟩ :=
      existsUnique_sign_exp_two_pow hk hspr.isSemiPrimitiveRoot_unit hu_ne
        ((-1 : (ZMod (2 ^ k))ˣ) * hspr.unit ^ e₁)
    have hp1 : ((1 : Fin 2), (⟨e₁, he₁⟩ : Fin (2 ^ (k - 2)))) = p := hp_uniq _ (by simp)
    have hp2 : ((1 : Fin 2), (⟨e₂, he₂⟩ : Fin (2 ^ (k - 2)))) = p :=
      hp_uniq _ (by simpa using hu_eq)
    have hfin : (⟨e₁, he₁⟩ : Fin (2 ^ (k - 2))) = ⟨e₂, he₂⟩ :=
      congrArg Prod.snd (hp1.trans hp2.symm)
    exact congrArg Fin.val hfin
  rw [hset, Finset.card_image_of_injOn hinj, Finset.card_range]

/-- Unconditional `3 < k` half-cardinality of negative powers of `h` modulo `2 ^ k`. -/
theorem card_odd_residues_isNegPowerModTwoPow_of_three_lt {k : ℕ} {h : ℤ}
    (hk : 3 < k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) :
    {r ∈ Finset.range (2 ^ k) | Odd (r : ℕ) ∧ IsNegPowerModTwoPow h k r}.card = 2 ^ (k - 2) := by
  classical
  exact card_odd_residues_isNegPowerModTwoPow (by omega) hspr
    (IsSemiPrimitiveRootMod.ne_neg_one_of_three_lt hk hspr)

end Papers.arxiv_2211_09163

end
