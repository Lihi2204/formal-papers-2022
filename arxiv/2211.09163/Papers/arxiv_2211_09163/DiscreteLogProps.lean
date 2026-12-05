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
"Semi-Primitive Roots and the Discrete Logarithm Modulo 2^k", arXiv:2211.09163 (v1),
https://arxiv.org/abs/2211.09163. Original paper copyright (c) 2022 Bianca Sosnovski,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2211_09163.DiscreteLog

/-!
# Section 4 Discrete Logarithm Properties Modulo `2 ^ k`

This module formalizes the discrete logarithm inversion, half-period, digit inheritance, and
single-bit lifting identities of Section 4 from Bianca Sosnovski, *Semi-Primitive Roots and the
Discrete Logarithm Modulo 2^k* (`arXiv:2211.09163v1`), proved under standard Lean axioms inside
`namespace Papers.arxiv_2211_09163`.

## Main declarations

* Signed congruence lemma (`exists_pow_modEq_or_neg_modEq`,
  `exists_pow_modEq_or_neg_modEq_of_three_lt`).
* Modular inverse discrete logarithm identities (`invModTwoPow_sign_mul_pow`,
  `modTwoPow_dlg_add_dlg_invModTwoPow`, `dlg_eq_modTwoPow_sub_dlg_invModTwoPow`,
  `dlg_add_dlg_invModTwoPow_of_pos_pow`, `dlg_add_dlg_invModTwoPow_of_pos_pow_of_three_lt`,
  `dlg_eq_sub_dlg_invModTwoPow_of_pos_pow`, `dlg_add_dlg_invModTwoPow_of_odd`) together with the
  `A = 1` boundary counterexample `counterexample_lemma4_at_one` and refutation
  `not_lemma4_unrestricted`.
* Half-period residue and discrete logarithm (`modTwoPow_pow_two_pow_sub_three`,
  `dlg_two_pow_pred_add_one`).
* Digit inheritance of `dlg` (`modTwoPow_dlg_eq_dlg_of_le`, `modTwoPow_dlg_eq_dlg_of_lt`,
  `modTwoPow_dlg_eq_of_modTwoPow_eq`, `modTwoPow_dlg_eq_of_modTwoPow_eq_of_three_lt`,
  `modTwoPowBit_dlg_eq_of_modTwoPow_eq`, `modTwoPowBit_dlg_eq_of_modTwoPow_eq_of_three_lt`) and
  the `k - 1 → k` single-bit lifting dichotomy `dlg_eq_or_eq_add_two_pow`.

## Source correspondence

References `main.tex` (`arXiv:2211.09163v1`):
* Section 4 (, Lemma 3, Lemma 4 , Lemma 5 , Corollaries 6–7,
  Lemma 8 , lines 187–276): `exists_pow_modEq_or_neg_modEq`,
  `dlg_add_dlg_invModTwoPow_of_pos_pow`, `modTwoPow_dlg_add_dlg_invModTwoPow`,
  `invModTwoPow_sign_mul_pow`, `modTwoPow_pow_two_pow_sub_three`,
  `dlg_two_pow_pred_add_one`, `modTwoPow_dlg_eq_dlg_of_le`,
  `modTwoPow_dlg_eq_of_modTwoPow_eq`, `dlg_eq_or_eq_add_two_pow`.

## Formalization notes

* In Section 4 (, line 197), when `A ≡ 1 (mod 2^k)` (`a = b = 0`), `a + b = 0` rather
  than `2^(k-2)` as integers (`counterexample_lemma4_at_one`), whereas
  `a + b ≡ 0 (mod 2^(k-2))` holds unconditionally for all odd `A`
  (`modTwoPow_dlg_add_dlg_invModTwoPow`) and `a + b = 2^(k-2)` holds whenever `|A|_{2^k} ≠ 1`
  (`dlg_add_dlg_invModTwoPow_of_pos_pow`).
-/

public section

namespace Papers.arxiv_2211_09163

open ZMod Multiplicative PaperLib.ZMod

private lemma modTwoPow_neg_congr {k : ℕ} {x y : ℤ} (h : modTwoPow k x = modTwoPow k y) :
    modTwoPow k (-x) = modTwoPow k (-y) := by
  rw [modTwoPow_neg, modTwoPow_neg, h]

private lemma odd_of_isSemiPrimitiveRootMod_two_pow {k : ℕ} {h : ℤ} (hk : 1 ≤ k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) : Odd h :=
  hspr.odd_of_even (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega)))

private lemma intCast_ne_neg_one_of_three_lt {k : ℕ} {h : ℤ} (hk : 3 < k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) : (h : ZMod (2 ^ k)) ≠ -1 := by
  intro hneg
  have hu : hspr.unit = -1 := by
    apply Units.ext
    rw [hspr.coe_unit, hneg, Units.val_neg, Units.val_one]
  exact hspr.isSemiPrimitiveRoot_unit.ne_neg_one_of_three_lt hk hu

private lemma totient_two_pow_div_two_eq {k : ℕ} (hk : 3 ≤ k) :
    (2 ^ k).totient / 2 = 2 ^ (k - 2) := by
  rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
  obtain ⟨e, rfl⟩ : ∃ e, k = e + 3 := ⟨k - 3, by omega⟩
  simp [pow_succ']

/-! ### Section 4 — Inversion, Half-Period, Digit Inheritance, and Bit Lifting of `dlg` -/

/-- Signed congruence to a power of `h` modulo `2 ^ k` (`3 ≤ k`): for any semi-primitive root `h`
modulo `2 ^ k` with `(h : ZMod (2 ^ k)) ≠ -1` and any odd integer `A`, there exists
`i < 2 ^ (k - 2)` such that either `A ≡ h ^ i (mod 2 ^ k)` or `-A ≡ h ^ i (mod 2 ^ k)`. -/
theorem exists_pow_modEq_or_neg_modEq {k : ℕ} (hk : 3 ≤ k) {h A : ℤ}
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1) (hA : Odd A) :
    ∃ i < 2 ^ (k - 2),
      A ≡ h ^ i [ZMOD (2 ^ k : ℤ)] ∨ -A ≡ h ^ i [ZMOD (2 ^ k : ℤ)] := by
  refine ⟨dlg h k A, dlg_lt hk hspr hne A, ?_⟩
  rcases modTwoPow_eq_pow_dlg_or_neg hk hspr hne hA with hpos | hneg
  · exact Or.inl ((modTwoPow_eq_iff_modEq k A _).mp hpos)
  · have hneg' : modTwoPow k (-A) = modTwoPow k (h ^ dlg h k A) := by
      have h1 := modTwoPow_neg_congr hneg
      simpa only [neg_neg] using h1
    exact Or.inr ((modTwoPow_eq_iff_modEq k (-A) _).mp hneg')

/-- Unconditional signed congruence to a power of `h` modulo `2 ^ k` when `3 < k`: for any
semi-primitive root `h` modulo `2 ^ k` and any odd integer `A`, either `A` or `-A` is congruent to
`h ^ i` modulo `2 ^ k` for some `i < 2 ^ (k - 2)`. -/
theorem exists_pow_modEq_or_neg_modEq_of_three_lt {k : ℕ} (hk : 3 < k) {h A : ℤ}
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hA : Odd A) :
    ∃ i < 2 ^ (k - 2),
      A ≡ h ^ i [ZMOD (2 ^ k : ℤ)] ∨ -A ≡ h ^ i [ZMOD (2 ^ k : ℤ)] :=
  exists_pow_modEq_or_neg_modEq (by omega) hspr (intCast_ne_neg_one_of_three_lt hk hspr) hA

/-- Multiplicative inverse residue of a signed power of `h` (`3 ≤ k`): for
`IsSemiPrimitiveRootMod h (2 ^ k)`, `s : ℕ`, and `e ≤ 2 ^ (k - 2)`,
`|((-1)^s · h^e)⁻¹|_{2^k} = |(-1)^s · h^(2^(k-2) - e)|_{2^k}`. -/
theorem invModTwoPow_sign_mul_pow {k : ℕ} (hk : 3 ≤ k) {h : ℤ}
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (s : ℕ) {e : ℕ} (he : e ≤ 2 ^ (k - 2)) :
    invModTwoPow k ((-1 : ℤ) ^ s * h ^ e) =
      modTwoPow k ((-1 : ℤ) ^ s * h ^ (2 ^ (k - 2) - e)) := by
  have hh_odd : Odd h := odd_of_isSemiPrimitiveRootMod_two_pow (by omega) hspr
  have hm_odd : Odd ((-1 : ℤ) ^ s * h ^ e) := Odd.mul (by
    rcases Nat.even_or_odd s with hev | hodd
    · rw [hev.neg_one_pow]; exact odd_one
    · rw [hodd.neg_one_pow]; exact odd_neg_one) (Odd.pow hh_odd)
  refine invModTwoPow_eq_of_mul_eq_one hm_odd ?_
  have hpow_one : (h : ZMod (2 ^ k)) ^ (2 ^ (k - 2)) = 1 := by
    have hu := hspr.isSemiPrimitiveRoot_unit.pow_totient_div_two
    rw [totient_two_pow_div_two_eq hk] at hu
    have hval := congrArg Units.val hu
    simpa [Units.val_pow_eq_pow_val, hspr.coe_unit] using hval
  rw [modTwoPow_eq_iff_zmod_eq]
  have hprod : (((-1 : ℤ) ^ s * h ^ e) * ((-1 : ℤ) ^ s * h ^ (2 ^ (k - 2) - e)) : ℤ) =
      ((-1 : ℤ) ^ 2) ^ s * h ^ (e + (2 ^ (k - 2) - e)) := by
    rw [← pow_mul, two_mul, pow_add, pow_add]
    ring
  rw [hprod, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, one_mul, Nat.add_sub_of_le he]
  push_cast
  exact hpow_one

/-- Unconditional modular inverse discrete logarithm sum (`3 ≤ k`): for `h` a semi-primitive root
modulo `2 ^ k` with `(h : ZMod (2 ^ k)) ≠ -1` and *every* odd integer `A` (including `A ≡ ± 1`),
`dlg h k A + dlg h k (invModTwoPow k A) ≡ 0 (mod 2 ^ (k - 2))`. -/
theorem modTwoPow_dlg_add_dlg_invModTwoPow {k : ℕ} (hk : 3 ≤ k) {h A : ℤ}
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1) (hA : Odd A) :
    modTwoPow (k - 2) ((dlg h k A : ℤ) + dlg h k (invModTwoPow k A)) = 0 := by
  set a := dlg h k A
  have ha_lt : a < 2 ^ (k - 2) := dlg_lt hk hspr hne A
  by_cases ha0 : a = 0
  · obtain h1 | hm1 := (dlg_eq_zero_iff_of_odd hk hspr hne hA).mp ha0
    · have hinv1 : invModTwoPow k A = 1 := by
        rw [invModTwoPow_congr (h1.trans (modTwoPow_one_of_one_le (by omega)).symm),
          invModTwoPow_one_of_one_le (by omega)]
      simp [a, ha0, hinv1, dlg_one hk hspr hne]
    · have hmod_neg1 : modTwoPow k A = modTwoPow k (-1 : ℤ) := by
        rw [hm1, modTwoPow_neg_of_odd (by omega) odd_one, modTwoPow_one_of_one_le (by omega)]
      have hinv_neg1 : modTwoPow k (invModTwoPow k A) = modTwoPow k (-1 : ℤ) := by
        rw [modTwoPow_invModTwoPow, invModTwoPow_congr hmod_neg1]
        exact invModTwoPow_eq_of_mul_eq_one odd_neg_one (by norm_num)
      rw [show a = 0 from ha0, dlg_congr hinv_neg1, dlg_neg_one hk hspr hne]
      simp
  · have hsub_lt : 2 ^ (k - 2) - a < 2 ^ (k - 2) := by omega
    have hinv_dlg : dlg h k (invModTwoPow k A) = 2 ^ (k - 2) - a := by
      rcases modTwoPow_eq_pow_dlg_or_neg hk hspr hne hA with hpos | hneg
      · have hinv : invModTwoPow k A = modTwoPow k (h ^ (2 ^ (k - 2) - a)) := by
          rw [invModTwoPow_congr hpos]
          simpa using invModTwoPow_sign_mul_pow hk hspr 0 (le_of_lt ha_lt)
        rw [hinv, dlg_modTwoPow]
        exact dlg_pow_of_lt hk hspr hne hsub_lt
      · have hinv : invModTwoPow k A = modTwoPow k (-(h ^ (2 ^ (k - 2) - a))) := by
          have hneg' : modTwoPow k A = modTwoPow k ((-1 : ℤ) ^ 1 * h ^ a) := by simpa using hneg
          rw [invModTwoPow_congr hneg']
          simpa using invModTwoPow_sign_mul_pow hk hspr 1 (le_of_lt ha_lt)
        rw [hinv, dlg_modTwoPow]
        exact dlg_neg_pow_of_lt hk hspr hne hsub_lt
    rw [hinv_dlg, ← Nat.cast_add, show a + (2 ^ (k - 2) - a) = 2 ^ (k - 2) by omega]
    simp

/-- Unconditional modular inversion formula (`3 ≤ k`): for `h` a semi-primitive root modulo `2 ^ k`
with `(h : ZMod (2 ^ k)) ≠ -1` and *every* odd integer `A` (including `A ≡ ± 1`),
`dlg h k A = modTwoPow (k - 2) (2 ^ (k - 2) - dlg h k (invModTwoPow k A))`. -/
theorem dlg_eq_modTwoPow_sub_dlg_invModTwoPow {k : ℕ} (hk : 3 ≤ k) {h A : ℤ}
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1) (hA : Odd A) :
    dlg h k A = modTwoPow (k - 2) ((2 ^ (k - 2) : ℤ) - dlg h k (invModTwoPow k A)) := by
  have hsum := modTwoPow_dlg_add_dlg_invModTwoPow hk hspr hne hA
  have hzero : modTwoPow (k - 2) ((dlg h k A : ℤ) + dlg h k (invModTwoPow k A)) =
      modTwoPow (k - 2) 0 := by rw [hsum, modTwoPow_zero_right]
  have hz := (modTwoPow_eq_iff_zmod_eq (k - 2) _ 0).mp hzero
  have heq_zmod : ((dlg h k A : ℤ) : ZMod (2 ^ (k - 2))) =
      (((2 ^ (k - 2) : ℤ) - dlg h k (invModTwoPow k A) : ℤ) : ZMod (2 ^ (k - 2))) := by
    have h20 : (((2 ^ (k - 2) : ℕ) : ℤ) : ZMod (2 ^ (k - 2))) = 0 := by
      rw [Int.cast_natCast, natCast_self]
    push_cast at hz h20 ⊢
    linear_combination hz - h20
  have hmod_eq := (modTwoPow_eq_iff_zmod_eq (k - 2) _ _).mpr heq_zmod
  rwa [modTwoPow_of_lt (dlg_lt hk hspr hne A)] at hmod_eq

/-- Exact integer sum of discrete logarithms for nontrivial positive powers (`3 ≤ k`): if `h` is a
semi-primitive root modulo `2 ^ k` with `(h : ZMod (2 ^ k)) ≠ -1`, `A` is a positive power
`|A|_{2^k} = |h ^ e|_{2^k}` (`e < 2 ^ (k - 2)`), and `|A|_{2^k} ≠ 1`, then
`dlg h k A + dlg h k (invModTwoPow k A) = 2 ^ (k - 2)`. -/
theorem dlg_add_dlg_invModTwoPow_of_pos_pow {k : ℕ} (hk : 3 ≤ k) {h A : ℤ}
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hA_pos : IsPosPowerModTwoPow h k A) (hA1 : modTwoPow k A ≠ 1) :
    dlg h k A + dlg h k (invModTwoPow k A) = 2 ^ (k - 2) := by
  obtain ⟨e, he_lt, hAe⟩ := (isPosPowerModTwoPow_def h k A).mp hA_pos
  have he0 : e ≠ 0 := by
    rintro rfl
    exact hA1 (hAe.trans (by simpa using modTwoPow_one_of_one_le (by omega)))
  have hdlgA : dlg h k A = e := by
    rw [dlg_congr hAe]
    exact dlg_pow_of_lt hk hspr hne he_lt
  have hinv : invModTwoPow k A = modTwoPow k (h ^ (2 ^ (k - 2) - e)) := by
    rw [invModTwoPow_congr hAe]
    simpa using invModTwoPow_sign_mul_pow hk hspr 0 (le_of_lt he_lt)
  have hdlgB : dlg h k (invModTwoPow k A) = 2 ^ (k - 2) - e := by
    rw [hinv, dlg_modTwoPow]
    exact dlg_pow_of_lt hk hspr hne (by omega)
  rw [hdlgA, hdlgB]
  omega

/-- Unconditional `3 < k` integer sum of discrete logarithms for nontrivial positive powers. -/
theorem dlg_add_dlg_invModTwoPow_of_pos_pow_of_three_lt {k : ℕ} (hk : 3 < k) {h A : ℤ}
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k))
    (hA_pos : IsPosPowerModTwoPow h k A) (hA1 : modTwoPow k A ≠ 1) :
    dlg h k A + dlg h k (invModTwoPow k A) = 2 ^ (k - 2) :=
  dlg_add_dlg_invModTwoPow_of_pos_pow (by omega) hspr
    (intCast_ne_neg_one_of_three_lt hk hspr) hA_pos hA1

/-- Exact subtraction formula `dlg h k A = 2 ^ (k - 2) - dlg h k |A⁻¹|_{2^k}` for nontrivial
positive powers of `h` (`3 ≤ k`). -/
theorem dlg_eq_sub_dlg_invModTwoPow_of_pos_pow {k : ℕ} (hk : 3 ≤ k) {h A : ℤ}
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hA_pos : IsPosPowerModTwoPow h k A) (hA1 : modTwoPow k A ≠ 1) :
    dlg h k A = 2 ^ (k - 2) - dlg h k (invModTwoPow k A) := by
  have hsum := dlg_add_dlg_invModTwoPow_of_pos_pow hk hspr hne hA_pos hA1
  omega

/-- Exact integer sum of discrete logarithms for odd integers with `|A|_{2^k} ∉ {1, 2^k - 1}`
(`3 ≤ k`): `dlg h k A + dlg h k (invModTwoPow k A) = 2 ^ (k - 2)`. -/
theorem dlg_add_dlg_invModTwoPow_of_odd {k : ℕ} (hk : 3 ≤ k) {h A : ℤ}
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1) (hA : Odd A)
    (hA1 : modTwoPow k A ≠ 1) (hAm1 : modTwoPow k A ≠ 2 ^ k - 1) :
    dlg h k A + dlg h k (invModTwoPow k A) = 2 ^ (k - 2) := by
  have hk1 : 1 ≤ k := by omega
  have ha0 : dlg h k A ≠ 0 := fun h0 ↦ by
    rcases (dlg_eq_zero_iff_of_odd hk hspr hne hA).mp h0 with h1 | hm1
    · exact hA1 h1
    · exact hAm1 hm1
  have hb0 : dlg h k (invModTwoPow k A) ≠ 0 := fun h0 ↦ by
    have hB_odd : Odd (invModTwoPow k A : ℤ) := odd_invModTwoPow_of_odd hk1 hA
    have hinv_inv : invModTwoPow k (invModTwoPow k A) = modTwoPow k A :=
      invModTwoPow_invModTwoPow hA
    rcases (dlg_eq_zero_iff_of_odd hk hspr hne hB_odd).mp h0 with h1 | hm1
    · rw [modTwoPow_invModTwoPow] at h1
      rw [h1, Nat.cast_one, invModTwoPow_one_of_one_le hk1] at hinv_inv
      exact hA1 hinv_inv.symm
    · rw [modTwoPow_invModTwoPow] at hm1
      have hB_neg1 : modTwoPow k (invModTwoPow k A) = modTwoPow k (-1 : ℤ) := by
        rw [modTwoPow_invModTwoPow, hm1, modTwoPow_neg_of_odd hk1 odd_one,
          modTwoPow_one_of_one_le hk1]
      have hA_eq : modTwoPow k A = 2 ^ k - 1 := by
        rw [← hinv_inv, invModTwoPow_congr hB_neg1,
          invModTwoPow_eq_of_mul_eq_one odd_neg_one (b := -1) (by norm_num),
          modTwoPow_neg_of_odd hk1 odd_one, modTwoPow_one_of_one_le hk1]
      exact hAm1 hA_eq
  have ha_lt : dlg h k A < 2 ^ (k - 2) := dlg_lt hk hspr hne A
  have hb_lt : dlg h k (invModTwoPow k A) < 2 ^ (k - 2) :=
    dlg_lt hk hspr hne (invModTwoPow k A)
  have hmod := modTwoPow_dlg_add_dlg_invModTwoPow hk hspr hne hA
  rw [← Nat.cast_add, modTwoPow_natCast] at hmod
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hq1 : q = 1 := by
    have hpos_sum : 0 < dlg h k A + dlg h k (invModTwoPow k A) := by omega
    have hlt_sum : dlg h k A + dlg h k (invModTwoPow k A) < 2 ^ (k - 2) * 2 := by omega
    have hq_lt2 : q < 2 := Nat.lt_of_mul_lt_mul_left (hq ▸ hlt_sum)
    have hq_ne0 : q ≠ 0 := by
      rintro rfl
      omega
    omega
  rw [hq, hq1, mul_one]

/-- Boundary counterexample for the unguarded integer discrete-logarithm inverse sum at `A = 1`: at
`k = 4`, `h = 5`, and `A = 1 = 5 ^ 0`, `3 < 4`, `5` is a semi-primitive root modulo `16` with
`5 ≢ -1 (mod 16)`, and `A` is odd and a positive power `5 ^ 0`, yet
`dlg 5 4 1 + dlg 5 4 |1⁻¹|_{16} = 0 ≠ 4 = 2 ^ (4 - 2)`. -/
theorem counterexample_lemma4_at_one :
    3 < 4 ∧
      IsSemiPrimitiveRootMod 5 (2 ^ 4) ∧
      ((5 : ℤ) : ZMod (2 ^ 4)) ≠ -1 ∧
      Odd (1 : ℤ) ∧
      IsPosPowerModTwoPow 5 4 1 ∧
      dlg 5 4 1 + dlg 5 4 (invModTwoPow 4 1) ≠ 2 ^ (4 - 2) := by
  have hspr5 : IsSemiPrimitiveRootMod 5 (2 ^ 4) := isSemiPrimitiveRootMod_five (by decide)
  have hne5 : ((5 : ℤ) : ZMod (2 ^ 4)) ≠ -1 := by decide
  refine ⟨by decide, hspr5, hne5, odd_one, (isPosPowerModTwoPow_def 5 4 1).mpr ⟨0, by decide,
    by simp⟩, ?_⟩
  rw [invModTwoPow_one_of_one_le (by decide), Nat.cast_one, dlg_one (by decide) hspr5 hne5]
  decide

/-- Refutation of the unguarded universal integer sum identity `dlg h k A + dlg h k |A⁻¹|_{2^k} =
2 ^ (k - 2)` over all `k ≥ 3` and positive powers `A` of `h` (counterexample at `k = 4`, `h = 5`,
`A = 1`). -/
theorem not_lemma4_unrestricted :
    ¬ (∀ k : ℕ, 3 ≤ k → ∀ h A : ℤ, IsSemiPrimitiveRootMod h (2 ^ k) →
      IsPosPowerModTwoPow h k A →
        dlg h k A + dlg h k (invModTwoPow k A) = 2 ^ (k - 2)) := by
  intro H
  obtain ⟨_, hspr5, _, _, hpos, hne⟩ := counterexample_lemma4_at_one
  exact hne (H 4 (by decide) 5 1 hspr5 hpos)

/-- Half-period residue of a semi-primitive root (`3 < k`): for any semi-primitive root `h` modulo
`2 ^ k`, `|h ^ (2 ^ (k - 3))|_{2^k} = |2 ^ (k - 1) + 1|_{2^k}`. -/
theorem modTwoPow_pow_two_pow_sub_three {k : ℕ} {h : ℤ} (hk : 3 < k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) :
    modTwoPow k (h ^ (2 ^ (k - 3))) = modTwoPow k ((2 : ℤ) ^ (k - 1) + 1) := by
  rw [modTwoPow_eq_iff_zmod_eq]
  push_cast
  exact hspr.pow_two_pow_sub_three hk

/-- Discrete logarithm of the central involution `2 ^ (k - 1) + 1` (`3 < k`): for any
semi-primitive root `h` modulo `2 ^ k`, `dlg_{(h, k)}(2 ^ (k - 1) + 1) = 2 ^ (k - 3)`. -/
theorem dlg_two_pow_pred_add_one {k : ℕ} {h : ℤ} (hk : 3 < k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) :
    dlg h k ((2 : ℤ) ^ (k - 1) + 1) = 2 ^ (k - 3) := by
  have hne : (h : ZMod (2 ^ k)) ≠ -1 := intCast_ne_neg_one_of_three_lt hk hspr
  rw [dlg_congr (modTwoPow_pow_two_pow_sub_three hk hspr).symm]
  exact dlg_pow_of_lt (by omega) hspr hne
    (Nat.pow_lt_pow_right Nat.one_lt_two (by omega : k - 3 < k - 2))

/-- Digit inheritance of `dlg` (reduction form): for `3 ≤ i ≤ k`, `h` a semi-primitive root modulo
`2 ^ k` with `(h : ZMod (2 ^ k)) ≠ -1`, and any odd integer `x`, reducing `dlg h k x` modulo
`2 ^ (i - 2)` yields `dlg h i x`. -/
theorem modTwoPow_dlg_eq_dlg_of_le {k i : ℕ} {h x : ℤ} (hi : 3 ≤ i) (hik : i ≤ k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1) (hx : Odd x) :
    modTwoPow (i - 2) (dlg h k x) = dlg h i x := by
  obtain ⟨hspr_i, hne_i⟩ := hspr.of_le hi hik hne
  set e := dlg h k x
  set r := e % 2 ^ (i - 2)
  have hr_lt : r < 2 ^ (i - 2) := Nat.mod_lt _ (Nat.two_pow_pos (i - 2))
  have hpow_i : (h : ZMod (2 ^ i)) ^ e = (h : ZMod (2 ^ i)) ^ r := by
    have hpow_one : (h : ZMod (2 ^ i)) ^ (2 ^ (i - 2)) = 1 := by
      have hu := hspr_i.isSemiPrimitiveRoot_unit.pow_totient_div_two
      rw [totient_two_pow_div_two_eq hi] at hu
      simpa [Units.val_pow_eq_pow_val, hspr_i.coe_unit] using congrArg Units.val hu
    exact pow_eq_pow_mod e hpow_one
  have hmod_pow_i : modTwoPow i (h ^ e) = modTwoPow i (h ^ r) := by
    rw [modTwoPow_eq_iff_zmod_eq]
    simpa using hpow_i
  have hx_i : modTwoPow i x = modTwoPow i (h ^ r) ∨ modTwoPow i x = modTwoPow i (-(h ^ r)) := by
    rcases modTwoPow_eq_pow_dlg_or_neg (le_trans hi hik) hspr hne hx with hpos | hneg
    · left
      have hred : modTwoPow i x = modTwoPow i (h ^ e) := by
        rw [← modTwoPow_modTwoPow_of_le hik x, ← modTwoPow_modTwoPow_of_le hik (h ^ e), hpos]
      exact hred.trans hmod_pow_i
    · right
      have hred : modTwoPow i x = modTwoPow i (-(h ^ e)) := by
        rw [← modTwoPow_modTwoPow_of_le hik x, ← modTwoPow_modTwoPow_of_le hik (-(h ^ e)), hneg]
      exact hred.trans (modTwoPow_neg_congr hmod_pow_i)
  have hdlg_i : dlg h i x = r :=
    (dlg_eq_iff_of_odd hi hspr_i hne_i hx).mpr ⟨hr_lt, hx_i⟩
  rw [hdlg_i, modTwoPow_natCast]

/-- Unconditional `3 < k` reduction form of digit inheritance of `dlg` (`3 ≤ i ≤ k`). -/
theorem modTwoPow_dlg_eq_dlg_of_lt {k i : ℕ} {h x : ℤ} (hi : 3 ≤ i) (hik : i ≤ k) (hk : 3 < k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hx : Odd x) :
    modTwoPow (i - 2) (dlg h k x) = dlg h i x :=
  modTwoPow_dlg_eq_dlg_of_le hi hik hspr (intCast_ne_neg_one_of_three_lt hk hspr) hx

/-- Digit inheritance of `dlg` (congruence form): for `3 ≤ i ≤ k` and odd `x, y`, if `x` and `y`
share the same low-order `i` bits (`|x|_{2^i} = |y|_{2^i}`), then `dlg h k x` and `dlg h k y` share
the same low-order `i - 2` bits. -/
theorem modTwoPow_dlg_eq_of_modTwoPow_eq {k i : ℕ} {h x y : ℤ} (hi : 3 ≤ i) (hik : i ≤ k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hx : Odd x) (hy : Odd y) (hxy : modTwoPow i x = modTwoPow i y) :
    modTwoPow (i - 2) (dlg h k x) = modTwoPow (i - 2) (dlg h k y) := by
  rw [modTwoPow_dlg_eq_dlg_of_le hi hik hspr hne hx,
    modTwoPow_dlg_eq_dlg_of_le hi hik hspr hne hy, dlg_congr hxy]

/-- Unconditional `3 < k` congruence form of digit inheritance of `dlg`. -/
theorem modTwoPow_dlg_eq_of_modTwoPow_eq_of_three_lt {k i : ℕ} {h x y : ℤ}
    (hi : 3 ≤ i) (hik : i ≤ k) (hk : 3 < k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k))
    (hx : Odd x) (hy : Odd y) (hxy : modTwoPow i x = modTwoPow i y) :
    modTwoPow (i - 2) (dlg h k x) = modTwoPow (i - 2) (dlg h k y) :=
  modTwoPow_dlg_eq_of_modTwoPow_eq hi hik hspr
    (intCast_ne_neg_one_of_three_lt hk hspr) hx hy hxy

/-- Bit-level digit inheritance of `dlg`: for `3 ≤ i ≤ k`, odd `x, y` with
`modTwoPow i x = modTwoPow i y`, and every bit index `j < i - 2`, the `j`-th binary digits of
`dlg h k x` and `dlg h k y` agree. -/
theorem modTwoPowBit_dlg_eq_of_modTwoPow_eq {k i j : ℕ} {h x y : ℤ}
    (hi : 3 ≤ i) (hik : i ≤ k) (hj : j < i - 2)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hx : Odd x) (hy : Odd y) (hxy : modTwoPow i x = modTwoPow i y) :
    modTwoPowBit (k - 2) (dlg h k x) j = modTwoPowBit (k - 2) (dlg h k y) j := by
  have hik2 : i - 2 ≤ k - 2 := by omega
  rw [← modTwoPowBit_of_lt_of_le hj hik2 (dlg h k x),
    ← modTwoPowBit_of_lt_of_le hj hik2 (dlg h k y)]
  exact modTwoPowBit_congr (modTwoPow_dlg_eq_of_modTwoPow_eq hi hik hspr hne hx hy hxy) j

/-- Unconditional `3 < k` bit-level digit inheritance of `dlg`: for `3 ≤ i ≤ k` with `3 < k`,
odd `x, y` with `modTwoPow i x = modTwoPow i y`, and every bit index `j < i - 2`, the `j`-th binary
digits of `dlg h k x` and `dlg h k y` agree. -/
theorem modTwoPowBit_dlg_eq_of_modTwoPow_eq_of_three_lt {k i j : ℕ} {h x y : ℤ}
    (hi : 3 ≤ i) (hik : i ≤ k) (hk : 3 < k) (hj : j < i - 2)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k))
    (hx : Odd x) (hy : Odd y) (hxy : modTwoPow i x = modTwoPow i y) :
    modTwoPowBit (k - 2) (dlg h k x) j = modTwoPowBit (k - 2) (dlg h k y) j :=
  modTwoPowBit_dlg_eq_of_modTwoPow_eq hi hik hj hspr
    (intCast_ne_neg_one_of_three_lt hk hspr) hx hy hxy

/-- Single-bit lifting dichotomy for `dlg` from `2 ^ (k - 1)` to `2 ^ k` (`3 < k`): for any
semi-primitive root `h` modulo `2 ^ k` and any odd integer `A`, either `dlg h k A = dlg h (k - 1) A`
or `dlg h k A = dlg h (k - 1) A + 2 ^ (k - 3)`. -/
theorem dlg_eq_or_eq_add_two_pow {k : ℕ} {h A : ℤ} (hk : 3 < k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hA : Odd A) :
    dlg h k A = dlg h (k - 1) A ∨ dlg h k A = dlg h (k - 1) A + 2 ^ (k - 3) := by
  have hk_sub1 : 3 ≤ k - 1 := by omega
  have hle_sub1 : k - 1 ≤ k := by omega
  have hmod_eq : dlg h k A % 2 ^ (k - 3) = dlg h (k - 1) A := by
    have hred := modTwoPow_dlg_eq_dlg_of_lt hk_sub1 hle_sub1 hk hspr hA
    rw [show k - 1 - 2 = k - 3 by omega, modTwoPow_natCast] at hred
    exact hred
  let q := dlg h k A / 2 ^ (k - 3)
  have hlt : dlg h k A < 2 ^ (k - 2) := dlg_lt_of_three_lt hk hspr A
  have hq_lt2 : q < 2 := by
    dsimp [q]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (k - 3)),
      show 2 * 2 ^ (k - 3) = 2 ^ (k - 2) by
        rw [mul_comm, ← pow_succ, show k - 3 + 1 = k - 2 by omega]]
    exact hlt
  have hdecomp : dlg h (k - 1) A + 2 ^ (k - 3) * q = dlg h k A := by
    rw [← hmod_eq]
    exact Nat.mod_add_div (dlg h k A) (2 ^ (k - 3))
  have hq01 : q = 0 ∨ q = 1 := by
    rcases q with _ | _ | q'
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso; exact Nat.not_lt_zero q' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hq_lt2))
  rcases hq01 with hq0 | hq1
  · left
    rw [hq0, mul_zero, add_zero] at hdecomp
    exact hdecomp.symm
  · right
    rw [hq1, mul_one] at hdecomp
    exact hdecomp.symm

end Papers.arxiv_2211_09163

end
