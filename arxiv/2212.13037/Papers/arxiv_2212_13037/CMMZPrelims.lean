module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Tang, Yue Zhou, "Equivalence and
   automorphism groups of two families of maximum scattered linear sets", arXiv:2212.13037,
   https://arxiv.org/abs/2212.13037, DOI: https://doi.org/10.1360/SSM-2022-0073. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_13037.CoeffTripleInvariant
public import Papers.arxiv_2212_13037.Preliminaries

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import TauCeti.NumberTheory.LegendreSymbol.Five

/-!
# Section 3 Preliminaries: Quadratic Roots of $X^2 + X - 1$ Over Finite Fields (`lem:f_1,3,5`)

Formalization of finite-field characteristic/order helpers modulo $2$ and $5$, the quadratic
character of $5$ over odd finite fields, Lemma `lem:f_1,3,5` (`main.tex` lines 245--271), and
general $q$-polynomial/slope scaling helpers from Section 3 of Wei Tang and Yue Zhou,
*Equivalence and automorphism groups of two families of maximum scattered linear sets*
(`arXiv:2212.13037`).

## Main declarations

* `Papers.arxiv_2212_13037.odd_natCard_iff_ringChar_ne_two`,
  `Papers.arxiv_2212_13037.odd_natCard_iff_two_ne_zero`,
  `Papers.arxiv_2212_13037.natCard_mod_five_eq_zero_iff`,
  `Papers.arxiv_2212_13037.ringChar_mod_five_eq_zero_iff`,
  `Papers.arxiv_2212_13037.natCard_mod_five_of_ringChar_mod_five`,
  `Papers.arxiv_2212_13037.isSquare_five_iff_natCard_mod_five`,
  `Papers.arxiv_2212_13037.isSquare_five_iff_exists_sq_add_eq_one`
* `Papers.arxiv_2212_13037.mem_bot_of_sq_add_eq_one`,
  `Papers.arxiv_2212_13037.mem_frobeniusPow_two_sdiff_bot_of_sq_add_eq_one`,
  `Papers.arxiv_2212_13037.eq_two_of_natCard_mod_five_zero_of_sq_add_eq_one`,
  `Papers.arxiv_2212_13037.pow_two_mul_natCard_sub_one_eq_iff` (`lem:f_1,3,5`)
* `Papers.arxiv_2212_13037.pow_natCard_cube_sub_sq_add_eq`,
  `Papers.arxiv_2212_13037.ringAut_eq_self_of_char_mod_five`,
  `Papers.arxiv_2212_13037.exists_ringAut_mul_eq_neg_one_of_char_mod_five`,
  `Papers.arxiv_2212_13037.qCoeffs_add_smul_id`,
  `Papers.arxiv_2212_13037.qCoeffs_smul_eq`,
  `Papers.arxiv_2212_13037.qLinearSet_smul_of_qLinearSet_eq`,
  `Papers.arxiv_2212_13037.cmmz_eq_of_pow_mul_eq`

## Source correspondence

* `main.tex` lines 245--271: Lemma `lem:f_1,3,5`.

## Formalization Notes

None (all results in `lem:f_1,3,5` hold as stated; `ringAut_eq_self_of_char_mod_five` and
`exists_ringAut_mul_eq_neg_one_of_char_mod_five` separate `ringChar F % 5` from `Nat.card F % 5`
for later Section 3 errata handling).
-/

public section

namespace Papers.arxiv_2212_13037

/-! ### 1. Finite-Field Characteristic and Quadratic Character of $5$ -/

private lemma exists_natCard_eq_ringChar_pow (F : Type*) [Field F] [Finite F] :
    ∃ m : ℕ+, Nat.Prime (ringChar F) ∧ Nat.card F = ringChar F ^ (m : ℕ) := by
  let _ : Fintype F := Fintype.ofFinite F
  have hp : Nat.Prime (ringChar F) := CharP.char_is_prime F (ringChar F)
  obtain ⟨m, _, hm_card⟩ := FiniteField.card F (ringChar F)
  exact ⟨m, hp, by rw [Nat.card_eq_fintype_card, hm_card]⟩

section FieldCharHelpers

variable {F : Type*} [Field F] [Finite F]

/-- `Odd (Nat.card F)` holds iff `ringChar F ≠ 2`. -/
theorem odd_natCard_iff_ringChar_ne_two :
    Odd (Nat.card F) ↔ ringChar F ≠ 2 := by
  obtain ⟨m, hp, hcard⟩ := exists_natCard_eq_ringChar_pow F
  rw [hcard]
  constructor
  · intro hodd h2
    rw [h2] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) (even_two.pow_of_ne_zero m.ne_zero)
  · intro hne2
    exact (hp.odd_of_ne_two hne2).pow

/-- `Odd (Nat.card F)` holds iff `(2 : F) ≠ 0`. -/
theorem odd_natCard_iff_two_ne_zero :
    Odd (Nat.card F) ↔ (2 : F) ≠ 0 := by
  rw [odd_natCard_iff_ringChar_ne_two]
  have hp : Nat.Prime (ringChar F) := CharP.char_is_prime F (ringChar F)
  constructor
  · intro hne2 h2
    have hdvd : ringChar F ∣ 2 := (CharP.cast_eq_zero_iff F (ringChar F) 2).mp (by simpa using h2)
    exact hne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  · intro h2 heq
    apply h2
    have h0 : ((2 : ℕ) : F) = 0 := (CharP.cast_eq_zero_iff F (ringChar F) 2).mpr (by rw [heq])
    simpa using h0

/-- `Nat.card F % 5 = 0 ↔ (5 : F) = 0`. -/
theorem natCard_mod_five_eq_zero_iff :
    Nat.card F % 5 = 0 ↔ (5 : F) = 0 := by
  obtain ⟨m, hp, hcard⟩ := exists_natCard_eq_ringChar_pow F
  rw [hcard, ← Nat.dvd_iff_mod_eq_zero]
  have h5_iff : (5 : F) = 0 ↔ ringChar F ∣ 5 := by
    simpa using CharP.cast_eq_zero_iff F (ringChar F) 5
  rw [h5_iff]
  constructor
  · intro hdvd
    rw [(Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp
      (Nat.Prime.dvd_of_dvd_pow Nat.prime_five hdvd)]
  · intro hdvd
    rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp hdvd]
    exact dvd_pow_self 5 m.ne_zero

/-- `ringChar F % 5 = 0 ↔ (5 : F) = 0`. -/
theorem ringChar_mod_five_eq_zero_iff :
    ringChar F % 5 = 0 ↔ (5 : F) = 0 := by
  have hp : Nat.Prime (ringChar F) := CharP.char_is_prime F (ringChar F)
  rw [← Nat.dvd_iff_mod_eq_zero]
  have h5_iff : (5 : F) = 0 ↔ ringChar F ∣ 5 := by
    simpa using CharP.cast_eq_zero_iff F (ringChar F) 5
  rw [h5_iff]
  exact ⟨fun hd ↦ by rw [(Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp hd],
    fun hd ↦ by rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp hd]⟩

private lemma two_mul_pred_dvd_sq_sub_one_pow {p : ℕ} (hp : Odd p) (k : ℕ) :
    2 * (p - 1) ∣ p ^ (2 * k) - 1 := by
  have hp1 : 1 ≤ p := hp.pos
  obtain ⟨s, hs⟩ : 2 ∣ p + 1 := by rcases hp with ⟨t, rfl⟩; exact ⟨t + 1, by ring⟩
  have h1 : 2 * (p - 1) ∣ p ^ 2 - 1 := by
    refine ⟨s, ?_⟩
    have hmul : (p - 1) * (p + 1) = p ^ 2 - 1 := by
      zify [hp1, show 1 ≤ p ^ 2 from Nat.one_le_pow 2 p hp1]; ring
    rw [← hmul, hs]; ring
  have h2 : p ^ 2 - 1 ∣ (p ^ 2) ^ k - 1 := by
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (p ^ 2) 1 k
  rw [← pow_mul] at h2
  exact dvd_trans h1 h2

private lemma zmod5_pow_four : ∀ x : ZMod 5, x ≠ 0 → x ^ 4 = 1 := by decide

private lemma zmod5_sq_cases : ∀ x : ZMod 5, x ≠ 0 → x ^ 2 = 1 ∨ x ^ 2 = 4 := by decide

private lemma zmod5_cube_cases :
    ∀ x : ZMod 5, x ≠ 0 → ((x ^ 3).val = 1 ∨ (x ^ 3).val = 4 ↔ x.val = 1 ∨ x.val = 4) := by
  decide

private lemma zmod_five_pow_even {p : ℕ} (hp5 : p % 5 ≠ 0) (k : ℕ) :
    (p ^ (2 * k)) % 5 = 1 ∨ (p ^ (2 * k)) % 5 = 4 := by
  have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hne : (p : ZMod 5) ≠ 0 := fun h0 ↦ by
    rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero] at h0; exact hp5 h0
  have hsq := zmod5_sq_cases ((p : ZMod 5) ^ k) (pow_ne_zero k hne)
  have hcast : ((p ^ (2 * k) : ℕ) : ZMod 5) = ((p : ZMod 5) ^ k) ^ 2 := by
    push_cast; rw [mul_comm 2 k, pow_mul]
  rw [← ZMod.val_natCast 5 (p ^ (2 * k)), hcast]
  rcases hsq with h1 | h4
  · left; rw [h1]; rfl
  · right; rw [h4]; rfl

private lemma zmod_five_pow_odd_iff {p : ℕ} (hp5 : p % 5 ≠ 0) (k : ℕ) :
    ((p ^ (2 * k + 1)) % 5 = 1 ∨ (p ^ (2 * k + 1)) % 5 = 4) ↔ (p % 5 = 1 ∨ p % 5 = 4) := by
  have hne : (p : ZMod 5) ≠ 0 := fun h0 ↦ by
    rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero] at h0; exact hp5 h0
  have hcast : ((p ^ (2 * k + 1) : ℕ) : ZMod 5) = (p : ZMod 5) * ((p : ZMod 5) ^ 2) ^ k := by
    push_cast; rw [pow_succ', pow_mul]
  rw [← ZMod.val_natCast 5 (p ^ (2 * k + 1)), ← ZMod.val_natCast 5 p, hcast]
  have hp4 := zmod5_pow_four (p : ZMod 5) hne
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hpow : ((p : ZMod 5) ^ 2) ^ (t + t) = 1 := by
      rw [← pow_mul, show 2 * (t + t) = 4 * t by ring, pow_mul, hp4, one_pow]
    rw [hpow, mul_one]
  · have hpow : ((p : ZMod 5) ^ 2) ^ (2 * t + 1) = (p : ZMod 5) ^ 2 := by
      rw [pow_succ, ← pow_mul, show 2 * (2 * t) = 4 * t by ring, pow_mul, hp4, one_pow, one_mul]
    rw [hpow, ← pow_succ']
    exact zmod5_cube_cases (p : ZMod 5) hne

/-- If `ringChar F % 5 ∈ {0, 1, 4}`, then `Nat.card F % 5 ∈ {0, 1, 4}` (specifically preserving
`% 5 = 0` and mapping `% 5 ∈ {1, 4}` into `{1, 4}`). -/
theorem natCard_mod_five_of_ringChar_mod_five
    (hchar : ringChar F % 5 = 0 ∨ ringChar F % 5 = 1 ∨ ringChar F % 5 = 4) :
    Nat.card F % 5 = 0 ∨ Nat.card F % 5 = 1 ∨ Nat.card F % 5 = 4 := by
  rcases hchar with h0 | h14
  · left; exact (natCard_mod_five_eq_zero_iff (F := F)).mpr (ringChar_mod_five_eq_zero_iff.mp h0)
  · right
    obtain ⟨m, _, hcard⟩ := exists_natCard_eq_ringChar_pow F
    have hp5_mod : ringChar F % 5 ≠ 0 := by omega
    rcases Nat.even_or_odd (m : ℕ) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hcard, show (m : ℕ) = 2 * k by omega]; exact zmod_five_pow_even hp5_mod k
    · rw [hcard, show (m : ℕ) = 2 * k + 1 by omega, zmod_five_pow_odd_iff hp5_mod k]
      exact h14

/-- Quadratic character of $5$ in an odd-order finite field $F$:
`IsSquare (5 : F) ↔ Nat.card F % 5 = 0 ∨ Nat.card F % 5 = 1 ∨ Nat.card F % 5 = 4`. -/
theorem isSquare_five_iff_natCard_mod_five (hodd : Odd (Nat.card F)) :
    IsSquare (5 : F) ↔
      Nat.card F % 5 = 0 ∨ Nat.card F % 5 = 1 ∨ Nat.card F % 5 = 4 := by
  let _ : Fintype F := Fintype.ofFinite F
  set p := ringChar F
  have hp : Nat.Prime p := CharP.char_is_prime F p
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hp_ne2 : p ≠ 2 := odd_natCard_iff_ringChar_ne_two.mp hodd
  have hp_odd : Odd p := hp.odd_of_ne_two hp_ne2
  obtain ⟨m, _, hm_card⟩ := FiniteField.card F p
  have hcard : Nat.card F = p ^ (m : ℕ) := by rw [Nat.card_eq_fintype_card, hm_card]
  by_cases hp5 : p = 5
  · have h50 : (5 : F) = 0 := by
      simpa using (CharP.cast_eq_zero_iff F p 5).mpr (by rw [hp5])
    have hmod0 : Nat.card F % 5 = 0 := natCard_mod_five_eq_zero_iff.mpr h50
    rw [h50]
    exact ⟨fun _ ↦ Or.inl hmod0, fun _ ↦ IsSquare.zero⟩
  · have hp5_mod : p % 5 ≠ 0 := fun h0 ↦
      hp5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    have h5F_ne0 : (5 : F) ≠ 0 := fun h0 ↦ by
      have hmod0 := natCard_mod_five_eq_zero_iff.mpr h0
      rw [hcard, ← Nat.dvd_iff_mod_eq_zero] at hmod0
      exact hp5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp
        (Nat.Prime.dvd_of_dvd_pow Nat.prime_five hmod0)).symm
    have hmod_ne0 : Nat.card F % 5 ≠ 0 := fun h0 ↦ h5F_ne0 (natCard_mod_five_eq_zero_iff.mp h0)
    have h5Z_ne0' : ((5 : ℕ) : ZMod p) ≠ 0 := fun h0 ↦ by
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact hp5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp h0)
    have h5Z_ne0 : (5 : ZMod p) ≠ 0 := h5Z_ne0'
    let _ : Algebra (ZMod p) F := ZMod.algebra F p
    have halg5 : algebraMap (ZMod p) F (5 : ZMod p) = (5 : F) := map_ofNat _ 5
    have hflt : (5 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h5Z_ne0
    rcases Nat.even_or_odd (m : ℕ) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk2 : (m : ℕ) = 2 * k := by omega
      obtain ⟨r, hr⟩ := two_mul_pred_dvd_sq_sub_one_pow hp_odd k
      have hhalf : p ^ (2 * k) / 2 = (p - 1) * r := by
        have hodd_pow : Odd (p ^ (2 * k)) := hp_odd.pow
        have hsub : p ^ (2 * k) - 1 = 2 * ((p - 1) * r) := by linarith
        omega
      have hsqF : IsSquare (5 : F) := by
        rw [FiniteField.isSquare_iff hp_ne2 h5F_ne0, hm_card, hk2, hhalf, ← halg5,
          ← map_pow, pow_mul, hflt, one_pow, map_one]
      have hmod14 := zmod_five_pow_even hp5_mod k
      rw [hcard, hk2]
      exact ⟨fun _ ↦ Or.inr hmod14, fun _ ↦ hsqF⟩
    · have hk2 : (m : ℕ) = 2 * k + 1 := by omega
      obtain ⟨r, hr⟩ := two_mul_pred_dvd_sq_sub_one_pow hp_odd k
      have hhalf : p ^ (2 * k + 1) / 2 = (p - 1) * (p * r) + p / 2 := by
        have hpos_p : 1 ≤ p := hp.pos
        have hpos_2k : 1 ≤ p ^ (2 * k) := Nat.one_le_pow _ p hp.pos
        have hpos_2k1 : 1 ≤ p ^ (2 * k + 1) := Nat.one_le_pow _ p hp.pos
        have hsub : p ^ (2 * k + 1) - 1 = p * (p ^ (2 * k) - 1) + (p - 1) := by
          zify [hpos_p, hpos_2k, hpos_2k1]; rw [pow_succ']; ring
        have hp_mod2 : p - 1 = 2 * (p / 2) := by rcases hp_odd with ⟨t, ht⟩; omega
        rw [hr] at hsub
        have h2odd : p ^ (2 * k + 1) = 2 * ((p - 1) * (p * r) + p / 2) + 1 := by
          calc p ^ (2 * k + 1) = (p ^ (2 * k + 1) - 1) + 1 := (Nat.sub_add_cancel hpos_2k1).symm
            _ = p * (2 * (p - 1) * r) + (p - 1) + 1 := by rw [hsub]
            _ = 2 * ((p - 1) * (p * r)) + 2 * (p / 2) + 1 := by rw [hp_mod2]; ring
            _ = 2 * ((p - 1) * (p * r) + p / 2) + 1 := by ring
        rw [h2odd]; omega
      have hpow_eq : (5 : F) ^ (Fintype.card F / 2) =
          algebraMap (ZMod p) F (((5 : ℕ) : ZMod p) ^ (Fintype.card (ZMod p) / 2)) := by
        calc (5 : F) ^ (Fintype.card F / 2)
            = algebraMap (ZMod p) F (((5 : ℕ) : ZMod p) ^ (p ^ (2 * k + 1) / 2)) := by
                rw [hm_card, hk2, map_pow, map_natCast, Nat.cast_ofNat]
          _ = algebraMap (ZMod p) F
                (((5 : ZMod p) ^ (p - 1)) ^ (p * r) * (5 : ZMod p) ^ (p / 2)) := by
                rw [Nat.cast_ofNat, hhalf, pow_add, pow_mul]
          _ = algebraMap (ZMod p) F (((5 : ℕ) : ZMod p) ^ (Fintype.card (ZMod p) / 2)) := by
                rw [hflt, one_pow, one_mul, ZMod.card p, Nat.cast_ofNat]
      have hsq_iff : IsSquare (5 : F) ↔ IsSquare ((5 : ℕ) : ZMod p) := by
        rw [FiniteField.isSquare_iff hp_ne2 h5F_ne0,
          FiniteField.isSquare_iff (by simpa [ZMod.ringChar_zmod_n] using hp_ne2) h5Z_ne0',
          hpow_eq]
        exact ⟨fun h ↦ (algebraMap (ZMod p) F).injective (h.trans (map_one _).symm),
          fun h ↦ by rw [h, map_one]⟩
      have hleg_eq : legendreSym p ((5 : ℕ) : ℤ) = legendreSym p 5 := rfl
      rw [hsq_iff, ← legendreSym.eq_one_iff' p h5Z_ne0', hleg_eq,
        TauCeti.legendreSym_five_eq_one_iff hp_ne2, hcard, hk2, ← zmod_five_pow_odd_iff hp5_mod k]
      exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left (by rwa [hcard, hk2] at hmod_ne0)⟩

/-- Over an odd-order finite field `F`, `5` is a square in `F` iff `X^2 + X - 1` has a root
in `F`. -/
theorem isSquare_five_iff_exists_sq_add_eq_one (hodd : Odd (Nat.card F)) :
    IsSquare (5 : F) ↔ ∃ x : F, x ^ 2 + x = 1 := by
  have h2 : (2 : F) ≠ 0 := odd_natCard_iff_two_ne_zero.mp hodd
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨(u - 1) / 2, ?_⟩
    field_simp [h2]
    linear_combination -hu
  · rintro ⟨x, hx⟩
    exact ⟨2 * x + 1, by linear_combination -4 * hx⟩

end FieldCharHelpers

section PureQuadraticRoots

variable {E : Type*} [Field E]

/-- Any two roots `x₁, x₂ : E` of `x ^ 2 + x = 1` satisfy `x₁ = x₂ ∨ x₁ = -1 - x₂`. -/
theorem eq_or_eq_neg_sub_one_of_sq_add_eq_one {x₁ x₂ : E}
    (hx₁ : x₁ ^ 2 + x₁ = 1) (hx₂ : x₂ ^ 2 + x₂ = 1) :
    x₁ = x₂ ∨ x₁ = -1 - x₂ := by
  have hfac : (x₁ - x₂) * (x₁ + x₂ + 1) = 0 := by
    calc (x₁ - x₂) * (x₁ + x₂ + 1) = (x₁ ^ 2 + x₁) - (x₂ ^ 2 + x₂) := by ring
      _ = 0 := by rw [hx₁, hx₂, sub_self]
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left; exact sub_eq_zero.mp h1
  · right; linear_combination h2

/-- Any root `x : E` of `x ^ 2 + x = 1` is nonzero. -/
theorem ne_zero_of_sq_add_eq_one {x : E} (hx : x ^ 2 + x = 1) : x ≠ 0 := by
  intro h0
  rw [h0, zero_pow two_ne_zero, zero_add] at hx
  exact zero_ne_one hx

/-- Any root `x : E` of `x ^ 2 + x = 1` is not equal to `1`. -/
theorem ne_one_of_sq_add_eq_one {x : E} (hx : x ^ 2 + x = 1) : x ≠ 1 := by
  intro h1
  rw [h1] at hx
  have : (1 : E) = 0 := by linear_combination hx
  exact one_ne_zero this

/-- For `x₁ ^ 2 + x₁ = 1`, `x₁ * x₂ = -1 ↔ x₂ = -1 - x₁`. -/
theorem mul_eq_neg_one_iff_of_sq_add_eq_one {x₁ x₂ : E} (hx₁ : x₁ ^ 2 + x₁ = 1) :
    x₁ * x₂ = -1 ↔ x₂ = -1 - x₁ := by
  constructor
  · intro hmul
    apply mul_left_cancel₀ (ne_zero_of_sq_add_eq_one hx₁)
    rw [hmul]
    linear_combination hx₁
  · rintro rfl
    linear_combination -hx₁

end PureQuadraticRoots

/-! ### 2. Subfield Membership and Power Injectivity (`lem:f_1,3,5`) -/

section QuadraticRoots

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

/-- `lem:f_1,3,5` part (i) (`main.tex` line 248): if `q` is odd and `q % 5 ∈ {0, 1, 4}`,
any `x : E` with `x ^ 2 + x = 1` belongs to `⊥ : IntermediateField F E` (i.e., `x ^ q = x`). -/
theorem mem_bot_of_sq_add_eq_one (hodd : Odd (Nat.card F))
    (hmod : Nat.card F % 5 = 0 ∨ Nat.card F % 5 = 1 ∨ Nat.card F % 5 = 4)
    {x : E} (hx : x ^ 2 + x = 1) :
    x ∈ (⊥ : IntermediateField F E) := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  obtain ⟨x₀F, hx₀F⟩ := (isSquare_five_iff_exists_sq_add_eq_one (F := F) hodd).mp
    ((isSquare_five_iff_natCard_mod_five (F := F) hodd).mpr hmod)
  let x₀ : E := algebraMap F E x₀F
  have hx₀ : x₀ ^ 2 + x₀ = 1 := by
    calc x₀ ^ 2 + x₀ = algebraMap F E (x₀F ^ 2 + x₀F) := by simp [x₀]
      _ = 1 := by rw [hx₀F, map_one]
  rcases eq_or_eq_neg_sub_one_of_sq_add_eq_one hx hx₀ with rfl | rfl
  · exact IntermediateField.algebraMap_mem ⊥ x₀F
  · exact IntermediateField.sub_mem _ (IntermediateField.neg_mem _ (IntermediateField.one_mem _))
      (IntermediateField.algebraMap_mem ⊥ x₀F)

/-- When `q` is odd and `q % 5 ∈ {2, 3}`, any root `x : E` of `x ^ 2 + x = 1` satisfies
`x ^ Nat.card F = -1 - x`. -/
theorem pow_natCard_eq_neg_sub_one_of_mod_five_two_three (hodd : Odd (Nat.card F))
    (hmod : Nat.card F % 5 = 2 ∨ Nat.card F % 5 = 3)
    {x : E} (hx : x ^ 2 + x = 1) :
    x ^ Nat.card F = -1 - x := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have hnot_sq : ¬ IsSquare (5 : F) := by
    rw [isSquare_five_iff_natCard_mod_five (F := F) hodd]
    rcases hmod with h2 | h3 <;> omega
  have hnot_bot : x ∉ (⊥ : IntermediateField F E) := by
    intro hmem
    obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp hmem
    have ha : a ^ 2 + a = 1 := (algebraMap F E).injective (by simpa using hx)
    exact hnot_sq ⟨2 * a + 1, by linear_combination -4 * ha⟩
  have hpow_ne : x ^ Nat.card F ≠ x := by
    intro hpow
    apply hnot_bot
    rw [← IntermediateField.frobeniusPow_one (K := F) (L := E),
      IntermediateField.mem_frobeniusPow, pow_one]
    exact hpow
  have hx_frob : (x ^ Nat.card F) ^ 2 + x ^ Nat.card F = 1 := by
    rw [← pow_mul, mul_comm (Nat.card F) 2, pow_mul, ← Projectivization.qFrob_apply F E (x ^ 2),
      ← Projectivization.qFrob_apply F E x, ← map_add, hx, map_one]
  exact (eq_or_eq_neg_sub_one_of_sq_add_eq_one hx_frob hx).resolve_left hpow_ne

/-- `lem:f_1,3,5` part (ii) (`main.tex` line 249): if `q` is odd and `q % 5 ∈ {2, 3}`,
any `x : E` with `x ^ 2 + x = 1` lies in `IntermediateField.frobeniusPow F E 2 \ ⊥`. -/
theorem mem_frobeniusPow_two_sdiff_bot_of_sq_add_eq_one [Finite F] (hodd : Odd (Nat.card F))
    (hmod : Nat.card F % 5 = 2 ∨ Nat.card F % 5 = 3)
    {x : E} (hx : x ^ 2 + x = 1) :
    x ∈ IntermediateField.frobeniusPow F E 2 ∧ x ∉ (⊥ : IntermediateField F E) := by
  have hpow1 := pow_natCard_eq_neg_sub_one_of_mod_five_two_three hodd hmod hx
  have hnot_bot : x ∉ (⊥ : IntermediateField F E) := by
    intro hmem
    have hpow_eq : x ^ Nat.card F = x := by
      rwa [← IntermediateField.frobeniusPow_one (K := F) (L := E),
        IntermediateField.mem_frobeniusPow, pow_one] at hmem
    rw [hpow1] at hpow_eq
    have h5E : (5 : E) = 0 := by
      have h2x : 2 * x + 1 = 0 := by linear_combination -hpow_eq
      linear_combination (2 * x + 1) * h2x - 4 * hx
    have h5F : (5 : F) = 0 := (algebraMap F E).injective (by rw [map_ofNat, map_zero, h5E])
    have hmod0 := (natCard_mod_five_eq_zero_iff (F := F)).mpr h5F
    rcases hmod with h2 | h3 <;> omega
  have hpow2 : x ^ (Nat.card F ^ 2) = x := by
    calc x ^ (Nat.card F ^ 2) = (x ^ Nat.card F) ^ Nat.card F := by rw [← pow_mul, sq]
      _ = (-1 - x) ^ Nat.card F := by rw [hpow1]
      _ = (Projectivization.qFrob F E) (-1 - x) := (Projectivization.qFrob_apply F E _).symm
      _ = -1 - x ^ Nat.card F := by
            rw [map_sub, map_neg, map_one, Projectivization.qFrob_apply]
      _ = -1 - (-1 - x) := by rw [hpow1]
      _ = x := by ring
  exact ⟨IntermediateField.mem_frobeniusPow.mpr hpow2, hnot_bot⟩

/-- Every root `x : E` of `x ^ 2 + x = 1` over an odd-order finite field $F$ belongs to
`IntermediateField.frobeniusPow F E 2`, i.e., `x ^ (Nat.card F ^ 2) = x`. -/
theorem mem_frobeniusPow_two_of_sq_add_eq_one [Finite F] (hodd : Odd (Nat.card F))
    {x : E} (hx : x ^ 2 + x = 1) :
    x ∈ IntermediateField.frobeniusPow F E 2 := by
  by_cases hmod : Nat.card F % 5 = 0 ∨ Nat.card F % 5 = 1 ∨ Nat.card F % 5 = 4
  · have hbot := mem_bot_of_sq_add_eq_one (F := F) hodd hmod hx
    rw [← IntermediateField.frobeniusPow_one (K := F) (L := E)] at hbot
    exact IntermediateField.frobeniusPow_le_of_dvd (one_dvd 2) hbot
  · exact (mem_frobeniusPow_two_sdiff_bot_of_sq_add_eq_one hodd (by omega) hx).1

/-- `lem:f_1,3,5` characteristic 5 case (`main.tex` line 251): when `q` is odd and `q % 5 = 0`,
any `x : E` with `x ^ 2 + x = 1` equals `2`. -/
theorem eq_two_of_natCard_mod_five_zero_of_sq_add_eq_one (hodd : Odd (Nat.card F))
    (hmod : Nat.card F % 5 = 0) {x : E} (hx : x ^ 2 + x = 1) :
    x = 2 := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have h5F : (5 : F) = 0 := (natCard_mod_five_eq_zero_iff (F := F)).mp hmod
  have h5E : (5 : E) = 0 := by rw [← map_ofNat (algebraMap F E) 5, h5F, map_zero]
  have h2E : (2 : E) ≠ 0 := fun h2 ↦
    odd_natCard_iff_two_ne_zero.mp hodd ((algebraMap F E).injective (by rw [map_ofNat, map_zero,
      h2]))
  have h2x : 2 * x + 1 = 0 :=
    (pow_eq_zero_iff two_ne_zero).mp (by linear_combination 4 * hx + h5E)
  apply mul_left_cancel₀ h2E
  linear_combination h2x - h5E

/-- `lem:f_1,3,5` (`main.tex` line 251): for odd `q` and roots `x₁, x₂ : E` of `x ^ 2 + x = 1`,
`x₁ ^ (2 * Nat.card F - 1) = x₂ ^ (2 * Nat.card F - 1) ↔ x₁ = x₂`. -/
theorem pow_two_mul_natCard_sub_one_eq_iff (hodd : Odd (Nat.card F))
    {x₁ x₂ : E} (hx₁ : x₁ ^ 2 + x₁ = 1) (hx₂ : x₂ ^ 2 + x₂ = 1) :
    x₁ ^ (2 * Nat.card F - 1) = x₂ ^ (2 * Nat.card F - 1) ↔ x₁ = x₂ := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  set q := Nat.card F
  have hq1 : 1 ≤ 2 * q := by have := Finite.one_lt_card (α := F); omega
  constructor
  · intro heq
    by_cases hmod : q % 5 = 0 ∨ q % 5 = 1 ∨ q % 5 = 4
    · have hp1 : x₁ ^ q = x₁ := by
        have h := mem_bot_of_sq_add_eq_one (F := F) hodd hmod hx₁
        rwa [← IntermediateField.frobeniusPow_one (K := F) (L := E),
          IntermediateField.mem_frobeniusPow, pow_one] at h
      have hp2 : x₂ ^ q = x₂ := by
        have h := mem_bot_of_sq_add_eq_one (F := F) hodd hmod hx₂
        rwa [← IntermediateField.frobeniusPow_one (K := F) (L := E),
          IntermediateField.mem_frobeniusPow, pow_one] at h
      have hsimp : ∀ {x : E}, x ≠ 0 → x ^ q = x → x ^ (2 * q - 1) = x := fun hx0 hxq ↦ by
        apply mul_right_cancel₀ hx0
        rw [← pow_succ, Nat.sub_add_cancel hq1, mul_comm 2 q, pow_mul, hxq, sq]
      rwa [hsimp (ne_zero_of_sq_add_eq_one hx₁) hp1,
        hsimp (ne_zero_of_sq_add_eq_one hx₂) hp2] at heq
    · have hmod23 : q % 5 = 2 ∨ q % 5 = 3 := by omega
      rcases eq_or_eq_neg_sub_one_of_sq_add_eq_one hx₁ hx₂ with rfl | h_opp
      · rfl
      · exfalso
        have hq1_2 : x₂ ^ q = -1 - x₂ :=
          pow_natCard_eq_neg_sub_one_of_mod_five_two_three hodd hmod23 hx₂
        have hq2_2 : x₂ ^ (q ^ 2) = x₂ :=
          IntermediateField.mem_frobeniusPow.mp (mem_frobeniusPow_two_of_sq_add_eq_one hodd hx₂)
        have hx1_eq : x₁ = x₂ ^ q := by rw [h_opp, hq1_2]
        have hprod : x₂ ^ (q + 1) = -1 := by
          rw [pow_add, pow_one, hq1_2]; linear_combination -hx₂
        have h_rhs : x₂ ^ (2 * q - 1) * x₂ ^ 3 = 1 := by
          rw [← pow_add, show 2 * q - 1 + 3 = (q + 1) * 2 by omega, pow_mul, hprod]
          norm_num
        have hx1_2q : x₁ ^ (2 * q) = x₂ ^ 2 := by
          calc x₁ ^ (2 * q) = (x₂ ^ q) ^ (2 * q) := by rw [hx1_eq]
            _ = (x₂ ^ (q ^ 2)) ^ 2 := by rw [← pow_mul, ← pow_mul, sq]; congr 1; ring
            _ = x₂ ^ 2 := by rw [hq2_2]
        have h_lhs : x₁ ^ (2 * q - 1) = -(x₂ ^ 3) := by
          have hmul : x₁ ^ (2 * q - 1) * (-1) = x₂ ^ 3 := by
            calc x₁ ^ (2 * q - 1) * (-1)
                = x₁ ^ (2 * q - 1) * (x₁ * x₂) := by
                    rw [← hprod, pow_add, pow_one, hx1_eq, mul_comm (x₂ ^ q) x₂]
              _ = (x₁ ^ (2 * q - 1) * x₁) * x₂ := by ring
              _ = x₁ ^ (2 * q) * x₂ := by rw [← pow_succ, Nat.sub_add_cancel hq1]
              _ = x₂ ^ 2 * x₂ := by rw [hx1_2q]
              _ = x₂ ^ 3 := by ring
          linear_combination -hmul
        have hpow6 : x₂ ^ 6 = -1 := by
          have hmul : -(x₂ ^ 3) * x₂ ^ 3 = 1 := by rw [← h_lhs, heq]; exact h_rhs
          linear_combination -hmul
        have hcub : (1 - x₂) ^ 3 = 5 - 8 * x₂ := by linear_combination (-x₂ + 4) * hx₂
        have hcub2 : (1 - x₂) ^ 3 = -1 := by
          have hx2' : x₂ ^ 2 = 1 - x₂ := by linear_combination hx₂
          rw [← hx2', ← pow_mul, show 2 * 3 = 6 by norm_num, hpow6]
        have h8x : 8 * x₂ = 6 := by linear_combination hcub - hcub2
        have h2E : (2 : E) ≠ 0 := fun h2 ↦
          odd_natCard_iff_two_ne_zero.mp hodd ((algebraMap F E).injective (by rw [map_ofNat,
            map_zero, h2]))
        have h4x : 4 * x₂ = 3 := by apply mul_left_cancel₀ h2E; linear_combination h8x
        have h5E : (5 : E) = 0 := by linear_combination -(4 * x₂ + 7) * h4x + 16 * hx₂
        have h5F : (5 : F) = 0 := (algebraMap F E).injective (by rw [map_ofNat, map_zero, h5E])
        have hmod0 := (natCard_mod_five_eq_zero_iff (F := F)).mpr h5F
        omega
  · rintro rfl; rfl

/-- Exponent reduction for roots `x : E` of `x ^ 2 + x = 1`:
`x ^ (Nat.card F * (Nat.card F ^ 2 - Nat.card F + 1)) = x ^ (2 * Nat.card F - 1)`. -/
theorem pow_natCard_cube_sub_sq_add_eq (hodd : Odd (Nat.card F))
    {x : E} (hx : x ^ 2 + x = 1) :
    x ^ (Nat.card F * (Nat.card F ^ 2 - Nat.card F + 1)) = x ^ (2 * Nat.card F - 1) := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  set q := Nat.card F
  have hq1 : 1 ≤ q := Finite.card_pos
  have hq2 : q ≤ q ^ 2 := Nat.le_self_pow two_ne_zero q
  have hx_q2 : x ^ (q ^ 2) = x :=
    IntermediateField.mem_frobeniusPow.mp (mem_frobeniusPow_two_of_sq_add_eq_one hodd hx)
  apply mul_right_cancel₀ (ne_zero_of_sq_add_eq_one hx)
  calc x ^ (q * (q ^ 2 - q + 1)) * x
      = x ^ (q * (q ^ 2 - q + 1)) * x ^ (q ^ 2) := by rw [hx_q2]
    _ = x ^ (q * (q ^ 2 - q + 1) + q ^ 2) := (pow_add x _ _).symm
    _ = x ^ (q ^ 3 + q) := by congr 1; zify [hq1, hq2]; ring
    _ = (x ^ (q ^ 2)) ^ q * x ^ q := by rw [pow_add, pow_succ, pow_mul]
    _ = x ^ (2 * q) := by rw [hx_q2, ← pow_add, two_mul]
    _ = x ^ (2 * q - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * q)]

/-- When `ringChar F % 5 ∈ {0, 1, 4}` and `Odd (Nat.card F)`, any root `x : E` of `x ^ 2 + x = 1`
is fixed by every `τ : RingAut E`. -/
theorem ringAut_eq_self_of_char_mod_five (hodd : Odd (Nat.card F))
    (hchar : ringChar F % 5 = 0 ∨ ringChar F % 5 = 1 ∨ ringChar F % 5 = 4)
    {x : E} (hx : x ^ 2 + x = 1) (τ : RingAut E) :
    τ x = x := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  set p := ringChar F
  have hp : Nat.Prime p := CharP.char_is_prime F p
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : CharP E p :=
    (RingHom.charP_iff_charP (algebraMap F E) p).mp (ringChar.charP F)
  let _ : Algebra (ZMod p) E := ZMod.algebra E p
  have hp_odd : Odd (Nat.card (ZMod p)) := by
    rw [Nat.card_eq_fintype_card, ZMod.card p]
    exact hp.odd_of_ne_two (odd_natCard_iff_ringChar_ne_two.mp hodd)
  have hmod_p : Nat.card (ZMod p) % 5 = 0 ∨ Nat.card (ZMod p) % 5 = 1 ∨
      Nat.card (ZMod p) % 5 = 4 := by
    simpa [Nat.card_eq_fintype_card, ZMod.card p] using hchar
  have hx_mem := mem_bot_of_sq_add_eq_one (F := ZMod p) hp_odd hmod_p hx
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hx_mem
  obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective a
  rw [← ha]
  change τ (algebraMap (ZMod p) E (k : ℕ)) = algebraMap (ZMod p) E (k : ℕ)
  rw [map_natCast]
  exact map_natCast τ k

/-- When `Odd (Nat.card F)` and `ringChar F % 5 ∈ {0, 2, 3}`, any root `x : E` of `x ^ 2 + x = 1`
admits an automorphism `τ : RingAut E` with `τ x * x = -1`. -/
theorem exists_ringAut_mul_eq_neg_one_of_char_mod_five (hodd : Odd (Nat.card F))
    (hchar : ringChar F % 5 = 0 ∨ ringChar F % 5 = 2 ∨ ringChar F % 5 = 3)
    {x : E} (hx : x ^ 2 + x = 1) :
    ∃ τ : RingAut E, τ x * x = -1 := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  rcases hchar with h0 | h23
  · have hmod0 : Nat.card F % 5 = 0 :=
      (natCard_mod_five_eq_zero_iff (F := F)).mpr (ringChar_mod_five_eq_zero_iff.mp h0)
    have hx2 := eq_two_of_natCard_mod_five_zero_of_sq_add_eq_one (F := F) hodd hmod0 hx
    have h5E : (5 : E) = 0 := by
      have h5F := ringChar_mod_five_eq_zero_iff.mp h0
      rw [← map_ofNat (algebraMap F E) 5, h5F, map_zero]
    refine ⟨1, ?_⟩
    change x * x = -1
    rw [hx2]
    linear_combination h5E
  · set p := ringChar F
    have hp : Nat.Prime p := CharP.char_is_prime F p
    have _ : Fact p.Prime := ⟨hp⟩
    have _ : NeZero p := ⟨hp.ne_zero⟩
    have _ : CharP E p :=
      (RingHom.charP_iff_charP (algebraMap F E) p).mp (ringChar.charP F)
    let _ : Algebra (ZMod p) E := ZMod.algebra E p
    have hp_odd : Odd (Nat.card (ZMod p)) := by
      rw [Nat.card_eq_fintype_card, ZMod.card p]
      exact hp.odd_of_ne_two (odd_natCard_iff_ringChar_ne_two.mp hodd)
    have hmod_p : Nat.card (ZMod p) % 5 = 2 ∨ Nat.card (ZMod p) % 5 = 3 := by
      simpa [Nat.card_eq_fintype_card, ZMod.card p] using h23
    have hpow := pow_natCard_eq_neg_sub_one_of_mod_five_two_three (F := ZMod p) hp_odd hmod_p hx
    rw [Nat.card_eq_fintype_card, ZMod.card p] at hpow
    let _ : Fintype (ZMod p) := inferInstance
    let _ : Algebra.IsAlgebraic (ZMod p) E := Algebra.IsAlgebraic.of_finite (ZMod p) E
    let τ : RingAut E := (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) E).toRingEquiv
    refine ⟨τ, ?_⟩
    have hτ : τ x = x ^ p := by
      change FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) E x = x ^ p
      rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card p]
    rw [hτ, hpow]
    linear_combination -hx

end QuadraticRoots

/-! ### 3. General $q$-Polynomial Scaling and Exponent Cancellation Helpers -/

section CMMZAutHelpers

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- `qCoeffs` formula for `c • LinearMap.id + d • h` on a finite extension `E / F`. -/
theorem qCoeffs_add_smul_id [Finite E] (c d : E) (h : E →ₗ[F] E) :
    qCoeffs F (c • (LinearMap.id : E →ₗ[F] E) + d • h) =
      fun i ↦ (if i.1 = 0 then c else 0) + d * qCoeffs F h i := by
  have hid : (LinearMap.id : E →ₗ[F] E) = qPolyEval F (fun j ↦ if j.1 = 0 then 1 else 0) := by
    ext x
    rw [qPolyEval_apply, LinearMap.id_apply, Finset.sum_eq_single ⟨0, Module.finrank_pos⟩]
    · simp
    · intro j _ hj
      have hj0 : j.1 ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
      simp [hj0]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  have hlin : c • (LinearMap.id : E →ₗ[F] E) + d • h =
      qPolyEval F (fun i ↦ (if i.1 = 0 then c else 0) + d * qCoeffs F h i) := by
    have hsplit : (fun i : Fin (Module.finrank F E) ↦
          (if i.1 = 0 then c else 0) + d * qCoeffs F h i) =
        (fun i ↦ c * (if i.1 = 0 then (1 : E) else 0)) + (fun i ↦ d * qCoeffs F h i) := by
      ext i; by_cases hi : i.1 = 0 <;> simp [hi]
    rw [hsplit, qPolyEval_add, qPolyEval_smul, qPolyEval_smul, ← hid, qPolyEval_qCoeffs]
  rw [hlin, qCoeffs_qPolyEval]

/-- `qCoeffs` formula for `c • h` on a finite extension `E / F`. -/
theorem qCoeffs_smul_eq [Finite E] (c : E) (h : E →ₗ[F] E) :
    qCoeffs F (c • h) = fun i ↦ c * qCoeffs F h i := by
  have hlin : c • h = qPolyEval F (fun i ↦ c * qCoeffs F h i) := by
    rw [qPolyEval_smul, qPolyEval_qCoeffs]
  rw [hlin, qCoeffs_qPolyEval]

/-- Scaling invariance of `qLinearSet`: `qLinearSet E f = qLinearSet E g` implies
`qLinearSet E (c • f) = qLinearSet E (c • g)`. -/
theorem qLinearSet_smul_of_qLinearSet_eq {f g : E →ₗ[F] E}
    (hL : qLinearSet E f = qLinearSet E g) (c : E) :
    qLinearSet E (c • f) = qLinearSet E (c • g) := by
  have hs : slopeSet f = slopeSet g := (qLinearSet_eq_iff_slopeSet_eq f g).mp hL
  rw [qLinearSet_eq_iff_slopeSet_eq]
  ext z
  simp only [mem_slopeSet_iff, LinearMap.smul_apply, smul_eq_mul, mul_div_assoc]
  constructor
  · rintro ⟨x, hx0, rfl⟩
    have hx : f x / x ∈ slopeSet g := hs ▸ ⟨x, hx0, rfl⟩
    obtain ⟨y, hy0, hy⟩ := hx
    exact ⟨y, hy0, by rw [hy]⟩
  · rintro ⟨x, hx0, rfl⟩
    have hx : g x / x ∈ slopeSet f := hs.symm ▸ ⟨x, hx0, rfl⟩
    obtain ⟨y, hy0, hy⟩ := hx
    exact ⟨y, hy0, by rw [hy]⟩

/-- Shared exponent-cancellation lemma for `th:Aut` Cases 1 and 2: if `c ^ (q ^ 3 + 1) = 1`,
`x ^ 2 + x = 1`, `y ^ 2 + y = 1`, and `x ^ q = c ^ (q + 1) * y ^ q`, then `x = y` and
`c ^ (q + 1) = 1`. -/
theorem cmmz_eq_of_pow_mul_eq [Finite E] (hodd : Odd (Nat.card F)) {c x y : E}
    (hc : c ^ (Nat.card F ^ 3 + 1) = 1) (hx : x ^ 2 + x = 1) (hy : y ^ 2 + y = 1)
    (heq : x ^ Nat.card F = c ^ (Nat.card F + 1) * y ^ Nat.card F) :
    x = y ∧ c ^ (Nat.card F + 1) = 1 := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  set q := Nat.card F
  have hq1 : 1 ≤ q := Finite.card_pos
  have hq2 : q ≤ q ^ 2 := Nat.le_self_pow two_ne_zero q
  have hexp : (q + 1) * (q ^ 2 - q + 1) = q ^ 3 + 1 := by
    zify [hq1, hq2]; ring
  have hpow : x ^ (q * (q ^ 2 - q + 1)) = y ^ (q * (q ^ 2 - q + 1)) := by
    calc x ^ (q * (q ^ 2 - q + 1))
        = (x ^ q) ^ (q ^ 2 - q + 1) := by rw [pow_mul]
      _ = (c ^ (q + 1) * y ^ q) ^ (q ^ 2 - q + 1) := by rw [heq]
      _ = (c ^ (q + 1)) ^ (q ^ 2 - q + 1) * (y ^ q) ^ (q ^ 2 - q + 1) := mul_pow _ _ _
      _ = c ^ ((q + 1) * (q ^ 2 - q + 1)) * y ^ (q * (q ^ 2 - q + 1)) := by
            rw [← pow_mul, ← pow_mul]
      _ = y ^ (q * (q ^ 2 - q + 1)) := by rw [hexp, hc, one_mul]
  rw [pow_natCard_cube_sub_sq_add_eq hodd hx, pow_natCard_cube_sub_sq_add_eq hodd hy,
    pow_two_mul_natCard_sub_one_eq_iff hodd hx hy] at hpow
  refine ⟨hpow, ?_⟩
  have hxnz : x ^ q ≠ 0 := pow_ne_zero q (ne_zero_of_sq_add_eq_one hx)
  rw [← hpow] at heq
  exact (mul_right_cancel₀ hxnz (by simpa using heq)).symm

end CMMZAutHelpers

end Papers.arxiv_2212_13037
