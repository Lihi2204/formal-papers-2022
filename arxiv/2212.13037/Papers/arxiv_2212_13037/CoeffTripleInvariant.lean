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

public import Papers.arxiv_2212_13037.PowerSumCriteria

import Mathlib.FieldTheory.Finite.Basic

/-!
# Section 2 Cubic Coefficient Criterion (`lem1` part 3 & Bundled `lem1`)

Formalization of the cubic coefficient invariant (`eq:k_2_n-1`) and the bundled three-part
criterion `lem1` (`main.tex` lines 219--232) of Wei Tang and Yue Zhou, *Equivalence and
automorphism groups of two families of maximum scattered linear sets* (`arXiv:2212.13037`).

## Main declarations

* `Papers.arxiv_2212_13037.coeff_triple_eq_of_qLinearSet_eq` (`lem1` part 3):
  `a₁ a_{k-1}^q a_{n-k}^{q^k} + a_k a_{n-1}^q a_{n-k+1}^{q^k} = ...` for `2 ≤ k < n`.
* `Papers.arxiv_2212_13037.coeff_eq_of_qLinearSet_eq`: bundled three-part `lem1` invariant.

## Formalization Notes

None (uses the repaired `sum_units_zpow_eq` from `PowerSumCriteria.lean`).

## Source correspondence

* `main.tex` lines 219--232: Lemma `lem1` (Equations `eq:a_0_b_0`, `eq:k_1_n-1`, `eq:k_2_n-1`).
-/

public section

namespace Papers.arxiv_2212_13037

open scoped BigOperators

section TripleDivisibilityHelpers

private lemma two_pow_ne_two_add_pow {t k : ℕ} (hk2 : 2 ≤ k) :
    2 ^ t ≠ 2 + 2 ^ k := by
  intro h1
  rcases t with _ | t
  · norm_num at h1
    have := Nat.one_le_pow k 2 (by omega)
    omega
  · rcases t with _ | t
    · have : 2 ^ k ≥ 4 := calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
      omega
    · have hd1 : 4 ∣ 2 ^ (t + 2) := by
        rw [show t + 2 = 2 + t by ring, pow_add]
        exact dvd_mul_right 4 _
      have hd2 : 4 ∣ 2 ^ k := by
        rw [show k = 2 + (k - 2) by omega, pow_add]
        exact dvd_mul_right 4 _
      rw [h1] at hd1
      have : 4 ∣ 2 := (Nat.dvd_add_left hd2).mp hd1
      omega

private lemma two_pow_sum_eq_iff_triple {q a b c d : ℕ} (hq : 1 < q) :
    q ^ a + q ^ b = q ^ c + q ^ d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · suffices h : ∀ a' b' c' d' : ℕ, a' ≤ b' → c' ≤ d' → q ^ a' + q ^ b' = q ^ c' + q ^ d' →
        a' = c' ∧ b' = d' by
      intro heq
      rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
      · exact Or.inl (h a b c d hab hcd heq)
      · have hres := h a b d c hab hdc (by omega)
        exact Or.inr ⟨hres.1, hres.2⟩
      · have hres := h b a c d hba hcd (by omega)
        exact Or.inr ⟨hres.2, hres.1⟩
      · have hres := h b a d c hba hdc (by omega)
        exact Or.inl ⟨hres.2, hres.1⟩
    intro a' b' c' d' hab hcd heq
    have hbd : b' = d' := by
      have aux : ∀ x y z w : ℕ, x ≤ y → z ≤ w → y < w → q ^ x + q ^ y ≠ q ^ z + q ^ w := by
        intro x y z w hxy _ hyw hbad
        have h1 : q ^ x ≤ q ^ y := Nat.pow_le_pow_right hq.le hxy
        have h2 : 2 * q ^ y ≤ q * q ^ y := Nat.mul_le_mul_right _ hq
        have h3 : q * q ^ y = q ^ (y + 1) := by rw [pow_succ']
        have h4 : q ^ (y + 1) ≤ q ^ w := Nat.pow_le_pow_right hq.le hyw
        have h5 : 1 ≤ q ^ z := Nat.one_le_pow z q (by omega)
        omega
      rcases lt_trichotomy b' d' with hlt | heqb | hgt
      · exact (aux a' b' c' d' hab hcd hlt heq).elim
      · exact heqb
      · exact (aux c' d' a' b' hcd hab hgt heq.symm).elim
    subst hbd
    have hac : a' = c' := by
      rcases lt_trichotomy a' c' with hlt | heqac | hgt
      · have : q ^ a' < q ^ c' := Nat.pow_lt_pow_right hq hlt
        omega
      · exact heqac
      · have : q ^ c' < q ^ a' := Nat.pow_lt_pow_right hq hgt
        omega
    exact ⟨hac, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring

private lemma three_pow_sum_eq_one_add_q_add_pow_iff {q a b c k : ℕ} (hq : 1 < q) (hk2 : 2 ≤ k) :
    q ^ a + q ^ b + q ^ c = 1 + q + q ^ k ↔
      (a = 0 ∧ ((b = 1 ∧ c = k) ∨ (b = k ∧ c = 1))) ∨
      (b = 0 ∧ ((a = 1 ∧ c = k) ∨ (a = k ∧ c = 1))) ∨
      (c = 0 ∧ ((a = 1 ∧ b = k) ∨ (a = k ∧ b = 1))) := by
  constructor
  · intro heq
    have hdiv_zero : a = 0 ∨ b = 0 ∨ c = 0 := by
      by_contra hnone
      push Not at hnone
      have ha : q ∣ q ^ a := dvd_pow_self q hnone.1
      have hb : q ∣ q ^ b := dvd_pow_self q hnone.2.1
      have hc : q ∣ q ^ c := dvd_pow_self q hnone.2.2
      have hqk : q ∣ q ^ k := dvd_pow_self q (by omega)
      have hl : q ∣ q ^ a + q ^ b + q ^ c := dvd_add (dvd_add ha hb) hc
      rw [heq, add_assoc] at hl
      have hq1 : q ∣ 1 := (Nat.dvd_add_left (dvd_add dvd_rfl hqk)).mp hl
      exact (Nat.le_of_dvd zero_lt_one hq1).not_gt hq
    have hstep : ∀ x y z : ℕ, x = 0 → q ^ x + q ^ y + q ^ z = 1 + q + q ^ k →
        (y = 1 ∧ z = k) ∨ (y = k ∧ z = 1) := by
      intro x y z hx hxyz
      subst hx
      rw [pow_zero] at hxyz
      have hyz : q ^ y + q ^ z = q + q ^ k := by omega
      have hy0 : y ≠ 0 := by
        intro h0; subst h0
        have hz_eq : 1 + q ^ z = q + q ^ k := by simpa using hyz
        by_cases hq2 : q = 2
        · subst hq2
          have : 2 ^ k ≥ 4 := calc
            4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
          have hd_rhs : 2 ∣ 2 + 2 ^ k := dvd_add dvd_rfl (dvd_pow_self 2 (by omega))
          have hd_lhs : 2 ∣ 1 + 2 ^ z := hz_eq ▸ hd_rhs
          rcases z with _ | z
          · norm_num at hz_eq
          · have hdz : 2 ∣ 2 ^ (z + 1) := dvd_pow_self 2 (Nat.succ_ne_zero z)
            have : 2 ∣ 1 := (Nat.dvd_add_left hdz).mp hd_lhs
            omega
        · have hq3 : 3 ≤ q := by omega
          rcases z with _ | z
          · rw [pow_zero] at hz_eq
            have : q ^ k ≥ q ^ 2 := Nat.pow_le_pow_right hq.le hk2
            have : q ^ 2 ≥ q := Nat.le_self_pow (by omega) q
            omega
          · have hd_rhs : q ∣ q + q ^ k := dvd_add dvd_rfl (dvd_pow_self q (by omega))
            have hdz : q ∣ q ^ (z + 1) := dvd_pow_self q (Nat.succ_ne_zero z)
            have : q ∣ 1 := (Nat.dvd_add_left hdz).mp (hz_eq ▸ hd_rhs)
            exact ((Nat.le_of_dvd zero_lt_one this).not_gt hq).elim
      have hz0 : z ≠ 0 := by
        intro h0; subst h0
        have hy_eq : q ^ y + 1 = q + q ^ k := by simpa using hyz
        by_cases hq2 : q = 2
        · subst hq2
          have : 2 ^ k ≥ 4 := calc
            4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
          have hd_rhs : 2 ∣ 2 + 2 ^ k := dvd_add dvd_rfl (dvd_pow_self 2 (by omega))
          rcases y with _ | y
          · norm_num at hy_eq
          · have hdy : 2 ∣ 2 ^ (y + 1) := dvd_pow_self 2 (Nat.succ_ne_zero y)
            have : 2 ∣ 1 := (Nat.dvd_add_right hdy).mp (hy_eq ▸ hd_rhs)
            omega
        · have hq3 : 3 ≤ q := by omega
          rcases y with _ | y
          · rw [pow_zero] at hy_eq
            have : q ^ k ≥ q ^ 2 := Nat.pow_le_pow_right hq.le hk2
            have : q ^ 2 ≥ q := Nat.le_self_pow (by omega) q
            omega
          · have hd_rhs : q ∣ q + q ^ k := dvd_add dvd_rfl (dvd_pow_self q (by omega))
            have hdy : q ∣ q ^ (y + 1) := dvd_pow_self q (Nat.succ_ne_zero y)
            have : q ∣ 1 := (Nat.dvd_add_right hdy).mp (hy_eq ▸ hd_rhs)
            exact ((Nat.le_of_dvd zero_lt_one this).not_gt hq).elim
      obtain ⟨y', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy0
      obtain ⟨z', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz0
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hmul : q * (q ^ y' + q ^ z') = q * (q ^ 0 + q ^ k') := by
        calc q * (q ^ y' + q ^ z')
            = q ^ (y' + 1) + q ^ (z' + 1) := by rw [mul_add, ← pow_succ', ← pow_succ']
          _ = q + q ^ (k' + 1) := hyz
          _ = q * (q ^ 0 + q ^ k') := by rw [mul_add, pow_zero, mul_one, ← pow_succ']
      have hdiv := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) hmul
      rcases (two_pow_sum_eq_iff_triple hq).mp hdiv with ⟨hy0', hz0'⟩ | ⟨hyk', hz0'⟩
      · left; exact ⟨by omega, by omega⟩
      · right; exact ⟨by omega, by omega⟩
    rcases hdiv_zero with rfl | rfl | rfl
    · exact Or.inl ⟨rfl, hstep 0 b c rfl heq⟩
    · exact Or.inr (Or.inl ⟨rfl, hstep 0 a c rfl (by omega)⟩)
    · exact Or.inr (Or.inr ⟨rfl, hstep 0 a b rfl (by omega)⟩)
  · rintro (⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) <;> ring

private lemma three_pow_sum_sub_dvd_iff {q n a b c k : ℕ} (hq : 1 < q)
    (ha : a < n) (hb : b < n) (hc : c < n) (hk2 : 2 ≤ k) (hk : k < n) :
    ((q ^ n - 1 : ℕ) : ℤ) ∣ ((q ^ a + q ^ b + q ^ c : ℕ) : ℤ) - ((1 + q + q ^ k : ℕ) : ℤ) ↔
      (a = 0 ∧ ((b = 1 ∧ c = k) ∨ (b = k ∧ c = 1))) ∨
      (b = 0 ∧ ((a = 1 ∧ c = k) ∨ (a = k ∧ c = 1))) ∨
      (c = 0 ∧ ((a = 1 ∧ b = k) ∨ (a = k ∧ b = 1))) := by
  have hn3 : 3 ≤ n := by omega
  have h1 : ∀ t, 1 ≤ q ^ t := fun t ↦ Nat.one_le_pow t q (by omega)
  have hle3 : q ^ a + q ^ b + q ^ c ≤ 3 * q ^ (n - 1) := by
    have ha1 : q ^ a ≤ q ^ (n - 1) := Nat.pow_le_pow_right hq.le (Nat.le_pred_of_lt ha)
    have hb1 : q ^ b ≤ q ^ (n - 1) := Nat.pow_le_pow_right hq.le (Nat.le_pred_of_lt hb)
    have hc1 : q ^ c ≤ q ^ (n - 1) := Nat.pow_le_pow_right hq.le (Nat.le_pred_of_lt hc)
    omega
  have hrhs_le : 1 + q + q ^ k ≤ q ^ n - 1 := by
    have hk1 : q ^ k ≤ q ^ (n - 1) := Nat.pow_le_pow_right hq.le (Nat.le_pred_of_lt hk)
    by_cases hq2 : q = 2
    · subst hq2
      have : 4 ≤ 2 ^ (n - 1) := calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ n - 1)
      have hmul : 2 * 2 ^ (n - 1) = 2 ^ n := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      omega
    · have hq3 : 3 ≤ q := by omega
      have hq_le : q ≤ q ^ (n - 1) := Nat.le_self_pow (by omega : n - 1 ≠ 0) q
      have h3le : 3 * q ^ (n - 1) ≤ q * q ^ (n - 1) := Nat.mul_le_mul_right _ hq3
      have hmul : q * q ^ (n - 1) = q ^ n := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hqn1 : 1 ≤ q ^ (n - 1) := h1 (n - 1)
      have : 4 ≤ q ^ (n - 1) := by
        have := Nat.pow_le_pow_right hq.le (by omega : 2 ≤ n - 1)
        have : 9 ≤ q ^ 2 := by nlinarith
        omega
      omega
  constructor
  · intro hdvd
    have hnat : q ^ a + q ^ b + q ^ c = 1 + q + q ^ k := by
      rcases hdvd with ⟨m, hm⟩
      have h3ge : 3 ≤ q ^ a + q ^ b + q ^ c := by
        have := h1 a; have := h1 b; have := h1 c; omega
      have hqn_ge : 8 ≤ q ^ n := by
        have := Nat.pow_le_pow_right hq.le hn3
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ q ^ 3 := Nat.pow_le_pow_left (by omega : 2 ≤ q) 3
          _ ≤ q ^ n := this
      rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
      · exfalso
        have hm1 : m ≤ -1 := by omega
        have hmul : ((q ^ n - 1 : ℕ) : ℤ) * m ≤ ((q ^ n - 1 : ℕ) : ℤ) * (-1) :=
          mul_le_mul_of_nonneg_left hm1 (Int.natCast_nonneg _)
        omega
      · rw [mul_zero] at hm; omega
      · exfalso
        have hm_pos' : 1 ≤ m := by omega
        by_cases hq2 : q = 2
        · subst hq2
          have hmul2 : 2 * 2 ^ (n - 1) = 2 ^ n := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | hm2
          · rw [mul_one] at hm
            have hsum : 2 ^ a + 2 ^ b + 2 ^ c = 2 ^ n + 2 + 2 ^ k := by omega
            have hnot1 : ∀ x y z : ℕ, x < n - 1 → y < n - 1 → z < n - 1 →
                2 ^ x + 2 ^ y + 2 ^ z < 2 ^ n := by
              intro x y z hx hy hz
              have hx1 : 2 ^ x ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)
              have hy1 : 2 ^ y ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)
              have hz1 : 2 ^ z ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)
              have hmul' : 4 * 2 ^ (n - 2) = 2 ^ n := by
                rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (n - 2) = n by omega]
              have hpos2 : 1 ≤ 2 ^ (n - 2) := Nat.one_le_pow _ 2 (by omega)
              omega
            have hnot2 : ∀ x y z : ℕ, x ≤ n - 1 → y < n - 1 → z < n - 1 →
                2 ^ x + 2 ^ y + 2 ^ z ≤ 2 ^ n := by
              intro x y z hx hy hz
              have hx1 : 2 ^ x ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) hx
              have hy1 : 2 ^ y ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)
              have hz1 : 2 ^ z ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)
              have hmul' : 2 * 2 ^ (n - 2) = 2 ^ (n - 1) := by
                rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
              omega
            by_cases ha_top : a = n - 1 <;>
              by_cases hb_top : b = n - 1 <;> by_cases hc_top : c = n - 1
            · rw [ha_top, hb_top, hc_top] at hsum
              have hbad : 2 ^ (n - 1) = 2 + 2 ^ k := by omega
              exact two_pow_ne_two_add_pow hk2 hbad
            · rw [ha_top, hb_top] at hsum
              have hbad : 2 ^ c = 2 + 2 ^ k := by omega
              exact two_pow_ne_two_add_pow hk2 hbad
            · rw [ha_top, hc_top] at hsum
              have hbad : 2 ^ b = 2 + 2 ^ k := by omega
              exact two_pow_ne_two_add_pow hk2 hbad
            · have := hnot2 a b c ha_top.le (by omega) (by omega)
              have := h1 k; omega
            · rw [hb_top, hc_top] at hsum
              have hbad : 2 ^ a = 2 + 2 ^ k := by omega
              exact two_pow_ne_two_add_pow hk2 hbad
            · have := hnot2 b a c hb_top.le (by omega) (by omega)
              have := h1 k; omega
            · have := hnot2 c a b hc_top.le (by omega) (by omega)
              have := h1 k; omega
            · have := hnot1 a b c (by omega) (by omega) (by omega)
              have := h1 k; omega
          · have hmul_m : ((2 ^ n - 1 : ℕ) : ℤ) * 2 ≤ ((2 ^ n - 1 : ℕ) : ℤ) * m :=
              mul_le_mul_of_nonneg_left hm2 (Int.natCast_nonneg _)
            have h4 : 4 * 2 ^ (n - 1) = 2 * 2 ^ n := by omega
            have := h1 k
            omega
        · have hq3 : 3 ≤ q := by omega
          have h3le : 3 * q ^ (n - 1) ≤ q * q ^ (n - 1) := Nat.mul_le_mul_right _ hq3
          have hmul : q * q ^ (n - 1) = q ^ n := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          have hmul_m : ((q ^ n - 1 : ℕ) : ℤ) * 1 ≤ ((q ^ n - 1 : ℕ) : ℤ) * m :=
            mul_le_mul_of_nonneg_left hm_pos' (Int.natCast_nonneg _)
          have h4 : 1 + q + q ^ k ≥ 1 + 3 + 9 := by
            have : 9 ≤ q ^ k := by
              calc 9 = 3 ^ 2 := by norm_num
                _ ≤ q ^ 2 := Nat.pow_le_pow_left hq3 2
                _ ≤ q ^ k := Nat.pow_le_pow_right hq.le hk2
            omega
          omega
    exact (three_pow_sum_eq_one_add_q_add_pow_iff hq hk2).mp hnat
  · intro h
    have hnat : q ^ a + q ^ b + q ^ c = 1 + q + q ^ k :=
      (three_pow_sum_eq_one_add_q_add_pow_iff hq hk2).mpr h
    rw [hnat, sub_self]
    exact dvd_zero _

end TripleDivisibilityHelpers

section TripleCoefficients

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

private lemma unit_zpow_qpow_sub_triple {q : ℕ} (x : Eˣ) (a b c k n : ℕ)
    (hn : Module.finrank F E = n) (hq : q = Nat.card F) :
    ((x : E) ^ (q ^ a) / (x : E)) * ((x : E) ^ (q ^ b) / (x : E)) ^ q *
        ((x : E) ^ (q ^ c) / (x : E)) ^ (q ^ k) =
      (((x ^ (((q ^ a + q ^ ((b + 1) % n) + q ^ ((c + k) % n) : ℕ) : ℤ) -
        ((1 + q + q ^ k : ℕ) : ℤ)) : Eˣ) : E)) := by
  have hb1 : x ^ (q ^ (b + 1)) = x ^ (q ^ ((b + 1) % n)) := by
    apply Units.ext; rw [Units.val_pow_eq_pow_val]; subst hq hn
    exact pow_natCard_pow_mod (F := F) (b + 1) (x : E)
  have hc1 : x ^ (q ^ (c + k)) = x ^ (q ^ ((c + k) % n)) := by
    apply Units.ext; rw [Units.val_pow_eq_pow_val]; subst hq hn
    exact pow_natCard_pow_mod (F := F) (c + k) (x : E)
  have hu : ((x : E) ^ (q ^ a) / (x : E)) = ((x ^ (q ^ a) * x⁻¹ : Eˣ) : E) := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, div_eq_mul_inv]
  have hv : ((x : E) ^ (q ^ b) / (x : E)) ^ q =
      (((x ^ (q ^ ((b + 1) % n)) * (x ^ q)⁻¹ : Eˣ) : E)) := by
    rw [div_pow, div_eq_mul_inv, ← pow_mul, ← pow_succ]
    have hpow : ((x : E) ^ (q ^ (b + 1))) = (x : E) ^ (q ^ ((b + 1) % n)) := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hb1
    rw [hpow, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val]
  have hw : ((x : E) ^ (q ^ c) / (x : E)) ^ (q ^ k) =
      (((x ^ (q ^ ((c + k) % n)) * (x ^ (q ^ k))⁻¹ : Eˣ) : E)) := by
    rw [div_pow, div_eq_mul_inv, ← pow_mul, ← pow_add]
    have hpow : ((x : E) ^ (q ^ (c + k))) = (x : E) ^ (q ^ ((c + k) % n)) := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hc1
    rw [hpow, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val]
  rw [hu, hv, hw, ← Units.val_mul, ← Units.val_mul]
  congr 1
  rw [zpow_sub, zpow_natCast, zpow_natCast, pow_add, pow_add, pow_add, pow_add, pow_one]
  group

private lemma mod_add_eq_zero_iff_fin {n t k : ℕ} (ht : t < n) (hk : k < n) (hk0 : 0 < k) :
    (t + k) % n = 0 ↔ t = n - k := by
  constructor
  · intro hmod
    obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hmod
    rcases m with _ | _ | m
    · omega
    · omega
    · have hle : 2 * n ≤ n * (m + 1 + 1) := by
        have := Nat.mul_le_mul_left n (by omega : 2 ≤ m + 1 + 1)
        omega
      omega
  · intro h
    rw [h, Nat.sub_add_cancel hk.le, Nat.mod_self]

private lemma mod_add_eq_one_iff_fin {n t k : ℕ} (ht : t < n) (hk2 : 2 ≤ k) (hk : k < n) :
    (t + k) % n = 1 ↔ t = n - k + 1 := by
  constructor
  · intro hmod
    have hk_le : k ≤ t + k := Nat.le_add_left k t
    by_cases hlt : t + k < n
    · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
    · have hlt2 : t + k - n < n := by omega
      have hmod2 : (t + k) % n = t + k - n := by
        rw [Nat.mod_eq_sub_mod (by omega : n ≤ t + k), Nat.mod_eq_of_lt hlt2]
      rw [hmod2] at hmod
      omega
  · intro h
    rw [h]
    have heq : n - k + 1 + k = n + 1 := by omega
    rw [heq, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 1 < n)]

private lemma mod_add_one_eq_k_iff_fin {n t k : ℕ} (ht : t < n) (hk2 : 2 ≤ k) (hk : k < n) :
    (t + 1) % n = k ↔ t = k - 1 := by
  have hlt : t + 1 ≤ n := by omega
  rcases eq_or_lt_of_le hlt with h_eq | h_lt
  · rw [h_eq, Nat.mod_self]
    constructor
    · intro hk0; omega
    · intro htk; omega
  · rw [Nat.mod_eq_of_lt h_lt]
    constructor
    · intro h; omega
    · intro h; omega

private lemma triple_cond_equiv_fin {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) (a b c : Fin n) :
    ((a.1 = 0 ∧ (((b.1 + 1) % n = 1 ∧ (c.1 + k) % n = k) ∨
        ((b.1 + 1) % n = k ∧ (c.1 + k) % n = 1))) ∨
      ((b.1 + 1) % n = 0 ∧ ((a.1 = 1 ∧ (c.1 + k) % n = k) ∨
        (a.1 = k ∧ (c.1 + k) % n = 1))) ∨
      ((c.1 + k) % n = 0 ∧ ((a.1 = 1 ∧ (b.1 + 1) % n = k) ∨
        (a.1 = k ∧ (b.1 + 1) % n = 1)))) ↔
    ((a = ⟨0, by omega⟩ ∧ b = ⟨0, by omega⟩ ∧ c = ⟨0, by omega⟩) ∨
      (a = ⟨0, by omega⟩ ∧ b = ⟨k - 1, by omega⟩ ∧ c = ⟨n - k + 1, by omega⟩) ∨
      (a = ⟨1, by omega⟩ ∧ b = ⟨n - 1, by omega⟩ ∧ c = ⟨0, by omega⟩) ∨
      (a = ⟨1, by omega⟩ ∧ b = ⟨k - 1, by omega⟩ ∧ c = ⟨n - k, by omega⟩) ∨
      (a = ⟨k, hkn⟩ ∧ b = ⟨n - 1, by omega⟩ ∧ c = ⟨n - k + 1, by omega⟩) ∨
      (a = ⟨k, hkn⟩ ∧ b = ⟨0, by omega⟩ ∧ c = ⟨n - k, by omega⟩)) := by
  have hb0 : (b.1 + 1) % n = 0 ↔ b.1 = n - 1 :=
    mod_add_eq_zero_iff_fin b.2 (by omega : 1 < n) one_pos
  have hb1 : (b.1 + 1) % n = 1 ↔ b.1 = 0 := by
    constructor
    · intro hm
      have hlt : b.1 + 1 ≤ n := by omega
      rcases eq_or_lt_of_le hlt with h_eq | h_lt
      · rw [h_eq, Nat.mod_self] at hm; omega
      · rw [Nat.mod_eq_of_lt h_lt] at hm; omega
    · intro h0; rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : 1 < n)]
  have hbk : (b.1 + 1) % n = k ↔ b.1 = k - 1 :=
    mod_add_one_eq_k_iff_fin b.2 hk2 hkn
  have hc0 : (c.1 + k) % n = 0 ↔ c.1 = n - k :=
    mod_add_eq_zero_iff_fin c.2 hkn (by omega : 0 < k)
  have hc1 : (c.1 + k) % n = 1 ↔ c.1 = n - k + 1 :=
    mod_add_eq_one_iff_fin c.2 hk2 hkn
  have hck : (c.1 + k) % n = k ↔ c.1 = 0 := by
    constructor
    · intro hm
      by_cases hlt : c.1 + k < n
      · rw [Nat.mod_eq_of_lt hlt] at hm; omega
      · have hlt2 : c.1 + k - n < n := by omega
        have hmod2 : (c.1 + k) % n = c.1 + k - n := by
          rw [Nat.mod_eq_sub_mod (by omega : n ≤ c.1 + k), Nat.mod_eq_of_lt hlt2]
        rw [hmod2] at hm
        omega
    · intro h0; rw [h0, zero_add, Nat.mod_eq_of_lt hkn]
  rw [hb0, hb1, hbk, hc0, hc1, hck]
  simp only [Fin.ext_iff]
  constructor
  · rintro (⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ | ⟨h2, ⟨h1, h3⟩ | ⟨h1, h3⟩⟩ | ⟨h3, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))))
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨h1, Or.inl ⟨h2, h3⟩⟩
    · exact Or.inl ⟨h1, Or.inr ⟨h2, h3⟩⟩
    · exact Or.inr (Or.inl ⟨h2, Or.inl ⟨h1, h3⟩⟩)
    · exact Or.inr (Or.inr ⟨h3, Or.inl ⟨h1, h2⟩⟩)
    · exact Or.inr (Or.inl ⟨h2, Or.inr ⟨h1, h3⟩⟩)
    · exact Or.inr (Or.inr ⟨h3, Or.inr ⟨h1, h2⟩⟩)

/-- Third coefficient invariant (`lem1` part 3, `main.tex` line 230):
if `qLinearSet E f = qLinearSet E g`, then for every `k` with `2 ≤ k < Module.finrank F E`,
`a₁ * a_{k-1}^q * a_{n-k}^{q^k} + a_k * a_{n-1}^q * a_{n-k+1}^{q^k} =`
`b₁ * b_{k-1}^q * b_{n-k}^{q^k} + b_k * b_{n-1}^q * b_{n-k+1}^{q^k}`. -/
theorem coeff_triple_eq_of_qLinearSet_eq {f g : E →ₗ[F] E}
    (hL : qLinearSet E f = qLinearSet E g) {k : ℕ} (hk2 : 2 ≤ k)
    (hkn : k < Module.finrank F E) :
    let n := Module.finrank F E
    let q := Nat.card F
    qCoeffs F f ⟨1, by omega⟩ * qCoeffs F f ⟨k - 1, by omega⟩ ^ q *
        qCoeffs F f ⟨n - k, by omega⟩ ^ (q ^ k) +
      qCoeffs F f ⟨k, hkn⟩ * qCoeffs F f ⟨n - 1, by omega⟩ ^ q *
        qCoeffs F f ⟨n - k + 1, by omega⟩ ^ (q ^ k) =
    qCoeffs F g ⟨1, by omega⟩ * qCoeffs F g ⟨k - 1, by omega⟩ ^ q *
        qCoeffs F g ⟨n - k, by omega⟩ ^ (q ^ k) +
      qCoeffs F g ⟨k, hkn⟩ * qCoeffs F g ⟨n - 1, by omega⟩ ^ q *
        qCoeffs F g ⟨n - k + 1, by omega⟩ ^ (q ^ k) := by
  classical
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype Eˣ := Fintype.ofFinite Eˣ
  set n := Module.finrank F E
  set q := Nat.card F
  have hn3 : 3 ≤ n := by omega
  have hq : 1 < q := Finite.one_lt_card
  have hsum := sum_slope_pow_eq_of_qLinearSet_eq hL (1 + q + q ^ k)
  have h0 : qCoeffs F f ⟨0, by omega⟩ = qCoeffs F g ⟨0, by omega⟩ :=
    coeff_zero_eq_of_qLinearSet_eq hL
  have h1 : qCoeffs F f ⟨1, by omega⟩ * qCoeffs F f ⟨n - 1, by omega⟩ ^ q =
      qCoeffs F g ⟨1, by omega⟩ * qCoeffs F g ⟨n - 1, by omega⟩ ^ q := by
    simpa only [pow_one] using
      coeff_mul_frobenius_eq_of_qLinearSet_eq hL one_pos (by omega : 1 < n)
  have hk_1 : qCoeffs F f ⟨k - 1, by omega⟩ * qCoeffs F f ⟨n - (k - 1), by omega⟩ ^ (q ^ (k - 1)) =
      qCoeffs F g ⟨k - 1, by omega⟩ * qCoeffs F g ⟨n - (k - 1), by omega⟩ ^ (q ^ (k - 1)) :=
    coeff_mul_frobenius_eq_of_qLinearSet_eq hL (by omega : 0 < k - 1) (by omega : k - 1 < n)
  have hk_eq : qCoeffs F f ⟨k, hkn⟩ * qCoeffs F f ⟨n - k, by omega⟩ ^ (q ^ k) =
      qCoeffs F g ⟨k, hkn⟩ * qCoeffs F g ⟨n - k, by omega⟩ ^ (q ^ k) :=
    coeff_mul_frobenius_eq_of_qLinearSet_eq hL (by omega : 0 < k) hkn
  have hk_1_pow :
      qCoeffs F f ⟨k - 1, by omega⟩ ^ q * qCoeffs F f ⟨n - k + 1, by omega⟩ ^ (q ^ k) =
      qCoeffs F g ⟨k - 1, by omega⟩ ^ q * qCoeffs F g ⟨n - k + 1, by omega⟩ ^ (q ^ k) := by
    have hp := congrArg (· ^ q) hk_1
    have hidx : (⟨n - (k - 1), by omega⟩ : Fin n) = ⟨n - k + 1, by omega⟩ := by
      apply Fin.ext
      dsimp only
      omega
    have hpowq : ∀ x y : E, (x * y ^ (q ^ (k - 1))) ^ q = x ^ q * y ^ (q ^ k) := fun x y ↦ by
      rw [mul_pow, ← pow_mul, ← pow_succ, show k - 1 + 1 = k by omega]
    rw [hidx, hpowq, hpowq] at hp
    exact hp
  have heval : ∀ (h : E →ₗ[F] E),
      ∑ x : Eˣ, (h x / (x : E)) ^ (1 + q + q ^ k) =
        -(qCoeffs F h ⟨0, by omega⟩ * qCoeffs F h ⟨0, by omega⟩ ^ q *
            qCoeffs F h ⟨0, by omega⟩ ^ (q ^ k) +
          qCoeffs F h ⟨0, by omega⟩ * qCoeffs F h ⟨k - 1, by omega⟩ ^ q *
            qCoeffs F h ⟨n - k + 1, by omega⟩ ^ (q ^ k) +
          qCoeffs F h ⟨1, by omega⟩ * qCoeffs F h ⟨n - 1, by omega⟩ ^ q *
            qCoeffs F h ⟨0, by omega⟩ ^ (q ^ k) +
          qCoeffs F h ⟨1, by omega⟩ * qCoeffs F h ⟨k - 1, by omega⟩ ^ q *
            qCoeffs F h ⟨n - k, by omega⟩ ^ (q ^ k) +
          qCoeffs F h ⟨k, hkn⟩ * qCoeffs F h ⟨n - 1, by omega⟩ ^ q *
            qCoeffs F h ⟨n - k + 1, by omega⟩ ^ (q ^ k) +
          qCoeffs F h ⟨k, hkn⟩ * qCoeffs F h ⟨0, by omega⟩ ^ q *
            qCoeffs F h ⟨n - k, by omega⟩ ^ (q ^ k)) := by
    intro h
    have hpow_sum : ∀ (m : ℕ) (u : Fin n → E),
        (∑ j : Fin n, u j) ^ (q ^ m) = ∑ j : Fin n, u j ^ (q ^ m) := by
      intro m u
      rw [← Projectivization.qFrob_pow_apply F E m, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Projectivization.qFrob_pow_apply]
    have hterm : ∀ x : Eˣ, (h x / (x : E)) ^ (1 + q + q ^ k) =
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          (qCoeffs F h a * qCoeffs F h b ^ q * qCoeffs F h c ^ (q ^ k)) *
            (((x ^ (((q ^ a.1 + q ^ ((b.1 + 1) % n) + q ^ ((c.1 + k) % n) : ℕ) : ℤ) -
              ((1 + q + q ^ k : ℕ) : ℤ)) : Eˣ) : E)) := by
      intro x
      have hx : h x / (x : E) =
          ∑ i : Fin n, qCoeffs F h i * ((x : E) ^ (q ^ i.1) / (x : E)) := by
        have hfx : h x = ∑ i : Fin n, qCoeffs F h i * (x : E) ^ (q ^ i.1) := by
          have hqfx := DFunLike.congr_fun (qPolyEval_qCoeffs F h) (x : E)
          rw [qPolyEval_apply] at hqfx
          exact hqfx.symm
        rw [hfx, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ ↦ mul_div_assoc _ _ _
      rw [pow_add, pow_add, pow_one, hx]
      have hq1 : (∑ i : Fin n, qCoeffs F h i * ((x : E) ^ (q ^ i.1) / (x : E))) ^ q =
          ∑ b : Fin n, qCoeffs F h b ^ q * ((x : E) ^ (q ^ b.1) / (x : E)) ^ q := by
        calc (∑ i : Fin n, qCoeffs F h i * ((x : E) ^ (q ^ i.1) / (x : E))) ^ q
            = (∑ i : Fin n, qCoeffs F h i * ((x : E) ^ (q ^ i.1) / (x : E))) ^ (q ^ 1) := by
                rw [pow_one]
          _ = ∑ b : Fin n, (qCoeffs F h b * ((x : E) ^ (q ^ b.1) / (x : E))) ^ (q ^ 1) :=
                hpow_sum 1 _
          _ = ∑ b : Fin n, qCoeffs F h b ^ q * ((x : E) ^ (q ^ b.1) / (x : E)) ^ q := by
                refine Finset.sum_congr rfl fun b _ ↦ ?_
                rw [pow_one, mul_pow]
      have hqk : (∑ i : Fin n, qCoeffs F h i * ((x : E) ^ (q ^ i.1) / (x : E))) ^ (q ^ k) =
          ∑ c : Fin n, qCoeffs F h c ^ (q ^ k) * ((x : E) ^ (q ^ c.1) / (x : E)) ^ (q ^ k) := by
        rw [hpow_sum k]
        exact Finset.sum_congr rfl fun c _ ↦ mul_pow _ _ _
      rw [hq1, hqk]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      have hu := unit_zpow_qpow_sub_triple (F := F) x a.1 b.1 c.1 k n rfl rfl
      calc
        qCoeffs F h a * ((x : E) ^ (q ^ a.1) / (x : E)) *
            (qCoeffs F h b ^ q * ((x : E) ^ (q ^ b.1) / (x : E)) ^ q) *
            (qCoeffs F h c ^ (q ^ k) * ((x : E) ^ (q ^ c.1) / (x : E)) ^ (q ^ k))
          = (qCoeffs F h a * qCoeffs F h b ^ q * qCoeffs F h c ^ (q ^ k)) *
              (((x : E) ^ (q ^ a.1) / (x : E)) * ((x : E) ^ (q ^ b.1) / (x : E)) ^ q *
                ((x : E) ^ (q ^ c.1) / (x : E)) ^ (q ^ k)) := by ring
        _ = (qCoeffs F h a * qCoeffs F h b ^ q * qCoeffs F h c ^ (q ^ k)) *
              (((x ^ (((q ^ a.1 + q ^ ((b.1 + 1) % n) + q ^ ((c.1 + k) % n) : ℕ) : ℤ) -
                ((1 + q + q ^ k : ℕ) : ℤ)) : Eˣ) : E)) := by rw [hu]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Eˣ))]
    have hinner : ∀ a b c : Fin n,
        ∑ x : Eˣ, (qCoeffs F h a * qCoeffs F h b ^ q * qCoeffs F h c ^ (q ^ k)) *
            (((x ^ (((q ^ a.1 + q ^ ((b.1 + 1) % n) + q ^ ((c.1 + k) % n) : ℕ) : ℤ) -
              ((1 + q + q ^ k : ℕ) : ℤ)) : Eˣ) : E)) =
          if (a = ⟨0, by omega⟩ ∧ b = ⟨0, by omega⟩ ∧ c = ⟨0, by omega⟩) ∨
              (a = ⟨0, by omega⟩ ∧ b = ⟨k - 1, by omega⟩ ∧ c = ⟨n - k + 1, by omega⟩) ∨
              (a = ⟨1, by omega⟩ ∧ b = ⟨n - 1, by omega⟩ ∧ c = ⟨0, by omega⟩) ∨
              (a = ⟨1, by omega⟩ ∧ b = ⟨k - 1, by omega⟩ ∧ c = ⟨n - k, by omega⟩) ∨
              (a = ⟨k, hkn⟩ ∧ b = ⟨n - 1, by omega⟩ ∧ c = ⟨n - k + 1, by omega⟩) ∨
              (a = ⟨k, hkn⟩ ∧ b = ⟨0, by omega⟩ ∧ c = ⟨n - k, by omega⟩) then
            -(qCoeffs F h a * qCoeffs F h b ^ q * qCoeffs F h c ^ (q ^ k)) else 0 := by
      intro a b c
      rw [← Finset.mul_sum, sum_units_zpow_eq E]
      have hcardE : Nat.card E = q ^ n := Module.natCard_eq_pow_finrank (K := F) (V := E)
      rw [hcardE]
      have hdvd := three_pow_sum_sub_dvd_iff hq a.2 (Nat.mod_lt (b.1 + 1) Module.finrank_pos)
        (Nat.mod_lt (c.1 + k) Module.finrank_pos) hk2 hkn
      have hdvd' := hdvd.trans (triple_cond_equiv_fin hk2 hkn a b c)
      by_cases hcond : ((q ^ n - 1 : ℕ) : ℤ) ∣
          ((q ^ a.1 + q ^ ((b.1 + 1) % n) + q ^ ((c.1 + k) % n) : ℕ) : ℤ) -
            ((1 + q + q ^ k : ℕ) : ℤ)
      · rw [ite_eq_left hcond, ite_eq_left (hdvd'.mp hcond)]; ring
      · rw [ite_eq_right hcond, ite_eq_right (mt hdvd'.mpr hcond)]; ring
    simp_rw [hinner]
    set p : Fin n → Fin n → Fin n → E := fun a b c ↦
      -(qCoeffs F h a * qCoeffs F h b ^ q * qCoeffs F h c ^ (q ^ k))
    have ha0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun heq ↦ by
      have hv := congrArg Fin.val heq; simp only at hv; omega
    have ha1 : (⟨0, by omega⟩ : Fin n) ≠ ⟨k, hkn⟩ := fun heq ↦ by
      have hv := congrArg Fin.val heq; simp only at hv; omega
    have ha2 : (⟨1, by omega⟩ : Fin n) ≠ ⟨k, hkn⟩ := fun heq ↦ by
      have hv := congrArg Fin.val heq; simp only at hv; omega
    have hb0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨k - 1, by omega⟩ := fun heq ↦ by
      have hv := congrArg Fin.val heq; simp only at hv; omega
    have hb1 : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨k - 1, by omega⟩ := fun heq ↦ by
      have hv := congrArg Fin.val heq; simp only at hv; omega
    have hbk : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := fun heq ↦ by
      have hv := congrArg Fin.val heq; simp only at hv; omega
    have hc_single : ∀ (a0 b0 c0 : Fin n),
        ((a0 = ⟨0, by omega⟩ ∧ b0 = ⟨0, by omega⟩ ∧ c0 = ⟨0, by omega⟩) ∨
            (a0 = ⟨0, by omega⟩ ∧ b0 = ⟨k - 1, by omega⟩ ∧ c0 = ⟨n - k + 1, by omega⟩) ∨
            (a0 = ⟨1, by omega⟩ ∧ b0 = ⟨n - 1, by omega⟩ ∧ c0 = ⟨0, by omega⟩) ∨
            (a0 = ⟨1, by omega⟩ ∧ b0 = ⟨k - 1, by omega⟩ ∧ c0 = ⟨n - k, by omega⟩) ∨
            (a0 = ⟨k, hkn⟩ ∧ b0 = ⟨n - 1, by omega⟩ ∧ c0 = ⟨n - k + 1, by omega⟩) ∨
            (a0 = ⟨k, hkn⟩ ∧ b0 = ⟨0, by omega⟩ ∧ c0 = ⟨n - k, by omega⟩)) →
        (∑ c : Fin n,
          if (a0 = ⟨0, by omega⟩ ∧ b0 = ⟨0, by omega⟩ ∧ c = ⟨0, by omega⟩) ∨
              (a0 = ⟨0, by omega⟩ ∧ b0 = ⟨k - 1, by omega⟩ ∧ c = ⟨n - k + 1, by omega⟩) ∨
              (a0 = ⟨1, by omega⟩ ∧ b0 = ⟨n - 1, by omega⟩ ∧ c = ⟨0, by omega⟩) ∨
              (a0 = ⟨1, by omega⟩ ∧ b0 = ⟨k - 1, by omega⟩ ∧ c = ⟨n - k, by omega⟩) ∨
              (a0 = ⟨k, hkn⟩ ∧ b0 = ⟨n - 1, by omega⟩ ∧ c = ⟨n - k + 1, by omega⟩) ∨
              (a0 = ⟨k, hkn⟩ ∧ b0 = ⟨0, by omega⟩ ∧ c = ⟨n - k, by omega⟩)
          then p a0 b0 c else 0) = p a0 b0 c0 := by
      intro a0 b0 c0 hhit
      rw [Finset.sum_eq_single c0]
      · simp [hhit]
      · intro c _ hc
        rcases hhit with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · simp [hc, ha0, ha1, hb0]
        · simp [hc, ha0, ha1, hb0.symm]
        · simp [hc, ha0.symm, ha2, hb1]
        · simp [hc, ha0.symm, ha2, hb1.symm]
        · simp [hc, ha1.symm, ha2.symm, hbk]
        · simp [hc, ha1.symm, ha2.symm, hbk.symm]
      · intro hn0; exact (hn0 (Finset.mem_univ _)).elim
    have hsplit : ∀ (a b1 b2 c1 c2 : Fin n),
        (a = ⟨0, by omega⟩ ∧ b1 = ⟨0, by omega⟩ ∧ c1 = ⟨0, by omega⟩ ∧
            b2 = ⟨k - 1, by omega⟩ ∧ c2 = ⟨n - k + 1, by omega⟩) ∨
        (a = ⟨1, by omega⟩ ∧ b1 = ⟨n - 1, by omega⟩ ∧ c1 = ⟨0, by omega⟩ ∧
            b2 = ⟨k - 1, by omega⟩ ∧ c2 = ⟨n - k, by omega⟩) ∨
        (a = ⟨k, hkn⟩ ∧ b1 = ⟨n - 1, by omega⟩ ∧ c1 = ⟨n - k + 1, by omega⟩ ∧
            b2 = ⟨0, by omega⟩ ∧ c2 = ⟨n - k, by omega⟩) →
        (∑ b : Fin n, ∑ c : Fin n,
          if (a = ⟨0, by omega⟩ ∧ b = ⟨0, by omega⟩ ∧ c = ⟨0, by omega⟩) ∨
              (a = ⟨0, by omega⟩ ∧ b = ⟨k - 1, by omega⟩ ∧ c = ⟨n - k + 1, by omega⟩) ∨
              (a = ⟨1, by omega⟩ ∧ b = ⟨n - 1, by omega⟩ ∧ c = ⟨0, by omega⟩) ∨
              (a = ⟨1, by omega⟩ ∧ b = ⟨k - 1, by omega⟩ ∧ c = ⟨n - k, by omega⟩) ∨
              (a = ⟨k, hkn⟩ ∧ b = ⟨n - 1, by omega⟩ ∧ c = ⟨n - k + 1, by omega⟩) ∨
              (a = ⟨k, hkn⟩ ∧ b = ⟨0, by omega⟩ ∧ c = ⟨n - k, by omega⟩)
          then p a b c else 0) = p a b1 c1 + p a b2 c2 := by
      rintro a b1 b2 c1 c2 (⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl, rfl⟩)
      · rw [Finset.sum_eq_add ⟨0, by omega⟩ ⟨k - 1, by omega⟩ hb0]
        · rw [hc_single ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ (Or.inl ⟨rfl, rfl, rfl⟩),
            hc_single ⟨0, by omega⟩ ⟨k - 1, by omega⟩ ⟨n - k + 1, by omega⟩
              (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))]
        · intro b _ ⟨hba, hbb⟩
          exact Finset.sum_eq_zero fun c _ ↦ by simp [hba, hbb, ha0, ha1]
        · intro hn0; exact (hn0 (Finset.mem_univ _)).elim
        · intro hn0; exact (hn0 (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_add ⟨n - 1, by omega⟩ ⟨k - 1, by omega⟩ hb1]
        · rw [hc_single ⟨1, by omega⟩ ⟨n - 1, by omega⟩ ⟨0, by omega⟩
              (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))),
            hc_single ⟨1, by omega⟩ ⟨k - 1, by omega⟩ ⟨n - k, by omega⟩
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))]
        · intro b _ ⟨hba, hbb⟩
          exact Finset.sum_eq_zero fun c _ ↦ by simp [hba, hbb, ha0.symm, ha2]
        · intro hn0; exact (hn0 (Finset.mem_univ _)).elim
        · intro hn0; exact (hn0 (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_add ⟨n - 1, by omega⟩ ⟨0, by omega⟩ hbk]
        · rw [hc_single ⟨k, hkn⟩ ⟨n - 1, by omega⟩ ⟨n - k + 1, by omega⟩
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))),
            hc_single ⟨k, hkn⟩ ⟨0, by omega⟩ ⟨n - k, by omega⟩
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))))]
        · intro b _ ⟨hba, hbb⟩
          exact Finset.sum_eq_zero fun c _ ↦ by simp [hba, hbb, ha1.symm, ha2.symm]
        · intro hn0; exact (hn0 (Finset.mem_univ _)).elim
        · intro hn0; exact (hn0 (Finset.mem_univ _)).elim
    have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨k, hkn⟩} : Finset (Fin n)) ⊆ Finset.univ :=
      Finset.subset_univ _
    rw [← Finset.sum_sdiff hsub]
    have hzero : ∑ a ∈ Finset.univ \ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨k, hkn⟩} : Finset (Fin n)),
        ∑ b : Fin n, ∑ c : Fin n,
          (if (a = ⟨0, by omega⟩ ∧ b = ⟨0, by omega⟩ ∧ c = ⟨0, by omega⟩) ∨
              (a = ⟨0, by omega⟩ ∧ b = ⟨k - 1, by omega⟩ ∧ c = ⟨n - k + 1, by omega⟩) ∨
              (a = ⟨1, by omega⟩ ∧ b = ⟨n - 1, by omega⟩ ∧ c = ⟨0, by omega⟩) ∨
              (a = ⟨1, by omega⟩ ∧ b = ⟨k - 1, by omega⟩ ∧ c = ⟨n - k, by omega⟩) ∨
              (a = ⟨k, hkn⟩ ∧ b = ⟨n - 1, by omega⟩ ∧ c = ⟨n - k + 1, by omega⟩) ∨
              (a = ⟨k, hkn⟩ ∧ b = ⟨0, by omega⟩ ∧ c = ⟨n - k, by omega⟩)
          then p a b c else 0) = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, not_or, true_and] at ha
      refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
      simp [ha.1, ha.2.1, ha.2.2]
    rw [hzero, zero_add, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton,
      hsplit ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨k - 1, by omega⟩ ⟨0, by omega⟩ ⟨n - k + 1, by omega⟩
        (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩),
      hsplit ⟨1, by omega⟩ ⟨n - 1, by omega⟩ ⟨k - 1, by omega⟩ ⟨0, by omega⟩ ⟨n - k, by omega⟩
        (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)),
      hsplit ⟨k, hkn⟩ ⟨n - 1, by omega⟩ ⟨0, by omega⟩ ⟨n - k + 1, by omega⟩ ⟨n - k, by omega⟩
        (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩))]
    · dsimp only [p]
      ring
    · simp [ha2]
    · simp [ha0, ha1]
  have heqf := heval f
  have heqg := heval g
  rw [heqf, heqg] at hsum
  have hsum' := neg_inj.mp hsum
  have ht1 : qCoeffs F f ⟨0, by omega⟩ * qCoeffs F f ⟨0, by omega⟩ ^ q *
      qCoeffs F f ⟨0, by omega⟩ ^ (q ^ k) =
      qCoeffs F g ⟨0, by omega⟩ * qCoeffs F g ⟨0, by omega⟩ ^ q *
        qCoeffs F g ⟨0, by omega⟩ ^ (q ^ k) := by rw [h0]
  have ht2 : qCoeffs F f ⟨0, by omega⟩ * qCoeffs F f ⟨k - 1, by omega⟩ ^ q *
      qCoeffs F f ⟨n - k + 1, by omega⟩ ^ (q ^ k) =
      qCoeffs F g ⟨0, by omega⟩ * qCoeffs F g ⟨k - 1, by omega⟩ ^ q *
        qCoeffs F g ⟨n - k + 1, by omega⟩ ^ (q ^ k) := by
    rw [h0, mul_assoc (qCoeffs F g ⟨0, by omega⟩), mul_assoc (qCoeffs F g ⟨0, by omega⟩),
      hk_1_pow]
  have ht3 : qCoeffs F f ⟨1, by omega⟩ * qCoeffs F f ⟨n - 1, by omega⟩ ^ q *
      qCoeffs F f ⟨0, by omega⟩ ^ (q ^ k) =
      qCoeffs F g ⟨1, by omega⟩ * qCoeffs F g ⟨n - 1, by omega⟩ ^ q *
        qCoeffs F g ⟨0, by omega⟩ ^ (q ^ k) := by
    rw [h0, h1]
  have ht6 : qCoeffs F f ⟨k, hkn⟩ * qCoeffs F f ⟨0, by omega⟩ ^ q *
      qCoeffs F f ⟨n - k, by omega⟩ ^ (q ^ k) =
      qCoeffs F g ⟨k, hkn⟩ * qCoeffs F g ⟨0, by omega⟩ ^ q *
        qCoeffs F g ⟨n - k, by omega⟩ ^ (q ^ k) := by
    rw [h0]
    calc
      qCoeffs F f ⟨k, hkn⟩ * qCoeffs F g ⟨0, by omega⟩ ^ q *
          qCoeffs F f ⟨n - k, by omega⟩ ^ (q ^ k)
        = qCoeffs F g ⟨0, by omega⟩ ^ q *
            (qCoeffs F f ⟨k, hkn⟩ * qCoeffs F f ⟨n - k, by omega⟩ ^ (q ^ k)) := by ring
      _ = qCoeffs F g ⟨0, by omega⟩ ^ q *
            (qCoeffs F g ⟨k, hkn⟩ * qCoeffs F g ⟨n - k, by omega⟩ ^ (q ^ k)) := by rw [hk_eq]
      _ = qCoeffs F g ⟨k, hkn⟩ * qCoeffs F g ⟨0, by omega⟩ ^ q *
            qCoeffs F g ⟨n - k, by omega⟩ ^ (q ^ k) := by ring
  rw [ht1, ht2, ht3, ht6] at hsum'
  have hcancel :
      qCoeffs F g ⟨1, by omega⟩ * qCoeffs F g ⟨k - 1, by omega⟩ ^ q *
          qCoeffs F g ⟨n - k, by omega⟩ ^ (q ^ k) +
        qCoeffs F g ⟨k, hkn⟩ * qCoeffs F g ⟨n - 1, by omega⟩ ^ q *
          qCoeffs F g ⟨n - k + 1, by omega⟩ ^ (q ^ k) =
      qCoeffs F f ⟨1, by omega⟩ * qCoeffs F f ⟨k - 1, by omega⟩ ^ q *
          qCoeffs F f ⟨n - k, by omega⟩ ^ (q ^ k) +
        qCoeffs F f ⟨k, hkn⟩ * qCoeffs F f ⟨n - 1, by omega⟩ ^ q *
          qCoeffs F f ⟨n - k + 1, by omega⟩ ^ (q ^ k) := by
    linear_combination hsum'
  exact hcancel.symm

/-- Bundled `lem1` (`main.tex` lines 219--232): all three coefficient invariants implied by
`qLinearSet E f = qLinearSet E g`. -/
theorem coeff_eq_of_qLinearSet_eq {f g : E →ₗ[F] E}
    (hL : qLinearSet E f = qLinearSet E g) :
    let n := Module.finrank F E
    let q := Nat.card F
    qCoeffs F f ⟨0, Module.finrank_pos⟩ = qCoeffs F g ⟨0, Module.finrank_pos⟩ ∧
      (∀ (k : ℕ) (hk0 : 0 < k) (hkn : k < n),
        qCoeffs F f ⟨k, hkn⟩ * qCoeffs F f ⟨n - k, by omega⟩ ^ (q ^ k) =
          qCoeffs F g ⟨k, hkn⟩ * qCoeffs F g ⟨n - k, by omega⟩ ^ (q ^ k)) ∧
      (∀ (k : ℕ) (hk2 : 2 ≤ k) (hkn : k < n),
        qCoeffs F f ⟨1, by omega⟩ * qCoeffs F f ⟨k - 1, by omega⟩ ^ q *
            qCoeffs F f ⟨n - k, by omega⟩ ^ (q ^ k) +
          qCoeffs F f ⟨k, hkn⟩ * qCoeffs F f ⟨n - 1, by omega⟩ ^ q *
            qCoeffs F f ⟨n - k + 1, by omega⟩ ^ (q ^ k) =
        qCoeffs F g ⟨1, by omega⟩ * qCoeffs F g ⟨k - 1, by omega⟩ ^ q *
            qCoeffs F g ⟨n - k, by omega⟩ ^ (q ^ k) +
          qCoeffs F g ⟨k, hkn⟩ * qCoeffs F g ⟨n - 1, by omega⟩ ^ q *
            qCoeffs F g ⟨n - k + 1, by omega⟩ ^ (q ^ k)) :=
  ⟨coeff_zero_eq_of_qLinearSet_eq hL,
    fun _ hk0 hkn ↦ coeff_mul_frobenius_eq_of_qLinearSet_eq hL hk0 hkn,
    fun _ hk2 hkn ↦ coeff_triple_eq_of_qLinearSet_eq hL hk2 hkn⟩

end TripleCoefficients

end Papers.arxiv_2212_13037
