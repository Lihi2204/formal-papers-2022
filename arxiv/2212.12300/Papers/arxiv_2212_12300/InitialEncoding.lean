module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Awnon Bhowmik, "Matrix Based Adaptive Short
   Block Cipher", arXiv:2212.12300, https://arxiv.org/abs/2212.12300. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Sqrt
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Initial Encoding Procedure (`arXiv:2212.12300`, Section 6)

This module formalizes Section 6 (, `main.tex:124-154`) of Awnon Bhowmik,
*Matrix Based Adaptive Short Block Cipher* (`arXiv:2212.12300`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* **Cantor pairing function** (`eq:1`, `main.tex:127-130`): `cantorPair`, its explicit inverse
  `cantorUnpair`, the bijection `cantorPairEquiv : ℕ × ℕ ≃ ℕ`, and primitive recursiveness
  `primrec_cantorPair`.
* **Theorem 1** (, `main.tex:131-138`): `dvd_prod_consecutive`, proved directly
  by the pigeonhole principle on remainders modulo `n` as in the source paper, together with
  the factorial strengthening `factorial_dvd_prod_consecutive`.
* **Cubic initial encoding and decoding** (`eq:encode`, `main.tex:140-154`): divisibility
  `6 ∣ n ^ 3 - n` derived from Theorem 1, the encoding maps `encodePair` and `encodeInt`,
  strict positivity when `y` is prime (ensuring unambiguous `0`-padding in Section 9), strict
  monotonicity and injectivity, and the computable natural-number decoder `decodePairNat` with
  exact round-trip recovery.
-/

public section

namespace Papers.arxiv_2212_12300

/-! ### Cantor Pairing Function (`eq:1`, `main.tex:127-130`) -/

/-- The Cantor pairing function `π(k₁, k₂) = (k₁ + k₂)(k₁ + k₂ + 1) / 2 + k₂`
(`main.tex:127-130`, ). -/
def cantorPair (k₁ k₂ : ℕ) : ℕ :=
  (k₁ + k₂) * (k₁ + k₂ + 1) / 2 + k₂

/-- The explicit inverse of the Cantor pairing function on `ℕ`. -/
def cantorUnpair (z : ℕ) : ℕ × ℕ :=
  let w := (Nat.sqrt (8 * z + 1) - 1) / 2
  let t := w * (w + 1) / 2
  let k₂ := z - t
  (w - k₂, k₂)

/-- The product of two consecutive natural numbers `m * (m + 1)` is always even. -/
theorem two_dvd_mul_succ (m : ℕ) : 2 ∣ m * (m + 1) :=
  even_iff_two_dvd.mp (Nat.even_mul_succ_self m)

/-- Exact doubled form of the Cantor pairing function (`eq:1`), avoiding integer-division
truncation: `2 * π(k₁, k₂) = (k₁ + k₂)(k₁ + k₂ + 1) + 2 k₂`. -/
theorem two_mul_cantorPair (k₁ k₂ : ℕ) :
    2 * cantorPair k₁ k₂ = (k₁ + k₂) * (k₁ + k₂ + 1) + 2 * k₂ := by
  unfold cantorPair
  have hdiv : 2 * ((k₁ + k₂) * (k₁ + k₂ + 1) / 2) = (k₁ + k₂) * (k₁ + k₂ + 1) :=
    Nat.mul_div_cancel' (two_dvd_mul_succ (k₁ + k₂))
  omega

/-- Left inverse property: `cantorUnpair (cantorPair k₁ k₂) = (k₁, k₂)`. -/
theorem cantorUnpair_cantorPair (k₁ k₂ : ℕ) :
    cantorUnpair (cantorPair k₁ k₂) = (k₁, k₂) := by
  set w := k₁ + k₂
  set z := cantorPair k₁ k₂
  have hz : 2 * z = w * (w + 1) + 2 * k₂ := two_mul_cantorPair k₁ k₂
  have hlo : (2 * w + 1) * (2 * w + 1) ≤ 8 * z + 1 := by
    have : 8 * z + 1 = (2 * w + 1) * (2 * w + 1) + 8 * k₂ := by
      have h4 : 8 * z = 4 * (2 * z) := by ring
      rw [h4, hz]
      ring
    omega
  have hhi : 8 * z + 1 < (2 * w + 3) * (2 * w + 3) := by
    have hk₂ : k₂ ≤ w := Nat.le_add_left k₂ k₁
    have h4 : 8 * z = 4 * (2 * z) := by ring
    nlinarith
  have hs_lo : 2 * w + 1 ≤ Nat.sqrt (8 * z + 1) := Nat.le_sqrt.mpr hlo
  have hs_hi : Nat.sqrt (8 * z + 1) < 2 * w + 3 := Nat.sqrt_lt.mpr hhi
  have hw : (Nat.sqrt (8 * z + 1) - 1) / 2 = w := by omega
  unfold cantorUnpair
  simp only [z, hw]
  have ht : 2 * (w * (w + 1) / 2) = w * (w + 1) :=
    Nat.mul_div_cancel' (two_dvd_mul_succ w)
  ext <;> dsimp only <;> omega

/-- Right inverse property: `cantorPair (cantorUnpair z).1 (cantorUnpair z).2 = z`. -/
theorem cantorPair_cantorUnpair (z : ℕ) :
    cantorPair (cantorUnpair z).1 (cantorUnpair z).2 = z := by
  set s := Nat.sqrt (8 * z + 1)
  set w := (s - 1) / 2
  have hs_pos : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hs_sq_le : s * s ≤ 8 * z + 1 := Nat.sqrt_le (8 * z + 1)
  have hs_lt_succ : 8 * z + 1 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (8 * z + 1)
  have h2w_le : 2 * w + 1 ≤ s := by omega
  have hs_le_2w : s ≤ 2 * w + 2 := by omega
  have hlo : (2 * w + 1) * (2 * w + 1) ≤ 8 * z + 1 :=
    le_trans (Nat.mul_le_mul h2w_le h2w_le) hs_sq_le
  have hhi : 8 * z + 1 < (2 * w + 3) * (2 * w + 3) := by
    have : s + 1 ≤ 2 * w + 3 := by omega
    exact lt_of_lt_of_le hs_lt_succ (Nat.mul_le_mul this this)
  have ht : 2 * (w * (w + 1) / 2) = w * (w + 1) :=
    Nat.mul_div_cancel' (two_dvd_mul_succ w)
  have htz : w * (w + 1) / 2 ≤ z := by nlinarith
  have hz_le : z ≤ w * (w + 1) / 2 + w := by nlinarith
  have hk2_le : z - w * (w + 1) / 2 ≤ w := by omega
  unfold cantorUnpair cantorPair
  dsimp only
  change (w - (z - w * (w + 1) / 2) + (z - w * (w + 1) / 2)) *
    (w - (z - w * (w + 1) / 2) + (z - w * (w + 1) / 2) + 1) / 2 +
    (z - w * (w + 1) / 2) = z
  have hsum : w - (z - w * (w + 1) / 2) + (z - w * (w + 1) / 2) = w :=
    Nat.sub_add_cancel hk2_le
  rw [hsum]
  exact Nat.add_sub_of_le htz

/-- The Cantor pairing equivalence `ℕ × ℕ ≃ ℕ` (`main.tex:127-130`, ). -/
def cantorPairEquiv : ℕ × ℕ ≃ ℕ where
  toFun p := cantorPair p.1 p.2
  invFun := cantorUnpair
  left_inv p := cantorUnpair_cantorPair p.1 p.2
  right_inv := cantorPair_cantorUnpair

/-- The Cantor pairing function `π : ℕ × ℕ → ℕ` is bijective (`main.tex:127-130`). -/
theorem cantorPair_bijective : Function.Bijective (fun p : ℕ × ℕ ↦ cantorPair p.1 p.2) :=
  cantorPairEquiv.bijective

/-- The Cantor pairing function `π : ℕ × ℕ → ℕ` is primitive recursive
(`main.tex:127-130`, ). -/
theorem primrec_cantorPair : Primrec (fun p : ℕ × ℕ ↦ cantorPair p.1 p.2) := by
  have hsum : Primrec (fun p : ℕ × ℕ ↦ p.1 + p.2) :=
    Primrec.nat_add.comp Primrec.fst Primrec.snd
  have hsucc : Primrec (fun p : ℕ × ℕ ↦ p.1 + p.2 + 1) :=
    Primrec.nat_add.comp hsum (Primrec.const 1)
  have hmul : Primrec (fun p : ℕ × ℕ ↦ (p.1 + p.2) * (p.1 + p.2 + 1)) :=
    Primrec.nat_mul.comp hsum hsucc
  have hdiv : Primrec (fun p : ℕ × ℕ ↦ (p.1 + p.2) * (p.1 + p.2 + 1) / 2) :=
    Primrec.nat_div.comp hmul (Primrec.const 2)
  exact Primrec.nat_add.comp hdiv Primrec.snd

/-! ### Theorem 1: Product of `n` Consecutive Integers (, `main.tex:131-138`) -/

/-- **Theorem 1** (, `main.tex:131-138`): the product of `n` consecutive integers
(for positive `n`) is divisible by `n`.

Follows the source proof by contradiction and the pigeonhole principle on remainders modulo `n`. -/
theorem dvd_prod_consecutive (k : ℤ) {n : ℕ} (hn : 0 < n) :
    (n : ℤ) ∣ ∏ i ∈ Finset.range n, (k + (i : ℤ)) := by
  by_contra hndvd
  have hfactor : ∀ i ∈ Finset.range n, ¬ ((n : ℤ) ∣ k + (i : ℤ)) := by
    intro i hi hdvd
    exact hndvd (dvd_trans hdvd (Finset.dvd_prod_of_mem _ hi))
  have hmaps :
      Set.MapsTo (fun i : ℕ ↦ (k + (i : ℤ)) % (n : ℤ))
        (Finset.range n) (Finset.Ico (1 : ℤ) (n : ℤ)) := by
    intro i hi
    rw [Finset.mem_coe, Finset.mem_Ico]
    have hn_pos : (0 : ℤ) < n := Int.natCast_pos.mpr hn
    have hmod_nonneg : 0 ≤ (k + (i : ℤ)) % (n : ℤ) := Int.emod_nonneg _ (ne_of_gt hn_pos)
    have hmod_lt : (k + (i : ℤ)) % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ hn_pos
    have hmod_ne : (k + (i : ℤ)) % (n : ℤ) ≠ 0 := by
      intro h0
      exact hfactor i hi (Int.dvd_of_emod_eq_zero h0)
    dsimp only
    omega
  have hcard : (Finset.Ico (1 : ℤ) (n : ℤ)).card < (Finset.range n).card := by
    rw [Int.card_Ico, Finset.card_range]
    omega
  obtain ⟨i, hi, j, hj, hne, hmod_eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rw [Finset.mem_range] at hi hj
  have hdvd_diff : (n : ℤ) ∣ (k + (j : ℤ)) - (k + (i : ℤ)) := by
    rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmod_eq, sub_self, Int.zero_emod]
  have hdvd_sub : (n : ℤ) ∣ (j : ℤ) - (i : ℤ) := by
    simpa [add_sub_add_left_eq_sub] using hdvd_diff
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hle : (n : ℤ) ≤ (j : ℤ) - (i : ℤ) := Int.le_of_dvd (by omega) hdvd_sub
    omega
  · have hdvd_sub' : (n : ℤ) ∣ (i : ℤ) - (j : ℤ) := by
      simpa using hdvd_sub.neg_right
    have hle : (n : ℤ) ≤ (i : ℤ) - (j : ℤ) := Int.le_of_dvd (by omega) hdvd_sub'
    omega

/-- Auxiliary product-to-ascending-factorial identity on `ℤ`. -/
private lemma prod_range_natCast_eq_ascFactorial (m n : ℕ) :
    ∏ i ∈ Finset.range n, ((m : ℤ) + (i : ℤ)) = ((m.ascFactorial n : ℕ) : ℤ) := by
  induction n with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ih, Nat.ascFactorial_succ]
    push_cast
    ring

/-- Factorial strengthening of Theorem 1: for every integer `k` and `n : ℕ`, the product of `n`
consecutive integers `k, k + 1, ..., k + n - 1` is divisible by `n!`. -/
theorem factorial_dvd_prod_consecutive (k : ℤ) (n : ℕ) :
    (n.factorial : ℤ) ∣ ∏ i ∈ Finset.range n, (k + (i : ℤ)) := by
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    rw [prod_range_natCast_eq_ascFactorial]
    exact Int.ofNat_dvd.mpr (Nat.factorial_dvd_ascFactorial k n)
  · by_cases hzero : k + (n : ℤ) ≤ 0
    · set m : ℕ := Int.toNat (-(k + (n : ℤ)) + 1)
      have hm : (m : ℤ) = -(k + (n : ℤ)) + 1 := by omega
      have hprod_neg :
          ∏ i ∈ Finset.range n, (k + (i : ℤ)) =
            (-1 : ℤ) ^ n * ∏ i ∈ Finset.range n, ((m : ℤ) + (i : ℤ)) := by
        have hstep :
            ∏ i ∈ Finset.range n, (k + (i : ℤ)) =
              ∏ i ∈ Finset.range n, ((-1 : ℤ) * ((m : ℤ) + ((n - 1 - i : ℕ) : ℤ))) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          omega
        rw [hstep, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
        congr 1
        exact Finset.prod_range_reflect (fun i ↦ (m : ℤ) + (i : ℤ)) n
      rw [hprod_neg, prod_range_natCast_eq_ascFactorial]
      exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (Nat.factorial_dvd_ascFactorial m n)) _
    · have hmem : Int.toNat (-k) ∈ Finset.range n := by
        rw [Finset.mem_range]
        omega
      have hzero_term : k + ((Int.toNat (-k) : ℕ) : ℤ) = 0 := by omega
      have hprod_zero : ∏ i ∈ Finset.range n, (k + (i : ℤ)) = 0 :=
        Finset.prod_eq_zero hmem hzero_term
      rw [hprod_zero]
      exact dvd_zero _

/-! ### Initial Cubic Encoding and Decoding (`eq:encode`, `main.tex:140-154`) -/

/-- Divisibility `6 ∣ n ^ 3 - n` (`main.tex:147`), derived from Theorem 1 (`dvd_prod_consecutive`)
applied to the consecutive-integer products of lengths `2` and `3`. -/
theorem six_dvd_cube_sub_self (n : ℤ) : (6 : ℤ) ∣ n ^ 3 - n := by
  have hfac : n ^ 3 - n = (n - 1) * n * (n + 1) := by ring
  have h3 : (3 : ℤ) ∣ n ^ 3 - n := by
    have hprod3 : ∏ i ∈ Finset.range 3, ((n - 1) + (i : ℤ)) = n ^ 3 - n := by
      simp [Finset.prod_range_succ]
      ring
    rw [← hprod3]
    exact dvd_prod_consecutive (n - 1) (by decide : 0 < 3)
  have h2 : (2 : ℤ) ∣ n ^ 3 - n := by
    have hprod2 : ∏ i ∈ Finset.range 2, ((n - 1) + (i : ℤ)) = (n - 1) * n := by
      simp [Finset.prod_range_succ]
    have hdvd2 : (2 : ℤ) ∣ (n - 1) * n := by
      rw [← hprod2]
      exact dvd_prod_consecutive (n - 1) (by decide : 0 < 2)
    rw [hfac]
    exact dvd_mul_of_dvd_left hdvd2 (n + 1)
  have hcop : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  simpa using hcop.mul_dvd h2 h3

/-- Initial encoding map (`eq:encode`, `main.tex:143-148`): given an ASCII value `x` and a prime
`y`, computes `t = (x + y - 1)(x + y)(x + y + 1) / 6`. -/
def encodePair (x y : ℕ) : ℕ :=
  (x + y - 1) * (x + y) * (x + y + 1) / 6

/-- Integer form of the initial encoding map (`eq:encode`, `main.tex:143-148`). -/
def encodeInt (x y : ℤ) : ℤ :=
  (x + y - 1) * (x + y) * (x + y + 1) / 6

/-- Auxiliary identity `(m - 1) * m * (m + 1) = m ^ 3 - m` on `ℕ` (valid even at `m = 0`). -/
private lemma nat_pred_mul_self_mul_succ (m : ℕ) :
    (m - 1) * m * (m + 1) = m ^ 3 - m := by
  cases m with
  | zero => simp
  | succ k =>
    have hle : k + 1 ≤ (k + 1) ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) (k + 1)
    rw [Nat.add_sub_cancel]
    zify [hle]
    ring

/-- Divisibility `6 ∣ m ^ 3 - m` on `ℕ`. -/
theorem six_dvd_nat_cube_sub_self (m : ℕ) : 6 ∣ m ^ 3 - m := by
  have hm_le : m ≤ m ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) m
  have h6 : (6 : ℤ) ∣ ((m ^ 3 - m : ℕ) : ℤ) := by
    rw [Nat.cast_sub hm_le, Nat.cast_pow]
    exact six_dvd_cube_sub_self (m : ℤ)
  exact Int.ofNat_dvd.mp h6

/-- Rewriting `encodePair` as `((x + y) ^ 3 - (x + y)) / 6` (`main.tex:147`). -/
theorem encodePair_eq_cube_sub_div_six (x y : ℕ) :
    encodePair x y = ((x + y) ^ 3 - (x + y)) / 6 := by
  unfold encodePair
  rw [nat_pred_mul_self_mul_succ]

/-- Exact cleared-denominator equation `6 * encodePair x y = (x + y) ^ 3 - (x + y)`
(`main.tex:147`). -/
theorem six_mul_encodePair (x y : ℕ) :
    6 * encodePair x y = (x + y) ^ 3 - (x + y) := by
  rw [encodePair_eq_cube_sub_div_six]
  exact Nat.mul_div_cancel' (six_dvd_nat_cube_sub_self (x + y))

/-- Exact cleared-denominator equation in `ℤ`: `6 * encodeInt x y = (x + y) ^ 3 - (x + y)`. -/
theorem six_mul_encodeInt (x y : ℤ) :
    6 * encodeInt x y = (x + y) ^ 3 - (x + y) := by
  unfold encodeInt
  have hfac : (x + y - 1) * (x + y) * (x + y + 1) = (x + y) ^ 3 - (x + y) := by ring
  rw [hfac]
  exact Int.mul_ediv_cancel' (six_dvd_cube_sub_self (x + y))

/-- Compatibility of `encodePair` and `encodeInt` under coercion `ℕ → ℤ`. -/
theorem encodePair_cast_int (x y : ℕ) :
    (encodePair x y : ℤ) = encodeInt (x : ℤ) (y : ℤ) := by
  have h1 : (6 : ℤ) * (encodePair x y : ℤ) = ((x : ℤ) + (y : ℤ)) ^ 3 - ((x : ℤ) + (y : ℤ)) := by
    have hle : x + y ≤ (x + y) ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) (x + y)
    have hnat := six_mul_encodePair x y
    zify [hle] at hnat
    linarith
  have h2 : (6 : ℤ) * encodeInt (x : ℤ) (y : ℤ) =
      ((x : ℤ) + (y : ℤ)) ^ 3 - ((x : ℤ) + (y : ℤ)) := six_mul_encodeInt x y
  omega

/-- Every encoded value with `2 ≤ x + y` is strictly positive (`≥ 1`). -/
theorem encodePair_pos_of_two_le {x y : ℕ} (h : 2 ≤ x + y) : 0 < encodePair x y := by
  have hmul : 6 ≤ (x + y) ^ 3 - (x + y) := by
    rw [← nat_pred_mul_self_mul_succ]
    have h12 : 1 * 2 ≤ (x + y - 1) * (x + y) := Nat.mul_le_mul (by omega) h
    have h123 : (1 * 2) * 3 ≤ ((x + y - 1) * (x + y)) * (x + y + 1) :=
      Nat.mul_le_mul h12 (by omega)
    omega
  have heq := six_mul_encodePair x y
  omega

/-- When `y` is prime (so `2 ≤ y`), `encodePair x y` is strictly positive for every `x : ℕ`.
This ensures `0`-padding in Section 9 never collides with any encoded symbol. -/
theorem encodePair_pos_of_prime (x : ℕ) {y : ℕ} (hy : y.Prime) : 0 < encodePair x y :=
  encodePair_pos_of_two_le (by have := hy.two_le; omega)

/-- Strict monotonicity of `n ↦ n ^ 3 - n` on positive natural numbers (`n ≥ 1`). -/
theorem cube_sub_self_strictMono_nat {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    a ^ 3 - a < b ^ 3 - b := by
  have ha_le : a ≤ a ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) a
  have hb_le : b ≤ b ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) b
  zify [ha_le, hb_le]
  have ha1 : (1 : ℤ) ≤ a := by omega
  have hab1 : (a : ℤ) < b := by omega
  have hdiff :
      ((b : ℤ) ^ 3 - b) - ((a : ℤ) ^ 3 - a) =
        ((b : ℤ) - a) * ((b : ℤ) ^ 2 + b * a + a ^ 2 - 1) := by ring
  have hpos : 0 < ((b : ℤ) - a) * ((b : ℤ) ^ 2 + b * a + a ^ 2 - 1) :=
    mul_pos (by linarith) (by nlinarith)
  linarith

/-- For fixed `y > 0`, `x ↦ encodePair x y` is strictly increasing on `ℕ`. -/
theorem encodePair_strictMono_left {y : ℕ} (hy : 0 < y) :
    StrictMono (fun x ↦ encodePair x y) := by
  intro a b hab
  dsimp only
  have hlt : (a + y) ^ 3 - (a + y) < (b + y) ^ 3 - (b + y) :=
    cube_sub_self_strictMono_nat (by omega) (by omega)
  have ha := six_mul_encodePair a y
  have hb := six_mul_encodePair b y
  omega

/-- For fixed `y > 0`, `x ↦ encodePair x y` is injective on `ℕ`. -/
theorem encodePair_injective_left {y : ℕ} (hy : 0 < y) :
    Function.Injective (fun x ↦ encodePair x y) :=
  (encodePair_strictMono_left hy).injective

/-- Computable natural-number solver for the depressed cubic `n ^ 3 - n = 6 * t` (`main.tex:152`,
`218`), returning the unique positive integer root `n ≥ 1` whenever `t = (n ^ 3 - n) / 6`. -/
def decodeSumNat (t : ℕ) : ℕ :=
  Nat.findGreatest (fun n ↦ n ^ 3 - n ≤ 6 * t) (t + 1)

/-- Computable natural-number decoder (`main.tex:150-154`): given `t` and known prime `y`, solves
`n ^ 3 - n - 6 * t = 0` for `n` and returns `x = n - y`. -/
def decodePairNat (t y : ℕ) : ℕ :=
  decodeSumNat t - y

/-- Bound `n ≤ (n ^ 3 - n) / 6 + 1` for every `n : ℕ`. -/
private lemma le_encodePair_sum_add_one (n : ℕ) :
    n ≤ (n ^ 3 - n) / 6 + 1 := by
  cases n with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simp
    | succ m =>
      have hmul : 6 * (m + 1) ≤ (m + 2) ^ 3 - (m + 2) := by
        rw [← nat_pred_mul_self_mul_succ]
        have hsub : m + 2 - 1 = m + 1 := by omega
        rw [hsub]
        have h23 : 2 * 3 ≤ (m + 2) * (m + 2 + 1) := Nat.mul_le_mul (by omega) (by omega)
        have hmul' : (m + 1) * (2 * 3) ≤ (m + 1) * ((m + 2) * (m + 2 + 1)) :=
          Nat.mul_le_mul_left (m + 1) h23
        linarith
      have hq : m + 1 ≤ ((m + 2) ^ 3 - (m + 2)) / 6 :=
        (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mpr (by omega)
      change m + 2 ≤ ((m + 2) ^ 3 - (m + 2)) / 6 + 1
      omega

/-- Exact root recovery: `decodeSumNat (encodePair x y) = x + y` whenever `1 ≤ x + y`. -/
theorem decodeSumNat_encodePair {x y : ℕ} (h : 1 ≤ x + y) :
    decodeSumNat (encodePair x y) = x + y := by
  unfold decodeSumNat
  rw [Nat.findGreatest_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [encodePair_eq_cube_sub_div_six]
    exact le_encodePair_sum_add_one (x + y)
  · intro _
    rw [six_mul_encodePair]
  · intro m hm _ hle
    have hlt := cube_sub_self_strictMono_nat h hm
    rw [six_mul_encodePair] at hle
    omega

/-- Exact round-trip decoding for the initial encoding procedure (`main.tex:141-154`):
`decodePairNat (encodePair x y) y = x` whenever `1 ≤ x + y`. -/
theorem decodePairNat_encodePair {x y : ℕ} (h : 1 ≤ x + y) :
    decodePairNat (encodePair x y) y = x := by
  unfold decodePairNat
  rw [decodeSumNat_encodePair h]
  exact Nat.add_sub_cancel x y

/-- Exact round-trip decoding whenever `y` is prime (`main.tex:143-154`). -/
theorem decodePairNat_encodePair_of_prime (x : ℕ) {y : ℕ} (hy : y.Prime) :
    decodePairNat (encodePair x y) y = x :=
  decodePairNat_encodePair (by have := hy.two_le; omega)

end Papers.arxiv_2212_12300
