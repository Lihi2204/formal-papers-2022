module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh S Thakur, "Fermat-Wilson
   Supercongruences, arithmetic derivatives and strange factorizations", arXiv:2211.01076 (v1),
   https://arxiv.org/abs/2211.01076v1, DOI: https://doi.org/10.5802/jtnb.1285. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_01076.CarlitzFactorials
public import Papers.arxiv_2211_01076.KroneckerPoly

import Mathlib.Data.Nat.Prime.Basic

/-!
# Barrett-Reduced Kronecker Rabin Irreducibility Certificates over `ZMod 3`

This module implements Barrett modular multiplication, Frobenius exponentiation, segmented
checkpoint verification, and Rabin irreducibility certificate soundness over `(ZMod 3)[X]` using
the base-`2^24` Kronecker representation from `KroneckerPoly`.

## Main declarations

* `mulModB`, `cubeModB`, `frobNB`: Barrett modular multiplication, cubing, and iterated Frobenius
  reduction modulo a monic polynomial `fTail + base24 ^ d`.
* `checkBezoutExact_sound`: soundness of exact Kronecker Bézout identity verification.
* `BarrettCert`: compact base-`4` Rabin irreducibility certificate for polynomials whose degree
  has at most two distinct prime factors.
* `checkSegB`, `checkSeg4`, `checkBarrettHead`: computable certificate checkers.
* `checkSeg4_single`, `checkSeg4_full`, `checkBarrett_sound`: soundness theorems proving
  `Monic`, exact `natDegree`, and `Irreducible` for any certified polynomial in `(ZMod 3)[X]`.
-/

public section

namespace Papers.arxiv_2211_01076

open Polynomial

/-! ### 1. Barrett Modular Multiplication and Frobenius Iteration -/

/-- Barrett modular multiplication `a * b mod (fTail + base24 ^ d)` using precomputed reciprocal
`g = X ^ (2 * d) / F` (degree `d`) and negated tail `fNeg`. -/
@[expose] def mulModB (depth : ℕ) (shD g fNeg a b : ℕ) : ℕ :=
  let p := a * b
  let q := ((p / shD) * g) / shD
  normTree depth ((p % shD) + ((q * fNeg) % shD))

/-- Soundness of `mulModB`: preserves `DigitsLe d 2` and reduces `polyOfNat a * polyOfNat b`
modulo `polyOfNat (fTail + base24 ^ d)`. -/
theorem mulModB_spec {depth d fTail g fNeg a b : ℕ}
    (hk : depth ≤ 9) (hd : 2 ≤ d) (hd2 : d + 2 ≤ 2 ^ depth)
    (hf : DigitsLe d 2 fTail)
    (hg : DigitsLe (d + 1) 2 g)
    (hneg : fNeg = negTailTree depth fTail)
    (hinv : normTree depth (((fTail + base24 ^ d) * g) / base24 ^ d) = base24 ^ d)
    (hprod_bound : d * 4 + (d + 1) * (d * (d * 4) * 2) * 2 < base24)
    (ha : DigitsLe d 2 a) (hb : DigitsLe d 2 b) :
    DigitsLe d 2 (mulModB depth (base24 ^ d) g fNeg a b) ∧
      polyOfNat (fTail + base24 ^ d) ∣
        polyOfNat a * polyOfNat b -
          polyOfNat (mulModB depth (base24 ^ d) g fNeg a b) := by
  have hb0 : (d + 1) * (d * (d * 4) * 2) * 2 < base24 := by omega
  have hb1 : d * (d * 2 * 2) * 2 < base24 := by
    have h1 : d * (d * 2 * 2) * 2 = 1 * (d * (d * 4) * 2) * 1 := by ring
    have h2 : 1 * (d * (d * 4) * 2) * 1 ≤ (d + 1) * (d * (d * 4) * 2) * 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
    omega
  have hb2 : (d + 1) * (2 + 2) * 2 < base24 := by
    have h4 : 2 + 2 ≤ d * (d * 4) * 2 := by nlinarith
    have h5 : (d + 1) * (2 + 2) * 2 ≤ (d + 1) * (d * (d * 4) * 2) * 2 := by nlinarith
    omega
  have hb3 : d * 2 * 2 < base24 := by
    have : d * 2 * 2 ≤ d * (d * 2 * 2) * 2 := by nlinarith
    omega
  have hb4 : d * 2 * 2 + (d + 1) * (d * (d * 4) * 2) * 2 < base24 := by
    have h4 : d * 2 * 2 = d * 4 := by ring
    omega
  have hpow_d := polyOfNat_pow_base d
  have hf_w : DigitsLe (d + 1) 2 fTail := digitsLe_succ_right hf
  obtain ⟨hf_add_d, hf_add_p⟩ := digitsLe_add (by decide : 2 + 2 < base24) hf_w hpow_d.1
  obtain ⟨hfg_d, hfg_p⟩ := digitsLe_mul hb2 hf_add_d hg
  rw [show d + 1 + (d + 1) = d + (d + 2) from by omega, digitsLe_add_split] at hfg_d
  rcases hfg_d with ⟨hfg_lo_d, hfg_hi_d⟩
  have hfg_hi_w : DigitsLe (2 ^ depth) ((d + 1) * (2 + 2) * 2)
      (((fTail + base24 ^ d) * g) / base24 ^ d) :=
    digitsLe_weaken hd2 hfg_hi_d
  have hnorm_inv := normTree_spec hk (by omega) hfg_hi_w
  rw [hinv, hpow_d.2] at hnorm_inv
  have hfg_split := polyOfNat_add_mul_pow
    (b := ((fTail + base24 ^ d) * g) / base24 ^ d) hfg_lo_d (by omega)
  rw [mul_comm (_ / base24 ^ d), Nat.mod_add_div, hfg_p, hf_add_p, hpow_d.2, ← hnorm_inv.2]
    at hfg_split
  set F := polyOfNat fTail + X ^ d
  set G := polyOfNat g
  set E_fg := polyOfNat (((fTail + base24 ^ d) * g) % base24 ^ d)
  have hFG_eq : F * G = X ^ (2 * d) + E_fg := by
    rw [hfg_split, add_comm]
    congr 1
    rw [← pow_add, two_mul]
  obtain ⟨hab_d, hab_p⟩ := digitsLe_mul hb3 ha hb
  rw [digitsLe_add_split (a := d) (b := d)] at hab_d
  rcases hab_d with ⟨hab_lo_d, hab_hi_d⟩
  set p := a * b
  have hp_split := polyOfNat_add_mul_pow (b := p / base24 ^ d) hab_lo_d (by omega)
  rw [mul_comm (p / base24 ^ d), Nat.mod_add_div, hab_p] at hp_split
  obtain ⟨hq_pre_d, hq_pre_p⟩ := digitsLe_mul hb1 hab_hi_d hg
  rw [digitsLe_add_split (a := d) (b := d + 1)] at hq_pre_d
  rcases hq_pre_d with ⟨hq_lo_d, hq_hi_d⟩
  set q := ((p / base24 ^ d) * g) / base24 ^ d
  have hq_hi_d' : DigitsLe (d + 1) (d * (d * 4) * 2) q := by
    simpa only [show d * 2 * 2 = d * 4 from by ring] using hq_hi_d
  have hq_split := polyOfNat_add_mul_pow (b := q) hq_lo_d (by omega)
  rw [mul_comm q, Nat.mod_add_div, hq_pre_p] at hq_split
  have hf_depth : DigitsLe (2 ^ depth) 2 fTail := digitsLe_weaken (by omega) hf
  have hfneg_spec := negTailTree_spec hk hf_depth
  rw [← hneg] at hfneg_spec
  obtain ⟨hqf_d, hqf_p⟩ := digitsLe_mul hb0 hq_hi_d' hfneg_spec.1
  rw [show d + 1 + 2 ^ depth = d + (1 + 2 ^ depth) from by omega, digitsLe_add_split] at hqf_d
  rcases hqf_d with ⟨hqf_lo_d, hqf_hi_d⟩
  have hqf_split := polyOfNat_add_mul_pow (b := (q * fNeg) / base24 ^ d) hqf_lo_d (by omega)
  rw [mul_comm ((q * fNeg) / base24 ^ d), Nat.mod_add_div, hqf_p, hfneg_spec.2] at hqf_split
  obtain ⟨hsum_d, hsum_p⟩ := digitsLe_add hb4 hab_lo_d hqf_lo_d
  have hsum_w : DigitsLe (2 ^ depth) (d * 2 * 2 + (d + 1) * (d * (d * 4) * 2) * 2)
      (p % base24 ^ d + (q * fNeg) % base24 ^ d) :=
    digitsLe_weaken (by omega) hsum_d
  obtain ⟨hnorm_d, hnorm_p⟩ := normTree_spec hk (by omega) hsum_w
  set r := mulModB depth (base24 ^ d) g fNeg a b
  change DigitsLe (2 ^ depth) 2 r at hnorm_d
  change polyOfNat r = polyOfNat (p % base24 ^ d + (q * fNeg) % base24 ^ d) at hnorm_p
  set P_hi := polyOfNat (p / base24 ^ d)
  set P_lo := polyOfNat (p % base24 ^ d)
  set Q := polyOfNat q
  set R_q := polyOfNat (((p / base24 ^ d) * g) % base24 ^ d)
  set U := polyOfNat ((q * fNeg) / base24 ^ d)
  set W := polyOfNat ((q * fNeg) % base24 ^ d)
  have hp_poly : polyOfNat a * polyOfNat b = P_lo + X ^ d * P_hi := by rw [hp_split]
  have hq_poly : P_hi * G = R_q + X ^ d * Q := by rw [hq_split]
  have hqf_poly : Q * (-polyOfNat fTail) = W + X ^ d * U := by rw [hqf_split]
  have hr_poly : polyOfNat r = P_lo + W := by rw [hnorm_p, hsum_p]
  have hF_deg : F.natDegree = d := by
    have hlt : (polyOfNat fTail).natDegree < d := polyOfNat_natDegree_lt (by omega) hf
    rw [show F = X ^ d + polyOfNat fTail from by ring,
      natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; exact hlt), natDegree_X_pow]
  have hW_deg : W.natDegree < d := polyOfNat_natDegree_lt (by omega) hqf_lo_d
  have hP_hi_deg : P_hi.natDegree < d := polyOfNat_natDegree_lt (by omega) hab_hi_d
  have hR_q_deg : R_q.natDegree < d := polyOfNat_natDegree_lt (by omega) hq_lo_d
  have hE_fg_deg : E_fg.natDegree < d := polyOfNat_natDegree_lt (by omega) hfg_lo_d
  have hF_poly : F = polyOfNat (fTail + base24 ^ d) := by rw [hf_add_p, hpow_d.2]
  have hQF_decomp : Q * F = X ^ d * (Q - U) - W := by
    calc Q * F = Q * X ^ d - Q * (-polyOfNat fTail) := by dsimp [F]; ring
      _ = Q * X ^ d - (W + X ^ d * U) := by rw [hqf_poly]
      _ = X ^ d * (Q - U) - W := by ring
  have hP_hi_mul : X ^ (2 * d) * P_hi - X ^ d * Q * F = F * R_q - P_hi * E_fg := by
    calc X ^ (2 * d) * P_hi - X ^ d * Q * F
      _ = P_hi * (X ^ (2 * d) + E_fg) - X ^ d * Q * F - P_hi * E_fg := by ring
      _ = P_hi * (F * G) - X ^ d * Q * F - P_hi * E_fg := by rw [hFG_eq]
      _ = F * (P_hi * G - X ^ d * Q) - P_hi * E_fg := by ring
      _ = F * R_q - P_hi * E_fg := by rw [hq_poly]; ring
  have hX_pow_eq : X ^ (2 * d) * (P_hi - Q + U) = F * R_q - P_hi * E_fg - X ^ d * W := by
    have hsplit_pow : X ^ d * X ^ d = (X ^ (2 * d) : (ZMod 3)[X]) := by rw [← pow_add, two_mul]
    calc X ^ (2 * d) * (P_hi - Q + U)
      _ = X ^ (2 * d) * P_hi - X ^ d * (X ^ d * (Q - U)) := by rw [← hsplit_pow]; ring
      _ = X ^ (2 * d) * P_hi - X ^ d * (Q * F + W) := by rw [hQF_decomp]; ring
      _ = (X ^ (2 * d) * P_hi - X ^ d * Q * F) - X ^ d * W := by ring
      _ = F * R_q - P_hi * E_fg - X ^ d * W := by rw [hP_hi_mul]
  have hFR_deg : (F * R_q).natDegree < 2 * d := by
    by_cases hR0 : R_q = 0
    · rw [hR0, mul_zero, natDegree_zero]; omega
    · rw [natDegree_mul (by intro h; rw [h, natDegree_zero] at hF_deg; omega) hR0, hF_deg]
      omega
  have hPE_deg : (P_hi * E_fg).natDegree < 2 * d := by
    by_cases hP0 : P_hi = 0
    · rw [hP0, zero_mul, natDegree_zero]; omega
    · by_cases hE0 : E_fg = 0
      · rw [hE0, mul_zero, natDegree_zero]; omega
      · rw [natDegree_mul hP0 hE0]; omega
  have hXW_deg : (X ^ d * W).natDegree < 2 * d := by
    by_cases hW0 : W = 0
    · rw [hW0, mul_zero, natDegree_zero]; omega
    · rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hW0, natDegree_X_pow]; omega
  have hRHS_deg : (F * R_q - P_hi * E_fg - X ^ d * W).natDegree < 2 * d :=
    lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (lt_of_le_of_lt (natDegree_sub_le _ _)
      (max_lt hFR_deg hPE_deg)) hXW_deg)
  have hzero : P_hi - Q + U = 0 := eq_zero_of_X_pow_mul_natDegree_lt hRHS_deg hX_pow_eq
  have hP_hi_eq : P_hi = Q - U := by linear_combination hzero
  have hdiv_poly : polyOfNat a * polyOfNat b - polyOfNat r = Q * F := by
    rw [hp_poly, hr_poly, hP_hi_eq, hQF_decomp]; ring
  have hr_split : DigitsLe d 2 (r % base24 ^ d) ∧
      DigitsLe (2 ^ depth - d) 2 (r / base24 ^ d) := by
    have hsum_eq : 2 ^ depth = d + (2 ^ depth - d) := by omega
    rw [hsum_eq] at hnorm_d
    exact digitsLe_add_split.mp hnorm_d
  have hpoly_zero : polyOfNat (r / base24 ^ d) = 0 := by
    have hsplit_r := polyOfNat_add_mul_pow (b := r / base24 ^ d) hr_split.1 (by decide : 2 < base24)
    rw [mul_comm (r / base24 ^ d), Nat.mod_add_div, hr_poly] at hsplit_r
    have hsum_deg : (P_lo + W).natDegree < d :=
      lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (polyOfNat_natDegree_lt (by omega) hab_lo_d)
        hW_deg)
    have hlo_deg : (polyOfNat (r % base24 ^ d)).natDegree < d :=
      polyOfNat_natDegree_lt (by omega) hr_split.1
    have hEq : X ^ d * polyOfNat (r / base24 ^ d) = (P_lo + W) - polyOfNat (r % base24 ^ d) := by
      linear_combination -hsplit_r
    have hrhs : ((P_lo + W) - polyOfNat (r % base24 ^ d)).natDegree < d :=
      lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hsum_deg hlo_deg)
    exact eq_zero_of_X_pow_mul_natDegree_lt hrhs hEq
  have hr_div_zero : r / base24 ^ d = 0 :=
    polyOfNat_inj (2 ^ depth - d) (r / base24 ^ d) 0 hr_split.2 (digitsLe_zero_val _ 2)
      (hpoly_zero.trans polyOfNat_zero.symm)
  have hr_lt : r < base24 ^ d := by
    rw [← Nat.div_add_mod r (base24 ^ d), hr_div_zero, mul_zero, zero_add]
    exact Nat.mod_lt _ (pow_pos (by decide) d)
  rw [Nat.mod_eq_of_lt hr_lt] at hr_split
  exact ⟨hr_split.1, ⟨Q, by rw [← hF_poly, hdiv_poly, mul_comm]⟩⟩

/-- Modular cubing `a ^ 3 mod (fTail + base24 ^ d)` via two Barrett multiplications. -/
@[expose] def cubeModB (depth shD g fNeg a : ℕ) : ℕ :=
  let m := mulModB depth shD g fNeg a a
  mulModB depth shD g fNeg m a

/-- Soundness of `cubeModB`. -/
theorem cubeModB_spec {depth d fTail g fNeg a : ℕ}
    (hk : depth ≤ 9) (hd : 2 ≤ d) (hd2 : d + 2 ≤ 2 ^ depth)
    (hf : DigitsLe d 2 fTail) (hg : DigitsLe (d + 1) 2 g) (hneg : fNeg = negTailTree depth fTail)
    (hinv : normTree depth (((fTail + base24 ^ d) * g) / base24 ^ d) = base24 ^ d)
    (hb : d * 4 + (d + 1) * (d * (d * 4) * 2) * 2 < base24)
    (ha : DigitsLe d 2 a) :
    DigitsLe d 2 (cubeModB depth (base24 ^ d) g fNeg a) ∧
      polyOfNat (fTail + base24 ^ d) ∣
        (polyOfNat a) ^ 3 - polyOfNat (cubeModB depth (base24 ^ d) g fNeg a) := by
  have hm := mulModB_spec hk hd hd2 hf hg hneg hinv hb ha ha
  have hc := mulModB_spec hk hd hd2 hf hg hneg hinv hb hm.1 ha
  refine ⟨hc.1, ?_⟩
  obtain ⟨q₁, hq₁⟩ := hm.2
  obtain ⟨q₂, hq₂⟩ := hc.2
  refine ⟨q₁ * polyOfNat a + q₂, ?_⟩
  dsimp only [cubeModB]
  linear_combination (polyOfNat a) * hq₁ + hq₂

/-- Iterated Frobenius map `a ↦ a ^ (3 ^ m) mod (fTail + base24 ^ d)`. -/
@[expose] def frobNB (depth shD g fNeg : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | m + 1, a => cubeModB depth shD g fNeg (frobNB depth shD g fNeg m a)

/-- Soundness of `frobNB`. -/
theorem frobNB_spec {depth d fTail g fNeg : ℕ}
    (hk : depth ≤ 9) (hd : 2 ≤ d) (hd2 : d + 2 ≤ 2 ^ depth)
    (hf : DigitsLe d 2 fTail) (hg : DigitsLe (d + 1) 2 g) (hneg : fNeg = negTailTree depth fTail)
    (hinv : normTree depth (((fTail + base24 ^ d) * g) / base24 ^ d) = base24 ^ d)
    (hb : d * 4 + (d + 1) * (d * (d * 4) * 2) * 2 < base24) :
    ∀ (m a : ℕ), DigitsLe d 2 a →
      DigitsLe d 2 (frobNB depth (base24 ^ d) g fNeg m a) ∧
        polyOfNat (fTail + base24 ^ d) ∣
          (polyOfNat a) ^ (3 ^ m) - polyOfNat (frobNB depth (base24 ^ d) g fNeg m a)
  | 0, a, ha => ⟨ha, ⟨0, by simp [frobNB]⟩⟩
  | m + 1, a, ha => by
    obtain ⟨hm_d, hm_dvd⟩ := frobNB_spec hk hd hd2 hf hg hneg hinv hb m a ha
    obtain ⟨hc_d, hc_dvd⟩ := cubeModB_spec hk hd hd2 hf hg hneg hinv hb hm_d
    refine ⟨hc_d, ?_⟩
    have hpow : polyOfNat (fTail + base24 ^ d) ∣
        (polyOfNat a) ^ (3 ^ (m + 1)) -
          (polyOfNat (frobNB depth (base24 ^ d) g fNeg m a)) ^ 3 := by
      rw [pow_succ, pow_mul]
      exact hm_dvd.trans (sub_dvd_pow_sub_pow _ _ 3)
    obtain ⟨q₁, hq₁⟩ := hpow
    obtain ⟨q₂, hq₂⟩ := hc_dvd
    exact ⟨q₁ + q₂, by
      change (polyOfNat a) ^ (3 ^ (m + 1)) -
        polyOfNat (cubeModB depth (base24 ^ d) g fNeg (frobNB depth (base24 ^ d) g fNeg m a)) =
        polyOfNat (fTail + base24 ^ d) * (q₁ + q₂)
      linear_combination hq₁ + hq₂⟩

/-! ### 2. Exact Bézout Identity Verification -/

/-- Soundness of checking `u * (fTail + base24 ^ d) + v * (xk - X) = 1` via `normTree`. -/
theorem checkBezoutExact_sound {depth d fTail u v xk : ℕ}
    (hk : depth ≤ 9) (hd : 2 ≤ d) (hd2 : 2 * d + 1 ≤ 2 ^ depth)
    (hb : d * 2 * 4 + d * 2 * 6 < base24)
    (hf : DigitsLe d 2 fTail) (hu : DigitsLe d 2 u) (hv : DigitsLe d 2 v) (hxk : DigitsLe d 2 xk)
    (heq : normTree depth (u * (fTail + base24 ^ d) + v * (xk + 2 * base24)) = 1) :
    polyOfNat u * polyOfNat (fTail + base24 ^ d) + polyOfNat v * (polyOfNat xk - X) = 1 := by
  have hb_uf : d * 2 * (2 + 2) < base24 := by
    have : d * 2 * (2 + 2) = d * 2 * 4 := by ring
    omega
  have hb_vx : d * 2 * (2 + 2 * 2) < base24 := by
    have : d * 2 * (2 + 2 * 2) = d * 2 * 6 := by ring
    omega
  have hb_sum : d * 2 * (2 + 2) + d * 2 * (2 + 2 * 2) < base24 := by
    have : d * 2 * (2 + 2) + d * 2 * (2 + 2 * 2) = d * 2 * 4 + d * 2 * 6 := by ring
    omega
  have hpow_d := polyOfNat_pow_base d
  have hpow_1 := polyOfNat_pow_base 1
  obtain ⟨hf_add_d, hf_add_p⟩ := digitsLe_add (by decide : 2 + 2 < base24)
    (digitsLe_succ_right hf) hpow_d.1
  obtain ⟨h2B_d, h2B_p⟩ := digitsLe_mul_const (by decide : 2 * 2 < base24) hpow_1.1
  have h2B_w : DigitsLe d (2 * 2) (2 * base24) := by
    simpa only [pow_one] using digitsLe_weaken (by omega) h2B_d
  obtain ⟨hx_add_d, hx_add_p⟩ := digitsLe_add (by decide : 2 + 2 * 2 < base24) hxk h2B_w
  obtain ⟨huf_d, huf_p⟩ := digitsLe_mul hb_uf hu hf_add_d
  obtain ⟨hvx_d, hvx_p⟩ := digitsLe_mul hb_vx hv hx_add_d
  obtain ⟨hsum_d, hsum_p⟩ := digitsLe_add hb_sum huf_d (digitsLe_weaken (by omega) hvx_d)
  have hsum_w : DigitsLe (2 ^ depth) (d * 2 * (2 + 2) + d * 2 * (2 + 2 * 2))
      (u * (fTail + base24 ^ d) + v * (xk + 2 * base24)) :=
    digitsLe_weaken (by omega : d + (d + 1) ≤ 2 ^ depth) hsum_d
  have hnorm := normTree_spec hk (by omega) hsum_w
  rw [heq, polyOfNat_one] at hnorm
  have h2X : polyOfNat (2 * base24) = -X := by
    have h2B_p' : polyOfNat (2 * base24) = C ((2 : ℕ) : ZMod 3) * X := by
      simpa only [pow_one] using h2B_p.trans (by rw [hpow_1.2, pow_one])
    rw [h2B_p', show (C ((2 : ℕ) : ZMod 3) : (ZMod 3)[X]) = -1 from by
      rw [← C_1, ← C_neg]; exact congrArg C (by decide)]
    ring
  calc polyOfNat u * polyOfNat (fTail + base24 ^ d) + polyOfNat v * (polyOfNat xk - X)
    _ = polyOfNat u * polyOfNat (fTail + base24 ^ d) +
          polyOfNat v * (polyOfNat xk + polyOfNat (2 * base24)) := by rw [h2X]; ring
    _ = polyOfNat (u * (fTail + base24 ^ d) + v * (xk + 2 * base24)) := by
        rw [hsum_p, huf_p, hvx_p, hx_add_p]
    _ = 1 := hnorm.2.symm

/-! ### 3. Compact Base-`4` Barrett Irreducibility Certificates -/

/-- Compact base-`4` Rabin irreducibility certificate for a monic polynomial of degree `d` over
`ZMod 3` whose degree has at most two distinct prime divisors (`d / ℓ ∈ {k1, k2}`). -/
structure BarrettCert where
  /-- Degree of the monic polynomial. -/
  d : ℕ
  /-- Tree depth `depth ≤ 9` with `d + 2 ≤ 2 ^ depth`. -/
  depth : ℕ
  /-- Tree depth `bezDepth ≤ 9` with `2 * d + 1 ≤ 2 ^ bezDepth` for Bézout checks. -/
  bezDepth : ℕ
  /-- Initial exponent `k0` such that `1 ≤ 3 ^ k0 < d`. -/
  k0 : ℕ
  /-- Base-`4` encoding of the tail `f - X ^ d`. -/
  fTail4 : ℕ
  /-- Base-`4` encoding of the Barrett reciprocal `g = X ^ (2 * d) / f` (degree `d`). -/
  g4 : ℕ
  /-- Base-`4` encoding of first Bézout multiplier `u1`. -/
  u1_4 : ℕ
  /-- Base-`4` encoding of first Bézout multiplier `v1`. -/
  v1_4 : ℕ
  /-- Base-`4` encoding of second Bézout multiplier `u2`. -/
  u2_4 : ℕ
  /-- Base-`4` encoding of second Bézout multiplier `v2`. -/
  v2_4 : ℕ
  /-- Base-`4` Frobenius chain checkpoints starting at `X ^ (3 ^ k0)` and ending at `X`. -/
  xs4 : List ℕ
  /-- Step counts between consecutive checkpoints in `xs4`. -/
  steps : List ℕ
  /-- Index in `xs4` corresponding to `X ^ (3 ^ k1) mod f`. -/
  k1Idx : ℕ
  /-- Index in `xs4` corresponding to `X ^ (3 ^ k2) mod f`. -/
  k2Idx : ℕ
  /-- First maximal proper divisor `k1 = d / ℓ₁`. -/
  k1 : ℕ
  /-- Second maximal proper divisor `k2 = d / ℓ₂`. -/
  k2 : ℕ

/-- Verify a chain of Frobenius transitions in base-`base24`. -/
@[expose] def checkSegB (depth shD g fNeg : ℕ) : List ℕ → List ℕ → Bool
  | _, [] => true
  | a :: b :: rest, d :: ds =>
    (frobNB depth shD g fNeg d a == b) && checkSegB depth shD g fNeg (b :: rest) ds
  | _, _ => false

/-- Verify slice `[lo, hi)` of a `BarrettCert`'s Frobenius chain after unpacking from base `4`. -/
@[expose] def checkSeg4 (c : BarrettCert) (lo hi : ℕ) : Bool :=
  let depth := c.depth
  let shD := base24 ^ c.d
  let fTail := unpack4ToB depth c.fTail4
  let g := unpack4ToB depth c.g4
  let fNeg := negTailTree depth fTail
  let xsSeg := ((c.xs4.drop lo).take (hi - lo + 1)).map (unpack4ToB depth)
  let stSeg := (c.steps.drop lo).take (hi - lo)
  checkSegB depth shD g fNeg xsSeg stSeg

/-- Verify all static side conditions, Barrett reciprocal, endpoints, prime-divisor coverage, and
Bézout identities of a `BarrettCert`. -/
@[expose] def checkBarrettHead (c : BarrettCert) : Bool :=
  let depth := c.depth
  let bezDepth := c.bezDepth
  let d := c.d
  let shD := base24 ^ d
  let fTail := unpack4ToB depth c.fTail4
  let g := unpack4ToB depth c.g4
  let u1 := unpack4ToB depth c.u1_4
  let v1 := unpack4ToB depth c.v1_4
  let u2 := unpack4ToB depth c.u2_4
  let v2 := unpack4ToB depth c.v2_4
  let xk1 := unpack4ToB depth (c.xs4.getD c.k1Idx 0)
  let xk2 := unpack4ToB depth (c.xs4.getD c.k2Idx 0)
  decide (depth ≤ 9) && decide (bezDepth ≤ 9) && decide (2 ≤ d) &&
  decide (d + 2 ≤ 2 ^ depth) && decide (2 * d + 1 ≤ 2 ^ bezDepth) &&
  decide (d * 4 + (d + 1) * (d * (d * 4) * 2) * 2 < base24) &&
  decide (1 ≤ 3 ^ c.k0) && decide (3 ^ c.k0 < d) &&
  digitsLeBool d 2 fTail && digitsLeBool (d + 1) 2 g &&
  digitsLeBool d 2 u1 && digitsLeBool d 2 v1 &&
  digitsLeBool d 2 u2 && digitsLeBool d 2 v2 &&
  (normTree depth (((fTail + shD) * g) / shD) == shD) &&
  (c.xs4.head?.map (unpack4ToB depth) == some (base24 ^ (3 ^ c.k0))) &&
  (c.xs4.getLast?.map (unpack4ToB depth) == some base24) &&
  decide (c.xs4.length = c.steps.length + 1) &&
  decide (c.k1Idx < c.xs4.length) && decide (c.k2Idx < c.xs4.length) &&
  decide ((c.k0 + (c.steps.take c.k1Idx).sum) = c.k1) &&
  decide ((c.k0 + (c.steps.take c.k2Idx).sum) = c.k2) &&
  decide ((c.k0 + c.steps.sum) = d) &&
  ((List.range (d + 1)).filter (fun ℓ ↦ ℓ.Prime && decide (d % ℓ = 0))).all
    (fun ℓ ↦ (d / ℓ == c.k1) || (d / ℓ == c.k2)) &&
  (normTree bezDepth (u1 * (fTail + shD) + v1 * (xk1 + 2 * base24)) == 1) &&
  (normTree bezDepth (u2 * (fTail + shD) + v2 * (xk2 + 2 * base24)) == 1)

private lemma checkSegB_split {depth shD g fNeg : ℕ}
    (xs : List ℕ) (steps : List ℕ) (hlen : xs.length = steps.length + 1)
    (k : ℕ) (hk : k ≤ steps.length)
    (h1 : checkSegB depth shD g fNeg (xs.take (k + 1)) (steps.take k) = true)
    (h2 : checkSegB depth shD g fNeg (xs.drop k) (steps.drop k) = true) :
    checkSegB depth shD g fNeg xs steps = true := by
  induction k generalizing xs steps with
  | zero => simpa using h2
  | succ m ih =>
    rcases steps with _ | ⟨s, ss⟩
    · simp at hk
    · rcases xs with _ | ⟨a, _ | ⟨b, rs⟩⟩
      · simp at hlen
      · simp at hlen
      · simp only [List.take_succ_cons, List.drop_succ_cons] at h1 h2
        simp only [checkSegB, Bool.and_eq_true] at h1 ⊢
        exact ⟨h1.1, ih (b :: rs) ss (by simpa using hlen) (by simpa using hk) h1.2 h2⟩

private lemma checkSegB_take_take {depth shD g fNeg : ℕ}
    (xs steps : List ℕ) (lo m n : ℕ) (hm : m ≤ n)
    (h1 : checkSegB depth shD g fNeg
      ((xs.drop lo).take (m + 1)) ((steps.drop lo).take m) = true)
    (h2 : checkSegB depth shD g fNeg
      ((xs.drop (lo + m)).take (n - m + 1)) ((steps.drop (lo + m)).take (n - m)) = true)
    (hlen : (xs.drop lo).length ≥ n + 1) (hslen : (steps.drop lo).length ≥ n) :
    checkSegB depth shD g fNeg
      ((xs.drop lo).take (n + 1)) ((steps.drop lo).take n) = true := by
  refine checkSegB_split ((xs.drop lo).take (n + 1)) ((steps.drop lo).take n) ?_ m ?_ ?_ ?_
  · rw [List.length_take_of_le (by omega), List.length_take_of_le (by omega)]
  · rw [List.length_take_of_le (by omega)]; exact hm
  · rw [List.take_take, List.take_take, Nat.min_eq_left (by omega), Nat.min_eq_left hm]
    exact h1
  · rw [List.drop_take, List.drop_take, List.drop_drop, List.drop_drop]
    have hr : n + 1 - m = n - m + 1 := by omega
    rw [hr]
    exact h2

/-- Assemble a single-segment `checkSeg4 c 0 c.steps.length = true` check into `checkSegB`. -/
theorem checkSeg4_single {c : BarrettCert}
    (hlen : c.xs4.length = c.steps.length + 1)
    (h : checkSeg4 c 0 c.steps.length = true) :
    checkSegB c.depth (base24 ^ c.d)
      (unpack4ToB c.depth c.g4) (negTailTree c.depth (unpack4ToB c.depth c.fTail4))
      (c.xs4.map (unpack4ToB c.depth)) c.steps = true := by
  have htake1 : (c.xs4.map (unpack4ToB c.depth)).take (c.steps.length + 1) =
      c.xs4.map (unpack4ToB c.depth) := List.take_of_length_le (by simp [hlen])
  have htake2 : c.steps.take c.steps.length = c.steps := List.take_of_length_le le_rfl
  simpa only [checkSeg4, List.drop_zero, Nat.sub_zero, List.map_take, htake1, htake2] using h

/-- Assemble four consecutive `checkSeg4` chunks `[0,8)`, `[8,16)`, `[16,24)`, `[24,len)` into a
full `checkSegB` verification. -/
theorem checkSeg4_full {c : BarrettCert}
    (hlen : c.xs4.length = c.steps.length + 1)
    (h1 : checkSeg4 c 0 8 = true) (h2 : checkSeg4 c 8 16 = true)
    (h3 : checkSeg4 c 16 24 = true) (h4 : checkSeg4 c 24 c.steps.length = true)
    (hs3 : 24 ≤ c.steps.length) :
    checkSegB c.depth (base24 ^ c.d)
      (unpack4ToB c.depth c.g4) (negTailTree c.depth (unpack4ToB c.depth c.fTail4))
      (c.xs4.map (unpack4ToB c.depth)) c.steps = true := by
  set u := unpack4ToB c.depth
  set xs := c.xs4.map u
  have hlen' : xs.length = c.steps.length + 1 := by simpa [xs] using hlen
  have hseg : ∀ lo hi, checkSeg4 c lo hi = true →
      checkSegB c.depth (base24 ^ c.d) (u c.g4) (negTailTree c.depth (u c.fTail4))
        ((xs.drop lo).take (hi - lo + 1)) ((c.steps.drop lo).take (hi - lo)) = true := by
    intro lo hi h
    simpa [checkSeg4, xs, List.map_drop, List.map_take] using h
  have h016 : checkSegB c.depth (base24 ^ c.d) (u c.g4) (negTailTree c.depth (u c.fTail4))
      ((xs.drop 0).take (16 + 1)) ((c.steps.drop 0).take 16) = true := by
    refine checkSegB_take_take xs c.steps 0 8 16 (by decide) (hseg 0 8 h1) ?_
      (by simp [hlen']; omega) (by simp; omega)
    simpa using hseg 8 16 h2
  have h024 : checkSegB c.depth (base24 ^ c.d) (u c.g4) (negTailTree c.depth (u c.fTail4))
      ((xs.drop 0).take (24 + 1)) ((c.steps.drop 0).take 24) = true := by
    refine checkSegB_take_take xs c.steps 0 16 24 (by decide) h016 ?_
      (by simp [hlen']; omega) (by simp; omega)
    simpa using hseg 16 24 h3
  have h0n : checkSegB c.depth (base24 ^ c.d) (u c.g4) (negTailTree c.depth (u c.fTail4))
      ((xs.drop 0).take (c.steps.length + 1)) ((c.steps.drop 0).take c.steps.length) = true := by
    refine checkSegB_take_take xs c.steps 0 24 c.steps.length hs3 h024 ?_
      (by simp [hlen']) (by simp)
    simpa using hseg 24 c.steps.length h4
  have htake1 : xs.take (c.steps.length + 1) = xs := List.take_of_length_le (by omega)
  have htake2 : c.steps.take c.steps.length = c.steps := List.take_of_length_le le_rfl
  rw [List.drop_zero, List.drop_zero, htake1, htake2] at h0n
  exact h0n

/-! ### 4. Soundness of `BarrettCert` Irreducibility Verification -/

private lemma checkSegB_spec {depth d fTail g fNeg : ℕ}
    (hk : depth ≤ 9) (hd : 2 ≤ d) (hd2 : d + 2 ≤ 2 ^ depth)
    (hf : DigitsLe d 2 fTail) (hg : DigitsLe (d + 1) 2 g) (hneg : fNeg = negTailTree depth fTail)
    (hinv : normTree depth (((fTail + base24 ^ d) * g) / base24 ^ d) = base24 ^ d)
    (hb : d * 4 + (d + 1) * (d * (d * 4) * 2) * 2 < base24) :
    ∀ (steps xs : List ℕ) (k0 : ℕ),
      xs.length = steps.length + 1 →
      DigitsLe d 2 (xs.getD 0 0) →
      polyOfNat (fTail + base24 ^ d) ∣ polyOfNat (xs.getD 0 0) - X ^ (3 ^ k0) →
      checkSegB depth (base24 ^ d) g fNeg xs steps = true →
      ∀ i < xs.length, DigitsLe d 2 (xs.getD i 0) ∧
        polyOfNat (fTail + base24 ^ d) ∣
          polyOfNat (xs.getD i 0) - X ^ (3 ^ (k0 + (steps.take i).sum))
  | [], xs, k0, hlen, hx_d, hx_dvd, _, i, hi => by
    have hi0 : i = 0 := by simp at hlen; omega
    subst hi0
    simpa using ⟨hx_d, hx_dvd⟩
  | s :: ss, [], _, hlen, _, _, _, _, _ => by simp at hlen
  | s :: ss, [x], _, hlen, _, _, _, _, _ => by simp at hlen
  | s :: ss, a :: b :: rs, k0, hlen, ha_d, ha_dvd, hchk, i, hi => by
    simp only [checkSegB, Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨hfrob_eq, hrest⟩ := hchk
    obtain ⟨hb_d, hb_dvd⟩ := frobNB_spec hk hd hd2 hf hg hneg hinv hb s a ha_d
    rw [hfrob_eq] at hb_d hb_dvd
    have hb_pow : polyOfNat (fTail + base24 ^ d) ∣ polyOfNat b - X ^ (3 ^ (k0 + s)) := by
      have ha_pow : polyOfNat (fTail + base24 ^ d) ∣
          (polyOfNat a) ^ (3 ^ s) - (X ^ (3 ^ k0)) ^ (3 ^ s) :=
        ha_dvd.trans (sub_dvd_pow_sub_pow _ _ (3 ^ s))
      rw [← pow_mul, ← pow_add] at ha_pow
      obtain ⟨q₁, hq₁⟩ := ha_pow
      obtain ⟨q₂, hq₂⟩ := hb_dvd
      exact ⟨q₁ - q₂, by linear_combination hq₁ - hq₂⟩
    cases i with
    | zero => simpa using ⟨ha_d, ha_dvd⟩
    | succ j =>
      have ih := checkSegB_spec hk hd hd2 hf hg hneg hinv hb ss (b :: rs) (k0 + s)
        (by simpa using hlen) hb_d hb_pow hrest j (by simpa using hi)
      simpa [List.take_succ_cons, List.sum_cons, add_assoc] using ih

private lemma exists_irreducible_dvd_of_pos_deg {a : (ZMod 3)[X]} (ha : 0 < a.natDegree) :
    ∃ p : (ZMod 3)[X], Irreducible p ∧ p ∣ a := by
  have ha_nu : ¬ IsUnit a := fun hu ↦ by have h0 := natDegree_eq_zero_of_isUnit hu; omega
  have ha0 : a ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at ha; omega
  exact WfDvdMonoid.exists_irreducible_factor ha_nu ha0

private lemma checkBarrettCore_sound
    {d depth bezDepth k0 fTail g u1 v1 u2 v2 k1Idx k2Idx k1 k2 : ℕ}
    {xs steps : List ℕ}
    (hdepth : depth ≤ 9) (hbezDepth : bezDepth ≤ 9) (hd : 2 ≤ d)
    (hd2 : d + 2 ≤ 2 ^ depth) (hbez2 : 2 * d + 1 ≤ 2 ^ bezDepth)
    (hprod : d * 4 + (d + 1) * (d * (d * 4) * 2) * 2 < base24)
    (hk0_d : 3 ^ k0 < d)
    (hf_d : DigitsLe d 2 fTail) (hg_d : DigitsLe (d + 1) 2 g)
    (hu1_d : DigitsLe d 2 u1) (hv1_d : DigitsLe d 2 v1)
    (hu2_d : DigitsLe d 2 u2) (hv2_d : DigitsLe d 2 v2)
    (hinv : normTree depth (((fTail + base24 ^ d) * g) / base24 ^ d) = base24 ^ d)
    (hhd : xs.head? = some (base24 ^ (3 ^ k0)))
    (hlast : xs.getLast? = some base24)
    (hlen : xs.length = steps.length + 1)
    (hk1_idx : k1Idx < xs.length) (hk2_idx : k2Idx < xs.length)
    (hk1_sum : k0 + (steps.take k1Idx).sum = k1)
    (hk2_sum : k0 + (steps.take k2Idx).sum = k2)
    (htot_sum : k0 + steps.sum = d)
    (hprime : ∀ ℓ ∈ (List.range (d + 1)).filter (fun ℓ ↦ ℓ.Prime && decide (d % ℓ = 0)),
      d / ℓ = k1 ∨ d / ℓ = k2)
    (hbez1 : normTree bezDepth (u1 * (fTail + base24 ^ d) + v1 * (xs.getD k1Idx 0 + 2 * base24)) =
      1)
    (hbez2' : normTree bezDepth (u2 * (fTail + base24 ^ d) + v2 * (xs.getD k2Idx 0 + 2 * base24)) =
      1)
    (hseg : checkSegB depth (base24 ^ d) g (negTailTree depth fTail) xs steps = true) :
    let F := polyOfNat (fTail + base24 ^ d)
    F.Monic ∧ F.natDegree = d ∧ Irreducible F := by
  intro F
  have hxs_ne : xs ≠ [] := by intro h; simp [h] at hlen
  have hx0_eq : xs.getD 0 0 = base24 ^ (3 ^ k0) := by
    cases hxs : xs with
    | nil => exact absurd hxs hxs_ne
    | cons a l => rw [hxs, List.head?_cons, Option.some.injEq] at hhd; simpa using hhd
  have hx0_d : DigitsLe d 2 (xs.getD 0 0) := by
    rw [hx0_eq]
    exact digitsLe_weaken (by omega) (polyOfNat_pow_base (3 ^ k0)).1
  have hx0_dvd : F ∣ polyOfNat (xs.getD 0 0) - X ^ (3 ^ k0) := by
    rw [hx0_eq, (polyOfNat_pow_base (3 ^ k0)).2, sub_self]; exact dvd_zero F
  have hseg_all := checkSegB_spec hdepth hd hd2 hf_d hg_d rfl hinv hprod steps xs k0
    hlen hx0_d hx0_dvd hseg
  have hF_split : F = X ^ d + polyOfNat fTail := by
    have hadd := polyOfNat_add_mul_pow (a := fTail) (b := 1) (m := d) (M := 2) hf_d (by decide)
    rw [one_mul, polyOfNat_one, mul_one, add_comm (polyOfNat fTail)] at hadd
    exact hadd
  have hf_lt : (polyOfNat fTail).natDegree < d := polyOfNat_natDegree_lt (by omega) hf_d
  have hdeg_lt : (polyOfNat fTail).degree < (d : WithBot ℕ) :=
    lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hf_lt)
  have hF_mon : F.Monic := by rw [hF_split]; exact monic_X_pow_add hdeg_lt
  have hF_deg : F.natDegree = d := by
    rw [hF_split, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; exact hf_lt),
      natDegree_X_pow]
  have hlast_idx : xs.length - 1 < xs.length := by omega
  have hlast_eq : xs.getD (xs.length - 1) 0 = base24 := by
    rw [List.getD_eq_getElem?_getD, ← List.getLast?_eq_getElem?, hlast]; rfl
  obtain ⟨_, hd_dvd⟩ := hseg_all (xs.length - 1) hlast_idx
  rw [hlast_eq, show base24 = base24 ^ 1 from by ring, (polyOfNat_pow_base 1).2, pow_one,
    List.take_of_length_le (by omega), htot_sum] at hd_dvd
  have hdvd_d : F ∣ bracketPoly (ZMod 3) d := by
    obtain ⟨q, hq⟩ := hd_dvd
    exact ⟨-q, by rw [bracketPoly_def, Nat.card_zmod]; linear_combination -hq⟩
  have hxk1 := hseg_all k1Idx hk1_idx; rw [hk1_sum] at hxk1
  have hxk2 := hseg_all k2Idx hk2_idx; rw [hk2_sum] at hxk2
  have hhb_bez : d * 2 * 4 + d * 2 * 6 < base24 := by
    have h1 : d * 2 * 4 + d * 2 * 6 = 0 + d * 20 := by ring
    have h2 : d * 20 ≤ d * 4 + (d + 1) * (d * (d * 4) * 2) * 2 := by
      have : 4 ≤ d * d := by nlinarith
      nlinarith
    omega
  have hcop1_eq := checkBezoutExact_sound hbezDepth hd hbez2 hhb_bez hf_d hu1_d hv1_d hxk1.1 hbez1
  have hcop2_eq := checkBezoutExact_sound hbezDepth hd hbez2 hhb_bez hf_d hu2_d hv2_d hxk2.1 hbez2'
  refine ⟨hF_mon, hF_deg, ⟨fun hu ↦ by have h0 := natDegree_eq_zero_of_isUnit hu; omega,
    fun a b hab ↦ ?_⟩⟩
  by_contra hnot; rw [not_or] at hnot; obtain ⟨ha_nu, hb_nu⟩ := hnot
  have ha0 : a ≠ 0 := fun h0 ↦ hF_mon.ne_zero (by rw [hab, h0, zero_mul])
  have ha_pos : 0 < a.natDegree := Nat.pos_of_ne_zero fun h0 ↦
    ha_nu (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree ha0, h0]; rfl))
  have hb0 : b ≠ 0 := fun h0 ↦ hF_mon.ne_zero (by rw [hab, h0, mul_zero])
  have hb_pos : 0 < b.natDegree := Nat.pos_of_ne_zero fun h0 ↦
    hb_nu (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hb0, h0]; rfl))
  have hdeg_sum : a.natDegree + b.natDegree = d := by
    rw [← natDegree_mul ha0 hb0, ← hab, hF_deg]
  obtain ⟨p, hp_irr, hp_a⟩ := exists_irreducible_dvd_of_pos_deg ha_pos
  have hp_F : p ∣ F := hab ▸ dvd_mul_of_dvd_left hp_a b
  have hp_dvd_d : p.natDegree ∣ d :=
    (dvd_bracketPoly_iff_natDegree_dvd hp_irr d).mp (hp_F.trans hdvd_d)
  have hp_lt : p.natDegree < d := lt_of_le_of_lt (natDegree_le_of_dvd hp_a ha0) (by omega)
  set q := d / p.natDegree
  have hq_mul : p.natDegree * q = d := Nat.mul_div_cancel' hp_dvd_d
  have hq_ne1 : q ≠ 1 := fun h1 ↦ by rw [h1, mul_one] at hq_mul; omega
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd_d) hp_irr.natDegree_pos
  set ℓ := q.minFac
  have hℓ_prime : ℓ.Prime := Nat.minFac_prime (by omega)
  have hℓ_dvd_q : ℓ ∣ q := Nat.minFac_dvd q
  have hℓ_dvd_d : ℓ ∣ d := hℓ_dvd_q.trans (Nat.div_dvd_of_dvd hp_dvd_d)
  have hp_dvd_div : p.natDegree ∣ d / ℓ := by
    obtain ⟨m, hm⟩ := hℓ_dvd_q
    have hd_eq : ℓ * (p.natDegree * m) = d := by rw [← hq_mul, hm]; ring
    rw [← hd_eq, Nat.mul_div_cancel_left _ hℓ_prime.pos]; exact dvd_mul_right p.natDegree m
  have hp_brk : ∀ k, d / ℓ = k → p ∣ bracketPoly (ZMod 3) k := fun k hk ↦
    (dvd_bracketPoly_iff_natDegree_dvd hp_irr k).mpr (hk ▸ hp_dvd_div)
  have hcop_from : ∀ k xk u v, (F ∣ polyOfNat xk - X ^ (3 ^ k)) →
      polyOfNat u * F + polyOfNat v * (polyOfNat xk - X) = 1 →
      IsCoprime F (bracketPoly (ZMod 3) k) := by
    intro k xk u v hdx hbz
    obtain ⟨q₀, hq₀⟩ := hdx
    exact ⟨polyOfNat u + polyOfNat v * q₀, polyOfNat v, by
      rw [bracketPoly_def, Nat.card_zmod]; linear_combination hbz - polyOfNat v * hq₀⟩
  have hℓ_mem : ℓ ∈ (List.range (d + 1)).filter (fun ℓ ↦ ℓ.Prime && decide (d % ℓ = 0)) := by
    simp [List.mem_filter, List.mem_range, Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hℓ_dvd_d),
      hℓ_prime, Nat.dvd_iff_mod_eq_zero.mp hℓ_dvd_d]
  rcases hprime ℓ hℓ_mem with hk1_eq | hk2_eq
  · exact hp_irr.not_isUnit
      ((hcop_from k1 (xs.getD k1Idx 0) u1 v1 hxk1.2 hcop1_eq).isUnit_of_dvd' hp_F
        (hp_brk k1 hk1_eq))
  · exact hp_irr.not_isUnit
      ((hcop_from k2 (xs.getD k2Idx 0) u2 v2 hxk2.2 hcop2_eq).isUnit_of_dvd' hp_F
        (hp_brk k2 hk2_eq))

/-- Main soundness theorem for `BarrettCert`: if `checkBarrettHead c = true` and the unpacked
Frobenius chain passes `checkSegB`, then `polyOfNat (unpack4ToB c.depth c.fTail4 + base24 ^ c.d)`
is monic of degree `c.d` and irreducible in `(ZMod 3)[X]`. -/
theorem checkBarrett_sound {c : BarrettCert}
    (hhead : checkBarrettHead c = true)
    (hseg : checkSegB c.depth (base24 ^ c.d)
      (unpack4ToB c.depth c.g4) (negTailTree c.depth (unpack4ToB c.depth c.fTail4))
      (c.xs4.map (unpack4ToB c.depth)) c.steps = true) :
    let F := polyOfNat (unpack4ToB c.depth c.fTail4 + base24 ^ c.d)
    F.Monic ∧ F.natDegree = c.d ∧ Irreducible F := by
  simp only [checkBarrettHead, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    digitsLeBool_eq_true] at hhead
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdepth, hbezDepth⟩, hd⟩, hd2⟩, hbez2⟩, hprod⟩, _⟩,
    hk0_d⟩, hf_d⟩, hg_d⟩, hu1_d⟩, hv1_d⟩, hu2_d⟩, hv2_d⟩, hinv⟩, hhd⟩, hlast⟩, hlen⟩, hk1_idx⟩,
    hk2_idx⟩, hk1_sum⟩, hk2_sum⟩, htot_sum⟩, hprime⟩, hbez1⟩, hbez2'⟩ := hhead
  have hhd' : (c.xs4.map (unpack4ToB c.depth)).head? = some (base24 ^ (3 ^ c.k0)) := by
    simpa [List.head?_map] using hhd
  have hlast' : (c.xs4.map (unpack4ToB c.depth)).getLast? = some base24 := by
    simpa [List.getLast?_map] using hlast
  have hxk1_eq : unpack4ToB c.depth (c.xs4.getD c.k1Idx 0) =
      (c.xs4.map (unpack4ToB c.depth)).getD c.k1Idx 0 := by
    simp [List.getD_eq_getElem?_getD, hk1_idx]
  have hxk2_eq : unpack4ToB c.depth (c.xs4.getD c.k2Idx 0) =
      (c.xs4.map (unpack4ToB c.depth)).getD c.k2Idx 0 := by
    simp [List.getD_eq_getElem?_getD, hk2_idx]
  rw [hxk1_eq] at hbez1
  rw [hxk2_eq] at hbez2'
  exact checkBarrettCore_sound hdepth hbezDepth hd hd2 hbez2 hprod hk0_d hf_d hg_d
    hu1_d hv1_d hu2_d hv2_d hinv hhd' hlast' (by simpa using hlen) (by simpa using hk1_idx)
    (by simpa using hk2_idx) hk1_sum hk2_sum htot_sum
    (fun ℓ hℓ ↦ by simpa [Bool.or_eq_true, beq_iff_eq] using List.all_eq_true.mp hprime ℓ hℓ)
    hbez1 hbez2' hseg

/-- Extract the tail digit bound `DigitsLe c.d 2 (unpack4ToB c.depth c.fTail4)` from
`checkBarrettHead c = true`. -/
theorem digitsLe_fTail_of_checkBarrettHead {c : BarrettCert}
    (hhead : checkBarrettHead c = true) :
    DigitsLe c.d 2 (unpack4ToB c.depth c.fTail4) := by
  simp only [checkBarrettHead, Bool.and_eq_true, digitsLeBool_eq_true] at hhead
  exact hhead.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

end Papers.arxiv_2211_01076

end
