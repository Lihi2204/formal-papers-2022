module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyin Chen and Marjan Sheibani,
   "Pseudo core invertibility in Banach *-algebras and its applications", arXiv:2209.10124,
   https://arxiv.org/abs/2209.10124. Original paper copyright (c) 2022 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensors is implied.
   See README.md. -/

public import Mathlib.RingTheory.Nilpotent.Basic
public import Papers.arxiv_2209_10124.Basic
public import Papers.arxiv_2209_10124.CornerCalculus
public import Papers.arxiv_2209_10124.PeirceUpperTriangular

import Mathlib.Tactic.NoncommRing
import Papers.arxiv_2209_10124.KeyLemmas

/-!
# Commuting Unit, Complementary-Identity Corner, and Nilpotent Additive Invariance

Lean 4 formalization under standard Lean axioms of commuting-unit invariance, complementary-identity
star-projection corner invariance, and nilpotent additive perturbation of pseudo-core invertibility
for Section 3 of Huanyin Chen and Marjan Sheibani, *Pseudo core invertibility in Banach \*-algebras
and its applications* (`arXiv:2209.10124v1`, `main.tex`), proved
across arbitrary unital `StarRing`s.

## Main declarations

- `Papers.arxiv_2209_10124.isPseudoCoreInvertible_mul_iff_of_commute`: multiplying on the right
  by a commuting unit preserves and reflects `IsPseudoCoreInvertible`, alongside
  `posDrazinIndex_mul_unit`, `drazinInverse_mul_unit`, and `drazinSpectralIdempotent_mul_unit`.
- `Papers.arxiv_2209_10124.isPseudoCoreInvertible_corner_add_one_sub_iff`,
  `Papers.arxiv_2209_10124.isDrazinInvertible_corner_add_one_sub_iff`,
  `Papers.arxiv_2209_10124.posDrazinIndex_corner_add_one_sub`,
  `Papers.arxiv_2209_10124.drazinInverse_corner_add_one_sub`: transfer between `w : A` and
  `compress hp w` when `Commute w p` and `(1 - p) * w * (1 - p) = 1 - p`.
- `Papers.arxiv_2209_10124.isPseudoCoreInvertible_add_of_isNilpotent`: in any unital `StarRing`,
  if `c` is nilpotent, `d` is pseudo-core invertible, `c * d = d * c`, and
  `star c * d = d * star c`, then `c + d` is pseudo-core invertible.

## Source correspondence

- `main.tex`:
  - Section 3, Theorem 3.1 Steps 1–3 (lines 223–394): commuting-unit reduction, corner-plus-`1 - p`
    decomposition, and nilpotent-plus-pseudo-core perturbation
    (`isPseudoCoreInvertible_mul_iff_of_commute`,
    `isPseudoCoreInvertible_corner_add_one_sub_iff`,
    `isPseudoCoreInvertible_add_of_isNilpotent`).

## Formalization Notes

- Minor proof-text typos inside Step 3 of Theorem 3.1 (`arXiv:2209.10124v1`, lines 354–394, e.g.
  writing `p` for `q` and `b₄` for `d₄`) are avoided by proving
  `isPseudoCoreInvertible_add_of_isNilpotent` directly via Peirce upper-triangular compression on
  `q = d * pseudoCoreInverse d`.
-/

public section

namespace Papers.arxiv_2209_10124

open StarRing StarProjectionCorner

section UnitAndCornerInvariance

section MonoidUnit

variable {A : Type*} [Ring A]

private lemma isDrazinInverseOf_mul_unit {a x : A} {k : ℕ} (u : Aˣ) (hau : Commute a (u : A))
    (hx : IsDrazinInverseOf a x k) : IsDrazinInverseOf (a * u) (x * ↑u⁻¹) k := by
  have hxu : Commute x (u : A) := hx.commute_of_commute hau
  have haiu : Commute a (↑u⁻¹ : A) := Commute.units_inv_right hau
  have ha_comm_pow : Commute a ((u : A) ^ k) := hau.pow_right k
  have hx_comm_pow : Commute x ((u : A) ^ k) := hxu.pow_right k
  refine ⟨?_, ?_, ?_⟩
  · change (a * (u : A)) * (x * ↑u⁻¹) = (x * ↑u⁻¹) * (a * (u : A))
    calc a * (u : A) * (x * ↑u⁻¹) = a * ((u : A) * x) * ↑u⁻¹ := by noncomm_ring
      _ = a * (x * (u : A)) * ↑u⁻¹ := by rw [hxu.symm.eq]
      _ = (a * x) * ((u : A) * ↑u⁻¹) := by noncomm_ring
      _ = x * a := by rw [Units.mul_inv, mul_one, hx.1.eq]
      _ = x * (↑u⁻¹ * (u : A)) * a := by rw [Units.inv_mul, mul_one]
      _ = (x * ↑u⁻¹) * (a * (u : A)) := by rw [hau.eq]; noncomm_ring
  · calc (x * ↑u⁻¹) * (a * (u : A)) * (x * ↑u⁻¹)
        = x * (↑u⁻¹ * a) * (u : A) * (x * ↑u⁻¹) := by noncomm_ring
      _ = x * (a * ↑u⁻¹) * (u : A) * (x * ↑u⁻¹) := by rw [haiu.symm.eq]
      _ = x * a * (↑u⁻¹ * (u : A)) * (x * ↑u⁻¹) := by noncomm_ring
      _ = x * a * (x * ↑u⁻¹) := by rw [Units.inv_mul, mul_one]
      _ = (x * a * x) * ↑u⁻¹ := (mul_assoc _ _ _).symm
      _ = x * ↑u⁻¹ := by rw [hx.2.1]
  · calc (a * (u : A)) ^ k * (x * ↑u⁻¹) * (a * (u : A))
        = (a ^ k * (u : A) ^ k) * (x * ↑u⁻¹) * ((u : A) * a) := by
          rw [hau.mul_pow k, hau.eq]
      _ = a ^ k * ((u : A) ^ k * x) * (↑u⁻¹ * (u : A)) * a := by noncomm_ring
      _ = a ^ k * (x * (u : A) ^ k) * a := by rw [Units.inv_mul, mul_one, hx_comm_pow.symm.eq]
      _ = (a ^ k * x) * ((u : A) ^ k * a) := by noncomm_ring
      _ = (a ^ k * x) * (a * (u : A) ^ k) := by rw [ha_comm_pow.symm.eq]
      _ = (a ^ k * x * a) * (u : A) ^ k := by noncomm_ring
      _ = (a * (u : A)) ^ k := by rw [hx.2.2, hau.mul_pow k]

private lemma isDrazinInverseOf_mul_unit_iff {a x : A} {k : ℕ} (u : Aˣ)
    (hau : Commute a (u : A)) :
    IsDrazinInverseOf (a * u) (x * ↑u⁻¹) k ↔ IsDrazinInverseOf a x k := by
  refine ⟨fun h ↦ ?_, fun h ↦ isDrazinInverseOf_mul_unit u hau h⟩
  have hu_iu : Commute (u : A) (↑u⁻¹ : A) := Commute.units_inv_right (Commute.refl (u : A))
  have hau' : Commute (a * (u : A)) (↑u⁻¹ : A) := (Commute.units_inv_right hau).mul_left hu_iu
  have h1 := isDrazinInverseOf_mul_unit u⁻¹ hau' h
  simpa only [mul_assoc, Units.mul_inv, mul_one, inv_inv, Units.inv_mul] using h1

private lemma isDrazinInvertible_mul_unit_iff {a : A} (u : Aˣ) (hau : Commute a (u : A)) :
    IsDrazinInvertible (a * u) ↔ IsDrazinInvertible a := by
  refine ⟨fun ⟨y, k, hy⟩ ↦ ⟨y * (u : A), k, ?_⟩,
    fun ⟨x, k, hx⟩ ↦ ⟨x * ↑u⁻¹, k, isDrazinInverseOf_mul_unit u hau hx⟩⟩
  have h0 : y = (y * (u : A)) * ↑u⁻¹ := by simp only [mul_assoc, Units.mul_inv, mul_one]
  exact (isDrazinInverseOf_mul_unit_iff u hau).mp (h0 ▸ hy)

/-- Multiplying on the right by a commuting unit preserves `posDrazinIndex`. -/
theorem posDrazinIndex_mul_unit {a : A} (u : Aˣ) (hau : Commute a (u : A)) :
    posDrazinIndex (a * u) = posDrazinIndex a := by
  by_cases ha : IsDrazinInvertible a
  · have hau_inv : IsDrazinInvertible (a * u) := (isDrazinInvertible_mul_unit_iff u hau).mpr ha
    obtain ⟨hm, x, hx⟩ := ha.one_le_and_exists_posDrazinIndex
    obtain ⟨hm', y, hy⟩ := hau_inv.one_le_and_exists_posDrazinIndex
    have h1 := (isDrazinInverseOf_mul_unit u hau hx).posDrazinIndex_le hm
    have hy' : IsDrazinInverseOf a (y * (u : A)) (posDrazinIndex (a * u)) := by
      have h0 : y = (y * (u : A)) * ↑u⁻¹ := by simp only [mul_assoc, Units.mul_inv, mul_one]
      exact (isDrazinInverseOf_mul_unit_iff u hau).mp (h0 ▸ hy)
    exact le_antisymm h1 (hy'.posDrazinIndex_le hm')
  · have hau_inv : ¬ IsDrazinInvertible (a * u) :=
      mt (isDrazinInvertible_mul_unit_iff u hau).mp ha
    have hnex1 : ¬ ∃ k : ℕ, 1 ≤ k ∧ ∃ x : A, IsDrazinInverseOf (a * u) x k :=
      fun ⟨k, _, x, hx⟩ ↦ hau_inv ⟨x, k, hx⟩
    have hnex2 : ¬ ∃ k : ℕ, 1 ≤ k ∧ ∃ x : A, IsDrazinInverseOf a x k :=
      fun ⟨k, _, x, hx⟩ ↦ ha ⟨x, k, hx⟩
    simp only [posDrazinIndex_def, hnex1, hnex2, ↓reduceDIte]

/-- Drazin inverse formula `drazinInverse (a * u) = drazinInverse a * u⁻¹` for a commuting unit
`u : Aˣ`. -/
theorem drazinInverse_mul_unit {a : A} (u : Aˣ) (hau : Commute a (u : A)) :
    drazinInverse (a * u) = drazinInverse a * ↑u⁻¹ := by
  by_cases ha : IsDrazinInvertible a
  · exact (isDrazinInverseOf_mul_unit u hau
      ha.isDrazinInverseOf_drazinInverse).eq_drazinInverse.symm
  · have hau_inv : ¬ IsDrazinInvertible (a * u) :=
      mt (isDrazinInvertible_mul_unit_iff u hau).mp ha
    rw [drazinInverse_eq_zero_of_not_isDrazinInvertible hau_inv,
      drazinInverse_eq_zero_of_not_isDrazinInvertible ha, zero_mul]

/-- Multiplying on the right by a commuting unit preserves `drazinSpectralIdempotent`. -/
theorem drazinSpectralIdempotent_mul_unit {a : A} (u : Aˣ) (hau : Commute a (u : A)) :
    drazinSpectralIdempotent (a * u) = drazinSpectralIdempotent a := by
  by_cases ha : IsDrazinInvertible a
  · have hd := ha.isDrazinInverseOf_drazinInverse
    have hdu := isDrazinInverseOf_mul_unit u hau hd
    rw [hdu.drazinSpectralIdempotent_eq, hd.drazinSpectralIdempotent_eq]
    have hdu_comm : Commute (drazinInverse a) (u : A) := hd.commute_of_commute hau
    calc 1 - (a * (u : A)) * (drazinInverse a * ↑u⁻¹)
        = 1 - a * ((u : A) * drazinInverse a) * ↑u⁻¹ := by noncomm_ring
      _ = 1 - a * (drazinInverse a * (u : A)) * ↑u⁻¹ := by rw [hdu_comm.symm.eq]
      _ = 1 - a * drazinInverse a := by
          rw [mul_assoc a (drazinInverse a * (u : A)) ↑u⁻¹,
            mul_assoc (drazinInverse a) (u : A) ↑u⁻¹, Units.mul_inv, mul_one]
  · have hau_inv : ¬ IsDrazinInvertible (a * u) :=
      mt (isDrazinInvertible_mul_unit_iff u hau).mp ha
    rw [drazinSpectralIdempotent_eq_one_of_not_isDrazinInvertible hau_inv,
      drazinSpectralIdempotent_eq_one_of_not_isDrazinInvertible ha]

end MonoidUnit

section StarUnit

variable {A : Type*} [Ring A] [StarRing A]

private lemma isOneThreeInvertible_mul_unit_iff {b : A} (v : Aˣ) :
    IsOneThreeInvertible (b * v) ↔ IsOneThreeInvertible b := by
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨(v : A) * z, isOneThreeInverse_iff.mpr ?_⟩,
    fun ⟨y, hy⟩ ↦ ⟨↑v⁻¹ * y, isOneThreeInverse_iff.mpr ?_⟩⟩
  · rw [isOneThreeInverse_iff] at hz
    refine ⟨?_, ?_⟩
    · calc b * ((v : A) * z) * b
          = (b * (v : A) * z * b) * ((v : A) * ↑v⁻¹) := by
            rw [Units.mul_inv, mul_one]; noncomm_ring
        _ = ((b * (v : A)) * z * (b * (v : A))) * ↑v⁻¹ := by noncomm_ring
        _ = (b * (v : A)) * ↑v⁻¹ := by rw [hz.1]
        _ = b := by rw [mul_assoc, Units.mul_inv, mul_one]
    · have heq : b * ((v : A) * z) = (b * (v : A)) * z := (mul_assoc _ _ _).symm
      rw [heq, hz.2]
  · rw [isOneThreeInverse_iff] at hy
    refine ⟨?_, ?_⟩
    · calc (b * (v : A)) * (↑v⁻¹ * y) * (b * (v : A))
          = (b * ((v : A) * ↑v⁻¹) * y * b) * (v : A) := by noncomm_ring
        _ = (b * y * b) * (v : A) := by rw [Units.mul_inv, mul_one]
        _ = b * (v : A) := by rw [hy.1]
    · have heq : (b * (v : A)) * (↑v⁻¹ * y) = b * y := by
        rw [mul_assoc b (v : A) (↑v⁻¹ * y), ← mul_assoc (v : A) ↑v⁻¹ y, Units.mul_inv, one_mul]
      rw [heq, hy.2]

/-- Multiplying on the right by a commuting unit preserves and reflects pseudo-core
invertibility in any unital `StarRing`. -/
theorem isPseudoCoreInvertible_mul_iff_of_commute {a u : A} (hu : IsUnit u)
    (hau : Commute a u) : IsPseudoCoreInvertible (a * u) ↔ IsPseudoCoreInvertible a := by
  rcases hu with ⟨v, rfl⟩
  have h12_au : IsPseudoCoreInvertible (a * v) ↔
      IsDrazinInvertible (a * v) ∧ IsOneThreeInvertible ((a * v) ^ posDrazinIndex (a * v)) :=
    (isPseudoCoreInvertible_tfae (a * v)).out 1 2
  have h12_a : IsPseudoCoreInvertible a ↔
      IsDrazinInvertible a ∧ IsOneThreeInvertible (a ^ posDrazinIndex a) :=
    (isPseudoCoreInvertible_tfae a).out 1 2
  rw [h12_au, h12_a, isDrazinInvertible_mul_unit_iff v hau, posDrazinIndex_mul_unit v hau,
    hau.mul_pow (posDrazinIndex a)]
  exact and_congr_right fun _ ↦ isOneThreeInvertible_mul_unit_iff (v ^ posDrazinIndex a)

end StarUnit

section CornerWithOne

variable {A : Type*} [Ring A] [StarRing A]

private lemma isDrazinInverseOf_corner_add_one_sub {p w : A} (hp : IsStarProjection p)
    (hcp : Commute w p) (hw1 : (1 - p) * w * (1 - p) = 1 - p) {k : ℕ} (hk : 1 ≤ k) :
    ∀ d : StarProjectionCorner hp,
      IsDrazinInverseOf w (d.val + (1 - p)) k ↔ IsDrazinInverseOf (compress hp w) d k := by
  intro d
  have he := hp.isIdempotentElem
  have hq := hp.one_sub.isIdempotentElem
  have hpq : p * (1 - p) = 0 := he.mul_one_sub_self
  have hqp : (1 - p) * p = 0 := he.one_sub_mul_self
  set c := (compress hp w).val
  have hpwq : p * w * (1 - p) = 0 := by
    rw [← hcp.eq, mul_assoc w p (1 - p), hpq, mul_zero]
  have hqwp : (1 - p) * w * p = 0 := by
    rw [mul_assoc (1 - p) w p, hcp.eq, ← mul_assoc (1 - p) p w, hqp, zero_mul]
  have hcw : w = c + (1 - p) := by
    calc w = (p + (1 - p)) * w * (p + (1 - p)) := by simp
      _ = p * w * p + p * w * (1 - p) + (1 - p) * w * p + (1 - p) * w * (1 - p) := by
          noncomm_ring
      _ = c + (1 - p) := by
          simp only [c, val_compress, hpwq, hqwp, hw1, add_zero]
  have hc_q : c * (1 - p) = 0 := by
    dsimp only [c]
    rw [← (compress hp w).val_mul_proj, mul_assoc, hpq, mul_zero]
  have hq_c : (1 - p) * c = 0 := by
    dsimp only [c]
    rw [← (compress hp w).mul_val, ← mul_assoc, hqp, zero_mul]
  have hd_q : d.val * (1 - p) = 0 := by rw [← d.val_mul_proj, mul_assoc, hpq, mul_zero]
  have hq_d : (1 - p) * d.val = 0 := by rw [← d.mul_val, ← mul_assoc, hqp, zero_mul]
  have hpow_w : ∀ {r : ℕ}, 1 ≤ r → w ^ r = c ^ r + (1 - p) := by
    intro r hr
    induction r with
    | zero => exact absurd hr (by decide)
    | succ n ih =>
      rcases n with _ | n'
      · simpa only [zero_add, pow_one] using hcw
      · have ih' := ih (Nat.succ_pos n')
        have hc_n_q : c ^ (n' + 1) * (1 - p) = 0 := by
          rw [pow_succ, mul_assoc, hc_q, mul_zero]
        calc w ^ (n' + 2) = w ^ (n' + 1) * w := pow_succ w (n' + 1)
          _ = (c ^ (n' + 1) + (1 - p)) * (c + (1 - p)) := by rw [ih', hcw]
          _ = c ^ (n' + 1) * c + c ^ (n' + 1) * (1 - p) + (1 - p) * c + (1 - p) * (1 - p) := by
              noncomm_ring
          _ = c ^ (n' + 2) + (1 - p) := by
              rw [hc_n_q, hq_c, hq.eq, ← pow_succ, add_zero, add_zero]
  have h_cd : w * (d.val + (1 - p)) = (compress hp w * d).val + (1 - p) := by
    calc w * (d.val + (1 - p)) = (c + (1 - p)) * (d.val + (1 - p)) := by rw [hcw]
      _ = c * d.val + c * (1 - p) + (1 - p) * d.val + (1 - p) * (1 - p) := by noncomm_ring
      _ = (compress hp w * d).val + (1 - p) := by
          rw [hc_q, hq_d, hq.eq, val_mul, add_zero, add_zero]
  have h_dc : (d.val + (1 - p)) * w = (d * compress hp w).val + (1 - p) := by
    calc (d.val + (1 - p)) * w = (d.val + (1 - p)) * (c + (1 - p)) := by rw [hcw]
      _ = d.val * c + d.val * (1 - p) + (1 - p) * c + (1 - p) * (1 - p) := by noncomm_ring
      _ = (d * compress hp w).val + (1 - p) := by
          rw [hd_q, hq_c, hq.eq, val_mul, add_zero, add_zero]
  have hcomm_iff : Commute w (d.val + (1 - p)) ↔ Commute (compress hp w) d := by
    refine ⟨fun h ↦ val_injective ?_, fun h ↦ ?_⟩
    · have heq := h.eq
      rw [h_cd, h_dc] at heq
      exact add_right_cancel heq
    · change w * (d.val + (1 - p)) = (d.val + (1 - p)) * w
      rw [h_cd, h_dc, h.eq]
  have hms_iff : (d.val + (1 - p)) * w * (d.val + (1 - p)) = d.val + (1 - p) ↔
      d * compress hp w * d = d := by
    have hdc_q : (d * compress hp w).val * (1 - p) = 0 := by
      rw [← (d * compress hp w).val_mul_proj, mul_assoc, hpq, mul_zero]
    have hprod : (d.val + (1 - p)) * w * (d.val + (1 - p)) =
        (d * compress hp w * d).val + (1 - p) := by
      calc ((d.val + (1 - p)) * w) * (d.val + (1 - p))
          = ((d * compress hp w).val + (1 - p)) * (d.val + (1 - p)) := by rw [h_dc]
        _ = (d * compress hp w).val * d.val + (d * compress hp w).val * (1 - p) +
              (1 - p) * d.val + (1 - p) * (1 - p) := by noncomm_ring
        _ = (d * compress hp w * d).val + (1 - p) := by
            rw [hdc_q, hq_d, hq.eq, add_zero, add_zero, ← val_mul (d * compress hp w) d]
    rw [hprod]
    exact ⟨fun h ↦ val_injective (add_right_cancel h), fun h ↦ by rw [h]⟩
  have hpow_iff : w ^ k * (d.val + (1 - p)) * w = w ^ k ↔
      (compress hp w) ^ k * d * compress hp w = (compress hp w) ^ k := by
    have hck_q : c ^ k * (1 - p) = 0 := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
      rw [pow_succ, mul_assoc, hc_q, mul_zero]
    have hckd_q : ((compress hp w) ^ k * d).val * (1 - p) = 0 := by
      rw [← ((compress hp w) ^ k * d).val_mul_proj, mul_assoc, hpq, mul_zero]
    have h1 : w ^ k * (d.val + (1 - p)) * w =
        ((compress hp w) ^ k * d * compress hp w).val + (1 - p) := by
      calc (w ^ k * (d.val + (1 - p))) * w
          = ((c ^ k + (1 - p)) * (d.val + (1 - p))) * (c + (1 - p)) := by rw [hpow_w hk, hcw]
        _ = (c ^ k * d.val + c ^ k * (1 - p) + (1 - p) * d.val + (1 - p) * (1 - p)) *
              (c + (1 - p)) := by noncomm_ring
        _ = (((compress hp w) ^ k * d).val + (1 - p)) * (c + (1 - p)) := by
            rw [hck_q, hq_d, hq.eq, val_mul, val_pow (compress hp w) hk, add_zero, add_zero]
        _ = ((compress hp w) ^ k * d).val * c + ((compress hp w) ^ k * d).val * (1 - p) +
              (1 - p) * c + (1 - p) * (1 - p) := by noncomm_ring
        _ = ((compress hp w) ^ k * d * compress hp w).val + (1 - p) := by
            rw [hckd_q, hq_c, hq.eq, add_zero, add_zero]
            dsimp only [c]
            rw [← val_mul ((compress hp w) ^ k * d) (compress hp w)]
    rw [h1, hpow_w hk, ← val_pow (compress hp w) hk]
    exact ⟨fun h ↦ val_injective (add_right_cancel h), fun h ↦ by rw [h]⟩
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨hcomm_iff.mp h1, hms_iff.mp h2, hpow_iff.mp h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨hcomm_iff.mpr h1, hms_iff.mpr h2, hpow_iff.mpr h3⟩⟩

private lemma isDrazinInverseOf_compress_of_one_sub {p w y : A} {k : ℕ} (hp : IsStarProjection p)
    (hcp : Commute w p) (hw1 : (1 - p) * w * (1 - p) = 1 - p) (hk : 1 ≤ k)
    (hy : IsDrazinInverseOf w y k) : IsDrazinInverseOf (compress hp w) (compress hp y) k := by
  have hyp : Commute y p := hy.commute_of_commute hcp
  have h1p : IsIdempotentElem (1 - p) := hp.one_sub.isIdempotentElem
  have h1p_w : (1 - p) * w = 1 - p := by
    have h1p_comm : Commute w (1 - p) := (Commute.one_right w).sub_right hcp
    calc (1 - p) * w = (1 - p) * (1 - p) * w := by rw [h1p.eq]
      _ = (1 - p) * (w * (1 - p)) := by rw [mul_assoc, h1p_comm.eq]
      _ = (1 - p) * w * (1 - p) := (mul_assoc _ _ _).symm
      _ = 1 - p := hw1
  have h1p_w_pow : ∀ r : ℕ, (1 - p) * w ^ (r + 1) = 1 - p := by
    intro r
    induction r with
    | zero => simpa only [zero_add, pow_one] using h1p_w
    | succ r' ih => rw [pow_succ', ← mul_assoc, h1p_w, ih]
  have h1p_wk : (1 - p) * w ^ k = 1 - p := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
    rw [hr]
    exact h1p_w_pow r
  have h1p_wk1 : (1 - p) * w ^ (k + 1) = 1 - p := by
    rw [pow_succ', ← mul_assoc, h1p_w, h1p_wk]
  have hq_y : (1 - p) * y = 1 - p := by
    calc (1 - p) * y = ((1 - p) * w ^ (k + 1)) * y := by rw [h1p_wk1]
      _ = (1 - p) * (w ^ (k + 1) * y) := mul_assoc _ _ _
      _ = (1 - p) * w ^ k := by rw [hy.pow_succ_mul_eq_pow le_rfl]
      _ = 1 - p := h1p_wk
  have hpq : p * (1 - p) = 0 := hp.isIdempotentElem.mul_one_sub_self
  have hqp : (1 - p) * p = 0 := hp.isIdempotentElem.one_sub_mul_self
  have hpyq : p * y * (1 - p) = 0 := by
    rw [← hyp.eq, mul_assoc y p (1 - p), hpq, mul_zero]
  have hqyp : (1 - p) * y * p = 0 := by
    rw [mul_assoc (1 - p) y p, hyp.eq, ← mul_assoc (1 - p) p y, hqp, zero_mul]
  have hy_decomp : y = (compress hp y).val + (1 - p) := by
    calc y = (p + (1 - p)) * y * (p + (1 - p)) := by simp
      _ = p * y * p + p * y * (1 - p) + (1 - p) * y * p + (1 - p) * y * (1 - p) := by
          noncomm_ring
      _ = (compress hp y).val + (1 - p) := by
          rw [val_compress, hpyq, hqyp, hq_y, h1p.eq, add_zero, add_zero]
  exact (isDrazinInverseOf_corner_add_one_sub hp hcp hw1 hk _).mp (hy_decomp ▸ hy)

/-- Drazin invertibility equivalence between `w` and `compress hp w` when `Commute w p` and
`(1 - p) * w * (1 - p) = 1 - p`. -/
theorem isDrazinInvertible_corner_add_one_sub_iff {p w : A} (hp : IsStarProjection p)
    (hcp : Commute w p) (hw1 : (1 - p) * w * (1 - p) = 1 - p) :
    IsDrazinInvertible w ↔ IsDrazinInvertible (compress hp w) := by
  refine ⟨fun ⟨y, k, hy⟩ ↦ ?_, fun ⟨d, k, hd⟩ ↦ ?_⟩
  · exact ⟨compress hp y, max k 1, isDrazinInverseOf_compress_of_one_sub hp hcp hw1
      (le_max_right k 1) (hy.mono (le_max_left k 1))⟩
  · exact ⟨d.val + (1 - p), max k 1,
      (isDrazinInverseOf_corner_add_one_sub hp hcp hw1 (le_max_right k 1) d).mpr
        (hd.mono (le_max_left k 1))⟩

/-- Equality of `posDrazinIndex` between `compress hp w` and `w` when `Commute w p` and
`(1 - p) * w * (1 - p) = 1 - p`. -/
theorem posDrazinIndex_corner_add_one_sub {p w : A} (hp : IsStarProjection p)
    (hcp : Commute w p) (hw1 : (1 - p) * w * (1 - p) = 1 - p) :
    posDrazinIndex (compress hp w) = posDrazinIndex w := by
  by_cases hw : IsDrazinInvertible w
  · have hc : IsDrazinInvertible (compress hp w) :=
      (isDrazinInvertible_corner_add_one_sub_iff hp hcp hw1).mp hw
    obtain ⟨hmw, y, hy⟩ := hw.one_le_and_exists_posDrazinIndex
    obtain ⟨hmc, d, hd⟩ := hc.one_le_and_exists_posDrazinIndex
    have hd_w : IsDrazinInverseOf w (d.val + (1 - p)) (posDrazinIndex (compress hp w)) :=
      (isDrazinInverseOf_corner_add_one_sub hp hcp hw1 hmc d).mpr hd
    have hy_c : IsDrazinInverseOf (compress hp w) (compress hp y) (posDrazinIndex w) :=
      isDrazinInverseOf_compress_of_one_sub hp hcp hw1 hmw hy
    exact le_antisymm (hy_c.posDrazinIndex_le hmw) (hd_w.posDrazinIndex_le hmc)
  · have hc : ¬ IsDrazinInvertible (compress hp w) :=
      mt (isDrazinInvertible_corner_add_one_sub_iff hp hcp hw1).mpr hw
    have hnex1 : ¬ ∃ k : ℕ, 1 ≤ k ∧ ∃ d : StarProjectionCorner hp,
        IsDrazinInverseOf (compress hp w) d k := fun ⟨k, _, d, hd⟩ ↦ hc ⟨d, k, hd⟩
    have hnex2 : ¬ ∃ k : ℕ, 1 ≤ k ∧ ∃ x : A, IsDrazinInverseOf w x k :=
      fun ⟨k, _, x, hx⟩ ↦ hw ⟨x, k, hx⟩
    simp only [posDrazinIndex_def, hnex1, hnex2, ↓reduceDIte]

/-- Decomposition `drazinInverse w = (drazinInverse (compress hp w)).val + (1 - p)` when
`Commute w p`, `(1 - p) * w * (1 - p) = 1 - p`, and `IsDrazinInvertible w`. -/
theorem drazinInverse_corner_add_one_sub {p w : A} (hp : IsStarProjection p)
    (hcp : Commute w p) (hw1 : (1 - p) * w * (1 - p) = 1 - p) (hw : IsDrazinInvertible w) :
    drazinInverse w = (drazinInverse (compress hp w)).val + (1 - p) := by
  have hc := (isDrazinInvertible_corner_add_one_sub_iff hp hcp hw1).mp hw
  have hd := hc.isDrazinInverseOf_posDrazinIndex
  have hdw := (isDrazinInverseOf_corner_add_one_sub hp hcp hw1 hc.one_le_posDrazinIndex
    (drazinInverse (compress hp w))).mpr hd
  exact hdw.eq_drazinInverse.symm

/-- Pseudo-core invertibility equivalence between `compress hp w` and `w` when `Commute w p` and
`(1 - p) * w * (1 - p) = 1 - p`. -/
theorem isPseudoCoreInvertible_corner_add_one_sub_iff {p w : A} (hp : IsStarProjection p)
    (hcp : Commute w p) (hw1 : (1 - p) * w * (1 - p) = 1 - p) :
    IsPseudoCoreInvertible (compress hp w) ↔ IsPseudoCoreInvertible w := by
  have he := hp.isIdempotentElem
  have hpq : p * (1 - p) = 0 := he.mul_one_sub_self
  have hqp : (1 - p) * p = 0 := he.one_sub_mul_self
  have hpwq : p * w * (1 - p) = 0 := by
    rw [← hcp.eq, mul_assoc w p (1 - p), hpq, mul_zero]
  have hqwp : (1 - p) * w * p = 0 := by
    rw [mul_assoc (1 - p) w p, hcp.eq, ← mul_assoc (1 - p) p w, hqp, zero_mul]
  have hcw : w = (compress hp w).val + (1 - p) := by
    calc w = (p + (1 - p)) * w * (p + (1 - p)) := by simp
      _ = p * w * p + p * w * (1 - p) + (1 - p) * w * p + (1 - p) * w * (1 - p) := by
          noncomm_ring
      _ = (compress hp w).val + (1 - p) := by
          rw [val_compress, hpwq, hqwp, hw1, add_zero, add_zero]
  have hq_pc : IsPseudoCoreInvertible (1 - p) :=
    ⟨1 - p, 1, le_rfl, by simp [pow_succ, hp.one_sub.isIdempotentElem.eq],
      by rw [sq, hp.one_sub.isIdempotentElem.eq, hp.one_sub.isIdempotentElem.eq],
      by rw [hp.one_sub.isIdempotentElem.eq, hp.one_sub.isSelfAdjoint.star_eq]⟩
  refine ⟨fun hc ↦ ?_, fun hw ↦ ?_⟩
  · have hc_val := (isPseudoCoreInvertible_corner_iff hp (compress hp w)).mp hc
    have hmul1 : (compress hp w).val * (1 - p) = 0 := by
      rw [← (compress hp w).val_mul_proj, mul_assoc, hpq, mul_zero]
    have hmul2 : (1 - p) * (compress hp w).val = 0 := by
      rw [← (compress hp w).mul_val, ← mul_assoc, hqp, zero_mul]
    have hsmul : star (compress hp w).val * (1 - p) = 0 := by
      rw [← val_star, ← (star (compress hp w)).val_mul_proj, mul_assoc, hpq, mul_zero]
    rw [hcw]
    exact isPseudoCoreInvertible_add_of_mul_eq_zero hc_val hq_pc hmul1 hmul2 hsmul
  · have hswp : star w * p = p * star w := by
      simpa only [star_mul, hp.isSelfAdjoint.star_eq] using (congrArg star hcp.eq).symm
    have hy_comm : pseudoCoreInverse w * p = p * pseudoCoreInverse w :=
      commute_pseudoCoreInverse_of_commute hw hcp.eq hswp
    have hw_tri : (1 - p) * w * p = 0 := hqwp
    have hy_tri : (1 - p) * pseudoCoreInverse w * p = 0 := by
      rw [mul_assoc (1 - p) (pseudoCoreInverse w) p, hy_comm,
        ← mul_assoc (1 - p) p (pseudoCoreInverse w), hp.isIdempotentElem.one_sub_mul_self,
        zero_mul]
    exact ((isPseudoCoreInvertible_peirce_upper_iff hp hw_tri).mp ⟨hw, hy_tri⟩).1

end CornerWithOne

end UnitAndCornerInvariance

section NilpotentAddPseudoCore

variable {A : Type*} [Ring A] [StarRing A]

private lemma isPseudoCoreInvertible_of_isNilpotent {a : A} (ha : IsNilpotent a) :
    IsPseudoCoreInvertible a := by
  obtain ⟨k, hk⟩ := ha
  refine ⟨0, max k 1, le_max_right k 1, ?_, by simp, by simp⟩
  have hk_pow : a ^ max k 1 = 0 := by
    rw [← Nat.add_sub_of_le (le_max_left k 1), pow_add, hk, zero_mul]
  have hk_pow1 : a ^ (max k 1 + 1) = 0 := by rw [pow_succ, hk_pow, zero_mul]
  rw [hk_pow, hk_pow1, zero_mul]

omit [StarRing A] in
private lemma isUnit_add_isNilpotent_of_commute {u c : A} (hu : IsUnit u) (hc : IsNilpotent c)
    (huc : Commute u c) : IsUnit (c + u) := by
  rcases hu with ⟨v, rfl⟩
  have hvc : Commute (↑v⁻¹ : A) c := Commute.units_inv_left huc
  have hnil : IsNilpotent ((↑v⁻¹ : A) * c) := hvc.isNilpotent_mul_left hc
  have h1 : IsUnit (1 + (↑v⁻¹ : A) * c) := hnil.isUnit_one_add
  have heq : c + (v : A) = (v : A) * (1 + (↑v⁻¹ : A) * c) := by
    rw [mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul, add_comm]
  rw [heq]
  exact v.isUnit.mul h1

/-- Every unit in a unital `StarRing` is core invertible. -/
theorem isCoreInvertible_of_isUnit {u : A} (hu : IsUnit u) : IsCoreInvertible u := by
  rcases hu with ⟨v, rfl⟩
  refine ⟨↑v⁻¹, isCoreInverseOf_iff_three_eqs.mpr ⟨?_, ?_, ?_⟩⟩
  · simp
  · rw [sq, ← mul_assoc, Units.inv_mul, one_mul]
  · rw [sq, ← mul_assoc, Units.mul_inv, one_mul]

private lemma one_sub_mul_pow_pseudoCoreIndex {a : A} (ha : IsPseudoCoreInvertible a) :
    (1 - a * pseudoCoreInverse a) * a ^ pseudoCoreIndex a = 0 := by
  have hye := ha.isPseudoCoreInverseOf_pseudoCoreInverse
  have hp_pow : a * pseudoCoreInverse a = a ^ pseudoCoreIndex a *
      pseudoCoreInverse a ^ pseudoCoreIndex a :=
    (pow_mul_pow_eq_mul_of_mul_sq hye.2.2.1 hye.1).symm
  have h13 := (hye.isOneThreeInverse_pow le_rfl).1
  rw [sub_mul, one_mul, hp_pow, h13, sub_self]

/-- Peirce upper-triangularity `(1 - p) * a * p = 0` for `p = a * pseudoCoreInverse a` when `a`
is pseudo-core invertible. -/
theorem one_sub_mul_self_mul_proj {a : A} (ha : IsPseudoCoreInvertible a) :
    (1 - a * pseudoCoreInverse a) * a * (a * pseudoCoreInverse a) = 0 := by
  set y := pseudoCoreInverse a
  set p := a * y
  have hye := ha.isPseudoCoreInverseOf_pseudoCoreInverse
  have hp_pow : p = a ^ pseudoCoreIndex a * y ^ pseudoCoreIndex a :=
    (pow_mul_pow_eq_mul_of_mul_sq hye.2.2.1 hye.1).symm
  have hca_ak : a * a ^ pseudoCoreIndex a = a ^ pseudoCoreIndex a * a :=
    ((Commute.refl a).pow_right (pseudoCoreIndex a)).eq
  calc (1 - p) * a * p = (1 - p) * a * (a ^ pseudoCoreIndex a * y ^ pseudoCoreIndex a) := by
        rw [hp_pow]
    _ = ((1 - p) * (a * a ^ pseudoCoreIndex a)) * y ^ pseudoCoreIndex a := by noncomm_ring
    _ = (((1 - p) * a ^ pseudoCoreIndex a) * a) * y ^ pseudoCoreIndex a := by
        rw [hca_ak]; noncomm_ring
    _ = 0 := by rw [one_sub_mul_pow_pseudoCoreIndex ha, zero_mul, zero_mul]

/-- Value of `compress hp.one_sub z` when `(1 - p) * z * p = 0`. -/
theorem one_sub_compress_val_of_lower_zero {p z : A} (hp : IsStarProjection p)
    (hz : (1 - p) * z * p = 0) : (compress hp.one_sub z).val = (1 - p) * z := by
  rw [val_compress, mul_sub, mul_one, hz, sub_zero]

/-- Power identity `(compress hp.one_sub z).val ^ r = (1 - p) * z ^ r` (`1 ≤ r`) when
`(1 - p) * z * p = 0`. -/
theorem one_sub_compress_pow_of_lower_zero {p z : A} (hp : IsStarProjection p)
    (hz : (1 - p) * z * p = 0) :
    ∀ {r : ℕ}, 1 ≤ r → (compress hp.one_sub z).val ^ r = (1 - p) * z ^ r
  | 0, hr => absurd hr (by decide)
  | 1, _ => by simpa only [pow_one] using one_sub_compress_val_of_lower_zero hp hz
  | n + 2, _ => by
    have hz_eq := one_sub_compress_val_of_lower_zero hp hz
    have ih := one_sub_compress_pow_of_lower_zero hp hz (Nat.succ_pos n)
    rw [pow_succ' (compress hp.one_sub z).val (n + 1), ih, hz_eq]
    calc ((1 - p) * z) * ((1 - p) * z ^ (n + 1))
        = ((1 - p) * z * (1 - p)) * z ^ (n + 1) := by noncomm_ring
      _ = ((1 - p) * z) * z ^ (n + 1) := by rw [← val_compress hp.one_sub, hz_eq]
      _ = (1 - p) * z ^ (n + 2) := by rw [pow_succ' z (n + 1), mul_assoc]

/-- Nilpotency of the complementary compression `compress (1 - a * pseudoCoreInverse a) a` for any
pseudo-core invertible element `a`. -/
theorem isNilpotent_one_sub_compress_of_isPseudoCoreInvertible {a : A}
    (ha : IsPseudoCoreInvertible a) :
    IsNilpotent (compress (isStarProjection_mul_pseudoCoreInverse ha).one_sub a) := by
  have hp := isStarProjection_mul_pseudoCoreInverse ha
  have htri := one_sub_mul_self_mul_proj ha
  refine ⟨pseudoCoreIndex a, val_injective ?_⟩
  rw [val_pow _ ha.one_le_pseudoCoreIndex,
    one_sub_compress_pow_of_lower_zero hp htri ha.one_le_pseudoCoreIndex,
    one_sub_mul_pow_pseudoCoreIndex ha, val_zero]

/-- Unit invertibility of `compress (a * pseudoCoreInverse a) a` in the corner ring for any
pseudo-core invertible element `a`. -/
theorem isUnit_compress_mul_pseudoCoreInverse {a : A} (ha : IsPseudoCoreInvertible a) :
    IsUnit (compress (isStarProjection_mul_pseudoCoreInverse ha) a) := by
  set y := pseudoCoreInverse a
  set p := a * y
  have hp := isStarProjection_mul_pseudoCoreInverse ha
  have hye := ha.isPseudoCoreInverseOf_pseudoCoreInverse
  have hpy : p * y = y := by rw [mul_assoc, ← sq, hye.2.2.1]
  have hyp : y * p = y := by
    simpa only [p, ← mul_assoc] using mul_self_eq_of_pow_mul_and_mul_sq hye.2.1 hye.2.2.1
  have hap : a * p = p * a * p := by
    have h0 := one_sub_mul_self_mul_proj ha
    rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at h0
    exact h0
  refine ⟨⟨compress hp a, compress hp y, ?_, ?_⟩, rfl⟩
  · apply val_injective
    rw [val_mul, val_compress, val_compress, val_one]
    calc p * a * p * (p * y * p) = (a * p) * y := by rw [← hap, hpy, hyp]
      _ = a * (p * y) := mul_assoc _ _ _
      _ = p := by rw [hpy]
  · apply val_injective
    rw [val_mul, val_compress, val_compress, val_one]
    calc p * y * p * (p * a * p) = y * (a * p) := by rw [hpy, hyp, ← hap]
      _ = y * a ^ 2 * y := by simp only [p, sq, mul_assoc]
      _ = p := mul_sq_mul_self_pseudoCoreInverse ha

/-- Power identity `(compress hp c).val ^ r = p * c ^ r` (`1 ≤ r`) when `Commute p c`. -/
theorem compress_pow_eq_compress_of_commute {p c : A} (hp : IsStarProjection p)
    (hpc : Commute p c) : ∀ {r : ℕ}, 1 ≤ r → (compress hp c).val ^ r = p * c ^ r
  | 0, hr => absurd hr (by decide)
  | 1, _ => by
    rw [pow_one, pow_one, val_compress, mul_assoc, ← hpc.eq, ← mul_assoc,
      hp.isIdempotentElem.eq]
  | k + 2, _ => by
    have ih := compress_pow_eq_compress_of_commute hp hpc (Nat.succ_pos k)
    have h1 : (compress hp c).val = p * c := by
      rw [val_compress, mul_assoc, ← hpc.eq, ← mul_assoc, hp.isIdempotentElem.eq]
    calc (compress hp c).val ^ (k + 2)
        = (compress hp c).val ^ (k + 1) * (compress hp c).val := pow_succ _ _
      _ = (p * c ^ (k + 1)) * (p * c) := by rw [ih, h1]
      _ = p * (c ^ (k + 1) * p) * c := by noncomm_ring
      _ = p * (p * c ^ (k + 1)) * c := by rw [(hpc.symm.pow_left (k + 1)).eq]
      _ = (p * p) * (c ^ (k + 1) * c) := by noncomm_ring
      _ = p * c ^ (k + 2) := by rw [hp.isIdempotentElem.eq, ← pow_succ]

/-- In any unital `StarRing`, if `c` is nilpotent, `d` is pseudo-core invertible, `c * d = d * c`,
and `star c * d = d * star c`, then `c + d` is pseudo-core invertible. -/
theorem isPseudoCoreInvertible_add_of_isNilpotent {c d : A} (hc : IsNilpotent c)
    (hd : IsPseudoCoreInvertible d) (hcd : c * d = d * c) (hsc : star c * d = d * star c) :
    IsPseudoCoreInvertible (c + d) := by
  set y := pseudoCoreInverse d
  set q := d * y
  have hq : IsStarProjection q := isStarProjection_mul_pseudoCoreInverse hd
  have hsdc : star d * c = c * star d := by
    simpa only [star_mul, star_star] using congrArg star hsc
  have hyc : y * c = c * y := commute_pseudoCoreInverse_of_commute hd hcd.symm hsdc
  have hqc : Commute q c := (show Commute d c from hcd.symm).mul_left (show Commute y c from hyc)
  have hqd_tri : (1 - q) * d * q = 0 := one_sub_mul_self_mul_proj hd
  have hqc_tri : (1 - q) * c * q = 0 := by
    rw [mul_assoc (1 - q) c q, ← hqc.eq, ← mul_assoc (1 - q) q c,
      hq.isIdempotentElem.one_sub_mul_self, zero_mul]
  have htri : (1 - q) * (c + d) * q = 0 := by
    rw [mul_add, add_mul, hqc_tri, hqd_tri, add_zero]
  have hd1_unit : IsUnit (compress hq d) := isUnit_compress_mul_pseudoCoreInverse hd
  have hc1_nil : IsNilpotent (compress hq c) := by
    obtain ⟨n, hn⟩ := hc
    refine ⟨n + 1, val_injective ?_⟩
    rw [val_pow _ (Nat.succ_pos n),
      compress_pow_eq_compress_of_commute hq hqc (Nat.succ_pos n), pow_succ, hn, zero_mul,
      mul_zero, val_zero]
  have hcomm1 : Commute (compress hq d) (compress hq c) := by
    apply val_injective
    rw [val_mul, val_mul, val_compress, val_compress]
    have hqdq : q * d * q * (q * c * q) = q * (d * c) * q := by
      calc q * d * q * (q * c * q) = q * d * (q * q) * (c * q) := by noncomm_ring
        _ = q * d * q * (c * q) := by rw [hq.isIdempotentElem.eq]
        _ = q * d * (q * c) * q := by noncomm_ring
        _ = q * d * (c * q) * q := by rw [hqc.eq]
        _ = q * (d * c) * (q * q) := by noncomm_ring
        _ = q * (d * c) * q := by rw [hq.isIdempotentElem.eq]
    have hqcq : q * c * q * (q * d * q) = q * (c * d) * q := by
      calc q * c * q * (q * d * q) = q * (c * (q * q)) * d * q := by noncomm_ring
        _ = q * (c * q) * d * q := by rw [hq.isIdempotentElem.eq]
        _ = q * (q * c) * d * q := by rw [hqc.eq]
        _ = (q * q) * (c * d) * q := by noncomm_ring
        _ = q * (c * d) * q := by rw [hq.isIdempotentElem.eq]
    rw [hqdq, hqcq, hcd]
  have hsum1_unit : IsUnit (compress hq (c + d)) := by
    rw [compress_add]
    exact isUnit_add_isNilpotent_of_commute hd1_unit hc1_nil hcomm1
  have hsum1_pc : IsPseudoCoreInvertible (compress hq (c + d)) := by
    obtain ⟨z, hz⟩ := isCoreInvertible_of_isUnit hsum1_unit
    exact ⟨z, 1, isCoreInverseOf_iff_isPseudoCoreInverseOf_one.mp hz⟩
  have hsum1_idx : posDrazinIndex (compress hq (c + d)) = 1 :=
    (isGroupInvertible_iff_isDrazinInvertible_and_posDrazinIndex_eq_one.mp
      hsum1_unit.isGroupInvertible).2
  have hc4_nil : IsNilpotent (compress hq.one_sub c) := by
    obtain ⟨n, hn⟩ := hc
    refine ⟨n + 1, val_injective ?_⟩
    rw [val_pow _ (Nat.succ_pos n),
      compress_pow_eq_compress_of_commute hq.one_sub ((Commute.one_left c).sub_left hqc)
        (Nat.succ_pos n),
      pow_succ, hn, zero_mul, mul_zero, val_zero]
  have hd4_nil : IsNilpotent (compress hq.one_sub d) :=
    isNilpotent_one_sub_compress_of_isPseudoCoreInvertible hd
  have hcomm4 : Commute (compress hq.one_sub c) (compress hq.one_sub d) := by
    apply val_injective
    have h1qc : Commute (1 - q) c := (Commute.one_left c).sub_left hqc
    have hc4_eq : (compress hq.one_sub c).val = (1 - q) * c := by
      rw [val_compress, mul_assoc, ← h1qc.eq, ← mul_assoc, hq.one_sub.isIdempotentElem.eq]
    have hd4_eq := one_sub_compress_val_of_lower_zero hq hqd_tri
    rw [val_mul, val_mul, hc4_eq, hd4_eq]
    calc (1 - q) * c * ((1 - q) * d) = (1 - q) * (c * (1 - q)) * d := by noncomm_ring
      _ = (1 - q) * ((1 - q) * c) * d := by rw [h1qc.eq]
      _ = ((1 - q) * (1 - q)) * (c * d) := by noncomm_ring
      _ = (1 - q) * (d * c) := by rw [hq.one_sub.isIdempotentElem.eq, hcd]
      _ = ((1 - q) * d) * c := by noncomm_ring
      _ = ((1 - q) * d * (1 - q)) * c := by rw [← val_compress hq.one_sub, hd4_eq]
      _ = (1 - q) * d * ((1 - q) * c) := mul_assoc ((1 - q) * d) (1 - q) c
  have hsum4_pc : IsPseudoCoreInvertible (compress hq.one_sub (c + d)) := by
    rw [compress_add]
    exact isPseudoCoreInvertible_of_isNilpotent (hcomm4.isNilpotent_add hc4_nil hd4_nil)
  refine ((isPseudoCoreInvertible_peirce_upper_iff hq htri).mpr ⟨hsum1_pc, hsum4_pc, 1,
    hsum1_idx.le, ?_⟩).1
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul, mul_one]
  have hval_drz :
      drazinInverse (compress hq (c + d)).val = (drazinInverse (compress hq (c + d))).val :=
    (val_drazinInverse_corner hq _).symm
  have hu_mul : compress hq (c + d) * drazinInverse (compress hq (c + d)) = 1 := by
    rcases hsum1_unit with ⟨u, hu⟩
    rw [← hu, drazinInverse_coe_unit, Units.mul_inv]
  have hpi : drazinSpectralIdempotent (compress hq (c + d)).val = 1 - q := by
    rw [drazinSpectralIdempotent_def, hval_drz, ← val_mul, hu_mul, val_one]
  rw [hpi, ← mul_assoc (1 - q) (q * (c + d)) (1 - q), ← mul_assoc (1 - q) q (c + d),
    hq.isIdempotentElem.one_sub_mul_self, zero_mul, zero_mul]

end NilpotentAddPseudoCore

end Papers.arxiv_2209_10124
