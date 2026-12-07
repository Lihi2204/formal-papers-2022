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

public import PaperLib.RingTheory.CoreInverse.PseudoCore
public import PaperLib.RingTheory.GeneralizedInverse.SpectralIdempotent

import Mathlib.Tactic.NoncommRing
import Papers.arxiv_2209_10124.Basic

/-!
# Commutativity, Product, and Orthogonal-Sum Key Lemmas (Section 2, Lemmas 2.1–2.4)

Lean 4 formalization under standard Lean axioms of Lemmas 2.1–2.4 of Huanyin Chen and Marjan
Sheibani, *Pseudo core invertibility in Banach \*-algebras and its applications*
(`arXiv:2209.10124v1`, `main.tex`), proved across arbitrary unital
`StarRing`s.

## Main declarations

- `Papers.arxiv_2209_10124.commute_pseudoCoreInverse_of_commute`: `a * b = b * a` and
  `star a * b = b * star a` imply `pseudoCoreInverse a * b = b * pseudoCoreInverse a`.
- `Papers.arxiv_2209_10124.isPseudoCoreInvertible_mul_of_commute`,
  `Papers.arxiv_2209_10124.pseudoCoreInverse_mul_of_commute`: closure and product formula
  `pseudoCoreInverse (a * b) = pseudoCoreInverse a * pseudoCoreInverse b`.
- `Papers.arxiv_2209_10124.isPseudoCoreInvertible_add_of_mul_eq_zero`,
  `Papers.arxiv_2209_10124.pseudoCoreInverse_add_of_mul_eq_zero`: orthogonality sum theorem when
  `a * b = 0`, `b * a = 0`, and `star a * b = 0`.
- `Papers.arxiv_2209_10124.one_sub_pseudoCoreInverse_mul_eq_zero_iff`,
  `Papers.arxiv_2209_10124.drazinSpectralIdempotent_mul_eq_zero_iff`: equivalence of
  `(1 - pseudoCoreInverse a * a) * b = 0`, `(1 - a * pseudoCoreInverse a) * b = 0`, and
  `drazinSpectralIdempotent a * b = 0`.

## Source correspondence

- `main.tex`:
  - Section 2, Lemma 2.1 (line 80): `commute_pseudoCoreInverse_of_commute`.
  - Section 2, Lemma 2.2 (line 82): `isPseudoCoreInvertible_mul_of_commute`,
    `pseudoCoreInverse_mul_of_commute`.
  - Section 2, Lemma 2.3 (line 84): `isPseudoCoreInvertible_add_of_mul_eq_zero`,
    `pseudoCoreInverse_add_of_mul_eq_zero`.
  - Section 2, Lemma 2.4 (lines 86–97): `one_sub_pseudoCoreInverse_mul_eq_zero_iff`,
    `drazinSpectralIdempotent_mul_eq_zero_iff`.

## Formalization Notes

None (minor proof typo on line 96 of `main.tex` does not affect Lemma 2.4).
-/

public section

namespace Papers.arxiv_2209_10124

open StarRing

section KeyLemmas

variable {A : Type*} [Ring A] [StarRing A]

/-- In any unital `StarRing`, if `a` is pseudo-core invertible and `b` commutes with both `a` and
`star a`, then `b` commutes with `pseudoCoreInverse a`. -/
theorem commute_pseudoCoreInverse_of_commute {a b : A} (ha : IsPseudoCoreInvertible a)
    (hab : a * b = b * a) (hsab : star a * b = b * star a) :
    pseudoCoreInverse a * b = b * pseudoCoreInverse a := by
  set x := pseudoCoreInverse a
  set m := pseudoCoreIndex a
  have hpc := ha.isPseudoCoreInverseOf_pseudoCoreInverse
  have hm : 1 ≤ m := hpc.1
  set p := a * x
  have hp_pow : p = a ^ m * x ^ m := (pow_mul_pow_eq_mul_of_mul_sq hpc.2.2.1 hm).symm
  have hp_sa : star p = p := hpc.2.2.2
  have hp_am : (1 - p) * a ^ m = 0 := by
    have h13 := hpc.isOneThreeInverse_pow le_rfl
    rw [isOneThreeInverse_iff] at h13
    rw [sub_mul, one_mul, hp_pow, h13.1, sub_self]
  have hcomm_am : a ^ m * b = b * a ^ m := (Commute.pow_left (show Commute a b from hab) m).eq
  have hcomm_sam : star (a ^ m) * b = b * star (a ^ m) := by
    rw [star_pow]
    exact (Commute.pow_left (show Commute (star a) b from hsab) m).eq
  have h1p_bp : b * p = p * b * p := by
    have hzero : (1 - p) * b * p = 0 := by
      calc (1 - p) * b * p = (1 - p) * (b * a ^ m) * x ^ m := by
            rw [hp_pow]; noncomm_ring
        _ = (1 - p) * (a ^ m * b) * x ^ m := by rw [hcomm_am]
        _ = ((1 - p) * a ^ m) * b * x ^ m := by noncomm_ring
        _ = 0 := by rw [hp_am, zero_mul, zero_mul]
    rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at hzero
    exact hzero
  have hp_b1p : p * b = p * b * p := by
    have hsam_1p : star (a ^ m) * (1 - p) = 0 := by
      have hs := congrArg star hp_am
      simpa only [star_mul, star_sub, star_one, hp_sa, star_zero] using hs
    have hp_star_form : p = star (x ^ m) * star (a ^ m) := by
      calc p = star p := hp_sa.symm
        _ = star (a ^ m * x ^ m) := by rw [hp_pow]
        _ = star (x ^ m) * star (a ^ m) := star_mul _ _
    have hzero : p * b * (1 - p) = 0 := by
      calc p * b * (1 - p)
          = star (x ^ m) * (star (a ^ m) * b) * (1 - p) := by
            rw [hp_star_form]; noncomm_ring
        _ = star (x ^ m) * (b * star (a ^ m)) * (1 - p) := by rw [hcomm_sam]
        _ = star (x ^ m) * b * (star (a ^ m) * (1 - p)) := by noncomm_ring
        _ = 0 := by rw [hsam_1p, mul_zero]
    rw [mul_sub, mul_one, sub_eq_zero] at hzero
    exact hzero
  have hpb : p * b = b * p := hp_b1p.trans h1p_bp.symm
  have hd_comm : drazinInverse a * b = b * drazinInverse a :=
    (ha.isDrazinInvertible.commute_drazinInverse_of_commute hab).eq
  have hx_fac : x = drazinInverse a * p := by
    have hx_eq := eq_pow_succ_mul_pow_two_mul_pow_of_pow_mul_and_mul_sq
      hm hpc.2.1 hpc.2.2.1 le_rfl
    rw [← hpc.isDrazinInverseOf.eq_drazinInverse]
    simpa only [hp_pow] using hx_eq
  calc x * b = (drazinInverse a * p) * b := by rw [hx_fac]
    _ = drazinInverse a * (b * p) := by rw [mul_assoc, hpb]
    _ = b * (drazinInverse a * p) := by rw [← mul_assoc, hd_comm, mul_assoc]
    _ = b * x := by rw [← hx_fac]

private lemma isPseudoCoreInverseOf_mul_of_commute_max {a b : A}
    (ha : IsPseudoCoreInvertible a) (hb : IsPseudoCoreInvertible b)
    (hab : a * b = b * a) (hsab : star a * b = b * star a) :
    IsPseudoCoreInverseOf (a * b) (pseudoCoreInverse a * pseudoCoreInverse b)
      (max (pseudoCoreIndex a) (pseudoCoreIndex b)) := by
  set x := pseudoCoreInverse a
  set y := pseudoCoreInverse b
  have hxa := ha.isPseudoCoreInverseOf_pseudoCoreInverse
  have hyb := hb.isPseudoCoreInverseOf_pseudoCoreInverse
  set m := max (pseudoCoreIndex a) (pseudoCoreIndex b)
  have hxa_m := hxa.mono (k := m) (le_max_left _ _)
  have hyb_m := hyb.mono (k := m) (le_max_right _ _)
  have hba : b * a = a * b := hab.symm
  have hsba : star b * a = a * star b := by
    simpa only [star_mul, star_star] using congrArg star hsab
  have habs : a * star b = star b * a := hsba.symm
  have hsabs : star a * star b = star b * star a := by
    simpa only [star_mul] using (congrArg star hab).symm
  have hxb : x * b = b * x := commute_pseudoCoreInverse_of_commute ha hab hsab
  have hxsb : x * star b = star b * x := commute_pseudoCoreInverse_of_commute ha habs hsabs
  have hya : y * a = a * y := commute_pseudoCoreInverse_of_commute hb hba hsba
  have hyx : y * x = x * y := commute_pseudoCoreInverse_of_commute hb hxb.symm hxsb.symm
  have hc_ab : Commute a b := hab
  have hc_xb : Commute x b := hxb
  have hc_ya : Commute y a := hya
  have hc_xy : Commute x y := hyx.symm
  have hc_ax_by : Commute (a * x) (b * y) :=
    (hc_ab.mul_left hc_xb).mul_right (hc_ya.symm.mul_left hc_xy)
  refine ⟨hxa_m.1, ?_, ?_, ?_⟩
  · calc (x * y) * (a * b) ^ (m + 1)
        = (x * y) * (a ^ (m + 1) * b ^ (m + 1)) := by rw [hc_ab.mul_pow]
      _ = (x * a ^ (m + 1)) * (y * b ^ (m + 1)) := by
          have hc_y_ap : Commute y (a ^ (m + 1)) := hc_ya.pow_right (m + 1)
          rw [mul_assoc, ← mul_assoc y, hc_y_ap.eq]; noncomm_ring
      _ = a ^ m * b ^ m := by rw [hxa_m.2.1, hyb_m.2.1]
      _ = (a * b) ^ m := (hc_ab.mul_pow m).symm
  · calc (a * b) * (x * y) ^ 2
        = (a * b) * (x ^ 2 * y ^ 2) := by rw [hc_xy.mul_pow]
      _ = (a * x ^ 2) * (b * y ^ 2) := by
          have hc_b_x2 : Commute b (x ^ 2) := hc_xb.symm.pow_right 2
          rw [mul_assoc, ← mul_assoc b, hc_b_x2.eq]; noncomm_ring
      _ = x * y := by rw [hxa_m.2.2.1, hyb_m.2.2.1]
  · have hmul : (a * b) * (x * y) = (a * x) * (b * y) := by
      calc (a * b) * (x * y) = a * (b * x) * y := by noncomm_ring
        _ = a * (x * b) * y := by rw [hxb]
        _ = (a * x) * (b * y) := by noncomm_ring
    rw [hmul, star_mul, hxa_m.2.2.2, hyb_m.2.2.2, hc_ax_by.eq]

/-- In any unital `StarRing`, if `a, b` are pseudo-core invertible with `a * b = b * a` and
`star a * b = b * star a`, then `a * b` is pseudo-core invertible. -/
theorem isPseudoCoreInvertible_mul_of_commute {a b : A}
    (ha : IsPseudoCoreInvertible a) (hb : IsPseudoCoreInvertible b)
    (hab : a * b = b * a) (hsab : star a * b = b * star a) :
    IsPseudoCoreInvertible (a * b) :=
  ⟨pseudoCoreInverse a * pseudoCoreInverse b, _,
    isPseudoCoreInverseOf_mul_of_commute_max ha hb hab hsab⟩

/-- In any unital `StarRing`, if `a, b` are pseudo-core invertible with `a * b = b * a` and
`star a * b = b * star a`, then
`pseudoCoreInverse (a * b) = pseudoCoreInverse a * pseudoCoreInverse b`. -/
theorem pseudoCoreInverse_mul_of_commute {a b : A}
    (ha : IsPseudoCoreInvertible a) (hb : IsPseudoCoreInvertible b)
    (hab : a * b = b * a) (hsab : star a * b = b * star a) :
    pseudoCoreInverse (a * b) = pseudoCoreInverse a * pseudoCoreInverse b :=
  (isPseudoCoreInverseOf_mul_of_commute_max ha hb hab hsab).eq_pseudoCoreInverse.symm

omit [StarRing A] in
private lemma add_pow_eq_of_mul_eq_zero {a b : A} (hab : a * b = 0) (hba : b * a = 0) :
    ∀ k : ℕ, 1 ≤ k → (a + b) ^ k = a ^ k + b ^ k
  | 0, hk => absurd hk (by decide)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := add_pow_eq_of_mul_eq_zero hab hba (k + 1) (Nat.succ_pos k)
    have hba_k : b ^ (k + 1) * a = 0 := by
      rw [pow_succ b k, mul_assoc, hba, mul_zero]
    have hab_k : a ^ (k + 1) * b = 0 := by
      rw [pow_succ a k, mul_assoc, hab, mul_zero]
    calc (a + b) ^ (k + 2)
        = (a + b) ^ (k + 1) * (a + b) := pow_succ (a + b) (k + 1)
      _ = (a ^ (k + 1) + b ^ (k + 1)) * (a + b) := by rw [ih]
      _ = a ^ (k + 2) + b ^ (k + 2) := by
          rw [add_mul, mul_add, mul_add, hba_k, hab_k, pow_succ a (k + 1), pow_succ b (k + 1)]
          simp

private lemma isPseudoCoreInverseOf_add_of_mul_eq_zero {a b x y : A} {m : ℕ}
    (hx : IsPseudoCoreInverseOf a x m) (hy : IsPseudoCoreInverseOf b y m)
    (hab : a * b = 0) (hba : b * a = 0) (hsab : star a * b = 0) :
    IsPseudoCoreInverseOf (a + b) (x + y) m := by
  have hsba : star b * a = 0 := by
    simpa only [star_mul, star_star, star_zero] using congrArg star hsab
  have hbx : b * x = 0 := by
    calc b * x = b * (a * x ^ 2) := by rw [hx.2.2.1]
      _ = (b * a) * x ^ 2 := by rw [mul_assoc]
      _ = 0 := by rw [hba, zero_mul]
  have hay : a * y = 0 := by
    calc a * y = a * (b * y ^ 2) := by rw [hy.2.2.1]
      _ = (a * b) * y ^ 2 := by rw [mul_assoc]
      _ = 0 := by rw [hab, zero_mul]
  have hxax : x * a * x = x := mul_self_eq_of_pow_mul_and_mul_sq hx.2.1 hx.2.2.1
  have hyby : y * b * y = y := mul_self_eq_of_pow_mul_and_mul_sq hy.2.1 hy.2.2.1
  have hxb : x * b = 0 := by
    calc x * b = (x * a * x) * b := by rw [hxax]
      _ = x * (a * x) * b := by noncomm_ring
      _ = x * star (a * x) * b := by rw [hx.2.2.2]
      _ = x * star x * (star a * b) := by rw [star_mul]; noncomm_ring
      _ = 0 := by rw [hsab, mul_zero]
  have hya : y * a = 0 := by
    calc y * a = (y * b * y) * a := by rw [hyby]
      _ = y * (b * y) * a := by noncomm_ring
      _ = y * star (b * y) * a := by rw [hy.2.2.2]
      _ = y * star y * (star b * a) := by rw [star_mul]; noncomm_ring
      _ = 0 := by rw [hsba, mul_zero]
  have hxy : x * y = 0 := by
    calc x * y = x * (b * y ^ 2) := by rw [hy.2.2.1]
      _ = (x * b) * y ^ 2 := by rw [mul_assoc]
      _ = 0 := by rw [hxb, zero_mul]
  have hyx : y * x = 0 := by
    calc y * x = y * (a * x ^ 2) := by rw [hx.2.2.1]
      _ = (y * a) * x ^ 2 := by rw [mul_assoc]
      _ = 0 := by rw [hya, zero_mul]
  have hpow_m : (a + b) ^ m = a ^ m + b ^ m := add_pow_eq_of_mul_eq_zero hab hba m hx.1
  have hpow_m1 : (a + b) ^ (m + 1) = a ^ (m + 1) + b ^ (m + 1) :=
    add_pow_eq_of_mul_eq_zero hab hba (m + 1) (Nat.succ_pos _)
  have hxb_m1 : x * b ^ (m + 1) = 0 := by
    rw [pow_succ' b m, ← mul_assoc, hxb, zero_mul]
  have hya_m1 : y * a ^ (m + 1) = 0 := by
    rw [pow_succ' a m, ← mul_assoc, hya, zero_mul]
  refine ⟨hx.1, ?_, ?_, ?_⟩
  · rw [hpow_m1, hpow_m, add_mul, mul_add, mul_add, hxb_m1, hya_m1, hx.2.1, hy.2.1]
    simp
  · have hxpy_sq : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
      rw [sq, add_mul, mul_add, mul_add, hxy, hyx, add_zero, zero_add, sq, sq]
    have hax_y2 : a * y ^ 2 = 0 := by rw [sq, ← mul_assoc, hay, zero_mul]
    have hbx_x2 : b * x ^ 2 = 0 := by rw [sq, ← mul_assoc, hbx, zero_mul]
    rw [hxpy_sq, add_mul, mul_add, mul_add, hax_y2, hbx_x2, hx.2.2.1, hy.2.2.1]
    simp
  · have hmul : (a + b) * (x + y) = a * x + b * y := by
      rw [add_mul, mul_add, mul_add, hay, hbx]; simp
    rw [hmul, StarAddMonoid.star_add, hx.2.2.2, hy.2.2.2]

/-- In any unital `StarRing`, if `a, b` are pseudo-core invertible with `a * b = 0`, `b * a = 0`,
and `star a * b = 0`, then `a + b` is pseudo-core invertible. -/
theorem isPseudoCoreInvertible_add_of_mul_eq_zero {a b : A}
    (ha : IsPseudoCoreInvertible a) (hb : IsPseudoCoreInvertible b)
    (hab : a * b = 0) (hba : b * a = 0) (hsab : star a * b = 0) :
    IsPseudoCoreInvertible (a + b) :=
  let m := max (pseudoCoreIndex a) (pseudoCoreIndex b)
  ⟨pseudoCoreInverse a + pseudoCoreInverse b, m,
    isPseudoCoreInverseOf_add_of_mul_eq_zero
      (ha.isPseudoCoreInverseOf_pseudoCoreInverse.mono (k := m) (le_max_left _ _))
      (hb.isPseudoCoreInverseOf_pseudoCoreInverse.mono (k := m) (le_max_right _ _))
      hab hba hsab⟩

/-- Explicit additive formula
`pseudoCoreInverse (a + b) = pseudoCoreInverse a + pseudoCoreInverse b` when `a, b` are pseudo-core
invertible with `a * b = 0`, `b * a = 0`, and `star a * b = 0`. -/
theorem pseudoCoreInverse_add_of_mul_eq_zero {a b : A}
    (ha : IsPseudoCoreInvertible a) (hb : IsPseudoCoreInvertible b)
    (hab : a * b = 0) (hba : b * a = 0) (hsab : star a * b = 0) :
    pseudoCoreInverse (a + b) = pseudoCoreInverse a + pseudoCoreInverse b :=
  (isPseudoCoreInverseOf_add_of_mul_eq_zero
    (ha.isPseudoCoreInverseOf_pseudoCoreInverse.mono
      (k := max (pseudoCoreIndex a) (pseudoCoreIndex b)) (le_max_left _ _))
    (hb.isPseudoCoreInverseOf_pseudoCoreInverse.mono
      (k := max (pseudoCoreIndex a) (pseudoCoreIndex b)) (le_max_right _ _))
    hab hba hsab).eq_pseudoCoreInverse.symm

/-- For `a` pseudo-core invertible and `b : A`,
`(1 - pseudoCoreInverse a * a) * b = 0 ↔ (1 - a * pseudoCoreInverse a) * b = 0`. -/
theorem one_sub_pseudoCoreInverse_mul_eq_zero_iff {a b : A} (ha : IsPseudoCoreInvertible a) :
    (1 - pseudoCoreInverse a * a) * b = 0 ↔ (1 - a * pseudoCoreInverse a) * b = 0 := by
  set x := pseudoCoreInverse a
  have hpc := ha.isPseudoCoreInverseOf_pseudoCoreInverse
  have h12 : (1 - x * a) * b = 0 → (1 - a * x) * b = 0 := fun h ↦ by
    rw [sub_mul, one_mul, mul_assoc] at h
    have hb_eq : b = x * (a * b) := sub_eq_zero.mp h
    calc (1 - a * x) * b = (1 - a * x) * (x * a * b) := by
          conv_lhs => rw [hb_eq]
          noncomm_ring
      _ = (x - a * x ^ 2) * a * b := by rw [sq]; noncomm_ring
      _ = 0 := by rw [hpc.2.2.1, sub_self, zero_mul, zero_mul]
  have h21 : (1 - a * x) * b = 0 → (1 - x * a) * b = 0 := fun h ↦ by
    rw [sub_mul, one_mul, mul_assoc] at h
    have hb_eq : b = a * (x * b) := sub_eq_zero.mp h
    have hpow : a * x = a ^ pseudoCoreIndex a * x ^ pseudoCoreIndex a :=
      (pow_mul_pow_eq_mul_of_mul_sq hpc.2.2.1 hpc.1).symm
    calc (1 - x * a) * b = (1 - x * a) * (a ^ pseudoCoreIndex a * x ^ pseudoCoreIndex a * b) := by
          calc (1 - x * a) * b = (1 - x * a) * (a * (x * b)) := by rw [← hb_eq]
            _ = (1 - x * a) * ((a * x) * b) := by rw [← mul_assoc a x b]
            _ = _ := by rw [hpow]
      _ = (a ^ pseudoCoreIndex a - x * a ^ (pseudoCoreIndex a + 1)) *
            x ^ pseudoCoreIndex a * b := by
          rw [pow_succ' a (pseudoCoreIndex a)]; noncomm_ring
      _ = 0 := by rw [hpc.2.1, sub_self, zero_mul, zero_mul]
  exact ⟨h12, h21⟩

/-- Equivalence between `drazinSpectralIdempotent a * b = 0` and
`(1 - a * pseudoCoreInverse a) * b = 0` for pseudo-core invertible `a`. -/
theorem drazinSpectralIdempotent_mul_eq_zero_iff {a b : A} (ha : IsPseudoCoreInvertible a) :
    drazinSpectralIdempotent a * b = 0 ↔ (1 - a * pseudoCoreInverse a) * b = 0 := by
  set x := pseudoCoreInverse a
  set m := pseudoCoreIndex a
  have hpc := ha.isPseudoCoreInverseOf_pseudoCoreInverse
  have hm : 1 ≤ m := hpc.1
  have hmeq : m = posDrazinIndex a := ha.pseudoCoreIndex_eq_posDrazinIndex
  have hd_spec := ha.isDrazinInvertible.isDrazinInverseOf_posDrazinIndex
  have hax_pow : a * x = a ^ m * x ^ m := (pow_mul_pow_eq_mul_of_mul_sq hpc.2.2.1 hm).symm
  have hapi_ax : drazinSpectralIdempotent a * (a * x) = 0 := by
    have hpow_d : drazinSpectralIdempotent a * a ^ m = 0 := by
      have hm_pow : a ^ (m + 1) * drazinInverse a = a ^ m := by
        rw [hmeq]
        exact hd_spec.pow_succ_mul_eq_pow le_rfl
      rw [drazinSpectralIdempotent_def, sub_mul, one_mul, mul_assoc,
        (hd_spec.commute.pow_left m).symm.eq, ← mul_assoc, ← pow_succ' a m, hm_pow, sub_self]
    rw [hax_pow, ← mul_assoc, hpow_d, zero_mul]
  have hax_api : (1 - a * x) * (a * drazinInverse a) = 0 := by
    have hm_pow : a * drazinInverse a = a ^ (m + 1) * drazinInverse a ^ (m + 1) :=
      (pow_mul_pow_eq_mul_of_commute_of_mul_self hd_spec.1 hd_spec.2.1 (Nat.succ_pos m)).symm
    have h1ax_pow : (1 - a * x) * a ^ (m + 1) = 0 := by
      rw [sub_mul, one_mul, mul_assoc, hpc.2.1, pow_succ' a m, sub_self]
    rw [hm_pow, ← mul_assoc, h1ax_pow, zero_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [drazinSpectralIdempotent_def, sub_mul, one_mul] at h
    have hb_eq : b = a * drazinInverse a * b := sub_eq_zero.mp h
    calc (1 - a * x) * b = (1 - a * x) * (a * drazinInverse a) * b := by
          conv_lhs => rw [hb_eq]
          noncomm_ring
      _ = 0 := by rw [hax_api, zero_mul]
  · rw [sub_mul, one_mul] at h
    have hb_eq : b = (a * x) * b := sub_eq_zero.mp h
    calc drazinSpectralIdempotent a * b = drazinSpectralIdempotent a * (a * x) * b := by
          conv_lhs => rw [hb_eq]
          noncomm_ring
      _ = 0 := by rw [hapi_ax, zero_mul]

end KeyLemmas

end Papers.arxiv_2209_10124
