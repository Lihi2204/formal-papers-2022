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

public import Mathlib.Algebra.BigOperators.Intervals
public import Papers.arxiv_2209_10124.CornerCalculus

import Mathlib.Tactic.NoncommRing
import Papers.arxiv_2209_10124.Basic
import Papers.arxiv_2209_10124.KeyLemmas

/-!
# Peirce Upper-Triangular Core and Pseudo-Core Inverses (Lemma 2.5(2))

Lean 4 formalization under standard Lean axioms of Xu's Peirce upper-triangular core-inverse
criterion (`[XS, Thm 2.5]`) and Lemma 2.5(2) of Huanyin Chen and Marjan Sheibani, *Pseudo core
invertibility in Banach \*-algebras and its applications* (`arXiv:2209.10124v1`,
`main.tex`), proved across arbitrary unital `StarRing`s.

## Main declarations

- `Papers.arxiv_2209_10124.peirce_split_of_lower_zero`: Peirce splitting
  `x = (compress hp x).val + p * x * (1 - p) + (compress hp.one_sub x).val` when
  `(1 - p) * x * p = 0`.
- `Papers.arxiv_2209_10124.isCoreInvertible_peirce_upper_iff`: Peirce upper-triangular
  core-invertibility criterion (`[XS, Thm 2.5]`).
- `Papers.arxiv_2209_10124.isPseudoCoreInvertible_peirce_upper_iff`: Peirce upper-triangular
  pseudo-core invertibility criterion (Lemma 2.5(2)).

## Source correspondence

- `main.tex`:
  - Section 2, Peirce decomposition (lines 99–103): `peirce_split_of_lower_zero`.
  - Section 2, cited `[XS, Thm 2.5]` (lines 148, 156): `isCoreInvertible_peirce_upper_iff`.
  - Section 2, Lemma 2.5(2) (lines 118–124, 169–180): `isPseudoCoreInvertible_peirce_upper_iff`.

## Formalization Notes

None (minor proof typo `i(b)` for `i(d)` on line 150 of `main.tex` does not affect the statements).
-/

public section

namespace Papers.arxiv_2209_10124

open StarRing StarProjectionCorner

section PeirceUpperTriangular

variable {A : Type*} [Ring A] [StarRing A]

/-- Peirce decomposition of `x : A` along a star projection `p` when `(1 - p) * x * p = 0`. -/
theorem peirce_split_of_lower_zero {p x : A} (hp : IsStarProjection p)
    (hx : (1 - p) * x * p = 0) :
    x = (compress hp x).val + p * x * (1 - p) + (compress hp.one_sub x).val := by
  simp only [val_compress]
  calc x = (p + (1 - p)) * x * (p + (1 - p)) := by simp
    _ = p * x * p + p * x * (1 - p) + (1 - p) * x * p + (1 - p) * x * (1 - p) := by
        noncomm_ring
    _ = p * x * p + p * x * (1 - p) + (1 - p) * x * (1 - p) := by rw [hx, add_zero]

omit [StarRing A] in
private lemma peirce_lower_mul {p y z : A} (hy : (1 - p) * y * p = 0)
    (hz : (1 - p) * z * p = 0) : (1 - p) * (y * z) * p = 0 := by
  calc (1 - p) * (y * z) * p
      = (1 - p) * y * (p + (1 - p)) * z * p := by simp [mul_assoc]
    _ = ((1 - p) * y * p) * z * p + (1 - p) * y * ((1 - p) * z * p) := by noncomm_ring
    _ = 0 := by rw [hy, hz, zero_mul, zero_mul, mul_zero, add_zero]

omit [StarRing A] in
private lemma peirce_lower_pow {p y : A} (hy : (1 - p) * y * p = 0) :
    ∀ {n : ℕ}, 1 ≤ n → (1 - p) * y ^ n * p = 0
  | 0, hn => absurd hn (by decide)
  | 1, _ => by simpa only [pow_one] using hy
  | k + 2, _ => by
    rw [pow_succ y (k + 1)]
    exact peirce_lower_mul (peirce_lower_pow hy (Nat.succ_pos k)) hy

omit [StarRing A] in
private lemma peirce_sum_absorb {p a b d : A} (hap : p * a = a) (hbp : p * b = b)
    (hbq : b * (1 - p) = b) (hqd : d * (1 - p) = d) (k : ℕ) :
    p * (∑ i ∈ Finset.Icc 1 k, a ^ (i - 1) * b * d ^ (k - i)) =
        ∑ i ∈ Finset.Icc 1 k, a ^ (i - 1) * b * d ^ (k - i) ∧
      (∑ i ∈ Finset.Icc 1 k, a ^ (i - 1) * b * d ^ (k - i)) * (1 - p) =
        ∑ i ∈ Finset.Icc 1 k, a ^ (i - 1) * b * d ^ (k - i) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rcases i with _ | _ | j'
    · omega
    · simp [← mul_assoc, hbp]
    · rw [Nat.add_sub_cancel, pow_succ' a j', ← mul_assoc, ← mul_assoc, ← mul_assoc, hap]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    by_cases heq : i = k
    · subst heq; simp [mul_assoc, hbq]
    · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - i ≠ 0)
      rw [hr, pow_succ d r, ← mul_assoc, mul_assoc (a ^ (i - 1) * b * d ^ r) d (1 - p), hqd]

omit [StarRing A] in
private lemma peirce_sum_succ (a b d : A) (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 (n + 1), a ^ (i - 1) * b * d ^ (n + 1 - i)) =
      (∑ i ∈ Finset.Icc 1 n, a ^ (i - 1) * b * d ^ (n - i)) * d + a ^ n * b := by
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ, mul_assoc (a ^ (i - 1) * b)]

omit [StarRing A] in
private lemma peirce_pow_formula {p a b d : A} (he : IsIdempotentElem p)
    (hap : p * a = a) (hpa : a * p = a) (hbp : p * b = b) (hbq : b * (1 - p) = b)
    (hdq : (1 - p) * d = d) (hqd : d * (1 - p) = d) :
    ∀ {m : ℕ}, 1 ≤ m →
      (a + b + d) ^ m =
        a ^ m + (∑ i ∈ Finset.Icc 1 m, a ^ (i - 1) * b * d ^ (m - i)) + d ^ m
  | 0, hm => absurd hm (by decide)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := peirce_pow_formula he hap hpa hbp hbq hdq hqd (Nat.succ_pos k)
    let S := ∑ i ∈ Finset.Icc 1 (k + 1), a ^ (i - 1) * b * d ^ ((k + 1) - i)
    have hSq : S * (1 - p) = S := (peirce_sum_absorb hap hbp hbq hqd (k + 1)).2
    have hda : d * a = 0 := by
      rw [← hqd, ← hap, mul_assoc d (1 - p), ← mul_assoc (1 - p) p, he.one_sub_mul_self,
        zero_mul, mul_zero]
    have hdb : d * b = 0 := by
      rw [← hqd, ← hbp, mul_assoc d (1 - p), ← mul_assoc (1 - p) p, he.one_sub_mul_self,
        zero_mul, mul_zero]
    have had : a * d = 0 := by
      rw [← hpa, ← hdq, mul_assoc a p, ← mul_assoc p (1 - p), he.mul_one_sub_self,
        zero_mul, mul_zero]
    have hSa : S * a = 0 := by
      rw [← hSq, ← hap, mul_assoc S (1 - p), ← mul_assoc (1 - p) p, he.one_sub_mul_self,
        zero_mul, mul_zero]
    have hSb : S * b = 0 := by
      rw [← hSq, ← hbp, mul_assoc S (1 - p), ← mul_assoc (1 - p) p, he.one_sub_mul_self,
        zero_mul, mul_zero]
    have hdm_a : d ^ (k + 1) * a = 0 := by rw [pow_succ d k, mul_assoc, hda, mul_zero]
    have hdm_b : d ^ (k + 1) * b = 0 := by rw [pow_succ d k, mul_assoc, hdb, mul_zero]
    have ham_d : a ^ (k + 1) * d = 0 := by rw [pow_succ a k, mul_assoc, had, mul_zero]
    calc (a + b + d) ^ (k + 2)
        = (a ^ (k + 1) + S + d ^ (k + 1)) * (a + b + d) := by rw [pow_succ, ih]
      _ = a ^ (k + 1) * a + (S * d + a ^ (k + 1) * b) + d ^ (k + 1) * d := by
          rw [add_mul, add_mul, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add,
            ham_d, hSa, hSb, hdm_a, hdm_b]
          simp only [add_zero, zero_add]; abel
      _ = a ^ (k + 2) + (∑ i ∈ Finset.Icc 1 (k + 2), a ^ (i - 1) * b * d ^ ((k + 2) - i)) +
            d ^ (k + 2) := by
          rw [← pow_succ a (k + 1), ← pow_succ d (k + 1), peirce_sum_succ a b d (k + 1)]

private lemma peirce_upper_compress_mul {p : A} (hp : IsStarProjection p) {x z : A}
    (hz : (1 - p) * z * p = 0) :
    compress hp (x * z) = compress hp x * compress hp z := by
  apply val_injective
  rw [val_mul, val_compress, val_compress, val_compress]
  calc p * (x * z) * p = p * x * (p + (1 - p)) * z * p := by simp [mul_assoc]
    _ = p * x * (p * p) * z * p + p * x * ((1 - p) * z * p) := by
        rw [hp.isIdempotentElem.eq]; noncomm_ring
    _ = (p * x * p) * (p * z * p) := by rw [hz, mul_zero, add_zero]; noncomm_ring

private lemma peirce_upper_one_sub_compress_mul {p : A} (hp : IsStarProjection p) {x z : A}
    (hx : (1 - p) * x * p = 0) :
    compress hp.one_sub (x * z) = compress hp.one_sub x * compress hp.one_sub z := by
  apply val_injective
  rw [val_mul, val_compress, val_compress, val_compress]
  calc (1 - p) * (x * z) * (1 - p) = (1 - p) * x * (p + (1 - p)) * z * (1 - p) := by
        simp [mul_assoc]
    _ = ((1 - p) * x * p) * z * (1 - p) +
          (1 - p) * x * ((1 - p) * (1 - p)) * z * (1 - p) := by
        rw [hp.one_sub.isIdempotentElem.eq]; noncomm_ring
    _ = ((1 - p) * x * (1 - p)) * ((1 - p) * z * (1 - p)) := by
        rw [hx, zero_mul, zero_mul, zero_add]; noncomm_ring

private lemma peirce_upper_offDiag_mul {p : A} (hp : IsStarProjection p) (x z : A) :
    p * (x * z) * (1 - p) =
      (compress hp x).val * (p * z * (1 - p)) +
        (p * x * (1 - p)) * (compress hp.one_sub z).val := by
  rw [val_compress, val_compress]
  calc p * (x * z) * (1 - p) = p * x * (p + (1 - p)) * z * (1 - p) := by simp [mul_assoc]
    _ = p * x * (p * p) * z * (1 - p) +
          p * x * ((1 - p) * (1 - p)) * z * (1 - p) := by
        rw [hp.isIdempotentElem.eq, hp.one_sub.isIdempotentElem.eq]; noncomm_ring
    _ = (p * x * p) * (p * z * (1 - p)) + (p * x * (1 - p)) * ((1 - p) * z * (1 - p)) := by
        noncomm_ring

private lemma peirce_upper_elem_pieces {p : A} (hp : IsStarProjection p)
    (u : StarProjectionCorner hp) (w : StarProjectionCorner hp.one_sub) {v : A}
    (hvp : p * v = v) (hvq : v * (1 - p) = v) :
    let y := u.val + v + w.val
    (1 - p) * y * p = 0 ∧ compress hp y = u ∧ compress hp.one_sub y = w ∧
      p * y * (1 - p) = v := by
  intro y
  have hpq : p * (1 - p) = 0 := hp.isIdempotentElem.mul_one_sub_self
  have hqp : (1 - p) * p = 0 := hp.isIdempotentElem.one_sub_mul_self
  have hqa : (1 - p) * u.val = 0 := by rw [← u.mul_val, ← mul_assoc, hqp, zero_mul]
  have hqv : (1 - p) * v = 0 := by rw [← hvp, ← mul_assoc, hqp, zero_mul]
  have hwp : w.val * p = 0 := by rw [← w.val_mul_proj, mul_assoc, hqp, mul_zero]
  have hpw : p * w.val = 0 := by rw [← w.mul_val, ← mul_assoc, hpq, zero_mul]
  have huq : u.val * (1 - p) = 0 := by rw [← u.val_mul_proj, mul_assoc, hpq, mul_zero]
  have hvp_r : v * p = 0 := by rw [← hvq, mul_assoc, hqp, mul_zero]
  refine ⟨?_, val_injective ?_, val_injective ?_, ?_⟩
  · rw [mul_add, mul_add, add_mul, add_mul, hqa, hqv, zero_mul, w.mul_val, hwp,
      add_zero, add_zero]
  · rw [val_compress, mul_add, mul_add, add_mul, add_mul, u.mul_val, u.val_mul_proj, hvp,
      hvp_r, hpw, zero_mul, add_zero, add_zero]
  · rw [val_compress, mul_add, mul_add, add_mul, add_mul, hqa, hqv, zero_mul,
      w.mul_val, w.val_mul_proj, zero_add, zero_add]
  · rw [mul_add, mul_add, add_mul, add_mul, u.mul_val, huq, hvp, hvq, hpw, zero_mul,
      zero_add, add_zero]

private lemma peirce_coreInverse_block_top {p x y : A} (hp : IsStarProjection p)
    (hx_tri : (1 - p) * x * p = 0) (hy_tri : (1 - p) * y * p = 0)
    (hcore : IsCoreInverseOf x y) :
    IsCoreInverseOf (compress hp x) (compress hp y) := by
  obtain ⟨_, _, hxy_sa, hyx2, hxy2⟩ := hcore.isCoreInvertible.coreInverse_eqs
  rw [← hcore.eq_coreInverse] at hxy_sa hyx2 hxy2
  have h11 : (compress hp x * compress hp y).val = p * (x * y) * p := by
    rw [← peirce_upper_compress_mul hp hy_tri, val_compress]
  have hx2_tri : (1 - p) * x ^ 2 * p = 0 := by rw [sq]; exact peirce_lower_mul hx_tri hx_tri
  have hy2_tri : (1 - p) * y ^ 2 * p = 0 := by rw [sq]; exact peirce_lower_mul hy_tri hy_tri
  rw [isCoreInverseOf_iff_three_eqs]
  refine ⟨?_, ?_, ?_⟩
  · apply val_injective
    rw [val_star, h11]
    calc star (p * (x * y) * p) = star p * star (x * y) * star p := by
          simp only [star_mul, mul_assoc]
      _ = p * (x * y) * p := by rw [hp.isSelfAdjoint.star_eq, hxy_sa]
  · calc compress hp y * (compress hp x) ^ 2
        = compress hp y * compress hp (x ^ 2) := by
          rw [sq, sq, peirce_upper_compress_mul hp hx_tri]
      _ = compress hp (y * x ^ 2) := (peirce_upper_compress_mul hp hx2_tri).symm
      _ = compress hp x := by rw [hyx2]
  · calc compress hp x * (compress hp y) ^ 2
        = compress hp x * compress hp (y ^ 2) := by
          rw [sq, sq, peirce_upper_compress_mul hp hy_tri]
      _ = compress hp (x * y ^ 2) := (peirce_upper_compress_mul hp hy2_tri).symm
      _ = compress hp y := by rw [hxy2]

private lemma peirce_coreInverse_block_bot {p x y : A} (hp : IsStarProjection p)
    (hx_tri : (1 - p) * x * p = 0) (hy_tri : (1 - p) * y * p = 0)
    (hcore : IsCoreInverseOf x y) :
    IsCoreInverseOf (compress hp.one_sub x) (compress hp.one_sub y) := by
  obtain ⟨_, _, hxy_sa, hyx2, hxy2⟩ := hcore.isCoreInvertible.coreInverse_eqs
  rw [← hcore.eq_coreInverse] at hxy_sa hyx2 hxy2
  have h22 : (compress hp.one_sub x * compress hp.one_sub y).val =
      (1 - p) * (x * y) * (1 - p) := by
    rw [← peirce_upper_one_sub_compress_mul hp hx_tri, val_compress]
  rw [isCoreInverseOf_iff_three_eqs]
  refine ⟨?_, ?_, ?_⟩
  · apply val_injective
    rw [val_star, h22]
    calc star ((1 - p) * (x * y) * (1 - p))
          = star (1 - p) * star (x * y) * star (1 - p) := by simp only [star_mul, mul_assoc]
      _ = (1 - p) * (x * y) * (1 - p) := by rw [hp.one_sub.isSelfAdjoint.star_eq, hxy_sa]
  · calc compress hp.one_sub y * (compress hp.one_sub x) ^ 2
        = compress hp.one_sub y * compress hp.one_sub (x ^ 2) := by
          rw [sq, sq, peirce_upper_one_sub_compress_mul hp hx_tri]
      _ = compress hp.one_sub (y * x ^ 2) := (peirce_upper_one_sub_compress_mul hp hy_tri).symm
      _ = compress hp.one_sub x := by rw [hyx2]
  · calc compress hp.one_sub x * (compress hp.one_sub y) ^ 2
        = compress hp.one_sub x * compress hp.one_sub (y ^ 2) := by
          rw [sq, sq, peirce_upper_one_sub_compress_mul hp hy_tri]
      _ = compress hp.one_sub (x * y ^ 2) := (peirce_upper_one_sub_compress_mul hp hx_tri).symm
      _ = compress hp.one_sub y := by rw [hxy2]

private lemma peirce_coreInverse_offDiag_sum_zero {p x : A} (hp : IsStarProjection p)
    (hx_tri : (1 - p) * x * p = 0) (hx_core : IsCoreInvertible x)
    (hy_tri : (1 - p) * coreInverse x * p = 0) :
    (compress hp x).val * (p * coreInverse x * (1 - p)) +
      (p * x * (1 - p)) * (compress hp.one_sub (coreInverse x)).val = 0 := by
  obtain ⟨_, _, hxy_sa, _, _⟩ := hx_core.coreInverse_eqs
  have h21 : (1 - p) * (x * coreInverse x) * p = 0 := peirce_lower_mul hx_tri hy_tri
  have h0 : p * (x * coreInverse x) * (1 - p) = 0 := by
    calc p * (x * coreInverse x) * (1 - p)
          = p * star (x * coreInverse x) * (1 - p) := by rw [hxy_sa]
      _ = star ((1 - p) * (x * coreInverse x) * p) := by
          simp only [star_mul, hp.isSelfAdjoint.star_eq, hp.one_sub.isSelfAdjoint.star_eq,
            mul_assoc]
      _ = 0 := by rw [h21, star_zero]
  rw [← peirce_upper_offDiag_mul hp, h0]

private lemma isCoreInvertible_peirce_upper_mp {p x : A} (hp : IsStarProjection p)
    (hx_tri : (1 - p) * x * p = 0) (hx_core : IsCoreInvertible x)
    (hy_tri : (1 - p) * coreInverse x * p = 0) :
    IsCoreInvertible (compress hp x) ∧ IsCoreInvertible (compress hp.one_sub x) ∧
      drazinSpectralIdempotent (compress hp x).val * (p * x * (1 - p)) = 0 := by
  obtain ⟨_, _, _, hyx2, hxy2⟩ := hx_core.coreInverse_eqs
  have ha_core_u := peirce_coreInverse_block_top hp hx_tri hy_tri
    hx_core.isCoreInverseOf_coreInverse
  have hd_core_w := peirce_coreInverse_block_bot hp hx_tri hy_tri
    hx_core.isCoreInverseOf_coreInverse
  have h12_zero := peirce_coreInverse_offDiag_sum_zero hp hx_tri hx_core hy_tri
  let y := coreInverse x
  let a := compress hp x
  let d := compress hp.one_sub x
  let b := p * x * (1 - p)
  let u := compress hp y
  let w := compress hp.one_sub y
  let v := p * y * (1 - p)
  have hb_eq : b = u.val * (a.val * b + b * d.val) + v * d.val ^ 2 := by
    have hx2_12 : p * x ^ 2 * (1 - p) = a.val * b + b * d.val := by
      rw [sq]; exact peirce_upper_offDiag_mul hp x x
    have hd2 : (compress hp.one_sub (x ^ 2)).val = d.val ^ 2 := by
      rw [sq, peirce_upper_one_sub_compress_mul hp hx_tri, val_mul, sq]
    calc b = p * (y * x ^ 2) * (1 - p) := by rw [hyx2]
      _ = u.val * (p * x ^ 2 * (1 - p)) + v * (compress hp.one_sub (x ^ 2)).val :=
          peirce_upper_offDiag_mul hp y (x ^ 2)
      _ = u.val * (a.val * b + b * d.val) + v * d.val ^ 2 := by rw [hx2_12, hd2]
  have hv_eq : v = a.val * (u.val * v + v * w.val) + b * w.val ^ 2 := by
    have hy2_12 : p * y ^ 2 * (1 - p) = u.val * v + v * w.val := by
      rw [sq]; exact peirce_upper_offDiag_mul hp y y
    have hw2 : (compress hp.one_sub (y ^ 2)).val = w.val ^ 2 := by
      rw [sq, peirce_upper_one_sub_compress_mul hp hy_tri, val_mul, sq]
    calc v = p * (x * y ^ 2) * (1 - p) := by rw [hxy2]
      _ = a.val * (p * y ^ 2 * (1 - p)) + b * (compress hp.one_sub (y ^ 2)).val :=
          peirce_upper_offDiag_mul hp x (y ^ 2)
      _ = a.val * (u.val * v + v * w.val) + b * w.val ^ 2 := by rw [hy2_12, hw2]
  have h1au_b : (1 - a.val * u.val) * b = 0 := by
    have hv_au : a.val * u.val * v = v := by
      have hbw2 : a.val * (v * w.val) + b * w.val ^ 2 = 0 := by
        calc a.val * (v * w.val) + b * w.val ^ 2 = (a.val * v + b * w.val) * w.val := by
              rw [sq]; noncomm_ring
          _ = 0 := by rw [h12_zero, zero_mul]
      calc a.val * u.val * v = a.val * (u.val * v) := mul_assoc _ _ _
        _ = a.val * (u.val * v + v * w.val) + b * w.val ^ 2 := by
            rw [mul_add, add_assoc, hbw2, add_zero]
        _ = v := hv_eq.symm
    have h1u : (1 - a.val * u.val) * u.val = 0 := by
      have hcu_corner : a * u ^ 2 = u := ha_core_u.2.2.2.2
      have hcu : a.val * u.val ^ 2 = u.val := by
        simpa only [sq, val_mul] using congrArg val hcu_corner
      rw [sub_mul, one_mul, mul_assoc, ← sq, hcu, sub_self]
    have h1v : (1 - a.val * u.val) * v = 0 := by rw [sub_mul, one_mul, hv_au, sub_self]
    calc (1 - a.val * u.val) * b
        = (1 - a.val * u.val) * (u.val * (a.val * b + b * d.val) + v * d.val ^ 2) := by
          conv_lhs => rw [hb_eq]
      _ = ((1 - a.val * u.val) * u.val) * (a.val * b + b * d.val) +
            ((1 - a.val * u.val) * v) * d.val ^ 2 := by noncomm_ring
      _ = 0 := by rw [h1u, h1v, zero_mul, zero_mul, add_zero]
  have ha_pc : IsPseudoCoreInvertible a.val :=
    (isPseudoCoreInvertible_corner_iff hp a).mp
      ⟨u, 1, isCoreInverseOf_iff_isPseudoCoreInverseOf_one.mp ha_core_u⟩
  have ha_u_pc : (compress hp y).val = pseudoCoreInverse (compress hp x).val := by
    rw [ha_core_u.eq_coreInverse, ha_core_u.isCoreInvertible.coreInverse_eq_pseudoCoreInverse,
      val_pseudoCoreInverse_corner hp (compress hp x)]
  refine ⟨ha_core_u.isCoreInvertible, hd_core_w.isCoreInvertible, ?_⟩
  exact (drazinSpectralIdempotent_mul_eq_zero_iff ha_pc).mpr (by rw [← ha_u_pc]; exact h1au_b)

private lemma isCoreInvertible_peirce_upper_mpr {p x : A} (hp : IsStarProjection p)
    (hx_tri : (1 - p) * x * p = 0)
    (ha_core : IsCoreInvertible (compress hp x))
    (hd_core : IsCoreInvertible (compress hp.one_sub x))
    (hapi_b : drazinSpectralIdempotent (compress hp x).val * (p * x * (1 - p)) = 0) :
    IsCoreInvertible x ∧ (1 - p) * coreInverse x * p = 0 := by
  let a := compress hp x
  let d := compress hp.one_sub x
  let b := p * x * (1 - p)
  obtain ⟨u, hu⟩ := ha_core
  obtain ⟨w, hw⟩ := hd_core
  have ha_pc : IsPseudoCoreInvertible a.val :=
    (isPseudoCoreInvertible_corner_iff hp a).mp
      ⟨u, 1, isCoreInverseOf_iff_isPseudoCoreInverseOf_one.mp hu⟩
  have ha_u_pc : u.val = pseudoCoreInverse a.val := by
    rw [hu.eq_coreInverse, hu.isCoreInvertible.coreInverse_eq_pseudoCoreInverse,
      val_pseudoCoreInverse_corner hp (compress hp x)]
  have h1au_b : (1 - a.val * u.val) * b = 0 := by
    rw [ha_u_pc]; exact (drazinSpectralIdempotent_mul_eq_zero_iff ha_pc).mp hapi_b
  have h1ua_b : (1 - u.val * a.val) * b = 0 := by
    rw [ha_u_pc]
    exact (one_sub_pseudoCoreInverse_mul_eq_zero_iff ha_pc).mpr
      ((drazinSpectralIdempotent_mul_eq_zero_iff ha_pc).mp hapi_b)
  have hau_b : a.val * u.val * b = b := (sub_eq_zero.mp (by simpa [sub_mul] using h1au_b)).symm
  have hua_b : u.val * a.val * b = b := (sub_eq_zero.mp (by simpa [sub_mul] using h1ua_b)).symm
  let v := -(u.val * b * w.val)
  let y := u.val + v + w.val
  have hvp : p * v = v := by
    calc p * (-(u.val * b * w.val)) = -((p * u.val) * b * w.val) := by noncomm_ring
      _ = v := by rw [u.mul_val]
  have hvq : v * (1 - p) = v := by
    calc -(u.val * b * w.val) * (1 - p) = -(u.val * b * (w.val * (1 - p))) := by noncomm_ring
      _ = v := by rw [w.val_mul_proj]
  obtain ⟨hy_tri, hy11, hy22, hy12⟩ := peirce_upper_elem_pieces hp u w hvp hvq
  have hu_eqs := hu.isCoreInvertible.coreInverse_eqs
  have hw_eqs := hw.isCoreInvertible.coreInverse_eqs
  rw [← hu.eq_coreInverse] at hu_eqs
  rw [← hw.eq_coreInverse] at hw_eqs
  have hau_sa : star (compress hp x * u) = compress hp x * u := hu_eqs.2.2.1
  have hdw_sa : star (compress hp.one_sub x * w) = compress hp.one_sub x * w := hw_eqs.2.2.1
  have hua2 : u * compress hp x ^ 2 = compress hp x := hu_eqs.2.2.2.1
  have hau2 : compress hp x * u ^ 2 = u := hu_eqs.2.2.2.2
  have hwd2 : w * compress hp.one_sub x ^ 2 = compress hp.one_sub x := hw_eqs.2.2.2.1
  have hdw2 : compress hp.one_sub x * w ^ 2 = w := hw_eqs.2.2.2.2
  have hau_v : a.val * v + b * w.val = 0 := by
    calc a.val * v + b * w.val = -((a.val * u.val * b) * w.val) + b * w.val := by
          simp only [v, mul_neg]; noncomm_ring
      _ = 0 := by rw [hau_b, neg_add_cancel]
  have hxy_sa : star (x * y) = x * y := by
    have htri : (1 - p) * (x * y) * p = 0 := peirce_lower_mul hx_tri hy_tri
    have hc1 : compress hp (x * y) = a * u := by rw [peirce_upper_compress_mul hp hy_tri, hy11]
    have hc2 : compress hp.one_sub (x * y) = d * w := by
      rw [peirce_upper_one_sub_compress_mul hp hx_tri, hy22]
    have h12 : p * (x * y) * (1 - p) = 0 := by
      rw [peirce_upper_offDiag_mul hp x y, hy22, hy12, hau_v]
    have hsplit : x * y = (a * u).val + (d * w).val := by
      rw [peirce_split_of_lower_zero hp htri, hc1, hc2, h12, add_zero]
    rw [hsplit, StarAddMonoid.star_add, ← val_star, ← val_star, hau_sa, hdw_sa]
  have hyx2_eq : y * x ^ 2 = x := by
    have hx2_tri : (1 - p) * x ^ 2 * p = 0 := by rw [sq]; exact peirce_lower_mul hx_tri hx_tri
    have htri : (1 - p) * (y * x ^ 2) * p = 0 := peirce_lower_mul hy_tri hx2_tri
    have hc1 : compress hp (y * x ^ 2) = a := by
      rw [peirce_upper_compress_mul hp hx2_tri, hy11, sq,
        peirce_upper_compress_mul hp hx_tri, ← sq, hua2]
    have hc2 : compress hp.one_sub (y * x ^ 2) = d := by
      rw [peirce_upper_one_sub_compress_mul hp hy_tri, hy22, sq,
        peirce_upper_one_sub_compress_mul hp hx_tri, ← sq, hwd2]
    have h12 : p * (y * x ^ 2) * (1 - p) = b := by
      have hx2_12 : p * x ^ 2 * (1 - p) = a.val * b + b * d.val := by
        rw [sq]; exact peirce_upper_offDiag_mul hp x x
      have hx2_22 : (compress hp.one_sub (x ^ 2)).val = d.val ^ 2 := by
        rw [sq, peirce_upper_one_sub_compress_mul hp hx_tri, val_mul, sq]
      have hvd2 : v * d.val ^ 2 = -(u.val * b * d.val) := by
        calc v * d.val ^ 2 = -(u.val * b * (w.val * d.val ^ 2)) := by
              simp only [v]; noncomm_ring
          _ = -(u.val * b * d.val) := by
              rw [← val_pow d (by decide : 1 ≤ 2), ← val_mul]
              dsimp only [d]; rw [hwd2]
      rw [peirce_upper_offDiag_mul hp y (x ^ 2), hy11, hy12, hx2_12, hx2_22,
        mul_add, ← mul_assoc u.val a.val b, hua_b, hvd2]
      noncomm_ring
    rw [peirce_split_of_lower_zero hp htri, hc1, hc2, h12, ← peirce_split_of_lower_zero hp hx_tri]
  have hxy2_eq : x * y ^ 2 = y := by
    have hy2_tri : (1 - p) * y ^ 2 * p = 0 := by rw [sq]; exact peirce_lower_mul hy_tri hy_tri
    have htri : (1 - p) * (x * y ^ 2) * p = 0 := peirce_lower_mul hx_tri hy2_tri
    have hc1 : compress hp (x * y ^ 2) = u := by
      rw [peirce_upper_compress_mul hp hy2_tri, sq, peirce_upper_compress_mul hp hy_tri,
        hy11, ← sq, hau2]
    have hc2 : compress hp.one_sub (x * y ^ 2) = w := by
      rw [peirce_upper_one_sub_compress_mul hp hx_tri, sq,
        peirce_upper_one_sub_compress_mul hp hy_tri, hy22, ← sq, hdw2]
    have h12 : p * (x * y ^ 2) * (1 - p) = v := by
      have hy2_12 : p * y ^ 2 * (1 - p) = u.val * v + v * w.val := by
        rw [sq, peirce_upper_offDiag_mul hp y y, hy11, hy22, hy12]
      have hy2_22 : (compress hp.one_sub (y ^ 2)).val = w.val ^ 2 := by
        rw [sq, peirce_upper_one_sub_compress_mul hp hy_tri, hy22, val_mul, sq]
      rw [peirce_upper_offDiag_mul hp x (y ^ 2), hy2_12, hy2_22]
      calc a.val * (u.val * v + v * w.val) + b * w.val ^ 2
          = a.val * u.val * v + (a.val * v + b * w.val) * w.val := by rw [sq]; noncomm_ring
        _ = a.val * u.val * (-(u.val * b * w.val)) := by rw [hau_v, zero_mul, add_zero]
        _ = -((a * u ^ 2).val * b * w.val) := by
            rw [val_mul, val_pow u (by decide : 1 ≤ 2), sq]
            simp only [mul_neg]; noncomm_ring
        _ = v := by dsimp only [a]; rw [hau2]
    rw [peirce_split_of_lower_zero hp htri, hc1, hc2, h12]
  have hy_core : IsCoreInverseOf x y :=
    isCoreInverseOf_iff_three_eqs.mpr ⟨hxy_sa, hyx2_eq, hxy2_eq⟩
  exact ⟨hy_core.isCoreInvertible, hy_core.eq_coreInverse ▸ hy_tri⟩

/-- Peirce upper-triangular core-invertibility criterion: for a star projection `p` and `x : A`
with `(1 - p) * x * p = 0`, `x` is core invertible with `(1 - p) * coreInverse x * p = 0` if and
only if `compress hp x` and `compress hp.one_sub x` are core invertible in their respective
corners and `drazinSpectralIdempotent (compress hp x).val * (p * x * (1 - p)) = 0`. -/
theorem isCoreInvertible_peirce_upper_iff {p x : A} (hp : IsStarProjection p)
    (hx_tri : (1 - p) * x * p = 0) :
    (IsCoreInvertible x ∧ (1 - p) * coreInverse x * p = 0) ↔
      (IsCoreInvertible (compress hp x) ∧
        IsCoreInvertible (compress hp.one_sub x) ∧
        drazinSpectralIdempotent (compress hp x).val * (p * x * (1 - p)) = 0) :=
  ⟨fun ⟨hx_core, hy_tri⟩ ↦ isCoreInvertible_peirce_upper_mp hp hx_tri hx_core hy_tri,
    fun ⟨ha_core, hd_core, hapi_b⟩ ↦
      isCoreInvertible_peirce_upper_mpr hp hx_tri ha_core hd_core hapi_b⟩

private lemma peirce_pow_compress {p x : A} (hp : IsStarProjection p)
    (hx_tri : (1 - p) * x * p = 0) :
    ∀ {k : ℕ}, 1 ≤ k →
      (1 - p) * x ^ k * p = 0 ∧
      compress hp (x ^ k) = (compress hp x) ^ k ∧
      compress hp.one_sub (x ^ k) = (compress hp.one_sub x) ^ k ∧
      p * x ^ k * (1 - p) =
        ∑ i ∈ Finset.Icc 1 k,
          (compress hp x).val ^ (i - 1) * (p * x * (1 - p)) *
            (compress hp.one_sub x).val ^ (k - i) := by
  intro k hk
  have he := hp.isIdempotentElem
  have hq := hp.one_sub.isIdempotentElem
  set a := compress hp x
  set d := compress hp.one_sub x
  set b := p * x * (1 - p)
  have hap : p * a.val = a.val := a.mul_val
  have hpa : a.val * p = a.val := a.val_mul_proj
  have hbp : p * b = b := by simp [b, ← mul_assoc, he.eq]
  have hbq : b * (1 - p) = b := by simp [b, mul_assoc, hq.eq]
  have hdq : (1 - p) * d.val = d.val := d.mul_val
  have hqd : d.val * (1 - p) = d.val := d.val_mul_proj
  have hpow := peirce_pow_formula he hap hpa hbp hbq hdq hqd hk
  rw [← peirce_split_of_lower_zero hp hx_tri] at hpow
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  let S := ∑ i ∈ Finset.Icc 1 (r + 1), a.val ^ (i - 1) * b * d.val ^ (r + 1 - i)
  have hSp : p * S = S := (peirce_sum_absorb hap hbp hbq hqd (r + 1)).1
  have hSq : S * (1 - p) = S := (peirce_sum_absorb hap hbp hbq hqd (r + 1)).2
  have hpq : p * (1 - p) = 0 := he.mul_one_sub_self
  have hqp : (1 - p) * p = 0 := he.one_sub_mul_self
  have hqa_k : (1 - p) * a.val ^ (r + 1) = 0 := by
    rw [pow_succ' a.val r, ← mul_assoc, ← hap, ← mul_assoc (1 - p) p, hqp, zero_mul, zero_mul]
  have ha_kq : a.val ^ (r + 1) * (1 - p) = 0 := by
    rw [pow_succ a.val r, mul_assoc, ← hpa, mul_assoc a.val p (1 - p), hpq, mul_zero, mul_zero]
  have hpd_k : p * d.val ^ (r + 1) = 0 := by
    rw [pow_succ' d.val r, ← mul_assoc, ← hdq, ← mul_assoc p (1 - p), hpq, zero_mul, zero_mul]
  have hd_kp : d.val ^ (r + 1) * p = 0 := by
    rw [pow_succ d.val r, mul_assoc, ← hqd, mul_assoc d.val (1 - p) p, hqp, mul_zero, mul_zero]
  have hqS : (1 - p) * S = 0 := by rw [← hSp, ← mul_assoc, hqp, zero_mul]
  have hSp_r : S * p = 0 := by rw [← hSq, mul_assoc, hqp, mul_zero]
  have hpa_k : p * a.val ^ (r + 1) * p = a.val ^ (r + 1) := by
    rw [pow_succ' a.val r, ← mul_assoc p a.val, hap, ← pow_succ', pow_succ, mul_assoc, hpa,
      ← pow_succ]
  have hqd_k : (1 - p) * d.val ^ (r + 1) * (1 - p) = d.val ^ (r + 1) := by
    rw [pow_succ' d.val r, ← mul_assoc (1 - p) d.val, hdq, ← pow_succ', pow_succ, mul_assoc, hqd,
      ← pow_succ]
  refine ⟨?_, val_injective ?_, val_injective ?_, ?_⟩
  · rw [hpow, mul_add, mul_add, add_mul, add_mul, hqa_k, hqS, mul_assoc (1 - p), hd_kp]; simp
  · rw [val_compress, val_pow a hk, hpow, mul_add, mul_add, add_mul, add_mul, hpa_k, hSp, hSp_r,
      hpd_k]; simp
  · rw [val_compress, val_pow d hk, hpow, mul_add, mul_add, add_mul, add_mul, hqa_k, hqS, hqd_k]
    simp
  · rw [hpow, mul_add, mul_add, add_mul, add_mul, mul_assoc p (a.val ^ (r + 1)), ha_kq, hSp, hSq,
      hpd_k]; simp [S]

omit [StarRing A] in
private lemma peirce_sum_drazinSpectralIdempotent (a b d : A) (m : ℕ) :
    (∑ i ∈ Finset.Icc 1 m, a ^ (i - 1) * drazinSpectralIdempotent a * b * d ^ (m - i)) =
      drazinSpectralIdempotent a * (∑ i ∈ Finset.Icc 1 m, a ^ (i - 1) * b * d ^ (m - i)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomm := (commute_drazinSpectralIdempotent a).pow_left (i - 1)
  calc a ^ (i - 1) * drazinSpectralIdempotent a * b * d ^ (m - i)
      = (drazinSpectralIdempotent a * a ^ (i - 1)) * b * d ^ (m - i) := by rw [← hcomm.eq]
    _ = drazinSpectralIdempotent a * (a ^ (i - 1) * b * d ^ (m - i)) := by noncomm_ring

private lemma drazinSpectralIdempotent_pow_corner {p : A} (hp : IsStarProjection p)
    {a : StarProjectionCorner hp} (ha : IsPseudoCoreInvertible a) {k : ℕ} (hk : 1 ≤ k) :
    drazinSpectralIdempotent (a ^ k).val = drazinSpectralIdempotent a.val := by
  have ha_drz : IsDrazinInvertible a.val :=
    (isDrazinInvertible_corner_iff hp a).mp ha.isDrazinInvertible
  have hdm := ha_drz.isDrazinInverseOf_drazinInverse
  rw [drazinSpectralIdempotent_def, drazinSpectralIdempotent_def, val_pow a hk,
    drazinInverse_pow a.val k, pow_mul_pow_eq_mul_of_commute_of_mul_self hdm.1 hdm.2.1 hk]

private lemma isPseudoCoreInvertible_peirce_upper_mp {p x : A} (hp : IsStarProjection p)
    (hx_tri : (1 - p) * x * p = 0)
    (hx_pc : IsPseudoCoreInvertible x)
    (hy_tri : (1 - p) * pseudoCoreInverse x * p = 0) :
    IsPseudoCoreInvertible (compress hp x) ∧
      IsPseudoCoreInvertible (compress hp.one_sub x) ∧
      ∃ m : ℕ, posDrazinIndex (compress hp x) ≤ m ∧
        ∑ i ∈ Finset.Icc 1 m,
          (compress hp x).val ^ (i - 1) * drazinSpectralIdempotent (compress hp x).val *
            (p * x * (1 - p)) * (compress hp.one_sub x).val ^ (m - i) = 0 := by
  set a := compress hp x
  set d := compress hp.one_sub x
  set m := posDrazinIndex x
  have hm1 : 1 ≤ m := hx_pc.isDrazinInvertible.one_le_posDrazinIndex
  have hm_eq : m = pseudoCoreIndex x := hx_pc.pseudoCoreIndex_eq_posDrazinIndex.symm
  have hcore_xm : IsCoreInvertible (x ^ m) :=
    isCoreInvertible_pow_of_isPseudoCoreInvertible hx_pc (hm_eq ▸ (le_rfl : m ≤ m))
  have hcore_xm_eq : coreInverse (x ^ m) = pseudoCoreInverse x ^ m :=
    (isCoreInverseOf_pow_of_isPseudoCoreInverseOf
      hx_pc.isPseudoCoreInverseOf_pseudoCoreInverse (hm_eq ▸ (le_rfl : m ≤ m))).eq_coreInverse.symm
  have hpow_tri := peirce_pow_compress hp hx_tri hm1
  have hy_pow_tri : (1 - p) * coreInverse (x ^ m) * p = 0 :=
    hcore_xm_eq ▸ peirce_lower_pow hy_tri hm1
  have hcore_blocks := (isCoreInvertible_peirce_upper_iff hp hpow_tri.1).mp ⟨hcore_xm, hy_pow_tri⟩
  rw [hpow_tri.2.1, hpow_tri.2.2.1, hpow_tri.2.2.2] at hcore_blocks
  have ha_pc : IsPseudoCoreInvertible a :=
    isPseudoCoreInvertible_of_isCoreInvertible_pow hm1 hcore_blocks.1
  have hd_pc : IsPseudoCoreInvertible d :=
    isPseudoCoreInvertible_of_isCoreInvertible_pow hm1 hcore_blocks.2.1
  have hpos_le : posDrazinIndex a ≤ m := by
    have hm_d : IsDrazinInverseOf x (drazinInverse x) m :=
      hx_pc.isDrazinInvertible.isDrazinInverseOf_posDrazinIndex
    have hdm_tri : (1 - p) * drazinInverse x * p = 0 := by
      have hd_orig :=
        hx_pc.isPseudoCoreInverseOf_pseudoCoreInverse.isDrazinInverseOf.eq_drazinInverse
      rw [← hd_orig, ← hm_eq]
      exact peirce_lower_mul (peirce_lower_pow hy_tri (Nat.succ_pos m)) hpow_tri.1
    set dz := compress hp (drazinInverse x)
    have hcomm_dz : Commute a dz := by
      simpa only [Commute, SemiconjBy, peirce_upper_compress_mul hp hdm_tri,
        peirce_upper_compress_mul hp hx_tri] using congrArg (compress hp) hm_d.commute.eq
    have hdz_mul_self : dz * a * dz = dz := by
      rw [← peirce_upper_compress_mul hp hx_tri, ← peirce_upper_compress_mul hp hdm_tri,
        hm_d.mul_self]
    have hdz_pow_eq : a ^ m * dz * a = a ^ m := by
      rw [← hpow_tri.2.1, ← peirce_upper_compress_mul hp hdm_tri,
        ← peirce_upper_compress_mul hp hx_tri, hm_d.pow_mul_self]
    exact IsDrazinInverseOf.posDrazinIndex_le hm1 ⟨hcomm_dz, hdz_mul_self, hdz_pow_eq⟩
  refine ⟨ha_pc, hd_pc, m, hpos_le, ?_⟩
  rw [peirce_sum_drazinSpectralIdempotent, ← drazinSpectralIdempotent_pow_corner hp ha_pc hm1]
  exact hcore_blocks.2.2

private lemma isPseudoCoreInvertible_peirce_upper_mpr {p x : A} (hp : IsStarProjection p)
    (hx_tri : (1 - p) * x * p = 0)
    (ha_pc : IsPseudoCoreInvertible (compress hp x))
    (hd_pc : IsPseudoCoreInvertible (compress hp.one_sub x))
    {m : ℕ} (hm_le : posDrazinIndex (compress hp x) ≤ m)
    (hsum_zero : ∑ i ∈ Finset.Icc 1 m,
      (compress hp x).val ^ (i - 1) * drazinSpectralIdempotent (compress hp x).val *
        (p * x * (1 - p)) * (compress hp.one_sub x).val ^ (m - i) = 0) :
    IsPseudoCoreInvertible x ∧ (1 - p) * pseudoCoreInverse x * p = 0 := by
  set a := compress hp x
  set d := compress hp.one_sub x
  set b := p * x * (1 - p)
  set k := max m (posDrazinIndex d)
  have hm1 : 1 ≤ m := le_trans (posDrazinIndex_corner hp a ▸
    ha_pc.isDrazinInvertible.one_le_posDrazinIndex) hm_le
  have hk1 : 1 ≤ k := le_trans hm1 (le_max_left _ _)
  have hka : pseudoCoreIndex a ≤ k :=
    ha_pc.pseudoCoreIndex_eq_posDrazinIndex ▸ le_trans hm_le (le_max_left _ _)
  have hkd : pseudoCoreIndex d ≤ k :=
    hd_pc.pseudoCoreIndex_eq_posDrazinIndex ▸ le_max_right _ _
  have hcore_ak : IsCoreInvertible (a ^ k) :=
    isCoreInvertible_pow_of_isPseudoCoreInvertible ha_pc hka
  have hcore_dk : IsCoreInvertible (d ^ k) :=
    isCoreInvertible_pow_of_isPseudoCoreInvertible hd_pc hkd
  have hpow_tri := peirce_pow_compress hp hx_tri hk1
  have hapi_up : ∀ r : ℕ, m ≤ r →
      drazinSpectralIdempotent a.val *
        (∑ i ∈ Finset.Icc 1 r, a.val ^ (i - 1) * b * d.val ^ (r - i)) = 0 := by
    intro r hmr
    induction r, hmr using Nat.le_induction with
    | base => rwa [← peirce_sum_drazinSpectralIdempotent]
    | succ n hmn ihn =>
      have ha_drz : IsDrazinInvertible a.val :=
        (isDrazinInvertible_corner_iff hp a).mp ha_pc.isDrazinInvertible
      have hna : posDrazinIndex a.val ≤ n := (posDrazinIndex_corner hp a) ▸ le_trans hm_le hmn
      have hpi_an : drazinSpectralIdempotent a.val * a.val ^ n = 0 := by
        have hd_spec := ha_drz.isDrazinInverseOf_posDrazinIndex
        rw [drazinSpectralIdempotent_def, sub_mul, one_mul, mul_assoc,
          (hd_spec.commute.pow_left n).symm.eq, ← mul_assoc, ← pow_succ' a.val n,
          hd_spec.pow_succ_mul_eq_pow hna, sub_self]
      rw [peirce_sum_succ a.val b d.val n, mul_add, ← mul_assoc, ihn, zero_mul, zero_add,
        ← mul_assoc, hpi_an, zero_mul]
  have hapi_bk : drazinSpectralIdempotent (a ^ k).val * (p * x ^ k * (1 - p)) = 0 := by
    rw [hpow_tri.2.2.2, drazinSpectralIdempotent_pow_corner hp ha_pc hk1]
    exact hapi_up k (le_max_left _ _)
  have hcore_xk : IsCoreInvertible (x ^ k) ∧ (1 - p) * coreInverse (x ^ k) * p = 0 :=
    (isCoreInvertible_peirce_upper_iff hp hpow_tri.1).mpr
      ⟨hpow_tri.2.1.symm ▸ hcore_ak, hpow_tri.2.2.1.symm ▸ hcore_dk,
        hpow_tri.2.1.symm ▸ hapi_bk⟩
  have hx_pc : IsPseudoCoreInvertible x :=
    isPseudoCoreInvertible_of_isCoreInvertible_pow hk1 hcore_xk.1
  have hxk_pow_core : pseudoCoreInverse x ^ k = coreInverse (x ^ k) := by
    have hk_pos : posDrazinIndex x ≤ k := by
      obtain ⟨⟨d₁, hd₁⟩, _⟩ :=
        isCoreInvertible_iff_isGroupInvertible_and_isOneThreeInvertible.mp hcore_xk.1
      have hda : IsDrazinInverseOf x (x ^ (k - 1) * d₁) k := by
        rcases k with _ | r
        · simp at hk1
        simp only [Nat.add_sub_cancel]
        have hcy : Commute x d₁ :=
          (hd₁.commute_of_commute ((Commute.refl x).pow_left (r + 1))).symm
        refine isDrazinInverseOf_iff_pow_succ_mul.mpr
          ⟨((Commute.refl x).pow_right r).mul_right hcy, ?_, ?_⟩
        · calc (x ^ r * d₁) * x * (x ^ r * d₁)
              = x ^ r * (d₁ * x ^ (r + 1) * d₁) := by rw [pow_succ' x r]; noncomm_ring
            _ = x ^ r * d₁ := by rw [hd₁.mul_self]
        · calc x ^ (r + 1 + 1) * (x ^ r * d₁)
              = (x ^ (r + 1) * x ^ (r + 1)) * d₁ := by
                rw [← mul_assoc, ← pow_add, ← pow_add,
                  show r + 1 + 1 + r = r + 1 + (r + 1) by omega]
            _ = (x ^ (r + 1)) ^ (1 + 1) * d₁ := by
                rw [← pow_one (x ^ (r + 1)), ← pow_add, pow_one]
            _ = x ^ (r + 1) := by simpa using hd₁.pow_succ_mul_eq_pow le_rfl
      exact hda.posDrazinIndex_le hk1
    rw [← hx_pc.pseudoCoreIndex_eq_posDrazinIndex] at hk_pos
    exact (isCoreInverseOf_pow_of_isPseudoCoreInverseOf
      hx_pc.isPseudoCoreInverseOf_pseudoCoreInverse hk_pos).eq_coreInverse
  have hy_eq_pow : pseudoCoreInverse x = x ^ (k - 1) * coreInverse (x ^ k) := by
    have hpc_x := hx_pc.isPseudoCoreInverseOf_pseudoCoreInverse
    have hpow_succ := pow_mul_pow_succ_eq_of_mul_sq hpc_x.2.2.1 (k - 1)
    rw [Nat.sub_add_cancel hk1, hxk_pow_core] at hpow_succ
    exact hpow_succ.symm
  have hy_tri : (1 - p) * pseudoCoreInverse x * p = 0 := by
    rw [hy_eq_pow]
    rcases k with _ | r
    · simp at hk1
    rcases r with _ | r'
    · simpa using hcore_xk.2
    simp only [Nat.add_sub_cancel]
    exact peirce_lower_mul (peirce_lower_pow hx_tri (Nat.succ_pos r')) hcore_xk.2
  exact ⟨hx_pc, hy_tri⟩

/-- Peirce upper-triangular pseudo-core invertibility criterion: for a star projection `p` and
`x : A` with `(1 - p) * x * p = 0` (`a := compress hp x`, `b := p * x * (1 - p)`,
`d := compress hp.one_sub x`), `x` is pseudo-core invertible with
`(1 - p) * pseudoCoreInverse x * p = 0` if and only if `a` and `d` are pseudo-core invertible in
their respective corners and
`∑ i ∈ Finset.Icc 1 m, a.val ^ (i - 1) * drazinSpectralIdempotent a.val * b * d.val ^ (m - i) = 0`
for some `m ≥ posDrazinIndex a`. -/
theorem isPseudoCoreInvertible_peirce_upper_iff {p x : A} (hp : IsStarProjection p)
    (hx_tri : (1 - p) * x * p = 0) :
    (IsPseudoCoreInvertible x ∧ (1 - p) * pseudoCoreInverse x * p = 0) ↔
      (IsPseudoCoreInvertible (compress hp x) ∧
        IsPseudoCoreInvertible (compress hp.one_sub x) ∧
        ∃ m : ℕ, posDrazinIndex (compress hp x) ≤ m ∧
          ∑ i ∈ Finset.Icc 1 m,
            (compress hp x).val ^ (i - 1) *
              drazinSpectralIdempotent (compress hp x).val *
              (p * x * (1 - p)) *
              (compress hp.one_sub x).val ^ (m - i) = 0) :=
  ⟨fun ⟨hx_pc, hy_tri⟩ ↦ isPseudoCoreInvertible_peirce_upper_mp hp hx_tri hx_pc hy_tri,
    fun ⟨ha_pc, hd_pc, _, hm_le, hsum_zero⟩ ↦
      isPseudoCoreInvertible_peirce_upper_mpr hp hx_tri ha_pc hd_pc hm_le hsum_zero⟩

end PeirceUpperTriangular

end Papers.arxiv_2209_10124
