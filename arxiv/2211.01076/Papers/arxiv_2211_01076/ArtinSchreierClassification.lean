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

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2211_01076.Factorizations

import Papers.arxiv_2211_01076.FermatSupercongruence
import TauCeti.FieldTheory.ArtinSchreier.Basic

/-!
# Artin–Schreier Classification, Sharp `q = p` Converse, and `q > p` Counterexamples

Over finite fields `K`, this module refines and extends the `d = p` case of Example 7.4(0) in
`main.tex` (`arXiv:2211.01076v1`, line 438) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

## Main declarations

1. **General-field Artin–Schreier primes**: `artinSchreier_irreducible_iff_of_field`,
   `artinSchreier_spec_of_field`, `artinSchreier_dvd_carlitzL_pred_add_one_of_field`, and
   `artinSchreier_pow_sub_one_dvd_carlitzL_pred_add_one_of_field`.
2. **Sharp `q = p` converse**:
   `eq_artinSchreier_of_monic_irreducible_natDegree_eq_char_of_card_eq_char` and
   `eq_artinSchreier_of_dvd_carlitzL_pred_sub_C_of_card_eq_char`.
3. **Counterexamples for `q > p`**: `exists_deg_char_specialWilson_not_artinSchreier_card_four`,
   `exists_deg_char_specialWilson_not_artinSchreier_galoisField_two_two`,
   `exists_deg_char_specialWilson_not_artinSchreier_card_nine`, and
   `exists_deg_char_specialWilson_not_artinSchreier_galoisField_three_two`.
4. **Joint non-vacuity benchmark**: `artinSchreierClassification_nonvacuity`.

## Source correspondence

* `main.tex` (`arXiv:2211.01076v1`), Subsection 7.4 Example (0)
  (line 438).

## Formalization notes

The converse asserted in `main.tex:438` holds sharply when `Nat.card K = ringChar K` (`q = p`) and
fails over proper extensions `q = p^r > p` (`GaloisField 2 2` and `GaloisField 3 2`); see
`Papers/arxiv_2211_01076/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2211_01076

open Polynomial

/-! ### 1. Artin–Schreier Primes over Arbitrary Finite Fields -/

section GeneralField

private lemma neg_one_pow_char_sub_one (K : Type*) [Field K] [Finite K] :
    (-1 : K[X]) ^ (ringChar K - 1) = 1 := by
  have hp : (ringChar K).Prime := CharP.char_is_prime K (ringChar K)
  rcases hp.eq_two_or_odd with hp2 | _
  · have _ : CharP K 2 := hp2 ▸ ringChar.charP K
    have h2K : (2 : K) = 0 := by simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero K 2
    have hneg1 : (-1 : K) = 1 := by calc (-1 : K) = 1 - 2 := by ring
      _ = 1 := by rw [h2K, sub_zero]
    rw [hp2, show 2 - 1 = 1 from rfl, pow_one, ← C_1, ← C_neg, hneg1, C_1]
  · exact (hp.even_sub_one (by omega)).neg_one_pow

/-- Over a finite field `K` of characteristic `p = ringChar K`, `X ^ p - X - C m : K[X]` is
irreducible if and only if `∀ w : K, w ^ p - w ≠ m`. -/
theorem artinSchreier_irreducible_iff_of_field {K : Type*} [Field K] [Finite K] (m : K) :
    Irreducible (X ^ ringChar K - X - C m : K[X]) ↔ ∀ w : K, w ^ ringChar K - w ≠ m := by
  have _ : CharP K (ringChar K) := ringChar.charP K
  have _ : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K (ringChar K)⟩
  exact TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C_iff (ringChar K)

/-- Over any finite field `K`, for `m : K` with `∀ w : K, w ^ ringChar K - w ≠ m`,
`X ^ ringChar K - X - C m : K[X]` is monic, irreducible of degree `ringChar K`, and has
formal derivative `-1`. -/
theorem artinSchreier_spec_of_field {K : Type*} [Field K] [Finite K] {m : K}
    (hm : ∀ w : K, w ^ ringChar K - w ≠ m) :
    let ℘ : K[X] := X ^ ringChar K - X - C m
    ℘.Monic ∧ Irreducible ℘ ∧ ℘.natDegree = ringChar K ∧ derivative ℘ = -1 := by
  intro ℘
  set p := ringChar K
  have hp : p.Prime := CharP.char_is_prime K p
  have _ : CharP K p := ringChar.charP K
  have _ : Fact p.Prime := ⟨hp⟩
  have hdeg_lt : (X + C m : K[X]).degree < p := by
    rw [degree_X_add_C]; exact_mod_cast hp.one_lt
  refine ⟨by convert monic_X_pow_sub hdeg_lt using 1; ring,
    TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C p hm,
    by dsimp only [℘]; rw [natDegree_sub_C, natDegree_X_pow_sub_X hp.one_lt], ?_⟩
  dsimp only [℘]
  rw [derivative_sub, derivative_sub, derivative_X_pow, derivative_X, derivative_C,
    CharP.cast_eq_zero K p, C_0, zero_mul, zero_sub, sub_zero]

/-- Over any finite field `K`, for `m : K` with `∀ w : K, w ^ ringChar K - w ≠ m`,
`X ^ ringChar K - X - C m : K[X]` divides `carlitzL K (ringChar K - 1) + 1`. -/
theorem artinSchreier_dvd_carlitzL_pred_add_one_of_field {K : Type*} [Field K] [Finite K]
    {m : K} (hm : ∀ w : K, w ^ ringChar K - w ≠ m) :
    (X ^ ringChar K - X - C m : K[X]) ∣ carlitzL K (ringChar K - 1) + 1 := by
  have hp : (ringChar K).Prime := CharP.char_is_prime K (ringChar K)
  obtain ⟨hmon, hirr, hdeg, hder⟩ := artinSchreier_spec_of_field hm
  have hder' : derivative (X ^ ringChar K - X - C m : K[X]) =
      (-1 : K[X]) ^ (ringChar K - 1) * C (-1 : K) := by
    rw [hder, neg_one_pow_char_sub_one, one_mul, C_neg, C_1]
  have hdvd := ((specialWilson_tfae hp.one_lt (neg_ne_zero.mpr one_ne_zero) hmon hirr hdeg).out
    3 1).mp hder'
  simpa only [C_neg, C_1, sub_neg_eq_add] using hdvd

/-- Over any finite field `K`, for `m : K` with `∀ w : K, w ^ ringChar K - w ≠ m`,
`(X ^ ringChar K - X - C m : K[X]) ^ (ringChar K - 1)` divides
`carlitzL K (ringChar K - 1) + 1`. -/
theorem artinSchreier_pow_sub_one_dvd_carlitzL_pred_add_one_of_field {K : Type*} [Field K]
    [Finite K] {m : K} (hm : ∀ w : K, w ^ ringChar K - w ≠ m) :
    (X ^ ringChar K - X - C m : K[X]) ^ (ringChar K - 1) ∣ carlitzL K (ringChar K - 1) + 1 := by
  have hp : (ringChar K).Prime := CharP.char_is_prime K (ringChar K)
  obtain ⟨hmon, hirr, hdeg, _⟩ := artinSchreier_spec_of_field hm
  have hdvd : (X ^ ringChar K - X - C m : K[X]) ∣ carlitzL K (ringChar K - 1) - C (-1 : K) := by
    simpa only [C_neg, C_1,
      sub_neg_eq_add] using artinSchreier_dvd_carlitzL_pred_add_one_of_field hm
  have hpow :=
    pow_char_sub_one_dvd_carlitzL_sub_C hp.one_lt (neg_ne_zero.mpr one_ne_zero) hmon hirr hdeg hdvd
  rwa [C_neg, C_1, sub_neg_eq_add] at hpow

end GeneralField

/-! ### 2. Sharp `q = p` Converse Classification -/

section ConversePrimeField

/-- Over any finite field `K` of prime cardinality `Nat.card K = ringChar K`, every monic
irreducible `℘ : K[X]` of degree `ringChar K` with `derivative ℘ = C c` (`c ≠ 0`) satisfies
`c = -1`, is an Artin–Schreier polynomial `X ^ ringChar K - X - C m` (`m ≠ 0`), and divides
`carlitzL K (ringChar K - 1) + 1`. -/
theorem eq_artinSchreier_of_monic_irreducible_natDegree_eq_char_of_card_eq_char
    {K : Type*} [Field K] [Finite K] (hcard : Nat.card K = ringChar K)
    {℘ : K[X]} (hmon : ℘.Monic) (hirr : Irreducible ℘) (hdeg : ℘.natDegree = ringChar K)
    {c : K} (hc : c ≠ 0) (hder : derivative ℘ = C c) :
    c = -1 ∧ (∃ m : K, m ≠ 0 ∧ ℘ = X ^ ringChar K - X - C m) ∧
      (℘ ∣ carlitzL K (ringChar K - 1) + 1) := by
  set p := ringChar K
  have hp : p.Prime := CharP.char_is_prime K p
  have _ : CharP K p := ringChar.charP K
  have _ : Fact p.Prime := ⟨hp⟩
  have hpow_char : ∀ x : K, x ^ p = x := fun x ↦ by
    let _ := Fintype.ofFinite K
    simpa only [← Nat.card_eq_fintype_card, hcard] using FiniteField.pow_card x
  obtain ⟨a, ha⟩ := (derivative_eq_C_iff_exists_eq_pow_char_add_C_mul_X ℘ c).mp hder
  have hcx_lt : (C c * X).natDegree < ℘.natDegree := by
    rw [natDegree_C_mul_X c hc, hdeg]; exact hp.one_lt
  have ha_deg : a.natDegree = 1 := by
    have hdeg_ap := congrArg natDegree (eq_sub_of_add_eq ha.symm)
    rw [natDegree_pow, natDegree_sub_eq_left_of_natDegree_lt hcx_lt, hdeg] at hdeg_ap
    exact Nat.eq_of_mul_eq_mul_left hp.pos (hdeg_ap.trans (mul_one p).symm)
  have ha_mon : a.Monic := by
    have hdeg_lt : (C c * X).degree < (a ^ p).degree := degree_lt_degree (by
      rw [natDegree_C_mul_X c hc, natDegree_pow, ha_deg, mul_one]; exact hp.one_lt)
    have hlc := congrArg leadingCoeff ha
    rw [hmon.leadingCoeff, leadingCoeff_add_of_degree_lt' hdeg_lt, leadingCoeff_pow,
      hpow_char] at hlc
    exact hlc.symm
  set m : K := -a.coeff 0
  have ha_eq : a = X - C m := by
    rw [ha_mon.eq_X_add_C ha_deg]; dsimp only [m]; rw [C_neg, sub_neg_eq_add]
  have h℘_form : ℘ = X ^ p + C c * X - C m := by
    rw [ha, ha_eq, sub_pow_char, ← C_pow, hpow_char]; ring
  have hno_root : ∀ x : K, ℘.eval x ≠ 0 := fun x hx ↦ by
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hx
    rcases hirr.isUnit_or_isUnit hq with hu | hu
    · exact absurd (natDegree_eq_zero_of_isUnit hu) (by rw [natDegree_X_sub_C]; exact one_ne_zero)
    · rw [hq, natDegree_mul (X_sub_C_ne_zero x) hu.ne_zero, natDegree_X_sub_C,
        natDegree_eq_zero_of_isUnit hu, add_zero] at hdeg
      exact hp.ne_one hdeg.symm
  have hc_eq : c = -1 := by
    by_contra hc1
    have hc_add : c + 1 ≠ 0 := fun h ↦ hc1 (eq_neg_of_add_eq_zero_left h)
    refine hno_root ((c + 1)⁻¹ * m) ?_
    rw [h℘_form, eval_sub, eval_add, eval_pow, eval_mul, eval_C, eval_X, eval_C, hpow_char]
    calc (c + 1)⁻¹ * m + c * ((c + 1)⁻¹ * m) - m = (c + 1) * ((c + 1)⁻¹ * m) - m := by ring
      _ = 0 := by rw [mul_inv_cancel_left₀ hc_add, sub_self]
  have h℘_as : ℘ = X ^ p - X - C m := by rw [h℘_form, hc_eq, C_neg, C_1]; ring
  have hm : m ≠ 0 := fun hm0 ↦ hno_root 0 (by
    rw [h℘_as, hm0, C_0, sub_zero, eval_sub, eval_pow, eval_X, zero_pow hp.ne_zero, sub_zero])
  exact ⟨hc_eq, ⟨m, hm, h℘_as⟩,
    h℘_as ▸ artinSchreier_dvd_carlitzL_pred_add_one_of_field
      fun w hw ↦ hm (by rw [← hw, hpow_char, sub_self])⟩

/-- Sharp `q = p` converse: over any finite field `K` satisfying `Nat.card K = ringChar K`, every
monic irreducible `℘ : K[X]` of degree `ringChar K` dividing `carlitzL K (ringChar K - 1) - C c`
(`c ≠ 0`) satisfies `c = -1`, `derivative ℘ = -1`, and `℘ = X ^ ringChar K - X - C m` (`m ≠ 0`). -/
theorem eq_artinSchreier_of_dvd_carlitzL_pred_sub_C_of_card_eq_char
    {K : Type*} [Field K] [Finite K] (hcard : Nat.card K = ringChar K)
    {℘ : K[X]} (hmon : ℘.Monic) (hirr : Irreducible ℘) (hdeg : ℘.natDegree = ringChar K)
    {c : K} (hc : c ≠ 0) (hdvd : ℘ ∣ carlitzL K (ringChar K - 1) - C c) :
    c = -1 ∧ derivative ℘ = -1 ∧ ∃ m : K, m ≠ 0 ∧ ℘ = X ^ ringChar K - X - C m := by
  have hp : (ringChar K).Prime := CharP.char_is_prime K (ringChar K)
  have hder : derivative ℘ = C c := by
    have h := ((specialWilson_tfae hp.one_lt hc hmon hirr hdeg).out 1 3).mp hdvd
    rwa [neg_one_pow_char_sub_one, one_mul] at h
  obtain ⟨hc_eq, ⟨m, hm, h℘⟩, -⟩ :=
    eq_artinSchreier_of_monic_irreducible_natDegree_eq_char_of_card_eq_char
      hcard hmon hirr hdeg hc hder
  exact ⟨hc_eq, by rw [hder, hc_eq, C_neg, C_1], m, hm, h℘⟩

end ConversePrimeField

/-! ### 3. Counterexamples for `q > p` (`d = p`, `q = 4` and `q = 9`) -/

section Counterexamples

private lemma ringChar_eq_of_natCard_eq_pow {K : Type*} [Field K] [Finite K] (p k : ℕ)
    (hp : p.Prime) (hcard : Nat.card K = p ^ k) : ringChar K = p := by
  let _ := Fintype.ofFinite K
  obtain ⟨q, _, m, hq, hm⟩ := FiniteField.card' K
  rw [← Nat.card_eq_fintype_card, hcard] at hm
  have hqp : q = p :=
    (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (hm ▸ dvd_pow_self q m.ne_zero))
  subst hqp; exact ringChar.eq K q

private lemma monic_natDegree_X_pow_add_C {K : Type*} [Field K] {d : ℕ} (hd : 2 ≤ d) (a b : K) :
    (X ^ d + C a * X + C b).Monic ∧ (X ^ d + C a * X + C b).natDegree = d := by
  have h1d : 1 < d := Nat.lt_of_lt_of_le (by decide) hd
  have h0d : 0 < d := Nat.lt_of_lt_of_le (by decide) hd
  have htail : (C a * X + C b : K[X]).degree < (X ^ d : K[X]).degree := by
    rw [degree_X_pow]
    exact lt_of_le_of_lt (degree_add_le _ _)
      (max_lt ((degree_C_mul_X_le a).trans_lt (WithBot.coe_lt_coe.mpr h1d))
        (degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr h0d)))
  have heq : (X ^ d + C a * X + C b : K[X]) = X ^ d + (C a * X + C b) := by ring
  rw [heq]
  exact ⟨by rw [Monic, leadingCoeff_add_of_degree_lt' htail, (monic_X_pow d).leadingCoeff],
    by rw [natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt htail), natDegree_X_pow]⟩

private lemma not_dvd_carlitzL_add_one_of_dvd_sub_C {K : Type*} [Field K] {℘ L : K[X]}
    (hirr : Irreducible ℘) {α : K} (h1α : 1 + α ≠ 0) (hdvd : ℘ ∣ L - C α) :
    ¬ (℘ ∣ L + 1) := fun hdvd1 ↦ by
  have hunit : ℘ ∣ C (1 + α) := by
    convert dvd_sub hdvd1 hdvd using 1; rw [map_add, C_1]; ring
  exact hirr.not_isUnit (isUnit_of_dvd_unit hunit (isUnit_C.mpr h1α.isUnit))

/-- Counterexample (`q = 4, p = 2, d = 2`): over any field `K` of cardinality `4`, there exists
`α : K` (`α ≠ 0`, `α ≠ 1`) such that `℘ = X ^ 2 + C α * X + 1` is monic, irreducible, of degree
`2 = ringChar K`, has `derivative ℘ = C α`, divides `carlitzL K 1 - C α`, does not divide
`carlitzL K 1 + 1`, and is not of the Artin–Schreier form `X ^ 2 - X - C m`. -/
theorem exists_deg_char_specialWilson_not_artinSchreier_card_four
    {K : Type*} [Field K] [Finite K] (hcard : Nat.card K = 4) :
    ∃ α : K, α ≠ 0 ∧ α ≠ 1 ∧
      let ℘ : K[X] := X ^ 2 + C α * X + 1
      ℘.Monic ∧ Irreducible ℘ ∧ ℘.natDegree = 2 ∧ 2 = ringChar K ∧
        derivative ℘ = C α ∧ (℘ ∣ carlitzL K 1 - C α) ∧ ¬ (℘ ∣ carlitzL K 1 + 1) ∧
        ∀ m : K, ℘ ≠ X ^ 2 - X - C m := by
  classical
  let _ := Fintype.ofFinite K
  have hchar : ringChar K = 2 := ringChar_eq_of_natCard_eq_pow 2 2 Nat.prime_two hcard
  have _ : CharP K 2 := hchar ▸ ringChar.charP K
  have h2K : (2 : K) = 0 := by simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero K 2
  have hneg1 : (-1 : K) = 1 := by calc (-1 : K) = 1 - 2 := by ring
    _ = 1 := by rw [h2K, sub_zero]
  have hcard_fin : Fintype.card K = 4 := Nat.card_eq_fintype_card.symm.trans hcard
  have hpow4 : ∀ x : K, x ^ 4 = x := fun x ↦ by
    simpa only [hcard_fin] using FiniteField.pow_card x
  obtain ⟨α, hα0, hα1⟩ : ∃ α : K, α ≠ 0 ∧ α ≠ 1 := by
    have hsub : 0 < (Finset.univ \ ({0, 1} : Finset K)).card := by
      have hs := Finset.card_sdiff_add_card_inter (Finset.univ : Finset K) ({0, 1} : Finset K)
      have hle : ({0, 1} : Finset K).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ, hcard_fin, Finset.inter_comm, Finset.inter_univ] at hs; omega
    obtain ⟨α, hα⟩ := Finset.card_pos.mp hsub
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hα
    exact ⟨α, hα.2.1, hα.2.2⟩
  have hα_quad : α ^ 2 + α + 1 = 0 := by
    have hfac : α * (α - 1) * (α ^ 2 + α + 1) = α ^ 4 - α := by ring
    rw [hpow4 α, sub_self] at hfac
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hα0 (sub_ne_zero.mpr hα1))
  have hα3 : α ^ 3 = 1 := by
    have h : α ^ 3 - 1 = (α - 1) * (α ^ 2 + α + 1) := by ring
    rw [hα_quad, mul_zero, sub_eq_zero] at h; exact h
  refine ⟨α, hα0, hα1, ?_⟩
  intro ℘
  have h℘1 : ℘ = X ^ 2 + C α * X + C 1 := by dsimp only [℘]; rw [C_1]
  obtain ⟨hmon, hdeg⟩ := h℘1 ▸ monic_natDegree_X_pow_add_C (by decide : 2 ≤ 2) α (1 : K)
  have hno_root : ∀ x : K, ¬ ℘.IsRoot x := fun x hx ↦ by
    rw [IsRoot.def, show ℘ = X ^ 2 + C α * X + 1 from rfl, eval_add, eval_add, eval_pow, eval_mul,
      eval_C, eval_X, eval_one] at hx
    have hx2 : x ^ 2 = α * x + 1 := by
      calc x ^ 2 = (x ^ 2 + α * x + 1) - (α * x + 1) := by ring
        _ = (α * x + 1) - 2 * (α * x + 1) := by rw [hx]; ring
        _ = α * x + 1 := by rw [h2K, zero_mul, sub_zero]
    have hsq := congrArg (· ^ 2) hx2
    have hsq_rhs : (α * x + 1) ^ 2 = α ^ 2 * x ^ 2 + 1 := by
      calc (α * x + 1) ^ 2 = α ^ 2 * x ^ 2 + 1 + 2 * (α * x) := by ring
        _ = α ^ 2 * x ^ 2 + 1 := by rw [h2K, zero_mul, add_zero]
    rw [← pow_mul, hpow4 x, hsq_rhs, hx2] at hsq
    have hx_eq : x = x + (α ^ 2 + 1) := by
      calc x = α ^ 2 * (α * x + 1) + 1 := hsq
        _ = α ^ 3 * x + α ^ 2 + 1 := by ring
        _ = x + (α ^ 2 + 1) := by rw [hα3]; ring
    have hα2_1 : α ^ 2 + 1 = 0 := add_eq_left.mp hx_eq.symm
    exact hα0 (by calc α = (α ^ 2 + α + 1) - (α ^ 2 + 1) := by ring
      _ = 0 := by rw [hα_quad, hα2_1, sub_zero])
  have hirr : Irreducible ℘ :=
    irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) hno_root
  have hder : derivative ℘ = C α := by
    dsimp only [℘]
    rw [derivative_add, derivative_add, derivative_X_pow, derivative_C_mul_X, derivative_one,
      add_zero, Nat.cast_ofNat, h2K, C_0, zero_mul, zero_add]
  have hdvd_α : ℘ ∣ carlitzL K 1 - C α := ((specialWilson_tfae (by decide : 1 < 2) hα0 hmon hirr
    hdeg).out 3 1).mp (by rw [hder, pow_one, ← C_1, ← C_neg, hneg1, C_1, one_mul])
  have h1α : 1 + α ≠ 0 := fun h ↦ hα1 (by
    have := eq_neg_of_add_eq_zero_right h; rwa [hneg1] at this)
  have hnot_as : ∀ m : K, ℘ ≠ X ^ 2 - X - C m := fun m hm ↦ by
    have hder_m := congrArg derivative hm
    rw [hder, derivative_sub, derivative_sub, derivative_X_pow, derivative_X, derivative_C,
      Nat.cast_ofNat, h2K, C_0, zero_mul, zero_sub, sub_zero, ← C_1, ← C_neg, hneg1] at hder_m
    exact hα1 (C_inj.mp hder_m)
  exact ⟨hmon, hirr, hdeg, hchar.symm, hder, hdvd_α,
    not_dvd_carlitzL_add_one_of_dvd_sub_C hirr h1α hdvd_α, hnot_as⟩

/-- Explicit `GaloisField 2 2` counterexample showing `d = p` fails for `q = 4 > p = 2`. -/
theorem exists_deg_char_specialWilson_not_artinSchreier_galoisField_two_two :
    ∃ α : GaloisField 2 2, α ≠ 0 ∧ α ≠ 1 ∧
      let ℘ : (GaloisField 2 2)[X] := X ^ 2 + C α * X + 1
      ℘.Monic ∧ Irreducible ℘ ∧ ℘.natDegree = 2 ∧ 2 = ringChar (GaloisField 2 2) ∧
        derivative ℘ = C α ∧ (℘ ∣ carlitzL (GaloisField 2 2) 1 - C α) ∧
        ¬ (℘ ∣ carlitzL (GaloisField 2 2) 1 + 1) ∧
        ∀ m : GaloisField 2 2, ℘ ≠ X ^ 2 - X - C m :=
  exists_deg_char_specialWilson_not_artinSchreier_card_four
    (by rw [GaloisField.card 2 2 (by decide)]; norm_num)

/-- Counterexample (`q = 9, p = 3, d = 3`): over any field `K` of cardinality `9`, there exists
`α : K` with `α ^ 2 = -1` such that `℘ = X ^ 3 + C α * X - 1` is monic, irreducible, of degree
`3 = ringChar K`, has `derivative ℘ = C α`, satisfies `℘ ^ 2 ∣ carlitzL K 2 - C α` and
`¬ (℘ ∣ carlitzL K 2 + 1)`, and is not of the Artin–Schreier form `X ^ 3 - X - C m`. -/
theorem exists_deg_char_specialWilson_not_artinSchreier_card_nine
    {K : Type*} [Field K] [Finite K] (hcard : Nat.card K = 9) :
    ∃ α : K, α ^ 2 = -1 ∧
      let ℘ : K[X] := X ^ 3 + C α * X - 1
      ℘.Monic ∧ Irreducible ℘ ∧ ℘.natDegree = 3 ∧ 3 = ringChar K ∧
        derivative ℘ = C α ∧ (℘ ^ 2 ∣ carlitzL K 2 - C α) ∧ ¬ (℘ ∣ carlitzL K 2 + 1) ∧
        ∀ m : K, ℘ ≠ X ^ 3 - X - C m := by
  classical
  let _ := Fintype.ofFinite K
  have hchar : ringChar K = 3 := ringChar_eq_of_natCard_eq_pow 3 2 Nat.prime_three hcard
  have _ : CharP K 3 := hchar ▸ ringChar.charP K
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3K : (3 : K) = 0 := by simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero K 3
  have hcard_fin : Fintype.card K = 9 := Nat.card_eq_fintype_card.symm.trans hcard
  have hpow9 : ∀ x : K, x ^ 9 = x := fun x ↦ by
    simpa only [hcard_fin] using FiniteField.pow_card x
  obtain ⟨α, hα_sq⟩ : ∃ α : K, α ^ 2 = -1 := by
    by_contra hno
    have hy4 : ∀ y : K, y ^ 4 + 1 ≠ 0 := fun y hy ↦
      hno ⟨y ^ 2, eq_neg_of_add_eq_zero_left (by linear_combination hy)⟩
    have hroot : ∀ x : K, (X ^ 5 - X : K[X]).IsRoot x := fun x ↦ by
      rw [IsRoot.def, eval_sub, eval_pow, eval_X]
      have hfac : (x ^ 5 - x) * (x ^ 4 + 1) = x ^ 9 - x := by ring
      rw [hpow9 x, sub_self] at hfac; exact (mul_eq_zero.mp hfac).resolve_right (hy4 x)
    have hdeg5 : (X ^ 5 - X : K[X]).natDegree = 5 := natDegree_X_pow_sub_X (by decide)
    have hne5 : (X ^ 5 - X : K[X]) ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg5; omega
    have hle := ((Finset.card_le_card (s := Finset.univ) fun x _ ↦ Multiset.mem_toFinset.mpr
      ((mem_roots hne5).mpr (hroot x))).trans (Multiset.toFinset_card_le _)).trans
      (card_roots' (X ^ 5 - X : K[X]))
    rw [Finset.card_univ, hcard_fin, hdeg5] at hle; omega
  have hα_ne0 : α ≠ 0 := fun h0 ↦ neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)
    (by simpa [h0] using hα_sq.symm)
  have hα_ne_neg1 : α ≠ -1 := fun h1 ↦ one_ne_zero (by
    have h2 : (2 : K) = 0 := by calc (2 : K) = (-1) ^ 2 - α ^ 2 := by rw [hα_sq]; ring
      _ = 0 := by rw [h1, sub_self]
    calc (1 : K) = 3 - 2 := by ring
      _ = 0 := by rw [h3K, h2, sub_zero])
  refine ⟨α, hα_sq, ?_⟩
  intro ℘
  have h℘1 : ℘ = X ^ 3 + C α * X + C (-1 : K) := by dsimp only [℘]; rw [C_neg, C_1]; ring
  obtain ⟨hmon, hdeg⟩ := h℘1 ▸ monic_natDegree_X_pow_add_C (by decide : 2 ≤ 3) α (-1 : K)
  have hno_root : ∀ x : K, ¬ ℘.IsRoot x := fun x hx ↦ by
    rw [IsRoot.def, show ℘ = X ^ 3 + C α * X - 1 from rfl, eval_sub, eval_add, eval_pow, eval_mul,
      eval_C, eval_X, eval_one] at hx
    have hx3 : x ^ 3 = 1 - α * x := by linear_combination hx
    have hcub := congrArg (· ^ 3) hx3
    rw [← pow_mul, hpow9 x, sub_pow_char, one_pow, mul_pow,
      show α ^ 3 = -α by calc α ^ 3 = α ^ 2 * α := by ring
        _ = -1 * α := by rw [hα_sq]
        _ = -α := by ring, hx3] at hcub
    have hx_eq : x = x + (1 + α) := by
      calc x = 1 - -α * (1 - α * x) := hcub
        _ = 1 + α - α ^ 2 * x := by ring
        _ = 1 + α - (-1) * x := by rw [hα_sq]
        _ = x + (1 + α) := by ring
    exact hα_ne_neg1 (eq_neg_of_add_eq_zero_right (add_eq_left.mp hx_eq.symm))
  have hirr : Irreducible ℘ :=
    irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) hno_root
  have hder : derivative ℘ = C α := by
    dsimp only [℘]
    rw [derivative_sub, derivative_add, derivative_X_pow, derivative_C_mul_X, derivative_one,
      sub_zero, Nat.cast_ofNat, h3K, C_0, zero_mul, zero_add]
  have hdvd1 : ℘ ∣ carlitzL K 2 - C α := ((specialWilson_tfae (by decide : 1 < 3) hα_ne0 hmon hirr
    hdeg).out 3 1).mp (by rw [hder, show (3 - 1 : ℕ) = 2 from rfl, neg_one_sq, one_mul])
  have hdvd2 : ℘ ^ 2 ∣ carlitzL K 2 - C α := by
    have hpow := pow_char_sub_one_dvd_carlitzL_sub_C (by decide : 1 < 3) hα_ne0 hmon hirr hdeg hdvd1
    rwa [hchar, show (3 - 1 : ℕ) = 2 from rfl] at hpow
  have hndvd_add := not_dvd_carlitzL_add_one_of_dvd_sub_C hirr
    (fun h ↦ hα_ne_neg1 (eq_neg_of_add_eq_zero_right h)) ((dvd_pow_self ℘ two_ne_zero).trans hdvd2)
  have hnot_as : ∀ m : K, ℘ ≠ X ^ 3 - X - C m := fun m hm ↦ by
    have hder_m := congrArg derivative hm
    rw [hder, derivative_sub, derivative_sub, derivative_X_pow, derivative_X, derivative_C,
      Nat.cast_ofNat, h3K, C_0, zero_mul, zero_sub, sub_zero, ← C_1, ← C_neg] at hder_m
    exact hα_ne_neg1 (C_inj.mp hder_m)
  exact ⟨hmon, hirr, hdeg, hchar.symm, hder, hdvd2, hndvd_add, hnot_as⟩

/-- Explicit `GaloisField 3 2` counterexample showing `d = p` fails for `q = 9 > p = 3`. -/
theorem exists_deg_char_specialWilson_not_artinSchreier_galoisField_three_two :
    ∃ α : GaloisField 3 2, α ^ 2 = -1 ∧
      let ℘ : (GaloisField 3 2)[X] := X ^ 3 + C α * X - 1
      ℘.Monic ∧ Irreducible ℘ ∧ ℘.natDegree = 3 ∧ 3 = ringChar (GaloisField 3 2) ∧
        derivative ℘ = C α ∧ (℘ ^ 2 ∣ carlitzL (GaloisField 3 2) 2 - C α) ∧
        ¬ (℘ ∣ carlitzL (GaloisField 3 2) 2 + 1) ∧
        ∀ m : GaloisField 3 2, ℘ ≠ X ^ 3 - X - C m :=
  exists_deg_char_specialWilson_not_artinSchreier_card_nine
    (by rw [GaloisField.card 3 2 (by decide)]; norm_num)

end Counterexamples

/-! ### 4. Joint Non-Vacuity Benchmark -/

section Benchmark

/-- Joint non-vacuity benchmark witnessing all main results in this module simultaneously over
`ZMod 3` (`q = p = 3`), `GaloisField 2 2` (`q = 4 > p = 2`), and
`GaloisField 3 2` (`q = 9 > p = 3`). -/
theorem artinSchreierClassification_nonvacuity :
    let ℘₃ : (ZMod 3)[X] := X ^ 3 - X - 1
    let ℘₉ : (GaloisField 3 2)[X] := X ^ 3 - X - 1
    (℘₃.Monic ∧ Irreducible ℘₃ ∧ ℘₃.natDegree = 3 ∧ derivative ℘₃ = -1 ∧
      (℘₃ ^ 2 ∣ carlitzL (ZMod 3) 2 + 1) ∧ ¬ (℘₃ ∣ carlitzL (ZMod 3) 2 - C 1) ∧
      ((-1 : ZMod 3) = -1 ∧ derivative ℘₃ = -1 ∧
        ∃ m : ZMod 3, m ≠ 0 ∧ ℘₃ = X ^ 3 - X - C m)) ∧
    (∃ α : GaloisField 2 2, α ≠ 0 ∧ α ≠ 1 ∧
      let ℘as : (GaloisField 2 2)[X] := X ^ 2 - X - C α
      let ℘ex : (GaloisField 2 2)[X] := X ^ 2 + C α * X + 1
      ℘as.Monic ∧ Irreducible ℘as ∧ ℘as.natDegree = 2 ∧ derivative ℘as = -1 ∧
        (℘as ∣ carlitzL (GaloisField 2 2) 1 + 1) ∧
        ℘ex.Monic ∧ Irreducible ℘ex ∧ ℘ex.natDegree = 2 ∧ derivative ℘ex = C α ∧
        (℘ex ∣ carlitzL (GaloisField 2 2) 1 - C α) ∧ ¬ (℘ex ∣ carlitzL (GaloisField 2 2) 1 + 1) ∧
        ∀ m : GaloisField 2 2, ℘ex ≠ X ^ 2 - X - C m) ∧
    (℘₉.Monic ∧ Irreducible ℘₉ ∧ ℘₉.natDegree = 3 ∧ derivative ℘₉ = -1 ∧
      (℘₉ ^ 2 ∣ carlitzL (GaloisField 3 2) 2 + 1) ∧
      ∃ α : GaloisField 3 2, α ^ 2 = -1 ∧
        let ℘ex : (GaloisField 3 2)[X] := X ^ 3 + C α * X - 1
        ℘ex.Monic ∧ Irreducible ℘ex ∧ ℘ex.natDegree = 3 ∧ derivative ℘ex = C α ∧
          (℘ex ^ 2 ∣ carlitzL (GaloisField 3 2) 2 - C α) ∧
          ¬ (℘ex ∣ carlitzL (GaloisField 3 2) 2 + 1) ∧
          ∀ m : GaloisField 3 2, ℘ex ≠ X ^ 3 - X - C m) := by
  intro ℘₃ ℘₉
  have hchar3 : ringChar (ZMod 3) = 3 := ZMod.ringChar_zmod_n 3
  have h3_as : ∀ w : ZMod 3, w ^ ringChar (ZMod 3) - w ≠ 1 := fun w hw ↦ by
    rw [hchar3] at hw; fin_cases w <;> exact absurd hw (by decide)
  have h℘₃_eq : ℘₃ = X ^ ringChar (ZMod 3) - X - C (1 : ZMod 3) := by
    dsimp only [℘₃]; rw [hchar3, C_1]
  have ⟨h3_mon, h3_irr, h3_deg, h3_der⟩ := h℘₃_eq ▸ artinSchreier_spec_of_field h3_as
  rw [hchar3] at h3_deg
  have h3_pow : ℘₃ ^ 2 ∣ carlitzL (ZMod 3) 2 + 1 := by
    have h := artinSchreier_pow_sub_one_dvd_carlitzL_pred_add_one_of_field h3_as
    rw [hchar3] at h
    rwa [show (3 - 1 : ℕ) = 2 from rfl, ← C_1] at h
  have h3_ndvd : ¬ (℘₃ ∣ carlitzL (ZMod 3) 2 - C 1) := fun hdvd ↦
    absurd (eq_artinSchreier_of_dvd_carlitzL_pred_sub_C_of_card_eq_char
      (by rw [Nat.card_zmod, hchar3]) h3_mon h3_irr (by rw [h3_deg, hchar3])
      (by decide : (1 : ZMod 3) ≠ 0) (by rwa [hchar3])).1 (by decide)
  have h3_conv := eq_artinSchreier_of_dvd_carlitzL_pred_sub_C_of_card_eq_char
    (by rw [Nat.card_zmod, hchar3]) h3_mon h3_irr (by rw [h3_deg, hchar3])
    (by decide : (-1 : ZMod 3) ≠ 0) (by
      rw [hchar3, C_neg, C_1, sub_neg_eq_add]
      exact (dvd_pow_self ℘₃ two_ne_zero).trans h3_pow)
  rw [hchar3] at h3_conv
  obtain ⟨α₂, hα₂0, hα₂1, h4_mon, h4_irr, h4_deg, h4_char, h4_der, h4_dvd, h4_ndvd, h4_not⟩ :=
    exists_deg_char_specialWilson_not_artinSchreier_galoisField_two_two
  have hchar4 : ringChar (GaloisField 2 2) = 2 := h4_char.symm
  have _ : CharP (GaloisField 2 2) 2 := inferInstance
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2_gf4 : (2 : GaloisField 2 2) = 0 := by
    simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero (GaloisField 2 2) 2
  have hpow4 : ∀ w : GaloisField 2 2, w ^ 4 = w := fun w ↦ by
    let _ := Fintype.ofFinite (GaloisField 2 2)
    have hc4 : Fintype.card (GaloisField 2 2) = 4 := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]; norm_num
    simpa only [hc4] using FiniteField.pow_card w
  have hgf4_as : ∀ w : GaloisField 2 2, w ^ ringChar (GaloisField 2 2) - w ≠ α₂ := fun w hw ↦ by
    rw [hchar4] at hw
    have hquad : α₂ ^ 2 + α₂ = 0 := by
      calc α₂ ^ 2 + α₂ = (w ^ 2 - w) ^ 2 + (w ^ 2 - w) := by rw [hw]
        _ = (w ^ 2) ^ 2 - w ^ 2 + (w ^ 2 - w) := by rw [sub_pow_char]
        _ = w ^ 4 - w := by ring
        _ = 0 := by rw [hpow4 w, sub_self]
    have hfac : α₂ * (α₂ - 1) = 0 := by
      calc α₂ * (α₂ - 1) = (α₂ ^ 2 + α₂) - 2 * α₂ := by ring
        _ = 0 := by rw [hquad, h2_gf4]; ring
    exact (mul_eq_zero.mp hfac).elim hα₂0 (fun h ↦ hα₂1 (sub_eq_zero.mp h))
  have h4as_spec := artinSchreier_spec_of_field hgf4_as
  rw [hchar4] at h4as_spec
  rcases h4as_spec with ⟨h4as_mon, h4as_irr, h4as_deg, h4as_der⟩
  have h4as_dvd := artinSchreier_dvd_carlitzL_pred_add_one_of_field hgf4_as
  rw [hchar4] at h4as_dvd
  obtain ⟨α₃, hα₃_sq, h9_mon, h9_irr, h9_deg, h9_char, h9_der, h9_dvd2, h9_ndvd, h9_not⟩ :=
    exists_deg_char_specialWilson_not_artinSchreier_galoisField_three_two
  have hchar9 : ringChar (GaloisField 3 2) = 3 := h9_char.symm
  have _ : CharP (GaloisField 3 2) 3 := inferInstance
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3_gf9 : (3 : GaloisField 3 2) = 0 := by
    simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero (GaloisField 3 2) 3
  have hpow9 : ∀ w : GaloisField 3 2, w ^ 9 = w := fun w ↦ by
    let _ := Fintype.ofFinite (GaloisField 3 2)
    have hc9 : Fintype.card (GaloisField 3 2) = 9 := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]; norm_num
    simpa only [hc9] using FiniteField.pow_card w
  have hgf9_as : ∀ w : GaloisField 3 2, w ^ ringChar (GaloisField 3 2) - w ≠ 1 := fun w hw ↦ by
    rw [hchar9] at hw
    have h20 : (2 : GaloisField 3 2) = 0 := by calc (2 : GaloisField 3 2) = 1 ^ 3 + 1 := by ring
      _ = (w ^ 3 - w) ^ 3 + (w ^ 3 - w) := by rw [hw]
      _ = (w ^ 3) ^ 3 - w ^ 3 + (w ^ 3 - w) := by rw [sub_pow_char]
      _ = w ^ 9 - w := by ring
      _ = 0 := by rw [hpow9 w, sub_self]
    exact one_ne_zero (by calc (1 : GaloisField 3 2) = 3 - 2 := by ring
      _ = 0 := by rw [h3_gf9, h20, sub_zero])
  have h℘₉_eq : ℘₉ = X ^ ringChar (GaloisField 3 2) - X - C (1 : GaloisField 3 2) := by
    dsimp only [℘₉]; rw [hchar9, C_1]
  have h9as_spec := h℘₉_eq ▸ artinSchreier_spec_of_field hgf9_as
  rw [hchar9] at h9as_spec
  rcases h9as_spec with ⟨h9as_mon, h9as_irr, h9as_deg, h9as_der⟩
  have h9as_pow : ℘₉ ^ 2 ∣ carlitzL (GaloisField 3 2) 2 + 1 := by
    have h := artinSchreier_pow_sub_one_dvd_carlitzL_pred_add_one_of_field hgf9_as
    rw [hchar9] at h
    rwa [show (3 - 1 : ℕ) = 2 from rfl, ← C_1] at h
  exact ⟨⟨h3_mon, h3_irr, h3_deg, h3_der, h3_pow, h3_ndvd, h3_conv.1, h3_conv.2.1, h3_conv.2.2⟩,
    ⟨α₂, hα₂0, hα₂1, h4as_mon, h4as_irr, h4as_deg, h4as_der, h4as_dvd,
      h4_mon, h4_irr, h4_deg, h4_der, h4_dvd, h4_ndvd, h4_not⟩,
    ⟨h9as_mon, h9as_irr, h9as_deg, h9as_der, h9as_pow,
      α₃, hα₃_sq, h9_mon, h9_irr, h9_deg, h9_der, h9_dvd2, h9_ndvd, h9_not⟩⟩

end Benchmark

end Papers.arxiv_2211_01076

end
