module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernanda D. de Melo Hernández, Cesar A.
   Hernández Melo, Horacio Tapia-Recillas, "About quadratic residues in a class of rings",
   arXiv:2207.04002 (v1), https://arxiv.org/abs/2207.04002v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04002.BasicFacts
public import Papers.arxiv_2207_04002.MainResults
public import Mathlib.Data.ZMod.QuotientRing

import Mathlib.Data.Nat.Totient

/-!
# Modular Ring Examples (`ZMod (p ^ k)`, `ZMod n`, and `ZMod 25`)

This module formalizes the three modular-ring examples illustrating `\label{coroe}`, and
`\label{potencia}` in Fernanda D. de Melo Hernández, César A.
Hernández Melo, and Horacio Tapia-Recillas, *About quadratic residues in a class of rings*
(`arXiv:2207.04002v1`), working over the canonical `Mathlib` and `PaperLib` carriers under
standard Lean axioms.

## Main declarations

* Prime-power modulus `ZMod (p ^ k)` for an odd prime `p` and `0 < k` (`main.tex`, lines 250–265):
  * `Papers.arxiv_2207_04002.zmodPowQuotEquiv`,
    `Papers.arxiv_2207_04002.zmodPow_ideal_nilpotencyClass`,
    `Papers.arxiv_2207_04002.card_span_p_zmod_pow`,
    `Papers.arxiv_2207_04002.card_units_zmod_pow`,
    `Papers.arxiv_2207_04002.card_sqSolutions_zmod_prime`.
  * `Papers.arxiv_2207_04002.zmodPow_mem_quadResUnits_iff`,
    `Papers.arxiv_2207_04002.zmodPow_isSquare_iff_of_isUnit`,
    `Papers.arxiv_2207_04002.zmodPow_card_sqSolutions`,
    `Papers.arxiv_2207_04002.zmodPow_card_quadResUnits_mul`,
    `Papers.arxiv_2207_04002.zmodPow_two_dvd`,
    `Papers.arxiv_2207_04002.zmodPow_card_quadResUnits`.
* Odd modulus `ZMod n` with prime-power factorization `n = ∏ i : Fin m, p i ^ k i` and automatic
  `Odd n` specialization (`main.tex`, lines 305–319):
  * `Papers.arxiv_2207_04002.zmodOddCRT`,
    `Papers.arxiv_2207_04002.zmodOdd_mem_quadResUnits_iff`,
    `Papers.arxiv_2207_04002.zmodOdd_isSquare_iff_of_isUnit`,
    `Papers.arxiv_2207_04002.zmodOdd_card_sqSolutions`,
    `Papers.arxiv_2207_04002.zmodOdd_card_quadResUnits_mul`,
    `Papers.arxiv_2207_04002.zmodOdd_two_pow_dvd`,
    `Papers.arxiv_2207_04002.zmodOdd_card_quadResUnits`.
  * `Papers.arxiv_2207_04002.zmodOdd_equivPi`,
    `Papers.arxiv_2207_04002.zmodOdd_mem_quadResUnits_iff_primeFactors`,
    `Papers.arxiv_2207_04002.zmodOdd_card_sqSolutions_of_odd`,
    `Papers.arxiv_2207_04002.zmodOdd_card_quadResUnits_mul_of_odd`,
    `Papers.arxiv_2207_04002.zmodOdd_two_pow_dvd_of_odd`,
    `Papers.arxiv_2207_04002.zmodOdd_card_quadResUnits_of_odd`,
    `Papers.arxiv_2207_04002.zmodOdd_15_witness`.
* Concrete modulus `ZMod 25` illustrating the multiplicative power lift `H` (`main.tex`, lines
  374–384):
  * `Papers.arxiv_2207_04002.zmod25H`,
    `Papers.arxiv_2207_04002.zmod25_H_values`,
    `Papers.arxiv_2207_04002.zmod25_coset_four`,
    `Papers.arxiv_2207_04002.zmod25_H_not_add`.

## Source correspondence

* `main.tex` (`arXiv:2207.04002v1`):
  * Lines 250–265: Example `R = \mathbb{Z}_{p^k}`, `N = \langle p \rangle`.
  * Lines 305–319: Example `R = \mathbb{Z}_n` for odd `n = p_1^{k_1} \cdots p_m^{k_m}`.
  * Lines 374–384: Example `R = \mathbb{Z}_{25}`, `N = \langle 5 \rangle`, and `H(x + N) = x^5`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_04002

/-! ### Prime-Power Modulus `ZMod (p ^ k)` -/

section ZModPrimePow

/-- The kernel of the reduction homomorphism `ZMod (p ^ k) →+* ZMod p` for `0 < k` is the
principal ideal `Ideal.span {(p : ZMod (p ^ k))}`. -/
theorem ker_castHom_zmod_pow {p k : ℕ} (hk : 0 < k) :
    RingHom.ker (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)) =
      Ideal.span {(p : ZMod (p ^ k))} := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton']
  constructor
  · intro hx
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
    rw [map_intCast] at hx
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp hx
    refine ⟨(q : ZMod (p ^ k)), ?_⟩
    rw [hq, Int.cast_mul, Int.cast_natCast, mul_comm]
  · rintro ⟨r, rfl⟩
    rw [map_mul, map_natCast, ZMod.natCast_self, mul_zero]

/-- The reduction homomorphism `ZMod (p ^ k) →+* ZMod p` is surjective for every `0 < k`. -/
theorem castHom_zmod_pow_surjective {p k : ℕ} (hk : 0 < k) :
    Function.Surjective (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)) := by
  intro y
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective y
  exact ⟨(z : ZMod (p ^ k)), map_intCast _ z⟩

/-- Canonical ring isomorphism `(ZMod (p ^ k) ⧸ Ideal.span {(p : ZMod (p ^ k))}) ≃+* ZMod p` for
any `0 < k`, induced by the reduction homomorphism `ZMod (p ^ k) →+* ZMod p`. -/
noncomputable def zmodPowQuotEquiv {p k : ℕ} (hk : 0 < k) :
    (ZMod (p ^ k) ⧸ Ideal.span {(p : ZMod (p ^ k))}) ≃+* ZMod p :=
  (Ideal.quotEquivOfEq (ker_castHom_zmod_pow hk).symm).trans
    (RingHom.quotientKerEquivOfSurjective (castHom_zmod_pow_surjective hk))

/-- Definitional expansion of `zmodPowQuotEquiv`. -/
theorem zmodPowQuotEquiv_def {p k : ℕ} (hk : 0 < k) :
    zmodPowQuotEquiv (p := p) hk =
      (Ideal.quotEquivOfEq (ker_castHom_zmod_pow hk).symm).trans
        (RingHom.quotientKerEquivOfSurjective (castHom_zmod_pow_surjective hk)) := by
  rfl

/-- Evaluation of `zmodPowQuotEquiv` on a quotient residue class `Ideal.Quotient.mk _ x`. -/
@[simp]
theorem zmodPowQuotEquiv_mk {p k : ℕ} (hk : 0 < k) (x : ZMod (p ^ k)) :
    zmodPowQuotEquiv hk (Ideal.Quotient.mk (Ideal.span {(p : ZMod (p ^ k))}) x) =
      ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) x := by
  simp [zmodPowQuotEquiv]

/-- The ideal `Ideal.span {(p : ZMod (p ^ k))}` is nilpotent in `ZMod (p ^ k)`. -/
theorem zmodPow_ideal_isNilpotent {p k : ℕ} :
    IsNilpotent (Ideal.span {(p : ZMod (p ^ k))}) := by
  refine ⟨k, ?_⟩
  rw [Ideal.span_singleton_pow, ← Nat.cast_pow, ZMod.natCast_self, Ideal.zero_eq_bot,
    Ideal.span_singleton_eq_bot]

/-- The ideal `Ideal.span {(p : ZMod (p ^ k))}` is a nil ideal of `ZMod (p ^ k)`. -/
theorem zmodPow_ideal_isNil {p k : ℕ} :
    (Ideal.span {(p : ZMod (p ^ k))}).IsNil := by
  rw [Ideal.isNil_iff]
  intro x hx
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  refine ⟨k, ?_⟩
  rw [mul_pow, ← Nat.cast_pow, ZMod.natCast_self, mul_zero]

/-- For a prime `p` and `0 < k`, the ideal `Ideal.span {(p : ZMod (p ^ k))}` has nilpotency index
equal to `k`. -/
theorem zmodPow_ideal_nilpotencyClass {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (Ideal.span {(p : ZMod (p ^ k))}).nilpotencyClass = k := by
  rw [Ideal.nilpotencyClass_span_singleton, ZMod.nilpotencyClass_natCast_pow hp.one_lt hk]

/-- For any prime `p`, the unit group `(ZMod p)ˣ` has cardinality `p - 1`. -/
theorem card_units_zmod_prime {p : ℕ} (hp : p.Prime) :
    Nat.card (ZMod p)ˣ = p - 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]

/-- For a prime `p` and `0 < k`, the quotient unit group
`(ZMod (p ^ k) ⧸ Ideal.span {(p : ZMod (p ^ k))})ˣ` has cardinality `p - 1`. -/
theorem card_units_zmodPow_quot {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    Nat.card (ZMod (p ^ k) ⧸ Ideal.span {(p : ZMod (p ^ k))})ˣ = p - 1 := by
  rw [Nat.card_congr (Units.mapEquiv (zmodPowQuotEquiv hk).toMulEquiv).toEquiv,
    card_units_zmod_prime hp]

/-- For a prime `p` and `0 < k`, the ideal `Ideal.span {(p : ZMod (p ^ k))}` has cardinality
`p ^ (k - 1)` by Lagrange's theorem on the additive quotient by `Ideal.span {p}`. -/
theorem card_span_p_zmod_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    Nat.card (Ideal.span {(p : ZMod (p ^ k))}) = p ^ (k - 1) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let N : Ideal (ZMod (p ^ k)) := Ideal.span {(p : ZMod (p ^ k))}
  have hlag : Nat.card N * N.toAddSubgroup.index = Nat.card (ZMod (p ^ k)) :=
    N.toAddSubgroup.card_mul_index
  have hidx : N.toAddSubgroup.index = p := by
    rw [AddSubgroup.index_eq_card]
    change Nat.card (ZMod (p ^ k) ⧸ N) = p
    rw [Nat.card_congr (zmodPowQuotEquiv hk).toEquiv, Nat.card_eq_fintype_card, ZMod.card]
  have hcard : Nat.card (ZMod (p ^ k)) = p ^ (k - 1) * p := by
    rw [Nat.card_eq_fintype_card, ZMod.card, ← pow_succ, Nat.sub_add_cancel hk]
  rw [hidx, hcard] at hlag
  exact Nat.mul_right_cancel hp.pos hlag

/-- For a prime `p` and `0 < k`, the unit group `(ZMod (p ^ k))ˣ` has cardinality
`p ^ (k - 1) * (p - 1)`. -/
theorem card_units_zmod_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    Nat.card (ZMod (p ^ k))ˣ = p ^ (k - 1) * (p - 1) := by
  rw [card_units_eq_mul_card_quotient (N := Ideal.span {(p : ZMod (p ^ k))}) zmodPow_ideal_isNil,
    card_span_p_zmod_pow hp hk, card_units_zmodPow_quot hp hk]

/-- For an odd prime `p`, the element `2` is nonzero in `ZMod p`. -/
theorem two_ne_zero_zmod_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)

/-- For an odd prime `p`, `2` is a unit in `ZMod p`. -/
theorem isUnit_two_zmod_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    IsUnit (2 : ZMod p) := by
  have hcop : Nat.Coprime 2 p :=
    (hp.coprime_iff_not_dvd.mpr fun hdvd ↦
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)).symm
  exact (ZMod.isUnit_iff_coprime 2 p).mpr hcop

/-- For an odd prime `p` and `0 < k`, the residue class of `2` modulo
`Ideal.span {(p : ZMod (p ^ k))}` is a unit in the quotient ring. -/
theorem isUnit_mk_two_zmod_pow {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {(p : ZMod (p ^ k))}) (2 : ZMod (p ^ k))) := by
  have hmap :
      zmodPowQuotEquiv hk
          (Ideal.Quotient.mk (Ideal.span {(p : ZMod (p ^ k))}) (2 : ZMod (p ^ k))) =
        (2 : ZMod p) := by
    rw [zmodPowQuotEquiv_mk, map_ofNat]
  have hu : IsUnit ((zmodPowQuotEquiv hk).symm (2 : ZMod p)) :=
    (isUnit_two_zmod_prime hp hp2).map (zmodPowQuotEquiv hk).symm.toRingHom
  rwa [← hmap, RingEquiv.symm_apply_apply] at hu

/-- In the prime field `ZMod p` for an odd prime `p`, every invertible quadratic residue `c` has
exactly `2` square roots. -/
theorem card_sqSolutions_zmod_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {c : ZMod p}
    (hc : c ∈ Ring.quadResUnits (ZMod p)) :
    Nat.card (Ring.sqSolutions (ZMod p) c) = 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [Ring.card_sqSolutions_eq_one_of_mem_quadResUnits hc]
  have h1ne : (1 : ZMod p) ≠ -1 := by
    intro h
    have h2 : (2 : ZMod p) = 0 := by
      calc
        (2 : ZMod p) = 1 + 1 := one_add_one_eq_two.symm
        _ = 1 + (-1) := by nth_rw 2 [h]
        _ = 0 := add_neg_cancel 1
    exact two_ne_zero_zmod_prime hp hp2 h2
  have hsq_one : ∀ x : ZMod p, x ^ 2 = 1 → x = 1 ∨ x = -1 := by
    intro x hx
    have hprod : (((x - 1).val * (x + 1).val : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      calc
        (x - 1) * (x + 1) = x ^ 2 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hx
    have hdvd : p ∣ (x - 1).val * (x + 1).val := (ZMod.natCast_eq_zero_iff _ p).mp hprod
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · left
      have hsub : x - 1 = 0 := by
        rw [← ZMod.natCast_zmod_val (x - 1)]
        exact (ZMod.natCast_eq_zero_iff _ p).mpr h1
      exact sub_eq_zero.mp hsub
    · right
      have hadd : x + 1 = 0 := by
        rw [← ZMod.natCast_zmod_val (x + 1)]
        exact (ZMod.natCast_eq_zero_iff _ p).mpr h2
      exact eq_neg_of_add_eq_zero_left hadd
  let e : Ring.sqSolutions (ZMod p) 1 ≃ Bool :=
    { toFun := fun x ↦ if (x : ZMod p) = 1 then true else false
      invFun := fun b ↦
        if b then ⟨1, Ring.mem_sqSolutions_iff.mpr (one_pow 2)⟩
        else ⟨-1, Ring.mem_sqSolutions_iff.mpr (by ring)⟩
      left_inv := fun x ↦ by
        rcases hsq_one (x : ZMod p) (Ring.mem_sqSolutions_iff.mp x.2) with hx | hx
        · apply Subtype.ext
          simp [hx]
        · apply Subtype.ext
          simp [hx, h1ne.symm]
      right_inv := fun b ↦ by
        cases b
        · simp [h1ne.symm]
        · simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- In `ZMod (p ^ k) ⧸ Ideal.span {(p : ZMod (p ^ k))}` for an odd prime `p` and `0 < k`, every
invertible quadratic residue `c` has exactly `2` square roots. -/
theorem card_sqSolutions_zmodPow_quot {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k)
    {c : ZMod (p ^ k) ⧸ Ideal.span {(p : ZMod (p ^ k))}}
    (hc : c ∈ Ring.quadResUnits (ZMod (p ^ k) ⧸ Ideal.span {(p : ZMod (p ^ k))})) :
    Nat.card (Ring.sqSolutions (ZMod (p ^ k) ⧸ Ideal.span {(p : ZMod (p ^ k))}) c) = 2 := by
  rw [(zmodPowQuotEquiv hk).card_sqSolutions_eq c]
  exact card_sqSolutions_zmod_prime hp hp2 ((zmodPowQuotEquiv hk).map_quadResUnits_iff.mpr hc)

/-- Lifting criterion for invertible quadratic residues in `ZMod (p ^ k)` (`p` odd prime,
`0 < k`): if `a` reduces to `b` modulo `p`, then `a ∈ Ring.quadResUnits (ZMod (p ^ k))` if and
only if `b ∈ Ring.quadResUnits (ZMod p)`. -/
theorem zmodPow_mem_quadResUnits_iff {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k)
    {a : ZMod (p ^ k)} {b : ZMod p}
    (hab : ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) a = b) :
    a ∈ Ring.quadResUnits (ZMod (p ^ k)) ↔ b ∈ Ring.quadResUnits (ZMod p) := by
  rw [coroe_part1_iff (N := Ideal.span {(p : ZMod (p ^ k))}) zmodPow_ideal_isNil
      (isUnit_mk_two_zmod_pow hp hp2 hk),
    ← (zmodPowQuotEquiv hk).map_quadResUnits_iff, zmodPowQuotEquiv_mk, hab]

/-- Square criterion for units in `ZMod (p ^ k)` (`p` odd prime, `0 < k`): if `a` is a unit and
reduces to `b` modulo `p`, then `IsSquare a ↔ IsSquare b`. -/
theorem zmodPow_isSquare_iff_of_isUnit {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k)
    {a : ZMod (p ^ k)} {b : ZMod p} (ha : IsUnit a)
    (hab : ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) a = b) :
    IsSquare a ↔ IsSquare b := by
  have hb : IsUnit b := hab ▸ ha.map (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p))
  have hiff := zmodPow_mem_quadResUnits_iff hp hp2 hk hab
  rw [Ring.mem_quadResUnits_iff, Ring.mem_quadResUnits_iff] at hiff
  exact ⟨fun hsq ↦ (hiff.mp ⟨hsq, ha⟩).1, fun hsq ↦ (hiff.mpr ⟨hsq, hb⟩).1⟩

/-- Solution-count equality for invertible quadratic residues in `ZMod (p ^ k)` (`p` odd prime,
`0 < k`): if `a ∈ Ring.quadResUnits (ZMod (p ^ k))` reduces to `b` modulo `p`, then `x ^ 2 = a`
has `2` solutions in `ZMod (p ^ k)` and `x ^ 2 = b` has `2` solutions in `ZMod p`. -/
theorem zmodPow_card_sqSolutions {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k)
    {a : ZMod (p ^ k)} {b : ZMod p} (ha : a ∈ Ring.quadResUnits (ZMod (p ^ k)))
    (hab : ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) a = b) :
    Nat.card (Ring.sqSolutions (ZMod (p ^ k)) a) = 2 ∧
      Nat.card (Ring.sqSolutions (ZMod p) b) = 2 := by
  have hq :
      Ideal.Quotient.mk (Ideal.span {(p : ZMod (p ^ k))}) a ∈
        Ring.quadResUnits (ZMod (p ^ k) ⧸ Ideal.span {(p : ZMod (p ^ k))}) :=
    (coroe_part1_iff (N := Ideal.span {(p : ZMod (p ^ k))}) zmodPow_ideal_isNil
      (isUnit_mk_two_zmod_pow hp hp2 hk)).mp ha
  have hb : b ∈ Ring.quadResUnits (ZMod p) :=
    (zmodPow_mem_quadResUnits_iff hp hp2 hk hab).mp ha
  have h1 : Nat.card (Ring.sqSolutions (ZMod (p ^ k)) a) = 2 := by
    rw [coroe_part3 (N := Ideal.span {(p : ZMod (p ^ k))}) zmodPow_ideal_isNil
        (isUnit_mk_two_zmod_pow hp hp2 hk) hq a rfl,
      (zmodPowQuotEquiv hk).card_sqSolutions_eq, zmodPowQuotEquiv_mk, hab]
    exact card_sqSolutions_zmod_prime hp hp2 hb
  exact ⟨h1, card_sqSolutions_zmod_prime hp hp2 hb⟩

/-- Exact multiplication identities for the quadratic-residue cardinalities in `ZMod p` and
`ZMod (p ^ k)` (`p` odd prime, `0 < k`). -/
theorem zmodPow_card_quadResUnits_mul {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k) :
    2 * Nat.card (Ring.quadResUnits (ZMod p)) = p - 1 ∧
      2 * Nat.card (Ring.quadResUnits (ZMod (p ^ k))) = p ^ (k - 1) * (p - 1) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hα :
      ∀ c ∈ Ring.quadResUnits (ZMod (p ^ k) ⧸ Ideal.span {(p : ZMod (p ^ k))}),
        Nat.card (Ring.sqSolutions (ZMod (p ^ k) ⧸ Ideal.span {(p : ZMod (p ^ k))}) c) = 2 :=
    fun _ hc ↦ card_sqSolutions_zmodPow_quot hp hp2 hk hc
  have hq_mul : 2 * Nat.card (Ring.quadResUnits (ZMod p)) = p - 1 := by
    rw [← Nat.card_congr (zmodPowQuotEquiv hk).quadResUnitsEquiv, coroe_part5_a_mul hα,
      card_units_zmodPow_quot hp hk]
  have hr_mul : 2 * Nat.card (Ring.quadResUnits (ZMod (p ^ k))) = p ^ (k - 1) * (p - 1) := by
    rw [coroe_part5_c_mul (N := Ideal.span {(p : ZMod (p ^ k))}) zmodPow_ideal_isNil
        (isUnit_mk_two_zmod_pow hp hp2 hk) hα,
      card_units_zmod_pow hp hk]
  exact ⟨hq_mul, hr_mul⟩

/-- Exact divisibility `2 ∣ p - 1` and `2 ∣ p ^ (k - 1) * (p - 1)` for an odd prime `p` and
`0 < k`. -/
theorem zmodPow_two_dvd {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k) :
    2 ∣ p - 1 ∧ 2 ∣ p ^ (k - 1) * (p - 1) := by
  obtain ⟨h1, h2⟩ := zmodPow_card_quadResUnits_mul hp hp2 hk
  exact ⟨⟨_, h1.symm⟩, ⟨_, h2.symm⟩⟩

/-- Cardinality of the sets of invertible quadratic residues in `ZMod p` and `ZMod (p ^ k)`
for an odd prime `p` and `0 < k`. -/
theorem zmodPow_card_quadResUnits {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k) :
    Nat.card (Ring.quadResUnits (ZMod p)) = (p - 1) / 2 ∧
      Nat.card (Ring.quadResUnits (ZMod (p ^ k))) = p ^ (k - 1) * (p - 1) / 2 := by
  obtain ⟨h1, h2⟩ := zmodPow_card_quadResUnits_mul hp hp2 hk
  exact ⟨by rw [← h1, Nat.mul_div_cancel_left _ Nat.zero_lt_two],
    by rw [← h2, Nat.mul_div_cancel_left _ Nat.zero_lt_two]⟩

end ZModPrimePow

/-! ### Odd Modulus `ZMod n` via the Chinese Remainder Theorem -/

section ZModOdd

/-- Prime-power divisibility `p i ^ k i ∣ n` from a factorization `n = ∏ i : Fin m, p i ^ k i`. -/
theorem zmodOdd_prime_pow_dvd {n m : ℕ} {p k : Fin m → ℕ}
    (hn : n = ∏ i : Fin m, p i ^ k i) (i : Fin m) :
    p i ^ k i ∣ n :=
  hn ▸ Finset.dvd_prod_of_mem (fun j ↦ p j ^ k j) (Finset.mem_univ i)

/-- Prime divisibility `p i ∣ n` from a factorization `n = ∏ i : Fin m, p i ^ k i` with
`1 ≤ k i`. -/
theorem zmodOdd_prime_dvd {n m : ℕ} {p k : Fin m → ℕ} (hk : ∀ i, 1 ≤ k i)
    (hn : n = ∏ i : Fin m, p i ^ k i) (i : Fin m) :
    p i ∣ n :=
  (dvd_pow_self (p i) (Nat.ne_of_gt (hk i))).trans (zmodOdd_prime_pow_dvd hn i)

/-- Chinese Remainder Theorem ring isomorphism `ZMod n ≃+* ∀ i : Fin m, ZMod (p i ^ k i)` for a
prime-power factorization `n = ∏ i : Fin m, p i ^ k i` with pairwise distinct primes `p i`. -/
noncomputable def zmodOddCRT {n m : ℕ} {p k : Fin m → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (hn : n = ∏ i : Fin m, p i ^ k i) :
    ZMod n ≃+* ∀ i : Fin m, ZMod (p i ^ k i) :=
  (ZMod.ringEquivCongr hn).trans
    (ZMod.prodEquivPi (fun i ↦ p i ^ k i) fun i j hij ↦
      ((Nat.coprime_primes (hp i) (hp j)).mpr (hinj.ne hij)).pow (k i) (k j))

/-- Definitional expansion of `zmodOddCRT`. -/
theorem zmodOddCRT_def {n m : ℕ} {p k : Fin m → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (hn : n = ∏ i : Fin m, p i ^ k i) :
    zmodOddCRT hp hinj hn =
      (ZMod.ringEquivCongr hn).trans
        (ZMod.prodEquivPi (fun i ↦ p i ^ k i) fun i j hij ↦
          ((Nat.coprime_primes (hp i) (hp j)).mpr (hinj.ne hij)).pow (k i) (k j)) := by
  rfl

/-- Evaluation of the `i`-th coordinate of `zmodOddCRT` as the canonical reduction
`ZMod.castHom` from `ZMod n` to `ZMod (p i ^ k i)`. -/
@[simp]
theorem zmodOddCRT_apply {n m : ℕ} {p k : Fin m → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (hn : n = ∏ i : Fin m, p i ^ k i) (a : ZMod n) (i : Fin m) :
    zmodOddCRT hp hinj hn a i =
      ZMod.castHom (zmodOdd_prime_pow_dvd hn i) (ZMod (p i ^ k i)) a := by
  let f : ZMod n →+* ZMod (p i ^ k i) :=
    (Pi.evalRingHom (fun j ↦ ZMod (p j ^ k j)) i).comp (zmodOddCRT hp hinj hn).toRingHom
  exact DFunLike.congr_fun
    (Subsingleton.elim f (ZMod.castHom (zmodOdd_prime_pow_dvd hn i) (ZMod (p i ^ k i)))) a

private lemma zmodOddCRT_cast_prime {n m : ℕ} {p k : Fin m → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (hk : ∀ i, 1 ≤ k i) (hn : n = ∏ i : Fin m, p i ^ k i)
    (a : ZMod n) (i : Fin m) :
    ZMod.castHom (dvd_pow_self (p i) (Nat.ne_of_gt (hk i))) (ZMod (p i))
        (zmodOddCRT hp hinj hn a i) =
      ZMod.castHom (zmodOdd_prime_dvd hk hn i) (ZMod (p i)) a := by
  let f : ZMod n →+* ZMod (p i) :=
    (ZMod.castHom (dvd_pow_self (p i) (Nat.ne_of_gt (hk i))) (ZMod (p i))).comp
      ((Pi.evalRingHom (fun j ↦ ZMod (p j ^ k j)) i).comp (zmodOddCRT hp hinj hn).toRingHom)
  exact DFunLike.congr_fun
    (Subsingleton.elim f (ZMod.castHom (zmodOdd_prime_dvd hk hn i) (ZMod (p i)))) a

/-- Characterization of invertible quadratic residues in `ZMod n` for an odd prime-power
factorization `n = ∏ i : Fin m, p i ^ k i`: `a ∈ Ring.quadResUnits (ZMod n)` if and only if each
reduction `a_p i` modulo `p i` lies in `Ring.quadResUnits (ZMod (p i))`. -/
theorem zmodOdd_mem_quadResUnits_iff {n m : ℕ} {p k : Fin m → ℕ}
    (hp : ∀ i, (p i).Prime ∧ p i ≠ 2) (hinj : Function.Injective p) (hk : ∀ i, 1 ≤ k i)
    (hn : n = ∏ i : Fin m, p i ^ k i) {a : ZMod n} {a_p : ∀ i, ZMod (p i)}
    (ha_p : ∀ i, ZMod.castHom (zmodOdd_prime_dvd hk hn i) (ZMod (p i)) a = a_p i) :
    a ∈ Ring.quadResUnits (ZMod n) ↔ ∀ i, a_p i ∈ Ring.quadResUnits (ZMod (p i)) := by
  let e := zmodOddCRT (fun i ↦ (hp i).1) hinj hn
  rw [← e.map_quadResUnits_iff,
    productring_part1_fin (N := fun i ↦ Ideal.span {(p i : ZMod (p i ^ k i))})
      (fun _ ↦ zmodPow_ideal_isNil)
      (fun i ↦ isUnit_mk_two_zmod_pow (hp i).1 (hp i).2 (hk i))]
  refine forall_congr' fun i ↦ ?_
  rw [← (zmodPowQuotEquiv (hk i)).map_quadResUnits_iff, zmodPowQuotEquiv_mk,
    zmodOddCRT_cast_prime (fun i ↦ (hp i).1) hinj hk hn a i, ha_p i]

/-- Square criterion for units in `ZMod n` for an odd prime-power factorization
`n = ∏ i : Fin m, p i ^ k i`: if `a` is a unit and reduces to `a_p i` modulo `p i`, then
`IsSquare a ↔ ∀ i, IsSquare (a_p i)`. -/
theorem zmodOdd_isSquare_iff_of_isUnit {n m : ℕ} {p k : Fin m → ℕ}
    (hp : ∀ i, (p i).Prime ∧ p i ≠ 2) (hinj : Function.Injective p) (hk : ∀ i, 1 ≤ k i)
    (hn : n = ∏ i : Fin m, p i ^ k i) {a : ZMod n} {a_p : ∀ i, ZMod (p i)} (ha : IsUnit a)
    (ha_p : ∀ i, ZMod.castHom (zmodOdd_prime_dvd hk hn i) (ZMod (p i)) a = a_p i) :
    IsSquare a ↔ ∀ i, IsSquare (a_p i) := by
  have hunit : ∀ i, IsUnit (a_p i) := fun i ↦
    ha_p i ▸ ha.map (ZMod.castHom (zmodOdd_prime_dvd hk hn i) (ZMod (p i)))
  have hiff := zmodOdd_mem_quadResUnits_iff hp hinj hk hn ha_p
  rw [Ring.mem_quadResUnits_iff] at hiff
  simp only [Ring.mem_quadResUnits_iff] at hiff
  exact ⟨fun hsq i ↦ (hiff.mp ⟨hsq, ha⟩ i).1,
    fun hsq ↦ (hiff.mpr fun i ↦ ⟨hsq i, hunit i⟩).1⟩

/-- Every invertible quadratic residue `a` in `ZMod n` for an odd prime-power factorization
`n = ∏ i : Fin m, p i ^ k i` has exactly `2 ^ m` square roots in `ZMod n`. -/
theorem zmodOdd_card_sqSolutions {n m : ℕ} {p k : Fin m → ℕ}
    (hp : ∀ i, (p i).Prime ∧ p i ≠ 2) (hinj : Function.Injective p) (hk : ∀ i, 1 ≤ k i)
    (hn : n = ∏ i : Fin m, p i ^ k i) {a : ZMod n} (ha : a ∈ Ring.quadResUnits (ZMod n)) :
    Nat.card (Ring.sqSolutions (ZMod n) a) = 2 ^ m := by
  let e := zmodOddCRT (fun i ↦ (hp i).1) hinj hn
  have hea : e a ∈ Ring.quadResUnits (∀ i : Fin m, ZMod (p i ^ k i)) :=
    e.map_quadResUnits_iff.mpr ha
  have hq :
      ∀ i : Fin m,
        Ideal.Quotient.mk (Ideal.span {(p i : ZMod (p i ^ k i))}) (e a i) ∈
          Ring.quadResUnits (ZMod (p i ^ k i) ⧸ Ideal.span {(p i : ZMod (p i ^ k i))}) :=
    (productring_part1_fin (N := fun i ↦ Ideal.span {(p i : ZMod (p i ^ k i))})
      (fun _ ↦ zmodPow_ideal_isNil)
      (fun i ↦ isUnit_mk_two_zmod_pow (hp i).1 (hp i).2 (hk i))).mp hea
  rw [e.card_sqSolutions_eq a,
    productring_part2_fin (N := fun i ↦ Ideal.span {(p i : ZMod (p i ^ k i))})
      (fun _ ↦ zmodPow_ideal_isNil)
      (fun i ↦ isUnit_mk_two_zmod_pow (hp i).1 (hp i).2 (hk i)) hea]
  have hprod :
      ∏ i : Fin m,
          Nat.card (Ring.sqSolutions (ZMod (p i ^ k i) ⧸ Ideal.span {(p i : ZMod (p i ^ k i))})
            (Ideal.Quotient.mk (Ideal.span {(p i : ZMod (p i ^ k i))}) (e a i))) =
        ∏ _i : Fin m, (2 : ℕ) :=
    Finset.prod_congr rfl fun i _ ↦ card_sqSolutions_zmodPow_quot (hp i).1 (hp i).2 (hk i) (hq i)
  rw [hprod, Finset.prod_const, Finset.card_fin]

/-- Exact multiplication identity for the number of invertible quadratic residues in `ZMod n`
when `n = ∏ i : Fin m, p i ^ k i` is an odd prime-power factorization. -/
theorem zmodOdd_card_quadResUnits_mul {n m : ℕ} {p k : Fin m → ℕ}
    (hp : ∀ i, (p i).Prime ∧ p i ≠ 2) (hinj : Function.Injective p) (hk : ∀ i, 1 ≤ k i)
    (hn : n = ∏ i : Fin m, p i ^ k i) :
    2 ^ m * Nat.card (Ring.quadResUnits (ZMod n)) =
      ∏ i : Fin m, p i ^ (k i - 1) * (p i - 1) := by
  have : ∀ i : Fin m, NeZero (p i ^ k i) := fun i ↦ ⟨pow_ne_zero (k i) (hp i).1.ne_zero⟩
  let e := zmodOddCRT (fun i ↦ (hp i).1) hinj hn
  have hα :
      ∀ i : Fin m,
        ∀ c ∈ Ring.quadResUnits (ZMod (p i ^ k i) ⧸ Ideal.span {(p i : ZMod (p i ^ k i))}),
          Nat.card (Ring.sqSolutions
            (ZMod (p i ^ k i) ⧸ Ideal.span {(p i : ZMod (p i ^ k i))}) c) = 2 :=
    fun i _ hc ↦ card_sqSolutions_zmodPow_quot (hp i).1 (hp i).2 (hk i) hc
  have hmul :=
    productring_part4_mul_quotient (N := fun i ↦ Ideal.span {(p i : ZMod (p i ^ k i))})
      (fun _ ↦ zmodPow_ideal_isNil)
      (fun i ↦ isUnit_mk_two_zmod_pow (hp i).1 (hp i).2 (hk i)) hα
  rw [Nat.card_congr e.quadResUnitsEquiv]
  have h2m : (∏ _i : Fin m, (2 : ℕ)) = 2 ^ m := by
    rw [Finset.prod_const, Finset.card_fin]
  rw [← h2m, hmul]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [card_span_p_zmod_pow (hp i).1 (hk i), card_units_zmodPow_quot (hp i).1 (hk i)]

/-- Exact divisibility `2 ^ m ∣ ∏ i : Fin m, p i ^ (k i - 1) * (p i - 1)` for an odd prime-power
factorization `n = ∏ i : Fin m, p i ^ k i`. -/
theorem zmodOdd_two_pow_dvd {n m : ℕ} {p k : Fin m → ℕ}
    (hp : ∀ i, (p i).Prime ∧ p i ≠ 2) (hinj : Function.Injective p) (hk : ∀ i, 1 ≤ k i)
    (hn : n = ∏ i : Fin m, p i ^ k i) :
    2 ^ m ∣ ∏ i : Fin m, p i ^ (k i - 1) * (p i - 1) :=
  ⟨Nat.card (Ring.quadResUnits (ZMod n)), (zmodOdd_card_quadResUnits_mul hp hinj hk hn).symm⟩

/-- Cardinality of `Ring.quadResUnits (ZMod n)` for an odd prime-power factorization
`n = ∏ i : Fin m, p i ^ k i`. -/
theorem zmodOdd_card_quadResUnits {n m : ℕ} {p k : Fin m → ℕ}
    (hp : ∀ i, (p i).Prime ∧ p i ≠ 2) (hinj : Function.Injective p) (hk : ∀ i, 1 ≤ k i)
    (hn : n = ∏ i : Fin m, p i ^ k i) :
    Nat.card (Ring.quadResUnits (ZMod n)) =
      (∏ i : Fin m, p i ^ (k i - 1) * (p i - 1)) / 2 ^ m := by
  rw [← zmodOdd_card_quadResUnits_mul hp hinj hk hn,
    Nat.mul_div_cancel_left _ (pow_pos Nat.zero_lt_two m)]

private lemma prime_and_ne_two_of_mem_primeFactors {n q : ℕ} (hn : Odd n)
    (hq : q ∈ n.primeFactors) : q.Prime ∧ q ≠ 2 := by
  refine ⟨Nat.prime_of_mem_primeFactors hq, ?_⟩
  rintro rfl
  have hdvd : 2 ∣ n := Nat.dvd_of_mem_primeFactors hq
  exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr hdvd)

private lemma one_le_factorization_of_mem_primeFactors {n q : ℕ} (hq : q ∈ n.primeFactors) :
    1 ≤ n.factorization q :=
  Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hq))

private lemma odd_primeFactors_prod {n : ℕ} (hn : Odd n)
    (eFin : Fin n.primeFactors.card ≃ n.primeFactors) :
    n = ∏ i : Fin n.primeFactors.card, (eFin i : ℕ) ^ n.factorization (eFin i : ℕ) := by
  calc
    n = ∏ q : n.primeFactors, (q : ℕ) ^ n.factorization q :=
      Nat.prod_primeFactors_coe_pow_factorization hn.pos.ne'
    _ = ∏ i : Fin n.primeFactors.card, (eFin i : ℕ) ^ n.factorization (eFin i : ℕ) :=
      (Fintype.prod_equiv eFin
        (fun i ↦ (eFin i : ℕ) ^ n.factorization (eFin i : ℕ))
        (fun q : n.primeFactors ↦ (q : ℕ) ^ n.factorization q) fun _ ↦ rfl).symm

/-- Chinese Remainder Theorem isomorphism for any odd natural number `n`, indexed by
`n.primeFactors`. -/
noncomputable def zmodOdd_equivPi {n : ℕ} (hn : Odd n) :
    ZMod n ≃+* ∀ p : n.primeFactors, ZMod ((p : ℕ) ^ (n.factorization p)) :=
  ZMod.equivPi n hn.pos.ne'

/-- Definitional expansion of `zmodOdd_equivPi`. -/
theorem zmodOdd_equivPi_def {n : ℕ} (hn : Odd n) :
    zmodOdd_equivPi hn = ZMod.equivPi n hn.pos.ne' := by
  rfl

private noncomputable def oddPrimeFactorsEquiv (n : ℕ) :
    Fin n.primeFactors.card ≃ n.primeFactors :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe n.primeFactors)).symm

private lemma odd_primeFactors_spec {n : ℕ} (hn : Odd n) :
    let eFin := oddPrimeFactorsEquiv n
    let p : Fin n.primeFactors.card → ℕ := fun i ↦ (eFin i : ℕ)
    let k : Fin n.primeFactors.card → ℕ := fun i ↦ n.factorization (p i)
    (∀ i, (p i).Prime ∧ p i ≠ 2) ∧ Function.Injective p ∧ (∀ i, 1 ≤ k i) ∧
      n = ∏ i : Fin n.primeFactors.card, p i ^ k i :=
  ⟨fun i ↦ prime_and_ne_two_of_mem_primeFactors hn (oddPrimeFactorsEquiv n i).2,
    Subtype.val_injective.comp (oddPrimeFactorsEquiv n).injective,
    fun i ↦ one_le_factorization_of_mem_primeFactors (oddPrimeFactorsEquiv n i).2,
    odd_primeFactors_prod hn (oddPrimeFactorsEquiv n)⟩

/-- Coordinatewise quadratic-residue characterization for any odd natural number `n`, indexed by
`n.primeFactors`. -/
theorem zmodOdd_mem_quadResUnits_iff_primeFactors {n : ℕ} (hn : Odd n) {a : ZMod n} :
    a ∈ Ring.quadResUnits (ZMod n) ↔
      ∀ p : n.primeFactors,
        ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod p) a ∈
          Ring.quadResUnits (ZMod p) := by
  obtain ⟨hp, hinj, hk, hprod⟩ := odd_primeFactors_spec hn
  rw [zmodOdd_mem_quadResUnits_iff hp hinj hk hprod (a := a)
    (a_p := fun i ↦ ZMod.castHom (zmodOdd_prime_dvd hk hprod i) _ a) (fun _ ↦ rfl)]
  exact ⟨fun h q ↦ by obtain ⟨i, rfl⟩ := (oddPrimeFactorsEquiv n).surjective q; exact h i,
    fun h i ↦ h (oddPrimeFactorsEquiv n i)⟩

/-- Every invertible quadratic residue in `ZMod n` for an odd natural number `n` has exactly
`2 ^ n.primeFactors.card` square roots. -/
theorem zmodOdd_card_sqSolutions_of_odd {n : ℕ} (hn : Odd n) {a : ZMod n}
    (ha : a ∈ Ring.quadResUnits (ZMod n)) :
    Nat.card (Ring.sqSolutions (ZMod n) a) = 2 ^ n.primeFactors.card := by
  obtain ⟨hp, hinj, hk, hprod⟩ := odd_primeFactors_spec hn
  exact zmodOdd_card_sqSolutions hp hinj hk hprod ha

/-- Exact multiplication identity for `Nat.card (Ring.quadResUnits (ZMod n))` for any odd
natural number `n`. -/
theorem zmodOdd_card_quadResUnits_mul_of_odd {n : ℕ} (hn : Odd n) :
    2 ^ n.primeFactors.card * Nat.card (Ring.quadResUnits (ZMod n)) =
      ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) * (p - 1) := by
  obtain ⟨hp, hinj, hk, hprod⟩ := odd_primeFactors_spec hn
  rw [zmodOdd_card_quadResUnits_mul hp hinj hk hprod, ← Finset.prod_coe_sort n.primeFactors]
  exact Fintype.prod_equiv (oddPrimeFactorsEquiv n) _ _ fun _ ↦ rfl

/-- Exact divisibility `2 ^ n.primeFactors.card ∣ ∏ p ∈ n.primeFactors, ...` for any odd natural
number `n`. -/
theorem zmodOdd_two_pow_dvd_of_odd {n : ℕ} (hn : Odd n) :
    2 ^ n.primeFactors.card ∣
      ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) * (p - 1) :=
  ⟨Nat.card (Ring.quadResUnits (ZMod n)), (zmodOdd_card_quadResUnits_mul_of_odd hn).symm⟩

/-- Cardinality of `Ring.quadResUnits (ZMod n)` for any odd natural number `n`. -/
theorem zmodOdd_card_quadResUnits_of_odd {n : ℕ} (hn : Odd n) :
    Nat.card (Ring.quadResUnits (ZMod n)) =
      (∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) * (p - 1)) /
        2 ^ n.primeFactors.card := by
  rw [← zmodOdd_card_quadResUnits_mul_of_odd hn,
    Nat.mul_div_cancel_left _ (pow_pos Nat.zero_lt_two _)]

/-- Concrete unconditional non-degenerate witness for odd-modulus quadratic residues on
`ZMod 15` (`15 = 3 ^ 1 * 5 ^ 1`, `Odd 15`, `15.primeFactors.card = 2`), showing
`Nat.card (Ring.sqSolutions (ZMod 15) 1) = 4`,
`Nat.card (Ring.quadResUnits (ZMod 15)) = 2`, and `Nat.card (ZMod 15)ˣ = 8`. -/
theorem zmodOdd_15_witness :
    Nontrivial (ZMod 15) ∧
    Odd 15 ∧
    Nat.card (Ring.sqSolutions (ZMod 15) 1) = 4 ∧
    Nat.card (Ring.quadResUnits (ZMod 15)) = 2 ∧
    Nat.card (ZMod 15)ˣ = 8 := by
  have h15 : Odd 15 := ⟨7, rfl⟩
  have hsq : Nat.card (Ring.sqSolutions (ZMod 15) 1) = 4 := by
    let e : Ring.sqSolutions (ZMod 15) 1 ≃
        { x : ZMod 15 // x ^ 2 = 1 } :=
      { toFun := fun x ↦ ⟨x.1, Ring.mem_sqSolutions_iff.mp x.2⟩
        invFun := fun x ↦ ⟨x.1, Ring.mem_sqSolutions_iff.mpr x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide
  have hqr : Nat.card (Ring.quadResUnits (ZMod 15)) = 2 := by
    have hp3 : Nat.Prime 3 := by decide
    have hp5 : Nat.Prime 5 := by decide
    have hfac15 : (15 : ℕ).factorization = Finsupp.single 3 1 + Finsupp.single 5 1 := by
      rw [show (15 : ℕ) = 3 * 5 by decide, Nat.factorization_mul (by decide) (by decide),
        hp3.factorization, hp5.factorization]
    have hpf : (15 : ℕ).primeFactors = {3, 5} := by
      rw [show (15 : ℕ) = 3 * 5 by decide, Nat.primeFactors_mul (by decide) (by decide),
        hp3.primeFactors, hp5.primeFactors]
      rfl
    have hf3 : (15 : ℕ).factorization 3 = 1 := by simp [hfac15]
    have hf5 : (15 : ℕ).factorization 5 = 1 := by simp [hfac15]
    rw [zmodOdd_card_quadResUnits_of_odd h15, hpf]
    simp [hf3, hf5]
  have hu : Nat.card (ZMod 15)ˣ = 8 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    decide
  exact ⟨⟨⟨0, 1, by decide⟩⟩, h15, hsq, hqr, hu⟩

end ZModOdd

/-! ### Concrete Modulus `ZMod 25` and the Power Lift Map `H` -/

section ZMod25

/-- The ideal `Ideal.span {(5 : ZMod 25)}` is nilpotent with nilpotency index `2`. -/
theorem zmod25_ideal_nilpotencyClass :
    (Ideal.span {(5 : ZMod 25)}).nilpotencyClass = 2 :=
  zmodPow_ideal_nilpotencyClass (p := 5) (k := 2) (by decide) (by decide)

/-- The ideal `Ideal.span {(5 : ZMod 25)}` is nilpotent in `ZMod 25`. -/
theorem zmod25_ideal_isNilpotent :
    IsNilpotent (Ideal.span {(5 : ZMod 25)}) :=
  zmodPow_ideal_isNilpotent (p := 5) (k := 2)

/-- Every element of `Ideal.span {(5 : ZMod 25)}` is annihilated by scalar multiplication
by `5`. -/
theorem zmod25_five_smul_mem :
    ∀ x ∈ Ideal.span {(5 : ZMod 25)}, (5 : ℕ) • x = 0 := by
  intro x hx
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [nsmul_eq_mul]
  have h25 : (5 : ZMod 25) * 5 = 0 := by decide
  calc
    (5 : ZMod 25) * (r * 5) = r * (5 * 5) := by ring
    _ = r * 0 := by rw [h25]
    _ = 0 := mul_zero r

/-- Explicit enumeration of the ideal `Ideal.span {(5 : ZMod 25)}` as `{0, 5, 10, 15, 20}`. -/
theorem zmod25_ideal_eq :
    (Ideal.span {(5 : ZMod 25)} : Set (ZMod 25)) = {0, 5, 10, 15, 20} := by
  ext x
  simp only [SetLike.mem_coe, Ideal.mem_span_singleton', Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨r, rfl⟩
    have hr : (r : ZMod 25) * 5 = ((r.val % 5 : ℕ) : ZMod 25) * 5 := by
      have hdiv : r.val = 5 * (r.val / 5) + r.val % 5 := (Nat.div_add_mod r.val 5).symm
      have hr' : r = (r.val : ZMod 25) := (ZMod.natCast_zmod_val r).symm
      have h25 : (5 : ZMod 25) * 5 = 0 := by decide
      calc
        r * 5 = ((5 * (r.val / 5) + r.val % 5 : ℕ) : ZMod 25) * 5 := by rw [← hdiv, ← hr']
        _ = ((r.val / 5 : ℕ) : ZMod 25) * (5 * 5) + ((r.val % 5 : ℕ) : ZMod 25) * 5 := by
          push_cast; ring
        _ = ((r.val % 5 : ℕ) : ZMod 25) * 5 := by rw [h25, mul_zero, zero_add]
    rw [hr]
    have hlt : r.val % 5 < 5 := Nat.mod_lt r.val (by decide)
    interval_cases (r.val % 5) <;> decide
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨4, by decide⟩

/-- The quotient ring `ZMod 25 ⧸ Ideal.span {(5 : ZMod 25)}` is isomorphic to `ZMod 5`. -/
noncomputable def zmod25QuotEquiv :
    (ZMod 25 ⧸ Ideal.span {(5 : ZMod 25)}) ≃+* ZMod 5 :=
  zmodPowQuotEquiv (p := 5) (k := 2) (by decide)

/-- Definitional expansion of `zmod25QuotEquiv`. -/
theorem zmod25QuotEquiv_def :
    zmod25QuotEquiv = zmodPowQuotEquiv (p := 5) (k := 2) (by decide) := by
  rfl

/-- Evaluation of `zmod25QuotEquiv` on a quotient residue class. -/
@[simp]
theorem zmod25QuotEquiv_mk (x : ZMod 25) :
    zmod25QuotEquiv (Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)}) x) =
      ZMod.castHom (dvd_pow_self 5 (by decide : 2 ≠ 0)) (ZMod 5) x :=
  zmodPowQuotEquiv_mk (p := 5) (k := 2) (by decide) x

/-- The multiplicative Frobenius-type power lift homomorphism
`H : (ZMod 25 ⧸ Ideal.span {(5 : ZMod 25)}) →* ZMod 25` sending `x + ⟨5⟩ ↦ x ^ 5`. -/
def zmod25H : (ZMod 25 ⧸ Ideal.span {(5 : ZMod 25)}) →* ZMod 25 :=
  potenciaMap (Ideal.span {(5 : ZMod 25)}) (t := 2) (s := 5)
    zmod25_ideal_nilpotencyClass zmod25_ideal_isNilpotent
    zmod25_five_smul_mem (fun _ hp _ ↦ hp.two_le)

/-- Definitional expansion of `zmod25H` in terms of `potenciaMap`. -/
theorem zmod25H_def :
    zmod25H =
      potenciaMap (Ideal.span {(5 : ZMod 25)}) (t := 2) (s := 5)
        zmod25_ideal_nilpotencyClass zmod25_ideal_isNilpotent
        zmod25_five_smul_mem (fun _ hp _ ↦ hp.two_le) := by
  rfl

/-- Evaluation of `zmod25H` on a quotient residue class `Ideal.Quotient.mk _ x`. -/
@[simp]
theorem zmod25H_mk (x : ZMod 25) :
    zmod25H (Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)}) x) = x ^ 5 :=
  potenciaMap_mk (Ideal.span {(5 : ZMod 25)}) zmod25_ideal_nilpotencyClass
    zmod25_ideal_isNilpotent zmod25_five_smul_mem (fun _ hp _ ↦ hp.two_le) x

/-- Values of `zmod25H` on the five residue classes modulo `Ideal.span {(5 : ZMod 25)}` and the
resulting squares `0`, `1`, and `24` in `ZMod 25`. -/
theorem zmod25_H_values :
    let N : Ideal (ZMod 25) := Ideal.span {(5 : ZMod 25)}
    zmod25H (Ideal.Quotient.mk N 0) = 0 ∧
    zmod25H (Ideal.Quotient.mk N 1) = 1 ∧
    zmod25H (Ideal.Quotient.mk N 2) = 7 ∧
    zmod25H (Ideal.Quotient.mk N 3) = 18 ∧
    zmod25H (Ideal.Quotient.mk N 4) = 24 ∧
    IsSquare (Ideal.Quotient.mk N (0 : ZMod 25)) ∧
    IsSquare (Ideal.Quotient.mk N (1 : ZMod 25)) ∧
    IsSquare (Ideal.Quotient.mk N (4 : ZMod 25)) ∧
    ¬ IsSquare (Ideal.Quotient.mk N (2 : ZMod 25)) ∧
    ¬ IsSquare (Ideal.Quotient.mk N (3 : ZMod 25)) ∧
    IsSquare (0 : ZMod 25) ∧
    IsSquare (1 : ZMod 25) ∧
    IsSquare (24 : ZMod 25) := by
  dsimp only
  have hsq0 : IsSquare (Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)}) (0 : ZMod 25)) :=
    ⟨Ideal.Quotient.mk _ 0, by rw [← map_mul]; norm_num⟩
  have hsq1 : IsSquare (Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)}) (1 : ZMod 25)) :=
    ⟨Ideal.Quotient.mk _ 1, by rw [← map_mul, mul_one]⟩
  have hsq4 : IsSquare (Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)}) (4 : ZMod 25)) :=
    ⟨Ideal.Quotient.mk _ 2, by rw [← map_mul]; norm_num⟩
  have hnsq : ∀ c : ℕ, (∀ y : ZMod 5, (c : ZMod 5) ≠ y * y) →
      ¬ IsSquare (Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)}) (c : ZMod 25)) := by
    intro c hc h
    have hm := h.map zmod25QuotEquiv.toRingHom
    rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, zmod25QuotEquiv_mk, map_natCast] at hm
    obtain ⟨y, hy⟩ := hm
    exact hc y hy
  have hnsq2 : ¬ IsSquare (Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)}) (2 : ZMod 25)) :=
    hnsq 2 (by decide)
  have hnsq3 : ¬ IsSquare (Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)}) (3 : ZMod 25)) :=
    hnsq 3 (by decide)
  have hlift : ∀ a : ZMod 25,
      IsSquare (Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)}) a) → IsSquare (a ^ 5) := fun _ ha ↦
    potencia_part3_isSquare (Ideal.span {(5 : ZMod 25)}) zmod25_ideal_nilpotencyClass
      zmod25_ideal_isNilpotent zmod25_five_smul_mem (fun _ hp _ ↦ hp.two_le) ha
  have h0pow : (0 : ZMod 25) ^ 5 = 0 := by decide
  have h1pow : (1 : ZMod 25) ^ 5 = 1 := by decide
  have h4pow : (4 : ZMod 25) ^ 5 = 24 := by decide
  refine ⟨by rw [zmod25H_mk]; exact h0pow, by rw [zmod25H_mk]; exact h1pow,
    by rw [zmod25H_mk]; decide, by rw [zmod25H_mk]; decide,
    by rw [zmod25H_mk]; exact h4pow,
    hsq0, hsq1, hsq4, hnsq2, hnsq3,
    h0pow ▸ hlift 0 hsq0, h1pow ▸ hlift 1 hsq1, h4pow ▸ hlift 4 hsq4⟩

private lemma zmod25_mk_eq_mod_five (x : ZMod 25) :
    Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)}) x =
      Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)}) ((x.val % 5 : ℕ) : ZMod 25) := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton']
  refine ⟨((x.val / 5 : ℕ) : ZMod 25), ?_⟩
  have hdiv : x.val = 5 * (x.val / 5) + x.val % 5 := (Nat.div_add_mod x.val 5).symm
  have hx : x = (x.val : ZMod 25) := (ZMod.natCast_zmod_val x).symm
  calc
    ((x.val / 5 : ℕ) : ZMod 25) * 5 =
        ((5 * (x.val / 5) + x.val % 5 : ℕ) : ZMod 25) - ((x.val % 5 : ℕ) : ZMod 25) := by
      push_cast; ring
    _ = x - ((x.val % 5 : ℕ) : ZMod 25) := by rw [← hdiv, ← hx]

private lemma zmod25_coset_eq (a : ZMod 25) :
    {x : ZMod 25 |
        Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)}) x =
          Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)}) a} =
      {a, a + 5, a + 10, a + 15, a + 20} := by
  ext x
  simp only [Set.mem_ofPred_eq, Ideal.Quotient.eq]
  have hmem :
      x - a ∈ Ideal.span {(5 : ZMod 25)} ↔ x - a ∈ ({0, 5, 10, 15, 20} : Set (ZMod 25)) := by
    rw [← zmod25_ideal_eq, SetLike.mem_coe]
  rw [hmem]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, sub_eq_iff_eq_add, zero_add]
  simp only [add_comm a]

/-- Explicit description of the coset `3 + Ideal.span {(5 : ZMod 25)}`. -/
theorem zmod25_coset_three_eq :
    {x : ZMod 25 |
        Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)}) x =
          Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)}) (3 : ZMod 25)} =
      {3, 8, 13, 18, 23} :=
  zmod25_coset_eq 3

/-- Explicit description of the coset `4 + Ideal.span {(5 : ZMod 25)}`. -/
theorem zmod25_coset_four_eq :
    {b : ZMod 25 |
        Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)}) b =
          Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)}) (4 : ZMod 25)} =
      {4, 9, 14, 19, 24} :=
  zmod25_coset_eq 4

/-- In `ZMod 25 ⧸ Ideal.span {(5 : ZMod 25)}`, `(3 + ⟨5⟩) ^ 2 = 4 + ⟨5⟩`. -/
theorem zmod25_sq_three_eq_four :
    (Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)}) (3 : ZMod 25)) ^ 2 =
      Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)}) (4 : ZMod 25) := by
  rw [← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton']
  exact ⟨1, by decide⟩

/-- The squaring bijection `(3 + ⟨5⟩) ≃ (4 + ⟨5⟩)` on cosets modulo `Ideal.span {(5 : ZMod 25)}`,
all elements of `4 + ⟨5⟩` are squares in `ZMod 25`, and `24` is the unique element of `4 + ⟨5⟩`
in the range of `zmod25H`. -/
theorem zmod25_coset_four :
    let N : Ideal (ZMod 25) := Ideal.span {(5 : ZMod 25)}
    Function.Bijective (cosetSqMap zmod25_sq_three_eq_four) ∧
    (∀ b : ZMod 25, Ideal.Quotient.mk N b = Ideal.Quotient.mk N 4 → IsSquare b) ∧
    (∃! b : ZMod 25, Ideal.Quotient.mk N b = Ideal.Quotient.mk N 4 ∧ b ∈ Set.range zmod25H) ∧
    (∀ b : ZMod 25, Ideal.Quotient.mk N b = Ideal.Quotient.mk N 4 →
      (b ∈ Set.range zmod25H ↔ b = 24)) := by
  dsimp only
  have h23_unit :
      IsUnit (Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)}) (2 * (3 : ZMod 25))) := by
    have hu : IsUnit (2 * (3 : ZMod 25)) := isUnit_iff_exists_inv.mpr ⟨21, by decide⟩
    exact hu.map (Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)}))
  have hbij : Function.Bijective (cosetSqMap zmod25_sq_three_eq_four) :=
    quadN2_bijective (zmodPow_ideal_isNil (p := 5) (k := 2)) zmod25_sq_three_eq_four h23_unit
  have hall_sq :
      ∀ b : ZMod 25,
        Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)}) b =
          Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)}) 4 → IsSquare b := by
    intro b hb
    obtain ⟨⟨y, hy⟩, _⟩ :=
      quadN2_existsUnique (zmodPow_ideal_isNil (p := 5) (k := 2)) zmod25_sq_three_eq_four
        h23_unit b hb
    exact ⟨y, by rw [← sq, hy]⟩
  have h24_coset :
      Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)}) (24 : ZMod 25) =
        Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)}) 4 := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton']
    exact ⟨4, by decide⟩
  have h24_range : (24 : ZMod 25) ∈ Set.range zmod25H :=
    ⟨Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)}) 4, by rw [zmod25H_mk]; decide⟩
  have hiff :
      ∀ b : ZMod 25,
        Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)}) b =
            Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)}) 4 →
          (b ∈ Set.range zmod25H ↔ b = 24) := by
    intro b hb
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [zmod25_mk_eq_mod_five x] at hb ⊢
      have hlt : x.val % 5 < 5 := Nat.mod_lt x.val (by decide)
      have hb5 := congrArg zmod25QuotEquiv hb
      rw [zmod25H_mk, zmod25QuotEquiv_mk, zmod25QuotEquiv_mk] at hb5
      rw [zmod25H_mk]
      interval_cases (x.val % 5) <;> first | exact absurd hb5 (by decide) | decide
    · rintro rfl
      exact h24_range
  have huniq :
      ∃! b : ZMod 25,
        Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)}) b =
          Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)}) 4 ∧ b ∈ Set.range zmod25H :=
    ⟨24, ⟨h24_coset, h24_range⟩, fun b ⟨hb, hbr⟩ ↦ (hiff b hb).mp hbr⟩
  exact ⟨hbij, hall_sq, huniq, hiff⟩

/-- The multiplicative map `zmod25H` fails to preserve addition (`H(1 + N + 1 + N) = 7 ≠ 2 =`
`H(1 + N) + H(1 + N)`), and therefore is not the underlying function of any ring homomorphism. -/
theorem zmod25_H_not_add :
    let N : Ideal (ZMod 25) := Ideal.span {(5 : ZMod 25)}
    zmod25H (Ideal.Quotient.mk N 1 + Ideal.Quotient.mk N 1) = 7 ∧
    zmod25H (Ideal.Quotient.mk N 1) + zmod25H (Ideal.Quotient.mk N 1) = 2 ∧
    zmod25H (Ideal.Quotient.mk N 1 + Ideal.Quotient.mk N 1) ≠
      zmod25H (Ideal.Quotient.mk N 1) + zmod25H (Ideal.Quotient.mk N 1) ∧
    ¬ ∃ f : (ZMod 25 ⧸ N) →+* ZMod 25, (f : (ZMod 25 ⧸ N) → ZMod 25) = zmod25H := by
  dsimp only
  let N : Ideal (ZMod 25) := Ideal.span {(5 : ZMod 25)}
  have h7 : zmod25H (Ideal.Quotient.mk N 1 + Ideal.Quotient.mk N 1) = 7 := by
    rw [← map_add, zmod25H_mk]
    decide
  have h2 : zmod25H (Ideal.Quotient.mk N 1) + zmod25H (Ideal.Quotient.mk N 1) = 2 := by
    rw [zmod25H_mk]
    decide
  have hne :
      zmod25H (Ideal.Quotient.mk N 1 + Ideal.Quotient.mk N 1) ≠
        zmod25H (Ideal.Quotient.mk N 1) + zmod25H (Ideal.Quotient.mk N 1) := by
    rw [h7, h2]
    decide
  refine ⟨h7, h2, hne, ?_⟩
  rintro ⟨f, hf⟩
  have hadd := map_add f (Ideal.Quotient.mk N 1) (Ideal.Quotient.mk N 1)
  exact hne (by simpa [hf] using hadd)

end ZMod25

end Papers.arxiv_2207_04002
