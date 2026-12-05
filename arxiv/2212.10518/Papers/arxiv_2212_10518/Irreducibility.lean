module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ayad, Boualem Benseba, Mohamed
   Madi, "Stability of binomials over finite fields", arXiv:2212.10518 (v1),
   https://arxiv.org/abs/2212.10518v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.FieldTheory.Kummer.Capelli

/-!
# Irreducibility of Binomials over Fields and Finite Fields

This module formalizes Section 3 of Mohamed Ayad, Boualem Benseba, and Mohamed Madi,
*"Stability of binomials over finite fields"* (`arXiv:2212.10518v1`), under standard Lean axioms:
criteria and arithmetic consequences for the irreducibility of monic binomials $X^d - a$ over
arbitrary fields and over finite fields, together with Tchebotarow's composition irreducibility
criterion over simple field extensions $K(\alpha)$.

Over a finite field $F$ of cardinality $q$, an element $a \in F^\times$ is not an $l$-th power in
$F^\times$ for a prime $l$ if and only if its multiplicative order $e = \mathrm{ord}(a)$ satisfies
$l \mid e$ and $l \nmid (q - 1) / e$. Combining Capelli's theorem with this characterization and
the quadratic character of $-1$ yields the Lidl--Niederreiter irreducibility criterion for
$X^d - a$, along with its divisibility, sign-change, power, radical-shift, prime-support, and
coprime-degree consequences.

## Main declarations

* `Papers.arxiv_2212_10518.prime_dvd_orderOf_and_not_dvd_div_iff`,
  `Papers.arxiv_2212_10518.prime_dvd_orderOf_mk0_and_not_dvd_div_iff`: multiplicative-order
  characterization of non-$l$-th-powers in $F^\times$ and $F \setminus \{0\}$.
* `Papers.arxiv_2212_10518.not_irreducible_X_pow_sub_C_of_char_dvd`: over a finite field $F$ of
  characteristic $p$, if $p \mid d$, then $X^d - a$ is reducible for every $a \in F$.
* `Papers.arxiv_2212_10518.irreducible_comp_iff_of_aeval_eq_zero`: if $\alpha \in L$ is a root of
  $f \in K[X]$, then $f \circ g$ is irreducible over $K$ if and only if $f$ is irreducible over $K$
  and $g - \alpha$ is irreducible over $K(\alpha)$.
* `Papers.arxiv_2212_10518.irreducible_X_pow_sub_C_iff_forall_prime`,
  `Papers.arxiv_2212_10518.irreducible_X_pow_sub_C_iff_of_not_four_dvd`: Capelli's binomial
  irreducibility criterion over any field $K$ for general $d \ne 0$ and for $4 \nmid d$.
* `Papers.arxiv_2212_10518.irreducible_X_pow_sub_C_iff_orderOf`,
  `Papers.arxiv_2212_10518.irreducible_X_pow_sub_C_iff_orderOf_mk0`: Lidl--Niederreiter
  irreducibility criterion for $X^d - a$ over a finite field $F$.
* `Papers.arxiv_2212_10518.prime_dvd_card_sub_one_of_irreducible_X_pow_sub_C`,
  `Papers.arxiv_2212_10518.dvd_card_pow_sub_one_of_irreducible_X_pow_sub_C`,
  `Papers.arxiv_2212_10518.not_irreducible_X_pow_sub_C_of_coprime_card_sub_one`,
  `Papers.arxiv_2212_10518.exists_coprime_card_sub_one_and_not_irreducible`: divisibility
  consequences of binomial irreducibility and refutation of irreducibility when
  $\gcd(d, |F| - 1) = 1$ ($d \ge 2$).
* `Papers.arxiv_2212_10518.irreducible_X_pow_sub_C_iff_of_orderOf_eq`,
  `Papers.arxiv_2212_10518.irreducible_X_pow_sub_C_iff_X_pow_add_C`,
  `Papers.arxiv_2212_10518.not_irreducible_X_pow_sub_C_pow_of_gcd_ne_one`,
  `Papers.arxiv_2212_10518.irreducible_X_pow_sub_C_iff_X_pow_sub_C_pow`,
  `Papers.arxiv_2212_10518.irreducible_X_pow_sub_C_iff_mul_pow_primeFactors_prod`,
  `Papers.arxiv_2212_10518.irreducible_X_pow_sub_C_iff_of_prime_dvd_iff`,
  `Papers.arxiv_2212_10518.irreducible_X_pow_sub_C_iff_of_primeFactors_eq`,
  `Papers.arxiv_2212_10518.irreducible_X_pow_mul_sub_C_mul_iff`,
  `Papers.arxiv_2212_10518.exists_irreducible_X_pow_mul_self_and_not_irreducible`:
  order, sign-change, power, radical-shift, prime-support, and coprime-product consequences.

## Source correspondence

* `main.tex` (`arXiv:2212.10518v1`), Section 3 (lines 257--373):
  - Example 3.1 (lines 259--268):
    `Papers.arxiv_2212_10518.not_irreducible_X_pow_sub_C_of_char_dvd`.
  - Lemma 3.2 (lines 270--279): `Papers.arxiv_2212_10518.irreducible_comp_iff_of_aeval_eq_zero`.
  - Lemma 3.3 (lines 281--303):
    `Papers.arxiv_2212_10518.irreducible_X_pow_sub_C_iff_forall_prime`,
    `Papers.arxiv_2212_10518.irreducible_X_pow_sub_C_iff_of_not_four_dvd`.
  - Lemma 3.4 (lines 307--316): `Papers.arxiv_2212_10518.irreducible_X_pow_sub_C_iff_orderOf`,
    `Papers.arxiv_2212_10518.irreducible_X_pow_sub_C_iff_orderOf_mk0`.
  - Proposition 3.5 (lines 319--332):
    `Papers.arxiv_2212_10518.prime_dvd_orderOf_and_not_dvd_div_iff`,
    `Papers.arxiv_2212_10518.prime_dvd_orderOf_mk0_and_not_dvd_div_iff`.
  - Corollary 3.6(1) and post-proof remark (lines 336, 348, 373):
    `Papers.arxiv_2212_10518.prime_dvd_card_sub_one_of_irreducible_X_pow_sub_C`,
    `Papers.arxiv_2212_10518.dvd_card_pow_sub_one_of_irreducible_X_pow_sub_C`,
    `Papers.arxiv_2212_10518.not_irreducible_X_pow_sub_C_of_coprime_card_sub_one`,
    `Papers.arxiv_2212_10518.exists_coprime_card_sub_one_and_not_irreducible`.
  - Corollary 3.6(2) (lines 337, 349):
    `Papers.arxiv_2212_10518.irreducible_X_pow_sub_C_iff_of_orderOf_eq`.
  - Corollary 3.6(3) (lines 338, 350):
    `Papers.arxiv_2212_10518.irreducible_X_pow_sub_C_iff_X_pow_add_C`.
  - Corollary 3.6(4) (lines 339, 351--354):
    `Papers.arxiv_2212_10518.not_irreducible_X_pow_sub_C_pow_of_gcd_ne_one`.
  - Corollary 3.6(5) (lines 340, 355--359):
    `Papers.arxiv_2212_10518.irreducible_X_pow_sub_C_iff_X_pow_sub_C_pow`.
  - Corollary 3.6(6) (lines 341, 361--364):
    `Papers.arxiv_2212_10518.irreducible_X_pow_sub_C_iff_mul_pow_primeFactors_prod`.
  - Corollary 3.6(7) (lines 342, 365):
    `Papers.arxiv_2212_10518.irreducible_X_pow_sub_C_iff_of_prime_dvd_iff`,
    `Papers.arxiv_2212_10518.irreducible_X_pow_sub_C_iff_of_primeFactors_eq`.
  - Corollary 3.6(8) (lines 343, 366--369):
    `Papers.arxiv_2212_10518.irreducible_X_pow_mul_sub_C_mul_iff`,
    `Papers.arxiv_2212_10518.exists_irreducible_X_pow_mul_self_and_not_irreducible`.

## Formalization Notes

* **Section 3, Corollary 3.6(8) (`main.tex` line 343, `arXiv:2212.10518v1`)**: $f(x)$ is printed
  with exponent $d_1 d_1$ as $f(x) = x^{d_1 d_1} - a_1^{d_2} a_2^{d_1}$, whereas the proof on
  line 367 factors prime divisors $l \mid d_1 d_2$ and establishes the equivalence for
  $f(x) = x^{d_1 d_2} - a_1^{d_2} a_2^{d_1}$. Over $\mathbb{F}_7$ with $d_1 = 3$, $d_2 = 2$,
  $a_1 = 2$, and $a_2 = 1$, the literal polynomial $x^9 - 4$ is irreducible while $x^2 - 1$ is
  reducible (`exists_irreducible_X_pow_mul_self_and_not_irreducible`); the intended statement with
  exponent $d_1 d_2$ is proved in `irreducible_X_pow_mul_sub_C_mul_iff`.
* **Section 3, post-Corollary 3.6 remark (`main.tex` line 373, `arXiv:2212.10518v1`)**: line 373
  states *"Notice that the assumptions in $1.$ of Corollary 3.6 hold if $\gcd(d, q - 1) = 1$."*
  Since the hypothesis of Corollary 3.6(1) is that $x^d - a$ ($d \ge 2$) is irreducible over
  $\mathbb{F}_q$ and its conclusion is that every prime divisor of $d$ divides $q - 1$, coprimality
  $\gcd(d, q - 1) = 1$ with $d \ge 2$ actually precludes irreducibility of $x^d - a$ for every
  $a \in \mathbb{F}_q^\times$ (`not_irreducible_X_pow_sub_C_of_coprime_card_sub_one`, witnessed at
  $q = 5, d = 3, a = 2$ in `exists_coprime_card_sub_one_and_not_irreducible`).
-/

public section

namespace Papers.arxiv_2212_10518

open Polynomial
open scoped IntermediateField

/-! ### Multiplicative Order Criterion for Prime Powers in a Finite Field -/

/-- Over a finite field $F$, an element $a \in F^\times$ is not an $l$-th power in $F^\times$ for a
prime $l$ if and only if $l$ divides $\mathrm{ord}(a)$ and $l$ does not divide
$(|F| - 1) / \mathrm{ord}(a)$. -/
theorem prime_dvd_orderOf_and_not_dvd_div_iff {F : Type*} [Field F] [Finite F]
    {l : ℕ} (hl : l.Prime) (a : Fˣ) :
    (l ∣ orderOf a ∧ ¬ l ∣ (Nat.card F - 1) / orderOf a) ↔ ∀ b : Fˣ, b ^ l ≠ a := by
  have hcard : Nat.card F - 1 = Nat.card Fˣ := by
    rw [Nat.card_units]
  rw [hcard]
  set n := Nat.card Fˣ
  have he_dvd : orderOf a ∣ n := orderOf_dvd_natCard a
  have he_pos : 0 < orderOf a := orderOf_pos a
  constructor
  · rintro ⟨hle, hlndiv⟩ b rfl
    apply hlndiv
    have hm_dvd : orderOf b ∣ n := orderOf_dvd_natCard b
    have hord_pow : orderOf (b ^ l) = orderOf b / Nat.gcd (orderOf b) l := orderOf_pow b
    have hdiv_gcd : Nat.gcd (orderOf b) l ∣ orderOf b := Nat.gcd_dvd_left (orderOf b) l
    have he_mul : orderOf (b ^ l) * Nat.gcd (orderOf b) l = orderOf b := by
      rw [hord_pow, Nat.div_mul_cancel hdiv_gcd]
    have hlb : l ∣ orderOf b := dvd_trans hle ⟨Nat.gcd (orderOf b) l, he_mul.symm⟩
    rw [Nat.gcd_eq_right hlb] at he_mul
    obtain ⟨k, hk⟩ := hm_dvd
    have hn_eq : orderOf (b ^ l) * (n / orderOf (b ^ l)) = orderOf (b ^ l) * (l * k) := by
      rw [Nat.mul_div_cancel' he_dvd, hk, ← he_mul, mul_assoc]
    exact ⟨k, Nat.eq_of_mul_eq_mul_left he_pos hn_eq⟩
  · intro hpow
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord_g : orderOf g = n := orderOf_eq_card_of_forall_mem_zpowers hg
    obtain ⟨u, rfl : g ^ u = a⟩ := mem_powers_iff_mem_zpowers.mpr (hg a)
    set δ := Nat.gcd n u
    have hδ_dvd_n : δ ∣ n := Nat.gcd_dvd_left n u
    have hδ_dvd_u : δ ∣ u := Nat.gcd_dvd_right n u
    have he_eq : orderOf (g ^ u) = n / δ := by
      rw [orderOf_pow, hord_g]
    have hmul_eq : orderOf (g ^ u) * δ = n := by
      rw [he_eq, Nat.div_mul_cancel hδ_dvd_n]
    have hdiv_eq : n / orderOf (g ^ u) = δ := by
      rw [← hmul_eq, Nat.mul_div_right δ he_pos]
    have hlu : ¬ l ∣ u := by
      rintro ⟨k, rfl⟩
      exact hpow (g ^ k) (by rw [← pow_mul, mul_comm])
    have hlδ : ¬ l ∣ δ := fun h ↦ hlu (dvd_trans h hδ_dvd_u)
    have hln : l ∣ n := by
      by_contra hnot
      have hcop : Nat.Coprime l n := hl.coprime_iff_not_dvd.mpr hnot
      have hbez : (l : ℤ) * Nat.gcdA l n + (n : ℤ) * Nat.gcdB l n = 1 := by
        simpa [hcop.gcd_eq_one] using (Nat.gcd_eq_gcd_ab l n).symm
      refine hpow ((g ^ u) ^ Nat.gcdA l n) ?_
      rw [← zpow_natCast, ← zpow_mul, mul_comm _ (l : ℤ),
        eq_sub_of_add_eq hbez, zpow_sub, zpow_one, zpow_mul',
        zpow_natCast, pow_card_eq_one', inv_one, mul_one]
    have hle : l ∣ orderOf (g ^ u) := by
      rw [← hmul_eq] at hln
      exact (hl.dvd_mul.mp hln).resolve_right hlδ
    rw [hdiv_eq]
    exact ⟨hle, hlδ⟩

/-- Over a finite field $F$, a nonzero element $a \in F$ is not an $l$-th power in $F$ for a prime
$l$ if and only if $l$ divides $\mathrm{ord}(a)$ and $l$ does not divide
$(|F| - 1) / \mathrm{ord}(a)$. -/
theorem prime_dvd_orderOf_mk0_and_not_dvd_div_iff {F : Type*} [Field F] [Finite F]
    {l : ℕ} (hl : l.Prime) {a : F} (ha : a ≠ 0) :
    (l ∣ orderOf (Units.mk0 a ha) ∧
      ¬ l ∣ (Nat.card F - 1) / orderOf (Units.mk0 a ha)) ↔ ∀ b : F, b ^ l ≠ a := by
  rw [prime_dvd_orderOf_and_not_dvd_div_iff hl (Units.mk0 a ha)]
  constructor
  · intro h b hb
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [zero_pow hl.ne_zero] at hb
      exact ha hb.symm
    refine h (Units.mk0 b hb0) ?_
    ext
    simpa using hb
  · intro h b hb
    exact h (b : F) (by simpa using congrArg Units.val hb)

/-! ### Irreducibility of Binomials and Compositions over Fields and Finite Fields -/

/-- Over a finite field $F$ of characteristic $p$, if $p \mid d$, then the binomial $X^d - a$ is
not irreducible for any $a \in F$. -/
theorem not_irreducible_X_pow_sub_C_of_char_dvd {F : Type*} [Field F] [Finite F]
    {p : ℕ} [CharP F p] {d : ℕ} (hd : p ∣ d) (a : F) :
    ¬ Irreducible (X ^ d - C a) := by
  obtain ⟨m, rfl⟩ := hd
  obtain rfl | hm := eq_or_ne m 0
  · rw [mul_zero, pow_zero]
    intro hirr
    have hC : (1 - C a : F[X]) = C (1 - a) := by rw [map_sub, map_one]
    exact not_irreducible_C (1 - a) (hC ▸ hirr)
  · have hp : p.Prime := CharP.char_is_prime F p
    have : Fact p.Prime := ⟨hp⟩
    have hsurj : Function.Surjective (frobenius F p) :=
      Finite.surjective_of_injective (frobenius_inj F p)
    obtain ⟨b, hb⟩ := hsurj a
    have hb' : b ^ p = a := hb
    have hpow : (X ^ m - C b : F[X]) ^ p = X ^ (p * m) - C a := by
      have hfrob : frobenius F[X] p (X ^ m - C b) = (X ^ m - C b) ^ p := rfl
      rw [← hfrob, map_sub, map_pow]
      change (X ^ p) ^ m - (C b) ^ p = X ^ (p * m) - C a
      rw [← pow_mul, ← map_pow, hb']
    rw [← hpow]
    intro hirr
    have hsplit : (X ^ m - C b : F[X]) ^ p = (X ^ m - C b) * (X ^ m - C b) ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp.pos]
    have hnu : ¬ IsUnit (X ^ m - C b) := by
      intro hu
      have hdeg := natDegree_eq_zero_of_isUnit hu
      rw [natDegree_X_pow_sub_C] at hdeg
      exact hm hdeg
    rcases hirr.isUnit_or_isUnit hsplit with hu | hu
    · exact hnu hu
    · exact hnu ((isUnit_pow_iff (Nat.sub_ne_zero_of_lt hp.one_lt)).mp hu)

/-- Over any field extension $L / K$, if $\alpha \in L$ is a root of $f \in K[X]$, then the
composition $f(g(X))$ is irreducible in $K[X]$ if and only if $f(X)$ is irreducible in $K[X]$ and
$g(X) - \alpha$ is irreducible in $K(\alpha)[X]$. -/
theorem irreducible_comp_iff_of_aeval_eq_zero {K L : Type*} [Field K] [Field L] [Algebra K L]
    {f g : K[X]} {α : L} (hα : aeval α f = 0) :
    Irreducible (f.comp g) ↔
      Irreducible f ∧
        Irreducible (g.map (algebraMap K K⟮α⟯) - C (IntermediateField.AdjoinSimple.gen K α)) := by
  rw [Polynomial.irreducible_comp_iff]
  refine and_congr_right fun hf ↦ ?_
  have : Fact (Irreducible f) := ⟨hf⟩
  have hgen : aeval (IntermediateField.AdjoinSimple.gen K α) f = 0 := by
    apply (K⟮α⟯).val.injective
    change (K⟮α⟯).val (aeval (IntermediateField.AdjoinSimple.gen K α) f) = (K⟮α⟯).val 0
    rw [map_zero, ← aeval_algHom_apply]
    exact hα
  let φ : AdjoinRoot f →ₐ[K] K⟮α⟯ :=
    AdjoinRoot.liftAlgHom f (Algebra.ofId K K⟮α⟯) (IntermediateField.AdjoinSimple.gen K α) hgen
  have hφ_root : φ (AdjoinRoot.root f) = IntermediateField.AdjoinSimple.gen K α :=
    AdjoinRoot.liftAlgHom_root f (Algebra.ofId K K⟮α⟯)
      (IntermediateField.AdjoinSimple.gen K α) hgen
  have hsurj : Function.Surjective φ := by
    intro x
    let ψ : AdjoinRoot f →ₐ[K] L := (K⟮α⟯).val.comp φ
    have hα_mem : α ∈ ψ.fieldRange := by
      refine ⟨AdjoinRoot.root f, ?_⟩
      change (K⟮α⟯).val (φ (AdjoinRoot.root f)) = α
      rw [hφ_root]
      rfl
    have hadj : K⟮α⟯ ≤ ψ.fieldRange :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hα_mem)
    obtain ⟨y, hy⟩ := hadj x.2
    exact ⟨y, (K⟮α⟯).val.injective hy⟩
  let e : AdjoinRoot f ≃ₐ[K] K⟮α⟯ := AlgEquiv.ofBijective φ ⟨φ.toRingHom.injective, hsurj⟩
  have hmap :
      Polynomial.mapEquiv e.toRingEquiv (g.map (AdjoinRoot.of f) - C (AdjoinRoot.root f)) =
        g.map (algebraMap K K⟮α⟯) - C (IntermediateField.AdjoinSimple.gen K α) := by
    have he_root : (e.toRingEquiv : AdjoinRoot f →+* K⟮α⟯) (AdjoinRoot.root f) =
        IntermediateField.AdjoinSimple.gen K α := hφ_root
    have he_comp : (e.toRingEquiv : AdjoinRoot f →+* K⟮α⟯).comp (AdjoinRoot.of f) =
        algebraMap K K⟮α⟯ :=
      RingHom.ext fun c ↦ e.commutes c
    simp only [Polynomial.mapEquiv_apply, Polynomial.map_sub, Polynomial.map_map,
      Polynomial.map_C]
    rw [he_comp, he_root]
  rw [← hmap]
  exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv e.toRingEquiv).toMulEquiv).symm

/-- **Capelli's Binomial Irreducibility Criterion**: over any field $K$ and any $d \ne 0$, the
binomial $X^d - a$ is irreducible over $K$ if and only if $a \notin K^l$ for every prime divisor
$l$ of $d$, and whenever $4 \mid d$ one also has $a \notin -4 K^4$. -/
theorem irreducible_X_pow_sub_C_iff_forall_prime {K : Type*} [Field K] {d : ℕ}
    (hd : d ≠ 0) (a : K) :
    Irreducible (X ^ d - C a) ↔
      (∀ l : ℕ, l.Prime → l ∣ d → ∀ b : K, b ^ l ≠ a) ∧
        (4 ∣ d → ∀ b : K, -4 * b ^ 4 ≠ a) :=
  TauCeti.X_pow_sub_C_irreducible_iff_forall_prime hd

/-- Over any field $K$, when $4 \nmid d$, the binomial $X^d - a$ is irreducible over $K$ if and
only if $a$ is not an $l$-th power in $K$ for every prime divisor $l$ of $d$. -/
theorem irreducible_X_pow_sub_C_iff_of_not_four_dvd {K : Type*} [Field K] {d : ℕ}
    (hd4 : ¬ 4 ∣ d) {a : K} :
    Irreducible (X ^ d - C a) ↔ ∀ l : ℕ, l.Prime → l ∣ d → ∀ b : K, b ^ l ≠ a := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hd4 (dvd_zero 4)
  rw [TauCeti.X_pow_sub_C_irreducible_iff_forall_prime hd0]
  exact and_iff_left fun h4 ↦ (hd4 h4).elim

/-- **Lidl--Niederreiter Binomial Irreducibility Criterion**: over a finite field $F$ of
cardinality $q$ and for $d \ne 0$ and $a \in F^\times$, the binomial $X^d - a$ is irreducible over
$F$ if and only if every prime divisor $l$ of $d$ divides $\mathrm{ord}(a)$ and does not divide
$(q - 1) / \mathrm{ord}(a)$, and whenever $4 \mid d$ one has $q \equiv 1 \pmod 4$. -/
theorem irreducible_X_pow_sub_C_iff_orderOf {F : Type*} [Field F] [Finite F]
    {d : ℕ} (hd : d ≠ 0) (a : Fˣ) :
    Irreducible (X ^ d - C (a : F)) ↔
      (∀ l : ℕ, l.Prime → l ∣ d → l ∣ orderOf a ∧ ¬ l ∣ (Nat.card F - 1) / orderOf a) ∧
        (4 ∣ d → Nat.card F % 4 = 1) := by
  rw [TauCeti.X_pow_sub_C_irreducible_iff_forall_prime hd]
  have hmk : Units.mk0 (a : F) a.ne_zero = a := Units.ext rfl
  have hfirst :
      (∀ p : ℕ, p.Prime → p ∣ d → ∀ b : F, b ^ p ≠ (a : F)) ↔
        ∀ l : ℕ, l.Prime → l ∣ d → l ∣ orderOf a ∧ ¬ l ∣ (Nat.card F - 1) / orderOf a := by
    refine forall_congr' fun l ↦ imp_congr_right fun hl ↦ imp_congr_right fun _ ↦ ?_
    simpa [hmk] using (prime_dvd_orderOf_mk0_and_not_dvd_div_iff hl a.ne_zero).symm
  rw [hfirst]
  refine and_congr_right fun hord ↦ imp_congr_right fun hd4 ↦ ?_
  have hd2 : 2 ∣ d := dvd_trans (by decide : 2 ∣ 4) hd4
  have ha_nsq : ∀ b : F, b ^ 2 ≠ (a : F) := by
    have h2 := hord 2 Nat.prime_two hd2
    exact (prime_dvd_orderOf_mk0_and_not_dvd_div_iff Nat.prime_two a.ne_zero).mp
      (by simpa [hmk] using h2)
  cases nonempty_fintype F
  have hchar2 : ringChar F ≠ 2 := by
    intro hc2
    obtain ⟨b, hb⟩ := FiniteField.isSquare_of_char_two hc2 (a : F)
    exact ha_nsq b (by rw [sq, ← hb])
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hchar2
  rw [Nat.card_eq_fintype_card]
  constructor
  · intro hno4
    by_contra hmod1
    have hmod3 : Fintype.card F % 4 = 3 := by lia
    have hnot_sq_neg1 : ¬ IsSquare (-1 : F) := by
      rw [FiniteField.isSquare_neg_one_iff]
      exact fun hne ↦ hne hmod3
    have htwo_ne : (2 : F) ≠ 0 := Ring.two_ne_zero hchar2
    have hneg4_ne : (-4 : F) ≠ 0 := by
      have h4eq : (-4 : F) = -(2 * 2) := by norm_num
      rw [h4eq, neg_ne_zero]
      exact mul_ne_zero htwo_ne htwo_ne
    let u4 : Fˣ := Units.mk0 (-4 : F) hneg4_ne
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    obtain ⟨j, hj : g ^ j = a⟩ := mem_powers_iff_mem_zpowers.mpr (hg a)
    obtain ⟨k, hk : g ^ k = u4⟩ := mem_powers_iff_mem_zpowers.mpr (hg u4)
    have hj_odd : ¬ 2 ∣ j := by
      rintro ⟨t, rfl⟩
      refine ha_nsq ((g ^ t : Fˣ) : F) ?_
      rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm t 2, hj]
    have hk_odd : ¬ 2 ∣ k := by
      rintro ⟨t, rfl⟩
      apply hnot_sq_neg1
      refine ⟨((g ^ t : Fˣ) : F) / 2, ?_⟩
      have hgt : ((g ^ t : Fˣ) : F) ^ 2 = -4 := by
        have hval := congrArg Units.val hk
        simpa [u4, pow_mul, mul_comm 2 t] using hval
      field_simp [htwo_ne]
      linear_combination -hgt
    have heven_diff : 2 ∣ (j : ℤ) - (k : ℤ) := by lia
    obtain ⟨t, ht⟩ := heven_diff
    let c : Fˣ := g ^ t
    have hc_sq : u4 * c ^ 2 = a := by
      rw [← hj, ← hk]
      have hgk : g ^ (k : ℤ) * (g ^ t) ^ (2 : ℤ) = g ^ (j : ℤ) := by
        rw [← zpow_mul, mul_comm t 2, ← ht, ← zpow_add, add_sub_cancel]
      simpa [c] using hgk
    set m := (Fintype.card F - 1) / 2
    have hcard_u : Nat.card Fˣ = 2 * m := by
      rw [Nat.card_units, Nat.card_eq_fintype_card]
      lia
    have hc2m : (c ^ 2) ^ m = 1 := by
      rw [← pow_mul, ← hcard_u, pow_card_eq_one']
    let b : Fˣ := c ^ ((m + 1) / 2)
    have hb4 : b ^ 4 = c ^ 2 := by
      have h4_eq : 4 * ((m + 1) / 2) = 2 * (m + 1) := by lia
      calc
        b ^ 4 = c ^ (((m + 1) / 2) * 4) := (pow_mul c _ 4).symm
        _ = c ^ (2 * (m + 1)) := by rw [mul_comm _ 4, h4_eq]
        _ = (c ^ 2) ^ (m + 1) := pow_mul c 2 (m + 1)
        _ = (c ^ 2) ^ m * c ^ 2 := pow_succ (c ^ 2) m
        _ = c ^ 2 := by rw [hc2m, one_mul]
    refine hno4 (b : F) ?_
    have hub : u4 * b ^ 4 = a := by rw [hb4, hc_sq]
    simpa [u4] using congrArg Units.val hub
  · intro hmod1 b hb
    have hsq_neg1 : IsSquare (-1 : F) := by
      rw [FiniteField.isSquare_neg_one_iff]
      lia
    obtain ⟨s, hs⟩ := hsq_neg1
    refine ha_nsq (2 * s * b ^ 2) ?_
    have hs2 : s ^ 2 = -1 := by rw [sq, ← hs]
    calc
      (2 * s * b ^ 2) ^ 2 = 4 * s ^ 2 * b ^ 4 := by ring
      _ = -4 * b ^ 4 := by rw [hs2]; ring
      _ = (a : F) := hb

/-- **Lidl--Niederreiter Binomial Irreducibility Criterion** for a nonzero scalar $a \in F$ over a
finite field $F$. -/
theorem irreducible_X_pow_sub_C_iff_orderOf_mk0 {F : Type*} [Field F] [Finite F]
    {d : ℕ} (hd : d ≠ 0) {a : F} (ha : a ≠ 0) :
    Irreducible (X ^ d - C a) ↔
      (∀ l : ℕ, l.Prime → l ∣ d →
        l ∣ orderOf (Units.mk0 a ha) ∧
          ¬ l ∣ (Nat.card F - 1) / orderOf (Units.mk0 a ha)) ∧
        (4 ∣ d → Nat.card F % 4 = 1) :=
  irreducible_X_pow_sub_C_iff_orderOf hd (Units.mk0 a ha)

/-! ### Arithmetic Consequences of Binomial Irreducibility -/

/-- If $X^d - a$ is irreducible over a finite field $F$, then every prime divisor of $d$ divides
$|F| - 1$. -/
theorem prime_dvd_card_sub_one_of_irreducible_X_pow_sub_C {F : Type*} [Field F] [Finite F]
    {d : ℕ} {a : F} (hirr : Irreducible (X ^ d - C a)) {l : ℕ} (hl : l.Prime) (hld : l ∣ d) :
    l ∣ Nat.card F - 1 := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    have hC : (X ^ 0 - C a : F[X]) = C (1 - a) := by rw [pow_zero, map_sub, map_one]
    exact not_irreducible_C (1 - a) (hC ▸ hirr)
  have ha : a ≠ 0 := by
    rintro rfl
    exact pow_ne_of_irreducible_X_pow_sub_C hirr hld hl.ne_one 0 (zero_pow hl.ne_zero)
  have hle := ((irreducible_X_pow_sub_C_iff_orderOf_mk0 hd0 ha).mp hirr).1 l hl hld
  have hord : orderOf (Units.mk0 a ha) ∣ Nat.card F - 1 := by
    rw [← Nat.card_units]
    exact orderOf_dvd_natCard (Units.mk0 a ha)
  exact dvd_trans hle.1 hord

/-- If $X^d - a$ is irreducible over a finite field $F$, then $d$ divides $|F|^d - 1$. -/
theorem dvd_card_pow_sub_one_of_irreducible_X_pow_sub_C {F : Type*} [Field F] [Finite F]
    {d : ℕ} {a : F} (hirr : Irreducible (X ^ d - C a)) :
    d ∣ Nat.card F ^ d - 1 := by
  obtain rfl | hd0 := eq_or_ne d 0
  · exfalso
    have hC : (X ^ 0 - C a : F[X]) = C (1 - a) := by rw [pow_zero, map_sub, map_one]
    exact not_irreducible_C (1 - a) (hC ▸ hirr)
  obtain rfl | hd1 := eq_or_ne d 1
  · exact one_dvd _
  have ha : a ≠ 0 := by
    rintro rfl
    obtain ⟨l, hl, hld⟩ := Nat.exists_prime_and_dvd hd1
    exact pow_ne_of_irreducible_X_pow_sub_C hirr hld hl.ne_one 0 (zero_pow hl.ne_zero)
  let f : F[X] := X ^ d - C a
  have : Fact (Irreducible f) := ⟨hirr⟩
  let pb := AdjoinRoot.powerBasis (X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hd0) a)
  have hfinrank : Module.finrank F (AdjoinRoot f) = d := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]
  have : FiniteDimensional F (AdjoinRoot f) := pb.finite
  cases nonempty_fintype F
  let _ : Fintype (AdjoinRoot f) := Module.fintypeOfFintype pb.basis
  have hcardL : Nat.card (AdjoinRoot f) = Nat.card F ^ d := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := F) (V := AdjoinRoot f), hfinrank]
  let r : AdjoinRoot f := AdjoinRoot.root f
  have hrd : r ^ d = algebraMap F (AdjoinRoot f) a := _root_.root_X_pow_sub_C_pow d a
  have hr0 : r ≠ 0 := by
    intro h0
    have ha0 : algebraMap F (AdjoinRoot f) a = 0 := by
      rw [← hrd, h0, zero_pow hd0]
    exact ha ((injective_iff_map_eq_zero _).mp (algebraMap F (AdjoinRoot f)).injective a ha0)
  let u : (AdjoinRoot f)ˣ := Units.mk0 r hr0
  have hu_pow : r ^ (Nat.card F ^ d - 1) = 1 := by
    have hcard_u : Nat.card (AdjoinRoot f)ˣ = Nat.card F ^ d - 1 := by
      rw [← hcardL, Nat.card_units]
    have h1 : u ^ (Nat.card F ^ d - 1) = 1 := by
      rw [← hcard_u, pow_card_eq_one']
    simpa [u] using congrArg Units.val h1
  set k := (Nat.card F ^ d - 1) / d
  set rem := (Nat.card F ^ d - 1) % d
  have hdiv_mod : d * k + rem = Nat.card F ^ d - 1 := Nat.div_add_mod (Nat.card F ^ d - 1) d
  have hrem_lt : rem < d := Nat.mod_lt _ (Nat.pos_of_ne_zero hd0)
  obtain hrem0 | hrem_ne := eq_or_ne rem 0
  · exact Nat.dvd_of_mod_eq_zero hrem0
  · exfalso
    have hak_ne : a ^ k ≠ 0 := pow_ne_zero k ha
    have hr_rem : r ^ rem = algebraMap F (AdjoinRoot f) ((a ^ k)⁻¹) := by
      have hmul : algebraMap F (AdjoinRoot f) (a ^ k) * r ^ rem = 1 := by
        calc
          algebraMap F (AdjoinRoot f) (a ^ k) * r ^ rem
            = (r ^ d) ^ k * r ^ rem := by rw [map_pow, hrd]
          _ = r ^ (d * k + rem) := by rw [← pow_mul, ← pow_add]
          _ = 1 := by rw [hdiv_mod, hu_pow]
      calc
        r ^ rem = algebraMap F (AdjoinRoot f) ((a ^ k)⁻¹) *
            (algebraMap F (AdjoinRoot f) (a ^ k) * r ^ rem) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hak_ne, map_one, one_mul]
        _ = algebraMap F (AdjoinRoot f) ((a ^ k)⁻¹) := by rw [hmul, mul_one]
    have hmk0 : AdjoinRoot.mk f (X ^ rem - C ((a ^ k)⁻¹)) = 0 := by
      simp only [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
      exact sub_eq_zero.mpr hr_rem
    have hdvd : f ∣ X ^ rem - C ((a ^ k)⁻¹) := AdjoinRoot.mk_eq_zero.mp hmk0
    have hdeg_le := natDegree_le_of_dvd hdvd
      (X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hrem_ne) ((a ^ k)⁻¹))
    rw [natDegree_X_pow_sub_C, natDegree_X_pow_sub_C] at hdeg_le
    lia

/-- Over a finite field $F$, if $d \ge 2$ and $\gcd(d, |F| - 1) = 1$, then $X^d - a$ is not
irreducible for any $a \in F$. -/
theorem not_irreducible_X_pow_sub_C_of_coprime_card_sub_one {F : Type*} [Field F] [Finite F]
    {d : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime d (Nat.card F - 1)) (a : F) :
    ¬ Irreducible (X ^ d - C a) := by
  intro hirr
  obtain ⟨l, hl, hld⟩ := Nat.exists_prime_and_dvd (by lia : d ≠ 1)
  have hlq := prime_dvd_card_sub_one_of_irreducible_X_pow_sub_C hirr hl hld
  exact hl.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hld hlq)

/-- Over $\mathbb{F}_5$ (`ZMod 5`) with $d = 3$ ($d \ge 2$, $4 \nmid d$, $\gcd(d, 5 - 1) = 1$)
and $a = 2 \neq 0$, $X^3 - 2$ is reducible over $\mathbb{F}_5$. -/
theorem exists_coprime_card_sub_one_and_not_irreducible :
    ∃ (d : ℕ) (a : ZMod 5),
      2 ≤ d ∧ ¬ 4 ∣ d ∧ a ≠ 0 ∧ Nat.Coprime d (Nat.card (ZMod 5) - 1) ∧
        ¬ Irreducible (X ^ d - C a) := by
  have ha0 : (2 : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcard : Nat.card (ZMod 5) = 5 := Nat.card_zmod 5
  have hcop : Nat.Coprime 3 (Nat.card (ZMod 5) - 1) := by rw [hcard]; decide
  exact ⟨3, (2 : ZMod 5), by decide, by decide, ha0, hcop,
    not_irreducible_X_pow_sub_C_of_coprime_card_sub_one (by decide) hcop (2 : ZMod 5)⟩

/-- Over a finite field $F$, for $d \ne 0$ and $a, b \in F^\times$ with equal multiplicative
orders, $X^d - a$ is irreducible over $F$ if and only if $X^d - b$ is irreducible over $F$. -/
theorem irreducible_X_pow_sub_C_iff_of_orderOf_eq {F : Type*} [Field F] [Finite F]
    {d : ℕ} (hd : d ≠ 0) {a b : Fˣ} (hord : orderOf a = orderOf b) :
    Irreducible (X ^ d - C (a : F)) ↔ Irreducible (X ^ d - C (b : F)) := by
  rw [irreducible_X_pow_sub_C_iff_orderOf hd a, irreducible_X_pow_sub_C_iff_orderOf hd b, hord]

/-- Over a finite field $F$, if $4 \nmid d$ and $|F| \not\equiv 3 \pmod 4$ whenever $d$ is even,
then $X^d - a$ is irreducible over $F$ if and only if $X^d + a$ is irreducible over $F$. -/
theorem irreducible_X_pow_sub_C_iff_X_pow_add_C {F : Type*} [Field F] [Finite F]
    {d : ℕ} (hd4 : ¬ 4 ∣ d) (hmod : Even d → Nat.card F % 4 ≠ 3) (a : F) :
    Irreducible (X ^ d - C a) ↔ Irreducible (X ^ d + C a) := by
  have hneg : ∀ c : F, Irreducible (X ^ d - C c) → Irreducible (X ^ d - C (-c)) := by
    intro c
    rw [irreducible_X_pow_sub_C_iff_of_not_four_dvd hd4,
      irreducible_X_pow_sub_C_iff_of_not_four_dvd hd4]
    intro hc l hl hld b hb
    obtain rfl | hl2 := eq_or_ne l 2
    · cases nonempty_fintype F
      have hsq : IsSquare (-1 : F) := by
        rw [FiniteField.isSquare_neg_one_iff, ← Nat.card_eq_fintype_card]
        exact hmod (even_iff_two_dvd.mpr hld)
      obtain ⟨s, hs⟩ := hsq
      refine hc 2 Nat.prime_two hld (s * b) ?_
      have hs2 : s ^ 2 = -1 := by rw [sq, ← hs]
      calc
        (s * b) ^ 2 = s ^ 2 * b ^ 2 := by ring
        _ = (-1) * (-c) := by rw [hs2, hb]
        _ = c := by ring
    · have hodd : Odd l := hl.odd_of_ne_two hl2
      refine hc l hl hld (-b) ?_
      rw [hodd.neg_pow, hb, neg_neg]
  have hadd : (X ^ d + C a : F[X]) = X ^ d - C (-a) := by
    rw [map_neg, sub_neg_eq_add]
  rw [hadd]
  exact ⟨hneg a, fun h ↦ by simpa using hneg (-a) h⟩

/-- Over any field $K$, if $\gcd(d, e) \ne 1$, then $X^d - a^e$ is not irreducible for any
$a \in K$. -/
theorem not_irreducible_X_pow_sub_C_pow_of_gcd_ne_one {K : Type*} [Field K]
    {d e : ℕ} (hgcd : Nat.gcd d e ≠ 1) (a : K) :
    ¬ Irreducible (X ^ d - C (a ^ e)) := by
  obtain rfl | hd0 := eq_or_ne d 0
  · intro hirr
    have hC : (X ^ 0 - C (a ^ e) : K[X]) = C (1 - a ^ e) := by rw [pow_zero, map_sub, map_one]
    exact not_irreducible_C (1 - a ^ e) (hC ▸ hirr)
  · intro hirr
    obtain ⟨l, hl, hlg⟩ := Nat.exists_prime_and_dvd hgcd
    have hld : l ∣ d := dvd_trans hlg (Nat.gcd_dvd_left d e)
    obtain ⟨k, hk⟩ := dvd_trans hlg (Nat.gcd_dvd_right d e)
    refine pow_ne_of_irreducible_X_pow_sub_C hirr hld hl.ne_one (a ^ k) ?_
    rw [← pow_mul, mul_comm k l, ← hk]

/-- Over any field $K$, if $4 \nmid d$ and $\gcd(d, e) = 1$, then $X^d - a$ is irreducible over $K$
if and only if $X^d - a^e$ is irreducible over $K$. -/
theorem irreducible_X_pow_sub_C_iff_X_pow_sub_C_pow {K : Type*} [Field K]
    {d e : ℕ} (hd4 : ¬ 4 ∣ d) (hcop : Nat.Coprime d e) (a : K) :
    Irreducible (X ^ d - C a) ↔ Irreducible (X ^ d - C (a ^ e)) := by
  obtain rfl | hd1 := eq_or_ne d 1
  · simp only [pow_one]
    exact ⟨fun _ ↦ irreducible_X_sub_C (a ^ e), fun _ ↦ irreducible_X_sub_C a⟩
  have he0 : e ≠ 0 := by
    rintro rfl
    exact hd1 (by simpa using hcop)
  obtain rfl | ha := eq_or_ne a 0
  · rw [zero_pow he0]
  rw [irreducible_X_pow_sub_C_iff_of_not_four_dvd hd4,
    irreducible_X_pow_sub_C_iff_of_not_four_dvd hd4]
  constructor
  · intro hirr l hl hld b hb
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [zero_pow hl.ne_zero] at hb
      exact pow_ne_zero e ha hb.symm
    obtain ⟨m, hm⟩ := hld
    let ua : Kˣ := Units.mk0 a ha
    let ub : Kˣ := Units.mk0 b hb0
    have hub : ub ^ (l : ℤ) = ua ^ (e : ℤ) := by
      ext
      simpa [ua, ub] using hb
    have hbez : (d : ℤ) * Nat.gcdA d e + (e : ℤ) * Nat.gcdB d e = 1 := by
      simpa [hcop.gcd_eq_one] using (Nat.gcd_eq_gcd_ab d e).symm
    let uc : Kˣ := ua ^ ((m : ℤ) * Nat.gcdA d e) * ub ^ Nat.gcdB d e
    have huc : uc ^ l = ua := by
      have huc_z : uc ^ (l : ℤ) = ua := by
        calc
          uc ^ (l : ℤ)
            = (ua ^ ((m : ℤ) * Nat.gcdA d e)) ^ (l : ℤ) *
                (ub ^ Nat.gcdB d e) ^ (l : ℤ) := mul_zpow _ _ (l : ℤ)
          _ = ua ^ (((l : ℤ) * (m : ℤ)) * Nat.gcdA d e) *
                (ub ^ (l : ℤ)) ^ Nat.gcdB d e := by
            rw [← zpow_mul, ← zpow_mul, ← zpow_mul]
            ring_nf
          _ = ua ^ ((d : ℤ) * Nat.gcdA d e) * (ua ^ (e : ℤ)) ^ Nat.gcdB d e := by
            have hdm : (l : ℤ) * (m : ℤ) = (d : ℤ) := by exact_mod_cast hm.symm
            rw [hdm, hub]
          _ = ua ^ ((d : ℤ) * Nat.gcdA d e + (e : ℤ) * Nat.gcdB d e) := by
            rw [← zpow_mul, ← zpow_add]
          _ = ua := by rw [hbez, zpow_one]
      simpa using huc_z
    exact hirr l hl ⟨m, hm⟩ (uc : K) (by simpa [ua] using congrArg Units.val huc)
  · intro hirr l hl hld b hb
    refine hirr l hl hld (b ^ e) ?_
    rw [← pow_mul, mul_comm e l, pow_mul, hb]

/-- Over any field $K$, if $4 \nmid d$ and $b \ne 0$, then $X^d - a$ is irreducible over $K$ if and
only if $X^d - a b^{\hat d}$ is irreducible over $K$, where
$\hat d = \prod_{l \in d.\mathrm{primeFactors}} l$ is the product of the distinct prime factors of
$d$. -/
theorem irreducible_X_pow_sub_C_iff_mul_pow_primeFactors_prod {K : Type*} [Field K]
    {d : ℕ} (hd4 : ¬ 4 ∣ d) (a : K) {b : K} (hb : b ≠ 0) :
    Irreducible (X ^ d - C a) ↔ Irreducible (X ^ d - C (a * b ^ (d.primeFactors.prod id))) := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hd4 (dvd_zero 4)
  rw [irreducible_X_pow_sub_C_iff_of_not_four_dvd hd4,
    irreducible_X_pow_sub_C_iff_of_not_four_dvd hd4]
  constructor
  · intro ha l hl hld c hc
    have hl_mem : l ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hl, hld, hd0⟩
    obtain ⟨k, hk⟩ : l ∣ d.primeFactors.prod id := Finset.dvd_prod_of_mem id hl_mem
    refine ha l hl hld (c * (b⁻¹) ^ k) ?_
    have hbk : b ^ (d.primeFactors.prod id) = (b ^ k) ^ l := by
      rw [hk, mul_comm l k, pow_mul]
    have hbinv : ((b⁻¹) ^ k) ^ l * (b ^ k) ^ l = 1 := by
      rw [← mul_pow, ← mul_pow, inv_mul_cancel₀ hb, one_pow, one_pow]
    calc
      (c * (b⁻¹) ^ k) ^ l = c ^ l * ((b⁻¹) ^ k) ^ l := mul_pow _ _ l
      _ = a * (b ^ k) ^ l * ((b⁻¹) ^ k) ^ l := by rw [hc, hbk]
      _ = a * (((b⁻¹) ^ k) ^ l * (b ^ k) ^ l) := by ring
      _ = a := by rw [hbinv, mul_one]
  · intro hab l hl hld c hc
    have hl_mem : l ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hl, hld, hd0⟩
    obtain ⟨k, hk⟩ : l ∣ d.primeFactors.prod id := Finset.dvd_prod_of_mem id hl_mem
    refine hab l hl hld (c * b ^ k) ?_
    rw [mul_pow, hc, ← pow_mul, mul_comm k l, ← hk]

/-- Over any field $K$, if $4 \nmid d_1$, $4 \nmid d_2$, and $d_1, d_2$ have the same prime
divisors, then $X^{d_1} - a$ is irreducible over $K$ if and only if $X^{d_2} - a$ is irreducible
over $K$. -/
theorem irreducible_X_pow_sub_C_iff_of_prime_dvd_iff {K : Type*} [Field K]
    {d₁ d₂ : ℕ} (hd₁ : ¬ 4 ∣ d₁) (hd₂ : ¬ 4 ∣ d₂)
    (hprimes : ∀ l : ℕ, l.Prime → (l ∣ d₁ ↔ l ∣ d₂)) (a : K) :
    Irreducible (X ^ d₁ - C a) ↔ Irreducible (X ^ d₂ - C a) := by
  rw [irreducible_X_pow_sub_C_iff_of_not_four_dvd hd₁,
    irreducible_X_pow_sub_C_iff_of_not_four_dvd hd₂]
  exact forall_congr' fun l ↦ imp_congr_right fun hl ↦ imp_congr (hprimes l hl) Iff.rfl

/-- Over any field $K$, if $4 \nmid d_1$, $4 \nmid d_2$, and
$d_1.\mathrm{primeFactors} = d_2.\mathrm{primeFactors}$, then $X^{d_1} - a$ is irreducible over $K$
if and only if $X^{d_2} - a$ is irreducible over $K$. -/
theorem irreducible_X_pow_sub_C_iff_of_primeFactors_eq {K : Type*} [Field K]
    {d₁ d₂ : ℕ} (hd₁ : ¬ 4 ∣ d₁) (hd₂ : ¬ 4 ∣ d₂)
    (hpf : d₁.primeFactors = d₂.primeFactors) (a : K) :
    Irreducible (X ^ d₁ - C a) ↔ Irreducible (X ^ d₂ - C a) := by
  have hd₁0 : d₁ ≠ 0 := by rintro rfl; exact hd₁ (dvd_zero 4)
  have hd₂0 : d₂ ≠ 0 := by rintro rfl; exact hd₂ (dvd_zero 4)
  refine irreducible_X_pow_sub_C_iff_of_prime_dvd_iff hd₁ hd₂ (fun l hl ↦ ?_) a
  have hmem : l ∈ d₁.primeFactors ↔ l ∈ d₂.primeFactors := by rw [hpf]
  simpa [Nat.mem_primeFactors, hl, hd₁0, hd₂0] using hmem

/-- Over any field $K$, if $4 \nmid d_1$, $4 \nmid d_2$, $\gcd(d_1, d_2) = 1$, and
$a_1, a_2 \in K$ are nonzero, then $X^{d_1 d_2} - a_1^{d_2} a_2^{d_1}$ is irreducible over $K$ if
and only if both $X^{d_1} - a_1$ and $X^{d_2} - a_2$ are irreducible over $K$. -/
theorem irreducible_X_pow_mul_sub_C_mul_iff {K : Type*} [Field K]
    {d₁ d₂ : ℕ} (hd₁ : ¬ 4 ∣ d₁) (hd₂ : ¬ 4 ∣ d₂) (hcop : Nat.Coprime d₁ d₂)
    {a₁ a₂ : K} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    Irreducible (X ^ (d₁ * d₂) - C (a₁ ^ d₂ * a₂ ^ d₁)) ↔
      Irreducible (X ^ d₁ - C a₁) ∧ Irreducible (X ^ d₂ - C a₂) := by
  have hd12 : ¬ 4 ∣ d₁ * d₂ := by
    intro h4
    by_cases h2 : 2 ∣ d₁
    · have hn2 : ¬ 2 ∣ d₂ := fun h2' ↦
        Nat.Prime.not_dvd_one Nat.prime_two (hcop.gcd_eq_one ▸ Nat.dvd_gcd h2 h2')
      have hcop4 : Nat.Coprime 4 d₂ := by
        change Nat.Coprime (2 ^ 2) d₂
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr hn2).pow_left 2
      exact hd₁ (hcop4.dvd_of_dvd_mul_right h4)
    · have hcop4 : Nat.Coprime 4 d₁ := by
        change Nat.Coprime (2 ^ 2) d₁
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2).pow_left 2
      exact hd₂ (hcop4.dvd_of_dvd_mul_left h4)
  constructor
  · intro hirr
    rw [irreducible_X_pow_sub_C_iff_of_not_four_dvd hd12] at hirr
    constructor
    · rw [irreducible_X_pow_sub_C_iff_of_not_four_dvd hd₁]
      intro l hl hld₁ b hb
      obtain ⟨m₁, hm₁⟩ := hld₁
      refine hirr l hl (dvd_mul_of_dvd_left ⟨m₁, hm₁⟩ d₂) (b ^ d₂ * a₂ ^ m₁) ?_
      rw [mul_pow, ← pow_mul, mul_comm d₂ l, pow_mul, hb, ← pow_mul, mul_comm m₁ l, ← hm₁]
    · rw [irreducible_X_pow_sub_C_iff_of_not_four_dvd hd₂]
      intro l hl hld₂ b hb
      obtain ⟨m₂, hm₂⟩ := hld₂
      refine hirr l hl (dvd_mul_of_dvd_right ⟨m₂, hm₂⟩ d₁) (a₁ ^ m₂ * b ^ d₁) ?_
      rw [mul_pow, ← pow_mul, mul_comm m₂ l, ← hm₂, ← pow_mul, mul_comm d₁ l, pow_mul, hb]
  · rintro ⟨hirr₁, hirr₂⟩
    have hirr₁' : Irreducible (X ^ d₁ - C (a₁ ^ d₂)) :=
      (irreducible_X_pow_sub_C_iff_X_pow_sub_C_pow hd₁ hcop a₁).mp hirr₁
    have hirr₂' : Irreducible (X ^ d₂ - C (a₂ ^ d₁)) :=
      (irreducible_X_pow_sub_C_iff_X_pow_sub_C_pow hd₂ hcop.symm a₂).mp hirr₂
    rw [irreducible_X_pow_sub_C_iff_of_not_four_dvd hd₁] at hirr₁'
    rw [irreducible_X_pow_sub_C_iff_of_not_four_dvd hd₂] at hirr₂'
    rw [irreducible_X_pow_sub_C_iff_of_not_four_dvd hd12]
    intro l hl hld b hb
    rcases hl.dvd_mul.mp hld with hld₁ | hld₂
    · obtain ⟨m₁, hm₁⟩ := hld₁
      have ha₂m : a₂ ^ d₁ = (a₂ ^ m₁) ^ l := by rw [hm₁, mul_comm l m₁, pow_mul]
      have ha₂inv : ((a₂ ^ m₁)⁻¹) ^ l * (a₂ ^ m₁) ^ l = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ (pow_ne_zero m₁ ha₂), one_pow]
      refine hirr₁' l hl ⟨m₁, hm₁⟩ (b * (a₂ ^ m₁)⁻¹) ?_
      calc
        (b * (a₂ ^ m₁)⁻¹) ^ l = b ^ l * ((a₂ ^ m₁)⁻¹) ^ l := mul_pow _ _ l
        _ = a₁ ^ d₂ * (a₂ ^ m₁) ^ l * ((a₂ ^ m₁)⁻¹) ^ l := by rw [hb, ha₂m]
        _ = a₁ ^ d₂ * (((a₂ ^ m₁)⁻¹) ^ l * (a₂ ^ m₁) ^ l) := by ring
        _ = a₁ ^ d₂ := by rw [ha₂inv, mul_one]
    · obtain ⟨m₂, hm₂⟩ := hld₂
      have ha₁m : a₁ ^ d₂ = (a₁ ^ m₂) ^ l := by rw [hm₂, mul_comm l m₂, pow_mul]
      have ha₁inv : ((a₁ ^ m₂)⁻¹) ^ l * (a₁ ^ m₂) ^ l = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ (pow_ne_zero m₂ ha₁), one_pow]
      refine hirr₂' l hl ⟨m₂, hm₂⟩ (b * (a₁ ^ m₂)⁻¹) ?_
      calc
        (b * (a₁ ^ m₂)⁻¹) ^ l = b ^ l * ((a₁ ^ m₂)⁻¹) ^ l := mul_pow _ _ l
        _ = (a₁ ^ m₂) ^ l * a₂ ^ d₁ * ((a₁ ^ m₂)⁻¹) ^ l := by rw [hb, ha₁m]
        _ = a₂ ^ d₁ * (((a₁ ^ m₂)⁻¹) ^ l * (a₁ ^ m₂) ^ l) := by ring
        _ = a₂ ^ d₁ := by rw [ha₁inv, mul_one]

/-- Over $\mathbb{F}_7$, with $d_1 = 3$, $d_2 = 2$, $a_1 = 2$, and $a_2 = 1$, all hypotheses
$d_1, d_2 \ge 2$, $\gcd(d_1, d_2) = 1$, $4 \nmid d_1$, $4 \nmid d_2$, and $a_1, a_2 \ne 0$ hold,
yet $X^{d_1 d_1} - a_1^{d_2} a_2^{d_1}$ is irreducible over $\mathbb{F}_7$ while $X^{d_2} - a_2$ is
reducible over $\mathbb{F}_7$. -/
theorem exists_irreducible_X_pow_mul_self_and_not_irreducible :
    ∃ (d₁ d₂ : ℕ) (a₁ a₂ : ZMod 7),
      2 ≤ d₁ ∧ 2 ≤ d₂ ∧ Nat.Coprime d₁ d₂ ∧ ¬ 4 ∣ d₁ ∧ ¬ 4 ∣ d₂ ∧ a₁ ≠ 0 ∧ a₂ ≠ 0 ∧
        Irreducible (X ^ (d₁ * d₁) - C (a₁ ^ d₂ * a₂ ^ d₁)) ∧
        ¬ Irreducible (X ^ d₂ - C a₂) := by
  have hcube : ∀ b : ZMod 7, b ^ 3 ≠ (2 : ZMod 7) ^ 2 * (1 : ZMod 7) ^ 3 := by decide
  refine ⟨3, 2, (2 : ZMod 7), (1 : ZMod 7), by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_⟩
  · have : Fact (Nat.Prime 7) := ⟨by decide⟩
    rw [irreducible_X_pow_sub_C_iff_of_not_four_dvd (by decide : ¬ 4 ∣ 3 * 3)]
    intro l hl hl9
    have hl3 : l ∣ 3 := hl.dvd_of_dvd_pow (show l ∣ 3 ^ 2 from hl9)
    have hle : l = 3 := (Nat.prime_three.eq_one_or_self_of_dvd l hl3).resolve_left hl.ne_one
    subst hle
    exact hcube
  · have : Fact (Nat.Prime 7) := ⟨by decide⟩
    intro hirr
    exact pow_ne_of_irreducible_X_pow_sub_C hirr (dvd_refl 2) (by decide) 1 (one_pow 2)

end Papers.arxiv_2212_10518
