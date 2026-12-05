module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael E. Zieve,
"A note on the paper arXiv:2207.13335", arXiv:2208.01601 (v1),
https://arxiv.org/abs/2208.01601. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.FieldTheory.Finite.Extension
import Papers.arxiv_2208_01601.BinaryValuation
import TauCeti.FieldTheory.Finite.RootsOfUnity

/-!
# Niho Trinomial Bijections on the Unit Circle of Even-Characteristic Quadratic Finite Fields

For positive integers $k$ and $\ell$, write $q = 2^k$, $Q = 2^\ell$, and let $\mathrm{ord}_2(n)$
(`padicValNat 2 n`) denote the largest $i \in \mathbb{N}$ such that $2^i \mid n$. Over any finite
field $F$ of cardinality $q^2 = (2^k)^2$, the group of $(q + 1)$-th roots of unity is the unit
circle $\mu_{q + 1} = \{u \in F \mid u^{2^k + 1} = 1\}$.

Using the binary-valuation coprimality criteria from `Papers.arxiv_2208_01601.BinaryValuation`
together with characteristic-$2$ and $\mathbb{F}_4$-Möbius conjugation in a quadratic extension,
this module establishes:
1. **Niho trinomial permutations of $\mu_{q + 1}$**: $u \mapsto (X^{Q + 1} D(X)^{q - 1})(u)$
   permutes $\mu_{q + 1}$ whenever either $\mathrm{ord}_2(\ell) \le \mathrm{ord}_2(k)$ and
   $D(X) = X^{Q + 1} + X + 1$, or $\mathrm{ord}_2(\ell) \ne \mathrm{ord}_2(k)$ and
   $D(X) = X^Q + X + 1$.
2. **Concrete `GaloisField 2 (2 * k)` specializations and sharpness witnesses**: instantiations on
   `GaloisField 2 (2 * k)` alongside counterexamples on `GaloisField 2 2` ($\mathbb{F}_4$, $\mu_3$)
   showing that both binary-valuation hypotheses are sharp.

## Main declarations

- `Papers.arxiv_2208_01601.bijOn_trinomial_pow_add_one_of_padicValNat_le`: bijection of
  $X^{2^\ell + 1} (X^{2^\ell + 1} + X + 1)^{2^k - 1}$ on $\{u \in F \mid u^{2^k + 1} = 1\}$ when
  $\mathrm{ord}_2(\ell) \le \mathrm{ord}_2(k)$.
- `Papers.arxiv_2208_01601.bijOn_trinomial_pow_of_padicValNat_ne`: bijection of
  $X^{2^\ell + 1} (X^{2^\ell} + X + 1)^{2^k - 1}$ on $\{u \in F \mid u^{2^k + 1} = 1\}$ when
  $\mathrm{ord}_2(\ell) \ne \mathrm{ord}_2(k)$.
- `Papers.arxiv_2208_01601.bijOn_niho_trinomial_of_cases`: unified disjunction form of the Niho
  trinomial unit-circle bijection.
- `Papers.arxiv_2208_01601.bijOn_trinomial_pow_add_one_of_padicValNat_le_galoisField`,
  `Papers.arxiv_2208_01601.bijOn_trinomial_pow_of_padicValNat_ne_galoisField`,
  `Papers.arxiv_2208_01601.bijOn_niho_trinomial_of_cases_galoisField`: concrete specializations to
  `GaloisField 2 (2 * k)`.
- `Papers.arxiv_2208_01601.not_bijOn_trinomial_pow_add_one_one_two`,
  `Papers.arxiv_2208_01601.not_bijOn_trinomial_pow_one_one`: sharpness counterexamples on
  `GaloisField 2 2`.

## Source correspondence

- `main.tex`:
  - : `Papers.arxiv_2208_01601.bijOn_trinomial_pow_add_one_of_padicValNat_le`,
    `Papers.arxiv_2208_01601.bijOn_trinomial_pow_add_one_of_padicValNat_le_galoisField`,
    `Papers.arxiv_2208_01601.not_bijOn_trinomial_pow_add_one_one_two`.
  - : `Papers.arxiv_2208_01601.bijOn_trinomial_pow_of_padicValNat_ne`,
    `Papers.arxiv_2208_01601.bijOn_trinomial_pow_of_padicValNat_ne_galoisField`,
    `Papers.arxiv_2208_01601.not_bijOn_trinomial_pow_one_one`.
  - : `Papers.arxiv_2208_01601.bijOn_niho_trinomial_of_cases`,
    `Papers.arxiv_2208_01601.bijOn_niho_trinomial_of_cases_galoisField`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_01601

open Polynomial

section Helpers

private lemma pos_of_natCard_eq_two_pow_sq {F : Type*} [Field F] [Finite F] {k : ℕ}
    (hq : Nat.card F = (2 ^ k) ^ 2) : 0 < k := by
  by_contra! hk
  have hk0 : k = 0 := by omega
  subst hk0
  simp only [pow_zero, one_pow] at hq
  exact absurd hq Finite.one_lt_card.ne'

private lemma charP_two_of_natCard_eq_two_pow_sq {F : Type*} [Field F] [Finite F] {k : ℕ}
    (hq : Nat.card F = (2 ^ k) ^ 2) : CharP F 2 := by
  have hk : 0 < k := pos_of_natCard_eq_two_pow_sq hq
  let p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  have : Fact p.Prime := ⟨hp⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  have hpf : p ^ Module.finrank (ZMod p) F = (2 ^ k) ^ 2 :=
    (FiniteField.pow_finrank_eq_natCard p F).trans hq
  have hfin_ne : Module.finrank (ZMod p) F ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hpf
    have hge : 2 ≤ 2 ^ k := Nat.le_self_pow hk.ne' 2
    nlinarith
  have hp_dvd : p ∣ (2 ^ k) ^ 2 := hpf ▸ dvd_pow_self p hfin_ne
  have hp2 : p = 2 :=
    (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow hp_dvd))
  exact ringChar.of_eq hp2

private lemma even_two_pow_eq_three_mul_add_one {m : ℕ} (hm : Even m) :
    ∃ c : ℕ, 2 ^ m = 3 * c + 1 := by
  rcases hm with ⟨j, rfl⟩
  induction j with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    rcases ih with ⟨c, hc⟩
    refine ⟨4 * c + 1, ?_⟩
    have hexp : j + 1 + (j + 1) = (j + j) + 2 := by omega
    rw [hexp, pow_add, hc]
    ring

private lemma odd_two_pow_eq_three_mul_add_two {m : ℕ} (hm : Odd m) :
    ∃ c : ℕ, 2 ^ m = 3 * c + 2 := by
  rcases hm with ⟨j, rfl⟩
  obtain ⟨c, hc⟩ := even_two_pow_eq_three_mul_add_one ⟨j, two_mul j⟩
  refine ⟨2 * c, ?_⟩
  rw [pow_add, pow_one, hc]
  ring

private lemma pow_two_pow_of_cube_eq_one_of_even {M : Type*} [Monoid M] {x : M}
    (hx : x ^ 3 = 1) {m : ℕ} (hm : Even m) : x ^ 2 ^ m = x := by
  obtain ⟨c, hc⟩ := even_two_pow_eq_three_mul_add_one hm
  rw [hc, pow_add, pow_mul, hx, one_pow, one_mul, pow_one]

private lemma pow_two_pow_of_cube_eq_one_of_odd {M : Type*} [Monoid M] {x : M}
    (hx : x ^ 3 = 1) {m : ℕ} (hm : Odd m) : x ^ 2 ^ m = x ^ 2 := by
  obtain ⟨c, hc⟩ := odd_two_pow_eq_three_mul_add_two hm
  rw [hc, pow_add, pow_mul, hx, one_pow, one_mul]

private lemma add_omega_pow_two_pow_of_even {L : Type*} [Field L] [CharP L 2]
    {ω : L} (hω3 : ω ^ 3 = 1) {ℓ : ℕ} (hℓe : Even ℓ) (x : L) :
    (x + ω) ^ 2 ^ ℓ = x ^ 2 ^ ℓ + ω ∧ (x + ω ^ 2) ^ 2 ^ ℓ = x ^ 2 ^ ℓ + ω ^ 2 := by
  have hωQ : ω ^ 2 ^ ℓ = ω := pow_two_pow_of_cube_eq_one_of_even hω3 hℓe
  refine ⟨by rw [add_pow_char_pow x ω 2 ℓ, hωQ], ?_⟩
  rw [add_pow_char_pow x (ω ^ 2) 2 ℓ, ← pow_mul, mul_comm, pow_mul, hωQ]

private lemma add_omega_pow_two_pow_of_odd {L : Type*} [Field L] [CharP L 2]
    {ω : L} (hω3 : ω ^ 3 = 1) {ℓ : ℕ} (hℓo : Odd ℓ) (x : L) :
    (x + ω) ^ 2 ^ ℓ = x ^ 2 ^ ℓ + ω ^ 2 ∧ (x + ω ^ 2) ^ 2 ^ ℓ = x ^ 2 ^ ℓ + ω := by
  have hωQ : ω ^ 2 ^ ℓ = ω ^ 2 := pow_two_pow_of_cube_eq_one_of_odd hω3 hℓo
  refine ⟨by rw [add_pow_char_pow x ω 2 ℓ, hωQ], ?_⟩
  rw [add_pow_char_pow x (ω ^ 2) 2 ℓ, ← pow_mul, mul_comm, pow_mul, hωQ, ← pow_mul,
    show 2 * 2 = 3 + 1 by rfl, pow_add, hω3, one_mul, pow_one]

private lemma odd_of_cube_eq_one_of_pow_two_pow_add_one_eq_one {M : Type*} [Monoid M] {x : M}
    {k : ℕ} (hx3 : x ^ 3 = 1) (hxk : x ^ (2 ^ k + 1) = 1) (hx1 : x ≠ 1) : Odd k := by
  refine Nat.not_even_iff_odd.mp fun hke ↦ hx1 ?_
  have hxk' : x ^ 2 = 1 := by
    rw [pow_add, pow_two_pow_of_cube_eq_one_of_even hx3 hke, pow_one, ← sq] at hxk
    exact hxk
  have h3 : x ^ 2 * x = 1 := (pow_succ x 2).symm.trans hx3
  rwa [hxk', one_mul] at h3

private lemma unit_circle_ne_zero_and_pow_eq_inv {K : Type*} [Field K] {q : ℕ} {u : K}
    (hu : u ^ (q + 1) = 1) : u ≠ 0 ∧ u ^ q = u⁻¹ := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.succ_ne_zero q)] at hu
    exact zero_ne_one hu
  refine ⟨hu0, eq_inv_of_mul_eq_one_left ?_⟩
  rwa [← pow_succ]

private lemma sq_add_self_add_one_eq_zero_of_pow_eq_add_one {K : Type*} [Field K] [CharP K 2]
    {k m : ℕ} {u : K} (hu : u ^ (2 ^ k + 1) = 1) (hm : u ^ m = u + 1) :
    u ^ 2 + u + 1 = 0 := by
  obtain ⟨hu0, huq⟩ := unit_circle_ne_zero_and_pow_eq_inv hu
  have hpow : (u⁻¹) ^ m = u⁻¹ + 1 := by
    calc (u⁻¹) ^ m = (u ^ 2 ^ k) ^ m := by rw [huq]
      _ = (u ^ m) ^ 2 ^ k := by rw [← pow_mul, mul_comm, pow_mul]
      _ = (u + 1) ^ 2 ^ k := by rw [hm]
      _ = u ^ 2 ^ k + 1 ^ 2 ^ k := add_pow_char_pow u 1 2 k
      _ = u⁻¹ + 1 := by rw [huq, one_pow]
  have hcancel : (u⁻¹) ^ m * u ^ m = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hu0, one_pow]
  have hu_eq : u = (u + 1) * (u + 1) := by
    calc u = 1 * u := (one_mul u).symm
      _ = (u⁻¹) ^ m * u ^ m * u := by rw [hcancel]
      _ = ((u⁻¹ + 1) * u) * u ^ m := by rw [hpow]; ring
      _ = (1 + u) * (u + 1) := by rw [add_mul, inv_mul_cancel₀ hu0, one_mul, hm]
      _ = (u + 1) * (u + 1) := by rw [add_comm 1 u]
  linear_combination -hu_eq

private lemma cube_eq_one_and_ne_one_of_sq_add_self_add_one_eq_zero {K : Type*} [Field K]
    [CharP K 2] {u : K} (h : u ^ 2 + u + 1 = 0) : u ^ 3 = 1 ∧ u ≠ 1 := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have h3 : u ^ 3 = 1 := by
    apply eq_of_sub_eq_zero
    linear_combination (u + 1) * h - (u ^ 2 + u + 1) * h2
  refine ⟨h3, ?_⟩
  rintro rfl
  have h10 : (1 : K) = 0 := by linear_combination h - h2
  exact one_ne_zero h10

private lemma eval_trinomial_pow_add_one_ne_zero {F : Type*} [Field F] [CharP F 2]
    {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (hord : padicValNat 2 ℓ ≤ padicValNat 2 k)
    {u : F} (hu : u ^ (2 ^ k + 1) = 1) :
    u ^ (2 ^ ℓ + 1) + u + 1 ≠ 0 := by
  intro hzero
  have hm : u ^ (2 ^ ℓ + 1) = u + 1 := by
    apply eq_of_sub_eq_zero
    linear_combination hzero - (u + 1) * (CharTwo.two_eq_zero (R := F))
  have hquad := sq_add_self_add_one_eq_zero_of_pow_eq_add_one hu hm
  obtain ⟨hu3, hu1⟩ := cube_eq_one_and_ne_one_of_sq_add_self_add_one_eq_zero hquad
  have hk_odd : Odd k := odd_of_cube_eq_one_of_pow_two_pow_add_one_eq_one hu3 hu hu1
  have hval_k : padicValNat 2 k = 0 := (padicValNat_two_eq_zero_iff_odd hk).mpr hk_odd
  have hval_ℓ : padicValNat 2 ℓ = 0 := Nat.eq_zero_of_le_zero (hord.trans_eq hval_k)
  have hℓ_odd : Odd ℓ := (padicValNat_two_eq_zero_iff_odd hℓ).mp hval_ℓ
  have huQ : u ^ (2 ^ ℓ + 1) = 1 := by
    rw [pow_add, pow_two_pow_of_cube_eq_one_of_odd hu3 hℓ_odd, pow_one, ← pow_succ, hu3]
  have hu0 : u = 0 := by
    linear_combination hzero - huQ - (CharTwo.two_eq_zero (R := F))
  exact (unit_circle_ne_zero_and_pow_eq_inv hu).1 hu0

private lemma eval_trinomial_pow_ne_zero {F : Type*} [Field F] [CharP F 2]
    {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (hord : padicValNat 2 ℓ ≠ padicValNat 2 k)
    {u : F} (hu : u ^ (2 ^ k + 1) = 1) :
    u ^ 2 ^ ℓ + u + 1 ≠ 0 := by
  intro hzero
  have hm : u ^ 2 ^ ℓ = u + 1 := by
    apply eq_of_sub_eq_zero
    linear_combination hzero - (u + 1) * (CharTwo.two_eq_zero (R := F))
  have hquad := sq_add_self_add_one_eq_zero_of_pow_eq_add_one hu hm
  obtain ⟨hu3, hu1⟩ := cube_eq_one_and_ne_one_of_sq_add_self_add_one_eq_zero hquad
  have hk_odd : Odd k := odd_of_cube_eq_one_of_pow_two_pow_add_one_eq_one hu3 hu hu1
  have hval_k : padicValNat 2 k = 0 := (padicValNat_two_eq_zero_iff_odd hk).mpr hk_odd
  have hval_ℓ : padicValNat 2 ℓ ≠ 0 := fun h0 ↦ hord (h0.trans hval_k.symm)
  have hℓ_even : Even ℓ := (padicValNat_two_ne_zero_iff_even hℓ).mp hval_ℓ
  have huQ : u ^ 2 ^ ℓ = u := pow_two_pow_of_cube_eq_one_of_even hu3 hℓ_even
  have h10 : (1 : F) = 0 := by
    have hzero' : u + u + 1 = 0 := by rwa [huQ] at hzero
    linear_combination hzero' - u * (CharTwo.two_eq_zero (R := F))
  exact one_ne_zero h10

private lemma mapsTo_unit_circle_of_eval_ne_zero {F : Type*} [Field F] [Finite F]
    {k m : ℕ} {D : F[X]} (hq : Nat.card F = (2 ^ k) ^ 2)
    (hD : ∀ u : F, u ^ (2 ^ k + 1) = 1 → D.eval u ≠ 0) :
    Set.MapsTo (fun u : F ↦ (X ^ m * D ^ (2 ^ k - 1)).eval u)
      {u : F | u ^ (2 ^ k + 1) = 1} {u : F | u ^ (2 ^ k + 1) = 1} := by
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = (2 ^ k) ^ 2 := Nat.card_eq_fintype_card.symm.trans hq
  have hexp : (2 ^ k - 1) * (2 ^ k + 1) = Fintype.card F - 1 := by
    rw [hcard, mul_comm]
    simpa only [one_pow] using (Nat.sq_sub_sq (2 ^ k) 1).symm
  intro u hu
  have hu' : u ^ (2 ^ k + 1) = 1 := hu
  change ((X ^ m * D ^ (2 ^ k - 1)).eval u) ^ (2 ^ k + 1) = 1
  simp only [eval_mul, eval_pow, eval_X]
  rw [mul_pow, ← pow_mul, mul_comm m, pow_mul, hu', one_pow, one_mul, ← pow_mul, hexp]
  exact FiniteField.pow_card_sub_one_eq_one (D.eval u) (hD u hu')

private lemma eval_mul_pow_sub_one_eq_div {F : Type*} [Field F] {q m : ℕ} (hq : 1 ≤ q)
    {D : F[X]} {u : F} (hDu : D.eval u ≠ 0) :
    (X ^ m * D ^ (q - 1)).eval u = (u ^ m * (D.eval u) ^ q) / D.eval u := by
  simp only [eval_mul, eval_pow, eval_X]
  rw [eq_div_iff hDu, mul_assoc, ← pow_succ, Nat.sub_add_cancel hq]

private lemma numerator_trinomial_pow_add_one {K : Type*} [Field K] [CharP K 2]
    {k ℓ : ℕ} {u : K} (hu : u ^ (2 ^ k + 1) = 1) :
    u ^ (2 ^ ℓ + 1) * (u ^ (2 ^ ℓ + 1) + u + 1) ^ 2 ^ k = u ^ (2 ^ ℓ + 1) + u ^ 2 ^ ℓ + 1 := by
  obtain ⟨hu0, huq⟩ := unit_circle_ne_zero_and_pow_eq_inv hu
  rw [add_pow_char_pow, add_pow_char_pow, one_pow, ← pow_mul, mul_comm (2 ^ ℓ + 1), pow_mul, huq]
  have h1 : u ^ (2 ^ ℓ + 1) * (u⁻¹) ^ (2 ^ ℓ + 1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hu0, one_pow]
  have h2 : u ^ (2 ^ ℓ + 1) * u⁻¹ = u ^ 2 ^ ℓ := by
    rw [pow_succ, mul_assoc, mul_inv_cancel₀ hu0, mul_one]
  rw [mul_add, mul_add, h1, h2]
  ring

private lemma numerator_trinomial_pow {K : Type*} [Field K] [CharP K 2]
    {k ℓ : ℕ} {u : K} (hu : u ^ (2 ^ k + 1) = 1) :
    u ^ (2 ^ ℓ + 1) * (u ^ 2 ^ ℓ + u + 1) ^ 2 ^ k = u ^ (2 ^ ℓ + 1) + u ^ 2 ^ ℓ + u := by
  obtain ⟨hu0, huq⟩ := unit_circle_ne_zero_and_pow_eq_inv hu
  rw [add_pow_char_pow, add_pow_char_pow, one_pow, ← pow_mul, mul_comm (2 ^ ℓ), pow_mul, huq]
  have h1 : u ^ (2 ^ ℓ + 1) * (u⁻¹) ^ 2 ^ ℓ = u := by
    rw [pow_add, pow_one, mul_right_comm, ← mul_pow, mul_inv_cancel₀ hu0, one_pow, one_mul]
  have h2 : u ^ (2 ^ ℓ + 1) * u⁻¹ = u ^ 2 ^ ℓ := by
    rw [pow_succ, mul_assoc, mul_inv_cancel₀ hu0, mul_one]
  rw [mul_add, mul_add, h1, h2]
  ring

private lemma exists_cube_root_in_quad_ext (F : Type*) [Field F] [Finite F] [CharP F 2]
    {k : ℕ} (hq : Nat.card F = (2 ^ k) ^ 2) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra F L) (_ : CharP L 2) (ω : L),
      ω ^ 3 = 1 ∧ ω ≠ 1 ∧ ω ^ 2 + ω + 1 = 0 := by
  let L := FiniteField.Extension F 2 2
  have instCharL : CharP L 2 := charP_of_injective_algebraMap' F 2
  have hcardL : Nat.card L = 2 ^ (4 * k) := by
    rw [FiniteField.natCard_extension F 2 2, hq]
    ring
  obtain ⟨c, hc⟩ := even_two_pow_eq_three_mul_add_one (m := 4 * k) ⟨2 * k, by ring⟩
  have h3dvd : 3 ∣ Nat.card L - 1 := ⟨c, by omega⟩
  obtain ⟨ω, hω⟩ := TauCeti.exists_isPrimitiveRoot_of_dvd_natCard_sub_one (F := L) h3dvd
  have hω3 : ω ^ 3 = 1 := hω.pow_eq_one
  have hω1 : ω ≠ 1 := hω.ne_one (by decide)
  have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
    calc (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hω3
  have hω2 : ω ^ 2 + ω + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω1)
  exact ⟨L, inferInstance, inferInstance, inferInstance, instCharL, ω, hω3, hω1, hω2⟩

private lemma mobius_cross_eq_iff {L : Type*} [Field L] [CharP L 2] {ω x y : L}
    (hω2 : ω ^ 2 + ω + 1 = 0) :
    (x + ω) * (y + ω ^ 2) = (y + ω) * (x + ω ^ 2) ↔ x = y := by
  have h2 : (2 : L) = 0 := CharTwo.two_eq_zero
  have hdiff : (x + ω) * (y + ω ^ 2) - (y + ω) * (x + ω ^ 2) = x - y := by
    linear_combination (x - y) * hω2 - (x - y) * (ω + 1) * h2
  rw [← sub_eq_zero, hdiff, sub_eq_zero]

private lemma mobius_factors_ne_zero_of_even {L : Type*} [Field L] [CharP L 2]
    {k : ℕ} (hke : Even k) {ω x : L} (hω3 : ω ^ 3 = 1) (hω1 : ω ≠ 1)
    (hx : x ^ (2 ^ k + 1) = 1) :
    x + ω ≠ 0 ∧ x + ω ^ 2 ≠ 0 := by
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hxω : x = ω := CharTwo.add_eq_zero.mp h1
    subst hxω
    exact Nat.not_odd_iff_even.mpr hke
      (odd_of_cube_eq_one_of_pow_two_pow_add_one_eq_one hω3 hx hω1)
  · have hxω2 : x = ω ^ 2 := CharTwo.add_eq_zero.mp h2
    subst hxω2
    have hω2_cube : (ω ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω3, one_pow]
    have hω2_ne1 : ω ^ 2 ≠ 1 := fun hsq1 ↦ hω1 <| by
      have h3 : ω ^ 2 * ω = 1 := (pow_succ ω 2).symm.trans hω3
      rwa [hsq1, one_mul] at h3
    exact Nat.not_odd_iff_even.mpr hke
      (odd_of_cube_eq_one_of_pow_two_pow_add_one_eq_one hω2_cube hx hω2_ne1)

private lemma mul_mobius_pow_of_even {L : Type*} [Field L] [CharP L 2]
    {k : ℕ} (hke : Even k) {ω x y : L} (hω3 : ω ^ 3 = 1)
    (hx : x ^ (2 ^ k + 1) = 1) (hy : y ^ (2 ^ k + 1) = 1) :
    x * y * ((x + ω) * (y + ω ^ 2)) ^ 2 ^ k = (y + ω) * (x + ω ^ 2) := by
  obtain ⟨hx0, hxq⟩ := unit_circle_ne_zero_and_pow_eq_inv hx
  obtain ⟨hy0, hyq⟩ := unit_circle_ne_zero_and_pow_eq_inv hy
  have hNx : x * (x + ω) ^ 2 ^ k = ω * (x + ω ^ 2) := by
    rw [(add_omega_pow_two_pow_of_even hω3 hke x).1, hxq, mul_add, mul_inv_cancel₀ hx0]
    linear_combination -hω3
  have hMy : y * (y + ω ^ 2) ^ 2 ^ k = ω ^ 2 * (y + ω) := by
    rw [(add_omega_pow_two_pow_of_even hω3 hke y).2, hyq, mul_add, mul_inv_cancel₀ hy0]
    linear_combination -hω3
  calc x * y * ((x + ω) * (y + ω ^ 2)) ^ 2 ^ k
      = (x * (x + ω) ^ 2 ^ k) * (y * (y + ω ^ 2) ^ 2 ^ k) := by rw [mul_pow]; ring
    _ = ω ^ 3 * ((y + ω) * (x + ω ^ 2)) := by rw [hNx, hMy]; ring
    _ = (y + ω) * (x + ω ^ 2) := by rw [hω3, one_mul]

private lemma mobius_pow_add_one_eq_of_even {L : Type*} [Field L] [CharP L 2]
    {k : ℕ} (hke : Even k) {ω x y : L} (hω3 : ω ^ 3 = 1)
    (hx : x ^ (2 ^ k + 1) = 1) (hy : y ^ (2 ^ k + 1) = 1) :
    ((x + ω) * (y + ω ^ 2)) ^ (2 ^ k + 1) = ((y + ω) * (x + ω ^ 2)) ^ (2 ^ k + 1) := by
  have hx0 : x ≠ 0 := (unit_circle_ne_zero_and_pow_eq_inv hx).1
  have hy0 : y ≠ 0 := (unit_circle_ne_zero_and_pow_eq_inv hy).1
  have hAq := mul_mobius_pow_of_even hke hω3 hx hy
  have hBq := mul_comm y x ▸ mul_mobius_pow_of_even hke hω3 hy hx
  apply mul_left_cancel₀ (mul_ne_zero hx0 hy0)
  calc x * y * ((x + ω) * (y + ω ^ 2)) ^ (2 ^ k + 1)
      = (x * y * ((x + ω) * (y + ω ^ 2)) ^ 2 ^ k) * ((x + ω) * (y + ω ^ 2)) := by
          rw [pow_succ]; ring
    _ = (x * y * ((y + ω) * (x + ω ^ 2)) ^ 2 ^ k) * ((y + ω) * (x + ω ^ 2)) := by
          rw [hAq, hBq, mul_comm]
    _ = x * y * ((y + ω) * (x + ω ^ 2)) ^ (2 ^ k + 1) := by rw [pow_succ]; ring

private lemma mul_mobius_pow_of_odd {L : Type*} [Field L] [CharP L 2]
    {k : ℕ} (hko : Odd k) {ω x y : L} (hω3 : ω ^ 3 = 1)
    (hx : x ^ (2 ^ k + 1) = 1) (hy : y ^ (2 ^ k + 1) = 1) :
    x * y * ((x + ω) * (y + ω ^ 2)) ^ 2 ^ k = (x + ω) * (y + ω ^ 2) := by
  obtain ⟨hx0, hxq⟩ := unit_circle_ne_zero_and_pow_eq_inv hx
  obtain ⟨hy0, hyq⟩ := unit_circle_ne_zero_and_pow_eq_inv hy
  have hNx : x * (x + ω) ^ 2 ^ k = ω ^ 2 * (x + ω) := by
    rw [(add_omega_pow_two_pow_of_odd hω3 hko x).1, hxq, mul_add, mul_inv_cancel₀ hx0]
    linear_combination -hω3
  have hMy : y * (y + ω ^ 2) ^ 2 ^ k = ω * (y + ω ^ 2) := by
    rw [(add_omega_pow_two_pow_of_odd hω3 hko y).2, hyq, mul_add, mul_inv_cancel₀ hy0]
    linear_combination -hω3
  calc x * y * ((x + ω) * (y + ω ^ 2)) ^ 2 ^ k
      = (x * (x + ω) ^ 2 ^ k) * (y * (y + ω ^ 2) ^ 2 ^ k) := by rw [mul_pow]; ring
    _ = ω ^ 3 * ((x + ω) * (y + ω ^ 2)) := by rw [hNx, hMy]; ring
    _ = (x + ω) * (y + ω ^ 2) := by rw [hω3, one_mul]

private lemma mobius_pow_mul_eq_of_odd {L : Type*} [Field L] [CharP L 2]
    {k : ℕ} (hko : Odd k) {ω x y : L} (hω3 : ω ^ 3 = 1)
    (hx : x ^ (2 ^ k + 1) = 1) (hy : y ^ (2 ^ k + 1) = 1) :
    ((x + ω) * (y + ω ^ 2)) ^ 2 ^ k * ((y + ω) * (x + ω ^ 2)) =
      ((y + ω) * (x + ω ^ 2)) ^ 2 ^ k * ((x + ω) * (y + ω ^ 2)) := by
  have hx0 : x ≠ 0 := (unit_circle_ne_zero_and_pow_eq_inv hx).1
  have hy0 : y ≠ 0 := (unit_circle_ne_zero_and_pow_eq_inv hy).1
  have hAq := mul_mobius_pow_of_odd hko hω3 hx hy
  have hBq := mul_comm y x ▸ mul_mobius_pow_of_odd hko hω3 hy hx
  apply mul_left_cancel₀ (mul_ne_zero hx0 hy0)
  calc x * y * (((x + ω) * (y + ω ^ 2)) ^ 2 ^ k * ((y + ω) * (x + ω ^ 2)))
      = (x * y * ((x + ω) * (y + ω ^ 2)) ^ 2 ^ k) * ((y + ω) * (x + ω ^ 2)) := by ring
    _ = (x * y * ((y + ω) * (x + ω ^ 2)) ^ 2 ^ k) * ((x + ω) * (y + ω ^ 2)) := by
          rw [hAq, hBq, mul_comm]
    _ = x * y * (((y + ω) * (x + ω ^ 2)) ^ 2 ^ k * ((x + ω) * (y + ω ^ 2))) := by ring

private lemma eq_of_pow_eq_of_coprime {K : Type*} [Field K] {a b : K} {m n : ℕ}
    (hm : 0 < m) (hcop : m.Coprime n) (h1 : a ^ m = b ^ m) (h2 : a ^ n = b ^ n) :
    a = b := by
  rcases eq_or_ne b 0 with rfl | hb
  · rw [zero_pow hm.ne'] at h1
    exact (pow_eq_zero_iff hm.ne').mp h1
  have ha : a ≠ 0 := fun ha0 ↦
    hb ((pow_eq_zero_iff hm.ne').mp (h1.symm.trans (by rw [ha0, zero_pow hm.ne'])))
  let z : Kˣ := Units.mk0 (a * b⁻¹) (mul_ne_zero ha (inv_ne_zero hb))
  have hzm : z ^ m = 1 := Units.ext <| by
    simp only [z, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, mul_pow, inv_pow, h1,
      mul_inv_cancel₀ (pow_ne_zero m hb)]
  have hzn : z ^ n = 1 := Units.ext <| by
    simp only [z, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, mul_pow, inv_pow, h2,
      mul_inv_cancel₀ (pow_ne_zero n hb)]
  have hdvd : orderOf z ∣ Nat.gcd m n :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hzm) (orderOf_dvd_of_pow_eq_one hzn)
  rw [hcop.gcd_eq_one, Nat.dvd_one] at hdvd
  have hz1 : a * b⁻¹ = 1 := congrArg Units.val (orderOf_eq_one_iff.mp hdvd)
  exact (mul_inv_eq_one₀ hb).mp hz1

private lemma pow_sub_one_eq_of_pow_mul_eq {K : Type*} [Field K] {a b : K} {m : ℕ}
    (hm : 1 ≤ m) (ha : a ≠ 0) (hb : b ≠ 0) (h : a ^ m * b = b ^ m * a) :
    a ^ (m - 1) = b ^ (m - 1) := by
  apply mul_right_cancel₀ (mul_ne_zero ha hb)
  calc a ^ (m - 1) * (a * b)
      = a ^ (m - 1 + 1) * b := by rw [pow_succ]; ring
    _ = a ^ m * b := by rw [Nat.sub_add_cancel hm]
    _ = b ^ m * a := h
    _ = b ^ (m - 1 + 1) * a := by rw [Nat.sub_add_cancel hm]
    _ = b ^ (m - 1) * (a * b) := by rw [pow_succ]; ring

private lemma mobius_eq_of_pow_add_one_eq {L : Type*} [Field L] [CharP L 2]
    {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) {ω x y : L}
    (hω3 : ω ^ 3 = 1) (hω2 : ω ^ 2 + ω + 1 = 0)
    (hx : x ^ (2 ^ k + 1) = 1) (hy : y ^ (2 ^ k + 1) = 1)
    (heq : ((x + ω) * (y + ω ^ 2)) ^ (2 ^ ℓ + 1) = ((y + ω) * (x + ω ^ 2)) ^ (2 ^ ℓ + 1))
    (hord_even : Even k → padicValNat 2 ℓ ≠ padicValNat 2 k) :
    x = y := by
  set A := (x + ω) * (y + ω ^ 2)
  set B := (y + ω) * (x + ω ^ 2)
  rw [← mobius_cross_eq_iff hω2]
  rcases Nat.even_or_odd k with hke | hko
  · have hcop : (2 ^ ℓ + 1).Coprime (2 ^ k + 1) :=
      (coprime_two_pow_add_one_two_pow_add_one_iff hℓ hk).mpr (hord_even hke)
    exact eq_of_pow_eq_of_coprime (Nat.succ_pos _) hcop heq
      (mobius_pow_add_one_eq_of_even hke hω3 hx hy)
  · rcases eq_or_ne B 0 with hB0 | hB
    · have hA0 : A = 0 :=
        (pow_eq_zero_iff (Nat.succ_ne_zero _)).mp
          (heq.trans (by rw [hB0, zero_pow (Nat.succ_ne_zero _)]))
      exact hA0.trans hB0.symm
    · have hA : A ≠ 0 := fun hA0 ↦
        hB ((pow_eq_zero_iff (Nat.succ_ne_zero _)).mp
          (heq.symm.trans (by rw [hA0, zero_pow (Nat.succ_ne_zero _)])))
      have hqm1 : A ^ (2 ^ k - 1) = B ^ (2 ^ k - 1) :=
        pow_sub_one_eq_of_pow_mul_eq (Nat.one_le_pow k 2 (by decide)) hA hB
          (mobius_pow_mul_eq_of_odd hko hω3 hx hy)
      have hval_k : padicValNat 2 k = 0 := (padicValNat_two_eq_zero_iff_odd hk).mpr hko
      have hcop : (2 ^ k - 1).Coprime (2 ^ ℓ + 1) :=
        (coprime_two_pow_sub_one_two_pow_add_one_iff hk hℓ).mpr (by omega)
      have hq_pos : 0 < 2 ^ k - 1 := by
        have : 2 ≤ 2 ^ k := Nat.le_self_pow hk.ne' 2
        omega
      exact eq_of_pow_eq_of_coprime hq_pos hcop hqm1 heq

private lemma mobius_eq_of_pow_mul_eq_of_even {L : Type*} [Field L] [CharP L 2]
    {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (hke : Even k)
    (hord : padicValNat 2 ℓ ≤ padicValNat 2 k) {ω x y : L}
    (hω3 : ω ^ 3 = 1) (hω1 : ω ≠ 1) (hω2 : ω ^ 2 + ω + 1 = 0)
    (hx : x ^ (2 ^ k + 1) = 1) (hy : y ^ (2 ^ k + 1) = 1)
    (heq : ((x + ω) * (y + ω ^ 2)) ^ 2 ^ ℓ * ((y + ω) * (x + ω ^ 2)) =
      ((y + ω) * (x + ω ^ 2)) ^ 2 ^ ℓ * ((x + ω) * (y + ω ^ 2))) :
    x = y := by
  set A := (x + ω) * (y + ω ^ 2)
  set B := (y + ω) * (x + ω ^ 2)
  rw [← mobius_cross_eq_iff hω2]
  obtain ⟨hxN, hxM⟩ := mobius_factors_ne_zero_of_even hke hω3 hω1 hx
  obtain ⟨hyN, hyM⟩ := mobius_factors_ne_zero_of_even hke hω3 hω1 hy
  have hA : A ≠ 0 := mul_ne_zero hxN hyM
  have hB : B ≠ 0 := mul_ne_zero hyN hxM
  have hQm1 : A ^ (2 ^ ℓ - 1) = B ^ (2 ^ ℓ - 1) :=
    pow_sub_one_eq_of_pow_mul_eq (Nat.one_le_pow ℓ 2 (by decide)) hA hB heq
  have hcop : (2 ^ ℓ - 1).Coprime (2 ^ k + 1) :=
    (coprime_two_pow_sub_one_two_pow_add_one_iff hℓ hk).mpr hord
  have hQ_pos : 0 < 2 ^ ℓ - 1 := by
    have : 2 ≤ 2 ^ ℓ := Nat.le_self_pow hℓ.ne' 2
    omega
  exact eq_of_pow_eq_of_coprime hQ_pos hcop hQm1
    (mobius_pow_add_one_eq_of_even hke hω3 hx hy)

private lemma trinomial_one_mobius_identities {L : Type*} [Field L] [CharP L 2]
    {ℓ : ℕ} {ω x : L} (hω2 : ω ^ 2 + ω + 1 = 0) :
    (x ^ (2 ^ ℓ + 1) + x ^ 2 ^ ℓ + 1) + ω * (x ^ (2 ^ ℓ + 1) + x + 1) =
        ω ^ 2 * (x ^ 2 ^ ℓ + ω ^ 2) * (x + ω) ∧
      (x ^ (2 ^ ℓ + 1) + x ^ 2 ^ ℓ + 1) + ω ^ 2 * (x ^ (2 ^ ℓ + 1) + x + 1) =
        ω * (x ^ 2 ^ ℓ + ω) * (x + ω ^ 2) := by
  have h2 : (2 : L) = 0 := CharTwo.two_eq_zero
  rw [pow_succ x (2 ^ ℓ)]
  refine ⟨?_, ?_⟩
  · linear_combination
      ((x ^ 2 ^ ℓ * x + 1) - (x ^ 2 ^ ℓ + ω * x + ω ^ 2) * (ω - 1)) * hω2 -
        (x ^ 2 ^ ℓ * x + 1) * ω ^ 2 * h2
  · linear_combination
      ((x ^ 2 ^ ℓ * x + 1) - (x ^ 2 ^ ℓ + ω) * (ω - 1)) * hω2 -
        (x ^ 2 ^ ℓ * x + 1) * ω * h2

private lemma trinomial_two_mobius_identities {L : Type*} [Field L] [CharP L 2]
    {ℓ : ℕ} {ω x : L} (hω2 : ω ^ 2 + ω + 1 = 0) :
    (x ^ (2 ^ ℓ + 1) + x ^ 2 ^ ℓ + x) + ω * (x ^ 2 ^ ℓ + x + 1) =
        (x ^ 2 ^ ℓ + ω ^ 2) * (x + ω ^ 2) ∧
      (x ^ (2 ^ ℓ + 1) + x ^ 2 ^ ℓ + x) + ω ^ 2 * (x ^ 2 ^ ℓ + x + 1) =
        (x ^ 2 ^ ℓ + ω) * (x + ω) := by
  have h2 : (2 : L) = 0 := CharTwo.two_eq_zero
  rw [pow_succ x (2 ^ ℓ)]
  refine ⟨?_, ?_⟩
  · linear_combination
      ((x ^ 2 ^ ℓ + x) - ω * (ω - 1)) * hω2 - (x ^ 2 ^ ℓ + x) * ω ^ 2 * h2
  · linear_combination (x ^ 2 ^ ℓ + x) * hω2 - (x ^ 2 ^ ℓ + x) * ω * h2

end Helpers

/-- Over any finite field $F$ of cardinality $(2^k)^2$, if $\ell > 0$ and
$\mathrm{ord}_2(\ell) \le \mathrm{ord}_2(k)$, then evaluating
$X^{2^\ell + 1} (X^{2^\ell + 1} + X + 1)^{2^k - 1}$ induces a bijection from the unit circle
$\{u \in F \mid u^{2^k + 1} = 1\}$ onto itself. -/
theorem bijOn_trinomial_pow_add_one_of_padicValNat_le
    {F : Type*} [Field F] [Finite F] {k ℓ : ℕ} (hℓ : 0 < ℓ)
    (hq : Nat.card F = (2 ^ k) ^ 2) (hord : padicValNat 2 ℓ ≤ padicValNat 2 k) :
    Set.BijOn
      (fun u : F ↦
        ((X : F[X]) ^ (2 ^ ℓ + 1) * (X ^ (2 ^ ℓ + 1) + X + 1) ^ (2 ^ k - 1)).eval u)
      {u : F | u ^ (2 ^ k + 1) = 1} {u : F | u ^ (2 ^ k + 1) = 1} := by
  have hk : 0 < k := pos_of_natCard_eq_two_pow_sq hq
  have _ : CharP F 2 := charP_two_of_natCard_eq_two_pow_sq hq
  set S : Set F := {u : F | u ^ (2 ^ k + 1) = 1}
  let D : F[X] := X ^ (2 ^ ℓ + 1) + X + 1
  have hD_ne : ∀ u : F, u ^ (2 ^ k + 1) = 1 → D.eval u ≠ 0 := fun u hu ↦ by
    simpa [D] using eval_trinomial_pow_add_one_ne_zero hk hℓ hord hu
  have hmaps : Set.MapsTo (fun u : F ↦ (X ^ (2 ^ ℓ + 1) * D ^ (2 ^ k - 1)).eval u) S S :=
    mapsTo_unit_circle_of_eval_ne_zero hq hD_ne
  refine (S.toFinite.injOn_iff_bijOn_of_mapsTo hmaps).mp fun u hu v hv huv ↦ ?_
  have hq1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hdiv : ∀ w : F, w ^ (2 ^ k + 1) = 1 → (X ^ (2 ^ ℓ + 1) * D ^ (2 ^ k - 1)).eval w =
      (w ^ (2 ^ ℓ + 1) + w ^ 2 ^ ℓ + 1) / (w ^ (2 ^ ℓ + 1) + w + 1) := fun w hw ↦ by
    rw [eval_mul_pow_sub_one_eq_div hq1 (hD_ne w hw)]
    simp only [D, eval_add, eval_pow, eval_X, eval_one]
    rw [numerator_trinomial_pow_add_one hw]
  have huv_div : (u ^ (2 ^ ℓ + 1) + u ^ 2 ^ ℓ + 1) / (u ^ (2 ^ ℓ + 1) + u + 1) =
      (v ^ (2 ^ ℓ + 1) + v ^ 2 ^ ℓ + 1) / (v ^ (2 ^ ℓ + 1) + v + 1) :=
    (hdiv u hu).symm.trans (huv.trans (hdiv v hv))
  have hcrossF : (u ^ (2 ^ ℓ + 1) + u ^ 2 ^ ℓ + 1) * (v ^ (2 ^ ℓ + 1) + v + 1) =
      (v ^ (2 ^ ℓ + 1) + v ^ 2 ^ ℓ + 1) * (u ^ (2 ^ ℓ + 1) + u + 1) :=
    (div_eq_div_iff (eval_trinomial_pow_add_one_ne_zero hk hℓ hord hu)
      (eval_trinomial_pow_add_one_ne_zero hk hℓ hord hv)).mp huv_div
  obtain ⟨L, _, _, _, _, ω, hω3, hω1, hω2⟩ := exists_cube_root_in_quad_ext F hq
  let ub : L := algebraMap F L u
  let vb : L := algebraMap F L v
  have hub : ub ^ (2 ^ k + 1) = 1 := by rw [← map_pow, hu, map_one]
  have hvb : vb ^ (2 ^ k + 1) = 1 := by rw [← map_pow, hv, map_one]
  have hcrossL : (ub ^ (2 ^ ℓ + 1) + ub ^ 2 ^ ℓ + 1) * (vb ^ (2 ^ ℓ + 1) + vb + 1) =
      (vb ^ (2 ^ ℓ + 1) + vb ^ 2 ^ ℓ + 1) * (ub ^ (2 ^ ℓ + 1) + ub + 1) := by
    simpa only [ub, vb, map_mul, map_add, map_pow, map_one] using congrArg (algebraMap F L) hcrossF
  obtain ⟨hid_u1, hid_u2⟩ := trinomial_one_mobius_identities (ℓ := ℓ) (x := ub) hω2
  obtain ⟨hid_v1, hid_v2⟩ := trinomial_one_mobius_identities (ℓ := ℓ) (x := vb) hω2
  have hcomb : ((ub ^ (2 ^ ℓ + 1) + ub ^ 2 ^ ℓ + 1) + ω * (ub ^ (2 ^ ℓ + 1) + ub + 1)) *
      ((vb ^ (2 ^ ℓ + 1) + vb ^ 2 ^ ℓ + 1) + ω ^ 2 * (vb ^ (2 ^ ℓ + 1) + vb + 1)) =
      ((vb ^ (2 ^ ℓ + 1) + vb ^ 2 ^ ℓ + 1) + ω * (vb ^ (2 ^ ℓ + 1) + vb + 1)) *
      ((ub ^ (2 ^ ℓ + 1) + ub ^ 2 ^ ℓ + 1) + ω ^ 2 * (ub ^ (2 ^ ℓ + 1) + ub + 1)) := by
    linear_combination (ω ^ 2 - ω) * hcrossL
  rw [hid_u1, hid_v2, hid_v1, hid_u2] at hcomb
  have hprod : (ub ^ 2 ^ ℓ + ω ^ 2) * (vb ^ 2 ^ ℓ + ω) * ((ub + ω) * (vb + ω ^ 2)) =
      (vb ^ 2 ^ ℓ + ω ^ 2) * (ub ^ 2 ^ ℓ + ω) * ((vb + ω) * (ub + ω ^ 2)) := by
    linear_combination hcomb - ((ub ^ 2 ^ ℓ + ω ^ 2) * (vb ^ 2 ^ ℓ + ω) *
      ((ub + ω) * (vb + ω ^ 2)) - (vb ^ 2 ^ ℓ + ω ^ 2) * (ub ^ 2 ^ ℓ + ω) *
      ((vb + ω) * (ub + ω ^ 2))) * hω3
  apply (algebraMap F L).injective
  rcases Nat.even_or_odd ℓ with hℓe | hℓo
  · have hke : Even k := by
      have hvℓ : padicValNat 2 ℓ ≠ 0 := (padicValNat_two_ne_zero_iff_even hℓ).mpr hℓe
      exact (padicValNat_two_ne_zero_iff_even hk).mp (by omega)
    have heq : ((ub + ω) * (vb + ω ^ 2)) ^ 2 ^ ℓ * ((vb + ω) * (ub + ω ^ 2)) =
        ((vb + ω) * (ub + ω ^ 2)) ^ 2 ^ ℓ * ((ub + ω) * (vb + ω ^ 2)) := by
      rw [mul_pow, mul_pow, (add_omega_pow_two_pow_of_even hω3 hℓe ub).1,
        (add_omega_pow_two_pow_of_even hω3 hℓe vb).2,
        (add_omega_pow_two_pow_of_even hω3 hℓe vb).1,
        (add_omega_pow_two_pow_of_even hω3 hℓe ub).2]
      linear_combination -hprod
    exact mobius_eq_of_pow_mul_eq_of_even hk hℓ hke hord hω3 hω1 hω2 hub hvb heq
  · have heq : ((ub + ω) * (vb + ω ^ 2)) ^ (2 ^ ℓ + 1) =
        ((vb + ω) * (ub + ω ^ 2)) ^ (2 ^ ℓ + 1) := by
      rw [pow_succ ((ub + ω) * (vb + ω ^ 2)), pow_succ ((vb + ω) * (ub + ω ^ 2)), mul_pow, mul_pow,
        (add_omega_pow_two_pow_of_odd hω3 hℓo ub).1, (add_omega_pow_two_pow_of_odd hω3 hℓo vb).2,
        (add_omega_pow_two_pow_of_odd hω3 hℓo vb).1, (add_omega_pow_two_pow_of_odd hω3 hℓo ub).2]
      linear_combination hprod
    refine mobius_eq_of_pow_add_one_eq hk hℓ hω3 hω2 hub hvb heq fun hke ↦ ?_
    have hvℓ : padicValNat 2 ℓ = 0 := (padicValNat_two_eq_zero_iff_odd hℓ).mpr hℓo
    have hvk : padicValNat 2 k ≠ 0 := (padicValNat_two_ne_zero_iff_even hk).mpr hke
    omega

/-- Over any finite field $F$ of cardinality $(2^k)^2$, if $\ell > 0$ and
$\mathrm{ord}_2(\ell) \ne \mathrm{ord}_2(k)$, then evaluating
$X^{2^\ell + 1} (X^{2^\ell} + X + 1)^{2^k - 1}$ induces a bijection from the unit circle
$\{u \in F \mid u^{2^k + 1} = 1\}$ onto itself. -/
theorem bijOn_trinomial_pow_of_padicValNat_ne
    {F : Type*} [Field F] [Finite F] {k ℓ : ℕ} (hℓ : 0 < ℓ)
    (hq : Nat.card F = (2 ^ k) ^ 2) (hord : padicValNat 2 ℓ ≠ padicValNat 2 k) :
    Set.BijOn
      (fun u : F ↦
        ((X : F[X]) ^ (2 ^ ℓ + 1) * (X ^ 2 ^ ℓ + X + 1) ^ (2 ^ k - 1)).eval u)
      {u : F | u ^ (2 ^ k + 1) = 1} {u : F | u ^ (2 ^ k + 1) = 1} := by
  have hk : 0 < k := pos_of_natCard_eq_two_pow_sq hq
  have _ : CharP F 2 := charP_two_of_natCard_eq_two_pow_sq hq
  set S : Set F := {u : F | u ^ (2 ^ k + 1) = 1}
  let D : F[X] := X ^ 2 ^ ℓ + X + 1
  have hD_ne : ∀ u : F, u ^ (2 ^ k + 1) = 1 → D.eval u ≠ 0 := fun u hu ↦ by
    simpa [D] using eval_trinomial_pow_ne_zero hk hℓ hord hu
  have hmaps : Set.MapsTo (fun u : F ↦ (X ^ (2 ^ ℓ + 1) * D ^ (2 ^ k - 1)).eval u) S S :=
    mapsTo_unit_circle_of_eval_ne_zero hq hD_ne
  refine (S.toFinite.injOn_iff_bijOn_of_mapsTo hmaps).mp fun u hu v hv huv ↦ ?_
  have hq1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hdiv : ∀ w : F, w ^ (2 ^ k + 1) = 1 → (X ^ (2 ^ ℓ + 1) * D ^ (2 ^ k - 1)).eval w =
      (w ^ (2 ^ ℓ + 1) + w ^ 2 ^ ℓ + w) / (w ^ 2 ^ ℓ + w + 1) := fun w hw ↦ by
    rw [eval_mul_pow_sub_one_eq_div hq1 (hD_ne w hw)]
    simp only [D, eval_add, eval_pow, eval_X, eval_one]
    rw [numerator_trinomial_pow hw]
  have huv_div : (u ^ (2 ^ ℓ + 1) + u ^ 2 ^ ℓ + u) / (u ^ 2 ^ ℓ + u + 1) =
      (v ^ (2 ^ ℓ + 1) + v ^ 2 ^ ℓ + v) / (v ^ 2 ^ ℓ + v + 1) :=
    (hdiv u hu).symm.trans (huv.trans (hdiv v hv))
  have hcrossF : (u ^ (2 ^ ℓ + 1) + u ^ 2 ^ ℓ + u) * (v ^ 2 ^ ℓ + v + 1) =
      (v ^ (2 ^ ℓ + 1) + v ^ 2 ^ ℓ + v) * (u ^ 2 ^ ℓ + u + 1) :=
    (div_eq_div_iff (eval_trinomial_pow_ne_zero hk hℓ hord hu)
      (eval_trinomial_pow_ne_zero hk hℓ hord hv)).mp huv_div
  obtain ⟨L, _, _, _, _, ω, hω3, hω1, hω2⟩ := exists_cube_root_in_quad_ext F hq
  let ub : L := algebraMap F L u
  let vb : L := algebraMap F L v
  have hub : ub ^ (2 ^ k + 1) = 1 := by rw [← map_pow, hu, map_one]
  have hvb : vb ^ (2 ^ k + 1) = 1 := by rw [← map_pow, hv, map_one]
  have hcrossL : (ub ^ (2 ^ ℓ + 1) + ub ^ 2 ^ ℓ + ub) * (vb ^ 2 ^ ℓ + vb + 1) =
      (vb ^ (2 ^ ℓ + 1) + vb ^ 2 ^ ℓ + vb) * (ub ^ 2 ^ ℓ + ub + 1) := by
    simpa only [ub, vb, map_mul, map_add, map_pow, map_one] using congrArg (algebraMap F L) hcrossF
  obtain ⟨hid_u1, hid_u2⟩ := trinomial_two_mobius_identities (ℓ := ℓ) (x := ub) hω2
  obtain ⟨hid_v1, hid_v2⟩ := trinomial_two_mobius_identities (ℓ := ℓ) (x := vb) hω2
  have hcomb : ((ub ^ (2 ^ ℓ + 1) + ub ^ 2 ^ ℓ + ub) + ω * (ub ^ 2 ^ ℓ + ub + 1)) *
      ((vb ^ (2 ^ ℓ + 1) + vb ^ 2 ^ ℓ + vb) + ω ^ 2 * (vb ^ 2 ^ ℓ + vb + 1)) =
      ((vb ^ (2 ^ ℓ + 1) + vb ^ 2 ^ ℓ + vb) + ω * (vb ^ 2 ^ ℓ + vb + 1)) *
      ((ub ^ (2 ^ ℓ + 1) + ub ^ 2 ^ ℓ + ub) + ω ^ 2 * (ub ^ 2 ^ ℓ + ub + 1)) := by
    linear_combination (ω ^ 2 - ω) * hcrossL
  rw [hid_u1, hid_v2, hid_v1, hid_u2] at hcomb
  have hprod : (ub ^ 2 ^ ℓ + ω ^ 2) * (vb ^ 2 ^ ℓ + ω) * ((vb + ω) * (ub + ω ^ 2)) =
      (vb ^ 2 ^ ℓ + ω ^ 2) * (ub ^ 2 ^ ℓ + ω) * ((ub + ω) * (vb + ω ^ 2)) := by
    linear_combination hcomb
  apply (algebraMap F L).injective
  rcases Nat.even_or_odd ℓ with hℓe | hℓo
  · have heq : ((ub + ω) * (vb + ω ^ 2)) ^ (2 ^ ℓ + 1) =
        ((vb + ω) * (ub + ω ^ 2)) ^ (2 ^ ℓ + 1) := by
      rw [pow_succ ((ub + ω) * (vb + ω ^ 2)), pow_succ ((vb + ω) * (ub + ω ^ 2)), mul_pow, mul_pow,
        (add_omega_pow_two_pow_of_even hω3 hℓe ub).1, (add_omega_pow_two_pow_of_even hω3 hℓe vb).2,
        (add_omega_pow_two_pow_of_even hω3 hℓe vb).1, (add_omega_pow_two_pow_of_even hω3 hℓe ub).2]
      linear_combination -hprod
    exact mobius_eq_of_pow_add_one_eq hk hℓ hω3 hω2 hub hvb heq fun _ ↦ hord
  · have hvℓ : padicValNat 2 ℓ = 0 := (padicValNat_two_eq_zero_iff_odd hℓ).mpr hℓo
    have hke : Even k := (padicValNat_two_ne_zero_iff_even hk).mp (by omega)
    have heq : ((ub + ω) * (vb + ω ^ 2)) ^ 2 ^ ℓ * ((vb + ω) * (ub + ω ^ 2)) =
        ((vb + ω) * (ub + ω ^ 2)) ^ 2 ^ ℓ * ((ub + ω) * (vb + ω ^ 2)) := by
      rw [mul_pow, mul_pow, (add_omega_pow_two_pow_of_odd hω3 hℓo ub).1,
        (add_omega_pow_two_pow_of_odd hω3 hℓo vb).2,
        (add_omega_pow_two_pow_of_odd hω3 hℓo vb).1,
        (add_omega_pow_two_pow_of_odd hω3 hℓo ub).2]
      linear_combination hprod
    exact mobius_eq_of_pow_mul_eq_of_even hk hℓ hke (by omega) hω3 hω1 hω2 hub hvb heq

/-- Over any finite field $F$ of cardinality $(2^k)^2$ with $\ell > 0$, evaluating
$X^{2^\ell + 1} D(X)^{2^k - 1}$ permutes the unit circle $\{u \in F \mid u^{2^k + 1} = 1\}$ whenever
either $\mathrm{ord}_2(\ell) \le \mathrm{ord}_2(k)$ and $D = X^{2^\ell + 1} + X + 1$, or
$\mathrm{ord}_2(\ell) \ne \mathrm{ord}_2(k)$ and $D = X^{2^\ell} + X + 1$. -/
theorem bijOn_niho_trinomial_of_cases
    {F : Type*} [Field F] [Finite F] {k ℓ : ℕ} {D : F[X]} (hℓ : 0 < ℓ)
    (hq : Nat.card F = (2 ^ k) ^ 2)
    (hD : (padicValNat 2 ℓ ≤ padicValNat 2 k ∧ D = X ^ (2 ^ ℓ + 1) + X + 1) ∨
      (padicValNat 2 ℓ ≠ padicValNat 2 k ∧ D = X ^ 2 ^ ℓ + X + 1)) :
    Set.BijOn (fun u : F ↦ (X ^ (2 ^ ℓ + 1) * D ^ (2 ^ k - 1)).eval u)
      {u : F | u ^ (2 ^ k + 1) = 1} {u : F | u ^ (2 ^ k + 1) = 1} := by
  rcases hD with ⟨hord, rfl⟩ | ⟨hord, rfl⟩
  · exact bijOn_trinomial_pow_add_one_of_padicValNat_le hℓ hq hord
  · exact bijOn_trinomial_pow_of_padicValNat_ne hℓ hq hord

private lemma natCard_galoisField_two_two_mul {k : ℕ} (hk : 0 < k) :
    Nat.card (GaloisField 2 (2 * k)) = (2 ^ k) ^ 2 := by
  rw [GaloisField.card 2 (2 * k) (by omega), mul_comm, pow_mul]

/-- For positive integers $k$ and $\ell$ with $\mathrm{ord}_2(\ell) \le \mathrm{ord}_2(k)$,
evaluating $X^{2^\ell + 1} (X^{2^\ell + 1} + X + 1)^{2^k - 1}$ permutes the $(2^k + 1)$-th roots of
unity in `GaloisField 2 (2 * k)`. -/
theorem bijOn_trinomial_pow_add_one_of_padicValNat_le_galoisField
    {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (hord : padicValNat 2 ℓ ≤ padicValNat 2 k) :
    Set.BijOn
      (fun u : GaloisField 2 (2 * k) ↦
        ((X : (GaloisField 2 (2 * k))[X]) ^ (2 ^ ℓ + 1) *
          (X ^ (2 ^ ℓ + 1) + X + 1) ^ (2 ^ k - 1)).eval u)
      {u : GaloisField 2 (2 * k) | u ^ (2 ^ k + 1) = 1}
      {u : GaloisField 2 (2 * k) | u ^ (2 ^ k + 1) = 1} :=
  bijOn_trinomial_pow_add_one_of_padicValNat_le hℓ (natCard_galoisField_two_two_mul hk) hord

/-- For positive integers $k$ and $\ell$ with $\mathrm{ord}_2(\ell) \ne \mathrm{ord}_2(k)$,
evaluating $X^{2^\ell + 1} (X^{2^\ell} + X + 1)^{2^k - 1}$ permutes the $(2^k + 1)$-th roots of
unity in `GaloisField 2 (2 * k)`. -/
theorem bijOn_trinomial_pow_of_padicValNat_ne_galoisField
    {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (hord : padicValNat 2 ℓ ≠ padicValNat 2 k) :
    Set.BijOn
      (fun u : GaloisField 2 (2 * k) ↦
        ((X : (GaloisField 2 (2 * k))[X]) ^ (2 ^ ℓ + 1) *
          (X ^ 2 ^ ℓ + X + 1) ^ (2 ^ k - 1)).eval u)
      {u : GaloisField 2 (2 * k) | u ^ (2 ^ k + 1) = 1}
      {u : GaloisField 2 (2 * k) | u ^ (2 ^ k + 1) = 1} :=
  bijOn_trinomial_pow_of_padicValNat_ne hℓ (natCard_galoisField_two_two_mul hk) hord

/-- For positive integers $k$ and $\ell$, evaluating $X^{2^\ell + 1} D(X)^{2^k - 1}$ permutes the
$(2^k + 1)$-th roots of unity in `GaloisField 2 (2 * k)` whenever either
$\mathrm{ord}_2(\ell) \le \mathrm{ord}_2(k)$ and $D = X^{2^\ell + 1} + X + 1$, or
$\mathrm{ord}_2(\ell) \ne \mathrm{ord}_2(k)$ and $D = X^{2^\ell} + X + 1$. -/
theorem bijOn_niho_trinomial_of_cases_galoisField
    {k ℓ : ℕ} {D : (GaloisField 2 (2 * k))[X]} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hD : (padicValNat 2 ℓ ≤ padicValNat 2 k ∧ D = X ^ (2 ^ ℓ + 1) + X + 1) ∨
      (padicValNat 2 ℓ ≠ padicValNat 2 k ∧ D = X ^ 2 ^ ℓ + X + 1)) :
    Set.BijOn
      (fun u : GaloisField 2 (2 * k) ↦ (X ^ (2 ^ ℓ + 1) * D ^ (2 ^ k - 1)).eval u)
      {u : GaloisField 2 (2 * k) | u ^ (2 ^ k + 1) = 1}
      {u : GaloisField 2 (2 * k) | u ^ (2 ^ k + 1) = 1} :=
  bijOn_niho_trinomial_of_cases hℓ (natCard_galoisField_two_two_mul hk) hD

private lemma exists_primitive_cube_root_galoisField_two_two :
    ∃ ω : GaloisField 2 2, ω ^ 3 = 1 ∧ ω ^ 2 + ω + 1 = 0 := by
  have hcard : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)
  obtain ⟨ω, hω⟩ := TauCeti.exists_isPrimitiveRoot_of_dvd_natCard_sub_one
    (F := GaloisField 2 2) (d := 3) (by omega)
  have hω3 : ω ^ 3 = 1 := hω.pow_eq_one
  have hω1 : ω ≠ 1 := hω.ne_one (by decide)
  have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
    calc (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hω3
  exact ⟨ω, hω3, (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω1)⟩

/-- Sharpness of $\mathrm{ord}_2(\ell) \le \mathrm{ord}_2(k)$: at $k = 1, \ell = 2$ on
`GaloisField 2 2` ($\mathbb{F}_4$, where $\mathrm{ord}_2(2) = 1 > 0 = \mathrm{ord}_2(1)$),
evaluating $X^5 (X^5 + X + 1)$ fails to permute $\{u \in \mathbb{F}_4 \mid u^3 = 1\}$. -/
theorem not_bijOn_trinomial_pow_add_one_one_two :
    ¬ Set.BijOn
      (fun u : GaloisField 2 2 ↦
        ((X : (GaloisField 2 2)[X]) ^ (2 ^ 2 + 1) *
          (X ^ (2 ^ 2 + 1) + X + 1) ^ (2 ^ 1 - 1)).eval u)
      {u : GaloisField 2 2 | u ^ (2 ^ 1 + 1) = 1}
      {u : GaloisField 2 2 | u ^ (2 ^ 1 + 1) = 1} := by
  intro hbij
  obtain ⟨ω, hω3, hω2⟩ := exists_primitive_cube_root_galoisField_two_two
  have hmem := hbij.mapsTo (show ω ^ 3 = 1 from hω3)
  have heval : ((X : (GaloisField 2 2)[X]) ^ 5 * (X ^ 5 + X + 1) ^ 1).eval ω = 0 := by
    simp only [eval_mul, eval_pow, eval_add, eval_X, eval_one, pow_one]
    have hω5 : ω ^ 5 = ω ^ 2 := by linear_combination ω ^ 2 * hω3
    rw [hω5, hω2, mul_zero]
  change (((X : (GaloisField 2 2)[X]) ^ 5 * (X ^ 5 + X + 1) ^ 1).eval ω) ^ 3 = 1 at hmem
  rw [heval, zero_pow (by decide)] at hmem
  exact zero_ne_one hmem

/-- Sharpness of $\mathrm{ord}_2(\ell) \ne \mathrm{ord}_2(k)$: at $k = 1, \ell = 1$ on
`GaloisField 2 2` ($\mathbb{F}_4$, where $\mathrm{ord}_2(1) = 0 = \mathrm{ord}_2(1)$),
evaluating $X^3 (X^2 + X + 1)$ fails to permute $\{u \in \mathbb{F}_4 \mid u^3 = 1\}$. -/
theorem not_bijOn_trinomial_pow_one_one :
    ¬ Set.BijOn
      (fun u : GaloisField 2 2 ↦
        ((X : (GaloisField 2 2)[X]) ^ (2 ^ 1 + 1) *
          (X ^ 2 ^ 1 + X + 1) ^ (2 ^ 1 - 1)).eval u)
      {u : GaloisField 2 2 | u ^ (2 ^ 1 + 1) = 1}
      {u : GaloisField 2 2 | u ^ (2 ^ 1 + 1) = 1} := by
  intro hbij
  obtain ⟨ω, hω3, hω2⟩ := exists_primitive_cube_root_galoisField_two_two
  have hmem := hbij.mapsTo (show ω ^ 3 = 1 from hω3)
  have heval : ((X : (GaloisField 2 2)[X]) ^ 3 * (X ^ 2 + X + 1) ^ 1).eval ω = 0 := by
    simp only [eval_mul, eval_pow, eval_add, eval_X, eval_one, pow_one]
    rw [hω2, mul_zero]
  change (((X : (GaloisField 2 2)[X]) ^ 3 * (X ^ 2 + X + 1) ^ 1).eval ω) ^ 3 = 1 at hmem
  rw [heval, zero_pow (by decide)] at hmem
  exact zero_ne_one hmem

end Papers.arxiv_2208_01601
