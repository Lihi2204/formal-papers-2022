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

public import Mathlib.FieldTheory.RatFunc.Basic
public import Papers.arxiv_2208_01601.MultiplicativeSubgroup

import Papers.arxiv_2208_01601.BinaryValuation
import Papers.arxiv_2208_01601.GeometricProduct
import Papers.arxiv_2208_01601.TrinomialUnitCircle

/-!
# Geometric-Product and Niho Trinomial Permutation Polynomial Constructions

This module combines the multiplicative-subgroup permutation criterion on $\mu_{q + 1}$, the
Frobenius conjugate-collapse identity for products of geometric-sum factors
$\prod_{i = 1}^m \sum_{j = 0}^{s_i} X^{j t_i}$, and the characteristic-$2$ Niho trinomial
bijections on $\mu_{2^k + 1}$ to establish explicit infinite families of permutation polynomials in
the Niho class $\mathcal{F}_q$ over quadratic finite fields:

1. **General product and quotient constructions over $|F| = q^2$**: starting from any $v \in
   \mathbb{Z}$ and $D \in F[X]$ such that $u \mapsto u^v D(u)^{q - 1}$ permutes
   $\{u \in F \mid u^{q + 1} = 1\}$, multiplying $D$ by a product of geometric sums
   $\prod_{i = 1}^m \sum_{j = 0}^{s_i} X^{j t_i}$ (under indexwise coprimality) or dividing $D$ by
   such a product yields permutation polynomials $X^r B(X^{q - 1})$ over $F$ whenever $r > 0$,
   $\gcd(r, q - 1) = 1$, and $r \equiv v \pm \sum_{i = 1}^m s_i t_i \pmod{q + 1}$.
2. **Even-characteristic Niho trinomial product and quotient families ($q = 2^k$, $k$ even)**:
   specializing $m = 1$ and $s_1 = 2$ with $D(X) \in \{X^{2^\ell + 1} + X + 1, X^{2^\ell} + X + 1\}$
   produces three-term product permutation polynomials with $B(X) = D(X)(X^{2 t} + X^t + 1)$, as
   well as polynomial quotients $B(X) = D(X) / (X^2 + X + 1) \in F[X]$ (verified both by exact
   polynomial divisibility and inside the rational function field `RatFunc F`) when $\ell$ has the
   appropriate parity, both over arbitrary finite fields of cardinality $(2^k)^2$ and over
   `GaloisField 2 (2 * k)` for $D \in \mathbb{F}_2[X]$.
3. **Right-composition monomial reductions modulo $X^{q^2} - X$**: composing the resulting
   characteristic-$2$ permutation polynomials on the right with $X^e$ ($\gcd(e, q^2 - 1) = 1$) and
   reducing modulo $X^{q^2} - X$ preserves `Polynomial.IsPermutation`.
4. **Intended-domain benchmarks and parity sharpness**: concrete witnesses in
   `Papers.arxiv_2208_01601.nihoPermClass (GaloisField 2 4) 4` over $\mathbb{F}_{16}$ covering
   every branch, paired with a counterexample over `GaloisField 2 2` ($\mathbb{F}_4$, odd $k = 1$)
   demonstrating that the hypothesis `Even k` cannot be dropped.

## Main declarations

- `Papers.arxiv_2208_01601.isPermutation_X_pow_mul_prod_comp_of_modEq`,
  `Papers.arxiv_2208_01601.X_pow_mul_prod_comp_mem_nihoPermClass_of_modEq`,
  `Papers.arxiv_2208_01601.isPermutation_X_pow_mul_prod_comp_of_modEq_galoisField`:
  permutation polynomials $X^r (D \prod_i \sum_{j = 0}^{s_i} X^{j t_i})(X^{q - 1})$ when
  $r \equiv v + \sum_i s_i t_i \pmod{q + 1}$.
- `Papers.arxiv_2208_01601.isPermutation_X_pow_mul_quotient_comp_of_modEq`,
  `Papers.arxiv_2208_01601.X_pow_mul_quotient_comp_mem_nihoPermClass_of_modEq`,
  `Papers.arxiv_2208_01601.isPermutation_X_pow_mul_quotient_comp_of_modEq_galoisField`:
  permutation polynomials $X^r B(X^{q - 1})$ for polynomial quotients
  $D = B \prod_i \sum_{j = 0}^{s_i} X^{j t_i}$ when $r \equiv v - \sum_i s_i t_i \pmod{q + 1}$.
- `Papers.arxiv_2208_01601.isPermutation_niho_trinomial_mul_three_term_comp`,
  `Papers.arxiv_2208_01601.isPermutation_map_niho_trinomial_mul_three_term_comp_galoisField`:
  characteristic-$2$ Niho trinomial three-term product permutation polynomials ($k$ even).
- `Papers.arxiv_2208_01601.X_sq_add_X_add_one_dvd_and_isPermutation_divByMonic_comp`,
  `Papers.arxiv_2208_01601.isPermutation_niho_trinomial_divByMonic_comp`,
  `Papers.arxiv_2208_01601.map_niho_trinomial_dvd_and_isPermutation_divByMonic_comp_galoisField`,
  `Papers.arxiv_2208_01601.isPermutation_map_niho_trinomial_divByMonic_comp_galoisField`:
  divisibility by $X^2 + X + 1$, `RatFunc` polynomial-quotient identity, and permutation property
  of $X^r (D / (X^2 + X + 1))(X^{2^k - 1})$.
- `Papers.arxiv_2208_01601.isPermutation_niho_trinomial_mul_three_term_comp_X_pow_modByMonic`,
  `Papers.arxiv_2208_01601.isPermutation_niho_trinomial_divByMonic_comp_X_pow_modByMonic`:
  right-composition with $X^e$ ($\gcd(e, (2^k)^2 - 1) = 1$) modulo $X^{(2^k)^2} - X$.
- `Papers.arxiv_2208_01601.mem_nihoPermClass_cor51_benchmark_two_two`,
  `Papers.arxiv_2208_01601.mem_nihoPermClass_cor52_even_benchmark_two_two`,
  `Papers.arxiv_2208_01601.mem_nihoPermClass_cor52_odd_benchmark_two_three`,
  `Papers.arxiv_2208_01601.not_isPermutation_cor51_odd_k_counterexample`:
  concrete $\mathbb{F}_{16}$ benchmarks and $\mathbb{F}_4$ odd-$k$ sharpness counterexample.

## Source correspondence

- `main.tex`:
- ,  (lines 120–124):
  `Papers.arxiv_2208_01601.isPermutation_X_pow_mul_prod_comp_of_modEq`,
  `Papers.arxiv_2208_01601.X_pow_mul_prod_comp_mem_nihoPermClass_of_modEq`,
  `Papers.arxiv_2208_01601.isPermutation_X_pow_mul_prod_comp_of_modEq_galoisField`.
- ,  (lines 120–126):
  `Papers.arxiv_2208_01601.isPermutation_X_pow_mul_quotient_comp_of_modEq`,
  `Papers.arxiv_2208_01601.X_pow_mul_quotient_comp_mem_nihoPermClass_of_modEq`,
  `Papers.arxiv_2208_01601.isPermutation_X_pow_mul_quotient_comp_of_modEq_galoisField`.
- ,  (lines 147–150):
  `Papers.arxiv_2208_01601.isPermutation_niho_trinomial_mul_three_term_comp`,
  `Papers.arxiv_2208_01601.isPermutation_map_niho_trinomial_mul_three_term_comp_galoisField`,
  `Papers.arxiv_2208_01601.mem_nihoPermClass_cor51_benchmark_two_two`,
  `Papers.arxiv_2208_01601.not_isPermutation_cor51_odd_k_counterexample`.
- ,  (lines 147–153):
  `Papers.arxiv_2208_01601.X_sq_add_X_add_one_dvd_and_isPermutation_divByMonic_comp`,
  `Papers.arxiv_2208_01601.isPermutation_niho_trinomial_divByMonic_comp`,
  `Papers.arxiv_2208_01601.map_niho_trinomial_dvd_and_isPermutation_divByMonic_comp_galoisField`,
  `Papers.arxiv_2208_01601.isPermutation_map_niho_trinomial_divByMonic_comp_galoisField`,
  `Papers.arxiv_2208_01601.mem_nihoPermClass_cor52_even_benchmark_two_two`,
  `Papers.arxiv_2208_01601.mem_nihoPermClass_cor52_odd_benchmark_two_three`.
- Line 157 (right-composition with $X^e$ for $\gcd(e, q^2 - 1) = 1$ reduced modulo $X^{q^2} - X$):
  `Papers.arxiv_2208_01601.isPermutation_niho_trinomial_mul_three_term_comp_X_pow_modByMonic`,
  `Papers.arxiv_2208_01601.isPermutation_niho_trinomial_divByMonic_comp_X_pow_modByMonic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_01601

open Finset Polynomial

/-! ### 1. General Geometric-Product and Quotient Constructions -/

section Helpers

private lemma zpow_eq_of_modEq_of_pow_eq_one {F : Type*} [Field F] {n : ℕ} (hn : n ≠ 0)
    {a b : ℤ} (hmod : a ≡ b [ZMOD (n : ℤ)]) {u : F} (hu : u ^ n = 1) :
    u ^ a = u ^ b := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_pow hn] at hu
    exact zero_ne_one hu
  obtain ⟨c, hc⟩ := hmod.dvd
  have hb : b = a + (n : ℤ) * c := eq_add_of_sub_eq' hc
  let w : Fˣ := Units.mk0 u hu0
  have hwn : w ^ (n : ℤ) = 1 := by
    rw [zpow_natCast]
    exact Units.ext (by simpa [w] using hu)
  have hw : w ^ b = w ^ a := by
    rw [hb, zpow_add, zpow_mul, hwn, one_zpow, mul_one]
  simpa [w, Units.val_zpow_eq_zpow_val] using (congrArg Units.val hw).symm

private lemma prod_units_zpow {G : Type*} [CommGroup G] {ι : Type*} (I : Finset ι) (w : G)
    (e : ι → ℤ) : (∏ i ∈ I, w ^ e i) = w ^ (∑ i ∈ I, e i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]

private lemma even_two_pow_mod_three {k : ℕ} (hk : Even k) : 2 ^ k % 3 = 1 := by
  rcases hk with ⟨j, rfl⟩
  induction j with
  | zero => rfl
  | succ j ih =>
    have hexp : j + 1 + (j + 1) = (j + j) + 2 := by omega
    rw [hexp, pow_add]
    omega

private lemma coprime_three_two_pow_add_one_of_even {k : ℕ} (hk : Even k) (t : ℕ) :
    (2 + 1).Coprime (2 ^ k) ∧ ((2 ^ k + 1) / t.gcd (2 ^ k + 1)).Coprime (2 + 1) := by
  refine ⟨Nat.Coprime.pow_right k (by decide : Nat.Coprime 3 2), ?_⟩
  have hmod : 2 ^ k % 3 = 1 := even_two_pow_mod_three hk
  have hnotdvd : ¬ 3 ∣ 2 ^ k + 1 := by omega
  have hcop_full : (2 ^ k + 1).Coprime 3 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hnotdvd).symm
  exact hcop_full.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right t (2 ^ k + 1)))

private lemma prod_fin_one_geomSum_two_eq {R : Type*} [CommSemiring R] (t : ℕ) :
    (∏ _i : Fin 1, ∑ j ∈ Finset.range (2 + 1), (X : R[X]) ^ (j * t)) =
      X ^ (2 * t) + X ^ t + 1 := by
  rw [Fin.prod_univ_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [zero_mul, one_mul, pow_zero]
  ring

private lemma X_sq_add_X_add_one_dvd_X_pow_three_mul_sub_one {R : Type*} [CommRing R] (a : ℕ) :
    (X ^ 2 + X + 1 : R[X]) ∣ X ^ (3 * a) - 1 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨X ^ 3 * q + (X - 1), ?_⟩
    have hexp : 3 * (a + 1) = 3 * a + 3 := by omega
    rw [hexp, pow_add]
    linear_combination X ^ 3 * hq

private lemma X_sq_add_X_add_one_dvd_X_pow_three_mul_add_two {R : Type*} [CommRing R] (a : ℕ) :
    (X ^ 2 + X + 1 : R[X]) ∣ X ^ (3 * a + 2) + X + 1 := by
  obtain ⟨q, hq⟩ := X_sq_add_X_add_one_dvd_X_pow_three_mul_sub_one (R := R) a
  refine ⟨X ^ 2 * q + 1, ?_⟩
  rw [pow_add]
  linear_combination X ^ 2 * hq

private lemma even_two_pow_eq_three_mul_add_one {m : ℕ} (hm : Even m) :
    ∃ a : ℕ, 2 ^ m = 3 * a + 1 := by
  rcases hm with ⟨j, rfl⟩
  induction j with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    rcases ih with ⟨a, ha⟩
    refine ⟨4 * a + 1, ?_⟩
    have hexp : j + 1 + (j + 1) = (j + j) + 2 := by omega
    rw [hexp, pow_add, ha]
    ring

private lemma X_sq_add_X_add_one_dvd_of_cases {R : Type*} [CommRing R] {ℓ : ℕ} {D : R[X]}
    (hD : (Even ℓ ∧ D = X ^ (2 ^ ℓ + 1) + X + 1) ∨ (Odd ℓ ∧ D = X ^ 2 ^ ℓ + X + 1)) :
    (X ^ 2 + X + 1 : R[X]) ∣ D := by
  rcases hD with ⟨hℓe, rfl⟩ | ⟨hℓo, rfl⟩
  · obtain ⟨a, ha⟩ := even_two_pow_eq_three_mul_add_one hℓe
    have hexp : 2 ^ ℓ + 1 = 3 * a + 2 := by omega
    rw [hexp]
    exact X_sq_add_X_add_one_dvd_X_pow_three_mul_add_two a
  · rcases hℓo with ⟨j, rfl⟩
    obtain ⟨a, ha⟩ := even_two_pow_eq_three_mul_add_one ⟨j, two_mul j⟩
    have hexp : 2 ^ (2 * j + 1) = 3 * (2 * a) + 2 := by
      rw [pow_add, pow_one, ha]
      ring
    rw [hexp]
    exact X_sq_add_X_add_one_dvd_X_pow_three_mul_add_two (2 * a)

private lemma monic_X_sq_add_X_add_one {R : Type*} [CommRing R] [Nontrivial R] :
    (X ^ 2 + X + 1 : R[X]).Monic := by
  rw [add_assoc]
  refine (monic_X_pow 2).add_of_left ?_
  calc (X + 1 : R[X]).degree
      ≤ max (X : R[X]).degree (1 : R[X]).degree := degree_add_le X 1
    _ < (X ^ 2 : R[X]).degree := by simp [degree_X, degree_one, degree_X_pow]

private lemma eq_divByMonic_mul_of_dvd {R : Type*} [CommRing R] {P D : R[X]}
    (hP : P.Monic) (hdvd : P ∣ D) : D = (D /ₘ P) * P := by
  have hmod : D %ₘ P = 0 := (modByMonic_eq_zero_iff_dvd hP).mpr hdvd
  have hdiv := modByMonic_add_div D P
  rw [hmod, zero_add, mul_comm] at hdiv
  exact hdiv.symm

private lemma ratFunc_div_eq_algebraMap_of_eq_mul {F : Type*} [Field F] {D P B : F[X]}
    (hP : P.Monic) (hDB : D = B * P) :
    algebraMap F[X] (RatFunc F) D / algebraMap F[X] (RatFunc F) P =
      algebraMap F[X] (RatFunc F) B := by
  have hP0 : algebraMap F[X] (RatFunc F) P ≠ 0 :=
    (map_ne_zero_iff (algebraMap F[X] (RatFunc F))
      (IsFractionRing.injective F[X] (RatFunc F))).mpr hP.ne_zero
  rw [hDB, map_mul]
  exact mul_div_cancel_right₀ (algebraMap F[X] (RatFunc F) B) hP0

end Helpers

/-- Over a finite field $F$ of cardinality $q^2$, if $u \mapsto u^v D(u)^{q - 1}$ permutes
$\{u \in F \mid u^{q + 1} = 1\}$, each geometric-sum parameter pair $(s_i, t_i)$ satisfies
$\gcd(s_i + 1, q) = 1$ and $\gcd((q + 1) / \gcd(t_i, q + 1), s_i + 1) = 1$, and $r > 0$ satisfies
$\gcd(r, q - 1) = 1$ and $r \equiv v + \sum_{i = 1}^m s_i t_i \pmod{q + 1}$, then
$X^r B(X^{q - 1})$ permutes $F$, where
$B(X) = D(X) \prod_{i = 1}^m \sum_{j = 0}^{s_i} X^{j t_i}$. -/
theorem isPermutation_X_pow_mul_prod_comp_of_modEq
    {F : Type*} [Field F] [Finite F] {q m r : ℕ} {v : ℤ} {D : F[X]}
    (hq : Nat.card F = q ^ 2)
    (hD : Set.BijOn (fun u : F ↦ u ^ v * (D.eval u) ^ (q - 1))
      {u : F | u ^ (q + 1) = 1} {u : F | u ^ (q + 1) = 1})
    {s t : Fin m → ℕ}
    (hst : ∀ i : Fin m, (s i + 1).Coprime q ∧ ((q + 1) / (t i).gcd (q + 1)).Coprime (s i + 1))
    (hr : 0 < r) (hrcop : r.Coprime (q - 1))
    (hrmod : (r : ℤ) ≡ v + ↑(∑ i : Fin m, s i * t i) [ZMOD (q + 1 : ℤ)]) :
    (X ^ r * (D * ∏ i : Fin m, ∑ j ∈ Finset.range (s i + 1), X ^ (j * t i)).comp
      (X ^ (q - 1))).IsPermutation := by
  set B : F[X] := D * ∏ i : Fin m, ∑ j ∈ Finset.range (s i + 1), X ^ (j * t i)
  rw [isPermutation_X_pow_mul_comp_X_pow_sub_one_iff hq hr B]
  refine ⟨hrcop, ?_⟩
  have hmod_sub : (r : ℤ) - ↑(∑ i : Fin m, s i * t i) ≡ v [ZMOD (q + 1 : ℤ)] := by
    simpa [add_sub_cancel_right] using hrmod.sub_right (↑(∑ i : Fin m, s i * t i) : ℤ)
  have hD_shift :
      Set.BijOn (fun u : F ↦ u ^ ((r : ℤ) - ↑(∑ i : Fin m, s i * t i)) * (D.eval u) ^ (q - 1))
        {u : F | u ^ (q + 1) = 1} {u : F | u ^ (q + 1) = 1} :=
    hD.congr fun u hu ↦ by
      dsimp only
      rw [zpow_eq_of_modEq_of_pow_eq_one (Nat.succ_ne_zero q) hmod_sub.symm hu]
  have hbij_zpow :
      Set.BijOn (fun u : F ↦ u ^ (r : ℤ) * (B.eval u) ^ (q - 1))
        {u : F | u ^ (q + 1) = 1} {u : F | u ^ (q + 1) = 1} :=
    (bijOn_zpow_mul_prod_geomSum_pow_iff hq (r : ℤ) s t D).mpr ⟨hD_shift, hst⟩
  refine hbij_zpow.congr fun u _ ↦ ?_
  simp [zpow_natCast]

/-- Under the hypotheses of `Papers.arxiv_2208_01601.isPermutation_X_pow_mul_prod_comp_of_modEq`,
the product polynomial $X^r (D \prod_{i = 1}^m \sum_{j = 0}^{s_i} X^{j t_i})(X^{q - 1})$ belongs
to the Niho permutation class `Papers.arxiv_2208_01601.nihoPermClass F q`. -/
theorem X_pow_mul_prod_comp_mem_nihoPermClass_of_modEq
    {F : Type*} [Field F] [Finite F] {q m r : ℕ} {v : ℤ} {D : F[X]}
    (hq : Nat.card F = q ^ 2)
    (hD : Set.BijOn (fun u : F ↦ u ^ v * (D.eval u) ^ (q - 1))
      {u : F | u ^ (q + 1) = 1} {u : F | u ^ (q + 1) = 1})
    {s t : Fin m → ℕ}
    (hst : ∀ i : Fin m, (s i + 1).Coprime q ∧ ((q + 1) / (t i).gcd (q + 1)).Coprime (s i + 1))
    (hr : 0 < r) (hrcop : r.Coprime (q - 1))
    (hrmod : (r : ℤ) ≡ v + ↑(∑ i : Fin m, s i * t i) [ZMOD (q + 1 : ℤ)]) :
    X ^ r * (D * ∏ i : Fin m, ∑ j ∈ Finset.range (s i + 1), X ^ (j * t i)).comp (X ^ (q - 1)) ∈
      nihoPermClass F q :=
  mem_nihoPermClass_iff.mpr
    ⟨isPermutation_X_pow_mul_prod_comp_of_modEq hq hD hst hr hrcop hrmod, r, hr, _, rfl⟩

/-- Over a finite field $F$ of cardinality $q^2$, if $u \mapsto u^v D(u)^{q - 1}$ permutes
$\{u \in F \mid u^{q + 1} = 1\}$, each pair $(s_i, t_i)$ satisfies $\gcd(s_i + 1, q) = 1$ and
$\gcd((q + 1) / \gcd(t_i, q + 1), s_i + 1) = 1$, $B \in F[X]$ satisfies
$D(X) = B(X) \prod_{i = 1}^m \sum_{j = 0}^{s_i} X^{j t_i}$, and $r > 0$ satisfies
$\gcd(r, q - 1) = 1$ and $r \equiv v - \sum_{i = 1}^m s_i t_i \pmod{q + 1}$, then
$X^r B(X^{q - 1})$ permutes $F$. -/
theorem isPermutation_X_pow_mul_quotient_comp_of_modEq
    {F : Type*} [Field F] [Finite F] {q m r : ℕ} {v : ℤ} {D B : F[X]}
    (hq : Nat.card F = q ^ 2)
    (hD : Set.BijOn (fun u : F ↦ u ^ v * (D.eval u) ^ (q - 1))
      {u : F | u ^ (q + 1) = 1} {u : F | u ^ (q + 1) = 1})
    {s t : Fin m → ℕ}
    (hst : ∀ i : Fin m, (s i + 1).Coprime q ∧ ((q + 1) / (t i).gcd (q + 1)).Coprime (s i + 1))
    (hDB : D = B * ∏ i : Fin m, ∑ j ∈ Finset.range (s i + 1), X ^ (j * t i))
    (hr : 0 < r) (hrcop : r.Coprime (q - 1))
    (hrmod : (r : ℤ) ≡ v - ↑(∑ i : Fin m, s i * t i) [ZMOD (q + 1 : ℤ)]) :
    (X ^ r * B.comp (X ^ (q - 1))).IsPermutation := by
  rw [isPermutation_X_pow_mul_comp_X_pow_sub_one_iff hq hr B]
  refine ⟨hrcop, ?_⟩
  have hall : ∀ i : Fin m, ∀ u : F, u ^ (q + 1) = 1 →
      (∑ j ∈ Finset.range (s i + 1), (X : F[X]) ^ (j * t i)).eval u ≠ 0 := fun i ↦
    (forall_eval_geomSum_ne_zero_on_unitCircle_iff hq (s i) (t i)).mpr (hst i)
  refine hD.congr fun u hu ↦ ?_
  have hu' : u ^ (q + 1) = 1 := hu
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.succ_ne_zero q)] at hu'
    exact zero_ne_one hu'
  let w : Fˣ := Units.mk0 u hu0
  have hprod :
      (∏ i : Fin m,
          ((∑ j ∈ Finset.range (s i + 1), (X : F[X]) ^ (j * t i)).eval u) ^ (q - 1)) =
        u ^ (-(↑(∑ i : Fin m, s i * t i) : ℤ)) := by
    have hcongr :
        (∏ i : Fin m,
            ((∑ j ∈ Finset.range (s i + 1), (X : F[X]) ^ (j * t i)).eval u) ^ (q - 1)) =
          ∏ i : Fin m, (Units.coeHom F) (w ^ (-((s i * t i : ℕ) : ℤ))) :=
      Finset.prod_congr rfl fun i _ ↦ by
        simp only [Units.coeHom_apply, Units.val_zpow_eq_zpow_val]
        exact eval_geomSum_pow_eq_zpow_of_mem_unitCircle hq (s i) (t i) hu' (hall i u hu')
    rw [hcongr, ← map_prod (Units.coeHom F), prod_units_zpow Finset.univ w,
      Units.coeHom_apply, Units.val_zpow_eq_zpow_val, Finset.sum_neg_distrib, Nat.cast_sum]
    rfl
  have hur : u ^ r = u ^ (v - ↑(∑ i : Fin m, s i * t i)) := by
    rw [← zpow_natCast]
    exact zpow_eq_of_modEq_of_pow_eq_one (Nat.succ_ne_zero q) hrmod hu'
  simp only [eval_mul, eval_pow, eval_X]
  rw [hDB, eval_mul, eval_prod, mul_pow, ← Finset.prod_pow, hprod, hur, sub_eq_add_neg,
    zpow_add₀ hu0]
  ring

/-- Under the hypotheses of
`Papers.arxiv_2208_01601.isPermutation_X_pow_mul_quotient_comp_of_modEq`, the quotient polynomial
$X^r B(X^{q - 1})$ belongs to `Papers.arxiv_2208_01601.nihoPermClass F q`. -/
theorem X_pow_mul_quotient_comp_mem_nihoPermClass_of_modEq
    {F : Type*} [Field F] [Finite F] {q m r : ℕ} {v : ℤ} {D B : F[X]}
    (hq : Nat.card F = q ^ 2)
    (hD : Set.BijOn (fun u : F ↦ u ^ v * (D.eval u) ^ (q - 1))
      {u : F | u ^ (q + 1) = 1} {u : F | u ^ (q + 1) = 1})
    {s t : Fin m → ℕ}
    (hst : ∀ i : Fin m, (s i + 1).Coprime q ∧ ((q + 1) / (t i).gcd (q + 1)).Coprime (s i + 1))
    (hDB : D = B * ∏ i : Fin m, ∑ j ∈ Finset.range (s i + 1), X ^ (j * t i))
    (hr : 0 < r) (hrcop : r.Coprime (q - 1))
    (hrmod : (r : ℤ) ≡ v - ↑(∑ i : Fin m, s i * t i) [ZMOD (q + 1 : ℤ)]) :
    X ^ r * B.comp (X ^ (q - 1)) ∈ nihoPermClass F q :=
  mem_nihoPermClass_iff.mpr
    ⟨isPermutation_X_pow_mul_quotient_comp_of_modEq hq hD hst hDB hr hrcop hrmod, r, hr, B, rfl⟩

/-! ### 2. Characteristic-2 Niho Trinomial Product and Quotient Families -/

/-- Over any finite field $F$ of cardinality $(2^k)^2$ with $k$ even, let $\ell > 0$ and
$t \in \mathbb{N}$, and suppose either $\mathrm{ord}_2(\ell) \le \mathrm{ord}_2(k)$ and
$D = X^{2^\ell + 1} + X + 1$, or $\mathrm{ord}_2(\ell) \ne \mathrm{ord}_2(k)$ and
$D = X^{2^\ell} + X + 1$. For any $r > 0$ with $\gcd(r, 2^k - 1) = 1$ and
$r \equiv 2^\ell + 1 + 2 t \pmod{2^k + 1}$, the polynomial
$X^r (D(X) (X^{2 t} + X^t + 1))(X^{2^k - 1})$ permutes $F$. -/
theorem isPermutation_niho_trinomial_mul_three_term_comp
    {F : Type*} [Field F] [Finite F] {k ℓ t r : ℕ} {D : F[X]}
    (hq : Nat.card F = (2 ^ k) ^ 2) (hkeven : Even k) (hℓ : 0 < ℓ)
    (hD : (padicValNat 2 ℓ ≤ padicValNat 2 k ∧ D = X ^ (2 ^ ℓ + 1) + X + 1) ∨
      (padicValNat 2 ℓ ≠ padicValNat 2 k ∧ D = X ^ 2 ^ ℓ + X + 1))
    (hr : 0 < r) (hrcop : r.Coprime (2 ^ k - 1))
    (hrmod : (r : ℤ) ≡ (2 ^ ℓ + 1 + 2 * t : ℕ) [ZMOD (2 ^ k + 1 : ℤ)]) :
    (X ^ r * (D * (X ^ (2 * t) + X ^ t + 1)).comp (X ^ (2 ^ k - 1))).IsPermutation := by
  have hbij_D :
      Set.BijOn (fun u : F ↦ u ^ ((2 ^ ℓ + 1 : ℕ) : ℤ) * (D.eval u) ^ (2 ^ k - 1))
        {u : F | u ^ (2 ^ k + 1) = 1} {u : F | u ^ (2 ^ k + 1) = 1} :=
    (bijOn_niho_trinomial_of_cases hℓ hq hD).congr fun u _ ↦ by
      dsimp only
      rw [zpow_natCast, eval_mul, eval_pow, eval_pow, eval_X]
  let sVec : Fin 1 → ℕ := fun _ ↦ 2
  let tVec : Fin 1 → ℕ := fun _ ↦ t
  have hst : ∀ i : Fin 1,
      (sVec i + 1).Coprime (2 ^ k) ∧
        ((2 ^ k + 1) / (tVec i).gcd (2 ^ k + 1)).Coprime (sVec i + 1) :=
    fun _ ↦ coprime_three_two_pow_add_one_of_even hkeven t
  have hmod' :
      (r : ℤ) ≡ ((2 ^ ℓ + 1 : ℕ) : ℤ) + ↑(∑ i : Fin 1, sVec i * tVec i)
        [ZMOD (2 ^ k + 1 : ℤ)] := by
    simpa [sVec, tVec, Nat.cast_add] using hrmod
  have hperm :=
    isPermutation_X_pow_mul_prod_comp_of_modEq hq hbij_D hst hr hrcop hmod'
  rwa [show (∏ i : Fin 1, ∑ j ∈ Finset.range (sVec i + 1), (X : F[X]) ^ (j * tVec i)) =
      X ^ (2 * t) + X ^ t + 1 from prod_fin_one_geomSum_two_eq t] at hperm

/-- Over any finite field $F$ of cardinality $(2^k)^2$ with $k$ even and $\ell > 0$, if either
$\ell$ is even, $\mathrm{ord}_2(\ell) \le \mathrm{ord}_2(k)$, and $D = X^{2^\ell + 1} + X + 1$, or
$\ell$ is odd, $\mathrm{ord}_2(\ell) \ne \mathrm{ord}_2(k)$, and $D = X^{2^\ell} + X + 1$, then:
1. $X^2 + X + 1$ divides $D$ in $F[X]$;
2. in the rational function field `RatFunc F`, dividing $D$ by $X^2 + X + 1$ yields the image of
   the polynomial quotient $D /ₘ (X^2 + X + 1) \in F[X]$; and
3. for every $r > 0$ with $\gcd(r, 2^k - 1) = 1$ and $r \equiv 2^\ell - 1 \pmod{2^k + 1}$, the
   polynomial $X^r (D /ₘ (X^2 + X + 1))(X^{2^k - 1})$ permutes $F$. -/
theorem X_sq_add_X_add_one_dvd_and_isPermutation_divByMonic_comp
    {F : Type*} [Field F] [Finite F] {k ℓ : ℕ} {D : F[X]}
    (hq : Nat.card F = (2 ^ k) ^ 2) (hkeven : Even k) (hℓ : 0 < ℓ)
    (hD : (Even ℓ ∧ padicValNat 2 ℓ ≤ padicValNat 2 k ∧ D = X ^ (2 ^ ℓ + 1) + X + 1) ∨
      (Odd ℓ ∧ padicValNat 2 ℓ ≠ padicValNat 2 k ∧ D = X ^ 2 ^ ℓ + X + 1)) :
    (X ^ 2 + X + 1 : F[X]) ∣ D ∧
      algebraMap F[X] (RatFunc F) D / algebraMap F[X] (RatFunc F) (X ^ 2 + X + 1) =
        algebraMap F[X] (RatFunc F) (D /ₘ (X ^ 2 + X + 1)) ∧
      ∀ r : ℕ, 0 < r → r.Coprime (2 ^ k - 1) →
        ((r : ℤ) ≡ (2 ^ ℓ : ℤ) - 1 [ZMOD (2 ^ k + 1 : ℤ)]) →
        (X ^ r * (D /ₘ (X ^ 2 + X + 1)).comp (X ^ (2 ^ k - 1))).IsPermutation := by
  have hdvd_cases : (Even ℓ ∧ D = X ^ (2 ^ ℓ + 1) + X + 1) ∨
      (Odd ℓ ∧ D = X ^ 2 ^ ℓ + X + 1) := by
    rcases hD with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
    · exact Or.inl ⟨h1, h3⟩
    · exact Or.inr ⟨h1, h3⟩
  have hbij_cases : (padicValNat 2 ℓ ≤ padicValNat 2 k ∧ D = X ^ (2 ^ ℓ + 1) + X + 1) ∨
      (padicValNat 2 ℓ ≠ padicValNat 2 k ∧ D = X ^ 2 ^ ℓ + X + 1) := by
    rcases hD with ⟨_, h2, h3⟩ | ⟨_, h2, h3⟩
    · exact Or.inl ⟨h2, h3⟩
    · exact Or.inr ⟨h2, h3⟩
  have hdvd : (X ^ 2 + X + 1 : F[X]) ∣ D := X_sq_add_X_add_one_dvd_of_cases hdvd_cases
  have hmonic : (X ^ 2 + X + 1 : F[X]).Monic := monic_X_sq_add_X_add_one
  have hDB_poly : D = (D /ₘ (X ^ 2 + X + 1)) * (X ^ 2 + X + 1) :=
    eq_divByMonic_mul_of_dvd hmonic hdvd
  refine ⟨hdvd, ratFunc_div_eq_algebraMap_of_eq_mul hmonic hDB_poly,
    fun r hr hrcop hrmod ↦ ?_⟩
  have hbij_D :
      Set.BijOn (fun u : F ↦ u ^ ((2 ^ ℓ + 1 : ℕ) : ℤ) * (D.eval u) ^ (2 ^ k - 1))
        {u : F | u ^ (2 ^ k + 1) = 1} {u : F | u ^ (2 ^ k + 1) = 1} :=
    (bijOn_niho_trinomial_of_cases hℓ hq hbij_cases).congr fun u _ ↦ by
      dsimp only
      rw [zpow_natCast, eval_mul, eval_pow, eval_pow, eval_X]
  let sVec : Fin 1 → ℕ := fun _ ↦ 2
  let tVec : Fin 1 → ℕ := fun _ ↦ 1
  have hst : ∀ i : Fin 1,
      (sVec i + 1).Coprime (2 ^ k) ∧
        ((2 ^ k + 1) / (tVec i).gcd (2 ^ k + 1)).Coprime (sVec i + 1) :=
    fun _ ↦ coprime_three_two_pow_add_one_of_even hkeven 1
  have hDB_prod :
      D = (D /ₘ (X ^ 2 + X + 1)) *
        ∏ i : Fin 1, ∑ j ∈ Finset.range (sVec i + 1), X ^ (j * tVec i) := by
    have h1 : (∏ i : Fin 1, ∑ j ∈ Finset.range (sVec i + 1), (X : F[X]) ^ (j * tVec i)) =
        X ^ 2 + X + 1 :=
      (prod_fin_one_geomSum_two_eq (R := F) 1).trans (by rw [pow_one])
    rw [h1]
    exact hDB_poly
  have hmod' :
      (r : ℤ) ≡ ((2 ^ ℓ + 1 : ℕ) : ℤ) - ↑(∑ i : Fin 1, sVec i * tVec i)
        [ZMOD (2 ^ k + 1 : ℤ)] := by
    have hsub : ((2 ^ ℓ + 1 : ℕ) : ℤ) - ↑(∑ i : Fin 1, sVec i * tVec i) = (2 ^ ℓ : ℤ) - 1 := by
      simp [sVec, tVec]
      ring
    rwa [hsub]
  exact isPermutation_X_pow_mul_quotient_comp_of_modEq hq hbij_D hst hDB_prod hr hrcop hmod'

/-- Over any finite field $F$ of cardinality $(2^k)^2$ with $k$ even and $\ell > 0$, if either
$\ell$ is even, $\mathrm{ord}_2(\ell) \le \mathrm{ord}_2(k)$, and $D = X^{2^\ell + 1} + X + 1$, or
$\ell$ is odd, $\mathrm{ord}_2(\ell) \ne \mathrm{ord}_2(k)$, and $D = X^{2^\ell} + X + 1$, then for
any $r > 0$ with $\gcd(r, 2^k - 1) = 1$ and $r \equiv 2^\ell - 1 \pmod{2^k + 1}$, the quotient
polynomial $X^r (D /ₘ (X^2 + X + 1))(X^{2^k - 1})$ permutes $F$. -/
theorem isPermutation_niho_trinomial_divByMonic_comp
    {F : Type*} [Field F] [Finite F] {k ℓ r : ℕ} {D : F[X]}
    (hq : Nat.card F = (2 ^ k) ^ 2) (hkeven : Even k) (hℓ : 0 < ℓ)
    (hD : (Even ℓ ∧ padicValNat 2 ℓ ≤ padicValNat 2 k ∧ D = X ^ (2 ^ ℓ + 1) + X + 1) ∨
      (Odd ℓ ∧ padicValNat 2 ℓ ≠ padicValNat 2 k ∧ D = X ^ 2 ^ ℓ + X + 1))
    (hr : 0 < r) (hrcop : r.Coprime (2 ^ k - 1))
    (hrmod : (r : ℤ) ≡ (2 ^ ℓ : ℤ) - 1 [ZMOD (2 ^ k + 1 : ℤ)]) :
    (X ^ r * (D /ₘ (X ^ 2 + X + 1)).comp (X ^ (2 ^ k - 1))).IsPermutation :=
  (X_sq_add_X_add_one_dvd_and_isPermutation_divByMonic_comp hq hkeven hℓ hD).2.2 r hr hrcop hrmod

/-! ### 3. Right-Composition with Monomials Modulo $X^{q^2} - X$ -/

/-- Over any finite field $F$ of cardinality $(2^k)^2$ with $k$ even and $\ell > 0$, composing a
Niho trinomial three-term product permutation polynomial
$X^r (D(X) (X^{2 t} + X^t + 1))(X^{2^k - 1})$ on the right with $X^e$ ($e > 0$,
$\gcd(e, (2^k)^2 - 1) = 1$) and reducing modulo $X^{(2^k)^2} - X$ yields a permutation polynomial
of $F$. -/
theorem isPermutation_niho_trinomial_mul_three_term_comp_X_pow_modByMonic
    {F : Type*} [Field F] [Finite F] {k ℓ t r e : ℕ} {D : F[X]}
    (hq : Nat.card F = (2 ^ k) ^ 2) (hkeven : Even k) (hℓ : 0 < ℓ)
    (hD : (padicValNat 2 ℓ ≤ padicValNat 2 k ∧ D = X ^ (2 ^ ℓ + 1) + X + 1) ∨
      (padicValNat 2 ℓ ≠ padicValNat 2 k ∧ D = X ^ 2 ^ ℓ + X + 1))
    (hr : 0 < r) (hrcop : r.Coprime (2 ^ k - 1))
    (hrmod : (r : ℤ) ≡ (2 ^ ℓ + 1 + 2 * t : ℕ) [ZMOD (2 ^ k + 1 : ℤ)])
    (he : 0 < e) (hecop : e.Coprime ((2 ^ k) ^ 2 - 1)) :
    (((X ^ r * (D * (X ^ (2 * t) + X ^ t + 1)).comp (X ^ (2 ^ k - 1))).comp (X ^ e)) %ₘ
      (X ^ ((2 ^ k) ^ 2) - X)).IsPermutation :=
  isPermutation_comp_X_pow_modByMonic hq he hecop
    (isPermutation_niho_trinomial_mul_three_term_comp hq hkeven hℓ hD hr hrcop hrmod)

/-- Over any finite field $F$ of cardinality $(2^k)^2$ with $k$ even and $\ell > 0$, composing a
Niho trinomial quotient permutation polynomial $X^r (D /ₘ (X^2 + X + 1))(X^{2^k - 1})$ on the right
with $X^e$ ($e > 0$, $\gcd(e, (2^k)^2 - 1) = 1$) and reducing modulo $X^{(2^k)^2} - X$ yields a
permutation polynomial of $F$. -/
theorem isPermutation_niho_trinomial_divByMonic_comp_X_pow_modByMonic
    {F : Type*} [Field F] [Finite F] {k ℓ r e : ℕ} {D : F[X]}
    (hq : Nat.card F = (2 ^ k) ^ 2) (hkeven : Even k) (hℓ : 0 < ℓ)
    (hD : (Even ℓ ∧ padicValNat 2 ℓ ≤ padicValNat 2 k ∧ D = X ^ (2 ^ ℓ + 1) + X + 1) ∨
      (Odd ℓ ∧ padicValNat 2 ℓ ≠ padicValNat 2 k ∧ D = X ^ 2 ^ ℓ + X + 1))
    (hr : 0 < r) (hrcop : r.Coprime (2 ^ k - 1))
    (hrmod : (r : ℤ) ≡ (2 ^ ℓ : ℤ) - 1 [ZMOD (2 ^ k + 1 : ℤ)])
    (he : 0 < e) (hecop : e.Coprime ((2 ^ k) ^ 2 - 1)) :
    (((X ^ r * (D /ₘ (X ^ 2 + X + 1)).comp (X ^ (2 ^ k - 1))).comp (X ^ e)) %ₘ
      (X ^ ((2 ^ k) ^ 2) - X)).IsPermutation :=
  isPermutation_comp_X_pow_modByMonic hq he hecop
    (isPermutation_niho_trinomial_divByMonic_comp hq hkeven hℓ hD hr hrcop hrmod)

/-! ### 4. Concrete `GaloisField` Specializations, Benchmarks, and Sharpness -/

section Helpers

private lemma natCard_galoisField_two_mul {p k : ℕ} [Fact p.Prime] (hk : 0 < k) :
    Nat.card (GaloisField p (2 * k)) = (p ^ k) ^ 2 := by
  rw [GaloisField.card p (2 * k) (by omega), mul_comm, pow_mul]

private lemma map_trinomial_cases {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    {k ℓ : ℕ} {D : R[X]}
    (hD : (padicValNat 2 ℓ ≤ padicValNat 2 k ∧ D = X ^ (2 ^ ℓ + 1) + X + 1) ∨
      (padicValNat 2 ℓ ≠ padicValNat 2 k ∧ D = X ^ 2 ^ ℓ + X + 1)) :
    (padicValNat 2 ℓ ≤ padicValNat 2 k ∧ D.map φ = X ^ (2 ^ ℓ + 1) + X + 1) ∨
      (padicValNat 2 ℓ ≠ padicValNat 2 k ∧ D.map φ = X ^ 2 ^ ℓ + X + 1) := by
  rcases hD with ⟨hord, rfl⟩ | ⟨hord, rfl⟩
  · exact Or.inl ⟨hord, by simp⟩
  · exact Or.inr ⟨hord, by simp⟩

private lemma map_parity_trinomial_cases {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    {k ℓ : ℕ} {D : R[X]}
    (hD : (Even ℓ ∧ padicValNat 2 ℓ ≤ padicValNat 2 k ∧ D = X ^ (2 ^ ℓ + 1) + X + 1) ∨
      (Odd ℓ ∧ padicValNat 2 ℓ ≠ padicValNat 2 k ∧ D = X ^ 2 ^ ℓ + X + 1)) :
    (Even ℓ ∧ padicValNat 2 ℓ ≤ padicValNat 2 k ∧ D.map φ = X ^ (2 ^ ℓ + 1) + X + 1) ∨
      (Odd ℓ ∧ padicValNat 2 ℓ ≠ padicValNat 2 k ∧ D.map φ = X ^ 2 ^ ℓ + X + 1) := by
  rcases hD with ⟨hpar, hord, rfl⟩ | ⟨hpar, hord, rfl⟩
  · exact Or.inl ⟨hpar, hord, by simp⟩
  · exact Or.inr ⟨hpar, hord, by simp⟩

end Helpers

/-- Concrete specialization of
`Papers.arxiv_2208_01601.isPermutation_X_pow_mul_prod_comp_of_modEq` to `GaloisField p (2 * k)`
($k > 0$, $q = p^k$). -/
theorem isPermutation_X_pow_mul_prod_comp_of_modEq_galoisField
    {p k m r : ℕ} [Fact p.Prime] {v : ℤ} {D : (GaloisField p (2 * k))[X]}
    (hk : 0 < k)
    (hD : Set.BijOn
      (fun u : GaloisField p (2 * k) ↦ u ^ v * (D.eval u) ^ (p ^ k - 1))
      {u : GaloisField p (2 * k) | u ^ (p ^ k + 1) = 1}
      {u : GaloisField p (2 * k) | u ^ (p ^ k + 1) = 1})
    {s t : Fin m → ℕ}
    (hst : ∀ i : Fin m,
      (s i + 1).Coprime (p ^ k) ∧
        ((p ^ k + 1) / (t i).gcd (p ^ k + 1)).Coprime (s i + 1))
    (hr : 0 < r) (hrcop : r.Coprime (p ^ k - 1))
    (hrmod : (r : ℤ) ≡ v + ↑(∑ i : Fin m, s i * t i) [ZMOD (p ^ k + 1 : ℤ)]) :
    (X ^ r * (D * ∏ i : Fin m, ∑ j ∈ Finset.range (s i + 1), X ^ (j * t i)).comp
      (X ^ (p ^ k - 1))).IsPermutation :=
  isPermutation_X_pow_mul_prod_comp_of_modEq
    (natCard_galoisField_two_mul hk) hD hst hr hrcop hrmod

/-- Concrete specialization of
`Papers.arxiv_2208_01601.isPermutation_X_pow_mul_quotient_comp_of_modEq` to
`GaloisField p (2 * k)` ($k > 0$, $q = p^k$). -/
theorem isPermutation_X_pow_mul_quotient_comp_of_modEq_galoisField
    {p k m r : ℕ} [Fact p.Prime] {v : ℤ} {D B : (GaloisField p (2 * k))[X]}
    (hk : 0 < k)
    (hD : Set.BijOn
      (fun u : GaloisField p (2 * k) ↦ u ^ v * (D.eval u) ^ (p ^ k - 1))
      {u : GaloisField p (2 * k) | u ^ (p ^ k + 1) = 1}
      {u : GaloisField p (2 * k) | u ^ (p ^ k + 1) = 1})
    {s t : Fin m → ℕ}
    (hst : ∀ i : Fin m,
      (s i + 1).Coprime (p ^ k) ∧
        ((p ^ k + 1) / (t i).gcd (p ^ k + 1)).Coprime (s i + 1))
    (hDB : D = B * ∏ i : Fin m, ∑ j ∈ Finset.range (s i + 1), X ^ (j * t i))
    (hr : 0 < r) (hrcop : r.Coprime (p ^ k - 1))
    (hrmod : (r : ℤ) ≡ v - ↑(∑ i : Fin m, s i * t i) [ZMOD (p ^ k + 1 : ℤ)]) :
    (X ^ r * B.comp (X ^ (p ^ k - 1))).IsPermutation :=
  isPermutation_X_pow_mul_quotient_comp_of_modEq
    (natCard_galoisField_two_mul hk) hD hst hDB hr hrcop hrmod

/-- Over `GaloisField 2 (2 * k)` with $k > 0$ even, $\ell > 0$, and $t \in \mathbb{N}$, let
$D \in \mathbb{F}_2[X]$ (`(ZMod 2)[X]`) satisfy either $\mathrm{ord}_2(\ell) \le \mathrm{ord}_2(k)$
and $D = X^{2^\ell + 1} + X + 1$, or $\mathrm{ord}_2(\ell) \ne \mathrm{ord}_2(k)$ and
$D = X^{2^\ell} + X + 1$. For any $r > 0$ with $\gcd(r, 2^k - 1) = 1$ and
$r \equiv 2^\ell + 1 + 2 t \pmod{2^k + 1}$, mapping $D$ into `(GaloisField 2 (2 * k))[X]` and
forming $X^r (D(X) (X^{2 t} + X^t + 1))(X^{2^k - 1})$ yields a permutation polynomial of
`GaloisField 2 (2 * k)`. -/
theorem isPermutation_map_niho_trinomial_mul_three_term_comp_galoisField
    {k ℓ t r : ℕ} {D : (ZMod 2)[X]}
    (hk : 0 < k) (hkeven : Even k) (hℓ : 0 < ℓ)
    (hD : (padicValNat 2 ℓ ≤ padicValNat 2 k ∧ D = X ^ (2 ^ ℓ + 1) + X + 1) ∨
      (padicValNat 2 ℓ ≠ padicValNat 2 k ∧ D = X ^ 2 ^ ℓ + X + 1))
    (hr : 0 < r) (hrcop : r.Coprime (2 ^ k - 1))
    (hrmod : (r : ℤ) ≡ (2 ^ ℓ + 1 + 2 * t : ℕ) [ZMOD (2 ^ k + 1 : ℤ)]) :
    (X ^ r *
      (D.map (algebraMap (ZMod 2) (GaloisField 2 (2 * k))) *
        (X ^ (2 * t) + X ^ t + 1)).comp (X ^ (2 ^ k - 1))).IsPermutation :=
  isPermutation_niho_trinomial_mul_three_term_comp
    (natCard_galoisField_two_mul hk) hkeven hℓ
    (map_trinomial_cases (algebraMap (ZMod 2) (GaloisField 2 (2 * k))) hD) hr hrcop hrmod

/-- Over `GaloisField 2 (2 * k)` with $k > 0$ even and $\ell > 0$, let $D \in \mathbb{F}_2[X]$
(`(ZMod 2)[X]`) satisfy either $\ell$ even, $\mathrm{ord}_2(\ell) \le \mathrm{ord}_2(k)$, and
$D = X^{2^\ell + 1} + X + 1$, or $\ell$ odd, $\mathrm{ord}_2(\ell) \ne \mathrm{ord}_2(k)$, and
$D = X^{2^\ell} + X + 1$. Writing $D_{F}$ for the image of $D$ in `(GaloisField 2 (2 * k))[X]`:
1. $X^2 + X + 1$ divides $D$ in `(ZMod 2)[X]` and divides $D_F$ in `(GaloisField 2 (2 * k))[X]`;
2. in `RatFunc (GaloisField 2 (2 * k))`, the rational quotient $D_F / (X^2 + X + 1)$ equals the
   image of $D_F /ₘ (X^2 + X + 1)$ and therefore belongs to the polynomial subring
   `Set.range (algebraMap (GaloisField 2 (2 * k))[X] (RatFunc (GaloisField 2 (2 * k))))`; and
3. for every $r > 0$ with $\gcd(r, 2^k - 1) = 1$ and $r \equiv 2^\ell - 1 \pmod{2^k + 1}$, the
   polynomial $X^r (D_F /ₘ (X^2 + X + 1))(X^{2^k - 1})$ permutes `GaloisField 2 (2 * k)`. -/
theorem map_niho_trinomial_dvd_and_isPermutation_divByMonic_comp_galoisField
    {k ℓ : ℕ} {D : (ZMod 2)[X]}
    (hk : 0 < k) (hkeven : Even k) (hℓ : 0 < ℓ)
    (hD : (Even ℓ ∧ padicValNat 2 ℓ ≤ padicValNat 2 k ∧ D = X ^ (2 ^ ℓ + 1) + X + 1) ∨
      (Odd ℓ ∧ padicValNat 2 ℓ ≠ padicValNat 2 k ∧ D = X ^ 2 ^ ℓ + X + 1)) :
    let K := GaloisField 2 (2 * k)
    let DF : K[X] := D.map (algebraMap (ZMod 2) K)
    (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ D ∧
      (X ^ 2 + X + 1 : K[X]) ∣ DF ∧
      algebraMap K[X] (RatFunc K) DF / algebraMap K[X] (RatFunc K) (X ^ 2 + X + 1) =
        algebraMap K[X] (RatFunc K) (DF /ₘ (X ^ 2 + X + 1)) ∧
      algebraMap K[X] (RatFunc K) DF / algebraMap K[X] (RatFunc K) (X ^ 2 + X + 1) ∈
        Set.range (algebraMap K[X] (RatFunc K)) ∧
      ∀ r : ℕ, 0 < r → r.Coprime (2 ^ k - 1) →
        ((r : ℤ) ≡ (2 ^ ℓ : ℤ) - 1 [ZMOD (2 ^ k + 1 : ℤ)]) →
        (X ^ r * (DF /ₘ (X ^ 2 + X + 1)).comp (X ^ (2 ^ k - 1))).IsPermutation := by
  intro K DF
  have hdvd_F2 : (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ D := by
    have hcases : (Even ℓ ∧ D = X ^ (2 ^ ℓ + 1) + X + 1) ∨
        (Odd ℓ ∧ D = X ^ 2 ^ ℓ + X + 1) := by
      rcases hD with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
      · exact Or.inl ⟨h1, h3⟩
      · exact Or.inr ⟨h1, h3⟩
    exact X_sq_add_X_add_one_dvd_of_cases hcases
  obtain ⟨hdvd_K, hrat, hperm⟩ :=
    X_sq_add_X_add_one_dvd_and_isPermutation_divByMonic_comp
      (natCard_galoisField_two_mul hk) hkeven hℓ
      (map_parity_trinomial_cases (algebraMap (ZMod 2) K) hD)
  exact ⟨hdvd_F2, hdvd_K, hrat, ⟨DF /ₘ (X ^ 2 + X + 1), hrat.symm⟩, hperm⟩

/-- Standalone quotient permutation theorem over `GaloisField 2 (2 * k)` ($k > 0$ even, $\ell > 0$)
for $D \in \mathbb{F}_2[X]$ (`(ZMod 2)[X]`): when either $\ell$ is even,
$\mathrm{ord}_2(\ell) \le \mathrm{ord}_2(k)$, and $D = X^{2^\ell + 1} + X + 1$, or $\ell$ is odd,
$\mathrm{ord}_2(\ell) \ne \mathrm{ord}_2(k)$, and $D = X^{2^\ell} + X + 1$, and $r > 0$ satisfies
$\gcd(r, 2^k - 1) = 1$ and $r \equiv 2^\ell - 1 \pmod{2^k + 1}$, the quotient polynomial
$X^r ((D.\mathrm{map}\,\varphi) /ₘ (X^2 + X + 1))(X^{2^k - 1})$ permutes `GaloisField 2 (2 * k)`. -/
theorem isPermutation_map_niho_trinomial_divByMonic_comp_galoisField
    {k ℓ r : ℕ} {D : (ZMod 2)[X]}
    (hk : 0 < k) (hkeven : Even k) (hℓ : 0 < ℓ)
    (hD : (Even ℓ ∧ padicValNat 2 ℓ ≤ padicValNat 2 k ∧ D = X ^ (2 ^ ℓ + 1) + X + 1) ∨
      (Odd ℓ ∧ padicValNat 2 ℓ ≠ padicValNat 2 k ∧ D = X ^ 2 ^ ℓ + X + 1))
    (hr : 0 < r) (hrcop : r.Coprime (2 ^ k - 1))
    (hrmod : (r : ℤ) ≡ (2 ^ ℓ : ℤ) - 1 [ZMOD (2 ^ k + 1 : ℤ)]) :
    (X ^ r *
      (D.map (algebraMap (ZMod 2) (GaloisField 2 (2 * k))) /ₘ (X ^ 2 + X + 1)).comp
        (X ^ (2 ^ k - 1))).IsPermutation :=
  (map_niho_trinomial_dvd_and_isPermutation_divByMonic_comp_galoisField hk hkeven hℓ hD).2.2.2.2
    r hr hrcop hrmod

/-- Concrete non-vacuity benchmark on `GaloisField 2 4` ($\mathbb{F}_{16}$, $k = 2$, $q = 4$) for
the three-term Niho trinomial product construction at $\ell = 2$, $t = 1$, $r = 2$, and
$D = X^5 + X + 1$: $X^2 ((X^5 + X + 1)(X^2 + X + 1))(X^3)$ belongs to
`Papers.arxiv_2208_01601.nihoPermClass (GaloisField 2 4) 4`. -/
theorem mem_nihoPermClass_cor51_benchmark_two_two :
    X ^ 2 * ((X ^ 5 + X + 1 : (GaloisField 2 4)[X]) * (X ^ 2 + X + 1)).comp (X ^ 3) ∈
      nihoPermClass (GaloisField 2 4) 4 := by
  have hcard : Nat.card (GaloisField 2 4) = (2 ^ 2) ^ 2 := by
    rw [GaloisField.card 2 4 (by decide)]
    norm_num
  have hperm :=
    isPermutation_niho_trinomial_mul_three_term_comp
      (F := GaloisField 2 4) (k := 2) (ℓ := 2) (t := 1) (r := 2)
      (D := X ^ (2 ^ 2 + 1) + X + 1)
      hcard ⟨1, rfl⟩ (by decide) (Or.inl ⟨le_rfl, rfl⟩) (by decide) (by decide) (by decide)
  refine mem_nihoPermClass_iff.mpr ⟨?_, 2, by decide, _, rfl⟩
  simpa [show 2 ^ 2 + 1 = 5 by rfl, show 2 * 1 = 2 by rfl, show 2 ^ 2 - 1 = 3 by rfl] using hperm

/-- Concrete non-vacuity benchmark on `GaloisField 2 4` ($\mathbb{F}_{16}$, $k = 2$, $q = 4$) for
the even-$\ell$ Niho trinomial quotient construction at $\ell = 2$, $r = 8$, and
$D = X^5 + X + 1$: $X^8 ((X^5 + X + 1) /ₘ (X^2 + X + 1))(X^3)$ belongs to
`Papers.arxiv_2208_01601.nihoPermClass (GaloisField 2 4) 4`. -/
theorem mem_nihoPermClass_cor52_even_benchmark_two_two :
    X ^ 8 * (((X ^ 5 + X + 1 : (GaloisField 2 4)[X]) /ₘ (X ^ 2 + X + 1)).comp (X ^ 3)) ∈
      nihoPermClass (GaloisField 2 4) 4 := by
  have hcard : Nat.card (GaloisField 2 4) = (2 ^ 2) ^ 2 := by
    rw [GaloisField.card 2 4 (by decide)]
    norm_num
  have hperm :=
    isPermutation_niho_trinomial_divByMonic_comp
      (F := GaloisField 2 4) (k := 2) (ℓ := 2) (r := 8)
      (D := X ^ (2 ^ 2 + 1) + X + 1)
      hcard ⟨1, rfl⟩ (by decide) (Or.inl ⟨⟨1, rfl⟩, le_rfl, rfl⟩)
      (by decide) (by decide) (by decide)
  refine mem_nihoPermClass_iff.mpr ⟨?_, 8, by decide, _, rfl⟩
  simpa [show 2 ^ 2 + 1 = 5 by rfl, show 2 ^ 2 - 1 = 3 by rfl] using hperm

/-- Concrete non-vacuity benchmark on `GaloisField 2 4` ($\mathbb{F}_{16}$, $k = 2$, $q = 4$) for
the odd-$\ell$ Niho trinomial quotient construction at $\ell = 3$, $r = 2$, and
$D = X^8 + X + 1$ (degree-$6$ quotient): $X^2 ((X^8 + X + 1) /ₘ (X^2 + X + 1))(X^3)$ belongs to
`Papers.arxiv_2208_01601.nihoPermClass (GaloisField 2 4) 4`. -/
theorem mem_nihoPermClass_cor52_odd_benchmark_two_three :
    X ^ 2 * (((X ^ 8 + X + 1 : (GaloisField 2 4)[X]) /ₘ (X ^ 2 + X + 1)).comp (X ^ 3)) ∈
      nihoPermClass (GaloisField 2 4) 4 := by
  have hcard : Nat.card (GaloisField 2 4) = (2 ^ 2) ^ 2 := by
    rw [GaloisField.card 2 4 (by decide)]
    norm_num
  have hord : padicValNat 2 3 ≠ padicValNat 2 2 := by
    have h2 : 1 ≤ padicValNat 2 2 :=
      (two_pow_dvd_iff_le_padicValNat_two (by decide : 0 < 2)).mp (by decide)
    have h3 : ¬ 1 ≤ padicValNat 2 3 := by
      rw [← two_pow_dvd_iff_le_padicValNat_two (by decide : 0 < 3)]
      decide
    omega
  have hperm :=
    isPermutation_niho_trinomial_divByMonic_comp
      (F := GaloisField 2 4) (k := 2) (ℓ := 3) (r := 2)
      (D := X ^ 2 ^ 3 + X + 1)
      hcard ⟨1, rfl⟩ (by decide) (Or.inr ⟨⟨1, by omega⟩, hord, rfl⟩)
      (by decide) (by decide) (by decide)
  refine mem_nihoPermClass_iff.mpr ⟨?_, 2, by decide, _, rfl⟩
  simpa [show 2 ^ 3 = 8 by rfl, show 2 ^ 2 - 1 = 3 by rfl] using hperm

/-- Sharpness of the `Even k` hypothesis in the three-term Niho trinomial product construction: at
$k = 1$ (odd), $\ell = 1$, $t = 1$, $r = 2$, and $D = X^3 + X + 1$ over `GaloisField 2 2`
($\mathbb{F}_4$), the conditions $\mathrm{ord}_2(1) \le \mathrm{ord}_2(1)$,
$\gcd(2, 2^1 - 1) = 1$, and $2 \equiv 2^1 + 1 + 2 \cdot 1 \pmod{2^1 + 1}$ all hold, yet
$X^2 ((X^3 + X + 1)(X^2 + X + 1))(X)$ fails to permute `GaloisField 2 2`. -/
theorem not_isPermutation_cor51_odd_k_counterexample :
    padicValNat 2 1 ≤ padicValNat 2 1 ∧
      Nat.Coprime 2 (2 ^ 1 - 1) ∧
      ((2 : ℤ) ≡ ((2 ^ 1 + 1 + 2 * 1 : ℕ) : ℤ) [ZMOD (2 ^ 1 + 1 : ℤ)]) ∧
      ¬ Even 1 ∧
      ¬ (X ^ 2 *
          ((X ^ 3 + X + 1 : (GaloisField 2 2)[X]) * (X ^ 2 + X + 1)).comp X).IsPermutation := by
  refine ⟨le_rfl, by decide, by decide, by decide, fun hperm ↦ ?_⟩
  have hcard : Nat.card (GaloisField 2 2) = 2 ^ 2 := GaloisField.card 2 2 (by decide)
  have hperm' :
      (X ^ 2 *
        ((X ^ 3 + X + 1 : (GaloisField 2 2)[X]) * (X ^ 2 + X + 1)).comp
          (X ^ (2 - 1))).IsPermutation := by
    simpa using hperm
  have hbij :=
    ((isPermutation_X_pow_mul_comp_X_pow_sub_one_iff hcard (by decide : 0 < 2)
      ((X ^ 3 + X + 1 : (GaloisField 2 2)[X]) * (X ^ 2 + X + 1))).mp hperm').2
  let sVec : Fin 1 → ℕ := fun _ ↦ 2
  let tVec : Fin 1 → ℕ := fun _ ↦ 1
  have hbij_zpow :
      Set.BijOn
        (fun u : GaloisField 2 2 ↦
          u ^ (2 : ℤ) *
            (((X ^ 3 + X + 1 : (GaloisField 2 2)[X]) *
                ∏ i : Fin 1, ∑ j ∈ Finset.range (sVec i + 1), X ^ (j * tVec i)).eval u) ^
              (2 - 1))
        {u : GaloisField 2 2 | u ^ (2 + 1) = 1}
        {u : GaloisField 2 2 | u ^ (2 + 1) = 1} := by
    refine hbij.congr fun u _ ↦ ?_
    have hprod :
        (∏ i : Fin 1,
          ∑ j ∈ Finset.range (sVec i + 1), (X : (GaloisField 2 2)[X]) ^ (j * tVec i)) =
          X ^ 2 + X + 1 :=
      (prod_fin_one_geomSum_two_eq (R := GaloisField 2 2) 1).trans (by rw [pow_one])
    dsimp only
    rw [hprod, zpow_ofNat, eval_mul, eval_pow, eval_pow, eval_X]
  have hcop :=
    ((bijOn_zpow_mul_prod_geomSum_pow_iff hcard 2 sVec tVec
      (X ^ 3 + X + 1)).mp hbij_zpow).2 0
  exact absurd hcop.2 (by decide)

end Papers.arxiv_2208_01601
