module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Zieve, "A note on the paper
   arXiv:2112.14547", arXiv:2201.01106, https://arxiv.org/abs/2201.01106. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2201_01106.RationalProjective

import TauCeti.FieldTheory.RatFunc.NumDenom

/-!
# Main Permutation Trinomial Theorem via Degree-One Rational Conjugation

This module formalizes the rational-function decomposition identity and the main permutation
trinomial theorem of Michael E. Zieve's note `arXiv:2201.01106` under standard Lean axioms:

1. **Low-degree trinomial rational function (`trinomialLowDegRatFunc`)**: the rational function
   $g(X) = (X^{Q+R} + X^Q + 1) / (X^{Q+R} + X^R + 1) \in F(X)$, its identification in
   characteristic $2$ with $X^{Q+R} A^{(q)}(1/X) / A(X)$ for $A(X) = X^{Q+R} + X^R + 1$, and
   nonconstancy whenever $Q \neq R$.
2. **Order-$3$ Möbius decomposition**: over any field $F$ of characteristic $2$ containing an
   order-$3$ unit $\omega \in F^\times$ and for any $\ell, m \in \mathbb{N}$ with $Q = 2^\ell$ and
   $R = 2^m$,
   $$X^{(-1)^m} \circ \frac{X^{Q+R} + X^Q + 1}{X^{Q+R} + X^R + 1} =
     \begin{cases}
       \rho \circ X^{R-Q} \circ \rho & \text{if } \ell \equiv m \pmod{2}, \\
       \rho \circ X^{R+Q} \circ \rho & \text{if } \ell \not\equiv m \pmod{2},
     \end{cases}$$
   holding for all $\ell, m \in \mathbb{N}$ without positivity or distinctness restrictions.
3. **Reusable $\mu_{q+1}$ bijection and root-freeness criteria**: permutation of $\mu_{q+1}$ by
   `trinomialLowDegRatFunc (2 ^ ℓ) (2 ^ m) F` in both the opposite-parity and coprime same-parity
   regimes, together with nonvanishing of $X^{Q+R} + X^R + 1$ on $\mu_{q+1}$.
4. **Main permutation trinomial theorem**: over any finite field $F$ of cardinality $(2^k)^2$ (and
   specialized to `GaloisField 2 (2 * k)` for $k > 0$), $X^{d_1} + X^{d_2} + X^{d_3}$ permutes $F$
   whenever $d_1, d_2, d_3 > 0$ satisfy the congruences modulo $(2^k)^2 - 1$ and
   $\gcd(d_1, (2^k)^2 - 1) = 1$ (holding for all $k, \ell, m \in \mathbb{N}$ since $|F| = (2^k)^2$
   forces $k > 0$ and $\gcd(d_1, (2^k)^2 - 1) = 1$ forces $\ell \neq m$), accompanied by concrete
   witnesses over $\mathbb{F}_{16}$, $\mathbb{F}_{256}$, and $\mathbb{F}_4$.

## Main declarations

- `Papers.arxiv_2201_01106.trinomialLowDegRatFunc`,
  `Papers.arxiv_2201_01106.trinomialLowDegRatFunc_def`,
  `Papers.arxiv_2201_01106.associatedLowDegRatFunc_trinomial_eq`,
  `Papers.arxiv_2201_01106.ne_C_trinomialLowDegRatFunc`
- `Papers.arxiv_2201_01106.ratFuncComp_X_zpow_trinomialLowDegRatFunc_of_modEq`,
  `Papers.arxiv_2201_01106.ratFuncComp_X_zpow_trinomialLowDegRatFunc_of_not_modEq`,
  `Papers.arxiv_2201_01106.ratFuncComp_X_zpow_trinomialLowDegRatFunc`
- `Papers.arxiv_2201_01106.bijOn_trinomialLowDegRatFunc_of_not_modEq`,
  `Papers.arxiv_2201_01106.bijOn_trinomialLowDegRatFunc_of_modEq`,
  `Papers.arxiv_2201_01106.eval_trinomialAuxPoly_ne_zero_of_isCoprime`,
  `Papers.arxiv_2201_01106.eval_trinomialAuxPoly_ne_zero_of_not_modEq`
- `Papers.arxiv_2201_01106.isPermutation_trinomial_of_congr`,
  `Papers.arxiv_2201_01106.isPermutation_trinomial_galoisField`
- `Papers.arxiv_2201_01106.isPermutation_trinomial_oppositeParity_gf16`,
  `Papers.arxiv_2201_01106.isPermutation_trinomial_sameParity_gf256`,
  `Papers.arxiv_2201_01106.not_isPermutation_trinomial_zero_exp_gf4`

## Source correspondence

- `main.tex`, Section 1 (lines 94–107) and Section 2
  (lines 189–263):
  - Theorem 1.1 (`\label{them}`, lines 94–103; generalized to arbitrary `k ℓ m : ℕ` over `[Field F]
    [Finite F]` with `Nat.card F = (2 ^ k) ^ 2` since `1 < Nat.card F` forces `0 < k` and
    coprimality `Nat.Coprime d₁ ((2 ^ k) ^ 2 - 1)` forces `ℓ ≠ m`):
    `isPermutation_trinomial_of_congr`, `isPermutation_trinomial_galoisField`,
    `isPermutation_trinomial_oppositeParity_gf16`, `isPermutation_trinomial_sameParity_gf256`.
  - Remark (lines 105–107, necessity of $d_i > 0$): `not_isPermutation_trinomial_zero_exp_gf4`.
  - Lemma 2.4 (`\label{Q1}`, lines 191–199; generalized to arbitrary `[Field F] [CharP F 2]` with
    `hω : orderOf ω = 3` and all `ℓ m : ℕ`):
    `ratFuncComp_X_zpow_trinomialLowDegRatFunc_of_modEq`,
    `ratFuncComp_X_zpow_trinomialLowDegRatFunc_of_not_modEq`,
    `ratFuncComp_X_zpow_trinomialLowDegRatFunc`.
  - Proof of Theorem 1.1 (lines 243–262): `trinomialLowDegRatFunc`,
    `associatedLowDegRatFunc_trinomial_eq`, `ne_C_trinomialLowDegRatFunc`,
    `eval_trinomialAuxPoly_ne_zero_of_isCoprime`, `eval_trinomialAuxPoly_ne_zero_of_not_modEq`,
    `bijOn_trinomialLowDegRatFunc_of_modEq`, `bijOn_trinomialLowDegRatFunc_of_not_modEq`.
-/

public section

open Polynomial

namespace Papers.arxiv_2201_01106

/-! ### 1. Low-Degree Trinomial Rational Function -/

/-- The low-degree rational function $(X^{Q+R} + X^Q + 1) / (X^{Q+R} + X^R + 1) \in F(X)$
associated to the trinomial $X^{Q+R} + X^R + 1$. -/
noncomputable def trinomialLowDegRatFunc (Q R : ℕ) (F : Type*) [Field F] : RatFunc F :=
  (RatFunc.X ^ (Q + R) + RatFunc.X ^ Q + 1) / (RatFunc.X ^ (Q + R) + RatFunc.X ^ R + 1)

/-- Definitional unfolding of `trinomialLowDegRatFunc`. -/
theorem trinomialLowDegRatFunc_def (Q R : ℕ) (F : Type*) [Field F] :
    trinomialLowDegRatFunc Q R F =
      (RatFunc.X ^ (Q + R) + RatFunc.X ^ Q + 1) /
        (RatFunc.X ^ (Q + R) + RatFunc.X ^ R + 1) := by rfl

private lemma eval_one_X_pow_add_X_pow_add_one {F : Type*} [Field F] [CharP F 2] (a b : ℕ) :
    (X ^ a + X ^ b + 1 : F[X]).eval 1 = 1 := by
  simp [CharTwo.add_self_eq_zero]

private lemma X_pow_add_X_pow_add_one_ne_zero {F : Type*} [Field F] [CharP F 2] (a b : ℕ) :
    (X ^ a + X ^ b + 1 : F[X]) ≠ 0 := fun h0 ↦
  one_ne_zero ((eval_one_X_pow_add_X_pow_add_one (F := F) a b).symm.trans (by simp [h0]))

private lemma ratFunc_X_pow_add_X_pow_add_one_ne_zero {F : Type*} [Field F] [CharP F 2]
    (a b : ℕ) :
    (RatFunc.X ^ a + RatFunc.X ^ b + 1 : RatFunc F) ≠ 0 := by
  have heq : (RatFunc.X ^ a + RatFunc.X ^ b + 1 : RatFunc F) =
      algebraMap F[X] (RatFunc F) (X ^ a + X ^ b + 1) := by
    simp [RatFunc.algebraMap_X]
  rw [heq]
  exact RatFunc.algebraMap_ne_zero (X_pow_add_X_pow_add_one_ne_zero a b)

private lemma coeff_X_pow_add_X_pow_add_one_eq_zero_or_one {F : Type*} [Field F] [CharP F 2]
    (a b i : ℕ) :
    (X ^ a + X ^ b + 1 : F[X]).coeff i = 0 ∨ (X ^ a + X ^ b + 1 : F[X]).coeff i = 1 := by
  have hclosed {x y : F} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
      x + y = 0 ∨ x + y = 1 := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [CharTwo.add_self_eq_zero]
  have hpow (n : ℕ) : (X ^ n : F[X]).coeff i = 0 ∨ (X ^ n : F[X]).coeff i = 1 := by
    rw [coeff_X_pow]; split_ifs <;> simp
  have hone : (1 : F[X]).coeff i = 0 ∨ (1 : F[X]).coeff i = 1 := by
    rw [coeff_one]; split_ifs <;> simp
  rw [coeff_add, coeff_add]
  exact hclosed (hclosed (hpow a) (hpow b)) hone

private lemma coeffPowPoly_X_pow_add_X_pow_add_one {F : Type*} [Field F] [CharP F 2]
    (q a b : ℕ) :
    coeffPowPoly q (X ^ a + X ^ b + 1 : F[X]) = X ^ a + X ^ b + 1 := by
  set A : F[X] := X ^ a + X ^ b + 1
  rw [coeffPowPoly_def]
  conv_rhs => rw [← A.sum_monomial_eq]
  rw [Polynomial.sum, Polynomial.sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hne : A.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
  have hc1 : A.coeff i = 1 :=
    (coeff_X_pow_add_X_pow_add_one_eq_zero_or_one a b i).resolve_left hne
  rw [hc1, one_pow]

/-- Over a field $F$ of characteristic $2$, the low-degree rational function
$X^{Q+R} A^{(q)}(1/X) / A(X)$ associated to $A(X) = X^{Q+R} + X^R + 1$ equals
`trinomialLowDegRatFunc Q R F`. -/
theorem associatedLowDegRatFunc_trinomial_eq {F : Type*} [Field F] [CharP F 2] (q Q R : ℕ) :
    associatedLowDegRatFunc q (Q + R : ℤ) (X ^ (Q + R) + X ^ R + 1 : F[X]) =
      trinomialLowDegRatFunc Q R F := by
  rw [associatedLowDegRatFunc_def, coeffPowPoly_X_pow_add_X_pow_add_one,
    trinomialLowDegRatFunc_def, ← Nat.cast_add, zpow_natCast]
  have hX0 : (RatFunc.X : RatFunc F) ≠ 0 := RatFunc.X_ne_zero
  have haeval : Polynomial.aeval (RatFunc.X⁻¹ : RatFunc F) (X ^ (Q + R) + X ^ R + 1 : F[X]) =
      (RatFunc.X ^ (Q + R))⁻¹ + (RatFunc.X ^ R)⁻¹ + 1 := by simp [inv_pow]
  have halg : algebraMap F[X] (RatFunc F) (X ^ (Q + R) + X ^ R + 1) =
      RatFunc.X ^ (Q + R) + RatFunc.X ^ R + 1 := by simp [RatFunc.algebraMap_X]
  rw [haeval, halg, show (RatFunc.X : RatFunc F) ^ (Q + R) *
      ((RatFunc.X ^ (Q + R))⁻¹ + (RatFunc.X ^ R)⁻¹ + 1) =
      RatFunc.X ^ (Q + R) + RatFunc.X ^ Q + 1 by
    rw [pow_add RatFunc.X Q R]
    field_simp [pow_ne_zero Q hX0, pow_ne_zero R hX0]
    ring]

/-- Over a field $F$ of characteristic $2$, `trinomialLowDegRatFunc Q R F` is nonconstant whenever
$Q \neq R$. -/
theorem ne_C_trinomialLowDegRatFunc {F : Type*} [Field F] [CharP F 2] {Q R : ℕ} (hQR : Q ≠ R) :
    ¬ ∃ c : F, trinomialLowDegRatFunc Q R F = RatFunc.C c := by
  rintro ⟨c, hc⟩
  set N : F[X] := X ^ (Q + R) + X ^ Q + 1
  set D : F[X] := X ^ (Q + R) + X ^ R + 1
  have hN_alg : algebraMap F[X] (RatFunc F) N = RatFunc.X ^ (Q + R) + RatFunc.X ^ Q + 1 := by
    simp [N, RatFunc.algebraMap_X]
  have hD_alg : algebraMap F[X] (RatFunc F) D = RatFunc.X ^ (Q + R) + RatFunc.X ^ R + 1 := by
    simp [D, RatFunc.algebraMap_X]
  have hD_ne : algebraMap F[X] (RatFunc F) D ≠ 0 :=
    hD_alg ▸ ratFunc_X_pow_add_X_pow_add_one_ne_zero (Q + R) R
  rw [trinomialLowDegRatFunc_def, ← hN_alg, ← hD_alg, div_eq_iff hD_ne,
    ← RatFunc.algebraMap_C, ← map_mul] at hc
  have hpoly : N = C c * D := RatFunc.algebraMap_injective F hc
  have hc1 : c = 1 := by
    have hev := congrArg (Polynomial.eval 1) hpoly
    simp only [N, D, eval_mul, eval_C, eval_one_X_pow_add_X_pow_add_one, mul_one] at hev
    exact hev.symm
  rw [hc1, C_1, one_mul] at hpoly
  have hXQ_XR : (X ^ Q : F[X]) = X ^ R := by
    have h1 : N - X ^ (Q + R) - 1 = D - X ^ (Q + R) - 1 := by rw [hpoly]
    simpa [N, D, add_sub_cancel_right, add_sub_cancel_left] using h1
  exact hQR (by simpa only [natDegree_X_pow] using congrArg Polynomial.natDegree hXQ_XR)

/-! ### 2. Rational-Function Decomposition via $\rho(X)$ -/

private lemma add_pow_two_pow {R : Type*} [CommRing R] [CharP R 2] (a b : R) :
    ∀ r : ℕ, (a + b) ^ (2 ^ r) = a ^ (2 ^ r) + b ^ (2 ^ r)
  | 0 => by simp
  | r + 1 => by
    rw [pow_succ, pow_mul, add_pow_two_pow a b r, add_pow_char, ← pow_mul, ← pow_mul]

private lemma pow_two_pow_of_sq_add_self_add_one_eq_zero {R : Type*} [CommRing R] {c : R}
    (hc : c ^ 2 + c + 1 = 0) :
    (∀ r : ℕ, Even r → c ^ (2 ^ r) = c) ∧ (∀ r : ℕ, Odd r → c ^ (2 ^ r) = c ^ 2) := by
  have hc3 : c ^ 3 = 1 := by linear_combination (c - 1) * hc
  have heven_aux : ∀ m : ℕ, c ^ (2 ^ (2 * m)) = c := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 ^ (2 * (m + 1)) = 2 ^ (2 * m) * 4 by ring, pow_mul, ih,
        show c ^ 4 = c ^ 3 * c by ring, hc3, one_mul]
  refine ⟨fun r hr ↦ ?_, fun r ⟨m, hm⟩ ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := hr
    simpa [← two_mul] using heven_aux m
  · rw [hm, pow_succ, pow_mul, heven_aux m]

private lemma ratFuncComp_X_inv {F : Type*} [Field F] (ψ : RatFunc F) :
    ratFuncComp (RatFunc.X⁻¹ : RatFunc F) ψ = ψ⁻¹ := by
  have hXinv : (RatFunc.X⁻¹ : RatFunc F) =
      algebraMap F[X] (RatFunc F) 1 / algebraMap F[X] (RatFunc F) X := by
    rw [← one_div, map_one, RatFunc.algebraMap_X]
  obtain ⟨hnum, hdenom⟩ :=
    (RatFunc.num_eq_and_denom_eq_iff_eq_div isCoprime_one_left monic_X).mpr hXinv
  rw [ratFuncComp_def, hnum, hdenom, map_one, aeval_X, one_div]

private lemma ratFuncComp_rhoRatFunc_C_one {F : Type*} [Field F] [CharP F 2] {ω : Fˣ}
    (hω : orderOf ω = 3) :
    ratFuncComp (rhoRatFunc (ω : F)) (RatFunc.C 1) = RatFunc.C 1 := by
  set φ : RatFunc F := rhoRatFunc (ω : F)
  have hω1 : (ω : F) + 1 ≠ 0 := fun h0 ↦ by
    have h1 : (ω : F) = 1 := CharTwo.add_eq_zero.mp h0
    have heq := sq_add_self_add_one_eq_zero_of_orderOf_eq_three hω
    rw [h1, one_pow, CharTwo.add_self_eq_zero, zero_add] at heq
    exact one_ne_zero heq
  have hrep : φ = algebraMap F[X] (RatFunc F) (X + C (ω : F)) /
      algebraMap F[X] (RatFunc F) (C (ω : F) * X + 1) := by
    change rhoRatFunc (ω : F) = _
    simp [rhoRatFunc_def, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  have hden1 : φ.denom.eval 1 ≠ 0 := fun h0 ↦ by
    obtain ⟨r, hr⟩ := RatFunc.denom_div_dvd (X + C (ω : F)) (C (ω : F) * X + 1)
    rw [← hrep] at hr
    exact hω1 (by simpa [h0] using congrArg (Polynomial.eval 1) hr)
  have hp1 : evalRatFuncP1 F φ (P1.finite 1) = P1.finite 1 := by
    rw [hrep, evalRatFuncP1_div_of_aeval_ne_zero F _ _ (by simpa using hω1)]
    simp [add_comm (1 : F) (ω : F), div_self hω1]
  rw [evalRatFuncP1_finite, coe_aeval_eq_eval, P1.mkHom_of_ne_zero _ hden1,
    P1.finite_inj, div_eq_one_iff_eq hden1] at hp1
  have haeval_C1 (p : F[X]) : Polynomial.aeval (RatFunc.C (1 : F)) p = RatFunc.C (p.eval 1) := by
    rw [← RatFunc.algebraMap_eq_C, aeval_algebraMap_apply, coe_aeval_eq_eval]
  rw [ratFuncComp_def, haeval_C1, haeval_C1, hp1,
    div_self ((_root_.map_ne_zero RatFunc.C).mpr hden1), map_one]

private lemma rho_conj_same_even_id {S : Type*} [CommRing S] [CharP S 2] {c : S}
    (hc : c ^ 2 + c + 1 = 0) (x y : S) :
    (y + c) * (c * x + 1) + c * ((c * y + 1) * (x + c)) = x * y + x + 1 := by
  linear_combination (x * y + (c - 1) * y + x + 1) * hc +
    (-x * y + y - x - 1) * (CharTwo.two_eq_zero : (2 : S) = 0)

private lemma rho_conj_same_odd_id {S : Type*} [CommRing S] [CharP S 2] {c : S}
    (hc : c ^ 2 + c + 1 = 0) (x y : S) :
    (y + c ^ 2) * (c ^ 2 * x + 1) + c * ((c ^ 2 * y + 1) * (x + c ^ 2)) =
      c * (x * y + y + 1) := by
  linear_combination (c * x * y + (c ^ 3 - c ^ 2 + 1) * y + c * (c - 1) * x + c) * hc +
    (-c * x * y - c * y + c * x - c) * (CharTwo.two_eq_zero : (2 : S) = 0)

private lemma rho_conj_diff_num_id {S : Type*} [CommRing S] [CharP S 2] {c : S}
    (hc : c ^ 2 + c + 1 = 0) (x y : S) :
    (y + c) * (x + c ^ 2) + c * ((c * y + 1) * (c ^ 2 * x + 1)) =
      c ^ 2 * (x * y + x + 1) := by
  linear_combination ((c ^ 2 - c + 1) * x * y + c * x + c) * hc +
    (-c ^ 2 * x * y + c ^ 2 * y - c ^ 2 * x - c ^ 2) * (CharTwo.two_eq_zero : (2 : S) = 0)

private lemma rho_conj_diff_den_id {S : Type*} [CommRing S] [CharP S 2] {c : S}
    (hc : c ^ 2 + c + 1 = 0) (x y : S) :
    c * ((y + c) * (x + c ^ 2)) + (c * y + 1) * (c ^ 2 * x + 1) =
      c ^ 2 * (x * y + y + 1) := by
  linear_combination (c * x * y + c * y + (c ^ 2 - c + 1)) * hc +
    (-c ^ 2 * x * y - c ^ 2 * y + c ^ 2 * x - c ^ 2) * (CharTwo.two_eq_zero : (2 : S) = 0)

private lemma ratFuncComp_rho_X_zpow_rho_eq {F : Type*} [Field F] {ω : Fˣ}
    (hω : orderOf ω = 3) {n : ℤ} (hn : n ≠ 0) :
    ratFuncComp (rhoRatFunc (ω : F)) (ratFuncComp (RatFunc.X ^ n) (rhoRatFunc (ω : F))) =
      (rhoRatFunc (ω : F) ^ n + RatFunc.C (ω : F)) /
        (RatFunc.C (ω : F) * rhoRatFunc (ω : F) ^ n + 1) := by
  have hρ_neC := ne_C_rhoRatFunc hω
  have hXn_neC := ne_C_X_zpow (K := F) hn
  have hcomp_neC := ne_C_ratFuncComp hXn_neC hρ_neC
  have hinner : ratFuncComp (RatFunc.X ^ n) (rhoRatFunc (ω : F)) = rhoRatFunc (ω : F) ^ n := by
    rw [ratFuncComp_zpow RatFunc.X n hρ_neC, ratFuncComp_X]
  have hone : ratFuncComp (1 : RatFunc F) (ratFuncComp (RatFunc.X ^ n) (rhoRatFunc (ω : F))) =
      1 := by
    rw [← map_one RatFunc.C, ratFuncComp_C, map_one]
  conv_lhs => arg 1; rw [rhoRatFunc_def]
  rw [ratFuncComp_div _ _ hcomp_neC, ratFuncComp_add _ _ hcomp_neC,
    ratFuncComp_add _ _ hcomp_neC, ratFuncComp_mul _ _ hcomp_neC,
    ratFuncComp_X, ratFuncComp_C, hone, hinner]

private lemma rhoRatFunc_num_ne_zero {F : Type*} [Field F] (w : F) :
    (RatFunc.X + RatFunc.C w : RatFunc F) ≠ 0 := by
  have heq : (RatFunc.X + RatFunc.C w : RatFunc F) = algebraMap F[X] (RatFunc F) (X + C w) := by
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [heq]
  exact RatFunc.algebraMap_ne_zero (monic_X_add_C w).ne_zero

private lemma rhoRatFunc_den_ne_zero {F : Type*} [Field F] {w : F} (hw : w ≠ 0) :
    (RatFunc.C w * RatFunc.X + 1 : RatFunc F) ≠ 0 := by
  have heq : (RatFunc.C w * RatFunc.X + 1 : RatFunc F) =
      algebraMap F[X] (RatFunc F) (C w * X + 1) := by
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [heq]
  exact RatFunc.algebraMap_ne_zero fun h0 ↦
    hw (by simpa [coeff_one] using congrArg (fun p : F[X] ↦ p.coeff 1) h0)

private lemma modEq_two_iff_even_iff {a b : ℕ} : a ≡ b [MOD 2] ↔ (Even a ↔ Even b) := by
  rw [Nat.ModEq, Nat.even_iff, Nat.even_iff]; omega

private lemma modEq_two_iff_odd_iff {a b : ℕ} : a ≡ b [MOD 2] ↔ (Odd a ↔ Odd b) := by
  rw [Nat.ModEq, Nat.odd_iff, Nat.odd_iff]; omega

private lemma div_eq_mobius_div_of_scaled {F : Type*} [Field F]
    {N D U V c s : RatFunc F} (hD : D ≠ 0) (hV : V ≠ 0) (hs : s ≠ 0)
    (hnum : U + c * V = s * N) (hden : c * U + V = s * D) :
    N / D = (U / V + c) / (c * (U / V) + 1) := by
  have hden_UV : c * (U / V) + 1 ≠ 0 := by
    rw [mul_div_assoc', div_add_one hV, hden]
    exact div_ne_zero (mul_ne_zero hs hD) hV
  rw [div_eq_div_iff hD hden_UV]
  field_simp [hV]
  rw [hnum, hden]; ring

/-- Over a field $F$ of characteristic $2$ with an order-$3$ unit $\omega \in F^\times$, when
$\ell \equiv m \pmod{2}$, composing $X^{(-1)^m}$ with `trinomialLowDegRatFunc (2 ^ ℓ) (2 ^ m) F`
yields $\rho \circ X^{2^m - 2^\ell} \circ \rho$. -/
theorem ratFuncComp_X_zpow_trinomialLowDegRatFunc_of_modEq {F : Type*} [Field F] [CharP F 2]
    {ω : Fˣ} (hω : orderOf ω = 3) {ℓ m : ℕ} (hmod : ℓ ≡ m [MOD 2]) :
    ratFuncComp (RatFunc.X ^ ((-1 : ℤ) ^ m)) (trinomialLowDegRatFunc (2 ^ ℓ) (2 ^ m) F) =
      ratFuncComp (rhoRatFunc (ω : F))
        (ratFuncComp (RatFunc.X ^ ((2 ^ m : ℤ) - 2 ^ ℓ)) (rhoRatFunc (ω : F))) := by
  have : CharP (RatFunc F) 2 :=
    (RingHom.charP_iff RatFunc.C RatFunc.C_injective 2).mp ‹_›
  rcases eq_or_ne ℓ m with rfl | hne
  · have htri : trinomialLowDegRatFunc (2 ^ ℓ) (2 ^ ℓ) F = RatFunc.C 1 := by
      rw [trinomialLowDegRatFunc_def,
        div_self (ratFunc_X_pow_add_X_pow_add_one_ne_zero _ _), map_one]
    rw [sub_self, zpow_zero, ← map_one RatFunc.C, ratFuncComp_C,
      ratFuncComp_rhoRatFunc_C_one hω, htri]
    rcases ℓ.even_or_odd with hℓ_even | hℓ_odd
    · rw [hℓ_even.neg_one_pow, zpow_one, ratFuncComp_X]
    · rw [hℓ_odd.neg_one_pow, zpow_neg_one, ratFuncComp_X_inv, map_one, inv_one]
  · set Q := 2 ^ ℓ; set R := 2 ^ m
    set c : RatFunc F := RatFunc.C (ω : F); set Xf : RatFunc F := RatFunc.X
    have hn : ((R : ℤ) - (Q : ℤ)) ≠ 0 := sub_ne_zero.mpr <| mod_cast fun hRQ : R = Q ↦
      hne (Nat.pow_right_injective (by decide : 2 ≤ 2) hRQ.symm)
    have hcast_exp : ((2 ^ m : ℤ) - 2 ^ ℓ) = (R : ℤ) - (Q : ℤ) := by
      simp only [Q, R, Nat.cast_pow, Nat.cast_ofNat]
    rw [hcast_exp, ratFuncComp_rho_X_zpow_rho_eq hω hn]
    change _ = (rhoRatFunc (ω : F) ^ ((R : ℤ) - (Q : ℤ)) + c) /
      (c * rhoRatFunc (ω : F) ^ ((R : ℤ) - (Q : ℤ)) + 1)
    have hc_eq : c ^ 2 + c + 1 = 0 := by
      change RatFunc.C (ω : F) ^ 2 + RatFunc.C (ω : F) + 1 = 0
      rw [← map_pow, ← map_add, ← map_one RatFunc.C, ← map_add,
        sq_add_self_add_one_eq_zero_of_orderOf_eq_three hω, map_zero]
    have hc_ne0 : c ≠ 0 := (_root_.map_ne_zero RatFunc.C).mpr ω.ne_zero
    obtain ⟨hc_even, hc_odd⟩ := pow_two_pow_of_sq_add_self_add_one_eq_zero hc_eq
    have hA_ne : Xf + c ≠ 0 := rhoRatFunc_num_ne_zero (ω : F)
    have hB_ne : c * Xf + 1 ≠ 0 := rhoRatFunc_den_ne_zero ω.ne_zero
    have hρ_ne0 : rhoRatFunc (ω : F) ≠ 0 := by
      rw [rhoRatFunc_def]; exact div_ne_zero hA_ne hB_ne
    set U : RatFunc F := (Xf + c) ^ R * (c * Xf + 1) ^ Q
    set V : RatFunc F := (c * Xf + 1) ^ R * (Xf + c) ^ Q
    have hV_ne : V ≠ 0 := mul_ne_zero (pow_ne_zero R hB_ne) (pow_ne_zero Q hA_ne)
    have hρ_diff : rhoRatFunc (ω : F) ^ ((R : ℤ) - (Q : ℤ)) = U / V := by
      rw [zpow_sub₀ hρ_ne0, zpow_natCast, zpow_natCast, rhoRatFunc_def, div_pow, div_pow,
        div_div_div_eq]
    have hAQ : (Xf + c) ^ Q = Xf ^ Q + c ^ Q := add_pow_two_pow Xf c ℓ
    have hAR : (Xf + c) ^ R = Xf ^ R + c ^ R := add_pow_two_pow Xf c m
    have hBQ : (c * Xf + 1) ^ Q = c ^ Q * Xf ^ Q + 1 := by rw [add_pow_two_pow, mul_pow, one_pow]
    have hBR : (c * Xf + 1) ^ R = c ^ R * Xf ^ R + 1 := by rw [add_pow_two_pow, mul_pow, one_pow]
    have hXQR : (RatFunc.X : RatFunc F) ^ (Q + R) = Xf ^ Q * Xf ^ R := pow_add Xf Q R
    rcases m.even_or_odd with hm_even | hm_odd
    · have hcQ : c ^ Q = c := hc_even ℓ ((modEq_two_iff_even_iff.mp hmod).mpr hm_even)
      have hcR : c ^ R = c := hc_even m hm_even
      rw [hm_even.neg_one_pow, zpow_one, ratFuncComp_X, trinomialLowDegRatFunc_def, hρ_diff]
      refine div_eq_mobius_div_of_scaled (s := 1)
        (ratFunc_X_pow_add_X_pow_add_one_ne_zero (Q + R) R) hV_ne one_ne_zero ?_ ?_
      · simp only [U, V, hAQ, hAR, hBQ, hBR, hcQ, hcR, hXQR, one_mul]
        exact rho_conj_same_even_id hc_eq (Xf ^ Q) (Xf ^ R)
      · simp only [U, V, hAQ, hAR, hBQ, hBR, hcQ, hcR, hXQR, one_mul]
        calc c * ((Xf ^ R + c) * (c * Xf ^ Q + 1)) + (c * Xf ^ R + 1) * (Xf ^ Q + c)
            = (Xf ^ Q + c) * (c * Xf ^ R + 1) + c * ((c * Xf ^ Q + 1) * (Xf ^ R + c)) := by ring
          _ = Xf ^ R * Xf ^ Q + Xf ^ R + 1 := rho_conj_same_even_id hc_eq (Xf ^ R) (Xf ^ Q)
          _ = Xf ^ Q * Xf ^ R + Xf ^ R + 1 := by ring
    · have hcQ : c ^ Q = c ^ 2 := hc_odd ℓ ((modEq_two_iff_odd_iff.mp hmod).mpr hm_odd)
      have hcR : c ^ R = c ^ 2 := hc_odd m hm_odd
      rw [hm_odd.neg_one_pow, zpow_neg_one, ratFuncComp_X_inv, trinomialLowDegRatFunc_def,
        inv_div, hρ_diff]
      refine div_eq_mobius_div_of_scaled (s := c)
        (ratFunc_X_pow_add_X_pow_add_one_ne_zero (Q + R) Q) hV_ne hc_ne0 ?_ ?_
      · simp only [U, V, hAQ, hAR, hBQ, hBR, hcQ, hcR, hXQR]
        exact rho_conj_same_odd_id hc_eq (Xf ^ Q) (Xf ^ R)
      · simp only [U, V, hAQ, hAR, hBQ, hBR, hcQ, hcR, hXQR]
        calc c * ((Xf ^ R + c ^ 2) * (c ^ 2 * Xf ^ Q + 1)) +
              (c ^ 2 * Xf ^ R + 1) * (Xf ^ Q + c ^ 2)
            = (Xf ^ Q + c ^ 2) * (c ^ 2 * Xf ^ R + 1) +
                c * ((c ^ 2 * Xf ^ Q + 1) * (Xf ^ R + c ^ 2)) := by ring
          _ = c * (Xf ^ R * Xf ^ Q + Xf ^ Q + 1) := rho_conj_same_odd_id hc_eq (Xf ^ R) (Xf ^ Q)
          _ = c * (Xf ^ Q * Xf ^ R + Xf ^ Q + 1) := by ring

/-- Over a field $F$ of characteristic $2$ with an order-$3$ unit $\omega \in F^\times$, when
$\ell \not\equiv m \pmod{2}$, composing $X^{(-1)^m}$ with
`trinomialLowDegRatFunc (2 ^ ℓ) (2 ^ m) F` yields $\rho \circ X^{2^m + 2^\ell} \circ \rho$. -/
theorem ratFuncComp_X_zpow_trinomialLowDegRatFunc_of_not_modEq {F : Type*} [Field F] [CharP F 2]
    {ω : Fˣ} (hω : orderOf ω = 3) {ℓ m : ℕ} (hmod : ¬ ℓ ≡ m [MOD 2]) :
    ratFuncComp (RatFunc.X ^ ((-1 : ℤ) ^ m)) (trinomialLowDegRatFunc (2 ^ ℓ) (2 ^ m) F) =
      ratFuncComp (rhoRatFunc (ω : F))
        (ratFuncComp (RatFunc.X ^ ((2 ^ m : ℤ) + 2 ^ ℓ)) (rhoRatFunc (ω : F))) := by
  have : CharP (RatFunc F) 2 :=
    (RingHom.charP_iff RatFunc.C RatFunc.C_injective 2).mp ‹_›
  set Q := 2 ^ ℓ; set R := 2 ^ m
  set c : RatFunc F := RatFunc.C (ω : F); set Xf : RatFunc F := RatFunc.X
  have hn : ((R : ℤ) + (Q : ℤ)) ≠ 0 := by positivity
  have hcast_exp : ((2 ^ m : ℤ) + 2 ^ ℓ) = (R : ℤ) + (Q : ℤ) := by
    simp only [Q, R, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcast_exp, ratFuncComp_rho_X_zpow_rho_eq hω hn]
  change _ = (rhoRatFunc (ω : F) ^ ((R : ℤ) + (Q : ℤ)) + c) /
    (c * rhoRatFunc (ω : F) ^ ((R : ℤ) + (Q : ℤ)) + 1)
  have hc_eq : c ^ 2 + c + 1 = 0 := by
    change RatFunc.C (ω : F) ^ 2 + RatFunc.C (ω : F) + 1 = 0
    rw [← map_pow, ← map_add, ← map_one RatFunc.C, ← map_add,
      sq_add_self_add_one_eq_zero_of_orderOf_eq_three hω, map_zero]
  have hc2_ne0 : c ^ 2 ≠ 0 := pow_ne_zero 2 ((_root_.map_ne_zero RatFunc.C).mpr ω.ne_zero)
  obtain ⟨hc_even, hc_odd⟩ := pow_two_pow_of_sq_add_self_add_one_eq_zero hc_eq
  have hB_ne : c * Xf + 1 ≠ 0 := rhoRatFunc_den_ne_zero ω.ne_zero
  set U : RatFunc F := (Xf + c) ^ R * (Xf + c) ^ Q
  set V : RatFunc F := (c * Xf + 1) ^ R * (c * Xf + 1) ^ Q
  have hV_ne : V ≠ 0 := mul_ne_zero (pow_ne_zero R hB_ne) (pow_ne_zero Q hB_ne)
  have hρ_sum : rhoRatFunc (ω : F) ^ ((R : ℤ) + (Q : ℤ)) = U / V := by
    rw [← Nat.cast_add, zpow_natCast, rhoRatFunc_def, div_pow, pow_add, pow_add]
  have hAQ : (Xf + c) ^ Q = Xf ^ Q + c ^ Q := add_pow_two_pow Xf c ℓ
  have hAR : (Xf + c) ^ R = Xf ^ R + c ^ R := add_pow_two_pow Xf c m
  have hBQ : (c * Xf + 1) ^ Q = c ^ Q * Xf ^ Q + 1 := by rw [add_pow_two_pow, mul_pow, one_pow]
  have hBR : (c * Xf + 1) ^ R = c ^ R * Xf ^ R + 1 := by rw [add_pow_two_pow, mul_pow, one_pow]
  have hXQR : (RatFunc.X : RatFunc F) ^ (Q + R) = Xf ^ Q * Xf ^ R := pow_add Xf Q R
  rcases m.even_or_odd with hm_even | hm_odd
  · have hℓ_odd : Odd ℓ := by
      rcases ℓ.even_or_odd with hℓ_even | hℓ_odd
      · exact absurd (modEq_two_iff_even_iff.mpr ⟨fun _ ↦ hm_even, fun _ ↦ hℓ_even⟩) hmod
      · exact hℓ_odd
    have hcQ : c ^ Q = c ^ 2 := hc_odd ℓ hℓ_odd
    have hcR : c ^ R = c := hc_even m hm_even
    rw [hm_even.neg_one_pow, zpow_one, ratFuncComp_X, trinomialLowDegRatFunc_def, hρ_sum]
    refine div_eq_mobius_div_of_scaled (s := c ^ 2)
      (ratFunc_X_pow_add_X_pow_add_one_ne_zero (Q + R) R) hV_ne hc2_ne0 ?_ ?_
    · simp only [U, V, hAQ, hAR, hBQ, hBR, hcQ, hcR, hXQR]
      exact rho_conj_diff_num_id hc_eq (Xf ^ Q) (Xf ^ R)
    · simp only [U, V, hAQ, hAR, hBQ, hBR, hcQ, hcR, hXQR]
      exact rho_conj_diff_den_id hc_eq (Xf ^ Q) (Xf ^ R)
  · have hℓ_even : Even ℓ := by
      rcases ℓ.even_or_odd with hℓ_even | hℓ_odd
      · exact hℓ_even
      · exact absurd (modEq_two_iff_odd_iff.mpr ⟨fun _ ↦ hm_odd, fun _ ↦ hℓ_odd⟩) hmod
    have hcQ : c ^ Q = c := hc_even ℓ hℓ_even
    have hcR : c ^ R = c ^ 2 := hc_odd m hm_odd
    rw [hm_odd.neg_one_pow, zpow_neg_one, ratFuncComp_X_inv, trinomialLowDegRatFunc_def, inv_div,
      hρ_sum]
    refine div_eq_mobius_div_of_scaled (s := c ^ 2)
      (ratFunc_X_pow_add_X_pow_add_one_ne_zero (Q + R) Q) hV_ne hc2_ne0 ?_ ?_
    · simp only [U, V, hAQ, hAR, hBQ, hBR, hcQ, hcR, hXQR]
      calc (Xf ^ R + c ^ 2) * (Xf ^ Q + c) + c * ((c ^ 2 * Xf ^ R + 1) * (c * Xf ^ Q + 1))
          = (Xf ^ Q + c) * (Xf ^ R + c ^ 2) +
              c * ((c * Xf ^ Q + 1) * (c ^ 2 * Xf ^ R + 1)) := by ring
        _ = c ^ 2 * (Xf ^ R * Xf ^ Q + Xf ^ R + 1) := rho_conj_diff_num_id hc_eq (Xf ^ R) (Xf ^ Q)
        _ = c ^ 2 * (Xf ^ Q * Xf ^ R + Xf ^ R + 1) := by ring
    · simp only [U, V, hAQ, hAR, hBQ, hBR, hcQ, hcR, hXQR]
      calc c * ((Xf ^ R + c ^ 2) * (Xf ^ Q + c)) + (c ^ 2 * Xf ^ R + 1) * (c * Xf ^ Q + 1)
          = c * ((Xf ^ Q + c) * (Xf ^ R + c ^ 2)) +
              (c * Xf ^ Q + 1) * (c ^ 2 * Xf ^ R + 1) := by ring
        _ = c ^ 2 * (Xf ^ R * Xf ^ Q + Xf ^ Q + 1) := rho_conj_diff_den_id hc_eq (Xf ^ R) (Xf ^ Q)
        _ = c ^ 2 * (Xf ^ Q * Xf ^ R + Xf ^ Q + 1) := by ring

/-- Combined piecewise form of the order-$3$ Möbius decomposition of
$X^{(-1)^m} \circ \mathrm{trinomialLowDegRatFunc}(2^\ell, 2^m, F)$ over any field $F$ of
characteristic $2$. -/
theorem ratFuncComp_X_zpow_trinomialLowDegRatFunc {F : Type*} [Field F] [CharP F 2] {ω : Fˣ}
    (hω : orderOf ω = 3) (ℓ m : ℕ) :
    ratFuncComp (RatFunc.X ^ ((-1 : ℤ) ^ m)) (trinomialLowDegRatFunc (2 ^ ℓ) (2 ^ m) F) =
      if ℓ ≡ m [MOD 2] then
        ratFuncComp (rhoRatFunc (ω : F))
          (ratFuncComp (RatFunc.X ^ ((2 ^ m : ℤ) - 2 ^ ℓ)) (rhoRatFunc (ω : F)))
      else
        ratFuncComp (rhoRatFunc (ω : F))
          (ratFuncComp (RatFunc.X ^ ((2 ^ m : ℤ) + 2 ^ ℓ)) (rhoRatFunc (ω : F))) := by
  split_ifs with hmod
  · exact ratFuncComp_X_zpow_trinomialLowDegRatFunc_of_modEq hω hmod
  · exact ratFuncComp_X_zpow_trinomialLowDegRatFunc_of_not_modEq hω hmod

/-! ### 3. Bijection and Root-Freeness Criteria on $\mu_{q+1}$ -/

private lemma pos_of_natCard_eq_two_pow_sq {F : Type*} [Field F] [Finite F] {k : ℕ}
    (hF : Nat.card F = (2 ^ k) ^ 2) : 0 < k := by
  by_contra hk
  have hk0 : k = 0 := by omega
  subst hk0
  have h1 : 1 < Nat.card F := Finite.one_lt_card
  rw [hF] at h1
  omega

private lemma two_le_two_pow_of_pos {k : ℕ} (hk : 0 < k) : 2 ≤ 2 ^ k := by
  calc 2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk

private lemma odd_dvd_of_dvd_two_mul {d n : ℕ} (hd : Odd d) (h : d ∣ 2 * n) : d ∣ n := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨m, hm⟩ := h
  zify at hm ⊢
  refine ⟨(n : ℤ) - (k : ℤ) * m, ?_⟩
  linear_combination -(k : ℤ) * hm

private lemma two_zmod_ne_zero_of_prime_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := fun h0 ↦
  hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h0))

private lemma zmod_two_pow_eq_one_of_dvd_sub {p n : ℕ} (hdvd : p ∣ 2 ^ n - 1) :
    (2 : ZMod p) ^ n = 1 := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have h0 : ((2 ^ n - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  rwa [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at h0

private lemma zmod_two_pow_eq_neg_one_of_dvd_add {p n : ℕ} (hdvd : p ∣ 2 ^ n + 1) :
    (2 : ZMod p) ^ n = -1 := by
  have h0 : ((2 ^ n + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
  exact eq_neg_of_add_eq_zero_left h0

private lemma prime_ne_two_of_dvd_two_pow_add_one {p k : ℕ} (hk_pos : 0 < k)
    (hdvd : p ∣ 2 ^ k + 1) : p ≠ 2 := by
  rintro rfl
  have h2 : 2 ∣ 2 ^ k := dvd_pow_self 2 hk_pos.ne'
  omega

private lemma coprime_two_pow_sub_one_two_pow_add_one_of_odd {a k : ℕ} (hk_pos : 0 < k)
    (ha_odd : Odd a) :
    Nat.Coprime (2 ^ a - 1) (2 ^ k + 1) := by
  refine Nat.coprime_of_dvd' fun p hp hdvd_sub hdvd_add ↦ ?_
  have : Fact p.Prime := ⟨hp⟩
  have h20 := two_zmod_ne_zero_of_prime_ne_two hp
    (prime_ne_two_of_dvd_two_pow_add_one hk_pos hdvd_add)
  let u : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) h20
  have hua : u ^ a = 1 := Units.ext (by simpa [u] using zmod_two_pow_eq_one_of_dvd_sub hdvd_sub)
  have hd_odd : Odd (orderOf u) := ha_odd.of_dvd_nat (orderOf_dvd_iff_pow_eq_one.mpr hua)
  have huk_neg : (2 : ZMod p) ^ k = -1 := zmod_two_pow_eq_neg_one_of_dvd_add hdvd_add
  have hu2k : u ^ (2 * k) = 1 := Units.ext <| by
    simp only [u, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    rw [mul_comm, pow_mul, huk_neg, neg_one_sq]
  have hd_dvd_k : orderOf u ∣ k :=
    odd_dvd_of_dvd_two_mul hd_odd (orderOf_dvd_iff_pow_eq_one.mpr hu2k)
  have huk1 : (2 : ZMod p) ^ k = 1 := by
    simpa [u, Units.ext_iff] using orderOf_dvd_iff_pow_eq_one.mp hd_dvd_k
  exact absurd (by linear_combination huk1.symm.trans huk_neg : (2 : ZMod p) = 0) h20

private lemma coprime_two_pow_add_one_two_pow_sub_one_of_odd {k : ℕ} (hk : Odd k) (a : ℕ) :
    Nat.Coprime (2 ^ a + 1) (2 ^ k - 1) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [pow_zero, show 1 + 1 = 2 by rfl, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    have h2 : 2 ∣ 2 ^ k := dvd_pow_self 2 hk.pos.ne'
    have hge : 2 ≤ 2 ^ k := two_le_two_pow_of_pos hk.pos
    omega
  · exact (coprime_two_pow_sub_one_two_pow_add_one_of_odd (Nat.pos_of_ne_zero ha0) hk).symm

private lemma coprime_two_pow_add_one_of_even_of_odd {k a : ℕ} (hk_pos : 0 < k) (hk_even : Even k)
    (ha_odd : Odd a) :
    Nat.Coprime (2 ^ a + 1) (2 ^ k + 1) := by
  refine Nat.coprime_of_dvd' fun p hp hdvd_a hdvd_k ↦ ?_
  have : Fact p.Prime := ⟨hp⟩
  have h20 := two_zmod_ne_zero_of_prime_ne_two hp
    (prime_ne_two_of_dvd_two_pow_add_one hk_pos hdvd_k)
  let u : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) h20
  have hpow_neg {n : ℕ} (hdvd : p ∣ 2 ^ n + 1) :
      ¬ orderOf u ∣ n ∧ orderOf u ∣ 2 * n := by
    have hneg := zmod_two_pow_eq_neg_one_of_dvd_add hdvd
    refine ⟨fun hd ↦ ?_, orderOf_dvd_iff_pow_eq_one.mpr ?_⟩
    · have hval1 : (2 : ZMod p) ^ n = 1 := by
        simpa [u, Units.ext_iff] using orderOf_dvd_iff_pow_eq_one.mp hd
      exact h20 (by linear_combination hval1.symm.trans hneg)
    · exact Units.ext <| by
        simp only [u, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
        rw [mul_comm, pow_mul, hneg, neg_one_sq]
  obtain ⟨hnda, hd2a⟩ := hpow_neg hdvd_a
  obtain ⟨hndk, hd2k⟩ := hpow_neg hdvd_k
  have hd_even : Even (orderOf u) := by
    rcases (orderOf u).even_or_odd with h_ev | h_od
    · exact h_ev
    · exact absurd (odd_dvd_of_dvd_two_mul h_od hd2a) hnda
  obtain ⟨e, he⟩ := hd_even
  have hd_eq : orderOf u = 2 * e := by omega
  obtain ⟨r, hr⟩ := hk_even
  have hk_eq : k = 2 * r := by omega
  rw [hd_eq] at hd2a hndk hd2k
  have hea : e ∣ a := (mul_dvd_mul_iff_left two_ne_zero).mp hd2a
  have he_odd : Odd e := ha_odd.of_dvd_nat hea
  have hner : ¬ e ∣ r := fun her ↦ hndk (hk_eq ▸ mul_dvd_mul_left 2 her)
  have he2r : e ∣ 2 * r := (mul_dvd_mul_iff_left two_ne_zero).mp (hk_eq ▸ hd2k)
  exact absurd (odd_dvd_of_dvd_two_mul he_odd he2r) hner

private lemma odd_sub_of_not_modEq_two {a b : ℕ} (hle : b ≤ a) (hmod : ¬ a ≡ b [MOD 2]) :
    Odd (a - b) := by
  rw [Nat.odd_iff]
  rw [Nat.ModEq] at hmod
  omega

private lemma coprime_two_two_pow_add_one {k : ℕ} (hk_pos : 0 < k) :
    Nat.Coprime 2 (2 ^ k + 1) := by
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
  exact fun hdvd ↦ prime_ne_two_of_dvd_two_pow_add_one hk_pos hdvd rfl

private lemma coprime_two_pow_sum_sub_one_of_odd {k : ℕ} (hk : Odd k) (ℓ m : ℕ) :
    Nat.Coprime (2 ^ m + 2 ^ ℓ) (2 ^ k - 1) := by
  have h2_cop : Nat.Coprime 2 (2 ^ k - 1) := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    have h2 : 2 ∣ 2 ^ k := dvd_pow_self 2 hk.pos.ne'
    have hge : 2 ≤ 2 ^ k := two_le_two_pow_of_pos hk.pos
    omega
  have hcase {a b : ℕ} (hle : a ≤ b) : Nat.Coprime (2 ^ a + 2 ^ b) (2 ^ k - 1) := by
    have hfac : 2 ^ a + 2 ^ b = 2 ^ a * (2 ^ (b - a) + 1) := by
      conv_lhs => rw [show b = a + (b - a) from (Nat.add_sub_of_le hle).symm, pow_add]
      ring
    rw [hfac]
    exact (h2_cop.pow_left a).mul_left (coprime_two_pow_add_one_two_pow_sub_one_of_odd hk (b - a))
  rcases le_total m ℓ with hle | hle
  · exact hcase hle
  · rw [add_comm]; exact hcase hle

private lemma isCoprime_two_pow_sum_add_one_of_even {k ℓ m : ℕ} (hk_pos : 0 < k)
    (hk_even : Even k) (hmod : ¬ ℓ ≡ m [MOD 2]) :
    IsCoprime ((2 ^ m : ℤ) + 2 ^ ℓ) (2 ^ k + 1 : ℤ) := by
  have hcase {a b : ℕ} (hle : a ≤ b) (hab : ¬ b ≡ a [MOD 2]) :
      Nat.Coprime (2 ^ a + 2 ^ b) (2 ^ k + 1) := by
    have hfac : 2 ^ a + 2 ^ b = 2 ^ a * (2 ^ (b - a) + 1) := by
      conv_lhs => rw [show b = a + (b - a) from (Nat.add_sub_of_le hle).symm, pow_add]
      ring
    rw [hfac]
    exact ((coprime_two_two_pow_add_one hk_pos).pow_left a).mul_left
      (coprime_two_pow_add_one_of_even_of_odd hk_pos hk_even (odd_sub_of_not_modEq_two hle hab))
  have hnat : Nat.Coprime (2 ^ m + 2 ^ ℓ) (2 ^ k + 1) := by
    rcases le_total m ℓ with hle | hle
    · exact hcase hle hmod
    · rw [add_comm]; exact hcase hle fun h ↦ hmod h.symm
  exact mod_cast hnat.isCoprime

private lemma isCoprime_two_pow_sub_add_one_of_not_modEq {k ℓ m : ℕ} (hk_pos : 0 < k)
    (hmod : ¬ ℓ ≡ m [MOD 2]) :
    IsCoprime ((2 ^ ℓ : ℤ) - 2 ^ m) (2 ^ k + 1 : ℤ) := by
  have hcase {a b : ℕ} (hle : a ≤ b) (hab : ¬ b ≡ a [MOD 2]) :
      IsCoprime ((2 ^ b : ℤ) - 2 ^ a) (2 ^ k + 1 : ℤ) := by
    have hfac : 2 ^ b - 2 ^ a = 2 ^ a * (2 ^ (b - a) - 1) := by
      conv_lhs => rw [show b = a + (b - a) from (Nat.add_sub_of_le hle).symm, pow_add]
      rw [Nat.mul_sub_one]
    have hnat : Nat.Coprime (2 ^ b - 2 ^ a) (2 ^ k + 1) := by
      rw [hfac]
      exact ((coprime_two_two_pow_add_one hk_pos).pow_left a).mul_left
        (coprime_two_pow_sub_one_two_pow_add_one_of_odd hk_pos (odd_sub_of_not_modEq_two hle hab))
    have hcast : ((2 ^ b - 2 ^ a : ℕ) : ℤ) = (2 ^ b : ℤ) - 2 ^ a := by
      rw [Nat.cast_sub (Nat.pow_le_pow_right (by decide) hle), Nat.cast_pow, Nat.cast_pow,
        Nat.cast_ofNat]
    exact hcast ▸ (mod_cast hnat.isCoprime)
  rcases le_total m ℓ with hle | hle
  · exact hcase hle hmod
  · simpa only [neg_sub] using (hcase hle fun h ↦ hmod h.symm).neg_left

private lemma bijOn_of_ratFuncComp_neg_one_pow {F : Type*} [Field F] {q : ℕ} (m : ℕ)
    {g : RatFunc F} (hg : ¬ ∃ c : F, g = RatFunc.C c)
    (hbij : Set.BijOn (evalRatFuncP1 F (ratFuncComp (RatFunc.X ^ ((-1 : ℤ) ^ m)) g))
      (unitCircleP1 q F) (unitCircleP1 q F)) :
    Set.BijOn (evalRatFuncP1 F g) (unitCircleP1 q F) (unitCircleP1 q F) := by
  set e : ℤ := (-1 : ℤ) ^ m
  have he_ne : e ≠ 0 := by positivity
  have he_sq : e * e = 1 := by
    rcases m.even_or_odd with hm_ev | hm_od
    · simp [e, hm_ev.neg_one_pow]
    · simp [e, hm_od.neg_one_pow]
  have he_cop : IsCoprime e (q + 1 : ℤ) := by
    rcases m.even_or_odd with hm_ev | hm_od
    · simpa [e, hm_ev.neg_one_pow] using isCoprime_one_left
    · simpa [e, hm_od.neg_one_pow] using isCoprime_one_left.neg_left
  have hXe_neC : ¬ ∃ c : F, (RatFunc.X ^ e : RatFunc F) = RatFunc.C c := ne_C_X_zpow he_ne
  have hH_neC : ¬ ∃ c : F, ratFuncComp (RatFunc.X ^ e) g = RatFunc.C c :=
    ne_C_ratFuncComp hXe_neC hg
  have hg_inv : ratFuncComp (RatFunc.X ^ e) (ratFuncComp (RatFunc.X ^ e) g) = g := by
    rw [← ratFuncComp_assoc _ hXe_neC hg, ratFuncComp_zpow RatFunc.X e hXe_neC, ratFuncComp_X,
      ← zpow_mul, he_sq, zpow_one, ratFuncComp_X]
  have hXe_bij : Set.BijOn (evalRatFuncP1 F (RatFunc.X ^ e : RatFunc F))
      (unitCircleP1 q F) (unitCircleP1 q F) :=
    bijOn_evalRatFuncP1_X_zpow_unitCircleP1 F he_cop
  refine (hXe_bij.comp hbij).congr fun z _ ↦ ?_
  rw [Function.comp_apply, ← evalRatFuncP1_ratFuncComp F _ hH_neC, hg_inv]

/-- Over a finite field $F$ of cardinality $(2^k)^2$, when $\ell \not\equiv m \pmod{2}$, the
rational function `trinomialLowDegRatFunc (2 ^ ℓ) (2 ^ m) F` induces a bijection of
`unitCircleP1 (2 ^ k) F` onto itself. -/
theorem bijOn_trinomialLowDegRatFunc_of_not_modEq {F : Type*} [Field F] [Finite F] {k ℓ m : ℕ}
    (hF : Nat.card F = (2 ^ k) ^ 2) (hmod : ¬ ℓ ≡ m [MOD 2]) :
    Set.BijOn (evalRatFuncP1 F (trinomialLowDegRatFunc (2 ^ ℓ) (2 ^ m) F))
      (unitCircleP1 (2 ^ k) F) (unitCircleP1 (2 ^ k) F) := by
  have : CharP F 2 := charP_two_of_natCard_eq_two_pow_sq hF
  have hk_pos : 0 < k := pos_of_natCard_eq_two_pow_sq hF
  obtain ⟨ω, hω⟩ := exists_orderOf_eq_three hF
  have hQR_ne : 2 ^ ℓ ≠ 2 ^ m := fun heq ↦
    hmod (by rw [Nat.pow_right_injective (by decide : 2 ≤ 2) heq])
  have hg_neC := ne_C_trinomialLowDegRatFunc (F := F) hQR_ne
  refine bijOn_of_ratFuncComp_neg_one_pow m hg_neC ?_
  rw [ratFuncComp_X_zpow_trinomialLowDegRatFunc_of_not_modEq hω hmod]
  have hn_ne : ((2 ^ m : ℤ) + 2 ^ ℓ) ≠ 0 := by positivity
  have hXn_neC := ne_C_X_zpow (K := F) hn_ne
  rcases k.even_or_odd with hk_even | hk_odd
  · rw [bijOn_rho_conj_unitCircleP1_self_iff_of_even hF hω hk_even hXn_neC]
    exact bijOn_evalRatFuncP1_X_zpow_unitCircleP1 F
      (isCoprime_two_pow_sum_add_one_of_even hk_pos hk_even hmod)
  · rw [bijOn_rho_conj_unitCircleP1_self_iff_of_odd hF hω hk_odd hXn_neC,
      show (RatFunc.X ^ ((2 ^ m : ℤ) + 2 ^ ℓ) : RatFunc F) = RatFunc.X ^ (2 ^ m + 2 ^ ℓ : ℕ) by
        norm_cast]
    exact bijOn_evalRatFuncP1_X_pow_sublineP1 F (by positivity)
      (coprime_two_pow_sum_sub_one_of_odd hk_odd ℓ m)

private lemma three_dvd_two_pow_add_one_of_odd {k : ℕ} (hk : Odd k) :
    (3 : ℤ) ∣ (2 ^ k + 1 : ℤ) := by
  obtain ⟨r, rfl⟩ := hk
  have h4 : (3 : ℤ) ∣ (4 : ℤ) ^ r - 1 := by
    simpa using sub_dvd_pow_sub_pow (4 : ℤ) 1 r
  obtain ⟨t, ht⟩ := h4
  refine ⟨2 * t + 1, ?_⟩
  have hp : (2 : ℤ) ^ (2 * r + 1) = 2 * (4 : ℤ) ^ r := by
    rw [pow_succ, mul_comm, show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 r]
  linear_combination 2 * ht + hp

private lemma three_dvd_two_pow_sub_of_modEq {ℓ m : ℕ} (hmod : ℓ ≡ m [MOD 2]) :
    (3 : ℤ) ∣ ((2 ^ ℓ : ℤ) - 2 ^ m) := by
  have hcase {a b : ℕ} (hle : b ≤ a) (hab : a ≡ b [MOD 2]) :
      (3 : ℤ) ∣ ((2 ^ a : ℤ) - 2 ^ b) := by
    have hev : Even (a - b) := by rw [Nat.even_iff]; rw [Nat.ModEq] at hab; omega
    obtain ⟨r, hr⟩ := hev
    have hab_eq : a = b + 2 * r := by omega
    have h4 : (3 : ℤ) ∣ (4 : ℤ) ^ r - 1 := by simpa using sub_dvd_pow_sub_pow (4 : ℤ) 1 r
    have hfac : (2 : ℤ) ^ a - 2 ^ b = (2 : ℤ) ^ b * ((4 : ℤ) ^ r - 1) := by
      rw [hab_eq, pow_add, pow_mul]; norm_num; ring
    exact hfac ▸ dvd_mul_of_dvd_right h4 _
  rcases le_total m ℓ with hle | hle
  · exact hcase hle hmod
  · simpa only [neg_sub] using (hcase hle hmod.symm).neg_right

/-- Over a finite field $F$ of cardinality $(2^k)^2$, when $\ell \equiv m \pmod{2}$ and
$\gcd(2^\ell - 2^m, 2^k + 1) = 1$ in $\mathbb{Z}$, `trinomialLowDegRatFunc (2 ^ ℓ) (2 ^ m) F`
induces a bijection of `unitCircleP1 (2 ^ k) F` onto itself. -/
theorem bijOn_trinomialLowDegRatFunc_of_modEq {F : Type*} [Field F] [Finite F] {k ℓ m : ℕ}
    (hF : Nat.card F = (2 ^ k) ^ 2) (hmod : ℓ ≡ m [MOD 2])
    (hcop : IsCoprime ((2 ^ ℓ : ℤ) - 2 ^ m) (2 ^ k + 1 : ℤ)) :
    Set.BijOn (evalRatFuncP1 F (trinomialLowDegRatFunc (2 ^ ℓ) (2 ^ m) F))
      (unitCircleP1 (2 ^ k) F) (unitCircleP1 (2 ^ k) F) := by
  have : CharP F 2 := charP_two_of_natCard_eq_two_pow_sq hF
  have hk_pos : 0 < k := pos_of_natCard_eq_two_pow_sq hF
  have h2k_ge : 2 ≤ 2 ^ k := two_le_two_pow_of_pos hk_pos
  have hk_even : Even k := by
    rcases k.even_or_odd with hk_ev | hk_od
    · exact hk_ev
    · obtain ⟨x, y, hxy⟩ := hcop
      have hdvd1 := three_dvd_two_pow_sub_of_modEq hmod
      have hdvd2 := three_dvd_two_pow_add_one_of_odd hk_od
      have hdvd_one : (3 : ℤ) ∣ 1 :=
        hxy ▸ dvd_add (dvd_mul_of_dvd_right hdvd1 x) (dvd_mul_of_dvd_right hdvd2 y)
      omega
  have hcop_rev : IsCoprime ((2 ^ m : ℤ) - 2 ^ ℓ) (2 ^ k + 1 : ℤ) := by
    simpa only [neg_sub] using hcop.neg_left
  have hn_ne : ((2 ^ m : ℤ) - 2 ^ ℓ) ≠ 0 := fun h0 ↦ by
    rw [h0, isCoprime_zero_left, Int.isUnit_iff] at hcop_rev
    have hge : (3 : ℤ) ≤ (2 ^ k + 1 : ℤ) := by exact_mod_cast Nat.succ_le_succ h2k_ge
    omega
  have hQR_ne : 2 ^ ℓ ≠ 2 ^ m := fun heq ↦ hn_ne (sub_eq_zero.mpr (by exact_mod_cast heq.symm))
  obtain ⟨ω, hω⟩ := exists_orderOf_eq_three hF
  refine bijOn_of_ratFuncComp_neg_one_pow m (ne_C_trinomialLowDegRatFunc (F := F) hQR_ne) ?_
  rw [ratFuncComp_X_zpow_trinomialLowDegRatFunc_of_modEq hω hmod,
    bijOn_rho_conj_unitCircleP1_self_iff_of_even hF hω hk_even (ne_C_X_zpow hn_ne)]
  exact bijOn_evalRatFuncP1_X_zpow_unitCircleP1 F hcop_rev

/-- Over a finite field $F$ of cardinality $(2^k)^2$, whenever $\gcd(2^\ell - 2^m, 2^k + 1) = 1$
in $\mathbb{Z}$, the auxiliary trinomial $X^{2^\ell + 2^m} + X^{2^m} + 1$ has no roots in
`unitCircleSet (2 ^ k) F`. -/
theorem eval_trinomialAuxPoly_ne_zero_of_isCoprime {F : Type*} [Field F] [Finite F] {k ℓ m : ℕ}
    (hF : Nat.card F = (2 ^ k) ^ 2)
    (hcop : IsCoprime ((2 ^ ℓ : ℤ) - 2 ^ m) (2 ^ k + 1 : ℤ)) :
    ∀ u ∈ unitCircleSet (2 ^ k) F, (X ^ (2 ^ ℓ + 2 ^ m) + X ^ (2 ^ m) + 1 : F[X]).eval u ≠ 0 := by
  have : CharP F 2 := charP_two_of_natCard_eq_two_pow_sq hF
  set q := 2 ^ k; set Q := 2 ^ ℓ; set R := 2 ^ m
  set A : F[X] := X ^ (Q + R) + X ^ R + 1
  intro u hu hAu
  have hu0 : u ≠ 0 := fun h0 ↦ zero_notMem_unitCircleSet q F (h0 ▸ hu)
  have hu_pow : u ^ (q + 1) = 1 := mem_unitCircleSet_iff.mp hu
  have huq : u ^ q = u⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hu_pow])
  have hA_inv : A.eval u⁻¹ = 0 := by
    have hfrob := pow_eval_eq_eval_coeffPowPoly hF A u
    rw [hAu, zero_pow (by positivity : q ≠ 0), coeffPowPoly_X_pow_add_X_pow_add_one, huq] at hfrob
    exact hfrob.symm
  have hconj : u ^ (Q + R) + u ^ Q + 1 = 0 := by
    have hmul : u ^ (Q + R) * A.eval u⁻¹ = 0 := by rw [hA_inv, mul_zero]
    simp only [A, eval_add, eval_pow, eval_X, eval_one, inv_pow] at hmul
    rw [pow_add u Q R] at hmul ⊢
    calc u ^ Q * u ^ R + u ^ Q + 1
        = u ^ Q * u ^ R * ((u ^ Q * u ^ R)⁻¹ + (u ^ R)⁻¹ + 1) := by
          field_simp [pow_ne_zero Q hu0, pow_ne_zero R hu0]; ring
      _ = 0 := hmul
  have hAu' : u ^ (Q + R) + u ^ R + 1 = 0 := by
    simpa only [A, eval_add, eval_pow, eval_X, eval_one] using hAu
  have huQ_eq_uR : u ^ Q = u ^ R := CharTwo.add_eq_zero.mp <| by
    linear_combination hconj + hAu' - (CharTwo.two_eq_zero : (2 : F) = 0) * (u ^ (Q + R) + 1)
  have huz_diff : u ^ ((Q : ℤ) - R) = 1 := by
    rw [zpow_sub₀ hu0, zpow_natCast, zpow_natCast, huQ_eq_uR, div_self (pow_ne_zero R hu0)]
  have huz_q1 : u ^ ((q : ℤ) + 1) = 1 := by
    rw [← Nat.cast_one, ← Nat.cast_add, zpow_natCast, hu_pow]
  obtain ⟨a, b, hab⟩ := hcop
  have hab' : a * ((Q : ℤ) - R) + b * ((q : ℤ) + 1) = 1 := by
    simpa only [Q, R, q, Nat.cast_pow, Nat.cast_ofNat] using hab
  have hu1 : u = 1 := by
    calc u = u ^ (a * ((Q : ℤ) - R) + b * ((q : ℤ) + 1)) := by rw [hab', zpow_one]
      _ = (u ^ ((Q : ℤ) - R)) ^ a * (u ^ ((q : ℤ) + 1)) ^ b := by
            rw [zpow_add₀ hu0, mul_comm a, mul_comm b, zpow_mul, zpow_mul]
      _ = 1 := by rw [huz_diff, huz_q1, one_zpow, one_zpow, mul_one]
  rw [hu1, eval_one_X_pow_add_X_pow_add_one] at hAu
  exact one_ne_zero hAu

/-- Over a finite field $F$ of cardinality $(2^k)^2$, when $\ell \not\equiv m \pmod{2}$, the
auxiliary trinomial $X^{2^\ell + 2^m} + X^{2^m} + 1$ automatically has no roots in
`unitCircleSet (2 ^ k) F`. -/
theorem eval_trinomialAuxPoly_ne_zero_of_not_modEq {F : Type*} [Field F] [Finite F] {k ℓ m : ℕ}
    (hF : Nat.card F = (2 ^ k) ^ 2) (hmod : ¬ ℓ ≡ m [MOD 2]) :
    ∀ u ∈ unitCircleSet (2 ^ k) F, (X ^ (2 ^ ℓ + 2 ^ m) + X ^ (2 ^ m) + 1 : F[X]).eval u ≠ 0 :=
  eval_trinomialAuxPoly_ne_zero_of_isCoprime hF
    (isCoprime_two_pow_sub_add_one_of_not_modEq (pos_of_natCard_eq_two_pow_sq hF) hmod)

/-! ### 4. Main Permutation Trinomial Theorem -/

private lemma pow_eq_of_intModEq_card_sub_one {F : Type*} [Field F] [Finite F] {M : ℕ}
    (hF : Nat.card F = M) (hM : 1 ≤ M) {a b : ℕ}
    (hmod : (a : ℤ) ≡ (b : ℤ) [ZMOD ((M : ℤ) - 1)]) {x : F} (hx : x ≠ 0) :
    x ^ a = x ^ b := by
  let _ := Fintype.ofFinite F
  have hunit : x ^ ((M : ℤ) - 1) = 1 := by
    have hnat : x ^ (M - 1) = 1 := by
      rw [← hF, Nat.card_eq_fintype_card]
      exact FiniteField.pow_card_sub_one_eq_one x hx
    rw [← Nat.cast_one, ← Nat.cast_sub hM, zpow_natCast, hnat]
  obtain ⟨t, ht⟩ := hmod.symm.dvd
  have ha : (a : ℤ) = (b : ℤ) + ((M : ℤ) - 1) * t := by linear_combination ht
  rw [← zpow_natCast x a, ← zpow_natCast x b, ha, zpow_add₀ hx, zpow_mul, hunit, one_zpow,
    mul_one]

/-- Over a finite field $F$ of cardinality $(2^k)^2$, if $d_1, d_2, d_3 > 0$ satisfy
$d_1 \equiv 2^\ell - 2^m + u (2^k + 1)$,
$d_2 \equiv 2^\ell + 2^m + (u - 2^m)(2^k + 1)$, and
$d_3 \equiv -(2^\ell + 2^m) + (u + 2^\ell)(2^k + 1)$ modulo $(2^k)^2 - 1$ for some
$u \in \mathbb{Z}$ and $\gcd(d_1, (2^k)^2 - 1) = 1$, then $X^{d_1} + X^{d_2} + X^{d_3}$
permutes $F$. -/
theorem isPermutation_trinomial_of_congr {F : Type*} [Field F] [Finite F]
    {k ℓ m d₁ d₂ d₃ : ℕ} {u : ℤ}
    (hF : Nat.card F = (2 ^ k) ^ 2)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (hd₁_mod : (d₁ : ℤ) ≡ (2 ^ ℓ : ℤ) - 2 ^ m + u * (2 ^ k + 1) [ZMOD ((2 ^ k : ℤ) ^ 2 - 1)])
    (hd₂_mod :
      (d₂ : ℤ) ≡ (2 ^ ℓ : ℤ) + 2 ^ m + (u - 2 ^ m) * (2 ^ k + 1) [ZMOD ((2 ^ k : ℤ) ^ 2 - 1)])
    (hd₃_mod :
      (d₃ : ℤ) ≡ -((2 ^ ℓ : ℤ) + 2 ^ m) + (u + 2 ^ ℓ) * (2 ^ k + 1)
        [ZMOD ((2 ^ k : ℤ) ^ 2 - 1)])
    (hcop : Nat.Coprime d₁ ((2 ^ k) ^ 2 - 1)) :
    (X ^ d₁ + X ^ d₂ + X ^ d₃ : F[X]).IsPermutation := by
  have : CharP F 2 := charP_two_of_natCard_eq_two_pow_sq hF
  have hk_pos : 0 < k := pos_of_natCard_eq_two_pow_sq hF
  set q := 2 ^ k; set Q := 2 ^ ℓ; set R := 2 ^ m
  have hq2 : 2 ≤ q := two_le_two_pow_of_pos hk_pos
  have hq_sq_ge : 1 ≤ q ^ 2 := by nlinarith
  have hqm1_cast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  have hM_fac_nat : q ^ 2 - 1 = (q + 1) * (q - 1) := by zify [hq_sq_ge, show 1 ≤ q by omega]; ring
  have hd₁_rel : (d₁ : ℤ) ≡ ((d₂ + R * (q - 1) : ℕ) : ℤ) [ZMOD ((q : ℤ) ^ 2 - 1)] := by
    rw [Nat.cast_add, Nat.cast_mul, hqm1_cast]
    have h2 := hd₂_mod.add_right ((2 ^ m : ℤ) * (2 ^ k - 1))
    rw [show (2 ^ ℓ : ℤ) + 2 ^ m + (u - 2 ^ m) * (2 ^ k + 1) + 2 ^ m * (2 ^ k - 1) =
        (2 ^ ℓ : ℤ) - 2 ^ m + u * (2 ^ k + 1) by ring] at h2
    simpa only [R, q, Nat.cast_pow, Nat.cast_ofNat] using hd₁_mod.trans h2.symm
  have hd₃_rel : (d₃ : ℤ) ≡ ((d₂ + (Q + R) * (q - 1) : ℕ) : ℤ) [ZMOD ((q : ℤ) ^ 2 - 1)] := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, hqm1_cast]
    have h2 := hd₂_mod.add_right (((2 ^ ℓ : ℤ) + 2 ^ m) * (2 ^ k - 1))
    rw [show (2 ^ ℓ : ℤ) + 2 ^ m + (u - 2 ^ m) * (2 ^ k + 1) + (2 ^ ℓ + 2 ^ m) * (2 ^ k - 1) =
        -((2 ^ ℓ : ℤ) + 2 ^ m) + (u + 2 ^ ℓ) * (2 ^ k + 1) by ring] at h2
    simpa only [Q, R, q, Nat.cast_pow, Nat.cast_ofNat] using hd₃_mod.trans h2.symm
  set A : F[X] := X ^ (Q + R) + X ^ R + 1
  have heval_eq : (fun x : F ↦ (X ^ d₁ + X ^ d₂ + X ^ d₃ : F[X]).eval x) =
      (fun x : F ↦ (X ^ d₂ * A.comp (X ^ (q - 1)) : F[X]).eval x) := by
    ext x
    by_cases hx0 : x = 0
    · subst hx0; simp [hd₁.ne', hd₂.ne', hd₃.ne']
    · have hx1 := pow_eq_of_intModEq_card_sub_one hF hq_sq_ge
        (by simpa only [Nat.cast_pow] using hd₁_rel) hx0
      have hx3 := pow_eq_of_intModEq_card_sub_one hF hq_sq_ge
        (by simpa only [Nat.cast_pow] using hd₃_rel) hx0
      simp only [A, eval_add, eval_mul, eval_comp, eval_pow, eval_X, eval_one, hx1, hx3]
      rw [pow_add, pow_add, mul_comm R (q - 1), pow_mul, mul_comm (Q + R) (q - 1), pow_mul]
      ring
  have hperm_iff : (X ^ d₁ + X ^ d₂ + X ^ d₃ : F[X]).IsPermutation ↔
      (X ^ d₂ * A.comp (X ^ (q - 1)) : F[X]).IsPermutation := by
    rw [Polynomial.isPermutation_iff, Polynomial.isPermutation_iff, heval_eq]
  rw [hperm_iff, isPermutation_X_pow_mul_comp_X_pow_sub_one_iff hF hd₂ A]
  have hdvd_qm1 : ((q - 1 : ℕ) : ℤ) ∣ ((q : ℤ) ^ 2 - 1) := ⟨(q : ℤ) + 1, by rw [hqm1_cast]; ring⟩
  have hdvd_qp1 : ((q : ℤ) + 1) ∣ ((2 ^ k : ℤ) ^ 2 - 1) :=
    ⟨(q : ℤ) - 1, by simp only [q, Nat.cast_pow, Nat.cast_ofNat]; ring⟩
  have hcop_d₂_qm1 : Nat.Coprime d₂ (q - 1) := by
    obtain ⟨a, b, hab⟩ :=
      (hcop.coprime_dvd_right (hM_fac_nat ▸ dvd_mul_left (q - 1) (q + 1))).isCoprime
    obtain ⟨t, ht⟩ := (hd₁_rel.of_dvd hdvd_qm1).dvd
    rw [Nat.cast_add, Nat.cast_mul] at ht
    exact Nat.isCoprime_iff_coprime.mp
      ⟨a, b + a * (R : ℤ) - a * t, by linear_combination hab + a * ht⟩
  have hsr : (Q + R : ℤ) ≡ (d₂ : ℤ) [ZMOD (q + 1 : ℤ)] := by
    refine Int.ModEq.trans ?_ (hd₂_mod.of_dvd hdvd_qp1).symm
    rw [Int.ModEq]
    simpa only [Q, R, q, Nat.cast_pow, Nat.cast_ofNat] using
      (Int.add_mul_emod_self_right ((2 ^ ℓ : ℤ) + 2 ^ m) (u - 2 ^ m) ((2 ^ k : ℤ) + 1)).symm
  have hcop_QR : IsCoprime ((2 ^ ℓ : ℤ) - 2 ^ m) (2 ^ k + 1 : ℤ) := by
    have hcop_d₁_qp1 : Nat.Coprime d₁ (q + 1) :=
      hcop.coprime_dvd_right (hM_fac_nat ▸ dvd_mul_right (q + 1) (q - 1))
    obtain ⟨a, b, hab⟩ := hcop_d₁_qp1.isCoprime
    rw [Nat.cast_add, Nat.cast_one] at hab
    have hmod_d₁ : (d₁ : ℤ) ≡ (2 ^ ℓ : ℤ) - 2 ^ m [ZMOD ((q : ℤ) + 1)] :=
      (hd₁_mod.of_dvd hdvd_qp1).trans (by
        rw [Int.ModEq]
        simpa only [q, Nat.cast_pow, Nat.cast_ofNat] using
          Int.add_mul_emod_self_right ((2 ^ ℓ : ℤ) - 2 ^ m) u ((2 ^ k : ℤ) + 1))
    obtain ⟨t, ht⟩ := hmod_d₁.dvd
    simp only [q, Nat.cast_pow, Nat.cast_ofNat] at hab ht
    exact ⟨a, b - a * t, by linear_combination hab + a * ht⟩
  refine ⟨hcop_d₂_qm1, (bijOn_eval_X_pow_mul_pow_unitCircleSet_iff hF hsr A).mpr ⟨?_, ?_⟩⟩
  · rw [associatedLowDegRatFunc_trinomial_eq]
    by_cases hmod : ℓ ≡ m [MOD 2]
    · exact bijOn_trinomialLowDegRatFunc_of_modEq hF hmod hcop_QR
    · exact bijOn_trinomialLowDegRatFunc_of_not_modEq hF hmod
  · exact eval_trinomialAuxPoly_ne_zero_of_isCoprime hF hcop_QR

/-- Specialization of `isPermutation_trinomial_of_congr` to `GaloisField 2 (2 * k)` for $k > 0$. -/
theorem isPermutation_trinomial_galoisField {k ℓ m d₁ d₂ d₃ : ℕ} {u : ℤ}
    (hk : 0 < k)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (hd₁_mod : (d₁ : ℤ) ≡ (2 ^ ℓ : ℤ) - 2 ^ m + u * (2 ^ k + 1) [ZMOD ((2 ^ k : ℤ) ^ 2 - 1)])
    (hd₂_mod :
      (d₂ : ℤ) ≡ (2 ^ ℓ : ℤ) + 2 ^ m + (u - 2 ^ m) * (2 ^ k + 1) [ZMOD ((2 ^ k : ℤ) ^ 2 - 1)])
    (hd₃_mod :
      (d₃ : ℤ) ≡ -((2 ^ ℓ : ℤ) + 2 ^ m) + (u + 2 ^ ℓ) * (2 ^ k + 1)
        [ZMOD ((2 ^ k : ℤ) ^ 2 - 1)])
    (hcop : Nat.Coprime d₁ ((2 ^ k) ^ 2 - 1)) :
    (X ^ d₁ + X ^ d₂ + X ^ d₃ : (GaloisField 2 (2 * k))[X]).IsPermutation := by
  have hcard : Nat.card (GaloisField 2 (2 * k)) = (2 ^ k) ^ 2 := by
    rw [GaloisField.card 2 (2 * k) (by omega), mul_comm, pow_mul]
  exact isPermutation_trinomial_of_congr hcard hd₁ hd₂ hd₃ hd₁_mod hd₂_mod hd₃_mod hcop

/-! ### 5. Concrete Intended-Domain Non-Vacuity and Sharpness Witnesses -/

/-- Concrete opposite-parity permutation trinomial over $\mathbb{F}_{16} = \mathrm{GF}(2^4)$
($k = 2, \ell = 2, m = 1, u = 0$, giving $d_1 = 2, d_2 = 11, d_3 = 14$). -/
theorem isPermutation_trinomial_oppositeParity_gf16 :
    (X ^ 2 + X ^ 11 + X ^ 14 : (GaloisField 2 4)[X]).IsPermutation := by
  simpa using isPermutation_trinomial_galoisField (k := 2) (ℓ := 2) (m := 1)
    (d₁ := 2) (d₂ := 11) (d₃ := 14) (u := 0)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Concrete same-parity permutation trinomial over $\mathbb{F}_{256} = \mathrm{GF}(2^8)$
($k = 4, \ell = 3, m = 1, u = 1$, giving $d_1 = 23, d_2 = 248, d_3 = 143$). -/
theorem isPermutation_trinomial_sameParity_gf256 :
    (X ^ 23 + X ^ 248 + X ^ 143 : (GaloisField 2 8)[X]).IsPermutation := by
  simpa using isPermutation_trinomial_galoisField (k := 4) (ℓ := 3) (m := 1)
    (d₁ := 23) (d₂ := 248) (d₃ := 143) (u := 1)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Sharpness of the positivity condition $d_i > 0$: over $\mathbb{F}_4 = \mathrm{GF}(2^2)$
($k = 1, \ell = 2, m = 1, u = 0$), the exponents $d_1 = 2, d_2 = 0, d_3 = 3$ satisfy all modular
and coprimality hypotheses except $d_2 > 0$, yet $X^2 + X^0 + X^3$ fails to permute
$\mathbb{F}_4$ since it maps both $0$ and $1$ to $1$. -/
theorem not_isPermutation_trinomial_zero_exp_gf4 :
    ¬ (X ^ 2 + X ^ 0 + X ^ 3 : (GaloisField 2 2)[X]).IsPermutation := by
  intro hperm
  rw [Polynomial.isPermutation_iff] at hperm
  have heval0 : (X ^ 2 + X ^ 0 + X ^ 3 : (GaloisField 2 2)[X]).eval 0 = 1 := by simp
  have heval1 : (X ^ 2 + X ^ 0 + X ^ 3 : (GaloisField 2 2)[X]).eval 1 = 1 := by
    simp [CharTwo.add_self_eq_zero]
  exact zero_ne_one (hperm.1 (heval0.trans heval1.symm))

end Papers.arxiv_2201_01106
