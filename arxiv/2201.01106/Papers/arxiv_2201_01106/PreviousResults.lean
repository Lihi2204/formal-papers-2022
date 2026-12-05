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

public import Papers.arxiv_2201_01106.MainTheorem
public import Papers.arxiv_2201_01106.MultiplicativeEquivalence

/-!
# Connection of the Permutation Trinomials with Previous Results

This module formalizes the permutation criteria of Wu–Yuan–Ding–Ma and Li–Helleseth and establishes
their explicit congruences and multiplicative-equivalence reductions to the permutation trinomials
$X^{d_1} + X^{d_2} + X^{d_3}$ of Michael E. Zieve's note `arXiv:2201.01106` in Lean with standard
axioms:

1. **Wu–Yuan–Ding–Ma permutation criterion (`isPermutation_wydm_iff`)**: over any finite field $F$
   of cardinality $(2^k)^2$, for odd $s$, even $t$, and $r > 0$ satisfying
   $r \equiv 2^s + 2^t \pmod{2^k + 1}$, the polynomial
   $X^r (X^{(2^s + 2^t)(2^k - 1)} + X^{2^t (2^k - 1)} + 1)$ permutes $F$ if and only if
   $\gcd(r, 2^k - 1) = 1$.
2. **Reduction of opposite-parity trinomials to Wu–Yuan–Ding–Ma**:
   - When $\ell$ is odd and $m$ is even (`dvd_sub_wydm_of_congr`, `wydm_reduction_of_odd_of_even`),
     $X^{d_1} + X^{d_2} + X^{d_3}$ is congruent modulo $X^{|F|} - X$ (and hence multiplicatively
     equivalent) to the Wu–Yuan–Ding–Ma permutation polynomial with $s = \ell$, $t = m$, and
     $r = d_2$.
   - Statement discrepancy witness (`wydm_even_odd_source_offset_counterexample_gf16`): over
     $\mathbb{F}_{16} = \mathrm{GF}(2^4)$ with $k = 2, \ell = 2, m = 1, u = 0$ and
     $d_1 = 2, d_2 = 11, d_3 = 14$, every $r \in \mathbb{N}$ satisfying the offset congruence
     $r \equiv -d_3 - (2^\ell + 2^m)(2^k - 1) \pmod{(2^k)^2 - 1}$ fails both
     $r \equiv 2^m + 2^\ell \pmod{2^k + 1}$ and the congruence
     $f(X) \equiv g(X^{(2^k)^2 - 2}) \pmod{X^{|F|} - X}$.
   - Repaired even-$\ell$, odd-$m$ reduction (`wydm_reduction_of_even_of_odd`,
     `exists_wydm_reduction_of_even_of_odd`, and combined opposite-parity theorem
     `exists_wydm_isMultiplicativelyEquivalent_of_not_modEq`): taking $s = m$, $t = \ell$, and
     $r > 0$ with $r \equiv -d_3 \pmod{(2^k)^2 - 1}$ satisfies all Wu–Yuan–Ding–Ma hypotheses and
     gives $f(X) \equiv g(X^{(2^k)^2 - 2}) \pmod{X^{|F|} - X}$, establishing multiplicative
     equivalence.
3. **Li–Helleseth permutation criterion (`isPermutation_li_helleseth`)**: over any finite field $F$
   of cardinality $(2^k)^2$, whenever $\gcd(2^n - 1, 2^k + 1) = 1$,
   $r (2^n - 1) \equiv 2^n \pmod{2^k + 1}$, and $s (2^n - 1) \equiv -1 \pmod{2^k + 1}$, the
   trinomial $X + X^{1 + r (2^k - 1)} + X^{1 + s (2^k - 1)}$ permutes $F$ (without assuming
   $n < k$).
4. **Multiplicative equivalence of all trinomials to Li–Helleseth
   (`exists_li_helleseth_isMultiplicativelyEquivalent`)**: every permutation trinomial
   $X^{d_1} + X^{d_2} + X^{d_3}$ satisfying the modular and coprimality hypotheses over a finite
   field $F$ of cardinality $(2^k)^2$ satisfies $f(X) \equiv g(X^{d_1}) \pmod{X^{|F|} - X}$ — and
   is therefore multiplicatively equivalent — for an explicit Li–Helleseth permutation trinomial
   $g(X)$ with $n, r, s > 0$.

## Main declarations

- `Papers.arxiv_2201_01106.isPermutation_wydm_iff`
- `Papers.arxiv_2201_01106.dvd_sub_wydm_of_congr`,
  `Papers.arxiv_2201_01106.wydm_reduction_of_odd_of_even`
- `Papers.arxiv_2201_01106.wydm_even_odd_source_offset_counterexample_gf16`,
  `Papers.arxiv_2201_01106.wydm_reduction_of_even_of_odd`,
  `Papers.arxiv_2201_01106.exists_wydm_reduction_of_even_of_odd`,
  `Papers.arxiv_2201_01106.wydm_repaired_even_odd_gf16`,
  `Papers.arxiv_2201_01106.exists_wydm_isMultiplicativelyEquivalent_of_not_modEq`
- `Papers.arxiv_2201_01106.isPermutation_li_helleseth`,
  `Papers.arxiv_2201_01106.exists_li_helleseth_isMultiplicativelyEquivalent`
- `Papers.arxiv_2201_01106.not_isPermutation_wydm_gf16`,
  `Papers.arxiv_2201_01106.isPermutation_li_helleseth_gf16`

## Source correspondence

- `main.tex`, Section 1 (lines 129–148) and Section 3
  (lines 271–329):
  - Proposition 3.1 (`\label{WYDM}`, lines 275–281; generalized to arbitrary `k s t : ℕ` with
    `Odd s` and `Even t` since `Nat.card F = (2 ^ k) ^ 2` forces `0 < k`, `Odd s` forces `0 < s`,
    and `Even t` holds for all even `t ≥ 0`): `isPermutation_wydm_iff`,
    `not_isPermutation_wydm_gf16`.
  - Section 1 Claim (2) (line 135) and Section 3 derivation (lines 283–288):
    `dvd_sub_wydm_of_congr`, `wydm_reduction_of_odd_of_even`,
    `wydm_even_odd_source_offset_counterexample_gf16`, `wydm_reduction_of_even_of_odd`,
    `exists_wydm_reduction_of_even_of_odd`, `wydm_repaired_even_odd_gf16`,
    `exists_wydm_isMultiplicativelyEquivalent_of_not_modEq`.
  - Proposition 3.2 (`\label{LH}`, lines 299–301) and Remark (lines 303–305, omitting `n < k`;
    generalized to arbitrary `k n r s : ℕ` since `Nat.card F = (2 ^ k) ^ 2` forces `0 < k` and
    `Nat.Coprime (2 ^ n - 1) (2 ^ k + 1)` forces `0 < n`): `isPermutation_li_helleseth`,
    `isPermutation_li_helleseth_gf16`.
  - Section 1 Claim (3) (line 137) and Section 3 derivation (lines 307–327):
    `exists_li_helleseth_isMultiplicativelyEquivalent`.
  - Lines 133, 139–146, and 328–329 are bibliographic remarks noting generalizations in external
    papers whose statements are not reproduced in `main.tex`.

## Formalization notes

- Statement discrepancy in the offset of `r` in Section 3, lines 284–287 (`arXiv:2201.01106v2`):
  In the case where $\ell$ is even and $m$ is odd, line 284 sets $s := m$, $t := \ell$, and
  $r \equiv -d_3 - (Q + R)(q - 1) \pmod{q^2 - 1}$ and states that the polynomial $g(X)$ from
  Proposition 3.1 satisfies $f(X) \equiv g(X^{q^2 - 2}) \pmod{X^{q^2} - X}$. Because
  $g(X^{q^2 - 2})$ has exponents congruent modulo $q^2 - 1$ to $-r$, $-r - Q(q - 1)$, and
  $-r - (Q + R)(q - 1)$, whereas Theorem 1.1 gives $d_1 \equiv d_3 - Q(q - 1)$ and
  $d_2 \equiv d_3 - (Q + R)(q - 1) \pmod{q^2 - 1}$, subtracting $(Q + R)(q - 1)$ in the definition
  of $r$ shifts the exponents away from both $r \equiv S + T \pmod{q + 1}$ and $f(X)$. A concrete
  counterexample over $\mathbb{F}_{16}$ ($k = 2, \ell = 2, m = 1, u = 0, d_1 = 2, d_2 = 11,
  d_3 = 14$) is formalized in `wydm_even_odd_source_offset_counterexample_gf16`, and the repaired
  choice $r \equiv -d_3 \pmod{q^2 - 1}$ establishing both $r \equiv S + T \pmod{q + 1}$ and
  $f(X) \equiv g(X^{q^2 - 2}) \pmod{X^{q^2} - X}$ is proved in `wydm_reduction_of_even_of_odd` and
  `exists_wydm_reduction_of_even_of_odd`.
-/

public section

open Polynomial

namespace Papers.arxiv_2201_01106

/-! ### 1. Arithmetic and Finite-Field Congruence Helpers -/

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

private lemma sq_sub_one_eq_mul {q : ℕ} (hq : 1 ≤ q) : q ^ 2 - 1 = (q + 1) * (q - 1) := by
  zify [hq, show 1 ≤ q ^ 2 by nlinarith]
  ring

private lemma X_pow_card_sub_X_dvd_sub_iff_eval_eq {F : Type*} [Field F] [Finite F]
    {f g : F[X]} :
    (X ^ Nat.card F - X : F[X]) ∣ f - g ↔ ∀ x : F, f.eval x = g.eval x := by
  let _ := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card, ← FiniteField.eval_eq_iff_X_pow_card_sub_X_dvd]

private lemma pow_eq_of_intModEq_card_sub_one {F : Type*} [Field F] [Finite F] {M : ℕ}
    (hF : Nat.card F = M) {a b : ℕ}
    (hmod : (a : ℤ) ≡ (b : ℤ) [ZMOD ((M : ℤ) - 1)]) {x : F} (hx : x ≠ 0) :
    x ^ a = x ^ b := by
  let _ := Fintype.ofFinite F
  have hM : 1 ≤ M := by
    have h1 : 1 < Nat.card F := Finite.one_lt_card
    omega
  have hunit : x ^ ((M : ℤ) - 1) = 1 := by
    have hnat : x ^ (M - 1) = 1 := by
      rw [← hF, Nat.card_eq_fintype_card]
      exact FiniteField.pow_card_sub_one_eq_one x hx
    rw [← Nat.cast_one, ← Nat.cast_sub hM, zpow_natCast, hnat]
  obtain ⟨t, ht⟩ := hmod.symm.dvd
  have ha : (a : ℤ) = (b : ℤ) + ((M : ℤ) - 1) * t := by linear_combination ht
  rw [← zpow_natCast x a, ← zpow_natCast x b, ha, zpow_add₀ hx, zpow_mul, hunit, one_zpow,
    mul_one]

private lemma exists_pos_nat_intModEq {P : ℕ} (hP : 0 < P) (z : ℤ) :
    ∃ w : ℕ, 0 < w ∧ (w : ℤ) ≡ z [ZMOD (P : ℤ)] := by
  have hP_pos : (0 : ℤ) < (P : ℤ) := by positivity
  refine ⟨(z % (P : ℤ)).toNat + P, by omega, ?_⟩
  have hnn : 0 ≤ z % (P : ℤ) := Int.emod_nonneg z hP_pos.ne'
  rw [Nat.cast_add, Int.toNat_of_nonneg hnn]
  change (z % (P : ℤ) + (P : ℤ)) % (P : ℤ) = z % (P : ℤ)
  rw [show z % (P : ℤ) + (P : ℤ) = z % (P : ℤ) + 1 * (P : ℤ) by ring,
    Int.add_mul_emod_self_right, Int.emod_emod]

private lemma intModEq_mul_sub_one_of_modEq_add_one {q : ℕ} {x y : ℤ}
    (hxy : x ≡ y [ZMOD ((q : ℤ) + 1)]) :
    x * ((q : ℤ) - 1) ≡ y * ((q : ℤ) - 1) [ZMOD ((q : ℤ) ^ 2 - 1)] := by
  obtain ⟨t, ht⟩ := hxy.dvd
  exact Int.modEq_iff_dvd.mpr ⟨t, by linear_combination ((q : ℤ) - 1) * ht⟩

private lemma coprime_of_intModEq {a b m : ℕ} (ha : Nat.Coprime a m)
    (hmod : (a : ℤ) ≡ (b : ℤ) [ZMOD (m : ℤ)]) : Nat.Coprime b m := by
  obtain ⟨x, y, hxy⟩ := ha.isCoprime
  obtain ⟨t, ht⟩ := hmod.dvd
  exact Nat.isCoprime_iff_coprime.mp ⟨x, y - x * t, by linear_combination hxy + x * ht⟩

private lemma coprime_of_intModEq_neg {a b m : ℕ} (ha : Nat.Coprime a m)
    (hmod : (b : ℤ) ≡ -(a : ℤ) [ZMOD (m : ℤ)]) : Nat.Coprime b m := by
  obtain ⟨x, y, hxy⟩ := ha.isCoprime
  obtain ⟨t, ht⟩ := hmod.dvd
  exact Nat.isCoprime_iff_coprime.mp ⟨-x, y - x * t, by linear_combination hxy + x * ht⟩

/-! ### 2. Wu–Yuan–Ding–Ma Criterion and Opposite-Parity Reductions -/

/-- **Wu–Yuan–Ding–Ma permutation criterion**: over a finite field $F$ of cardinality $(2^k)^2$,
if $s$ is odd, $t$ is even, $r > 0$, and $r \equiv 2^s + 2^t \pmod{2^k + 1}$, then
$X^r (X^{(2^s + 2^t)(2^k - 1)} + X^{2^t (2^k - 1)} + 1)$ permutes $F$ if and only if
$\gcd(r, 2^k - 1) = 1$. -/
theorem isPermutation_wydm_iff {F : Type*} [Field F] [Finite F] {k s t r : ℕ}
    (hF : Nat.card F = (2 ^ k) ^ 2) (hs : Odd s) (ht : Even t) (hr : 0 < r)
    (hrmod : r ≡ 2 ^ s + 2 ^ t [MOD (2 ^ k + 1)]) :
    (X ^ r * (X ^ ((2 ^ s + 2 ^ t) * (2 ^ k - 1)) +
      X ^ (2 ^ t * (2 ^ k - 1)) + 1) : F[X]).IsPermutation ↔
      Nat.Coprime r (2 ^ k - 1) := by
  have : CharP F 2 := charP_two_of_natCard_eq_two_pow_sq hF
  set q := 2 ^ k
  set S := 2 ^ s
  set T := 2 ^ t
  set A : F[X] := X ^ (S + T) + X ^ T + 1
  have hcomp_eq :
      (X ^ ((S + T) * (q - 1)) + X ^ (T * (q - 1)) + 1 : F[X]) = A.comp (X ^ (q - 1)) := by
    simp only [A, add_comp, pow_comp, one_comp, X_comp, ← pow_mul, mul_comm (q - 1)]
  rw [hcomp_eq, isPermutation_X_pow_mul_comp_X_pow_sub_one_iff hF hr A]
  have hnot_mod : ¬ s ≡ t [MOD 2] := by
    intro hst
    have hs1 : s % 2 = 1 := Nat.odd_iff.mp hs
    have ht0 : t % 2 = 0 := Nat.even_iff.mp ht
    rw [Nat.ModEq, hs1, ht0] at hst
    omega
  have hsr : ((S : ℤ) + T) ≡ (r : ℤ) [ZMOD ((q : ℤ) + 1)] := by
    simpa only [Nat.cast_add, Nat.cast_one] using (Int.natCast_modEq_iff.mpr hrmod.symm)
  have hbij : Set.BijOn (fun x : F ↦ (X ^ r * A ^ (q - 1)).eval x)
      (unitCircleSet q F) (unitCircleSet q F) := by
    rw [bijOn_eval_X_pow_mul_pow_unitCircleSet_iff hF hsr A,
      associatedLowDegRatFunc_trinomial_eq]
    exact ⟨bijOn_trinomialLowDegRatFunc_of_not_modEq hF hnot_mod,
      eval_trinomialAuxPoly_ne_zero_of_not_modEq hF hnot_mod⟩
  exact and_iff_left hbij

/-- Over a finite field $F$ of cardinality $(2^k)^2$, whenever $d_1, d_2, d_3 > 0$ satisfy
$d_1 \equiv 2^\ell - 2^m + u (2^k + 1)$, $d_2 \equiv 2^\ell + 2^m + (u - 2^m)(2^k + 1)$, and
$d_3 \equiv -(2^\ell + 2^m) + (u + 2^\ell)(2^k + 1)$ modulo $(2^k)^2 - 1$, the trinomial
$X^{d_1} + X^{d_2} + X^{d_3}$ is congruent modulo $X^{|F|} - X$ to
$X^{d_2} (X^{(2^\ell + 2^m)(2^k - 1)} + X^{2^m (2^k - 1)} + 1)$. -/
theorem dvd_sub_wydm_of_congr {F : Type*} [Field F] [Finite F]
    {k ℓ m d₁ d₂ d₃ : ℕ} {u : ℤ}
    (hF : Nat.card F = (2 ^ k) ^ 2)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (hd₁_mod : (d₁ : ℤ) ≡ (2 ^ ℓ : ℤ) - 2 ^ m + u * (2 ^ k + 1) [ZMOD ((2 ^ k : ℤ) ^ 2 - 1)])
    (hd₂_mod :
      (d₂ : ℤ) ≡ (2 ^ ℓ : ℤ) + 2 ^ m + (u - 2 ^ m) * (2 ^ k + 1) [ZMOD ((2 ^ k : ℤ) ^ 2 - 1)])
    (hd₃_mod :
      (d₃ : ℤ) ≡ -((2 ^ ℓ : ℤ) + 2 ^ m) + (u + 2 ^ ℓ) * (2 ^ k + 1)
        [ZMOD ((2 ^ k : ℤ) ^ 2 - 1)]) :
    (X ^ Nat.card F - X : F[X]) ∣
      (X ^ d₁ + X ^ d₂ + X ^ d₃) -
        X ^ d₂ * (X ^ ((2 ^ ℓ + 2 ^ m) * (2 ^ k - 1)) + X ^ (2 ^ m * (2 ^ k - 1)) + 1) := by
  have hk_pos : 0 < k := pos_of_natCard_eq_two_pow_sq hF
  set q := 2 ^ k
  set Q := 2 ^ ℓ
  set R := 2 ^ m
  have hq2 : 2 ≤ q := two_le_two_pow_of_pos hk_pos
  have hqm1_cast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  have hd₁_rel : (d₁ : ℤ) ≡ ((d₂ + R * (q - 1) : ℕ) : ℤ) [ZMOD (((q ^ 2 : ℕ) : ℤ) - 1)] := by
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, hqm1_cast]
    have h2 := hd₂_mod.add_right ((2 ^ m : ℤ) * (2 ^ k - 1))
    rw [show (2 ^ ℓ : ℤ) + 2 ^ m + (u - 2 ^ m) * (2 ^ k + 1) + 2 ^ m * (2 ^ k - 1) =
        (2 ^ ℓ : ℤ) - 2 ^ m + u * (2 ^ k + 1) by ring] at h2
    simpa only [R, q, Nat.cast_pow, Nat.cast_ofNat] using hd₁_mod.trans h2.symm
  have hd₃_rel :
      (d₃ : ℤ) ≡ ((d₂ + (Q + R) * (q - 1) : ℕ) : ℤ) [ZMOD (((q ^ 2 : ℕ) : ℤ) - 1)] := by
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_add, hqm1_cast]
    have h2 := hd₂_mod.add_right (((2 ^ ℓ : ℤ) + 2 ^ m) * (2 ^ k - 1))
    rw [show (2 ^ ℓ : ℤ) + 2 ^ m + (u - 2 ^ m) * (2 ^ k + 1) + (2 ^ ℓ + 2 ^ m) * (2 ^ k - 1) =
        -((2 ^ ℓ : ℤ) + 2 ^ m) + (u + 2 ^ ℓ) * (2 ^ k + 1) by ring] at h2
    simpa only [Q, R, q, Nat.cast_pow, Nat.cast_ofNat] using hd₃_mod.trans h2.symm
  rw [X_pow_card_sub_X_dvd_sub_iff_eval_eq]
  intro x
  by_cases hx0 : x = 0
  · subst hx0
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one,
      zero_pow hd₁.ne', zero_pow hd₂.ne', zero_pow hd₃.ne', zero_add, zero_mul]
  · have hx1 := pow_eq_of_intModEq_card_sub_one hF hd₁_rel hx0
    have hx3 := pow_eq_of_intModEq_card_sub_one hF hd₃_rel hx0
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one, hx1, hx3, pow_add]
    ring

/-- **Reduction to Wu–Yuan–Ding–Ma for odd $\ell$ and even $m$**: over a finite field $F$ of
cardinality $(2^k)^2$, if $\ell$ is odd, $m$ is even, $d_1, d_2, d_3 > 0$ satisfy the trinomial
congruences modulo $(2^k)^2 - 1$, and $\gcd(d_1, (2^k)^2 - 1) = 1$, then setting $s = \ell$,
$t = m$, and $r = d_2$ yields a Wu–Yuan–Ding–Ma permutation polynomial congruent modulo
$X^{|F|} - X$ (and hence multiplicatively equivalent) to $X^{d_1} + X^{d_2} + X^{d_3}$. -/
theorem wydm_reduction_of_odd_of_even {F : Type*} [Field F] [Finite F]
    {k ℓ m d₁ d₂ d₃ : ℕ} {u : ℤ}
    (hF : Nat.card F = (2 ^ k) ^ 2)
    (hℓ : Odd ℓ) (hm : Even m)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (hd₁_mod : (d₁ : ℤ) ≡ (2 ^ ℓ : ℤ) - 2 ^ m + u * (2 ^ k + 1) [ZMOD ((2 ^ k : ℤ) ^ 2 - 1)])
    (hd₂_mod :
      (d₂ : ℤ) ≡ (2 ^ ℓ : ℤ) + 2 ^ m + (u - 2 ^ m) * (2 ^ k + 1) [ZMOD ((2 ^ k : ℤ) ^ 2 - 1)])
    (hd₃_mod :
      (d₃ : ℤ) ≡ -((2 ^ ℓ : ℤ) + 2 ^ m) + (u + 2 ^ ℓ) * (2 ^ k + 1)
        [ZMOD ((2 ^ k : ℤ) ^ 2 - 1)])
    (hcop : Nat.Coprime d₁ ((2 ^ k) ^ 2 - 1)) :
    d₂ ≡ 2 ^ ℓ + 2 ^ m [MOD (2 ^ k + 1)] ∧
      Nat.Coprime d₂ (2 ^ k - 1) ∧
      (X ^ d₂ * (X ^ ((2 ^ ℓ + 2 ^ m) * (2 ^ k - 1)) +
        X ^ (2 ^ m * (2 ^ k - 1)) + 1) : F[X]).IsPermutation ∧
      (X ^ Nat.card F - X : F[X]) ∣
        (X ^ d₁ + X ^ d₂ + X ^ d₃) -
          X ^ d₂ * (X ^ ((2 ^ ℓ + 2 ^ m) * (2 ^ k - 1)) + X ^ (2 ^ m * (2 ^ k - 1)) + 1) ∧
      IsMultiplicativelyEquivalent (X ^ d₁ + X ^ d₂ + X ^ d₃ : F[X])
        (X ^ d₂ * (X ^ ((2 ^ ℓ + 2 ^ m) * (2 ^ k - 1)) + X ^ (2 ^ m * (2 ^ k - 1)) + 1)) := by
  have hk_pos : 0 < k := pos_of_natCard_eq_two_pow_sq hF
  set q := 2 ^ k
  have hq2 : 2 ≤ q := two_le_two_pow_of_pos hk_pos
  have hqm1_cast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  have hM_fac : q ^ 2 - 1 = (q + 1) * (q - 1) := sq_sub_one_eq_mul (by omega)
  have hdvd_qp1 : ((q + 1 : ℕ) : ℤ) ∣ ((2 ^ k : ℤ) ^ 2 - 1) :=
    ⟨(q : ℤ) - 1, by simp only [q, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; ring⟩
  have hdvd_qm1 : ((q - 1 : ℕ) : ℤ) ∣ ((2 ^ k : ℤ) ^ 2 - 1) :=
    ⟨(q : ℤ) + 1, by rw [hqm1_cast]; simp only [q, Nat.cast_pow, Nat.cast_ofNat]; ring⟩
  have hd₂_qp1 : d₂ ≡ 2 ^ ℓ + 2 ^ m [MOD (q + 1)] := by
    apply Int.natCast_modEq_iff.mp
    refine (hd₂_mod.of_dvd hdvd_qp1).trans ?_
    refine Int.modEq_iff_dvd.mpr ⟨-(u - 2 ^ m), ?_⟩
    simp only [q, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    ring
  have hd₁_d₂_qm1 : (d₁ : ℤ) ≡ (d₂ : ℤ) [ZMOD ((q - 1 : ℕ) : ℤ)] := by
    have hdiff : ((2 ^ ℓ : ℤ) - 2 ^ m + u * (2 ^ k + 1)) -
        ((2 ^ ℓ : ℤ) + 2 ^ m + (u - 2 ^ m) * (2 ^ k + 1)) =
        ((q - 1 : ℕ) : ℤ) * (2 ^ m : ℤ) := by
      rw [hqm1_cast]; simp only [q, Nat.cast_pow, Nat.cast_ofNat]; ring
    have h1 := hd₁_mod.of_dvd hdvd_qm1
    have h2 := hd₂_mod.of_dvd hdvd_qm1
    refine h1.trans (Int.ModEq.trans ?_ h2.symm)
    exact Int.modEq_iff_dvd.mpr ⟨-(2 ^ m : ℤ), by linear_combination -hdiff⟩
  have hd₁_cop_qm1 : Nat.Coprime d₁ (q - 1) :=
    hcop.coprime_dvd_right (hM_fac ▸ dvd_mul_left (q - 1) (q + 1))
  have hd₂_cop_qm1 : Nat.Coprime d₂ (q - 1) := coprime_of_intModEq hd₁_cop_qm1 hd₁_d₂_qm1
  have hg_perm := (isPermutation_wydm_iff hF hℓ hm hd₂ hd₂_qp1).mpr hd₂_cop_qm1
  have hdvd := dvd_sub_wydm_of_congr hF hd₁ hd₂ hd₃ hd₁_mod hd₂_mod hd₃_mod
  exact ⟨hd₂_qp1, hd₂_cop_qm1, hg_perm, hdvd, IsMultiplicativelyEquivalent.of_dvd_sub_self hdvd⟩

/-- **Concrete counterexample over $\mathbb{F}_{16} = \mathrm{GF}(2^4)$ to the unshifted-vs-shifted
offset congruence**: for $k = 2$, $\ell = 2$ (even), $m = 1$ (odd), $u = 0$, and
$d_1 = 2, d_2 = 11, d_3 = 14$, all trinomial permutation hypotheses hold simultaneously, yet for
every $r \in \mathbb{N}$ satisfying
$r \equiv -d_3 - (2^\ell + 2^m)(2^k - 1) \pmod{(2^k)^2 - 1}$, neither
$r \equiv 2^m + 2^\ell \pmod{2^k + 1}$ nor
$(X^{|F|} - X) \mid (X^2 + X^{11} + X^{14}) - g(X^{(2^k)^2 - 2})$ holds. -/
theorem wydm_even_odd_source_offset_counterexample_gf16 :
    (0 < 2 ∧ 0 < 2 ∧ 0 < 1 ∧ 2 ≠ 1 ∧ Even 2 ∧ Odd 1 ∧
      Nat.card (GaloisField 2 4) = (2 ^ 2) ^ 2 ∧
      0 < 2 ∧ 0 < 11 ∧ 0 < 14 ∧
      ((2 : ℤ) ≡ (2 ^ 2 : ℤ) - 2 ^ 1 + 0 * (2 ^ 2 + 1) [ZMOD ((2 ^ 2 : ℤ) ^ 2 - 1)]) ∧
      ((11 : ℤ) ≡ (2 ^ 2 : ℤ) + 2 ^ 1 + (0 - 2 ^ 1) * (2 ^ 2 + 1)
        [ZMOD ((2 ^ 2 : ℤ) ^ 2 - 1)]) ∧
      ((14 : ℤ) ≡ -((2 ^ 2 : ℤ) + 2 ^ 1) + (0 + 2 ^ 2) * (2 ^ 2 + 1)
        [ZMOD ((2 ^ 2 : ℤ) ^ 2 - 1)]) ∧
      Nat.Coprime 2 ((2 ^ 2) ^ 2 - 1)) ∧
    ∀ r : ℕ,
      (r : ℤ) ≡ -(14 : ℤ) - ((2 ^ 2 : ℤ) + 2 ^ 1) * (2 ^ 2 - 1)
        [ZMOD ((2 ^ 2 : ℤ) ^ 2 - 1)] →
      ¬ (r ≡ 2 ^ 1 + 2 ^ 2 [MOD (2 ^ 2 + 1)]) ∧
        ¬ ((X ^ Nat.card (GaloisField 2 4) - X : (GaloisField 2 4)[X]) ∣
            (X ^ 2 + X ^ 11 + X ^ 14) -
              (X ^ r * (X ^ ((2 ^ 1 + 2 ^ 2) * (2 ^ 2 - 1)) +
                X ^ (2 ^ 2 * (2 ^ 2 - 1)) + 1)).comp (X ^ ((2 ^ 2) ^ 2 - 2))) := by
  have hcard : Nat.card (GaloisField 2 4) = 16 := by
    simpa using GaloisField.card 2 4 (by decide)
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by rw [hcard]; decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩, ?_⟩
  intro r hr
  have hr15 : r % 15 = 13 := by
    change (r : ℤ) % 15 = (-32 : ℤ) % 15 at hr
    omega
  have hr_pos : 0 < r := by omega
  refine ⟨by rw [Nat.ModEq]; omega, fun hdvd ↦ ?_⟩
  rw [X_pow_card_sub_X_dvd_sub_iff_eval_eq] at hdvd
  set F := GaloisField 2 4
  let _ := Fintype.ofFinite F
  have hf_card : Fintype.card F = 16 := by rw [← Nat.card_eq_fintype_card, hcard]
  have heval_g : ∀ x : F,
      ((X ^ r * (X ^ ((2 ^ 1 + 2 ^ 2) * (2 ^ 2 - 1)) +
        X ^ (2 ^ 2 * (2 ^ 2 - 1)) + 1) : F[X]).comp (X ^ ((2 ^ 2) ^ 2 - 2))).eval x =
        (X ^ 2 + X ^ 5 + X ^ 14 : F[X]).eval x := by
    intro x
    change ((X ^ r * (X ^ 18 + X ^ 12 + 1) : F[X]).comp (X ^ 14)).eval x =
      (X ^ 2 + X ^ 5 + X ^ 14 : F[X]).eval x
    by_cases hx0 : x = 0
    · subst hx0
      simp [zero_pow hr_pos.ne']
    · have hm1 : ((14 * r : ℕ) : ℤ) ≡ (2 : ℤ) [ZMOD ((16 : ℤ) - 1)] := by
        change ((14 * r : ℕ) : ℤ) % 15 = (2 : ℤ) % 15
        omega
      have hm2 : ((14 * r + 14 * 12 : ℕ) : ℤ) ≡ (5 : ℤ) [ZMOD ((16 : ℤ) - 1)] := by
        change ((14 * r + 14 * 12 : ℕ) : ℤ) % 15 = (5 : ℤ) % 15
        omega
      have hm3 : ((14 * r + 14 * 18 : ℕ) : ℤ) ≡ (14 : ℤ) [ZMOD ((16 : ℤ) - 1)] := by
        change ((14 * r + 14 * 18 : ℕ) : ℤ) % 15 = (14 : ℤ) % 15
        omega
      have hx_r := pow_eq_of_intModEq_card_sub_one hcard hm1 hx0
      have hx_12 := pow_eq_of_intModEq_card_sub_one hcard hm2 hx0
      have hx_18 := pow_eq_of_intModEq_card_sub_one hcard hm3 hx0
      simp only [eval_comp, eval_mul, eval_add, eval_pow, eval_X, eval_one, ← pow_mul]
      calc x ^ (14 * r) * (x ^ (14 * 18) + x ^ (14 * 12) + 1)
          = x ^ (14 * r + 14 * 18) + x ^ (14 * r + 14 * 12) + x ^ (14 * r) := by
            simp only [pow_add]; ring
        _ = x ^ 2 + x ^ 5 + x ^ 14 := by rw [hx_18, hx_12, hx_r]; ring
  have hdiff_zero : ∀ x ∈ (Finset.univ : Finset F), (X ^ 11 - X ^ 5 : F[X]).eval x = 0 := by
    intro x _
    have hx := (hdvd x).trans (heval_g x)
    simp only [eval_add, eval_sub, eval_pow, eval_X] at hx ⊢
    linear_combination hx
  have hdeg : (X ^ 11 - X ^ 5 : F[X]).degree < ((Finset.univ : Finset F).card : WithBot ℕ) := by
    rw [Finset.card_univ, hf_card]
    refine (degree_sub_le (X ^ 11 : F[X]) (X ^ 5)).trans_lt ?_
    rw [degree_X_pow, degree_X_pow]
    decide
  have hp0 : (X ^ 11 - X ^ 5 : F[X]) = 0 :=
    eq_zero_of_degree_lt_of_eval_finset_eq_zero Finset.univ hdeg hdiff_zero
  have hc11 := congrArg (fun p : F[X] ↦ p.coeff 11) hp0
  simp [coeff_X_pow] at hc11

/-- **Repaired reduction to Wu–Yuan–Ding–Ma for even $\ell$ and odd $m$**: over a finite field $F$
of cardinality $(2^k)^2$, if $\ell$ is even, $m$ is odd, $d_1, d_2, d_3 > 0$ satisfy the trinomial
congruences modulo $(2^k)^2 - 1$, and $\gcd(d_1, (2^k)^2 - 1) = 1$, then for any $r > 0$ satisfying
$r \equiv -d_3 \pmod{(2^k)^2 - 1}$, setting $s = m$ and $t = \ell$ yields a Wu–Yuan–Ding–Ma
permutation polynomial $g(X)$ satisfying $r \equiv 2^m + 2^\ell \pmod{2^k + 1}$,
$\gcd(r, 2^k - 1) = 1$, $f(X) \equiv g(X^{(2^k)^2 - 2}) \pmod{X^{|F|} - X}$, and multiplicative
equivalence between $f(X) = X^{d_1} + X^{d_2} + X^{d_3}$ and $g(X)$. -/
theorem wydm_reduction_of_even_of_odd {F : Type*} [Field F] [Finite F]
    {k ℓ m d₁ d₂ d₃ r : ℕ} {u : ℤ}
    (hF : Nat.card F = (2 ^ k) ^ 2)
    (hℓ : Even ℓ) (hm : Odd m)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (hd₁_mod : (d₁ : ℤ) ≡ (2 ^ ℓ : ℤ) - 2 ^ m + u * (2 ^ k + 1) [ZMOD ((2 ^ k : ℤ) ^ 2 - 1)])
    (hd₂_mod :
      (d₂ : ℤ) ≡ (2 ^ ℓ : ℤ) + 2 ^ m + (u - 2 ^ m) * (2 ^ k + 1) [ZMOD ((2 ^ k : ℤ) ^ 2 - 1)])
    (hd₃_mod :
      (d₃ : ℤ) ≡ -((2 ^ ℓ : ℤ) + 2 ^ m) + (u + 2 ^ ℓ) * (2 ^ k + 1)
        [ZMOD ((2 ^ k : ℤ) ^ 2 - 1)])
    (hcop : Nat.Coprime d₁ ((2 ^ k) ^ 2 - 1))
    (hr : 0 < r)
    (hrmod_sq : (r : ℤ) ≡ -(d₃ : ℤ) [ZMOD ((2 ^ k : ℤ) ^ 2 - 1)]) :
    r ≡ 2 ^ m + 2 ^ ℓ [MOD (2 ^ k + 1)] ∧
      Nat.Coprime r (2 ^ k - 1) ∧
      (X ^ r * (X ^ ((2 ^ m + 2 ^ ℓ) * (2 ^ k - 1)) +
        X ^ (2 ^ ℓ * (2 ^ k - 1)) + 1) : F[X]).IsPermutation ∧
      (X ^ Nat.card F - X : F[X]) ∣
        (X ^ d₁ + X ^ d₂ + X ^ d₃) -
          (X ^ r * (X ^ ((2 ^ m + 2 ^ ℓ) * (2 ^ k - 1)) +
            X ^ (2 ^ ℓ * (2 ^ k - 1)) + 1)).comp (X ^ ((2 ^ k) ^ 2 - 2)) ∧
      IsMultiplicativelyEquivalent (X ^ d₁ + X ^ d₂ + X ^ d₃ : F[X])
        (X ^ r * (X ^ ((2 ^ m + 2 ^ ℓ) * (2 ^ k - 1)) + X ^ (2 ^ ℓ * (2 ^ k - 1)) + 1)) := by
  have hk_pos : 0 < k := pos_of_natCard_eq_two_pow_sq hF
  set q := 2 ^ k
  set Q := 2 ^ ℓ
  set R := 2 ^ m
  have hq2 : 2 ≤ q := two_le_two_pow_of_pos hk_pos
  have hq_sq4 : 4 ≤ q ^ 2 := by nlinarith
  have hqm1_cast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  have hq2m2_cast : ((q ^ 2 - 2 : ℕ) : ℤ) = (q : ℤ) ^ 2 - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat]
  have hM_fac : q ^ 2 - 1 = (q + 1) * (q - 1) := sq_sub_one_eq_mul (by omega)
  have hdvd_qp1 : ((q + 1 : ℕ) : ℤ) ∣ ((2 ^ k : ℤ) ^ 2 - 1) :=
    ⟨(q : ℤ) - 1, by simp only [q, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; ring⟩
  have hdvd_qm1 : ((q - 1 : ℕ) : ℤ) ∣ ((2 ^ k : ℤ) ^ 2 - 1) :=
    ⟨(q : ℤ) + 1, by rw [hqm1_cast]; simp only [q, Nat.cast_pow, Nat.cast_ofNat]; ring⟩
  have hr_qp1 : r ≡ R + Q [MOD (q + 1)] := by
    apply Int.natCast_modEq_iff.mp
    refine (hrmod_sq.of_dvd hdvd_qp1).trans ((hd₃_mod.of_dvd hdvd_qp1).neg.trans ?_)
    exact Int.modEq_iff_dvd.mpr
      ⟨u + 2 ^ ℓ,
        by simp only [Q, R, q, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; ring⟩
  have hd₁_cop_qm1 : Nat.Coprime d₁ (q - 1) :=
    hcop.coprime_dvd_right (hM_fac ▸ dvd_mul_left (q - 1) (q + 1))
  have hr_neg_d₁_qm1 : (r : ℤ) ≡ -(d₁ : ℤ) [ZMOD ((q - 1 : ℕ) : ℤ)] := by
    have hdiff : (-((2 ^ ℓ : ℤ) + 2 ^ m) + (u + 2 ^ ℓ) * (2 ^ k + 1)) -
        ((2 ^ ℓ : ℤ) - 2 ^ m + u * (2 ^ k + 1)) =
        ((q - 1 : ℕ) : ℤ) * (2 ^ ℓ : ℤ) := by
      rw [hqm1_cast]; simp only [q, Nat.cast_pow, Nat.cast_ofNat]; ring
    have hd₃_d₁ : (d₃ : ℤ) ≡ (d₁ : ℤ) [ZMOD ((q - 1 : ℕ) : ℤ)] :=
      (hd₃_mod.of_dvd hdvd_qm1).trans <|
        (Int.modEq_iff_dvd.mpr ⟨-(2 ^ ℓ : ℤ), by linear_combination -hdiff⟩).trans
          (hd₁_mod.of_dvd hdvd_qm1).symm
    exact (hrmod_sq.of_dvd hdvd_qm1).trans hd₃_d₁.neg
  have hr_cop_qm1 : Nat.Coprime r (q - 1) := coprime_of_intModEq_neg hd₁_cop_qm1 hr_neg_d₁_qm1
  have hg_perm := (isPermutation_wydm_iff hF hm hℓ hr hr_qp1).mpr hr_cop_qm1
  have hinv_mod : ((q ^ 2 - 2 : ℕ) : ℤ) ≡ -1 [ZMOD ((2 ^ k : ℤ) ^ 2 - 1)] := by
    rw [hq2m2_cast]
    exact Int.modEq_iff_dvd.mpr ⟨-1, by simp only [q, Nat.cast_pow, Nat.cast_ofNat]; ring⟩
  have hexp₃ : (((q ^ 2 - 2) * r : ℕ) : ℤ) ≡ (d₃ : ℤ) [ZMOD (((q ^ 2 : ℕ) : ℤ) - 1)] := by
    rw [Nat.cast_pow, Nat.cast_mul]
    have hmul := hinv_mod.mul hrmod_sq
    rw [neg_mul_neg, one_mul] at hmul
    simpa only [q, Nat.cast_pow, Nat.cast_ofNat] using hmul
  have hexp_shift {A d : ℕ}
      (hd : (d₃ : ℤ) + -(A : ℤ) * (2 ^ k - 1) ≡ (d : ℤ) [ZMOD ((2 ^ k : ℤ) ^ 2 - 1)]) :
      (((q ^ 2 - 2) * r + (q ^ 2 - 2) * (A * (q - 1)) : ℕ) : ℤ) ≡
        (d : ℤ) [ZMOD (((q ^ 2 : ℕ) : ℤ) - 1)] := by
    have hA : (((q ^ 2 - 2) * (A * (q - 1)) : ℕ) : ℤ) ≡
        -(A : ℤ) * (2 ^ k - 1) [ZMOD ((2 ^ k : ℤ) ^ 2 - 1)] := by
      rw [Nat.cast_mul, Nat.cast_mul, hqm1_cast]
      simpa only [q, Nat.cast_pow, Nat.cast_ofNat, neg_one_mul, neg_mul, one_mul] using
        hinv_mod.mul_right ((A : ℤ) * ((q : ℤ) - 1))
    have hexp₃' : (((q ^ 2 - 2) * r : ℕ) : ℤ) ≡ (d₃ : ℤ) [ZMOD ((2 ^ k : ℤ) ^ 2 - 1)] := by
      simpa only [q, Nat.cast_pow, Nat.cast_ofNat] using hexp₃
    rw [Nat.cast_add]
    simpa only [q, Nat.cast_pow, Nat.cast_ofNat] using (hexp₃'.add hA).trans hd
  have hexp₁ := hexp_shift (A := Q) (d := d₁) <| by
    have h1 := hd₃_mod.add_right (-(2 ^ ℓ : ℤ) * (2 ^ k - 1))
    rw [show -((2 ^ ℓ : ℤ) + 2 ^ m) + (u + 2 ^ ℓ) * (2 ^ k + 1) + -(2 ^ ℓ : ℤ) * (2 ^ k - 1) =
        (2 ^ ℓ : ℤ) - 2 ^ m + u * (2 ^ k + 1) by ring] at h1
    simpa only [Q, Nat.cast_pow, Nat.cast_ofNat] using h1.trans hd₁_mod.symm
  have hexp₂ := hexp_shift (A := R + Q) (d := d₂) <| by
    have h1 := hd₃_mod.add_right (-((2 ^ m : ℤ) + 2 ^ ℓ) * (2 ^ k - 1))
    rw [show -((2 ^ ℓ : ℤ) + 2 ^ m) + (u + 2 ^ ℓ) * (2 ^ k + 1) +
        -((2 ^ m : ℤ) + 2 ^ ℓ) * (2 ^ k - 1) =
        (2 ^ ℓ : ℤ) + 2 ^ m + (u - 2 ^ m) * (2 ^ k + 1) by ring] at h1
    simpa only [Q, R, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using h1.trans hd₂_mod.symm
  have hq2m2_pos : 0 < q ^ 2 - 2 := by omega
  have hdvd : (X ^ Nat.card F - X : F[X]) ∣
      (X ^ d₁ + X ^ d₂ + X ^ d₃) -
        (X ^ r * (X ^ ((R + Q) * (q - 1)) + X ^ (Q * (q - 1)) + 1)).comp (X ^ (q ^ 2 - 2)) := by
    rw [X_pow_card_sub_X_dvd_sub_iff_eval_eq]
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      simp only [eval_comp, eval_add, eval_mul, eval_pow, eval_X, eval_one,
        zero_pow hd₁.ne', zero_pow hd₂.ne', zero_pow hd₃.ne',
        zero_pow hq2m2_pos.ne', zero_pow hr.ne', zero_add, zero_mul]
    · have hx3 := pow_eq_of_intModEq_card_sub_one hF hexp₃ hx0
      have hx1 := pow_eq_of_intModEq_card_sub_one hF hexp₁ hx0
      have hx2 := pow_eq_of_intModEq_card_sub_one hF hexp₂ hx0
      simp only [eval_comp, eval_add, eval_mul, eval_pow, eval_X, eval_one, ← pow_mul]
      symm
      calc x ^ ((q ^ 2 - 2) * r) *
            (x ^ ((q ^ 2 - 2) * ((R + Q) * (q - 1))) + x ^ ((q ^ 2 - 2) * (Q * (q - 1))) + 1)
          = x ^ ((q ^ 2 - 2) * r + (q ^ 2 - 2) * ((R + Q) * (q - 1))) +
              x ^ ((q ^ 2 - 2) * r + (q ^ 2 - 2) * (Q * (q - 1))) +
              x ^ ((q ^ 2 - 2) * r) := by simp only [pow_add]; ring
        _ = x ^ d₁ + x ^ d₂ + x ^ d₃ := by rw [hx2, hx1, hx3]; ring
  have hcop_inv : Nat.Coprime (q ^ 2 - 2) (Nat.card F - 1) := by
    rw [hF]; exact Nat.isCoprime_iff_coprime.mp ⟨-1, 1, by omega⟩
  exact ⟨hr_qp1, hr_cop_qm1, hg_perm, hdvd,
    IsMultiplicativelyEquivalent.of_dvd_sub hq2m2_pos hcop_inv hdvd⟩

/-- Existential form of `wydm_reduction_of_even_of_odd` explicitly constructing $r > 0$ with
$r \equiv -d_3 \pmod{(2^k)^2 - 1}$. -/
theorem exists_wydm_reduction_of_even_of_odd {F : Type*} [Field F] [Finite F]
    {k ℓ m d₁ d₂ d₃ : ℕ} {u : ℤ} (hF : Nat.card F = (2 ^ k) ^ 2) (hℓ : Even ℓ) (hm : Odd m)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (hd₁_mod : (d₁ : ℤ) ≡ (2 ^ ℓ : ℤ) - 2 ^ m + u * (2 ^ k + 1) [ZMOD ((2 ^ k : ℤ) ^ 2 - 1)])
    (hd₂_mod :
      (d₂ : ℤ) ≡ (2 ^ ℓ : ℤ) + 2 ^ m + (u - 2 ^ m) * (2 ^ k + 1) [ZMOD ((2 ^ k : ℤ) ^ 2 - 1)])
    (hd₃_mod :
      (d₃ : ℤ) ≡ -((2 ^ ℓ : ℤ) + 2 ^ m) + (u + 2 ^ ℓ) * (2 ^ k + 1)
        [ZMOD ((2 ^ k : ℤ) ^ 2 - 1)])
    (hcop : Nat.Coprime d₁ ((2 ^ k) ^ 2 - 1)) :
    ∃ r : ℕ, 0 < r ∧ (r : ℤ) ≡ -(d₃ : ℤ) [ZMOD ((2 ^ k : ℤ) ^ 2 - 1)] ∧
      r ≡ 2 ^ m + 2 ^ ℓ [MOD (2 ^ k + 1)] ∧ Nat.Coprime r (2 ^ k - 1) ∧
      (X ^ r * (X ^ ((2 ^ m + 2 ^ ℓ) * (2 ^ k - 1)) +
        X ^ (2 ^ ℓ * (2 ^ k - 1)) + 1) : F[X]).IsPermutation ∧
      (X ^ Nat.card F - X : F[X]) ∣
        (X ^ d₁ + X ^ d₂ + X ^ d₃) -
          (X ^ r * (X ^ ((2 ^ m + 2 ^ ℓ) * (2 ^ k - 1)) +
            X ^ (2 ^ ℓ * (2 ^ k - 1)) + 1)).comp (X ^ ((2 ^ k) ^ 2 - 2)) ∧
      IsMultiplicativelyEquivalent (X ^ d₁ + X ^ d₂ + X ^ d₃ : F[X])
        (X ^ r * (X ^ ((2 ^ m + 2 ^ ℓ) * (2 ^ k - 1)) + X ^ (2 ^ ℓ * (2 ^ k - 1)) + 1)) := by
  have hk_pos : 0 < k := pos_of_natCard_eq_two_pow_sq hF
  have hq2 : 2 ≤ 2 ^ k := two_le_two_pow_of_pos hk_pos
  have hq_sq4 : 4 ≤ (2 ^ k) ^ 2 := by nlinarith
  have hM_pos : 0 < (2 ^ k) ^ 2 - 1 := by omega
  have hM_cast : (((2 ^ k) ^ 2 - 1 : ℕ) : ℤ) = (2 ^ k : ℤ) ^ 2 - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  obtain ⟨r, hr, hrmod⟩ := exists_pos_nat_intModEq hM_pos (-(d₃ : ℤ))
  rw [hM_cast] at hrmod
  exact ⟨r, hr, hrmod,
    wydm_reduction_of_even_of_odd hF hℓ hm hd₁ hd₂ hd₃ hd₁_mod hd₂_mod hd₃_mod hcop hr hrmod⟩

/-- Combined opposite-parity reduction to Wu–Yuan–Ding–Ma: whenever $\ell \not\equiv m \pmod{2}$,
$X^{d_1} + X^{d_2} + X^{d_3}$ is multiplicatively equivalent over $F$ ($|F| = (2^k)^2$) to a
Wu–Yuan–Ding–Ma permutation polynomial with $(s, t) \in \{(\ell, m), (m, \ell)\}$ and $r > 0$. -/
theorem exists_wydm_isMultiplicativelyEquivalent_of_not_modEq {F : Type*} [Field F] [Finite F]
    {k ℓ m d₁ d₂ d₃ : ℕ} {u : ℤ} (hF : Nat.card F = (2 ^ k) ^ 2) (hmod : ¬ ℓ ≡ m [MOD 2])
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (hd₁_mod : (d₁ : ℤ) ≡ (2 ^ ℓ : ℤ) - 2 ^ m + u * (2 ^ k + 1) [ZMOD ((2 ^ k : ℤ) ^ 2 - 1)])
    (hd₂_mod :
      (d₂ : ℤ) ≡ (2 ^ ℓ : ℤ) + 2 ^ m + (u - 2 ^ m) * (2 ^ k + 1) [ZMOD ((2 ^ k : ℤ) ^ 2 - 1)])
    (hd₃_mod :
      (d₃ : ℤ) ≡ -((2 ^ ℓ : ℤ) + 2 ^ m) + (u + 2 ^ ℓ) * (2 ^ k + 1)
        [ZMOD ((2 ^ k : ℤ) ^ 2 - 1)])
    (hcop : Nat.Coprime d₁ ((2 ^ k) ^ 2 - 1)) :
    ∃ s t r : ℕ, (s = ℓ ∧ t = m ∨ s = m ∧ t = ℓ) ∧ Odd s ∧ Even t ∧ 0 < r ∧
      r ≡ 2 ^ s + 2 ^ t [MOD (2 ^ k + 1)] ∧
      Nat.Coprime r (2 ^ k - 1) ∧
      (X ^ r * (X ^ ((2 ^ s + 2 ^ t) * (2 ^ k - 1)) +
        X ^ (2 ^ t * (2 ^ k - 1)) + 1) : F[X]).IsPermutation ∧
      IsMultiplicativelyEquivalent (X ^ d₁ + X ^ d₂ + X ^ d₃ : F[X])
        (X ^ r * (X ^ ((2 ^ s + 2 ^ t) * (2 ^ k - 1)) + X ^ (2 ^ t * (2 ^ k - 1)) + 1)) := by
  rcases ℓ.even_or_odd with hℓ_even | hℓ_odd
  · have hm_odd : Odd m := by
      rcases m.even_or_odd with hm_even | hm_odd
      · exfalso
        apply hmod
        rw [Nat.ModEq, Nat.even_iff.mp hℓ_even, Nat.even_iff.mp hm_even]
      · exact hm_odd
    obtain ⟨r, hr, -, hr_qp1, hr_cop, hg_perm, -, hmeq⟩ :=
      exists_wydm_reduction_of_even_of_odd hF hℓ_even hm_odd hd₁ hd₂ hd₃
        hd₁_mod hd₂_mod hd₃_mod hcop
    exact ⟨m, ℓ, r, Or.inr ⟨rfl, rfl⟩, hm_odd, hℓ_even, hr, hr_qp1, hr_cop, hg_perm, hmeq⟩
  · have hm_even : Even m := by
      rcases m.even_or_odd with hm_even | hm_odd
      · exact hm_even
      · exfalso
        apply hmod
        rw [Nat.ModEq, Nat.odd_iff.mp hℓ_odd, Nat.odd_iff.mp hm_odd]
    obtain ⟨hd₂_qp1, hd₂_cop, hg_perm, -, hmeq⟩ :=
      wydm_reduction_of_odd_of_even hF hℓ_odd hm_even hd₁ hd₂ hd₃
        hd₁_mod hd₂_mod hd₃_mod hcop
    exact ⟨ℓ, m, d₂, Or.inl ⟨rfl, rfl⟩, hℓ_odd, hm_even, hd₂, hd₂_qp1, hd₂_cop, hg_perm, hmeq⟩

/-! ### 3. Li–Helleseth Criterion and Multiplicative-Equivalence Reduction -/

private lemma zpow_eq_of_intModEq_unitCircleSet {F : Type*} [Field F] {q : ℕ}
    {z : F} (hz : z ∈ unitCircleSet q F) {a b : ℤ}
    (hmod : a ≡ b [ZMOD ((q : ℤ) + 1)]) : z ^ a = z ^ b := by
  have hz0 : z ≠ 0 := fun h0 ↦ zero_notMem_unitCircleSet q F (h0 ▸ hz)
  have hzq : z ^ ((q : ℤ) + 1) = 1 := by
    rw [← Nat.cast_one, ← Nat.cast_add, zpow_natCast]
    exact mem_unitCircleSet_iff.mp hz
  obtain ⟨t, ht⟩ := hmod.symm.dvd
  have ha : a = b + ((q : ℤ) + 1) * t := by linear_combination ht
  rw [ha, zpow_add₀ hz0, zpow_mul, hzq, one_zpow, mul_one]

private lemma bijOn_pow_unitCircleSet {F : Type*} [Field F] {q m : ℕ}
    (hcop : Nat.Coprime m (q + 1)) :
    Set.BijOn (fun z : F ↦ z ^ m) (unitCircleSet q F) (unitCircleSet q F) := by
  obtain ⟨a, b, hab⟩ := hcop.isCoprime
  rw [Nat.cast_add, Nat.cast_one] at hab
  have hmem_zpow (e : ℤ) {w : F} (hw : w ∈ unitCircleSet q F) : w ^ e ∈ unitCircleSet q F := by
    rw [mem_unitCircleSet_iff, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      mem_unitCircleSet_iff.mp hw, one_zpow]
  have hinv {w : F} (hw : w ∈ unitCircleSet q F) (x y : ℤ)
      (hxy : x * y + b * ((q : ℤ) + 1) = 1) : (w ^ x) ^ y = w := by
    have hmod1 : x * y ≡ 1 [ZMOD ((q : ℤ) + 1)] :=
      Int.modEq_iff_dvd.mpr ⟨b, by linear_combination -hxy⟩
    rw [← zpow_mul, zpow_eq_of_intModEq_unitCircleSet hw hmod1, zpow_one]
  refine ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun w hw ↦ ?_⟩
  · simpa only [zpow_natCast] using hmem_zpow (m : ℤ) hz
  · have heq' : (z₁ ^ (m : ℤ)) ^ a = (z₂ ^ (m : ℤ)) ^ a := by
      simpa only [zpow_natCast] using congrArg (fun u : F ↦ u ^ a) heq
    rwa [hinv hz₁ (m : ℤ) a (by linear_combination hab),
      hinv hz₂ (m : ℤ) a (by linear_combination hab)] at heq'
  · refine ⟨w ^ a, hmem_zpow a hw, ?_⟩
    simpa only [zpow_natCast] using hinv hw a (m : ℤ) hab

private lemma add_sq_charTwo {F : Type*} [Field F] [CharP F 2] (x y : F) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  calc (x + y) ^ 2 = x ^ 2 + y ^ 2 + (x * y + x * y) := by ring
    _ = x ^ 2 + y ^ 2 := by rw [CharTwo.add_self_eq_zero, add_zero]

private lemma sq_mem_unitCircleSet_iff_charTwo {F : Type*} [Field F] [CharP F 2] {q : ℕ}
    {y : F} : y ^ 2 ∈ unitCircleSet q F ↔ y ∈ unitCircleSet q F := by
  rw [mem_unitCircleSet_iff, mem_unitCircleSet_iff, ← pow_mul, mul_comm 2 (q + 1), pow_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, one_pow]⟩
  have h0 : (y ^ (q + 1) + 1) ^ 2 = 0 := by
    rw [add_sq_charTwo, h, one_pow, CharTwo.add_self_eq_zero]
  exact CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp h0)

private lemma sq_injective_charTwo {F : Type*} [Field F] [CharP F 2] :
    Function.Injective (fun y : F ↦ y ^ 2) := by
  intro x y hxy
  have hxy' : x ^ 2 = y ^ 2 := hxy
  have h0 : (x + y) ^ 2 = 0 := by
    rw [add_sq_charTwo, hxy', CharTwo.add_self_eq_zero]
  exact CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp h0)

/-- **Li–Helleseth permutation criterion**: over a finite field $F$ of cardinality $(2^k)^2$, if
$\gcd(2^n - 1, 2^k + 1) = 1$, $r (2^n - 1) \equiv 2^n \pmod{2^k + 1}$, and
$s (2^n - 1) \equiv -1 \pmod{2^k + 1}$, then
$X + X^{1 + r (2^k - 1)} + X^{1 + s (2^k - 1)}$ permutes $F$. -/
theorem isPermutation_li_helleseth {F : Type*} [Field F] [Finite F] {k n r s : ℕ}
    (hF : Nat.card F = (2 ^ k) ^ 2)
    (hcop : Nat.Coprime (2 ^ n - 1) (2 ^ k + 1))
    (hrmod : (r : ℤ) * ((2 ^ n : ℤ) - 1) ≡ 2 ^ n [ZMOD (2 ^ k + 1 : ℤ)])
    (hsmod : (s : ℤ) * ((2 ^ n : ℤ) - 1) ≡ -1 [ZMOD (2 ^ k + 1 : ℤ)]) :
    (X + X ^ (1 + r * (2 ^ k - 1)) + X ^ (1 + s * (2 ^ k - 1)) : F[X]).IsPermutation := by
  have : CharP F 2 := charP_two_of_natCard_eq_two_pow_sq hF
  have hk_pos : 0 < k := pos_of_natCard_eq_two_pow_sq hF
  set q := 2 ^ k
  have hq2 : 2 ≤ q := two_le_two_pow_of_pos hk_pos
  have hn_pos : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := by omega
    subst hn0
    have h1 : q + 1 = 1 := Nat.coprime_zero_left (q + 1) |>.mp hcop
    omega
  set T := 2 ^ n
  have hT2 : 2 ≤ T := two_le_two_pow_of_pos hn_pos
  have hTm1_cast : ((T - 1 : ℕ) : ℤ) = (2 ^ n : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  set A : F[X] := 1 + X ^ r + X ^ s
  have hpoly_eq :
      (X + X ^ (1 + r * (q - 1)) + X ^ (1 + s * (q - 1)) : F[X]) =
        X ^ 1 * A.comp (X ^ (q - 1)) := by
    simp only [A, add_comp, one_comp, pow_comp, X_comp, ← pow_mul, mul_comm (q - 1)]
    rw [pow_one, mul_add, mul_add, mul_one, ← pow_succ', ← pow_succ',
      Nat.add_comm (r * (q - 1)) 1, Nat.add_comm (s * (q - 1)) 1]
  rw [hpoly_eq, isPermutation_X_pow_mul_comp_X_pow_sub_one_iff hF Nat.one_pos A]
  refine ⟨Nat.coprime_one_left (q - 1), ?_⟩
  set g₀ : F → F := fun x ↦ (X ^ 1 * A ^ (q - 1)).eval x
  set τ : F → F := fun z ↦ z ^ (T - 1)
  have hτ_bij : Set.BijOn τ (unitCircleSet q F) (unitCircleSet q F) :=
    bijOn_pow_unitCircleSet hcop
  set rAux : ℕ := 2 ^ (n + 1) + 2 ^ 1
  set AAux : F[X] := X ^ (2 ^ (n + 1) + 2 ^ 1) + X ^ (2 ^ 1) + 1
  have hconj_eq : ∀ z ∈ unitCircleSet q F,
      (g₀ (τ z)) ^ 2 = (X ^ rAux * AAux ^ (q - 1)).eval z := by
    intro z hz
    have hz0 : z ≠ 0 := fun h0 ↦ zero_notMem_unitCircleSet q F (h0 ▸ hz)
    have hzr : (z ^ (T - 1)) ^ r = z ^ T := by
      rw [← pow_mul, mul_comm (T - 1) r, ← zpow_natCast z (r * (T - 1)), Nat.cast_mul, hTm1_cast,
        zpow_eq_of_intModEq_unitCircleSet hz hrmod]
      change z ^ ((2 : ℤ) ^ n) = z ^ (2 ^ n)
      norm_cast
    have hzs : (z ^ (T - 1)) ^ s = z⁻¹ := by
      rw [← pow_mul, mul_comm (T - 1) s, ← zpow_natCast z (s * (T - 1)), Nat.cast_mul, hTm1_cast,
        zpow_eq_of_intModEq_unitCircleSet hz hsmod, zpow_neg_one]
    have hA_eval : A.eval (τ z) = z⁻¹ * (z ^ (T + 1) + z + 1) := by
      simp only [A, τ, eval_add, eval_one, eval_pow, eval_X, hzr, hzs]
      rw [pow_succ z T]
      field_simp [hz0]
      ring
    have hmonom : (z ^ (T - 1) * (z⁻¹) ^ (q - 1)) ^ 2 = z ^ rAux := by
      have hexp : 2 * (((T - 1 : ℕ) : ℤ) - ((q - 1 : ℕ) : ℤ)) ≡
          (rAux : ℤ) [ZMOD ((q : ℤ) + 1)] := by
        have hqm1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
        have hrAux_cast : (rAux : ℤ) = 2 * (T : ℤ) + 2 := by
          simp only [rAux, T, pow_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          ring
        rw [hTm1_cast, hqm1, hrAux_cast]
        exact Int.modEq_iff_dvd.mpr ⟨2, by simp only [T, Nat.cast_pow, Nat.cast_ofNat]; ring⟩
      calc (z ^ (T - 1) * (z⁻¹) ^ (q - 1)) ^ 2
          = z ^ (2 * (((T - 1 : ℕ) : ℤ) - ((q - 1 : ℕ) : ℤ))) := by
            rw [← zpow_natCast z (T - 1), ← zpow_neg_one z, ← zpow_natCast (z ^ (-1 : ℤ)) (q - 1),
              ← zpow_mul, neg_one_mul, ← zpow_add₀ hz0, ← sub_eq_add_neg, ← zpow_natCast _ 2,
              ← zpow_mul, Nat.cast_ofNat, mul_comm _ (2 : ℤ)]
        _ = z ^ (rAux : ℤ) := zpow_eq_of_intModEq_unitCircleSet hz hexp
        _ = z ^ rAux := zpow_natCast z rAux
    have hsq_tri : (z ^ (T + 1) + z + 1) ^ 2 = AAux.eval z := by
      have h2T : (T + 1) * 2 = 2 ^ (n + 1) + 2 ^ 1 := by
        simp only [T, pow_succ]; ring
      rw [add_sq_charTwo, add_sq_charTwo, ← pow_mul, h2T, one_pow]
      simp [AAux]
    simp only [g₀, eval_mul, eval_pow, eval_X, pow_one, hA_eval]
    calc (τ z * (z⁻¹ * (z ^ (T + 1) + z + 1)) ^ (q - 1)) ^ 2
        = (z ^ (T - 1) * (z⁻¹) ^ (q - 1)) ^ 2 * ((z ^ (T + 1) + z + 1) ^ 2) ^ (q - 1) := by
          simp only [τ, mul_pow, ← pow_mul, mul_comm (q - 1) 2]; ring
      _ = z ^ rAux * AAux.eval z ^ (q - 1) := by rw [hmonom, hsq_tri]
  have h2_cop : Nat.Coprime 2 (q + 1) := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    have h2 : 2 ∣ q := dvd_pow_self 2 hk_pos.ne'
    omega
  have hcop_tilde : IsCoprime ((2 ^ (n + 1) : ℤ) - 2 ^ 1) (q + 1 : ℤ) := by
    have hnat : Nat.Coprime (2 * (T - 1)) (q + 1) := h2_cop.mul_left hcop
    have hcast : ((2 * (T - 1) : ℕ) : ℤ) = (2 ^ (n + 1) : ℤ) - 2 ^ 1 := by
      rw [Nat.cast_mul, hTm1_cast]
      simp only [pow_succ, Nat.cast_ofNat]
      ring
    simpa only [hcast, Nat.cast_add, Nat.cast_one] using hnat.isCoprime
  have hbij_tilde : Set.BijOn (fun z : F ↦ (X ^ rAux * AAux ^ (q - 1)).eval z)
      (unitCircleSet q F) (unitCircleSet q F) := by
    rw [bijOn_eval_X_pow_mul_pow_unitCircleSet_iff hF (s := (rAux : ℤ)) (Int.ModEq.refl _) AAux]
    have hcast_rAux : (rAux : ℤ) = (2 ^ (n + 1) : ℕ) + (2 ^ 1 : ℕ) := by simp [rAux]
    rw [hcast_rAux, associatedLowDegRatFunc_trinomial_eq]
    refine ⟨?_, eval_trinomialAuxPoly_ne_zero_of_isCoprime hF hcop_tilde⟩
    by_cases hmod : n + 1 ≡ 1 [MOD 2]
    · exact bijOn_trinomialLowDegRatFunc_of_modEq hF hmod hcop_tilde
    · exact bijOn_trinomialLowDegRatFunc_of_not_modEq hF hmod
  have hcomp_bij : Set.BijOn (fun z : F ↦ (g₀ (τ z)) ^ 2)
      (unitCircleSet q F) (unitCircleSet q F) :=
    hbij_tilde.congr fun z hz ↦ (hconj_eq z hz).symm
  refine ⟨fun w hw ↦ ?_, fun w₁ hw₁ w₂ hw₂ heq ↦ ?_, fun v hv ↦ ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hτ_bij.surjOn hw
    exact sq_mem_unitCircleSet_iff_charTwo.mp (hcomp_bij.mapsTo hz)
  · obtain ⟨z₁, hz₁, rfl⟩ := hτ_bij.surjOn hw₁
    obtain ⟨z₂, hz₂, rfl⟩ := hτ_bij.surjOn hw₂
    rw [hcomp_bij.injOn hz₁ hz₂ (congrArg (fun y : F ↦ y ^ 2) heq)]
  · have hv2 : v ^ 2 ∈ unitCircleSet q F := sq_mem_unitCircleSet_iff_charTwo.mpr hv
    obtain ⟨z, hz, hzv⟩ := hcomp_bij.surjOn hv2
    exact ⟨τ z, hτ_bij.mapsTo hz, sq_injective_charTwo hzv⟩

/-- **Multiplicative equivalence of all trinomials to Li–Helleseth**: over any finite field $F$ of
cardinality $(2^k)^2$, if $d_1, d_2, d_3 > 0$ satisfy the trinomial congruences modulo
$(2^k)^2 - 1$ and $\gcd(d_1, (2^k)^2 - 1) = 1$, then there exist positive integers $n, r, s > 0$
satisfying the Li–Helleseth hypotheses such that
$g(X) = X + X^{1 + r (2^k - 1)} + X^{1 + s (2^k - 1)}$ permutes $F$,
$f(X) \equiv g(X^{d_1}) \pmod{X^{|F|} - X}$, and $f(X) = X^{d_1} + X^{d_2} + X^{d_3}$ is
multiplicatively equivalent to $g(X)$. -/
theorem exists_li_helleseth_isMultiplicativelyEquivalent {F : Type*} [Field F] [Finite F]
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
    ∃ n r s : ℕ,
      0 < n ∧ 0 < r ∧ 0 < s ∧
      Nat.Coprime (2 ^ n - 1) (2 ^ k + 1) ∧
      (r : ℤ) * ((2 ^ n : ℤ) - 1) ≡ 2 ^ n [ZMOD (2 ^ k + 1 : ℤ)] ∧
      (s : ℤ) * ((2 ^ n : ℤ) - 1) ≡ -1 [ZMOD (2 ^ k + 1 : ℤ)] ∧
      (X + X ^ (1 + r * (2 ^ k - 1)) + X ^ (1 + s * (2 ^ k - 1)) : F[X]).IsPermutation ∧
      (X ^ Nat.card F - X : F[X]) ∣
        (X ^ d₁ + X ^ d₂ + X ^ d₃) -
          (X + X ^ (1 + r * (2 ^ k - 1)) + X ^ (1 + s * (2 ^ k - 1))).comp (X ^ d₁) ∧
      IsMultiplicativelyEquivalent (X ^ d₁ + X ^ d₂ + X ^ d₃ : F[X])
        (X + X ^ (1 + r * (2 ^ k - 1)) + X ^ (1 + s * (2 ^ k - 1))) := by
  have hk_pos : 0 < k := pos_of_natCard_eq_two_pow_sq hF
  set q := 2 ^ k
  have hq2 : 2 ≤ q := two_le_two_pow_of_pos hk_pos
  have hqm1_cast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  have hM_fac : q ^ 2 - 1 = (q + 1) * (q - 1) := sq_sub_one_eq_mul (by omega)
  set ℓ' : ℕ := ℓ + 2 * k * (m + 1)
  have hm_lt : m < ℓ' := by
    have hk2 : 2 * (m + 1) ≤ 2 * k * (m + 1) :=
      Nat.mul_le_mul_right (m + 1) (Nat.mul_le_mul_left 2 hk_pos)
    omega
  set n : ℕ := ℓ' - m
  have hn_pos : 0 < n := by omega
  have hℓ'_eq : ℓ' = m + n := by omega
  have hQ'_mod : (2 ^ ℓ' : ℤ) ≡ (2 ^ ℓ : ℤ) [ZMOD ((2 ^ k : ℤ) ^ 2 - 1)] := by
    have hq2_one : ((2 ^ k : ℤ) ^ 2) ≡ 1 [ZMOD ((2 ^ k : ℤ) ^ 2 - 1)] :=
      Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
    have hpow := (hq2_one.pow (m + 1)).mul_left (2 ^ ℓ : ℤ)
    have hexp : (2 ^ ℓ' : ℤ) = (2 ^ ℓ : ℤ) * ((2 ^ k : ℤ) ^ 2) ^ (m + 1) := by
      have hℓ'_rw : ℓ' = ℓ + k * 2 * (m + 1) := by simp only [ℓ']; ring
      rw [hℓ'_rw, pow_add, pow_mul, pow_mul]
    simpa only [hexp, one_pow, mul_one] using hpow
  have hdvd_qp1 : ((q : ℤ) + 1) ∣ ((2 ^ k : ℤ) ^ 2 - 1) :=
    ⟨(q : ℤ) - 1, by simp only [q, Nat.cast_pow, Nat.cast_ofNat]; ring⟩
  have hd₁_qp1 : (d₁ : ℤ) ≡ (2 ^ m : ℤ) * ((2 ^ n : ℤ) - 1) [ZMOD ((q : ℤ) + 1)] := by
    have h1 : (d₁ : ℤ) ≡ (2 ^ ℓ : ℤ) - 2 ^ m [ZMOD ((q : ℤ) + 1)] :=
      (hd₁_mod.of_dvd hdvd_qp1).trans <|
        Int.modEq_iff_dvd.mpr ⟨-u, by simp only [q, Nat.cast_pow, Nat.cast_ofNat]; ring⟩
    have h2 : (2 ^ ℓ : ℤ) - 2 ^ m ≡ (2 ^ ℓ' : ℤ) - 2 ^ m [ZMOD ((q : ℤ) + 1)] :=
      (hQ'_mod.of_dvd hdvd_qp1).symm.sub_right (2 ^ m : ℤ)
    have hfac : (2 ^ ℓ' : ℤ) - 2 ^ m = (2 ^ m : ℤ) * ((2 ^ n : ℤ) - 1) := by
      rw [hℓ'_eq, pow_add]; ring
    exact h1.trans (h2.trans (by rw [hfac]))
  have hTm1_cast : ((2 ^ n - 1 : ℕ) : ℤ) = (2 ^ n : ℤ) - 1 := by
    have h2n : 2 ≤ 2 ^ n := two_le_two_pow_of_pos hn_pos
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hcop_T : Nat.Coprime (2 ^ n - 1) (q + 1) := by
    have hd₁_cop_qp1 : Nat.Coprime d₁ (q + 1) :=
      hcop.coprime_dvd_right (hM_fac ▸ dvd_mul_right (q + 1) (q - 1))
    obtain ⟨a, b, hab⟩ := hd₁_cop_qp1.isCoprime
    rw [Nat.cast_add, Nat.cast_one] at hab
    obtain ⟨t, ht⟩ := hd₁_qp1.dvd
    have hiscop_prod : IsCoprime ((2 ^ m : ℤ) * ((2 ^ n : ℤ) - 1)) ((q : ℤ) + 1) :=
      ⟨a, b - a * t, by linear_combination hab + a * ht⟩
    have hiscop : IsCoprime ((2 ^ n - 1 : ℕ) : ℤ) ((q + 1 : ℕ) : ℤ) := by
      rw [hTm1_cast, Nat.cast_add, Nat.cast_one]
      exact hiscop_prod.of_mul_left_right
    exact Nat.isCoprime_iff_coprime.mp hiscop
  obtain ⟨invT, bT, hinvT⟩ := hcop_T.isCoprime
  rw [hTm1_cast, Nat.cast_add, Nat.cast_one] at hinvT
  have hinv_mod : invT * ((2 ^ n : ℤ) - 1) ≡ 1 [ZMOD ((q : ℤ) + 1)] :=
    Int.modEq_iff_dvd.mpr ⟨bT, by linear_combination -hinvT⟩
  obtain ⟨r, hr_pos, hr_cong⟩ := exists_pos_nat_intModEq (by omega : 0 < q + 1) (invT * 2 ^ n)
  obtain ⟨s, hs_pos, hs_cong⟩ := exists_pos_nat_intModEq (by omega : 0 < q + 1) (-invT)
  rw [Nat.cast_add, Nat.cast_one] at hr_cong hs_cong
  have hrmod : (r : ℤ) * ((2 ^ n : ℤ) - 1) ≡ 2 ^ n [ZMOD ((q : ℤ) + 1)] := by
    calc (r : ℤ) * ((2 ^ n : ℤ) - 1)
        ≡ (invT * 2 ^ n) * ((2 ^ n : ℤ) - 1) [ZMOD ((q : ℤ) + 1)] :=
          hr_cong.mul_right ((2 ^ n : ℤ) - 1)
      _ = (2 ^ n : ℤ) * (invT * ((2 ^ n : ℤ) - 1)) := by ring
      _ ≡ (2 ^ n : ℤ) * 1 [ZMOD ((q : ℤ) + 1)] := hinv_mod.mul_left (2 ^ n : ℤ)
      _ = 2 ^ n := mul_one _
  have hsmod : (s : ℤ) * ((2 ^ n : ℤ) - 1) ≡ -1 [ZMOD ((q : ℤ) + 1)] := by
    calc (s : ℤ) * ((2 ^ n : ℤ) - 1)
        ≡ (-invT) * ((2 ^ n : ℤ) - 1) [ZMOD ((q : ℤ) + 1)] :=
          hs_cong.mul_right ((2 ^ n : ℤ) - 1)
      _ = -(invT * ((2 ^ n : ℤ) - 1)) := by ring
      _ ≡ -1 [ZMOD ((q : ℤ) + 1)] := hinv_mod.neg
  have hrmod' : (r : ℤ) * ((2 ^ n : ℤ) - 1) ≡ 2 ^ n [ZMOD (2 ^ k + 1 : ℤ)] := by
    simpa only [q, Nat.cast_pow, Nat.cast_ofNat] using hrmod
  have hsmod' : (s : ℤ) * ((2 ^ n : ℤ) - 1) ≡ -1 [ZMOD (2 ^ k + 1 : ℤ)] := by
    simpa only [q, Nat.cast_pow, Nat.cast_ofNat] using hsmod
  have hg_perm := isPermutation_li_helleseth hF hcop_T hrmod' hsmod'
  have hrd₁_qp1 : (r : ℤ) * (d₁ : ℤ) ≡ (2 ^ ℓ' : ℤ) [ZMOD ((q : ℤ) + 1)] := by
    calc (r : ℤ) * (d₁ : ℤ)
        ≡ (r : ℤ) * ((2 ^ m : ℤ) * ((2 ^ n : ℤ) - 1)) [ZMOD ((q : ℤ) + 1)] :=
          hd₁_qp1.mul_left (r : ℤ)
      _ = (2 ^ m : ℤ) * ((r : ℤ) * ((2 ^ n : ℤ) - 1)) := by ring
      _ ≡ (2 ^ m : ℤ) * (2 ^ n : ℤ) [ZMOD ((q : ℤ) + 1)] := hrmod.mul_left (2 ^ m : ℤ)
      _ = 2 ^ ℓ' := by rw [hℓ'_eq, pow_add]
  have hsd₁_qp1 : (s : ℤ) * (d₁ : ℤ) ≡ -(2 ^ m : ℤ) [ZMOD ((q : ℤ) + 1)] := by
    calc (s : ℤ) * (d₁ : ℤ)
        ≡ (s : ℤ) * ((2 ^ m : ℤ) * ((2 ^ n : ℤ) - 1)) [ZMOD ((q : ℤ) + 1)] :=
          hd₁_qp1.mul_left (s : ℤ)
      _ = (2 ^ m : ℤ) * ((s : ℤ) * ((2 ^ n : ℤ) - 1)) := by ring
      _ ≡ (2 ^ m : ℤ) * (-1) [ZMOD ((q : ℤ) + 1)] := hsmod.mul_left (2 ^ m : ℤ)
      _ = -(2 ^ m : ℤ) := by ring
  have hexp_lh {c d : ℕ} {z : ℤ}
      (hlift : (c : ℤ) * (d₁ : ℤ) * ((q : ℤ) - 1) ≡
        z * ((q : ℤ) - 1) [ZMOD ((2 ^ k : ℤ) ^ 2 - 1)])
      (hd : (2 ^ ℓ : ℤ) - 2 ^ m + u * (2 ^ k + 1) + z * ((q : ℤ) - 1) ≡
        (d : ℤ) [ZMOD ((2 ^ k : ℤ) ^ 2 - 1)]) :
      ((d₁ * (1 + c * (q - 1)) : ℕ) : ℤ) ≡ (d : ℤ) [ZMOD (((q ^ 2 : ℕ) : ℤ) - 1)] := by
    have h2 := (hd₁_mod.add hlift).trans hd
    rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul, hqm1_cast,
      show (d₁ : ℤ) * (1 + (c : ℤ) * ((q : ℤ) - 1)) =
        (d₁ : ℤ) + (c : ℤ) * (d₁ : ℤ) * ((q : ℤ) - 1) by ring]
    simpa only [q, Nat.cast_pow, Nat.cast_ofNat] using h2
  have hexp_r := hexp_lh (c := r) (d := d₃) (z := 2 ^ ℓ)
    (Int.ModEq.trans (by simpa only [q, Nat.cast_pow, Nat.cast_ofNat] using
        intModEq_mul_sub_one_of_modEq_add_one hrd₁_qp1)
      (hQ'_mod.mul_right ((q : ℤ) - 1))) <| by
      rw [show (2 ^ ℓ : ℤ) - 2 ^ m + u * (2 ^ k + 1) + (2 ^ ℓ : ℤ) * ((q : ℤ) - 1) =
          -((2 ^ ℓ : ℤ) + 2 ^ m) + (u + 2 ^ ℓ) * (2 ^ k + 1) by
        simp only [q, Nat.cast_pow, Nat.cast_ofNat]; ring]
      exact hd₃_mod.symm
  have hexp_s := hexp_lh (c := s) (d := d₂) (z := -(2 ^ m : ℤ))
    (by simpa only [q, Nat.cast_pow, Nat.cast_ofNat] using
        intModEq_mul_sub_one_of_modEq_add_one hsd₁_qp1) <| by
      rw [show (2 ^ ℓ : ℤ) - 2 ^ m + u * (2 ^ k + 1) + -(2 ^ m : ℤ) * ((q : ℤ) - 1) =
          (2 ^ ℓ : ℤ) + 2 ^ m + (u - 2 ^ m) * (2 ^ k + 1) by
        simp only [q, Nat.cast_pow, Nat.cast_ofNat]; ring]
      exact hd₂_mod.symm
  have hdvd : (X ^ Nat.card F - X : F[X]) ∣
      (X ^ d₁ + X ^ d₂ + X ^ d₃) -
        (X + X ^ (1 + r * (q - 1)) + X ^ (1 + s * (q - 1))).comp (X ^ d₁) := by
    rw [X_pow_card_sub_X_dvd_sub_iff_eval_eq]
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      have hr1_ne : 1 + r * (q - 1) ≠ 0 := by positivity
      have hs1_ne : 1 + s * (q - 1) ≠ 0 := by positivity
      simp only [eval_comp, eval_add, eval_pow, eval_X,
        zero_pow hd₁.ne', zero_pow hd₂.ne', zero_pow hd₃.ne',
        zero_pow hr1_ne, zero_pow hs1_ne, zero_add]
    · have hxr := pow_eq_of_intModEq_card_sub_one hF hexp_r hx0
      have hxs := pow_eq_of_intModEq_card_sub_one hF hexp_s hx0
      simp only [eval_comp, eval_add, eval_pow, eval_X, ← pow_mul, hxr, hxs]
      ring
  have hcop_card : Nat.Coprime d₁ (Nat.card F - 1) := by rwa [hF]
  exact ⟨n, r, s, hn_pos, hr_pos, hs_pos, hcop_T, hrmod', hsmod', hg_perm, hdvd,
    IsMultiplicativelyEquivalent.of_dvd_sub hd₁ hcop_card hdvd⟩

/-! ### 4. Concrete Intended-Domain Witnesses over $\mathbb{F}_{16} = \mathrm{GF}(2^4)$ -/

/-- Concrete verification of the repaired even-$\ell$, odd-$m$ Wu–Yuan–Ding–Ma reduction over
$\mathbb{F}_{16} = \mathrm{GF}(2^4)$ ($k = 2, \ell = 2, m = 1, u = 0, d_1 = 2, d_2 = 11,
d_3 = 14$) with $r = 1 \equiv -14 \pmod{15}$. -/
theorem wydm_repaired_even_odd_gf16 :
    1 ≡ 2 ^ 1 + 2 ^ 2 [MOD (2 ^ 2 + 1)] ∧
      Nat.Coprime 1 (2 ^ 2 - 1) ∧
      (X ^ 1 * (X ^ ((2 ^ 1 + 2 ^ 2) * (2 ^ 2 - 1)) + X ^ (2 ^ 2 * (2 ^ 2 - 1)) + 1) :
        (GaloisField 2 4)[X]).IsPermutation ∧
      (X ^ Nat.card (GaloisField 2 4) - X : (GaloisField 2 4)[X]) ∣
        (X ^ 2 + X ^ 11 + X ^ 14) -
          (X ^ 1 * (X ^ ((2 ^ 1 + 2 ^ 2) * (2 ^ 2 - 1)) +
            X ^ (2 ^ 2 * (2 ^ 2 - 1)) + 1)).comp (X ^ ((2 ^ 2) ^ 2 - 2)) ∧
      IsMultiplicativelyEquivalent (X ^ 2 + X ^ 11 + X ^ 14 : (GaloisField 2 4)[X])
        (X ^ 1 * (X ^ ((2 ^ 1 + 2 ^ 2) * (2 ^ 2 - 1)) + X ^ (2 ^ 2 * (2 ^ 2 - 1)) + 1)) := by
  have hcard : Nat.card (GaloisField 2 4) = (2 ^ 2) ^ 2 := by
    rw [GaloisField.card 2 4 (by decide)]; decide
  exact wydm_reduction_of_even_of_odd (k := 2) (ℓ := 2) (m := 1)
    (d₁ := 2) (d₂ := 11) (d₃ := 14) (r := 1) (u := 0) hcard
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Sharpness of the coprimality condition $\gcd(r, 2^k - 1) = 1$ in `isPermutation_wydm_iff`:
over $\mathbb{F}_{16} = \mathrm{GF}(2^4)$ ($k = 2, s = 1, t = 2$), $r = 6$ satisfies
$6 \equiv 2^1 + 2^2 \pmod{2^2 + 1}$, yet $X^6 (X^{18} + X^{12} + 1)$ fails to permute
$\mathbb{F}_{16}$ because $\gcd(6, 3) = 3 \neq 1$. -/
theorem not_isPermutation_wydm_gf16 :
    ¬ (X ^ 6 * (X ^ ((2 ^ 1 + 2 ^ 2) * (2 ^ 2 - 1)) + X ^ (2 ^ 2 * (2 ^ 2 - 1)) + 1) :
        (GaloisField 2 4)[X]).IsPermutation := by
  have hcard : Nat.card (GaloisField 2 4) = (2 ^ 2) ^ 2 := by
    rw [GaloisField.card 2 4 (by decide)]; decide
  rw [isPermutation_wydm_iff hcard (by decide) (by decide) (by decide) (by decide)]
  decide

/-- Concrete Li–Helleseth permutation trinomial over $\mathbb{F}_{16} = \mathrm{GF}(2^4)$
($k = 2, n = 3 > k, r = 4, s = 2$, giving $X + X^{13} + X^7$). -/
theorem isPermutation_li_helleseth_gf16 :
    (X + X ^ (1 + 4 * (2 ^ 2 - 1)) + X ^ (1 + 2 * (2 ^ 2 - 1)) :
      (GaloisField 2 4)[X]).IsPermutation := by
  have hcard : Nat.card (GaloisField 2 4) = (2 ^ 2) ^ 2 := by
    rw [GaloisField.card 2 4 (by decide)]; decide
  exact isPermutation_li_helleseth (n := 3) hcard (by decide) (by decide) (by decide)

end Papers.arxiv_2201_01106
