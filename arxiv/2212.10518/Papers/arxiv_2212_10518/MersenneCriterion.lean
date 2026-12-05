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

public import PaperLib.NumberTheory.Diophantine.ConsecutivePowers
public import Papers.arxiv_2212_10518.StabilityBounds

/-!
# Explicit Finite-Field Examples and the Mersenne Prime Stability Criterion

This module completes the formalization of Mohamed Ayad, Boualem Benseba, and Mohamed Madi,
*"Stability of binomials over finite fields"* (`arXiv:2212.10518v1`), under standard Lean axioms,
covering the concrete benchmark polynomials of Sections 1 and 4 and the Mersenne-prime
characterization at the end of Section 4:

1. **Concrete quadratic stability and instability examples**:
   - $X^2 + 1 \in \mathbb{F}_3[X]$ is dynamically stable over $\mathbb{F}_3$ (`ZMod 3`);
   - $X^2 - 2 \in \mathbb{F}_5[X]$ is dynamically stable over $\mathbb{F}_5$ (`ZMod 5`);
   - $X^2 + 2 \in \mathbb{F}_5[X]$ is irreducible over $\mathbb{F}_5$, has reducible second iterate
     ($P_2(-2) = 1 = 1^2$), and is not dynamically stable over $\mathbb{F}_5$;
   - over $\mathbb{F}_9 = \mathbb{F}_3(i)$ (`GaloisField 3 2` with $i^2 = -1$), such a square root
     $i$ of $-1$ exists, and for every $i \in \mathbb{F}_9$ with $i^2 = -1$, all four quadratic
     binomials $X^2 - (1 + i)$, $X^2 + (1 + i)$, $X^2 - (1 - i)$, and $X^2 - (i - 1)$ fail to be
     dynamically stable over $\mathbb{F}_9$ ($P_3(1 \pm i) = -1 = i^2$ and
     $P_2(\mp(1 - i)) = 1 = 1^2$).
2. **Six-iterate benchmark over $\mathbb{F}_{19}$**: for $f(X) = X^2 - 12 \in \mathbb{F}_{19}[X]$
   (`ZMod 19`), the iterates $f^{[1]}, f^{[2]}, f^{[3]}, f^{[4]}, f^{[5]}$ are all irreducible over
   $\mathbb{F}_{19}$ while $f^{[6]}$ is reducible over $\mathbb{F}_{19}$ ($P_6(12) = 5 = 9^2$ in
   $\mathbb{F}_{19}$), showing that any uniform iterate bound $N$ in the Section 1 Question would
   have to satisfy $N \ge 6$.
3. **Full-exponent irreducibility and the Mersenne-prime stability equivalence**:
   - for any finite field $F$ and unit $\alpha \in F^\times$, $X^{|F| - 1} - \alpha$ is irreducible
     over $F$ if and only if $\alpha$ generates the cyclic group $F^\times$
     (`Subgroup.zpowers α = ⊤`, equivalently `orderOf α = Nat.card F - 1`);
   - for a Mersenne number $2^m - 1$, primality of $2^m - 1$ implies primality of $m$, while the
     converse fails at $m = 11$ ($2^{11} - 1 = 23 \times 89$);
   - for any finite field $F$ of cardinality $|F| = 2^m$ with $m \ge 2$ (including
     `GaloisField 2 m`), the following three properties are equivalent (`List.TFAE` and pairwise
     equivalences):
     (i) for every $\alpha \in F \setminus \{0, 1\}$, $X^{|F| - 1} - \alpha$ is dynamically stable
         over $F$;
     (ii) for every $\alpha \in F \setminus \{0, 1\}$, $X^{|F| - 1} - \alpha$ is irreducible over
          $F$;
     (iii) $|F| - 1 = 2^m - 1$ is a Mersenne prime (`Nat.IsMersennePrime`).

## Main declarations

* `Papers.arxiv_2212_10518.isDynamicallyStable_X_sq_add_one_zmod_three`,
  `Papers.arxiv_2212_10518.isDynamicallyStable_X_sq_sub_two_zmod_five`,
  `Papers.arxiv_2212_10518.not_isDynamicallyStable_X_sq_add_two_zmod_five`,
  `Papers.arxiv_2212_10518.exists_sq_eq_neg_one_and_not_stable_galoisField_three_two`:
  explicit quadratic stability and instability examples over $\mathbb{F}_3$, $\mathbb{F}_5$, and
  $\mathbb{F}_9$.
* `Papers.arxiv_2212_10518.irreducible_le_five_and_not_irreducible_six_zmod_nineteen`:
  for $f(X) = X^2 - 12 \in \mathbb{F}_{19}[X]$, $f^{[1]}, \dots, f^{[5]}$ are irreducible and
  $f^{[6]}$ is reducible over $\mathbb{F}_{19}$.
* `Papers.arxiv_2212_10518.prime_of_mersenne_prime`,
  `Papers.arxiv_2212_10518.prime_eleven_and_not_prime_two_pow_eleven_sub_one`:
  primality of Mersenne exponents and the $2^{11} - 1 = 2047$ counterexample to the converse.
* `Papers.arxiv_2212_10518.irreducible_X_pow_card_sub_one_sub_C_iff_zpowers_eq_top`,
  `Papers.arxiv_2212_10518.irreducible_X_pow_card_sub_one_sub_C_iff_orderOf_eq`:
  $X^{|F| - 1} - \alpha$ is irreducible over $F$ if and only if $\alpha$ generates $F^\times$.
* `Papers.arxiv_2212_10518.tfae_isDynamicallyStable_X_pow_card_sub_one_of_card_eq_two_pow`,
  `Papers.arxiv_2212_10518.forall_isDynamicallyStable_iff_isMersennePrime_of_card_eq_two_pow`,
  `Papers.arxiv_2212_10518.tfae_isDynamicallyStable_galoisField_two`:
  equivalence of universal dynamical stability, universal irreducibility, and Mersenne primality of
  $2^m - 1$ over $\mathbb{F}_{2^m}$ ($m \ge 2$).

## Source correspondence

* `main.tex` (`arXiv:2212.10518v1`):
  - Section 1, line 121 ($f(x) = x^2 - 12 \in \mathbb{F}_{19}[x]$):
    `irreducible_le_five_and_not_irreducible_six_zmod_nineteen`.
  - Section 4, Example 4.10(1)--(4) (lines 559--632):
    `isDynamicallyStable_X_sq_add_one_zmod_three`,
    `isDynamicallyStable_X_sq_sub_two_zmod_five`,
    `not_isDynamicallyStable_X_sq_add_two_zmod_five`,
    `exists_sq_eq_neg_one_and_not_stable_galoisField_three_two`.
  - Section 4, Mersenne discussion (line 634):
    `prime_of_mersenne_prime`, `prime_eleven_and_not_prime_two_pow_eleven_sub_one`.
  - Section 4, Theorem 4.11(1)--(2) (lines 636--659):
    `irreducible_X_pow_card_sub_one_sub_C_iff_zpowers_eq_top`,
    `irreducible_X_pow_card_sub_one_sub_C_iff_orderOf_eq`,
    `tfae_isDynamicallyStable_X_pow_card_sub_one_of_card_eq_two_pow`,
    `forall_isDynamicallyStable_iff_isMersennePrime_of_card_eq_two_pow`,
    `tfae_isDynamicallyStable_galoisField_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_10518

open Polynomial

/-! ### 1. Quadratic Examples over $\mathbb{F}_3$, $\mathbb{F}_5$, $\mathbb{F}_9$, and
$\mathbb{F}_{19}$ -/

section ConcreteExamples

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrimeNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩

/-- Over $\mathbb{F}_3$ (`ZMod 3`), $P_1(-1) = P_2(-1) = -1$ is not a square in $\mathbb{F}_3$, and
$X^2 + 1$ is dynamically stable over $\mathbb{F}_3$. -/
theorem isDynamicallyStable_X_sq_add_one_zmod_three :
    binomialOrbit 2 (-1 : ZMod 3) 1 = -1 ∧
      binomialOrbit 2 (-1 : ZMod 3) 2 = -1 ∧
      (X ^ 2 + C (1 : ZMod 3) : (ZMod 3)[X]).IsDynamicallyStable := by
  have hp1 : binomialOrbit 2 (-1 : ZMod 3) 1 = -1 := by simp
  have hp2 : binomialOrbit 2 (-1 : ZMod 3) 2 = -1 := by
    rw [binomialOrbit_succ_succ, hp1]
    decide
  have hnsq : ∀ b : ZMod 3, b ^ 2 ≠ -1 := by decide
  refine ⟨hp1, hp2, ?_⟩
  have hsub : (X ^ 2 + C (1 : ZMod 3) : (ZMod 3)[X]) = X ^ 2 - C (-1 : ZMod 3) := by
    rw [map_neg, sub_neg_eq_add]
  rw [hsub, isDynamicallyStable_X_pow_sub_C_iff_forall_lt_firstRepeatEnd (by omega) (by omega)]
  have hm0_le : firstRepeatEnd 2 (-1 : ZMod 3) ≤ 2 :=
    firstRepeatEnd_le_of_eq 2 (-1 : ZMod 3) le_rfl (by omega : 1 < 2) (hp1.trans hp2.symm)
  intro l hl hld k hk1 hk2 b hb
  have hl2 : l = 2 := (Nat.prime_two.dvd_iff_eq hl.ne_one).mp hld |>.symm
  have hk_eq1 : k = 1 := by omega
  rw [hl2, hk_eq1, hp1] at hb
  exact hnsq b hb

/-- Over $\mathbb{F}_5$ (`ZMod 5`), $P_1(2) = P_2(2) = 2$ is not a square in $\mathbb{F}_5$, and
$X^2 - 2$ is dynamically stable over $\mathbb{F}_5$. -/
theorem isDynamicallyStable_X_sq_sub_two_zmod_five :
    binomialOrbit 2 (2 : ZMod 5) 1 = 2 ∧
      binomialOrbit 2 (2 : ZMod 5) 2 = 2 ∧
      (X ^ 2 - C (2 : ZMod 5) : (ZMod 5)[X]).IsDynamicallyStable := by
  have hp1 : binomialOrbit 2 (2 : ZMod 5) 1 = 2 := by simp
  have hp2 : binomialOrbit 2 (2 : ZMod 5) 2 = 2 := by
    rw [binomialOrbit_succ_succ, hp1]
    decide
  have hnsq : ∀ b : ZMod 5, b ^ 2 ≠ 2 := by decide
  refine ⟨hp1, hp2, ?_⟩
  rw [isDynamicallyStable_X_pow_sub_C_iff_forall_lt_firstRepeatEnd (by omega) (by omega)]
  have hm0_le : firstRepeatEnd 2 (2 : ZMod 5) ≤ 2 :=
    firstRepeatEnd_le_of_eq 2 (2 : ZMod 5) le_rfl (by omega : 1 < 2) (hp1.trans hp2.symm)
  intro l hl hld k hk1 hk2 b hb
  have hl2 : l = 2 := (Nat.prime_two.dvd_iff_eq hl.ne_one).mp hld |>.symm
  have hk_eq1 : k = 1 := by omega
  rw [hl2, hk_eq1, hp1] at hb
  exact hnsq b hb

/-- Over $\mathbb{F}_5$ (`ZMod 5`), $X^2 + 2$ has $P_1(-2) = -2$ (so $X^2 + 2$ is irreducible) and
$P_2(-2) = 1 = 1^2$ (so its second iterate is reducible), hence $X^2 + 2$ is not dynamically stable
over $\mathbb{F}_5$. -/
theorem not_isDynamicallyStable_X_sq_add_two_zmod_five :
    binomialOrbit 2 (-2 : ZMod 5) 1 = -2 ∧
      binomialOrbit 2 (-2 : ZMod 5) 2 = 1 ∧
      Irreducible (X ^ 2 + C (2 : ZMod 5) : (ZMod 5)[X]) ∧
      ¬ Irreducible ((X ^ 2 + C (2 : ZMod 5) : (ZMod 5)[X]).polyIterate 2) ∧
      ¬ (X ^ 2 + C (2 : ZMod 5) : (ZMod 5)[X]).IsDynamicallyStable := by
  have hp1 : binomialOrbit 2 (-2 : ZMod 5) 1 = -2 := by simp
  have hp2 : binomialOrbit 2 (-2 : ZMod 5) 2 = 1 := by
    rw [binomialOrbit_succ_succ, hp1]
    decide
  have hnsq : ∀ b : ZMod 5, b ^ 2 ≠ -2 := by decide
  have hsub : (X ^ 2 + C (2 : ZMod 5) : (ZMod 5)[X]) = X ^ 2 - C (-2 : ZMod 5) := by
    rw [map_neg, sub_neg_eq_add]
  have hirr1 : Irreducible (X ^ 2 + C (2 : ZMod 5) : (ZMod 5)[X]) := by
    rw [hsub, irreducible_X_pow_sub_C_iff_of_not_four_dvd (by omega)]
    intro l hl hld b hb
    have hl2 : l = 2 := (Nat.prime_two.dvd_iff_eq hl.ne_one).mp hld |>.symm
    rw [hl2] at hb
    exact hnsq b hb
  have hred2 : ¬ Irreducible ((X ^ 2 + C (2 : ZMod 5) : (ZMod 5)[X]).polyIterate 2) := by
    rw [hsub]
    exact not_irreducible_polyIterate_of_pow_eq_binomialOrbit (by omega) (by omega) (by omega)
      Nat.prime_two dvd_rfl ⟨1, by rw [hp2, one_pow]⟩
  exact ⟨hp1, hp2, hirr1, hred2, fun hstab ↦ hred2 (hstab.irreducible_polyIterate 2)⟩

/-- Over $\mathbb{F}_9$ (`GaloisField 3 2`), there exists $i \in \mathbb{F}_9$ with $i^2 = -1$, and
for every $i \in \mathbb{F}_9$ satisfying $i^2 = -1$:
1. $P_3(1 + i) = -1 = i^2$ and $X^2 - (1 + i)$ is not dynamically stable over $\mathbb{F}_9$;
2. $P_2(-(1 + i)) = 1 = 1^2$ and $X^2 + (1 + i)$ is not dynamically stable over $\mathbb{F}_9$;
3. $P_3(1 - i) = -1 = i^2$ and $X^2 - (1 - i)$ is not dynamically stable over $\mathbb{F}_9$;
4. $P_2(i - 1) = 1 = 1^2$ and $X^2 - (i - 1)$ is not dynamically stable over $\mathbb{F}_9$. -/
theorem exists_sq_eq_neg_one_and_not_stable_galoisField_three_two :
    (∃ i : GaloisField 3 2, i ^ 2 = -1) ∧
      ∀ i : GaloisField 3 2, i ^ 2 = -1 →
        (binomialOrbit 2 (1 + i) 3 = -1 ∧
          ¬ (X ^ 2 - C (1 + i) : (GaloisField 3 2)[X]).IsDynamicallyStable) ∧
        (binomialOrbit 2 (-(1 + i)) 2 = 1 ∧
          ¬ (X ^ 2 + C (1 + i) : (GaloisField 3 2)[X]).IsDynamicallyStable) ∧
        (binomialOrbit 2 (1 - i) 3 = -1 ∧
          ¬ (X ^ 2 - C (1 - i) : (GaloisField 3 2)[X]).IsDynamicallyStable) ∧
        (binomialOrbit 2 (i - 1) 2 = 1 ∧
          ¬ (X ^ 2 - C (i - 1) : (GaloisField 3 2)[X]).IsDynamicallyStable) := by
  have _ : CharP (GaloisField 3 2) 3 :=
    (RingHom.charP_iff (algebraMap (ZMod 3) (GaloisField 3 2))
      (algebraMap (ZMod 3) (GaloisField 3 2)).injective 3).mp (ZMod.charP 3)
  have h3_zero : (3 : GaloisField 3 2) = 0 := CharP.cast_eq_zero (GaloisField 3 2) 3
  have hex_i : ∃ i : GaloisField 3 2, i ^ 2 = -1 := by
    have hfinrank : Module.finrank (ZMod 3) (GaloisField 3 2) = 2 :=
      GaloisField.finrank 3 two_ne_zero
    have hchar_ne2 : ringChar (ZMod 3) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n 3]
      decide
    have hsq : IsSquare (-1 : GaloisField 3 2) := by
      rw [isSquare_neg_one_iff_even_finrank_or_odd_and_mod_four (K := ZMod 3) hchar_ne2]
      exact Or.inl ⟨1, hfinrank⟩
    rcases hsq with ⟨i, hi⟩
    exact ⟨i, by rw [sq, ← hi]⟩
  have hcase_plus : ∀ j : GaloisField 3 2, j ^ 2 = -1 →
      binomialOrbit 2 (1 + j) 3 = -1 ∧
        ¬ (X ^ 2 - C (1 + j) : (GaloisField 3 2)[X]).IsDynamicallyStable := by
    intro j hj
    have hp2 : binomialOrbit 2 (1 + j) 2 = -1 + j := by
      rw [binomialOrbit_succ_succ, binomialOrbit_one]
      linear_combination hj
    have hp3 : binomialOrbit 2 (1 + j) 3 = -1 := by
      rw [binomialOrbit_succ_succ, hp2]
      linear_combination hj - j * h3_zero
    have hred3 : ¬ Irreducible ((X ^ 2 - C (1 + j) : (GaloisField 3 2)[X]).polyIterate 3) :=
      not_irreducible_polyIterate_of_pow_eq_binomialOrbit (by omega) (by omega) (by omega)
        Nat.prime_two dvd_rfl ⟨j, hj.trans hp3.symm⟩
    exact ⟨hp3, fun hstab ↦ hred3 (hstab.irreducible_polyIterate 3)⟩
  have hcase_neg : ∀ j : GaloisField 3 2, j ^ 2 = -1 →
      binomialOrbit 2 (-(1 + j)) 2 = 1 ∧
        ¬ (X ^ 2 - C (-(1 + j)) : (GaloisField 3 2)[X]).IsDynamicallyStable := by
    intro j hj
    have hp2 : binomialOrbit 2 (-(1 + j)) 2 = 1 := by
      rw [binomialOrbit_succ_succ, binomialOrbit_one]
      linear_combination hj + j * h3_zero
    have hred2 : ¬ Irreducible ((X ^ 2 - C (-(1 + j)) : (GaloisField 3 2)[X]).polyIterate 2) :=
      not_irreducible_polyIterate_of_pow_eq_binomialOrbit (by omega) (by omega) (by omega)
        Nat.prime_two dvd_rfl ⟨1, by rw [hp2, one_pow]⟩
    exact ⟨hp2, fun hstab ↦ hred2 (hstab.irreducible_polyIterate 2)⟩
  refine ⟨hex_i, fun i hi ↦ ?_⟩
  have hni : (-i) ^ 2 = -1 := by rw [neg_sq, hi]
  have hsub_add : (X ^ 2 + C (1 + i) : (GaloisField 3 2)[X]) = X ^ 2 - C (-(1 + i)) := by
    rw [map_neg, sub_neg_eq_add]
  have h1_sub_i : (1 - i : GaloisField 3 2) = 1 + (-i) := sub_eq_add_neg 1 i
  have hi_sub_1 : (i - 1 : GaloisField 3 2) = -(1 + (-i)) := by ring
  refine ⟨hcase_plus i hi, ?_, ?_, ?_⟩
  · rw [hsub_add]
    exact hcase_neg i hi
  · rw [h1_sub_i]
    exact hcase_plus (-i) hni
  · rw [hi_sub_1]
    exact hcase_neg (-i) hni

/-- Over $\mathbb{F}_{19}$ (`ZMod 19`), for $f(X) = X^2 - 12$, the orbit prefix is
$P_1(12) = 12$, $P_2(12) = 18$, $P_3(12) = 8$, $P_4(12) = 14$, $P_5(12) = 13$, $P_6(12) = 5 = 9^2$,
so $f^{[1]}, f^{[2]}, f^{[3]}, f^{[4]}, f^{[5]}$ are all irreducible over $\mathbb{F}_{19}$ while
$f^{[6]}$ is reducible over $\mathbb{F}_{19}$. -/
theorem irreducible_le_five_and_not_irreducible_six_zmod_nineteen :
    binomialOrbit 2 (12 : ZMod 19) 1 = 12 ∧
      binomialOrbit 2 (12 : ZMod 19) 2 = 18 ∧
      binomialOrbit 2 (12 : ZMod 19) 3 = 8 ∧
      binomialOrbit 2 (12 : ZMod 19) 4 = 14 ∧
      binomialOrbit 2 (12 : ZMod 19) 5 = 13 ∧
      binomialOrbit 2 (12 : ZMod 19) 6 = 5 ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 5 →
        Irreducible ((X ^ 2 - C (12 : ZMod 19) : (ZMod 19)[X]).polyIterate k)) ∧
      ¬ Irreducible ((X ^ 2 - C (12 : ZMod 19) : (ZMod 19)[X]).polyIterate 6) := by
  have hp1 : binomialOrbit 2 (12 : ZMod 19) 1 = 12 := by simp
  have hp2 : binomialOrbit 2 (12 : ZMod 19) 2 = 18 := by
    rw [binomialOrbit_succ_succ, hp1]; decide
  have hp3 : binomialOrbit 2 (12 : ZMod 19) 3 = 8 := by
    rw [binomialOrbit_succ_succ, hp2]; decide
  have hp4 : binomialOrbit 2 (12 : ZMod 19) 4 = 14 := by
    rw [binomialOrbit_succ_succ, hp3]; decide
  have hp5 : binomialOrbit 2 (12 : ZMod 19) 5 = 13 := by
    rw [binomialOrbit_succ_succ, hp4]; decide
  have hp6 : binomialOrbit 2 (12 : ZMod 19) 6 = 5 := by
    rw [binomialOrbit_succ_succ, hp5]; decide
  have hnsq12 : ∀ b : ZMod 19, b ^ 2 ≠ 12 := by decide
  have hnsq18 : ∀ b : ZMod 19, b ^ 2 ≠ 18 := by decide
  have hnsq8 : ∀ b : ZMod 19, b ^ 2 ≠ 8 := by decide
  have hnsq14 : ∀ b : ZMod 19, b ^ 2 ≠ 14 := by decide
  have hnsq13 : ∀ b : ZMod 19, b ^ 2 ≠ 13 := by decide
  have hsq5 : (9 : ZMod 19) ^ 2 = 5 := by decide
  have ha_ne0 : (12 : ZMod 19) ≠ 0 := by decide
  have hfirst := not_irreducible_at_firstPowerIndex (F := ZMod 19) (d := 2)
    (by omega) (by omega) ha_ne0 (n₀ := 6) (by omega)
    ⟨2, Nat.prime_two, dvd_rfl, 9, hsq5.trans hp6.symm⟩
    (fun m hm1 ⟨l, hl, hld, b, hb⟩ ↦ by
      have hl2 : l = 2 := (Nat.prime_two.dvd_iff_eq hl.ne_one).mp hld |>.symm
      rw [hl2] at hb
      by_contra hlt6
      rcases (show m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 by omega) with
        rfl | rfl | rfl | rfl | rfl
      · exact hnsq12 b (hb.trans hp1)
      · exact hnsq18 b (hb.trans hp2)
      · exact hnsq8 b (hb.trans hp3)
      · exact hnsq14 b (hb.trans hp4)
      · exact hnsq13 b (hb.trans hp5))
  obtain ⟨hred6, hirr5⟩ := hfirst.2.1 (by omega)
  have hirr_le5 : ∀ k : ℕ, 1 ≤ k → k ≤ 5 →
      Irreducible ((X ^ 2 - C (12 : ZMod 19) : (ZMod 19)[X]).polyIterate k) := by
    intro k _ hk5
    obtain ⟨r, hr⟩ : ∃ r, k + r = 5 := ⟨5 - k, by omega⟩
    have hcomp : (X ^ 2 - C (12 : ZMod 19) : (ZMod 19)[X]).polyIterate 5 =
        ((X ^ 2 - C (12 : ZMod 19) : (ZMod 19)[X]).polyIterate k).comp
          ((X ^ 2 - C (12 : ZMod 19) : (ZMod 19)[X]).polyIterate r) := by
      rw [← hr, polyIterate_add]
    have hirr5' : Irreducible ((X ^ 2 - C (12 : ZMod 19) : (ZMod 19)[X]).polyIterate 5) := hirr5
    rw [hcomp, Polynomial.irreducible_comp_iff] at hirr5'
    exact hirr5'.1
  exact ⟨hp1, hp2, hp3, hp4, hp5, hp6, hirr_le5, hred6⟩

end ConcreteExamples

/-! ### 2. Full-Exponent Irreducibility and the Mersenne Prime Criterion -/

section MersenneStability

/-- If a Mersenne number $2^m - 1$ is prime, then the exponent $m$ is prime. -/
theorem prime_of_mersenne_prime {m : ℕ} (hp : (2 ^ m - 1).Prime) : m.Prime :=
  Nat.Prime.of_mersenne hp

/-- Counterexample to the converse of `prime_of_mersenne_prime`: $11$ is prime, whereas
$2^{11} - 1 = 2047 = 23 \times 89$ is composite. -/
theorem prime_eleven_and_not_prime_two_pow_eleven_sub_one :
    Nat.Prime 11 ∧ 2 ^ 11 - 1 = 23 * 89 ∧ ¬ Nat.Prime (2 ^ 11 - 1) := by
  have hp11 : Nat.Prime 11 := by decide
  have hmul : 2 ^ 11 - 1 = 23 * 89 := by omega
  refine ⟨hp11, hmul, fun hp ↦ ?_⟩
  rcases hp.eq_one_or_self_of_dvd 23 ⟨89, hmul⟩ with h1 | h23
  · omega
  · omega

/-- Over any finite field $F$, for any unit $\alpha \in F^\times$, the binomial
$X^{|F| - 1} - \alpha \in F[X]$ is irreducible over $F$ if and only if
$\mathrm{orderOf}\,\alpha = |F| - 1$. -/
theorem irreducible_X_pow_card_sub_one_sub_C_iff_orderOf_eq {F : Type*} [Field F] [Finite F]
    (α : Fˣ) :
    Irreducible (X ^ (Nat.card F - 1) - C (α : F)) ↔ orderOf α = Nat.card F - 1 := by
  have hq_gt : 1 < Nat.card F := Finite.one_lt_card
  have hd_ne0 : Nat.card F - 1 ≠ 0 := by omega
  rw [irreducible_X_pow_sub_C_iff_orderOf hd_ne0 α]
  have hord_dvd : orderOf α ∣ Nat.card F - 1 := by
    rw [← Nat.card_units]
    exact orderOf_dvd_natCard α
  have hord_pos : 0 < orderOf α := orderOf_pos α
  constructor
  · rintro ⟨hprime, _⟩
    by_contra hne
    set k := (Nat.card F - 1) / orderOf α
    have hmul : orderOf α * k = Nat.card F - 1 := Nat.mul_div_cancel' hord_dvd
    have hk_ne1 : k ≠ 1 := by
      intro hk1
      rw [hk1, mul_one] at hmul
      exact hne hmul
    obtain ⟨l, hl, hlk⟩ := Nat.exists_prime_and_dvd hk_ne1
    have hld : l ∣ Nat.card F - 1 := dvd_trans hlk ⟨orderOf α, by rw [mul_comm, hmul]⟩
    exact (hprime l hl hld).2 hlk
  · intro hord_eq
    refine ⟨fun l hl hld ↦ ?_, fun h4 ↦ ?_⟩
    · rw [hord_eq, Nat.div_self (by omega)]
      exact ⟨hld, hl.not_dvd_one⟩
    · rcases h4 with ⟨t, ht⟩
      omega

/-- Over any finite field $F$, for any unit $\alpha \in F^\times$, the binomial
$X^{|F| - 1} - \alpha \in F[X]$ is irreducible over $F$ if and only if $\alpha$ generates the
multiplicative group $F^\times$ (`Subgroup.zpowers α = ⊤`). -/
theorem irreducible_X_pow_card_sub_one_sub_C_iff_zpowers_eq_top {F : Type*} [Field F] [Finite F]
    (α : Fˣ) :
    Irreducible (X ^ (Nat.card F - 1) - C (α : F)) ↔ Subgroup.zpowers α = ⊤ := by
  rw [irreducible_X_pow_card_sub_one_sub_C_iff_orderOf_eq]
  have hcard_u : Nat.card Fˣ = Nat.card F - 1 := Nat.card_units F
  let _ : Fintype Fˣ := Fintype.ofFinite Fˣ
  constructor
  · intro hord
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hord, hcard_u]
  · intro htop
    rw [← Nat.card_zpowers, htop, Subgroup.card_top, hcard_u]

private lemma charTwo_of_natCard_eq_two_pow {F : Type*} [Field F] [Finite F] {m : ℕ}
    (hcard : Nat.card F = 2 ^ m) : CharP F 2 := by
  cases nonempty_fintype F
  obtain ⟨p, hcharF, n, hp, hF_card⟩ := FiniteField.card' F
  have hpn : p ^ (n : ℕ) = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card, hcard] at hF_card
    exact hF_card.symm
  have hp_dvd : p ∣ 2 ^ m := hpn ▸ dvd_pow_self p n.ne_zero
  have hp2 : p = 2 := (Nat.prime_two.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hp_dvd) |>.symm
  exact hp2 ▸ hcharF

/-- For a finite field $F$ of cardinality $|F| = 2^m$ with $m \ge 2$, the following three
conditions are equivalent:
1. For every $\alpha \in F \setminus \{0, 1\}$, $X^{|F| - 1} - \alpha$ is dynamically stable over
   $F$.
2. For every $\alpha \in F \setminus \{0, 1\}$, $X^{|F| - 1} - \alpha$ is irreducible over $F$.
3. $|F| - 1$ is a Mersenne prime (`Nat.IsMersennePrime (Nat.card F - 1)`). -/
theorem tfae_isDynamicallyStable_X_pow_card_sub_one_of_card_eq_two_pow
    {F : Type*} [Field F] [Finite F] {m : ℕ} (hm : 2 ≤ m) (hcard : Nat.card F = 2 ^ m) :
    List.TFAE
      [∀ α : F, α ≠ 0 → α ≠ 1 → (X ^ (Nat.card F - 1) - C α : F[X]).IsDynamicallyStable,
       ∀ α : F, α ≠ 0 → α ≠ 1 → Irreducible (X ^ (Nat.card F - 1) - C α : F[X]),
       Nat.IsMersennePrime (Nat.card F - 1)] := by
  set d := Nat.card F - 1
  have h4_le : 4 ≤ 2 ^ m := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hm
  have hd_eq : d = 2 ^ m - 1 := by dsimp [d]; rw [hcard]
  have hd_ge3 : 3 ≤ d := by rw [hd_eq]; omega
  have hd_odd : Odd d := by
    rcases Nat.exists_eq_add_of_le' (show 1 ≤ m by omega) with ⟨k, rfl⟩
    refine ⟨2 ^ k - 1, ?_⟩
    have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    rw [hd_eq, hpow]
    omega
  have hd4 : ¬ 4 ∣ d := by
    rintro ⟨t, ht⟩
    rcases hd_odd with ⟨s, hs⟩
    omega
  tfae_have 1 → 2 := fun h α hα0 hα1 ↦ (h α hα0 hα1).irreducible
  tfae_have 2 → 3 := by
    intro hirr_all
    rw [Nat.isMersennePrime_iff]
    refine ⟨?_, m, by omega, hd_eq⟩
    by_contra hnot_prime
    obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
    have hp_ne_d : p ≠ d := fun heq ↦ hnot_prime (heq ▸ hp)
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord_g : orderOf g = d := by
      have hcard_u : Nat.card Fˣ = d := Nat.card_units F
      have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ ↦ hg x
      rw [← Nat.card_zpowers, htop, Subgroup.card_top, hcard_u]
    have hord_pow : orderOf (g ^ (d / p)) = p := by
      rw [orderOf_pow, hord_g]
      have hdiv_dvd : d / p ∣ d := Nat.div_dvd_of_dvd hp_dvd
      rw [Nat.gcd_eq_right hdiv_dvd]
      rcases hp_dvd with ⟨r, hr⟩
      have hp_pos : 0 < p := hp.pos
      have hr_pos : 0 < r := by
        rcases eq_or_ne r 0 with rfl | hr0
        · simp at hr; omega
        · omega
      have hdiv_eq : d / p = r := by rw [hr, Nat.mul_div_right r hp_pos]
      rw [hdiv_eq, hr, mul_comm, Nat.mul_div_right p hr_pos]
    set u : Fˣ := g ^ (d / p)
    have hu_ne1 : (u : F) ≠ 1 := by
      intro hval1
      have hu1 : u = 1 := Units.ext hval1
      rw [hu1, orderOf_one] at hord_pow
      exact hp.ne_one hord_pow.symm
    have hirr_u : Irreducible (X ^ d - C (u : F)) := hirr_all (u : F) u.ne_zero hu_ne1
    have hord_u : orderOf u = d :=
      (irreducible_X_pow_card_sub_one_sub_C_iff_orderOf_eq u).mp hirr_u
    exact hp_ne_d (hord_pow.symm.trans hord_u)
  tfae_have 3 → 1 := by
    intro hmers α hα0 hα1
    have hp_d : d.Prime := hmers.prime
    have hchar2 : CharP F 2 := charTwo_of_natCard_eq_two_pow hcard
    have hneg_one_eq : (-1 : F) = 1 := by
      have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
      linear_combination -h2
    have horbit : ∀ n : ℕ, 1 ≤ n → binomialOrbit d α n = α ∨ binomialOrbit d α n = 1 + α := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        rcases eq_or_ne k 0 with rfl | hk0
        · exact Or.inl (binomialOrbit_one d α)
        · have hk1 : 1 ≤ k := by omega
          have hnot01 : binomialOrbit d α k ≠ 0 ∧ binomialOrbit d α k ≠ 1 := by
            rcases ih hk1 with h_eq | h_eq
            · rw [h_eq]; exact ⟨hα0, hα1⟩
            · rw [h_eq]
              refine ⟨fun h0 ↦ hα1 ?_, fun h1 ↦ hα0 ?_⟩
              · have h10 : (1 : F) + α = 0 := h0
                have hα_neg : α = -1 := by linear_combination h10
                exact hα_neg.trans hneg_one_eq
              · linear_combination h1
          have hpow1 : binomialOrbit d α k ^ d = 1 := by
            let uk : Fˣ := Units.mk0 (binomialOrbit d α k) hnot01.1
            have huk : uk ^ d = 1 := by
              have hcard_u : Nat.card Fˣ = d := Nat.card_units F
              rw [← hcard_u, pow_card_eq_one']
            simpa [uk] using congrArg Units.val huk
          have hev_sub : Even (d - 1) := by
            rcases hd_odd with ⟨s, hs⟩
            exact ⟨s, by omega⟩
          rw [binomialOrbit_succ_of_one_le d α hk1, hpow1, hev_sub.neg_one_pow, one_mul]
          exact Or.inr rfl
    rw [isDynamicallyStable_X_pow_sub_C_iff_forall_lt_firstRepeatEnd (by omega) hd4]
    intro l hl hld k hk1 _ b hb
    have hl_eq : l = d := (hp_d.dvd_iff_eq hl.ne_one).mp hld |>.symm
    rw [hl_eq] at hb
    have hnot01 : binomialOrbit d α k ≠ 0 ∧ binomialOrbit d α k ≠ 1 := by
      rcases horbit k hk1 with h_eq | h_eq
      · rw [h_eq]; exact ⟨hα0, hα1⟩
      · rw [h_eq]
        refine ⟨fun h0 ↦ hα1 ?_, fun h1 ↦ hα0 ?_⟩
        · have hα_neg : α = -1 := by linear_combination h0
          exact hα_neg.trans hneg_one_eq
        · linear_combination h1
    rcases eq_or_ne b 0 with rfl | hb0
    · rw [zero_pow (by omega)] at hb
      exact hnot01.1 hb.symm
    · let ub : Fˣ := Units.mk0 b hb0
      have hub : ub ^ d = 1 := by
        have hcard_u : Nat.card Fˣ = d := Nat.card_units F
        rw [← hcard_u, pow_card_eq_one']
      have hbd1 : b ^ d = 1 := by simpa [ub] using congrArg Units.val hub
      exact hnot01.2 (hb.symm.trans hbd1)
  tfae_finish

/-- Direct equivalence between universal dynamical stability of $X^{|F| - 1} - \alpha$
($\alpha \in F \setminus \{0, 1\}$) and Mersenne primality of $|F| - 1 = 2^m - 1$ ($m \ge 2$). -/
theorem forall_isDynamicallyStable_iff_isMersennePrime_of_card_eq_two_pow
    {F : Type*} [Field F] [Finite F] {m : ℕ} (hm : 2 ≤ m) (hcard : Nat.card F = 2 ^ m) :
    (∀ α : F, α ≠ 0 → α ≠ 1 → (X ^ (Nat.card F - 1) - C α : F[X]).IsDynamicallyStable) ↔
      Nat.IsMersennePrime (Nat.card F - 1) := by
  have htfae := tfae_isDynamicallyStable_X_pow_card_sub_one_of_card_eq_two_pow hm hcard
  exact htfae (∀ α : F, α ≠ 0 → α ≠ 1 → (X ^ (Nat.card F - 1) - C α : F[X]).IsDynamicallyStable)
    (by simp) (Nat.IsMersennePrime (Nat.card F - 1)) (by simp)

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Specialization of the Mersenne-prime stability equivalence to `GaloisField 2 m` ($m \ge 2$). -/
theorem tfae_isDynamicallyStable_galoisField_two {m : ℕ} (hm : 2 ≤ m) :
    List.TFAE
      [∀ α : GaloisField 2 m, α ≠ 0 → α ≠ 1 →
        (X ^ (2 ^ m - 1) - C α : (GaloisField 2 m)[X]).IsDynamicallyStable,
       ∀ α : GaloisField 2 m, α ≠ 0 → α ≠ 1 →
        Irreducible (X ^ (2 ^ m - 1) - C α : (GaloisField 2 m)[X]),
       (2 ^ m - 1).Prime] := by
  have hcard : Nat.card (GaloisField 2 m) = 2 ^ m := GaloisField.card 2 m (by omega)
  have htfae := tfae_isDynamicallyStable_X_pow_card_sub_one_of_card_eq_two_pow
    (F := GaloisField 2 m) hm hcard
  have hmers : Nat.IsMersennePrime (2 ^ m - 1) ↔ (2 ^ m - 1).Prime :=
    ⟨fun h ↦ h.prime, fun hp ↦ ⟨hp, m, by omega, rfl⟩⟩
  rw [hcard, hmers] at htfae
  exact htfae

end MersenneStability

end Papers.arxiv_2212_10518
