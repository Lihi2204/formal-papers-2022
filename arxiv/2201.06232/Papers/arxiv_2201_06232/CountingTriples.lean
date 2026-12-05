module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trajan Hammonds, Seoyoung Kim, Steven J.
   Miller, Arjun Nigam, Kyle Onghai, Dishant Saikia, Lalit M. Sharma, "$k$-Diophantine
   $m$-tuples in Finite Fields", arXiv:2201.06232v1, https://arxiv.org/abs/2201.06232. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_06232.Defs
public import Papers.arxiv_2201_06232.GaussEllipticSum

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Counting Hyperbola Pairs, Modular Cube-Product Triples, and $3$-Diophantine Triples

This module formalizes under standard Lean axioms the exact finite-field counting formulas for
$3$-Diophantine triples over prime fields $\mathbb{F}_p$ and their underlying hyperbola and cubic
hypersurface subproblems:

1. **Hyperbola pair counts ($a b + 1 = 0$ in $\mathbb{F}_p^2$)**: both the unrestricted count
   $p - 1$ and the distinct-coordinate count ($p - 3$ when $p \equiv 1 \pmod{4}$, $p - 1$ when
   $p \equiv 3 \pmod{4}$), together with equivalence with ordered distinct nonzero $2$-tuples.
2. **Cubic product triple counts ($a b c + 1 = 0$ in $\mathbb{F}_p^3$)**: the unrestricted count
   $(p - 1)^2$ (with concrete witnesses at $p = 5$ and $p = 7$ distinguishing the unrestricted
   hypersurface from the pairwise-distinct locus), equivalence between pairwise-distinct solutions
   in $\mathbb{F}_p^3$ and ordered distinct nonzero $3$-tuples, and the exact pairwise-distinct
   formulas $(p - 2)(p - 3) + 4$ for $p \equiv 1 \pmod{3}$ and $(p - 2)(p - 3)$ for
   $p \equiv 2 \pmod{3}$.
3. **Exact formula for $N_3(p)$**: evaluation of the triple quadratic-character sum
   $\sum_{a, b, c} \chi(a b c + 1)$ via linear, quadratic, and Gauss Mordell-curve character sums,
   exact divisibility guards $3 \mid a + 1$ and $2 \mid \binom{p - 1}{3}$, and closed-form
   evaluations of $N_3(p)$ in $\mathbb{Z}$, $\mathbb{Q}$, and $\mathbb{N}$ for both residue classes
   $p \equiv 1 \pmod{3}$ and $p \equiv 2 \pmod{3}$.
4. **Benchmark prime evaluations**: exact verification of $N_3(p)$ for all fourteen primes
   $p \in \{5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 101, 229\}$.

## Main declarations

- `Papers.arxiv_2201_06232.card_mul_add_one_eq_zero_pairs`,
  `Papers.arxiv_2201_06232.card_ne_mul_add_one_eq_zero_pairs`,
  `Papers.arxiv_2201_06232.card_distinctNonzeroTuples_two_prod_add_one_eq_zero`:
  unrestricted and distinct-coordinate counts for $a b + 1 = 0$ over $\mathbb{Z}/p\mathbb{Z}$.
- `Papers.arxiv_2201_06232.card_mul_mul_add_one_eq_zero_triples`,
  `Papers.arxiv_2201_06232.card_mul_mul_add_one_eq_zero_triples_five_ne`,
  `Papers.arxiv_2201_06232.card_mul_mul_add_one_eq_zero_triples_seven_ne`:
  unrestricted triple count $(p - 1)^2$ for $a b c + 1 = 0$ and witnesses at $p = 5, 7$.
- `Papers.arxiv_2201_06232.card_pairwise_ne_mul_mul_add_one_eq_zero_triples`,
  `Papers.arxiv_2201_06232.card_distinctNonzeroTuples_three_prod_add_one_eq_zero` (and residue
  branch theorems): pairwise-distinct counts for $a b c + 1 = 0$ over $\mathbb{Z}/p\mathbb{Z}$.
- `Papers.arxiv_2201_06232.sum_distinctNonzeroTuples_three_quadraticChar_of_mod_three_eq_one`,
  `Papers.arxiv_2201_06232.sum_distinctNonzeroTuples_three_quadraticChar_of_mod_three_eq_two`:
  evaluation of the triple quadratic-character sum over distinct nonzero triples.
- `Papers.arxiv_2201_06232.three_dvd_add_one_of_mod_three_eq_two`,
  `Papers.arxiv_2201_06232.two_dvd_choose_three_pred_of_odd`,
  `Papers.arxiv_2201_06232.numKDiophantineKTuples_three_of_mod_three_eq_one_int`,
  `Papers.arxiv_2201_06232.numKDiophantineKTuples_three_of_mod_three_eq_one_rat`,
  `Papers.arxiv_2201_06232.exists_numKDiophantineKTuples_three_of_mod_three_eq_one`,
  `Papers.arxiv_2201_06232.numKDiophantineKTuples_three_of_mod_three_eq_two`,
  `Papers.arxiv_2201_06232.numKDiophantineKTuples_three_of_mod_three_eq_two_rat`:
  exact divisibility guards and closed-form formulas for $N_3(p)$.
- `Papers.arxiv_2201_06232.numKDiophantineKTuples_three_229`,
  `Papers.arxiv_2201_06232.numKDiophantineKTuples_three_229_ne`:
  exact evaluation $N_3(229) = 974742$ and comparison with the printed table entry $97472$.

## Source correspondence

Compiled source `Diophantine_m_tuples_in_finite_fields10.tex.tex` (`arXiv:2201.06232v1`):
- Section 3.2.1, unlabeled lemma, lines 482--503:
  `card_mul_add_one_eq_zero_pairs`, `card_ne_mul_add_one_eq_zero_pairs`,
  `card_ne_mul_add_one_eq_zero_pairs_of_mod_four_eq_one`,
  `card_ne_mul_add_one_eq_zero_pairs_of_mod_four_eq_three`,
  `card_distinctNonzeroTuples_two_prod_add_one_eq_zero`.
- Section 1, Theorem 1.5 (, lines 189--198) & Section 3.2.1 (lines 505--562):
  `card_mul_mul_add_one_eq_zero_triples`,
  `card_pairwise_ne_mul_mul_add_one_eq_zero_triples_of_mod_three_eq_one`,
  `card_pairwise_ne_mul_mul_add_one_eq_zero_triples_of_mod_three_eq_two`,
  `card_pairwise_ne_mul_mul_add_one_eq_zero_triples`,
  `card_distinctNonzeroTuples_three_prod_add_one_eq_zero`.
- Section 1, Theorem 1.4 (, lines 175--185) & Section 3.2.1 (lines 564--597):
  `sum_distinctNonzeroTuples_three_quadraticChar_of_mod_three_eq_one`,
  `sum_distinctNonzeroTuples_three_quadraticChar_of_mod_three_eq_two`,
  `numKDiophantineKTuples_three_of_mod_three_eq_one_int`,
  `numKDiophantineKTuples_three_of_mod_three_eq_one_rat`,
  `exists_numKDiophantineKTuples_three_of_mod_three_eq_one`,
  `numKDiophantineKTuples_three_of_mod_three_eq_two`,
  `numKDiophantineKTuples_three_of_mod_three_eq_two_rat`.
- Appendix B, Table 1 (, lines 824--846):
  `numKDiophantineKTuples_three_5` through `numKDiophantineKTuples_three_229`.

## Formalization Notes

1. In Theorem 1.5 (, line 192 of
   `Diophantine_m_tuples_in_finite_fields10.tex.tex`, `arXiv:2201.06232v1`), the displayed set
   $\#\{(a, b, c) \in \mathbb{F}_p^3 : a b c + 1 \equiv 0 \pmod{p}\}$ omits the pairwise
   distinctness condition $a \neq b$, $b \neq c$, $a \neq c$ that is imposed in its proof
   (lines 521--558) and in its application to $12 N_3(p)$ (line 572). Without pairwise
   distinctness, the set has cardinality $(p - 1)^2$ (`card_mul_mul_add_one_eq_zero_triples`),
   which equals $16 \neq (5 - 2)(5 - 3)$ at $p = 5$ (`card_mul_mul_add_one_eq_zero_triples_five_ne`)
   and $36 \neq (7 - 2)(7 - 3) + 4$ at $p = 7$ (`card_mul_mul_add_one_eq_zero_triples_seven_ne`).
   With pairwise distinctness stated explicitly, the exact counts $(p - 2)(p - 3) + 4$ for
   $p \equiv 1 \pmod{3}$ and $(p - 2)(p - 3)$ for $p \equiv 2 \pmod{3}$ hold as proved in the
   paper.
2. In Appendix B, Table 1 (, line 843 of
   `Diophantine_m_tuples_in_finite_fields10.tex.tex`, `arXiv:2201.06232v1`), the entry for
   $p = 229$ ($229 = 11^2 + 3 \cdot 6^2$, $a = 11$, $(a + 1)/3 = 4$) is typeset as $97472$,
   omitting the tens digit $4$ from $\binom{228}{3}/2 + 4 = 974738 + 4 = 974742$
   (`numKDiophantineKTuples_three_229`, `numKDiophantineKTuples_three_229_ne`).
-/

public section

namespace Papers.arxiv_2201_06232

/-! ### 1. Counting hyperbola pairs ($a b + 1 = 0$ in $\mathbb{F}_p^2$) -/

section HyperbolaPairs

private lemma five_le_of_prime_of_mod_four_eq_one {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    5 ≤ p := by
  by_contra hlt
  push Not at hlt
  interval_cases p <;>
    first
    | omega
    | exact absurd hp (by decide)

private lemma mod_four_eq_one_or_three_of_prime_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p % 4 = 1 ∨ p % 4 = 3 := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · exact (hp2 rfl).elim
  · omega

/-- Over $\mathbb{Z}/p\mathbb{Z}$ for a prime $p$, there are exactly $p - 1$ ordered pairs
$(a, b)$ satisfying $a b + 1 = 0$. -/
theorem card_mul_add_one_eq_zero_pairs {p : ℕ} [Fact p.Prime] :
    ((Finset.univ : Finset (ZMod p × ZMod p)).filter fun ab ↦ ab.1 * ab.2 + 1 = 0).card =
      p - 1 := by
  have hcard : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card p]
  rw [← hcard]
  symm
  refine Finset.card_bij (fun (a : ZMod p) _ ↦ (a, -a⁻¹)) ?_ ?_ ?_
  · intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    simp [mul_neg, mul_inv_cancel₀ ha0]
  · intro a₁ _ a₂ _ hEq
    exact congrArg Prod.fst hEq
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
    have ha0 : a ≠ 0 := fun h0 ↦ by simp [h0] at hab
    refine ⟨a, Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ _⟩, Prod.ext rfl ?_⟩
    have hab' : a * b = -1 := eq_neg_of_add_eq_zero_left hab
    calc -a⁻¹ = a⁻¹ * (-1) := by ring
      _ = a⁻¹ * (a * b) := by rw [hab']
      _ = b := inv_mul_cancel_left₀ ha0 b

/-- Equivalence between ordered distinct nonzero $2$-tuples with $\prod_i a_i + 1 = 0$ and
distinct-coordinate hyperbola pairs $(a, b) \in (\mathbb{Z}/p\mathbb{Z})^2$ with $a \neq b$ and
$a b + 1 = 0$. -/
theorem card_distinctNonzeroTuples_two_prod_add_one_eq_zero_eq_pairs {p : ℕ} [Fact p.Prime] :
    ((distinctNonzeroTuples (ZMod p) 2).filter fun a ↦ ∏ i, a i + 1 = 0).card =
      ((Finset.univ : Finset (ZMod p × ZMod p)).filter
        fun ab ↦ ab.1 ≠ ab.2 ∧ ab.1 * ab.2 + 1 = 0).card := by
  refine Finset.card_bij (fun a _ ↦ (a 0, a 1)) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, mem_distinctNonzeroTuples, Fin.prod_univ_two] at ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨fun hEq ↦ absurd (ha.1.2 hEq) (by decide), ha.2⟩⟩
  · intro a₁ _ a₂ _ hEq
    ext i
    fin_cases i
    · exact congrArg Prod.fst hEq
    · exact congrArg Prod.snd hEq
  · rintro ⟨x, y⟩ hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    obtain ⟨hne, hprod⟩ := hxy
    have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hprod
    have hy0 : y ≠ 0 := fun h0 ↦ by simp [h0] at hprod
    refine ⟨![x, y], Finset.mem_filter.mpr ⟨mem_distinctNonzeroTuples.mpr ⟨?_, ?_⟩, ?_⟩, rfl⟩
    · intro i
      fin_cases i <;> assumption
    · intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hne hij).elim
      · exact (hne hij.symm).elim
      · rfl
    · simpa [Fin.prod_univ_two] using hprod

private lemma card_diag_mul_add_one_eq_zero_pairs {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    ((Finset.univ : Finset (ZMod p × ZMod p)).filter
      fun ab ↦ ab.1 = ab.2 ∧ ab.1 * ab.2 + 1 = 0).card =
        if p % 4 = 1 then 2 else 0 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  have hbij : ((Finset.univ : Finset (ZMod p × ZMod p)).filter
        fun ab ↦ ab.1 = ab.2 ∧ ab.1 * ab.2 + 1 = 0).card =
      {x : ZMod p | x ^ 2 = -1}.toFinset.card := by
    refine Finset.card_bij (fun ab _ ↦ ab.1) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
      rw [Set.mem_toFinset, Set.mem_ofPred_eq, sq, hab.1]
      exact eq_neg_of_add_eq_zero_left (hab.1 ▸ hab.2)
    · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact Prod.ext hEq (h₁.1.symm.trans (hEq.trans h₂.1))
    · intro x hx
      rw [Set.mem_toFinset, Set.mem_ofPred_eq, sq] at hx
      exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, by linear_combination hx⟩, rfl⟩
  rw [hbij]
  have hsqrts := quadraticChar_card_sqrts hchar (-1 : ZMod p)
  rcases mod_four_eq_one_or_three_of_prime_ne_two hp.out hp2 with hp4 | hp4
  · have hsq : IsSquare (-1 : ZMod p) := by
      rw [FiniteField.isSquare_neg_one_iff, ZMod.card p]
      omega
    rw [(quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr hsq] at hsqrts
    rw [ite_eq_left_iff.mpr fun h ↦ (h hp4).elim]
    omega
  · have hnsq : ¬ IsSquare (-1 : ZMod p) := by
      rw [FiniteField.isSquare_neg_one_iff, ZMod.card p]
      omega
    rw [quadraticChar_neg_one_iff_not_isSquare.mpr hnsq] at hsqrts
    rw [ite_eq_right_iff.mpr fun h ↦ by omega]
    omega

/-- For an odd prime $p$, the number of ordered pairs $(a, b) \in (\mathbb{Z}/p\mathbb{Z})^2$ with
$a \neq b$ and $a b + 1 = 0$ equals $p - 3$ when $p \equiv 1 \pmod{4}$ and $p - 1$ when
$p \equiv 3 \pmod{4}$. -/
theorem card_ne_mul_add_one_eq_zero_pairs {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    ((Finset.univ : Finset (ZMod p × ZMod p)).filter
      fun ab ↦ ab.1 ≠ ab.2 ∧ ab.1 * ab.2 + 1 = 0).card =
        if p % 4 = 1 then p - 3 else p - 1 := by
  set S := (Finset.univ : Finset (ZMod p × ZMod p)).filter fun ab ↦ ab.1 * ab.2 + 1 = 0
  set D := S.filter fun ab ↦ ab.1 = ab.2
  have hsub : D ⊆ S := Finset.filter_subset _ S
  have hsplit := Finset.card_sdiff_add_card_eq_card hsub
  have hsdiff : S \ D =
      (Finset.univ : Finset (ZMod p × ZMod p)).filter
        fun ab ↦ ab.1 ≠ ab.2 ∧ ab.1 * ab.2 + 1 = 0 := by
    ext ab
    simp only [S, D, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hdiag : D =
      (Finset.univ : Finset (ZMod p × ZMod p)).filter
        fun ab ↦ ab.1 = ab.2 ∧ ab.1 * ab.2 + 1 = 0 := by
    ext ab
    simp [S, D, and_comm]
  rw [hsdiff, hdiag, card_mul_add_one_eq_zero_pairs,
    card_diag_mul_add_one_eq_zero_pairs hp2] at hsplit
  split_ifs with hp4
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hp4).elim] at hsplit
    have hp5 : 5 ≤ p := five_le_of_prime_of_mod_four_eq_one hp.out hp4
    omega
  · rw [ite_eq_right_iff.mpr fun h ↦ (hp4 h).elim] at hsplit
    omega

/-- When $p \equiv 1 \pmod{4}$ is prime, there are exactly $p - 3$ distinct-coordinate pairs
$(a, b) \in (\mathbb{Z}/p\mathbb{Z})^2$ satisfying $a b + 1 = 0$. -/
theorem card_ne_mul_add_one_eq_zero_pairs_of_mod_four_eq_one {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) :
    ((Finset.univ : Finset (ZMod p × ZMod p)).filter
      fun ab ↦ ab.1 ≠ ab.2 ∧ ab.1 * ab.2 + 1 = 0).card = p - 3 := by
  rw [card_ne_mul_add_one_eq_zero_pairs (by omega), ite_eq_left_iff.mpr fun h ↦ (h hp4).elim]

/-- When $p \equiv 3 \pmod{4}$ is prime, there are exactly $p - 1$ distinct-coordinate pairs
$(a, b) \in (\mathbb{Z}/p\mathbb{Z})^2$ satisfying $a b + 1 = 0$. -/
theorem card_ne_mul_add_one_eq_zero_pairs_of_mod_four_eq_three {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) :
    ((Finset.univ : Finset (ZMod p × ZMod p)).filter
      fun ab ↦ ab.1 ≠ ab.2 ∧ ab.1 * ab.2 + 1 = 0).card = p - 1 := by
  rw [card_ne_mul_add_one_eq_zero_pairs (by omega), ite_eq_right_iff.mpr fun h ↦ by omega]

/-- For an odd prime $p$, the number of ordered distinct nonzero $2$-tuples in
$\mathbb{Z}/p\mathbb{Z}$ satisfying $\prod_i a_i + 1 = 0$ equals $p - 3$ when
$p \equiv 1 \pmod{4}$ and $p - 1$ when $p \equiv 3 \pmod{4}$. -/
theorem card_distinctNonzeroTuples_two_prod_add_one_eq_zero {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) :
    ((distinctNonzeroTuples (ZMod p) 2).filter fun a ↦ ∏ i, a i + 1 = 0).card =
      if p % 4 = 1 then p - 3 else p - 1 := by
  rw [card_distinctNonzeroTuples_two_prod_add_one_eq_zero_eq_pairs,
    card_ne_mul_add_one_eq_zero_pairs hp2]

end HyperbolaPairs

/-! ### 2. Counting cubic-product triples ($a b c + 1 = 0$ in $\mathbb{F}_p^3$) -/

section CubicProductTriples

private lemma seven_le_of_prime_of_mod_three_eq_one' {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    7 ≤ p := by
  by_contra hlt
  push Not at hlt
  interval_cases p <;>
    first
    | omega
    | exact absurd hp (by decide)

/-- Over $\mathbb{Z}/p\mathbb{Z}$ for any prime $p$, the unrestricted set of ordered triples
$(a, b, c) \in (\mathbb{Z}/p\mathbb{Z})^3$ satisfying $a b c + 1 = 0$ has cardinality
$(p - 1)^2$. -/
theorem card_mul_mul_add_one_eq_zero_triples {p : ℕ} [Fact p.Prime] :
    ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
      fun t ↦ t.1 * t.2.1 * t.2.2 + 1 = 0).card = (p - 1) ^ 2 := by
  set U := Finset.univ.erase (0 : ZMod p)
  have hU : U.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card p]
  have hprod_card : (U ×ˢ U).card = (p - 1) ^ 2 := by
    rw [Finset.card_product, hU, sq]
  rw [← hprod_card]
  symm
  refine Finset.card_bij (fun (ab : ZMod p × ZMod p) _ ↦ (ab.1, ab.2, -(ab.1 * ab.2)⁻¹)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hab
    rw [Finset.mem_product] at hab
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp hab.1).1
    have hb0 : b ≠ 0 := (Finset.mem_erase.mp hab.2).1
    have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    calc a * b * -(a * b)⁻¹ + 1 = -((a * b) * (a * b)⁻¹) + 1 := by ring
      _ = 0 := by rw [mul_inv_cancel₀ hab0, neg_add_cancel]
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hEq
    dsimp only at hEq
    exact Prod.ext (Prod.mk.inj hEq).1 (Prod.mk.inj (Prod.mk.inj hEq).2).1
  · rintro ⟨a, b, c⟩ ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    have ha0 : a ≠ 0 := fun h0 ↦ by simp [h0] at ht
    have hb0 : b ≠ 0 := fun h0 ↦ by simp [h0] at ht
    have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
    refine ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ _⟩,
      Finset.mem_erase.mpr ⟨hb0, Finset.mem_univ _⟩⟩, Prod.ext rfl (Prod.ext rfl ?_)⟩
    have hEq : (a * b) * c = -1 := eq_neg_of_add_eq_zero_left ht
    calc -(a * b)⁻¹ = (a * b)⁻¹ * (-1) := by ring
      _ = (a * b)⁻¹ * ((a * b) * c) := by rw [hEq]
      _ = c := inv_mul_cancel_left₀ hab0 c

/-- At $p = 5$ ($5 \equiv 2 \pmod{3}$), the unrestricted triple set
$\{(a, b, c) \in (\mathbb{Z}/5\mathbb{Z})^3 \mid a b c + 1 = 0\}$ has cardinality $16$. -/
theorem card_mul_mul_add_one_eq_zero_triples_five :
    ((Finset.univ : Finset (ZMod 5 × ZMod 5 × ZMod 5)).filter
      fun t ↦ t.1 * t.2.1 * t.2.2 + 1 = 0).card = 16 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [card_mul_mul_add_one_eq_zero_triples]
  norm_num

/-- At $p = 5$ ($5 \equiv 2 \pmod{3}$), the unrestricted count $16$ of solutions to
$a b c + 1 = 0$ in $(\mathbb{Z}/5\mathbb{Z})^3$ does not equal $(5 - 2)(5 - 3) = 6$, confirming
that pairwise distinctness of $a, b, c$ is essential. -/
theorem card_mul_mul_add_one_eq_zero_triples_five_ne :
    ((Finset.univ : Finset (ZMod 5 × ZMod 5 × ZMod 5)).filter
      fun t ↦ t.1 * t.2.1 * t.2.2 + 1 = 0).card ≠ (5 - 2) * (5 - 3) := by
  rw [card_mul_mul_add_one_eq_zero_triples_five]
  norm_num

/-- At $p = 7$ ($7 \equiv 1 \pmod{3}$), the unrestricted triple set
$\{(a, b, c) \in (\mathbb{Z}/7\mathbb{Z})^3 \mid a b c + 1 = 0\}$ has cardinality $36$. -/
theorem card_mul_mul_add_one_eq_zero_triples_seven :
    ((Finset.univ : Finset (ZMod 7 × ZMod 7 × ZMod 7)).filter
      fun t ↦ t.1 * t.2.1 * t.2.2 + 1 = 0).card = 36 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  rw [card_mul_mul_add_one_eq_zero_triples]
  norm_num

/-- At $p = 7$ ($7 \equiv 1 \pmod{3}$), the unrestricted count $36$ of solutions to
$a b c + 1 = 0$ in $(\mathbb{Z}/7\mathbb{Z})^3$ does not equal $(7 - 2)(7 - 3) + 4 = 24$,
confirming that pairwise distinctness of $a, b, c$ is essential. -/
theorem card_mul_mul_add_one_eq_zero_triples_seven_ne :
    ((Finset.univ : Finset (ZMod 7 × ZMod 7 × ZMod 7)).filter
      fun t ↦ t.1 * t.2.1 * t.2.2 + 1 = 0).card ≠ (7 - 2) * (7 - 3) + 4 := by
  rw [card_mul_mul_add_one_eq_zero_triples_seven]
  norm_num

/-- Equivalence between ordered distinct nonzero $3$-tuples with $\prod_i a_i + 1 = 0$ and
pairwise-distinct triples $(a, b, c) \in (\mathbb{Z}/p\mathbb{Z})^3$ satisfying
$a b c + 1 = 0$. -/
theorem card_distinctNonzeroTuples_three_prod_add_one_eq_zero_eq_triples {p : ℕ}
    [Fact p.Prime] :
    ((distinctNonzeroTuples (ZMod p) 3).filter fun a ↦ ∏ i, a i + 1 = 0).card =
      ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter fun t ↦
        t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧ t.1 * t.2.1 * t.2.2 + 1 = 0).card := by
  refine Finset.card_bij (fun a _ ↦ (a 0, a 1, a 2)) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, mem_distinctNonzeroTuples, Fin.prod_univ_three] at ha
    obtain ⟨⟨_, hainj⟩, hprod⟩ := ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨fun h ↦ absurd (hainj h) (by decide),
        fun h ↦ absurd (hainj h) (by decide),
        fun h ↦ absurd (hainj h) (by decide), hprod⟩⟩
  · intro a₁ _ a₂ _ hEq
    ext i
    fin_cases i
    · exact congrArg Prod.fst hEq
    · exact congrArg (Prod.fst ∘ Prod.snd) hEq
    · exact congrArg (Prod.snd ∘ Prod.snd) hEq
  · rintro ⟨x, y, z⟩ ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨hxy, hyz, hxz, hprod⟩ := ht
    have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hprod
    have hy0 : y ≠ 0 := fun h0 ↦ by simp [h0] at hprod
    have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hprod
    refine ⟨![x, y, z], Finset.mem_filter.mpr ⟨mem_distinctNonzeroTuples.mpr ⟨?_, ?_⟩, ?_⟩, rfl⟩
    · intro i
      fin_cases i <;> assumption
    · intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hxy hij).elim
      · exact (hxz hij).elim
      · exact (hxy hij.symm).elim
      · rfl
      · exact (hyz hij).elim
      · exact (hxz hij.symm).elim
      · exact (hyz hij.symm).elim
      · rfl
    · simpa [Fin.prod_univ_three] using hprod

private lemma card_pairwise_ne_triples_add_eq {p : ℕ} [Fact p.Prime] :
    ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter fun t ↦
        t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧ t.1 * t.2.1 * t.2.2 + 1 = 0).card +
      3 * (p - 1) =
    (p - 1) ^ 2 + 2 * (Finset.univ.filter fun a : ZMod p ↦ a ^ 3 + 1 = 0).card := by
  set S := (Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
    fun t ↦ t.1 * t.2.1 * t.2.2 + 1 = 0
  set A₁₂ := S.filter fun t ↦ t.1 = t.2.1
  set A₂₃ := S.filter fun t ↦ t.2.1 = t.2.2
  set A₁₃ := S.filter fun t ↦ t.1 = t.2.2
  set D := S.filter fun t ↦ t.1 = t.2.1 ∧ t.2.1 = t.2.2
  set U := Finset.univ.erase (0 : ZMod p)
  have hU : U.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card p]
  have hA₁₂ : A₁₂.card = p - 1 := by
    rw [← hU]
    symm
    refine Finset.card_bij (fun a _ ↦ (a, a, -(a ^ 2)⁻¹)) ?_ ?_ ?_
    · intro a ha
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha0
      simp only [A₁₂, S, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      calc a * a * -(a ^ 2)⁻¹ + 1 = -(a ^ 2 * (a ^ 2)⁻¹) + 1 := by ring
        _ = 0 := by simp [mul_inv_cancel₀ ha2]
    · intro a₁ _ a₂ _ hEq
      exact congrArg Prod.fst hEq
    · rintro ⟨a, b, c⟩ ht
      simp only [A₁₂, S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      obtain ⟨hprod, rfl⟩ := ht
      have ha0 : a ≠ 0 := fun h0 ↦ by simp [h0] at hprod
      have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha0
      refine ⟨a, Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ _⟩, Prod.ext rfl (Prod.ext rfl ?_)⟩
      have hEq : a ^ 2 * c = -1 := by
        rw [sq]
        exact eq_neg_of_add_eq_zero_left hprod
      calc -(a ^ 2)⁻¹ = (a ^ 2)⁻¹ * (-1) := by ring
        _ = (a ^ 2)⁻¹ * (a ^ 2 * c) := by rw [hEq]
        _ = c := inv_mul_cancel_left₀ ha2 c
  have hA₂₃ : A₂₃.card = p - 1 := by
    rw [← hU]
    symm
    refine Finset.card_bij (fun b _ ↦ (-(b ^ 2)⁻¹, b, b)) ?_ ?_ ?_
    · intro b hb
      have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
      have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb0
      simp only [A₂₃, S, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      calc -(b ^ 2)⁻¹ * b * b + 1 = -((b ^ 2)⁻¹ * b ^ 2) + 1 := by ring
        _ = 0 := by simp [inv_mul_cancel₀ hb2]
    · intro b₁ _ b₂ _ hEq
      exact congrArg (Prod.fst ∘ Prod.snd) hEq
    · rintro ⟨a, b, c⟩ ht
      simp only [A₂₃, S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      obtain ⟨hprod, hbc⟩ := ht
      subst hbc
      have hb0 : b ≠ 0 := fun h0 ↦ by simp [h0] at hprod
      have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb0
      refine ⟨b, Finset.mem_erase.mpr ⟨hb0, Finset.mem_univ _⟩, Prod.ext ?_ rfl⟩
      have hEq : a * b ^ 2 = -1 := by
        have h1 : a * b * b = -1 := eq_neg_of_add_eq_zero_left hprod
        linear_combination h1
      calc -(b ^ 2)⁻¹ = (-1) * (b ^ 2)⁻¹ := by ring
        _ = (a * b ^ 2) * (b ^ 2)⁻¹ := by rw [hEq]
        _ = a := mul_inv_cancel_right₀ hb2 a
  have hA₁₃ : A₁₃.card = p - 1 := by
    rw [← hU]
    symm
    refine Finset.card_bij (fun a _ ↦ (a, -(a ^ 2)⁻¹, a)) ?_ ?_ ?_
    · intro a ha
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha0
      simp only [A₁₃, S, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      calc a * -(a ^ 2)⁻¹ * a + 1 = -(a ^ 2 * (a ^ 2)⁻¹) + 1 := by ring
        _ = 0 := by simp [mul_inv_cancel₀ ha2]
    · intro a₁ _ a₂ _ hEq
      exact congrArg Prod.fst hEq
    · rintro ⟨a, b, c⟩ ht
      simp only [A₁₃, S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      obtain ⟨hprod, hac⟩ := ht
      subst hac
      have ha0 : a ≠ 0 := fun h0 ↦ by simp [h0] at hprod
      have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha0
      refine ⟨a, Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ _⟩, Prod.ext rfl (Prod.ext ?_ rfl)⟩
      have hEq : a ^ 2 * b = -1 := by
        have h1 : a * b * a = -1 := eq_neg_of_add_eq_zero_left hprod
        linear_combination h1
      calc -(a ^ 2)⁻¹ = (a ^ 2)⁻¹ * (-1) := by ring
        _ = (a ^ 2)⁻¹ * (a ^ 2 * b) := by rw [hEq]
        _ = b := inv_mul_cancel_left₀ ha2 b
  have hD : D.card = (Finset.univ.filter fun a : ZMod p ↦ a ^ 3 + 1 = 0).card := by
    refine Finset.card_bij (fun t _ ↦ t.1) ?_ ?_ ?_
    · rintro ⟨a, b, c⟩ ht
      simp only [D, S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      obtain ⟨hprod, rfl, rfl⟩ := ht
      simp [pow_three, ← mul_assoc, hprod]
    · rintro ⟨a₁, b₁, c₁⟩ h₁ ⟨a₂, b₂, c₂⟩ h₂ hEq
      simp only [D, S, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      obtain ⟨_, rfl, rfl⟩ := h₁
      obtain ⟨_, rfl, rfl⟩ := h₂
      exact Prod.ext hEq (Prod.ext hEq hEq)
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine ⟨(a, a, a), ?_, rfl⟩
      simp only [D, S, Finset.mem_filter, Finset.mem_univ, true_and, and_self, and_true]
      simpa [pow_three, ← mul_assoc] using ha
  have hinter₁ : A₁₂ ∩ A₂₃ = D := by
    ext t
    simp [A₁₂, A₂₃, D, S]
    tauto
  have hinter₂ : (A₁₂ ∪ A₂₃) ∩ A₁₃ = D := by
    ext ⟨a, b, c⟩
    simp only [A₁₂, A₂₃, A₁₃, D, S, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hp, hab⟩ | ⟨hp, hbc⟩, _, hac⟩
      · exact ⟨hp, hab, hab.symm.trans hac⟩
      · exact ⟨hp, hac.trans hbc.symm, hbc⟩
    · rintro ⟨hp, rfl, rfl⟩
      exact ⟨Or.inl ⟨hp, rfl⟩, hp, rfl⟩
  have hunion₁ := Finset.card_union_add_card_inter A₁₂ A₂₃
  have hunion₂ := Finset.card_union_add_card_inter (A₁₂ ∪ A₂₃) A₁₃
  rw [hinter₁, hA₁₂, hA₂₃, hD] at hunion₁
  rw [hinter₂, hA₁₃, hD] at hunion₂
  have hsub : A₁₂ ∪ A₂₃ ∪ A₁₃ ⊆ S :=
    Finset.union_subset (Finset.union_subset (Finset.filter_subset _ S)
      (Finset.filter_subset _ S)) (Finset.filter_subset _ S)
  have hsdiff_eq : S \ (A₁₂ ∪ A₂₃ ∪ A₁₃) =
      (Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter fun t ↦
        t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧ t.1 * t.2.1 * t.2.2 + 1 = 0 := by
    ext ⟨a, b, c⟩
    simp only [A₁₂, A₂₃, A₁₃, S, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    tauto
  have hpart := Finset.card_sdiff_add_card_eq_card hsub
  rw [hsdiff_eq, card_mul_mul_add_one_eq_zero_triples] at hpart
  omega

private lemma card_cube_add_one_eq_zero_of_mod_three_eq_two {p : ℕ} [hp : Fact p.Prime]
    (hp3 : p % 3 = 2) :
    (Finset.univ.filter fun a : ZMod p ↦ a ^ 3 + 1 = 0).card = 1 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hpow (x : ZMod p) : x ^ (2 * p - 1) = x := by
    by_cases hx : x = 0
    · subst hx
      exact zero_pow (by omega)
    · rw [show 2 * p - 1 = (p - 1) + p by omega, pow_add, ZMod.pow_card_sub_one_eq_one hx,
        ZMod.pow_card, one_mul]
  have hset : (Finset.univ.filter fun a : ZMod p ↦ a ^ 3 + 1 = 0) = {-1} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ha ↦ ?_, fun ha ↦ by rw [ha]; ring⟩
    have ha3 : a ^ 3 = (-1) ^ 3 := by linear_combination ha
    calc a = a ^ (2 * p - 1) := (hpow a).symm
      _ = (a ^ 3) ^ ((2 * p - 1) / 3) := by
          rw [← pow_mul, show 3 * ((2 * p - 1) / 3) = 2 * p - 1 by omega]
      _ = ((-1) ^ 3) ^ ((2 * p - 1) / 3) := by rw [ha3]
      _ = (-1 : ZMod p) ^ (2 * p - 1) := by
          rw [← pow_mul, show 3 * ((2 * p - 1) / 3) = 2 * p - 1 by omega]
      _ = -1 := hpow (-1)
  rw [hset, Finset.card_singleton]

private lemma card_cube_add_one_eq_zero_of_mod_three_eq_one {p : ℕ} [hp : Fact p.Prime]
    (hp3 : p % 3 = 1) :
    (Finset.univ.filter fun a : ZMod p ↦ a ^ 3 + 1 = 0).card = 3 := by
  have hp7 : 7 ≤ p := seven_le_of_prime_of_mod_three_eq_one' hp.out hp3
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_g : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units p]
  let d : ℕ := (p - 1) / 3
  have hd_pos : 0 < d := by omega
  have hd_lt : d < orderOf g := by rw [hord_g]; omega
  let ζu : (ZMod p)ˣ := g ^ d
  have hζu_ne_one : ζu ≠ 1 := pow_ne_one_of_lt_orderOf hd_pos.ne' hd_lt
  have hζu_cube : ζu ^ 3 = 1 := by
    change (g ^ d) ^ 3 = 1
    rw [← pow_mul, show d * 3 = p - 1 by omega, ← hord_g, pow_orderOf_eq_one]
  set ζ : ZMod p := (ζu : ZMod p)
  have hζ_ne_zero : ζ ≠ 0 := ζu.ne_zero
  have hζ_ne_one : ζ ≠ 1 := fun h1 ↦ hζu_ne_one (Units.ext h1)
  have hζ_cube : ζ ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hζu_cube, Units.val_one]
  have hζ_sub : ζ ^ 3 - 1 = 0 := sub_eq_zero.mpr hζ_cube
  have hζ_sum : 1 + ζ + ζ ^ 2 = 0 := by
    have hne : ζ - 1 ≠ 0 := sub_ne_zero.mpr hζ_ne_one
    have hmul : (ζ - 1) * (1 + ζ + ζ ^ 2) = 0 := by linear_combination hζ_sub
    exact (mul_eq_zero.mp hmul).resolve_left hne
  have hset : (Finset.univ.filter fun a : ZMod p ↦ a ^ 3 + 1 = 0) = {-1, -ζ, -(ζ ^ 2)} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    have hfac : (a + 1) * (a + ζ) * (a + ζ ^ 2) = a ^ 3 + 1 := by
      linear_combination (a ^ 2 + ζ * a) * hζ_sum + hζ_sub
    rw [← hfac, mul_eq_zero, mul_eq_zero, add_eq_zero_iff_eq_neg, add_eq_zero_iff_eq_neg,
      add_eq_zero_iff_eq_neg, or_assoc]
  have hne12 : (-1 : ZMod p) ≠ -ζ := fun h ↦ hζ_ne_one (neg_inj.mp h).symm
  have hne13 : (-1 : ZMod p) ≠ -(ζ ^ 2) := by
    intro h
    have hsq : ζ ^ 2 = 1 := (neg_inj.mp h).symm
    apply hζ_ne_one
    calc ζ = ζ * 1 := (mul_one ζ).symm
      _ = ζ * ζ ^ 2 := by rw [hsq]
      _ = ζ ^ 3 := by ring
      _ = 1 := hζ_cube
  have hne23 : -ζ ≠ -(ζ ^ 2) := by
    intro h
    exact hζ_ne_one (mul_left_cancel₀ hζ_ne_zero (by linear_combination -(neg_inj.mp h)))
  rw [hset, Finset.card_insert_of_notMem (by simp [hne12, hne13]),
    Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]

/-- For a prime $p \equiv 1 \pmod{3}$, the number of pairwise-distinct triples
$(a, b, c) \in (\mathbb{Z}/p\mathbb{Z})^3$ satisfying $a b c + 1 = 0$ equals
$(p - 2)(p - 3) + 4$. -/
theorem card_pairwise_ne_mul_mul_add_one_eq_zero_triples_of_mod_three_eq_one {p : ℕ}
    [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter fun t ↦
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧ t.1 * t.2.1 * t.2.2 + 1 = 0).card =
        (p - 2) * (p - 3) + 4 := by
  have hp7 : 7 ≤ p := seven_le_of_prime_of_mod_three_eq_one' hp.out hp3
  have h := card_pairwise_ne_triples_add_eq (p := p)
  rw [card_cube_add_one_eq_zero_of_mod_three_eq_one hp3] at h
  have hid : ((p - 2) * (p - 3) + 4) + 3 * (p - 1) = (p - 1) ^ 2 + 2 * 3 := by
    zify [show 3 ≤ p by omega, show 2 ≤ p by omega, show 1 ≤ p by omega]
    ring
  omega

/-- For a prime $p \equiv 2 \pmod{3}$, the number of pairwise-distinct triples
$(a, b, c) \in (\mathbb{Z}/p\mathbb{Z})^3$ satisfying $a b c + 1 = 0$ equals
$(p - 2)(p - 3)$. -/
theorem card_pairwise_ne_mul_mul_add_one_eq_zero_triples_of_mod_three_eq_two {p : ℕ}
    [hp : Fact p.Prime] (hp3 : p % 3 = 2) :
    ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter fun t ↦
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧ t.1 * t.2.1 * t.2.2 + 1 = 0).card =
        (p - 2) * (p - 3) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have h := card_pairwise_ne_triples_add_eq (p := p)
  rw [card_cube_add_one_eq_zero_of_mod_three_eq_two hp3] at h
  rcases eq_or_lt_of_le hp2 with rfl | hp3_le
  · omega
  · have hid : (p - 2) * (p - 3) + 3 * (p - 1) = (p - 1) ^ 2 + 2 * 1 := by
      zify [show 3 ≤ p by omega, show 2 ≤ p by omega, show 1 ≤ p by omega]
      ring
    omega

/-- Unified formula for the number of pairwise-distinct triples
$(a, b, c) \in (\mathbb{Z}/p\mathbb{Z})^3$ satisfying $a b c + 1 = 0$ for any prime $p \neq 3$. -/
theorem card_pairwise_ne_mul_mul_add_one_eq_zero_triples {p : ℕ} [hp : Fact p.Prime]
    (hp3 : p ≠ 3) :
    ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter fun t ↦
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧ t.1 * t.2.1 * t.2.2 + 1 = 0).card =
        if p % 3 = 1 then (p - 2) * (p - 3) + 4 else (p - 2) * (p - 3) := by
  have hmod0 : p % 3 ≠ 0 := by
    intro hm0
    rcases (Nat.dvd_prime hp.out).mp (Nat.dvd_of_mod_eq_zero hm0) with h1 | h3
    · exact absurd h1 (by decide)
    · exact hp3 h3.symm
  rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with hm1 | hm2
  · rw [card_pairwise_ne_mul_mul_add_one_eq_zero_triples_of_mod_three_eq_one hm1,
      ite_eq_left_iff.mpr fun h ↦ (h hm1).elim]
  · rw [card_pairwise_ne_mul_mul_add_one_eq_zero_triples_of_mod_three_eq_two hm2,
      ite_eq_right_iff.mpr fun h ↦ by omega]

/-- For a prime $p \equiv 1 \pmod{3}$, there are $(p - 2)(p - 3) + 4$ ordered distinct nonzero
$3$-tuples in $\mathbb{Z}/p\mathbb{Z}$ satisfying $\prod_i a_i + 1 = 0$. -/
theorem card_distinctNonzeroTuples_three_prod_add_one_eq_zero_of_mod_three_eq_one {p : ℕ}
    [Fact p.Prime] (hp3 : p % 3 = 1) :
    ((distinctNonzeroTuples (ZMod p) 3).filter fun a ↦ ∏ i, a i + 1 = 0).card =
      (p - 2) * (p - 3) + 4 := by
  rw [card_distinctNonzeroTuples_three_prod_add_one_eq_zero_eq_triples,
    card_pairwise_ne_mul_mul_add_one_eq_zero_triples_of_mod_three_eq_one hp3]

/-- For a prime $p \equiv 2 \pmod{3}$, there are $(p - 2)(p - 3)$ ordered distinct nonzero
$3$-tuples in $\mathbb{Z}/p\mathbb{Z}$ satisfying $\prod_i a_i + 1 = 0$. -/
theorem card_distinctNonzeroTuples_three_prod_add_one_eq_zero_of_mod_three_eq_two {p : ℕ}
    [Fact p.Prime] (hp3 : p % 3 = 2) :
    ((distinctNonzeroTuples (ZMod p) 3).filter fun a ↦ ∏ i, a i + 1 = 0).card =
      (p - 2) * (p - 3) := by
  rw [card_distinctNonzeroTuples_three_prod_add_one_eq_zero_eq_triples,
    card_pairwise_ne_mul_mul_add_one_eq_zero_triples_of_mod_three_eq_two hp3]

/-- Unified count of ordered distinct nonzero $3$-tuples in $\mathbb{Z}/p\mathbb{Z}$ satisfying
$\prod_i a_i + 1 = 0$ for any prime $p \neq 3$. -/
theorem card_distinctNonzeroTuples_three_prod_add_one_eq_zero {p : ℕ} [Fact p.Prime]
    (hp3 : p ≠ 3) :
    ((distinctNonzeroTuples (ZMod p) 3).filter fun a ↦ ∏ i, a i + 1 = 0).card =
      if p % 3 = 1 then (p - 2) * (p - 3) + 4 else (p - 2) * (p - 3) := by
  rw [card_distinctNonzeroTuples_three_prod_add_one_eq_zero_eq_triples,
    card_pairwise_ne_mul_mul_add_one_eq_zero_triples hp3]

end CubicProductTriples

/-! ### 3. Triple quadratic-character sum, divisibility guards, and exact formula for $N_3(p)$ -/

section CountingThreeDiophantineTriples

private lemma sum_distinctNonzeroTuples_three_quadraticChar_eq {p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) :
    ∑ a ∈ distinctNonzeroTuples (ZMod p) 3, quadraticChar (ZMod p) (∏ i, a i + 1) =
      -(((p : ℤ) - 1) * ((p : ℤ) - 4)) +
        2 * ∑ c ∈ Finset.univ.erase (0 : ZMod p), quadraticChar (ZMod p) (c ^ 3 + 1) := by
  have hp_ge2 : 2 ≤ p := hp.out.two_le
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  have h2ne : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero hchar
  set U := Finset.univ.erase (0 : ZMod p)
  let B : ZMod p → Finset (ZMod p) := fun c ↦ U.erase c
  let A : (Σ _ : ZMod p, ZMod p) → Finset (ZMod p) := fun cb ↦ (U.erase cb.1).erase cb.2
  have hbij : ∑ a ∈ distinctNonzeroTuples (ZMod p) 3, quadraticChar (ZMod p) (∏ i, a i + 1) =
      ∑ c ∈ U, ∑ b ∈ B c, ∑ x ∈ A ⟨c, b⟩, quadraticChar (ZMod p) ((b * c) * x + 1) := by
    rw [Finset.sum_sigma' U B
        (fun c b ↦ ∑ x ∈ A ⟨c, b⟩, quadraticChar (ZMod p) ((b * c) * x + 1)),
      Finset.sum_sigma' (U.sigma B) A
        (fun cb x ↦ quadraticChar (ZMod p) ((cb.2 * cb.1) * x + 1))]
    refine Finset.sum_bij (fun a _ ↦ ⟨⟨a 2, a 1⟩, a 0⟩) ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨ha0, hainj⟩ := mem_distinctNonzeroTuples.mp ha
      have h21 : a 1 ≠ a 2 := fun h ↦ absurd (hainj h) (by decide)
      have h02 : a 0 ≠ a 2 := fun h ↦ absurd (hainj h) (by decide)
      have h01 : a 0 ≠ a 1 := fun h ↦ absurd (hainj h) (by decide)
      simp only [U, B, A, Finset.mem_sigma, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨⟨ha0 2, h21, ha0 1⟩, h01, h02, ha0 0⟩
    · intro a₁ _ a₂ _ hEq
      have h0 : a₁ 0 = a₂ 0 := eq_of_heq (Sigma.ext_iff.mp hEq).2
      have hcb : (⟨a₁ 2, a₁ 1⟩ : Σ _ : ZMod p, ZMod p) = ⟨a₂ 2, a₂ 1⟩ := congrArg Sigma.fst hEq
      have h2 : a₁ 2 = a₂ 2 := congrArg Sigma.fst hcb
      have h1 : a₁ 1 = a₂ 1 := eq_of_heq (Sigma.ext_iff.mp hcb).2
      ext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    · rintro ⟨⟨c, b⟩, x⟩ hmem
      simp only [U, B, A, Finset.mem_sigma, Finset.mem_erase, Finset.mem_univ, and_true] at hmem
      obtain ⟨⟨hc0, hbc, hb0⟩, hxb, hxc, hx0⟩ := hmem
      refine ⟨![x, b, c], mem_distinctNonzeroTuples.mpr ⟨?_, ?_⟩, rfl⟩
      · intro i
        fin_cases i <;> assumption
      · intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · exact (hxb hij).elim
        · exact (hxc hij).elim
        · exact (hxb hij.symm).elim
        · rfl
        · exact (hbc hij).elim
        · exact (hxc hij.symm).elim
        · exact (hbc hij.symm).elim
        · rfl
    · intro a _
      rw [Fin.prod_univ_three]
      exact congrArg (quadraticChar (ZMod p)) (by ring)
  rw [hbij]
  have hinner (c : ZMod p) (hc : c ∈ U) (b : ZMod p) (hb : b ∈ B c) :
      ∑ x ∈ A ⟨c, b⟩, quadraticChar (ZMod p) ((b * c) * x + 1) =
        -(1 + quadraticChar (ZMod p) (b ^ 2 * c + 1) +
          quadraticChar (ZMod p) (b * c ^ 2 + 1)) := by
    have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
    have hb0 : b ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
    have h1 := Finset.add_sum_erase (U.erase c)
      (fun x ↦ quadraticChar (ZMod p) ((b * c) * x + 1)) hb
    have h2 := Finset.add_sum_erase U
      (fun x ↦ quadraticChar (ZMod p) ((b * c) * x + 1)) hc
    have h3 := Finset.add_sum_erase Finset.univ
      (fun x ↦ quadraticChar (ZMod p) ((b * c) * x + 1)) (Finset.mem_univ (0 : ZMod p))
    rw [sum_quadraticChar_linear hchar (mul_ne_zero hb0 hc0) 1] at h3
    simp only [mul_zero, zero_add, MulChar.map_one] at h3
    have hb2c : (b * c) * b + 1 = b ^ 2 * c + 1 := by ring
    have hbc2 : (b * c) * c + 1 = b * c ^ 2 + 1 := by ring
    dsimp only [A]
    rw [hb2c] at h1
    rw [hbc2] at h2
    linarith
  have hmid (c : ZMod p) (hc : c ∈ U) :
      ∑ b ∈ B c, ∑ x ∈ A ⟨c, b⟩, quadraticChar (ZMod p) ((b * c) * x + 1) =
        -((p : ℤ) - 4) + quadraticChar (ZMod p) c + 2 * quadraticChar (ZMod p) (c ^ 3 + 1) := by
    have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
    rw [Finset.sum_congr rfl fun b hb ↦ hinner c hc b hb]
    simp_rw [neg_add_rev, Finset.sum_add_distrib]
    have hB_card : ((B c).card : ℤ) = (p : ℤ) - 2 := by
      have hcard : (B c).card = p - 2 := by
        rw [Finset.card_erase_of_mem hc, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, ZMod.card p]
        omega
      rw [hcard]
      omega
    have hsum1 : ∑ b ∈ B c, (1 : ℤ) = (p : ℤ) - 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, hB_card]
      ring
    have hsum_quad : ∑ b ∈ B c, quadraticChar (ZMod p) (b ^ 2 * c + 1) =
        -quadraticChar (ZMod p) c - 1 - quadraticChar (ZMod p) (c ^ 3 + 1) := by
      have hq1 := Finset.add_sum_erase U
        (fun b ↦ quadraticChar (ZMod p) (b ^ 2 * c + 1)) hc
      have hq2 := Finset.add_sum_erase Finset.univ
        (fun b ↦ quadraticChar (ZMod p) (b ^ 2 * c + 1)) (Finset.mem_univ (0 : ZMod p))
      have htot : ∑ b : ZMod p, quadraticChar (ZMod p) (b ^ 2 * c + 1) =
          -quadraticChar (ZMod p) c := by
        have hrew : (fun b : ZMod p ↦ quadraticChar (ZMod p) (b ^ 2 * c + 1)) =
            fun b : ZMod p ↦ quadraticChar (ZMod p) (c * b ^ 2 + 0 * b + 1) := by
          ext b; congr 1; ring
        rw [hrew, sum_quadraticChar_quadratic hchar hc0 0 1]
        have hdisc : (0 : ZMod p) ^ 2 - 4 * c * 1 ≠ 0 := by
          rw [show (0 : ZMod p) ^ 2 - 4 * c * 1 = -(2 * 2 * c) by ring, neg_ne_zero]
          exact mul_ne_zero (mul_ne_zero h2ne h2ne) hc0
        exact ite_eq_right_iff.mpr fun h ↦ (hdisc h).elim
      rw [htot] at hq2
      simp only [zero_pow two_ne_zero, zero_mul, zero_add, MulChar.map_one] at hq2
      have hc3 : c ^ 2 * c + 1 = c ^ 3 + 1 := by ring
      dsimp only [B]
      rw [hc3] at hq1
      linarith
    have hsum_lin : ∑ b ∈ B c, quadraticChar (ZMod p) (b * c ^ 2 + 1) =
        -1 - quadraticChar (ZMod p) (c ^ 3 + 1) := by
      have hl1 := Finset.add_sum_erase U
        (fun b ↦ quadraticChar (ZMod p) (b * c ^ 2 + 1)) hc
      have hl2 := Finset.add_sum_erase Finset.univ
        (fun b ↦ quadraticChar (ZMod p) (b * c ^ 2 + 1)) (Finset.mem_univ (0 : ZMod p))
      have htot : ∑ b : ZMod p, quadraticChar (ZMod p) (b * c ^ 2 + 1) = 0 := by
        have hrew : (fun b : ZMod p ↦ quadraticChar (ZMod p) (b * c ^ 2 + 1)) =
            fun b : ZMod p ↦ quadraticChar (ZMod p) (c ^ 2 * b + 1) := by
          ext b; congr 1; ring
        rw [hrew, sum_quadraticChar_linear hchar (pow_ne_zero 2 hc0) 1]
      rw [htot] at hl2
      simp only [zero_mul, zero_add, MulChar.map_one] at hl2
      have hc3 : c * c ^ 2 + 1 = c ^ 3 + 1 := by ring
      dsimp only [B]
      rw [hc3] at hl1
      linarith
    simp_rw [Finset.sum_neg_distrib]
    rw [hsum_lin, hsum_quad, hsum1]
    ring
  rw [Finset.sum_congr rfl fun c hc ↦ hmid c hc]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hU_card : (U.card : ℤ) = (p : ℤ) - 1 := by
    have hcard : U.card = p - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card p]
    rw [hcard]
    omega
  have hsum_const : ∑ c ∈ U, -((p : ℤ) - 4) = -(((p : ℤ) - 1) * ((p : ℤ) - 4)) := by
    rw [Finset.sum_const, nsmul_eq_mul, hU_card]
    ring
  have hsum_char : ∑ c ∈ U, quadraticChar (ZMod p) c = 0 := by
    have h0 := Finset.add_sum_erase Finset.univ (quadraticChar (ZMod p))
      (Finset.mem_univ (0 : ZMod p))
    rw [quadraticChar_sum_zero hchar, MulChar.map_zero, zero_add] at h0
    exact h0
  rw [hsum_const, hsum_char, add_zero]

/-- For a prime $p \equiv 1 \pmod{3}$ with $p = a^2 + 3 b^2$, $a \equiv 2 \pmod{3}$, and $b > 0$,
the triple quadratic-character sum over ordered distinct nonzero triples equals
$-(p - 2)(p - 3) + 4 a$. -/
theorem sum_distinctNonzeroTuples_three_quadraticChar_of_mod_three_eq_one {p : ℕ}
    [hp : Fact p.Prime] (hp3 : p % 3 = 1) {a b : ℤ} (ha : a % 3 = 2) (hb : 0 < b)
    (hpab : (p : ℤ) = a ^ 2 + 3 * b ^ 2) :
    ∑ x ∈ distinctNonzeroTuples (ZMod p) 3, quadraticChar (ZMod p) (∏ i, x i + 1) =
      -(((p : ℤ) - 2) * ((p : ℤ) - 3)) + 4 * a := by
  have hp7 : 7 ≤ p := seven_le_of_prime_of_mod_three_eq_one' hp.out hp3
  rw [sum_distinctNonzeroTuples_three_quadraticChar_eq (by omega),
    sum_erase_zero_quadraticChar_cube_add_one_of_mod_three_eq_one hp3 ha hb hpab]
  ring

/-- For an odd prime $p \equiv 2 \pmod{3}$, the triple quadratic-character sum over ordered
distinct nonzero triples equals $-(p - 2)(p - 3)$. -/
theorem sum_distinctNonzeroTuples_three_quadraticChar_of_mod_three_eq_two {p : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p % 3 = 2) :
    ∑ x ∈ distinctNonzeroTuples (ZMod p) 3, quadraticChar (ZMod p) (∏ i, x i + 1) =
      -(((p : ℤ) - 2) * ((p : ℤ) - 3)) := by
  rw [sum_distinctNonzeroTuples_three_quadraticChar_eq hp2,
    sum_erase_zero_quadraticChar_cube_add_one_of_mod_three_eq_two hp2 hp3]
  ring

/-- Exact-divisibility guard: whenever $a \equiv 2 \pmod{3}$ in $\mathbb{Z}$, $3$ divides
$a + 1$. -/
theorem three_dvd_add_one_of_mod_three_eq_two {a : ℤ} (ha : a % 3 = 2) : 3 ∣ a + 1 := by
  omega

private lemma nat_descFactorial_three (n : ℕ) :
    n.descFactorial 3 = n * (n - 1) * (n - 2) := by
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_zero]
  simp only [Nat.sub_zero]
  ring

/-- Exact-divisibility guard: for every odd natural number $p$, $2$ divides $\binom{p - 1}{3}$. -/
theorem two_dvd_choose_three_pred_of_odd {p : ℕ} (hp : p % 2 = 1) : 2 ∣ (p - 1).choose 3 := by
  have hdesc : 6 * (p - 1).choose 3 = (p - 1) * (p - 2) * (p - 3) := by
    have h := (Nat.descFactorial_eq_factorial_mul_choose (p - 1) 3).symm
    rw [show Nat.factorial 3 = 6 by decide, nat_descFactorial_three] at h
    simpa [Nat.sub_sub] using h
  have hdvd8 : 8 ∣ (p - 1) * (p - 2) * (p - 3) := by
    by_cases hp3 : p < 3
    · have hp1 : p = 1 := by omega
      subst hp1
      exact ⟨0, by decide⟩
    · rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with hm1 | hm3
      · let k : ℕ := p / 4
        have hp_eq : p = 4 * k + 1 := by omega
        have hk : 1 ≤ k := by omega
        have h1 : p - 1 = 4 * k := by omega
        have h3 : p - 3 = 2 * (2 * k - 1) := by omega
        refine ⟨k * (p - 2) * (2 * k - 1), ?_⟩
        rw [h1, h3]
        ring
      · let k : ℕ := p / 4
        have hp_eq : p = 4 * k + 3 := by omega
        have h1 : p - 1 = 2 * (2 * k + 1) := by omega
        have h3 : p - 3 = 4 * k := by omega
        refine ⟨(2 * k + 1) * (p - 2) * k, ?_⟩
        rw [h1, h3]
        ring
  rcases hdvd8 with ⟨d, hd⟩
  rw [hd] at hdesc
  omega

private lemma twelve_mul_numKDiophantineKTuples_three_of_mod_three_eq_one {p : ℕ}
    [hp : Fact p.Prime] (hp3 : p % 3 = 1) {a b : ℤ} (ha : a % 3 = 2) (hb : 0 < b)
    (hpab : (p : ℤ) = a ^ 2 + 3 * b ^ 2) :
    12 * (numKDiophantineKTuples 3 p : ℤ) =
      6 * ((p - 1).choose 3 : ℤ) + 4 * (a + 1) := by
  have hp7 : 7 ≤ p := seven_le_of_prime_of_mod_three_eq_one' hp.out hp3
  have hmain := two_mul_factorial_mul_numKDiophantineKTuples_eq_add 3 p (by omega)
  rw [show Nat.factorial 3 = 6 by decide] at hmain
  rw [sum_distinctNonzeroTuples_three_quadraticChar_of_mod_three_eq_one hp3 ha hb hpab,
    card_distinctNonzeroTuples_three_prod_add_one_eq_zero_of_mod_three_eq_one hp3,
    Nat.descFactorial_eq_factorial_mul_choose, show Nat.factorial 3 = 6 by decide] at hmain
  have hcast : (((p - 2) * (p - 3) + 4 : ℕ) : ℤ) = ((p : ℤ) - 2) * ((p : ℤ) - 3) + 4 := by
    push_cast [show 2 ≤ p by omega, show 3 ≤ p by omega]
    rfl
  rw [hcast] at hmain
  push_cast at hmain
  linarith

/-- Closed-form integer formula for $N_3(p)$ when $p \equiv 1 \pmod{3}$: if $p = a^2 + 3 b^2$ with
$a \equiv 2 \pmod{3}$ and $b > 0$, then $N_3(p) = (a + 1) / 3 + \binom{p - 1}{3} / 2$. -/
theorem numKDiophantineKTuples_three_of_mod_three_eq_one_int {p : ℕ} [hp : Fact p.Prime]
    (hp3 : p % 3 = 1) {a b : ℤ} (ha : a % 3 = 2) (hb : 0 < b)
    (hpab : (p : ℤ) = a ^ 2 + 3 * b ^ 2) :
    (numKDiophantineKTuples 3 p : ℤ) = (a + 1) / 3 + ((p - 1).choose 3 : ℤ) / 2 := by
  have hp7 : 7 ≤ p := seven_le_of_prime_of_mod_three_eq_one' hp.out hp3
  have hp_odd : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have h12 := twelve_mul_numKDiophantineKTuples_three_of_mod_three_eq_one hp3 ha hb hpab
  obtain ⟨q, hq⟩ := three_dvd_add_one_of_mod_three_eq_two ha
  obtain ⟨m, hm⟩ := two_dvd_choose_three_pred_of_odd hp_odd
  rw [hm] at h12 ⊢
  omega

/-- Closed-form rational formula for $N_3(p)$ when $p \equiv 1 \pmod{3}$: if $p = a^2 + 3 b^2$ with
$a \equiv 2 \pmod{3}$ and $b > 0$, then $N_3(p) = (a + 1) / 3 + \binom{p - 1}{3} / 2$ in
$\mathbb{Q}$. -/
theorem numKDiophantineKTuples_three_of_mod_three_eq_one_rat {p : ℕ} [Fact p.Prime]
    (hp3 : p % 3 = 1) {a b : ℤ} (ha : a % 3 = 2) (hb : 0 < b)
    (hpab : (p : ℤ) = a ^ 2 + 3 * b ^ 2) :
    (numKDiophantineKTuples 3 p : ℚ) = ((a : ℚ) + 1) / 3 + ((p - 1).choose 3 : ℚ) / 2 := by
  have h12 := congrArg (Int.cast (R := ℚ))
    (twelve_mul_numKDiophantineKTuples_three_of_mod_three_eq_one hp3 ha hb hpab)
  push_cast at h12
  linarith

/-- Self-contained existential form of the $p \equiv 1 \pmod{3}$ formula for $N_3(p)$, combining
existence of the normalized Eisenstein decomposition $p = a^2 + 3 b^2$ ($a \equiv 2 \pmod{3}$,
$b > 0$) with the exact integer and rational evaluations of $N_3(p)$. -/
theorem exists_numKDiophantineKTuples_three_of_mod_three_eq_one {p : ℕ} [hp : Fact p.Prime]
    (hp3 : p % 3 = 1) :
    ∃ a b : ℤ, a % 3 = 2 ∧ 0 < b ∧ (p : ℤ) = a ^ 2 + 3 * b ^ 2 ∧
      (numKDiophantineKTuples 3 p : ℤ) = (a + 1) / 3 + ((p - 1).choose 3 : ℤ) / 2 ∧
      (numKDiophantineKTuples 3 p : ℚ) = ((a : ℚ) + 1) / 3 + ((p - 1).choose 3 : ℚ) / 2 := by
  obtain ⟨a, b, ha, hb, hpab⟩ := exists_sq_add_three_mul_sq hp.out hp3
  exact ⟨a, b, ha, hb, hpab,
    numKDiophantineKTuples_three_of_mod_three_eq_one_int hp3 ha hb hpab,
    numKDiophantineKTuples_three_of_mod_three_eq_one_rat hp3 ha hb hpab⟩

private lemma two_mul_numKDiophantineKTuples_three_of_mod_three_eq_two {p : ℕ}
    [Fact p.Prime] (hp3 : p % 3 = 2) :
    2 * numKDiophantineKTuples 3 p = (p - 1).choose 3 := by
  by_cases hp2 : p = 2
  · subst hp2
    have hzero : numKDiophantineKTuples 3 2 = 0 := by
      classical
      rw [numKDiophantineKTuples_def, diophantineTupleCount_def, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro S _ hS
      have hle : S.card ≤ Fintype.card (ZMod 2) := S.card_le_univ
      rw [ZMod.card 2, hS.card_eq] at hle
      omega
    rw [hzero]
    decide
  · have hp5 : 5 ≤ p := by omega
    have hmain := two_mul_factorial_mul_numKDiophantineKTuples_eq_add 3 p hp2
    rw [show Nat.factorial 3 = 6 by decide,
      sum_distinctNonzeroTuples_three_quadraticChar_of_mod_three_eq_two hp2 hp3,
      card_distinctNonzeroTuples_three_prod_add_one_eq_zero_of_mod_three_eq_two hp3,
      Nat.descFactorial_eq_factorial_mul_choose, show Nat.factorial 3 = 6 by decide] at hmain
    have hcast : (((p - 2) * (p - 3) : ℕ) : ℤ) = ((p : ℤ) - 2) * ((p : ℤ) - 3) := by
      push_cast [show 2 ≤ p by omega, show 3 ≤ p by omega]
      rfl
    rw [hcast] at hmain
    push_cast at hmain
    omega

/-- Closed-form natural-number formula for $N_3(p)$ when $p \equiv 2 \pmod{3}$:
$N_3(p) = \binom{p - 1}{3} / 2$. -/
theorem numKDiophantineKTuples_three_of_mod_three_eq_two {p : ℕ} [Fact p.Prime]
    (hp3 : p % 3 = 2) :
    numKDiophantineKTuples 3 p = (p - 1).choose 3 / 2 := by
  have h2 := two_mul_numKDiophantineKTuples_three_of_mod_three_eq_two hp3
  omega

/-- Closed-form rational formula for $N_3(p)$ when $p \equiv 2 \pmod{3}$:
$N_3(p) = \binom{p - 1}{3} / 2$ in $\mathbb{Q}$. -/
theorem numKDiophantineKTuples_three_of_mod_three_eq_two_rat {p : ℕ} [Fact p.Prime]
    (hp3 : p % 3 = 2) :
    (numKDiophantineKTuples 3 p : ℚ) = ((p - 1).choose 3 : ℚ) / 2 := by
  have h2 := congrArg (Nat.cast (R := ℚ))
    (two_mul_numKDiophantineKTuples_three_of_mod_three_eq_two hp3)
  push_cast at h2
  linarith

end CountingThreeDiophantineTriples

/-! ### 4. Concrete prime evaluations and $p = 229$ verification -/

section ConcreteEvaluations

private lemma nat_choose_three_eq (n : ℕ) : n.choose 3 = n * (n - 1) * (n - 2) / 6 := by
  have h := (Nat.descFactorial_eq_factorial_mul_choose n 3).symm
  rw [show Nat.factorial 3 = 6 by decide, nat_descFactorial_three] at h
  omega

private lemma eval_numKDiophantineKTuples_mod_two {p n : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2)
    (hn : (p - 1) * (p - 2) * (p - 3) / 6 / 2 = n) :
    numKDiophantineKTuples 3 p = n := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [numKDiophantineKTuples_three_of_mod_three_eq_two hp3, nat_choose_three_eq,
    show p - 1 - 1 = p - 2 by omega, show p - 1 - 2 = p - 3 by omega]
  exact hn

private lemma eval_numKDiophantineKTuples_mod_one {p n : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    {a b : ℤ} (ha : a % 3 = 2) (hb : 0 < b) (hpab : (p : ℤ) = a ^ 2 + 3 * b ^ 2)
    (hn : (a + 1) / 3 + (((p - 1) * (p - 2) * (p - 3) / 6 : ℕ) : ℤ) / 2 = (n : ℤ)) :
    numKDiophantineKTuples 3 p = n := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hz := numKDiophantineKTuples_three_of_mod_three_eq_one_int hp3 ha hb hpab
  rw [nat_choose_three_eq, show p - 1 - 1 = p - 2 by omega, show p - 1 - 2 = p - 3 by omega,
    hn] at hz
  exact Int.ofNat.inj hz

/-- Exact count $N_3(5) = 2$ deduced from the closed-form formula for $p \equiv 2 \pmod{3}$. -/
theorem numKDiophantineKTuples_three_5 : numKDiophantineKTuples 3 5 = 2 :=
  eval_numKDiophantineKTuples_mod_two (by norm_num) (by norm_num) (by norm_num)

/-- Exact count $N_3(7) = 11$ ($7 = 2^2 + 3 \cdot 1^2$, $a = 2$). -/
theorem numKDiophantineKTuples_three_7 : numKDiophantineKTuples 3 7 = 11 :=
  eval_numKDiophantineKTuples_mod_one (by norm_num) (by norm_num) (a := 2) (b := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Exact count $N_3(11) = 60$ ($11 \equiv 2 \pmod{3}$). -/
theorem numKDiophantineKTuples_three_11 : numKDiophantineKTuples 3 11 = 60 :=
  eval_numKDiophantineKTuples_mod_two (by norm_num) (by norm_num) (by norm_num)

/-- Exact count $N_3(13) = 110$ ($13 = (-1)^2 + 3 \cdot 2^2$, $a = -1$). -/
theorem numKDiophantineKTuples_three_13 : numKDiophantineKTuples 3 13 = 110 :=
  eval_numKDiophantineKTuples_mod_one (by norm_num) (by norm_num) (a := -1) (b := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Exact count $N_3(17) = 280$ ($17 \equiv 2 \pmod{3}$). -/
theorem numKDiophantineKTuples_three_17 : numKDiophantineKTuples 3 17 = 280 :=
  eval_numKDiophantineKTuples_mod_two (by norm_num) (by norm_num) (by norm_num)

/-- Exact count $N_3(19) = 407$ ($19 = (-4)^2 + 3 \cdot 1^2$, $a = -4$). -/
theorem numKDiophantineKTuples_three_19 : numKDiophantineKTuples 3 19 = 407 :=
  eval_numKDiophantineKTuples_mod_one (by norm_num) (by norm_num) (a := -4) (b := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Exact count $N_3(23) = 770$ ($23 \equiv 2 \pmod{3}$). -/
theorem numKDiophantineKTuples_three_23 : numKDiophantineKTuples 3 23 = 770 :=
  eval_numKDiophantineKTuples_mod_two (by norm_num) (by norm_num) (by norm_num)

/-- Exact count $N_3(29) = 1638$ ($29 \equiv 2 \pmod{3}$). -/
theorem numKDiophantineKTuples_three_29 : numKDiophantineKTuples 3 29 = 1638 :=
  eval_numKDiophantineKTuples_mod_two (by norm_num) (by norm_num) (by norm_num)

/-- Exact count $N_3(31) = 2031$ ($31 = 2^2 + 3 \cdot 3^2$, $a = 2$). -/
theorem numKDiophantineKTuples_three_31 : numKDiophantineKTuples 3 31 = 2031 :=
  eval_numKDiophantineKTuples_mod_one (by norm_num) (by norm_num) (a := 2) (b := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Exact count $N_3(37) = 3572$ ($37 = 5^2 + 3 \cdot 2^2$, $a = 5$). -/
theorem numKDiophantineKTuples_three_37 : numKDiophantineKTuples 3 37 = 3572 :=
  eval_numKDiophantineKTuples_mod_one (by norm_num) (by norm_num) (a := 5) (b := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Exact count $N_3(41) = 4940$ ($41 \equiv 2 \pmod{3}$). -/
theorem numKDiophantineKTuples_three_41 : numKDiophantineKTuples 3 41 = 4940 :=
  eval_numKDiophantineKTuples_mod_two (by norm_num) (by norm_num) (by norm_num)

/-- Exact count $N_3(43) = 5739$ ($43 = (-4)^2 + 3 \cdot 3^2$, $a = -4$). -/
theorem numKDiophantineKTuples_three_43 : numKDiophantineKTuples 3 43 = 5739 :=
  eval_numKDiophantineKTuples_mod_one (by norm_num) (by norm_num) (a := -4) (b := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Exact count $N_3(101) = 80850$ ($101 \equiv 2 \pmod{3}$). -/
theorem numKDiophantineKTuples_three_101 : numKDiophantineKTuples 3 101 = 80850 :=
  eval_numKDiophantineKTuples_mod_two (by norm_num) (by norm_num) (by norm_num)

/-- Exact count $N_3(229) = 974742$ ($229 = 11^2 + 3 \cdot 6^2$, $a = 11$,
$(a + 1)/3 + \binom{228}{3}/2 = 4 + 974738 = 974742$). -/
theorem numKDiophantineKTuples_three_229 : numKDiophantineKTuples 3 229 = 974742 :=
  eval_numKDiophantineKTuples_mod_one (by norm_num) (by norm_num) (a := 11) (b := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- At $p = 229$, $N_3(229) = 974742 \neq 97472$. -/
theorem numKDiophantineKTuples_three_229_ne : numKDiophantineKTuples 3 229 ≠ 97472 := by
  rw [numKDiophantineKTuples_three_229]
  norm_num

end ConcreteEvaluations

end Papers.arxiv_2201_06232
