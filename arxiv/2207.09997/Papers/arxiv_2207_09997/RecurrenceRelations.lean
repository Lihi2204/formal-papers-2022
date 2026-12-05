module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Some identities
   on degenerate r-stirling numbers via boson operators", arXiv:2207.09997,
   https://arxiv.org/abs/2207.09997, DOI: https://doi.org/10.1134/S1061920822040094. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09997.NormalOrdering

import PaperLib.RingTheory.WeylAlgebra.UniversalPBW

/-!
# Bosonic Recurrence Relations for Degenerate $r$-Stirling Numbers

This module formalizes the bosonic operator normal-ordering expansions and resulting recurrence
relations for the degenerate $r$-Stirling numbers of both kinds over arbitrary commutative rings in
standard Lean axioms.

Every operator normal-ordering identity is proved for arbitrary bosonic pairs $a, a^+ \in B$
satisfying $a a^+ - a^+ a = 1$ in an associative $R$-algebra $B$, and specialized unconditionally to
both the concrete Fock-space operators `bosonAnnihilate`, `bosonCreate`, and `bosonNumber` on
`FockSpace` (for $\lambda \in \mathbb{C}$ and $\lambda \in \mathbb{R}$) and the universal Weyl
generators `weylAnnihilate R`, `weylCreate R`, and `weylNumber R` in `WeylAlgebra R Unit`.
Using the universal Poincaré--Birkhoff--Witt basis of `WeylAlgebra R Unit` and the orthogonality of
degenerate $r$-Stirling matrices, coefficient extraction yields the integer-indexed and
natural-indexed recurrences over every commutative ring $R$.

## Main declarations

- `Papers.arxiv_2207_09997.eq_of_sum_smul_weylCreate_pow_mul_weylAnnihilate_pow_eq`,
  `Papers.arxiv_2207_09997.eq_of_sum_smul_algDegDescFactorial_weylNumber_add_eq`:
  characteristic-free normal-ordered and shifted-number-factorial coefficient uniqueness in
  `WeylAlgebra R Unit` over any commutative ring $R$.
- `Papers.arxiv_2207_09997.create_mul_algDegDescFactorial_number_add_one_sub_mul_annihilate`,
  `Papers.arxiv_2207_09997.algDegDescFactorial_number_add_succ_normal_ordered`,
  `Papers.arxiv_2207_09997.degRStirlingSecond_succ_eq_sum`,
  `Papers.arxiv_2207_09997.degRStirlingSecond_succ_eq_sum_nat`: bosonic normal-ordering
  recurrence expansions and upper-index recurrence for degenerate $r$-Stirling numbers of the second
  kind.
- `Papers.arxiv_2207_09997.create_mul_algDegDescFactorial_number_add_mul_annihilate_eq_sum`,
  `Papers.arxiv_2207_09997.create_mul_algDegDescFactorial_number_add_mul_annihilate_eq_sum_rec`,
  `Papers.arxiv_2207_09997.degRStirlingSecond_eq_sum_succ`,
  `Papers.arxiv_2207_09997.degRStirlingSecond_eq_sum_succ_split`,
  `Papers.arxiv_2207_09997.degRStirlingSecond_eq_sum_succ_nat`: repaired bosonic normal-ordering
  expansions and backward identity for degenerate $r$-Stirling numbers of the second kind.
- `Papers.arxiv_2207_09997.theorem9_printed_upper_index_false`,
  `Papers.arxiv_2207_09997.theorem9_printed_nondegenerate_rising_false`: explicit real
  counterexamples demonstrating why each printed misprint in the source backward identity fails.

## Source correspondence

Source file: `main.tex` (`arXiv:2207.09997v1`):

- Section 2, Eq. (31) (`main.tex:318--323`):
  `create_mul_algDegDescFactorial_number_add_one_sub_mul_annihilate`,
  `bosonCreate_mul_algDegDescFactorial_bosonNumber_add_one_sub_mul_annihilate`,
  `weylCreate_mul_algDegDescFactorial_weylNumber_add_one_sub_mul_annihilate`.
- Section 2, Eq. (32) (`main.tex:324--332`):
  `algDegDescFactorial_number_add_succ_split`,
  `algDegDescFactorial_number_add_succ_normal_ordered`,
  `algDegDescFactorial_bosonNumber_add_succ_normal_ordered`,
  `algDegDescFactorial_weylNumber_add_succ_normal_ordered`.
- Section 2, Theorem 7 (`main.tex:334--339`):
  `degRStirlingSecond_succ_eq_sum`, `degRStirlingSecond_succ_eq_sum_nat`.
- Section 2, Lemma 8 / Eq. (34) (`main.tex:352--356`): reused via
  `number_mul_algDegDescFactorial_add_sub_one` from `BosonOperators.lean`.
- Section 2, Eq. (35) (`main.tex:358--377`, repaired):
  `create_mul_algDegDescFactorial_number_add_mul_annihilate_eq_sum_rec`,
  `bosonCreate_mul_algDegDescFactorial_bosonNumber_add_mul_annihilate_eq_sum_rec`,
  `weylCreate_mul_algDegDescFactorial_weylNumber_add_mul_annihilate_eq_sum_rec`.
- Section 2, Eq. (36) (`main.tex:378--381`):
  `create_mul_algDegDescFactorial_number_add_mul_annihilate_eq_sum`,
  `bosonCreate_mul_algDegDescFactorial_bosonNumber_add_mul_annihilate_eq_sum`,
  `weylCreate_mul_algDegDescFactorial_weylNumber_add_mul_annihilate_eq_sum`.
- Section 2, Theorem 9 (`main.tex:383--389`, repaired):
  `degRStirlingSecond_eq_sum_succ`, `degRStirlingSecond_eq_sum_succ_split`,
  `degRStirlingSecond_eq_sum_succ_nat`.
- Inverse bosonic normal-ordering expansions (Eqs. (37)--(38)), Theorem 10, and the joint
  non-vacuity witness are formalized in `RecurrenceRelationsFirstKind.lean`.

## Formalization Notes

In `arXiv:2207.09997v1`, there are two statement discrepancies in the printed formula of Theorem 9
(`main.tex:387`, with precursor in `main.tex:375` and an intermediate upper-index display typo
`r + 1` in `main.tex:373` corrected in `main.tex:374`):

1. In the second summand of Theorem 9 (`main.tex:387`), the upper index of the degenerate
   $r$-Stirling number of the second kind is printed as `{m + 1 + 1 \brace p + 1 + r}_{r, \lambda}`
   rather than `{m + 1 + r \brace p + 1 + r}_{r, \lambda}` (already written correctly in
   `main.tex:375`). Witnessed by `theorem9_printed_upper_index_false` at $r = 3$, $\lambda = 2$,
   $k = 1$, $p = 0$.
2. In `main.tex:375` and `main.tex:387`, the rising factorial $\langle 1 \rangle_{k - m - 1}$ is
   printed without its degeneracy subscript `, \lambda`, i.e., as the nondegenerate rising factorial
   rather than $\langle 1 \rangle_{k - m - 1, \lambda}$ (whereas `main.tex:364, 370` retain
   `\langle 1 \rangle_{k - m - 1, \lambda}`). Witnessed by
   `theorem9_printed_nondegenerate_rising_false` at $r = 1$, $\lambda = 2$, $k = 3$, $p = 0$
   (where $m + 1 + 1 = m + 1 + r$).
-/

@[expose] public section

namespace Papers.arxiv_2207_09997

open Finset Polynomial

/-! ### 1. Weyl-algebra coefficient uniqueness and summation helpers -/

section WeylCoefficientExtraction

/-- Normal-ordered bosonic monomials $\{(a^+)^m a^m\}_{m \ge 0}$ in the universal one-mode Weyl
algebra `WeylAlgebra R Unit` have unique scalar coefficients over any commutative ring $R$. -/
theorem eq_of_sum_smul_weylCreate_pow_mul_weylAnnihilate_pow_eq {R : Type*} [CommRing R]
    {N : ℕ} {f g : ℕ → R}
    (h : ∑ m ∈ Finset.range N, f m • (weylCreate R ^ m * weylAnnihilate R ^ m) =
      ∑ m ∈ Finset.range N, g m • (weylCreate R ^ m * weylAnnihilate R ^ m))
    {m : ℕ} (hm : m < N) : f m = g m := by
  let b := WeylAlgebra.universalPbwBasis R Unit
  have hpbw : ∀ j : ℕ,
      weylCreate R ^ j * weylAnnihilate R ^ j = b (Finsupp.single () j, Finsupp.single () j) :=
    fun j ↦ by
      rw [weylCreate_def, weylAnnihilate_def, WeylAlgebra.universalPbwBasis_apply,
        WeylAlgebra.XMonomial_single, WeylAlgebra.DMonomial_single]
  have hcoord := congrArg
    (Finsupp.lapply (R := R) (Finsupp.single () m, Finsupp.single () m) ∘ₗ b.repr.toLinearMap) h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_sum, map_smul,
    Finsupp.lapply_apply, smul_eq_mul] at hcoord
  have heval : ∀ u : ℕ → R,
      ∑ j ∈ Finset.range N,
          u j * b.repr (weylCreate R ^ j * weylAnnihilate R ^ j)
            (Finsupp.single () m, Finsupp.single () m) = u m := fun u ↦ by
    have hterm : ∀ j : ℕ,
        u j * b.repr (weylCreate R ^ j * weylAnnihilate R ^ j)
            (Finsupp.single () m, Finsupp.single () m) =
          if j = m then u j else 0 := fun j ↦ by
      rw [hpbw j, Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs with heq hjm hjm
      · rw [mul_one]
      · exfalso
        apply hjm
        have h1 := congrArg (fun p : (Unit →₀ ℕ) × (Unit →₀ ℕ) ↦ p.1 ()) heq
        simpa using h1
      · exfalso
        exact heq (by subst hjm; rfl)
      · rw [mul_zero]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_range.mpr hm) hnot]
  rwa [heval f, heval g] at hcoord

/-- Shifted degenerate number-operator powers $\{(\hat{n} + r)_{m, \lambda}\}_{m \ge 0}$ in
`WeylAlgebra R Unit` have unique scalar coefficients over any commutative ring $R$. -/
theorem eq_of_sum_smul_algDegDescFactorial_weylNumber_add_eq {R : Type*} [CommRing R]
    (lam : R) (r : ℕ) {N : ℕ} {f g : ℕ → R}
    (h : ∑ m ∈ Finset.range N,
        f m • algDegDescFactorial lam (weylNumber R + (r : WeylAlgebra R Unit)) m =
      ∑ m ∈ Finset.range N,
        g m • algDegDescFactorial lam (weylNumber R + (r : WeylAlgebra R Unit)) m)
    {j : ℕ} (hj : j < N) : f j = g j := by
  have hexp : ∀ u : ℕ → R,
      ∑ m ∈ Finset.range N,
          u m • algDegDescFactorial lam (weylNumber R + (r : WeylAlgebra R Unit)) m =
        ∑ k ∈ Finset.range N,
          (∑ m ∈ Finset.range N,
            u m * degRStirlingSecond r lam ((m : ℤ) + r) ((k : ℤ) + r)) •
            (weylCreate R ^ k * weylAnnihilate R ^ k) := fun u ↦ by
    calc ∑ m ∈ Finset.range N,
          u m • algDegDescFactorial lam (weylNumber R + (r : WeylAlgebra R Unit)) m
        = ∑ m ∈ Finset.range N,
            u m • ∑ k ∈ Finset.range (m + 1),
              degRStirlingSecond r lam ((m : ℤ) + r) ((k : ℤ) + r) •
                (weylCreate R ^ k * weylAnnihilate R ^ k) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [algDegDescFactorial_weylNumber_add_eq_sum]
      _ = ∑ m ∈ Finset.range N,
            ∑ k ∈ Finset.range N,
              (u m * degRStirlingSecond r lam ((m : ℤ) + r) ((k : ℤ) + r)) •
                (weylCreate R ^ k * weylAnnihilate R ^ k) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.smul_sum]
          have hmN : m + 1 ≤ N := Nat.succ_le_of_lt (Finset.mem_range.mp hm)
          rw [Finset.sum_subset (Finset.range_mono hmN)]
          · refine Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]
          · intro k _ hk
            have hmk : (m : ℤ) + r < (k : ℤ) + r := by
              rw [Finset.mem_range, not_lt] at hk
              omega
            rw [degRStirlingSecond_eq_zero_of_lt r lam hmk, zero_smul, smul_zero]
      _ = ∑ k ∈ Finset.range N,
            (∑ m ∈ Finset.range N,
              u m * degRStirlingSecond r lam ((m : ℤ) + r) ((k : ℤ) + r)) •
              (weylCreate R ^ k * weylAnnihilate R ^ k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_smul]
  rw [hexp f, hexp g] at h
  have hcoeff : ∀ k ∈ Finset.range N,
      ∑ m ∈ Finset.range N, f m * degRStirlingSecond r lam ((m : ℤ) + r) ((k : ℤ) + r) =
        ∑ m ∈ Finset.range N, g m * degRStirlingSecond r lam ((m : ℤ) + r) ((k : ℤ) + r) :=
    fun k hk ↦ eq_of_sum_smul_weylCreate_pow_mul_weylAnnihilate_pow_eq h (Finset.mem_range.mp hk)
  have hinv :
      ∑ k ∈ Finset.range N,
          (∑ m ∈ Finset.range N,
            f m * degRStirlingSecond r lam ((m : ℤ) + r) ((k : ℤ) + r)) *
            degRStirlingFirst r lam ((k : ℤ) + r) ((j : ℤ) + r) =
        ∑ k ∈ Finset.range N,
          (∑ m ∈ Finset.range N,
            g m * degRStirlingSecond r lam ((m : ℤ) + r) ((k : ℤ) + r)) *
            degRStirlingFirst r lam ((k : ℤ) + r) ((j : ℤ) + r) :=
    Finset.sum_congr rfl fun k hk ↦ congrArg (· * _) (hcoeff k hk)
  have hcollapse : ∀ u : ℕ → R,
      ∑ k ∈ Finset.range N,
          (∑ m ∈ Finset.range N, u m * degRStirlingSecond r lam ((m : ℤ) + r) ((k : ℤ) + r)) *
            degRStirlingFirst r lam ((k : ℤ) + r) ((j : ℤ) + r) = u j := fun u ↦ by
    have heq :
        ∑ k ∈ Finset.range N,
            (∑ m ∈ Finset.range N, u m * degRStirlingSecond r lam ((m : ℤ) + r) ((k : ℤ) + r)) *
              degRStirlingFirst r lam ((k : ℤ) + r) ((j : ℤ) + r) =
          ∑ m ∈ Finset.range N, u m *
            ∑ k ∈ Finset.range N,
              degRStirlingSecond r lam ((m : ℤ) + r) ((k : ℤ) + r) *
                degRStirlingFirst r lam ((k : ℤ) + r) ((j : ℤ) + r) := by
      calc _ = ∑ k ∈ Finset.range N,
              ∑ m ∈ Finset.range N,
                u m * (degRStirlingSecond r lam ((m : ℤ) + r) ((k : ℤ) + r) *
                  degRStirlingFirst r lam ((k : ℤ) + r) ((j : ℤ) + r)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ ↦ by rw [mul_assoc]
        _ = ∑ m ∈ Finset.range N, u m *
              ∑ k ∈ Finset.range N,
                degRStirlingSecond r lam ((m : ℤ) + r) ((k : ℤ) + r) *
                  degRStirlingFirst r lam ((k : ℤ) + r) ((j : ℤ) + r) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ ↦ by rw [Finset.mul_sum]
    rw [heq]
    have hrow : ∀ m ∈ Finset.range N,
        u m * ∑ k ∈ Finset.range N,
            degRStirlingSecond r lam ((m : ℤ) + r) ((k : ℤ) + r) *
              degRStirlingFirst r lam ((k : ℤ) + r) ((j : ℤ) + r) =
          if m = j then u m else 0 := fun m hm ↦ by
      have hmN : m + 1 ≤ N := Nat.succ_le_of_lt (Finset.mem_range.mp hm)
      have hsub :
          ∑ k ∈ Finset.range N,
              degRStirlingSecond r lam ((m : ℤ) + r) ((k : ℤ) + r) *
                degRStirlingFirst r lam ((k : ℤ) + r) ((j : ℤ) + r) =
            ∑ k ∈ Finset.range (m + 1),
              degRStirlingSecond r lam ((m : ℤ) + r) ((k : ℤ) + r) *
                degRStirlingFirst r lam ((k : ℤ) + r) ((j : ℤ) + r) := by
        symm
        refine Finset.sum_subset (Finset.range_mono hmN) fun k _ hk ↦ ?_
        have hmk : (m : ℤ) + r < (k : ℤ) + r := by
          rw [Finset.mem_range, not_lt] at hk
          omega
        rw [degRStirlingSecond_eq_zero_of_lt r lam hmk, zero_mul]
      rw [hsub, sum_degRStirlingSecond_mul_degRStirlingFirst]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hrow, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_range.mpr hj) hnot]
  rwa [hcollapse f, hcollapse g] at hinv

private lemma sum_Icc_natCast {M : Type*} [AddCommMonoid M] (a b : ℕ) (g : ℤ → M) :
    ∑ l ∈ Finset.Icc (a : ℤ) (b : ℤ), g l = ∑ l ∈ Finset.Icc a b, g (l : ℤ) := by
  symm
  refine Finset.sum_bij (fun l _ ↦ (l : ℤ)) ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_Icc] at hl ⊢
    omega
  · intro _ _ _ _ heq
    omega
  · intro z hz
    rw [Finset.mem_Icc] at hz
    exact ⟨z.toNat, Finset.mem_Icc.mpr (by omega), by omega⟩
  · intro _ _
    rfl

end WeylCoefficientExtraction

/-! ### 2. Operator normal-ordering recurrence for degenerate $r$-Stirling numbers of the second
kind -/

section Theorem7

section GeneralBoson

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B]

private lemma create_mul_algDegDescFactorial_number_add_aux {a aPlus : B}
    (hcomm : a * aPlus - aPlus * a = 1) (lam : R) (r l : ℕ) :
    aPlus * algDegDescFactorial lam (aPlus * a + (r : B)) l * a =
      ∑ m ∈ Finset.range (l + 1),
        degRStirlingSecond r lam ((l : ℤ) + r) ((m : ℤ) + r) •
          (aPlus ^ (m + 1) * a ^ (m + 1)) := by
  rw [algDegDescFactorial_number_add_eq_sum hcomm lam r l, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc aPlus, ← pow_succ', mul_assoc, ← pow_succ]

/-- Bosonic operator normal-ordering expansion
$a^+ (\hat{n} + r + 1 - \lambda)_{k, \lambda} a =
\sum_{m=0}^{k} \left(\sum_{l=m}^{k} \binom{k}{l} (1 - \lambda)_{k - l, \lambda}
{l + r \brace m + r}_{r, \lambda}\right) (a^+)^{m + 1} a^{m + 1}$
for any bosonic pair $a a^+ - a^+ a = 1$ in an associative $R$-algebra $B$. -/
theorem create_mul_algDegDescFactorial_number_add_one_sub_mul_annihilate {a aPlus : B}
    (hcomm : a * aPlus - aPlus * a = 1) (lam : R) (r k : ℕ) :
    aPlus *
        algDegDescFactorial lam (aPlus * a + (r : B) + 1 - algebraMap R B lam) k * a =
      ∑ m ∈ Finset.range (k + 1),
        (∑ l ∈ Finset.Icc m k,
          (k.choose l : R) * degenerateDescFactorial lam (1 - lam) (k - l) *
            degRStirlingSecond r lam ((l : ℤ) + r) ((m : ℤ) + r)) •
          (aPlus ^ (m + 1) * a ^ (m + 1)) := by
  have hshift :
      aPlus * a + (r : B) + 1 - algebraMap R B lam =
        (aPlus * a + (r : B)) + algebraMap R B (1 - lam) := by
    rw [map_sub, map_one]; abel
  rw [hshift, algDegDescFactorial_add_algebraMap, Finset.mul_sum, Finset.sum_mul]
  have hre :
      ∑ l ∈ Finset.range (k + 1),
          aPlus *
              ((k.choose l : R) •
                (algDegDescFactorial lam (aPlus * a + (r : B)) l *
                  algebraMap R B (degenerateDescFactorial lam (1 - lam) (k - l)))) *
            a =
        ∑ l ∈ Finset.range (k + 1),
          ∑ m ∈ Finset.range (k + 1),
            ((k.choose l : R) * degenerateDescFactorial lam (1 - lam) (k - l) *
              degRStirlingSecond r lam ((l : ℤ) + r) ((m : ℤ) + r)) •
              (aPlus ^ (m + 1) * a ^ (m + 1)) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlk : l + 1 ≤ k + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hl)
    rw [mul_smul_comm, smul_mul_assoc,
      show aPlus * (algDegDescFactorial lam (aPlus * a + (r : B)) l *
          algebraMap R B (degenerateDescFactorial lam (1 - lam) (k - l))) * a =
        algebraMap R B (degenerateDescFactorial lam (1 - lam) (k - l)) *
          (aPlus * algDegDescFactorial lam (aPlus * a + (r : B)) l * a) by
        rw [← mul_assoc aPlus, mul_assoc (aPlus * _),
          Algebra.commutes (degenerateDescFactorial lam (1 - lam) (k - l)) a,
          ← mul_assoc (aPlus * _), Algebra.commutes],
      ← Algebra.smul_def, smul_smul,
      create_mul_algDegDescFactorial_number_add_aux hcomm lam r l, Finset.smul_sum,
      Finset.sum_subset (Finset.range_mono hlk)]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [smul_smul]
    · intro m _ hm
      have hlm : (l : ℤ) + r < (m : ℤ) + r := by
        rw [Finset.mem_range, not_lt] at hm
        omega
      rw [degRStirlingSecond_eq_zero_of_lt r lam hlm, zero_smul, smul_zero]
  rw [hre, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [← Finset.sum_smul]
  congr 1
  have hIcc : Finset.Icc m k ⊆ Finset.range (k + 1) := fun l hl ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hl).2)
  rw [← Finset.sum_subset hIcc]
  intro l hl hnot
  have hlm : l < m := by
    rw [Finset.mem_range] at hl
    rw [Finset.mem_Icc, not_and] at hnot
    omega
  rw [degRStirlingSecond_eq_zero_of_lt r lam (by omega), mul_zero]

/-- Split normal-ordered expansion of $(\hat{n} + r)_{k + 1, \lambda}$ for any bosonic pair
$a a^+ - a^+ a = 1$ in an associative $R$-algebra $B$. -/
theorem algDegDescFactorial_number_add_succ_split {a aPlus : B}
    (hcomm : a * aPlus - aPlus * a = 1) (lam : R) (r k : ℕ) :
    algDegDescFactorial lam (aPlus * a + (r : B)) (k + 1) =
      (∑ m ∈ Finset.Icc 1 (k + 1),
        (∑ l ∈ Finset.Icc (m - 1) k,
          (k.choose l : R) * degenerateDescFactorial lam (1 - lam) (k - l) *
            degRStirlingSecond r lam ((l : ℤ) + r) (((m - 1 : ℕ) : ℤ) + r)) •
          (aPlus ^ m * a ^ m)) +
      ∑ m ∈ Finset.range (k + 1),
        ((r : R) * ∑ l ∈ Finset.Icc m k,
          (k.choose l : R) * degenerateDescFactorial lam (-lam) (k - l) *
            degRStirlingSecond r lam ((l : ℤ) + r) ((m : ℤ) + r)) •
          (aPlus ^ m * a ^ m) := by
  have hsplit :
      algDegDescFactorial lam (aPlus * a + (r : B)) (k + 1) =
        (aPlus * a) * algDegDescFactorial lam (aPlus * a + (r : B) - algebraMap R B lam) k +
          (r : B) * algDegDescFactorial lam (aPlus * a + (r : B) - algebraMap R B lam) k := by
    rw [algDegDescFactorial_succ_left, ← add_mul]
  have hsub1 :
      aPlus * a + (r : B) - algebraMap R B lam =
        aPlus * a + algebraMap R B ((r : R) + 1 - lam) - 1 := by
    rw [map_sub, map_add, map_natCast, map_one]; abel
  have hsub2 :
      aPlus * a + (r : B) - algebraMap R B lam =
        (aPlus * a + (r : B)) + algebraMap R B (-lam) := by
    rw [map_neg]; abel
  have hr1 :
      aPlus * a + (r : B) + 1 - algebraMap R B lam =
        aPlus * a + algebraMap R B ((r : R) + 1 - lam) := by
    rw [map_sub, map_add, map_natCast, map_one]; abel
  have hterm1 :
      (aPlus * a) * algDegDescFactorial lam (aPlus * a + (r : B) - algebraMap R B lam) k =
        ∑ m ∈ Finset.Icc 1 (k + 1),
          (∑ l ∈ Finset.Icc (m - 1) k,
            (k.choose l : R) * degenerateDescFactorial lam (1 - lam) (k - l) *
              degRStirlingSecond r lam ((l : ℤ) + r) (((m - 1 : ℕ) : ℤ) + r)) •
            (aPlus ^ m * a ^ m) := by
    rw [hsub1, number_mul_algDegDescFactorial_sub_one hcomm, ← hr1,
      create_mul_algDegDescFactorial_number_add_one_sub_mul_annihilate hcomm lam r k]
    refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_range] at hm
      rw [Finset.mem_Icc]
      omega
    · intro _ _ _ _ heq
      omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro m _
      rw [Nat.add_sub_cancel]
  have hterm2 :
      (r : B) * algDegDescFactorial lam (aPlus * a + (r : B) - algebraMap R B lam) k =
        ∑ m ∈ Finset.range (k + 1),
          ((r : R) * ∑ l ∈ Finset.Icc m k,
            (k.choose l : R) * degenerateDescFactorial lam (-lam) (k - l) *
              degRStirlingSecond r lam ((l : ℤ) + r) ((m : ℤ) + r)) •
            (aPlus ^ m * a ^ m) := by
    rw [hsub2, algDegDescFactorial_add_algebraMap, Finset.mul_sum]
    have hre :
        ∑ l ∈ Finset.range (k + 1),
            (r : B) *
              ((k.choose l : R) •
                (algDegDescFactorial lam (aPlus * a + (r : B)) l *
                  algebraMap R B (degenerateDescFactorial lam (-lam) (k - l)))) =
          ∑ l ∈ Finset.range (k + 1),
            ∑ m ∈ Finset.range (k + 1),
              ((r : R) * (k.choose l : R) * degenerateDescFactorial lam (-lam) (k - l) *
                degRStirlingSecond r lam ((l : ℤ) + r) ((m : ℤ) + r)) •
                (aPlus ^ m * a ^ m) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlk : l + 1 ≤ k + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hl)
      rw [← map_natCast (algebraMap R B) r, ← Algebra.smul_def, smul_smul, mul_comm (r : R),
        map_natCast, algDegDescFactorial_number_add_eq_sum hcomm lam r l,
        Finset.sum_mul, Finset.smul_sum, Finset.sum_subset (Finset.range_mono hlk)]
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [smul_mul_assoc, ← Algebra.commutes, ← Algebra.smul_def, smul_smul, smul_smul]
        congr 1
        ring
      · intro m _ hm
        have hlm : (l : ℤ) + r < (m : ℤ) + r := by
          rw [Finset.mem_range, not_lt] at hm
          omega
        rw [degRStirlingSecond_eq_zero_of_lt r lam hlm, zero_smul, zero_mul, smul_zero]
    rw [hre, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    rw [Finset.mul_sum]
    have hIcc : Finset.Icc m k ⊆ Finset.range (k + 1) := fun l hl ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hl).2)
    rw [← Finset.sum_subset hIcc]
    · exact Finset.sum_congr rfl fun l _ ↦ by ring
    · intro l hl hnot
      have hlm : l < m := by
        rw [Finset.mem_range] at hl
        rw [Finset.mem_Icc, not_and] at hnot
        omega
      rw [degRStirlingSecond_eq_zero_of_lt r lam (by omega), mul_zero]
  rw [hsplit, hterm1, hterm2]

/-- Combined normal-ordered expansion
$(\hat{n} + r)_{k + 1, \lambda} = \sum_{m=0}^{k+1} \left(
\sum_{l=m-1}^{k} \binom{k}{l} (1 - \lambda)_{k - l, \lambda} {l + r \brace m + r - 1}_{r, \lambda}
+ r \sum_{l=m}^{k} \binom{k}{l} (-\lambda)_{k - l, \lambda} {l + r \brace m + r}_{r, \lambda}
\right) (a^+)^m a^m$
for any bosonic pair $a a^+ - a^+ a = 1$ in an associative $R$-algebra $B$. -/
theorem algDegDescFactorial_number_add_succ_normal_ordered {a aPlus : B}
    (hcomm : a * aPlus - aPlus * a = 1) (lam : R) (r k : ℕ) :
    algDegDescFactorial lam (aPlus * a + (r : B)) (k + 1) =
      ∑ m ∈ Finset.range (k + 2),
        ((∑ l ∈ Finset.Icc ((m : ℤ) - 1) (k : ℤ),
            (intChoose k l : R) * degenerateDescFactorial lam (1 - lam) ((k : ℤ) - l).toNat *
              degRStirlingSecond r lam (l + r) ((m : ℤ) + r - 1)) +
          (r : R) * ∑ l ∈ Finset.Icc (m : ℤ) (k : ℤ),
            (intChoose k l : R) * degenerateDescFactorial lam (-lam) ((k : ℤ) - l).toNat *
              degRStirlingSecond r lam (l + r) ((m : ℤ) + r)) •
          (aPlus ^ m * a ^ m) := by
  rw [algDegDescFactorial_number_add_succ_split hcomm lam r k]
  have h1 :
      ∑ m ∈ Finset.Icc 1 (k + 1),
          (∑ l ∈ Finset.Icc (m - 1) k,
            (k.choose l : R) * degenerateDescFactorial lam (1 - lam) (k - l) *
              degRStirlingSecond r lam ((l : ℤ) + r) (((m - 1 : ℕ) : ℤ) + r)) •
            (aPlus ^ m * a ^ m) =
        ∑ m ∈ Finset.range (k + 2),
          (∑ l ∈ Finset.Icc ((m : ℤ) - 1) (k : ℤ),
            (intChoose k l : R) * degenerateDescFactorial lam (1 - lam) ((k : ℤ) - l).toNat *
              degRStirlingSecond r lam (l + r) ((m : ℤ) + r - 1)) •
            (aPlus ^ m * a ^ m) := by
    rw [Finset.sum_range_succ' _ (k + 1), Nat.cast_zero, zero_sub, zero_add]
    have hzero :
        (∑ l ∈ Finset.Icc (-1 : ℤ) (k : ℤ),
            (intChoose k l : R) * degenerateDescFactorial lam (1 - lam) ((k : ℤ) - l).toNat *
              degRStirlingSecond r lam (l + r) ((r : ℤ) - 1)) •
          (aPlus ^ 0 * a ^ 0) = 0 := by
      have hs :
          ∑ l ∈ Finset.Icc (-1 : ℤ) (k : ℤ),
              (intChoose k l : R) * degenerateDescFactorial lam (1 - lam) ((k : ℤ) - l).toNat *
                degRStirlingSecond r lam (l + r) ((r : ℤ) - 1) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by
          rw [degRStirlingSecond_eq_zero_of_lt_right r lam (by omega), mul_zero]
      rw [hs, zero_smul]
    rw [hzero, add_zero]
    symm
    have hbij :
        ∑ m ∈ Finset.range (k + 1),
            (∑ l ∈ Finset.Icc (((m + 1 : ℕ) : ℤ) - 1) (k : ℤ),
              (intChoose k l : R) * degenerateDescFactorial lam (1 - lam) ((k : ℤ) - l).toNat *
                degRStirlingSecond r lam (l + r) (((m + 1 : ℕ) : ℤ) + r - 1)) •
              (aPlus ^ (m + 1) * a ^ (m + 1)) =
          ∑ m ∈ Finset.Icc 1 (k + 1),
            (∑ l ∈ Finset.Icc (m - 1) k,
              (k.choose l : R) * degenerateDescFactorial lam (1 - lam) (k - l) *
                degRStirlingSecond r lam ((l : ℤ) + r) (((m - 1 : ℕ) : ℤ) + r)) •
              (aPlus ^ m * a ^ m) := by
      refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_range] at hm
        rw [Finset.mem_Icc]
        omega
      · intro _ _ _ _ heq
        omega
      · intro m hm
        rw [Finset.mem_Icc] at hm
        exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro m _
        congr 1
        rw [Nat.add_sub_cancel, show (((m + 1 : ℕ) : ℤ) - 1) = ((m : ℕ) : ℤ) by push_cast; ring,
          show (((m + 1 : ℕ) : ℤ) + (r : ℤ) - 1) = ((m : ℕ) : ℤ) + r by push_cast; ring,
          sum_Icc_natCast m k]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [Finset.mem_Icc] at hl
        rw [intChoose_nat_nat, Int.cast_natCast,
          show ((k : ℤ) - (l : ℤ)).toNat = k - l by omega]
    exact hbij
  have h2 :
      ∑ m ∈ Finset.range (k + 1),
          ((r : R) * ∑ l ∈ Finset.Icc m k,
            (k.choose l : R) * degenerateDescFactorial lam (-lam) (k - l) *
              degRStirlingSecond r lam ((l : ℤ) + r) ((m : ℤ) + r)) •
            (aPlus ^ m * a ^ m) =
        ∑ m ∈ Finset.range (k + 2),
          ((r : R) * ∑ l ∈ Finset.Icc (m : ℤ) (k : ℤ),
            (intChoose k l : R) * degenerateDescFactorial lam (-lam) ((k : ℤ) - l).toNat *
              degRStirlingSecond r lam (l + r) ((m : ℤ) + r)) •
            (aPlus ^ m * a ^ m) := by
    symm
    rw [Finset.sum_range_succ _ (k + 1)]
    have htop :
        ((r : R) * ∑ l ∈ Finset.Icc ((k + 1 : ℕ) : ℤ) (k : ℤ),
            (intChoose k l : R) * degenerateDescFactorial lam (-lam) ((k : ℤ) - l).toNat *
              degRStirlingSecond r lam (l + r) (((k + 1 : ℕ) : ℤ) + r)) •
          (aPlus ^ (k + 1) * a ^ (k + 1)) = 0 := by
      have hempty : Finset.Icc ((k + 1 : ℕ) : ℤ) (k : ℤ) = ∅ := by
        ext z
        simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
        omega
      rw [hempty, Finset.sum_empty, mul_zero, zero_smul]
    rw [htop, add_zero]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    congr 2
    rw [sum_Icc_natCast m k]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    rw [intChoose_nat_nat, Int.cast_natCast, show ((k : ℤ) - (l : ℤ)).toNat = k - l by omega]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ by rw [← add_smul]

end GeneralBoson

section SpecializationsAndTheorem7

/-- Fock-space normal-ordering expansion of
$a^+ (\hat{n} + r + 1 - \lambda)_{k, \lambda} a$ into normal-ordered powers
$(a^+)^{m + 1} a^{m + 1}$ for $\lambda \in \mathbb{C}$ and $r, k \in \mathbb{N}$. -/
theorem bosonCreate_mul_algDegDescFactorial_bosonNumber_add_one_sub_mul_annihilate (lam : ℂ)
    (r k : ℕ) :
    bosonCreate *
        algDegDescFactorial lam (bosonNumber + (r : Module.End ℂ FockSpace) + 1 -
          algebraMap ℂ (Module.End ℂ FockSpace) lam) k * bosonAnnihilate =
      ∑ m ∈ Finset.range (k + 1),
        (∑ l ∈ Finset.Icc m k,
          (k.choose l : ℂ) * degenerateDescFactorial lam (1 - lam) (k - l) *
            degRStirlingSecond r lam ((l : ℤ) + r) ((m : ℤ) + r)) •
          (bosonCreate ^ (m + 1) * bosonAnnihilate ^ (m + 1)) := by
  rw [bosonNumber_eq_create_mul_annihilate]
  exact create_mul_algDegDescFactorial_number_add_one_sub_mul_annihilate
    bosonAnnihilate_mul_bosonCreate_sub lam r k

/-- Fock-space normal-ordering recurrence expansion of $(\hat{n} + r)_{k + 1, \lambda}$ into
normal-ordered powers $(a^+)^m a^m$ for $\lambda \in \mathbb{C}$ and $r, k \in \mathbb{N}$. -/
theorem algDegDescFactorial_bosonNumber_add_succ_normal_ordered (lam : ℂ) (r k : ℕ) :
    algDegDescFactorial lam (bosonNumber + (r : Module.End ℂ FockSpace)) (k + 1) =
      ∑ m ∈ Finset.range (k + 2),
        ((∑ l ∈ Finset.Icc ((m : ℤ) - 1) (k : ℤ),
            (intChoose k l : ℂ) * degenerateDescFactorial lam (1 - lam) ((k : ℤ) - l).toNat *
              degRStirlingSecond r lam (l + r) ((m : ℤ) + r - 1)) +
          (r : ℂ) * ∑ l ∈ Finset.Icc (m : ℤ) (k : ℤ),
            (intChoose k l : ℂ) * degenerateDescFactorial lam (-lam) ((k : ℤ) - l).toNat *
              degRStirlingSecond r lam (l + r) ((m : ℤ) + r)) •
          (bosonCreate ^ m * bosonAnnihilate ^ m) := by
  rw [bosonNumber_eq_create_mul_annihilate]
  exact algDegDescFactorial_number_add_succ_normal_ordered
    bosonAnnihilate_mul_bosonCreate_sub lam r k

/-- Universal Weyl-algebra normal-ordering expansion of
$a^+ (\hat{n} + r + 1 - \lambda)_{k, \lambda} a$ into normal-ordered powers
$(a^+)^{m + 1} a^{m + 1}$ over any commutative ring $R$. -/
theorem weylCreate_mul_algDegDescFactorial_weylNumber_add_one_sub_mul_annihilate {R : Type*}
    [CommRing R] (lam : R) (r k : ℕ) :
    weylCreate R *
        algDegDescFactorial lam (weylNumber R + (r : WeylAlgebra R Unit) + 1 -
          algebraMap R (WeylAlgebra R Unit) lam) k * weylAnnihilate R =
      ∑ m ∈ Finset.range (k + 1),
        (∑ l ∈ Finset.Icc m k,
          (k.choose l : R) * degenerateDescFactorial lam (1 - lam) (k - l) *
            degRStirlingSecond r lam ((l : ℤ) + r) ((m : ℤ) + r)) •
          (weylCreate R ^ (m + 1) * weylAnnihilate R ^ (m + 1)) := by
  rw [weylNumber_def]
  exact create_mul_algDegDescFactorial_number_add_one_sub_mul_annihilate
    (weylAnnihilate_mul_weylCreate_sub R) lam r k

/-- Universal Weyl-algebra normal-ordering recurrence expansion of
$(\hat{n} + r)_{k + 1, \lambda}$ into normal-ordered powers $(a^+)^m a^m$ over any commutative
ring $R$. -/
theorem algDegDescFactorial_weylNumber_add_succ_normal_ordered {R : Type*} [CommRing R]
    (lam : R) (r k : ℕ) :
    algDegDescFactorial lam (weylNumber R + (r : WeylAlgebra R Unit)) (k + 1) =
      ∑ m ∈ Finset.range (k + 2),
        ((∑ l ∈ Finset.Icc ((m : ℤ) - 1) (k : ℤ),
            (intChoose k l : R) * degenerateDescFactorial lam (1 - lam) ((k : ℤ) - l).toNat *
              degRStirlingSecond r lam (l + r) ((m : ℤ) + r - 1)) +
          (r : R) * ∑ l ∈ Finset.Icc (m : ℤ) (k : ℤ),
            (intChoose k l : R) * degenerateDescFactorial lam (-lam) ((k : ℤ) - l).toNat *
              degRStirlingSecond r lam (l + r) ((m : ℤ) + r)) •
          (weylCreate R ^ m * weylAnnihilate R ^ m) := by
  rw [weylNumber_def]
  exact algDegDescFactorial_number_add_succ_normal_ordered
    (weylAnnihilate_mul_weylCreate_sub R) lam r k

/-- Integer-indexed recurrence for degenerate $r$-Stirling numbers of the second kind over any
commutative ring $R$: for $m, k \in \mathbb{Z}$ with $0 \le m \le k$,
${k + 1 + r \brace m + r}_{r, \lambda} =
\sum_{l=m-1}^{k} \binom{k}{l} (1 - \lambda)_{k - l, \lambda} {l + r \brace m + r - 1}_{r, \lambda}
+ r \sum_{l=m}^{k} \binom{k}{l} (-\lambda)_{k - l, \lambda} {l + r \brace m + r}_{r, \lambda}$. -/
theorem degRStirlingSecond_succ_eq_sum {R : Type*} [CommRing R] (r : ℕ) (lam : R) {m k : ℤ}
    (hm : 0 ≤ m) (hmk : m ≤ k) :
    degRStirlingSecond r lam (k + 1 + r) (m + r) =
      (∑ l ∈ Finset.Icc (m - 1) k,
        (intChoose k l : R) *
          degenerateDescFactorial lam (1 - lam) (k - l).toNat *
          degRStirlingSecond r lam (l + r) (m + r - 1)) +
      (r : R) * ∑ l ∈ Finset.Icc m k,
        (intChoose k l : R) *
          degenerateDescFactorial lam (-lam) (k - l).toNat *
          degRStirlingSecond r lam (l + r) (m + r) := by
  have hk : 0 ≤ k := le_trans hm hmk
  lift m to ℕ using hm
  lift k to ℕ using hk
  have hmk_nat : m ≤ k := by exact_mod_cast hmk
  have hweyl :=
    (algDegDescFactorial_weylNumber_add_eq_sum lam r (k + 1)).symm.trans
      (algDegDescFactorial_weylNumber_add_succ_normal_ordered lam r k)
  have hcoeff := eq_of_sum_smul_weylCreate_pow_mul_weylAnnihilate_pow_eq hweyl
    (show m < k + 2 by omega)
  simpa [show ((k + 1 : ℕ) : ℤ) + (r : ℤ) = (k : ℤ) + 1 + (r : ℤ) by push_cast; ring] using
    hcoeff

/-- Natural-indexed specialization of the upper-index recurrence for degenerate $r$-Stirling numbers
of the second kind over any commutative ring $R$ for $m \le k$. -/
theorem degRStirlingSecond_succ_eq_sum_nat {R : Type*} [CommRing R] (r : ℕ) (lam : R) {m k : ℕ}
    (hmk : m ≤ k) :
    degRStirlingSecond r lam ((k : ℤ) + 1 + r) ((m : ℤ) + r) =
      (∑ l ∈ Finset.Icc ((m : ℤ) - 1) (k : ℤ),
        (intChoose k l : R) *
          degenerateDescFactorial lam (1 - lam) ((k : ℤ) - l).toNat *
          degRStirlingSecond r lam (l + r) ((m : ℤ) + r - 1)) +
      (r : R) * ∑ l ∈ Finset.Icc m k,
        (k.choose l : R) * degenerateDescFactorial lam (-lam) (k - l) *
          degRStirlingSecond r lam ((l : ℤ) + r) ((m : ℤ) + r) := by
  rw [degRStirlingSecond_succ_eq_sum r lam (Int.natCast_nonneg m) (by exact_mod_cast hmk)]
  congr 2
  rw [sum_Icc_natCast m k]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  rw [intChoose_nat_nat, Int.cast_natCast, show ((k : ℤ) - (l : ℤ)).toNat = k - l by omega]

end SpecializationsAndTheorem7

end Theorem7

/-! ### 3. Repaired backward operator expansion, backward recurrence, and counterexamples -/

section Theorem9

section GeneralBoson

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B]

/-- Expansion of $(\hat{n} + r - 1)_{k, \lambda}$ in terms of $(\hat{n} + r)_{m, \lambda}$
over any $R$-algebra $B$. -/
lemma algDegDescFactorial_number_add_sub_one_eq_sum {a aPlus : B} (lam : R) (r k : ℕ) :
    algDegDescFactorial lam (aPlus * a + (r : B) - 1) k =
      ∑ m ∈ Finset.range (k + 1),
        ((k.choose m : R) * (-1 : R) ^ (k - m) * degAscFactorial lam (1 : R) (k - m)) •
          algDegDescFactorial lam (aPlus * a + (r : B)) m := by
  have hpoly :
      (degenerateDescPochhammer R lam k).comp (X + (C (r : R) - C 1)) =
        ∑ m ∈ Finset.range (k + 1),
          C ((k.choose m : R) * (-1 : R) ^ (k - m) * degAscFactorial lam (1 : R) (k - m)) *
            (degenerateDescPochhammer R lam m).comp (X + C (r : R)) := by
    have hX : ∀ l : ℕ,
        (degenerateDescPochhammer R lam l).comp (X + C (r : R)) =
          degenerateDescFactorial (C lam) (X + C (r : R) : R[X]) l := fun l ↦ by
      simp [degenerateDescFactorial_def, degenerateDescPochhammer_def, Polynomial.comp_eq_aeval]
    have hC : ∀ j : ℕ,
        degenerateDescFactorial (C lam) (-1 : R[X]) j =
          C ((-1 : R) ^ j * degAscFactorial lam (1 : R) j) := fun j ↦ by
      rw [← map_one C, ← map_neg C, ← RingHom.map_degenerateDescFactorial,
        degenerateDescFactorial_neg_one]
    calc (degenerateDescPochhammer R lam k).comp (X + (C (r : R) - C 1))
        = degenerateDescFactorial (C lam) ((X + C (r : R) : R[X]) + (-1 : R[X])) k := by
            simp [degenerateDescFactorial_def, degenerateDescPochhammer_def,
              Polynomial.comp_eq_aeval, sub_eq_add_neg, add_assoc]
      _ = ∑ m ∈ Finset.range (k + 1),
            (k.choose m : R[X]) * degenerateDescFactorial (C lam) (X + C (r : R) : R[X]) m *
              degenerateDescFactorial (C lam) (-1 : R[X]) (k - m) :=
            degenerateDescFactorial_add (C lam) (X + C (r : R)) (-1) k
      _ = _ := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [hX m, hC (k - m), ← C_eq_natCast, map_mul, map_mul,
              mul_right_comm _ (degenerateDescFactorial (C lam) (X + C (r : R)) m),
              ← mul_assoc (C (k.choose m : R)), ← map_mul (C (R := R))]
  have haev := congrArg (Polynomial.aeval (aPlus * a : B)) hpoly
  have hlhs :
      Polynomial.aeval (aPlus * a : B)
          ((degenerateDescPochhammer R lam k).comp (X + (C (r : R) - C 1))) =
        algDegDescFactorial lam (aPlus * a + (r : B) - 1) k := by
    rw [aeval_comp]
    simp only [map_add, aeval_X, map_sub, map_natCast, map_one, add_sub_assoc]
    rfl
  rw [hlhs, map_sum] at haev
  rw [haev]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, aeval_C, aeval_comp_X_add_C, map_natCast, ← algDegDescFactorial_def,
    ← Algebra.smul_def]

/-- Shifted product identity
$\hat{n}(\hat{n} + r)_{m, \lambda} = (\hat{n} + r)_{m + 1, \lambda} + (m\lambda - r)
(\hat{n} + r)_{m, \lambda}$. -/
lemma number_mul_algDegDescFactorial_add_eq_succ_add {a aPlus : B} (lam : R) (r m : ℕ) :
    (aPlus * a) * algDegDescFactorial lam (aPlus * a + (r : B)) m =
      algDegDescFactorial lam (aPlus * a + (r : B)) (m + 1) +
        ((m : R) * lam - (r : R)) • algDegDescFactorial lam (aPlus * a + (r : B)) m := by
  have hsplit :
      aPlus * a =
        (aPlus * a + (r : B) - algebraMap R B ((m : R) * lam)) +
          algebraMap R B ((m : R) * lam - (r : R)) := by
    rw [map_sub, map_mul, map_natCast, map_natCast]; abel
  have hcomm_sub : Commute (aPlus * a + (r : B) - algebraMap R B ((m : R) * lam))
      (algDegDescFactorial lam (aPlus * a + (r : B)) m) :=
    Commute.algDegDescFactorial_right
      ((Commute.refl (aPlus * a + (r : B))).sub_left (Algebra.commute_algebraMap_left _ _)) lam m
  calc (aPlus * a) * algDegDescFactorial lam (aPlus * a + (r : B)) m
      = (aPlus * a + (r : B) - algebraMap R B ((m : R) * lam)) *
            algDegDescFactorial lam (aPlus * a + (r : B)) m +
          algebraMap R B ((m : R) * lam - (r : R)) *
            algDegDescFactorial lam (aPlus * a + (r : B)) m := by
          rw [← add_mul, ← hsplit]
    _ = algDegDescFactorial lam (aPlus * a + (r : B)) m *
            (aPlus * a + (r : B) - algebraMap R B ((m : R) * lam)) +
          ((m : R) * lam - (r : R)) • algDegDescFactorial lam (aPlus * a + (r : B)) m := by
          rw [hcomm_sub.eq, Algebra.smul_def]
    _ = algDegDescFactorial lam (aPlus * a + (r : B)) (m + 1) +
          ((m : R) * lam - (r : R)) • algDegDescFactorial lam (aPlus * a + (r : B)) m := by
          rw [← algDegDescFactorial_succ]

private lemma choose_mul_succ_eq {k m : ℕ} (hm : m < k) :
    (k.choose (m + 1) : R) * ((m + 1 : ℕ) : R) = (k : R) * ((k - 1).choose m : R) := by
  cases k with
  | zero => omega
  | succ k' =>
    have hnat : ((k' + 1).choose (m + 1)) * (m + 1) = (k' + 1) * (k'.choose m) := by
      rw [mul_comm, Nat.add_one_mul_choose_eq, mul_comm]
    rw [Nat.succ_sub_one]
    simpa [Nat.cast_mul] using congrArg (Nat.cast (R := R)) hnat

/-- Repaired backward bosonic normal-ordering expansion of $a^+ (\hat{n} + r)_{k, \lambda} a$
into normal-ordered powers $(a^+)^{p + 1} a^{p + 1}$ via shifted degenerate $r$-Stirling
numbers of the second kind, for any bosonic pair $a a^+ - a^+ a = 1$ in an associative
$R$-algebra $B$. -/
theorem create_mul_algDegDescFactorial_number_add_mul_annihilate_eq_sum_rec {a aPlus : B}
    (hcomm : a * aPlus - aPlus * a = 1) (lam : R) (r k : ℕ) :
    aPlus * algDegDescFactorial lam (aPlus * a + (r : B)) k * a =
      ∑ p ∈ Finset.range (k + 1),
        (∑ m ∈ Finset.Icc (p : ℤ) (k : ℤ),
          ((intChoose k m : R) * (-1 : R) ^ ((k : ℤ) - m).toNat *
              degAscFactorial lam (1 : R) ((k : ℤ) - m).toNat *
              (degRStirlingSecond r lam (m + 1 + r) ((p : ℤ) + 1 + r) -
                (r : R) * degRStirlingSecond r lam (m + r) ((p : ℤ) + 1 + r)) +
            lam * (k : R) * (intChoose ((k : ℤ) - 1) m : R) *
              degAscFactorial lam (1 : R) ((k : ℤ) - m - 1).toNat *
              (-1 : R) ^ ((k : ℤ) - m - 1).toNat *
              degRStirlingSecond r lam (m + 1 + r) ((p : ℤ) + 1 + r))) •
          (aPlus ^ (p + 1) * a ^ (p + 1)) := by
  let cA : ℕ → R := fun m ↦
    (k.choose m : R) * (-1 : R) ^ (k - m) * degAscFactorial lam (1 : R) (k - m)
  let cB : ℕ → R := fun m ↦
    lam * (k : R) * ((k - 1).choose m : R) * degAscFactorial lam (1 : R) (k - m - 1) *
      (-1 : R) ^ (k - m - 1)
  have h1 :
      aPlus * algDegDescFactorial lam (aPlus * a + (r : B)) k * a =
        ∑ m ∈ Finset.range (k + 1),
          cA m • (algDegDescFactorial lam (aPlus * a + (r : B)) (m + 1) +
            ((m : R) * lam - (r : R)) • algDegDescFactorial lam (aPlus * a + (r : B)) m) := by
    rw [← number_mul_algDegDescFactorial_add_sub_one hcomm lam r k,
      algDegDescFactorial_number_add_sub_one_eq_sum lam r k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_smul_comm, number_mul_algDegDescFactorial_add_eq_succ_add]
  have hmterm :
      ∑ m ∈ Finset.range (k + 1), (cA m * (m : R) * lam) •
          algDegDescFactorial lam (aPlus * a + (r : B)) m =
        ∑ m ∈ Finset.range (k + 1), cB m •
          algDegDescFactorial lam (aPlus * a + (r : B)) (m + 1) := by
    rw [Finset.sum_range_succ' _ k, Nat.cast_zero, mul_zero, zero_mul, zero_smul, add_zero,
      Finset.sum_range_succ _ k,
      show cB k • algDegDescFactorial lam (aPlus * a + (r : B)) (k + 1) = 0 by
        dsimp only [cB]
        have hz : (k : R) * ((k - 1).choose k : R) = 0 := by
          cases k with
          | zero => simp
          | succ k' => simp
        rw [show lam * (k : R) * ((k - 1).choose k : R) = lam * ((k : R) * ((k - 1).choose k : R))
          by ring, hz, mul_zero, zero_mul, zero_mul, zero_smul],
      add_zero]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmk : m < k := Finset.mem_range.mp hm
    congr 1
    dsimp only [cA, cB]
    have hch := choose_mul_succ_eq (R := R) hmk
    have hpow : (-1 : R) ^ (k - (m + 1)) = (-1 : R) ^ (k - m - 1) := by rw [Nat.sub_sub]
    rw [hpow, show k - (m + 1) = k - m - 1 by omega]
    calc (k.choose (m + 1) : R) * (-1 : R) ^ (k - m - 1) *
            degAscFactorial lam (1 : R) (k - m - 1) * ((m + 1 : ℕ) : R) * lam
        = lam * ((k.choose (m + 1) : R) * ((m + 1 : ℕ) : R)) *
            degAscFactorial lam (1 : R) (k - m - 1) * (-1 : R) ^ (k - m - 1) := by ring
      _ = lam * ((k : R) * ((k - 1).choose m : R)) *
            degAscFactorial lam (1 : R) (k - m - 1) * (-1 : R) ^ (k - m - 1) := by rw [hch]
      _ = _ := by ring
  have hmid :
      aPlus * algDegDescFactorial lam (aPlus * a + (r : B)) k * a =
        ∑ m ∈ Finset.range (k + 1),
          (cA m • algDegDescFactorial lam (aPlus * a + (r : B)) (m + 1) +
            cB m • algDegDescFactorial lam (aPlus * a + (r : B)) (m + 1) -
            ((r : R) * cA m) • algDegDescFactorial lam (aPlus * a + (r : B)) m) := by
    rw [h1]
    simp_rw [smul_add, smul_smul, Finset.sum_add_distrib]
    have hsplit :
        ∑ m ∈ Finset.range (k + 1), (cA m * ((m : R) * lam - (r : R))) •
            algDegDescFactorial lam (aPlus * a + (r : B)) m =
          (∑ m ∈ Finset.range (k + 1), (cA m * (m : R) * lam) •
              algDegDescFactorial lam (aPlus * a + (r : B)) m) -
            ∑ m ∈ Finset.range (k + 1), ((r : R) * cA m) •
              algDegDescFactorial lam (aPlus * a + (r : B)) m := by
      have hsub :
          ∑ m ∈ Finset.range (k + 1), (cA m * ((m : R) * lam - (r : R))) •
              algDegDescFactorial lam (aPlus * a + (r : B)) m =
            ∑ m ∈ Finset.range (k + 1), ((cA m * (m : R) * lam) •
                algDegDescFactorial lam (aPlus * a + (r : B)) m -
              ((r : R) * cA m) • algDegDescFactorial lam (aPlus * a + (r : B)) m) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← sub_smul]
        congr 1
        ring
      rw [hsub, Finset.sum_sub_distrib]
    rw [hsplit, hmterm, ← add_sub_assoc, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have hnorm :
      ∑ m ∈ Finset.range (k + 1),
          (cA m • algDegDescFactorial lam (aPlus * a + (r : B)) (m + 1) +
            cB m • algDegDescFactorial lam (aPlus * a + (r : B)) (m + 1) -
            ((r : R) * cA m) • algDegDescFactorial lam (aPlus * a + (r : B)) m) =
        ∑ q ∈ Finset.range (k + 2),
          (∑ m ∈ Finset.range (k + 1),
            (cA m * (degRStirlingSecond r lam ((m + 1 : ℕ) + r) ((q : ℤ) + r) -
                (r : R) * degRStirlingSecond r lam ((m : ℤ) + r) ((q : ℤ) + r)) +
              cB m * degRStirlingSecond r lam ((m + 1 : ℕ) + r) ((q : ℤ) + r))) •
            (aPlus ^ q * a ^ q) := by
    have hinner :
        ∑ m ∈ Finset.range (k + 1),
            (cA m • algDegDescFactorial lam (aPlus * a + (r : B)) (m + 1) +
              cB m • algDegDescFactorial lam (aPlus * a + (r : B)) (m + 1) -
              ((r : R) * cA m) • algDegDescFactorial lam (aPlus * a + (r : B)) m) =
          ∑ m ∈ Finset.range (k + 1),
            ∑ q ∈ Finset.range (k + 2),
              (cA m * (degRStirlingSecond r lam ((m + 1 : ℕ) + r) ((q : ℤ) + r) -
                  (r : R) * degRStirlingSecond r lam ((m : ℤ) + r) ((q : ℤ) + r)) +
                cB m * degRStirlingSecond r lam ((m + 1 : ℕ) + r) ((q : ℤ) + r)) •
                (aPlus ^ q * a ^ q) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [algDegDescFactorial_number_add_eq_sum hcomm lam r (m + 1),
        algDegDescFactorial_number_add_eq_sum hcomm lam r m,
        Finset.smul_sum, Finset.smul_sum, Finset.smul_sum,
        Finset.sum_subset (Finset.range_mono (show m + 2 ≤ k + 2 by omega)),
        Finset.sum_subset (Finset.range_mono (show m + 2 ≤ k + 2 by omega)),
        Finset.sum_subset (Finset.range_mono (show m + 1 ≤ k + 2 by omega))]
      · rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [smul_smul, smul_smul, smul_smul, ← add_smul, ← sub_smul]
        congr 1
        ring
      · intro q _ hq
        have hmq : (m : ℤ) + r < (q : ℤ) + r := by
          rw [Finset.mem_range, not_lt] at hq
          omega
        rw [degRStirlingSecond_eq_zero_of_lt r lam hmq, zero_smul, smul_zero]
      · intro q _ hq
        have hmq : ((m + 1 : ℕ) : ℤ) + r < (q : ℤ) + r := by
          rw [Finset.mem_range, not_lt] at hq
          omega
        rw [degRStirlingSecond_eq_zero_of_lt r lam hmq, zero_smul, smul_zero]
      · intro q _ hq
        have hmq : ((m + 1 : ℕ) : ℤ) + r < (q : ℤ) + r := by
          rw [Finset.mem_range, not_lt] at hq
          omega
        rw [degRStirlingSecond_eq_zero_of_lt r lam hmq, zero_smul, smul_zero]
    rw [hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ by rw [Finset.sum_smul]
  have hq0 :
      ∑ m ∈ Finset.range (k + 1),
          (cA m * (degRStirlingSecond r lam ((m + 1 : ℕ) + r) ((0 : ℕ) + (r : ℤ)) -
              (r : R) * degRStirlingSecond r lam ((m : ℤ) + r) ((0 : ℕ) + (r : ℤ))) +
            cB m * degRStirlingSecond r lam ((m + 1 : ℕ) + r) ((0 : ℕ) + (r : ℤ))) = 0 := by
    have hrec0 : ∀ m : ℕ,
        degRStirlingSecond r lam ((m + 1 : ℕ) + r) (0 + (r : ℤ)) =
          ((r : R) - (m : R) * lam) * degRStirlingSecond r lam ((m : ℤ) + r) (r : ℤ) := fun m ↦ by
      have hrec := degRStirlingSecond_succ_recurrence r lam (n := (m : ℤ)) (k := (0 : ℤ))
        (Int.natCast_nonneg m) le_rfl
      have hlt : degRStirlingSecond r lam ((m : ℤ) + r) ((0 : ℤ) + r - 1) = 0 :=
        degRStirlingSecond_eq_zero_of_lt_right r lam (by omega)
      rw [hlt, zero_add] at hrec
      simpa [show (m : ℤ) + r + 1 = ((m + 1 : ℕ) : ℤ) + r by push_cast; ring] using hrec
    have hstep0 :
        ∑ m ∈ Finset.range (k + 1),
            (cA m * (degRStirlingSecond r lam ((m + 1 : ℕ) + r) ((0 : ℕ) + (r : ℤ)) -
                (r : R) * degRStirlingSecond r lam ((m : ℤ) + r) ((0 : ℕ) + (r : ℤ))) +
              cB m * degRStirlingSecond r lam ((m + 1 : ℕ) + r) ((0 : ℕ) + (r : ℤ))) =
          ∑ m ∈ Finset.range (k + 1),
            (cB m * ((r : R) - (m : R) * lam) -
              (m : R) * lam * cA m) * degRStirlingSecond r lam ((m : ℤ) + r) (r : ℤ) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Nat.cast_zero, hrec0 m, zero_add]
      ring
    have hshift0 :
        ∑ m ∈ Finset.range (k + 1),
            cB m * ((r : R) - (m : R) * lam) *
              degRStirlingSecond r lam ((m : ℤ) + r) (r : ℤ) =
          ∑ m ∈ Finset.range (k + 1),
            ((m : R) * lam * cA m) * degRStirlingSecond r lam ((m : ℤ) + r) (r : ℤ) := by
      rw [Finset.sum_range_succ _ k,
        show cB k * ((r : R) - (k : R) * lam) *
            degRStirlingSecond r lam ((k : ℤ) + r) (r : ℤ) = 0 by
          dsimp only [cB]
          have hz : (k : R) * ((k - 1).choose k : R) = 0 := by
            cases k with
            | zero => simp
            | succ k' => simp
          rw [show lam * (k : R) * ((k - 1).choose k : R) =
            lam * ((k : R) * ((k - 1).choose k : R)) by ring, hz, mul_zero, zero_mul,
            zero_mul, zero_mul, zero_mul],
        add_zero, Finset.sum_range_succ' _ k, Nat.cast_zero, zero_mul, zero_mul, zero_mul,
        add_zero]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : m < k := Finset.mem_range.mp hm
      have hrec0m : degRStirlingSecond r lam ((m + 1 : ℕ) + r) (r : ℤ) =
          ((r : R) - (m : R) * lam) * degRStirlingSecond r lam ((m : ℤ) + r) (r : ℤ) := by
        simpa only [zero_add] using hrec0 m
      rw [hrec0m]
      dsimp only [cA, cB]
      have hch := choose_mul_succ_eq (R := R) hmk
      have hpow : (-1 : R) ^ (k - (m + 1)) = (-1 : R) ^ (k - m - 1) := by rw [Nat.sub_sub]
      rw [hpow, show k - (m + 1) = k - m - 1 by omega]
      calc lam * (k : R) * ((k - 1).choose m : R) * degAscFactorial lam (1 : R) (k - m - 1) *
            (-1 : R) ^ (k - m - 1) * ((r : R) - (m : R) * lam) *
            degRStirlingSecond r lam ((m : ℤ) + r) (r : ℤ)
          = lam * ((k : R) * ((k - 1).choose m : R)) *
              degAscFactorial lam (1 : R) (k - m - 1) * (-1 : R) ^ (k - m - 1) *
              (((r : R) - (m : R) * lam) * degRStirlingSecond r lam ((m : ℤ) + r) (r : ℤ)) := by
              ring
        _ = lam * ((k.choose (m + 1) : R) * ((m + 1 : ℕ) : R)) *
              degAscFactorial lam (1 : R) (k - m - 1) * (-1 : R) ^ (k - m - 1) *
              (((r : R) - (m : R) * lam) * degRStirlingSecond r lam ((m : ℤ) + r) (r : ℤ)) := by
              rw [← hch]
        _ = ((m + 1 : ℕ) : R) * lam *
              ((k.choose (m + 1) : R) * (-1 : R) ^ (k - m - 1) *
                degAscFactorial lam (1 : R) (k - m - 1)) *
              (((r : R) - (m : R) * lam) * degRStirlingSecond r lam ((m : ℤ) + r) (r : ℤ)) := by
              ring
    rw [hstep0]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, hshift0, sub_self]
  rw [hmid, hnorm, Finset.sum_range_succ' _ (k + 1), hq0, zero_smul, add_zero]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpk : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  congr 1
  rw [sum_Icc_natCast p k]
  have hsub : Finset.Icc p k ⊆ Finset.range (k + 1) := fun m hm ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
    dsimp only [cA, cB]
    rw [intChoose_nat_nat, Int.cast_natCast, show ((k : ℤ) - (m : ℤ)).toNat = k - m by omega,
      show ((k : ℤ) - (m : ℤ) - 1).toNat = k - m - 1 by omega,
      show ((m + 1 : ℕ) : ℤ) + (r : ℤ) = (m : ℤ) + 1 + r by push_cast; ring,
      show ((p + 1 : ℕ) : ℤ) + (r : ℤ) = (p : ℤ) + 1 + r by push_cast; ring]
    cases k with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    | succ k' =>
      have hch2 : (intChoose (((k' + 1 : ℕ) : ℤ) - 1) (m : ℤ) : R) = (k'.choose m : R) := by
        rw [show ((k' + 1 : ℕ) : ℤ) - 1 = (k' : ℤ) by push_cast; ring, intChoose_nat_nat,
          Int.cast_natCast]
      rw [Nat.succ_sub_one, hch2]
  · intro m hm hnot
    have hmp : m < p := by
      rw [Finset.mem_range] at hm
      rw [Finset.mem_Icc, not_and] at hnot
      omega
    rw [degRStirlingSecond_eq_zero_of_lt r lam (by omega),
      degRStirlingSecond_eq_zero_of_lt r lam (by omega)]
    ring

/-- Direct bosonic normal-ordering identity
$a^+ (\hat{n} + r)_{k, \lambda} a = \sum_{p=0}^{k} {k + r \brace p + r}_{r, \lambda}
(a^+)^{p + 1} a^{p + 1}$ for any bosonic pair $a a^+ - a^+ a = 1$ in an associative $R$-algebra
$B$. -/
theorem create_mul_algDegDescFactorial_number_add_mul_annihilate_eq_sum {a aPlus : B}
    (hcomm : a * aPlus - aPlus * a = 1) (lam : R) (r k : ℕ) :
    aPlus * algDegDescFactorial lam (aPlus * a + (r : B)) k * a =
      ∑ p ∈ Finset.range (k + 1),
        degRStirlingSecond r lam ((k : ℤ) + r) ((p : ℤ) + r) •
          (aPlus ^ (p + 1) * a ^ (p + 1)) := by
  rw [algDegDescFactorial_number_add_eq_sum hcomm lam r k, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc aPlus, ← pow_succ', mul_assoc, ← pow_succ]

end GeneralBoson

section SpecializationsAndTheorem9

/-- Fock-space repaired backward normal-ordering expansion of
$a^+ (\hat{n} + r)_{k, \lambda} a$ into normal-ordered powers $(a^+)^{p + 1} a^{p + 1}$ for
$\lambda \in \mathbb{C}$ and $r, k \in \mathbb{N}$. -/
theorem bosonCreate_mul_algDegDescFactorial_bosonNumber_add_mul_annihilate_eq_sum_rec
    (lam : ℂ) (r k : ℕ) :
    bosonCreate *
        algDegDescFactorial lam (bosonNumber + (r : Module.End ℂ FockSpace)) k * bosonAnnihilate =
      ∑ p ∈ Finset.range (k + 1),
        (∑ m ∈ Finset.Icc (p : ℤ) (k : ℤ),
          ((intChoose k m : ℂ) * (-1 : ℂ) ^ ((k : ℤ) - m).toNat *
              degAscFactorial lam (1 : ℂ) ((k : ℤ) - m).toNat *
              (degRStirlingSecond r lam (m + 1 + r) ((p : ℤ) + 1 + r) -
                (r : ℂ) * degRStirlingSecond r lam (m + r) ((p : ℤ) + 1 + r)) +
            lam * (k : ℂ) * (intChoose ((k : ℤ) - 1) m : ℂ) *
              degAscFactorial lam (1 : ℂ) ((k : ℤ) - m - 1).toNat *
              (-1 : ℂ) ^ ((k : ℤ) - m - 1).toNat *
              degRStirlingSecond r lam (m + 1 + r) ((p : ℤ) + 1 + r))) •
          (bosonCreate ^ (p + 1) * bosonAnnihilate ^ (p + 1)) := by
  rw [bosonNumber_eq_create_mul_annihilate]
  exact create_mul_algDegDescFactorial_number_add_mul_annihilate_eq_sum_rec
    bosonAnnihilate_mul_bosonCreate_sub lam r k

/-- Direct Fock-space normal-ordering expansion of $a^+ (\hat{n} + r)_{k, \lambda} a$ into
normal-ordered powers $(a^+)^{p + 1} a^{p + 1}$ for $\lambda \in \mathbb{C}$ and
$r, k \in \mathbb{N}$. -/
theorem bosonCreate_mul_algDegDescFactorial_bosonNumber_add_mul_annihilate_eq_sum
    (lam : ℂ) (r k : ℕ) :
    bosonCreate *
        algDegDescFactorial lam (bosonNumber + (r : Module.End ℂ FockSpace)) k * bosonAnnihilate =
      ∑ p ∈ Finset.range (k + 1),
        degRStirlingSecond r lam ((k : ℤ) + r) ((p : ℤ) + r) •
          (bosonCreate ^ (p + 1) * bosonAnnihilate ^ (p + 1)) := by
  rw [bosonNumber_eq_create_mul_annihilate]
  exact create_mul_algDegDescFactorial_number_add_mul_annihilate_eq_sum
    bosonAnnihilate_mul_bosonCreate_sub lam r k

/-- Universal Weyl-algebra repaired backward normal-ordering expansion of
$a^+ (\hat{n} + r)_{k, \lambda} a$ into normal-ordered powers $(a^+)^{p + 1} a^{p + 1}$ over
any commutative ring $R$. -/
theorem weylCreate_mul_algDegDescFactorial_weylNumber_add_mul_annihilate_eq_sum_rec
    {R : Type*} [CommRing R] (lam : R) (r k : ℕ) :
    weylCreate R *
        algDegDescFactorial lam (weylNumber R + (r : WeylAlgebra R Unit)) k * weylAnnihilate R =
      ∑ p ∈ Finset.range (k + 1),
        (∑ m ∈ Finset.Icc (p : ℤ) (k : ℤ),
          ((intChoose k m : R) * (-1 : R) ^ ((k : ℤ) - m).toNat *
              degAscFactorial lam (1 : R) ((k : ℤ) - m).toNat *
              (degRStirlingSecond r lam (m + 1 + r) ((p : ℤ) + 1 + r) -
                (r : R) * degRStirlingSecond r lam (m + r) ((p : ℤ) + 1 + r)) +
            lam * (k : R) * (intChoose ((k : ℤ) - 1) m : R) *
              degAscFactorial lam (1 : R) ((k : ℤ) - m - 1).toNat *
              (-1 : R) ^ ((k : ℤ) - m - 1).toNat *
              degRStirlingSecond r lam (m + 1 + r) ((p : ℤ) + 1 + r))) •
          (weylCreate R ^ (p + 1) * weylAnnihilate R ^ (p + 1)) := by
  rw [weylNumber_def]
  exact create_mul_algDegDescFactorial_number_add_mul_annihilate_eq_sum_rec
    (weylAnnihilate_mul_weylCreate_sub R) lam r k

/-- Direct universal Weyl-algebra normal-ordering expansion of
$a^+ (\hat{n} + r)_{k, \lambda} a$ into normal-ordered powers $(a^+)^{p + 1} a^{p + 1}$ over
any commutative ring $R$. -/
theorem weylCreate_mul_algDegDescFactorial_weylNumber_add_mul_annihilate_eq_sum
    {R : Type*} [CommRing R] (lam : R) (r k : ℕ) :
    weylCreate R *
        algDegDescFactorial lam (weylNumber R + (r : WeylAlgebra R Unit)) k * weylAnnihilate R =
      ∑ p ∈ Finset.range (k + 1),
        degRStirlingSecond r lam ((k : ℤ) + r) ((p : ℤ) + r) •
          (weylCreate R ^ (p + 1) * weylAnnihilate R ^ (p + 1)) := by
  rw [weylNumber_def]
  exact create_mul_algDegDescFactorial_number_add_mul_annihilate_eq_sum
    (weylAnnihilate_mul_weylCreate_sub R) lam r k

/-- Sharp repaired backward recurrence for degenerate $r$-Stirling numbers of the second kind over
any commutative ring $R$: for $p, k \in \mathbb{Z}$ with $0 \le p \le k$,
${k + r \brace p + r}_{r, \lambda} =
\sum_{m=p}^{k} \left[\binom{k}{m} (-1)^{k - m} \langle 1 \rangle_{k - m, \lambda}
\left({m + 1 + r \brace p + 1 + r}_{r, \lambda} - r {m + r \brace p + 1 + r}_{r, \lambda}\right)
+ \lambda k \binom{k - 1}{m} \langle 1 \rangle_{k - m - 1, \lambda} (-1)^{k - m - 1}
{m + 1 + r \brace p + 1 + r}_{r, \lambda}\right]$. -/
theorem degRStirlingSecond_eq_sum_succ {R : Type*} [CommRing R] (r : ℕ) (lam : R) {p k : ℤ}
    (hp : 0 ≤ p) (hpk : p ≤ k) :
    degRStirlingSecond r lam (k + r) (p + r) =
      ∑ m ∈ Finset.Icc p k,
        ((intChoose k m : R) * (-1 : R) ^ (k - m).toNat *
            degAscFactorial lam 1 (k - m).toNat *
            (degRStirlingSecond r lam (m + 1 + r) (p + 1 + r) -
              (r : R) * degRStirlingSecond r lam (m + r) (p + 1 + r)) +
          lam * (k : R) * (intChoose (k - 1) m : R) *
            degAscFactorial lam 1 (k - m - 1).toNat *
            (-1 : R) ^ (k - m - 1).toNat *
            degRStirlingSecond r lam (m + 1 + r) (p + 1 + r)) := by
  have hk : 0 ≤ k := le_trans hp hpk
  lift p to ℕ using hp
  lift k to ℕ using hk
  have hpk_nat : p ≤ k := by exact_mod_cast hpk
  let f : ℕ → R := fun q ↦
    if q = 0 then 0 else degRStirlingSecond r lam ((k : ℤ) + r) (((q - 1 : ℕ) : ℤ) + r)
  let g : ℕ → R := fun q ↦
    if q = 0 then 0
    else ∑ m ∈ Finset.Icc (((q - 1 : ℕ) : ℤ)) (k : ℤ),
      ((intChoose k m : R) * (-1 : R) ^ ((k : ℤ) - m).toNat *
          degAscFactorial lam (1 : R) ((k : ℤ) - m).toNat *
          (degRStirlingSecond r lam (m + 1 + r) (((q - 1 : ℕ) : ℤ) + 1 + r) -
            (r : R) * degRStirlingSecond r lam (m + r) (((q - 1 : ℕ) : ℤ) + 1 + r)) +
        lam * (k : R) * (intChoose ((k : ℤ) - 1) m : R) *
          degAscFactorial lam (1 : R) ((k : ℤ) - m - 1).toNat *
          (-1 : R) ^ ((k : ℤ) - m - 1).toNat *
          degRStirlingSecond r lam (m + 1 + r) (((q - 1 : ℕ) : ℤ) + 1 + r))
  have hf_sum :
      ∑ q ∈ Finset.range (k + 2), f q • (weylCreate R ^ q * weylAnnihilate R ^ q) =
        ∑ q ∈ Finset.range (k + 1),
          degRStirlingSecond r lam ((k : ℤ) + r) ((q : ℤ) + r) •
            (weylCreate R ^ (q + 1) * weylAnnihilate R ^ (q + 1)) := by
    rw [Finset.sum_range_succ' _ (k + 1)]
    have h0 : f 0 • (weylCreate R ^ 0 * weylAnnihilate R ^ 0) = 0 := by simp [f]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp [f]
  have hg_sum :
      ∑ q ∈ Finset.range (k + 2), g q • (weylCreate R ^ q * weylAnnihilate R ^ q) =
        ∑ q ∈ Finset.range (k + 1),
          (∑ m ∈ Finset.Icc (q : ℤ) (k : ℤ),
            ((intChoose k m : R) * (-1 : R) ^ ((k : ℤ) - m).toNat *
                degAscFactorial lam (1 : R) ((k : ℤ) - m).toNat *
                (degRStirlingSecond r lam (m + 1 + r) ((q : ℤ) + 1 + r) -
                  (r : R) * degRStirlingSecond r lam (m + r) ((q : ℤ) + 1 + r)) +
              lam * (k : R) * (intChoose ((k : ℤ) - 1) m : R) *
                degAscFactorial lam (1 : R) ((k : ℤ) - m - 1).toNat *
                (-1 : R) ^ ((k : ℤ) - m - 1).toNat *
                degRStirlingSecond r lam (m + 1 + r) ((q : ℤ) + 1 + r))) •
            (weylCreate R ^ (q + 1) * weylAnnihilate R ^ (q + 1)) := by
    rw [Finset.sum_range_succ' _ (k + 1)]
    have h0 : g 0 • (weylCreate R ^ 0 * weylAnnihilate R ^ 0) = 0 := by simp [g]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp [g]
  have heq :
      ∑ q ∈ Finset.range (k + 2), f q • (weylCreate R ^ q * weylAnnihilate R ^ q) =
        ∑ q ∈ Finset.range (k + 2), g q • (weylCreate R ^ q * weylAnnihilate R ^ q) := by
    rw [hf_sum, hg_sum,
      ← weylCreate_mul_algDegDescFactorial_weylNumber_add_mul_annihilate_eq_sum lam r k,
      weylCreate_mul_algDegDescFactorial_weylNumber_add_mul_annihilate_eq_sum_rec lam r k]
  have hcoeff := eq_of_sum_smul_weylCreate_pow_mul_weylAnnihilate_pow_eq heq
    (show p + 1 < k + 2 by omega)
  simpa [f, g] using hcoeff

/-- Split-sum variant of the repaired backward recurrence over any commutative ring $R$, where
the second sum runs strictly over $p \le m \le k - 1$ so $0 \le k - m - 1$ holds on every
summand. -/
theorem degRStirlingSecond_eq_sum_succ_split {R : Type*} [CommRing R] (r : ℕ) (lam : R) {p k : ℤ}
    (hp : 0 ≤ p) (hpk : p ≤ k) :
    degRStirlingSecond r lam (k + r) (p + r) =
      (∑ m ∈ Finset.Icc p k,
        (intChoose k m : R) * (-1 : R) ^ (k - m).toNat *
          degAscFactorial lam 1 (k - m).toNat *
          (degRStirlingSecond r lam (m + 1 + r) (p + 1 + r) -
            (r : R) * degRStirlingSecond r lam (m + r) (p + 1 + r))) +
      lam * (k : R) * ∑ m ∈ Finset.Icc p (k - 1),
        (intChoose (k - 1) m : R) *
          degAscFactorial lam 1 (k - m - 1).toNat *
          (-1 : R) ^ (k - m - 1).toNat *
          degRStirlingSecond r lam (m + 1 + r) (p + 1 + r) := by
  rw [degRStirlingSecond_eq_sum_succ r lam hp hpk, Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  have hk : 0 ≤ k := le_trans hp hpk
  rcases eq_or_lt_of_le hpk with rfl | hlt
  · have hk' : Finset.Icc p p = {p} := Finset.Icc_self p
    have hempty : Finset.Icc p (p - 1) = ∅ := by
      ext z
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    have hch : (p : R) * (intChoose (p - 1) p : R) = 0 := by
      simpa using congrArg (Int.cast (R := R)) (mul_intChoose_sub_one_self hk)
    rw [hk', hempty, Finset.sum_singleton, Finset.sum_empty, mul_assoc lam (p : R), hch,
      mul_zero, zero_mul, zero_mul, zero_mul]
  · have hins : Finset.Icc p k = insert k (Finset.Icc p (k - 1)) := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hknot : k ∉ Finset.Icc p (k - 1) := by
      simp only [Finset.mem_Icc]
      omega
    have hch : (k : R) * (intChoose (k - 1) k : R) = 0 := by
      simpa using congrArg (Int.cast (R := R)) (mul_intChoose_sub_one_self hk)
    rw [hins, Finset.sum_insert hknot, mul_assoc lam (k : R), hch, mul_zero, zero_mul, zero_mul,
      zero_mul, zero_add]
    refine Finset.sum_congr rfl fun m _ ↦ by ring

/-- Natural-indexed specialization of the repaired backward recurrence for degenerate $r$-Stirling
numbers of the second kind over any commutative ring $R$ for $p \le k$. -/
theorem degRStirlingSecond_eq_sum_succ_nat {R : Type*} [CommRing R] (r : ℕ) (lam : R) {p k : ℕ}
    (hpk : p ≤ k) :
    degRStirlingSecond r lam ((k : ℤ) + r) ((p : ℤ) + r) =
      (∑ m ∈ Finset.Icc p k,
        (k.choose m : R) * (-1 : R) ^ (k - m) * degAscFactorial lam 1 (k - m) *
          (degRStirlingSecond r lam ((m : ℤ) + 1 + r) ((p : ℤ) + 1 + r) -
            (r : R) * degRStirlingSecond r lam ((m : ℤ) + r) ((p : ℤ) + 1 + r))) +
      lam * (k : R) * ∑ m ∈ Finset.Icc p (k - 1),
        ((k - 1).choose m : R) * degAscFactorial lam 1 (k - m - 1) *
          (-1 : R) ^ (k - m - 1) *
          degRStirlingSecond r lam ((m : ℤ) + 1 + r) ((p : ℤ) + 1 + r) := by
  rw [degRStirlingSecond_eq_sum_succ_split r lam (Int.natCast_nonneg p) (by exact_mod_cast hpk),
    sum_Icc_natCast p k]
  congr 1
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [intChoose_nat_nat, Int.cast_natCast, show ((k : ℤ) - (m : ℤ)).toNat = k - m by omega]
  · cases k with
    | zero =>
      simp only [Nat.cast_zero, Int.cast_zero, mul_zero, zero_mul]
    | succ k' =>
      rw [Nat.succ_sub_one, show ((k' + 1 : ℕ) : ℤ) - 1 = (k' : ℤ) by push_cast; ring,
        sum_Icc_natCast p k', Int.cast_natCast]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      rw [intChoose_nat_nat, Int.cast_natCast,
        show (((k' + 1 : ℕ) : ℤ) - (m : ℤ) - 1).toNat = k' + 1 - m - 1 by omega]

end SpecializationsAndTheorem9

section Counterexamples

private lemma degRStirlingSecond_two_real (r : ℕ) (n k : ℤ) (v : ℤ)
    (hv : degRStirlingSecond r (2 : ℤ) n k = v) :
    degRStirlingSecond r (2 : ℝ) n k = (v : ℝ) := by
  have h := congrArg (Int.castRingHom ℝ) hv
  rw [RingHom.map_degRStirlingSecond] at h
  simpa using h

private lemma degAscFactorial_two_real (n : ℕ) (v : ℤ)
    (hv : degAscFactorial (2 : ℤ) 1 n = v) :
    degAscFactorial (2 : ℝ) 1 n = (v : ℝ) := by
  have h := congrArg (Int.castRingHom ℝ) hv
  rw [RingHom.map_degAscFactorial] at h
  simpa using h

/-- Explicit real counterexample showing that the printed upper index `m + 1 + 1` in place of
`m + 1 + r` makes the backward identity false at $r = 3$, $\lambda = 2$, $k = 1$, $p = 0$. -/
theorem theorem9_printed_upper_index_false :
    let r : ℕ := 3
    let lam : ℝ := 2
    let k : ℤ := 1
    let p : ℤ := 0
    0 ≤ p ∧ p ≤ k ∧
      degRStirlingSecond r lam (k + r) (p + r) = 3 ∧
      (∑ m ∈ Finset.Icc p k,
        ((intChoose k m : ℝ) * (-1 : ℝ) ^ (k - m).toNat *
            degAscFactorial lam 1 (k - m).toNat *
            (degRStirlingSecond r lam (m + 1 + r) (p + 1 + r) -
              (r : ℝ) * degRStirlingSecond r lam (m + r) (p + 1 + r)) +
          lam * (k : ℝ) * (intChoose (k - 1) m : ℝ) *
            degAscFactorial lam 1 (k - m - 1).toNat *
            (-1 : ℝ) ^ (k - m - 1).toNat *
            degRStirlingSecond r lam (m + 1 + 1) (p + 1 + r))) = 1 ∧
      degRStirlingSecond r lam (k + r) (p + r) ≠
        ∑ m ∈ Finset.Icc p k,
          ((intChoose k m : ℝ) * (-1 : ℝ) ^ (k - m).toNat *
              degAscFactorial lam 1 (k - m).toNat *
              (degRStirlingSecond r lam (m + 1 + r) (p + 1 + r) -
                (r : ℝ) * degRStirlingSecond r lam (m + r) (p + 1 + r)) +
            lam * (k : ℝ) * (intChoose (k - 1) m : ℝ) *
              degAscFactorial lam 1 (k - m - 1).toNat *
              (-1 : ℝ) ^ (k - m - 1).toNat *
              degRStirlingSecond r lam (m + 1 + 1) (p + 1 + r)) := by
  intro r lam k p
  have hlhs : degRStirlingSecond r lam (k + r) (p + r) = 3 := by
    simpa [r, lam, k, p] using degRStirlingSecond_two_real 3 4 3 3 (by decide)
  have hrhs :
      (∑ m ∈ Finset.Icc p k,
        ((intChoose k m : ℝ) * (-1 : ℝ) ^ (k - m).toNat *
            degAscFactorial lam 1 (k - m).toNat *
            (degRStirlingSecond r lam (m + 1 + r) (p + 1 + r) -
              (r : ℝ) * degRStirlingSecond r lam (m + r) (p + 1 + r)) +
          lam * (k : ℝ) * (intChoose (k - 1) m : ℝ) *
            degAscFactorial lam 1 (k - m - 1).toNat *
            (-1 : ℝ) ^ (k - m - 1).toNat *
            degRStirlingSecond r lam (m + 1 + 1) (p + 1 + r))) = 1 := by
    dsimp only [r, lam, k, p]
    rw [show Finset.Icc (0 : ℤ) 1 = {0, 1} by decide, Finset.sum_pair (by decide)]
    have h44 : degRStirlingSecond 3 (2 : ℝ) 4 4 = 1 := by
      simpa using degRStirlingSecond_two_real 3 4 4 1 (by decide)
    have h34 : degRStirlingSecond 3 (2 : ℝ) 3 4 = 0 := by
      simpa using degRStirlingSecond_two_real 3 3 4 0 (by decide)
    have h54 : degRStirlingSecond 3 (2 : ℝ) 5 4 = 5 := by
      simpa using degRStirlingSecond_two_real 3 5 4 5 (by decide)
    have h24 : degRStirlingSecond 3 (2 : ℝ) 2 4 = 0 := by
      simpa using degRStirlingSecond_two_real 3 2 4 0 (by decide)
    norm_num [intChoose_zero_right, intChoose_self (by norm_num : (0 : ℤ) ≤ 1),
      intChoose_eq_zero_of_lt (by norm_num : (0 : ℤ) ≤ 0) (by norm_num : (0 : ℤ) < 1),
      h44, h34, h54, h24]
  refine ⟨by norm_num, by norm_num, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

/-- Explicit real counterexample showing that replacing the degenerate rising factorial
`degAscFactorial lam 1 (k - m - 1).toNat` by the ordinary rising factorial
`(ascPochhammer ℝ (k - m - 1).toNat).eval 1` fails even at $r = 1$, $\lambda = 2$, $k = 3$,
$p = 0$. -/
theorem theorem9_printed_nondegenerate_rising_false :
    let r : ℕ := 1
    let lam : ℝ := 2
    let k : ℤ := 3
    let p : ℤ := 0
    0 ≤ p ∧ p ≤ k ∧
      degRStirlingSecond r lam (k + r) (p + r) = 3 ∧
      (∑ m ∈ Finset.Icc p k,
        ((intChoose k m : ℝ) * (-1 : ℝ) ^ (k - m).toNat *
            degAscFactorial lam 1 (k - m).toNat *
            (degRStirlingSecond r lam (m + 1 + r) (p + 1 + r) -
              (r : ℝ) * degRStirlingSecond r lam (m + r) (p + 1 + r)) +
          lam * (k : ℝ) * (intChoose (k - 1) m : ℝ) *
            ((ascPochhammer ℝ (k - m - 1).toNat).eval 1) *
            (-1 : ℝ) ^ (k - m - 1).toNat *
            degRStirlingSecond r lam (m + 1 + r) (p + 1 + r))) = -3 ∧
      degRStirlingSecond r lam (k + r) (p + r) ≠
        ∑ m ∈ Finset.Icc p k,
          ((intChoose k m : ℝ) * (-1 : ℝ) ^ (k - m).toNat *
              degAscFactorial lam 1 (k - m).toNat *
              (degRStirlingSecond r lam (m + 1 + r) (p + 1 + r) -
                (r : ℝ) * degRStirlingSecond r lam (m + r) (p + 1 + r)) +
            lam * (k : ℝ) * (intChoose (k - 1) m : ℝ) *
              ((ascPochhammer ℝ (k - m - 1).toNat).eval 1) *
              (-1 : ℝ) ^ (k - m - 1).toNat *
              degRStirlingSecond r lam (m + 1 + r) (p + 1 + r)) := by
  intro r lam k p
  have hlhs : degRStirlingSecond r lam (k + r) (p + r) = 3 := by
    simpa [r, lam, k, p] using degRStirlingSecond_two_real 1 4 1 3 (by decide)
  have hrhs :
      (∑ m ∈ Finset.Icc p k,
        ((intChoose k m : ℝ) * (-1 : ℝ) ^ (k - m).toNat *
            degAscFactorial lam 1 (k - m).toNat *
            (degRStirlingSecond r lam (m + 1 + r) (p + 1 + r) -
              (r : ℝ) * degRStirlingSecond r lam (m + r) (p + 1 + r)) +
          lam * (k : ℝ) * (intChoose (k - 1) m : ℝ) *
            ((ascPochhammer ℝ (k - m - 1).toNat).eval 1) *
            (-1 : ℝ) ^ (k - m - 1).toNat *
            degRStirlingSecond r lam (m + 1 + r) (p + 1 + r))) = -3 := by
    dsimp only [r, lam, k, p]
    rw [show Finset.Icc (0 : ℤ) 3 = {0, 1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have h12 : degRStirlingSecond 1 (2 : ℝ) 1 2 = 0 := by
      simpa using degRStirlingSecond_two_real 1 1 2 0 (by decide)
    have h22 : degRStirlingSecond 1 (2 : ℝ) 2 2 = 1 := by
      simpa using degRStirlingSecond_two_real 1 2 2 1 (by decide)
    have h32 : degRStirlingSecond 1 (2 : ℝ) 3 2 = 1 := by
      simpa using degRStirlingSecond_two_real 1 3 2 1 (by decide)
    have h42 : degRStirlingSecond 1 (2 : ℝ) 4 2 = -3 := by
      simpa using degRStirlingSecond_two_real 1 4 2 (-3) (by decide)
    have h52 : degRStirlingSecond 1 (2 : ℝ) 5 2 = 15 := by
      simpa using degRStirlingSecond_two_real 1 5 2 15 (by decide)
    have hda2 : degAscFactorial (2 : ℝ) 1 2 = 3 := by
      simpa using degAscFactorial_two_real 2 3 (by decide)
    have hda3 : degAscFactorial (2 : ℝ) 1 3 = 15 := by
      simpa using degAscFactorial_two_real 3 15 (by decide)
    have hc31 : intChoose 3 1 = 3 := by
      rw [show (1 : ℤ) = (1 : ℕ) by rfl, show (3 : ℤ) = (3 : ℕ) by rfl, intChoose_nat_nat]
      norm_num
    have hc32 : intChoose 3 2 = 3 := by
      rw [show (2 : ℤ) = (2 : ℕ) by rfl, show (3 : ℤ) = (3 : ℕ) by rfl, intChoose_nat_nat]
      norm_num
    have hc21 : intChoose 2 1 = 2 := by
      rw [show (1 : ℤ) = (1 : ℕ) by rfl, show (2 : ℤ) = (2 : ℕ) by rfl, intChoose_nat_nat]
      norm_num
    have hc23 : intChoose 2 3 = 0 := intChoose_eq_zero_of_lt (by norm_num) (by norm_num)
    have hap2 : (ascPochhammer ℝ 2).eval 1 = 2 := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, ascPochhammer_succ_right, ascPochhammer_one]
      norm_num
    norm_num [hc31, hc32, hc21, hc23, hda2, hda3, hap2, h12, h22, h32, h42, h52]
  refine ⟨by norm_num, by norm_num, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

end Counterexamples

end Theorem9

end Papers.arxiv_2207_09997
