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

public import Papers.arxiv_2207_09997.RecurrenceRelations

/-!
# Bosonic Recurrence Relations for Unsigned Degenerate $r$-Stirling Numbers of the First Kind

This module formalizes the inverse normal-ordering operator expansions for $(a^+)^{k + 1} a^{k + 1}$
and the resulting recurrence relations for the unsigned degenerate $r$-Stirling numbers of the first
kind over arbitrary commutative rings, together with a joint intended-domain separation and
non-vacuity benchmark, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_09997.create_pow_succ_mul_annihilate_pow_succ_eq_sum_rec`,
  `Papers.arxiv_2207_09997.bosonCreate_pow_succ_mul_bosonAnnihilate_pow_succ_eq_sum_rec`,
  `Papers.arxiv_2207_09997.weylCreate_pow_succ_mul_weylAnnihilate_pow_succ_eq_sum_rec`:
  recurrence-form expansion of $(a^+)^{k + 1} a^{k + 1}$ into shifted number-operator degenerate
  falling factorials via the unsigned degenerate $r$-Stirling numbers of the first kind with
  explicit alternating sign factors.
- `Papers.arxiv_2207_09997.create_pow_succ_mul_annihilate_pow_succ_eq_sum`,
  `Papers.arxiv_2207_09997.bosonCreate_pow_succ_mul_bosonAnnihilate_pow_succ_eq_sum`,
  `Papers.arxiv_2207_09997.weylCreate_pow_succ_mul_weylAnnihilate_pow_succ_eq_sum`:
  inversion formula for $(a^+)^{k + 1} a^{k + 1}$.
- `Papers.arxiv_2207_09997.signed_unsignedDegRStirlingFirst_succ_eq_sum`,
  `Papers.arxiv_2207_09997.unsignedDegRStirlingFirst_succ_eq_sum`,
  `Papers.arxiv_2207_09997.signed_unsignedDegRStirlingFirst_succ_eq_sum_nat`,
  `Papers.arxiv_2207_09997.unsignedDegRStirlingFirst_succ_eq_sum_nat`: signed and unsigned
  integer-indexed and natural-indexed recurrence relations for unsigned degenerate $r$-Stirling
  numbers of the first kind over any commutative ring $R$.
- `Papers.arxiv_2207_09997.exists_intended_domain_witness`: joint intended-domain witness across
  Fock-space bosonic operators, formal power-series Euler differentiation, parameter
  specialization, and the recurrence relations for degenerate $r$-Stirling numbers of both kinds.

## Source correspondence

Source file: `main.tex` (`arXiv:2207.09997v1`):

- Section 2, Eq. (37) (`main.tex:390--406`):
  `create_pow_succ_mul_annihilate_pow_succ_eq_sum_rec`,
  `bosonCreate_pow_succ_mul_bosonAnnihilate_pow_succ_eq_sum_rec`,
  `weylCreate_pow_succ_mul_weylAnnihilate_pow_succ_eq_sum_rec`.
- Section 2, Eq. (38) (`main.tex:407--411`):
  `create_pow_succ_mul_annihilate_pow_succ_eq_sum`,
  `bosonCreate_pow_succ_mul_bosonAnnihilate_pow_succ_eq_sum`,
  `weylCreate_pow_succ_mul_weylAnnihilate_pow_succ_eq_sum`.
- Section 2, Theorem 10 (`main.tex:413--419`):
  `signed_unsignedDegRStirlingFirst_succ_eq_sum`, `unsignedDegRStirlingFirst_succ_eq_sum`,
  `signed_unsignedDegRStirlingFirst_succ_eq_sum_nat`,
  `unsignedDegRStirlingFirst_succ_eq_sum_nat`.

## Formalization Notes

None in the inverse operator identities and recurrence relations formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2207_09997

open Finset Polynomial
open scoped PowerSeries

/-! ### 1. Inverse operator expansions and first-kind recurrence relations -/

section Theorem10

private lemma sum_Icc_natCast_first {M : Type*} [AddCommMonoid M] (a b : ℕ) (g : ℤ → M) :
    ∑ l ∈ Finset.Icc (a : ℤ) (b : ℤ), g l = ∑ l ∈ Finset.Icc a b, g (l : ℤ) := by
  symm
  refine Finset.sum_bij (fun l _ ↦ (l : ℤ)) ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_Icc] at hl ⊢
    omega
  · intro l₁ _ l₂ _ heq
    omega
  · intro z hz
    rw [Finset.mem_Icc] at hz
    exact ⟨z.toNat, Finset.mem_Icc.mpr (by omega), by omega⟩
  · intro _ _
    rfl

section GeneralBoson

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B]

/-- Recurrence-form bosonic expansion of $(a^+)^{k + 1} a^{k + 1}$ into shifted number-operator
degenerate falling factorials $(\hat{n} + r)_{m, \lambda}$ via unsigned degenerate $r$-Stirling
numbers of the first kind and degenerate rising factorials, for any bosonic pair
$a a^+ - a^+ a = 1$ in an associative $R$-algebra $B$. -/
theorem create_pow_succ_mul_annihilate_pow_succ_eq_sum_rec {a aPlus : B}
    (hcomm : a * aPlus - aPlus * a = 1) (lam : R) (r k : ℕ) :
    aPlus ^ (k + 1) * a ^ (k + 1) =
      ∑ m ∈ Finset.range (k + 2),
        ((∑ l ∈ Finset.Icc ((m : ℤ) - 1) (k : ℤ),
            unsignedDegRStirlingFirst r lam ((k : ℤ) + r) (l + r) *
              (-1 : R) ^ ((k : ℤ) - (m : ℤ) + 1).toNat *
              (intChoose l ((m : ℤ) - 1) : R) *
              degAscFactorial lam (1 : R) (l - (m : ℤ) + 1).toNat) +
          ((m : R) * lam - (r : R)) * ∑ l ∈ Finset.Icc (m : ℤ) (k : ℤ),
            unsignedDegRStirlingFirst r lam ((k : ℤ) + r) (l + r) *
              (-1 : R) ^ ((k : ℤ) - (m : ℤ)).toNat *
              (intChoose l (m : ℤ) : R) *
              degAscFactorial lam (1 : R) (l - (m : ℤ)).toNat) •
          algDegDescFactorial lam (aPlus * a + (r : B)) m := by
  have h0 :
      aPlus ^ (k + 1) * a ^ (k + 1) =
        ∑ l ∈ Finset.range (k + 1),
          ((-1 : R) ^ (k - l) * unsignedDegRStirlingFirst r lam ((k : ℤ) + r) ((l : ℤ) + r)) •
            (aPlus * algDegDescFactorial lam (aPlus * a + (r : B)) l * a) := by
    have hinv := create_pow_mul_annihilate_pow_eq_sum_unsignedDegRStirlingFirst hcomm lam r k
    calc aPlus ^ (k + 1) * a ^ (k + 1)
        = aPlus * (aPlus ^ k * a ^ k) * a := by
            rw [pow_succ', pow_succ]
            simp only [mul_assoc]
      _ = aPlus * (∑ l ∈ Finset.range (k + 1),
            ((-1 : R) ^ (k - l) *
              unsignedDegRStirlingFirst r lam ((k : ℤ) + r) ((l : ℤ) + r)) •
              algDegDescFactorial lam (aPlus * a + (r : B)) l) * a := by rw [hinv]
      _ = _ := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [mul_smul_comm, smul_mul_assoc]
  have h1 :
      ∑ l ∈ Finset.range (k + 1),
          ((-1 : R) ^ (k - l) * unsignedDegRStirlingFirst r lam ((k : ℤ) + r) ((l : ℤ) + r)) •
            (aPlus * algDegDescFactorial lam (aPlus * a + (r : B)) l * a) =
        ∑ l ∈ Finset.range (k + 1),
          ∑ m ∈ Finset.range (k + 1),
            ((-1 : R) ^ (k - m) *
                unsignedDegRStirlingFirst r lam ((k : ℤ) + r) ((l : ℤ) + r) *
                (l.choose m : R) * degAscFactorial lam (1 : R) (l - m)) •
              ((aPlus * a) * algDegDescFactorial lam (aPlus * a + (r : B)) m) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [← number_mul_algDegDescFactorial_add_sub_one hcomm lam r l,
      algDegDescFactorial_number_add_sub_one_eq_sum lam r l, Finset.mul_sum, Finset.smul_sum,
      ← Finset.sum_subset (Finset.range_mono (show l + 1 ≤ k + 1 by omega))]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hml : m ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [mul_smul_comm, smul_smul]
      congr 1
      have hpow : (-1 : R) ^ (k - l) * (-1 : R) ^ (l - m) = (-1 : R) ^ (k - m) := by
        rw [← pow_add, show k - l + (l - m) = k - m by omega]
      calc (-1 : R) ^ (k - l) * unsignedDegRStirlingFirst r lam ((k : ℤ) + r) ((l : ℤ) + r) *
            ((l.choose m : R) * (-1 : R) ^ (l - m) * degAscFactorial lam (1 : R) (l - m))
          = ((-1 : R) ^ (k - l) * (-1 : R) ^ (l - m)) *
              unsignedDegRStirlingFirst r lam ((k : ℤ) + r) ((l : ℤ) + r) *
              (l.choose m : R) * degAscFactorial lam (1 : R) (l - m) := by ring
        _ = _ := by rw [hpow]
    · intro m hm hnot
      rw [Finset.mem_range] at hm
      have hlm : l < m := by
        rw [Finset.mem_range, not_lt] at hnot
        omega
      rw [Nat.choose_eq_zero_of_lt hlm, Nat.cast_zero, mul_zero, zero_mul, zero_smul]
  have h2 :
      ∑ l ∈ Finset.range (k + 1),
          ∑ m ∈ Finset.range (k + 1),
            ((-1 : R) ^ (k - m) *
                unsignedDegRStirlingFirst r lam ((k : ℤ) + r) ((l : ℤ) + r) *
                (l.choose m : R) * degAscFactorial lam (1 : R) (l - m)) •
              ((aPlus * a) * algDegDescFactorial lam (aPlus * a + (r : B)) m) =
        (∑ m ∈ Finset.range (k + 1),
          (∑ l ∈ Finset.Icc m k,
            unsignedDegRStirlingFirst r lam ((k : ℤ) + r) ((l : ℤ) + r) *
              (-1 : R) ^ (k - m) * (l.choose m : R) * degAscFactorial lam (1 : R) (l - m)) •
            algDegDescFactorial lam (aPlus * a + (r : B)) (m + 1)) +
        ∑ m ∈ Finset.range (k + 1),
          (((m : R) * lam - (r : R)) * ∑ l ∈ Finset.Icc m k,
            unsignedDegRStirlingFirst r lam ((k : ℤ) + r) ((l : ℤ) + r) *
              (-1 : R) ^ (k - m) * (l.choose m : R) * degAscFactorial lam (1 : R) (l - m)) •
            algDegDescFactorial lam (aPlus * a + (r : B)) m := by
    rw [Finset.sum_comm]
    simp_rw [number_mul_algDegDescFactorial_add_eq_succ_add, smul_add, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [← Finset.sum_smul]
      congr 1
      have hsub : Finset.Icc m k ⊆ Finset.range (k + 1) := fun l hl ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hl).2)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun l _ ↦ by ring
      · intro l hl hnot
        rw [Finset.mem_range] at hl
        have hlm : l < m := by
          rw [Finset.mem_Icc, not_and] at hnot
          omega
        rw [Nat.choose_eq_zero_of_lt hlm, Nat.cast_zero, mul_zero, zero_mul]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hsub : Finset.Icc m k ⊆ Finset.range (k + 1) := fun l hl ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hl).2)
      rw [Finset.mul_sum, Finset.sum_smul]
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [smul_smul]
        congr 1
        ring
      · intro l hl hnot
        rw [Finset.mem_range] at hl
        have hlm : l < m := by
          rw [Finset.mem_Icc, not_and] at hnot
          omega
        rw [Nat.choose_eq_zero_of_lt hlm, Nat.cast_zero, mul_zero, zero_mul, zero_smul]
  have hcomb :
      (∑ m ∈ Finset.range (k + 1),
          (∑ l ∈ Finset.Icc m k,
            unsignedDegRStirlingFirst r lam ((k : ℤ) + r) ((l : ℤ) + r) *
              (-1 : R) ^ (k - m) * (l.choose m : R) * degAscFactorial lam (1 : R) (l - m)) •
            algDegDescFactorial lam (aPlus * a + (r : B)) (m + 1)) +
        ∑ m ∈ Finset.range (k + 1),
          (((m : R) * lam - (r : R)) * ∑ l ∈ Finset.Icc m k,
            unsignedDegRStirlingFirst r lam ((k : ℤ) + r) ((l : ℤ) + r) *
              (-1 : R) ^ (k - m) * (l.choose m : R) * degAscFactorial lam (1 : R) (l - m)) •
            algDegDescFactorial lam (aPlus * a + (r : B)) m =
        ∑ m ∈ Finset.range (k + 2),
          ((∑ l ∈ Finset.Icc ((m : ℤ) - 1) (k : ℤ),
              unsignedDegRStirlingFirst r lam ((k : ℤ) + r) (l + r) *
                (-1 : R) ^ ((k : ℤ) - (m : ℤ) + 1).toNat *
                (intChoose l ((m : ℤ) - 1) : R) *
                degAscFactorial lam (1 : R) (l - (m : ℤ) + 1).toNat) +
            ((m : R) * lam - (r : R)) * ∑ l ∈ Finset.Icc (m : ℤ) (k : ℤ),
              unsignedDegRStirlingFirst r lam ((k : ℤ) + r) (l + r) *
                (-1 : R) ^ ((k : ℤ) - (m : ℤ)).toNat *
                (intChoose l (m : ℤ) : R) *
                degAscFactorial lam (1 : R) (l - (m : ℤ)).toNat) •
            algDegDescFactorial lam (aPlus * a + (r : B)) m := by
    let F1 : ℕ → R := fun m ↦
      ∑ l ∈ Finset.Icc ((m : ℤ) - 1) (k : ℤ),
        unsignedDegRStirlingFirst r lam ((k : ℤ) + r) (l + r) *
          (-1 : R) ^ ((k : ℤ) - (m : ℤ) + 1).toNat *
          (intChoose l ((m : ℤ) - 1) : R) *
          degAscFactorial lam (1 : R) (l - (m : ℤ) + 1).toNat
    let F2 : ℕ → R := fun m ↦
      ((m : R) * lam - (r : R)) * ∑ l ∈ Finset.Icc (m : ℤ) (k : ℤ),
        unsignedDegRStirlingFirst r lam ((k : ℤ) + r) (l + r) *
          (-1 : R) ^ ((k : ℤ) - (m : ℤ)).toNat *
          (intChoose l (m : ℤ) : R) *
          degAscFactorial lam (1 : R) (l - (m : ℤ)).toNat
    have hF1 :
        ∑ m ∈ Finset.range (k + 1),
            (∑ l ∈ Finset.Icc m k,
              unsignedDegRStirlingFirst r lam ((k : ℤ) + r) ((l : ℤ) + r) *
                (-1 : R) ^ (k - m) * (l.choose m : R) * degAscFactorial lam (1 : R) (l - m)) •
              algDegDescFactorial lam (aPlus * a + (r : B)) (m + 1) =
          ∑ m ∈ Finset.range (k + 2), F1 m • algDegDescFactorial lam (aPlus * a + (r : B)) m := by
      rw [Finset.sum_range_succ' (fun m ↦ F1 m • algDegDescFactorial lam (aPlus * a + (r : B)) m)
        (k + 1)]
      have hF1_0 : F1 0 = 0 := by
        dsimp only [F1]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        simp only [Nat.cast_zero, zero_sub, intChoose_of_neg_right (by norm_num : (-1 : ℤ) < 0),
          Int.cast_zero, mul_zero, zero_mul]
      rw [hF1_0, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      congr 1
      dsimp only [F1]
      rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring, sum_Icc_natCast_first m k]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hml : m ≤ l := (Finset.mem_Icc.mp hl).1
      rw [intChoose_nat_nat, Int.cast_natCast,
        show ((k : ℤ) - ((m + 1 : ℕ) : ℤ) + 1).toNat = k - m by omega,
        show ((l : ℤ) - ((m + 1 : ℕ) : ℤ) + 1).toNat = l - m by omega]
    have hF2 :
        ∑ m ∈ Finset.range (k + 1),
            (((m : R) * lam - (r : R)) * ∑ l ∈ Finset.Icc m k,
              unsignedDegRStirlingFirst r lam ((k : ℤ) + r) ((l : ℤ) + r) *
                (-1 : R) ^ (k - m) * (l.choose m : R) * degAscFactorial lam (1 : R) (l - m)) •
              algDegDescFactorial lam (aPlus * a + (r : B)) m =
          ∑ m ∈ Finset.range (k + 2), F2 m • algDegDescFactorial lam (aPlus * a + (r : B)) m := by
      rw [Finset.sum_range_succ (fun m ↦ F2 m • algDegDescFactorial lam (aPlus * a + (r : B)) m)
        (k + 1)]
      have hF2_top : F2 (k + 1) = 0 := by
        dsimp only [F2]
        have hempty : Finset.Icc ((k + 1 : ℕ) : ℤ) (k : ℤ) = ∅ := by
          ext z
          simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
          omega
        rw [hempty, Finset.sum_empty, mul_zero]
      rw [hF2_top, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      congr 1
      dsimp only [F2]
      rw [sum_Icc_natCast_first m k]
      congr 1
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hml : m ≤ l := (Finset.mem_Icc.mp hl).1
      rw [intChoose_nat_nat, Int.cast_natCast,
        show ((k : ℤ) - (m : ℤ)).toNat = k - m by omega,
        show ((l : ℤ) - (m : ℤ)).toNat = l - m by omega]
    rw [hF1, hF2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← add_smul]
  rw [h0, h1, h2, hcomb]

/-- Bosonic inversion identity
$(a^+)^{k + 1} a^{k + 1} = \sum_{m=0}^{k + 1} (-1)^{k + 1 - m}
{k + 1 + r \brack m + r}_{r, \lambda} (\hat{n} + r)_{m, \lambda}$ for any bosonic pair
$a a^+ - a^+ a = 1$ in an associative $R$-algebra $B$. -/
theorem create_pow_succ_mul_annihilate_pow_succ_eq_sum {a aPlus : B}
    (hcomm : a * aPlus - aPlus * a = 1) (lam : R) (r k : ℕ) :
    aPlus ^ (k + 1) * a ^ (k + 1) =
      ∑ m ∈ Finset.range (k + 2),
        ((-1 : R) ^ (k + 1 - m) *
            unsignedDegRStirlingFirst r lam ((k + 1 : ℕ) + (r : ℤ)) ((m : ℤ) + r)) •
          algDegDescFactorial lam (aPlus * a + (r : B)) m := by
  rw [create_pow_mul_annihilate_pow_eq_sum_unsignedDegRStirlingFirst hcomm lam r (k + 1)]

end GeneralBoson

section SpecializationsAndTheorem10

/-- Recurrence-form Fock-space expansion of $(a^+)^{k + 1} a^{k + 1}$ into shifted
number-operator degenerate falling factorials $(\hat{n} + r)_{m, \lambda}$ via unsigned degenerate
$r$-Stirling numbers of the first kind for $\lambda \in \mathbb{C}$ and $r, k \in \mathbb{N}$. -/
theorem bosonCreate_pow_succ_mul_bosonAnnihilate_pow_succ_eq_sum_rec (lam : ℂ) (r k : ℕ) :
    bosonCreate ^ (k + 1) * bosonAnnihilate ^ (k + 1) =
      ∑ m ∈ Finset.range (k + 2),
        ((∑ l ∈ Finset.Icc ((m : ℤ) - 1) (k : ℤ),
            unsignedDegRStirlingFirst r lam ((k : ℤ) + r) (l + r) *
              (-1 : ℂ) ^ ((k : ℤ) - (m : ℤ) + 1).toNat *
              (intChoose l ((m : ℤ) - 1) : ℂ) *
              degAscFactorial lam (1 : ℂ) (l - (m : ℤ) + 1).toNat) +
          ((m : ℂ) * lam - (r : ℂ)) * ∑ l ∈ Finset.Icc (m : ℤ) (k : ℤ),
            unsignedDegRStirlingFirst r lam ((k : ℤ) + r) (l + r) *
              (-1 : ℂ) ^ ((k : ℤ) - (m : ℤ)).toNat *
              (intChoose l (m : ℤ) : ℂ) *
              degAscFactorial lam (1 : ℂ) (l - (m : ℤ)).toNat) •
          algDegDescFactorial lam (bosonNumber + (r : Module.End ℂ FockSpace)) m := by
  rw [bosonNumber_eq_create_mul_annihilate]
  exact create_pow_succ_mul_annihilate_pow_succ_eq_sum_rec
    bosonAnnihilate_mul_bosonCreate_sub lam r k

/-- Direct Fock-space inversion expansion of $(a^+)^{k + 1} a^{k + 1}$ into shifted
number-operator degenerate falling factorials $(\hat{n} + r)_{m, \lambda}$ via unsigned degenerate
$r$-Stirling numbers of the first kind for $\lambda \in \mathbb{C}$ and $r, k \in \mathbb{N}$. -/
theorem bosonCreate_pow_succ_mul_bosonAnnihilate_pow_succ_eq_sum (lam : ℂ) (r k : ℕ) :
    bosonCreate ^ (k + 1) * bosonAnnihilate ^ (k + 1) =
      ∑ m ∈ Finset.range (k + 2),
        ((-1 : ℂ) ^ (k + 1 - m) *
            unsignedDegRStirlingFirst r lam ((k + 1 : ℕ) + (r : ℤ)) ((m : ℤ) + r)) •
          algDegDescFactorial lam (bosonNumber + (r : Module.End ℂ FockSpace)) m := by
  rw [bosonNumber_eq_create_mul_annihilate]
  exact create_pow_succ_mul_annihilate_pow_succ_eq_sum bosonAnnihilate_mul_bosonCreate_sub lam r k

/-- Recurrence-form universal Weyl-algebra expansion of $(a^+)^{k + 1} a^{k + 1}$ into shifted
number-operator degenerate falling factorials $(\hat{n} + r)_{m, \lambda}$ via unsigned degenerate
$r$-Stirling numbers of the first kind over any commutative ring $R$. -/
theorem weylCreate_pow_succ_mul_weylAnnihilate_pow_succ_eq_sum_rec {R : Type*} [CommRing R]
    (lam : R) (r k : ℕ) :
    weylCreate R ^ (k + 1) * weylAnnihilate R ^ (k + 1) =
      ∑ m ∈ Finset.range (k + 2),
        ((∑ l ∈ Finset.Icc ((m : ℤ) - 1) (k : ℤ),
            unsignedDegRStirlingFirst r lam ((k : ℤ) + r) (l + r) *
              (-1 : R) ^ ((k : ℤ) - (m : ℤ) + 1).toNat *
              (intChoose l ((m : ℤ) - 1) : R) *
              degAscFactorial lam (1 : R) (l - (m : ℤ) + 1).toNat) +
          ((m : R) * lam - (r : R)) * ∑ l ∈ Finset.Icc (m : ℤ) (k : ℤ),
            unsignedDegRStirlingFirst r lam ((k : ℤ) + r) (l + r) *
              (-1 : R) ^ ((k : ℤ) - (m : ℤ)).toNat *
              (intChoose l (m : ℤ) : R) *
              degAscFactorial lam (1 : R) (l - (m : ℤ)).toNat) •
          algDegDescFactorial lam (weylNumber R + (r : WeylAlgebra R Unit)) m := by
  rw [weylNumber_def]
  exact create_pow_succ_mul_annihilate_pow_succ_eq_sum_rec
    (weylAnnihilate_mul_weylCreate_sub R) lam r k

/-- Direct universal Weyl-algebra inversion expansion of $(a^+)^{k + 1} a^{k + 1}$ into shifted
number-operator degenerate falling factorials $(\hat{n} + r)_{m, \lambda}$ via unsigned degenerate
$r$-Stirling numbers of the first kind over any commutative ring $R$. -/
theorem weylCreate_pow_succ_mul_weylAnnihilate_pow_succ_eq_sum {R : Type*} [CommRing R]
    (lam : R) (r k : ℕ) :
    weylCreate R ^ (k + 1) * weylAnnihilate R ^ (k + 1) =
      ∑ m ∈ Finset.range (k + 2),
        ((-1 : R) ^ (k + 1 - m) *
            unsignedDegRStirlingFirst r lam ((k + 1 : ℕ) + (r : ℤ)) ((m : ℤ) + r)) •
          algDegDescFactorial lam (weylNumber R + (r : WeylAlgebra R Unit)) m := by
  rw [weylNumber_def]
  exact create_pow_succ_mul_annihilate_pow_succ_eq_sum (weylAnnihilate_mul_weylCreate_sub R) lam r k

/-- Signed integer-indexed upper-index recurrence for unsigned degenerate $r$-Stirling numbers of
the first kind over any commutative ring $R$: for $m, k \in \mathbb{Z}$ with $0 \le m \le k$,
$(-1)^{k - m + 1} {k + r + 1 \brack m + r}_{r, \lambda} =
\sum_{l = m - 1}^{k} {k + r \brack l + r}_{r, \lambda} (-1)^{k - m + 1} \binom{l}{m - 1}
\langle 1 \rangle_{l - m + 1, \lambda} +
(m\lambda - r) \sum_{l = m}^{k} {k + r \brack l + r}_{r, \lambda} (-1)^{k - m} \binom{l}{m}
\langle 1 \rangle_{l - m, \lambda}$. -/
theorem signed_unsignedDegRStirlingFirst_succ_eq_sum {R : Type*} [CommRing R] (r : ℕ) (lam : R)
    {m k : ℤ} (hm : 0 ≤ m) (hmk : m ≤ k) :
    (-1 : R) ^ (k - m + 1).toNat * unsignedDegRStirlingFirst r lam (k + r + 1) (m + r) =
      (∑ l ∈ Finset.Icc (m - 1) k,
        unsignedDegRStirlingFirst r lam (k + r) (l + r) * (-1 : R) ^ (k - m + 1).toNat *
          (intChoose l (m - 1) : R) * degAscFactorial lam 1 (l - m + 1).toNat) +
      ((m : R) * lam - (r : R)) * ∑ l ∈ Finset.Icc m k,
        unsignedDegRStirlingFirst r lam (k + r) (l + r) * (-1 : R) ^ (k - m).toNat *
          (intChoose l m : R) * degAscFactorial lam 1 (l - m).toNat := by
  have hk : 0 ≤ k := le_trans hm hmk
  lift m to ℕ using hm
  lift k to ℕ using hk
  have hmk_nat : m ≤ k := by exact_mod_cast hmk
  have heq :=
    (weylCreate_pow_succ_mul_weylAnnihilate_pow_succ_eq_sum lam r k).symm.trans
      (weylCreate_pow_succ_mul_weylAnnihilate_pow_succ_eq_sum_rec lam r k)
  have hcoeff := eq_of_sum_smul_algDegDescFactorial_weylNumber_add_eq lam r heq
    (show m < k + 2 by omega)
  rw [show (k : ℤ) + (r : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) + (r : ℤ) by push_cast; ring,
    show ((k : ℤ) - (m : ℤ) + 1).toNat = k + 1 - m by omega,
    show ((k : ℤ) - (m : ℤ)).toNat = k - m by omega]
  simpa only [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; rfl, Int.cast_natCast,
    show ((k : ℤ) - (m : ℤ) + 1).toNat = k + 1 - m by omega,
    show ((k : ℤ) - (m : ℤ)).toNat = k - m by omega] using hcoeff

/-- Unsigned integer-indexed upper-index recurrence for unsigned degenerate $r$-Stirling numbers
of the first kind over any commutative ring $R$: for $m, k \in \mathbb{Z}$ with $0 \le m \le k$,
${k + r + 1 \brack m + r}_{r, \lambda} =
\sum_{l = m - 1}^{k} {k + r \brack l + r}_{r, \lambda} \binom{l}{m - 1}
\langle 1 \rangle_{l - m + 1, \lambda} +
(r - m\lambda) \sum_{l = m}^{k} {k + r \brack l + r}_{r, \lambda} \binom{l}{m}
\langle 1 \rangle_{l - m, \lambda}$. -/
theorem unsignedDegRStirlingFirst_succ_eq_sum {R : Type*} [CommRing R] (r : ℕ) (lam : R)
    {m k : ℤ} (hm : 0 ≤ m) (hmk : m ≤ k) :
    unsignedDegRStirlingFirst r lam (k + r + 1) (m + r) =
      (∑ l ∈ Finset.Icc (m - 1) k,
        unsignedDegRStirlingFirst r lam (k + r) (l + r) *
          (intChoose l (m - 1) : R) * degAscFactorial lam 1 (l - m + 1).toNat) +
      ((r : R) - (m : R) * lam) * ∑ l ∈ Finset.Icc m k,
        unsignedDegRStirlingFirst r lam (k + r) (l + r) *
          (intChoose l m : R) * degAscFactorial lam 1 (l - m).toNat := by
  have hs := signed_unsignedDegRStirlingFirst_succ_eq_sum r lam hm hmk
  have hmul := congrArg (fun x : R ↦ (-1 : R) ^ (k - m + 1).toNat * x) hs
  have hsq : (-1 : R) ^ (k - m + 1).toNat * (-1 : R) ^ (k - m + 1).toNat = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  have hpow_neg : (-1 : R) ^ (k - m + 1).toNat * (-1 : R) ^ (k - m).toNat = -1 := by
    rw [show (k - m + 1).toNat = (k - m).toNat + 1 by omega, pow_succ]
    calc (-1 : R) ^ (k - m).toNat * (-1) * (-1 : R) ^ (k - m).toNat
        = ((-1 : R) ^ (k - m).toNat * (-1 : R) ^ (k - m).toNat) * (-1) := by ring
      _ = 1 * (-1) := by rw [← pow_add, ← two_mul, pow_mul]; simp
      _ = -1 := by ring
  rw [← mul_assoc, hsq, one_mul, mul_add, Finset.mul_sum] at hmul
  rw [hmul]
  congr 1
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    calc (-1 : R) ^ (k - m + 1).toNat *
            (unsignedDegRStirlingFirst r lam (k + r) (l + r) * (-1 : R) ^ (k - m + 1).toNat *
              (intChoose l (m - 1) : R) * degAscFactorial lam 1 (l - m + 1).toNat)
        = ((-1 : R) ^ (k - m + 1).toNat * (-1 : R) ^ (k - m + 1).toNat) *
            unsignedDegRStirlingFirst r lam (k + r) (l + r) *
            (intChoose l (m - 1) : R) * degAscFactorial lam 1 (l - m + 1).toNat := by ring
      _ = _ := by rw [hsq, one_mul]
  · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    calc (-1 : R) ^ (k - m + 1).toNat *
            (((m : R) * lam - (r : R)) *
              (unsignedDegRStirlingFirst r lam (k + r) (l + r) * (-1 : R) ^ (k - m).toNat *
                (intChoose l m : R) * degAscFactorial lam 1 (l - m).toNat))
        = -(((-1 : R) ^ (k - m + 1).toNat * (-1 : R) ^ (k - m).toNat) *
            (((r : R) - (m : R) * lam) *
              (unsignedDegRStirlingFirst r lam (k + r) (l + r) *
                (intChoose l m : R) * degAscFactorial lam 1 (l - m).toNat))) := by ring
      _ = _ := by rw [hpow_neg]; ring

/-- Natural-indexed specialization of the signed upper-index recurrence for unsigned degenerate
$r$-Stirling numbers of the first kind over any commutative ring $R$ for $m \le k$. -/
theorem signed_unsignedDegRStirlingFirst_succ_eq_sum_nat {R : Type*} [CommRing R] (r : ℕ)
    (lam : R) {m k : ℕ} (hmk : m ≤ k) :
    (-1 : R) ^ (k + 1 - m) *
        unsignedDegRStirlingFirst r lam ((k : ℤ) + r + 1) ((m : ℤ) + r) =
      (if m = 0 then 0
      else ∑ l ∈ Finset.Icc (m - 1) k,
        unsignedDegRStirlingFirst r lam ((k : ℤ) + r) ((l : ℤ) + r) * (-1 : R) ^ (k + 1 - m) *
          (l.choose (m - 1) : R) * degAscFactorial lam 1 (l + 1 - m)) +
      ((m : R) * lam - (r : R)) * ∑ l ∈ Finset.Icc m k,
        unsignedDegRStirlingFirst r lam ((k : ℤ) + r) ((l : ℤ) + r) * (-1 : R) ^ (k - m) *
          (l.choose m : R) * degAscFactorial lam 1 (l - m) := by
  have hs := signed_unsignedDegRStirlingFirst_succ_eq_sum r lam (Int.natCast_nonneg m)
    (Int.ofNat_le.mpr hmk)
  rw [show ((k : ℤ) - (m : ℤ) + 1).toNat = k + 1 - m by omega,
    show ((k : ℤ) - (m : ℤ)).toNat = k - m by omega, Int.cast_natCast] at hs
  rw [hs]
  congr 1
  · cases m with
    | zero =>
      simp only [Nat.cast_zero, zero_sub, ↓reduceIte]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp
    | succ m' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one,
        show ((m' + 1 : ℕ) : ℤ) - 1 = (m' : ℤ) by push_cast; ring,
        sum_Icc_natCast_first m' k]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_Icc] at hl
      rw [intChoose_nat_nat, Int.cast_natCast,
        show ((l : ℤ) - ((m' + 1 : ℕ) : ℤ) + 1).toNat = l + 1 - (m' + 1) by omega]
  · rw [sum_Icc_natCast_first m k]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    rw [intChoose_nat_nat, Int.cast_natCast, show ((l : ℤ) - (m : ℤ)).toNat = l - m by omega]

/-- Natural-indexed specialization of the unsigned upper-index recurrence for unsigned degenerate
$r$-Stirling numbers of the first kind over any commutative ring $R$ for $m \le k$. -/
theorem unsignedDegRStirlingFirst_succ_eq_sum_nat {R : Type*} [CommRing R] (r : ℕ) (lam : R)
    {m k : ℕ} (hmk : m ≤ k) :
    unsignedDegRStirlingFirst r lam ((k : ℤ) + r + 1) ((m : ℤ) + r) =
      (if m = 0 then 0
      else ∑ l ∈ Finset.Icc (m - 1) k,
        unsignedDegRStirlingFirst r lam ((k : ℤ) + r) ((l : ℤ) + r) *
          (l.choose (m - 1) : R) * degAscFactorial lam 1 (l + 1 - m)) +
      ((r : R) - (m : R) * lam) * ∑ l ∈ Finset.Icc m k,
        unsignedDegRStirlingFirst r lam ((k : ℤ) + r) ((l : ℤ) + r) *
          (l.choose m : R) * degAscFactorial lam 1 (l - m) := by
  have hu := unsignedDegRStirlingFirst_succ_eq_sum r lam (Int.natCast_nonneg m)
    (Int.ofNat_le.mpr hmk)
  rw [Int.cast_natCast] at hu
  rw [hu]
  congr 1
  · cases m with
    | zero =>
      simp only [Nat.cast_zero, zero_sub, ↓reduceIte]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp
    | succ m' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one,
        show ((m' + 1 : ℕ) : ℤ) - 1 = (m' : ℤ) by push_cast; ring,
        sum_Icc_natCast_first m' k]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_Icc] at hl
      rw [intChoose_nat_nat, Int.cast_natCast,
        show ((l : ℤ) - ((m' + 1 : ℕ) : ℤ) + 1).toNat = l + 1 - (m' + 1) by omega]
  · rw [sum_Icc_natCast_first m k]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    rw [intChoose_nat_nat, Int.cast_natCast, show ((l : ℤ) - (m : ℤ)).toNat = l - m by omega]

end SpecializationsAndTheorem10

end Theorem10

/-! ### 2. Joint intended-domain non-vacuity and separation benchmark -/

section Witness

/-- Joint intended-domain witness confirming non-vacuity, canonical bosonic commutation and
normal ordering on Fock space, formal power-series Euler action, parameter sensitivity
($\lambda \neq 0, 1$), nontrivial integer values, and simultaneous satisfaction of the
second-kind backward recurrence and first-kind upper-index recurrence over $\mathbb{Z}$ and
$\mathbb{C}$. -/
theorem exists_intended_domain_witness :
    ∃ (r k p : ℕ) (lam : ℂ),
      0 < r ∧ 0 < k ∧ p < k ∧ lam ≠ 0 ∧ lam ≠ 1 ∧
      (bosonAnnihilate * bosonCreate - bosonCreate * bosonAnnihilate = 1) ∧
      (algDegDescFactorial lam (bosonNumber + (r : Module.End ℂ FockSpace)) k =
        ∑ q ∈ Finset.range (k + 1),
          degRStirlingSecond r lam ((k : ℤ) + r) ((q : ℤ) + r) •
            (bosonCreate ^ q * bosonAnnihilate ^ q)) ∧
      (bosonNumber + (r : Module.End ℂ FockSpace)) (ket 0) = (r : ℂ) • ket 0 ∧
      (PowerSeries.X : ℂ⟦X⟧) * (PowerSeries.derivative ((PowerSeries.X : ℂ⟦X⟧) ^ 3)) =
        (3 : ℂ) • (PowerSeries.X : ℂ⟦X⟧) ^ 3 ∧
      degRStirlingSecond r lam ((k : ℤ) + r) ((p : ℤ) + r) ≠
        degRStirlingSecond r (1 : ℂ) ((k : ℤ) + r) ((p : ℤ) + r) ∧
      degRStirlingSecond r (2 : ℤ) ((k : ℤ) + r) ((p : ℤ) + r) = 0 ∧
      unsignedDegRStirlingFirst r (2 : ℤ) ((k + 1 : ℕ) + (r : ℤ)) ((p : ℤ) + r) = 24 ∧
      degRStirlingSecond r lam ((k : ℤ) + r) ((p : ℤ) + r) =
        (∑ m ∈ Finset.Icc p k,
          (k.choose m : ℂ) * (-1 : ℂ) ^ (k - m) * degAscFactorial lam 1 (k - m) *
            (degRStirlingSecond r lam ((m : ℤ) + 1 + r) ((p : ℤ) + 1 + r) -
              (r : ℂ) * degRStirlingSecond r lam ((m : ℤ) + r) ((p : ℤ) + 1 + r))) +
        lam * (k : ℂ) * ∑ m ∈ Finset.Icc p (k - 1),
          ((k - 1).choose m : ℂ) * degAscFactorial lam 1 (k - m - 1) *
            (-1 : ℂ) ^ (k - m - 1) *
            degRStirlingSecond r lam ((m : ℤ) + 1 + r) ((p : ℤ) + 1 + r) ∧
      unsignedDegRStirlingFirst r lam ((k : ℤ) + r + 1) ((p : ℤ) + r) =
        (if p = 0 then 0
        else ∑ l ∈ Finset.Icc (p - 1) k,
          unsignedDegRStirlingFirst r lam ((k : ℤ) + r) ((l : ℤ) + r) *
            (l.choose (p - 1) : ℂ) * degAscFactorial lam 1 (l + 1 - p)) +
        ((r : ℂ) - (p : ℂ) * lam) * ∑ l ∈ Finset.Icc p k,
          unsignedDegRStirlingFirst r lam ((k : ℤ) + r) ((l : ℤ) + r) *
            (l.choose p : ℂ) * degAscFactorial lam 1 (l - p) := by
  refine ⟨2, 2, 0, (2 : ℂ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    bosonAnnihilate_mul_bosonCreate_sub,
    algDegDescFactorial_bosonNumber_add_eq_sum 2 2 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [LinearMap.add_apply, bosonNumber_ket, Nat.cast_zero, zero_smul, zero_add]
    change ((2 : ℕ) : Module.End ℂ FockSpace) (ket 0) = ((2 : ℕ) : ℂ) • ket 0
    rw [natCast_apply_eq_smul, Nat.cast_smul_eq_nsmul]
  · rw [Derivation.leibniz_pow, PowerSeries.derivative_X, smul_eq_mul, mul_one,
      mul_smul_comm, ← pow_succ', show (3 : ℕ) - 1 + 1 = 3 by norm_num,
      ← Nat.cast_smul_eq_nsmul ℂ]
    rfl
  · have h2 : degRStirlingSecond 2 (2 : ℂ) 4 2 = 0 := by
      have hz : degRStirlingSecond 2 (2 : ℤ) 4 2 = 0 := by decide
      have hc := congrArg (Int.castRingHom ℂ) hz
      rw [RingHom.map_degRStirlingSecond] at hc
      simpa using hc
    have h1 : degRStirlingSecond 2 (1 : ℂ) 4 2 = 2 := by
      have hz : degRStirlingSecond 2 (1 : ℤ) 4 2 = 2 := by decide
      have hc := congrArg (Int.castRingHom ℂ) hz
      rw [RingHom.map_degRStirlingSecond] at hc
      simpa using hc
    rw [show ((2 : ℕ) : ℤ) + (2 : ℕ) = 4 by norm_num,
      show ((0 : ℕ) : ℤ) + (2 : ℕ) = 2 by norm_num, h2, h1]
    norm_num
  · decide
  · decide
  · exact degRStirlingSecond_eq_sum_succ_nat 2 (2 : ℂ) (by decide)
  · exact unsignedDegRStirlingFirst_succ_eq_sum_nat 2 (2 : ℂ) (by decide)

end Witness

end Papers.arxiv_2207_09997
