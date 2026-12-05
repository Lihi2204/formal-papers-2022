/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua E. Ducey, Colby J. Sherwood, "A
   representation-theoretic computation of the rank of $1$-intersection incidence matrices:
   $2$-subsets vs. $n$-subsets", arXiv:2205.04660, https://arxiv.org/abs/2205.04660, DOI:
   https://doi.org/10.1080/00927872.2025.2539431. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.CompositionFactors
public import Papers.arxiv_2205_04660.CharTwo
public import Papers.arxiv_2205_04660.CharZeroOdd
public import Papers.arxiv_2205_04660.ImageFiltration
public import Papers.arxiv_2205_04660.IncidenceMatrix
public import Papers.arxiv_2205_04660.PolytabloidMaps

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic

/-!
# Theorem 2.1 (James's Theorem 24.15) and Main Theorem 4.1 (Rank Table of $W_{2,n}^{1}(m)$)

This module assembles the complete main results of Ducey and Sherwood (arXiv:2205.04660):

1. **Theorem 2.1**: James's Theorem 24.15 on the Jordan–Hölder composition
   multiplicities of the two-row Specht modules $S^{(m-i, i)}$ for $i \le 2$ and $m > 2i$.
2. **Theorem 4.1**: the complete $9$-row rank table for the $1$-intersection incidence matrix
   $W_{2,n}^1(m)$ over an arbitrary field $F$ for $2 \le n \le m / 2$, both as a $9$-way
   conjunction (`theorem_4_1_rank_table`) and as a single exhaustive closed-form formula
   (`theorem_4_1_rank_W2n1`), together with the complement-symmetry reduction covering all
   $2 \le n \le m - 2$ (`theorem_4_1_rank_W2n1_compl`).
3. **Joint non-vacuity checks**: explicit instantiations on $\mathbb{Q}$, $\mathbb{F}_2$,
   $\mathbb{F}_3$, and $\mathbb{F}_5$ witnessing every row of Theorem 4.1 and Corollary 5.2.

All results are proved under standard Lean axioms.

## Source correspondence

Formalizes `\label{thm:james}` (Section 2, lines 184–193) and the Main Theorem (Section 4,
lines 354–371) from `main.tex` (arXiv:2205.04660).

## Formalization Notes

None in the statements of Theorem 2.1 or Theorem 4.1; see `README.md#formalization-notes` for
the erratum in Lemma 3.1, Part (2).
-/

public section

namespace Papers.arxiv_2205_04660

open TauCeti SymmetricGroup
open scoped SymmetricGroup

/-! ### Theorem 2.1 (`\label{thm:james}`, James's Theorem 24.15 for $i \le 2$) -/

section Theorem21

/-- **Theorem 2.1, Part (1)**: for $m > 0$, $S^{(m)} \cong D^{(m)}$ with
trivial radical. -/
theorem theorem_2_1_james_part1 (F : Type*) [Field F] {m : ℕ} (hm : 0 < m) :
    twoRowSpechtRadical F (by omega : 2 * 0 < m) = ⊥ ∧
      Nonempty ((twoRowSpechtSubrep F (by omega : 2 * 0 ≤ m)).toRepresentation.asModule ≃ₗ[
        MonoidAlgebra F (Equiv.Perm (Fin m))]
        (twoRowSimpleHead F (by omega : 2 * 0 < m)).asModule) :=
  SymmetricGroup.james_thm_24_15_part1 F hm

/-- **Theorem 2.1, Part (2)**: for $m > 2$,
$[S^{(m-1, 1)} : D^{(m)}] = 1$ if $m \equiv 0 \pmod{\mathrm{char}(F)}$ and $0$ otherwise. -/
theorem theorem_2_1_james_part2 (F : Type*) [Field F] {m : ℕ} (hm : 2 < m) :
    TauCeti.jordanHolderMultiplicity (MonoidAlgebra F (Equiv.Perm (Fin m)))
      (twoRowSpechtSubrep F (by omega : 2 * 1 ≤ m)).toRepresentation.asModule
      (twoRowSimpleHead F (by omega : 2 * 0 < m)).asModule =
      if m ≡ 0 [MOD ringChar F] then 1 else 0 :=
  SymmetricGroup.james_thm_24_15_part2 F hm

/-- **Theorem 2.1, Part (3)**: for $m > 4$,
$[S^{(m-2, 2)} : D^{(m-1, 1)}] = 1$ if $m \equiv 2 \pmod{\mathrm{char}(F)}$ and $0$ otherwise. -/
theorem theorem_2_1_james_part3 (F : Type*) [Field F] {m : ℕ} (hm : 4 < m) :
    TauCeti.jordanHolderMultiplicity (MonoidAlgebra F (Equiv.Perm (Fin m)))
      (twoRowSpechtSubrep F (by omega : 2 * 2 ≤ m)).toRepresentation.asModule
      (twoRowSimpleHead F (by omega : 2 * 1 < m)).asModule =
      if m ≡ 2 [MOD ringChar F] then 1 else 0 :=
  SymmetricGroup.james_thm_24_15_part3 F hm

/-- **Theorem 2.1, Part (4)**: for $m > 4$ and $\mathrm{char}(F) = p > 2$,
$[S^{(m-2, 2)} : D^{(m)}] = 1$ if $m \equiv 1 \pmod{p}$ and $0$ otherwise. -/
theorem theorem_2_1_james_part4 (F : Type*) [Field F] {m : ℕ} (hm : 4 < m) (hp : 2 < ringChar F) :
    TauCeti.jordanHolderMultiplicity (MonoidAlgebra F (Equiv.Perm (Fin m)))
      (twoRowSpechtSubrep F (by omega : 2 * 2 ≤ m)).toRepresentation.asModule
      (twoRowSimpleHead F (by omega : 2 * 0 < m)).asModule =
      if m ≡ 1 [MOD ringChar F] then 1 else 0 :=
  SymmetricGroup.james_thm_24_15_part4 F hm hp

/-- **Theorem 2.1, Part (5)**: for $m > 4$ and $\mathrm{char}(F) = 2$,
$[S^{(m-2, 2)} : D^{(m)}] = 1$ if $m \equiv 1 \text{ or } 2 \pmod{4}$ and $0$ otherwise. -/
theorem theorem_2_1_james_part5 (F : Type*) [Field F] {m : ℕ} (hm : 4 < m) (hp : ringChar F = 2) :
    TauCeti.jordanHolderMultiplicity (MonoidAlgebra F (Equiv.Perm (Fin m)))
      (twoRowSpechtSubrep F (by omega : 2 * 2 ≤ m)).toRepresentation.asModule
      (twoRowSimpleHead F (by omega : 2 * 0 < m)).asModule =
      if m % 4 = 1 ∨ m % 4 = 2 then 1 else 0 :=
  SymmetricGroup.james_thm_24_15_part5 F hm hp

end Theorem21

/-! ### Theorem 4.1: Complete Rank Table of $W_{2, n}^{1}(m)$ -/

section MainTheorem

/-- **Main Theorem (Theorem 4.1, 9-row table)**: let $2 \le n \le m / 2$ and let $F$ be any field.
Then the rank of the $1$-intersection incidence matrix $W_{2, n}^{1}(m)$ over $F$ satisfies all
nine entries of the table in Section 4 of Ducey and Sherwood (arXiv:2205.04660). -/
theorem theorem_4_1_rank_table (F : Type*) [Field F] {m n : ℕ}
    (hn2 : 2 ≤ n) (hn : 2 * n ≤ m) :
    (ringChar F = 0 → 2 * n < m →
      (subsetIntersectionMatrix F m 2 n 1).rank = m * (m - 1) / 2) ∧
    (ringChar F = 0 → 2 * n = m →
      (subsetIntersectionMatrix F m 2 n 1).rank = (m - 1) * (m - 2) / 2) ∧
    (ringChar F = 2 → Odd m →
      (subsetIntersectionMatrix F m 2 n 1).rank = m - 1) ∧
    (ringChar F = 2 → Even m → Even n →
      (subsetIntersectionMatrix F m 2 n 1).rank = m - 2) ∧
    (ringChar F = 2 → Even m → Odd n →
      (subsetIntersectionMatrix F m 2 n 1).rank = m - 1) ∧
    (2 < ringChar F → ¬ ringChar F ∣ m - 2 * n → ¬ ringChar F ∣ n * (m - n) →
      (subsetIntersectionMatrix F m 2 n 1).rank = m * (m - 1) / 2) ∧
    (2 < ringChar F → ¬ ringChar F ∣ m - 2 * n → ringChar F ∣ n * (m - n) →
      (subsetIntersectionMatrix F m 2 n 1).rank = (m + 1) * (m - 2) / 2) ∧
    (2 < ringChar F → ringChar F ∣ m - 2 * n → ringChar F ∣ m →
      (subsetIntersectionMatrix F m 2 n 1).rank = m * (m - 3) / 2) ∧
    (2 < ringChar F → ringChar F ∣ m - 2 * n → ¬ ringChar F ∣ m →
      (subsetIntersectionMatrix F m 2 n 1).rank = (m - 1) * (m - 2) / 2) :=
  ⟨fun h0 hlt ↦ rank_W2n1_ringChar_zero_lt F hn2 hn h0 hlt,
   fun h0 heq ↦ rank_W2n1_ringChar_zero_eq F hn2 hn h0 heq,
   fun h2 hmo ↦ rank_W2n1_charTwo_odd F h2 hn2 hn hmo,
   fun h2 hme hne ↦ rank_W2n1_charTwo_even_even F h2 hn2 hn hme hne,
   fun h2 hme hno ↦ rank_W2n1_charTwo_even_odd F h2 hn2 hn hme hno,
   fun hp h1 h2 ↦ rank_W2n1_oddChar_not_dvd_not_dvd F hn2 hn hp h1 h2,
   fun hp h1 h2 ↦ rank_W2n1_oddChar_not_dvd_dvd F hn2 hn hp h1 h2,
   fun hp h1 h2 ↦ rank_W2n1_oddChar_dvd_dvd F hn2 hn hp h1 h2,
   fun hp h1 h2 ↦ rank_W2n1_oddChar_dvd_not_dvd F hn2 hn hp h1 h2⟩

/-- **Main Theorem (Theorem 4.1, unified closed-form formula)**: for any field $F$ and integers
$2 \le n \le m / 2$, the rank of $W_{2, n}^{1}(m)$ over $F$ is determined exhaustively by
$\mathrm{char}(F)$, $m$, and $n$. -/
theorem theorem_4_1_rank_W2n1 (F : Type*) [Field F] {m n : ℕ}
    (hn2 : 2 ≤ n) (hn : 2 * n ≤ m) :
    (subsetIntersectionMatrix F m 2 n 1).rank =
      if ringChar F = 0 then
        if 2 * n < m then m * (m - 1) / 2 else (m - 1) * (m - 2) / 2
      else if ringChar F = 2 then
        if Even m ∧ Even n then m - 2 else m - 1
      else if ringChar F ∣ m - 2 * n then
        if ringChar F ∣ m then m * (m - 3) / 2 else (m - 1) * (m - 2) / 2
      else if ringChar F ∣ n * (m - n) then
        (m + 1) * (m - 2) / 2
      else
        m * (m - 1) / 2 := by
  by_cases h0 : ringChar F = 0
  · rw [ite_eq_left h0]
    by_cases hlt : 2 * n < m
    · rw [ite_eq_left hlt]
      exact rank_W2n1_ringChar_zero_lt F hn2 hn h0 hlt
    · rw [ite_eq_right hlt]
      exact rank_W2n1_ringChar_zero_eq F hn2 hn h0 (by omega)
  · rw [ite_eq_right h0]
    by_cases h2 : ringChar F = 2
    · rw [ite_eq_left h2]
      rcases Nat.even_or_odd m with hme | hmo
      · rcases Nat.even_or_odd n with hne | hno
        · rw [ite_eq_left ⟨hme, hne⟩]
          exact rank_W2n1_charTwo_even_even F h2 hn2 hn hme hne
        · rw [ite_eq_right (fun h ↦ (Nat.not_even_iff_odd.mpr hno) h.2)]
          exact rank_W2n1_charTwo_even_odd F h2 hn2 hn hme hno
      · rw [ite_eq_right (fun h ↦ (Nat.not_even_iff_odd.mpr hmo) h.1)]
        exact rank_W2n1_charTwo_odd F h2 hn2 hn hmo
    · rw [ite_eq_right h2]
      have hne1 : ringChar F ≠ 1 := CharP.ringChar_ne_one
      have hp : 2 < ringChar F := by omega
      by_cases h1 : ringChar F ∣ m - 2 * n
      · rw [ite_eq_left h1]
        by_cases hm_dvd : ringChar F ∣ m
        · rw [ite_eq_left hm_dvd]
          exact rank_W2n1_oddChar_dvd_dvd F hn2 hn hp h1 hm_dvd
        · rw [ite_eq_right hm_dvd]
          exact rank_W2n1_oddChar_dvd_not_dvd F hn2 hn hp h1 hm_dvd
      · rw [ite_eq_right h1]
        by_cases hprod : ringChar F ∣ n * (m - n)
        · rw [ite_eq_left hprod]
          exact rank_W2n1_oddChar_not_dvd_dvd F hn2 hn hp h1 hprod
        · rw [ite_eq_right hprod]
          exact rank_W2n1_oddChar_not_dvd_not_dvd F hn2 hn hp h1 hprod

/-- **Complement-symmetry reduction (§3–§4)**: for any $2 \le n \le m - 2$ and any field $F$,
$\mathrm{rank}_F W_{2, n}^{1}(m) = \mathrm{rank}_F W_{2, \min(n, m - n)}^{1}(m)$, reducing the
full range $2 \le n \le m - 2$ to the standing assumption $2 \le n \le m / 2$ of Theorem 4.1. -/
theorem theorem_4_1_rank_W2n1_compl (F : Type*) [Field F] {m n : ℕ}
    (hn2 : 2 ≤ n) (hnm : n + 2 ≤ m) :
    (subsetIntersectionMatrix F m 2 n 1).rank =
      (subsetIntersectionMatrix F m 2 (min n (m - n)) 1).rank ∧
      2 ≤ min n (m - n) ∧ 2 * min n (m - n) ≤ m := by
  refine ⟨?_, by omega, by omega⟩
  by_cases hle : n ≤ m - n
  · rw [min_eq_left hle]
  · rw [min_eq_right (by omega : m - n ≤ n)]
    exact rank_subsetIntersectionMatrix_two_one_eq_compl F (by omega : n ≤ m)

end MainTheorem

/-! ### Joint Non-Vacuity Witnesses on Concrete Fields -/

section NonVacuity

private lemma ringChar_zmod_prime {p : ℕ} (hp : p.Prime) : ringChar (ZMod p) = p := by
  have : Fact p.Prime := ⟨hp⟩
  exact ringChar.eq (ZMod p) p

/-- Non-vacuity witness for Row 1 ($\mathrm{char}(F) = 0, 2n < m$): over $\mathbb{Q}$,
$\mathrm{rank}_{\mathbb{Q}} W_{2, 2}^{1}(5) = 10$. -/
theorem rank_W2n1_witness_charZero_lt :
    (subsetIntersectionMatrix ℚ 5 2 2 1).rank = 10 := by
  simpa using rank_W2n1_charZero_lt ℚ (by decide : 2 ≤ 2) (by decide : 2 * 2 ≤ 5)
    (by decide : 2 * 2 < 5)

/-- Non-vacuity witness for Row 2 ($\mathrm{char}(F) = 0, 2n = m$): over $\mathbb{Q}$,
$\mathrm{rank}_{\mathbb{Q}} W_{2, 2}^{1}(4) = 3$. -/
theorem rank_W2n1_witness_charZero_eq :
    (subsetIntersectionMatrix ℚ 4 2 2 1).rank = 3 := by
  simpa using rank_W2n1_charZero_eq ℚ (by decide : 2 ≤ 2) (by decide : 2 * 2 ≤ 4) rfl

/-- Non-vacuity witness for Row 3 ($\mathrm{char}(F) = 2$, $m$ odd): over $\mathbb{F}_2$,
$\mathrm{rank}_{\mathbb{F}_2} W_{2, 2}^{1}(5) = 4$. -/
theorem rank_W2n1_witness_charTwo_odd :
    (subsetIntersectionMatrix (ZMod 2) 5 2 2 1).rank = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa using rank_W2n1_charTwo_odd (ZMod 2) (ringChar_zmod_prime Nat.prime_two)
    (by decide : 2 ≤ 2) (by decide : 2 * 2 ≤ 5) (by decide : Odd 5)

/-- Non-vacuity witness for Row 4 ($\mathrm{char}(F) = 2$, $m$ even, $n$ even): over $\mathbb{F}_2$,
$\mathrm{rank}_{\mathbb{F}_2} W_{2, 2}^{1}(6) = 4$. -/
theorem rank_W2n1_witness_charTwo_even_even :
    (subsetIntersectionMatrix (ZMod 2) 6 2 2 1).rank = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa using rank_W2n1_charTwo_even_even (ZMod 2) (ringChar_zmod_prime Nat.prime_two)
    (by decide : 2 ≤ 2) (by decide : 2 * 2 ≤ 6) (by decide : Even 6) (by decide : Even 2)

/-- Non-vacuity witness for Row 5 ($\mathrm{char}(F) = 2$, $m$ even, $n$ odd): over $\mathbb{F}_2$,
$\mathrm{rank}_{\mathbb{F}_2} W_{2, 3}^{1}(6) = 5$. -/
theorem rank_W2n1_witness_charTwo_even_odd :
    (subsetIntersectionMatrix (ZMod 2) 6 2 3 1).rank = 5 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa using rank_W2n1_charTwo_even_odd (ZMod 2) (ringChar_zmod_prime Nat.prime_two)
    (by decide : 2 ≤ 3) (by decide : 2 * 3 ≤ 6) (by decide : Even 6) (by decide : Odd 3)

/-- Non-vacuity witness for Row 6 ($\mathrm{char}(F) = 3$, $3 \nmid m - 2n$, $3 \nmid n(m - n)$):
over $\mathbb{F}_3$, $\mathrm{rank}_{\mathbb{F}_3} W_{2, 2}^{1}(6) = 15$. -/
theorem rank_W2n1_witness_oddChar_not_dvd_not_dvd :
    (subsetIntersectionMatrix (ZMod 3) 6 2 2 1).rank = 15 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hrc : ringChar (ZMod 3) = 3 := ringChar_zmod_prime Nat.prime_three
  simpa using rank_W2n1_oddChar_not_dvd_not_dvd (ZMod 3)
    (by decide : 2 ≤ 2) (by decide : 2 * 2 ≤ 6) (by omega)
    (by rw [hrc]; decide) (by rw [hrc]; decide)

/-- Non-vacuity witness for Row 7 ($\mathrm{char}(F) = 3$, $3 \nmid m - 2n$, $3 \mid n(m - n)$):
over $\mathbb{F}_3$, $\mathrm{rank}_{\mathbb{F}_3} W_{2, 2}^{1}(5) = 9$. -/
theorem rank_W2n1_witness_oddChar_not_dvd_dvd :
    (subsetIntersectionMatrix (ZMod 3) 5 2 2 1).rank = 9 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hrc : ringChar (ZMod 3) = 3 := ringChar_zmod_prime Nat.prime_three
  simpa using rank_W2n1_oddChar_not_dvd_dvd (ZMod 3)
    (by decide : 2 ≤ 2) (by decide : 2 * 2 ≤ 5) (by omega)
    (by rw [hrc]; decide) (by rw [hrc]; decide)

/-- Non-vacuity witness for Row 8 ($\mathrm{char}(F) = 3$, $3 \mid m - 2n$, $3 \mid m$):
over $\mathbb{F}_3$, $\mathrm{rank}_{\mathbb{F}_3} W_{2, 3}^{1}(6) = 9$. -/
theorem rank_W2n1_witness_oddChar_dvd_dvd :
    (subsetIntersectionMatrix (ZMod 3) 6 2 3 1).rank = 9 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hrc : ringChar (ZMod 3) = 3 := ringChar_zmod_prime Nat.prime_three
  simpa using rank_W2n1_oddChar_dvd_dvd (ZMod 3)
    (by decide : 2 ≤ 3) (by decide : 2 * 3 ≤ 6) (by omega)
    (by rw [hrc]; decide) (by rw [hrc]; decide)

/-- Non-vacuity witness for Row 9 ($\mathrm{char}(F) = 3$, $3 \mid m - 2n$, $3 \nmid m$):
over $\mathbb{F}_3$, $\mathrm{rank}_{\mathbb{F}_3} W_{2, 2}^{1}(7) = 15$. -/
theorem rank_W2n1_witness_oddChar_dvd_not_dvd :
    (subsetIntersectionMatrix (ZMod 3) 7 2 2 1).rank = 15 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hrc : ringChar (ZMod 3) = 3 := ringChar_zmod_prime Nat.prime_three
  simpa using rank_W2n1_oddChar_dvd_not_dvd (ZMod 3)
    (by decide : 2 ≤ 2) (by decide : 2 * 2 ≤ 7) (by omega)
    (by rw [hrc]) (by rw [hrc]; decide)

/-- Non-vacuity witness for Corollary 5.2: over $\mathbb{F}_5$,
$\mathrm{rank}_{\mathbb{F}_5} W_{3, 3}^{1}(7) \ge \binom{7}{3} - \binom{7}{2} = 14$. -/
theorem corollary_5_2_witness :
    14 ≤ (subsetIntersectionMatrix (ZMod 5) 7 3 3 1).rank := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hrc : ringChar (ZMod 5) = 5 := ringChar_zmod_prime (by decide)
  have h := corollary_5_2_ringChar (ZMod 5) (m := 7) (k := 3) (n := 3) (i := 1)
    (by decide) (by decide) (by decide) (Or.inr (by rw [hrc]; decide))
  have h14 : Nat.choose 7 3 - (if 3 = 0 then 0 else Nat.choose 7 (3 - 1)) = 14 := by decide
  rwa [h14] at h

end NonVacuity

end Papers.arxiv_2205_04660
