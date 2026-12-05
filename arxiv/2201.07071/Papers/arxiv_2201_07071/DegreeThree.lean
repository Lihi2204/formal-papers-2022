module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maria Loukaki, "Counting characters of small degree in upper unitriangular groups",
arXiv:2201.07071 (v1), https://arxiv.org/abs/2201.07071 (also J. Pure Appl. Algebra 215, no. 2,
154-160, 2011). Original paper copyright (c) 2011 Maria Loukaki, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2201_07071.SmallDegreeOneTwo

import Mathlib.Algebra.Field.ZMod

/-!
# Irreducible Characters of Degree $q^3$ and Lehrer's and Isaacs's Conjectures for $e \le 3$

This module formalizes Section 7 of Maria Loukaki's paper (`arXiv:2201.07071v1`), completing the
verification of Lehrer's and Isaacs's conjectures for $U_n(\mathbf{F}_q)$ at degrees $q^e$ with
$e \le 3$:

1. **Vanishing and small-rank base cases (Section 7)**: `N_{q^3}(U_n) = 0` for all `n < 5`,
   `N_{q^3}(U_5) = q(q - 1)(2q - 1)`, `N_{q^3}(U_6) = q^2(q - 1)(4q^2 + q - 3)`, the Case 2
   reduction Eq. (7.2) (valid for all `n ≥ 7`), and the base formula
   `N_{q^3}(U_7) = q^2(q - 1)(3q^4 + 6q^3 - 2q^2 - 5q + 1)` (Eq. (7.1)).
2. **Recurrence and explicit polynomial formulas (Section 7)**: the difference identity
   Eq. (7.3), the recurrence Eq. (7.4) for `n ≥ 8`, and agreement with
   `Papers.arxiv_2201_07071.degThreePoly` (Eq. (7.5), with integer-valued coefficients via
   Lemma 1)
   and `Papers.arxiv_2201_07071.degThreeShiftPoly` for every `n : ℕ`.
3. **Lehrer's and Isaacs's conjectures for `e ≤ 3` (Section 1)**: explicit `ℤ[X]` polynomials
   `Papers.arxiv_2201_07071.lehrerSmallDegPoly` and nonnegative-coefficient `ℕ[X]` shifted
   polynomials
   `Papers.arxiv_2201_07071.isaacsSmallDegPoly` matching `N_{q^e}(U_n(F))` for every `e ≤ 3`, `n :
   ℕ`, and
   every finite field `F` of cardinality `q`, together with concrete `ZMod 2` and `ZMod 3`
   witnesses (`N_8(U_5(𝔽₂)) = 6`, `N_{27}(U_5(𝔽₃)) = 30`, `N_8(U_7(𝔽₂)) = 316`,
   `N_8(U_8(𝔽₂)) = 1208`).

## Main declarations

* `Papers.arxiv_2201_07071.numIrredChar_cube_upperUnitriangularGroup_of_lt_five`,
  `Papers.arxiv_2201_07071.numIrredChar_cube_upperUnitriangularGroup_five`,
  `Papers.arxiv_2201_07071.numIrredChar_cube_upperUnitriangularGroup_six`,
  `Papers.arxiv_2201_07071.numIrredChar_cube_upperUnitriangularGroup_rec_qSubgroup`,
  `Papers.arxiv_2201_07071.numIrredChar_cube_upperUnitriangularGroup_seven`: vanishing and
  base evaluations for `N_{q^3}(U_n(F))`.
* `Papers.arxiv_2201_07071.numIrredChar_sq_upperUnitriangularGroup_diff`,
  `Papers.arxiv_2201_07071.numIrredChar_cube_upperUnitriangularGroup_rec`,
  `Papers.arxiv_2201_07071.numIrredChar_cube_upperUnitriangularGroup_eq_eval_degThreePoly`,
  `Papers.arxiv_2201_07071.numIrredChar_cube_upperUnitriangularGroup`,
  `Papers.arxiv_2201_07071.numIrredChar_cube_upperUnitriangularGroup_eq_degThreeShiftPoly`:
  recursive and closed polynomial formulas for `N_{q^3}(U_n(F))`.
* `Papers.arxiv_2201_07071.lehrerSmallDegPoly`, `Papers.arxiv_2201_07071.isaacsSmallDegPoly`,
  `Papers.arxiv_2201_07071.numIrredChar_pow_eq_eval_lehrerSmallDegPoly`,
  `Papers.arxiv_2201_07071.numIrredChar_pow_eq_eval_isaacsSmallDegPoly`,
  `Papers.arxiv_2201_07071.lehrer_conjecture_le_three`,
  `Papers.arxiv_2201_07071.isaacs_conjecture_le_three`: Lehrer's and Isaacs's conjectures
  for `e ≤ 3`.
* `Papers.arxiv_2201_07071.numIrredChar_cube_upperUnitriangularGroup_five_zmod_two`,
  `Papers.arxiv_2201_07071.numIrredChar_cube_upperUnitriangularGroup_five_zmod_three`,
  `Papers.arxiv_2201_07071.numIrredChar_cube_upperUnitriangularGroup_seven_zmod_two`,
  `Papers.arxiv_2201_07071.numIrredChar_cube_upperUnitriangularGroup_eight_zmod_two`:
  concrete non-vacuity checks over `ZMod 2` and `ZMod 3`.

## Source correspondence

* Maria Loukaki, *Counting characters of small degree in upper unitriangular groups*,
  `arXiv:2201.07071v1`:
  - Section 1 (`N_1(U_n)`, Lehrer's conjecture, Isaacs's conjecture, lines 124–156, 171–174):
    `numIrredChar_one_upperUnitriangularGroup_all`, `Papers.arxiv_2201_07071.lehrerSmallDegPoly`,
    `Papers.arxiv_2201_07071.isaacsSmallDegPoly`, `numIrredChar_pow_eq_eval_lehrerSmallDegPoly`,
    `numIrredChar_pow_eq_eval_isaacsSmallDegPoly`, `lehrer_conjecture_le_three`,
    `isaacs_conjecture_le_three`.
  - Section 7 (`n = 5`, `n = 6`, Eq. (7.1), lines 580–588):
    `numIrredChar_cube_upperUnitriangularGroup_five`,
    `numIrredChar_cube_upperUnitriangularGroup_six`,
    `numIrredChar_cube_upperUnitriangularGroup_seven`.
  - Section 7 (Eq. (7.2), Eq. (7.3), Eq. (7.4), Eq. (7.5), lines 591–643):
    `numIrredChar_cube_upperUnitriangularGroup_rec_qSubgroup`,
    `numIrredChar_sq_upperUnitriangularGroup_diff`,
    `numIrredChar_cube_upperUnitriangularGroup_rec`,
    `numIrredChar_cube_upperUnitriangularGroup_eq_eval_degThreePoly`,
    `numIrredChar_cube_upperUnitriangularGroup`.
-/

@[expose] public section

namespace Papers.arxiv_2201_07071

open Polynomial TauCeti TauCeti.UpperUnitriangularGroup
open scoped Papers.arxiv_2201_07071

/-- Explicit integer polynomial in `q` giving `N_{q^e}(U_n(q))` for `e ≤ 3` (`e = 0, 1, 2, 3`). -/
noncomputable def lehrerSmallDegPoly (e n : ℕ) : ℤ[X] :=
  match e with
  | 0 => X ^ (n - 1)
  | 1 => degOnePoly n
  | 2 => degTwoPoly n
  | _ => degThreePoly n

/-- Definitional unfolding of `lehrerSmallDegPoly`. -/
theorem lehrerSmallDegPoly_def (e n : ℕ) :
    lehrerSmallDegPoly e n =
      match e with
      | 0 => X ^ (n - 1)
      | 1 => degOnePoly n
      | 2 => degTwoPoly n
      | _ => degThreePoly n := rfl

@[simp, grind =]
theorem lehrerSmallDegPoly_zero (n : ℕ) : lehrerSmallDegPoly 0 n = X ^ (n - 1) := rfl

@[simp, grind =]
theorem lehrerSmallDegPoly_one (n : ℕ) : lehrerSmallDegPoly 1 n = degOnePoly n := rfl

@[simp, grind =]
theorem lehrerSmallDegPoly_two (n : ℕ) : lehrerSmallDegPoly 2 n = degTwoPoly n := rfl

@[simp, grind =]
theorem lehrerSmallDegPoly_three (n : ℕ) : lehrerSmallDegPoly 3 n = degThreePoly n := rfl

/-- Explicit polynomial in `t = q - 1` with nonnegative integer coefficients (`ℕ[X]`) giving
`N_{q^e}(U_n(q))` when evaluated at `q - 1` for `e ≤ 3` (`e = 0, 1, 2, 3`). -/
noncomputable def isaacsSmallDegPoly (e n : ℕ) : ℕ[X] :=
  match e with
  | 0 => (X + 1) ^ (n - 1)
  | 1 => degOneShiftPoly n
  | 2 => degTwoShiftPoly n
  | _ => degThreeShiftPoly n

/-- Definitional unfolding of `isaacsSmallDegPoly`. -/
theorem isaacsSmallDegPoly_def (e n : ℕ) :
    isaacsSmallDegPoly e n =
      match e with
      | 0 => (X + 1) ^ (n - 1)
      | 1 => degOneShiftPoly n
      | 2 => degTwoShiftPoly n
      | _ => degThreeShiftPoly n := rfl

@[simp, grind =]
theorem isaacsSmallDegPoly_zero (n : ℕ) : isaacsSmallDegPoly 0 n = (X + 1) ^ (n - 1) := rfl

@[simp, grind =]
theorem isaacsSmallDegPoly_one (n : ℕ) : isaacsSmallDegPoly 1 n = degOneShiftPoly n := rfl

@[simp, grind =]
theorem isaacsSmallDegPoly_two (n : ℕ) : isaacsSmallDegPoly 2 n = degTwoShiftPoly n := rfl

@[simp, grind =]
theorem isaacsSmallDegPoly_three (n : ℕ) : isaacsSmallDegPoly 3 n = degThreeShiftPoly n := rfl



/-! ### 1. Vanishing ($n < 5$), Small Ranks ($n = 5, 6, 7$), and Eq. (7.2) (Section 7) -/

section DegreeThreeBase

private lemma upperUnitriangularGroup_fin_zero_subsingleton' (F : Type*) [Ring F] :
    Subsingleton (upperUnitriangularGroup (Fin 0) F) where
  allEq _ _ := UpperUnitriangularGroup.ext fun _ _ _ ↦ by omega

private lemma numIrredChar_eq_zero_of_lt_three_of_ne_one' {F : Type*} [Ring F] [Finite F]
    {n k : ℕ} (hn : n < 3) (hk : k ≠ 1) :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F) k = 0 := by
  have hcomm : IsMulCommutative (upperUnitriangularGroup (Fin n) F) := by
    interval_cases n
    · have _ := upperUnitriangularGroup_fin_zero_subsingleton' F
      exact ⟨⟨fun _ _ ↦ Subsingleton.elim _ _⟩⟩
    · exact ⟨⟨fun _ _ ↦ Subsingleton.elim _ _⟩⟩
    · infer_instance
  exact numIrredCharOfDegree_eq_zero_of_isMulCommutative_of_ne_one hk

private lemma numIrredCharDiv_cube_of_lt {G : Type*} [Group G] [Finite G]
    (q : ℕ) (hq : 1 < q) {a : ℕ} (ha : 3 < a) :
    numIrredCharDiv G (q ^ 3) (q ^ a) = 0 :=
  numIrredCharDiv_of_not_dvd G
    (Nat.not_dvd_of_pos_of_lt (pow_pos (by omega) 3) (Nat.pow_lt_pow_right hq ha))

private lemma numIrredCharDiv_cube_self (G : Type*) [Group G] [Finite G]
    (q : ℕ) (hq : 1 < q) :
    numIrredCharDiv G (q ^ 3) q = numIrredCharOfDegree G (q ^ 2) := by
  rw [show numIrredCharDiv G (q ^ 3) q = numIrredCharDiv G (q ^ 3) (q ^ 1) by rw [pow_one],
    numIrredCharDiv_pow_pow G hq 3 1, ite_eq_left (by decide), show 3 - 1 = 2 by decide]

private lemma numIrredCharDiv_cube_sq (G : Type*) [Group G] [Finite G]
    (q : ℕ) (hq : 1 < q) :
    numIrredCharDiv G (q ^ 3) (q ^ 2) = numIrredCharOfDegree G q := by
  rw [numIrredCharDiv_pow_pow G hq 3 2, ite_eq_left (by decide), show 3 - 2 = 1 by decide, pow_one]

private lemma numIrredCharDiv_cube_cube (G : Type*) [Group G] [Finite G] (q : ℕ) (hq : 0 < q) :
    numIrredCharDiv G (q ^ 3) (q ^ 3) = numIrredCharOfDegree G 1 := by
  rw [numIrredCharDiv_of_dvd _ dvd_rfl, Nat.div_self (pow_pos hq 3)]

variable {F : Type*} [Field F] [Fintype F]

private lemma numIrredChar_cube_three_or_four {n : ℕ} (hn3 : 3 ≤ n) (hn4 : n ≤ 4) :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F) (Fintype.card F ^ 3) = 0 := by
  let G := upperUnitriangularGroup (Fin n) F
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hsum := sum_numIrredCharOfDegree_mul_sq_eq_card (G := G)
  have hcard : Nat.card G = q ^ (n * (n - 1) / 2) := card_upperUnitriangularGroup n
  have hexp3 : 3 ≤ n * (n - 1) / 2 := by
    interval_cases n <;> decide
  have hexp6 : n * (n - 1) / 2 ≤ 6 := by
    interval_cases n <;> decide
  have hq3_le : q ^ 3 ≤ Nat.card G := by
    rw [hcard]
    exact Nat.pow_le_pow_right (by omega) hexp3
  have hcard_le : Nat.card G ≤ q ^ 6 := by
    rw [hcard]
    exact Nat.pow_le_pow_right (by omega) hexp6
  have hne : (1 : ℕ) ≠ q ^ 3 := by
    have h1 : 1 < q ^ 3 := one_lt_pow₀ hq (by decide)
    omega
  have hsub : ({1, q ^ 3} : Finset ℕ) ⊆ Finset.range (Nat.card G + 1) := by
    intro x hx
    rw [Finset.mem_range, Nat.lt_succ_iff]
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Nat.one_le_pow 3 q (by omega) |>.trans hq3_le
    · rw [Finset.mem_singleton.mp hx']
      exact hq3_le
  have hle := Finset.sum_le_sum_of_subset (f := fun k ↦ numIrredCharOfDegree G k * k ^ 2)
    hsub
  rw [Finset.sum_pair hne, hsum] at hle
  have h1 : 1 ≤ numIrredCharOfDegree G 1 := by
    rw [numIrredChar_one_upperUnitriangularGroup (by omega : 1 ≤ n)]
    exact Nat.one_le_pow (n - 1) q (by omega)
  have hpow6 : (q ^ 3) ^ 2 = q ^ 6 := by rw [← pow_mul]
  rw [one_pow, mul_one, hpow6] at hle
  have hlt : numIrredCharOfDegree G (q ^ 3) * q ^ 6 < q ^ 6 := by omega
  by_contra hnz
  have hge1 : 1 ≤ numIrredCharOfDegree G (q ^ 3) := Nat.pos_of_ne_zero hnz
  have hmul : q ^ 6 ≤ numIrredCharOfDegree G (q ^ 3) * q ^ 6 :=
    Nat.le_mul_of_pos_left _ hge1
  omega

/-- For `n < 5` and any finite field `F` of cardinality `q`, `N_{q^3}(U_n(F)) = 0`. -/
theorem numIrredChar_cube_upperUnitriangularGroup_of_lt_five {n : ℕ} (hn : n < 5) :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F) (Fintype.card F ^ 3) = 0 := by
  rcases lt_or_ge n 3 with hn3 | hn3
  · exact numIrredChar_eq_zero_of_lt_three_of_ne_one' hn3
      (Nat.pow_lt_pow_right Fintype.one_lt_card (by decide : 0 < 3)).ne'
  · exact numIrredChar_cube_three_or_four hn3 (Nat.lt_succ_iff.mp hn)

/-- Base formula for `n = 5` (Section 7): for any finite field `F` of cardinality `q`,
`N_{q^3}(U_5(F)) = q * (q - 1) * (2 * q - 1)`. -/
theorem numIrredChar_cube_upperUnitriangularGroup_five :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin 5) F) (Fintype.card F ^ 3) =
      Fintype.card F * (Fintype.card F - 1) * (2 * Fintype.card F - 1) := by
  have hs4 := numIrredChar_case2_eq_s4 (F := F) (n := 5) (by decide) (Fintype.card F ^ 3)
  rw [show (5 - 1 : ℕ) = 4 by decide, show (5 - 2 : ℕ) = 3 by decide,
    show (5 - 3 : ℕ) = 2 by decide] at hs4
  have hSP : (Finset.univ : Finset (Fin 3 × Fin 3)).filter
      (fun p ↦ 0 < p.2.val ∧ p.2 < p.1 ∧ p.1.val + 1 < 3) = ∅ := by decide
  have hSQ : (Finset.univ : Finset (Fin 3 × Fin 3)).filter
      (fun p ↦ p.1 < p.2 ∧ p.2.val + 1 < 3 ∧ ¬ (p.1.val = 0 ∧ p.2.val = 1)) = ∅ := by decide
  have hz43 : numIrredCharOfDegree (upperUnitriangularGroup (Fin 4) F)
      (Fintype.card F ^ 3) = 0 :=
    numIrredChar_cube_upperUnitriangularGroup_of_lt_five (by decide)
  have hd42 : numIrredCharDiv (upperUnitriangularGroup (Fin 4) F)
      (Fintype.card F ^ 3) (Fintype.card F) = Fintype.card F * (Fintype.card F - 1) := by
    rw [numIrredCharDiv_cube_self _ _ Fintype.one_lt_card,
      numIrredChar_sq_upperUnitriangularGroup_four]
  have hd32 : numIrredCharDiv (upperUnitriangularGroup (Fin 3) F)
      (Fintype.card F ^ 3) (Fintype.card F) = 0 := by
    rw [numIrredCharDiv_cube_self _ _ Fintype.one_lt_card,
      numIrredChar_sq_upperUnitriangularGroup_of_lt_four (by decide)]
  have hd31 : numIrredCharDiv (upperUnitriangularGroup (Fin 3) F)
      (Fintype.card F ^ 3) (Fintype.card F ^ 3) = Fintype.card F ^ 2 := by
    rw [numIrredCharDiv_cube_cube _ _ Fintype.card_pos,
      numIrredChar_one_upperUnitriangularGroup (by decide), show 3 - 1 = 2 by decide]
  have hd21 : numIrredCharDiv (upperUnitriangularGroup (Fin 2) F)
      (Fintype.card F ^ 3) (Fintype.card F ^ 3) = Fintype.card F := by
    rw [numIrredCharDiv_cube_cube _ _ Fintype.card_pos,
      numIrredChar_one_upperUnitriangularGroup (by decide), show 2 - 1 = 1 by decide, pow_one]
  have hd3q : numIrredCharDiv (upperUnitriangularGroup (Fin 3) F)
      (Fintype.card F ^ 3) (Fintype.card F ^ 2) = Fintype.card F - 1 := by
    rw [numIrredCharDiv_cube_sq _ _ Fintype.one_lt_card,
      numIrredChar_card_upperUnitriangularGroup_three]
  have hd2q : numIrredCharDiv (upperUnitriangularGroup (Fin 2) F)
      (Fintype.card F ^ 3) (Fintype.card F ^ 2) = 0 := by
    rw [numIrredCharDiv_cube_sq _ _ Fintype.one_lt_card,
      numIrredChar_card_upperUnitriangularGroup_of_lt_three (by decide)]
  rw [hz43, hd42, hd32, hd31, hd21, hd3q, hd2q, hSP, hSQ, Finset.sum_empty, Finset.sum_empty]
    at hs4
  have hsub : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 :=
    Nat.cast_sub (Nat.one_le_of_lt Fintype.one_lt_card)
  have hsub2 : ((2 * Fintype.card F - 1 : ℕ) : ℤ) = 2 * (Fintype.card F : ℤ) - 1 := by
    have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
    omega
  apply Nat.cast_injective (R := ℤ)
  push_cast [hsub] at hs4
  push_cast [hsub, hsub2]
  rw [hs4]
  ring

/-- Base formula for `n = 6` (Section 7): for any finite field `F` of cardinality `q`,
`N_{q^3}(U_6(F)) = q^2 * (q - 1) * (4 * q^2 + q - 3)`. -/
theorem numIrredChar_cube_upperUnitriangularGroup_six :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin 6) F) (Fintype.card F ^ 3) =
      Fintype.card F ^ 2 * (Fintype.card F - 1) *
        (4 * Fintype.card F ^ 2 + Fintype.card F - 3) := by
  have hs4 := numIrredChar_case2_eq_s4 (F := F) (n := 6) (by decide) (Fintype.card F ^ 3)
  rw [show (6 - 1 : ℕ) = 5 by decide, show (6 - 2 : ℕ) = 4 by decide,
    show (6 - 3 : ℕ) = 3 by decide] at hs4
  have hP := sum_trivialColSubgroup_inf_pow_eq_zero_of_le_three (F := F) 6 (by decide : 3 ≤ 3)
  rw [show (6 - 2 : ℕ) = 4 by decide] at hP
  have hSQ : (Finset.univ : Finset (Fin 4 × Fin 4)).filter
      (fun p ↦ p.1 < p.2 ∧ p.2.val + 1 < 4 ∧ ¬ (p.1.val = 0 ∧ p.2.val = 1)) =
      {((0 : Fin 4), (2 : Fin 4)), ((1 : Fin 4), (2 : Fin 4))} := by decide
  have hne02_12 : ((0 : Fin 4), (2 : Fin 4)) ≠ ((1 : Fin 4), (2 : Fin 4)) := by decide
  have h53 := numIrredChar_cube_upperUnitriangularGroup_five (F := F)
  have hd52 : numIrredCharDiv (upperUnitriangularGroup (Fin 5) F)
      (Fintype.card F ^ 3) (Fintype.card F) =
      Fintype.card F * (Fintype.card F - 1) * (2 * Fintype.card F ^ 2 + Fintype.card F - 1) := by
    rw [numIrredCharDiv_cube_self _ _ Fintype.one_lt_card,
      numIrredChar_sq_upperUnitriangularGroup_five]
  have hd42 : numIrredCharDiv (upperUnitriangularGroup (Fin 4) F)
      (Fintype.card F ^ 3) (Fintype.card F) = Fintype.card F * (Fintype.card F - 1) := by
    rw [numIrredCharDiv_cube_self _ _ Fintype.one_lt_card,
      numIrredChar_sq_upperUnitriangularGroup_four]
  have hd44 : numIrredCharDiv (upperUnitriangularGroup (Fin 4) F)
      (Fintype.card F ^ 3) (Fintype.card F ^ 4) = 0 :=
    numIrredCharDiv_cube_of_lt _ Fintype.one_lt_card (by decide)
  have hd34 : numIrredCharDiv (upperUnitriangularGroup (Fin 3) F)
      (Fintype.card F ^ 3) (Fintype.card F ^ 4) = 0 :=
    numIrredCharDiv_cube_of_lt _ Fintype.one_lt_card (by decide)
  have hd43 : numIrredCharDiv (upperUnitriangularGroup (Fin 4) F)
      (Fintype.card F ^ 3) (Fintype.card F ^ 3) = Fintype.card F ^ 3 := by
    rw [numIrredCharDiv_cube_cube _ _ Fintype.card_pos,
      numIrredChar_one_upperUnitriangularGroup (by decide), show 4 - 1 = 3 by decide]
  have hd33 : numIrredCharDiv (upperUnitriangularGroup (Fin 3) F)
      (Fintype.card F ^ 3) (Fintype.card F ^ 3) = Fintype.card F ^ 2 := by
    rw [numIrredCharDiv_cube_cube _ _ Fintype.card_pos,
      numIrredChar_one_upperUnitriangularGroup (by decide), show 3 - 1 = 2 by decide]
  have hQ02 :
      (if h : (0 : Fin 4) < (2 : Fin 4) then
        (numIrredCharDiv (qSubgroup 4 (0 : Fin 4) (2 : Fin 4) h F) (Fintype.card F ^ 3)
          (Fintype.card F ^ ((0 : Fin 4).val + (2 : Fin 4).val)) : ℤ)
      else 0) = 0 := by
    have h02 : (0 : Fin 4) < (2 : Fin 4) := by decide
    rw [dite_eq_left h02, show (0 : Fin 4).val + (2 : Fin 4).val = 2 by decide,
      numIrredCharDiv_cube_sq _ _ Fintype.one_lt_card]
    have hzero := numIrredChar_qSubgroup_four_zero_two (F := F)
    change numIrredCharOfDegree
        (qSubgroup 4 (0 : Fin 4) (2 : Fin 4) h02 F) (Fintype.card F) = 0 at hzero
    rw [hzero, Nat.cast_zero]
  have hQ12 :
      (if h : (1 : Fin 4) < (2 : Fin 4) then
        (numIrredCharDiv (qSubgroup 4 (1 : Fin 4) (2 : Fin 4) h F) (Fintype.card F ^ 3)
          (Fintype.card F ^ ((1 : Fin 4).val + (2 : Fin 4).val)) : ℤ)
      else 0) = (Fintype.card F : ℤ) ^ 3 := by
    have h12 : (1 : Fin 4) < (2 : Fin 4) := by decide
    rw [dite_eq_left h12, show (1 : Fin 4).val + (2 : Fin 4).val = 3 by decide,
      numIrredCharDiv_cube_cube _ _ Fintype.card_pos]
    have hlin := numIrredChar_one_qSubgroup (F := F) (n := 4)
      (i₁ := (1 : Fin 4)) (i₂ := (2 : Fin 4)) h12 (by decide)
    rw [ite_eq_left (by decide), show 4 - 1 = 3 by decide] at hlin
    rw [hlin, Nat.cast_pow]
  rw [h53, hd52, hd42, hd44, hd34, hd43, hd33, hP, hSQ, Finset.sum_pair hne02_12, hQ02, hQ12]
    at hs4
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hsub : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 :=
    Nat.cast_sub (by omega)
  have hsub2 : ((2 * Fintype.card F - 1 : ℕ) : ℤ) = 2 * (Fintype.card F : ℤ) - 1 := by omega
  have hge5 : 1 ≤ 2 * Fintype.card F ^ 2 + Fintype.card F := by nlinarith
  have hsub5 : ((2 * Fintype.card F ^ 2 + Fintype.card F - 1 : ℕ) : ℤ) =
      2 * (Fintype.card F : ℤ) ^ 2 + (Fintype.card F : ℤ) - 1 := by
    rw [Nat.cast_sub hge5]; push_cast; rfl
  have hge6 : 3 ≤ 4 * Fintype.card F ^ 2 + Fintype.card F := by nlinarith
  have hsub6 : ((4 * Fintype.card F ^ 2 + Fintype.card F - 3 : ℕ) : ℤ) =
      4 * (Fintype.card F : ℤ) ^ 2 + (Fintype.card F : ℤ) - 3 := by
    rw [Nat.cast_sub hge6]; push_cast; rfl
  apply Nat.cast_injective (R := ℤ)
  push_cast [hsub, hsub2, hsub5] at hs4
  push_cast [hsub, hsub6]
  rw [hs4]
  ring

/-- **Intermediate Case 2 reduction for `N_{q^3}(U_n(F))`** (Eq. (7.2)): holds for all
`7 ≤ n` (generalizing the `8 ≤ n` range stated in the paper), reducing `N_{q^3}(U_n)` to
`U_{n - 1}`, `U_{n - 2}`, `Q_{n - 2, 1, 3}`, `Q_{n - 2, 2, 3}`, and `Q_{n - 2, 1, 4}`. -/
theorem numIrredChar_cube_upperUnitriangularGroup_rec_qSubgroup {n : ℕ} (hn : 7 ≤ n) :
    (numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F) (Fintype.card F ^ 3) : ℤ) =
      (Fintype.card F : ℤ) *
          numIrredCharOfDegree (upperUnitriangularGroup (Fin (n - 1)) F)
            (Fintype.card F ^ 3) +
        (Fintype.card F : ℤ) *
          numIrredCharOfDegree (upperUnitriangularGroup (Fin (n - 1)) F)
            (Fintype.card F ^ 2) -
        (Fintype.card F : ℤ) *
          numIrredCharOfDegree (upperUnitriangularGroup (Fin (n - 2)) F)
            (Fintype.card F ^ 2) +
        ((Fintype.card F : ℤ) - 1) ^ 2 * (
          (numIrredCharOfDegree
              (qSubgroup (n - 2) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F)
              (Fintype.card F) : ℤ) +
            numIrredCharOfDegree
              (qSubgroup (n - 2) ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F) 1 +
            numIrredCharOfDegree
              (qSubgroup (n - 2) ⟨0, by omega⟩ ⟨3, by omega⟩ (by simp [Fin.lt_def]) F) 1) := by
  have hs4 := numIrredChar_case2_eq_s4 (F := F) (by omega : 5 ≤ n) (Fintype.card F ^ 3)
  have hdiv : ∀ m : ℕ, numIrredCharDiv (upperUnitriangularGroup (Fin m) F)
      (Fintype.card F ^ 3) (Fintype.card F) =
      numIrredCharOfDegree (upperUnitriangularGroup (Fin m) F) (Fintype.card F ^ 2) :=
    fun m ↦ numIrredCharDiv_cube_self _ _ Fintype.one_lt_card
  have hn2 : numIrredCharDiv (upperUnitriangularGroup (Fin (n - 2)) F)
      (Fintype.card F ^ 3) (Fintype.card F ^ (n - 2)) = 0 :=
    numIrredCharDiv_cube_of_lt _ Fintype.one_lt_card (by omega : 3 < n - 2)
  have hn3a : numIrredCharDiv (upperUnitriangularGroup (Fin (n - 3)) F)
      (Fintype.card F ^ 3) (Fintype.card F ^ (n - 2)) = 0 :=
    numIrredCharDiv_cube_of_lt _ Fintype.one_lt_card (by omega : 3 < n - 2)
  have hn2b : numIrredCharDiv (upperUnitriangularGroup (Fin (n - 2)) F)
      (Fintype.card F ^ 3) (Fintype.card F ^ (n - 3)) = 0 :=
    numIrredCharDiv_cube_of_lt _ Fintype.one_lt_card (by omega : 3 < n - 3)
  have hn3b : numIrredCharDiv (upperUnitriangularGroup (Fin (n - 3)) F)
      (Fintype.card F ^ 3) (Fintype.card F ^ (n - 3)) = 0 :=
    numIrredCharDiv_cube_of_lt _ Fintype.one_lt_card (by omega : 3 < n - 3)
  have hP := sum_trivialColSubgroup_inf_pow_eq_zero_of_le_three (F := F) n (by decide : 3 ≤ 3)
  let S := (Finset.univ : Finset (Fin (n - 2) × Fin (n - 2))).filter
    (fun p ↦ p.1 < p.2 ∧ p.2.val + 1 < n - 2 ∧ ¬ (p.1.val = 0 ∧ p.2.val = 1))
  let p₀₂ : Fin (n - 2) × Fin (n - 2) := (⟨0, by omega⟩, ⟨2, by omega⟩)
  let p₁₂ : Fin (n - 2) × Fin (n - 2) := (⟨1, by omega⟩, ⟨2, by omega⟩)
  let p₀₃ : Fin (n - 2) × Fin (n - 2) := (⟨0, by omega⟩, ⟨3, by omega⟩)
  have hp₀₂ : p₀₂ ∈ S := by
    simp only [S, p₀₂, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    omega
  have hp₁₂ : p₁₂ ∈ S.erase p₀₂ := by
    simp only [S, p₀₂, p₁₂, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      Prod.ext_iff, Fin.ext_iff, Fin.lt_def]
    omega
  have hp₀₃ : p₀₃ ∈ (S.erase p₀₂).erase p₁₂ := by
    simp only [S, p₀₂, p₁₂, p₀₃, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      ne_eq, Prod.ext_iff, Fin.ext_iff, Fin.lt_def]
    omega
  have hQ :
      (∑ p ∈ (Finset.univ : Finset (Fin (n - 2) × Fin (n - 2))).filter
          (fun p ↦ p.1 < p.2 ∧ p.2.val + 1 < n - 2 ∧ ¬ (p.1.val = 0 ∧ p.2.val = 1)),
        if h : p.1 < p.2 then
          (numIrredCharDiv (qSubgroup (n - 2) p.1 p.2 h F) (Fintype.card F ^ 3)
            (Fintype.card F ^ (p.1.val + p.2.val)) : ℤ)
        else 0) =
        (numIrredCharOfDegree
            (qSubgroup (n - 2) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F)
            (Fintype.card F) : ℤ) +
          numIrredCharOfDegree
            (qSubgroup (n - 2) ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F) 1 +
          numIrredCharOfDegree
            (qSubgroup (n - 2) ⟨0, by omega⟩ ⟨3, by omega⟩ (by simp [Fin.lt_def]) F) 1 := by
    change (∑ p ∈ S, if h : p.1 < p.2 then _ else 0) = _
    rw [← Finset.add_sum_erase S _ hp₀₂, ← Finset.add_sum_erase (S.erase p₀₂) _ hp₁₂,
      ← Finset.add_sum_erase ((S.erase p₀₂).erase p₁₂) _ hp₀₃]
    have hrest :
        (∑ p ∈ ((S.erase p₀₂).erase p₁₂).erase p₀₃, if h : p.1 < p.2 then
            (numIrredCharDiv (qSubgroup (n - 2) p.1 p.2 h F) (Fintype.card F ^ 3)
              (Fintype.card F ^ (p.1.val + p.2.val)) : ℤ)
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hne03 : p ≠ p₀₃ := (Finset.mem_erase.mp hp).1
      have hp2 := Finset.mem_erase.mp (Finset.mem_erase.mp hp).2
      have hne12 : p ≠ p₁₂ := hp2.1
      have hp1 := Finset.mem_erase.mp hp2.2
      have hne02 : p ≠ p₀₂ := hp1.1
      have hpS := (Finset.mem_filter.mp hp1.2).2
      split_ifs with hlt
      · have hgt : 3 < p.1.val + p.2.val := by
          have h12 : p.1.val < p.2.val := hpS.1
          have hnot01 : ¬ (p.1.val = 0 ∧ p.2.val = 1) := hpS.2.2
          have hnot02 : ¬ (p.1.val = 0 ∧ p.2.val = 2) := fun ⟨h0, h2⟩ ↦
            hne02 (Prod.ext (Fin.ext h0) (Fin.ext h2))
          have hnot12 : ¬ (p.1.val = 1 ∧ p.2.val = 2) := fun ⟨h1, h2⟩ ↦
            hne12 (Prod.ext (Fin.ext h1) (Fin.ext h2))
          have hnot03 : ¬ (p.1.val = 0 ∧ p.2.val = 3) := fun ⟨h0, h3⟩ ↦
            hne03 (Prod.ext (Fin.ext h0) (Fin.ext h3))
          omega
        rw [numIrredCharDiv_cube_of_lt _ Fintype.one_lt_card hgt, Nat.cast_zero]
      · rfl
    have h02 : p₀₂.1 < p₀₂.2 := by simp [p₀₂, Fin.lt_def]
    have h12 : p₁₂.1 < p₁₂.2 := by simp [p₁₂, Fin.lt_def]
    have h03 : p₀₃.1 < p₀₃.2 := by simp [p₀₃, Fin.lt_def]
    have ht02 :
        (if h : p₀₂.1 < p₀₂.2 then
          (numIrredCharDiv (qSubgroup (n - 2) p₀₂.1 p₀₂.2 h F) (Fintype.card F ^ 3)
            (Fintype.card F ^ (p₀₂.1.val + p₀₂.2.val)) : ℤ)
        else 0) =
          (numIrredCharOfDegree
              (qSubgroup (n - 2) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F)
              (Fintype.card F) : ℤ) := by
      rw [dite_eq_left h02, show p₀₂.1.val + p₀₂.2.val = 2 by rfl,
        numIrredCharDiv_cube_sq _ _ Fintype.one_lt_card]
    have ht12 :
        (if h : p₁₂.1 < p₁₂.2 then
          (numIrredCharDiv (qSubgroup (n - 2) p₁₂.1 p₁₂.2 h F) (Fintype.card F ^ 3)
            (Fintype.card F ^ (p₁₂.1.val + p₁₂.2.val)) : ℤ)
        else 0) =
          (numIrredCharOfDegree
              (qSubgroup (n - 2) ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F) 1 : ℤ) := by
      rw [dite_eq_left h12, show p₁₂.1.val + p₁₂.2.val = 3 by rfl,
        numIrredCharDiv_cube_cube _ _ Fintype.card_pos]
    have ht03 :
        (if h : p₀₃.1 < p₀₃.2 then
          (numIrredCharDiv (qSubgroup (n - 2) p₀₃.1 p₀₃.2 h F) (Fintype.card F ^ 3)
            (Fintype.card F ^ (p₀₃.1.val + p₀₃.2.val)) : ℤ)
        else 0) =
          (numIrredCharOfDegree
              (qSubgroup (n - 2) ⟨0, by omega⟩ ⟨3, by omega⟩ (by simp [Fin.lt_def]) F) 1 : ℤ) := by
      rw [dite_eq_left h03, show p₀₃.1.val + p₀₃.2.val = 3 by rfl,
        numIrredCharDiv_cube_cube _ _ Fintype.card_pos]
    rw [ht02, ht12, ht03, hrest, add_zero, add_assoc]
  rw [hs4, hdiv (n - 1), hdiv (n - 2), hn2, hn3a, hn2b, hn3b, hP, hQ]
  simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero]

private lemma cast_sub_four_sq_add_sub_three (q : ℕ) (hq : 2 ≤ q) :
    ((4 * q ^ 2 + q - 3 : ℕ) : ℤ) = 4 * (q : ℤ) ^ 2 + (q : ℤ) - 3 := by
  have hq2 : q ≤ q ^ 2 := Nat.le_self_pow (by decide) q
  rw [Nat.cast_sub (by omega)]
  push_cast
  rfl

private lemma cast_degSeven_factor (q : ℕ) (hq : 2 ≤ q) :
    ((3 * q ^ 4 + 6 * q ^ 3 - 2 * q ^ 2 - 5 * q + 1 : ℕ) : ℤ) =
      3 * (q : ℤ) ^ 4 + 6 * (q : ℤ) ^ 3 - 2 * (q : ℤ) ^ 2 - 5 * (q : ℤ) + 1 := by
  have hq3 : q ≤ q ^ 3 := Nat.le_self_pow (by decide) q
  have hq4 : q ^ 2 ≤ q ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h1 : 2 * q ^ 2 ≤ 3 * q ^ 4 + 6 * q ^ 3 := by omega
  have h2 : 5 * q ≤ 3 * q ^ 4 + 6 * q ^ 3 - 2 * q ^ 2 := by omega
  rw [Nat.cast_add, Nat.cast_sub h2, Nat.cast_sub h1]
  push_cast
  rfl

/-- **Base formula for `n = 7`** (Eq. (7.1)): for any finite field `F` of cardinality `q`,
`N_{q^3}(U_7(F)) = q^2 * (q - 1) * (3 * q^4 + 6 * q^3 - 2 * q^2 - 5 * q + 1)`. -/
theorem numIrredChar_cube_upperUnitriangularGroup_seven :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin 7) F) (Fintype.card F ^ 3) =
      Fintype.card F ^ 2 * (Fintype.card F - 1) *
        (3 * Fintype.card F ^ 4 + 6 * Fintype.card F ^ 3 - 2 * Fintype.card F ^ 2 -
          5 * Fintype.card F + 1) := by
  have hrec := numIrredChar_cube_upperUnitriangularGroup_rec_qSubgroup (F := F) (by decide : 7 ≤ 7)
  have h63 := numIrredChar_cube_upperUnitriangularGroup_six (F := F)
  have h62 :
      (numIrredCharOfDegree (upperUnitriangularGroup (Fin 6) F)
          (Fintype.card F ^ 2) : ℤ) =
        (Fintype.card F : ℤ) ^ 2 * ((Fintype.card F : ℤ) - 1) *
          ((Fintype.card F : ℤ) ^ 3 + 3 * (Fintype.card F : ℤ) ^ 2 + (Fintype.card F : ℤ) - 2) := by
    rw [numIrredChar_sq_upperUnitriangularGroup_eq_eval_degTwoPoly 6,
      eval_degTwoPoly (by decide : 5 ≤ 6)]
    norm_num
  have h52 := numIrredChar_sq_upperUnitriangularGroup_five (F := F)
  have hQ02 := numIrredChar_card_qSubgroup_five_zero_two (F := F)
  have hQ12 := numIrredChar_one_qSubgroup (F := F) (n := 5) (i₁ := ⟨1, by decide⟩)
    (i₂ := ⟨2, by decide⟩) (by decide) (by decide)
  rw [ite_eq_left (by decide), show 5 - 1 = 4 by decide] at hQ12
  have hQ03 := numIrredChar_one_qSubgroup (F := F) (n := 5) (i₁ := ⟨0, by decide⟩)
    (i₂ := ⟨3, by decide⟩) (by decide) (by decide)
  rw [ite_eq_right (by decide : ¬ (0 + 1 = 3))] at hQ03
  change (numIrredCharOfDegree (upperUnitriangularGroup (Fin 7) F)
      (Fintype.card F ^ 3) : ℤ) =
    (Fintype.card F : ℤ) * _ + (Fintype.card F : ℤ) * _ - (Fintype.card F : ℤ) * _ +
      ((Fintype.card F : ℤ) - 1) ^ 2 *
        ((numIrredCharOfDegree
            (qSubgroup 5 ⟨0, by decide⟩ ⟨2, by decide⟩ (by simp) F) (Fintype.card F) : ℤ) +
          numIrredCharOfDegree
            (qSubgroup 5 ⟨1, by decide⟩ ⟨2, by decide⟩ (by simp [Fin.lt_def]) F) 1 +
          numIrredCharOfDegree
            (qSubgroup 5 ⟨0, by decide⟩ ⟨3, by decide⟩ (by simp [Fin.lt_def]) F) 1) at hrec
  rw [h63, h62, h52, hQ02, hQ12, hQ03] at hrec
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq2 : Fintype.card F ≤ Fintype.card F ^ 2 := Nat.le_self_pow (by decide) _
  have hsub : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 := Nat.cast_sub (by omega)
  have hsub5 : ((2 * Fintype.card F ^ 2 + Fintype.card F - 1 : ℕ) : ℤ) =
      2 * (Fintype.card F : ℤ) ^ 2 + (Fintype.card F : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have hsub6 := cast_sub_four_sq_add_sub_three (Fintype.card F) hq
  have hsub_sq : ((Fintype.card F ^ 2 - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) ^ 2 - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have hsub7 := cast_degSeven_factor (Fintype.card F) hq
  apply Nat.cast_injective (R := ℤ)
  push_cast [hsub, hsub5, hsub6, hsub_sq] at hrec
  push_cast [hsub, hsub7]
  rw [hrec]
  ring

end DegreeThreeBase

/-! ### 2. Recurrence (Eq. (7.3), Eq. (7.4)) and Polynomial Formula (Eq. (7.5)) -/

section DegreeThreeGeneral

variable {F : Type*} [Field F] [Fintype F]

/-- **Degree-`q^2` character difference formula** (Eq. (7.3)): for `8 ≤ n` and any finite
field `F` of cardinality `q`, expresses `N_{q^2}(U_{n - 1}) - N_{q^2}(U_{n - 2})` explicitly as a
polynomial in `q`. -/
theorem numIrredChar_sq_upperUnitriangularGroup_diff {n : ℕ} (hn : 8 ≤ n) :
    (numIrredCharOfDegree (upperUnitriangularGroup (Fin (n - 1)) F)
        (Fintype.card F ^ 2) : ℤ) -
      numIrredCharOfDegree (upperUnitriangularGroup (Fin (n - 2)) F)
        (Fintype.card F ^ 2) =
      (Fintype.card F : ℤ) ^ (n - 6) * ((Fintype.card F : ℤ) - 1) *
        (((n - 6 : ℕ) : ℤ) * (Fintype.card F : ℤ) ^ 4 +
          ((((n - 5).choose 2 : ℕ) : ℤ) - ((n - 7 : ℕ) : ℤ) + 2) * (Fintype.card F : ℤ) ^ 3 -
          (((n - 7) * (n - 6) + 1 : ℕ) : ℤ) * (Fintype.card F : ℤ) ^ 2 +
          (4 - (n : ℤ) + (((n - 7).choose 2 : ℕ) : ℤ)) * (Fintype.card F : ℤ) +
          ((n - 6 : ℕ) : ℤ)) := by
  rw [numIrredChar_sq_upperUnitriangularGroup_eq_eval_degTwoPoly (n - 1),
    numIrredChar_sq_upperUnitriangularGroup_eq_eval_degTwoPoly (n - 2),
    eval_degTwoPoly_diff hn]

private lemma numIrredChar_cube_rec_eq_degThreePoly_step {n : ℕ} (hn : 8 ≤ n) :
    (numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F) (Fintype.card F ^ 3) : ℤ) -
      (Fintype.card F : ℤ) *
        numIrredCharOfDegree (upperUnitriangularGroup (Fin (n - 1)) F)
          (Fintype.card F ^ 3) =
      (degThreePoly n).eval (Fintype.card F : ℤ) -
        (Fintype.card F : ℤ) * (degThreePoly (n - 1)).eval (Fintype.card F : ℤ) := by
  have hrec := numIrredChar_cube_upperUnitriangularGroup_rec_qSubgroup (F := F) (by omega : 7 ≤ n)
  have hQ02 := numIrredChar_card_qSubgroup_zero_two_of_six_le (F := F) (n := n - 2) (by omega)
  rw [show n - 2 - 2 = n - 4 by omega, show n - 2 - 5 = n - 7 by omega] at hQ02
  have hQ12 := numIrredChar_one_qSubgroup (F := F) (n := n - 2)
    (i₁ := ⟨1, by omega⟩) (i₂ := ⟨2, by omega⟩)
    (by simp [Fin.lt_def]) (by change 2 + 1 < n - 2; omega)
  rw [ite_eq_left (by change (1 : ℕ) + 1 = 2; decide), show n - 2 - 1 = n - 3 by omega] at hQ12
  have hQ03 := numIrredChar_one_qSubgroup (F := F) (n := n - 2)
    (i₁ := ⟨0, by omega⟩) (i₂ := ⟨3, by omega⟩)
    (by simp [Fin.lt_def]) (by change 3 + 1 < n - 2; omega)
  rw [ite_eq_right (by change ¬ ((0 : ℕ) + 1 = 3); decide)] at hQ03
  rw [numIrredChar_sq_upperUnitriangularGroup_eq_eval_degTwoPoly (n - 1),
    numIrredChar_sq_upperUnitriangularGroup_eq_eval_degTwoPoly (n - 2),
    hQ02, hQ12, hQ03] at hrec
  have hsub : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 :=
    Nat.cast_sub (Nat.one_le_of_lt Fintype.one_lt_card)
  push_cast [hsub] at hrec
  have hpoly := eval_degThreePoly_recurrence_degTwo hn (Fintype.card F : ℤ)
  linear_combination hrec - hpoly

/-- **Degree-`q^3` character recurrence** (Eq. (7.4)): for `8 ≤ n` and any finite field `F`
of cardinality `q`, expresses `N_{q^3}(U_n(F))` recursively in terms of `q * N_{q^3}(U_{n - 1}(F))`
and an explicit polynomial correction in `q`. -/
theorem numIrredChar_cube_upperUnitriangularGroup_rec {n : ℕ} (hn : 8 ≤ n) :
    (numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F) (Fintype.card F ^ 3) : ℤ) =
      (Fintype.card F : ℤ) *
          numIrredCharOfDegree (upperUnitriangularGroup (Fin (n - 1)) F)
            (Fintype.card F ^ 3) +
        (Fintype.card F : ℤ) ^ (n - 5) * ((Fintype.card F : ℤ) - 1) *
          ((Fintype.card F : ℤ) ^ 5 + (2 * (n : ℤ) - 14) * (Fintype.card F : ℤ) ^ 4 +
            (25 - 3 * (n : ℤ) + (((n - 5).choose 2 : ℕ) : ℤ)) * (Fintype.card F : ℤ) ^ 3 +
            ((n : ℤ) - 11 - (((n - 7) * (n - 6) : ℕ) : ℤ)) * (Fintype.card F : ℤ) ^ 2 +
            (5 - (n : ℤ) + (((n - 7).choose 2 : ℕ) : ℤ)) * (Fintype.card F : ℤ) +
            ((n - 6 : ℕ) : ℤ)) := by
  have hstep := numIrredChar_cube_rec_eq_degThreePoly_step (F := F) hn
  have hpoly := eval_degThreePoly_recurrence hn (Fintype.card F : ℤ)
  linear_combination hstep + hpoly

/-- **Closed polynomial evaluation formula for `N_{q^3}(U_n(F))`**: agrees with
`(degThreePoly n).eval (Fintype.card F : ℤ)` for every `n : ℕ`. -/
theorem numIrredChar_cube_upperUnitriangularGroup_eq_eval_degThreePoly (n : ℕ) :
    (numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F) (Fintype.card F ^ 3) : ℤ) =
      (degThreePoly n).eval (Fintype.card F : ℤ) := by
  rcases lt_or_ge n 5 with hn5 | hn5
  · rw [numIrredChar_cube_upperUnitriangularGroup_of_lt_five hn5,
      degThreePoly_of_lt_five hn5, Polynomial.eval_zero, Nat.cast_zero]
  · rcases eq_or_lt_of_le hn5 with rfl | hn6
    · rw [numIrredChar_cube_upperUnitriangularGroup_five, eval_degThreePoly_five]
      have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
      have hsub : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 :=
        Nat.cast_sub (by omega)
      have hsub2 : ((2 * Fintype.card F - 1 : ℕ) : ℤ) = 2 * (Fintype.card F : ℤ) - 1 := by omega
      push_cast [hsub, hsub2]
      rfl
    · have h6 : 6 ≤ n := Nat.succ_le_of_lt hn6
      rcases eq_or_lt_of_le h6 with rfl | hn7
      · rw [numIrredChar_cube_upperUnitriangularGroup_six, eval_degThreePoly_six]
        have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
        have hsub : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 :=
          Nat.cast_sub (by omega)
        have hsub6 := cast_sub_four_sq_add_sub_three (Fintype.card F) hq
        push_cast [hsub, hsub6]
        rfl
      · have h7 : 7 ≤ n := Nat.succ_le_of_lt hn7
        clear hn5 hn6 h6 hn7
        induction n, h7 using Nat.le_induction with
        | base =>
            rw [numIrredChar_cube_upperUnitriangularGroup_seven,
              eval_degThreePoly_seven]
            have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
            have hsub : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 :=
              Nat.cast_sub (by omega)
            have hsub7 := cast_degSeven_factor (Fintype.card F) hq
            push_cast [hsub, hsub7]
            rfl
        | succ m _ ih =>
            have hm8 : 8 ≤ m + 1 := by omega
            have hstep := numIrredChar_cube_rec_eq_degThreePoly_step (F := F) hm8
            rw [Nat.add_sub_cancel] at hstep
            linear_combination hstep + (Fintype.card F : ℤ) * ih

/-- **Explicit closed formula for `N_{q^3}(U_n(F))`** (Eq. (7.5)): for `7 ≤ n` and any
finite field `F` of cardinality `q`, expresses `N_{q^3}(U_n(F))` using the six integer-valued
coefficient sequences `degThreeCoeffAInt` through `degThreeCoeffFInt`. -/
theorem numIrredChar_cube_upperUnitriangularGroup {n : ℕ} (hn : 7 ≤ n) :
    (numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F) (Fintype.card F ^ 3) : ℤ) =
      (Fintype.card F : ℤ) ^ (n - 5) * ((Fintype.card F : ℤ) - 1) *
        (degThreeCoeffAInt n * (Fintype.card F : ℤ) ^ 5 +
          degThreeCoeffBInt n * (Fintype.card F : ℤ) ^ 4 +
          degThreeCoeffCInt n * (Fintype.card F : ℤ) ^ 3 +
          degThreeCoeffDInt n * (Fintype.card F : ℤ) ^ 2 +
          degThreeCoeffEInt n * (Fintype.card F : ℤ) +
          degThreeCoeffFInt n) := by
  rw [numIrredChar_cube_upperUnitriangularGroup_eq_eval_degThreePoly,
    eval_degThreePoly hn]

/-- Shifted polynomial evaluation formula for `N_{q^3}(U_n(F))` in `t = q - 1` for every `n : ℕ`.
-/
theorem numIrredChar_cube_upperUnitriangularGroup_eq_degThreeShiftPoly (n : ℕ) :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F) (Fintype.card F ^ 3) =
      (degThreeShiftPoly n).eval (Fintype.card F - 1) := by
  apply Nat.cast_injective (R := ℤ)
  rw [numIrredChar_cube_upperUnitriangularGroup_eq_eval_degThreePoly,
    eval_degThreeShiftPoly_eq_eval_degThreePoly n
      (Nat.one_le_of_lt Fintype.one_lt_card)]

end DegreeThreeGeneral

/-! ### 3. Lehrer's and Isaacs's Conjectures for $e \le 3$ -/

section SmallDegreeConjectures

/-- For every `n : ℕ` (including `n = 0`) and any finite field `F` of cardinality `q`,
`N_1(U_n(F)) = q ^ (n - 1)`. -/
theorem numIrredChar_one_upperUnitriangularGroup_all {F : Type*} [Field F] [Fintype F]
    (n : ℕ) :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F) 1 =
      Fintype.card F ^ (n - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub := upperUnitriangularGroup_fin_zero_subsingleton' F
    have hcomm : IsMulCommutative (upperUnitriangularGroup (Fin 0) F) :=
      ⟨⟨fun _ _ ↦ Subsingleton.elim _ _⟩⟩
    rw [numIrredCharOfDegree_one_of_isMulCommutative, card_upperUnitriangularGroup 0]
  · exact numIrredChar_one_upperUnitriangularGroup hn

/-- For every `e ≤ 3`, every `n : ℕ`, and any finite field `F` of cardinality `q`,
`N_{q^e}(U_n(F))` agrees with the integer polynomial evaluation
`(lehrerSmallDegPoly e n).eval (q : ℤ)`. -/
theorem numIrredChar_pow_eq_eval_lehrerSmallDegPoly {e : ℕ} (he : e ≤ 3) (n : ℕ)
    {F : Type*} [Field F] [Fintype F] :
    (numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F)
        (Fintype.card F ^ e) : ℤ) =
      (lehrerSmallDegPoly e n).eval (Fintype.card F : ℤ) := by
  interval_cases e
  · rw [pow_zero, numIrredChar_one_upperUnitriangularGroup_all n,
      lehrerSmallDegPoly_zero, Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_pow]
  · rw [pow_one, lehrerSmallDegPoly_one]
    exact numIrredChar_card_upperUnitriangularGroup_eq_eval_degOnePoly n
  · rw [lehrerSmallDegPoly_two]
    exact numIrredChar_sq_upperUnitriangularGroup_eq_eval_degTwoPoly n
  · rw [lehrerSmallDegPoly_three]
    exact numIrredChar_cube_upperUnitriangularGroup_eq_eval_degThreePoly n

/-- For every `e ≤ 3`, every `n : ℕ`, and any finite field `F` of cardinality `q`,
`N_{q^e}(U_n(F))` agrees with the nonnegative-coefficient polynomial evaluation
`(isaacsSmallDegPoly e n).eval (q - 1)`. -/
theorem numIrredChar_pow_eq_eval_isaacsSmallDegPoly {e : ℕ} (he : e ≤ 3) (n : ℕ)
    {F : Type*} [Field F] [Fintype F] :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F) (Fintype.card F ^ e) =
      (isaacsSmallDegPoly e n).eval (Fintype.card F - 1) := by
  interval_cases e
  · rw [pow_zero, numIrredChar_one_upperUnitriangularGroup_all n,
      isaacsSmallDegPoly_zero, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one,
      Nat.sub_add_cancel (Nat.one_le_of_lt Fintype.one_lt_card)]
  · rw [pow_one, isaacsSmallDegPoly_one]
    exact numIrredChar_card_upperUnitriangularGroup_eq_degOneShiftPoly n
  · rw [isaacsSmallDegPoly_two]
    exact numIrredChar_sq_upperUnitriangularGroup_eq_degTwoShiftPoly n
  · rw [isaacsSmallDegPoly_three]
    exact numIrredChar_cube_upperUnitriangularGroup_eq_degThreeShiftPoly n

/-- **Lehrer's conjecture for `e ≤ 3`** (Section 1): for each `e ≤ 3` and `n : ℕ`, there exists an
integer polynomial `P : ℤ[X]` depending only on `e` and `n` such that
`N_{q^e}(U_n(F)) = P.eval q` for every finite field `F` of cardinality `q`. -/
theorem lehrer_conjecture_le_three {e : ℕ} (he : e ≤ 3) (n : ℕ) :
    ∃ P : Polynomial ℤ, ∀ (F : Type*) [Field F] [Fintype F],
      (numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F)
          (Fintype.card F ^ e) : ℤ) = P.eval (Fintype.card F : ℤ) :=
  ⟨lehrerSmallDegPoly e n,
    fun _ _ _ ↦ numIrredChar_pow_eq_eval_lehrerSmallDegPoly he n⟩

/-- **Isaacs's conjecture for `e ≤ 3`** (Section 1 & Acknowledgments): for each `e ≤ 3` and `n : ℕ`,
there exists a polynomial `P : ℕ[X]` with nonnegative integer coefficients depending only on `e` and
`n` such that `N_{q^e}(U_n(F)) = P.eval (q - 1)` for every finite field `F` of cardinality `q`. -/
theorem isaacs_conjecture_le_three {e : ℕ} (he : e ≤ 3) (n : ℕ) :
    ∃ P : Polynomial ℕ, ∀ (F : Type*) [Field F] [Fintype F],
      numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F) (Fintype.card F ^ e) =
        P.eval (Fintype.card F - 1) :=
  ⟨isaacsSmallDegPoly e n,
    fun _ _ _ ↦ numIrredChar_pow_eq_eval_isaacsSmallDegPoly he n⟩

end SmallDegreeConjectures

/-! ### 4. Concrete Non-Vacuity Witnesses over `ZMod 2` and `ZMod 3` -/

section ConcreteWitnesses

/-- Concrete intended-domain witness: `N_8(U_5(𝔽₂)) = 6`. -/
theorem numIrredChar_cube_upperUnitriangularGroup_five_zmod_two :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin 5) (ZMod 2)) (2 ^ 3) = 6 := by
  have hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have heq := numIrredChar_cube_upperUnitriangularGroup_five (F := ZMod 2)
  rw [hcard] at heq
  exact heq

/-- Concrete intended-domain witness: `N_{27}(U_5(𝔽₃)) = 30`. -/
theorem numIrredChar_cube_upperUnitriangularGroup_five_zmod_three :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin 5) (ZMod 3)) (3 ^ 3) = 30 := by
  have hp3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have heq := numIrredChar_cube_upperUnitriangularGroup_five (F := ZMod 3)
  rw [hcard] at heq
  exact heq

/-- Concrete intended-domain witness: `N_8(U_7(𝔽₂)) = 316`. -/
theorem numIrredChar_cube_upperUnitriangularGroup_seven_zmod_two :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin 7) (ZMod 2)) (2 ^ 3) = 316 := by
  have hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have heq := numIrredChar_cube_upperUnitriangularGroup_seven (F := ZMod 2)
  rw [hcard] at heq
  exact heq

/-- Concrete intended-domain witness: `N_8(U_8(𝔽₂)) = 1208`. -/
theorem numIrredChar_cube_upperUnitriangularGroup_eight_zmod_two :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin 8) (ZMod 2)) (2 ^ 3) = 1208 := by
  have hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have heq := numIrredChar_cube_upperUnitriangularGroup (F := ZMod 2) (by decide : 7 ≤ 8)
  rw [hcard] at heq
  apply Nat.cast_injective (R := ℤ)
  rw [heq]
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [ratCast_degThreeCoeffAInt, ratCast_degThreeCoeffBInt,
    ratCast_degThreeCoeffCInt, ratCast_degThreeCoeffDInt,
    ratCast_degThreeCoeffEInt, ratCast_degThreeCoeffFInt,
    eval_degThreeCoeffA, eval_degThreeCoeffB,
    eval_degThreeCoeffC, eval_degThreeCoeffD,
    eval_degThreeCoeffE, eval_degThreeCoeffF]
  norm_num

end ConcreteWitnesses

end Papers.arxiv_2201_07071
