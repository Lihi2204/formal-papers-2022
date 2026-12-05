module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Zhang, H. D. Yan, "On the c-differential
   spectrum of power functions over finite fields", arXiv:2201.06172 (v1),
   https://arxiv.org/abs/2201.06172. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Multiset.Defs
public import Papers.arxiv_2201_06172.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2201_06172.Lemmas
import Papers.arxiv_2201_06172.SpectrumProperties

/-!
# $(-1)$-Differential Spectra of Ternary Power Functions

This module formalizes the first two theorems of Subsection 4.2 of Zhang–Yan
(`arXiv:2201.06172v1`): the $(-1)$-differential uniformity and $(-1)$-differential spectrum of
$G(x) = x^{(3^n + 3)/2}$ for even $n \ge 2$ (`Theorem 4` / `p=3-niseven`) and of
$H(x) = x^{3^n - 3}$ for $n \ge 2$ (`Theorem 5` / `p=3d=-2`) over $\mathbb{F}_{3^n}$.

## Main declarations

* `Papers.arxiv_2201_06172.isAPcN_ternaryHalfAddThree_neg_one`,
  `Papers.arxiv_2201_06172.cDiffUniformity_ternaryHalfAddThree_neg_one`,
  `Papers.arxiv_2201_06172.cDiffSpectrum_ternaryHalfAddThree_neg_one`:
  $\mathrm{AP}c\mathrm{N}$ property and $(-1)$-differential spectrum of $G(x) = x^{(3^n + 3)/2}$
  for even $n \ge 2$ (`Theorem 4`).
* `Papers.arxiv_2201_06172.cDiffSpectrumCount_ternarySubThree_neg_one_mod4_zero`,
  `Papers.arxiv_2201_06172.cDiffSpectrumCount_ternarySubThree_neg_one_mod4_two`,
  `Papers.arxiv_2201_06172.cDiffSpectrumCount_ternarySubThree_neg_one_odd`:
  exact spectrum multiplicities ${}_{-1}\omega_i$ of $H(x) = x^{3^n - 3}$ for all $n \ge 2$
  (`Theorem 5`).
* `Papers.arxiv_2201_06172.cDiffUniformity_ternarySubThree_neg_one_of_dvd_four`,
  `Papers.arxiv_2201_06172.cDiffUniformity_ternarySubThree_neg_one_of_not_dvd_four`,
  `Papers.arxiv_2201_06172.cDiffSpectrum_ternarySubThree_neg_one_mod4_zero`,
  `Papers.arxiv_2201_06172.cDiffSpectrum_ternarySubThree_neg_one_mod4_two`,
  `Papers.arxiv_2201_06172.cDiffSpectrum_ternarySubThree_neg_one_odd`:
  $(-1)$-differential uniformity and spectrum multiset $\mathbb{S}$ of $H(x) = x^{3^n - 3}$
  (`Theorem 5`).

## Source correspondence

* `arXiv:2201.06172v1`:
  * Subsection 4.2, Theorem 4 (`p=3-niseven`, lines 486–499):
    `isAPcN_ternaryHalfAddThree_neg_one`, `cDiffSpectrum_ternaryHalfAddThree_neg_one`.
  * Subsection 4.2, Theorem 5 (`p=3d=-2`, lines 505–580):
    `cDiffSpectrumCount_ternarySubThree_neg_one_{mod4_zero,mod4_two,odd}`,
    `cDiffSpectrum_ternarySubThree_neg_one_{mod4_zero,mod4_two,odd}`.

## Formalization Notes

* In `arXiv:2201.06172v1`, Theorem 4 (`p=3-niseven`, line 487) carries the standing hypothesis
  `Even n` stated in the immediately preceding sentence (line 486); for odd $n \ge 3$ (e.g.
  $n = 3$ over $\mathbb{F}_{3^3}$ in `Papers.arxiv_2201_06172.Errata`), ${}_{-1}\omega_1 \ne 1$.
* Theorem 5 (`p=3d=-2`, lines 505–512) requires the dimension bound `2 ≤ n`: when $n = 1$,
  $3^1 - 3 = 0$, so $H(x) = x^0 = 1$ has ${}_{-1}\Delta_H = 3 \ne 4$ and ${}_{-1}\omega_4 = 0$
  (see `errata_thm5_n_eq_one_counterexample` in `Papers.arxiv_2201_06172.Errata`).
* In Theorem 5 for $n \equiv 0 \pmod 4$, the multiplicity ${}_{-1}\omega_0$ satisfies
  $8 \cdot {}_{-1}\omega_0 = 5 \cdot 3^n - 5$ (the source prints $(5 \cdot 3^n - 3)/8$, which
  has the same integer-division quotient since $5 \cdot 3^n \equiv 5 \pmod 8$, while
  $(5 \cdot 3^n - 5)/8$ is exact). For $n = 2$, ${}_{-1}\omega_4 = (3^2 - 9)/8 = 0$ so
  ${}_{-1}\Delta_H = 2$ and $\mathbb{S} = \{4, 1, 4\}$, whereas for $n \ge 3$ with $4 \nmid n$ we
  have ${}_{-1}\omega_4 > 0$ and ${}_{-1}\Delta_H = 4$.
-/

public section

namespace Papers.arxiv_2201_06172

section CharThreeHelpers

private lemma three_eq_zero (F : Type*) [Field F] [Algebra (ZMod 3) F] : (3 : F) = 0 := by
  have h := (map_natCast (algebraMap (ZMod 3) F) 3).symm
  simp only [Nat.cast_ofNat] at h
  rw [h, show (3 : ZMod 3) = 0 from rfl, map_zero]

private lemma ringChar_ne_two (F : Type*) [Field F] [Algebra (ZMod 3) F] : ringChar F ≠ 2 := by
  intro h2
  have hdvd : ringChar F ∣ 3 := ringChar.dvd (by exact_mod_cast three_eq_zero F)
  rw [h2] at hdvd; norm_num at hdvd

private lemma neg_one_ne_one_charThree (F : Type*) [Field F] [Algebra (ZMod 3) F] :
    (-1 : F) ≠ 1 :=
  Ring.neg_one_ne_one_of_char_ne_two (ringChar_ne_two F)

private lemma three_pow_mod_four (n : ℕ) : 3 ^ n % 4 = if Even n then 1 else 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    rcases Nat.even_or_odd n with he | ho
    · simp [he, show ¬ Even (n + 1) by simp [Nat.even_add_one, he]]
    · simp [Nat.not_even_iff_odd.mpr ho, ho.add_one]

private lemma three_pow_mod_eight {n : ℕ} (heven : Even n) : 3 ^ n % 8 = 1 := by
  rcases heven with ⟨k, rfl⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 3 ^ (k + 1 + (k + 1)) = 9 * 3 ^ (k + k) by
      rw [show k + 1 + (k + 1) = (k + k) + 2 by omega, pow_add]; ring, Nat.mul_mod, ih]

private lemma quadraticChar_eq_pow_charThree {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 3) F] (a : F) :
    (quadraticChar F a : F) = a ^ (Fintype.card F / 2) :=
  quadraticChar_eq_pow_of_char_ne_two' (ringChar_ne_two F) a

private lemma quadraticChar_neg_one_of_card_three_pow {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 3) F] {n : ℕ} (hq : Fintype.card F = 3 ^ n) :
    quadraticChar F (-1) = if Even n then 1 else -1 := by
  have hpos : 0 < 3 ^ n := Nat.pow_pos (by decide)
  rw [quadraticChar_eq_pow_of_char_ne_two (ringChar_ne_two F) (neg_ne_zero.mpr one_ne_zero), hq]
  have hmod := three_pow_mod_four n
  by_cases he : Even n
  · simp only [he, ↓reduceIte] at hmod ⊢
    rw [(Nat.even_iff.mpr (by omega)).neg_one_pow]; simp
  · simp only [he, ↓reduceIte] at hmod ⊢
    rw [(Nat.odd_iff.mpr (by omega)).neg_one_pow,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (neg_one_ne_one_charThree F))]

private lemma odd_card_iff_odd_card_fixed {α : Type*} [DecidableEq α] (S : Finset α)
    (σ : α → α) (hσ_inv : ∀ x ∈ S, σ (σ x) = x) (hσ_mem : ∀ x ∈ S, σ x ∈ S) :
    Odd S.card ↔ Odd (S.filter fun x ↦ σ x = x).card := by
  have hpart :=
    (Finset.sum_filter_add_sum_filter_not S (fun x ↦ σ x = x) (fun _ ↦ (1 : ZMod 2))).symm
  have hzero : (∑ _x ∈ S.filter (fun x ↦ ¬ σ x = x), (1 : ZMod 2)) = 0 := by
    refine Finset.sum_involution (f := fun _ : α ↦ (1 : ZMod 2)) (fun x _ ↦ σ x)
      (fun _ _ ↦ rfl) (fun x hx _ ↦ (Finset.mem_filter.mp hx).2) ?_
      (fun x hx ↦ hσ_inv x (Finset.mem_filter.mp hx).1)
    intro x hx; have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
    refine Finset.mem_filter.mpr ⟨hσ_mem x hxS, fun hfix ↦ (Finset.mem_filter.mp hx).2 ?_⟩
    calc σ x = σ (σ (σ x)) := (hσ_inv _ (hσ_mem x hxS)).symm
      _ = σ (σ x) := congrArg σ hfix
      _ = x := hσ_inv x hxS
  rw [hzero, add_zero] at hpart
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hpart
  have hiff : ∀ m : ℕ, (m : ZMod 2) = 1 ↔ Odd m := fun m ↦ by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
      simp only [zero_ne_one, false_iff]; rintro ⟨r, hr⟩; omega
    · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, show ((2 : ℕ) : ZMod 2) = 0 from rfl,
        zero_mul, zero_add]; exact iff_of_true rfl ⟨k, rfl⟩
  rw [← hiff, ← hiff, hpart]

private lemma cDiffEntry_pow_zero_charThree_le_two {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 3) F] {d : ℕ} (hd_pos : 0 < d) (b : F)
    (hsub : ∀ x₀ : F, x₀ ^ d = -b →
      (Finset.univ.filter fun x : F ↦ x ^ d = -b) ⊆ ({x₀, -x₀} : Finset F)) :
    cDiffEntry (fun x : F ↦ x ^ d) (-1) 0 b ≤ 2 := by
  have h1c : (1 : F) - (-1) = -1 := by linear_combination three_eq_zero F
  have heq : Nat.card {x : F // (1 - (-1)) * x ^ d = b} = Nat.card {x : F // x ^ d = -b} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by
      rw [h1c]; exact ⟨fun hx ↦ by linear_combination -hx, fun hx ↦ by linear_combination -hx⟩)
  rw [cDiffEntry_pow_zero_eq_card, heq]
  rcases eq_or_ne (-b) 0 with hb0 | _
  · rw [hb0, Nat.card_congr
      { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨0, zero_pow hd_pos.ne'⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext ((pow_eq_zero_iff hd_pos.ne').mp hx).symm
        right_inv := fun () ↦ rfl }, Nat.card_unique]; omega
  · by_cases hex : ∃ x₀ : F, x₀ ^ d = -b
    · rcases hex with ⟨x₀, hx₀⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact (Finset.card_le_card (hsub x₀ hx₀)).trans (Finset.card_insert_le _ _)
    · rw [Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨x, hx⟩ ↦ hex ⟨x, hx⟩⟩)]; omega

end CharThreeHelpers

section Theorem4

private noncomputable def halfAddThreePow (F : Type*) [Field F] (n : ℕ) (x : F) : F :=
  x ^ ((3 ^ n + 3) / 2)

private lemma halfAddThreePow_eq_quadraticChar_mul_sq {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 3) F] {n : ℕ} (hq : Fintype.card F = 3 ^ n) (x : F) :
    halfAddThreePow F n x = (quadraticChar F x : F) * x ^ 2 := by
  obtain ⟨q, hq_def⟩ : ∃ q, q = 3 ^ n := ⟨3 ^ n, rfl⟩
  have hodd : Odd q := hq_def ▸ (by decide : Odd 3).pow
  rcases hodd with ⟨k, hk⟩
  have hexp : (q + 3) / 2 = q / 2 + 2 := by omega
  rw [halfAddThreePow, ← hq_def, hexp, pow_add, quadraticChar_eq_pow_charThree x, hq, ← hq_def]

private lemma halfAddThreePow_diff_zero {F : Type*} [Field F] (n : ℕ) :
    halfAddThreePow F n (0 + 1) - (-1) * halfAddThreePow F n 0 = 1 := by
  have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
  have hpos : 0 < (3 ^ n + 3) / 2 := by omega
  simp [halfAddThreePow, zero_pow hpos.ne']

private lemma halfAddThreePow_diff_neg_one {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 3) F] {n : ℕ} (heven : Even n) (hq : Fintype.card F = 3 ^ n) :
    halfAddThreePow F n (-1 + 1) - (-1) * halfAddThreePow F n (-1) = 1 := by
  classical
  rw [neg_add_cancel, halfAddThreePow_eq_quadraticChar_mul_sq hq 0,
    halfAddThreePow_eq_quadraticChar_mul_sq hq (-1),
    quadraticChar_neg_one_of_card_three_pow hq]
  simp [heven]

private lemma halfAddThreePow_diff_symm {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 3) F] {n : ℕ} (heven : Even n) (hq : Fintype.card F = 3 ^ n)
    (x : F) :
    halfAddThreePow F n ((-x - 1) + 1) - (-1) * halfAddThreePow F n (-x - 1) =
      halfAddThreePow F n (x + 1) - (-1) * halfAddThreePow F n x := by
  classical
  have hneg1 : quadraticChar F (-1) = 1 := by
    rw [quadraticChar_neg_one_of_card_three_pow hq, ite_eq_left_iff.mpr (fun h ↦ absurd heven h)]
  have h1 : (-x - 1) + 1 = (-1) * x := by ring
  have h2 : -x - 1 = (-1) * (x + 1) := by ring
  rw [h1, h2, halfAddThreePow_eq_quadraticChar_mul_sq hq ((-1) * x),
    halfAddThreePow_eq_quadraticChar_mul_sq hq ((-1) * (x + 1)),
    halfAddThreePow_eq_quadraticChar_mul_sq hq (x + 1),
    halfAddThreePow_eq_quadraticChar_mul_sq hq x,
    map_mul, hneg1, one_mul, map_mul, hneg1, one_mul]
  ring

private lemma halfAddThreePow_diff_one {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 3) F] {n : ℕ} (heven : Even n) (hq : Fintype.card F = 3 ^ n) :
    halfAddThreePow F n (1 + 1) - (-1) * halfAddThreePow F n 1 = -1 := by
  classical
  have h11 : (1 : F) + 1 = -1 := by linear_combination three_eq_zero F
  rw [h11, halfAddThreePow_eq_quadraticChar_mul_sq hq (-1),
    halfAddThreePow_eq_quadraticChar_mul_sq hq 1,
    quadraticChar_neg_one_of_card_three_pow hq]
  simp only [heven, ↓reduceIte, Int.cast_one, map_one, one_pow, mul_one, sub_neg_eq_add]
  linear_combination three_eq_zero F

private lemma halfAddThreePow_diff_of_mem_S11 {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 3) F] {n : ℕ} (hq : Fintype.card F = 3 ^ n) {x : F}
    (hx : x ∈ chiPairSet F 1 1) :
    halfAddThreePow F n (x + 1) - (-1) * halfAddThreePow F n x = -(x - 1) ^ 2 - 1 := by
  rcases (mem_chiPairSet F).mp hx with ⟨_, _, hχx, hχx1⟩
  rw [halfAddThreePow_eq_quadraticChar_mul_sq hq (x + 1),
    halfAddThreePow_eq_quadraticChar_mul_sq hq x, hχx, hχx1]
  simp only [Int.cast_one, one_mul, neg_one_mul, sub_neg_eq_add]
  linear_combination (x ^ 2 + 1) * three_eq_zero F

private lemma halfAddThreePow_diff_of_mem_Snn {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 3) F] {n : ℕ} (hq : Fintype.card F = 3 ^ n) {x : F}
    (hx : x ∈ chiPairSet F (-1) (-1)) :
    halfAddThreePow F n (x + 1) - (-1) * halfAddThreePow F n x = (x - 1) ^ 2 + 1 := by
  rcases (mem_chiPairSet F).mp hx with ⟨_, _, hχx, hχx1⟩
  rw [halfAddThreePow_eq_quadraticChar_mul_sq hq (x + 1),
    halfAddThreePow_eq_quadraticChar_mul_sq hq x, hχx, hχx1]
  simp only [Int.cast_neg, Int.cast_one, neg_one_mul, sub_neg_eq_add]
  linear_combination (-x ^ 2 - 1) * three_eq_zero F

private lemma halfAddThreePow_diff_of_mem_S1n {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 3) F] {n : ℕ} (hq : Fintype.card F = 3 ^ n) {x : F}
    (hx : x ∈ chiPairSet F 1 (-1)) :
    halfAddThreePow F n (x + 1) - (-1) * halfAddThreePow F n x = x - 1 := by
  rcases (mem_chiPairSet F).mp hx with ⟨_, _, hχx, hχx1⟩
  rw [halfAddThreePow_eq_quadraticChar_mul_sq hq (x + 1),
    halfAddThreePow_eq_quadraticChar_mul_sq hq x, hχx, hχx1]
  simp only [Int.cast_neg, Int.cast_one, neg_one_mul, one_mul, sub_neg_eq_add]
  linear_combination (-x) * three_eq_zero F

private lemma halfAddThreePow_diff_of_mem_Sn1 {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 3) F] {n : ℕ} (hq : Fintype.card F = 3 ^ n) {x : F}
    (hx : x ∈ chiPairSet F (-1) 1) :
    halfAddThreePow F n (x + 1) - (-1) * halfAddThreePow F n x = 1 - x := by
  rcases (mem_chiPairSet F).mp hx with ⟨_, _, hχx, hχx1⟩
  rw [halfAddThreePow_eq_quadraticChar_mul_sq hq (x + 1),
    halfAddThreePow_eq_quadraticChar_mul_sq hq x, hχx, hχx1]
  simp only [Int.cast_neg, Int.cast_one, neg_one_mul, one_mul, sub_neg_eq_add]
  linear_combination x * three_eq_zero F

private lemma mem_S1n_neg_sub_one_of_mem_Sn1 {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 3) F] {n : ℕ} (heven : Even n) (hq : Fintype.card F = 3 ^ n)
    {y : F} (hy : y ∈ chiPairSet F (-1) 1) :
    -y - 1 ∈ chiPairSet F 1 (-1) := by
  rcases (mem_chiPairSet F).mp hy with ⟨hy0, hy1, hχy, hχy1⟩
  have hneg1 : quadraticChar F (-1) = 1 := by
    rw [quadraticChar_neg_one_of_card_three_pow hq, ite_eq_left_iff.mpr (fun h ↦ absurd heven h)]
  refine (mem_chiPairSet F).mpr ⟨fun h0 ↦ hy1 (by linear_combination -h0),
    fun h1 ↦ hy0 (by linear_combination -h1), ?_, ?_⟩
  · rw [show -y - 1 = (-1) * (y + 1) by ring, map_mul, hneg1, hχy1, mul_one]
  · rw [show -y - 1 + 1 = (-1) * y by ring, map_mul, hneg1, hχy, one_mul]

private lemma halfAddThreePow_no_mixed_S1n_S11 {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 3) F] {n : ℕ} (heven : Even n) (hq : Fintype.card F = 3 ^ n)
    {x₁ x₂ : F} (hx₁ : x₁ ∈ chiPairSet F 1 (-1)) (hx₂ : x₂ ∈ chiPairSet F 1 1) :
    halfAddThreePow F n (x₁ + 1) - (-1) * halfAddThreePow F n x₁ ≠
      halfAddThreePow F n (x₂ + 1) - (-1) * halfAddThreePow F n x₂ := by
  intro heq
  rw [halfAddThreePow_diff_of_mem_S1n hq hx₁, halfAddThreePow_diff_of_mem_S11 hq hx₂] at heq
  rcases (mem_chiPairSet F).mp hx₁ with ⟨_, _, _, hχx₁1⟩
  rcases (mem_chiPairSet F).mp hx₂ with ⟨_, _, hχx₂, hχx₂1⟩
  have hrel : x₁ + 1 = -1 * (x₂ + 1) * x₂ := by
    linear_combination heq + x₂ * three_eq_zero F
  have hneg1 : quadraticChar F (-1) = 1 := by
    rw [quadraticChar_neg_one_of_card_three_pow hq, ite_eq_left_iff.mpr (fun h ↦ absurd heven h)]
  rw [hrel, map_mul, map_mul, hneg1, hχx₂1, hχx₂] at hχx₁1; omega

private lemma halfAddThreePow_no_mixed_S1n_Snn {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 3) F] {n : ℕ} (hq : Fintype.card F = 3 ^ n)
    {x₁ x₃ : F} (hx₁ : x₁ ∈ chiPairSet F 1 (-1)) (hx₃ : x₃ ∈ chiPairSet F (-1) (-1)) :
    halfAddThreePow F n (x₁ + 1) - (-1) * halfAddThreePow F n x₁ ≠
      halfAddThreePow F n (x₃ + 1) - (-1) * halfAddThreePow F n x₃ := by
  intro heq
  rw [halfAddThreePow_diff_of_mem_S1n hq hx₁, halfAddThreePow_diff_of_mem_Snn hq hx₃] at heq
  rcases (mem_chiPairSet F).mp hx₁ with ⟨_, hx₁_ne, _, hχx₁1⟩
  have hrel : x₁ + 1 = (x₃ - 1) ^ 2 := by linear_combination heq + three_eq_zero F
  have hne : x₃ - 1 ≠ 0 := fun h0 ↦ hx₁_ne (by
    have hsq : x₁ + 1 = 0 := by rw [hrel, h0]; ring
    linear_combination hsq)
  rw [hrel, quadraticChar_sq_one' hne] at hχx₁1; omega

private lemma halfAddThreePow_no_mixed_S11_Snn {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 3) F] {n : ℕ} (heven : Even n) (hq : Fintype.card F = 3 ^ n)
    {x₂ x₃ : F} (hx₂ : x₂ ∈ chiPairSet F 1 1) (hx₃ : x₃ ∈ chiPairSet F (-1) (-1)) :
    halfAddThreePow F n (x₂ + 1) - (-1) * halfAddThreePow F n x₂ ≠
      halfAddThreePow F n (x₃ + 1) - (-1) * halfAddThreePow F n x₃ := by
  intro heq
  rw [halfAddThreePow_diff_of_mem_S11 hq hx₂, halfAddThreePow_diff_of_mem_Snn hq hx₃] at heq
  rcases (mem_chiPairSet F).mp hx₂ with ⟨hx₂0, hx₂1, hχx₂, hχx₂1⟩
  rcases (mem_chiPairSet F).mp hx₃ with ⟨hx₃0, _, hχx₃, _⟩
  obtain ⟨a, ha⟩ := (quadraticChar_one_iff_isSquare
    (fun h ↦ hx₂1 (eq_neg_of_add_eq_zero_left h))).mp hχx₂1
  obtain ⟨c, hc⟩ := (quadraticChar_one_iff_isSquare hx₂0).mp hχx₂
  have hneg1 : quadraticChar F (-1) = 1 := by
    rw [quadraticChar_neg_one_of_card_three_pow hq, ite_eq_left_iff.mpr (fun h ↦ absurd heven h)]
  obtain ⟨i, hi⟩ := (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mp hneg1
  set u := x₂ - 1; set v := x₃ - 1
  have huv : u ^ 2 + v ^ 2 = 1 := by linear_combination -heq - three_eq_zero F
  have ha2 : a ^ 2 = u - 1 := by
    have : x₂ + 1 = u - 1 := by dsimp only [u]; linear_combination three_eq_zero F
    linear_combination -ha + this
  have hc2 : c ^ 2 = u + 1 := by dsimp only [u]; linear_combination -hc
  have hi2 : i ^ 2 = -1 := by linear_combination -hi
  have hac : a ^ 2 - c ^ 2 = 1 := by linear_combination ha2 - hc2 - three_eq_zero F
  have hv2 : v ^ 2 = (i * a * c) ^ 2 := by
    calc v ^ 2 = 1 - u ^ 2 := by linear_combination huv
      _ = -(u - 1) * (u + 1) := by ring
      _ = i ^ 2 * a ^ 2 * c ^ 2 := by rw [← ha2, ← hc2, hi2]; ring
      _ = (i * a * c) ^ 2 := by ring
  have hsq_x₃ : IsSquare x₃ := by
    have hx₃v : x₃ = v + 1 := by dsimp only [v]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv2 with hv | hv
    · exact ⟨a - i * c, by linear_combination hx₃v + hv - hac -
        (i * a * c + c ^ 2) * hi2 - 2 * (i * a * c) * hi2 +
        (2 * i * a * c + i ^ 3 * a * c) * three_eq_zero F⟩
    · exact ⟨a + i * c, by linear_combination hx₃v + hv - hac +
        (i * a * c - c ^ 2) * hi2 + 2 * (i * a * c) * hi2 -
        (2 * i * a * c + i ^ 3 * a * c) * three_eq_zero F⟩
  have hχx₃_one := (quadraticChar_one_iff_isSquare hx₃0).mpr hsq_x₃
  omega

/-- For even `n` over `𝔽_{3^n}`, every `(-1)`-DDT entry at `a = 1` of
`G(x) = x ^ ((3 ^ n + 3) / 2)` is at most `2`. -/
theorem cDiffEntry_ternaryHalfAddThree_neg_one_le_two {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 3) F] {n : ℕ} (heven : Even n) (hq : Nat.card F = 3 ^ n) (b : F) :
    cDiffEntry (fun x : F ↦ x ^ ((3 ^ n + 3) / 2)) (-1) 1 b ≤ 2 := by
  classical
  let _ := Fintype.ofFinite F
  have hq' : Fintype.card F = 3 ^ n := by rwa [← Nat.card_eq_fintype_card]
  rw [cDiffEntry_eq_card_filter]
  set T := Finset.univ.filter fun x : F ↦
    halfAddThreePow F n (x + 1) - (-1) * halfAddThreePow F n x = b
  have hsubset_exists : ∃ P : Finset F, T ⊆ P ∧ P.card ≤ 2 := by
    by_cases hT0 : ∃ x ∈ T, x = 0 ∨ x = -1
    · refine ⟨{0, -1}, fun x hx ↦ ?_, Finset.card_insert_le _ _⟩
      have hb1 : b = 1 := by
        rcases hT0 with ⟨x₀, hx₀, rfl | rfl⟩
        · exact (Finset.mem_filter.mp hx₀).2.symm.trans (halfAddThreePow_diff_zero n)
        · exact (Finset.mem_filter.mp hx₀).2.symm.trans (halfAddThreePow_diff_neg_one heven hq')
      have hx_eq := (Finset.mem_filter.mp hx).2.trans hb1
      by_cases hx0 : x = 0; · simp [hx0]
      by_cases hx1 : x = -1; · simp [hx1]
      exfalso
      rcases mem_chiPairSet_cases F hx0 hx1 with h11 | hnn | h1n | hn1
      · rw [halfAddThreePow_diff_of_mem_S11 hq' h11] at hx_eq
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp
          (by linear_combination -hx_eq - three_eq_zero F : (x - 1) ^ 2 = 1 ^ 2) with h | h
        · exact hx1 (by linear_combination h + three_eq_zero F)
        · exact hx0 (by linear_combination h)
      · rw [halfAddThreePow_diff_of_mem_Snn hq' hnn] at hx_eq
        have hx_one : x = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination hx_eq))
        rcases (mem_chiPairSet F).mp hnn with ⟨_, _, hχx, _⟩
        rw [hx_one, map_one] at hχx; omega
      · rw [halfAddThreePow_diff_of_mem_S1n hq' h1n] at hx_eq
        exact hx1 (by linear_combination hx_eq + three_eq_zero F)
      · rw [halfAddThreePow_diff_of_mem_Sn1 hq' hn1] at hx_eq
        exact hx0 (by linear_combination -hx_eq)
    · push Not at hT0
      by_cases hT_pair : ∃ x ∈ T, x ∈ chiPairSet F 1 (-1) ∨ x ∈ chiPairSet F (-1) 1
      · refine ⟨{b + 1, 1 - b}, fun x hx ↦ ?_, Finset.card_insert_le _ _⟩
        have hx_eq := (Finset.mem_filter.mp hx).2
        have hy1n_ex : ∃ z ∈ chiPairSet F 1 (-1),
            halfAddThreePow F n (z + 1) - (-1) * halfAddThreePow F n z = b := by
          rcases hT_pair with ⟨y, hy, hy1n | hyn1⟩
          · exact ⟨y, hy1n, (Finset.mem_filter.mp hy).2⟩
          · refine ⟨-y - 1, mem_S1n_neg_sub_one_of_mem_Sn1 heven hq' hyn1, ?_⟩
            rw [halfAddThreePow_diff_symm heven hq' y]; exact (Finset.mem_filter.mp hy).2
        rcases hy1n_ex with ⟨z, hz1n, hz_eq⟩
        rcases mem_chiPairSet_cases F (hT0 x hx).1 (hT0 x hx).2 with h11 | hnn | h1n | hn1
        · exact absurd (hz_eq.trans hx_eq.symm)
            (halfAddThreePow_no_mixed_S1n_S11 heven hq' hz1n h11)
        · exact absurd (hz_eq.trans hx_eq.symm)
            (halfAddThreePow_no_mixed_S1n_Snn hq' hz1n hnn)
        · rw [halfAddThreePow_diff_of_mem_S1n hq' h1n] at hx_eq
          simp [show x = b + 1 by linear_combination hx_eq]
        · rw [halfAddThreePow_diff_of_mem_Sn1 hq' hn1] at hx_eq
          simp [show x = 1 - b by linear_combination -hx_eq]
      · push Not at hT_pair
        by_cases hT_11 : ∃ x ∈ T, x ∈ chiPairSet F 1 1
        · obtain ⟨x₀, hx₀, hx₀_11⟩ := hT_11
          refine ⟨{x₀, -x₀ - 1}, fun x hx ↦ ?_, Finset.card_insert_le _ _⟩
          have hx_eq := (Finset.mem_filter.mp hx).2
          have hx₀_eq := (Finset.mem_filter.mp hx₀).2
          rcases mem_chiPairSet_cases F (hT0 x hx).1 (hT0 x hx).2 with h11 | hnn | h1n | hn1
          · rw [halfAddThreePow_diff_of_mem_S11 hq' h11] at hx_eq
            rw [halfAddThreePow_diff_of_mem_S11 hq' hx₀_11] at hx₀_eq
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp
              (by linear_combination -hx_eq + hx₀_eq : (x - 1) ^ 2 = (x₀ - 1) ^ 2) with h | h
            · simp [show x = x₀ by linear_combination h]
            · simp [show x = -x₀ - 1 by linear_combination h + three_eq_zero F]
          · exact absurd (hx₀_eq.trans hx_eq.symm)
              (halfAddThreePow_no_mixed_S11_Snn heven hq' hx₀_11 hnn)
          · exact absurd h1n (hT_pair x hx).1
          · exact absurd hn1 (hT_pair x hx).2
        · push Not at hT_11
          by_cases hT_nn : ∃ x ∈ T, x ∈ chiPairSet F (-1) (-1)
          · obtain ⟨x₀, hx₀, hx₀_nn⟩ := hT_nn
            refine ⟨{x₀, -x₀ - 1}, fun x hx ↦ ?_, Finset.card_insert_le _ _⟩
            have hx_eq := (Finset.mem_filter.mp hx).2
            have hx₀_eq := (Finset.mem_filter.mp hx₀).2
            rcases mem_chiPairSet_cases F (hT0 x hx).1 (hT0 x hx).2 with h11 | hnn | h1n | hn1
            · exact absurd h11 (hT_11 x hx)
            · rw [halfAddThreePow_diff_of_mem_Snn hq' hnn] at hx_eq
              rw [halfAddThreePow_diff_of_mem_Snn hq' hx₀_nn] at hx₀_eq
              rcases sq_eq_sq_iff_eq_or_eq_neg.mp
                (by linear_combination hx_eq - hx₀_eq : (x - 1) ^ 2 = (x₀ - 1) ^ 2) with h | h
              · simp [show x = x₀ by linear_combination h]
              · simp [show x = -x₀ - 1 by linear_combination h + three_eq_zero F]
            · exact absurd h1n (hT_pair x hx).1
            · exact absurd hn1 (hT_pair x hx).2
          · push Not at hT_nn
            refine ⟨∅, fun x hx ↦ False.elim ?_, by simp⟩
            rcases mem_chiPairSet_cases F (hT0 x hx).1 (hT0 x hx).2 with h11 | hnn | h1n | hn1
            · exact hT_11 x hx h11
            · exact hT_nn x hx hnn
            · exact (hT_pair x hx).1 h1n
            · exact (hT_pair x hx).2 hn1
  rcases hsubset_exists with ⟨P, hTP, hP⟩; exact (Finset.card_le_card hTP).trans hP

private lemma halfAddThreePow_zero_fiber_le_two {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 3) F] {n : ℕ} (heven : Even n) (hq : Nat.card F = 3 ^ n) (b : F) :
    cDiffEntry (fun x : F ↦ x ^ ((3 ^ n + 3) / 2)) (-1) 0 b ≤ 2 := by
  classical
  let _ := Fintype.ofFinite F
  have hq' : Fintype.card F = 3 ^ n := by rwa [← Nat.card_eq_fintype_card]
  have hmod8 : 3 ^ n % 8 = 1 := three_pow_mod_eight heven
  set d := (3 ^ n + 3) / 2
  have hd_pos : 0 < d := by omega
  refine cDiffEntry_pow_zero_charThree_le_two hd_pos b fun x₀ hx₀ x hx ↦ ?_
  rcases eq_or_ne (-b) 0 with hb0 | hbne
  · rw [hb0] at hx₀
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hb0, pow_eq_zero_iff hd_pos.ne'] at hx
    simp [hx, (pow_eq_zero_iff hd_pos.ne').mp hx₀]
  have hx₀_ne : x₀ ≠ 0 := by rintro rfl; rw [zero_pow hd_pos.ne'] at hx₀; exact hbne hx₀.symm
  have hxd : x ^ d = -b := (Finset.mem_filter.mp hx).2
  have hx_ne : x ≠ 0 := by rintro rfl; rw [zero_pow hd_pos.ne'] at hxd; exact hbne hxd.symm
  set u := x / x₀
  have hud : u ^ d = 1 := by dsimp only [u]; rw [div_pow, hxd, hx₀, div_self hbne]
  have hu_card : u ^ (3 ^ n - 1) = 1 := by
    rw [← hq']; exact FiniteField.pow_card_sub_one_eq_one u (div_ne_zero hx_ne hx₀_ne)
  have hu4 : u ^ 4 = 1 := by
    have hpow : u ^ ((3 ^ n - 1) + 4) = 1 := by
      rw [← show 2 * d = (3 ^ n - 1) + 4 by omega, pow_mul', hud, one_pow]
    rwa [pow_add, hu_card, one_mul] at hpow
  have hu2 : u ^ 2 = 1 := by
    have hpow : u ^ (4 * (d / 4) + 2) = 1 := (show d = 4 * (d / 4) + 2 by omega) ▸ hud
    rwa [pow_add, pow_mul, hu4, one_pow, one_mul] at hpow
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hu2.trans (one_pow 2).symm) with hu1 | hun1
  · simp [(div_eq_iff hx₀_ne).mp hu1]
  · simp [show x = -x₀ by linear_combination (div_eq_iff hx₀_ne).mp hun1]

/-- **Theorem 4** (`p=3-niseven`, uniformity part): for even `n`, the power function
`G(x) = x ^ ((3 ^ n + 3) / 2)` over `𝔽_{3^n}` is `APcN` at `c = -1`. -/
theorem isAPcN_ternaryHalfAddThree_neg_one {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 3) F] {n : ℕ} (heven : Even n) (hq : Nat.card F = 3 ^ n) :
    IsAPcN (fun x : F ↦ x ^ ((3 ^ n + 3) / 2)) (-1) := by
  classical
  let _ := Fintype.ofFinite F
  have hq' : Fintype.card F = 3 ^ n := by rwa [← Nat.card_eq_fintype_card]
  have hd_pos : 0 < (3 ^ n + 3) / 2 := by omega
  rw [isAPcN_iff]
  refine cDiffUniformity_pow_eq_of_zero_le _ (-1) 2
    (halfAddThreePow_zero_fiber_le_two heven hq)
    (cDiffEntry_ternaryHalfAddThree_neg_one_le_two heven hq)
    ⟨1, ?_⟩
  apply le_antisymm (cDiffEntry_ternaryHalfAddThree_neg_one_le_two heven hq 1)
  rw [cDiffEntry_eq_card_filter]
  have hsub : ({0, -1} : Finset F) ⊆ Finset.univ.filter fun x : F ↦
      (x + 1) ^ ((3 ^ n + 3) / 2) - (-1) * x ^ ((3 ^ n + 3) / 2) = 1 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl
    · exact halfAddThreePow_diff_zero n
    · exact halfAddThreePow_diff_neg_one heven hq'
  calc 2 = ({0, -1} : Finset F).card :=
      (Finset.card_pair (Ne.symm (neg_ne_zero.mpr one_ne_zero))).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- For even `n`, the `(-1)`-differential uniformity of `G(x) = x ^ ((3 ^ n + 3) / 2)` over
`𝔽_{3^n}` equals `2`. -/
theorem cDiffUniformity_ternaryHalfAddThree_neg_one {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 3) F] {n : ℕ} (heven : Even n) (hq : Nat.card F = 3 ^ n) :
    cDiffUniformity (fun x : F ↦ x ^ ((3 ^ n + 3) / 2)) (-1) = 2 :=
  (isAPcN_iff _ _).mp (isAPcN_ternaryHalfAddThree_neg_one heven hq)

private lemma cDiffEntry_ternaryHalfAddThree_neg_one_odd_iff {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 3) F] {n : ℕ} (heven : Even n) (hq : Nat.card F = 3 ^ n) (b : F) :
    Odd (cDiffEntry (fun x : F ↦ x ^ ((3 ^ n + 3) / 2)) (-1) 1 b) ↔ b = -1 := by
  classical
  let _ := Fintype.ofFinite F
  have hq' : Fintype.card F = 3 ^ n := by rwa [← Nat.card_eq_fintype_card]
  rw [cDiffEntry_eq_card_filter]
  set S := Finset.univ.filter fun x : F ↦
    (x + 1) ^ ((3 ^ n + 3) / 2) - (-1) * x ^ ((3 ^ n + 3) / 2) = b
  let σ : F → F := fun x ↦ -x - 1
  have hσ_inv : ∀ x ∈ S, σ (σ x) = x := fun x _ ↦ by dsimp [σ]; ring
  have hσ_mem : ∀ x ∈ S, σ x ∈ S := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    change halfAddThreePow F n ((-x - 1) + 1) - (-1) * halfAddThreePow F n (-x - 1) = b
    rw [halfAddThreePow_diff_symm heven hq' x]; exact hx
  have hσ_fix : ∀ x : F, σ x = x ↔ x = 1 := fun x ↦ by
    dsimp [σ]
    exact ⟨fun h ↦ by linear_combination h + x * three_eq_zero F,
      fun h ↦ by linear_combination h - x * three_eq_zero F⟩
  have hparity := odd_card_iff_odd_card_fixed S σ hσ_inv hσ_mem
  have hfix_set : (S.filter fun x ↦ σ x = x) = if b = -1 then ({1} : Finset F) else ∅ := by
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hσ_fix]
    split_ifs with hb
    · subst hb; simp only [Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, by rintro rfl; exact ⟨halfAddThreePow_diff_one heven hq', rfl⟩⟩
    · simp only [Finset.notMem_empty, iff_false, not_and]
      intro hx h1; subst h1
      exact hb (hx.symm.trans (halfAddThreePow_diff_one heven hq'))
  rw [hparity, hfix_set]
  split_ifs with hb <;> simp [hb]

/-- For even `n`, the `(-1)`-differential spectrum multiplicity `{}_{-1}ω_1` of
`G(x) = x ^ ((3 ^ n + 3) / 2)` over `𝔽_{3^n}` equals `1`. -/
theorem cDiffSpectrumCount_ternaryHalfAddThree_neg_one_one {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 3) F] {n : ℕ} (heven : Even n) (hq : Nat.card F = 3 ^ n) :
    cDiffSpectrumCount (fun x : F ↦ x ^ ((3 ^ n + 3) / 2)) (-1) 1 = 1 := by
  classical
  let _ := Fintype.ofFinite F
  have h_one : cDiffEntry (fun x : F ↦ x ^ ((3 ^ n + 3) / 2)) (-1) 1 (-1) = 1 := by
    have hle := cDiffEntry_ternaryHalfAddThree_neg_one_le_two heven hq (-1)
    rcases (cDiffEntry_ternaryHalfAddThree_neg_one_odd_iff heven hq (-1)).mpr rfl with ⟨k, hk⟩
    omega
  rw [cDiffSpectrumCount_def]
  have e : {b : F // cDiffEntry (fun x : F ↦ x ^ ((3 ^ n + 3) / 2)) (-1) 1 b = 1} ≃ Unit :=
    { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨-1, h_one⟩
      left_inv := fun ⟨b, hb⟩ ↦ Subtype.ext <| by
        have hodd : Odd (cDiffEntry (fun x : F ↦ x ^ ((3 ^ n + 3) / 2)) (-1) 1 b) := by
          rw [hb]; exact odd_one
        exact ((cDiffEntry_ternaryHalfAddThree_neg_one_odd_iff heven hq b).mp hodd).symm
      right_inv := fun () ↦ rfl }
  rw [Nat.card_congr e, Nat.card_unique]

/-- For even `n`, the `(-1)`-differential spectrum multiplicities `{}_{-1}ω_0` and
`{}_{-1}ω_2` of `G(x) = x ^ ((3 ^ n + 3) / 2)` over `𝔽_{3^n}` both equal `(3 ^ n - 1) / 2`. -/
theorem cDiffSpectrumCount_ternaryHalfAddThree_neg_one_zero_and_two {F : Type*} [Field F]
    [Finite F] [Algebra (ZMod 3) F] {n : ℕ} (heven : Even n) (hq : Nat.card F = 3 ^ n) :
    cDiffSpectrumCount (fun x : F ↦ x ^ ((3 ^ n + 3) / 2)) (-1) 0 = (3 ^ n - 1) / 2 ∧
      cDiffSpectrumCount (fun x : F ↦ x ^ ((3 ^ n + 3) / 2)) (-1) 2 = (3 ^ n - 1) / 2 := by
  let G : F → F := fun x ↦ x ^ ((3 ^ n + 3) / 2)
  have hle := cDiffEntry_ternaryHalfAddThree_neg_one_le_two (F := F) heven hq
  have hsum0 := sum_cDiffSpectrumCount_eq_card_of_le G (-1) 2 hle
  have hsum1 := sum_mul_cDiffSpectrumCount_eq_card_of_le G (-1) 2 hle
  have h1 := cDiffSpectrumCount_ternaryHalfAddThree_neg_one_one (F := F) heven hq
  have hIcc : Finset.Icc 0 2 = ({0, 1, 2} : Finset ℕ) := by decide
  rw [hIcc, hq] at hsum0 hsum1
  simp only [Finset.mem_insert, zero_ne_one, OfNat.zero_ne_ofNat, Finset.mem_singleton,
    or_self, not_false_eq_true, Finset.sum_insert, OfNat.one_ne_ofNat, Finset.sum_singleton,
    zero_mul, zero_add, one_mul] at hsum0 hsum1
  dsimp only [G] at hsum0 hsum1
  rw [h1] at hsum0 hsum1
  have h1pow : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
  have hmod8 : 3 ^ n % 8 = 1 := three_pow_mod_eight heven
  omega

private lemma cDiffSpectrum_of_three_support {F : Type*} [Field F] [Finite F]
    (f : F → F) (c : F) {c0 c2 : ℕ}
    (hunif : cDiffUniformity f c = 2)
    (h0 : cDiffSpectrumCount f c 0 = c0)
    (h1 : cDiffSpectrumCount f c 1 = 1)
    (h2 : cDiffSpectrumCount f c 2 = c2)
    (hc0 : 0 < c0) (hc2 : 0 < c2) :
    cDiffSpectrum f c = {c0, 1, c2} := by
  rw [cDiffSpectrum_eq_of_counts f c {0, 1, 2}
    (fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> omega)
    (fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> omega)
    (fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases hi with ⟨h0', h1', h2'⟩
      exact cDiffSpectrumCount_eq_zero_of_lt_cDiffUniformity f c
        (hunif.symm ▸ (by omega : 2 < i)) one_ne_zero)]
  have hval : ({0, 1, 2} : Finset ℕ).val = (0 ::ₘ 1 ::ₘ 2 ::ₘ 0) := by decide
  rw [hval, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Multiset.map_zero,
    h0, h1, h2]; rfl

/-- **Theorem 4** (`p=3-niseven`): for even `n ≥ 2`, the `(-1)`-differential spectrum of
`G(x) = x ^ ((3 ^ n + 3) / 2)` over `𝔽_{3^n}` is
`{(3 ^ n - 1) / 2, 1, (3 ^ n - 1) / 2}`. -/
theorem cDiffSpectrum_ternaryHalfAddThree_neg_one {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 3) F] {n : ℕ} (hn : 2 ≤ n) (heven : Even n) (hq : Nat.card F = 3 ^ n) :
    cDiffSpectrum (fun x : F ↦ x ^ ((3 ^ n + 3) / 2)) (-1) =
      {(3 ^ n - 1) / 2, 1, (3 ^ n - 1) / 2} := by
  obtain ⟨h0, h2⟩ := cDiffSpectrumCount_ternaryHalfAddThree_neg_one_zero_and_two (F := F) heven hq
  have hpow9 : 9 ≤ 3 ^ n :=
    (by norm_num : 9 = 3 ^ 2).trans_le (Nat.pow_le_pow_right (by decide) hn)
  exact cDiffSpectrum_of_three_support _ (-1)
    (cDiffUniformity_ternaryHalfAddThree_neg_one heven hq) h0
    (cDiffSpectrumCount_ternaryHalfAddThree_neg_one_one heven hq) h2
    (by omega) (by omega)

end Theorem4

section Theorem5

private lemma three_pow_ge_nine {n : ℕ} (hn : 2 ≤ n) : 9 ≤ 3 ^ n :=
  (by norm_num : 9 = 3 ^ 2).trans_le (Nat.pow_le_pow_right (by decide) hn)

private lemma three_pow_mod_sixteen (n : ℕ) :
    3 ^ n % 16 =
      if n % 4 = 0 then 1 else if n % 4 = 1 then 3 else if n % 4 = 2 then 9 else 11 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;> simp [h, Nat.add_mod]

private lemma gcd_sixteen_sub_one {q : ℕ} (h9 : 9 ≤ q)
    (hmod : q % 16 = 3 ∨ q % 16 = 9 ∨ q % 16 = 11) :
    Nat.gcd 16 (q - 1) = if q % 16 = 9 then 8 else 2 := by
  rw [Nat.gcd_rec]
  rcases hmod with h | h | h
  · rw [show (q - 1) % 16 = 2 by omega]; simp [h]
  · rw [show (q - 1) % 16 = 8 by omega]; simp [h]
  · rw [show (q - 1) % 16 = 10 by omega, ite_eq_right_iff.mpr (by omega)]; decide

private noncomputable def subThreePow (F : Type*) [Field F] (n : ℕ) (x : F) : F :=
  x ^ (3 ^ n - 3)

private lemma subThreePow_zero {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n) :
    subThreePow F n 0 = 0 := by
  have h9 := three_pow_ge_nine hn
  simp [subThreePow, zero_pow (show 3 ^ n - 3 ≠ 0 by omega)]

private lemma subThreePow_neg_one {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n) :
    subThreePow F n (-1) = 1 := by
  have h9 := three_pow_ge_nine hn
  rcases (by decide : Odd 3).pow (n := n) with ⟨k, hk⟩
  have hev : Even (3 ^ n - 3) := by rw [Nat.even_iff]; omega
  rw [subThreePow, hev.neg_one_pow]

private lemma subThreePow_eq_inv_sq {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 2 ≤ n)
    (hq : Fintype.card F = 3 ^ n) {x : F} (hx : x ≠ 0) :
    subThreePow F n x = (x ^ 2)⁻¹ := by
  have h9 := three_pow_ge_nine hn
  have hpow := FiniteField.pow_card_sub_one_eq_one x hx
  rw [hq] at hpow
  exact eq_inv_of_mul_eq_one_right
    (by rw [subThreePow, ← pow_add, show 2 + (3 ^ n - 3) = 3 ^ n - 1 by omega, hpow])

private lemma subThreePow_zero_fiber_le_two {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 3) F] {n : ℕ} (hn : 2 ≤ n) (hq : Nat.card F = 3 ^ n) (b : F) :
    cDiffEntry (fun x : F ↦ x ^ (3 ^ n - 3)) (-1) 0 b ≤ 2 := by
  classical
  let _ := Fintype.ofFinite F
  have hq' : Fintype.card F = 3 ^ n := by rwa [← Nat.card_eq_fintype_card]
  have h9 := three_pow_ge_nine hn
  have hd_pos : 0 < 3 ^ n - 3 := by omega
  refine cDiffEntry_pow_zero_charThree_le_two hd_pos b fun x₀ hx₀ x hx ↦ ?_
  rcases eq_or_ne (-b) 0 with hb0 | hbne
  · rw [hb0] at hx₀
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hb0, pow_eq_zero_iff hd_pos.ne'] at hx
    simp [hx, (pow_eq_zero_iff hd_pos.ne').mp hx₀]
  have hx₀_ne : x₀ ≠ 0 := by rintro rfl; rw [zero_pow hd_pos.ne'] at hx₀; exact hbne hx₀.symm
  have hxd : x ^ (3 ^ n - 3) = -b := (Finset.mem_filter.mp hx).2
  have hx_ne : x ≠ 0 := by rintro rfl; rw [zero_pow hd_pos.ne'] at hxd; exact hbne hxd.symm
  have hx₀_sq : (x₀ ^ 2)⁻¹ = -b := (subThreePow_eq_inv_sq hn hq' hx₀_ne).symm.trans hx₀
  have hx_sq : (x ^ 2)⁻¹ = -b := (subThreePow_eq_inv_sq hn hq' hx_ne).symm.trans hxd
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp
    (inv_injective (hx_sq.trans hx₀_sq.symm) : x ^ 2 = x₀ ^ 2) with h | h <;> simp [h]

private lemma card_quartic_eq_four_of_exists {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 3) F] (hex : ∃ y₀ : F, y₀ ^ 4 - y₀ ^ 2 - 1 = 0) :
    Nat.card {y : F // y ^ 4 - y ^ 2 - 1 = 0} = 4 := by
  classical
  let _ := Fintype.ofFinite F
  have h3 := three_eq_zero F
  obtain ⟨y₀, hy₀⟩ := hex
  have hy₀0 : y₀ ≠ 0 := by rintro rfl; simp at hy₀
  have hy₀2_ne1 : y₀ ^ 2 ≠ 1 := fun h ↦ one_ne_zero (by linear_combination -hy₀ + y₀ ^ 2 * h)
  have hy₀2_nem1 : y₀ ^ 2 ≠ -1 := fun h ↦
    hy₀0 ((pow_eq_zero_iff (by decide : 4 ≠ 0)).mp (by linear_combination hy₀ + h))
  have hfac : ∀ y : F,
      y ^ 4 - y ^ 2 - 1 = (y - y₀) * (y + y₀) * (y - y₀ ^ 3) * (y + y₀ ^ 3) := fun y ↦ by
    linear_combination (y ^ 2 * (y₀ ^ 2 + 1) - (y₀ ^ 4 + y₀ ^ 2 + 2)) * hy₀ +
      (y ^ 2 * y₀ ^ 2 - (y₀ ^ 2 + 1)) * h3
  have hd1 : y₀ ≠ -y₀ := fun h ↦ hy₀0 (by linear_combination y₀ * h3 - h)
  have hd2 : y₀ ≠ y₀ ^ 3 := fun h ↦ (mul_eq_zero.mp (by linear_combination -h :
    y₀ * (y₀ ^ 2 - 1) = 0)).elim hy₀0 (fun h1 ↦ hy₀2_ne1 (sub_eq_zero.mp h1))
  have hd3 : y₀ ≠ -y₀ ^ 3 := fun h ↦ (mul_eq_zero.mp (by linear_combination h :
    y₀ * (y₀ ^ 2 + 1) = 0)).elim hy₀0 (fun h1 ↦ hy₀2_nem1 (eq_neg_of_add_eq_zero_left h1))
  have hd6 : y₀ ^ 3 ≠ -y₀ ^ 3 := fun h ↦ (mul_eq_zero.mp (by linear_combination h :
    y₀ ^ 2 * (y₀ - (-y₀)) = 0)).elim (fun h0 ↦ hy₀0 ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp h0))
    (fun h1 ↦ hd1 (sub_eq_zero.mp h1))
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hset : (Finset.univ.filter fun y : F ↦ y ^ 4 - y ^ 2 - 1 = 0) =
      ({y₀, -y₀, y₀ ^ 3, -y₀ ^ 3} : Finset F) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [hfac y, mul_eq_zero, mul_eq_zero, mul_eq_zero, sub_eq_zero,
      add_eq_zero_iff_eq_neg, sub_eq_zero, add_eq_zero_iff_eq_neg]; tauto
  rw [hset, Finset.card_insert_of_notMem (by simp [hd1, hd2, hd3]), Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hd3 (by linear_combination -h), fun h ↦ hd2 (by linear_combination -h)⟩),
    Finset.card_insert_of_notMem (by simp [hd6]), Finset.card_singleton]

private lemma exists_quartic_root_iff_mod4_zero {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 3) F] {n : ℕ} (hn : 2 ≤ n) (hq : Fintype.card F = 3 ^ n) :
    (∃ y₀ : F, y₀ ^ 4 - y₀ ^ 2 - 1 = 0) ↔ n % 4 = 0 := by
  classical
  have h3 := three_eq_zero F
  obtain ⟨q, hq_def⟩ : ∃ q, q = 3 ^ n := ⟨3 ^ n, rfl⟩
  have h9 : 9 ≤ q := hq_def ▸ three_pow_ge_nine hn
  have hmod16 := three_pow_mod_sixteen n
  rw [← hq_def] at hmod16
  constructor
  · rintro ⟨y₀, hy₀⟩
    have hy₀0 : y₀ ≠ 0 := by rintro rfl; simp at hy₀
    have hy₀2_ne1 : y₀ ^ 2 ≠ 1 := fun h ↦ one_ne_zero (by linear_combination -hy₀ + y₀ ^ 2 * h)
    have hy₀8 : y₀ ^ 8 = -1 := by
      linear_combination (y₀ ^ 4 + y₀ ^ 2 + 2) * hy₀ + (y₀ ^ 2 + 1) * h3
    have hy₀16 : y₀ ^ 16 = 1 := by
      calc y₀ ^ 16 = (y₀ ^ 8) ^ 2 := by ring
        _ = (-1 : F) ^ 2 := by rw [hy₀8]
        _ = 1 := neg_one_sq
    let u : Fˣ := Units.mk0 y₀ hy₀0
    have hug : u ^ Nat.gcd 16 (q - 1) = 1 := pow_gcd_eq_one.mpr ⟨Units.ext hy₀16, by
      rw [hq_def, ← hq, ← Fintype.card_units]; exact pow_card_eq_one⟩
    by_contra hne4; simp only [hne4, ↓reduceIte] at hmod16
    have hmod3 : q % 16 = 3 ∨ q % 16 = 9 ∨ q % 16 = 11 := by
      split_ifs at hmod16 <;> simp [hmod16]
    have hgcd := gcd_sixteen_sub_one h9 hmod3
    split_ifs at hgcd with hm9
    · rw [hgcd, Units.ext_iff] at hug; change y₀ ^ 8 = 1 at hug; rw [hy₀8] at hug
      exact neg_one_ne_one_charThree F hug
    · rw [hgcd, Units.ext_iff] at hug; exact hy₀2_ne1 hug
  · intro hmod4; simp only [hmod4, ↓reduceIte] at hmod16
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic Fˣ)
    rw [Nat.card_units, Nat.card_eq_fintype_card, hq, ← hq_def] at hg
    set m := (q - 1) / 16
    have hm16 : 16 * m = q - 1 := by omega
    have hm_pos : 0 < m := by omega
    let ζu : Fˣ := g ^ m; let ζ : F := (ζu : F)
    have hζ16 : ζ ^ 16 = 1 := congrArg Units.val
      (by rw [← pow_mul, mul_comm m 16, hm16, ← hg, pow_orderOf_eq_one] : ζu ^ 16 = 1)
    have hζ8_ne : ζ ^ 8 ≠ 1 := fun h8 ↦ by
      have hu8 : ζu ^ 8 = 1 := Units.ext h8; rw [← pow_mul] at hu8
      have hdvd := orderOf_dvd_of_pow_eq_one hu8; rw [hg, ← hm16] at hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd; omega
    have hζ8 : ζ ^ 8 = -1 := by
      have hsq : (ζ ^ 8 - 1) * (ζ ^ 8 + 1) = 0 := by
        calc (ζ ^ 8 - 1) * (ζ ^ 8 + 1) = ζ ^ 16 - 1 := by ring
          _ = 0 := sub_eq_zero.mpr hζ16
      rcases mul_eq_zero.mp hsq with h | h
      · exact absurd (sub_eq_zero.mp h) hζ8_ne
      · exact eq_neg_of_add_eq_zero_left h
    set s := ζ ^ 2 + ζ ^ 6
    have hs2 : s ^ 2 = 1 := by dsimp only [s]; linear_combination (ζ ^ 4 + 2) * hζ8 - h3
    rcases sq_eq_one_iff.mp hs2 with hs1 | hsm1
    · refine ⟨(ζ + ζ ^ 3) * ζ ^ 4, ?_⟩
      have hy4 : ((ζ + ζ ^ 3) * ζ ^ 4) ^ 4 = (ζ + ζ ^ 3) ^ 4 := by
        rw [mul_pow, ← pow_mul, hζ16, mul_one]
      have hy2 : ((ζ + ζ ^ 3) * ζ ^ 4) ^ 2 = -(ζ + ζ ^ 3) ^ 2 := by
        rw [mul_pow, ← pow_mul, hζ8]; ring
      rw [hy4, hy2]
      linear_combination (ζ ^ 4 + 4 * ζ ^ 2 + 4) * hζ8 + (5 + 2 * ζ ^ 2) * hs1 - (2 * ζ ^ 2) * h3
    · refine ⟨ζ + ζ ^ 3, ?_⟩
      linear_combination (ζ ^ 4 + 4 * ζ ^ 2 + 8) * hζ8 + (3 - 2 * ζ ^ 2) * hsm1 -
        (2 * ζ ^ 2 + 4) * h3

private lemma quartic_add_one_ne {F : Type*} [Field F] [Algebra (ZMod 3) F]
    {b y : F} (hy : b * y ^ 4 + (b + 1) * y ^ 2 + (b + 1) = 0) :
    y + 1 ≠ 0 ∧ y + 1 ≠ -1 := by
  have h3 := three_eq_zero F
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · rw [eq_neg_of_add_eq_zero_left h0] at hy
    exact neg_ne_zero.mpr one_ne_zero (by linear_combination hy - (b + 1) * h3)
  · rw [show y = 1 by linear_combination h1 - h3] at hy
    exact neg_ne_zero.mpr one_ne_zero (by linear_combination hy - (b + 1) * h3)

private lemma subThreePow_diff_eq_iff {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 3) F] {n : ℕ} (hn : 2 ≤ n) (hq : Fintype.card F = 3 ^ n)
    {x b : F} (hx0 : x ≠ 0) (hx1 : x ≠ -1) :
    (x + 1) ^ (3 ^ n - 3) - (-1) * x ^ (3 ^ n - 3) = b ↔
      b * (x - 1) ^ 4 + (b + 1) * (x - 1) ^ 2 + (b + 1) = 0 := by
  have h3 := three_eq_zero F
  have hx1' : x + 1 ≠ 0 := fun h ↦ hx1 (eq_neg_of_add_eq_zero_left h)
  change subThreePow F n (x + 1) - (-1) * subThreePow F n x = b ↔ _
  rw [subThreePow_eq_inv_sq hn hq hx1', subThreePow_eq_inv_sq hn hq hx0]
  have hdiv : ((x + 1) ^ 2)⁻¹ - (-1) * (x ^ 2)⁻¹ = b ↔
      x ^ 2 + (x + 1) ^ 2 = b * (x ^ 2 * (x + 1) ^ 2) := by
    constructor <;> intro h
    · have hprod := congrArg (x ^ 2 * (x + 1) ^ 2 * ·)
        (by linear_combination h : ((x + 1) ^ 2)⁻¹ + (x ^ 2)⁻¹ = b)
      field_simp [hx0, hx1'] at hprod; linear_combination hprod
    · field_simp [hx0, hx1']; linear_combination h
  rw [hdiv]
  exact ⟨fun h ↦ by
      linear_combination -h + (-2 * b * x ^ 3 + (2 * b + 1) * x ^ 2 - 2 * b * x + b + 1) * h3,
    fun h ↦ by
      linear_combination -h + (-2 * b * x ^ 3 + (2 * b + 1) * x ^ 2 - 2 * b * x + b + 1) * h3⟩

private lemma cDiffEntry_ternarySubThree_neg_one_one {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 3) F] {n : ℕ} (hn : 2 ≤ n) (hq : Nat.card F = 3 ^ n) :
    cDiffEntry (fun x : F ↦ x ^ (3 ^ n - 3)) (-1) 1 1 = if n % 4 = 0 then 6 else 2 := by
  classical
  let _ := Fintype.ofFinite F
  have hq' : Fintype.card F = 3 ^ n := by rwa [← Nat.card_eq_fintype_card]
  have h3 := three_eq_zero F
  rw [cDiffEntry_def]
  have e : {x : F // (x + 1) ^ (3 ^ n - 3) - (-1) * x ^ (3 ^ n - 3) = 1} ≃
      Option (Option {y : F // y ^ 4 - y ^ 2 - 1 = 0}) :=
    { toFun := fun ⟨x, hx⟩ ↦
        if hx0 : x = 0 then none else if hx1 : x = -1 then some none
        else some (some ⟨x - 1, by
          have hy := (subThreePow_diff_eq_iff hn hq' hx0 hx1).mp hx
          linear_combination hy - ((x - 1) ^ 2 + 1) * h3⟩)
      invFun := fun o ↦ match o with
        | none => ⟨0, by
            change subThreePow F n (0 + 1) - (-1) * subThreePow F n 0 = 1
            rw [zero_add, subThreePow, one_pow, subThreePow_zero hn]; ring⟩
        | some none => ⟨-1, by
            change subThreePow F n (-1 + 1) - (-1) * subThreePow F n (-1) = 1
            rw [neg_add_cancel, subThreePow_zero hn, subThreePow_neg_one hn]; ring⟩
        | some (some ⟨y, hy⟩) => ⟨y + 1, by
            obtain ⟨hy0, hy1⟩ := quartic_add_one_ne (F := F) (b := 1)
              (by linear_combination hy + (y ^ 2 + 1) * h3)
            refine (subThreePow_diff_eq_iff hn hq' hy0 hy1).mpr ?_
            rw [add_sub_cancel_right]; linear_combination hy + (y ^ 2 + 1) * h3⟩
      left_inv := fun ⟨x, _⟩ ↦ by
        dsimp only; split_ifs with hx0 hx1
        · subst hx0; rfl
        · subst hx1; rfl
        · exact Subtype.ext (sub_add_cancel x 1)
      right_inv := fun o ↦ by
        rcases o with _ | _ | ⟨y, hy⟩
        · simp only [↓reduceDIte]
        · simp [neg_ne_zero.mpr one_ne_zero]
        · obtain ⟨hy0, hy1⟩ := quartic_add_one_ne (F := F) (b := 1)
            (by linear_combination hy + (y ^ 2 + 1) * h3)
          simp only [hy0, hy1, ↓reduceDIte, add_sub_cancel_right] }
  rw [Nat.card_congr e]; simp only [Nat.card_eq_fintype_card, Fintype.card_option]
  by_cases hmod4 : n % 4 = 0
  · simp only [hmod4, ↓reduceIte]
    have h4 := card_quartic_eq_four_of_exists ((exists_quartic_root_iff_mod4_zero hn hq').mpr hmod4)
    rw [Nat.card_eq_fintype_card] at h4; omega
  · simp only [hmod4, ↓reduceIte]
    have hno : ¬ ∃ y₀ : F, y₀ ^ 4 - y₀ ^ 2 - 1 = 0 := by
      rwa [exists_quartic_root_iff_mod4_zero hn hq']
    have hzero : Fintype.card {y : F // y ^ 4 - y ^ 2 - 1 = 0} = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun ⟨y, hy⟩ ↦ hno ⟨y, hy⟩⟩
    omega

private lemma cDiffEntry_ternarySubThree_neg_one_zero {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 3) F] {n : ℕ} (hn : 2 ≤ n) (hq : Nat.card F = 3 ^ n) :
    cDiffEntry (fun x : F ↦ x ^ (3 ^ n - 3)) (-1) 1 0 = if Even n then 2 else 0 := by
  classical
  let _ := Fintype.ofFinite F
  have hq' : Fintype.card F = 3 ^ n := by rwa [← Nat.card_eq_fintype_card]
  have h3 := three_eq_zero F
  rw [cDiffEntry_def]
  have e : {x : F // (x + 1) ^ (3 ^ n - 3) - (-1) * x ^ (3 ^ n - 3) = 0} ≃
      {x : F // x ^ 2 + 1 * x + (-1) = 0} :=
    Equiv.subtypeEquivRight fun x ↦ by
      by_cases hx0 : x = 0
      · subst hx0; change subThreePow F n (0 + 1) - (-1) * subThreePow F n 0 = 0 ↔ _
        rw [zero_add, subThreePow, one_pow, subThreePow_zero hn]; simp [neg_ne_zero.mpr one_ne_zero]
      by_cases hx1 : x = -1
      · subst hx1; change subThreePow F n (-1 + 1) - (-1) * subThreePow F n (-1) = 0 ↔ _
        rw [neg_add_cancel, subThreePow_zero hn, subThreePow_neg_one hn]
        simp [neg_ne_zero.mpr one_ne_zero]
      rw [subThreePow_diff_eq_iff hn hq' hx0 hx1]
      exact ⟨fun h ↦ by linear_combination h + (x - 1) * h3,
        fun h ↦ by linear_combination h - (x - 1) * h3⟩
  rw [Nat.card_congr e]
  have hint := card_quadratic_eq_zero_odd_int (ringChar_ne_two F) (1 : F) (-1 : F)
  have hdisc : (1 : F) ^ 2 - 4 * (-1 : F) = -1 := by linear_combination 2 * h3
  rw [hdisc, quadraticChar_neg_one_of_card_three_pow hq'] at hint
  by_cases he : Even n <;> simp only [he, ↓reduceIte] at hint ⊢ <;> omega

private lemma card_sq_eq_of_charThree {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 3) F] (z : F) :
    (Nat.card {y : F // y ^ 2 = z} : ℤ) = quadraticChar F z + 1 := by
  have h3 := three_eq_zero F
  have e : {y : F // y ^ 2 = z} ≃ {y : F // y ^ 2 + 0 * y + (-z) = 0} :=
    Equiv.subtypeEquivRight fun y ↦ ⟨fun hy ↦ by linear_combination hy,
      fun hy ↦ by linear_combination hy⟩
  rw [Nat.card_congr e, card_quadratic_eq_zero_odd_int (ringChar_ne_two F) 0 (-z),
    show (0 : F) ^ 2 - 4 * (-z) = z by linear_combination z * h3]

private lemma cDiffEntry_ternarySubThree_neg_one_of_ne_one_eq_card {F : Type*} [Field F]
    [Fintype F] [Algebra (ZMod 3) F] {n : ℕ} (hn : 2 ≤ n) (hq : Fintype.card F = 3 ^ n)
    {b : F} (hb1 : b ≠ 1) :
    cDiffEntry (fun x : F ↦ x ^ (3 ^ n - 3)) (-1) 1 b =
      Nat.card {y : F // b * y ^ 4 + (b + 1) * y ^ 2 + (b + 1) = 0} := by
  rw [cDiffEntry_def]
  refine Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x - 1, by
        have hx0 : x ≠ 0 := by
          rintro rfl; change subThreePow F n (0 + 1) - (-1) * subThreePow F n 0 = b at hx
          rw [zero_add, subThreePow, one_pow, subThreePow_zero hn] at hx
          exact hb1 (by linear_combination -hx)
        have hx1 : x ≠ -1 := by
          rintro rfl; change subThreePow F n (-1 + 1) - (-1) * subThreePow F n (-1) = b at hx
          rw [neg_add_cancel, subThreePow_zero hn, subThreePow_neg_one hn] at hx
          exact hb1 (by linear_combination -hx)
        exact (subThreePow_diff_eq_iff hn hq hx0 hx1).mp hx⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨y + 1, by
        obtain ⟨hy0, hy1⟩ := quartic_add_one_ne hy
        refine (subThreePow_diff_eq_iff hn hq hy0 hy1).mpr ?_; rwa [add_sub_cancel_right]⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (sub_add_cancel x 1)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (add_sub_cancel_right y 1) }

private lemma cDiffEntry_ternarySubThree_neg_one_neg_one {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 3) F] {n : ℕ} (hn : 2 ≤ n) (hq : Nat.card F = 3 ^ n) :
    cDiffEntry (fun x : F ↦ x ^ (3 ^ n - 3)) (-1) 1 (-1) = 1 := by
  classical
  let _ := Fintype.ofFinite F
  have hq' : Fintype.card F = 3 ^ n := by rwa [← Nat.card_eq_fintype_card]
  rw [cDiffEntry_ternarySubThree_neg_one_of_ne_one_eq_card hn hq' (neg_one_ne_one_charThree F)]
  have e : {y : F // (-1 : F) * y ^ 4 + (-1 + 1) * y ^ 2 + (-1 + 1) = 0} ≃ Unit :=
    { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨0, by simp⟩
      left_inv := fun ⟨y, hy⟩ ↦ Subtype.ext <| by
        rw [neg_add_cancel, zero_mul, add_zero, add_zero, neg_one_mul, neg_eq_zero] at hy
        exact ((pow_eq_zero_iff (by decide : 4 ≠ 0)).mp hy).symm
      right_inv := fun () ↦ rfl }
  rw [Nat.card_congr e, Nat.card_unique]

private lemma card_biquadratic_charThree_of_chi_add_one {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 3) F] {b : F} (hb0 : b ≠ 0) (hbm1 : b ≠ -1)
    (hchi_p1 : quadraticChar F (b + 1) = 1) :
    (quadraticChar F b = -1 →
      Nat.card {y : F // b * y ^ 4 + (b + 1) * y ^ 2 + (b + 1) = 0} = 2) ∧
    (quadraticChar F b = 1 →
      Nat.card {y : F // b * y ^ 4 + (b + 1) * y ^ 2 + (b + 1) = 0} = 0 ∨
        Nat.card {y : F // b * y ^ 4 + (b + 1) * y ^ 2 + (b + 1) = 0} = 4) := by
  have h3 := three_eq_zero F
  have hb1' : b + 1 ≠ 0 := fun h ↦ hbm1 (eq_neg_of_add_eq_zero_left h)
  obtain ⟨w, hw⟩ := (quadraticChar_one_iff_isSquare hb1').mp hchi_p1
  have hw0 : w ≠ 0 := fun h ↦ hb1' (by rw [hw, h, mul_zero])
  set z₁ := (b + 1 - w) / b; set z₂ := (b + 1 + w) / b
  have hz₁₂ : z₁ ≠ z₂ := fun h ↦ by
    have hmul : b * z₁ = b * z₂ := congrArg (b * ·) h
    dsimp only [z₁, z₂] at hmul; rw [mul_div_cancel₀ _ hb0, mul_div_cancel₀ _ hb0] at hmul
    exact hw0 (by linear_combination w * h3 + hmul)
  have hfac : ∀ z : F, b * z ^ 2 + (b + 1) * z + (b + 1) = b * (z - z₁) * (z - z₂) := fun z ↦ by
    apply mul_left_cancel₀ hb0
    have h1 : b * (b * z ^ 2 + (b + 1) * z + (b + 1)) =
        (b * z - (b + 1 - w)) * (b * z - (b + 1 + w)) := by
      linear_combination -hw + (b * (b + 1) * z) * h3
    rw [h1]; dsimp only [z₁, z₂]; field_simp [hb0]
  have hz_prod : z₁ * z₂ = (b + 1) / b := by
    dsimp only [z₁, z₂]; rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hb0 hb0) hb0]
    linear_combination b * hw
  have hz₁_ne0 : z₁ ≠ 0 := fun h ↦ div_ne_zero hb1' hb0 (by rw [← hz_prod, h, zero_mul])
  have hz₂_ne0 : z₂ ≠ 0 := fun h ↦ div_ne_zero hb1' hb0 (by rw [← hz_prod, h, mul_zero])
  have hfib : Nat.card {y : F // b * y ^ 4 + (b + 1) * y ^ 2 + (b + 1) = 0} =
      Nat.card {y : F // y ^ 2 = z₁} + Nat.card {y : F // y ^ 2 = z₂} := by
    have e : {y : F // b * y ^ 4 + (b + 1) * y ^ 2 + (b + 1) = 0} ≃
        {y : F // y ^ 2 = z₁} ⊕ {y : F // y ^ 2 = z₂} :=
      { toFun := fun ⟨y, hy⟩ ↦
          if hy1 : y ^ 2 = z₁ then Sum.inl ⟨y, hy1⟩
          else Sum.inr ⟨y, by
            have hq : b * (y ^ 2) ^ 2 + (b + 1) * y ^ 2 + (b + 1) = 0 := by linear_combination hy
            rw [hfac (y ^ 2), mul_eq_zero, mul_eq_zero] at hq
            rcases hq with (hb | h1) | h2
            · exact absurd hb hb0
            · exact absurd (sub_eq_zero.mp h1) hy1
            · exact sub_eq_zero.mp h2⟩
        invFun := fun s ↦ match s with
          | Sum.inl ⟨y, hy⟩ => ⟨y, by
              have hq : b * (y ^ 2) ^ 2 + (b + 1) * y ^ 2 + (b + 1) = 0 := by
                rw [hfac (y ^ 2), hy, sub_self, mul_zero, zero_mul]
              linear_combination hq⟩
          | Sum.inr ⟨y, hy⟩ => ⟨y, by
              have hq : b * (y ^ 2) ^ 2 + (b + 1) * y ^ 2 + (b + 1) = 0 := by
                rw [hfac (y ^ 2), hy, sub_self, mul_zero]
              linear_combination hq⟩
        left_inv := fun ⟨y, _⟩ ↦ by dsimp only; split_ifs <;> rfl
        right_inv := fun s ↦ by
          rcases s with ⟨y, hy⟩ | ⟨y, hy⟩
          · simp [hy]
          · simp [show y ^ 2 ≠ z₁ from fun h ↦ hz₁₂ (h.symm.trans hy)] }
    rw [Nat.card_congr e, Nat.card_sum]
  have hc1 := card_sq_eq_of_charThree z₁; have hc2 := card_sq_eq_of_charThree z₂
  have hchi_rel : quadraticChar F z₁ * quadraticChar F z₂ = quadraticChar F b := by
    have hmul : b * (z₁ * z₂) = b + 1 := by rw [hz_prod, mul_div_cancel₀ _ hb0]
    have h1 := congrArg (quadraticChar F) hmul; rw [map_mul, map_mul, hchi_p1] at h1
    rcases quadraticChar_dichotomy (F := F) hb0 with hb | hb <;> rw [hb] at h1 ⊢ <;> omega
  refine ⟨fun hchi_b ↦ ?_, fun hchi_b ↦ ?_⟩
  · rw [hchi_b] at hchi_rel
    rcases quadraticChar_dichotomy (F := F) hz₁_ne0 with h1 | h1 <;>
      rcases quadraticChar_dichotomy (F := F) hz₂_ne0 with h2 | h2 <;> simp_all <;> omega
  · rw [hchi_b] at hchi_rel
    rcases quadraticChar_dichotomy (F := F) hz₁_ne0 with h1 | h1 <;>
      rcases quadraticChar_dichotomy (F := F) hz₂_ne0 with h2 | h2 <;> simp_all; omega

private lemma cDiffEntry_ternarySubThree_neg_one_generic {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 3) F] {n : ℕ} (hn : 2 ≤ n) (hq : Fintype.card F = 3 ^ n)
    {b : F} (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hbm1 : b ≠ -1) :
    (quadraticChar F (b + 1) = -1 →
      cDiffEntry (fun x : F ↦ x ^ (3 ^ n - 3)) (-1) 1 b = 0) ∧
    (quadraticChar F (b + 1) = 1 ∧ quadraticChar F b = -1 →
      cDiffEntry (fun x : F ↦ x ^ (3 ^ n - 3)) (-1) 1 b = 2) ∧
    (quadraticChar F (b + 1) = 1 ∧ quadraticChar F b = 1 →
      cDiffEntry (fun x : F ↦ x ^ (3 ^ n - 3)) (-1) 1 b = 0 ∨
        cDiffEntry (fun x : F ↦ x ^ (3 ^ n - 3)) (-1) 1 b = 4) := by
  have h3 := three_eq_zero F
  rw [cDiffEntry_ternarySubThree_neg_one_of_ne_one_eq_card hn hq hb1]
  refine ⟨?_, fun ⟨hp1, hb⟩ ↦ (card_biquadratic_charThree_of_chi_add_one hb0 hbm1 hp1).1 hb,
    fun ⟨hp1, hb⟩ ↦ (card_biquadratic_charThree_of_chi_add_one hb0 hbm1 hp1).2 hb⟩
  intro hchi_m1
  have hint := card_quadratic_general_odd_int (ringChar_ne_two F) hb0 (b + 1) (b + 1)
  have hdisc : (b + 1) ^ 2 - 4 * b * (b + 1) = b + 1 := by linear_combination (-b ^ 2 - b) * h3
  rw [show (b + 1) ^ 2 - 4 * b * (b + 1) = b + 1 from hdisc, hchi_m1] at hint
  have hzero : Nat.card {z : F // b * z ^ 2 + (b + 1) * z + (b + 1) = 0} = 0 := by omega
  rcases Nat.card_eq_zero.mp hzero with hno | hinf
  · exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨y, hy⟩ ↦ hno.false ⟨y ^ 2, by linear_combination hy⟩⟩)
  · exact absurd (Finite.of_fintype _) (not_finite_iff_infinite.mpr hinf)

private lemma cDiffEntry_ternarySubThree_neg_one_values {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 3) F] {n : ℕ} (hn : 2 ≤ n) (hq : Fintype.card F = 3 ^ n)
    (b : F) :
    let d := cDiffEntry (fun x : F ↦ x ^ (3 ^ n - 3)) (-1) 1 b
    (d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 6) ∧
    (d = 1 ↔ b = -1) ∧
    (d = 6 ↔ n % 4 = 0 ∧ b = 1) ∧
    (d = 2 ↔ (n % 4 ≠ 0 ∧ b = 1) ∨ (Even n ∧ b = 0) ∨
      (b ≠ 0 ∧ b ≠ 1 ∧ b ≠ -1 ∧ quadraticChar F (b + 1) = 1 ∧ quadraticChar F b = -1)) := by
  have hq' : Nat.card F = 3 ^ n := (Nat.card_eq_fintype_card (α := F)).trans hq
  dsimp only
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [cDiffEntry_ternarySubThree_neg_one_zero hn hq']
    have h0m1 : (0 : F) ≠ -1 := fun h ↦ neg_ne_zero.mpr one_ne_zero h.symm
    split_ifs with he <;> simp [he, h0m1, (zero_ne_one : (0 : F) ≠ 1)]
  rcases eq_or_ne b 1 with rfl | hb1
  · rw [cDiffEntry_ternarySubThree_neg_one_one hn hq']
    have h1m1 : (1 : F) ≠ -1 := fun h ↦ neg_one_ne_one_charThree F h.symm
    split_ifs with hm4 <;> simp [hm4, h1m1]
  rcases eq_or_ne b (-1) with rfl | hbm1
  · rw [cDiffEntry_ternarySubThree_neg_one_neg_one hn hq']
    simp [neg_one_ne_one_charThree F]
  · have hb1' : b + 1 ≠ 0 := fun h ↦ hbm1 (eq_neg_of_add_eq_zero_left h)
    obtain ⟨hm1, hp1_m1, hp1_p1⟩ :=
      cDiffEntry_ternarySubThree_neg_one_generic hn hq hb0 hb1 hbm1
    rcases quadraticChar_dichotomy (F := F) hb1' with hcb1 | hcb1
    · rcases quadraticChar_dichotomy (F := F) hb0 with hcb | hcb
      · rcases hp1_p1 ⟨hcb1, hcb⟩ with h0 | h4
        · simp [h0, hb0, hb1, hbm1, hcb]
        · simp [h4, hb0, hb1, hbm1, hcb]
      · simp [hp1_m1 ⟨hcb1, hcb⟩, hb0, hb1, hbm1, hcb1, hcb]
    · simp [hm1 hcb1, hb0, hb1, hbm1, hcb1]

private lemma card_charThree_b_pair {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 3) F] {n : ℕ} (hq : Fintype.card F = 3 ^ n) :
    (4 : ℤ) * ((Finset.univ.filter fun b : F ↦
        b ≠ 0 ∧ b ≠ 1 ∧ b ≠ -1 ∧ quadraticChar F (b + 1) = 1 ∧ quadraticChar F b = -1).card : ℤ) =
      (3 ^ n : ℤ) - 2 + quadraticChar F (-1) := by
  have h3 := three_eq_zero F
  set B := Finset.univ.filter fun b : F ↦
    b ≠ 0 ∧ b ≠ 1 ∧ b ≠ -1 ∧ quadraticChar F (b + 1) = 1 ∧ quadraticChar F b = -1
  set U := ((Finset.univ.erase (0 : F)).erase 1).erase (-1)
  have hfilter : (4 : ℤ) * (B.card : ℤ) =
      ∑ b ∈ U, (quadraticChar F (b + 1) + 1) * (1 - quadraticChar F b) := by
    have h1 : ∑ b ∈ B, (4 : ℤ) =
        ∑ b ∈ U, (quadraticChar F (b + 1) + 1) * (1 - quadraticChar F b) := by
      rw [← Finset.sum_subset (s₁ := B) (s₂ := U)]
      · refine Finset.sum_congr rfl fun b hb ↦ ?_
        obtain ⟨_, _, _, hcb1, hcb⟩ := (Finset.mem_filter.mp hb).2; rw [hcb1, hcb]; norm_num
      · intro b hb; obtain ⟨hb0, hb1, hbm1, _, _⟩ := (Finset.mem_filter.mp hb).2
        simp only [U, Finset.mem_erase, Finset.mem_univ, and_true]; exact ⟨hbm1, hb1, hb0⟩
      · intro b hb hb_not
        simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at hb
        obtain ⟨hbm1, hb1, hb0⟩ := hb
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hb_not
        rcases quadraticChar_dichotomy (F := F)
          (fun h ↦ hbm1 (eq_neg_of_add_eq_zero_left h)) with hcb1 | hcb1 <;>
          rcases quadraticChar_dichotomy (F := F) hb0 with hcb | hcb
        · rw [hcb]; ring
        · exact absurd ⟨hb0, hb1, hbm1, hcb1, hcb⟩ hb_not
        · rw [hcb1]; ring
        · rw [hcb1]; ring
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using h1
  rw [hfilter]
  have h11 : (1 : F) + 1 = -1 := by linear_combination h3
  have hfull :
      ∑ b : F, (quadraticChar F (b + 1) + 1) * (1 - quadraticChar F b) =
        (∑ b ∈ U, (quadraticChar F (b + 1) + 1) * (1 - quadraticChar F b)) +
          (3 - quadraticChar F (-1)) := by
    conv_lhs =>
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
          ⟨(one_ne_zero : (1 : F) ≠ 0), Finset.mem_univ (1 : F)⟩),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
          ⟨neg_one_ne_one_charThree F, Finset.mem_erase.mpr
            ⟨neg_ne_zero.mpr one_ne_zero, Finset.mem_univ (-1 : F)⟩⟩)]
    simp only [zero_add, MulChar.map_one, quadraticChar_zero, sub_zero, sub_self, mul_zero,
      h11, neg_add_cancel]; ring
  have hexp :
      ∑ b : F, (quadraticChar F (b + 1) + 1) * (1 - quadraticChar F b) =
        -(∑ b : F, quadraticChar F (1 * b ^ 2 + 1 * b + 0)) +
          (∑ b : F, quadraticChar F (b + 1)) -
          (∑ b : F, quadraticChar F b) + (Fintype.card F : ℤ) := by
    have hterm : ∀ b : F,
        (quadraticChar F (b + 1) + 1) * (1 - quadraticChar F b) =
          -quadraticChar F (1 * b ^ 2 + 1 * b + 0) +
            quadraticChar F (b + 1) - quadraticChar F b + 1 := fun b ↦ by
      rw [show 1 * b ^ 2 + 1 * b + 0 = b * (b + 1) by ring, map_mul]; ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hshift : ∑ b : F, quadraticChar F (b + 1) = ∑ b : F, quadraticChar F b :=
    Equiv.sum_comp (Equiv.addRight (1 : F)) (quadraticChar F)
  rw [sum_quadraticChar_quadratic (ringChar_ne_two F) one_ne_zero 1 0,
    ite_eq_right_iff.mpr (by norm_num [one_ne_zero]), MulChar.map_one,
    quadraticChar_sum_zero (ringChar_ne_two F),
    hshift, quadraticChar_sum_zero (ringChar_ne_two F), hq, Nat.cast_pow, Nat.cast_ofNat] at hexp
  omega

private lemma cDiffSpectrumCount_ternarySubThree_neg_one_small {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 3) F] {n : ℕ} (hn : 2 ≤ n) (hq : Nat.card F = 3 ^ n) :
    let H : F → F := fun x ↦ x ^ (3 ^ n - 3)
    cDiffSpectrumCount H (-1) 1 = 1 ∧
      cDiffSpectrumCount H (-1) 3 = 0 ∧
      cDiffSpectrumCount H (-1) 5 = 0 ∧
      cDiffSpectrumCount H (-1) 6 = (if n % 4 = 0 then 1 else 0) ∧
      cDiffSpectrumCount H (-1) 2 =
        (if n % 4 = 0 then (3 ^ n + 3) / 4
         else if n % 4 = 2 then (3 ^ n + 7) / 4
         else (3 ^ n + 1) / 4) := by
  classical
  let _ := Fintype.ofFinite F
  have hq' : Fintype.card F = 3 ^ n := by rwa [← Nat.card_eq_fintype_card]
  have h9 := three_pow_ge_nine hn
  let H : F → F := fun x ↦ x ^ (3 ^ n - 3)
  have h1 : cDiffSpectrumCount H (-1) 1 = 1 := by
    rw [cDiffSpectrumCount_eq_card_filter, Finset.card_eq_one]
    exact ⟨-1, by ext b; simp [H, (cDiffEntry_ternarySubThree_neg_one_values hn hq' b).2.1]⟩
  have h35 : ∀ k ∈ ({3, 5} : Finset ℕ), cDiffSpectrumCount H (-1) k = 0 := fun k hk ↦
    cDiffSpectrumCount_eq_zero_of_forall_ne H (-1) k fun b ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases (cDiffEntry_ternarySubThree_neg_one_values hn hq' b).1 with h | h | h | h | h <;>
        rcases hk with rfl | rfl <;> simp [H, h]
  have h6 : cDiffSpectrumCount H (-1) 6 = if n % 4 = 0 then 1 else 0 := by
    rw [cDiffSpectrumCount_eq_card_filter]
    by_cases hm4 : n % 4 = 0
    · simp only [hm4, ↓reduceIte, Finset.card_eq_one]
      refine ⟨1, ?_⟩
      ext b; have hv := (cDiffEntry_ternarySubThree_neg_one_values hn hq' b).2.2.1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, H]; tauto
    · simp only [hm4, ↓reduceIte, Finset.card_eq_zero]
      ext b; have hv := (cDiffEntry_ternarySubThree_neg_one_values hn hq' b).2.2.1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, H]
      tauto
  have h2 : cDiffSpectrumCount H (-1) 2 =
      if n % 4 = 0 then (3 ^ n + 3) / 4
      else if n % 4 = 2 then (3 ^ n + 7) / 4
      else (3 ^ n + 1) / 4 := by
    rw [cDiffSpectrumCount_eq_card_filter]
    set B := Finset.univ.filter fun b : F ↦
      b ≠ 0 ∧ b ≠ 1 ∧ b ≠ -1 ∧ quadraticChar F (b + 1) = 1 ∧ quadraticChar F b = -1
    have hB : (4 : ℤ) * (B.card : ℤ) = ((3 ^ n : ℕ) : ℤ) - 2 + if Even n then 1 else -1 := by
      have hB' := card_charThree_b_pair hq'
      rw [quadraticChar_neg_one_of_card_three_pow hq'] at hB'
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hB'
    have h3n_pos : (1 : ℤ) ≤ ((3 ^ n : ℕ) : ℤ) := Int.ofNat_le.mpr (Nat.one_le_pow n 3 (by decide))
    have h01 : (0 : F) ≠ 1 := zero_ne_one
    by_cases hm4 : n % 4 = 0
    · have hev : Even n := Nat.even_iff.mpr (by omega)
      simp only [hm4, ↓reduceIte, hev] at hB ⊢
      rw [show (let _ := Classical.propDecidable;
          Finset.univ.filter fun b : F ↦ cDiffEntry H (-1) 1 b = 2) = insert (0 : F) B by
        ext b; have hv := (cDiffEntry_ternarySubThree_neg_one_values hn hq' b).2.2.2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, B, H]; tauto,
        Finset.card_insert_of_notMem (by simp [B])]; omega
    · by_cases hm42 : n % 4 = 2
      · have hev : Even n := Nat.even_iff.mpr (by omega)
        simp only [hm42, OfNat.ofNat_ne_zero, ↓reduceIte, hev] at hB ⊢
        rw [show (let _ := Classical.propDecidable;
            Finset.univ.filter fun b : F ↦ cDiffEntry H (-1) 1 b = 2) =
            insert (1 : F) (insert (0 : F) B) by
          ext b; have hv := (cDiffEntry_ternarySubThree_neg_one_values hn hq' b).2.2.2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, B, H]; tauto,
          Finset.card_insert_of_notMem (by simp [B, h01.symm]),
          Finset.card_insert_of_notMem (by simp [B])]; omega
      · have hnev : ¬ Even n := Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega))
        simp only [hm4, hm42, ↓reduceIte, hnev] at hB ⊢
        rw [show (let _ := Classical.propDecidable;
            Finset.univ.filter fun b : F ↦ cDiffEntry H (-1) 1 b = 2) = insert (1 : F) B by
          ext b; have hv := (cDiffEntry_ternarySubThree_neg_one_values hn hq' b).2.2.2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, B, H]; tauto,
          Finset.card_insert_of_notMem (by simp [B])]; omega
  exact ⟨h1, h35 3 (by decide), h35 5 (by decide), h6, h2⟩

private lemma cDiffSpectrumCount_ternarySubThree_neg_one_all {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 3) F] {n : ℕ} (hn : 2 ≤ n) (hq : Nat.card F = 3 ^ n) :
    let H : F → F := fun x ↦ x ^ (3 ^ n - 3)
    (∀ b : F, cDiffEntry H (-1) 1 b ≤ 6) ∧
    (n % 4 = 0 →
      cDiffSpectrumCount H (-1) 0 = (5 * 3 ^ n - 5) / 8 ∧
      cDiffSpectrumCount H (-1) 1 = 1 ∧
      cDiffSpectrumCount H (-1) 2 = (3 ^ n + 3) / 4 ∧
      cDiffSpectrumCount H (-1) 4 = (3 ^ n - 17) / 8 ∧
      cDiffSpectrumCount H (-1) 6 = 1) ∧
    (n % 4 = 2 →
      cDiffSpectrumCount H (-1) 0 = (5 * 3 ^ n - 13) / 8 ∧
      cDiffSpectrumCount H (-1) 1 = 1 ∧
      cDiffSpectrumCount H (-1) 2 = (3 ^ n + 7) / 4 ∧
      cDiffSpectrumCount H (-1) 4 = (3 ^ n - 9) / 8 ∧
      cDiffSpectrumCount H (-1) 6 = 0) ∧
    (Odd n →
      cDiffSpectrumCount H (-1) 0 = (5 * 3 ^ n - 7) / 8 ∧
      cDiffSpectrumCount H (-1) 1 = 1 ∧
      cDiffSpectrumCount H (-1) 2 = (3 ^ n + 1) / 4 ∧
      cDiffSpectrumCount H (-1) 4 = (3 ^ n - 3) / 8 ∧
      cDiffSpectrumCount H (-1) 6 = 0) := by
  classical
  let _ := Fintype.ofFinite F
  have hq' : Fintype.card F = 3 ^ n := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨q, hq_def⟩ : ∃ q, q = 3 ^ n := ⟨3 ^ n, rfl⟩
  have h9 : 9 ≤ q := hq_def ▸ three_pow_ge_nine hn
  let H : F → F := fun x ↦ x ^ (3 ^ n - 3)
  have hle : ∀ b : F, cDiffEntry H (-1) 1 b ≤ 6 := fun b ↦ by
    rcases (cDiffEntry_ternarySubThree_neg_one_values hn hq' b).1 with h | h | h | h | h <;>
      simp [H, h]
  have hsum0 := sum_cDiffSpectrumCount_eq_card_of_le H (-1) 6 hle
  have hsum1 := sum_mul_cDiffSpectrumCount_eq_card_of_le H (-1) 6 hle
  have hIcc : Finset.Icc 0 6 = ({0, 1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide
  rw [hIcc, hq, ← hq_def] at hsum0 hsum1
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at hsum0 hsum1
  simp only [zero_mul, zero_add, one_mul] at hsum0 hsum1
  obtain ⟨hc1, hc3, hc5, hc6, hc2⟩ := cDiffSpectrumCount_ternarySubThree_neg_one_small hn hq
  change cDiffSpectrumCount H (-1) 1 = 1 at hc1; change cDiffSpectrumCount H (-1) 3 = 0 at hc3
  change cDiffSpectrumCount H (-1) 5 = 0 at hc5
  change cDiffSpectrumCount H (-1) 6 = if n % 4 = 0 then 1 else 0 at hc6
  change cDiffSpectrumCount H (-1) 2 = _ at hc2
  rw [hc1, hc3, hc5, hc6, hc2] at hsum0 hsum1
  dsimp only [H] at hsum0 hsum1 hc2 hc6
  have hmod16 := three_pow_mod_sixteen n
  rw [← hq_def] at hmod16
  refine ⟨hle, ?_, ?_, ?_⟩
  · intro hm4; simp only [hm4, ↓reduceIte] at hmod16 hsum0 hsum1 hc2 hc6
    rw [hq_def] at h9 hmod16 hsum0 hsum1
    exact ⟨by omega, hc1, hc2, by omega, hc6⟩
  · intro hm42; simp only [hm42, OfNat.ofNat_ne_zero, ↓reduceIte] at hmod16 hsum0 hsum1 hc2 hc6
    rw [hq_def] at h9 hmod16 hsum0 hsum1
    have hmod9 : 3 ^ n % 16 = 9 := by simpa using hmod16
    have hq16 : 3 ^ n = 16 * (3 ^ n / 16) + 9 := by omega
    have hc2' : cDiffSpectrumCount (fun x : F ↦ x ^ (3 ^ n - 3)) (-1) 2 =
        4 * (3 ^ n / 16) + 4 := hc2.trans (by (conv_lhs => rw [hq16]); omega)
    have hdiv : (5 * 3 ^ n - 13) / 8 = 10 * (3 ^ n / 16) + 4 ∧
        (3 ^ n - 9) / 8 = 2 * (3 ^ n / 16) :=
      ⟨by (conv_lhs => rw [hq16]); omega, by (conv_lhs => rw [hq16]); omega⟩
    rw [hdiv.1, hdiv.2]; exact ⟨by omega, hc1, hc2, by omega, hc6⟩
  · intro hodd
    have hm4 : n % 4 ≠ 0 := by rcases hodd with ⟨k, rfl⟩; omega
    have hm42 : n % 4 ≠ 2 := by rcases hodd with ⟨k, rfl⟩; omega
    simp only [hm4, hm42, ↓reduceIte] at hmod16 hsum0 hsum1 hc2 hc6
    rw [hq_def] at h9 hmod16 hsum0 hsum1
    split_ifs at hmod16 <;> exact ⟨by omega, hc1, hc2, by omega, hc6⟩
/-- **Theorem 5** (`p=3d=-2`, multiplicities for `n ≡ 0 (mod 4)`): exact `(-1)`-differential
spectrum multiplicities `{}_{-1}ω_i` (`i ∈ {0, 1, 2, 4, 6}`) of `H(x) = x ^ (3 ^ n - 3)`. -/
theorem cDiffSpectrumCount_ternarySubThree_neg_one_mod4_zero {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 3) F] {n : ℕ} (hn : 2 ≤ n) (hmod : n % 4 = 0) (hq : Nat.card F = 3 ^ n) :
    let H : F → F := fun x ↦ x ^ (3 ^ n - 3)
    cDiffSpectrumCount H (-1) 0 = (5 * 3 ^ n - 5) / 8 ∧
      cDiffSpectrumCount H (-1) 1 = 1 ∧
      cDiffSpectrumCount H (-1) 2 = (3 ^ n + 3) / 4 ∧
      cDiffSpectrumCount H (-1) 4 = (3 ^ n - 17) / 8 ∧
      cDiffSpectrumCount H (-1) 6 = 1 :=
  (cDiffSpectrumCount_ternarySubThree_neg_one_all hn hq).2.1 hmod
/-- **Theorem 5** (`p=3d=-2`, multiplicities for `n ≡ 2 (mod 4)`): exact `(-1)`-differential
spectrum multiplicities `{}_{-1}ω_i` (`i ∈ {0, 1, 2, 4}`) of `H(x) = x ^ (3 ^ n - 3)`. -/
theorem cDiffSpectrumCount_ternarySubThree_neg_one_mod4_two {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 3) F] {n : ℕ} (hn : 2 ≤ n) (hmod : n % 4 = 2) (hq : Nat.card F = 3 ^ n) :
    let H : F → F := fun x ↦ x ^ (3 ^ n - 3)
    cDiffSpectrumCount H (-1) 0 = (5 * 3 ^ n - 13) / 8 ∧
      cDiffSpectrumCount H (-1) 1 = 1 ∧
      cDiffSpectrumCount H (-1) 2 = (3 ^ n + 7) / 4 ∧
      cDiffSpectrumCount H (-1) 4 = (3 ^ n - 9) / 8 := by
  have h := (cDiffSpectrumCount_ternarySubThree_neg_one_all hn hq).2.2.1 hmod
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
/-- **Theorem 5** (`p=3d=-2`, multiplicities for odd `n ≥ 2`): exact `(-1)`-differential
spectrum multiplicities `{}_{-1}ω_i` (`i ∈ {0, 1, 2, 4}`) of `H(x) = x ^ (3 ^ n - 3)`. -/
theorem cDiffSpectrumCount_ternarySubThree_neg_one_odd {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 3) F] {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) (hq : Nat.card F = 3 ^ n) :
    let H : F → F := fun x ↦ x ^ (3 ^ n - 3)
    cDiffSpectrumCount H (-1) 0 = (5 * 3 ^ n - 7) / 8 ∧
      cDiffSpectrumCount H (-1) 1 = 1 ∧
      cDiffSpectrumCount H (-1) 2 = (3 ^ n + 1) / 4 ∧
      cDiffSpectrumCount H (-1) 4 = (3 ^ n - 3) / 8 := by
  have h := (cDiffSpectrumCount_ternarySubThree_neg_one_all hn hq).2.2.2 hodd
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
/-- **Theorem 5** (`p=3d=-2`, uniformity for `4 ∣ n`): for `2 ≤ n` with `n % 4 = 0`,
`H(x) = x ^ (3 ^ n - 3)` over `𝔽_{3^n}` has `(-1)`-differential uniformity `6`. -/
theorem cDiffUniformity_ternarySubThree_neg_one_of_dvd_four {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 3) F] {n : ℕ} (hn : 2 ≤ n) (hmod : n % 4 = 0) (hq : Nat.card F = 3 ^ n) :
    cDiffUniformity (fun x : F ↦ x ^ (3 ^ n - 3)) (-1) = 6 := by
  obtain ⟨hle, hmod0, _, _⟩ := cDiffSpectrumCount_ternarySubThree_neg_one_all hn hq
  obtain ⟨_, _, _, _, h6⟩ := hmod0 hmod
  refine cDiffUniformity_pow_eq_of_zero_le _ (-1) 6
    (fun b ↦ (subThreePow_zero_fiber_le_two hn hq b).trans (by decide)) hle ?_
  have hpos : 0 < cDiffSpectrumCount (fun x : F ↦ x ^ (3 ^ n - 3)) (-1) 6 := by omega
  rw [cDiffSpectrumCount_def, Nat.card_pos_iff] at hpos
  obtain ⟨⟨b, hb⟩, _⟩ := hpos; exact ⟨b, hb⟩
/-- **Theorem 5** (`p=3d=-2`, uniformity for `4 ∤ n`): for `2 ≤ n` with `n % 4 ≠ 0`,
`H(x) = x ^ (3 ^ n - 3)` over `𝔽_{3^n}` has `(-1)`-differential uniformity `2` when `n = 2`
and `4` when `3 ≤ n`. -/
theorem cDiffUniformity_ternarySubThree_neg_one_of_not_dvd_four {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 3) F] {n : ℕ} (hn : 2 ≤ n) (hmod : n % 4 ≠ 0) (hq : Nat.card F = 3 ^ n) :
    cDiffUniformity (fun x : F ↦ x ^ (3 ^ n - 3)) (-1) = if n = 2 then 2 else 4 := by
  classical
  let _ := Fintype.ofFinite F
  have hq' : Fintype.card F = 3 ^ n := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨_, _, hmod2, hodd⟩ := cDiffSpectrumCount_ternarySubThree_neg_one_all hn hq
  by_cases hn2 : n = 2
  · subst hn2; simp only [↓reduceIte]
    have hle2 : ∀ b : F, cDiffEntry (fun x : F ↦ x ^ (3 ^ 2 - 3)) (-1) 1 b ≤ 2 := fun b ↦ by
      have hv := cDiffEntry_ternarySubThree_neg_one_values (le_refl 2) hq' b
      dsimp only at hv
      rcases hv.1 with h | h | h | h | h
      · omega
      · omega
      · omega
      · exfalso
        have hpos : 0 < cDiffSpectrumCount (fun x : F ↦ x ^ (3 ^ 2 - 3)) (-1) 4 := by
          rw [cDiffSpectrumCount_def, Nat.card_pos_iff]; exact ⟨⟨⟨b, h⟩⟩, inferInstance⟩
        have h4 := (hmod2 (by decide)).2.2.2.1; omega
      · exact absurd (hv.2.2.1.mp h).1 (by decide)
    refine cDiffUniformity_pow_eq_of_zero_le _ (-1) 2
      (subThreePow_zero_fiber_le_two (le_refl 2) hq) hle2 ?_
    have hpos : 0 < cDiffSpectrumCount (fun x : F ↦ x ^ (3 ^ 2 - 3)) (-1) 2 := by
      have h2 := (hmod2 (by decide)).2.2.1; omega
    rw [cDiffSpectrumCount_def, Nat.card_pos_iff] at hpos
    obtain ⟨⟨b, hb⟩, _⟩ := hpos; exact ⟨b, hb⟩
  · simp only [hn2, ↓reduceIte]
    have hle4 : ∀ b : F, cDiffEntry (fun x : F ↦ x ^ (3 ^ n - 3)) (-1) 1 b ≤ 4 := fun b ↦ by
      have hv := cDiffEntry_ternarySubThree_neg_one_values hn hq' b
      rcases hv.1 with h | h | h | h | h <;> omega
    refine cDiffUniformity_pow_eq_of_zero_le _ (-1) 4
      (fun b ↦ (subThreePow_zero_fiber_le_two hn hq b).trans (by decide)) hle4 ?_
    have hpow27 : 27 ≤ 3 ^ n :=
      (by norm_num : 27 = 3 ^ 3).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hpos : 0 < cDiffSpectrumCount (fun x : F ↦ x ^ (3 ^ n - 3)) (-1) 4 := by
      by_cases hm42 : n % 4 = 2
      · have h4 := (hmod2 hm42).2.2.2.1; omega
      · have h4 := (hodd (Nat.odd_iff.mpr (by omega))).2.2.2.1; omega
    rw [cDiffSpectrumCount_def, Nat.card_pos_iff] at hpos
    obtain ⟨⟨b, hb⟩, _⟩ := hpos; exact ⟨b, hb⟩

private lemma cDiffSpectrum_ternarySubThree_neg_one_of_four_support {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 3) F] {n : ℕ} (hn : 2 ≤ n) (hq : Nat.card F = 3 ^ n) {c0 c2 c4 : ℕ}
    (hunif : cDiffUniformity (fun x : F ↦ x ^ (3 ^ n - 3)) (-1) = 4)
    (h0 : cDiffSpectrumCount (fun x : F ↦ x ^ (3 ^ n - 3)) (-1) 0 = c0)
    (h1 : cDiffSpectrumCount (fun x : F ↦ x ^ (3 ^ n - 3)) (-1) 1 = 1)
    (h2 : cDiffSpectrumCount (fun x : F ↦ x ^ (3 ^ n - 3)) (-1) 2 = c2)
    (h4 : cDiffSpectrumCount (fun x : F ↦ x ^ (3 ^ n - 3)) (-1) 4 = c4)
    (hc0 : 0 < c0) (hc2 : 0 < c2) (hc4 : 0 < c4) :
    cDiffSpectrum (fun x : F ↦ x ^ (3 ^ n - 3)) (-1) = {c0, 1, c2, c4} := by
  let H : F → F := fun x ↦ x ^ (3 ^ n - 3)
  obtain ⟨_, hc3, _, _, _⟩ := cDiffSpectrumCount_ternarySubThree_neg_one_small hn hq
  rw [cDiffSpectrum_eq_of_counts H (-1) {0, 1, 2, 4}
    (fun i hi ↦ by
      rw [hunif]; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> omega)
    (fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl <;>
        first | exact h0.symm ▸ hc0 | exact h1.symm ▸ zero_lt_one
              | exact h2.symm ▸ hc2 | exact h4.symm ▸ hc4)
    (fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases hi with ⟨h0', h1', h2', h4'⟩
      by_cases hi4 : i ≤ 4
      · have hi3 : i = 3 := by omega
        subst hi3; simpa [H] using hc3
      · exact cDiffSpectrumCount_eq_zero_of_lt_cDiffUniformity H (-1)
          (hunif.symm ▸ (by omega : 4 < i)) one_ne_zero)]
  have hval : ({0, 1, 2, 4} : Finset ℕ).val = (0 ::ₘ 1 ::ₘ 2 ::ₘ 4 ::ₘ 0) := by decide
  rw [hval, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons,
    Multiset.map_zero, h0, h1, h2, h4]; rfl
/-- **Theorem 5** (`p=3d=-2`, spectrum for `n ≡ 0 (mod 4)`): for `2 ≤ n` with `n % 4 = 0`,
the `(-1)`-differential spectrum of `H(x) = x ^ (3 ^ n - 3)` over `𝔽_{3^n}` is
`{(5 * 3 ^ n - 5) / 8, 1, (3 ^ n + 3) / 4, (3 ^ n - 17) / 8, 1}`. -/
theorem cDiffSpectrum_ternarySubThree_neg_one_mod4_zero {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 3) F] {n : ℕ} (hn : 2 ≤ n) (hmod : n % 4 = 0) (hq : Nat.card F = 3 ^ n) :
    cDiffSpectrum (fun x : F ↦ x ^ (3 ^ n - 3)) (-1) =
      {(5 * 3 ^ n - 5) / 8, 1, (3 ^ n + 3) / 4, (3 ^ n - 17) / 8, 1} := by
  let H : F → F := fun x ↦ x ^ (3 ^ n - 3)
  have hunif : cDiffUniformity H (-1) = 6 :=
    cDiffUniformity_ternarySubThree_neg_one_of_dvd_four hn hmod hq
  obtain ⟨h0, h1, h2, h4, h6⟩ := cDiffSpectrumCount_ternarySubThree_neg_one_mod4_zero hn hmod hq
  obtain ⟨_, hc3, hc5, _, _⟩ := cDiffSpectrumCount_ternarySubThree_neg_one_small hn hq
  obtain ⟨q, hq_def⟩ : ∃ q, q = 3 ^ n := ⟨3 ^ n, rfl⟩
  have hmod16 := three_pow_mod_sixteen n; simp only [hmod, ← hq_def, ↓reduceIte] at hmod16
  have hpow81 : 81 ≤ q :=
    hq_def ▸ (by norm_num : 81 = 3 ^ 4).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [hq_def] at hmod16 hpow81
  rw [cDiffSpectrum_eq_of_counts H (-1) {0, 1, 2, 4, 6}
    (fun i hi ↦ by
      rw [hunif]; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> omega)
    (fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;>
        first | exact h1.symm ▸ zero_lt_one | exact h6.symm ▸ zero_lt_one
              | (rw [h0]; omega) | (rw [h2]; omega) | (rw [h4]; omega))
    (fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases hi with ⟨h0', h1', h2', h4', h6'⟩
      by_cases hi6 : i ≤ 6
      · rcases (by omega : i = 3 ∨ i = 5) with rfl | rfl <;> simpa [H]
      · exact cDiffSpectrumCount_eq_zero_of_lt_cDiffUniformity H (-1)
          (hunif.symm ▸ (by omega : 6 < i)) one_ne_zero)]
  have hval : ({0, 1, 2, 4, 6} : Finset ℕ).val = (0 ::ₘ 1 ::ₘ 2 ::ₘ 4 ::ₘ 6 ::ₘ 0) := by decide
  rw [hval, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons,
    Multiset.map_cons, Multiset.map_zero, h0, h1, h2, h4, h6]; rfl
/-- **Theorem 5** (`p=3d=-2`, spectrum for `n ≡ 2 (mod 4)`): for `2 ≤ n` with `n % 4 = 2`,
the `(-1)`-differential spectrum of `H(x) = x ^ (3 ^ n - 3)` over `𝔽_{3^n}` is `{4, 1, 4}` when
`n = 2` and `{(5 * 3 ^ n - 13) / 8, 1, (3 ^ n + 7) / 4, (3 ^ n - 9) / 8}` when `3 ≤ n`. -/
theorem cDiffSpectrum_ternarySubThree_neg_one_mod4_two {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 3) F] {n : ℕ} (hn : 2 ≤ n) (hmod : n % 4 = 2) (hq : Nat.card F = 3 ^ n) :
    cDiffSpectrum (fun x : F ↦ x ^ (3 ^ n - 3)) (-1) =
      if n = 2 then {4, 1, 4}
      else {(5 * 3 ^ n - 13) / 8, 1, (3 ^ n + 7) / 4, (3 ^ n - 9) / 8} := by
  have hunif := cDiffUniformity_ternarySubThree_neg_one_of_not_dvd_four (F := F) hn (by omega) hq
  obtain ⟨h0, h1, h2, h4⟩ := cDiffSpectrumCount_ternarySubThree_neg_one_mod4_two (F := F) hn hmod hq
  by_cases hn2 : n = 2
  · subst hn2; simp only [↓reduceIte] at hunif ⊢
    exact cDiffSpectrum_of_three_support _ (-1) hunif
      (h0.trans (by decide)) h1 (h2.trans (by decide)) (by decide) (by decide)
  · simp only [hn2, ↓reduceIte] at hunif ⊢
    have hpow27 : 27 ≤ 3 ^ n :=
      (by norm_num : 27 = 3 ^ 3).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    exact cDiffSpectrum_ternarySubThree_neg_one_of_four_support hn hq hunif h0 h1 h2 h4
      (by omega) (by omega) (by omega)
/-- **Theorem 5** (`p=3d=-2`, spectrum for odd `n ≥ 2`): for `2 ≤ n` with `Odd n`,
the `(-1)`-differential spectrum of `H(x) = x ^ (3 ^ n - 3)` over `𝔽_{3^n}` is
`{(5 * 3 ^ n - 7) / 8, 1, (3 ^ n + 1) / 4, (3 ^ n - 3) / 8}`. -/
theorem cDiffSpectrum_ternarySubThree_neg_one_odd {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 3) F] {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) (hq : Nat.card F = 3 ^ n) :
    cDiffSpectrum (fun x : F ↦ x ^ (3 ^ n - 3)) (-1) =
      {(5 * 3 ^ n - 7) / 8, 1, (3 ^ n + 1) / 4, (3 ^ n - 3) / 8} := by
  obtain ⟨h0, h1, h2, h4⟩ := cDiffSpectrumCount_ternarySubThree_neg_one_odd (F := F) hn hodd hq
  obtain ⟨k, hk⟩ := hodd
  have hunif : cDiffUniformity (fun x : F ↦ x ^ (3 ^ n - 3)) (-1) = 4 := by
    rw [cDiffUniformity_ternarySubThree_neg_one_of_not_dvd_four hn (by omega) hq,
      ite_eq_right_iff.mpr (by omega)]
  have hpow27 : 27 ≤ 3 ^ n :=
    (by norm_num : 27 = 3 ^ 3).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  exact cDiffSpectrum_ternarySubThree_neg_one_of_four_support hn hq hunif h0 h1 h2 h4
    (by omega) (by omega) (by omega)
end Theorem5
end Papers.arxiv_2201_06172
end
