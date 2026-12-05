module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin-Hui Fang, Csaba Sándor, "On disjoint
   sets", arXiv:2208.11357, https://arxiv.org/abs/2208.11357. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.DisjointDiffSets
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Quantitative `IN`–`SP` Bounds and Base-`k` Cantor Sets

This module formalizes the quantitative relationship between `Set.erdosFreudSP` and
`Set.erdosFreudIN` for disjoint difference sets `A, B ⊆ ℕ` together with the base-`k` Cantor
family (`k ≥ 2`) from Jin-Hui Fang and Csaba Sándor, *"On disjoint sets"* (`arXiv:2208.11357v1`).

## Main declarations

- `Papers.arxiv_2208_11357.theorem3_tight`:
  `IN^6 / (IN^2 + 2 * (√(1 + IN^4 / 16) + 1)) ≤ 64 * (2 - SP)`.
- `Papers.arxiv_2208_11357.theorem3`: `IN^6 / (IN^2 + 8) ≤ 64 * (2 - SP)`.
- `Papers.arxiv_2208_11357.theorem_B`: `SP = 2 → IN = 0`.
- `Papers.arxiv_2208_11357.corollary_IN_le`: `IN ≤ 2 * 3^(1/3) * (2 - SP)^(1/6)`.
- `Papers.arxiv_2208_11357.cantorBaseK_disjoint`, `Papers.arxiv_2208_11357.cantorBaseK_sp_eq`,
  `Papers.arxiv_2208_11357.cantorBaseK_in_eq`: disjointness and exact `SP`, `IN` values for
  base-`k` Cantor sets (`k ≥ 2`).

## Source correspondence

Formalizes the main quantitative `IN`–`SP` inequality, the Erdős–Freud boundary theorem and
sixth-root corollary, and the base-`k` Cantor example of Fang and Sándor (`arXiv:2208.11357v1`).

## Formalization Notes

None in the formalized theorem statements; `corollary_IN_le` follows directly from `theorem3_tight`
and `Set.AreDisjointDiffSets.erdosFreudIN_le_sqrt_two` without using the remark
`choose (A(x)) 2 + choose (B(x)) 2 ≤ x`.
-/

@[expose] public section

namespace Papers.arxiv_2208_11357

/-! ### 1. Block-packing estimates and quantitative `IN`–`SP` bounds -/

section QuantitativeBounds

private lemma finite_realCount_Iic (A : Set ℕ) (v : ℝ) :
    {a : ℕ | a ∈ A ∧ (a : ℝ) ≤ v}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt v
  exact (Set.finite_Iic N).subset fun _ ⟨_, hav⟩ ↦ by exact_mod_cast (lt_of_le_of_lt hav hN).le

private lemma finite_realCount_Ioc (A : Set ℕ) (u v : ℝ) :
    {a : ℕ | a ∈ A ∧ u < (a : ℝ) ∧ (a : ℝ) ≤ v}.Finite :=
  (finite_realCount_Iic A v).subset fun _ ⟨ha, _, hav⟩ ↦ ⟨ha, hav⟩

private lemma realCount_split_real (S : Set ℕ) {u v : ℝ} (huv : u ≤ v) :
    (S.realCount v : ℝ) = (S.realCount u : ℝ) + ((S.realCount v - S.realCount u : ℕ) : ℝ) :=
  by exact_mod_cast (Nat.add_sub_of_le (S.realCount_mono huv)).symm

private lemma int_mem_Icc_floor_of_abs_le {z : ℤ} {x : ℝ}
    (hlo : -x ≤ (z : ℝ)) (hhi : (z : ℝ) ≤ x) :
    z ∈ Set.Icc (-(⌊x⌋₊ : ℤ)) (⌊x⌋₊ : ℤ) := by
  rw [Set.mem_Icc]
  rcases le_or_gt 0 z with hz | hz
  · have hnat : z.toNat ≤ ⌊x⌋₊ := Nat.le_floor (by
      have : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz
      linarith)
    have := Int.ofNat_le.mpr hnat; rw [Int.toNat_of_nonneg hz] at this; exact ⟨by omega, this⟩
  · have hneg : 0 ≤ -z := by omega
    have hnat : (-z).toNat ≤ ⌊x⌋₊ := Nat.le_floor (by
      have : ((-z).toNat : ℝ) = (-z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hneg
      linarith)
    have := Int.ofNat_le.mpr hnat; rw [Int.toNat_of_nonneg hneg] at this; exact ⟨by omega, by omega⟩

private def realBlock (S : Set ℕ) (lo hi : ℝ) : Set ℕ :=
  {n : ℕ | n ∈ S ∧ lo < (n : ℝ) ∧ (n : ℝ) ≤ hi}

private lemma realBlock_neg_one_ncard (S : Set ℕ) (x : ℝ) :
    (realBlock S (-1) x).ncard = S.realCount x := by
  rw [Set.realCount_def]; congr 1; ext n; simp only [realBlock, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩,
    fun ⟨h1, h3⟩ ↦ ⟨h1, by linarith [Nat.cast_nonneg (α := ℝ) n], h3⟩⟩

private lemma realBlock_sub_ncard (S : Set ℕ) {u v : ℝ} (huv : u ≤ v) :
    (realBlock S u v).ncard = S.realCount v - S.realCount u :=
  (Set.realCount_sub_realCount_eq_ncard_Ioc S huv).symm

private lemma realBlock_pairwise_disjoint {A B : Set ℕ} {m : ℕ} (lA uA lB uB : Fin m → ℝ)
    (hsep : ∀ i j : Fin m, i ≠ j →
      uA i ≤ lA j ∨ uA j ≤ lA i ∨ uB i ≤ lB j ∨ uB j ≤ lB i) :
    Pairwise (Function.onFun Disjoint
      (fun i : Fin m ↦ realBlock A (lA i) (uA i) ×ˢ realBlock B (lB i) (uB i))) := by
  intro i j hij; rw [Function.onFun, Set.disjoint_left]
  rintro ⟨a, b⟩ ⟨⟨_, ha1l, ha1u⟩, ⟨_, hb1l, hb1u⟩⟩ ⟨⟨_, ha2l, ha2u⟩, ⟨_, hb2l, hb2u⟩⟩
  rcases hsep i j hij with h | h | h | h <;> linarith

private lemma sum_realBlock_diff_le {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {m : ℕ} (lA uA lB uB : Fin m → ℝ) {L R : ℤ} (hLR : L ≤ R)
    (hsep : ∀ i j : Fin m, i ≠ j →
      uA i ≤ lA j ∨ uA j ≤ lA i ∨ uB i ≤ lB j ∨ uB j ≤ lB i)
    (hdiff : ∀ i : Fin m, ∀ a ∈ realBlock A (lA i) (uA i), ∀ b ∈ realBlock B (lB i) (uB i),
      (a : ℤ) - b ∈ Set.Icc L R) :
    ∑ i : Fin m, ((realBlock A (lA i) (uA i)).ncard : ℤ) * (realBlock B (lB i) (uB i)).ncard ≤
      R - L + 1 :=
  hAB.sum_ncard_mul_ncard_le_of_diff_mem_Icc (s := Finset.univ)
    (S_A := fun i ↦ realBlock A (lA i) (uA i)) (S_B := fun i ↦ realBlock B (lB i) (uB i))
    (fun _ _ _ h ↦ h.1) (fun _ _ _ h ↦ h.1)
    (fun _ _ ↦ finite_realCount_Ioc _ _ _) (fun _ _ ↦ finite_realCount_Ioc _ _ _)
    (fun _ _ _ _ hij ↦ realBlock_pairwise_disjoint lA uA lB uB hsep hij) hLR (fun i _ ↦ hdiff i)

private lemma sum_realBlock_add_le {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {m : ℕ} (lA uA lB uB : Fin m → ℝ) {L R : ℕ} (hLR : L ≤ R)
    (hsep : ∀ i j : Fin m, i ≠ j →
      uA i ≤ lA j ∨ uA j ≤ lA i ∨ uB i ≤ lB j ∨ uB j ≤ lB i)
    (hadd : ∀ i : Fin m, ∀ a ∈ realBlock A (lA i) (uA i), ∀ b ∈ realBlock B (lB i) (uB i),
      a + b ∈ Set.Icc L R) :
    ∑ i : Fin m, (realBlock A (lA i) (uA i)).ncard * (realBlock B (lB i) (uB i)).ncard ≤
      R - L + 1 :=
  hAB.sum_ncard_mul_ncard_le_of_sum_mem_Icc (s := Finset.univ)
    (S_A := fun i ↦ realBlock A (lA i) (uA i)) (S_B := fun i ↦ realBlock B (lB i) (uB i))
    (fun _ _ _ h ↦ h.1) (fun _ _ _ h ↦ h.1)
    (fun _ _ ↦ finite_realCount_Ioc _ _ _) (fun _ _ ↦ finite_realCount_Ioc _ _ _)
    (fun _ _ _ _ hij ↦ realBlock_pairwise_disjoint lA uA lB uB hsep hij) hLR (fun i _ ↦ hadd i)

private lemma realCount_diff_block_bound {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {d x : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hx : 0 ≤ x) :
    ((A.realCount x : ℝ) * B.realCount x +
        ((A.realCount (2 * x) - A.realCount x : ℕ) : ℝ) *
          ((B.realCount (2 * x) - B.realCount x : ℕ) : ℝ) +
        ((A.realCount x - A.realCount (d * x) : ℕ) : ℝ) *
          ((B.realCount ((1 + d) * x) - B.realCount x : ℕ) : ℝ) +
        ((A.realCount ((1 + d) * x) - A.realCount x : ℕ) : ℝ) *
          ((B.realCount x - B.realCount (d * x) : ℕ) : ℝ)) ≤ 2 * x + 1 := by
  have hdx : d * x ≤ x := mul_le_of_le_one_left hx hd1
  have h1x : x ≤ (1 + d) * x := le_mul_of_one_le_left hx (by linarith)
  have h2x : x ≤ 2 * x := by linarith
  let lA : Fin 4 → ℝ := fun i ↦ match i with
    | ⟨0, _⟩ => -1 | ⟨1, _⟩ => x | ⟨2, _⟩ => d * x | ⟨3, _⟩ => x
  let uA : Fin 4 → ℝ := fun i ↦ match i with
    | ⟨0, _⟩ => x | ⟨1, _⟩ => 2 * x | ⟨2, _⟩ => x | ⟨3, _⟩ => (1 + d) * x
  let lB : Fin 4 → ℝ := fun i ↦ match i with
    | ⟨0, _⟩ => -1 | ⟨1, _⟩ => x | ⟨2, _⟩ => x | ⟨3, _⟩ => d * x
  let uB : Fin 4 → ℝ := fun i ↦ match i with
    | ⟨0, _⟩ => x | ⟨1, _⟩ => 2 * x | ⟨2, _⟩ => (1 + d) * x | ⟨3, _⟩ => x
  have hsum := sum_realBlock_diff_le hAB lA uA lB uB (by omega : -(⌊x⌋₊ : ℤ) ≤ (⌊x⌋₊ : ℤ))
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> dsimp [lA, uA, lB, uB] <;>
        first | exact absurd rfl hij | exact Or.inl le_rfl | exact Or.inr (Or.inl le_rfl) |
          exact Or.inr (Or.inr (Or.inl le_rfl)) | exact Or.inr (Or.inr (Or.inr le_rfl)))
    (fun i a ha b hb ↦ int_mem_Icc_floor_of_abs_le
      (by fin_cases i <;> dsimp only [lA, uA, lB, uB, realBlock, Set.mem_ofPred_eq] at ha hb <;>
          (have := Nat.cast_nonneg (α := ℝ) a; push_cast; linarith))
      (by fin_cases i <;> dsimp only [lA, uA, lB, uB, realBlock, Set.mem_ofPred_eq] at ha hb <;>
          (have := Nat.cast_nonneg (α := ℝ) b; push_cast; linarith)))
  have hsumR : (∑ i : Fin 4, ((realBlock A (lA i) (uA i)).ncard *
      (realBlock B (lB i) (uB i)).ncard : ℝ)) ≤ 2 * (⌊x⌋₊ : ℝ) + 1 := by
    have hZ : (∑ i : Fin 4, ((realBlock A (lA i) (uA i)).ncard : ℤ) *
        (realBlock B (lB i) (uB i)).ncard) ≤ 2 * (⌊x⌋₊ : ℤ) + 1 := by linarith
    exact_mod_cast hZ
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  rw [Fin.sum_univ_four] at hsumR
  dsimp only [lA, uA, lB, uB] at hsumR
  rw [realBlock_neg_one_ncard, realBlock_neg_one_ncard, realBlock_sub_ncard A h2x,
    realBlock_sub_ncard B h2x, realBlock_sub_ncard A hdx, realBlock_sub_ncard B h1x,
    realBlock_sub_ncard A h1x, realBlock_sub_ncard B hdx] at hsumR
  linarith

private lemma realCount_cross_sum_bound {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℝ} (hx : 1 ≤ x) :
    ((A.realCount x : ℝ) * ((B.realCount (2 * x) - B.realCount x : ℕ) : ℝ) +
        ((A.realCount (2 * x) - A.realCount x : ℕ) : ℝ) * B.realCount x) ≤ 2 * x + 1 := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx; have h2x : x ≤ 2 * x := by linarith
  let lA : Fin 2 → ℝ := fun i ↦ match i with | ⟨0, _⟩ => -1 | ⟨1, _⟩ => x
  let uA : Fin 2 → ℝ := fun i ↦ match i with | ⟨0, _⟩ => x | ⟨1, _⟩ => 2 * x
  let lB : Fin 2 → ℝ := fun i ↦ match i with | ⟨0, _⟩ => x | ⟨1, _⟩ => -1
  let uB : Fin 2 → ℝ := fun i ↦ match i with | ⟨0, _⟩ => 2 * x | ⟨1, _⟩ => x
  have hLR : ⌊x⌋₊ + 1 ≤ ⌊3 * x⌋₊ := Nat.le_floor (by
    have : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0; push_cast; linarith)
  have hsum := sum_realBlock_add_le hAB lA uA lB uB hLR
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> dsimp [lA, uA, lB, uB] <;>
        first | exact absurd rfl hij | exact Or.inl le_rfl | exact Or.inr (Or.inl le_rfl))
    (fun i a ha b hb ↦ by
      rw [Set.mem_Icc]
      have hgt : x < ((a + b : ℕ) : ℝ) := by
        fin_cases i <;> dsimp only [lA, uA, lB, uB, realBlock, Set.mem_ofPred_eq] at ha hb
        · have := Nat.cast_nonneg (α := ℝ) a; push_cast; linarith
        · have := Nat.cast_nonneg (α := ℝ) b; push_cast; linarith
      refine ⟨?_, Nat.le_floor (by
        fin_cases i <;> dsimp only [lA, uA, lB, uB, realBlock, Set.mem_ofPred_eq] at ha hb <;>
          push_cast <;> linarith)⟩
      by_contra hlt
      linarith [(Nat.cast_le.mpr (by omega : a + b ≤ ⌊x⌋₊)).trans (Nat.floor_le hx0)])
  have hsumR : (∑ i : Fin 2, ((realBlock A (lA i) (uA i)).ncard *
      (realBlock B (lB i) (uB i)).ncard : ℝ)) ≤ (⌊3 * x⌋₊ : ℝ) - (⌊x⌋₊ : ℝ) := by
    have hr : (∑ i : Fin 2, ((realBlock A (lA i) (uA i)).ncard *
        (realBlock B (lB i) (uB i)).ncard : ℝ)) + ((⌊x⌋₊ : ℝ) + 1) ≤ (⌊3 * x⌋₊ : ℝ) + 1 := by
      exact_mod_cast (by omega : (∑ i : Fin 2, (realBlock A (lA i) (uA i)).ncard *
        (realBlock B (lB i) (uB i)).ncard) + (⌊x⌋₊ + 1) ≤ ⌊3 * x⌋₊ + 1)
    linarith
  have hfl3 : (⌊3 * x⌋₊ : ℝ) ≤ 3 * x := Nat.floor_le (by linarith)
  have hfl1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  rw [Fin.sum_univ_two] at hsumR; dsimp only [lA, uA, lB, uB] at hsumR
  rw [realBlock_neg_one_ncard, realBlock_sub_ncard B h2x,
    realBlock_sub_ncard A h2x, realBlock_neg_one_ncard] at hsumR
  linarith

private lemma realCount_three_quad_sum_bound {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℝ} (hx : 0 ≤ x) :
    ((A.realCount x : ℝ) * B.realCount x +
        (A.realCount x : ℝ) * ((B.realCount (2 * x) - B.realCount x : ℕ) : ℝ) +
        ((A.realCount (2 * x) - A.realCount x : ℕ) : ℝ) * B.realCount x) ≤ 3 * x + 1 := by
  have h2x : x ≤ 2 * x := by linarith
  let lA : Fin 3 → ℝ := fun i ↦ match i with | ⟨0, _⟩ => -1 | ⟨1, _⟩ => -1 | ⟨2, _⟩ => x
  let uA : Fin 3 → ℝ := fun i ↦ match i with | ⟨0, _⟩ => x | ⟨1, _⟩ => x | ⟨2, _⟩ => 2 * x
  let lB : Fin 3 → ℝ := fun i ↦ match i with | ⟨0, _⟩ => -1 | ⟨1, _⟩ => x | ⟨2, _⟩ => -1
  let uB : Fin 3 → ℝ := fun i ↦ match i with | ⟨0, _⟩ => x | ⟨1, _⟩ => 2 * x | ⟨2, _⟩ => x
  have hsum := sum_realBlock_add_le hAB lA uA lB uB (Nat.zero_le ⌊3 * x⌋₊)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> dsimp [lA, uA, lB, uB] <;>
        first | exact absurd rfl hij | exact Or.inl le_rfl | exact Or.inr (Or.inl le_rfl) |
          exact Or.inr (Or.inr (Or.inl le_rfl)) | exact Or.inr (Or.inr (Or.inr le_rfl)))
    (fun i a ha b hb ↦ by
      rw [Set.mem_Icc]; refine ⟨Nat.zero_le _, Nat.le_floor ?_⟩
      fin_cases i <;> dsimp only [lA, uA, lB, uB, realBlock, Set.mem_ofPred_eq] at ha hb <;>
        push_cast <;> linarith)
  have hsumR : (∑ i : Fin 3, ((realBlock A (lA i) (uA i)).ncard *
      (realBlock B (lB i) (uB i)).ncard : ℝ)) ≤ (⌊3 * x⌋₊ : ℝ) + 1 := by
    exact_mod_cast (by omega : ∑ i : Fin 3, (realBlock A (lA i) (uA i)).ncard *
      (realBlock B (lB i) (uB i)).ncard ≤ ⌊3 * x⌋₊ + 1)
  have hfl3 : (⌊3 * x⌋₊ : ℝ) ≤ 3 * x := Nat.floor_le (by linarith)
  rw [Fin.sum_univ_three] at hsumR; dsimp only [lA, uA, lB, uB] at hsumR
  rw [realBlock_neg_one_ncard, realBlock_neg_one_ncard, realBlock_sub_ncard B h2x,
    realBlock_sub_ncard A h2x] at hsumR
  linarith

private lemma realCount_one_add_mul_lower {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {d x : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hx : 1 ≤ x) :
    (A.realCount (2 * x) : ℝ) * B.realCount (2 * x) - (3 - d) * x - 1 ≤
      (A.realCount ((1 + d) * x) : ℝ) * B.realCount ((1 + d) * x) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have h12 : (1 + d) * x ≤ 2 * x := mul_le_mul_of_nonneg_right (by linarith) hx0
  let y : ℝ := (1 + d) * x
  let lA : Fin 3 → ℝ := fun i ↦ match i with | ⟨0, _⟩ => -1 | ⟨1, _⟩ => y | ⟨2, _⟩ => y
  let uA : Fin 3 → ℝ := fun i ↦ match i with | ⟨0, _⟩ => y | ⟨1, _⟩ => 2 * x | ⟨2, _⟩ => 2 * x
  let lB : Fin 3 → ℝ := fun i ↦ match i with | ⟨0, _⟩ => y | ⟨1, _⟩ => -1 | ⟨2, _⟩ => y
  let uB : Fin 3 → ℝ := fun i ↦ match i with | ⟨0, _⟩ => 2 * x | ⟨1, _⟩ => y | ⟨2, _⟩ => 2 * x
  have hy0 : 0 ≤ y := mul_nonneg (by linarith) hx0
  have hLR : ⌊y⌋₊ + 1 ≤ ⌊4 * x⌋₊ := Nat.le_floor (by
    have : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0; have : y ≤ 2 * x := h12; push_cast; linarith)
  have hsum := sum_realBlock_add_le hAB lA uA lB uB hLR
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> dsimp [lA, uA, lB, uB] <;>
        first | exact absurd rfl hij | exact Or.inl le_rfl | exact Or.inr (Or.inl le_rfl) |
          exact Or.inr (Or.inr (Or.inl le_rfl)) | exact Or.inr (Or.inr (Or.inr le_rfl)))
    (fun i a ha b hb ↦ by
      rw [Set.mem_Icc]
      have hgt : y < ((a + b : ℕ) : ℝ) := by
        fin_cases i <;> dsimp only [lA, uA, lB, uB, realBlock, Set.mem_ofPred_eq] at ha hb
        · have := Nat.cast_nonneg (α := ℝ) a; push_cast; linarith
        · have := Nat.cast_nonneg (α := ℝ) b; push_cast; linarith
        · push_cast; linarith
      refine ⟨?_, Nat.le_floor (by
        fin_cases i <;> dsimp only [lA, uA, lB, uB, realBlock, Set.mem_ofPred_eq] at ha hb <;>
          push_cast <;> linarith)⟩
      by_contra hlt
      linarith [(Nat.cast_le.mpr (by omega : a + b ≤ ⌊y⌋₊)).trans (Nat.floor_le hy0)])
  have hsumR : (∑ i : Fin 3, ((realBlock A (lA i) (uA i)).ncard *
      (realBlock B (lB i) (uB i)).ncard : ℝ)) ≤ (⌊4 * x⌋₊ : ℝ) - (⌊y⌋₊ : ℝ) := by
    have hr : (∑ i : Fin 3, ((realBlock A (lA i) (uA i)).ncard *
        (realBlock B (lB i) (uB i)).ncard : ℝ)) + ((⌊y⌋₊ : ℝ) + 1) ≤ (⌊4 * x⌋₊ : ℝ) + 1 := by
      exact_mod_cast (by omega : (∑ i : Fin 3, (realBlock A (lA i) (uA i)).ncard *
        (realBlock B (lB i) (uB i)).ncard) + (⌊y⌋₊ + 1) ≤ ⌊4 * x⌋₊ + 1)
    linarith
  have hfl4 : (⌊4 * x⌋₊ : ℝ) ≤ 4 * x := Nat.floor_le (by linarith)
  have hfly : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  rw [Fin.sum_univ_three] at hsumR; dsimp only [lA, uA, lB, uB] at hsumR
  rw [realBlock_neg_one_ncard, realBlock_sub_ncard B h12,
    realBlock_sub_ncard A h12, realBlock_neg_one_ncard] at hsumR
  have hsplit : (A.realCount (2 * x) : ℝ) * B.realCount (2 * x) =
      (A.realCount y : ℝ) * B.realCount y +
        ((A.realCount y : ℝ) * ((B.realCount (2 * x) - B.realCount y : ℕ) : ℝ) +
          ((A.realCount (2 * x) - A.realCount y : ℕ) : ℝ) * B.realCount y +
          ((A.realCount (2 * x) - A.realCount y : ℕ) : ℝ) *
            ((B.realCount (2 * x) - B.realCount y : ℕ) : ℝ)) := by
    rw [realCount_split_real A h12, realCount_split_real B h12]; ring
  dsimp only [y] at hsplit hsumR hfly; linarith

private lemma realCount_annulus_lower (S : Set ℕ) {c K x : ℝ} (hc0 : 0 < c) (hK : 0 < K)
    (hx0 : 0 ≤ x) (hd1 : c ^ 4 / (4 * K ^ 2) ≤ 1)
    (hlo : c * Real.sqrt x ≤ S.realCount x)
    (hup : (S.realCount (c ^ 4 / (4 * K ^ 2) * x) : ℝ) ≤
      K / c * Real.sqrt (c ^ 4 / (4 * K ^ 2) * x)) :
    c / 2 * Real.sqrt x ≤ ((S.realCount x - S.realCount (c ^ 4 / (4 * K ^ 2) * x) : ℕ) : ℝ) := by
  set d := c ^ 4 / (4 * K ^ 2); have hd0 : 0 < d := by positivity
  rw [Nat.cast_sub (S.realCount_mono (mul_le_of_le_one_left hx0 hd1))]
  have hsq_d : Real.sqrt d = c ^ 2 / (2 * K) := by
    rw [show d = (c ^ 2 / (2 * K)) ^ 2 by dsimp only [d]; ring]; exact Real.sqrt_sq (by positivity)
  have heq : c / 2 * Real.sqrt x = c * Real.sqrt x - K / c * Real.sqrt (d * x) := by
    rw [Real.sqrt_mul hd0.le x, hsq_d]; field_simp; ring
  linarith

private lemma core_ineq_at_x {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {c K ε x Y₂ : ℝ} (hc0 : 0 < c) (hc_le : c ≤ Real.sqrt 2) (hK : 2 < K)
    (hlow : ∀ y ≥ Y₂, c * Real.sqrt y ≤ A.realCount y ∧ c * Real.sqrt y ≤ B.realCount y)
    (hup : ∀ y ≥ Y₂, (A.realCount y : ℝ) ≤ K / c * Real.sqrt y ∧
      (B.realCount y : ℝ) ≤ K / c * Real.sqrt y)
    (hx_lo : max 1 (Y₂ / (c ^ 4 / (4 * K ^ 2))) ≤ x)
    (hprod : (2 * Set.erdosFreudSP A B - ε) * x ≤
      (A.realCount (2 * x) : ℝ) * B.realCount (2 * x)) :
    let d := c ^ 4 / (4 * K ^ 2)
    d ≤ 4 * (1 + K * (Real.sqrt (1 + d) + 1) / c ^ 2) * (2 - Set.erdosFreudSP A B) +
      (2 + 2 * K * (Real.sqrt (1 + d) + 1) / c ^ 2) * ε +
      (3 + 4 * K * (Real.sqrt (1 + d) + 1) / c ^ 2) / x := by
  set d := c ^ 4 / (4 * K ^ 2); set sp := Set.erdosFreudSP A B
  have hd0 : 0 < d := by positivity
  have hc4 : c ^ 4 ≤ 4 := by
    have hsq : c ^ 2 ≤ 2 :=
      (pow_le_pow_left₀ hc0.le hc_le 2).trans_eq (Real.sq_sqrt (by norm_num))
    nlinarith
  have hd1 : d ≤ 1 := (div_le_div₀ (by positivity) hc4 (by norm_num)
    (by nlinarith : 16 ≤ 4 * K ^ 2)).trans (by norm_num)
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx_lo
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hdx_ge : Y₂ ≤ d * x := by
    have := (le_max_right 1 (Y₂ / d)).trans hx_lo; rwa [div_le_iff₀ hd0, mul_comm] at this
  have hx_ge : Y₂ ≤ x := hdx_ge.trans (mul_le_of_le_one_left hx0.le hd1)
  have h1dx_ge : Y₂ ≤ (1 + d) * x := hx_ge.trans (le_mul_of_one_le_left hx0.le (by linarith))
  have hdiff := realCount_diff_block_bound hAB hd0.le hd1 hx0.le
  have hcross := realCount_cross_sum_bound hAB hx1
  have h3q := realCount_three_quad_sum_bound hAB hx0.le
  have h1d := realCount_one_add_mul_lower hAB hd0.le hd1 hx1
  have hprod_split : (A.realCount (2 * x) : ℝ) * B.realCount (2 * x) =
      (A.realCount x : ℝ) * B.realCount x +
        ((A.realCount (2 * x) - A.realCount x : ℕ) : ℝ) *
          ((B.realCount (2 * x) - B.realCount x : ℕ) : ℝ) +
        ((A.realCount x : ℝ) * ((B.realCount (2 * x) - B.realCount x : ℕ) : ℝ) +
          ((A.realCount (2 * x) - A.realCount x : ℕ) : ℝ) * B.realCount x) := by
    rw [realCount_split_real A (by linarith : x ≤ 2 * x),
      realCount_split_real B (by linarith : x ≤ 2 * x)]; ring
  set A1 : ℝ := (A.realCount x : ℝ); set B1 : ℝ := (B.realCount x : ℝ)
  set Ap : ℝ := ((A.realCount x - A.realCount (d * x) : ℕ) : ℝ)
  set Bp : ℝ := ((B.realCount x - B.realCount (d * x) : ℕ) : ℝ)
  set As : ℝ := ((A.realCount ((1 + d) * x) - A.realCount x : ℕ) : ℝ)
  set Bs : ℝ := ((B.realCount ((1 + d) * x) - B.realCount x : ℕ) : ℝ)
  have hdiff_star : Ap * Bs + As * Bp ≤ (4 - 2 * sp + ε) * x + 2 := by linarith
  have hA1B1_ub : A1 * B1 ≤ (5 - 2 * sp + ε) * x + 2 := by
    linarith [show 0 ≤ Ap * Bs + As * Bp by positivity]
  have hA_eq1d : (A.realCount ((1 + d) * x) : ℝ) = A1 + As :=
    realCount_split_real A (le_mul_of_one_le_left hx0.le (by linarith))
  have hB_eq1d : (B.realCount ((1 + d) * x) : ℝ) = B1 + Bs :=
    realCount_split_real B (le_mul_of_one_le_left hx0.le (by linarith))
  have hinc_lb : (4 * sp + d - 8 - 2 * ε) * x - 3 ≤ A1 * Bs + As * B1 + As * Bs := by
    have : A1 * Bs + As * B1 + As * Bs =
        (A.realCount ((1 + d) * x) : ℝ) * B.realCount ((1 + d) * x) - A1 * B1 := by
      rw [hA_eq1d, hB_eq1d]; ring
    linarith
  have hAp_lb := realCount_annulus_lower A hc0 (by linarith) hx0.le hd1 (hlow x hx_ge).1
    (hup (d * x) hdx_ge).1
  have hBp_lb := realCount_annulus_lower B hc0 (by linarith) hx0.le hd1 (hlow x hx_ge).2
    (hup (d * x) hdx_ge).2
  have hAs_nn : 0 ≤ As := Nat.cast_nonneg _; have hBs_nn : 0 ≤ Bs := Nat.cast_nonneg _
  have hsum_star_bd : c / 2 * Real.sqrt x * (As + Bs) ≤ (4 - 2 * sp + ε) * x + 2 :=
    (calc c / 2 * Real.sqrt x * (As + Bs)
        = (c / 2 * Real.sqrt x) * Bs + As * (c / 2 * Real.sqrt x) := by ring
      _ ≤ Ap * Bs + As * Bp := add_le_add (mul_le_mul_of_nonneg_right hAp_lb hBs_nn)
          (mul_le_mul_of_nonneg_left hBp_lb hAs_nn)).trans hdiff_star
  set M := max As Bs
  have hM_le : M ≤ (2 * (4 - 2 * sp + ε) / c) * Real.sqrt x + 4 / (c * Real.sqrt x) := by
    have hdiv := (le_div_iff₀' (by positivity : 0 < c / 2 * Real.sqrt x)).mpr hsum_star_bd
    have hsq_pos : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
    have heq : ((4 - 2 * sp + ε) * x + 2) / (c / 2 * Real.sqrt x) =
        (2 * (4 - 2 * sp + ε) / c) * Real.sqrt x + 4 / (c * Real.sqrt x) := by
      field_simp; rw [Real.sq_sqrt hx0.le]; ring
    exact (max_le (le_add_of_nonneg_right hBs_nn)
      (le_add_of_nonneg_left hAs_nn)).trans (hdiv.trans_eq heq)
  have hAB_sum_ub : (A.realCount ((1 + d) * x) : ℝ) + B1 ≤
      K / c * (Real.sqrt (1 + d) + 1) * Real.sqrt x := by
    have h1 := (hup ((1 + d) * x) h1dx_ge).1; have h2 := (hup x hx_ge).2
    rw [Real.sqrt_mul (by linarith) x] at h1; dsimp only [B1]; linarith
  have hinc_ub : A1 * Bs + As * B1 + As * Bs ≤
      M * (K / c * (Real.sqrt (1 + d) + 1) * Real.sqrt x) :=
    (calc A1 * Bs + As * B1 + As * Bs
        = (A.realCount ((1 + d) * x) : ℝ) * Bs + As * B1 := by rw [hA_eq1d]; ring
      _ ≤ (A.realCount ((1 + d) * x) : ℝ) * M + M * B1 :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
      _ = M * ((A.realCount ((1 + d) * x) : ℝ) + B1) := by ring).trans
      (mul_le_mul_of_nonneg_left hAB_sum_ub (le_trans hAs_nn (le_max_left _ _)))
  have hcomb : (4 * sp + d - 8 - 2 * ε) * x - 3 ≤
      (2 * K * (Real.sqrt (1 + d) + 1) * (4 - 2 * sp + ε) / c ^ 2) * x +
        4 * K * (Real.sqrt (1 + d) + 1) / c ^ 2 := by
    have hprod_le := mul_le_mul_of_nonneg_right hM_le
      (by positivity : 0 ≤ K / c * (Real.sqrt (1 + d) + 1) * Real.sqrt x)
    have hsq_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
    have heq : ((2 * (4 - 2 * sp + ε) / c) * Real.sqrt x + 4 / (c * Real.sqrt x)) *
          (K / c * (Real.sqrt (1 + d) + 1) * Real.sqrt x) =
        (2 * K * (Real.sqrt (1 + d) + 1) * (4 - 2 * sp + ε) / c ^ 2) * x +
          4 * K * (Real.sqrt (1 + d) + 1) / c ^ 2 := by field_simp; rw [Real.sq_sqrt hx0.le]
    exact hinc_lb.trans (hinc_ub.trans (hprod_le.trans_eq heq))
  have hdivx := div_le_div_of_nonneg_right hcomb hx0.le; have hx_ne : x ≠ 0 := hx0.ne'
  rw [show ((4 * sp + d - 8 - 2 * ε) * x - 3) / x = 4 * sp + d - 8 - 2 * ε - 3 / x by field_simp,
    show ((2 * K * (Real.sqrt (1 + d) + 1) * (4 - 2 * sp + ε) / c ^ 2) * x +
        4 * K * (Real.sqrt (1 + d) + 1) / c ^ 2) / x =
      4 * K * (Real.sqrt (1 + d) + 1) / c ^ 2 * (2 - sp) +
        (2 * K * (Real.sqrt (1 + d) + 1) / c ^ 2) * ε +
        (4 * K * (Real.sqrt (1 + d) + 1) / c ^ 2) / x by field_simp; ring] at hdivx
  linarith [show 4 * (1 + K * (Real.sqrt (1 + d) + 1) / c ^ 2) * (2 - sp) =
      4 * (2 - sp) + 4 * K * (Real.sqrt (1 + d) + 1) / c ^ 2 * (2 - sp) by ring,
    show (2 + 2 * K * (Real.sqrt (1 + d) + 1) / c ^ 2) * ε =
      2 * ε + 2 * K * (Real.sqrt (1 + d) + 1) / c ^ 2 * ε by ring,
    show (3 + 4 * K * (Real.sqrt (1 + d) + 1) / c ^ 2) / x =
      3 / x + 4 * K * (Real.sqrt (1 + d) + 1) / c ^ 2 / x by ring]

private lemma parameter_ineq {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {c K : ℝ} (hc0 : 0 < c) (hc_lt : c < Set.erdosFreudIN A B) (hK : 2 < K) :
    let d := c ^ 4 / (4 * K ^ 2)
    d ≤ 4 * (1 + K * (Real.sqrt (1 + d) + 1) / c ^ 2) * (2 - Set.erdosFreudSP A B) := by
  set d := c ^ 4 / (4 * K ^ 2); set sp := Set.erdosFreudSP A B
  have hc_le : c ≤ Real.sqrt 2 := hc_lt.le.trans hAB.erdosFreudIN_le_sqrt_two
  obtain ⟨Y₁, hY₁⟩ := Filter.eventually_atTop.mp
    (Filter.eventually_lt_of_lt_liminf hc_lt hAB.isBoundedUnder_min_div_sqrt.2)
  let Y₂ : ℝ := max (max Y₁ 1) (1 / (K - 2))
  have hY₂_ge1 : 1 ≤ Y₂ := (le_max_right Y₁ 1).trans (le_max_left _ _)
  have hlow : ∀ y ≥ Y₂, c * Real.sqrt y ≤ A.realCount y ∧ c * Real.sqrt y ≤ B.realCount y := by
    intro y hy
    have hmin := ((lt_div_iff₀ (Real.sqrt_pos.mpr
      (lt_of_lt_of_le zero_lt_one (hY₂_ge1.trans hy)))).mp
      (hY₁ y (((le_max_left Y₁ 1).trans (le_max_left _ _)).trans hy))).le
    exact ⟨hmin.trans (by exact_mod_cast min_le_left _ _),
      hmin.trans (by exact_mod_cast min_le_right _ _)⟩
  have hup : ∀ y ≥ Y₂, (A.realCount y : ℝ) ≤ K / c * Real.sqrt y ∧
      (B.realCount y : ℝ) ≤ K / c * Real.sqrt y := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one (hY₂_ge1.trans hy)
    have hsqrt_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
    have hprod := hAB.realCount_mul_realCount_le hy0.le
    obtain ⟨hA_lo, hB_lo⟩ := hlow y hy
    have hKc : 2 * y + 1 ≤ K * y := by
      have := (div_le_iff₀ (sub_pos.mpr hK)).mp ((le_max_right _ _).trans hy); rw [mul_comm] at this
      linarith
    have hdiv_eq : K * y / (c * Real.sqrt y) = K / c * Real.sqrt y := by
      have hsq_ne : Real.sqrt y ≠ 0 := hsqrt_pos.ne'; field_simp; rw [Real.sq_sqrt hy0.le]
    exact ⟨((le_div_iff₀ (mul_pos hc0 hsqrt_pos)).mpr
        ((mul_le_mul_of_nonneg_left hB_lo (Nat.cast_nonneg _)).trans
          (hprod.trans hKc))).trans_eq hdiv_eq,
      ((le_div_iff₀ (mul_pos hc0 hsqrt_pos)).mpr (by
        linarith [(mul_le_mul_of_nonneg_right hA_lo (Nat.cast_nonneg _)).trans
          (hprod.trans hKc)])).trans_eq hdiv_eq⟩
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set M₁ : ℝ := 2 + 2 * K * (Real.sqrt (1 + d) + 1) / c ^ 2
  set M₂ : ℝ := 3 + 4 * K * (Real.sqrt (1 + d) + 1) / c ^ 2
  have hM₁_pos : 0 < M₁ := by positivity
  have hM₂_pos : 0 < M₂ := by positivity
  let ε : ℝ := δ / (2 * M₁)
  have hfreq := Filter.frequently_lt_of_lt_limsup hAB.isCoboundedUnder_prod_div.1
    (by linarith [show 0 < ε by positivity] : sp - ε / 2 < sp)
  let Z₀ : ℝ := max (2 * max 1 (Y₂ / d)) (4 * M₂ / δ)
  have hZ₀_pos : 0 < Z₀ := lt_of_lt_of_le (by norm_num)
    ((le_mul_of_one_le_right (by norm_num) (le_max_left 1 (Y₂ / d))).trans (le_max_left _ _))
  obtain ⟨z, hz_bd, hz_ge⟩ := (hfreq.and_eventually (Filter.eventually_ge_atTop Z₀)).exists
  have hz_pos : 0 < z := lt_of_lt_of_le hZ₀_pos hz_ge
  let x : ℝ := z / 2
  have hx_lo : max 1 (Y₂ / d) ≤ x := by
    have hz1 := (le_max_left _ _).trans hz_ge; dsimp only [x]; linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hx_lo
  have hprod : (2 * sp - ε) * x ≤ (A.realCount (2 * x) : ℝ) * B.realCount (2 * x) := by
    rw [show 2 * x = z by dsimp only [x]; ring]; dsimp only [x]
    linarith [((lt_div_iff₀ hz_pos).mp hz_bd).le,
      show (2 * sp - ε) * (z / 2) = (sp - ε / 2) * z by ring]
  have hineq := core_ineq_at_x hAB hc0 hc_le hK hlow hup hx_lo hprod
  have hM₁_eq : M₁ * ε = δ / 2 := by dsimp only [ε]; field_simp
  have hM₂_le : M₂ / x ≤ δ / 2 := by
    have hz2 : 4 * M₂ / δ ≤ z := (le_max_right _ _).trans hz_ge
    have hx_ge : 2 * M₂ / δ ≤ x := by
      have : 2 * M₂ / δ = (4 * M₂ / δ) / 2 := by ring
      dsimp only [x]; linarith
    rw [div_le_iff₀ hx_pos]; linarith [(div_le_iff₀ hδ).mp hx_ge]
  dsimp only at hineq; have hadd : M₁ * ε + M₂ / x ≤ δ := by linarith
  dsimp only [M₁, M₂, sp] at hM₁_eq hM₂_le hadd; linarith

/-- Tight quantitative relation between the Erdős–Freud lower and upper growth functionals for
disjoint difference sets `A, B ⊆ ℕ`. -/
theorem theorem3_tight {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B) :
    Set.erdosFreudIN A B ^ 6 /
      (Set.erdosFreudIN A B ^ 2 +
        2 * (Real.sqrt (1 + Set.erdosFreudIN A B ^ 4 / 16) + 1)) ≤
      64 * (2 - Set.erdosFreudSP A B) := by
  set in_ := Set.erdosFreudIN A B; set sp := Set.erdosFreudSP A B
  have hin_nn : 0 ≤ in_ := hAB.erdosFreudIN_nonneg
  have hsp_le : sp ≤ 2 := hAB.erdosFreudSP_le_two
  rcases eq_or_lt_of_le hin_nn with hin0 | hin_pos
  · rw [← hin0]
    have hden_pos : 0 < (0 : ℝ) ^ 2 + 2 * (Real.sqrt (1 + (0 : ℝ) ^ 4 / 16) + 1) := by positivity
    rw [zero_pow (by decide : 6 ≠ 0), zero_div]; linarith
  · let c : ℕ → ℝ := fun n ↦ in_ * (1 - 1 / ((n : ℝ) + 2))
    let K : ℕ → ℝ := fun n ↦ 2 + 1 / ((n : ℝ) + 1)
    let f : ℕ → ℝ := fun n ↦
      c n ^ 4 / (4 * K n ^ 2) -
        4 * (1 + K n * (Real.sqrt (1 + c n ^ 4 / (4 * K n ^ 2)) + 1) / c n ^ 2) * (2 - sp)
    have hf_le : ∀ n : ℕ, f n ≤ 0 := fun n ↦ by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hc0 : 0 < c n :=
        mul_pos hin_pos (sub_pos.mpr (by rw [div_lt_one (by linarith)]; linarith))
      have hc_lt : c n < in_ := mul_lt_of_lt_one_right hin_pos (sub_lt_self _ (by positivity))
      have hK : 2 < K n := by dsimp only [K]; rw [lt_add_iff_pos_right]; positivity
      have hpi := parameter_ineq hAB hc0 hc_lt hK
      dsimp only [f]; linarith
    have hc_lim : Filter.Tendsto c Filter.atTop (nhds in_) := by
      have hinv := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
      simpa [c] using (tendsto_const_nhds (x := in_)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
    have hK_lim : Filter.Tendsto K Filter.atTop (nhds 2) := by
      have hinv := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      simpa [K] using (tendsto_const_nhds (x := (2 : ℝ))).add hinv
    have hd_lim : Filter.Tendsto (fun n ↦ c n ^ 4 / (4 * K n ^ 2)) Filter.atTop
        (nhds (in_ ^ 4 / (4 * 2 ^ 2))) :=
      (hc_lim.pow 4).div ((tendsto_const_nhds (x := (4 : ℝ))).mul (hK_lim.pow 2)) (by norm_num)
    have hsqrt_lim := ((tendsto_const_nhds (x := (1 : ℝ))).add hd_lim).sqrt
    have hbr_lim := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((hK_lim.mul (hsqrt_lim.add (tendsto_const_nhds (x := (1 : ℝ))))).div (hc_lim.pow 2)
        (pow_ne_zero 2 hin_pos.ne'))
    have hlim_le : in_ ^ 4 / (4 * 2 ^ 2) -
        4 * (1 + 2 * (Real.sqrt (1 + in_ ^ 4 / (4 * 2 ^ 2)) + 1) / in_ ^ 2) * (2 - sp) ≤ 0 :=
      le_of_tendsto (hd_lim.sub (((tendsto_const_nhds (x := (4 : ℝ))).mul hbr_lim).mul
        (tendsto_const_nhds (x := 2 - sp)))) (Filter.Eventually.of_forall hf_le)
    rw [show (4 : ℝ) * 2 ^ 2 = 16 by norm_num] at hlim_le
    rw [div_le_iff₀ (by positivity : 0 < in_ ^ 2 + 2 * (Real.sqrt (1 + in_ ^ 4 / 16) + 1))]
    have hin2_ne : in_ ^ 2 ≠ 0 := pow_ne_zero 2 hin_pos.ne'
    have hmul2 := mul_le_mul_of_nonneg_right (by linarith : in_ ^ 4 / 16 ≤
      4 * (1 + 2 * (Real.sqrt (1 + in_ ^ 4 / 16) + 1) / in_ ^ 2) * (2 - sp)) (sq_nonneg in_)
    rw [show in_ ^ 4 / 16 * in_ ^ 2 = in_ ^ 6 / 16 by ring,
      show 4 * (1 + 2 * (Real.sqrt (1 + in_ ^ 4 / 16) + 1) / in_ ^ 2) * (2 - sp) * in_ ^ 2 =
        4 * (in_ ^ 2 + 2 * (Real.sqrt (1 + in_ ^ 4 / 16) + 1)) * (2 - sp) by field_simp] at hmul2
    linarith

/-- Quantitative inequality relating `Set.erdosFreudIN` and `Set.erdosFreudSP` for disjoint
difference sets: `IN^6 / (IN^2 + 8) ≤ 64 * (2 - SP)`. -/
theorem theorem3 {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B) :
    Set.erdosFreudIN A B ^ 6 / (Set.erdosFreudIN A B ^ 2 + 8) ≤
      64 * (2 - Set.erdosFreudSP A B) := by
  set in_ := Set.erdosFreudIN A B; have hin_nn := hAB.erdosFreudIN_nonneg
  have hin_sq : in_ ^ 2 ≤ 2 :=
    (pow_le_pow_left₀ hin_nn hAB.erdosFreudIN_le_sqrt_two 2).trans_eq (Real.sq_sqrt (by norm_num))
  have hsqrt_le : Real.sqrt (1 + in_ ^ 4 / 16) ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  exact (div_le_div_of_nonneg_left (pow_nonneg hin_nn 6) (by positivity)
    (by linarith)).trans (theorem3_tight hAB)

/-- If disjoint difference sets `A, B ⊆ ℕ` satisfy `Set.erdosFreudSP A B = 2`, then
`Set.erdosFreudIN A B = 0`. -/
theorem theorem_B {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    (hsp : Set.erdosFreudSP A B = 2) :
    Set.erdosFreudIN A B = 0 := by
  have h3 := theorem3 hAB; rw [hsp] at h3
  have hle_div : Set.erdosFreudIN A B ^ 6 / (Set.erdosFreudIN A B ^ 2 + 8) ≤ 0 := by linarith
  have hle0 : Set.erdosFreudIN A B ^ 6 ≤ 0 := by
    linarith [(div_le_iff₀ (by positivity : 0 < Set.erdosFreudIN A B ^ 2 + 8)).mp hle_div]
  exact (pow_eq_zero_iff (by decide : 6 ≠ 0)).mp
    (le_antisymm hle0 (pow_nonneg hAB.erdosFreudIN_nonneg 6))

/-- Explicit sixth-root upper bound `IN ≤ 2 * 3^(1/3) * (2 - SP)^(1/6)` for any pair of
disjoint difference sets `A, B ⊆ ℕ`. -/
theorem corollary_IN_le {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B) :
    Set.erdosFreudIN A B ≤
      2 * (3 : ℝ) ^ ((1 : ℝ) / 3) * (2 - Set.erdosFreudSP A B) ^ ((1 : ℝ) / 6) := by
  set in_ := Set.erdosFreudIN A B; set sp := Set.erdosFreudSP A B
  have hin_nn : 0 ≤ in_ := hAB.erdosFreudIN_nonneg
  have hin_sq : in_ ^ 2 ≤ 2 :=
    (pow_le_pow_left₀ hin_nn hAB.erdosFreudIN_le_sqrt_two 2).trans_eq (Real.sq_sqrt (by norm_num))
  have hsqrt_le : Real.sqrt (1 + in_ ^ 4 / 16) ≤ 3 / 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have h6_le : in_ ^ 6 ≤ 576 * (2 - sp) := by
    have hdiv := div_le_div_of_nonneg_left (pow_nonneg hin_nn 6)
      (by positivity : 0 < in_ ^ 2 + 2 * (Real.sqrt (1 + in_ ^ 4 / 16) + 1))
      (by linarith : in_ ^ 2 + 2 * (Real.sqrt (1 + in_ ^ 4 / 16) + 1) ≤ 9)
    linarith [hdiv.trans (theorem3_tight hAB)]
  have hrpow := Real.rpow_le_rpow (pow_nonneg hin_nn 6) h6_le (by norm_num : (0 : ℝ) ≤ 1 / 6)
  have hl : (in_ ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) = in_ := by
    rw [← Real.rpow_natCast in_ 6, ← Real.rpow_mul hin_nn]; norm_num
  have hc_pow : (2 * (3 : ℝ) ^ ((1 : ℝ) / 3)) ^ (6 : ℕ) = 576 := by
    rw [mul_pow, show ((3 : ℝ) ^ ((1 : ℝ) / 3)) ^ (6 : ℕ) = (3 : ℝ) ^ (2 : ℕ) by
      rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by norm_num)]
      norm_num [show ((1 : ℝ) / 3) * (6 : ℕ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    norm_num
  have h576 : (576 : ℝ) ^ ((1 : ℝ) / 6) = 2 * (3 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← hc_pow, ← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]; norm_num
  have hr : (576 * (2 - sp)) ^ ((1 : ℝ) / 6) =
      2 * (3 : ℝ) ^ ((1 : ℝ) / 3) * (2 - sp) ^ ((1 : ℝ) / 6) := by
    rw [Real.mul_rpow (by norm_num) (sub_nonneg.mpr hAB.erdosFreudSP_le_two), h576]
  rwa [hl, hr] at hrpow

end QuantitativeBounds

/-! ### 2. Base-`k` Cantor family -/

section CantorBaseK

private lemma mixedRadixProd_const (k n : ℕ) :
    Nat.mixedRadixProd (fun _ ↦ k) n = k ^ n := by
  simp [Nat.mixedRadixProd_def]

private lemma mixedRadixEval_add (m : ℕ → ℕ) (d₁ d₂ : ℕ →₀ ℕ) :
    Nat.mixedRadixEval m (d₁ + d₂) = Nat.mixedRadixEval m d₁ + Nat.mixedRadixEval m d₂ := by
  rw [Nat.mixedRadixEval_def, Nat.mixedRadixEval_def, Nat.mixedRadixEval_def]
  exact Finsupp.sum_add_index (fun _ _ ↦ zero_mul _) (fun _ _ _ _ ↦ add_mul _ _ _)

private lemma mixedRadixEvenPrefixMax_succ (m : ℕ → ℕ) (s : ℕ) :
    Nat.mixedRadixEvenPrefixMax m (s + 1) =
      Nat.mixedRadixEvenPrefixMax m s + (m (2 * s) - 1) * Nat.mixedRadixProd m (2 * s) := by
  simp [Nat.mixedRadixEvenPrefixMax_def, Finset.sum_range_succ]

private lemma mixedRadixEvenPrefixMax_const_mul {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    (k + 1) * Nat.mixedRadixEvenPrefixMax (fun _ ↦ k) s + 1 = k ^ (2 * s) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction s with
  | zero => simp [Nat.mixedRadixEvenPrefixMax_def]
  | succ s ih =>
    rw [mixedRadixEvenPrefixMax_succ, mixedRadixProd_const, Nat.add_sub_cancel_left]
    calc (1 + t + 1) * (Nat.mixedRadixEvenPrefixMax (fun _ ↦ 1 + t) s +
            t * (1 + t) ^ (2 * s)) + 1
        = ((1 + t + 1) * Nat.mixedRadixEvenPrefixMax (fun _ ↦ 1 + t) s + 1) +
            (1 + t + 1) * t * (1 + t) ^ (2 * s) := by ring
      _ = (1 + t) ^ (2 * s) + (1 + t + 1) * t * (1 + t) ^ (2 * s) := by rw [ih]
      _ = (1 + t) ^ (2 * (s + 1)) := by rw [mul_add, pow_add]; ring

private lemma mixedRadixEvenPrefixMax_const_lt_even_pow {k : ℕ} (hk : 2 ≤ k) (s : ℕ) :
    Nat.mixedRadixEvenPrefixMax (fun _ ↦ k) s < k ^ (2 * s) := by
  have := mixedRadixEvenPrefixMax_const_mul (by omega : 1 ≤ k) s; nlinarith

private lemma mixedRadixEvenPrefixMax_const_lt_odd_pow {k : ℕ} (hk : 2 ≤ k) (s : ℕ) :
    Nat.mixedRadixEvenPrefixMax (fun _ ↦ k) (s + 1) < k ^ (2 * s + 1) := by
  have h := Nat.mixedRadixEvenPrefixMax_lt_mixedRadixProd_pred (fun _ ↦ hk) (Nat.succ_pos s)
  rw [mixedRadixProd_const] at h
  simpa [show 2 * (s + 1) - 1 = 2 * s + 1 by omega] using h

private lemma mixedRadixEval_const_digit_zero_of_lt {k : ℕ} {d : ℕ →₀ ℕ} {N j : ℕ}
    (hN : Nat.mixedRadixEval (fun _ ↦ k) d < k ^ N) (hNj : N ≤ j) (hk : 1 ≤ k) :
    d j = 0 := by
  by_contra hne
  have h1 : 1 ≤ d j := Nat.one_le_iff_ne_zero.mpr hne
  have hle_sum : d j * k ^ j ≤ Nat.mixedRadixEval (fun _ ↦ k) d := by
    rw [Nat.mixedRadixEval_def, Finsupp.sum]; simp_rw [mixedRadixProd_const]
    exact Finset.single_le_sum (f := fun i ↦ d i * k ^ i)
      (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hne)
  have hpow : k ^ N ≤ d j * k ^ j :=
    (Nat.pow_le_pow_right hk hNj).trans (Nat.le_mul_of_pos_left _ (by omega))
  omega

private lemma mixedRadixEval_const_le_prefixMax_of_support {k : ℕ} (hk : 2 ≤ k) :
    ∀ s : ℕ, ∀ d : ℕ →₀ ℕ, (∀ i, d i < k) → (∀ i, d (2 * i + 1) = 0) →
      (∀ j, 2 * s ≤ j → d j = 0) →
      Nat.mixedRadixEval (fun _ ↦ k) d ≤ Nat.mixedRadixEvenPrefixMax (fun _ ↦ k) s := by
  intro s
  induction s with
  | zero =>
    intro d _ _ hd0; have : d = 0 := Finsupp.ext fun j ↦ hd0 j (Nat.zero_le j); simp [this]
  | succ s ih =>
    intro d hd_lt hd_odd hd0; let d₀ : ℕ →₀ ℕ := d.erase (2 * s)
    have hd_eq : d = d₀ + Finsupp.single (2 * s) (d (2 * s)) := by
      ext j; by_cases hj : j = 2 * s <;> simp [d₀, hj]
    have hd₀_lt : ∀ i, d₀ i < k := fun i ↦ by
      by_cases hi : i = 2 * s
      · subst hi; simp [d₀]; omega
      · simpa [d₀, hi] using hd_lt i
    have hd₀_odd : ∀ i, d₀ (2 * i + 1) = 0 := fun i ↦ by
      simpa [d₀, show 2 * i + 1 ≠ 2 * s by omega] using hd_odd i
    have hd₀_top : ∀ j, 2 * s ≤ j → d₀ j = 0 := fun j hj ↦ by
      rcases eq_or_lt_of_le hj with rfl | hj_gt; · simp [d₀]
      rcases show 2 * (s + 1) ≤ j ∨ j = 2 * s + 1 by omega with h1 | rfl
      · simpa [d₀, hj_gt.ne'] using hd0 j h1
      · simpa [d₀, hj_gt.ne'] using hd_odd s
    have heval : Nat.mixedRadixEval (fun _ ↦ k) d =
        Nat.mixedRadixEval (fun _ ↦ k) d₀ + d (2 * s) * k ^ (2 * s) := by
      conv_lhs => rw [hd_eq]
      rw [mixedRadixEval_add, Nat.mixedRadixEval_single, mixedRadixProd_const]
    rw [heval, mixedRadixEvenPrefixMax_succ, mixedRadixProd_const]
    exact Nat.add_le_add (ih d₀ hd₀_lt hd₀_odd hd₀_top)
      (Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (hd_lt (2 * s))))

private lemma mem_mixedRadixEvenSet_const_le_prefixMax_of_lt {k s a : ℕ} (hk : 2 ≤ k)
    (ha : a ∈ Set.mixedRadixEvenSet (fun _ ↦ k)) (ha_lt : a < k ^ (2 * s)) :
    a ≤ Nat.mixedRadixEvenPrefixMax (fun _ ↦ k) s := by
  obtain ⟨d, hd_lt, hd_odd, rfl⟩ := ha
  exact mixedRadixEval_const_le_prefixMax_of_support hk s d hd_lt hd_odd fun j hj ↦
    mixedRadixEval_const_digit_zero_of_lt ha_lt hj (by omega)

private lemma mem_mixedRadixEvenSet_const_add_mul_pow {k s q x : ℕ} (hk : 2 ≤ k)
    (hq : q < k) (hx : x ∈ Set.mixedRadixEvenSet (fun _ ↦ k)) (hx_lt : x < k ^ (2 * s)) :
    q * k ^ (2 * s) + x ∈ Set.mixedRadixEvenSet (fun _ ↦ k) := by
  obtain ⟨d, hd_lt, hd_odd, rfl⟩ := hx
  have hd_top : ∀ j, 2 * s ≤ j → d j = 0 :=
    fun j hj ↦ mixedRadixEval_const_digit_zero_of_lt hx_lt hj (by omega)
  refine ⟨d + Finsupp.single (2 * s) q, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · by_cases hi : i = 2 * s
    · subst hi; simp [hd_top _ le_rfl]; omega
    · simp [hi, hd_lt i]
  · simp [show 2 * i + 1 ≠ 2 * s by omega, hd_odd i]
  · rw [mixedRadixEval_add, Nat.mixedRadixEval_single, mixedRadixProd_const, add_comm]

private lemma mem_mixedRadixEvenSet_const_split_top {k s a : ℕ} (hk : 2 ≤ k)
    (ha : a ∈ Set.mixedRadixEvenSet (fun _ ↦ k)) (ha_lt : a < k ^ (2 * s + 1)) :
    ∃ q < k, ∃ r ∈ Set.mixedRadixEvenSet (fun _ ↦ k),
      r ≤ Nat.mixedRadixEvenPrefixMax (fun _ ↦ k) s ∧ a = q * k ^ (2 * s) + r := by
  obtain ⟨d, hd_lt, hd_odd, rfl⟩ := ha; let d₀ : ℕ →₀ ℕ := d.erase (2 * s)
  have hd_eq : d = d₀ + Finsupp.single (2 * s) (d (2 * s)) := by
    ext j; by_cases hj : j = 2 * s <;> simp [d₀, hj]
  have hd₀_lt : ∀ i, d₀ i < k := fun i ↦ by
    by_cases hi : i = 2 * s
    · subst hi; simp [d₀]; omega
    · simpa [d₀, hi] using hd_lt i
  have hd₀_odd : ∀ i, d₀ (2 * i + 1) = 0 := fun i ↦ by
    simpa [d₀, show 2 * i + 1 ≠ 2 * s by omega] using hd_odd i
  have hd₀_top : ∀ j, 2 * s ≤ j → d₀ j = 0 := fun j hj ↦ by
    rcases eq_or_lt_of_le hj with rfl | hj_gt; · simp [d₀]
    simpa [d₀, hj_gt.ne'] using mixedRadixEval_const_digit_zero_of_lt ha_lt (by omega) (by omega)
  refine ⟨d (2 * s), hd_lt (2 * s), Nat.mixedRadixEval (fun _ ↦ k) d₀,
    ⟨d₀, hd₀_lt, hd₀_odd, rfl⟩,
    mixedRadixEval_const_le_prefixMax_of_support hk s d₀ hd₀_lt hd₀_odd hd₀_top, ?_⟩
  conv_lhs => rw [hd_eq]
  rw [mixedRadixEval_add, Nat.mixedRadixEval_single, mixedRadixProd_const, add_comm]

private lemma natCount_mixedRadixEvenSet_const_Ico {k : ℕ} (hk : 2 ≤ k) {s n : ℕ}
    (hlo : Nat.mixedRadixEvenPrefixMax (fun _ ↦ k) s ≤ n) (hhi : n < k ^ (2 * s)) :
    (Set.mixedRadixEvenSet (fun _ ↦ k)).natCount n = k ^ s := by
  let A := Set.mixedRadixEvenSet (fun _ ↦ k); let N := Nat.mixedRadixEvenPrefixMax (fun _ ↦ k) s
  have hpref : A.natCount N = k ^ s := by
    simpa [A, N] using Set.natCount_mixedRadixEvenSet_prefixMax (fun _ ↦ hk) s
  have hge : A.natCount n ≤ A.natCount N := by
    rw [Set.natCount_def, Set.natCount_def]
    refine Set.ncard_le_ncard (fun a ⟨ha, han⟩ ↦ ⟨ha, ?_⟩)
      ((Set.finite_Iic N).subset Set.inter_subset_right)
    exact mem_mixedRadixEvenSet_const_le_prefixMax_of_lt hk ha (lt_of_le_of_lt han hhi)
  exact le_antisymm (hpref ▸ hge) (hpref ▸ A.natCount_mono hlo)

private lemma mul_add_eq_inj {B q₁ q₂ x₁ x₂ : ℕ} (hx₁ : x₁ < B) (hx₂ : x₂ < B)
    (heq : q₁ * B + x₁ = q₂ * B + x₂) : q₁ = q₂ ∧ x₁ = x₂ := by
  have hq : q₁ = q₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (q₁ + 1) * B ≤ q₂ * B := Nat.mul_le_mul_right _ hlt; linarith
    · have : (q₂ + 1) * B ≤ q₁ * B := Nat.mul_le_mul_right _ hgt; linarith
  subst hq; exact ⟨rfl, Nat.add_left_cancel heq⟩

private lemma natCount_mixedRadixEvenSet_const_mul_add {k : ℕ} (hk : 2 ≤ k) {s c r : ℕ}
    (hc : c < k) (hr : r < k ^ (2 * s)) :
    (Set.mixedRadixEvenSet (fun _ ↦ k)).natCount (c * k ^ (2 * s) + r) =
      c * k ^ s + (Set.mixedRadixEvenSet (fun _ ↦ k)).natCount r := by
  let A := Set.mixedRadixEvenSet (fun _ ↦ k); let N := Nat.mixedRadixEvenPrefixMax (fun _ ↦ k) s
  let S_lo : Set ℕ := {a : ℕ | a ∈ A ∧ a < c * k ^ (2 * s)}
  let S_hi : Set ℕ := {a : ℕ | a ∈ A ∧ c * k ^ (2 * s) ≤ a ∧ a ≤ c * k ^ (2 * s) + r}
  have hpart : A ∩ Set.Iic (c * k ^ (2 * s) + r) = S_lo ∪ S_hi := by
    ext a; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_union, S_lo, S_hi, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hA, hle⟩; rcases lt_or_ge a (c * k ^ (2 * s)) with hlt | hge
      · exact Or.inl ⟨hA, hlt⟩
      · exact Or.inr ⟨hA, hge, hle⟩
    · rintro (⟨hA, hlt⟩ | ⟨hA, _, hle⟩)
      · exact ⟨hA, hlt.le.trans (Nat.le_add_right _ _)⟩
      · exact ⟨hA, hle⟩
  have hdisj : Disjoint S_lo S_hi := by
    rw [Set.disjoint_left]; intro a h1 h2
    simp only [S_lo, S_hi, Set.mem_ofPred_eq] at h1 h2; omega
  have hfin_lo : S_lo.Finite := (Set.finite_Iic (c * k ^ (2 * s))).subset fun _ ⟨_, h⟩ ↦ h.le
  have hfin_hi : S_hi.Finite := (Set.finite_Iic (c * k ^ (2 * s) + r)).subset fun _ ⟨_, _, h⟩ ↦ h
  have hnc_hi : S_hi.ncard = A.natCount r := by
    rw [Set.natCount_def]; symm
    refine Set.ncard_congr (fun x _ ↦ c * k ^ (2 * s) + x)
      (fun x ⟨hxA, hxr⟩ ↦ ⟨mem_mixedRadixEvenSet_const_add_mul_pow hk hc hxA
        (lt_of_le_of_lt hxr hr), Nat.le_add_right _ _, Nat.add_le_add_left hxr _⟩)
      (fun _ _ _ _ h ↦ Nat.add_left_cancel h) ?_
    intro a ⟨haA, halo, hahi⟩
    have ha_lt : a < k ^ (2 * s + 1) := by
      calc a ≤ c * k ^ (2 * s) + r := hahi
        _ < (c + 1) * k ^ (2 * s) := by linarith
        _ ≤ k * k ^ (2 * s) := Nat.mul_le_mul_right _ hc
        _ = k ^ (2 * s + 1) := by rw [pow_succ']
    obtain ⟨q, _, r', hr'A, hr'N, rfl⟩ := mem_mixedRadixEvenSet_const_split_top hk haA ha_lt
    have hr'_lt := lt_of_le_of_lt hr'N (mixedRadixEvenPrefixMax_const_lt_even_pow hk s)
    obtain ⟨rfl, _⟩ := mul_add_eq_inj hr'_lt hr'_lt
      (show q * k ^ (2 * s) + r' = c * k ^ (2 * s) + r' by
        have h1 : q = c := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (q + 1) * k ^ (2 * s) ≤ c * k ^ (2 * s) := Nat.mul_le_mul_right _ hlt; linarith
          · have : (c + 1) * k ^ (2 * s) ≤ q * k ^ (2 * s) := Nat.mul_le_mul_right _ hgt; linarith
        subst h1; rfl)
    exact ⟨r', ⟨hr'A, Nat.add_le_add_iff_left.mp hahi⟩, rfl⟩
  have hnc_lo : S_lo.ncard = c * k ^ s := by
    have hcard : ((Finset.range c : Set ℕ) ×ˢ (A ∩ Set.Iic N)).ncard = c * k ^ s := by
      rw [Set.ncard_prod, Set.ncard_coe_finset, Finset.card_range, ← Set.natCount_def]
      simpa [A, N] using congrArg (c * ·) (Set.natCount_mixedRadixEvenSet_prefixMax (fun _ ↦ hk) s)
    rw [← hcard]; symm
    refine Set.ncard_congr (fun p _ ↦ p.1 * k ^ (2 * s) + p.2) ?_ ?_ ?_
    · rintro ⟨q, x⟩ ⟨hq, hxA, hxN⟩
      have hqc := Finset.mem_range.mp hq
      have hx_lt := lt_of_le_of_lt hxN (mixedRadixEvenPrefixMax_const_lt_even_pow hk s)
      refine ⟨mem_mixedRadixEvenSet_const_add_mul_pow hk (hqc.trans hc) hxA hx_lt, ?_⟩
      calc q * k ^ (2 * s) + x < (q + 1) * k ^ (2 * s) := by linarith
        _ ≤ c * k ^ (2 * s) := Nat.mul_le_mul_right _ hqc
    · rintro ⟨q₁, x₁⟩ ⟨q₂, x₂⟩ ⟨_, _, hx₁N⟩ ⟨_, _, hx₂N⟩ heq
      obtain ⟨rfl, rfl⟩ := mul_add_eq_inj
        (lt_of_le_of_lt hx₁N (mixedRadixEvenPrefixMax_const_lt_even_pow hk s))
        (lt_of_le_of_lt hx₂N (mixedRadixEvenPrefixMax_const_lt_even_pow hk s)) heq
      rfl
    · intro a ⟨haA, halt⟩
      have ha_lt : a < k ^ (2 * s + 1) := by
        calc a < c * k ^ (2 * s) := halt
          _ ≤ k * k ^ (2 * s) := Nat.mul_le_mul_right _ hc.le
          _ = k ^ (2 * s + 1) := by rw [pow_succ']
      obtain ⟨q, _, r', hr'A, hr'N, rfl⟩ := mem_mixedRadixEvenSet_const_split_top hk haA ha_lt
      have hqc : q < c := by
        by_contra hge
        linarith [Nat.mul_le_mul_right (k ^ (2 * s)) (not_lt.mp hge)]
      exact ⟨(q, r'), ⟨Finset.mem_coe.mpr (Finset.mem_range.mpr hqc), hr'A, hr'N⟩, rfl⟩
  rw [Set.natCount_def, hpart, Set.ncard_union_eq hdisj hfin_lo hfin_hi, hnc_lo, hnc_hi]

private lemma natCount_mixedRadixEvenSet_const_ge_mul_pow {k s c n : ℕ} (hk : 2 ≤ k)
    (hc : c < k) (hle : c * k ^ (2 * s) ≤ n) :
    c * k ^ s ≤ (Set.mixedRadixEvenSet (fun _ ↦ k)).natCount n := by
  have h1 := natCount_mixedRadixEvenSet_const_mul_add hk (s := s) (c := c) (r := 0)
    hc (pow_pos (by omega) _)
  rw [add_zero] at h1
  exact (Nat.le_add_right _ _).trans (h1 ▸ (Set.mixedRadixEvenSet (fun _ ↦ k)).natCount_mono hle)

private lemma mixedRadixEval_embDomain_succ (k : ℕ) (e : ℕ →₀ ℕ) :
    Nat.mixedRadixEval (fun _ ↦ k) (e.embDomain ⟨Nat.succ, Nat.succ_injective⟩) =
      k * Nat.mixedRadixEval (fun _ ↦ k) e := by
  rw [Nat.mixedRadixEval_def, Finsupp.sum_embDomain, Nat.mixedRadixEval_def, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun i _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, mixedRadixProd_const, pow_succ']; ring

private lemma mem_mixedRadixOddSet_const_iff {k n : ℕ} :
    n ∈ Set.mixedRadixOddSet (fun _ ↦ k) ↔
      ∃ a ∈ Set.mixedRadixEvenSet (fun _ ↦ k), n = k * a := by
  let f : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  have h0 : 0 ∉ Set.range f := by rintro ⟨i, hi⟩; exact Nat.succ_ne_zero i hi
  constructor
  · rintro ⟨d, hd_lt, hd_even, rfl⟩
    let e : ℕ →₀ ℕ := d.comapDomain Nat.succ Nat.succ_injective.injOn
    have he_emb : e.embDomain f = d := by
      ext j; cases j with
      | zero => rw [Finsupp.embDomain_of_notMem_range f e 0 h0]; exact (hd_even 0).symm
      | succ j =>
        change (e.embDomain f) (f j) = d (j + 1)
        rw [Finsupp.embDomain_apply_self, Finsupp.comapDomain_apply]
    refine ⟨Nat.mixedRadixEval (fun _ ↦ k) e, ⟨e, fun i ↦ ?_, fun i ↦ ?_, rfl⟩, ?_⟩
    · simpa [e] using hd_lt (i + 1)
    · simpa [e, show 2 * i + 1 + 1 = 2 * (i + 1) by omega] using hd_even (i + 1)
    · rw [← he_emb, mixedRadixEval_embDomain_succ]
  · rintro ⟨a, ⟨e, he_lt, he_odd, rfl⟩, rfl⟩
    refine ⟨e.embDomain f, fun i ↦ ?_, fun i ↦ ?_, mixedRadixEval_embDomain_succ k e⟩
    · cases i with
      | zero =>
        rw [Finsupp.embDomain_of_notMem_range f e 0 h0]
        exact lt_of_le_of_lt (Nat.zero_le _) (he_lt 0)
      | succ j =>
        change (e.embDomain f) (f j) < k; rw [Finsupp.embDomain_apply_self]; exact he_lt j
    · cases i with
      | zero => exact Finsupp.embDomain_of_notMem_range f e 0 h0
      | succ j =>
        change (e.embDomain f) (f (2 * j + 1)) = 0
        rw [Finsupp.embDomain_apply_self]; exact he_odd j

private lemma realCount_mixedRadixOddSet_const {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    (Set.mixedRadixOddSet (fun _ ↦ k)).realCount x =
      (Set.mixedRadixEvenSet (fun _ ↦ k)).realCount (x / k) := by
  rw [Set.realCount_def, Set.realCount_def]; symm
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  refine Set.ncard_congr (fun a _ ↦ k * a) ?_ ?_ ?_
  · intro a ⟨ha, hax⟩
    refine ⟨mem_mixedRadixOddSet_const_iff.mpr ⟨a, ha, rfl⟩, ?_⟩
    have := (le_div_iff₀ hk_pos).mp hax; push_cast; linarith
  · intro a₁ a₂ _ _ h; exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) h
  · intro b ⟨hb, hbx⟩
    obtain ⟨a, ha, rfl⟩ := mem_mixedRadixOddSet_const_iff.mp hb
    exact ⟨a, ⟨ha, by push_cast at hbx; exact (le_div_iff₀ hk_pos).mpr (by linarith)⟩, rfl⟩

private lemma floor_lt_pow_of_lt {k m : ℕ} {x : ℝ} (hx0 : 0 ≤ x)
    (hlt : x < (k : ℝ) ^ m) : ⌊x⌋₊ < k ^ m := by
  by_contra hge
  have : ((k ^ m : ℕ) : ℝ) ≤ x := (Nat.cast_le.mpr (not_lt.mp hge)).trans (Nat.floor_le hx0)
  push_cast at this; linarith

private lemma natCount_mixedRadixOddSet_const_Ico {k : ℕ} (hk : 2 ≤ k) {s n : ℕ}
    (hlo : k ^ (2 * s) ≤ n) (hhi : n < k ^ (2 * s + 1)) :
    (Set.mixedRadixOddSet (fun _ ↦ k)).natCount n = k ^ s := by
  rw [← Set.realCount_natCast, realCount_mixedRadixOddSet_const hk,
    Set.realCount_eq_natCount_floor _ (by positivity)]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hfl_lt : ⌊(n : ℝ) / k⌋₊ < k ^ (2 * s) := by
    refine floor_lt_pow_of_lt (by positivity) ?_; rw [div_lt_iff₀ hk_pos]
    have hcast : (n : ℝ) < ((k ^ (2 * s + 1) : ℕ) : ℝ) := by exact_mod_cast hhi
    push_cast at hcast ⊢; rw [pow_succ'] at hcast; linarith
  rcases s with _ | s
  · have hlt1 : (n : ℝ) / k < 1 := by
      rw [div_lt_one hk_pos]; exact_mod_cast (by simpa using hhi : n < k)
    rw [Nat.floor_eq_zero.mpr hlt1]
    exact natCount_mixedRadixEvenSet_const_Ico hk (by simp [Nat.mixedRadixEvenPrefixMax_def])
      (by norm_num)
  · have hN_lt := mixedRadixEvenPrefixMax_const_lt_odd_pow hk s
    have hfl_ge : Nat.mixedRadixEvenPrefixMax (fun _ ↦ k) (s + 1) ≤ ⌊(n : ℝ) / k⌋₊ := by
      refine Nat.le_floor ?_; rw [le_div_iff₀ hk_pos]
      have h1 : (Nat.mixedRadixEvenPrefixMax (fun _ ↦ k) (s + 1) + 1) * k ≤ k ^ (2 * s + 1) * k :=
        Nat.mul_le_mul_right k hN_lt
      have h2 : k ^ (2 * s + 1) * k = k ^ (2 * (s + 1)) := by rw [← pow_succ]; ring_nf
      exact_mod_cast (by nlinarith : Nat.mixedRadixEvenPrefixMax (fun _ ↦ k) (s + 1) * k ≤ n)
    exact natCount_mixedRadixEvenSet_const_Ico hk hfl_ge hfl_lt

private lemma realCount_even_Ico_odd_pow {k s : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hlo : (k : ℝ) ^ (2 * s + 1) ≤ x) (hhi : x < (k : ℝ) ^ (2 * s + 2)) :
    (Set.mixedRadixEvenSet (fun _ ↦ k)).realCount x = k ^ (s + 1) := by
  have hx0 : 0 ≤ x := le_trans (by positivity) hlo
  rw [Set.realCount_eq_natCount_floor _ hx0]
  have hfl_ge := (mixedRadixEvenPrefixMax_const_lt_odd_pow hk s).le.trans
    (Nat.le_floor (by exact_mod_cast hlo))
  exact natCount_mixedRadixEvenSet_const_Ico hk hfl_ge
    (floor_lt_pow_of_lt hx0 (by simpa [mul_add] using hhi))

private lemma div_k_Ico_of_odd_even {k s : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hlo : (k : ℝ) ^ (2 * s + 1) ≤ x) (hhi : x < (k : ℝ) ^ (2 * s + 2)) :
    (k : ℝ) ^ (2 * s) ≤ x / k ∧ x / k < (k : ℝ) ^ (2 * s + 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [pow_succ'] at hlo; rw [show 2 * s + 2 = (2 * s + 1) + 1 by omega, pow_succ'] at hhi
  rw [le_div_iff₀ hk_pos, div_lt_iff₀ hk_pos]; exact ⟨by linarith, by linarith⟩

private lemma natCount_mixedRadixEvenSet_const_linear_bound {k : ℕ} (hk : 2 ≤ k) :
    ∀ s y : ℕ, y < k ^ (2 * s) →
      ((Set.mixedRadixEvenSet (fun _ ↦ k)).natCount y : ℝ) * (k : ℝ) ^ s ≤
        (2 * ((k : ℝ) + 1) / ((k : ℝ) + 2)) * (y : ℝ) +
          ((k : ℝ) / ((k : ℝ) + 2)) * (k : ℝ) ^ (2 * s) + (k : ℝ) ^ s := by
  intro s
  let R : ℝ := 2 * ((k : ℝ) + 1) / ((k : ℝ) + 2)
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
  induction s with
  | zero =>
    intro y hy; have hy0 : y = 0 := by simpa using hy
    subst hy0
    have hA0 := natCount_mixedRadixEvenSet_const_Ico hk (s := 0) (n := 0)
      (by simp [Nat.mixedRadixEvenPrefixMax_def]) (by norm_num)
    rw [hA0]; simp only [pow_zero, mul_zero, Nat.cast_one, Nat.cast_zero, mul_one, zero_add]
    linarith [show 0 ≤ (k : ℝ) / ((k : ℝ) + 2) by positivity]
  | succ s ih =>
    intro y hy
    have hp2 : (k : ℝ) ^ (2 * (s + 1)) = (k : ℝ) ^ 2 * (k : ℝ) ^ (2 * s) := by
      rw [← pow_add]; ring_nf
    have h2s1 : (k : ℝ) ^ (2 * s + 1) = (k : ℝ) * (k : ℝ) ^ (2 * s) := pow_succ' _ _
    have hps : (k : ℝ) ^ (s + 1) = (k : ℝ) * (k : ℝ) ^ s := pow_succ' _ _
    have hks_sq : (k : ℝ) ^ s * (k : ℝ) ^ s = (k : ℝ) ^ (2 * s) := by rw [← pow_add, ← two_mul]
    by_cases hy_hi : k ^ (2 * s + 1) ≤ y
    · rw [natCount_mixedRadixEvenSet_const_Ico hk
        ((mixedRadixEvenPrefixMax_const_lt_odd_pow hk s).le.trans hy_hi) hy]; push_cast
      have hR_le : R * (k : ℝ) ^ (2 * s + 1) ≤ R * (y : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hy_hi) hR_nn
      have hdiff : ((k : ℝ) / ((k : ℝ) + 2)) * (k : ℝ) ^ (2 * (s + 1)) +
            R * (k : ℝ) ^ (2 * s + 1) - (k : ℝ) ^ (s + 1) * (k : ℝ) ^ (s + 1) =
          (2 / ((k : ℝ) + 2)) * (k : ℝ) ^ (2 * s + 1) := by
        dsimp only [R]; rw [hp2, hps, h2s1]
        rw [show ((k : ℝ) * (k : ℝ) ^ s) * ((k : ℝ) * (k : ℝ) ^ s) =
          (k : ℝ) ^ 2 * ((k : ℝ) ^ s * (k : ℝ) ^ s) by ring, hks_sq]; field_simp; ring
      have hpos : 0 ≤ (2 / ((k : ℝ) + 2)) * (k : ℝ) ^ (2 * s + 1) := by positivity
      linarith [show (0 : ℝ) ≤ (k : ℝ) ^ (s + 1) by positivity]
    · have hy_lt : y < k ^ (2 * s + 1) := not_le.mp hy_hi
      let j : ℕ := y / k ^ (2 * s); let r : ℕ := y % k ^ (2 * s)
      have hj_lt : j < k := by
        dsimp only [j]; rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) _), ← pow_succ']; exact hy_lt
      have hr_lt : r < k ^ (2 * s) := Nat.mod_lt y (pow_pos (by omega) _)
      have hy_eq : y = j * k ^ (2 * s) + r := by
        dsimp only [j, r]; rw [mul_comm, Nat.div_add_mod y (k ^ (2 * s))]
      have hA_eq := hy_eq ▸ natCount_mixedRadixEvenSet_const_mul_add hk hj_lt hr_lt
      rcases eq_or_lt_of_le (Nat.zero_le j) with hj0 | _
      · have hA_r : (Set.mixedRadixEvenSet (fun _ ↦ k)).natCount y ≤ k ^ s := by
          rw [hA_eq, ← hj0, zero_mul, zero_add]
          exact ((Set.mixedRadixEvenSet (fun _ ↦ k)).natCount_mono
            (Nat.le_pred_of_lt hr_lt)).trans_eq (natCount_mixedRadixEvenSet_const_Ico hk
              (Nat.le_pred_of_lt (mixedRadixEvenPrefixMax_const_lt_even_pow hk s))
              (Nat.sub_lt (pow_pos (by omega : 0 < k) (2 * s)) zero_lt_one))
        have hLHS : ((Set.mixedRadixEvenSet (fun _ ↦ k)).natCount y : ℝ) * (k : ℝ) ^ (s + 1) ≤
            (k : ℝ) ^ (2 * s + 1) := by
          have h1 := mul_le_mul_of_nonneg_right (by exact_mod_cast hA_r :
            ((Set.mixedRadixEvenSet (fun _ ↦ k)).natCount y : ℝ) ≤ (k : ℝ) ^ s)
            (by positivity : 0 ≤ (k : ℝ) ^ (s + 1))
          have h2 : (k : ℝ) ^ s * (k : ℝ) ^ (s + 1) = (k : ℝ) ^ (2 * s + 1) := by
            rw [hps, show (k : ℝ) ^ s * ((k : ℝ) * (k : ℝ) ^ s) =
              (k : ℝ) * ((k : ℝ) ^ s * (k : ℝ) ^ s) by ring, hks_sq, h2s1]
          exact h1.trans_eq h2
        have hdiff : ((k : ℝ) / ((k : ℝ) + 2)) * (k : ℝ) ^ (2 * (s + 1)) - (k : ℝ) ^ (2 * s + 1) =
            (((k : ℝ) ^ 2 - (k : ℝ) - 2) / ((k : ℝ) + 2)) * (k : ℝ) ^ (2 * s + 1) := by
          rw [hp2, h2s1]; field_simp; ring
        have hnn : 0 ≤ (((k : ℝ) ^ 2 - (k : ℝ) - 2) / ((k : ℝ) + 2)) * (k : ℝ) ^ (2 * s + 1) := by
          have : 0 ≤ (k : ℝ) ^ 2 - (k : ℝ) - 2 := by nlinarith
          positivity
        linarith [mul_nonneg hR_nn (Nat.cast_nonneg (α := ℝ) y),
          show (0 : ℝ) ≤ (k : ℝ) ^ (s + 1) by positivity]
      · set N := Nat.mixedRadixEvenPrefixMax (fun _ ↦ k) s
        have hj_le : (j : ℝ) ≤ (k : ℝ) - 1 := by
          have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (hj_lt : j + 1 ≤ k)
          linarith
        by_cases hrN : N ≤ r
        · have hAr := natCount_mixedRadixEvenSet_const_Ico hk hrN hr_lt
          have hAy : (Set.mixedRadixEvenSet (fun _ ↦ k)).natCount y = (j + 1) * k ^ s := by
            rw [hA_eq, hAr]; ring
          have hy_ge : (j : ℝ) * (k : ℝ) ^ (2 * s) + (N : ℝ) ≤ (y : ℝ) := by
            exact_mod_cast (by rw [hy_eq]; exact Nat.add_le_add_left hrN _)
          have hN_real : (N : ℝ) = ((k : ℝ) ^ (2 * s) - 1) / ((k : ℝ) + 1) := by
            have hmul : ((k + 1 : ℕ) : ℝ) * (N : ℝ) + 1 = ((k ^ (2 * s) : ℕ) : ℝ) := by
              exact_mod_cast mixedRadixEvenPrefixMax_const_mul (by omega : 1 ≤ k) s
            push_cast at hmul; exact (eq_div_iff hk1_pos.ne').mpr (by linarith)
          have hid : ((k : ℝ) / ((k : ℝ) + 2)) * (k : ℝ) ^ (2 * (s + 1)) +
                R * ((j : ℝ) * (k : ℝ) ^ (2 * s) + (N : ℝ)) -
                (((j : ℝ) + 1) * (k : ℝ) ^ s) * (k : ℝ) ^ (s + 1) =
              (((k : ℝ) - 1 - (j : ℝ)) * ((k : ℝ) ^ 2 - 2) / ((k : ℝ) + 2)) * (k : ℝ) ^ (2 * s) -
                2 / ((k : ℝ) + 2) := by
            rw [hN_real, hp2, hps]; dsimp only [R]
            rw [show ((j : ℝ) + 1) * (k : ℝ) ^ s * ((k : ℝ) * (k : ℝ) ^ s) =
              ((j : ℝ) + 1) * (k : ℝ) * ((k : ℝ) ^ s * (k : ℝ) ^ s) by ring, hks_sq]
            field_simp; ring
          have hterm_nn : 0 ≤ (((k : ℝ) - 1 - (j : ℝ)) * ((k : ℝ) ^ 2 - 2) / ((k : ℝ) + 2)) *
              (k : ℝ) ^ (2 * s) :=
            mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by nlinarith)) hk2_pos.le)
              (by positivity)
          have hks_ge : 2 / ((k : ℝ) + 2) ≤ (k : ℝ) ^ (s + 1) :=
            (div_le_one hk2_pos |>.mpr (by linarith)).trans (one_le_pow₀ (by linarith))
          have hR_mono := mul_le_mul_of_nonneg_left hy_ge hR_nn
          rw [hAy]; push_cast; linarith
        · have hr_lt_N : r < N := not_le.mp hrN
          have hih := ih r hr_lt
          have hAy_real : ((Set.mixedRadixEvenSet (fun _ ↦ k)).natCount y : ℝ) * (k : ℝ) ^ (s + 1) =
              (j : ℝ) * (k : ℝ) ^ (2 * s + 1) +
                (k : ℝ) * (((Set.mixedRadixEvenSet (fun _ ↦ k)).natCount r : ℝ) * (k : ℝ) ^ s) := by
            rw [hA_eq]; push_cast; rw [hps, h2s1]
            rw [show ((j : ℝ) * (k : ℝ) ^ s +
                ((Set.mixedRadixEvenSet (fun _ ↦ k)).natCount r : ℝ)) * ((k : ℝ) * (k : ℝ) ^ s) =
              (j : ℝ) * (k : ℝ) * ((k : ℝ) ^ s * (k : ℝ) ^ s) +
                (k : ℝ) * (((Set.mixedRadixEvenSet (fun _ ↦ k)).natCount r : ℝ) * (k : ℝ) ^ s) by
              ring, hks_sq]; ring
          have hy_real : (y : ℝ) = (j : ℝ) * (k : ℝ) ^ (2 * s) + (r : ℝ) := by exact_mod_cast hy_eq
          have hr_bd : ((k : ℝ) + 1) * (r : ℝ) ≤ (k : ℝ) ^ (2 * s) := by
            have h1 : (k + 1) * r + (k + 1) ≤ (k + 1) * N := by
              rw [← mul_add_one]; exact Nat.mul_le_mul_left _ hr_lt_N
            dsimp only [N] at h1
            have h2 := mixedRadixEvenPrefixMax_const_mul (by omega : 1 ≤ k) s
            have hr_cast : (((k + 1) * r + 1 : ℕ) : ℝ) ≤ ((k ^ (2 * s) : ℕ) : ℝ) := by
              exact_mod_cast Nat.le_trans (Nat.add_le_add_left (by omega : 1 ≤ k + 1) _)
                (h1.trans (by omega))
            push_cast at hr_cast; linarith
          have hr_div : (r : ℝ) ≤ (k : ℝ) ^ (2 * s) / ((k : ℝ) + 1) :=
            (le_div_iff₀ hk1_pos).mpr (by linarith)
          have hkR_mul := mul_le_mul_of_nonneg_left hih (by linarith : 0 ≤ (k : ℝ))
          have hr_est := mul_le_mul_of_nonneg_left hr_div
            (mul_nonneg (by linarith : 0 ≤ (k : ℝ) - 1) hR_nn)
          have hk_sub_R : 0 ≤ (k : ℝ) - R := by
            dsimp only [R]; rw [sub_nonneg, div_le_iff₀ hk2_pos]; nlinarith
          have hj_est := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hj_le hk_sub_R) (by positivity : 0 ≤ (k : ℝ) ^ (2 * s))
          have hpow_alg : ((k : ℝ) - 1) * ((k : ℝ) - R) * (k : ℝ) ^ (2 * s) +
                ((k : ℝ) - 1) * R * ((k : ℝ) ^ (2 * s) / ((k : ℝ) + 1)) +
                (k : ℝ) * (((k : ℝ) / ((k : ℝ) + 2)) * (k : ℝ) ^ (2 * s)) =
              ((k : ℝ) / ((k : ℝ) + 2)) * (k : ℝ) ^ (2 * (s + 1)) := by
            dsimp only [R]; rw [hp2]; field_simp; ring
          have hy_split : (k : ℝ) * (R * (r : ℝ) + ((k : ℝ) / ((k : ℝ) + 2)) * (k : ℝ) ^ (2 * s) +
                (k : ℝ) ^ s) + (j : ℝ) * (k : ℝ) ^ (2 * s + 1) - R * (y : ℝ) =
              (j : ℝ) * ((k : ℝ) - R) * (k : ℝ) ^ (2 * s) + ((k : ℝ) - 1) * R * (r : ℝ) +
                (k : ℝ) * (((k : ℝ) / ((k : ℝ) + 2)) * (k : ℝ) ^ (2 * s)) + (k : ℝ) ^ (s + 1) := by
            rw [hy_real, h2s1, hps]; ring
          linarith

private lemma natCount_mixedRadixEvenSet_const_Ico_prod_bound {k : ℕ} (hk : 2 ≤ k)
    {s n : ℕ} (hlo : k ^ (2 * s) ≤ n) (hhi : n < k ^ (2 * s + 1)) :
    ((Set.mixedRadixEvenSet (fun _ ↦ k)).natCount n : ℝ) * (k : ℝ) ^ s ≤
      (2 * ((k : ℝ) + 1) / ((k : ℝ) + 2)) * (n : ℝ) + (k : ℝ) ^ s := by
  let c : ℕ := n / k ^ (2 * s); let r : ℕ := n % k ^ (2 * s)
  have hc_pos : 1 ≤ c := Nat.div_pos hlo (pow_pos (by omega) _)
  have hc_lt : c < k := by
    dsimp only [c]; rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) _), ← pow_succ']; exact hhi
  have hr_lt : r < k ^ (2 * s) := Nat.mod_lt n (pow_pos (by omega) _)
  have hn_eq : n = c * k ^ (2 * s) + r := by
    dsimp only [c, r]; rw [mul_comm, Nat.div_add_mod n (k ^ (2 * s))]
  have hA_eq := hn_eq ▸ natCount_mixedRadixEvenSet_const_mul_add hk hc_lt hr_lt
  have hbound := natCount_mixedRadixEvenSet_const_linear_bound hk s r hr_lt
  have hn_real : (n : ℝ) = (c : ℝ) * (k : ℝ) ^ (2 * s) + (r : ℝ) := by exact_mod_cast hn_eq
  have hc_real : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_pos
  have hc_est : ((k : ℝ) / ((k : ℝ) + 2)) * (k : ℝ) ^ (2 * s) ≤
      (2 * ((k : ℝ) + 1) / ((k : ℝ) + 2) - 1) * ((c : ℝ) * (k : ℝ) ^ (2 * s)) := by
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : (k : ℝ) + 2 ≠ 0 := by linarith
    rw [show 2 * ((k : ℝ) + 1) / ((k : ℝ) + 2) - 1 = (k : ℝ) / ((k : ℝ) + 2) by field_simp; ring]
    nlinarith [show 0 ≤ ((k : ℝ) / ((k : ℝ) + 2)) * (k : ℝ) ^ (2 * s) by positivity]
  have hmul : ((Set.mixedRadixEvenSet (fun _ ↦ k)).natCount n : ℝ) * (k : ℝ) ^ s =
      (c : ℝ) * (k : ℝ) ^ (2 * s) +
        ((Set.mixedRadixEvenSet (fun _ ↦ k)).natCount r : ℝ) * (k : ℝ) ^ s := by
    rw [hA_eq]; push_cast
    rw [add_mul, mul_assoc, show (k : ℝ) ^ s * (k : ℝ) ^ s = (k : ℝ) ^ (2 * s) by
      rw [← pow_add, ← two_mul]]
  rw [hmul, hn_real]; linarith

private lemma realCount_even_mul_pow_le {k s : ℕ} (hk : 2 ≤ k) {z : ℝ}
    (hlo : (k : ℝ) ^ (2 * s) ≤ z) (hhi : z < (k : ℝ) ^ (2 * s + 1)) :
    ((Set.mixedRadixEvenSet (fun _ ↦ k)).realCount z : ℝ) * (k : ℝ) ^ s / z ≤
      2 * ((k : ℝ) + 1) / ((k : ℝ) + 2) + 1 / (k : ℝ) ^ s := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hz_pos : 0 < z := lt_of_lt_of_le (by positivity) hlo
  have hbd := natCount_mixedRadixEvenSet_const_Ico_prod_bound hk
    (Nat.le_floor (by exact_mod_cast hlo)) (floor_lt_pow_of_lt hz_pos.le hhi)
  have hR_nn : 0 ≤ 2 * ((k : ℝ) + 1) / ((k : ℝ) + 2) := by positivity
  have hprod : ((Set.mixedRadixEvenSet (fun _ ↦ k)).realCount z : ℝ) * (k : ℝ) ^ s ≤
      (2 * ((k : ℝ) + 1) / ((k : ℝ) + 2)) * z + (k : ℝ) ^ s := by
    rw [Set.realCount_eq_natCount_floor _ hz_pos.le]; nlinarith [Nat.floor_le hz_pos.le]
  have hdiv := div_le_div_of_nonneg_right hprod hz_pos.le
  rw [show ((2 * ((k : ℝ) + 1) / ((k : ℝ) + 2)) * z + (k : ℝ) ^ s) / z =
      2 * ((k : ℝ) + 1) / ((k : ℝ) + 2) + (k : ℝ) ^ s / z by field_simp] at hdiv
  have hks_le : (k : ℝ) ^ s / z ≤ 1 / (k : ℝ) ^ s := by
    rw [div_le_div_iff₀ hz_pos (by positivity)]
    calc (k : ℝ) ^ s * (k : ℝ) ^ s = (k : ℝ) ^ (2 * s) := by rw [← pow_add, ← two_mul]
      _ ≤ 1 * z := by linarith
  linarith

private lemma exists_even_pow_sq_le_lt {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 1 ≤ x) :
    ∃ s : ℕ, (k : ℝ) ^ (2 * s) ≤ x ∧ x < (k : ℝ) ^ (2 * s + 2) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  obtain ⟨N, hN⟩ := exists_nat_gt x
  let P : ℕ → Prop := fun t ↦ x < (k : ℝ) ^ (2 * (t + 1))
  have hN_pow : P N := by
    have h1 : (N : ℝ) ≤ (2 : ℝ) ^ N := by
      exact_mod_cast (Nat.lt_pow_self (a := 2) (n := N) (by decide)).le
    have h2 : (2 : ℝ) ^ N ≤ (k : ℝ) ^ (2 * (N + 1)) :=
      (pow_le_pow_left₀ (by norm_num) hkR N).trans (pow_le_pow_right₀ (by linarith) (by omega))
    dsimp only [P]; linarith
  classical
  have hex : ∃ t, P t := ⟨N, hN_pow⟩
  refine ⟨Nat.find hex, ?_, by simpa [P, mul_add] using Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with hs0 | hspos
  · rw [hs0]; simpa using hx
  · have hmin := Nat.find_min hex (Nat.sub_lt hspos zero_lt_one)
    rw [show 2 * Nat.find hex = 2 * (Nat.find hex - 1 + 1) by omega]
    simpa [P] using not_lt.mp hmin

private lemma natCount_mixedRadixEvenSet_const_sq_ge {k : ℕ} (hk : 2 ≤ k) :
    ∀ s m : ℕ, k ^ (2 * s) ≤ m → m < 2 * k ^ (2 * s) →
      m ≤ ((Set.mixedRadixEvenSet (fun _ ↦ k)).natCount m) ^ 2 := by
  intro s m hm_lo hm_hi
  let r : ℕ := m - k ^ (2 * s)
  have hr_lt : r < k ^ (2 * s) := by omega
  have hA_eq : (Set.mixedRadixEvenSet (fun _ ↦ k)).natCount m =
      k ^ s + (Set.mixedRadixEvenSet (fun _ ↦ k)).natCount r := by
    rw [show m = 1 * k ^ (2 * s) + r by omega,
      natCount_mixedRadixEvenSet_const_mul_add hk (by omega : 1 < k) hr_lt, one_mul]
  have hr_le : r ≤ 2 * k ^ s * (Set.mixedRadixEvenSet (fun _ ↦ k)).natCount r := by
    rcases eq_or_lt_of_le (Nat.zero_le r) with hr0 | hr_pos
    · rw [← hr0]; exact Nat.zero_le _
    · by_cases hs0 : s = 0
      · subst hs0; simp at hr_lt; omega
      · let N := Nat.mixedRadixEvenPrefixMax (fun _ ↦ k) s
        by_cases hrN : N ≤ r
        · rw [natCount_mixedRadixEvenSet_const_Ico hk hrN hr_lt,
            show 2 * k ^ s * k ^ s = 2 * k ^ (2 * s) by rw [mul_assoc, ← pow_add, ← two_mul]]
          omega
        · have hr_lt_N : r < N := not_le.mp hrN
          by_cases hr_small : r < k ^ (2 * (s - 1))
          · obtain ⟨t, ht_le, ht_lt⟩ := exists_even_pow_sq_le_lt hk
              (by exact_mod_cast hr_pos : (1 : ℝ) ≤ (r : ℝ))
            have ht_leN : k ^ (2 * t) ≤ r := by exact_mod_cast ht_le
            have ht_ltN : r < k ^ (2 * t + 2) := by exact_mod_cast ht_lt
            have ht_lt_s : t < s - 1 := by
              by_contra hge
              have : k ^ (2 * (s - 1)) ≤ k ^ (2 * t) := Nat.pow_le_pow_right (by omega) (by omega)
              omega
            have hA_r := natCount_mixedRadixEvenSet_const_ge_mul_pow hk (by omega : 1 < k)
              (by simpa using ht_leN : 1 * k ^ (2 * t) ≤ r)
            have hpow_le : k ^ (2 * t + 2) ≤ k ^ (s + t) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            have hmul_le :
                k ^ (s + t) ≤ 2 * k ^ s * (Set.mixedRadixEvenSet (fun _ ↦ k)).natCount r :=
              (pow_add k s t).symm ▸ (Nat.mul_le_mul_left (k ^ s) (by simpa using hA_r)).trans
                (by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide))
            omega
          · have hr_ge : k ^ (2 * (s - 1)) ≤ r := not_lt.mp hr_small
            have hr_odd : r < k ^ (2 * (s - 1) + 1) := by
              have hN_lt := mixedRadixEvenPrefixMax_const_lt_odd_pow hk (s - 1)
              rw [show s - 1 + 1 = s by omega] at hN_lt; exact lt_trans hr_lt_N hN_lt
            let j : ℕ := r / k ^ (2 * (s - 1))
            have hj_pos : 1 ≤ j := Nat.div_pos hr_ge (pow_pos (by omega) _)
            have hr_lt_j : r < (j + 1) * k ^ (2 * (s - 1)) := by
              have h1 := Nat.lt_div_mul_add (a := r) (pow_pos (by omega : 0 < k) (2 * (s - 1)))
              change r < j * k ^ (2 * (s - 1)) + k ^ (2 * (s - 1)) at h1; linarith
            have hj_lt : j < k := by
              dsimp only [j]; rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) _), ← pow_succ']
              exact hr_odd
            have hA_j := natCount_mixedRadixEvenSet_const_ge_mul_pow hk hj_lt
              (by dsimp only [j]; exact Nat.div_mul_le_self r _)
            have h1 : k * k ^ (2 * (s - 1)) = k ^ s * k ^ (s - 1) := by
              rw [← pow_succ', ← pow_add, show 2 * (s - 1) + 1 = s + (s - 1) by omega]
            exact Nat.le_of_lt (((hr_lt_j.trans_le (Nat.mul_le_mul_right _ (by nlinarith :
              j + 1 ≤ 2 * j * k))).trans_eq (by
              calc 2 * j * k * k ^ (2 * (s - 1)) = 2 * j * (k * k ^ (2 * (s - 1))) := by ring
                _ = 2 * k ^ s * (j * k ^ (s - 1)) := by rw [h1]; ring)).trans_le
              (Nat.mul_le_mul_left _ hA_j))
  rw [hA_eq, add_sq, show (k ^ s) ^ 2 = k ^ (2 * s) by rw [← pow_mul, mul_comm s 2]]
  have hm_bd : m ≤ k ^ (2 * s) + 2 * k ^ s * (Set.mixedRadixEvenSet (fun _ ↦ k)).natCount r := by
    omega
  exact hm_bd.trans (Nat.le_add_right _ _)

/-- For every integer `k ≥ 2`, the even- and odd-digit base-`k` Cantor sets have disjoint
difference sets. -/
theorem cantorBaseK_disjoint {k : ℕ} (hk : 2 ≤ k) :
    (Set.mixedRadixEvenSet (fun _ ↦ k)).AreDisjointDiffSets
      (Set.mixedRadixOddSet (fun _ ↦ k)) :=
  Set.areDisjointDiffSets_mixedRadixEvenSet_oddSet (fun _ ↦ hk)

private lemma tendsto_inv_even_pow {k : ℕ} (hk : 2 ≤ k) :
    Filter.Tendsto (fun s : ℕ ↦ 1 / (k : ℝ) ^ (2 * s)) Filter.atTop (nhds 0) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [show (fun s : ℕ ↦ 1 / (k : ℝ) ^ (2 * s)) = (fun s : ℕ ↦ (1 / (k : ℝ) ^ 2) ^ s) from
    funext fun s ↦ by rw [one_div, one_div, inv_pow, pow_mul]]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (by rw [div_lt_one (by positivity)]; nlinarith)

/-- Exact Erdős–Freud upper growth constant `SP = 2 * (k + 1) / (k + 2)` for the base-`k` Cantor
pair (`k ≥ 2`). -/
theorem cantorBaseK_sp_eq {k : ℕ} (hk : 2 ≤ k) :
    Set.erdosFreudSP (Set.mixedRadixEvenSet (fun _ ↦ k))
      (Set.mixedRadixOddSet (fun _ ↦ k)) =
      2 * ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
  let m : ℕ → ℕ := fun _ ↦ k; let A := Set.mixedRadixEvenSet m; let B := Set.mixedRadixOddSet m
  have hAB : A.AreDisjointDiffSets B := cantorBaseK_disjoint hk
  set R : ℝ := 2 * ((k : ℝ) + 1) / ((k : ℝ) + 2)
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hupper : Set.erdosFreudSP A B ≤ R := by
    have hstep : ∀ S : ℕ, Set.erdosFreudSP A B ≤ R + 1 / (k : ℝ) ^ S := fun S ↦ by
      rw [Set.erdosFreudSP_def]
      refine Filter.limsup_le_of_le hAB.isCoboundedUnder_prod_div.1
        (Filter.eventually_atTop.mpr ⟨(k : ℝ) ^ (2 * S), fun x hx ↦ ?_⟩)
      have hx1 : 1 ≤ x := (one_le_pow₀ (by linarith)).trans hx
      obtain ⟨s, hs_lo, hs_hi⟩ := exists_even_pow_sq_le_lt hk hx1
      have hSs : S ≤ s := by
        by_contra hlt
        linarith [show (k : ℝ) ^ (2 * s + 2) ≤ (k : ℝ) ^ (2 * S) from
          pow_le_pow_right₀ (by linarith) (by omega)]
      have hpow_s := one_div_le_one_div_of_le (by positivity : 0 < (k : ℝ) ^ S)
        (pow_le_pow_right₀ (by linarith) hSs)
      have hmain : (A.realCount x : ℝ) * B.realCount x / x ≤ R + 1 / (k : ℝ) ^ s := by
        have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
        by_cases hx_mid : x < (k : ℝ) ^ (2 * s + 1)
        · have hB_eq : B.realCount x = k ^ s := by
            rw [B.realCount_eq_natCount_floor hx_pos.le]
            exact natCount_mixedRadixOddSet_const_Ico hk (Nat.le_floor (by exact_mod_cast hs_lo))
              (floor_lt_pow_of_lt hx_pos.le hx_mid)
          rw [hB_eq]; push_cast; exact realCount_even_mul_pow_le hk hs_lo hx_mid
        · have hx_ge : (k : ℝ) ^ (2 * s + 1) ≤ x := not_lt.mp hx_mid
          obtain ⟨hy_lo, hy_hi⟩ := div_k_Ico_of_odd_even hk hx_ge hs_hi
          have hprod : (A.realCount x : ℝ) * B.realCount x / x =
              ((Set.mixedRadixEvenSet (fun _ ↦ k)).realCount (x / k) : ℝ) * (k : ℝ) ^ s /
                (x / k) := by
            rw [realCount_even_Ico_odd_pow hk hx_ge hs_hi, realCount_mixedRadixOddSet_const hk x]
            push_cast; rw [pow_succ']; field_simp
          rw [hprod]; exact realCount_even_mul_pow_le hk hy_lo hy_hi
      linarith
    have hinv_lim : Filter.Tendsto (fun S : ℕ ↦ R + 1 / (k : ℝ) ^ S) Filter.atTop (nhds R) := by
      simpa [one_div, inv_pow] using (tendsto_const_nhds (x := R)).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / (k : ℝ)) (by positivity)
          (by rw [div_lt_one hk_pos]; linarith))
    exact ge_of_tendsto hinv_lim (Filter.Eventually.of_forall hstep)
  have hlower : R ≤ Set.erdosFreudSP A B := by
    let x : ℕ → ℝ := fun s ↦ ((Nat.mixedRadixEvenPrefixMax m s + k ^ (2 * s) : ℕ) : ℝ)
    have hx_tendsto : Filter.Tendsto x Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]; intro b; obtain ⟨N, hN⟩ := exists_nat_ge b
      refine ⟨N, fun s hs ↦ ?_⟩
      have h1 : N ≤ k ^ (2 * s) :=
        hs.trans (le_trans (by omega : s ≤ 2 * s)
          (Nat.lt_pow_self (n := 2 * s) (by omega : 1 < k)).le)
      linarith [show (N : ℝ) ≤ x s by dsimp only [x]; exact_mod_cast h1.trans (Nat.le_add_left _ _)]
    have hval : ∀ s : ℕ, (A.realCount (x s) : ℝ) * B.realCount (x s) / x s =
        (2 * ((k : ℝ) + 1) * (k : ℝ) ^ (2 * s)) /
          (((k : ℝ) + 2) * (k : ℝ) ^ (2 * s) - 1) := fun s ↦ by
      have hA := Set.natCount_mixedRadixEvenSet_prefixMax_add_prod (m := m) (fun _ ↦ hk) s
      have hB := Set.natCount_mixedRadixOddSet_prefixMax_add_prod (m := m) (fun _ ↦ hk) s
      rw [mixedRadixProd_const] at hA hB
      have hA_val : A.realCount (x s) = 2 * k ^ s := by
        dsimp only [x]; rw [Set.realCount_natCast]; simpa [A, m] using hA
      have hB_val : B.realCount (x s) = k ^ s := by
        dsimp only [x]; rw [Set.realCount_natCast]; simpa [B, m] using hB
      have hx_mul : ((k : ℝ) + 1) * x s = ((k : ℝ) + 2) * (k : ℝ) ^ (2 * s) - 1 := by
        have hr : ((k + 1 : ℕ) : ℝ) * (Nat.mixedRadixEvenPrefixMax m s : ℝ) + 1 =
            (k : ℝ) ^ (2 * s) := by exact_mod_cast mixedRadixEvenPrefixMax_const_mul (by omega) s
        push_cast at hr; dsimp only [x]; push_cast; linarith
      have hxs_pos : 0 < x s := by
        dsimp only [x]; push_cast
        linarith [show (1 : ℝ) ≤ (k : ℝ) ^ (2 * s) from one_le_pow₀ (by linarith),
          Nat.cast_nonneg (α := ℝ) (Nat.mixedRadixEvenPrefixMax m s)]
      have hden_ne : ((k : ℝ) + 2) * (k : ℝ) ^ (2 * s) - 1 ≠ 0 := by
        have : (1 : ℝ) ≤ (k : ℝ) ^ (2 * s) := one_le_pow₀ (by linarith); nlinarith
      rw [hA_val, hB_val]; push_cast
      rw [show (2 : ℝ) * (k : ℝ) ^ s * (k : ℝ) ^ s = 2 * (k : ℝ) ^ (2 * s) by
        rw [mul_assoc, ← pow_add, ← two_mul], div_eq_div_iff hxs_pos.ne' hden_ne,
        show 2 * ((k : ℝ) + 1) * (k : ℝ) ^ (2 * s) * x s =
          2 * (k : ℝ) ^ (2 * s) * (((k : ℝ) + 1) * x s) by ring, hx_mul]
    have hlim : Filter.Tendsto
        (fun s : ℕ ↦ (A.realCount (x s) : ℝ) * B.realCount (x s) / x s)
        Filter.atTop (nhds R) := by
      rw [show (fun s : ℕ ↦ (A.realCount (x s) : ℝ) * B.realCount (x s) / x s) =
          (fun s : ℕ ↦ (2 * ((k : ℝ) + 1)) / (((k : ℝ) + 2) - 1 / (k : ℝ) ^ (2 * s))) from by
        ext s; rw [hval s]; have hks_ne : (k : ℝ) ^ (2 * s) ≠ 0 := pow_ne_zero _ hk_pos.ne'
        field_simp]
      simpa [R, Pi.div_def] using (tendsto_const_nhds (x := 2 * ((k : ℝ) + 1))).div
        ((tendsto_const_nhds (x := (k : ℝ) + 2)).sub (tendsto_inv_even_pow hk))
        (by linarith : ((k : ℝ) + 2) - 0 ≠ 0)
    exact hAB.le_erdosFreudSP_of_tendsto hx_tendsto hlim
  exact le_antisymm hupper hlower

/-- Exact Erdős–Freud lower growth constant `IN = 1 / √k` for the base-`k` Cantor pair (`k ≥ 2`). -/
theorem cantorBaseK_in_eq {k : ℕ} (hk : 2 ≤ k) :
    Set.erdosFreudIN (Set.mixedRadixEvenSet (fun _ ↦ k))
      (Set.mixedRadixOddSet (fun _ ↦ k)) =
      1 / Real.sqrt k := by
  let m : ℕ → ℕ := fun _ ↦ k; let A := Set.mixedRadixEvenSet m; let B := Set.mixedRadixOddSet m
  have hAB : A.AreDisjointDiffSets B := cantorBaseK_disjoint hk
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hsqrt_k_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hupper : Set.erdosFreudIN A B ≤ 1 / Real.sqrt k := by
    let x : ℕ → ℝ := fun s ↦ ((k ^ (2 * s + 1) - 1 : ℕ) : ℝ)
    have hval : ∀ s : ℕ, (min (A.realCount (x s)) (B.realCount (x s)) : ℝ) / Real.sqrt (x s) ≤
        1 / Real.sqrt ((k : ℝ) - 1 / (k : ℝ) ^ (2 * s)) := fun s ↦ by
      have hpow_ge : 1 ≤ k ^ (2 * s + 1) := Nat.one_le_pow _ _ (by omega)
      have hn_lo : k ^ (2 * s) ≤ k ^ (2 * s + 1) - 1 := by
        have : 2 * k ^ (2 * s) ≤ k ^ (2 * s + 1) := by
          rw [pow_succ']; exact Nat.mul_le_mul_right _ hk
        have : 1 ≤ k ^ (2 * s) := Nat.one_le_pow _ _ (by omega); omega
      have hB_eq : B.realCount (x s) = k ^ s := by
        dsimp only [x]; rw [Set.realCount_natCast]
        exact natCount_mixedRadixOddSet_const_Ico hk hn_lo (Nat.sub_lt hpow_ge zero_lt_one)
      have hxs_pos : 0 < x s := by
        dsimp only [x]
        exact_mod_cast lt_of_lt_of_le zero_lt_one (le_trans (Nat.one_le_pow _ _ (by omega)) hn_lo)
      have hxs_eq : x s = (k : ℝ) ^ (2 * s) * ((k : ℝ) - 1 / (k : ℝ) ^ (2 * s)) := by
        dsimp only [x]; rw [Nat.cast_sub hpow_ge]; push_cast
        have hne : (k : ℝ) ^ (2 * s) ≠ 0 := pow_ne_zero _ hk_pos.ne'; rw [pow_succ']; field_simp
      have hsq_eq : Real.sqrt (x s) =
          (k : ℝ) ^ s * Real.sqrt ((k : ℝ) - 1 / (k : ℝ) ^ (2 * s)) := by
        rw [hxs_eq, Real.sqrt_mul (by positivity),
          show (k : ℝ) ^ (2 * s) = ((k : ℝ) ^ s) ^ 2 by rw [← pow_mul, mul_comm s 2],
          Real.sqrt_sq (by positivity)]
      calc (min (A.realCount (x s)) (B.realCount (x s)) : ℝ) / Real.sqrt (x s)
          ≤ (k : ℝ) ^ s / Real.sqrt (x s) := div_le_div_of_nonneg_right
            (by exact_mod_cast (min_le_right _ _).trans_eq hB_eq) (Real.sqrt_pos.mpr hxs_pos).le
        _ = 1 / Real.sqrt ((k : ℝ) - 1 / (k : ℝ) ^ (2 * s)) := by
            rw [hsq_eq]; have hks_ne : (k : ℝ) ^ s ≠ 0 := pow_ne_zero _ hk_pos.ne'; field_simp
    have hlim_rhs : Filter.Tendsto
        (fun s : ℕ ↦ 1 / Real.sqrt ((k : ℝ) - 1 / (k : ℝ) ^ (2 * s)))
        Filter.atTop (nhds (1 / Real.sqrt k)) := by
      simpa [Pi.div_def] using (tendsto_const_nhds (x := (1 : ℝ))).div
        (((tendsto_const_nhds (x := (k : ℝ))).sub (tendsto_inv_even_pow hk)).sqrt)
        (by positivity : Real.sqrt ((k : ℝ) - 0) ≠ 0)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hfreq : ∃ᶠ y in Filter.atTop,
        (min (A.realCount y) (B.realCount y) : ℝ) / Real.sqrt y ≤ 1 / Real.sqrt k + ε := by
      rw [Filter.frequently_atTop]; intro M
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
        (hlim_rhs (Iic_mem_nhds (by linarith : 1 / Real.sqrt k < 1 / Real.sqrt k + ε)))
      obtain ⟨N₂, hN₂⟩ := exists_nat_ge M; let s : ℕ := max N₁ N₂ + 1
      have hx_ge : M ≤ x s := by
        have hpow := Nat.lt_pow_self (a := k) (n := 2 * s + 1) (by omega)
        have : N₂ ≤ s := le_trans (le_max_right _ _) (Nat.le_succ _)
        exact hN₂.trans (by dsimp only [x]; exact_mod_cast (by omega : N₂ ≤ k ^ (2 * s + 1) - 1))
      exact ⟨x s, hx_ge, (hval s).trans (hN₁ s (le_trans (le_max_left _ _) (Nat.le_succ _)))⟩
    rw [Set.erdosFreudIN_def]
    exact Filter.liminf_le_of_frequently_le hfreq hAB.isBoundedUnder_min_div_sqrt.2
  have hlower : 1 / Real.sqrt k ≤ Set.erdosFreudIN A B := by
    have hpt : ∀ x : ℝ, (k : ℝ) ^ 2 ≤ x → Real.sqrt (1 / (k : ℝ) - 1 / x) ≤
        (min (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x := by
      intro x hx
      have hx1 : 1 ≤ x := le_trans (by nlinarith) hx
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
      have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
      obtain ⟨s, hs_lo, hs_hi⟩ := exists_even_pow_sq_le_lt hk hx1
      rw [le_div_iff₀ hsqrt_pos, le_min_iff]
      have hsub_le_inv : Real.sqrt (1 / (k : ℝ) - 1 / x) ≤ 1 / Real.sqrt k :=
        (Real.sqrt_le_sqrt (show 1 / (k : ℝ) - 1 / x ≤ 1 / (k : ℝ) by
          linarith [show 0 ≤ 1 / x by positivity])).trans_eq
          (by rw [one_div, Real.sqrt_inv, ← one_div])
      have hinv_mul : (1 / Real.sqrt k) * Real.sqrt x = Real.sqrt (x / k) := by
        rw [one_div, Real.sqrt_div hx0.le, inv_mul_eq_div]
      by_cases hx_mid : x < (k : ℝ) ^ (2 * s + 1)
      · have hB_eq : B.realCount x = k ^ s := by
          rw [B.realCount_eq_natCount_floor hx0.le]
          exact natCount_mixedRadixOddSet_const_Ico hk (Nat.le_floor (by exact_mod_cast hs_lo))
            (floor_lt_pow_of_lt hx0.le hx_mid)
        have hA_ge : k ^ s ≤ A.realCount x := by
          rw [A.realCount_eq_natCount_floor hx0.le]
          simpa using natCount_mixedRadixEvenSet_const_ge_mul_pow hk (c := 1) (s := s)
            (by omega) (by rw [one_mul]; exact Nat.le_floor (by exact_mod_cast hs_lo))
        have hks_ge : Real.sqrt (x / k) ≤ (k : ℝ) ^ s := by
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ s)]
          refine Real.sqrt_le_sqrt ?_
          rw [div_le_iff₀ hk_pos, ← pow_mul, mul_comm s 2, ← pow_succ]; exact hx_mid.le
        have hbd := (mul_le_mul_of_nonneg_right hsub_le_inv hsqrt_pos.le).trans
          (hinv_mul ▸ hks_ge)
        exact ⟨hbd.trans (by exact_mod_cast hA_ge), hbd.trans (by exact_mod_cast hB_eq.symm.le)⟩
      · have hx_ge : (k : ℝ) ^ (2 * s + 1) ≤ x := not_lt.mp hx_mid
        have hA_ge : Real.sqrt (1 / (k : ℝ) - 1 / x) * Real.sqrt x ≤ (A.realCount x : ℝ) := by
          have hks1 : Real.sqrt (x / k) ≤ (k : ℝ) ^ (s + 1) := by
            rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ (s + 1))]
            exact Real.sqrt_le_sqrt (calc x / k ≤ x := div_le_self hx0.le (by linarith)
              _ ≤ (k : ℝ) ^ (2 * s + 2) := hs_hi.le
              _ = ((k : ℝ) ^ (s + 1)) ^ 2 := by rw [← pow_mul]; ring_nf)
          rw [realCount_even_Ico_odd_pow hk hx_ge hs_hi]; push_cast
          exact (mul_le_mul_of_nonneg_right hsub_le_inv hsqrt_pos.le).trans (hinv_mul ▸ hks1)
        have hB_ge : Real.sqrt (1 / (k : ℝ) - 1 / x) * Real.sqrt x ≤ (B.realCount x : ℝ) := by
          obtain ⟨hy_lo, hy_hi⟩ := div_k_Ico_of_odd_even hk hx_ge hs_hi
          have hy_pos : 0 < x / k := lt_of_lt_of_le (by positivity) hy_lo
          let n : ℕ := ⌊x / k⌋₊; let c : ℕ := n / k ^ (2 * s)
          have hn_lo : k ^ (2 * s) ≤ n := Nat.le_floor (by exact_mod_cast hy_lo)
          have hn_hi : n < k ^ (2 * s + 1) := floor_lt_pow_of_lt hy_pos.le hy_hi
          have hc_pos : 1 ≤ c := Nat.div_pos hn_lo (pow_pos (by omega) _)
          have hc_lt : c < k := by
            dsimp only [c]; rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) _), ← pow_succ']
            exact hn_hi
          rw [realCount_mixedRadixOddSet_const hk x, A.realCount_eq_natCount_floor hy_pos.le]
          by_cases hc2 : 2 ≤ c
          · have hn_lt_c1 : x / k < ((c + 1 : ℕ) : ℝ) * (k : ℝ) ^ (2 * s) := by
              have h1 : ((n + 1 : ℕ) : ℝ) ≤ ((c + 1 : ℕ) : ℝ) * (k : ℝ) ^ (2 * s) := by
                exact_mod_cast show n + 1 ≤ (c + 1) * k ^ (2 * s) by
                  dsimp only [c]; rw [add_mul, one_mul]
                  exact Nat.lt_div_mul_add (pow_pos (by omega) _)
              have h3 : x / k < (n : ℝ) + 1 := Nat.lt_floor_add_one (x / k)
              push_cast at h1 ⊢; linarith
            have hAn := natCount_mixedRadixEvenSet_const_ge_mul_pow hk hc_lt
              (by dsimp only [c]; exact Nat.div_mul_le_self _ _)
            have hsq_ge : ((c + 1 : ℕ) : ℝ) ≤ ((c : ℕ) : ℝ) ^ 2 := by
              have hcR : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc2
              push_cast; nlinarith
            have hsqrt_y : Real.sqrt (x / k) ≤ (c : ℝ) * (k : ℝ) ^ s := by
              rw [← Real.sqrt_sq (by positivity : 0 ≤ (c : ℝ) * (k : ℝ) ^ s)]
              exact Real.sqrt_le_sqrt (calc x / k ≤ ((c + 1 : ℕ) : ℝ) * (k : ℝ) ^ (2 * s) :=
                    hn_lt_c1.le
                _ ≤ (c : ℝ) ^ 2 * (k : ℝ) ^ (2 * s) :=
                    mul_le_mul_of_nonneg_right hsq_ge (by positivity)
                _ = ((c : ℝ) * (k : ℝ) ^ s) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm s 2])
            exact (mul_le_mul_of_nonneg_right hsub_le_inv hsqrt_pos.le).trans
              (hinv_mul ▸ (hsqrt_y.trans (by exact_mod_cast hAn)))
          · have hc1 : c = 1 := by omega
            have hn_lt2 : n < 2 * k ^ (2 * s) := by
              have h1 := Nat.lt_div_mul_add (a := n) (pow_pos (by omega : 0 < k) (2 * s))
              change n < c * k ^ (2 * s) + k ^ (2 * s) at h1; rw [hc1] at h1; linarith
            have hsqR : (n : ℝ) ≤ ((A.natCount n : ℝ)) ^ 2 := by
              exact_mod_cast natCount_mixedRadixEvenSet_const_sq_ge hk s n hn_lo hn_lt2
            have hlhs_sq : (Real.sqrt (1 / (k : ℝ) - 1 / x) * Real.sqrt x) ^ 2 ≤ (n : ℝ) := by
              rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr
                  (one_div_le_one_div_of_le hk_pos (by nlinarith))),
                Real.sq_sqrt hx0.le, show (1 / (k : ℝ) - 1 / x) * x = x / k - 1 by field_simp]
              linarith [Nat.lt_floor_add_one (x / k)]
            calc Real.sqrt (1 / (k : ℝ) - 1 / x) * Real.sqrt x
                = Real.sqrt ((Real.sqrt (1 / (k : ℝ) - 1 / x) * Real.sqrt x) ^ 2) :=
                  (Real.sqrt_sq (by positivity)).symm
              _ ≤ Real.sqrt ((A.natCount n : ℝ) ^ 2) := Real.sqrt_le_sqrt (hlhs_sq.trans hsqR)
              _ = (A.natCount n : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
        exact ⟨hA_ge, hB_ge⟩
    have hlim_lhs : Filter.Tendsto (fun x : ℝ ↦ Real.sqrt (1 / (k : ℝ) - 1 / x))
        Filter.atTop (nhds (1 / Real.sqrt k)) := by
      have hsq := ((tendsto_const_nhds (x := 1 / (k : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop Filter.tendsto_id)).sqrt
      rwa [show Real.sqrt (1 / (k : ℝ) - 0) = 1 / Real.sqrt k by
        rw [sub_zero, one_div, Real.sqrt_inv, ← one_div]] at hsq
    refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    rw [Set.erdosFreudIN_def]
    exact Filter.le_liminf_of_le hAB.isCoboundedUnder_min_div_sqrt.2
      (((hlim_lhs.eventually (Ici_mem_nhds hr)).and
        (Filter.eventually_atTop.mpr ⟨(k : ℝ) ^ 2, hpt⟩)).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2)
  exact le_antisymm hupper hlower

end CantorBaseK

end Papers.arxiv_2208_11357
