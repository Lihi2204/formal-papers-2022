module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Hong Liu, Zixiang Xu, "Stability
   Through Non-Shadows", arXiv:2212.07821v2, https://arxiv.org/abs/2212.07821v2, DOI:
   https://doi.org/10.1007/s00493-023-00053-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.KleitmanDiameter
public import PaperLib.Combinatorics.SetFamily.Snevily

/-!
# Kleitman's Isodiametric Theorem and Frankl's Symmetric-Difference Stability Theorem

This module bridges the binary-code (`α → Bool`, `hammingDist`) and set-family (`Finset α`,
`symmDiff`) representations of Hamming balls (`Finset.hammingBall` ↔ `Finset.powersetCardLe`) and
Kleitman odd-diameter balls (`Finset.kleitmanOddBall` ↔ `Finset.kleitmanOddBallFamily`), and
specializes the upstream results in `PaperLib.Combinatorics.SetFamily.KleitmanDiameter` to the
`symmDiffFamily` forms cited in Gao, Liu, and Xu (*Stability through non-shadows*, *Combinatorica*
43 (2023), 1125–1137; `main.tex`, `arXiv:2212.07821`, lines
158–175):

- `Papers.«arxiv-2212.07821».mem_hammingBall_indicator_iff`,
  `Papers.«arxiv-2212.07821».mem_kleitmanOddBall_indicator_iff`,
  `Papers.«arxiv-2212.07821».image_indicator_symmDiffFamily_powersetCardLe`,
  `Papers.«arxiv-2212.07821».image_indicator_symmDiffFamily_kleitmanOddBallFamily`,
  `Papers.«arxiv-2212.07821».image_support_hammingBall`,
  `Papers.«arxiv-2212.07821».image_support_kleitmanOddBall`: Boolean-indicator and support
  bridges between `KleitmanDiameter`'s `α → Bool` balls and `Finset.symmDiffFamily` translates of
  `Finset.powersetCardLe` and `Finset.kleitmanOddBallFamily`.
- `Papers.«arxiv-2212.07821».card_symmDiff_le_two_mul_of_mem_powersetCardLe`,
  `Papers.«arxiv-2212.07821».card_le_sum_choose_of_forall_card_symmDiff_le_two_mul`,
  `Papers.«arxiv-2212.07821».card_le_two_mul_sum_choose_pred_of_forall_card_symmDiff_le_odd`:
  Kleitman's 1966 isodiametric theorem (`d = 2 * k` and `d = 2 * k + 1`) derived from
  `Finset.card_le_kleitmanBallBound_of_card_symmDiff_le`.
- `Papers.«arxiv-2212.07821».card_le_frankl_even_of_forall_card_symmDiff_le`,
  `Papers.«arxiv-2212.07821».card_le_frankl_odd_of_forall_card_symmDiff_le`: Frankl's 2017
  symmetric-difference diameter stability theorem (`\label{thm:StabilityFrankl}`) derived from
  `Finset.card_le_kleitmanStability_even_of_card_symmDiff_le` and
  `Finset.card_le_kleitmanStability_odd_of_card_symmDiff_le`.
- `Papers.«arxiv-2212.07821».exists_nontrivial_frankl_even_attained`,
  `Papers.«arxiv-2212.07821».exists_nontrivial_frankl_odd_attained`: `[Nontrivial]` attainment
  witnesses on `Fin 4` and `Fin 5` pulled back from
  `Finset.exists_kleitmanStability_witness_fin_four` and
  `Finset.exists_kleitmanStability_witness_fin_five`.

## Source correspondence

- `main.tex` (lines 158–166): Kleitman's isodiametric theorem
  (`Papers.«arxiv-2212.07821».card_le_sum_choose_of_forall_card_symmDiff_le_two_mul`,
  `Papers.«arxiv-2212.07821».card_le_two_mul_sum_choose_pred_of_forall_card_symmDiff_le_odd`).
- `main.tex`, Theorem 1.7 (lines 169–175):
  `Papers.«arxiv-2212.07821».card_le_frankl_even_of_forall_card_symmDiff_le`,
  `Papers.«arxiv-2212.07821».card_le_frankl_odd_of_forall_card_symmDiff_le`.
-/

public section

namespace Papers.arxiv_2212_07821

open Finset
open scoped symmDiff

/-! ### 1. Cube-to-set-family bridges for Hamming and Kleitman odd balls -/

section CubeFamilyBridge

private lemma boolSupport_injective {α : Type*} [Fintype α] :
    Function.Injective (fun v : α → Bool ↦ univ.filter fun i ↦ v i = true) := by
  classical
  intro u v huv
  funext i
  have hmem := Finset.ext_iff.mp huv i
  simp only [mem_filter, mem_univ, true_and] at hmem
  cases hu : u i <;> cases hv : v i <;> simp_all

private lemma card_symmDiff_boolSupport {α : Type*} [Fintype α] [DecidableEq α] (u v : α → Bool) :
    #((univ.filter fun i ↦ u i = true) ∆ (univ.filter fun i ↦ v i = true)) = hammingDist u v := by
  rw [hammingDist]
  congr 1
  ext i
  simp only [mem_symmDiff, mem_filter, mem_univ, true_and]
  cases u i <;> cases v i <;> decide

/-- Indicator equivalence between translated radius-`k` Hamming balls in `Finset α` and
`Finset.hammingBall` in `α → Bool`. -/
theorem mem_hammingBall_indicator_iff {α : Type*} [Fintype α] [DecidableEq α]
    (S A : Finset α) (k : ℕ) :
    (fun i ↦ decide (i ∈ A)) ∈ hammingBall (fun i ↦ decide (i ∈ S)) k ↔
      A ∈ symmDiffFamily S (powersetCardLe k univ) := by
  rw [mem_hammingBall, mem_symmDiffFamily_iff_symmDiff_mem, mem_powersetCardLe,
    and_iff_right (subset_univ _), hammingDist]
  have heq : (univ.filter fun i ↦ decide (i ∈ S) ≠ decide (i ∈ A)) = A ∆ S := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_symmDiff]
    by_cases hiS : i ∈ S <;> by_cases hiA : i ∈ A <;> simp [hiS, hiA]
  rw [heq]

/-- Indicator equivalence between translated Kleitman odd-diameter balls
`symmDiffFamily S (kleitmanOddBallFamily y k)` in `Finset α` and `Finset.kleitmanOddBall` in
`α → Bool`. -/
theorem mem_kleitmanOddBall_indicator_iff {α : Type*} [Fintype α] [DecidableEq α]
    (S A : Finset α) (y : α) (k : ℕ) :
    (fun i ↦ decide (i ∈ A)) ∈ kleitmanOddBall (fun i ↦ decide (i ∈ S)) y k ↔
      A ∈ symmDiffFamily S (kleitmanOddBallFamily y k) := by
  rw [mem_kleitmanOddBall, mem_symmDiffFamily_iff_symmDiff_mem, mem_kleitmanOddBallFamily]
  have heq : ((univ.erase y).filter fun i ↦ decide (i ∈ S) ≠ decide (i ∈ A)) = (A ∆ S).erase y := by
    ext i
    simp only [mem_filter, mem_erase, mem_univ, and_true, mem_symmDiff]
    by_cases hiy : i = y <;> by_cases hiS : i ∈ S <;> by_cases hiA : i ∈ A <;>
      simp [hiy, hiS, hiA]
  rw [heq]

/-- Under the Boolean indicator map `X ↦ fun i ↦ decide (i ∈ X)`,
`symmDiffFamily S (powersetCardLe k univ)` maps onto `Finset.hammingBall`. -/
theorem image_indicator_symmDiffFamily_powersetCardLe {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (k : ℕ) :
    (symmDiffFamily S (powersetCardLe k univ)).image (fun X i ↦ decide (i ∈ X)) =
      hammingBall (fun i ↦ decide (i ∈ S)) k := by
  ext v
  simp only [mem_image]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact (mem_hammingBall_indicator_iff S A k).mpr hA
  · intro hv
    refine ⟨univ.filter fun i ↦ v i = true, ?_, funext fun i ↦ by simp⟩
    refine (mem_hammingBall_indicator_iff S _ k).mp ?_
    have hind : (fun i ↦ decide (i ∈ univ.filter fun j ↦ v j = true)) = v :=
      funext fun i ↦ by simp
    rwa [hind]

/-- Under the Boolean indicator map `X ↦ fun i ↦ decide (i ∈ X)`,
`symmDiffFamily S (kleitmanOddBallFamily y k)` maps onto `Finset.kleitmanOddBall`. -/
theorem image_indicator_symmDiffFamily_kleitmanOddBallFamily {α : Type*} [Fintype α]
    [DecidableEq α] (S : Finset α) (y : α) (k : ℕ) :
    (symmDiffFamily S (kleitmanOddBallFamily y k)).image (fun X i ↦ decide (i ∈ X)) =
      kleitmanOddBall (fun i ↦ decide (i ∈ S)) y k := by
  ext v
  simp only [mem_image]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact (mem_kleitmanOddBall_indicator_iff S A y k).mpr hA
  · intro hv
    refine ⟨univ.filter fun i ↦ v i = true, ?_, funext fun i ↦ by simp⟩
    refine (mem_kleitmanOddBall_indicator_iff S _ y k).mp ?_
    have hind : (fun i ↦ decide (i ∈ univ.filter fun j ↦ v j = true)) = v :=
      funext fun i ↦ by simp
    rwa [hind]

/-- Under the support map `v ↦ univ.filter (fun i ↦ v i = true)`, `Finset.hammingBall c k` maps
onto `symmDiffFamily (univ.filter fun i ↦ c i = true) (powersetCardLe k univ)`. -/
theorem image_support_hammingBall {α : Type*} [Fintype α] [DecidableEq α]
    (c : α → Bool) (k : ℕ) :
    (hammingBall c k).image (fun v ↦ univ.filter fun i ↦ v i = true) =
      symmDiffFamily (univ.filter fun i ↦ c i = true) (powersetCardLe k univ) := by
  let S := univ.filter fun i ↦ c i = true
  have hc : (fun i ↦ decide (i ∈ S)) = c := funext fun i ↦ by simp [S]
  ext A
  simp only [mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine (mem_hammingBall_indicator_iff S _ k).mp ?_
    have hind : (fun i ↦ decide (i ∈ univ.filter fun j ↦ v j = true)) = v :=
      funext fun i ↦ by simp
    rwa [hind, hc]
  · intro hA
    refine ⟨fun i ↦ decide (i ∈ A), ?_, by ext i; simp⟩
    rw [← hc]
    exact (mem_hammingBall_indicator_iff S A k).mpr hA

/-- Under the support map `v ↦ univ.filter (fun i ↦ v i = true)`, `Finset.kleitmanOddBall c y k`
maps onto `symmDiffFamily (univ.filter fun i ↦ c i = true) (kleitmanOddBallFamily y k)`. -/
theorem image_support_kleitmanOddBall {α : Type*} [Fintype α] [DecidableEq α]
    (c : α → Bool) (y : α) (k : ℕ) :
    (kleitmanOddBall c y k).image (fun v ↦ univ.filter fun i ↦ v i = true) =
      symmDiffFamily (univ.filter fun i ↦ c i = true) (kleitmanOddBallFamily y k) := by
  let S := univ.filter fun i ↦ c i = true
  have hc : (fun i ↦ decide (i ∈ S)) = c := funext fun i ↦ by simp [S]
  ext A
  simp only [mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine (mem_kleitmanOddBall_indicator_iff S _ y k).mp ?_
    have hind : (fun i ↦ decide (i ∈ univ.filter fun j ↦ v j = true)) = v :=
      funext fun i ↦ by simp
    rwa [hind, hc]
  · intro hA
    refine ⟨fun i ↦ decide (i ∈ A), ?_, by ext i; simp⟩
    rw [← hc]
    exact (mem_kleitmanOddBall_indicator_iff S A y k).mpr hA

end CubeFamilyBridge

/-! ### 2. Kleitman's isodiametric theorem and Frankl's stability theorem -/

section KleitmanAndFrankl

/-- Every pair of members `A, B ∈ powersetCardLe k X` has symmetric-difference cardinality at most
`2 * k`. -/
theorem card_symmDiff_le_two_mul_of_mem_powersetCardLe {α : Type*} [DecidableEq α]
    {k : ℕ} {X A B : Finset α} (hA : A ∈ powersetCardLe k X) (hB : B ∈ powersetCardLe k X) :
    #(A ∆ B) ≤ 2 * k := by
  rw [mem_powersetCardLe] at hA hB
  exact (card_le_card symmDiff_subset_union).trans ((card_union_le A B).trans (by omega))

/-- **Kleitman's Isodiametric Theorem (Even Diameter)**: if `2 * k < Fintype.card α` and every pair
`A, B ∈ ℱ` satisfies `#(A ∆ B) ≤ 2 * k`, then
`#ℱ ≤ ∑ i ∈ range (k + 1), (Fintype.card α).choose i`. -/
theorem card_le_sum_choose_of_forall_card_symmDiff_le_two_mul {α : Type*} [Fintype α]
    [DecidableEq α] {k : ℕ} (hk : 2 * k < Fintype.card α) {ℱ : Finset (Finset α)}
    (hd : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A ∆ B) ≤ 2 * k) :
    #ℱ ≤ ∑ i ∈ range (k + 1), (Fintype.card α).choose i := by
  simpa [kleitmanBallBound_two_mul] using card_le_kleitmanBallBound_of_card_symmDiff_le hk hd

/-- **Kleitman's Isodiametric Theorem (Odd Diameter)**: if `2 * k + 1 < Fintype.card α` and every
pair `A, B ∈ ℱ` satisfies `#(A ∆ B) ≤ 2 * k + 1`, then
`#ℱ ≤ 2 * ∑ i ∈ range (k + 1), (Fintype.card α - 1).choose i`. -/
theorem card_le_two_mul_sum_choose_pred_of_forall_card_symmDiff_le_odd {α : Type*} [Fintype α]
    [DecidableEq α] {k : ℕ} (hk : 2 * k + 1 < Fintype.card α) {ℱ : Finset (Finset α)}
    (hd : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A ∆ B) ≤ 2 * k + 1) :
    #ℱ ≤ 2 * ∑ i ∈ range (k + 1), (Fintype.card α - 1).choose i := by
  simpa [kleitmanBallBound_two_mul_add_one] using
    card_le_kleitmanBallBound_of_card_symmDiff_le hk hd

/-- **Frankl's Symmetric-Difference Stability Theorem (Even Diameter)**: if
`2 * k + 2 ≤ Fintype.card α`, every pair `A, B ∈ ℱ` satisfies `#(A ∆ B) ≤ 2 * k`, and `ℱ` is not
contained in any translate `symmDiffFamily S (powersetCardLe k univ)`, then
`#ℱ ≤ ∑ i ∈ range (k + 1), (Fintype.card α).choose i - (Fintype.card α - k - 1).choose k + 1`. -/
theorem card_le_frankl_even_of_forall_card_symmDiff_le {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hn : 2 * k + 2 ≤ Fintype.card α) {ℱ : Finset (Finset α)}
    (hd : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A ∆ B) ≤ 2 * k)
    (hnot : ∀ S : Finset α, ¬ ℱ ⊆ symmDiffFamily S (powersetCardLe k univ)) :
    #ℱ ≤ ∑ i ∈ range (k + 1), (Fintype.card α).choose i -
      (Fintype.card α - k - 1).choose k + 1 := by
  refine card_le_kleitmanStability_even_of_card_symmDiff_le hn hd fun ⟨S, hS⟩ ↦ hnot S ?_
  intro A hA
  exact mem_symmDiffFamily_iff_symmDiff_mem.mpr
    (mem_powersetCardLe.mpr ⟨subset_univ _, hS A hA⟩)

/-- **Frankl's Symmetric-Difference Stability Theorem (Odd Diameter)**: if
`2 * k + 3 ≤ Fintype.card α`, every pair `A, B ∈ ℱ` satisfies `#(A ∆ B) ≤ 2 * k + 1`, and `ℱ` is
not contained in any translate `symmDiffFamily S (kleitmanOddBallFamily y k)`, then
`#ℱ ≤ 2 * ∑ i ∈ range (k + 1), (Fintype.card α - 1).choose i -
(Fintype.card α - k - 2).choose k + 1`. -/
theorem card_le_frankl_odd_of_forall_card_symmDiff_le {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hn : 2 * k + 3 ≤ Fintype.card α) {ℱ : Finset (Finset α)}
    (hd : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A ∆ B) ≤ 2 * k + 1)
    (hnot : ∀ (S : Finset α) (y : α), ¬ ℱ ⊆ symmDiffFamily S (kleitmanOddBallFamily y k)) :
    #ℱ ≤ 2 * ∑ i ∈ range (k + 1), (Fintype.card α - 1).choose i -
      (Fintype.card α - k - 2).choose k + 1 := by
  refine card_le_kleitmanStability_odd_of_card_symmDiff_le hn hd fun ⟨S, y, hS⟩ ↦ hnot S y ?_
  intro A hA
  exact mem_symmDiffFamily_iff_symmDiff_mem.mpr (mem_kleitmanOddBallFamily.mpr (hS A hA))

end KleitmanAndFrankl

/-! ### 3. Nontrivial attainment witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on `Fin 4` (`k = 1`, `2 * 1 + 2 = 4`) attaining Frankl's
even-diameter stability bound `#ℱ = 4 = ∑ i ∈ range 2, 4.choose i - 2.choose 1 + 1`, pulled back
from `Finset.exists_kleitmanStability_witness_fin_four`. -/
theorem exists_nontrivial_frankl_even_attained :
    Nontrivial (Fin 4) ∧
      ∃ ℱ : Finset (Finset (Fin 4)),
        (∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A ∆ B) ≤ 2 * 1) ∧
        (∀ S : Finset (Fin 4), ¬ ℱ ⊆ symmDiffFamily S (powersetCardLe 1 univ)) ∧
        #ℱ = ∑ i ∈ range (1 + 1), (Fintype.card (Fin 4)).choose i -
          (Fintype.card (Fin 4) - 1 - 1).choose 1 + 1 := by
  obtain ⟨hnt, A, hdiam, hnot, hcard, _⟩ := exists_kleitmanStability_witness_fin_four
  let supp : (Fin 4 → Bool) → Finset (Fin 4) := fun v ↦ univ.filter fun i ↦ v i = true
  refine ⟨hnt, A.image supp, ?_, ?_, ?_⟩
  · intro X hX Y hY
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hX
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hY
    rw [card_symmDiff_boolSupport]
    exact hdiam u hu v hv
  · intro S hsub
    refine hnot ⟨fun i ↦ decide (i ∈ S), fun v hv ↦ ?_⟩
    rw [← image_indicator_symmDiffFamily_powersetCardLe S 1]
    exact mem_image.mpr ⟨supp v, hsub (mem_image_of_mem supp hv), funext fun i ↦ by simp [supp]⟩
  · rw [card_image_of_injective A boolSupport_injective]
    exact hcard

/-- Concrete `[Nontrivial]` witness on `Fin 5` (`k = 1`, `2 * 1 + 3 = 5`) attaining Frankl's
odd-diameter stability bound `#ℱ = 9 = 2 * ∑ i ∈ range 2, 4.choose i - 2.choose 1 + 1`, pulled
back from `Finset.exists_kleitmanStability_witness_fin_five`. -/
theorem exists_nontrivial_frankl_odd_attained :
    Nontrivial (Fin 5) ∧
      ∃ ℱ : Finset (Finset (Fin 5)),
        (∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A ∆ B) ≤ 2 * 1 + 1) ∧
        (∀ (S : Finset (Fin 5)) (y : Fin 5),
          ¬ ℱ ⊆ symmDiffFamily S (kleitmanOddBallFamily y 1)) ∧
        #ℱ = 2 * ∑ i ∈ range (1 + 1), (Fintype.card (Fin 5) - 1).choose i -
          (Fintype.card (Fin 5) - 1 - 2).choose 1 + 1 := by
  obtain ⟨hnt, A, hdiam, hnot, hcard, _⟩ := exists_kleitmanStability_witness_fin_five
  let supp : (Fin 5 → Bool) → Finset (Fin 5) := fun v ↦ univ.filter fun i ↦ v i = true
  refine ⟨hnt, A.image supp, ?_, ?_, ?_⟩
  · intro X hX Y hY
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hX
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hY
    rw [card_symmDiff_boolSupport]
    exact hdiam u hu v hv
  · intro S y hsub
    refine hnot ⟨fun i ↦ decide (i ∈ S), y, fun v hv ↦ ?_⟩
    rw [← image_indicator_symmDiffFamily_kleitmanOddBallFamily S y 1]
    exact mem_image.mpr ⟨supp v, hsub (mem_image_of_mem supp hv), funext fun i ↦ by simp [supp]⟩
  · rw [card_image_of_injective A boolSupport_injective]
    exact hcard

end Witnesses

end Papers.arxiv_2212_07821
