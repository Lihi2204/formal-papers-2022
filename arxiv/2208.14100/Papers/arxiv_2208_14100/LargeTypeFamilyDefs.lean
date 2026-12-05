module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Moscariello, "On the boundedness of
   the type of an almost Gorenstein monomial curve in $\mathbb{A}^5$", arXiv:2208.14100,
   https://arxiv.org/abs/2208.14100, DOI: https://doi.org/10.1080/00927872.2022.2131803.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Singularity.WeierstrassSemigroup
public import PaperLib.NumberTheory.NumericalSemigroup.PseudoFrobenius

import Mathlib.Data.Finset.Card

/-!
# Fröberg–Gottlieb–Häggkvist Family: Generators and Candidate Pseudo-Frobenius Set

This module defines the Fröberg–Gottlieb–Häggkvist embedding-dimension-`4` family
`fghSemigroup n r = ⟨s, s + 3, s + 3 * n + 1, s + 3 * n + 2⟩` (`s = r * (3 * n + 2) + 3`)
cited in `Remark ` (item 2, `main.tex:105–107`), proves it is a numerical
semigroup of embedding dimension `4`, defines the candidate pseudo-Frobenius set `fghPFSet n r`
of cardinality `3 * n + 2`, and proves that none of its elements lie in `fghSemigroup n r`.

## Source correspondence

- `main.tex` lines 103–108 ( item 2):
  `fghBase`, `fghSemigroup`, `isNumericalSemigroup_fghSemigroup`,
  `minimalGenerators_fghSemigroup`, `embeddingDimension_fghSemigroup`, `fghCandidateA`,
  `fghCandidateB`, `fghCandidateC`, `fghPFSet`, `card_fghPFSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_14100

section DefinitionAndGenerators

/-- Base generator `s = r * (3 * n + 2) + 3` for the Fröberg–Gottlieb–Häggkvist family. -/
def fghBase (n r : ℕ) : ℕ :=
  r * (3 * n + 2) + 3

/-- Definitional unfolding of `fghBase`. -/
theorem fghBase_def (n r : ℕ) : fghBase n r = r * (3 * n + 2) + 3 := by
  rfl

/-- The Fröberg–Gottlieb–Häggkvist submonoid
`⟨s, s + 3, s + 3 * n + 1, s + 3 * n + 2⟩` where `s = fghBase n r`. -/
def fghSemigroup (n r : ℕ) : AddSubmonoid ℕ :=
  AddSubmonoid.closure
    {fghBase n r, fghBase n r + 3, fghBase n r + 3 * n + 1, fghBase n r + 3 * n + 2}

/-- Definitional unfolding of `fghSemigroup`. -/
theorem fghSemigroup_def (n r : ℕ) :
    fghSemigroup n r = AddSubmonoid.closure
      {fghBase n r, fghBase n r + 3, fghBase n r + 3 * n + 1, fghBase n r + 3 * n + 2} := by
  rfl

/-- Membership characterization for `fghSemigroup n r`. -/
theorem mem_fghSemigroup_iff (n r x : ℕ) :
    x ∈ fghSemigroup n r ↔
      ∃ a b c d : ℕ,
        x = a * fghBase n r + b * (fghBase n r + 3) +
          c * (fghBase n r + 3 * n + 1) + d * (fghBase n r + 3 * n + 2) := by
  constructor
  · intro hx
    refine AddSubmonoid.closure_induction ?_ ?_ ?_ hx
    · rintro y (rfl | rfl | rfl | rfl)
      · exact ⟨1, 0, 0, 0, by simp⟩
      · exact ⟨0, 1, 0, 0, by simp⟩
      · exact ⟨0, 0, 1, 0, by simp⟩
      · exact ⟨0, 0, 0, 1, by simp⟩
    · exact ⟨0, 0, 0, 0, by simp⟩
    · rintro y z _ _ ⟨a₁, b₁, c₁, d₁, rfl⟩ ⟨a₂, b₂, c₂, d₂, rfl⟩
      refine ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, d₁ + d₂, ?_⟩
      ring
  · rintro ⟨a, b, c, d, rfl⟩
    have h0 : fghBase n r ∈ fghSemigroup n r := AddSubmonoid.subset_closure (by simp)
    have h1 : fghBase n r + 3 ∈ fghSemigroup n r := AddSubmonoid.subset_closure (by simp)
    have h2 : fghBase n r + 3 * n + 1 ∈ fghSemigroup n r := AddSubmonoid.subset_closure (by simp)
    have h3 : fghBase n r + 3 * n + 2 ∈ fghSemigroup n r := AddSubmonoid.subset_closure (by simp)
    refine (fghSemigroup n r).add_mem
      ((fghSemigroup n r).add_mem
        ((fghSemigroup n r).add_mem ?_ ?_) ?_) ?_
    · simpa [smul_eq_mul] using (fghSemigroup n r).nsmul_mem h0 a
    · simpa [smul_eq_mul] using (fghSemigroup n r).nsmul_mem h1 b
    · simpa [smul_eq_mul] using (fghSemigroup n r).nsmul_mem h2 c
    · simpa [smul_eq_mul] using (fghSemigroup n r).nsmul_mem h3 d

/-- Every `fghSemigroup n r` is a numerical semigroup. -/
theorem isNumericalSemigroup_fghSemigroup (n r : ℕ) :
    (fghSemigroup n r).IsNumericalSemigroup := by
  have hcop : Nat.Coprime (fghBase n r + 3 * n + 1) (fghBase n r + 3 * n + 2) := by
    rw [show fghBase n r + 3 * n + 2 = (fghBase n r + 3 * n + 1) + 1 by omega]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hpair :
      (AddSubmonoid.closure
        {fghBase n r + 3 * n + 1, fghBase n r + 3 * n + 2}).IsNumericalSemigroup :=
    (AddSubmonoid.isNumericalSemigroup_closure_pair_iff _ _).mpr hcop
  rw [AddSubmonoid.isNumericalSemigroup_iff_exists_bound] at hpair ⊢
  obtain ⟨C, hC⟩ := hpair
  have hle :
      AddSubmonoid.closure
        {fghBase n r + 3 * n + 1, fghBase n r + 3 * n + 2} ≤ fghSemigroup n r := by
    refine AddSubmonoid.closure_le.mpr ?_
    rintro x (rfl | rfl)
    · exact AddSubmonoid.subset_closure (by simp)
    · exact AddSubmonoid.subset_closure (by simp)
  exact ⟨C, fun k hk ↦ hle (hC k hk)⟩

/-- Lower bound `(3 * n + 2) ^ 2 + 3 ≤ fghBase n r` when `3 * n + 2 ≤ r`. -/
theorem fghBase_gt (n r : ℕ) (hr : 3 * n + 2 ≤ r) :
    (3 * n + 2) ^ 2 + 3 ≤ fghBase n r := by
  rw [fghBase_def]
  have hmul : (3 * n + 2) ^ 2 ≤ r * (3 * n + 2) := by
    rw [sq]
    exact Nat.mul_le_mul_right _ hr
  omega

/-- Minimal generating set of `fghSemigroup n r` for `n ≥ 2` and `r ≥ 3 * n + 2`. -/
theorem minimalGenerators_fghSemigroup {n r : ℕ} (hn : 2 ≤ n) (hr : 3 * n + 2 ≤ r) :
    (fghSemigroup n r).minimalGenerators =
      {fghBase n r, fghBase n r + 3, fghBase n r + 3 * n + 1, fghBase n r + 3 * n + 2} := by
  have hs_lb := fghBase_gt n r hr
  have hs_pos : 0 < fghBase n r := by omega
  have hmin_sub := AddSubmonoid.minimalGenerators_subset_of_closure_eq (fghSemigroup_def n r).symm
  refine Set.Subset.antisymm hmin_sub ?_
  have hge_s : ∀ x ∈ fghSemigroup n r, 0 < x → fghBase n r ≤ x := by
    intro x hx hxpos
    obtain ⟨a, b, c, d, rfl⟩ := (mem_fghSemigroup_iff n r x).mp hx
    by_cases hsum : a + b + c + d = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      have hc : c = 0 := by omega
      have hd : d = 0 := by omega
      subst ha hb hc hd
      simp at hxpos
    · have : 1 ≤ a + b + c + d := Nat.pos_of_ne_zero hsum
      nlinarith
  have hlt2s : fghBase n r + 3 * n + 2 < 2 * fghBase n r := by
    have hsq : 3 * n + 2 < (3 * n + 2) ^ 2 + 3 := by nlinarith
    omega
  rintro x (rfl | rfl | rfl | rfl)
  · rw [AddSubmonoid.mem_minimalGenerators_iff, AddSubmonoid.isMinimalGenerator_iff]
    refine ⟨AddSubmonoid.subset_closure (by simp), hs_pos, fun a ha b hb hap hb_p hab ↦ ?_⟩
    have := hge_s a ha hap
    have := hge_s b hb hb_p
    omega
  · rw [AddSubmonoid.mem_minimalGenerators_iff, AddSubmonoid.isMinimalGenerator_iff]
    refine ⟨AddSubmonoid.subset_closure (by simp), by omega, fun a ha b hb hap hb_p hab ↦ ?_⟩
    have := hge_s a ha hap
    have := hge_s b hb hb_p
    omega
  · rw [AddSubmonoid.mem_minimalGenerators_iff, AddSubmonoid.isMinimalGenerator_iff]
    refine ⟨AddSubmonoid.subset_closure (by simp), by omega, fun a ha b hb hap hb_p hab ↦ ?_⟩
    have := hge_s a ha hap
    have := hge_s b hb hb_p
    omega
  · rw [AddSubmonoid.mem_minimalGenerators_iff, AddSubmonoid.isMinimalGenerator_iff]
    refine ⟨AddSubmonoid.subset_closure (by simp), by omega, fun a ha b hb hap hb_p hab ↦ ?_⟩
    have := hge_s a ha hap
    have := hge_s b hb hb_p
    omega

/-- For `n ≥ 2` and `r ≥ 3 * n + 2`, `fghSemigroup n r` has embedding dimension `4`. -/
theorem embeddingDimension_fghSemigroup {n r : ℕ} (hn : 2 ≤ n) (hr : 3 * n + 2 ≤ r) :
    (fghSemigroup n r).embeddingDimension = 4 := by
  rw [AddSubmonoid.embeddingDimension_def, minimalGenerators_fghSemigroup hn hr]
  have h1 : fghBase n r ∉
      ({fghBase n r + 3, fghBase n r + 3 * n + 1, fghBase n r + 3 * n + 2} : Set ℕ) := by
    simp; omega
  have h2 : fghBase n r + 3 ∉
      ({fghBase n r + 3 * n + 1, fghBase n r + 3 * n + 2} : Set ℕ) := by
    simp; omega
  have h3 : fghBase n r + 3 * n + 1 ∉ ({fghBase n r + 3 * n + 2} : Set ℕ) := by simp
  rw [Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2,
    Set.ncard_insert_of_notMem h3, Set.ncard_singleton]

end DefinitionAndGenerators

section CandidateSetAndNonMembership

/-- First type of candidate pseudo-Frobenius number in `fghSemigroup n r`. -/
def fghCandidateA (n r : ℕ) : ℕ :=
  (2 * n - 1) * fghBase n r + 6 * n

/-- Definitional unfolding of `fghCandidateA`. -/
theorem fghCandidateA_def (n r : ℕ) :
    fghCandidateA n r = (2 * n - 1) * fghBase n r + 6 * n := by
  rfl

/-- Second family of candidate pseudo-Frobenius numbers in `fghSemigroup n r`. -/
def fghCandidateB (n r j : ℕ) : ℕ :=
  (n + 1 + 2 * j) * fghBase n r + (9 * n + 2 + 9 * n * j + 3 * j)

/-- Definitional unfolding of `fghCandidateB`. -/
theorem fghCandidateB_def (n r j : ℕ) :
    fghCandidateB n r j = (n + 1 + 2 * j) * fghBase n r + (9 * n + 2 + 9 * n * j + 3 * j) := by
  rfl

/-- Third family of candidate pseudo-Frobenius numbers in `fghSemigroup n r`. -/
def fghCandidateC (n r c : ℕ) : ℕ :=
  (r + 1) * fghBase n r + 3 * n - (c + 1)

/-- Definitional unfolding of `fghCandidateC`. -/
theorem fghCandidateC_def (n r c : ℕ) :
    fghCandidateC n r c = (r + 1) * fghBase n r + 3 * n - (c + 1) := by
  rfl

/-- Explicit finite set of `3 * n + 2` pseudo-Frobenius candidates for `fghSemigroup n r`. -/
def fghPFSet (n r : ℕ) : Finset ℤ :=
  insert (fghCandidateA n r : ℤ)
    (((Finset.range (n - 1)).image fun j ↦ (fghCandidateB n r j : ℤ)) ∪
      (((Finset.range (n + 1)).image fun k ↦ (fghCandidateC n r (3 * k) : ℤ)) ∪
        ((Finset.range (n + 1)).image fun k ↦ (fghCandidateC n r (3 * k + 1) : ℤ))))

/-- Definitional unfolding of `fghPFSet`. -/
theorem fghPFSet_def (n r : ℕ) :
    fghPFSet n r = insert (fghCandidateA n r : ℤ)
      (((Finset.range (n - 1)).image fun j ↦ (fghCandidateB n r j : ℤ)) ∪
        (((Finset.range (n + 1)).image fun k ↦ (fghCandidateC n r (3 * k) : ℤ)) ∪
          ((Finset.range (n + 1)).image fun k ↦ (fghCandidateC n r (3 * k + 1) : ℤ)))) := by
  rfl

/-- Cardinality of `fghPFSet n r` for `n ≥ 2` and `r ≥ 3 * n + 2`. -/
theorem card_fghPFSet {n r : ℕ} (hn : 2 ≤ n) (hr : 3 * n + 2 ≤ r) :
    (fghPFSet n r).card = 3 * n + 2 := by
  have hs_lb := fghBase_gt n r hr
  have hs_pos : 0 < fghBase n r := by omega
  have hs_gt_6n : 6 * n < fghBase n r := by
    have : 6 * n < (3 * n + 2) ^ 2 + 3 := by nlinarith
    omega
  let S_B := (Finset.range (n - 1)).image fun j ↦ (fghCandidateB n r j : ℤ)
  let S_C0 := (Finset.range (n + 1)).image fun k ↦ (fghCandidateC n r (3 * k) : ℤ)
  let S_C1 := (Finset.range (n + 1)).image fun k ↦ (fghCandidateC n r (3 * k + 1) : ℤ)
  have hB_inj : Set.InjOn (fun j ↦ (fghCandidateB n r j : ℤ)) (Finset.range (n - 1)) := by
    intro j₁ _ j₂ _ heq
    dsimp only at heq
    have hnat : fghCandidateB n r j₁ = fghCandidateB n r j₂ := Int.ofNat.inj heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : (n + 1 + 2 * j₁) * fghBase n r < (n + 1 + 2 * j₂) * fghBase n r :=
        Nat.mul_lt_mul_of_pos_right (by omega) hs_pos
      have h2 : 9 * n + 2 + 9 * n * j₁ + 3 * j₁ < 9 * n + 2 + 9 * n * j₂ + 3 * j₂ := by
        have : 9 * n * j₁ ≤ 9 * n * j₂ := Nat.mul_le_mul_left _ hlt.le
        omega
      dsimp [fghCandidateB] at hnat
      omega
    · have h1 : (n + 1 + 2 * j₂) * fghBase n r < (n + 1 + 2 * j₁) * fghBase n r :=
        Nat.mul_lt_mul_of_pos_right (by omega) hs_pos
      have h2 : 9 * n + 2 + 9 * n * j₂ + 3 * j₂ < 9 * n + 2 + 9 * n * j₁ + 3 * j₁ := by
        have : 9 * n * j₂ ≤ 9 * n * j₁ := Nat.mul_le_mul_left _ hlt.le
        omega
      dsimp [fghCandidateB] at hnat
      omega
  have hC_inj : ∀ {c₁ c₂ : ℕ}, c₁ ≤ 3 * n + 1 → c₂ ≤ 3 * n + 1 →
      (fghCandidateC n r c₁ : ℤ) = (fghCandidateC n r c₂ : ℤ) → c₁ = c₂ := by
    intro c₁ c₂ hc₁ hc₂ heq
    have hnat : fghCandidateC n r c₁ = fghCandidateC n r c₂ := Int.ofNat.inj heq
    have hprod : 3 * n + 2 ≤ (r + 1) * fghBase n r := by
      calc 3 * n + 2 ≤ r + 1 := by omega
        _ = (r + 1) * 1 := (mul_one _).symm
        _ ≤ (r + 1) * fghBase n r := Nat.mul_le_mul_left _ hs_pos
    dsimp [fghCandidateC] at hnat
    omega
  have hC0_card : S_C0.card = n + 1 := by
    rw [Finset.card_image_of_injOn ?_, Finset.card_range]
    intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    have := hC_inj (c₁ := 3 * k₁) (c₂ := 3 * k₂) (by omega) (by omega) heq
    omega
  have hC1_card : S_C1.card = n + 1 := by
    rw [Finset.card_image_of_injOn ?_, Finset.card_range]
    intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    have := hC_inj (c₁ := 3 * k₁ + 1) (c₂ := 3 * k₂ + 1) (by omega) (by omega) heq
    omega
  have hC_disj : Disjoint S_C0 S_C1 := by
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    rcases Finset.mem_image.mp hz0 with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hz1 with ⟨k₂, hk₂, heq⟩
    rw [Finset.mem_range] at hk₁ hk₂
    have := hC_inj (c₁ := 3 * k₂ + 1) (c₂ := 3 * k₁) (by omega) (by omega) heq
    omega
  have hB_card : S_B.card = n - 1 := by
    rw [Finset.card_image_of_injOn hB_inj, Finset.card_range]
  have hB_ub : ∀ j ∈ Finset.range (n - 1),
      fghCandidateB n r j < (3 * n - 1) * fghBase n r := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hj_le : j ≤ n - 2 := by omega
    have h9nj : 9 * n * j ≤ 9 * n * (n - 2) := Nat.mul_le_mul_left _ hj_le
    have hsq : 9 * n + 2 + 9 * n * (n - 2) + 3 * (n - 2) < (3 * n + 2) ^ 2 + 3 := by
      zify [hn]
      nlinarith
    have hu_lt : 9 * n + 2 + 9 * n * j + 3 * j < fghBase n r := by omega
    have hmul : (n + 1 + 2 * j) * fghBase n r + fghBase n r ≤ (3 * n - 1) * fghBase n r := by
      calc (n + 1 + 2 * j) * fghBase n r + fghBase n r
          = (n + 1 + 2 * j + 1) * fghBase n r := by ring
        _ ≤ (3 * n - 1) * fghBase n r := Nat.mul_le_mul_right _ (by omega)
    dsimp [fghCandidateB]
    omega
  have hC_lb : ∀ c ≤ 3 * n + 1, (3 * n + 2) * fghBase n r ≤ fghCandidateC n r c := by
    intro c hc
    have h3 : (3 * n + 3) * fghBase n r ≤ (r + 1) * fghBase n r :=
      Nat.mul_le_mul_right _ (by omega)
    have hstep : (3 * n + 2) * fghBase n r + fghBase n r = (3 * n + 3) * fghBase n r := by ring
    have hsq : 3 * n + 2 < (3 * n + 2) ^ 2 + 3 := by nlinarith
    dsimp [fghCandidateC]
    omega
  have hBC_disj : Disjoint S_B (S_C0 ∪ S_C1) := by
    rw [Finset.disjoint_left]
    intro z hzB hzC
    rcases Finset.mem_image.mp hzB with ⟨j, hj, rfl⟩
    have hlt := hB_ub j hj
    have hmono : (3 * n - 1) * fghBase n r ≤ (3 * n + 2) * fghBase n r :=
      Nat.mul_le_mul_right _ (by omega)
    rcases Finset.mem_union.mp hzC with hz0 | hz1
    · rcases Finset.mem_image.mp hz0 with ⟨k, hk, heq⟩
      rw [Finset.mem_range] at hk
      have hge := hC_lb (3 * k) (by omega)
      have heq_nat : fghCandidateC n r (3 * k) = fghCandidateB n r j := Int.ofNat.inj heq
      omega
    · rcases Finset.mem_image.mp hz1 with ⟨k, hk, heq⟩
      rw [Finset.mem_range] at hk
      have hge := hC_lb (3 * k + 1) (by omega)
      have heq_nat : fghCandidateC n r (3 * k + 1) = fghCandidateB n r j := Int.ofNat.inj heq
      omega
  have hfA_nmem : (fghCandidateA n r : ℤ) ∉ S_B ∪ (S_C0 ∪ S_C1) := by
    intro hmem
    rcases Finset.mem_union.mp hmem with hzB | hzC
    · rcases Finset.mem_image.mp hzB with ⟨j, hj, heq⟩
      rw [Finset.mem_range] at hj
      have hnat : fghCandidateB n r j = fghCandidateA n r := Int.ofNat.inj heq
      dsimp [fghCandidateB, fghCandidateA] at hnat
      have h9nj : 9 * n * j ≤ 9 * n * (n - 2) := Nat.mul_le_mul_left _ (by omega)
      have hsq : 9 * n + 2 + 9 * n * (n - 2) + 3 * (n - 2) < (3 * n + 2) ^ 2 + 3 := by
        zify [hn]
        nlinarith
      have huB_lt : 9 * n + 2 + 9 * n * j + 3 * j < fghBase n r := by omega
      have hne_coeff : n + 1 + 2 * j ≠ 2 * n - 1 := by
        intro hcoeff
        rw [hcoeff] at hnat
        omega
      rcases lt_or_gt_of_ne hne_coeff with hlt | hlt
      · have h1 : (n + 1 + 2 * j) * fghBase n r + fghBase n r ≤ (2 * n - 1) * fghBase n r := by
          calc (n + 1 + 2 * j) * fghBase n r + fghBase n r
              = (n + 1 + 2 * j + 1) * fghBase n r := by ring
            _ ≤ (2 * n - 1) * fghBase n r := Nat.mul_le_mul_right _ (by omega)
        omega
      · have h1 : (2 * n - 1) * fghBase n r + fghBase n r ≤ (n + 1 + 2 * j) * fghBase n r := by
          calc (2 * n - 1) * fghBase n r + fghBase n r
              = (2 * n - 1 + 1) * fghBase n r := by ring
            _ ≤ (n + 1 + 2 * j) * fghBase n r := Nat.mul_le_mul_right _ (by omega)
        omega
    · have h1 : (2 * n - 1) * fghBase n r + fghBase n r ≤ (3 * n + 2) * fghBase n r := by
        calc (2 * n - 1) * fghBase n r + fghBase n r
            = (2 * n - 1 + 1) * fghBase n r := by ring
          _ ≤ (3 * n + 2) * fghBase n r := Nat.mul_le_mul_right _ (by omega)
      have hfA_lt : fghCandidateA n r < (3 * n + 2) * fghBase n r := by
        dsimp [fghCandidateA]; omega
      rcases Finset.mem_union.mp hzC with hz0 | hz1
      · rcases Finset.mem_image.mp hz0 with ⟨k, hk, heq⟩
        rw [Finset.mem_range] at hk
        have hge := hC_lb (3 * k) (by omega)
        have hnat : fghCandidateC n r (3 * k) = fghCandidateA n r := Int.ofNat.inj heq
        omega
      · rcases Finset.mem_image.mp hz1 with ⟨k, hk, heq⟩
        rw [Finset.mem_range] at hk
        have hge := hC_lb (3 * k + 1) (by omega)
        have hnat : fghCandidateC n r (3 * k + 1) = fghCandidateA n r := Int.ofNat.inj heq
        omega
  change (insert (fghCandidateA n r : ℤ) (S_B ∪ (S_C0 ∪ S_C1))).card = 3 * n + 2
  rw [Finset.card_insert_of_notMem hfA_nmem, Finset.card_union_of_disjoint hBC_disj,
    Finset.card_union_of_disjoint hC_disj, hB_card, hC0_card, hC1_card]
  omega

/-- General criterion ruling out `K₀ * fghBase n r + u₀ ∈ fghSemigroup n r` from same-degree
obstructions. -/
theorem fgh_not_mem_of_rep_bound {n r K₀ u₀ : ℕ} (hn : 2 ≤ n) (hr : 3 * n + 2 ≤ r)
    (hK₀ : K₀ ≤ r + 1) (hu₀ : u₀ < fghBase n r)
    (h_sameK : ∀ a b c d : ℕ,
      a + b + c + d = K₀ → 3 * b + (3 * n + 1) * c + (3 * n + 2) * d = u₀ → False) :
    K₀ * fghBase n r + u₀ ∉ fghSemigroup n r := by
  intro hmem
  have hs_lb := fghBase_gt n r hr
  obtain ⟨a, b, c, d, heq⟩ := (mem_fghSemigroup_iff n r _).mp hmem
  let K := a + b + c + d
  let u := 3 * b + (3 * n + 1) * c + (3 * n + 2) * d
  have hrewrite : K * fghBase n r + u = K₀ * fghBase n r + u₀ := by
    have h1 : a * fghBase n r + b * (fghBase n r + 3) + c * (fghBase n r + 3 * n + 1) +
        d * (fghBase n r + 3 * n + 2) = K * fghBase n r + u := by
      dsimp [K, u]; ring
    rw [← h1, ← heq]
  have hu_le : u ≤ (3 * n + 2) * K := by
    have hb : 3 * b ≤ (3 * n + 2) * b := Nat.mul_le_mul_right b (by omega)
    have hc : (3 * n + 1) * c ≤ (3 * n + 2) * c := Nat.mul_le_mul_right c (by omega)
    have hK_mul : (3 * n + 2) * K =
        (3 * n + 2) * a + (3 * n + 2) * b + (3 * n + 2) * c + (3 * n + 2) * d := by
      dsimp [K]; ring
    dsimp [u]
    omega
  rcases lt_trichotomy K K₀ with hlt | hK | hgt
  · have hstep : fghBase n r ≤ (K₀ - K) * fghBase n r :=
      Nat.le_mul_of_pos_left _ (by omega)
    have hs_eq : fghBase n r = (3 * n + 2) * r + 3 := by rw [fghBase_def, Nat.mul_comm]
    have hmul_le : (3 * n + 2) * K ≤ (3 * n + 2) * r := Nat.mul_le_mul_left _ (by omega)
    have hmul_sub : (K₀ - K) * fghBase n r + K * fghBase n r = K₀ * fghBase n r := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hlt.le]
    omega
  · have hu_eq : u = u₀ := by rw [hK] at hrewrite; omega
    exact h_sameK a b c d hK hu_eq
  · have h1 : (K₀ + 1) * fghBase n r ≤ K * fghBase n r := Nat.mul_le_mul_right _ hgt
    have h2 : K₀ * fghBase n r + fghBase n r = (K₀ + 1) * fghBase n r := by ring
    omega

/-- None of the candidates `fghCandidateA n r` lie in `fghSemigroup n r`. -/
theorem fghCandidateA_notMem {n r : ℕ} (hn : 2 ≤ n) (hr : 3 * n + 2 ≤ r) :
    fghCandidateA n r ∉ fghSemigroup n r := by
  have hs_lb := fghBase_gt n r hr
  have hu0 : 6 * n < fghBase n r := by
    have : 6 * n < (3 * n + 2) ^ 2 + 3 := by nlinarith
    omega
  refine fgh_not_mem_of_rep_bound hn hr (K₀ := 2 * n - 1) (u₀ := 6 * n)
    (by omega) hu0 fun a b c d hK hu ↦ ?_
  by_cases hcd : 2 ≤ c + d
  · have h1 : (3 * n + 1) * 2 ≤ (3 * n + 1) * (c + d) := Nat.mul_le_mul_left _ hcd
    have h2 : (3 * n + 1) * (c + d) = (3 * n + 1) * c + (3 * n + 1) * d := by ring
    have h3 : (3 * n + 1) * d ≤ (3 * n + 2) * d := Nat.mul_le_mul_right _ (by omega)
    omega
  · have hcd' : c + d = 0 ∨ c + d = 1 := by omega
    rcases hcd' with h0 | h1
    · have hc0 : c = 0 := by omega
      have hd0 : d = 0 := by omega
      subst hc0 hd0
      omega
    · rcases (show c = 1 ∧ d = 0 ∨ c = 0 ∧ d = 1 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega

/-- None of the candidates `fghCandidateB n r j` (`j < n - 1`) lie in `fghSemigroup n r`. -/
theorem fghCandidateB_notMem {n r j : ℕ} (hn : 2 ≤ n) (hr : 3 * n + 2 ≤ r) (hj : j < n - 1) :
    fghCandidateB n r j ∉ fghSemigroup n r := by
  have hs_lb := fghBase_gt n r hr
  have hj_le : j ≤ n - 2 := by omega
  have h9nj : 9 * n * j ≤ 9 * n * (n - 2) := Nat.mul_le_mul_left _ hj_le
  have hsq : 9 * n + 2 + 9 * n * (n - 2) + 3 * (n - 2) < (3 * n + 2) ^ 2 + 3 := by
    zify [hn]
    nlinarith
  have hu_lt : 9 * n + 2 + 9 * n * j + 3 * j < fghBase n r := by omega
  refine fgh_not_mem_of_rep_bound hn hr (K₀ := n + 1 + 2 * j)
    (u₀ := 9 * n + 2 + 9 * n * j + 3 * j) (by omega) hu_lt fun a b c d hK hu ↦ ?_
  have hsum : 3 * (b + c + d) ≤ 3 * (n + 1 + 2 * j) := by omega
  have hc_split : (3 * n + 1) * c = 3 * c + (3 * n - 2) * c := by
    zify [show 2 ≤ 3 * n by omega]; ring
  have hd_split : (3 * n + 2) * d = 3 * d + (3 * n - 1) * d := by
    zify [show 1 ≤ 3 * n by omega]; ring
  have h3 : 3 * (b + c + d) + (3 * n - 2) * c + (3 * n - 1) * d =
      9 * n + 2 + 9 * n * j + 3 * j := by omega
  by_cases hcd : c + d ≤ 3 * j + 2
  · have hc_le : (3 * n - 2) * c ≤ (3 * n - 1) * c := Nat.mul_le_mul_right _ (by omega)
    have hadd : (3 * n - 1) * c + (3 * n - 1) * d = (3 * n - 1) * (c + d) := by ring
    have hmul : (3 * n - 1) * (c + d) ≤ (3 * n - 1) * (3 * j + 2) := Nat.mul_le_mul_left _ hcd
    have hid : 3 * (n + 1 + 2 * j) + (3 * n - 1) * (3 * j + 2) =
        9 * n + 1 + 9 * n * j + 3 * j := by
      zify [show 1 ≤ 3 * n by omega]; ring
    omega
  · have hcd_ge : 3 * j + 3 ≤ c + d := by omega
    have h1 : (3 * n + 1) * (3 * j + 3) ≤ (3 * n + 1) * (c + d) := Nat.mul_le_mul_left _ hcd_ge
    have h2 : (3 * n + 1) * (c + d) = (3 * n + 1) * c + (3 * n + 1) * d := by ring
    have h3d : (3 * n + 1) * d ≤ (3 * n + 2) * d := Nat.mul_le_mul_right _ (by omega)
    have hid : (3 * n + 1) * (3 * j + 3) = 9 * n + 3 + 9 * n * j + 3 * j := by ring
    omega

/-- None of the candidates `fghCandidateC n r c` (`c ≤ 3 * n + 1`, `c % 3 ∈ {0, 1}`) lie in
`fghSemigroup n r`. -/
theorem fghCandidateC_notMem {n r c : ℕ} (hn : 2 ≤ n) (hr : 3 * n + 2 ≤ r)
    (hc_le : c ≤ 3 * n + 1) (hc_mod : c % 3 = 0 ∨ c % 3 = 1) :
    fghCandidateC n r c ∉ fghSemigroup n r := by
  intro hmem
  have hs_lb := fghBase_gt n r hr
  have hs_eq : fghBase n r = r * (3 * n + 2) + 3 := fghBase_def n r
  obtain ⟨a, b, c', d', heq⟩ := (mem_fghSemigroup_iff n r _).mp hmem
  let K := a + b + c' + d'
  let u := 3 * b + (3 * n + 1) * c' + (3 * n + 2) * d'
  have hK_eq : fghCandidateC n r c = K * fghBase n r + u := by
    have hR : a * fghBase n r + b * (fghBase n r + 3) + c' * (fghBase n r + 3 * n + 1) +
        d' * (fghBase n r + 3 * n + 2) = K * fghBase n r + u := by
      dsimp [K, u]; ring
    rw [heq, hR]
  have hfC_int : (fghCandidateC n r c : ℤ) =
      ((r + 1 : ℤ) * (fghBase n r : ℤ)) + (3 * (n : ℤ) - 1 - c) := by
    have hprod : 3 * n + 2 ≤ (r + 1) * fghBase n r := by
      calc 3 * n + 2 ≤ r + 1 := by omega
        _ = (r + 1) * 1 := (mul_one _).symm
        _ ≤ (r + 1) * fghBase n r := Nat.mul_le_mul_left _ (by omega)
    have hsub : c + 1 ≤ (r + 1) * fghBase n r + 3 * n := by omega
    dsimp [fghCandidateC]
    zify [hsub]
    ring
  have hu_le : u ≤ (3 * n + 2) * K := by
    have hb : 3 * b ≤ (3 * n + 2) * b := Nat.mul_le_mul_right b (by omega)
    have hc' : (3 * n + 1) * c' ≤ (3 * n + 2) * c' := Nat.mul_le_mul_right c' (by omega)
    have hK_mul : (3 * n + 2) * K =
        (3 * n + 2) * a + (3 * n + 2) * b + (3 * n + 2) * c' + (3 * n + 2) * d' := by
      dsimp [K]; ring
    dsimp [u]
    omega
  rcases lt_trichotomy K (r + 1) with hlt | hKr | hgt
  · have hKle : K ≤ r := by omega
    have h1 : fghBase n r ≤ (r + 1 - K) * fghBase n r := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : (3 * n + 2) * K ≤ (3 * n + 2) * r := Nat.mul_le_mul_left _ hKle
    have hcomm : (3 * n + 2) * r = r * (3 * n + 2) := Nat.mul_comm _ _
    have h_u_lt_nat : u + 3 ≤ fghBase n r := by omega
    have h_u_lt : (u : ℤ) + 3 ≤ fghBase n r := by exact_mod_cast h_u_lt_nat
    have h_int : (((r + 1 - K : ℕ) : ℤ) * (fghBase n r : ℤ)) + (3 * (n : ℤ) - 1 - c) = u := by
      have hK_z :
          (K : ℤ) * fghBase n r + u = (r + 1 : ℤ) * fghBase n r + (3 * (n : ℤ) - 1 - c) := by
        have h := congrArg (Nat.cast (R := ℤ)) hK_eq
        push_cast at h
        linarith [h, hfC_int]
      have hsub_z : ((r + 1 - K : ℕ) : ℤ) = (r + 1 : ℤ) - K := by omega
      rw [hsub_z]
      linarith
    have h_diff_ge : (fghBase n r : ℤ) ≤ ((r + 1 - K : ℕ) : ℤ) * fghBase n r := by exact_mod_cast h1
    omega
  · have hK_z : (K : ℤ) = r + 1 := by exact_mod_cast hKr
    have hu_int : (u : ℤ) = 3 * (n : ℤ) - 1 - c := by
      have h := congrArg (Nat.cast (R := ℤ)) hK_eq
      push_cast at h
      rw [hK_z, hfC_int] at h
      linarith
    have hc'_zero : c' = 0 := by
      by_contra hne
      have h1 : 1 ≤ c' := Nat.pos_of_ne_zero hne
      have hmul : (3 * n + 1) * 1 ≤ (3 * n + 1) * c' := Nat.mul_le_mul_left _ h1
      have : 3 * n + 1 ≤ u := by dsimp [u]; omega
      omega
    have hd'_zero : d' = 0 := by
      by_contra hne
      have h1 : 1 ≤ d' := Nat.pos_of_ne_zero hne
      have hmul : (3 * n + 2) * 1 ≤ (3 * n + 2) * d' := Nat.mul_le_mul_left _ h1
      have : 3 * n + 2 ≤ u := by dsimp [u]; omega
      omega
    subst hc'_zero hd'_zero
    have hu_b : u = 3 * b := by simp [u]
    rcases hc_mod with hm | hm <;> omega
  · have h1 : (r + 2) * fghBase n r ≤ K * fghBase n r := Nat.mul_le_mul_right _ hgt
    have h2 : (r + 1) * fghBase n r + fghBase n r = (r + 2) * fghBase n r := by ring
    have h_fC_lt : (fghCandidateC n r c : ℤ) < (r + 2 : ℤ) * fghBase n r := by
      have h3n_lt : 3 * (n : ℤ) - 1 - c < fghBase n r := by
        have : 3 * n < (3 * n + 2) ^ 2 + 3 := by nlinarith
        omega
      linarith
    have hK_z : ((K : ℤ) * fghBase n r + u : ℤ) = fghCandidateC n r c := by
      exact_mod_cast hK_eq.symm
    have h1_z : (r + 2 : ℤ) * fghBase n r ≤ (K : ℤ) * fghBase n r := by exact_mod_cast h1
    omega

end CandidateSetAndNonMembership

end Papers.arxiv_2208_14100
