module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baian Liu, JiaYan Yap, "Longest and
   Shortest Factorizations in Embedding Dimension Three", arXiv:2209.12113,
   https://arxiv.org/abs/2209.12113, DOI: https://doi.org/10.2140/involve.2023.16.673. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.NumericalSemigroup.Apery
public import PaperLib.NumberTheory.NumericalSemigroup.Betti
public import PaperLib.NumberTheory.NumericalSemigroup.ExtremalFactorization
public import Mathlib.Data.Matrix.Basic

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sections 1 and 2 (Part 1): Betti Elements, Column Addition, and Apéry Generator Recovery

This file formalizes Section 1 and the first part of Section 2 of Baian Liu and JiaYan Yap,
*Longest and Shortest Factorizations in Embedding Dimension Three* (`arXiv:2209.12113`, *Involve*
16 (2023) 673–688), building directly on `TauCeti.NumberTheory.NumericalSemigroup.Basic` and the
`PaperLib` modules `Apery`, `ExtremalFactorization`, and `Betti`.

## Source Mapping

- §1 Theorem 1.2 (Barron–O'Neill–Pelayo) & Proposition 1.3 (Chapman–O'Neill):
  `barron_oneill_pelayo_maxLength`, `barron_oneill_pelayo_minimalLength`,
  `chapman_oneill_embeddingDimension_two`.
- §2 Proposition 2.2 (`Prop:FormOfBettiElts`), Theorem 2.3 (`Thm:2BettiForm`), Remark 2.4, and
  pairwise-coprime remark: `formOfBettiElts`, `twoBettiForm`, `oneBettiForm_of_pairwise_coprime`,
  `card_bettiElements_eq_three_of_pairwise_coprime`.
- §2 Lemma 2.5 (`Lemma:ColumnAdd`, repaired with `|Betti(S)| = 3`) & Lemma 2.7:
  `minRelCoeff_pos_of_card_bettiElements_eq_three`, `minRelCoeff_lt_minRelMult`,
  `minRelFactorization_unique`, `columnAdd`.
- §2 Lemma 2.8 (`Lem:RecoverGeneratorsFromBetti3`):
  `zeroMatrixGen`, `bettiRelMatrix3`, and `recoverGeneratorsFromBetti3`.
-/

@[expose] public section

open AddSubmonoid

namespace Papers.arxiv_2209_12113

/-! ### Section 1 & Section 2 background exports -/

section SectionOneTwoExports

/-- For a numerical semigroup `S` of positive embedding dimension `k ≥ 1`,
`L(x + n_0) = L(x) + 1` whenever `x > (n_0 - 1) n_{k-1} - n_0` (in `ℤ`). -/
theorem barron_oneill_pelayo_maxLength {S : AddSubmonoid ℕ}
    (h1 : 0 < S.embeddingDimension) {x : ℕ} (hx : x ∈ S)
    (hgt : ((S.orderedMinGen ⟨0, h1⟩ : ℤ) - 1) * S.orderedMinGen ⟨S.embeddingDimension - 1,
      by omega⟩ -
      S.orderedMinGen ⟨0, h1⟩ < x) :
    S.maxFactLength (x + S.orderedMinGen ⟨0, h1⟩) = S.maxFactLength x + 1 :=
  S.maxFactLength_add_orderedMinGen_zero_of_lt h1 hx hgt

/-- For a numerical semigroup `S` of embedding dimension `k ≥ 2`,
`ℓ(x + n_{k-1}) = ℓ(x) + 1` whenever `x > (n_{k-1} - 1) n_{k-2} - n_{k-1}` (in `ℤ`). -/
theorem barron_oneill_pelayo_minimalLength {S : AddSubmonoid ℕ}
    (h2 : 2 ≤ S.embeddingDimension) {x : ℕ} (hx : x ∈ S)
    (hgt : ((S.orderedMinGen ⟨S.embeddingDimension - 1, by omega⟩ : ℤ) - 1) *
      S.orderedMinGen ⟨S.embeddingDimension - 2, by omega⟩ -
      S.orderedMinGen ⟨S.embeddingDimension - 1, by omega⟩ < x) :
    S.minimalLength (x + S.orderedMinGen ⟨S.embeddingDimension - 1, by omega⟩) =
      S.minimalLength x + 1 :=
  S.minimalLength_add_orderedMinGen_last_of_lt h2 hx hgt

/-- For a numerical semigroup of embedding dimension two, `L(x + n_0) = L(x) + 1` and
`ℓ(x + n_1) = ℓ(x) + 1` hold for all `x ∈ S`. -/
theorem chapman_oneill_embeddingDimension_two {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (h2 : S.embeddingDimension = 2) {x : ℕ} (hx : x ∈ S) :
    S.maxFactLength (x + S.orderedMinGen ⟨0, by omega⟩) = S.maxFactLength x + 1 ∧
      S.minimalLength (x + S.orderedMinGen ⟨1, by omega⟩) = S.minimalLength x + 1 :=
  ⟨S.maxFactLength_add_orderedMinGen_zero_of_embeddingDimension_eq_two hS h2 hx,
   S.minimalLength_add_orderedMinGen_one_of_embeddingDimension_eq_two hS h2 hx⟩

/-- For a numerical semigroup `S` of embedding dimension three,
`Betti(S) = {c_0 n_0, c_1 n_1, c_2 n_2}`. -/
theorem formOfBettiElts {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3) :
    S.factBettiElements =
      {S.minRelMult ⟨0, by omega⟩ * S.orderedMinGen ⟨0, by omega⟩,
       S.minRelMult ⟨1, by omega⟩ * S.orderedMinGen ⟨1, by omega⟩,
       S.minRelMult ⟨2, by omega⟩ * S.orderedMinGen ⟨2, by omega⟩} :=
  factBettiElements_eq_of_embeddingDimension_eq_three h3

/-- For a numerical semigroup `S` of embedding dimension three, `|Betti(S)| ≤ 2` if and only if
`{n_0, n_1, n_2} = {a m_1, a m_2, b m_1 + c m_2}` with `1 < m_1 < m_2`, `gcd(m_1, m_2) = 1`,
`a ≥ 2`, `b + c ≥ 2`, and `gcd(a, b m_1 + c m_2) = 1`. -/
theorem twoBettiForm {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (h3 : S.embeddingDimension = 3) :
    S.factBettiElements.ncard ≤ 2 ↔
      ∃ a b c m₁ m₂ : ℕ,
        1 < m₁ ∧ m₁ < m₂ ∧ m₁.Coprime m₂ ∧ 2 ≤ a ∧ 2 ≤ b + c ∧
        a.Coprime (b * m₁ + c * m₂) ∧
        S.minimalGenerators = {a * m₁, a * m₂, b * m₁ + c * m₂} :=
  card_factBettiElements_le_two_iff hS h3

/-- Any triple `{s_2 s_3, s_1 s_3, s_1 s_2}` with pairwise coprime integers `1 < s_2 < s_1` and
`2 ≤ s_3` satisfies the at-most-two-Betti parameter conditions via
`a = s_3`, `m_1 = s_2`, `m_2 = s_1`, `b = s_1`, `c = 0`. -/
theorem oneBettiForm_of_pairwise_coprime {s₁ s₂ s₃ : ℕ}
    (hs₂ : 1 < s₂) (hs₂₁ : s₂ < s₁) (hs₃ : 2 ≤ s₃)
    (h12 : s₁.Coprime s₂) (h13 : s₁.Coprime s₃) (h23 : s₂.Coprime s₃) :
    ∃ a b c m₁ m₂ : ℕ,
      1 < m₁ ∧ m₁ < m₂ ∧ m₁.Coprime m₂ ∧ 2 ≤ a ∧ 2 ≤ b + c ∧
      a.Coprime (b * m₁ + c * m₂) ∧
      ({s₂ * s₃, s₁ * s₃, s₁ * s₂} : Set ℕ) = {a * m₁, a * m₂, b * m₁ + c * m₂} := by
  refine ⟨s₃, s₁, 0, s₂, s₁, hs₂, hs₂₁, h12.symm, hs₃, by omega, ?_, ?_⟩
  · simpa [Nat.coprime_mul_iff_right] using ⟨h13.symm, h23.symm⟩
  · ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, zero_mul, add_zero]
    rw [mul_comm s₃ s₂, mul_comm s₃ s₁]

/-- Pairwise coprimality of the three minimal generators forces `|Betti(S)| = 3`. -/
theorem card_bettiElements_eq_three_of_pairwise_coprime {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (h3 : S.embeddingDimension = 3)
    (hcop : ∀ i j : Fin S.embeddingDimension, i ≠ j →
      (S.orderedMinGen i).Coprime (S.orderedMinGen j)) :
    S.factBettiElements.ncard = 3 :=
  AddSubmonoid.card_factBettiElements_eq_three_of_pairwise_coprime hS h3 hcop

end SectionOneTwoExports

/-! ### Finite `Fin 3` helpers -/

section FinThreeHelpers

private lemma fin3_cases' {n : ℕ} (h3 : n = 3) (i : Fin n) :
    i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ ∨ i = ⟨2, by omega⟩ := by
  have hi : i.1 < 3 := h3 ▸ i.2
  by_cases h0 : i.1 = 0
  · exact Or.inl (Fin.ext h0)
  · by_cases h1 : i.1 = 1
    · exact Or.inr (Or.inl (Fin.ext h1))
    · exact Or.inr (Or.inr (Fin.ext (show i.1 = 2 by omega)))

private lemma fin3_other_two' {n : ℕ} (h3 : n = 3) (i : Fin n) :
    ∃ j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      ∀ l : Fin n, l = i ∨ l = j ∨ l = k := by
  let e0 : Fin n := ⟨0, by omega⟩
  let e1 : Fin n := ⟨1, by omega⟩
  let e2 : Fin n := ⟨2, by omega⟩
  have h01 : e0 ≠ e1 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [e0, e1] at hv; omega
  have h02 : e0 ≠ e2 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [e0, e2] at hv; omega
  have h12 : e1 ≠ e2 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [e1, e2] at hv; omega
  rcases fin3_cases' h3 i with rfl | rfl | rfl
  · exact ⟨e1, e2, h01, h02, h12, fun l ↦ fin3_cases' h3 l⟩
  · exact ⟨e0, e2, h01.symm, h12, h02, fun l ↦ by
      rcases fin3_cases' h3 l with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)⟩
  · exact ⟨e0, e1, h02.symm, h12.symm, h01, fun l ↦ by
      rcases fin3_cases' h3 l with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h⟩

private lemma fin3_third {n : ℕ} (h3 : n = 3) {i j : Fin n} (hij : i ≠ j) :
    ∃ k : Fin n, i ≠ k ∧ j ≠ k ∧ ∀ l : Fin n, l = i ∨ l = j ∨ l = k := by
  obtain ⟨p, q, hip, hiq, hpq, hcov⟩ := fin3_other_two' h3 i
  rcases hcov j with rfl | rfl | rfl
  · exact (hij rfl).elim
  · exact ⟨q, hiq, hpq, hcov⟩
  · exact ⟨p, hip, hpq.symm, fun l ↦ by
      rcases hcov l with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)⟩

private lemma fin3_sum_perm' {n : ℕ} (h3 : n = 3) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (f : Fin n → ℕ) :
    (∑ l : Fin n, f l) = f i + f j + f k := by
  have huniv : (Finset.univ : Finset (Fin n)) = {i, j, k} := by
    ext l
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨p, q, hip, hiq, hpq, hcov⟩ := fin3_other_two' h3 i
    rcases hcov j with rfl | rfl | rfl
    · exact (hij rfl).elim
    · rcases hcov k with rfl | rfl | rfl
      · exact (hik rfl).elim
      · exact (hjk rfl).elim
      · exact hcov l
    · rcases hcov k with rfl | rfl | rfl
      · exact (hik rfl).elim
      · rcases hcov l with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      · exact (hjk rfl).elim
  rw [huniv, Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
    Finset.sum_singleton]
  ring

/-- Helper: `|Betti(S)| = 3` implies the three Betti elements `c_i n_i` are pairwise distinct. -/
theorem minRelMult_mul_minGen_ne_of_card_bettiElements_eq_three {S : AddSubmonoid ℕ}
    (h3 : S.embeddingDimension = 3) (hB : S.factBettiElements.ncard = 3)
    {i j : Fin S.embeddingDimension} (hij : i ≠ j) :
    S.minRelMult i * S.orderedMinGen i ≠ S.minRelMult j * S.orderedMinGen j := by
  intro heq
  rw [factBettiElements_eq_of_embeddingDimension_eq_three h3] at hB
  let e0 : Fin S.embeddingDimension := ⟨0, by omega⟩
  let e1 : Fin S.embeddingDimension := ⟨1, by omega⟩
  let e2 : Fin S.embeddingDimension := ⟨2, by omega⟩
  have hpair : ∃ x y : ℕ,
      ({S.minRelMult e0 * S.orderedMinGen e0, S.minRelMult e1 * S.orderedMinGen e1,
        S.minRelMult e2 * S.orderedMinGen e2} : Set ℕ) = {x, y} := by
    rcases fin3_cases' h3 i with rfl | rfl | rfl <;>
      rcases fin3_cases' h3 j with rfl | rfl | rfl
    · exact (hij rfl).elim
    · exact ⟨S.minRelMult e1 * S.orderedMinGen e1, S.minRelMult e2 * S.orderedMinGen e2, by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        dsimp [e0, e1, e2]; rw [heq]; tauto⟩
    · exact ⟨S.minRelMult e1 * S.orderedMinGen e1, S.minRelMult e2 * S.orderedMinGen e2, by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        dsimp [e0, e1, e2]; rw [heq]; tauto⟩
    · exact ⟨S.minRelMult e0 * S.orderedMinGen e0, S.minRelMult e2 * S.orderedMinGen e2, by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        dsimp [e0, e1, e2]; rw [heq]; tauto⟩
    · exact (hij rfl).elim
    · exact ⟨S.minRelMult e0 * S.orderedMinGen e0, S.minRelMult e2 * S.orderedMinGen e2, by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        dsimp [e0, e1, e2]; rw [heq]; tauto⟩
    · exact ⟨S.minRelMult e0 * S.orderedMinGen e0, S.minRelMult e1 * S.orderedMinGen e1, by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        dsimp [e0, e1, e2]; rw [heq]; tauto⟩
    · exact ⟨S.minRelMult e0 * S.orderedMinGen e0, S.minRelMult e1 * S.orderedMinGen e1, by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        dsimp [e0, e1, e2]; rw [heq]; tauto⟩
    · exact (hij rfl).elim
  obtain ⟨x, y, hxy⟩ := hpair
  dsimp only [e0, e1, e2] at hxy
  rw [hxy] at hB
  have hle : ({x, y} : Set ℕ).ncard ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
  omega

/-- Helper: `c_i n_i = r_{ij} n_j + r_{ik} n_k` for distinct `i, j, k`. -/
theorem minRelMult_mul_minGen_eq_add {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3)
    {i j k : Fin S.embeddingDimension} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    S.minRelMult i * S.orderedMinGen i =
      S.minRelCoeff i j * S.orderedMinGen j + S.minRelCoeff i k * S.orderedMinGen k := by
  have h2 : 2 ≤ S.embeddingDimension := by omega
  have hsum := S.minRelMult_mul_orderedMinGen_eq_sum h2 i
  rw [fin3_sum_perm' h3 hij hik hjk] at hsum
  simp only [minRelCoeff_self, zero_mul, zero_add] at hsum
  exact hsum

end FinThreeHelpers

/-! ### Lemma 2.7, bounds, uniqueness, and repaired `Lemma:ColumnAdd` -/

section PositiveRelationMatrix

/-- If `e(S) = 3` and `|Betti(S)| = 3`, then every off-diagonal minimal relation coefficient
`r_{ij}` (`i ≠ j`) is strictly positive. -/
theorem minRelCoeff_pos_of_card_bettiElements_eq_three {S : AddSubmonoid ℕ}
    (h3 : S.embeddingDimension = 3) (hB : S.factBettiElements.ncard = 3)
    {i j : Fin S.embeddingDimension} (hij : i ≠ j) :
    0 < S.minRelCoeff i j := by
  have h2 : 2 ≤ S.embeddingDimension := by omega
  have hstep : ∀ {p q r : Fin S.embeddingDimension}, p ≠ q → p ≠ r → q ≠ r →
      S.minRelCoeff p q = 0 →
      S.minRelMult r < S.minRelCoeff p r ∧ S.minRelCoeff r p = 0 := by
    intro p q r hpq hpr hqr hrpq
    have hrel_p := minRelMult_mul_minGen_eq_add h3 hpq hpr hqr
    rw [hrpq, zero_mul, zero_add] at hrel_p
    have hrpr_pos : 0 < S.minRelCoeff p r := by
      have hpos := Nat.mul_pos (S.minRelMult_spec h2 p).1 (S.orderedMinGen_pos p)
      by_contra h0
      have hz : S.minRelCoeff p r = 0 := Nat.eq_zero_of_not_pos h0
      rw [hz, zero_mul] at hrel_p
      omega
    have hcr_le : S.minRelMult r ≤ S.minRelCoeff p r := by
      refine S.minRelMult_le hrpr_pos (a := Pi.single p (S.minRelMult p)) ?_
        (Pi.single_eq_of_ne (M := fun _ : Fin S.embeddingDimension ↦ ℕ) hpr.symm _)
      rw [mem_orderedFactorizations_iff, fin3_sum_perm' h3 hpq hpr hqr]
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hpq.symm, Pi.single_eq_of_ne hpr.symm,
        zero_mul, add_zero]
      exact hrel_p
    have hcr_lt : S.minRelMult r < S.minRelCoeff p r := by
      rcases lt_or_eq_of_le hcr_le with hlt | heq
      · exact hlt
      · exfalso
        have hne := minRelMult_mul_minGen_ne_of_card_bettiElements_eq_three h3 hB hpr
        exact hne (by rw [hrel_p, ← heq])
    refine ⟨hcr_lt, ?_⟩
    by_contra hrp_ne
    have hrel_r := minRelMult_mul_minGen_eq_add h3 hpr.symm hqr.symm hpq
    have hrp_lt : S.minRelCoeff r p < S.minRelMult p := by
      have h1 : S.minRelCoeff r p * S.orderedMinGen p ≤ S.minRelMult r * S.orderedMinGen r :=
          by omega
      have h2' : S.minRelMult r * S.orderedMinGen r < S.minRelCoeff p r * S.orderedMinGen r :=
        Nat.mul_lt_mul_of_pos_right hcr_lt (S.orderedMinGen_pos r)
      have h3' : S.minRelCoeff r p * S.orderedMinGen p < S.minRelMult p * S.orderedMinGen p :=
          by omega
      exact lt_of_mul_lt_mul_right h3' (Nat.zero_le _)
    let f : Fin S.embeddingDimension → ℕ :=
      Pi.single r (S.minRelCoeff p r - S.minRelMult r) + Pi.single q (S.minRelCoeff r q)
    have hf_mem : f ∈
        S.orderedFactorizations ((S.minRelMult p - S.minRelCoeff r p) * S.orderedMinGen p) := by
      rw [mem_orderedFactorizations_iff, fin3_sum_perm' h3 hpq hpr hqr]
      simp only [f, Pi.add_apply, Pi.single_eq_of_ne hpr, Pi.single_eq_of_ne hpq,
        Pi.single_eq_of_ne hqr, Pi.single_eq_of_ne hqr.symm, Pi.single_eq_same,
        zero_add, add_zero, zero_mul, Nat.sub_mul]
      have hle1 : S.minRelCoeff r p * S.orderedMinGen p ≤ S.minRelMult p * S.orderedMinGen p :=
        Nat.mul_le_mul_right _ (le_of_lt hrp_lt)
      have hle2 : S.minRelMult r * S.orderedMinGen r ≤ S.minRelCoeff p r * S.orderedMinGen r :=
        Nat.mul_le_mul_right _ (le_of_lt hcr_lt)
      omega
    have hfp : f p = 0 := by simp [f, Pi.single_eq_of_ne hpr, Pi.single_eq_of_ne hpq]
    have hle_cp := S.minRelMult_le (by omega) hf_mem hfp
    omega
  by_contra h0
  have hrij0 : S.minRelCoeff i j = 0 := Nat.eq_zero_of_not_pos h0
  obtain ⟨k, hik, hjk, _⟩ := fin3_third h3 hij
  obtain ⟨h1, hrki0⟩ := hstep hij hik hjk hrij0
  obtain ⟨h2', hrjk0⟩ := hstep hik.symm hjk.symm hij hrki0
  obtain ⟨h3', _⟩ := hstep hjk hij.symm hik.symm hrjk0
  have hrel_i := minRelMult_mul_minGen_eq_add h3 hij hik hjk
  have hrel_k := minRelMult_mul_minGen_eq_add h3 hik.symm hjk.symm hij
  have hrel_j := minRelMult_mul_minGen_eq_add h3 hjk hij.symm hik.symm
  rw [hrij0, zero_mul, zero_add] at hrel_i
  rw [hrki0, zero_mul, zero_add] at hrel_k
  rw [hrjk0, zero_mul, zero_add] at hrel_j
  have hprod : (S.minRelMult i * S.minRelMult k * S.minRelMult j) *
      (S.orderedMinGen i * S.orderedMinGen k * S.orderedMinGen j) =
      (S.minRelCoeff i k * S.minRelCoeff k j * S.minRelCoeff j i) *
      (S.orderedMinGen i * S.orderedMinGen k * S.orderedMinGen j) := by
    calc (S.minRelMult i * S.minRelMult k * S.minRelMult j) *
          (S.orderedMinGen i * S.orderedMinGen k * S.orderedMinGen j)
        = (S.minRelMult i * S.orderedMinGen i) * (S.minRelMult k * S.orderedMinGen k) *
          (S.minRelMult j * S.orderedMinGen j) := by ring
      _ = (S.minRelCoeff i k * S.orderedMinGen k) * (S.minRelCoeff k j * S.orderedMinGen j) *
          (S.minRelCoeff j i * S.orderedMinGen i) := by rw [hrel_i, hrel_k, hrel_j]
      _ = (S.minRelCoeff i k * S.minRelCoeff k j * S.minRelCoeff j i) *
          (S.orderedMinGen i * S.orderedMinGen k * S.orderedMinGen j) := by ring
  have hgen_pos : 0 < S.orderedMinGen i * S.orderedMinGen k * S.orderedMinGen j :=
    Nat.mul_pos (Nat.mul_pos (S.orderedMinGen_pos i) (S.orderedMinGen_pos k)) (S.orderedMinGen_pos
      j)
  have hmul_eq : S.minRelMult i * S.minRelMult k * S.minRelMult j =
      S.minRelCoeff i k * S.minRelCoeff k j * S.minRelCoeff j i :=
    Nat.eq_of_mul_eq_mul_right hgen_pos hprod
  have hlt1 : S.minRelMult k * S.minRelMult j < S.minRelCoeff i k * S.minRelCoeff k j :=
    Nat.mul_lt_mul'' h1 h2'
  have hlt2 : (S.minRelMult k * S.minRelMult j) * S.minRelMult i <
      (S.minRelCoeff i k * S.minRelCoeff k j) * S.minRelCoeff j i :=
    Nat.mul_lt_mul'' hlt1 h3'
  linarith

/-- Under `|Betti(S)| = 3`, every off-diagonal minimal relation coefficient satisfies
`r_{ij} < c_j`. -/
theorem minRelCoeff_lt_minRelMult {S : AddSubmonoid ℕ}
    (h3 : S.embeddingDimension = 3) (hB : S.factBettiElements.ncard = 3)
    {i j : Fin S.embeddingDimension} (hij : i ≠ j) :
    S.minRelCoeff i j < S.minRelMult j := by
  have h2 : 2 ≤ S.embeddingDimension := by omega
  obtain ⟨k, hik, hjk, _⟩ := fin3_third h3 hij
  by_contra hge
  push Not at hge
  have hrel_i := minRelMult_mul_minGen_eq_add h3 hij hik hjk
  have hrel_j := minRelMult_mul_minGen_eq_add h3 hij.symm hjk hik
  have hrji_pos := minRelCoeff_pos_of_card_bettiElements_eq_three h3 hB hij.symm
  have hrik_pos := minRelCoeff_pos_of_card_bettiElements_eq_three h3 hB hik
  have hrjk_pos := minRelCoeff_pos_of_card_bettiElements_eq_three h3 hB hjk
  have hrji_lt : S.minRelCoeff j i < S.minRelMult i := by
    have h1 : S.minRelCoeff j i * S.orderedMinGen i < S.minRelMult j * S.orderedMinGen j := by
      have := Nat.mul_pos hrjk_pos (S.orderedMinGen_pos k); omega
    have h2' : S.minRelMult j * S.orderedMinGen j ≤ S.minRelCoeff i j * S.orderedMinGen j :=
      Nat.mul_le_mul_right _ hge
    have h3' : S.minRelCoeff j i * S.orderedMinGen i < S.minRelMult i * S.orderedMinGen i :=
        by omega
    exact lt_of_mul_lt_mul_right h3' (Nat.zero_le _)
  let f : Fin S.embeddingDimension → ℕ :=
    Pi.single j (S.minRelCoeff i j - S.minRelMult j) +
      Pi.single k (S.minRelCoeff i k + S.minRelCoeff j k)
  have hf_mem : f ∈
      S.orderedFactorizations ((S.minRelMult i - S.minRelCoeff j i) * S.orderedMinGen i) := by
    rw [mem_orderedFactorizations_iff, fin3_sum_perm' h3 hij hik hjk]
    simp only [f, Pi.add_apply, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik,
      Pi.single_eq_of_ne hjk, Pi.single_eq_of_ne hjk.symm, Pi.single_eq_same,
      zero_add, add_zero, zero_mul, Nat.sub_mul, add_mul]
    have hle1 : S.minRelCoeff j i * S.orderedMinGen i ≤ S.minRelMult i * S.orderedMinGen i :=
      Nat.mul_le_mul_right _ (le_of_lt hrji_lt)
    have hle2 : S.minRelMult j * S.orderedMinGen j ≤ S.minRelCoeff i j * S.orderedMinGen j :=
      Nat.mul_le_mul_right _ hge
    omega
  have hfi : f i = 0 := by simp [f, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik]
  have hle_ci := S.minRelMult_le (by omega) hf_mem hfi
  omega

/-- Under `|Betti(S)| = 3`, the factorization `a^(i) ∈ Z(c_i n_i)` with `a^(i) i = 0` is unique. -/
theorem minRelFactorization_unique {S : AddSubmonoid ℕ}
    (h3 : S.embeddingDimension = 3) (hB : S.factBettiElements.ncard = 3)
    (i : Fin S.embeddingDimension) {a : Fin S.embeddingDimension → ℕ}
    (ha : a ∈ S.orderedFactorizations (S.minRelMult i * S.orderedMinGen i)) (hai : a i = 0) :
    a = S.minRelFactorization i := by
  have h2 : 2 ≤ S.embeddingDimension := by omega
  obtain ⟨j, k, hij, hik, hjk, hcov⟩ := fin3_other_two' h3 i
  have ha_sum := (mem_orderedFactorizations_iff S).mp ha
  rw [fin3_sum_perm' h3 hij hik hjk, hai, zero_mul, zero_add] at ha_sum
  have hr_sum := minRelMult_mul_minGen_eq_add h3 hij hik hjk
  have hrij_lt := minRelCoeff_lt_minRelMult h3 hB hij
  have hrik_lt := minRelCoeff_lt_minRelMult h3 hB hik
  have haj_lt : a j < S.minRelMult j := by
    by_contra hge
    push Not at hge
    have hrel_j := minRelMult_mul_minGen_eq_add h3 hij.symm hjk hik
    have hrji_pos := minRelCoeff_pos_of_card_bettiElements_eq_three h3 hB hij.symm
    have hrjk_pos := minRelCoeff_pos_of_card_bettiElements_eq_three h3 hB hjk
    have hrji_lt : S.minRelCoeff j i < S.minRelMult i := by
      have h1 : S.minRelCoeff j i * S.orderedMinGen i < S.minRelMult j * S.orderedMinGen j := by
        have := Nat.mul_pos hrjk_pos (S.orderedMinGen_pos k); omega
      have h2' : S.minRelMult j * S.orderedMinGen j ≤ a j * S.orderedMinGen j :=
          Nat.mul_le_mul_right _ hge
      exact lt_of_mul_lt_mul_right (show S.minRelCoeff j i * S.orderedMinGen i <
        S.minRelMult i * S.orderedMinGen i by omega) (Nat.zero_le _)
    let f : Fin S.embeddingDimension → ℕ :=
      Pi.single j (a j - S.minRelMult j) + Pi.single k (a k + S.minRelCoeff j k)
    have hf_mem : f ∈
        S.orderedFactorizations ((S.minRelMult i - S.minRelCoeff j i) * S.orderedMinGen i) := by
      rw [mem_orderedFactorizations_iff, fin3_sum_perm' h3 hij hik hjk]
      simp only [f, Pi.add_apply, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik,
        Pi.single_eq_of_ne hjk, Pi.single_eq_of_ne hjk.symm, Pi.single_eq_same,
        zero_add, add_zero, zero_mul, Nat.sub_mul, add_mul]
      have hle1 : S.minRelCoeff j i * S.orderedMinGen i ≤ S.minRelMult i * S.orderedMinGen i :=
        Nat.mul_le_mul_right _ (le_of_lt hrji_lt)
      have hle2 : S.minRelMult j * S.orderedMinGen j ≤ a j * S.orderedMinGen j :=
          Nat.mul_le_mul_right _ hge
      omega
    have hfi : f i = 0 := by simp [f, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik]
    have hle_ci := S.minRelMult_le (by omega) hf_mem hfi
    omega
  have haj_eq : a j = S.minRelCoeff i j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub_k : S.minRelCoeff i k < a k := by
        have : a j * S.orderedMinGen j < S.minRelCoeff i j * S.orderedMinGen j :=
          Nat.mul_lt_mul_of_pos_right hlt (S.orderedMinGen_pos j)
        have : S.minRelCoeff i k * S.orderedMinGen k < a k * S.orderedMinGen k := by omega
        exact lt_of_mul_lt_mul_right this (Nat.zero_le _)
      have hmem : Pi.single k (a k - S.minRelCoeff i k) ∈
          S.orderedFactorizations ((S.minRelCoeff i j - a j) * S.orderedMinGen j) := by
        rw [mem_orderedFactorizations_iff, fin3_sum_perm' h3 hij hik hjk]
        simp only [Pi.single_eq_of_ne hik, Pi.single_eq_of_ne hjk, Pi.single_eq_same,
          zero_mul, zero_add, Nat.sub_mul]
        have hle1 : a j * S.orderedMinGen j ≤ S.minRelCoeff i j * S.orderedMinGen j :=
          Nat.mul_le_mul_right _ (le_of_lt hlt)
        have hle2 : S.minRelCoeff i k * S.orderedMinGen k ≤ a k * S.orderedMinGen k :=
          Nat.mul_le_mul_right _ (le_of_lt hsub_k)
        omega
      have hle := S.minRelMult_le (k := S.minRelCoeff i j - a j) (by omega) hmem
        (Pi.single_eq_of_ne (M := fun _ : Fin S.embeddingDimension ↦ ℕ) hjk _)
      omega
    · have hsub_k : a k < S.minRelCoeff i k := by
        have : S.minRelCoeff i j * S.orderedMinGen j < a j * S.orderedMinGen j :=
          Nat.mul_lt_mul_of_pos_right hgt (S.orderedMinGen_pos j)
        have : a k * S.orderedMinGen k < S.minRelCoeff i k * S.orderedMinGen k := by omega
        exact lt_of_mul_lt_mul_right this (Nat.zero_le _)
      have hmem : Pi.single k (S.minRelCoeff i k - a k) ∈
          S.orderedFactorizations ((a j - S.minRelCoeff i j) * S.orderedMinGen j) := by
        rw [mem_orderedFactorizations_iff, fin3_sum_perm' h3 hij hik hjk]
        simp only [Pi.single_eq_of_ne hik, Pi.single_eq_of_ne hjk, Pi.single_eq_same,
          zero_mul, zero_add, Nat.sub_mul]
        have hle1 : S.minRelCoeff i j * S.orderedMinGen j ≤ a j * S.orderedMinGen j :=
          Nat.mul_le_mul_right _ (le_of_lt hgt)
        have hle2 : a k * S.orderedMinGen k ≤ S.minRelCoeff i k * S.orderedMinGen k :=
          Nat.mul_le_mul_right _ (le_of_lt hsub_k)
        omega
      have hle := S.minRelMult_le (k := a j - S.minRelCoeff i j) (by omega) hmem
        (Pi.single_eq_of_ne (M := fun _ : Fin S.embeddingDimension ↦ ℕ) hjk _)
      omega
  have hak_eq : a k = S.minRelCoeff i k := by
    have : a k * S.orderedMinGen k = S.minRelCoeff i k * S.orderedMinGen k := by
        rw [haj_eq] at ha_sum; omega
    exact Nat.eq_of_mul_eq_mul_right (S.orderedMinGen_pos k) this
  ext l
  rcases hcov l with rfl | rfl | rfl
  · simp [hai]
  · exact haj_eq
  · exact hak_eq

/-- Under `e(S) = 3` and `|Betti(S)| = 3`, the column-sum identity `c_i = r_{ji} + r_{ki}` holds
for every permutation `{i, j, k} = {0, 1, 2}` (see `README.md#formalization-notes` Item 1). -/
theorem columnAdd {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3)
    (hB : S.factBettiElements.ncard = 3) {i j k : Fin S.embeddingDimension}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    S.minRelMult i = S.minRelCoeff j i + S.minRelCoeff k i := by
  have hge : ∀ {p q r : Fin S.embeddingDimension}, p ≠ q → p ≠ r → q ≠ r →
      S.minRelMult p ≤ S.minRelCoeff q p + S.minRelCoeff r p := by
    intro p q r hpq hpr hqr
    have hrel_q := minRelMult_mul_minGen_eq_add h3 hpq.symm hqr hpr
    have hrel_r := minRelMult_mul_minGen_eq_add h3 hpr.symm hqr.symm hpq
    have hrqr_lt := minRelCoeff_lt_minRelMult h3 hB hqr
    have hrrq_lt := minRelCoeff_lt_minRelMult h3 hB hqr.symm
    have hrqp_pos := minRelCoeff_pos_of_card_bettiElements_eq_three h3 hB hpq.symm
    let f : Fin S.embeddingDimension → ℕ :=
      Pi.single q (S.minRelMult q - S.minRelCoeff r q) +
        Pi.single r (S.minRelMult r - S.minRelCoeff q r)
    have hf_mem : f ∈
        S.orderedFactorizations ((S.minRelCoeff q p + S.minRelCoeff r p) * S.orderedMinGen p) := by
      rw [mem_orderedFactorizations_iff, fin3_sum_perm' h3 hpq hpr hqr]
      simp only [f, Pi.add_apply, Pi.single_eq_of_ne hpq, Pi.single_eq_of_ne hpr,
        Pi.single_eq_of_ne hqr, Pi.single_eq_of_ne hqr.symm, Pi.single_eq_same,
        zero_add, add_zero, zero_mul, Nat.sub_mul, add_mul]
      have hle1 : S.minRelCoeff r q * S.orderedMinGen q ≤ S.minRelMult q * S.orderedMinGen q :=
        Nat.mul_le_mul_right _ (le_of_lt hrrq_lt)
      have hle2 : S.minRelCoeff q r * S.orderedMinGen r ≤ S.minRelMult r * S.orderedMinGen r :=
        Nat.mul_le_mul_right _ (le_of_lt hrqr_lt)
      omega
    exact S.minRelMult_le (by omega) hf_mem (by simp [f, Pi.single_eq_of_ne hpq,
      Pi.single_eq_of_ne hpr])
  have hge_i := hge hij hik hjk
  have hge_j := hge hij.symm hjk hik
  have hge_k := hge hik.symm hjk.symm hij
  have hrel_i := minRelMult_mul_minGen_eq_add h3 hij hik hjk
  have hrel_j := minRelMult_mul_minGen_eq_add h3 hij.symm hjk hik
  have hrel_k := minRelMult_mul_minGen_eq_add h3 hik.symm hjk.symm hij
  have hle_i : S.minRelMult i * S.orderedMinGen i ≤
      (S.minRelCoeff j i + S.minRelCoeff k i) * S.orderedMinGen i := Nat.mul_le_mul_right _ hge_i
  have hle_j : S.minRelMult j * S.orderedMinGen j ≤
      (S.minRelCoeff i j + S.minRelCoeff k j) * S.orderedMinGen j := Nat.mul_le_mul_right _ hge_j
  have hle_k : S.minRelMult k * S.orderedMinGen k ≤
      (S.minRelCoeff i k + S.minRelCoeff j k) * S.orderedMinGen k := Nat.mul_le_mul_right _ hge_k
  have heq_mul : S.minRelMult i * S.orderedMinGen i =
      (S.minRelCoeff j i + S.minRelCoeff k i) * S.orderedMinGen i := by
    have h1 : (S.minRelCoeff j i + S.minRelCoeff k i) * S.orderedMinGen i =
        S.minRelCoeff j i * S.orderedMinGen i + S.minRelCoeff k i * S.orderedMinGen i := by ring
    have h2 : (S.minRelCoeff i j + S.minRelCoeff k j) * S.orderedMinGen j =
        S.minRelCoeff i j * S.orderedMinGen j + S.minRelCoeff k j * S.orderedMinGen j := by ring
    have h3' : (S.minRelCoeff i k + S.minRelCoeff j k) * S.orderedMinGen k =
        S.minRelCoeff i k * S.orderedMinGen k + S.minRelCoeff j k * S.orderedMinGen k := by ring
    omega
  exact Nat.eq_of_mul_eq_mul_right (S.orderedMinGen_pos i) heq_mul

end PositiveRelationMatrix

/-! ### Apéry-set generator recovery (`Lem:RecoverGeneratorsFromBetti3`) -/

section GeneratorRecovery

/-- Generator triple `(A_0, A_1, A_2)` associated with a `3 × 3` natural matrix `A`:
- `A_0 = a_{01} a_{02} + a_{01} a_{12} + a_{02} a_{21}`,
- `A_1 = a_{02} a_{10} + a_{10} a_{12} + a_{12} a_{20}`,
- `A_2 = a_{01} a_{20} + a_{10} a_{21} + a_{20} a_{21}`. -/
def zeroMatrixGen (A : Matrix (Fin 3) (Fin 3) ℕ) : Fin 3 → ℕ
  | 0 => A 0 1 * A 0 2 + A 0 1 * A 1 2 + A 0 2 * A 2 1
  | 1 => A 0 2 * A 1 0 + A 1 0 * A 1 2 + A 1 2 * A 2 0
  | 2 => A 0 1 * A 2 0 + A 1 0 * A 2 1 + A 2 0 * A 2 1

/-- Explicit formula for `zeroMatrixGen A 0`. -/
@[simp]
theorem zeroMatrixGen_zero (A : Matrix (Fin 3) (Fin 3) ℕ) :
    zeroMatrixGen A 0 = A 0 1 * A 0 2 + A 0 1 * A 1 2 + A 0 2 * A 2 1 := rfl

/-- Explicit formula for `zeroMatrixGen A 1`. -/
@[simp]
theorem zeroMatrixGen_one (A : Matrix (Fin 3) (Fin 3) ℕ) :
    zeroMatrixGen A 1 = A 0 2 * A 1 0 + A 1 0 * A 1 2 + A 1 2 * A 2 0 := rfl

/-- Explicit formula for `zeroMatrixGen A 2`. -/
@[simp]
theorem zeroMatrixGen_two (A : Matrix (Fin 3) (Fin 3) ℕ) :
    zeroMatrixGen A 2 = A 0 1 * A 2 0 + A 1 0 * A 2 1 + A 2 0 * A 2 1 := rfl

/-- Cyclic relation identity `(a_{10} + a_{20}) A_0 = a_{01} A_1 + a_{02} A_2` and its cyclic
counterparts hold algebraically for every `3 × 3` matrix `A`. -/
theorem zeroMatrixGen_rel_zero (A : Matrix (Fin 3) (Fin 3) ℕ) :
    (A 1 0 + A 2 0) * zeroMatrixGen A 0 =
      A 0 1 * zeroMatrixGen A 1 + A 0 2 * zeroMatrixGen A 2 := by
  simp only [zeroMatrixGen]; ring

/-- Second relation identity `(a_{01} + a_{21}) A_1 = a_{10} A_0 + a_{12} A_2`. -/
theorem zeroMatrixGen_rel_one (A : Matrix (Fin 3) (Fin 3) ℕ) :
    (A 0 1 + A 2 1) * zeroMatrixGen A 1 =
      A 1 0 * zeroMatrixGen A 0 + A 1 2 * zeroMatrixGen A 2 := by
  simp only [zeroMatrixGen]; ring

/-- Third relation identity `(a_{02} + a_{12}) A_2 = a_{20} A_0 + a_{21} A_1`. -/
theorem zeroMatrixGen_rel_two (A : Matrix (Fin 3) (Fin 3) ℕ) :
    (A 0 2 + A 1 2) * zeroMatrixGen A 2 =
      A 2 0 * zeroMatrixGen A 0 + A 2 1 * zeroMatrixGen A 1 := by
  simp only [zeroMatrixGen]; ring

/-- The `3 × 3` minimal relation matrix `R(S)` reindexed on `Fin 3` when `e(S) = 3`. -/
noncomputable def bettiRelMatrix3 (S : AddSubmonoid ℕ) (h3 : S.embeddingDimension = 3) :
    Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun i j ↦ S.minRelCoeff (finCongr h3.symm i) (finCongr h3.symm j)

/-- Entry formula for `bettiRelMatrix3`. -/
@[simp]
theorem bettiRelMatrix3_apply (S : AddSubmonoid ℕ) (h3 : S.embeddingDimension = 3) (i j : Fin 3) :
    bettiRelMatrix3 S h3 i j = S.minRelCoeff (finCongr h3.symm i) (finCongr h3.symm j) := rfl

private lemma apery_lshape_card {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (h3 : S.embeddingDimension = 3) (hB : S.factBettiElements.ncard = 3)
    {i j k : Fin S.embeddingDimension} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    S.orderedMinGen i =
      S.minRelCoeff i j * S.minRelCoeff i k +
      S.minRelCoeff i j * S.minRelCoeff j k +
      S.minRelCoeff i k * S.minRelCoeff k j := by
  have hci := columnAdd h3 hB hij hik hjk
  have hcj := columnAdd h3 hB hij.symm hjk hik
  have hck := columnAdd h3 hB hik.symm hjk.symm hij
  have hrel_i := minRelMult_mul_minGen_eq_add h3 hij hik hjk
  have hrel_j := minRelMult_mul_minGen_eq_add h3 hij.symm hjk hik
  have hrel_k := minRelMult_mul_minGen_eq_add h3 hik.symm hjk.symm hij
  have hrji_pos := minRelCoeff_pos_of_card_bettiElements_eq_three h3 hB hij.symm
  have hrki_pos := minRelCoeff_pos_of_card_bettiElements_eq_three h3 hB hik.symm
  have hrij_pos := minRelCoeff_pos_of_card_bettiElements_eq_three h3 hB hij
  have hrik_pos := minRelCoeff_pos_of_card_bettiElements_eq_three h3 hB hik
  have hrjk_pos := minRelCoeff_pos_of_card_bettiElements_eq_three h3 hB hjk
  have hrkj_pos := minRelCoeff_pos_of_card_bettiElements_eq_three h3 hB hjk.symm
  let L : Finset (ℕ × ℕ) :=
    (Finset.range (S.minRelMult j) ×ˢ Finset.range (S.minRelMult k)).filter
      fun p ↦ ¬ (S.minRelCoeff i j ≤ p.1 ∧ S.minRelCoeff i k ≤ p.2)
  have hL_card : L.card =
      S.minRelCoeff i j * S.minRelCoeff i k +
      S.minRelCoeff i j * S.minRelCoeff j k +
      S.minRelCoeff i k * S.minRelCoeff k j := by
    let R := Finset.range (S.minRelMult j) ×ˢ Finset.range (S.minRelMult k)
    let C := Finset.Ico (S.minRelCoeff i j) (S.minRelMult j) ×ˢ
      Finset.Ico (S.minRelCoeff i k) (S.minRelMult k)
    have hdisj : Disjoint L C := by
      rw [Finset.disjoint_left]
      intro p hpL hpC
      simp only [L, Finset.mem_filter] at hpL
      simp only [C, Finset.mem_product, Finset.mem_Ico] at hpC
      exact hpL.2 ⟨hpC.1.1, hpC.2.1⟩
    have hunion : L ∪ C = R := by
      ext ⟨y, z⟩
      simp only [L, C, R, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, Finset.mem_Ico]
      tauto
    have hsum_card : L.card + C.card = R.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hR : R.card = S.minRelMult j * S.minRelMult k := by simp [R]
    have hC : C.card = (S.minRelMult j - S.minRelCoeff i j) *
        (S.minRelMult k - S.minRelCoeff i k) := by simp [C]
    have hsub_j : S.minRelMult j - S.minRelCoeff i j = S.minRelCoeff k j := by omega
    have hsub_k : S.minRelMult k - S.minRelCoeff i k = S.minRelCoeff j k := by omega
    rw [hR, hC, hsub_j, hsub_k, hcj, hck] at hsum_card
    linarith
  let φ : ℕ × ℕ → ℕ := fun p ↦ p.1 * S.orderedMinGen j + p.2 * S.orderedMinGen k
  have hno_rel : ∀ {y₁ z₁ y₂ z₂ x : ℕ}, (y₁, z₁) ∈ L → (y₂, z₂) ∈ L →
      y₁ * S.orderedMinGen j + z₁ * S.orderedMinGen k =
        x * S.orderedMinGen i + y₂ * S.orderedMinGen j + z₂ * S.orderedMinGen k →
      x = 0 ∧ y₁ = y₂ ∧ z₁ = z₂ := by
    intro y₁ z₁ y₂ z₂ x hp₁ hp₂ heq
    simp only [L, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
    have hpos_x_false : ∀ {u v w s t : ℕ},
        u < S.minRelMult j → v < S.minRelMult k →
        ¬ (S.minRelCoeff i j ≤ u ∧ S.minRelCoeff i k ≤ v) →
        w < S.minRelMult j → s < S.minRelMult k →
        0 < t →
        u * S.orderedMinGen j + v * S.orderedMinGen k =
          t * S.orderedMinGen i + w * S.orderedMinGen j + s * S.orderedMinGen k → False := by
      intro u v w s t hu hv hnotu hw hs ht hrel
      by_cases huw : w ≤ u
      · by_cases hvs : s ≤ v
        · have hsub : (u - w) * S.orderedMinGen j + (v - s) * S.orderedMinGen k =
          t * S.orderedMinGen i := by
            rw [Nat.sub_mul, Nat.sub_mul]
            have h1 := Nat.mul_le_mul_right (S.orderedMinGen j) huw
            have h2 := Nat.mul_le_mul_right (S.orderedMinGen k) hvs
            omega
          have hmem : Pi.single j (u - w) + Pi.single k (v - s) ∈
              S.orderedFactorizations (t * S.orderedMinGen i) := by
            rw [mem_orderedFactorizations_iff, fin3_sum_perm' h3 hij hik hjk]
            simp only [Pi.add_apply, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik,
              Pi.single_eq_of_ne hjk, Pi.single_eq_of_ne hjk.symm, Pi.single_eq_same,
              zero_add, add_zero, zero_mul]
            exact hsub
          have hci_le_t : S.minRelMult i ≤ t := S.minRelMult_le ht hmem
            (by simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik])
          by_cases hteq : t = S.minRelMult i
          · rw [hteq] at hmem
            have huniq := minRelFactorization_unique h3 hB i hmem
              (by simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik])
            have hfj : u - w = S.minRelCoeff i j := by
              have h := congrArg (fun g : Fin S.embeddingDimension → ℕ ↦ g j) huniq
              simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hjk,
                add_zero] at h
              exact h
            have hfk : v - s = S.minRelCoeff i k := by
              have h := congrArg (fun g : Fin S.embeddingDimension → ℕ ↦ g k) huniq
              simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hjk.symm,
                zero_add] at h
              exact h
            exact hnotu ⟨by omega, by omega⟩
          · have hlt_ci : S.minRelMult i < t := by omega
            have hsub2 : (u - w) * S.orderedMinGen j + (v - s) * S.orderedMinGen k =
                (t - S.minRelMult i) * S.orderedMinGen i +
                S.minRelCoeff i j * S.orderedMinGen j + S.minRelCoeff i k * S.orderedMinGen k := by
              rw [hsub, Nat.sub_mul]
              have h1 := Nat.mul_le_mul_right (S.orderedMinGen i) hci_le_t
              omega
            by_cases h1 : S.minRelCoeff i j ≤ u - w
            · have h2 : v - s < S.minRelCoeff i k := by
                by_contra hge2; exact hnotu ⟨by omega, by omega⟩
              have hmem_j : Pi.single i (t - S.minRelMult i) +
                  Pi.single k (S.minRelCoeff i k - (v - s)) ∈
                  S.orderedFactorizations ((u - w - S.minRelCoeff i j) * S.orderedMinGen j) := by
                rw [mem_orderedFactorizations_iff, fin3_sum_perm' h3 hij hik hjk]
                simp only [Pi.add_apply, Pi.single_eq_of_ne hij.symm, Pi.single_eq_of_ne hik,
                  Pi.single_eq_of_ne hik.symm, Pi.single_eq_of_ne hjk, Pi.single_eq_same,
                  zero_add, add_zero, zero_mul]
                have hm1 : (u - w - S.minRelCoeff i j) * S.orderedMinGen j =
                    (u - w) * S.orderedMinGen j - S.minRelCoeff i j * S.orderedMinGen j :=
                      Nat.sub_mul _ _ _
                have hm2 : (S.minRelCoeff i k - (v - s)) * S.orderedMinGen k =
                    S.minRelCoeff i k * S.orderedMinGen k - (v - s) * S.orderedMinGen k :=
                      Nat.sub_mul _ _ _
                have ha1 := Nat.mul_le_mul_right (S.orderedMinGen j) h1
                have ha2 := Nat.mul_le_mul_right (S.orderedMinGen k) (le_of_lt h2)
                rw [hm1, hm2]; omega
              have hpos_j : 0 < u - w - S.minRelCoeff i j := by
                have htpos : 0 < (t - S.minRelMult i) * S.orderedMinGen i :=
                  Nat.mul_pos (by omega) (S.orderedMinGen_pos i)
                have ha2 := Nat.mul_le_mul_right (S.orderedMinGen k) (le_of_lt h2)
                by_contra h0
                have hzeq : u - w = S.minRelCoeff i j := by omega
                rw [hzeq] at hsub2; omega
              have hle_cj := S.minRelMult_le hpos_j hmem_j
                (by simp [Pi.single_eq_of_ne hij.symm, Pi.single_eq_of_ne hjk])
              omega
            · push Not at h1
              by_cases h2 : S.minRelCoeff i k ≤ v - s
              · have hmem_k : Pi.single i (t - S.minRelMult i) +
                    Pi.single j (S.minRelCoeff i j - (u - w)) ∈
                    S.orderedFactorizations ((v - s - S.minRelCoeff i k) * S.orderedMinGen k) := by
                  rw [mem_orderedFactorizations_iff, fin3_sum_perm' h3 hij hik hjk]
                  simp only [Pi.add_apply, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm,
                    Pi.single_eq_of_ne hik.symm, Pi.single_eq_of_ne hjk.symm, Pi.single_eq_same,
                    zero_add, add_zero, zero_mul]
                  have hm1 : (v - s - S.minRelCoeff i k) * S.orderedMinGen k =
                      (v - s) * S.orderedMinGen k - S.minRelCoeff i k * S.orderedMinGen k :=
                        Nat.sub_mul _ _ _
                  have hm2 : (S.minRelCoeff i j - (u - w)) * S.orderedMinGen j =
                      S.minRelCoeff i j * S.orderedMinGen j - (u - w) * S.orderedMinGen j :=
                        Nat.sub_mul _ _ _
                  have ha1 := Nat.mul_le_mul_right (S.orderedMinGen k) h2
                  have ha2 := Nat.mul_le_mul_right (S.orderedMinGen j) (le_of_lt h1)
                  rw [hm1, hm2]; omega
                have hpos_k : 0 < v - s - S.minRelCoeff i k := by
                  have htpos : 0 < (t - S.minRelMult i) * S.orderedMinGen i :=
                    Nat.mul_pos (by omega) (S.orderedMinGen_pos i)
                  have ha2 := Nat.mul_le_mul_right (S.orderedMinGen j) (le_of_lt h1)
                  by_contra h0
                  have hzeq : v - s = S.minRelCoeff i k := by omega
                  rw [hzeq] at hsub2; omega
                have hle_ck := S.minRelMult_le hpos_k hmem_k
                  (by simp [Pi.single_eq_of_ne hik.symm, Pi.single_eq_of_ne hjk.symm])
                omega
              · have ha1 := Nat.mul_lt_mul_of_pos_right h1 (S.orderedMinGen_pos j)
                have ha2 := Nat.mul_lt_mul_of_pos_right (show v - s < S.minRelCoeff i k by omega)
                  (S.orderedMinGen_pos k)
                have ha3 := Nat.mul_pos (show 0 <
                    t - S.minRelMult i by omega) (S.orderedMinGen_pos i)
                omega
        · have hlt_v : v < s := by omega
          have hmem_j : Pi.single i t + Pi.single k (s - v) ∈
              S.orderedFactorizations ((u - w) * S.orderedMinGen j) := by
            rw [mem_orderedFactorizations_iff, fin3_sum_perm' h3 hij hik hjk]
            simp only [Pi.add_apply, Pi.single_eq_of_ne hij.symm, Pi.single_eq_of_ne hik,
              Pi.single_eq_of_ne hik.symm, Pi.single_eq_of_ne hjk, Pi.single_eq_same,
              zero_add, add_zero, zero_mul, Nat.sub_mul]
            have ha1 := Nat.mul_le_mul_right (S.orderedMinGen j) huw
            have ha2 := Nat.mul_le_mul_right (S.orderedMinGen k) (le_of_lt hlt_v)
            omega
          have huw_pos : 0 < u - w := by
            by_contra h0
            have hz : u = w := by omega
            have ha1 := Nat.mul_pos ht (S.orderedMinGen_pos i)
            have ha2 := Nat.mul_lt_mul_of_pos_right hlt_v (S.orderedMinGen_pos k)
            rw [hz] at hrel; omega
          have hle_cj := S.minRelMult_le huw_pos hmem_j
            (by simp [Pi.single_eq_of_ne hij.symm, Pi.single_eq_of_ne hjk])
          omega
      · have hlt_u : u < w := by omega
        have hlt_s : s < v := by
          by_contra hle
          have ha1 := Nat.mul_pos ht (S.orderedMinGen_pos i)
          have ha2 := Nat.mul_lt_mul_of_pos_right hlt_u (S.orderedMinGen_pos j)
          have ha3 := Nat.mul_le_mul_right (S.orderedMinGen k) (Nat.le_of_not_lt hle)
          omega
        have hmem_k : Pi.single i t + Pi.single j (w - u) ∈
            S.orderedFactorizations ((v - s) * S.orderedMinGen k) := by
          rw [mem_orderedFactorizations_iff, fin3_sum_perm' h3 hij hik hjk]
          simp only [Pi.add_apply, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm,
            Pi.single_eq_of_ne hik.symm, Pi.single_eq_of_ne hjk.symm, Pi.single_eq_same,
            zero_add, add_zero, zero_mul, Nat.sub_mul]
          have ha1 := Nat.mul_le_mul_right (S.orderedMinGen j) (le_of_lt hlt_u)
          have ha2 := Nat.mul_le_mul_right (S.orderedMinGen k) (le_of_lt hlt_s)
          omega
        have hle_ck := S.minRelMult_le (by omega) hmem_k
          (by simp [Pi.single_eq_of_ne hik.symm, Pi.single_eq_of_ne hjk.symm])
        omega
    have hx0 : x = 0 := by
      by_contra hne
      exact hpos_x_false hp₁.1.1 hp₁.1.2 hp₁.2 hp₂.1.1 hp₂.1.2 (Nat.pos_of_ne_zero hne) heq
    rw [hx0, zero_mul, zero_add] at heq
    have hy_eq : y₁ = y₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hz_gt : z₂ < z₁ := by
          have ha1 := Nat.mul_lt_mul_of_pos_right hlt (S.orderedMinGen_pos j)
          have ha2 : z₂ * S.orderedMinGen k < z₁ * S.orderedMinGen k := by omega
          exact lt_of_mul_lt_mul_right ha2 (Nat.zero_le _)
        have hmem : Pi.single j (y₂ - y₁) ∈
            S.orderedFactorizations ((z₁ - z₂) * S.orderedMinGen k) := by
          rw [mem_orderedFactorizations_iff, fin3_sum_perm' h3 hij hik hjk]
          simp only [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hjk.symm, Pi.single_eq_same,
            zero_mul, zero_add, add_zero, Nat.sub_mul]
          have ha1 := Nat.mul_le_mul_right (S.orderedMinGen j) (le_of_lt hlt)
          have ha2 := Nat.mul_le_mul_right (S.orderedMinGen k) (le_of_lt hz_gt)
          omega
        have hle := S.minRelMult_le (by omega) hmem
          (Pi.single_eq_of_ne (M := fun _ : Fin S.embeddingDimension ↦ ℕ) hjk.symm _)
        omega
      · have hz_lt : z₁ < z₂ := by
          have ha1 := Nat.mul_lt_mul_of_pos_right hgt (S.orderedMinGen_pos j)
          have ha2 : z₁ * S.orderedMinGen k < z₂ * S.orderedMinGen k := by omega
          exact lt_of_mul_lt_mul_right ha2 (Nat.zero_le _)
        have hmem : Pi.single k (z₂ - z₁) ∈
            S.orderedFactorizations ((y₁ - y₂) * S.orderedMinGen j) := by
          rw [mem_orderedFactorizations_iff, fin3_sum_perm' h3 hij hik hjk]
          simp only [Pi.single_eq_of_ne hik, Pi.single_eq_of_ne hjk, Pi.single_eq_same,
            zero_mul, zero_add, Nat.sub_mul]
          have ha1 := Nat.mul_le_mul_right (S.orderedMinGen j) (le_of_lt hgt)
          have ha2 := Nat.mul_le_mul_right (S.orderedMinGen k) (le_of_lt hz_lt)
          omega
        have hle := S.minRelMult_le (by omega) hmem
          (Pi.single_eq_of_ne (M := fun _ : Fin S.embeddingDimension ↦ ℕ) hjk _)
        omega
    have hz_eq : z₁ = z₂ := by
      have : z₁ * S.orderedMinGen k = z₂ * S.orderedMinGen k := by rw [hy_eq] at heq; omega
      exact Nat.eq_of_mul_eq_mul_right (S.orderedMinGen_pos k) this
    exact ⟨hx0, hy_eq, hz_eq⟩
  have hreduce : ∀ w ∈ S,
      ∃ x y z : ℕ, (y, z) ∈ L ∧
        x * S.orderedMinGen i + y * S.orderedMinGen j + z * S.orderedMinGen k = w := by
    intro w hw
    have hex : ∃ n : ℕ, ∃ x y z : ℕ, y * S.orderedMinGen j + z * S.orderedMinGen k = n ∧
        x * S.orderedMinGen i + y * S.orderedMinGen j + z * S.orderedMinGen k = w := by
      obtain ⟨f, hf⟩ := (S.nonempty_orderedFactorizations_iff).mpr hw
      have hsum := (mem_orderedFactorizations_iff S).mp hf
      rw [fin3_sum_perm' h3 hij hik hjk] at hsum
      exact ⟨f j * S.orderedMinGen j + f k * S.orderedMinGen k, f i, f j, f k, rfl, hsum⟩
    have hmin_ex : ∀ n : ℕ, (∃ x y z : ℕ, y * S.orderedMinGen j + z * S.orderedMinGen k = n ∧
        x * S.orderedMinGen i + y * S.orderedMinGen j + z * S.orderedMinGen k = w) →
        ∃ x y z : ℕ, (y, z) ∈ L ∧
          x * S.orderedMinGen i + y * S.orderedMinGen j + z * S.orderedMinGen k = w := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        rintro ⟨x, y, z, rfl, hsum⟩
        by_cases hL : (y, z) ∈ L
        · exact ⟨x, y, z, hL, hsum⟩
        · simp only [L, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hL
          by_cases hy : S.minRelMult j ≤ y
          · have hlt : (y - S.minRelMult j) * S.orderedMinGen j +
                (z + S.minRelCoeff j k) * S.orderedMinGen k <
                y * S.orderedMinGen j + z * S.orderedMinGen k := by
              rw [Nat.sub_mul, add_mul]
              have hle := Nat.mul_le_mul_right (S.orderedMinGen j) hy
              have hpos := Nat.mul_pos hrji_pos (S.orderedMinGen_pos i)
              omega
            refine ih _ hlt ⟨x + S.minRelCoeff j i, y - S.minRelMult j, z + S.minRelCoeff j k,
              rfl, ?_⟩
            rw [add_mul, Nat.sub_mul, add_mul]
            have hle := Nat.mul_le_mul_right (S.orderedMinGen j) hy
            omega
          · push Not at hy
            by_cases hz : S.minRelMult k ≤ z
            · have hlt : (y + S.minRelCoeff k j) * S.orderedMinGen j +
                  (z - S.minRelMult k) * S.orderedMinGen k <
                  y * S.orderedMinGen j + z * S.orderedMinGen k := by
                rw [add_mul, Nat.sub_mul]
                have hle := Nat.mul_le_mul_right (S.orderedMinGen k) hz
                have hpos := Nat.mul_pos hrki_pos (S.orderedMinGen_pos i)
                omega
              refine ih _ hlt ⟨x + S.minRelCoeff k i, y + S.minRelCoeff k j, z - S.minRelMult k,
                rfl, ?_⟩
              rw [add_mul, add_mul, Nat.sub_mul]
              have hle := Nat.mul_le_mul_right (S.orderedMinGen k) hz
              omega
            · push Not at hz
              have hge_both : S.minRelCoeff i j ≤ y ∧ S.minRelCoeff i k ≤ z := by
                by_contra hnot
                exact hL ⟨⟨hy, hz⟩, hnot⟩
              obtain ⟨hy_ge, hz_ge⟩ := hge_both
              have hlt : (y - S.minRelCoeff i j) * S.orderedMinGen j +
                  (z - S.minRelCoeff i k) * S.orderedMinGen k <
                  y * S.orderedMinGen j + z * S.orderedMinGen k := by
                rw [Nat.sub_mul, Nat.sub_mul]
                have hle1 := Nat.mul_le_mul_right (S.orderedMinGen j) hy_ge
                have hle2 := Nat.mul_le_mul_right (S.orderedMinGen k) hz_ge
                have hpos := Nat.mul_pos hrij_pos (S.orderedMinGen_pos j)
                omega
              refine ih _ hlt ⟨x + S.minRelMult i, y - S.minRelCoeff i j, z - S.minRelCoeff i k,
                rfl, ?_⟩
              rw [add_mul, Nat.sub_mul, Nat.sub_mul]
              have hle1 := Nat.mul_le_mul_right (S.orderedMinGen j) hy_ge
              have hle2 := Nat.mul_le_mul_right (S.orderedMinGen k) hz_ge
              omega
    obtain ⟨n, hn⟩ := hex
    exact hmin_ex n hn
  have himg_eq : (L.image φ : Set ℕ) = S.aperySet (S.orderedMinGen i) := by
    ext w
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, mem_aperySet_iff]
    constructor
    · rintro ⟨⟨y, z⟩, hL, rfl⟩
      refine ⟨add_mem (by rw [← smul_eq_mul]; exact nsmul_mem (S.orderedMinGen_mem j) _)
        (by rw [← smul_eq_mul]; exact nsmul_mem (S.orderedMinGen_mem k) _), ?_⟩
      intro s' hs' heq
      obtain ⟨x, y', z', hL', hsum'⟩ := hreduce s' hs'
      have hrel : y * S.orderedMinGen j + z * S.orderedMinGen k =
          (x + 1) * S.orderedMinGen i + y' * S.orderedMinGen j + z' * S.orderedMinGen k := by
        rw [add_mul, one_mul]; dsimp only [φ] at heq; omega
      have ⟨hx0, _, _⟩ := hno_rel hL hL' hrel
      omega
    · rintro ⟨hwS, hnot⟩
      obtain ⟨x, y, z, hL, hsum⟩ := hreduce w hwS
      have hx0 : x = 0 := by
        by_contra hxne
        have hs'_mem : (x - 1) * S.orderedMinGen i + y * S.orderedMinGen j +
            z * S.orderedMinGen k ∈ S :=
          add_mem (add_mem (by rw [← smul_eq_mul]; exact nsmul_mem (S.orderedMinGen_mem i) _)
            (by rw [← smul_eq_mul]; exact nsmul_mem (S.orderedMinGen_mem j) _))
            (by rw [← smul_eq_mul]; exact nsmul_mem (S.orderedMinGen_mem k) _)
        refine hnot _ hs'_mem ?_
        have h1 : (x - 1) * S.orderedMinGen i + S.orderedMinGen i = x * S.orderedMinGen i := by
          have hx1 : 1 ≤ x := Nat.pos_of_ne_zero hxne
          conv_rhs => rw [← Nat.sub_add_cancel hx1, add_mul, one_mul]
        omega
      rw [hx0, zero_mul, zero_add] at hsum
      exact ⟨(y, z), hL, hsum⟩
  have hinj : Set.InjOn φ (L : Set (ℕ × ℕ)) := by
    rintro ⟨y₁, z₁⟩ h1 ⟨y₂, z₂⟩ h2 hEq
    have hrel : y₁ * S.orderedMinGen j + z₁ * S.orderedMinGen k =
        0 * S.orderedMinGen i + y₂ * S.orderedMinGen j + z₂ * S.orderedMinGen k := by
      simpa only [φ, zero_mul, zero_add] using hEq
    obtain ⟨_, hy, hz⟩ := hno_rel h1 h2 hrel
    exact Prod.ext hy hz
  have hcard_ap := hS.natCard_aperySet (S.orderedMinGen_mem i)
  rw [← himg_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset] at hcard_ap
  rw [Finset.card_image_of_injOn hinj] at hcard_ap
  exact hcard_ap.symm.trans hL_card

/-- If `S` is a numerical semigroup of embedding dimension three with `|Betti(S)| = 3`, then its
ordered minimal generators `n_0 < n_1 < n_2` are recovered from its minimal relation matrix
`R(S) = (r_{ij})` by `zeroMatrixGen`. -/
theorem recoverGeneratorsFromBetti3 {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (h3 : S.embeddingDimension = 3) (hB : S.factBettiElements.ncard = 3) :
    (S.orderedMinGen ⟨0, by omega⟩ = zeroMatrixGen (bettiRelMatrix3 S h3) 0) ∧
    (S.orderedMinGen ⟨1, by omega⟩ = zeroMatrixGen (bettiRelMatrix3 S h3) 1) ∧
    (S.orderedMinGen ⟨2, by omega⟩ = zeroMatrixGen (bettiRelMatrix3 S h3) 2) := by
  let e0 : Fin S.embeddingDimension := ⟨0, by omega⟩
  let e1 : Fin S.embeddingDimension := ⟨1, by omega⟩
  let e2 : Fin S.embeddingDimension := ⟨2, by omega⟩
  have h01 : e0 ≠ e1 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [e0, e1] at hv; omega
  have h02 : e0 ≠ e2 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [e0, e2] at hv; omega
  have h12 : e1 ≠ e2 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [e1, e2] at hv; omega
  have hf0 : finCongr h3.symm (0 : Fin 3) = e0 := Fin.ext rfl
  have hf1 : finCongr h3.symm (1 : Fin 3) = e1 := Fin.ext rfl
  have hf2 : finCongr h3.symm (2 : Fin 3) = e2 := Fin.ext rfl
  refine ⟨?_, ?_, ?_⟩
  · have h := apery_lshape_card hS h3 hB h01 h02 h12
    simp only [zeroMatrixGen, bettiRelMatrix3_apply, hf0, hf1, hf2]
    exact h
  · have h := apery_lshape_card hS h3 hB h01.symm h12 h02
    simp only [zeroMatrixGen, bettiRelMatrix3_apply, hf0, hf1, hf2]
    linarith
  · have h := apery_lshape_card hS h3 hB h02.symm h12.symm h01
    simp only [zeroMatrixGen, bettiRelMatrix3_apply, hf0, hf1, hf2]
    linarith

end GeneratorRecovery

end Papers.arxiv_2209_12113
