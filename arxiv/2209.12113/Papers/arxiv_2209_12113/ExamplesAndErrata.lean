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

public import Papers.arxiv_2209_12113.TwoBetti

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 Concrete Examples, Remarks, and Formalized Errata Counterexamples

This file formalizes all concrete numerical semigroup examples and remarks from Section 3 of
Baian Liu and JiaYan Yap, *Longest and Shortest Factorizations in Embedding Dimension Three*
(`arXiv:2209.12113`, *Involve* 16 (2023) 673–688), together with compiling counterexamples on
genuine numerical semigroups for the four discrepancies documented in
`README.md#formalization-notes`:

- §3 Remark 3.5: `S = ⟨6, 23, 34⟩` satisfies `β(S) = 2`, `ℓ(2 · 23) = 2`, and
  `ℓ(2 · 23 - 34) + 1 = 3`.
- §3 Example 3.7: `S = ⟨417899, 813089, 41358555⟩` with associated `0`-matrix
  `mkZeroMatrix3 4321 6 2000 89 7001 1234` has `|Betti(S)| = 3`, `α(S) = 5555`,
  `L(5555 · 813089) = 5555`, and `L(5555 · 813089 - 417899) = 2088`.
- §3 Examples 3.9–3.14 covering all 12 semigroups illustrating Theorem 3.8 (`Thm:2Betti`):
  `⟨15, 19, 21⟩` and `⟨33, 34, 55⟩`; `⟨23, 33, 44⟩` and `⟨8, 9, 15⟩`;
  `⟨15, 22, 33⟩` and `⟨65, 66, 143⟩`; `⟨35, 40, 52⟩` and `⟨35, 55, 61⟩`; `⟨15, 17, 21⟩` and
  `⟨15, 23, 24⟩`; `⟨12, 16, 21⟩` and `⟨35, 75, 77⟩`.
- Four formalized errata counterexamples (all on genuine numerical semigroups satisfying every
  standing assumption):
  1. `erratum1_columnAdd_counterexample` (`S = ⟨4, 6, 7⟩`): `|Betti(S)| = 2` refutes Lemma 2.5
     (`Lemma:ColumnAdd`) without `|Betti(S)| = 3`.
  2. `erratum2_zeroMatrix_unordered_noninjective`: `mkZeroMatrix3 2 1 3 1 1 2` and
     `mkZeroMatrix3 3 1 2 1 2 1` are distinct unordered `0`-matrices generating the same
     three-Betti numerical semigroup `S = ⟨6, 7, 10⟩` (refuting Definition 2.9 / Theorem 2.10
     without the ascending generator order `A_0 < A_1 < A_2`).
  3. `erratum3_propLongestFacts_beta2_typo` (`S = ⟨4, 6, 9⟩`): refutes the literal paper typo
     `ℓ(β n_2) ≠ ℓ(β n_2 - n_1) + 1 → ℓ(β n_2) = β` in Proposition 3.4 (second list, item 2).
  4. `erratum4_twoBetti_L3_b0`, `erratum4_twoBetti_L4_b0`, `erratum4_twoBetti_l1_c0`,
     `erratum4_twoBetti_l4_c0` (`⟨18, 20, 45⟩`, `⟨14, 15, 21⟩`, `⟨10, 14, 15⟩`): refute the
     unstated `k = 1` specialization in Theorem 3.8 cases `L3`, `L4`, `l1`, `l4` when `b = 0` or
     `c = 0`.
-/

@[expose] public section

open AddSubmonoid

namespace Papers.arxiv_2209_12113

/-! ### Reusable helpers for concrete 3-generator numerical semigroups -/

section ConcreteHelpers

private lemma mem_closure_three_iff {n₀ n₁ n₂ x : ℕ} :
    x ∈ AddSubmonoid.closure ({n₀, n₁, n₂} : Set ℕ) ↔
      ∃ a b c : ℕ, a * n₀ + b * n₁ + c * n₂ = x := by
  constructor
  · intro hx
    refine AddSubmonoid.closure_induction (s := ({n₀, n₁, n₂} : Set ℕ))
      (motive := fun y _ ↦ ∃ a b c : ℕ, a * n₀ + b * n₁ + c * n₂ = y) ?_ ?_ ?_ hx
    · rintro y (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, by ring⟩
      · exact ⟨0, 1, 0, by ring⟩
      · exact ⟨0, 0, 1, by ring⟩
    · exact ⟨0, 0, 0, by ring⟩
    · rintro y z _ _ ⟨a₁, b₁, c₁, rfl⟩ ⟨a₂, b₂, c₂, rfl⟩
      exact ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, by ring⟩
  · rintro ⟨a, b, c, rfl⟩
    have h0 : n₀ ∈ AddSubmonoid.closure ({n₀, n₁, n₂} : Set ℕ) :=
      AddSubmonoid.subset_closure (by simp)
    have h1 : n₁ ∈ AddSubmonoid.closure ({n₀, n₁, n₂} : Set ℕ) :=
      AddSubmonoid.subset_closure (by simp)
    have h2 : n₂ ∈ AddSubmonoid.closure ({n₀, n₁, n₂} : Set ℕ) :=
      AddSubmonoid.subset_closure (by simp)
    exact add_mem (add_mem (by rw [← smul_eq_mul]; exact nsmul_mem h0 a)
      (by rw [← smul_eq_mul]; exact nsmul_mem h1 b))
      (by rw [← smul_eq_mul]; exact nsmul_mem h2 c)

private lemma minimalGenerators_closure_three {n₀ n₁ n₂ : ℕ}
    (h0 : 0 < n₀) (h01 : n₀ < n₁) (h12 : n₁ < n₂)
    (hg : (n₀.gcd n₁).gcd n₂ = 1)
    (hndvd : ¬ n₀ ∣ n₁)
    (hnotin : ∀ a b : ℕ, a * n₀ + b * n₁ ≠ n₂) :
    let S := AddSubmonoid.closure ({n₀, n₁, n₂} : Set ℕ)
    S.IsNumericalSemigroup ∧ S.minimalGenerators = {n₀, n₁, n₂} ∧ S.embeddingDimension = 3 := by
  intro S
  have hS : S.IsNumericalSemigroup := by
    rw [AddSubmonoid.isNumericalSemigroup_iff_setGcd]
    have hset : Nat.setGcd (S : Set ℕ) = Nat.setGcd ({n₀, n₁, n₂} : Set ℕ) :=
      Nat.setGcd_closure _
    rw [hset]
    apply Nat.dvd_antisymm
    · rw [← hg, Nat.dvd_gcd_iff, Nat.dvd_gcd_iff]
      exact ⟨⟨Nat.setGcd_dvd_of_mem (by simp), Nat.setGcd_dvd_of_mem (by simp)⟩,
        Nat.setGcd_dvd_of_mem (by simp)⟩
    · exact Nat.one_dvd _
  have hmin : S.minimalGenerators = {n₀, n₁, n₂} := by
    ext x
    rw [AddSubmonoid.mem_minimalGenerators_iff, AddSubmonoid.isMinimalGenerator_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    have hpos_ge : ∀ a b c : ℕ, 0 < a * n₀ + b * n₁ + c * n₂ →
        n₀ ≤ a * n₀ + b * n₁ + c * n₂ := by
      intro a b c hp
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · rcases Nat.eq_zero_or_pos b with rfl | hb
        · rcases Nat.eq_zero_or_pos c with rfl | hc
          · simp at hp
          · have : n₂ ≤ c * n₂ := Nat.le_mul_of_pos_left _ hc; omega
        · have : n₁ ≤ b * n₁ := Nat.le_mul_of_pos_left _ hb; omega
      · have : n₀ ≤ a * n₀ := Nat.le_mul_of_pos_left _ ha; omega
    constructor
    · rintro ⟨hxS, hx0, hirr⟩
      obtain ⟨a, b, c, rfl⟩ := mem_closure_three_iff.mp hxS
      have hsum_le : a + b + c ≤ 1 := by
        by_contra hgt
        push Not at hgt
        rcases Nat.eq_zero_or_pos a with rfl | ha
        · rcases Nat.eq_zero_or_pos b with rfl | hb
          · have hc2 : 2 ≤ c := by omega
            refine hirr n₂ (mem_closure_three_iff.mpr ⟨0, 0, 1, by ring⟩)
              ((c - 1) * n₂) (mem_closure_three_iff.mpr ⟨0, 0, c - 1, by ring⟩)
              (by omega) (Nat.mul_pos (by omega) (by omega)) ?_
            have hmul : c * n₂ = n₂ + (c - 1) * n₂ := by
              conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ c by omega)]
              ring
            omega
          · rcases Nat.eq_zero_or_pos c with rfl | hc
            · have hb2 : 2 ≤ b := by omega
              refine hirr n₁ (mem_closure_three_iff.mpr ⟨0, 1, 0, by ring⟩)
                ((b - 1) * n₁) (mem_closure_three_iff.mpr ⟨0, b - 1, 0, by ring⟩)
                (by omega) (Nat.mul_pos (by omega) (by omega)) ?_
              have hmul : b * n₁ = n₁ + (b - 1) * n₁ := by
                conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ b by omega)]
                ring
              omega
            · exact hirr (b * n₁) (mem_closure_three_iff.mpr ⟨0, b, 0, by ring⟩)
                (c * n₂) (mem_closure_three_iff.mpr ⟨0, 0, c, by ring⟩)
                (Nat.mul_pos hb (by omega)) (Nat.mul_pos hc (by omega)) (by ring)
        · rcases Nat.eq_zero_or_pos (b + c) with hbc | hbc
          · have hb0 : b = 0 := by omega
            have hc0 : c = 0 := by omega
            subst hb0 hc0
            have ha2 : 2 ≤ a := by omega
            refine hirr n₀ (mem_closure_three_iff.mpr ⟨1, 0, 0, by ring⟩)
              ((a - 1) * n₀) (mem_closure_three_iff.mpr ⟨a - 1, 0, 0, by ring⟩)
              h0 (Nat.mul_pos (by omega) h0) ?_
            have hmul : a * n₀ = n₀ + (a - 1) * n₀ := by
              conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ a by omega)]
              ring
            omega
          · have hbc_pos : 0 < b * n₁ + c * n₂ := by
              rcases Nat.eq_zero_or_pos b with rfl | hb
              · have hc : 0 < c := by omega
                have := Nat.mul_pos hc (show 0 < n₂ by omega); omega
              · have := Nat.mul_pos hb (show 0 < n₁ by omega); omega
            exact hirr (a * n₀) (mem_closure_three_iff.mpr ⟨a, 0, 0, by ring⟩)
              (b * n₁ + c * n₂) (mem_closure_three_iff.mpr ⟨0, b, c, by ring⟩)
              (Nat.mul_pos ha h0) hbc_pos (by ring)
      have hcases : (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨
          (a = 0 ∧ b = 0 ∧ c = 1) := by
        rcases Nat.eq_zero_or_pos (a + b + c) with hzero | _
        · have ha0 : a = 0 := by omega
          have hb0 : b = 0 := by omega
          have hc0 : c = 0 := by omega
          subst ha0 hb0 hc0; simp at hx0
        · omega
      rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
    · rintro (hx | hx | hx)
      · rw [hx]
        refine ⟨AddSubmonoid.subset_closure (by simp), h0, fun u hu v hv hu0 hv0 huv ↦ ?_⟩
        obtain ⟨a₁, b₁, c₁, rfl⟩ := mem_closure_three_iff.mp hu
        obtain ⟨a₂, b₂, c₂, rfl⟩ := mem_closure_three_iff.mp hv
        have := hpos_ge a₁ b₁ c₁ hu0
        have := hpos_ge a₂ b₂ c₂ hv0
        omega
      · rw [hx]
        refine ⟨AddSubmonoid.subset_closure (by simp), by omega, fun u hu v hv hu0 hv0 huv ↦ ?_⟩
        obtain ⟨a₁, b₁, c₁, rfl⟩ := mem_closure_three_iff.mp hu
        obtain ⟨a₂, b₂, c₂, rfl⟩ := mem_closure_three_iff.mp hv
        have hu_ge := hpos_ge a₁ b₁ c₁ hu0
        have hv_ge := hpos_ge a₂ b₂ c₂ hv0
        have hc1 : c₁ = 0 := by
          rcases Nat.eq_zero_or_pos c₁ with rfl | hc₁
          · rfl
          · have : n₂ ≤ c₁ * n₂ := Nat.le_mul_of_pos_left _ hc₁; omega
        have hc2 : c₂ = 0 := by
          rcases Nat.eq_zero_or_pos c₂ with rfl | hc₂
          · rfl
          · have : n₂ ≤ c₂ * n₂ := Nat.le_mul_of_pos_left _ hc₂; omega
        have hb1 : b₁ = 0 := by
          rcases Nat.eq_zero_or_pos b₁ with rfl | hb₁
          · rfl
          · have : n₁ ≤ b₁ * n₁ := Nat.le_mul_of_pos_left _ hb₁; omega
        have hb2 : b₂ = 0 := by
          rcases Nat.eq_zero_or_pos b₂ with rfl | hb₂
          · rfl
          · have : n₁ ≤ b₂ * n₁ := Nat.le_mul_of_pos_left _ hb₂; omega
        subst hc1 hc2 hb1 hb2
        exact hndvd ⟨a₁ + a₂, by linarith⟩
      · rw [hx]
        refine ⟨AddSubmonoid.subset_closure (by simp), by omega, fun u hu v hv hu0 hv0 huv ↦ ?_⟩
        obtain ⟨a₁, b₁, c₁, rfl⟩ := mem_closure_three_iff.mp hu
        obtain ⟨a₂, b₂, c₂, rfl⟩ := mem_closure_three_iff.mp hv
        have hu_ge := hpos_ge a₁ b₁ c₁ hu0
        have hv_ge := hpos_ge a₂ b₂ c₂ hv0
        have hc1 : c₁ = 0 := by
          rcases Nat.eq_zero_or_pos c₁ with rfl | hc₁
          · rfl
          · have : n₂ ≤ c₁ * n₂ := Nat.le_mul_of_pos_left _ hc₁; omega
        have hc2 : c₂ = 0 := by
          rcases Nat.eq_zero_or_pos c₂ with rfl | hc₂
          · rfl
          · have : n₂ ≤ c₂ * n₂ := Nat.le_mul_of_pos_left _ hc₂; omega
        subst hc1 hc2
        exact hnotin (a₁ + a₂) (b₁ + b₂) (by linarith)
  have h3 : S.embeddingDimension = 3 := by
    rw [AddSubmonoid.embeddingDimension_def, hmin,
      Set.ncard_insert_of_notMem (by simp; omega),
      Set.ncard_insert_of_notMem (by simp; omega), Set.ncard_singleton]
  exact ⟨hS, hmin, h3⟩

private lemma fin3_sum_ex {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3)
    (f : Fin S.embeddingDimension → ℕ) :
    (∑ i : Fin S.embeddingDimension, f i) =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  rw [← Equiv.sum_comp (finCongr h3.symm), Fin.sum_univ_three]
  rfl

private lemma mkFact3_ex {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3)
    {x0 x1 x2 y : ℕ}
    (hsum : x0 * S.orderedMinGen ⟨0, by omega⟩ + x1 * S.orderedMinGen ⟨1, by omega⟩ +
      x2 * S.orderedMinGen ⟨2, by omega⟩ = y) :
    let f : Fin S.embeddingDimension → ℕ :=
      Pi.single ⟨0, by omega⟩ x0 + Pi.single ⟨1, by omega⟩ x1 + Pi.single ⟨2, by omega⟩ x2
    f ∈ S.orderedFactorizations y ∧ orderedFactLength f = x0 + x1 + x2 := by
  let e0 : Fin S.embeddingDimension := ⟨0, by omega⟩
  let e1 : Fin S.embeddingDimension := ⟨1, by omega⟩
  let e2 : Fin S.embeddingDimension := ⟨2, by omega⟩
  have h01 : e0 ≠ e1 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [e0, e1] at hv; omega
  have h02 : e0 ≠ e2 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [e0, e2] at hv; omega
  have h12 : e1 ≠ e2 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [e1, e2] at hv; omega
  let f : Fin S.embeddingDimension → ℕ :=
    Pi.single e0 x0 + Pi.single e1 x1 + Pi.single e2 x2
  have hf0 : f e0 = x0 := by
    simp [f, Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h02]
  have hf1 : f e1 = x1 := by
    simp [f, Pi.single_eq_of_ne h01.symm, Pi.single_eq_of_ne h12]
  have hf2 : f e2 = x2 := by
    simp [f, Pi.single_eq_of_ne h02.symm, Pi.single_eq_of_ne h12.symm]
  refine ⟨?_, ?_⟩
  · rw [mem_orderedFactorizations_iff, fin3_sum_ex h3]
    change f e0 * S.orderedMinGen e0 + f e1 * S.orderedMinGen e1 + f e2 * S.orderedMinGen e2 = y
    rw [hf0, hf1, hf2]; exact hsum
  · rw [orderedFactLength_def, fin3_sum_ex h3]
    change f e0 + f e1 + f e2 = x0 + x1 + x2
    rw [hf0, hf1, hf2]

private lemma maxLength_eq_of_bounds {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3)
    {n₀ n₁ n₂ x k : ℕ}
    (hm0 : S.orderedMinGen ⟨0, by omega⟩ = n₀) (hm1 : S.orderedMinGen ⟨1, by omega⟩ = n₁)
    (hm2 : S.orderedMinGen ⟨2, by omega⟩ = n₂)
    (hx0 : ∃ a b c : ℕ, a * n₀ + b * n₁ + c * n₂ = x ∧ a + b + c = k)
    (hub : ∀ a b c : ℕ, a * n₀ + b * n₁ + c * n₂ = x → a + b + c ≤ k) :
    S.maxFactLength x = k := by
  obtain ⟨a, b, c, habc, hlen⟩ := hx0
  have hf := mkFact3_ex h3 (x0 := a) (x1 := b) (x2 := c) (y := x)
    (by rw [hm0, hm1, hm2]; exact habc)
  have hge : k ≤ S.maxFactLength x := hlen ▸ hf.2 ▸ S.orderedFactLength_le_maxFactLength hf.1
  have hxS : x ∈ S := (S.nonempty_orderedFactorizations_iff).mp ⟨_, hf.1⟩
  obtain ⟨g, hg, hglen⟩ := S.exists_orderedFactorization_maxFactLength hxS
  have hgsum := (mem_orderedFactorizations_iff S).mp hg
  rw [fin3_sum_ex h3, hm0, hm1, hm2] at hgsum
  have hle : S.maxFactLength x ≤ k := by
    rw [← hglen, orderedFactLength_def, fin3_sum_ex h3]
    exact hub _ _ _ hgsum
  omega

private lemma minimalLength_eq_of_bounds {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3)
    {n₀ n₁ n₂ x k : ℕ}
    (hm0 : S.orderedMinGen ⟨0, by omega⟩ = n₀) (hm1 : S.orderedMinGen ⟨1, by omega⟩ = n₁)
    (hm2 : S.orderedMinGen ⟨2, by omega⟩ = n₂)
    (hx0 : ∃ a b c : ℕ, a * n₀ + b * n₁ + c * n₂ = x ∧ a + b + c = k)
    (hlb : ∀ a b c : ℕ, a * n₀ + b * n₁ + c * n₂ = x → k ≤ a + b + c) :
    S.minimalLength x = k := by
  obtain ⟨a, b, c, habc, hlen⟩ := hx0
  have hf := mkFact3_ex h3 (x0 := a) (x1 := b) (x2 := c) (y := x)
    (by rw [hm0, hm1, hm2]; exact habc)
  have hle : S.minimalLength x ≤ k := hlen ▸ hf.2 ▸ S.minimalLength_le_orderedFactLength hf.1
  have hxS : x ∈ S := (S.nonempty_orderedFactorizations_iff).mp ⟨_, hf.1⟩
  obtain ⟨g, hg, hglen⟩ := S.exists_orderedFactorization_minimalLength hxS
  have hgsum := (mem_orderedFactorizations_iff S).mp hg
  rw [fin3_sum_ex h3, hm0, hm1, hm2] at hgsum
  have hge : k ≤ S.minimalLength x := by
    rw [← hglen, orderedFactLength_def, fin3_sum_ex h3]
    exact hlb _ _ _ hgsum
  omega

private lemma mkTwoBetti_closure {n₀ n₁ n₂ a b c m₁ m₂ : ℕ}
    (h0 : 0 < n₀) (h01 : n₀ < n₁) (h12 : n₁ < n₂)
    (hg : (n₀.gcd n₁).gcd n₂ = 1)
    (hndvd : ¬ n₀ ∣ n₁)
    (hnotin : ∀ x y : ℕ, x * n₀ + y * n₁ ≠ n₂)
    (hm1 : 1 < m₁) (hm12 : m₁ < m₂) (hcop_m : m₁.Coprime m₂)
    (ha2 : 2 ≤ a) (hbc2 : 2 ≤ b + c) (hcop_a : a.Coprime (b * m₁ + c * m₂))
    (hset : ({n₀, n₁, n₂} : Finset ℕ) = {a * m₁, a * m₂, b * m₁ + c * m₂}) :
    let S := AddSubmonoid.closure ({n₀, n₁, n₂} : Set ℕ)
    S.IsNumericalSemigroup ∧ S.embeddingDimension = 3 ∧
      IsTwoBettiParam S a b c m₁ m₂ ∧
      S.minimalGenerators = {n₀, n₁, n₂} := by
  intro S
  obtain ⟨hS, hmin, h3⟩ := minimalGenerators_closure_three h0 h01 h12 hg hndvd hnotin
  have hset' : ({n₀, n₁, n₂} : Set ℕ) = {a * m₁, a * m₂, b * m₁ + c * m₂} := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      congrArg ((↑) : Finset ℕ → Set ℕ) hset
  exact ⟨hS, h3, ⟨hm1, hm12, hcop_m, ha2, hbc2, hcop_a, hmin.trans hset'⟩, hmin⟩

end ConcreteHelpers

/-! ### Concrete Examples for `β(S) = 2` and the `0`-Matrix Theorem -/

section RemarkAndExample37

/-- For `S = ⟨6, 23, 34⟩`, we have `β(S) = 2`, `ℓ(2 · 23) = 2`, and `ℓ(2 · 23 - 34) + 1 = 3`,
showing that `β(S) = 2` does not guarantee `ℓ(β(S) n_1) = ℓ(β(S) n_1 - n_2) + 1` (unlike
`α(S) = 2` for `L`). -/
theorem remark35_six_twentythree_thirtyfour :
    let S := AddSubmonoid.closure ({6, 23, 34} : Set ℕ)
    S.IsNumericalSemigroup ∧ S.embeddingDimension = 3 ∧
      beta S = 2 ∧
      S.minimalLength (2 * 23) = 2 ∧
      S.minimalLength (2 * 23 - 34) + 1 = 3 := by
  intro S
  obtain ⟨hS, hmin, h3⟩ := minimalGenerators_closure_three (n₀ := 6) (n₁ := 23) (n₂ := 34)
    (by omega) (by omega) (by omega) (by decide) (by decide) (fun a b ↦ by omega)
  obtain ⟨_, hm0, hm1, hm2⟩ := minGen_eq_of_minimalGenerators_eq_three hmin (by omega) (by omega)
  have hbe : beta S = 2 := by
    apply le_antisymm
    · refine beta_le h3 (by rw [hm1, hm2]; omega) ?_
      rw [hm1, hm2]
      exact mem_closure_three_iff.mpr ⟨2, 0, 0, by norm_num⟩
    · exact two_le_beta h3
  have hl1 : S.minimalLength (2 * 23) = 2 :=
    minimalLength_eq_of_bounds h3 hm0 hm1 hm2 ⟨0, 2, 0, by omega, by omega⟩ (fun a b c h ↦ by omega)
  have hl2 : S.minimalLength (2 * 23 - 34) = 2 :=
    minimalLength_eq_of_bounds h3 hm0 hm1 hm2 ⟨2, 0, 0, by omega, by omega⟩ (fun a b c h ↦ by omega)
  exact ⟨hS, h3, hbe, hl1, by omega⟩

/-- The `0`-matrix `mkZeroMatrix3 4321 6 2000 89 7001 1234` is associated with
`S = ⟨417899, 813089, 41358555⟩`, which has embedding dimension `3`, `3` Betti elements,
`α(S) = 5555`, `L(5555 · 813089) = 5555`, and `L(5555 · 813089 - 417899) = 2088`
(realized by `1999 · 417899 + 89 · 41358555`). -/
theorem example37_large_zeroMatrix :
    let A : Matrix (Fin 3) (Fin 3) ℕ := mkZeroMatrix3 4321 6 2000 89 7001 1234
    let S := AddSubmonoid.closure ({417899, 813089, 41358555} : Set ℕ)
    ∃ hS : IsThreeBettiEdimThree S,
      associatedZeroMatrix hS = A ∧
      alpha S = 5555 ∧
      S.maxFactLength (5555 * 813089) = 5555 ∧
      S.maxFactLength (5555 * 813089 - 417899) = 2088 := by
  intro A S
  have hA0 : zeroMatrixGen A 0 = 417899 := by decide
  have hA1 : zeroMatrixGen A 1 = 813089 := by decide
  have hA2 : zeroMatrixGen A 2 = 41358555 := by decide
  have hAd : ∀ i : Fin 3, A i i = 0 := mkZeroMatrix3_diag _ _ _ _ _ _
  have hAp : ∀ i j : Fin 3, i ≠ j → 0 < A i j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;> decide
  have hcop01 : Nat.Coprime 417899 813089 := by
    have hbez : (-289302 : ℤ) * 417899 + 148691 * 813089 = 1 := by norm_num
    rw [Nat.Coprime, ← Int.natAbs_natCast (Nat.gcd 417899 813089)]
    have hd1 : ((Nat.gcd 417899 813089 : ℕ) : ℤ) ∣ 417899 := by exact_mod_cast Nat.gcd_dvd_left _ _
    have hd2 : ((Nat.gcd 417899 813089 : ℕ) : ℤ) ∣ 813089 := by exact_mod_cast Nat.gcd_dvd_right _ _
    have hd : ((Nat.gcd 417899 813089 : ℕ) : ℤ) ∣ 1 := by
      rw [← hbez]; exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
    have hdN : Nat.gcd 417899 813089 ∣ 1 := by exact_mod_cast hd
    exact by rw [Nat.dvd_one.mp hdN]; rfl
  have hcop02 : Nat.Coprime 417899 41358555 := by
    have hbez : (-1233436 : ℤ) * 417899 + 12463 * 41358555 = 1 := by norm_num
    have hd1 : ((Nat.gcd 417899 41358555 : ℕ) : ℤ) ∣ 417899 := by
      exact_mod_cast Nat.gcd_dvd_left _ _
    have hd2 : ((Nat.gcd 417899 41358555 : ℕ) : ℤ) ∣ 41358555 := by
      exact_mod_cast Nat.gcd_dvd_right _ _
    have hd : ((Nat.gcd 417899 41358555 : ℕ) : ℤ) ∣ 1 := by
      rw [← hbez]; exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
    exact Nat.dvd_one.mp (by exact_mod_cast hd)
  have hcop12 : Nat.Coprime 813089 41358555 := by
    have hbez : (-15088981 : ℤ) * 813089 + 296642 * 41358555 = 1 := by norm_num
    have hd1 : ((Nat.gcd 813089 41358555 : ℕ) : ℤ) ∣ 813089 := by
      exact_mod_cast Nat.gcd_dvd_left _ _
    have hd2 : ((Nat.gcd 813089 41358555 : ℕ) : ℤ) ∣ 41358555 := by
      exact_mod_cast Nat.gcd_dvd_right _ _
    have hd : ((Nat.gcd 813089 41358555 : ℕ) : ℤ) ∣ 1 := by
      rw [← hbez]; exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
    exact Nat.dvd_one.mp (by exact_mod_cast hd)
  have hg : ((zeroMatrixGen A 0).gcd (zeroMatrixGen A 1)).gcd (zeroMatrixGen A 2) = 1 := by
    rw [hA0, hA1, hA2, hcop01.gcd_eq_one, Nat.gcd_one_left]
  have h01 : zeroMatrixGen A 0 < zeroMatrixGen A 1 := by omega
  have h12 : zeroMatrixGen A 1 < zeroMatrixGen A 2 := by omega
  have hS_eq : S = AddSubmonoid.closure
      ({zeroMatrixGen A 0, zeroMatrixGen A 1, zeroMatrixGen A 2} : Set ℕ) := by
    rw [hA0, hA1, hA2]
  obtain ⟨hS_num, hmin, h3⟩ :=
    hS_eq ▸ minimalGenerators_closure_zeroMatrixGen hAp hg h01 h12
  rw [hA0, hA1, hA2] at hmin
  obtain ⟨_, hm0, hm1, hm2⟩ := minGen_eq_of_minimalGenerators_eq_three hmin (by omega) (by omega)
  have hB : S.factBettiElements.ncard = 3 := by
    refine card_bettiElements_eq_three_of_pairwise_coprime hS_num h3 (fun i j hij ↦ ?_)
    have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
    rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj
    · exact absurd (Fin.ext (by omega)) hij
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi, show j = ⟨1, by omega⟩ from Fin.ext hj,
        hm0, hm1]
      exact hcop01
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi, show j = ⟨2, by omega⟩ from Fin.ext hj,
        hm0, hm2]
      exact hcop02
    · rw [show i = ⟨1, by omega⟩ from Fin.ext hi, show j = ⟨0, by omega⟩ from Fin.ext hj,
        hm1, hm0]
      exact hcop01.symm
    · exact absurd (Fin.ext (by omega)) hij
    · rw [show i = ⟨1, by omega⟩ from Fin.ext hi, show j = ⟨2, by omega⟩ from Fin.ext hj,
        hm1, hm2]
      exact hcop12
    · rw [show i = ⟨2, by omega⟩ from Fin.ext hi, show j = ⟨0, by omega⟩ from Fin.ext hj,
        hm2, hm0]
      exact hcop02.symm
    · rw [show i = ⟨2, by omega⟩ from Fin.ext hi, show j = ⟨1, by omega⟩ from Fin.ext hj,
        hm2, hm1]
      exact hcop12.symm
    · exact absurd (Fin.ext (by omega)) hij
  have hS3 : IsThreeBettiEdimThree S := ⟨hS_num, h3, hB⟩
  have hA_isZM : IsZeroMatrix A := ⟨hAd, hAp, h01, h12, hS_eq.symm ▸ hS3⟩
  have hbij : bijection.symm ⟨A, hA_isZM⟩ = ⟨S, hS3⟩ := by
    apply Subtype.ext
    change AddSubmonoid.closure ({zeroMatrixGen A 0, zeroMatrixGen A 1, zeroMatrixGen A 2} :
      Set ℕ) = S
    exact hS_eq.symm
  have hassoc : associatedZeroMatrix hS3 = A := by
    rw [associatedZeroMatrix_def]
    have := congrArg (fun x ↦ (bijection x).1) hbij.symm
    simpa using this
  have hal : alpha S = 5555 := by
    rw [alpha_eq_minRelMult_one h3 hB]
    have hcol := columnAdd h3 hB
      (show (⟨1, by omega⟩ : Fin S.embeddingDimension) ≠ ⟨0, by omega⟩ by
        intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (show (⟨1, by omega⟩ : Fin S.embeddingDimension) ≠ ⟨2, by omega⟩ by
        intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (show (⟨0, by omega⟩ : Fin S.embeddingDimension) ≠ ⟨2, by omega⟩ by
        intro h; have := congrArg Fin.val h; dsimp at this; omega)
    have hr01 : S.minRelCoeff ⟨0, by omega⟩ ⟨1, by omega⟩ = 4321 := by
      have h := congrFun (congrFun hassoc 0) 1
      rw [associatedZeroMatrix_apply] at h
      exact h
    have hr21 : S.minRelCoeff ⟨2, by omega⟩ ⟨1, by omega⟩ = 1234 := by
      have h := congrFun (congrFun hassoc 2) 1
      rw [associatedZeroMatrix_apply] at h
      exact h
    rw [hcol, hr01, hr21]
  have hr10 : S.minRelCoeff ⟨1, by omega⟩ ⟨0, by omega⟩ = 2000 := by
    have h := congrFun (congrFun hassoc 1) 0
    rw [associatedZeroMatrix_apply] at h; exact h
  have hr12 : S.minRelCoeff ⟨1, by omega⟩ ⟨2, by omega⟩ = 89 := by
    have h := congrFun (congrFun hassoc 1) 2
    rw [associatedZeroMatrix_apply] at h; exact h
  have hnotL : ¬ (∀ x ∈ S, S.maxFactLength (x + S.orderedMinGen ⟨0,
      by omega⟩) = S.maxFactLength x + 1) := by
    rw [forall_maxLength_eq_iff_zeroMatrix hS3, hassoc]
    decide
  have hL_ne : S.maxFactLength (alpha S * S.orderedMinGen ⟨1, by omega⟩) ≠
      S.maxFactLength (alpha S * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨0,
        by omega⟩) + 1 := by
    refine (exists_maxLength_ne_iff_alpha h3).mp ?_
    push Not at hnotL; exact hnotL
  have hL1 : S.maxFactLength (5555 * 813089) = 5555 := by
    have h := maxLength_alpha_eq_of_ne h3 hL_ne
    rw [hal, hm1] at h; exact h
  have hL2 : S.maxFactLength (5555 * 813089 - 417899) = 2088 := by
    have hsub_mem : 5555 * 813089 - 417899 ∈ S := by
      have := (alpha_spec h3).2
      rw [hal, hm1, hm0] at this; exact this
    have hf0 := mkFact3_ex h3 (x0 := 1999) (x1 := 0) (x2 := 89) (y := 5555 * 813089 - 417899)
      (by rw [hm0, hm1, hm2])
    have hge : 2088 ≤ S.maxFactLength (5555 * 813089 - 417899) := by
      have := S.orderedFactLength_le_maxFactLength hf0.1; rw [hf0.2] at this; omega
    obtain ⟨g, hg, hglen⟩ := S.exists_orderedFactorization_maxFactLength hsub_mem
    have hg' :
        g ∈ S.orderedFactorizations (alpha S * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨0,
          by omega⟩) := by
      rw [hal, hm1, hm0]; exact hg
    have hg1 : g ⟨1, by omega⟩ = 0 := alpha_fact_mid_eq_zero h3 hg'
    have hgsum := (mem_orderedFactorizations_iff S).mp hg
    rw [fin3_sum_ex h3, hg1, zero_mul, add_zero, hm0, hm2] at hgsum
    have hg_lift : (Pi.single ⟨0, by omega⟩ (g ⟨0, by omega⟩ + 1) + Pi.single ⟨1, by omega⟩ 0 +
        Pi.single ⟨2, by omega⟩ (g ⟨2, by omega⟩) : Fin S.embeddingDimension → ℕ) ∈
        S.orderedFactorizations (S.minRelMult ⟨1, by omega⟩ * S.orderedMinGen ⟨1, by omega⟩) := by
      have hmul_eq : S.minRelMult ⟨1, by omega⟩ = 5555 := by
        rw [← alpha_eq_minRelMult_one h3 hB]; exact hal
      refine (mkFact3_ex h3 (x0 := g ⟨0, by omega⟩ + 1) (x1 := 0) (x2 := g ⟨2, by omega⟩)
        (y := S.minRelMult ⟨1, by omega⟩ * S.orderedMinGen ⟨1, by omega⟩) ?_).1
      rw [hmul_eq, hm0, hm1, hm2, zero_mul, add_zero]
      have hsub_val : 5555 * 813089 - 417899 + 417899 = 5555 * 813089 := by decide
      linarith
    have huniq := minRelFactorization_unique h3 hB ⟨1, by omega⟩ hg_lift (by simp)
    have hg0_eq : g ⟨0, by omega⟩ + 1 = 2000 := by
      have h := congrFun huniq ⟨0, by omega⟩
      have h01' : (⟨0, by omega⟩ : Fin S.embeddingDimension) ≠ ⟨1, by omega⟩ := by
        intro h'; have := congrArg Fin.val h'; dsimp at this; omega
      have h02' : (⟨0, by omega⟩ : Fin S.embeddingDimension) ≠ ⟨2, by omega⟩ := by
        intro h'; have := congrArg Fin.val h'; dsimp at this; omega
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01', Pi.single_eq_of_ne h02',
        add_zero] at h
      exact h.trans hr10
    have hg2_eq : g ⟨2, by omega⟩ = 89 := by
      have h := congrFun huniq ⟨2, by omega⟩
      have h02' : (⟨0, by omega⟩ : Fin S.embeddingDimension) ≠ ⟨2, by omega⟩ := by
        intro h'; have := congrArg Fin.val h'; dsimp at this; omega
      have h12' : (⟨1, by omega⟩ : Fin S.embeddingDimension) ≠ ⟨2, by omega⟩ := by
        intro h'; have := congrArg Fin.val h'; dsimp at this; omega
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h02'.symm,
        Pi.single_eq_of_ne h12'.symm, zero_add] at h
      exact h.trans hr12
    have hle : S.maxFactLength (5555 * 813089 - 417899) ≤ 2088 := by
      rw [← hglen, orderedFactLength_def, fin3_sum_ex h3, hg1]; linarith
    linarith
  exact ⟨hS3, hassoc, hal, hL1, hL2⟩

end RemarkAndExample37

/-! ### Six Examples Illustrating `Thm:2Betti` (Examples 3.9–3.14) -/

section Section3Examples

/-- Case `a m₁ < b m₁ + c m₂ < a m₂`, `b ≠ 0` (longest orderedFactorizations):
- `⟨15, 19, 21⟩` with `(a, b, c, m₁, m₂) = (3, 1, 2, 5, 7)` satisfies `L(x + 15) = L(x) + 1`
  for all `x ∈ ⟨15, 19, 21⟩`.
- `⟨33, 34, 55⟩` with `(a, b, c, m₁, m₂) = (11, 3, 5, 3, 5)` satisfies `L(11 · 34) = 11` and
  `L(11 · 34 - 33) + 1 = 10`. -/
theorem section3_example1 :
    let S₁ := AddSubmonoid.closure ({15, 19, 21} : Set ℕ)
    let S₂ := AddSubmonoid.closure ({33, 34, 55} : Set ℕ)
    (∀ x ∈ S₁, S₁.maxFactLength (x + 15) = S₁.maxFactLength x + 1) ∧
    S₂.maxFactLength (11 * 34) = 11 ∧
    S₂.maxFactLength (11 * 34 - 33) + 1 = 10 := by
  intro S₁ S₂
  obtain ⟨_, h3₁, hp₁, hmin₁⟩ := mkTwoBetti_closure (n₀ := 15) (n₁ := 19) (n₂ := 21)
    (a := 3) (b := 1) (c := 2) (m₁ := 5) (m₂ := 7)
    (by omega) (by omega) (by omega) (by decide) (by decide) (fun x y ↦ by omega)
    (by omega) (by omega) (by decide) (by omega) (by omega) (by decide) (by decide)
  obtain ⟨_, hm0₁, _, _⟩ := minGen_eq_of_minimalGenerators_eq_three hmin₁ (by omega) (by omega)
  have hL₁ : ∀ x ∈ S₁, S₁.maxFactLength (x + 15) = S₁.maxFactLength x + 1 := by
    have h := (twoBetti_maxLength_case2 hp₁ (by omega) (by omega) (by omega)).mpr (by omega)
    simpa only [hm0₁] using h
  obtain ⟨_, hmin₂, h3₂⟩ := minimalGenerators_closure_three (n₀ := 33) (n₁ := 34) (n₂ := 55)
    (by omega) (by omega) (by omega) (by decide) (by decide) (fun x y ↦ by omega)
  obtain ⟨_, hm0₂, hm1₂, hm2₂⟩ :=
    minGen_eq_of_minimalGenerators_eq_three hmin₂ (by omega) (by omega)
  have hL₂a : S₂.maxFactLength (11 * 34) = 11 :=
    maxLength_eq_of_bounds h3₂ hm0₂ hm1₂ hm2₂ ⟨0, 11, 0, by omega, by omega⟩
      (fun x y z h ↦ by omega)
  have hL₂b : S₂.maxFactLength (11 * 34 - 33) = 9 :=
    maxLength_eq_of_bounds h3₂ hm0₂ hm1₂ hm2₂ ⟨7, 0, 2, by omega, by omega⟩
      (fun x y z h ↦ by omega)
  exact ⟨hL₁, hL₂a, by omega⟩

/-- Case `b m₁ + c m₂ < a m₁ < a m₂` (longest orderedFactorizations):
- `⟨23, 33, 44⟩` with `(a, b, c, m₁, m₂) = (11, 1, 5, 3, 4)` satisfies `L(x + 23) = L(x) + 1`
  for all `x ∈ ⟨23, 33, 44⟩`.
- `⟨8, 9, 15⟩` with `(a, b, c, m₁, m₂) = (3, 1, 1, 3, 5)` satisfies `L(6 · 9) = 6` and
  `L(6 · 9 - 8) + 1 = 5`. -/
theorem section3_example2 :
    let S₁ := AddSubmonoid.closure ({23, 33, 44} : Set ℕ)
    let S₂ := AddSubmonoid.closure ({8, 9, 15} : Set ℕ)
    (∀ x ∈ S₁, S₁.maxFactLength (x + 23) = S₁.maxFactLength x + 1) ∧
    S₂.maxFactLength (6 * 9) = 6 ∧
    S₂.maxFactLength (6 * 9 - 8) + 1 = 5 := by
  intro S₁ S₂
  obtain ⟨_, h3₁, hp₁, hmin₁⟩ := mkTwoBetti_closure (n₀ := 23) (n₁ := 33) (n₂ := 44)
    (a := 11) (b := 1) (c := 5) (m₁ := 3) (m₂ := 4)
    (by omega) (by omega) (by omega) (by decide) (by decide) (fun x y ↦ by omega)
    (by omega) (by omega) (by decide) (by omega) (by omega) (by decide) (by decide)
  obtain ⟨_, hm0₁, _, _⟩ := minGen_eq_of_minimalGenerators_eq_three hmin₁ (by omega) (by omega)
  have hL₁ : ∀ x ∈ S₁, S₁.maxFactLength (x + 23) = S₁.maxFactLength x + 1 := by
    have h := (twoBetti_maxLength_case3_of_ne_zero hp₁ (by omega) (by omega)).mpr (by omega)
    simpa only [hm0₁] using h
  obtain ⟨_, hmin₂, h3₂⟩ := minimalGenerators_closure_three (n₀ := 8) (n₁ := 9) (n₂ := 15)
    (by omega) (by omega) (by omega) (by decide) (by decide) (fun x y ↦ by omega)
  obtain ⟨_, hm0₂, hm1₂, hm2₂⟩ :=
    minGen_eq_of_minimalGenerators_eq_three hmin₂ (by omega) (by omega)
  have hL₂a : S₂.maxFactLength (6 * 9) = 6 :=
    maxLength_eq_of_bounds h3₂ hm0₂ hm1₂ hm2₂ ⟨0, 6, 0, by omega, by omega⟩
      (fun x y z h ↦ by omega)
  have hL₂b : S₂.maxFactLength (6 * 9 - 8) = 4 :=
    maxLength_eq_of_bounds h3₂ hm0₂ hm1₂ hm2₂ ⟨2, 0, 2, by omega, by omega⟩
      (fun x y z h ↦ by omega)
  exact ⟨hL₁, hL₂a, by omega⟩

/-- Case `a m₁ < b m₁ + c m₂ < a m₂`, `b = 0` (longest orderedFactorizations):
- `⟨15, 22, 33⟩` with `(a, b, c, m₁, m₂) = (3, 0, 2, 5, 11)` satisfies `L(x + 15) = L(x) + 1`
  for all `x ∈ ⟨15, 22, 33⟩`.
- `⟨65, 66, 143⟩` with `(a, b, c, m₁, m₂) = (13, 0, 6, 5, 11)` satisfies `L(13 · 66) = 13` and
  `L(13 · 66 - 65) + 1 = 12`. -/
theorem section3_example3 :
    let S₁ := AddSubmonoid.closure ({15, 22, 33} : Set ℕ)
    let S₂ := AddSubmonoid.closure ({65, 66, 143} : Set ℕ)
    (∀ x ∈ S₁, S₁.maxFactLength (x + 15) = S₁.maxFactLength x + 1) ∧
    S₂.maxFactLength (13 * 66) = 13 ∧
    S₂.maxFactLength (13 * 66 - 65) + 1 = 12 := by
  intro S₁ S₂
  obtain ⟨_, h3₁, hp₁, hmin₁⟩ := mkTwoBetti_closure (n₀ := 15) (n₁ := 22) (n₂ := 33)
    (a := 3) (b := 0) (c := 2) (m₁ := 5) (m₂ := 11)
    (by omega) (by omega) (by omega) (by decide) (by decide) (fun x y ↦ by omega)
    (by omega) (by omega) (by decide) (by omega) (by omega) (by decide) (by decide)
  obtain ⟨_, hm0₁, _, _⟩ := minGen_eq_of_minimalGenerators_eq_three hmin₁ (by omega) (by omega)
  have hL₁ : ∀ x ∈ S₁, S₁.maxFactLength (x + 15) = S₁.maxFactLength x + 1 := by
    have h := (twoBetti_maxLength_case4_of_kmax_eq_one hp₁ (by omega) (by omega)
      (by decide)).mpr (by omega)
    simpa only [hm0₁] using h
  obtain ⟨_, hmin₂, h3₂⟩ := minimalGenerators_closure_three (n₀ := 65) (n₁ := 66) (n₂ := 143)
    (by omega) (by omega) (by omega) (by decide) (by decide) (fun x y ↦ by omega)
  obtain ⟨_, hm0₂, hm1₂, hm2₂⟩ :=
    minGen_eq_of_minimalGenerators_eq_three hmin₂ (by omega) (by omega)
  have hL₂a : S₂.maxFactLength (13 * 66) = 13 :=
    maxLength_eq_of_bounds h3₂ hm0₂ hm1₂ hm2₂ ⟨0, 13, 0, by omega, by omega⟩
      (fun x y z h ↦ by omega)
  have hL₂b : S₂.maxFactLength (13 * 66 - 65) = 11 :=
    maxLength_eq_of_bounds h3₂ hm0₂ hm1₂ hm2₂ ⟨10, 0, 1, by omega, by omega⟩
      (fun x y z h ↦ by omega)
  exact ⟨hL₁, hL₂a, by omega⟩

/-- Case `a m₁ < a m₂ < b m₁ + c m₂` (shortest orderedFactorizations):
- `⟨35, 40, 52⟩` with `(a, b, c, m₁, m₂) = (5, 4, 3, 7, 8)` satisfies `ℓ(x + 52) = ℓ(x) + 1`
  for all `x ∈ ⟨35, 40, 52⟩`.
- `⟨35, 55, 61⟩` with `(a, b, c, m₁, m₂) = (5, 4, 3, 7, 11)` satisfies `ℓ(10 · 55) = 10` and
  `ℓ(10 · 55 - 61) + 1 = 12`. -/
theorem section3_example4 :
    let S₁ := AddSubmonoid.closure ({35, 40, 52} : Set ℕ)
    let S₂ := AddSubmonoid.closure ({35, 55, 61} : Set ℕ)
    (∀ x ∈ S₁, S₁.minimalLength (x + 52) = S₁.minimalLength x + 1) ∧
    S₂.minimalLength (10 * 55) = 10 ∧
    S₂.minimalLength (10 * 55 - 61) + 1 = 12 := by
  intro S₁ S₂
  obtain ⟨_, h3₁, hp₁, hmin₁⟩ := mkTwoBetti_closure (n₀ := 35) (n₁ := 40) (n₂ := 52)
    (a := 5) (b := 4) (c := 3) (m₁ := 7) (m₂ := 8)
    (by omega) (by omega) (by omega) (by decide) (by decide) (fun x y ↦ by omega)
    (by omega) (by omega) (by decide) (by omega) (by omega) (by decide) (by decide)
  obtain ⟨_, _, _, hm2₁⟩ := minGen_eq_of_minimalGenerators_eq_three hmin₁ (by omega) (by omega)
  have hl₁ : ∀ x ∈ S₁, S₁.minimalLength (x + 52) = S₁.minimalLength x + 1 := by
    have h := (twoBetti_minimalLength_case1_of_ne_zero hp₁ (by omega) (by omega)).mpr (by omega)
    simpa only [hm2₁] using h
  obtain ⟨_, hmin₂, h3₂⟩ := minimalGenerators_closure_three (n₀ := 35) (n₁ := 55) (n₂ := 61)
    (by omega) (by omega) (by omega) (by decide) (by decide) (fun x y ↦ by omega)
  obtain ⟨_, hm0₂, hm1₂, hm2₂⟩ :=
    minGen_eq_of_minimalGenerators_eq_three hmin₂ (by omega) (by omega)
  have hl₂a : S₂.minimalLength (10 * 55) = 10 :=
    minimalLength_eq_of_bounds h3₂ hm0₂ hm1₂ hm2₂ ⟨0, 10, 0, by omega, by omega⟩
      (fun x y z h ↦ by omega)
  have hl₂b : S₂.minimalLength (10 * 55 - 61) = 11 :=
    minimalLength_eq_of_bounds h3₂ hm0₂ hm1₂ hm2₂ ⟨7, 0, 4, by omega, by omega⟩
      (fun x y z h ↦ by omega)
  exact ⟨hl₁, hl₂a, by omega⟩

/-- Case `a m₁ < b m₁ + c m₂ < a m₂`, `c ≠ 0` (shortest orderedFactorizations):
- `⟨15, 17, 21⟩` with `(a, b, c, m₁, m₂) = (3, 2, 1, 5, 7)` satisfies `ℓ(x + 21) = ℓ(x) + 1`
  for all `x ∈ ⟨15, 17, 21⟩`.
- `⟨15, 23, 24⟩` with `(a, b, c, m₁, m₂) = (3, 3, 1, 5, 8)` satisfies `ℓ(3 · 23) = 3` and
  `ℓ(3 · 23 - 24) + 1 = 4`. -/
theorem section3_example5 :
    let S₁ := AddSubmonoid.closure ({15, 17, 21} : Set ℕ)
    let S₂ := AddSubmonoid.closure ({15, 23, 24} : Set ℕ)
    (∀ x ∈ S₁, S₁.minimalLength (x + 21) = S₁.minimalLength x + 1) ∧
    S₂.minimalLength (3 * 23) = 3 ∧
    S₂.minimalLength (3 * 23 - 24) + 1 = 4 := by
  intro S₁ S₂
  obtain ⟨_, h3₁, hp₁, hmin₁⟩ := mkTwoBetti_closure (n₀ := 15) (n₁ := 17) (n₂ := 21)
    (a := 3) (b := 2) (c := 1) (m₁ := 5) (m₂ := 7)
    (by omega) (by omega) (by omega) (by decide) (by decide) (fun x y ↦ by omega)
    (by omega) (by omega) (by decide) (by omega) (by omega) (by decide) (by decide)
  obtain ⟨_, _, _, hm2₁⟩ := minGen_eq_of_minimalGenerators_eq_three hmin₁ (by omega) (by omega)
  have hl₁ : ∀ x ∈ S₁, S₁.minimalLength (x + 21) = S₁.minimalLength x + 1 := by
    have h := (twoBetti_minimalLength_case2 hp₁ (by omega) (by omega) (by omega)).mpr (by omega)
    simpa only [hm2₁] using h
  obtain ⟨_, hmin₂, h3₂⟩ := minimalGenerators_closure_three (n₀ := 15) (n₁ := 23) (n₂ := 24)
    (by omega) (by omega) (by omega) (by decide) (by decide) (fun x y ↦ by omega)
  obtain ⟨_, hm0₂, hm1₂, hm2₂⟩ :=
    minGen_eq_of_minimalGenerators_eq_three hmin₂ (by omega) (by omega)
  have hl₂a : S₂.minimalLength (3 * 23) = 3 :=
    minimalLength_eq_of_bounds h3₂ hm0₂ hm1₂ hm2₂ ⟨0, 3, 0, by omega, by omega⟩
      (fun x y z h ↦ by omega)
  have hl₂b : S₂.minimalLength (3 * 23 - 24) = 3 :=
    minimalLength_eq_of_bounds h3₂ hm0₂ hm1₂ hm2₂ ⟨3, 0, 0, by omega, by omega⟩
      (fun x y z h ↦ by omega)
  exact ⟨hl₁, hl₂a, by omega⟩

/-- Case `a m₁ < b m₁ + c m₂ < a m₂`, `c = 0` (shortest orderedFactorizations):
- `⟨12, 16, 21⟩` with `(a, b, c, m₁, m₂) = (3, 4, 0, 4, 7)` satisfies `ℓ(x + 21) = ℓ(x) + 1`
  for all `x ∈ ⟨12, 16, 21⟩`.
- `⟨35, 75, 77⟩` with `(a, b, c, m₁, m₂) = (7, 15, 0, 5, 11)` satisfies `ℓ(7 · 75) = 7` and
  `ℓ(7 · 75 - 77) + 1 = 9`. -/
theorem section3_example6 :
    let S₁ := AddSubmonoid.closure ({12, 16, 21} : Set ℕ)
    let S₂ := AddSubmonoid.closure ({35, 75, 77} : Set ℕ)
    (∀ x ∈ S₁, S₁.minimalLength (x + 21) = S₁.minimalLength x + 1) ∧
    S₂.minimalLength (7 * 75) = 7 ∧
    S₂.minimalLength (7 * 75 - 77) + 1 = 9 := by
  intro S₁ S₂
  obtain ⟨_, h3₁, hp₁, hmin₁⟩ := mkTwoBetti_closure (n₀ := 12) (n₁ := 16) (n₂ := 21)
    (a := 3) (b := 4) (c := 0) (m₁ := 4) (m₂ := 7)
    (by omega) (by omega) (by omega) (by decide) (by decide) (fun x y ↦ by omega)
    (by omega) (by omega) (by decide) (by omega) (by omega) (by decide) (by decide)
  obtain ⟨_, _, _, hm2₁⟩ := minGen_eq_of_minimalGenerators_eq_three hmin₁ (by omega) (by omega)
  have hl₁ : ∀ x ∈ S₁, S₁.minimalLength (x + 21) = S₁.minimalLength x + 1 := by
    have h := (twoBetti_minimalLength_case4_of_kmax_eq_one hp₁ (by omega) (by omega)
      (by decide)).mpr (by omega)
    simpa only [hm2₁] using h
  obtain ⟨_, hmin₂, h3₂⟩ := minimalGenerators_closure_three (n₀ := 35) (n₁ := 75) (n₂ := 77)
    (by omega) (by omega) (by omega) (by decide) (by decide) (fun x y ↦ by omega)
  obtain ⟨_, hm0₂, hm1₂, hm2₂⟩ :=
    minGen_eq_of_minimalGenerators_eq_three hmin₂ (by omega) (by omega)
  have hl₂a : S₂.minimalLength (7 * 75) = 7 :=
    minimalLength_eq_of_bounds h3₂ hm0₂ hm1₂ hm2₂ ⟨0, 7, 0, by omega, by omega⟩
      (fun x y z h ↦ by omega)
  have hl₂b : S₂.minimalLength (7 * 75 - 77) = 8 :=
    minimalLength_eq_of_bounds h3₂ hm0₂ hm1₂ hm2₂ ⟨4, 0, 4, by omega, by omega⟩
      (fun x y z h ↦ by
        have hz : z ≤ 5 := by omega
        interval_cases z <;> omega)
  exact ⟨hl₁, hl₂a, by omega⟩

end Section3Examples

/-! ### Compiling Real-Carrier Counterexamples for `README.md#formalization-notes` Items 1–4 -/

section ErrataCounterexamples

/-- For the embedding-dimension-3 numerical semigroup `S = ⟨4, 6, 7⟩` (which has
`|Betti(S)| = 2`), the minimal relation coefficients satisfy `c_0 = 3`, `r_{1,0} = 3`, and
`r_{2,0} = 2`, so `r_{1,0} + r_{2,0} = 5 ≠ 3 = c_0`. Thus the column-sum identity requires
`|Betti(S)| = 3` (see `README.md#formalization-notes` Item 1). -/
theorem erratum1_columnAdd_counterexample :
    let S := AddSubmonoid.closure ({4, 6, 7} : Set ℕ)
    ∃ h3 : S.embeddingDimension = 3,
      S.IsNumericalSemigroup ∧
      S.minRelMult ⟨0, by omega⟩ = 3 ∧
      S.minRelCoeff ⟨1, by omega⟩ ⟨0, by omega⟩ + S.minRelCoeff ⟨2, by omega⟩ ⟨0, by omega⟩ = 5 ∧
      S.minRelCoeff ⟨1, by omega⟩ ⟨0, by omega⟩ + S.minRelCoeff ⟨2, by omega⟩ ⟨0, by omega⟩ ≠
        S.minRelMult ⟨0, by omega⟩ := by
  intro S
  obtain ⟨hS, hmin, h3⟩ := minimalGenerators_closure_three (n₀ := 4) (n₁ := 6) (n₂ := 7)
    (by omega) (by omega) (by omega) (by decide) (by decide) (fun a b ↦ by omega)
  change S.embeddingDimension = 3 at h3
  obtain ⟨_, hm0, hm1, hm2⟩ := minGen_eq_of_minimalGenerators_eq_three hmin (by omega) (by omega)
  have h2 : 2 ≤ S.embeddingDimension := by omega
  have hc0 : S.minRelMult ⟨0, by omega⟩ = 3 := by
    apply le_antisymm
    · refine S.minRelMult_le (by omega) (mkFact3_ex h3 (x0 := 0) (x1 := 2) (x2 := 0)
        (y := 3 * S.orderedMinGen ⟨0, by omega⟩) (by rw [hm0, hm1, hm2])).1 (by simp)
    · have hge2 := S.two_le_minRelMult h2 ⟨0, by omega⟩
      by_contra hlt
      have heq2 : S.minRelMult ⟨0, by omega⟩ = 2 := by omega
      have hmem := S.minRelFactorization_mem h2 ⟨0, by omega⟩
      have hself := S.minRelFactorization_self ⟨0, by omega⟩
      have hsum := (mem_orderedFactorizations_iff S).mp hmem
      rw [fin3_sum_ex h3, hself, zero_mul, zero_add, heq2, hm0, hm1, hm2] at hsum
      omega
  have hc1 : S.minRelMult ⟨1, by omega⟩ = 2 := by
    apply le_antisymm
    · refine S.minRelMult_le (by omega) (mkFact3_ex h3 (x0 := 3) (x1 := 0) (x2 := 0)
        (y := 2 * S.orderedMinGen ⟨1, by omega⟩) (by rw [hm0, hm1, hm2])).1 (by simp)
    · exact S.two_le_minRelMult h2 ⟨1, by omega⟩
  have hc2 : S.minRelMult ⟨2, by omega⟩ = 2 := by
    apply le_antisymm
    · refine S.minRelMult_le (by omega) (mkFact3_ex h3 (x0 := 2) (x1 := 1) (x2 := 0)
        (y := 2 * S.orderedMinGen ⟨2, by omega⟩) (by rw [hm0, hm1, hm2])).1 (by simp)
    · exact S.two_le_minRelMult h2 ⟨2, by omega⟩
  have hr10 : S.minRelCoeff ⟨1, by omega⟩ ⟨0, by omega⟩ = 3 := by
    have hsum := (mem_orderedFactorizations_iff S).mp (S.minRelFactorization_mem h2 ⟨1, by omega⟩)
    have hself := S.minRelFactorization_self ⟨1, by omega⟩
    rw [fin3_sum_ex h3, hself, zero_mul, add_zero, hc1, hm0, hm1, hm2] at hsum
    rw [S.minRelCoeff_def]
    omega
  have hr20 : S.minRelCoeff ⟨2, by omega⟩ ⟨0, by omega⟩ = 2 := by
    have hsum := (mem_orderedFactorizations_iff S).mp (S.minRelFactorization_mem h2 ⟨2, by omega⟩)
    have hself := S.minRelFactorization_self ⟨2, by omega⟩
    rw [fin3_sum_ex h3, hself, zero_mul, add_zero, hc2, hm0, hm1, hm2] at hsum
    rw [S.minRelCoeff_def]
    omega
  exact ⟨h3, hS, hc0, by omega, by omega⟩

/-- Without fixing the ascending generator ordering `A_0 < A_1 < A_2`, two distinct zero-diagonal
positive off-diagonal matrices `A` and `B` both satisfy every matrix and semigroup condition
(generating the same three-Betti embedding-dimension-3 numerical semigroup `⟨6, 7, 10⟩` via the
triples `(6, 7, 10)` and `(7, 6, 10)`). Thus the correspondence is not injective unless the
canonical ordering `zeroMatrixGen A 0 < zeroMatrixGen A 1 < zeroMatrixGen A 2` is imposed (see
`README.md#formalization-notes` Item 2). -/
theorem erratum2_zeroMatrix_unordered_noninjective :
    let A : Matrix (Fin 3) (Fin 3) ℕ := mkZeroMatrix3 2 1 3 1 1 2
    let B : Matrix (Fin 3) (Fin 3) ℕ := mkZeroMatrix3 3 1 2 1 2 1
    A ≠ B ∧
    (∀ i, A i i = 0) ∧ (∀ i j, i ≠ j → 0 < A i j) ∧
    (∀ i, B i i = 0) ∧ (∀ i j, i ≠ j → 0 < B i j) ∧
    ((zeroMatrixGen A 0).gcd (zeroMatrixGen A 1)).gcd (zeroMatrixGen A 2) = 1 ∧
    ((zeroMatrixGen B 0).gcd (zeroMatrixGen B 1)).gcd (zeroMatrixGen B 2) = 1 ∧
    IsThreeBettiEdimThree
      (AddSubmonoid.closure ({zeroMatrixGen A 0, zeroMatrixGen A 1, zeroMatrixGen A 2} : Set ℕ)) ∧
    AddSubmonoid.closure ({zeroMatrixGen A 0, zeroMatrixGen A 1, zeroMatrixGen A 2} : Set ℕ) =
      AddSubmonoid.closure ({zeroMatrixGen B 0, zeroMatrixGen B 1, zeroMatrixGen B 2} : Set ℕ) := by
  intro A B
  have hne : A ≠ B := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [A, B] at h01
  have hAd : ∀ i : Fin 3, A i i = 0 := mkZeroMatrix3_diag _ _ _ _ _ _
  have hAp : ∀ i j : Fin 3, i ≠ j → 0 < A i j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;> decide
  have hBd : ∀ i : Fin 3, B i i = 0 := mkZeroMatrix3_diag _ _ _ _ _ _
  have hBp : ∀ i j : Fin 3, i ≠ j → 0 < B i j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;> decide
  have hA0 : zeroMatrixGen A 0 = 6 := by decide
  have hA1 : zeroMatrixGen A 1 = 7 := by decide
  have hA2 : zeroMatrixGen A 2 = 10 := by decide
  have hB0 : zeroMatrixGen B 0 = 7 := by decide
  have hB1 : zeroMatrixGen B 1 = 6 := by decide
  have hB2 : zeroMatrixGen B 2 = 10 := by decide
  have hS3 : IsThreeBettiEdimThree
      (AddSubmonoid.closure
        ({zeroMatrixGen A 0, zeroMatrixGen A 1, zeroMatrixGen A 2} : Set ℕ)) := by
    rw [hA0, hA1, hA2]
    obtain ⟨hS, h3, hB, _⟩ := six_seven_ten_three_betti_not_pairwise_coprime
    exact ⟨hS, h3, hB⟩
  have hset : ({zeroMatrixGen A 0, zeroMatrixGen A 1, zeroMatrixGen A 2} : Set ℕ) =
      {zeroMatrixGen B 0, zeroMatrixGen B 1, zeroMatrixGen B 2} := by
    rw [hA0, hA1, hA2, hB0, hB1, hB2]
    ext x; simp; tauto
  exact ⟨hne, hAd, hAp, hBd, hBp, by decide, by decide, hS3, congrArg AddSubmonoid.closure hset⟩

/-- For `S = ⟨4, 6, 9⟩`, we have `β(S) = 3`, `ℓ(3 · 6) = 2`, and `ℓ(3 · 6 - 4) + 1 = 4`.
Thus the literal shift-index typo `ℓ(β(S) n_1) ≠ ℓ(β(S) n_1 - n_0) + 1 → ℓ(β(S) n_1) = β(S)`
(with `- n_0` instead of `- n_2`) fails because `ℓ(3 · 6) = 2 ≠ 3 = β(S)` (see
`README.md#formalization-notes`
Item 3). -/
theorem erratum3_propLongestFacts_beta2_typo :
    let S := AddSubmonoid.closure ({4, 6, 9} : Set ℕ)
    S.IsNumericalSemigroup ∧ S.embeddingDimension = 3 ∧
      beta S = 3 ∧
      S.minimalLength (beta S * 6) ≠ S.minimalLength (beta S * 6 - 4) + 1 ∧
      S.minimalLength (beta S * 6) ≠ beta S := by
  intro S
  obtain ⟨hS, hmin, h3⟩ := minimalGenerators_closure_three (n₀ := 4) (n₁ := 6) (n₂ := 9)
    (by omega) (by omega) (by omega) (by decide) (by decide) (fun a b ↦ by omega)
  change S.embeddingDimension = 3 at h3
  obtain ⟨_, hm0, hm1, hm2⟩ := minGen_eq_of_minimalGenerators_eq_three hmin (by omega) (by omega)
  have hbe : beta S = 3 := by
    apply le_antisymm
    · refine beta_le h3 (by rw [hm1, hm2]; omega) ?_
      rw [hm1, hm2]
      exact mem_closure_three_iff.mpr ⟨0, 0, 1, by norm_num⟩
    · have hge2 : 2 ≤ beta S := two_le_beta h3
      by_contra hlt
      have heq2 : beta S = 2 := by omega
      have hmem := (beta_spec h3).2
      rw [heq2, hm1, hm2] at hmem
      obtain ⟨a, b, c, h⟩ := mem_closure_three_iff.mp hmem
      omega
  have hl1 : S.minimalLength (3 * 6) = 2 :=
    minimalLength_eq_of_bounds h3 hm0 hm1 hm2 ⟨0, 0, 2, by omega, by omega⟩ (fun a b c h ↦ by omega)
  have hl2 : S.minimalLength (3 * 6 - 4) = 3 :=
    minimalLength_eq_of_bounds h3 hm0 hm1 hm2 ⟨2, 1, 0, by omega, by omega⟩ (fun a b c h ↦ by omega)
  rw [hbe]
  exact ⟨hS, h3, rfl, by omega, by omega⟩

/-- For `S = ⟨18, 20, 45⟩` with `(a, b, c, m₁, m₂) = (5, 0, 2, 4, 9)`, we have
`b m₁ + c m₂ = 18 < 20 = a m₁ < 45 = a m₂`, and `L(x + 18) = L(x) + 1` holds for all `x ∈ S`
(via the `k = 2` factorization `10 · 18 = 9 · 20`), whereas the `k = 1` inequality
`0 + ⌈2 / 4⌉ · 9 ≤ 5 + ⌈2 / 4⌉ · 4 - 2` (`9 ≤ 7`) fails (see `README.md#formalization-notes` Item
4). -/
theorem erratum4_twoBetti_L3_b0 :
    let S := AddSubmonoid.closure ({18, 20, 45} : Set ℕ)
    let g := (2 + 4 - 1) / 4
    S.IsNumericalSemigroup ∧ S.embeddingDimension = 3 ∧
      IsTwoBettiParam S 5 0 2 4 9 ∧
      (∀ x ∈ S, S.maxFactLength (x + 18) = S.maxFactLength x + 1) ∧
      ¬ (0 + g * 9 ≤ 5 + g * 4 - 2) := by
  intro S g
  obtain ⟨hS, h3, hp, hmin⟩ := mkTwoBetti_closure (n₀ := 18) (n₁ := 20) (n₂ := 45)
    (a := 5) (b := 0) (c := 2) (m₁ := 4) (m₂ := 9)
    (by omega) (by omega) (by omega) (by decide) (by decide) (fun x y ↦ by omega)
    (by omega) (by omega) (by decide) (by omega) (by omega) (by decide) (by decide)
  obtain ⟨_, hm0, _, _⟩ := minGen_eq_of_minimalGenerators_eq_three hmin (by omega) (by omega)
  have hL : ∀ x ∈ S, S.maxFactLength (x + 18) = S.maxFactLength x + 1 := by
    have h := (twoBetti_maxLength_case3_general hp (by omega)).2
    simp only [↓reduceIte] at h
    have hres := h.mpr (by decide)
    simpa only [hm0] using hres
  exact ⟨hS, h3, hp, hL, by decide⟩

/-- For `S = ⟨14, 15, 21⟩` with `(a, b, c, m₁, m₂) = (7, 0, 5, 2, 3)`, we have
`a m₁ = 14 < 15 = b m₁ + c m₂ < 21 = a m₂`, and `L(x + 14) = L(x) + 1` holds for all `x ∈ S`,
whereas the `k = 1` inequality `⌈2 / 5⌉ · 7 ≤ ⌈2 / 5⌉ · 5 + 3 - 2` (`7 ≤ 6`) fails
(see `README.md#formalization-notes` Item 4). -/
theorem erratum4_twoBetti_L4_b0 :
    let S := AddSubmonoid.closure ({14, 15, 21} : Set ℕ)
    let g := (2 + 5 - 1) / 5
    S.IsNumericalSemigroup ∧ S.embeddingDimension = 3 ∧
      IsTwoBettiParam S 7 0 5 2 3 ∧
      (∀ x ∈ S, S.maxFactLength (x + 14) = S.maxFactLength x + 1) ∧
      ¬ (g * 7 ≤ g * 5 + 3 - 2) := by
  intro S g
  obtain ⟨hS, h3, hp, hmin⟩ := mkTwoBetti_closure (n₀ := 14) (n₁ := 15) (n₂ := 21)
    (a := 7) (b := 0) (c := 5) (m₁ := 2) (m₂ := 3)
    (by omega) (by omega) (by omega) (by decide) (by decide) (fun x y ↦ by omega)
    (by omega) (by omega) (by decide) (by omega) (by omega) (by decide) (by decide)
  obtain ⟨_, hm0, _, _⟩ := minGen_eq_of_minimalGenerators_eq_three hmin (by omega) (by omega)
  have hL : ∀ x ∈ S, S.maxFactLength (x + 14) = S.maxFactLength x + 1 := by
    have h := (twoBetti_maxLength_case4_general hp (by omega) (by omega)).mpr (by decide)
    simpa only [hm0] using h
  exact ⟨hS, h3, hp, hL, by decide⟩

/-- For `S = ⟨10, 14, 15⟩` with `(a, b, c, m₁, m₂) = (2, 3, 0, 5, 7)`, we have
`a m₁ = 10 < 14 = a m₂ < 15 = b m₁ + c m₂`, and `ℓ(x + 15) = ℓ(x) + 1` holds for all `x ∈ S`
(via the `k = 2` factorization `1 · 10 + 4 · 15 = 5 · 14`, length `5 = β(S)`), whereas the
`k = 1` inequality `0 + ⌈3 / 7⌉ · 5 ≥ ⌈3 / 7⌉ · 7 - 3 + 2` (`5 ≥ 6`) fails
(see `README.md#formalization-notes` Item 4). -/
theorem erratum4_twoBetti_l1_c0 :
    let S := AddSubmonoid.closure ({10, 14, 15} : Set ℕ)
    let g := (3 + 7 - 1) / 7
    S.IsNumericalSemigroup ∧ S.embeddingDimension = 3 ∧
      IsTwoBettiParam S 2 3 0 5 7 ∧
      (∀ x ∈ S, S.minimalLength (x + 15) = S.minimalLength x + 1) ∧
      ¬ ((g * 7 : ℤ) - 3 + 2 ≤ 0 + g * 5) := by
  intro S g
  obtain ⟨hS, h3, hp, hmin⟩ := mkTwoBetti_closure (n₀ := 10) (n₁ := 14) (n₂ := 15)
    (a := 2) (b := 3) (c := 0) (m₁ := 5) (m₂ := 7)
    (by omega) (by omega) (by omega) (by decide) (by decide) (fun x y ↦ by omega)
    (by omega) (by omega) (by decide) (by omega) (by omega) (by decide) (by decide)
  obtain ⟨_, _, _, hm2⟩ := minGen_eq_of_minimalGenerators_eq_three hmin (by omega) (by omega)
  have hl : ∀ x ∈ S, S.minimalLength (x + 15) = S.minimalLength x + 1 := by
    have h := (twoBetti_minimalLength_case1_general hp (by omega)).2
    simp only [↓reduceIte] at h
    have hres := h.mpr (by decide)
    simpa only [hm2] using hres
  exact ⟨hS, h3, hp, hl, by decide⟩

/-- For `S = ⟨10, 14, 15⟩` with `(a, b, c, m₁, m₂) = (5, 7, 0, 2, 3)`, we have
`a m₁ = 10 < 14 = b m₁ + c m₂ < 15 = a m₂`, and `ℓ(x + 15) = ℓ(x) + 1` holds for all `x ∈ S`,
whereas the `k = 1` inequality `⌈3 / 7⌉ · 5 ≥ ⌈3 / 7⌉ · 7 - 3 + 2` (`5 ≥ 6`) fails
(see `README.md#formalization-notes` Item 4). -/
theorem erratum4_twoBetti_l4_c0 :
    let S := AddSubmonoid.closure ({10, 14, 15} : Set ℕ)
    let g := (3 + 7 - 1) / 7
    S.IsNumericalSemigroup ∧ S.embeddingDimension = 3 ∧
      IsTwoBettiParam S 5 7 0 2 3 ∧
      (∀ x ∈ S, S.minimalLength (x + 15) = S.minimalLength x + 1) ∧
      ¬ ((g * 7 : ℤ) - 3 + 2 ≤ g * 5) := by
  intro S g
  obtain ⟨hS, h3, hp, hmin⟩ := mkTwoBetti_closure (n₀ := 10) (n₁ := 14) (n₂ := 15)
    (a := 5) (b := 7) (c := 0) (m₁ := 2) (m₂ := 3)
    (by omega) (by omega) (by omega) (by decide) (by decide) (fun x y ↦ by omega)
    (by omega) (by omega) (by decide) (by omega) (by omega) (by decide) (by decide)
  obtain ⟨_, _, _, hm2⟩ := minGen_eq_of_minimalGenerators_eq_three hmin (by omega) (by omega)
  have hl : ∀ x ∈ S, S.minimalLength (x + 15) = S.minimalLength x + 1 := by
    have h := (twoBetti_minimalLength_case4_general hp (by omega) (by omega)).mpr (by decide)
    simpa only [hm2] using h
  exact ⟨hS, h3, hp, hl, by decide⟩

end ErrataCounterexamples

end Papers.arxiv_2209_12113
