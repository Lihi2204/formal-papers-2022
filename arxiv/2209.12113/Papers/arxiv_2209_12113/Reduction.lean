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

public import Papers.arxiv_2209_12113.ZeroMatrix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part 1): Reduction to `α(M)`, `β(M)`, and the Three-Betti `0`-Matrix Theorem

This file formalizes the first half of Section 3 of Baian Liu and JiaYan Yap, *Longest and
Shortest Factorizations in Embedding Dimension Three* (`arXiv:2209.12113`, *Involve* 16 (2023)
673–688):

- §3 Lemma 3.1 (`Lem:Non1`): `maxLength_add_minGen_zero_eq_of_pos` and
  `minimalLength_add_minGen_last_eq_of_pos`.
- §3 Definition 3.2: `alpha` and `beta` (using exact `ℕ`-guarded inequalities `n_0 ≤ b * n_1`
  and `n_2 ≤ b * n_1` to avoid truncated natural subtraction).
- §3 Theorem 3.3 (`Thm:LongestReduction`): `exists_maxLength_ne_iff_alpha` and
  `exists_minimalLength_ne_iff_beta`.
- §3 Proposition 3.4 (`Prop:LongestFacts`): all five `α`-properties and all five `β`-properties
  (with item (2) of the `β`-block using the corrected shift `β(M) n_2 - n_3`; see
  `README.md#formalization-notes`).
- §3 Theorem 3.6 (`Thm:Longest0Matrix`): `forall_maxLength_eq_iff_zeroMatrix` and
  `forall_minimalLength_eq_iff_zeroMatrix`.
-/

@[expose] public section

open AddSubmonoid

namespace Papers.arxiv_2209_12113

/-! ### Positive-coordinate extremal orderedFactorizations (`Lem:Non1`) -/

section LemmaNonOne

/-- If `x ∈ S` and `x + n_0` admits a maximum-length factorization `a ∈ Z(x + n_0)` with
`a 0 > 0`, then `L(x + n_0) = L(x) + 1`. -/
theorem maxLength_add_minGen_zero_eq_of_pos {S : AddSubmonoid ℕ} (h1 : 0 < S.embeddingDimension)
    {x : ℕ} (hx : x ∈ S) {a : Fin S.embeddingDimension → ℕ}
    (ha : a ∈ S.orderedFactorizations (x + S.orderedMinGen ⟨0, h1⟩))
    (ha0 : 0 < a ⟨0, h1⟩)
    (hlen : orderedFactLength a = S.maxFactLength (x + S.orderedMinGen ⟨0, h1⟩)) :
    S.maxFactLength (x + S.orderedMinGen ⟨0, h1⟩) = S.maxFactLength x + 1 := by
  let e0 : Fin S.embeddingDimension := ⟨0, h1⟩
  have hge : S.maxFactLength x + 1 ≤ S.maxFactLength (x + S.orderedMinGen e0) := by
    obtain ⟨b, hb, hblen⟩ := S.exists_orderedFactorization_maxFactLength hx
    let b' : Fin S.embeddingDimension → ℕ := b + Pi.single e0 1
    have hb' : b' ∈ S.orderedFactorizations (x + S.orderedMinGen e0) := by
      rw [mem_orderedFactorizations_iff]
      have h1' := (mem_orderedFactorizations_iff S).mp hb
      have h2' : (∑ i : Fin S.embeddingDimension,
          (Pi.single e0 1 : Fin S.embeddingDimension →
            ℕ) i * S.orderedMinGen i) = S.orderedMinGen e0 := by
        rw [Finset.sum_eq_single e0]
        · simp
        · intro l _ hl; simp [Pi.single_eq_of_ne hl]
        · intro he; exact absurd (Finset.mem_univ e0) he
      simp only [b', Pi.add_apply, add_mul, Finset.sum_add_distrib, h1', h2']
    have hb'_len : orderedFactLength b' = S.maxFactLength x + 1 := by
      rw [show b' = b + Pi.single e0 1 from rfl, orderedFactLength_add, orderedFactLength_single,
        hblen]
    rw [← hb'_len]
    exact S.orderedFactLength_le_maxFactLength hb'
  have hle : S.maxFactLength (x + S.orderedMinGen e0) ≤ S.maxFactLength x + 1 := by
    let a' : Fin S.embeddingDimension → ℕ := Function.update a e0 (a e0 - 1)
    have ha' : a' ∈ S.orderedFactorizations x := by
      rw [mem_orderedFactorizations_iff, ← Finset.add_sum_erase _ _ (Finset.mem_univ e0)]
      have hsum := (mem_orderedFactorizations_iff S).mp ha
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0)] at hsum
      have hrest : ∑ i ∈ Finset.univ.erase e0, a' i * S.orderedMinGen i =
          ∑ i ∈ Finset.univ.erase e0, a i * S.orderedMinGen i :=
        Finset.sum_congr rfl fun i hi ↦ by
          simp [a', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hrest]
      simp only [a', Function.update_self, Nat.sub_mul, one_mul]
      have h1' : S.orderedMinGen e0 ≤ a e0 * S.orderedMinGen e0 :=
        Nat.le_mul_of_pos_left _ ha0
      dsimp only [e0] at hsum h1' ⊢
      omega
    have ha'_len : orderedFactLength a' + 1 = orderedFactLength a := by
      rw [orderedFactLength_def, orderedFactLength_def]
      rw [← Finset.add_sum_erase Finset.univ a' (Finset.mem_univ e0),
        ← Finset.add_sum_erase Finset.univ a (Finset.mem_univ e0)]
      have hrest : ∑ i ∈ Finset.univ.erase e0, a' i = ∑ i ∈ Finset.univ.erase e0, a i :=
        Finset.sum_congr rfl fun i hi ↦ by
          simp [a', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hrest]
      simp only [a', Function.update_self]
      dsimp only [e0] at ha0 ⊢
      omega
    have hle' := S.orderedFactLength_le_maxFactLength ha'
    dsimp only [e0] at hlen ⊢
    omega
  dsimp only [e0] at hge hle ⊢
  omega

/-- If `x ∈ S` and `x + n_{k-1}` admits a minimum-length factorization `a ∈ Z(x + n_{k-1})` with
`a (k - 1) > 0`, then `ℓ(x + n_{k-1}) = ℓ(x) + 1`. -/
theorem minimalLength_add_minGen_last_eq_of_pos {S : AddSubmonoid ℕ} (h1 : 0 < S.embeddingDimension)
    {x : ℕ} (hx : x ∈ S) {a : Fin S.embeddingDimension → ℕ}
    (ha : a ∈ S.orderedFactorizations (x + S.orderedMinGen ⟨S.embeddingDimension - 1, by omega⟩))
    (hal : 0 < a ⟨S.embeddingDimension - 1, by omega⟩)
    (hlen : orderedFactLength a = S.minimalLength (x + S.orderedMinGen ⟨S.embeddingDimension - 1,
      by omega⟩)) :
    S.minimalLength (x + S.orderedMinGen ⟨S.embeddingDimension - 1, by omega⟩) =
      S.minimalLength x + 1 := by
  let el : Fin S.embeddingDimension := ⟨S.embeddingDimension - 1, by omega⟩
  have hle : S.minimalLength (x + S.orderedMinGen el) ≤ S.minimalLength x + 1 := by
    obtain ⟨b, hb, hblen⟩ := S.exists_orderedFactorization_minimalLength hx
    let b' : Fin S.embeddingDimension → ℕ := b + Pi.single el 1
    have hb' : b' ∈ S.orderedFactorizations (x + S.orderedMinGen el) := by
      rw [mem_orderedFactorizations_iff]
      have h1' := (mem_orderedFactorizations_iff S).mp hb
      have h2' : (∑ i : Fin S.embeddingDimension,
          (Pi.single el 1 : Fin S.embeddingDimension →
            ℕ) i * S.orderedMinGen i) = S.orderedMinGen el := by
        rw [Finset.sum_eq_single el]
        · simp
        · intro l _ hl; simp [Pi.single_eq_of_ne hl]
        · intro he; exact absurd (Finset.mem_univ el) he
      simp only [b', Pi.add_apply, add_mul, Finset.sum_add_distrib, h1', h2']
    have hb'_len : orderedFactLength b' = S.minimalLength x + 1 := by
      rw [show b' = b + Pi.single el 1 from rfl, orderedFactLength_add, orderedFactLength_single,
        hblen]
    rw [← hb'_len]
    exact S.minimalLength_le_orderedFactLength hb'
  have hge : S.minimalLength x + 1 ≤ S.minimalLength (x + S.orderedMinGen el) := by
    let a' : Fin S.embeddingDimension → ℕ := Function.update a el (a el - 1)
    have ha' : a' ∈ S.orderedFactorizations x := by
      rw [mem_orderedFactorizations_iff, ← Finset.add_sum_erase _ _ (Finset.mem_univ el)]
      have hsum := (mem_orderedFactorizations_iff S).mp ha
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ el)] at hsum
      have hrest : ∑ i ∈ Finset.univ.erase el, a' i * S.orderedMinGen i =
          ∑ i ∈ Finset.univ.erase el, a i * S.orderedMinGen i :=
        Finset.sum_congr rfl fun i hi ↦ by
          simp [a', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hrest]
      simp only [a', Function.update_self, Nat.sub_mul, one_mul]
      have h1' : S.orderedMinGen el ≤ a el * S.orderedMinGen el := Nat.le_mul_of_pos_left _ hal
      dsimp only [el] at hsum h1' ⊢
      omega
    have ha'_len : orderedFactLength a' + 1 = orderedFactLength a := by
      rw [orderedFactLength_def, orderedFactLength_def]
      rw [← Finset.add_sum_erase Finset.univ a' (Finset.mem_univ el),
        ← Finset.add_sum_erase Finset.univ a (Finset.mem_univ el)]
      have hrest : ∑ i ∈ Finset.univ.erase el, a' i = ∑ i ∈ Finset.univ.erase el, a i :=
        Finset.sum_congr rfl fun i hi ↦ by
          simp [a', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hrest]
      simp only [a', Function.update_self]
      dsimp only [el] at hal ⊢
      omega
    have hge' := S.minimalLength_le_orderedFactLength ha'
    dsimp only [el] at hlen ⊢
    omega
  dsimp only [el] at hle hge ⊢
  omega

end LemmaNonOne

/-! ### Definition 3.2 (`α(M)` and `β(M)`) and basic bounds -/

section AlphaBetaDefs

private lemma fin3_sum' {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3)
    (f : Fin S.embeddingDimension → ℕ) :
    (∑ i : Fin S.embeddingDimension, f i) =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  rw [← Equiv.sum_comp (finCongr h3.symm), Fin.sum_univ_three]
  rfl

private lemma fin3_ne_triple {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3) :
    (⟨0, by omega⟩ : Fin S.embeddingDimension) ≠ ⟨1, by omega⟩ ∧
    (⟨0, by omega⟩ : Fin S.embeddingDimension) ≠ ⟨2, by omega⟩ ∧
    (⟨1, by omega⟩ : Fin S.embeddingDimension) ≠ ⟨2, by omega⟩ :=
  ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
   fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
   fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩

private lemma mkFact3_mem {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3)
    {a b c x : ℕ}
    (hsum : a * S.orderedMinGen ⟨0, by omega⟩ + b * S.orderedMinGen ⟨1, by omega⟩ +
      c * S.orderedMinGen ⟨2, by omega⟩ = x) :
    (Pi.single ⟨0, by omega⟩ a + Pi.single ⟨1, by omega⟩ b + Pi.single ⟨2, by omega⟩ c :
      Fin S.embeddingDimension → ℕ) ∈ S.orderedFactorizations x := by
  obtain ⟨h01, h02, h12⟩ := fin3_ne_triple h3
  rw [mem_orderedFactorizations_iff, fin3_sum' h3]
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h01.symm,
    Pi.single_eq_of_ne h02, Pi.single_eq_of_ne h02.symm, Pi.single_eq_of_ne h12,
    Pi.single_eq_of_ne h12.symm, add_zero, zero_add]
  exact hsum

private lemma mkFact3_length {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3) (a b c : ℕ) :
    orderedFactLength (Pi.single ⟨0, by omega⟩ a + Pi.single ⟨1, by omega⟩ b +
      Pi.single ⟨2, by omega⟩ c : Fin S.embeddingDimension → ℕ) = a + b + c := by
  rw [orderedFactLength_add, orderedFactLength_add, orderedFactLength_single,
    orderedFactLength_single, orderedFactLength_single]

private lemma mkFact3_apply {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3) (a b c : ℕ) :
    let g : Fin S.embeddingDimension → ℕ :=
      Pi.single ⟨0, by omega⟩ a + Pi.single ⟨1, by omega⟩ b + Pi.single ⟨2, by omega⟩ c
    g ⟨0, by omega⟩ = a ∧ g ⟨1, by omega⟩ = b ∧ g ⟨2, by omega⟩ = c := by
  refine ⟨by simp, by simp, by simp⟩

/-- The invariant `α(S) = min {b ∈ ℕ | n_0 ≤ b * n_1 ∧ b * n_1 - n_0 ∈ S}` (totalized to `0` if
`S.embeddingDimension < 3`). The explicit guard `n_0 ≤ b * n_1` matches integer subtraction
`b n_2 - n_1 ∈ M` without `ℕ` truncation artifacts. -/
noncomputable def alpha (S : AddSubmonoid ℕ) : ℕ :=
  if h : 3 ≤ S.embeddingDimension then
    sInf {b : ℕ | S.orderedMinGen ⟨0, by omega⟩ ≤ b * S.orderedMinGen ⟨1, by omega⟩ ∧
      b * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨0, by omega⟩ ∈ S}
  else 0

/-- The invariant `β(S) = min {b ∈ ℕ | n_2 ≤ b * n_1 ∧ b * n_1 - n_2 ∈ S}` (totalized to `0` if
`S.embeddingDimension < 3`). -/
noncomputable def beta (S : AddSubmonoid ℕ) : ℕ :=
  if h : 3 ≤ S.embeddingDimension then
    sInf {b : ℕ | S.orderedMinGen ⟨2, by omega⟩ ≤ b * S.orderedMinGen ⟨1, by omega⟩ ∧
      b * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨2, by omega⟩ ∈ S}
  else 0

/-- For `e(S) = 3`, the defining set of `alpha S` contains `n_0` (so it is nonempty). -/
theorem alpha_set_nonempty {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3) :
    {b : ℕ | S.orderedMinGen ⟨0, by omega⟩ ≤ b * S.orderedMinGen ⟨1, by omega⟩ ∧
      b * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨0, by omega⟩ ∈ S}.Nonempty := by
  refine ⟨S.orderedMinGen ⟨0, by omega⟩, Nat.le_mul_of_pos_right _ (S.orderedMinGen_pos _), ?_⟩
  have hsub : S.orderedMinGen ⟨0, by omega⟩ * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨0,
      by omega⟩ =
      (S.orderedMinGen ⟨1, by omega⟩ - 1) * S.orderedMinGen ⟨0, by omega⟩ := by
    rw [Nat.sub_mul, one_mul, mul_comm]
  rw [hsub, ← smul_eq_mul]
  exact nsmul_mem (S.orderedMinGen_mem _) _

/-- For `e(S) = 3`, the defining set of `beta S` contains `n_2` (so it is nonempty). -/
theorem beta_set_nonempty {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3) :
    {b : ℕ | S.orderedMinGen ⟨2, by omega⟩ ≤ b * S.orderedMinGen ⟨1, by omega⟩ ∧
      b * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨2, by omega⟩ ∈ S}.Nonempty := by
  refine ⟨S.orderedMinGen ⟨2, by omega⟩, Nat.le_mul_of_pos_right _ (S.orderedMinGen_pos _), ?_⟩
  have hsub : S.orderedMinGen ⟨2, by omega⟩ * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨2,
      by omega⟩ =
      (S.orderedMinGen ⟨1, by omega⟩ - 1) * S.orderedMinGen ⟨2, by omega⟩ := by
    rw [Nat.sub_mul, one_mul, mul_comm]
  rw [hsub, ← smul_eq_mul]
  exact nsmul_mem (S.orderedMinGen_mem _) _

/-- `alpha S` attains its defining property when `e(S) = 3`. -/
theorem alpha_spec {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3) :
    S.orderedMinGen ⟨0, by omega⟩ ≤ alpha S * S.orderedMinGen ⟨1, by omega⟩ ∧
      alpha S * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨0, by omega⟩ ∈ S := by
  have h3le : 3 ≤ S.embeddingDimension := by omega
  simp only [alpha, h3le, ↓reduceDIte]
  exact Set.mem_ofPred.mp (Nat.sInf_mem (alpha_set_nonempty h3))

/-- Minimality of `alpha S`. -/
theorem alpha_le {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3) {b : ℕ}
    (hle : S.orderedMinGen ⟨0, by omega⟩ ≤ b * S.orderedMinGen ⟨1, by omega⟩)
    (hmem : b * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨0, by omega⟩ ∈ S) :
    alpha S ≤ b := by
  have h3le : 3 ≤ S.embeddingDimension := by omega
  simp only [alpha, h3le, ↓reduceDIte]
  exact Nat.sInf_le (Set.mem_ofPred.mpr ⟨hle, hmem⟩)

/-- `beta S` attains its defining property when `e(S) = 3`. -/
theorem beta_spec {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3) :
    S.orderedMinGen ⟨2, by omega⟩ ≤ beta S * S.orderedMinGen ⟨1, by omega⟩ ∧
      beta S * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨2, by omega⟩ ∈ S := by
  have h3le : 3 ≤ S.embeddingDimension := by omega
  simp only [beta, h3le, ↓reduceDIte]
  exact Set.mem_ofPred.mp (Nat.sInf_mem (beta_set_nonempty h3))

/-- Minimality of `beta S`. -/
theorem beta_le {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3) {b : ℕ}
    (hle : S.orderedMinGen ⟨2, by omega⟩ ≤ b * S.orderedMinGen ⟨1, by omega⟩)
    (hmem : b * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨2, by omega⟩ ∈ S) :
    beta S ≤ b := by
  have h3le : 3 ≤ S.embeddingDimension := by omega
  simp only [beta, h3le, ↓reduceDIte]
  exact Nat.sInf_le (Set.mem_ofPred.mpr ⟨hle, hmem⟩)

/-- `2 ≤ alpha S` for every numerical semigroup of embedding dimension `3`. -/
theorem two_le_alpha {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3) :
    2 ≤ alpha S := by
  obtain ⟨hle, hmem⟩ := alpha_spec h3
  have h01 : S.orderedMinGen ⟨0, by omega⟩ < S.orderedMinGen ⟨1, by omega⟩ :=
    S.orderedMinGen_strictMono (Fin.mk_lt_mk.mpr (by omega))
  by_contra hlt
  have hcases : alpha S = 0 ∨ alpha S = 1 := by omega
  rcases hcases with h0 | h1
  · rw [h0, zero_mul] at hle
    have := S.orderedMinGen_pos ⟨0, by omega⟩; omega
  · rw [h1, one_mul] at hmem
    have hirr := ((isMinimalGenerator_iff S _).mp
      ((mem_minimalGenerators_iff S).mp (S.orderedMinGen_mem_minimalGenerators ⟨1, by omega⟩))).2.2
    exact hirr (S.orderedMinGen ⟨0, by omega⟩) (S.orderedMinGen_mem _)
      (S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨0, by omega⟩) hmem
      (S.orderedMinGen_pos _) (by omega) (by omega)

/-- `2 ≤ beta S` for every numerical semigroup of embedding dimension `3`. -/
theorem two_le_beta {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3) :
    2 ≤ beta S := by
  obtain ⟨hle, _⟩ := beta_spec h3
  have h12 : S.orderedMinGen ⟨1, by omega⟩ < S.orderedMinGen ⟨2, by omega⟩ :=
    S.orderedMinGen_strictMono (Fin.mk_lt_mk.mpr (by omega))
  by_contra hlt
  have hcases : beta S = 0 ∨ beta S = 1 := by omega
  rcases hcases with h0 | h1
  · rw [h0, zero_mul] at hle
    have := S.orderedMinGen_pos ⟨2, by omega⟩; omega
  · rw [h1, one_mul] at hle; omega

end AlphaBetaDefs

/-! ### Theorem 3.3 (`Thm:LongestReduction`) -/

section LongestReduction

/-- There exists `x ∈ S` with `L(x + n_0) ≠ L(x) + 1` if and only if
`L(α(S) n_1) ≠ L(α(S) n_1 - n_0) + 1`. -/
theorem exists_maxLength_ne_iff_alpha {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3) :
    (∃ x ∈ S, S.maxFactLength (x + S.orderedMinGen ⟨0, by omega⟩) ≠ S.maxFactLength x + 1) ↔
      S.maxFactLength (alpha S * S.orderedMinGen ⟨1, by omega⟩) ≠
        S.maxFactLength (alpha S * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨0,
          by omega⟩) + 1 := by
  have h01 : S.orderedMinGen ⟨0, by omega⟩ < S.orderedMinGen ⟨1, by omega⟩ :=
    S.orderedMinGen_strictMono (Fin.mk_lt_mk.mpr (by omega))
  have h12 : S.orderedMinGen ⟨1, by omega⟩ < S.orderedMinGen ⟨2, by omega⟩ :=
    S.orderedMinGen_strictMono (Fin.mk_lt_mk.mpr (by omega))
  constructor
  · rintro ⟨x, hx, hne⟩
    have hx1 : x + S.orderedMinGen ⟨0, by omega⟩ ∈ S := add_mem hx (S.orderedMinGen_mem _)
    obtain ⟨f, hf, hflen⟩ := S.exists_orderedFactorization_maxFactLength hx1
    have hf0 : f ⟨0, by omega⟩ = 0 := by
      by_contra hpos
      exact hne (maxLength_add_minGen_zero_eq_of_pos (by omega) hx hf (Nat.pos_of_ne_zero hpos)
        hflen)
    set b := f ⟨1, by omega⟩
    set c := f ⟨2, by omega⟩
    have hf_sum : b * S.orderedMinGen ⟨1, by omega⟩ + c * S.orderedMinGen ⟨2, by omega⟩ =
        x + S.orderedMinGen ⟨0, by omega⟩ := by
      have hs := (mem_orderedFactorizations_iff S).mp hf
      rw [fin3_sum' h3, hf0, zero_mul, zero_add] at hs
      exact hs
    have hL_eq : S.maxFactLength (x + S.orderedMinGen ⟨0, by omega⟩) = b + c := by
      rw [← hflen, orderedFactLength_def, fin3_sum' h3, hf0, zero_add]
    obtain ⟨g, hg⟩ := (S.nonempty_orderedFactorizations_iff).mpr hx
    set A := g ⟨0, by omega⟩ + 1
    set B := g ⟨1, by omega⟩
    set C := g ⟨2, by omega⟩
    have hg_sum : A * S.orderedMinGen ⟨0, by omega⟩ + B * S.orderedMinGen ⟨1, by omega⟩ +
        C * S.orderedMinGen ⟨2, by omega⟩ = x + S.orderedMinGen ⟨0, by omega⟩ := by
      have hs := (mem_orderedFactorizations_iff S).mp hg
      rw [fin3_sum' h3] at hs
      simp only [A, B, C, add_mul, one_mul]
      omega
    have hA_pos : 0 < A := by omega
    have hgt_len : A + B + C < b + c := by
      have hg' : (Pi.single ⟨0, by omega⟩ A + Pi.single ⟨1, by omega⟩ B +
          Pi.single ⟨2, by omega⟩ C : Fin S.embeddingDimension → ℕ) ∈
          S.orderedFactorizations (x + S.orderedMinGen ⟨0, by omega⟩) := mkFact3_mem h3 hg_sum
      have hle := S.orderedFactLength_le_maxFactLength hg'
      rw [mkFact3_length h3, hL_eq] at hle
      by_contra hnot
      have heq : A + B + C = b + c := by omega
      have hlen' : orderedFactLength (Pi.single ⟨0, by omega⟩ A + Pi.single ⟨1, by omega⟩ B +
          Pi.single ⟨2, by omega⟩ C : Fin S.embeddingDimension → ℕ) =
          S.maxFactLength (x + S.orderedMinGen ⟨0, by omega⟩) := by
        rw [mkFact3_length h3, hL_eq, heq]
      have h0pos : 0 < (Pi.single ⟨0, by omega⟩ A + Pi.single ⟨1, by omega⟩ B +
          Pi.single ⟨2, by omega⟩ C : Fin S.embeddingDimension → ℕ) ⟨0, by omega⟩ := by
        let e0 : Fin S.embeddingDimension := ⟨0, by omega⟩
        let e1 : Fin S.embeddingDimension := ⟨1, by omega⟩
        let e2 : Fin S.embeddingDimension := ⟨2, by omega⟩
        have h01' : e0 ≠ e1 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [e0, e1] at hv; omega
        have h02' : e0 ≠ e2 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [e0, e2] at hv; omega
        change 0 < (Pi.single e0 A + Pi.single e1 B + Pi.single e2 C :
          Fin S.embeddingDimension → ℕ) e0
        simp [Pi.single_eq_of_ne h01', Pi.single_eq_of_ne h02', hA_pos]
      exact hne (maxLength_add_minGen_zero_eq_of_pos (by omega) hx hg' h0pos hlen')
    have hc_lt : c < C := by
      by_contra hge
      push Not at hge
      by_cases hbb : B ≤ b
      · have h1 : (b - B) * S.orderedMinGen ⟨1, by omega⟩ + (c - C) * S.orderedMinGen ⟨2,
        by omega⟩ =
            A * S.orderedMinGen ⟨0, by omega⟩ := by
          rw [Nat.sub_mul, Nat.sub_mul]
          have := Nat.mul_le_mul_right (S.orderedMinGen ⟨1, by omega⟩) hbb
          have := Nat.mul_le_mul_right (S.orderedMinGen ⟨2, by omega⟩) hge
          omega
        nlinarith
      · push Not at hbb
        have h1 : (c - C) * S.orderedMinGen ⟨2, by omega⟩ =
            A * S.orderedMinGen ⟨0, by omega⟩ + (B - b) * S.orderedMinGen ⟨1, by omega⟩ := by
          rw [Nat.sub_mul, Nat.sub_mul]
          have := Nat.mul_le_mul_right (S.orderedMinGen ⟨1, by omega⟩) (le_of_lt hbb)
          have := Nat.mul_le_mul_right (S.orderedMinGen ⟨2, by omega⟩) hge
          omega
        nlinarith
    have hb_ge_alpha : alpha S ≤ b := by
      have hrel : b * S.orderedMinGen ⟨1, by omega⟩ =
          A * S.orderedMinGen ⟨0, by omega⟩ + B * S.orderedMinGen ⟨1, by omega⟩ +
            (C - c) * S.orderedMinGen ⟨2, by omega⟩ := by
        rw [Nat.sub_mul]
        have := Nat.mul_le_mul_right (S.orderedMinGen ⟨2, by omega⟩) (le_of_lt hc_lt)
        omega
      refine alpha_le h3 ?_ ?_
      · have : S.orderedMinGen ⟨0, by omega⟩ ≤ A * S.orderedMinGen ⟨0, by omega⟩ :=
          Nat.le_mul_of_pos_left _ hA_pos
        omega
      · have hsub : b * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨0, by omega⟩ =
            (A - 1) * S.orderedMinGen ⟨0, by omega⟩ + B * S.orderedMinGen ⟨1, by omega⟩ +
              (C - c) * S.orderedMinGen ⟨2, by omega⟩ := by
          rw [Nat.sub_mul, one_mul]
          have : S.orderedMinGen ⟨0, by omega⟩ ≤ A * S.orderedMinGen ⟨0, by omega⟩ :=
            Nat.le_mul_of_pos_left _ hA_pos
          omega
        rw [hsub]
        exact add_mem (add_mem (by rw [← smul_eq_mul]; exact nsmul_mem (S.orderedMinGen_mem _) _)
          (by rw [← smul_eq_mul]; exact nsmul_mem (S.orderedMinGen_mem _) _))
          (by rw [← smul_eq_mul]; exact nsmul_mem (S.orderedMinGen_mem _) _)
    obtain ⟨hal_le, hal_mem⟩ := alpha_spec h3
    obtain ⟨f', hf', hf'len⟩ := S.exists_orderedFactorization_maxFactLength hal_mem
    set a' := f' ⟨0, by omega⟩
    set b' := f' ⟨1, by omega⟩
    set c' := f' ⟨2, by omega⟩
    have hf'_sum : a' * S.orderedMinGen ⟨0, by omega⟩ + b' * S.orderedMinGen ⟨1, by omega⟩ +
        c' * S.orderedMinGen ⟨2, by omega⟩ =
        alpha S * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨0, by omega⟩ := by
      have hs := (mem_orderedFactorizations_iff S).mp hf'
      rw [fin3_sum' h3] at hs; exact hs
    have hL'_eq : S.maxFactLength (alpha S * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨0,
        by omega⟩) =
        a' + b' + c' := by
      rw [← hf'len, orderedFactLength_def, fin3_sum' h3]
    have hcomb_sum : (a' + 1) * S.orderedMinGen ⟨0, by omega⟩ +
        (b' + (b - alpha S)) * S.orderedMinGen ⟨1, by omega⟩ +
        (c' + c) * S.orderedMinGen ⟨2, by omega⟩ = x + S.orderedMinGen ⟨0, by omega⟩ := by
      rw [add_mul, one_mul, add_mul, Nat.sub_mul, add_mul]
      have h1 := Nat.mul_le_mul_right (S.orderedMinGen ⟨1, by omega⟩) hb_ge_alpha
      omega
    have hcomb_mem : (Pi.single ⟨0, by omega⟩ (a' + 1) +
        Pi.single ⟨1, by omega⟩ (b' + (b - alpha S)) +
        Pi.single ⟨2, by omega⟩ (c' + c) : Fin S.embeddingDimension → ℕ) ∈
        S.orderedFactorizations (x + S.orderedMinGen ⟨0, by omega⟩) := mkFact3_mem h3 hcomb_sum
    have hcomb_lt : (a' + 1) + (b' + (b - alpha S)) + (c' + c) < b + c := by
      have hle := S.orderedFactLength_le_maxFactLength hcomb_mem
      rw [mkFact3_length h3, hL_eq] at hle
      by_contra hnot
      have heq : (a' + 1) + (b' + (b - alpha S)) + (c' + c) = b + c := by omega
      have hlen' : orderedFactLength (Pi.single ⟨0, by omega⟩ (a' + 1) +
          Pi.single ⟨1, by omega⟩ (b' + (b - alpha S)) +
          Pi.single ⟨2, by omega⟩ (c' + c) : Fin S.embeddingDimension → ℕ) =
          S.maxFactLength (x + S.orderedMinGen ⟨0, by omega⟩) := by
        rw [mkFact3_length h3, hL_eq, heq]
      have h0pos : 0 < (Pi.single ⟨0, by omega⟩ (a' + 1) +
          Pi.single ⟨1, by omega⟩ (b' + (b - alpha S)) +
          Pi.single ⟨2, by omega⟩ (c' + c) : Fin S.embeddingDimension → ℕ) ⟨0, by omega⟩ := by
        let e0 : Fin S.embeddingDimension := ⟨0, by omega⟩
        let e1 : Fin S.embeddingDimension := ⟨1, by omega⟩
        let e2 : Fin S.embeddingDimension := ⟨2, by omega⟩
        have h01' : e0 ≠ e1 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [e0, e1] at hv; omega
        have h02' : e0 ≠ e2 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [e0, e2] at hv; omega
        change 0 < (Pi.single e0 (a' + 1) + Pi.single e1 (b' + (b - alpha S)) +
          Pi.single e2 (c' + c) : Fin S.embeddingDimension → ℕ) e0
        simp [Pi.single_eq_of_ne h01', Pi.single_eq_of_ne h02']
      exact hne (maxLength_add_minGen_zero_eq_of_pos (by omega) hx hcomb_mem h0pos hlen')
    have hL_al_ge : alpha S ≤ S.maxFactLength (alpha S * S.orderedMinGen ⟨1, by omega⟩) := by
      have hmem : (Pi.single ⟨0, by omega⟩ 0 + Pi.single ⟨1, by omega⟩ (alpha S) +
          Pi.single ⟨2, by omega⟩ 0 : Fin S.embeddingDimension → ℕ) ∈
          S.orderedFactorizations (alpha S * S.orderedMinGen ⟨1, by omega⟩) :=
        mkFact3_mem h3 (by ring)
      have hle := S.orderedFactLength_le_maxFactLength hmem
      rw [mkFact3_length h3] at hle
      omega
    omega
  · intro hne
    obtain ⟨hle, hmem⟩ := alpha_spec h3
    refine ⟨alpha S * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨0, by omega⟩, hmem, ?_⟩
    rwa [Nat.sub_add_cancel hle]

/-- There exists `x ∈ S` with `ℓ(x + n_2) ≠ ℓ(x) + 1` if and only if
`ℓ(β(S) n_1) ≠ ℓ(β(S) n_1 - n_2) + 1`. -/
theorem exists_minimalLength_ne_iff_beta {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3) :
    (∃ x ∈ S, S.minimalLength (x + S.orderedMinGen ⟨2, by omega⟩) ≠ S.minimalLength x + 1) ↔
      S.minimalLength (beta S * S.orderedMinGen ⟨1, by omega⟩) ≠
        S.minimalLength (beta S * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨2,
          by omega⟩) + 1 := by
  have h01 : S.orderedMinGen ⟨0, by omega⟩ < S.orderedMinGen ⟨1, by omega⟩ :=
    S.orderedMinGen_strictMono (Fin.mk_lt_mk.mpr (by omega))
  have h12 : S.orderedMinGen ⟨1, by omega⟩ < S.orderedMinGen ⟨2, by omega⟩ :=
    S.orderedMinGen_strictMono (Fin.mk_lt_mk.mpr (by omega))
  have h_el : (⟨S.embeddingDimension - 1, by omega⟩ : Fin S.embeddingDimension) = ⟨2, by omega⟩ :=
    Fin.ext (show S.embeddingDimension - 1 = 2 by omega)
  constructor
  · rintro ⟨x, hx, hne⟩
    have hx2 : x + S.orderedMinGen ⟨2, by omega⟩ ∈ S := add_mem hx (S.orderedMinGen_mem _)
    obtain ⟨f, hf, hflen⟩ := S.exists_orderedFactorization_minimalLength hx2
    have hf2 : f ⟨2, by omega⟩ = 0 := by
      by_contra hpos
      have hEq := minimalLength_add_minGen_last_eq_of_pos (by omega) hx (h_el.symm ▸ hf)
        (h_el.symm ▸ Nat.pos_of_ne_zero hpos) (h_el.symm ▸ hflen)
      rw [h_el] at hEq
      exact hne hEq
    set a := f ⟨0, by omega⟩
    set b := f ⟨1, by omega⟩
    have hf_sum : a * S.orderedMinGen ⟨0, by omega⟩ + b * S.orderedMinGen ⟨1, by omega⟩ =
        x + S.orderedMinGen ⟨2, by omega⟩ := by
      have hs := (mem_orderedFactorizations_iff S).mp hf
      rw [fin3_sum' h3, hf2, zero_mul, add_zero] at hs
      exact hs
    have hl_eq : S.minimalLength (x + S.orderedMinGen ⟨2, by omega⟩) = a + b := by
      rw [← hflen, orderedFactLength_def, fin3_sum' h3, hf2, add_zero]
    obtain ⟨g, hg⟩ := (S.nonempty_orderedFactorizations_iff).mpr hx
    set A := g ⟨0, by omega⟩
    set B := g ⟨1, by omega⟩
    set C := g ⟨2, by omega⟩ + 1
    have hg_sum : A * S.orderedMinGen ⟨0, by omega⟩ + B * S.orderedMinGen ⟨1, by omega⟩ +
        C * S.orderedMinGen ⟨2, by omega⟩ = x + S.orderedMinGen ⟨2, by omega⟩ := by
      have hs := (mem_orderedFactorizations_iff S).mp hg
      rw [fin3_sum' h3] at hs
      simp only [A, B, C, add_mul, one_mul]
      omega
    have hC_pos : 0 < C := by omega
    have hlt_len : a + b < A + B + C := by
      have hg' : (Pi.single ⟨0, by omega⟩ A + Pi.single ⟨1, by omega⟩ B +
          Pi.single ⟨2, by omega⟩ C : Fin S.embeddingDimension → ℕ) ∈
          S.orderedFactorizations (x + S.orderedMinGen ⟨2, by omega⟩) := mkFact3_mem h3 hg_sum
      have hle := S.minimalLength_le_orderedFactLength hg'
      rw [mkFact3_length h3, hl_eq] at hle
      by_contra hnot
      have heq : A + B + C = a + b := by omega
      have hlen' : orderedFactLength (Pi.single ⟨0, by omega⟩ A + Pi.single ⟨1, by omega⟩ B +
          Pi.single ⟨2, by omega⟩ C : Fin S.embeddingDimension → ℕ) =
          S.minimalLength (x + S.orderedMinGen ⟨2, by omega⟩) := by
        rw [mkFact3_length h3, hl_eq, heq]
      have h2pos : 0 < (Pi.single ⟨0, by omega⟩ A + Pi.single ⟨1, by omega⟩ B +
          Pi.single ⟨2, by omega⟩ C : Fin S.embeddingDimension → ℕ) ⟨2, by omega⟩ := by
        let e0 : Fin S.embeddingDimension := ⟨0, by omega⟩
        let e1 : Fin S.embeddingDimension := ⟨1, by omega⟩
        let e2 : Fin S.embeddingDimension := ⟨2, by omega⟩
        have h02' : e0 ≠ e2 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [e0, e2] at hv; omega
        have h12' : e1 ≠ e2 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [e1, e2] at hv; omega
        change 0 < (Pi.single e0 A + Pi.single e1 B + Pi.single e2 C :
          Fin S.embeddingDimension → ℕ) e2
        simp [Pi.single_eq_of_ne h02'.symm, Pi.single_eq_of_ne h12'.symm, hC_pos]
      have hEq := minimalLength_add_minGen_last_eq_of_pos (by omega) hx (h_el.symm ▸ hg')
        (h_el.symm ▸ h2pos) (h_el.symm ▸ hlen')
      rw [h_el] at hEq
      exact hne hEq
    have ha_lt : a < A := by
      by_contra hge
      push Not at hge
      by_cases hbb : B ≤ b
      · have h1 : (a - A) * S.orderedMinGen ⟨0, by omega⟩ + (b - B) * S.orderedMinGen ⟨1,
        by omega⟩ =
            C * S.orderedMinGen ⟨2, by omega⟩ := by
          rw [Nat.sub_mul, Nat.sub_mul]
          have := Nat.mul_le_mul_right (S.orderedMinGen ⟨0, by omega⟩) hge
          have := Nat.mul_le_mul_right (S.orderedMinGen ⟨1, by omega⟩) hbb
          omega
        nlinarith
      · push Not at hbb
        have h1 : (a - A) * S.orderedMinGen ⟨0, by omega⟩ =
            (B - b) * S.orderedMinGen ⟨1, by omega⟩ + C * S.orderedMinGen ⟨2, by omega⟩ := by
          rw [Nat.sub_mul, Nat.sub_mul]
          have := Nat.mul_le_mul_right (S.orderedMinGen ⟨0, by omega⟩) hge
          have := Nat.mul_le_mul_right (S.orderedMinGen ⟨1, by omega⟩) (le_of_lt hbb)
          omega
        nlinarith
    have hb_ge_beta : beta S ≤ b := by
      have hrel : b * S.orderedMinGen ⟨1, by omega⟩ =
          (A - a) * S.orderedMinGen ⟨0, by omega⟩ + B * S.orderedMinGen ⟨1, by omega⟩ +
            C * S.orderedMinGen ⟨2, by omega⟩ := by
        rw [Nat.sub_mul]
        have := Nat.mul_le_mul_right (S.orderedMinGen ⟨0, by omega⟩) (le_of_lt ha_lt)
        omega
      refine beta_le h3 ?_ ?_
      · have : S.orderedMinGen ⟨2, by omega⟩ ≤ C * S.orderedMinGen ⟨2, by omega⟩ :=
          Nat.le_mul_of_pos_left _ hC_pos
        omega
      · have hsub : b * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨2, by omega⟩ =
            (A - a) * S.orderedMinGen ⟨0, by omega⟩ + B * S.orderedMinGen ⟨1, by omega⟩ +
              (C - 1) * S.orderedMinGen ⟨2, by omega⟩ := by
          have hc : (C - 1) * S.orderedMinGen ⟨2, by omega⟩ =
              C * S.orderedMinGen ⟨2, by omega⟩ - S.orderedMinGen ⟨2, by omega⟩ := by
            rw [Nat.sub_mul, one_mul]
          have : S.orderedMinGen ⟨2, by omega⟩ ≤ C * S.orderedMinGen ⟨2, by omega⟩ :=
            Nat.le_mul_of_pos_left _ hC_pos
          omega
        rw [hsub]
        exact add_mem (add_mem (by rw [← smul_eq_mul]; exact nsmul_mem (S.orderedMinGen_mem _) _)
          (by rw [← smul_eq_mul]; exact nsmul_mem (S.orderedMinGen_mem _) _))
          (by rw [← smul_eq_mul]; exact nsmul_mem (S.orderedMinGen_mem _) _)
    obtain ⟨hbe_le, hbe_mem⟩ := beta_spec h3
    obtain ⟨f', hf', hf'len⟩ := S.exists_orderedFactorization_minimalLength hbe_mem
    set a' := f' ⟨0, by omega⟩
    set b' := f' ⟨1, by omega⟩
    set c' := f' ⟨2, by omega⟩
    have hf'_sum : a' * S.orderedMinGen ⟨0, by omega⟩ + b' * S.orderedMinGen ⟨1, by omega⟩ +
        c' * S.orderedMinGen ⟨2, by omega⟩ =
        beta S * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨2, by omega⟩ := by
      have hs := (mem_orderedFactorizations_iff S).mp hf'
      rw [fin3_sum' h3] at hs; exact hs
    have hl'_eq : S.minimalLength (beta S * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨2,
        by omega⟩) =
        a' + b' + c' := by
      rw [← hf'len, orderedFactLength_def, fin3_sum' h3]
    have hcomb_sum : (a + a') * S.orderedMinGen ⟨0, by omega⟩ +
        (b' + (b - beta S)) * S.orderedMinGen ⟨1, by omega⟩ +
        (c' + 1) * S.orderedMinGen ⟨2, by omega⟩ = x + S.orderedMinGen ⟨2, by omega⟩ := by
      rw [add_mul, add_mul, Nat.sub_mul, add_mul, one_mul]
      have h1 := Nat.mul_le_mul_right (S.orderedMinGen ⟨1, by omega⟩) hb_ge_beta
      omega
    have hcomb_mem : (Pi.single ⟨0, by omega⟩ (a + a') +
        Pi.single ⟨1, by omega⟩ (b' + (b - beta S)) +
        Pi.single ⟨2, by omega⟩ (c' + 1) : Fin S.embeddingDimension → ℕ) ∈
        S.orderedFactorizations (x + S.orderedMinGen ⟨2, by omega⟩) := mkFact3_mem h3 hcomb_sum
    have hcomb_gt : a + b < (a + a') + (b' + (b - beta S)) + (c' + 1) := by
      have hle := S.minimalLength_le_orderedFactLength hcomb_mem
      rw [mkFact3_length h3, hl_eq] at hle
      by_contra hnot
      have heq : (a + a') + (b' + (b - beta S)) + (c' + 1) = a + b := by omega
      have hlen' : orderedFactLength (Pi.single ⟨0, by omega⟩ (a + a') +
          Pi.single ⟨1, by omega⟩ (b' + (b - beta S)) +
          Pi.single ⟨2, by omega⟩ (c' + 1) : Fin S.embeddingDimension → ℕ) =
          S.minimalLength (x + S.orderedMinGen ⟨2, by omega⟩) := by
        rw [mkFact3_length h3, hl_eq, heq]
      have h2pos : 0 < (Pi.single ⟨0, by omega⟩ (a + a') +
          Pi.single ⟨1, by omega⟩ (b' + (b - beta S)) +
          Pi.single ⟨2, by omega⟩ (c' + 1) : Fin S.embeddingDimension → ℕ) ⟨2, by omega⟩ := by
        let e0 : Fin S.embeddingDimension := ⟨0, by omega⟩
        let e1 : Fin S.embeddingDimension := ⟨1, by omega⟩
        let e2 : Fin S.embeddingDimension := ⟨2, by omega⟩
        have h02' : e0 ≠ e2 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [e0, e2] at hv; omega
        have h12' : e1 ≠ e2 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [e1, e2] at hv; omega
        change 0 < (Pi.single e0 (a + a') + Pi.single e1 (b' + (b - beta S)) +
          Pi.single e2 (c' + 1) : Fin S.embeddingDimension → ℕ) e2
        simp [Pi.single_eq_of_ne h02'.symm, Pi.single_eq_of_ne h12'.symm]
      have hEq := minimalLength_add_minGen_last_eq_of_pos (by omega) hx (h_el.symm ▸ hcomb_mem)
        (h_el.symm ▸ h2pos) (h_el.symm ▸ hlen')
      rw [h_el] at hEq
      exact hne hEq
    have hl_be_le : S.minimalLength (beta S * S.orderedMinGen ⟨1, by omega⟩) ≤ beta S := by
      have hmem : (Pi.single ⟨0, by omega⟩ 0 + Pi.single ⟨1, by omega⟩ (beta S) +
          Pi.single ⟨2, by omega⟩ 0 : Fin S.embeddingDimension → ℕ) ∈
          S.orderedFactorizations (beta S * S.orderedMinGen ⟨1, by omega⟩) :=
        mkFact3_mem h3 (by ring)
      have hle := S.minimalLength_le_orderedFactLength hmem
      rw [mkFact3_length h3] at hle
      omega
    omega
  · intro hne
    obtain ⟨hle, hmem⟩ := beta_spec h3
    refine ⟨beta S * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨2, by omega⟩, hmem, ?_⟩
    rwa [Nat.sub_add_cancel hle]

end LongestReduction

/-! ### Properties of `α(M)` and `β(M)` (`Prop:LongestFacts`) -/

section LongestFacts

/-- Every factorization `(a, b, c) ∈ Z(α(S) n_1 - n_0)` has middle coordinate `b = 0`. -/
theorem alpha_fact_mid_eq_zero {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3)
    {f : Fin S.embeddingDimension → ℕ}
    (hf : f ∈ S.orderedFactorizations (alpha S * S.orderedMinGen ⟨1,
      by omega⟩ - S.orderedMinGen ⟨0, by omega⟩)) :
    f ⟨1, by omega⟩ = 0 := by
  by_contra hne
  have hsum := (mem_orderedFactorizations_iff S).mp hf
  rw [fin3_sum' h3] at hsum
  obtain ⟨hal_le, _⟩ := alpha_spec h3
  have hb_lt : f ⟨1, by omega⟩ < alpha S := by
    by_contra hge
    push Not at hge
    have : alpha S * S.orderedMinGen ⟨1, by omega⟩ ≤ f ⟨1, by omega⟩ * S.orderedMinGen ⟨1,
        by omega⟩ :=
      Nat.mul_le_mul_right _ hge
    have hpos := S.orderedMinGen_pos ⟨0, by omega⟩
    omega
  have hmem' : (alpha S - f ⟨1, by omega⟩) * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨0,
      by omega⟩ ∈
      S := by
    have heq : (alpha S - f ⟨1, by omega⟩) * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨0,
        by omega⟩ =
        f ⟨0, by omega⟩ * S.orderedMinGen ⟨0, by omega⟩ + f ⟨2, by omega⟩ * S.orderedMinGen ⟨2,
          by omega⟩ := by
      rw [Nat.sub_mul]
      have h1 := Nat.mul_le_mul_right (S.orderedMinGen ⟨1, by omega⟩) (le_of_lt hb_lt)
      omega
    rw [heq]
    exact add_mem (by rw [← smul_eq_mul]; exact nsmul_mem (S.orderedMinGen_mem _) _)
      (by rw [← smul_eq_mul]; exact nsmul_mem (S.orderedMinGen_mem _) _)
  have hle' : S.orderedMinGen ⟨0, by omega⟩ ≤
      (alpha S - f ⟨1, by omega⟩) * S.orderedMinGen ⟨1, by omega⟩ := by
    have h01 : S.orderedMinGen ⟨0, by omega⟩ < S.orderedMinGen ⟨1, by omega⟩ :=
      S.orderedMinGen_strictMono (Fin.mk_lt_mk.mpr (by omega))
    have : 1 * S.orderedMinGen ⟨1, by omega⟩ ≤ (alpha S - f ⟨1, by omega⟩) * S.orderedMinGen ⟨1,
        by omega⟩ :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hle_al := alpha_le h3 hle' hmem'
  omega

/-- If `L(α(S) n_1) ≠ L(α(S) n_1 - n_0) + 1`, then `L(α(S) n_1) = α(S)`. -/
theorem maxLength_alpha_eq_of_ne {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3)
    (hne : S.maxFactLength (alpha S * S.orderedMinGen ⟨1, by omega⟩) ≠
      S.maxFactLength (alpha S * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨0,
        by omega⟩) + 1) :
    S.maxFactLength (alpha S * S.orderedMinGen ⟨1, by omega⟩) = alpha S := by
  obtain ⟨hal_le, hal_mem⟩ := alpha_spec h3
  have h12 : S.orderedMinGen ⟨1, by omega⟩ < S.orderedMinGen ⟨2, by omega⟩ :=
    S.orderedMinGen_strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hmem_al : alpha S * S.orderedMinGen ⟨1, by omega⟩ ∈ S := by
    rw [← smul_eq_mul]; exact nsmul_mem (S.orderedMinGen_mem _) _
  obtain ⟨f, hf, hflen⟩ := S.exists_orderedFactorization_maxFactLength hmem_al
  have hf0 : f ⟨0, by omega⟩ = 0 := by
    by_contra hpos
    have hEq := maxLength_add_minGen_zero_eq_of_pos (by omega) hal_mem
      (by rwa [Nat.sub_add_cancel hal_le]) (Nat.pos_of_ne_zero hpos)
      (by rwa [Nat.sub_add_cancel hal_le])
    rw [Nat.sub_add_cancel hal_le] at hEq
    exact hne hEq
  have hf_sum := (mem_orderedFactorizations_iff S).mp hf
  rw [fin3_sum' h3, hf0, zero_mul, zero_add] at hf_sum
  have hle_al : S.maxFactLength (alpha S * S.orderedMinGen ⟨1, by omega⟩) ≤ alpha S := by
    rw [← hflen, orderedFactLength_def, fin3_sum' h3, hf0, zero_add]
    have hpos1 := S.orderedMinGen_pos ⟨1, by omega⟩
    nlinarith
  have hge_al : alpha S ≤ S.maxFactLength (alpha S * S.orderedMinGen ⟨1, by omega⟩) := by
    have hm : (Pi.single ⟨0, by omega⟩ 0 + Pi.single ⟨1, by omega⟩ (alpha S) +
        Pi.single ⟨2, by omega⟩ 0 : Fin S.embeddingDimension → ℕ) ∈
        S.orderedFactorizations (alpha S * S.orderedMinGen ⟨1, by omega⟩) :=
          mkFact3_mem h3 (by ring)
    have hle := S.orderedFactLength_le_maxFactLength hm
    rw [mkFact3_length h3] at hle; omega
  omega

/-- `L(α(S) n_1) ≠ L(α(S) n_1 - n_0) + 1` if and only if every factorization
`(a, 0, c) ∈ Z(α(S) n_1)` satisfies `a + c < α(S)`. -/
theorem maxLength_alpha_ne_iff {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3) :
    S.maxFactLength (alpha S * S.orderedMinGen ⟨1, by omega⟩) ≠
      S.maxFactLength (alpha S * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨0,
        by omega⟩) + 1 ↔
      ∀ f ∈ S.orderedFactorizations (alpha S * S.orderedMinGen ⟨1, by omega⟩),
        f ⟨1, by omega⟩ = 0 → f ⟨0, by omega⟩ + f ⟨2, by omega⟩ < alpha S := by
  obtain ⟨hal_le, hal_mem⟩ := alpha_spec h3
  have h12 : S.orderedMinGen ⟨1, by omega⟩ < S.orderedMinGen ⟨2, by omega⟩ :=
    S.orderedMinGen_strictMono (Fin.mk_lt_mk.mpr (by omega))
  constructor
  · intro hne f hf hf1
    have hL := maxLength_alpha_eq_of_ne h3 hne
    have hsum := (mem_orderedFactorizations_iff S).mp hf
    rw [fin3_sum' h3, hf1, zero_mul, add_zero] at hsum
    by_cases hf0 : f ⟨0, by omega⟩ = 0
    · rw [hf0, zero_mul, zero_add] at hsum
      have hpos : 0 < alpha S := by have := two_le_alpha h3; omega
      have hpos1 := S.orderedMinGen_pos ⟨1, by omega⟩
      nlinarith
    · have hle := S.orderedFactLength_le_maxFactLength hf
      rw [orderedFactLength_def, fin3_sum' h3, hf1, add_zero, hL] at hle
      by_contra hge
      have heq : f ⟨0, by omega⟩ + f ⟨2, by omega⟩ = alpha S := by omega
      have hlen : orderedFactLength f = S.maxFactLength (alpha S * S.orderedMinGen ⟨1,
          by omega⟩) := by
        rw [orderedFactLength_def, fin3_sum' h3, hf1, add_zero, hL, heq]
      have hEq := maxLength_add_minGen_zero_eq_of_pos (by omega) hal_mem
        (by rwa [Nat.sub_add_cancel hal_le]) (Nat.pos_of_ne_zero hf0)
        (by rwa [Nat.sub_add_cancel hal_le])
      rw [Nat.sub_add_cancel hal_le] at hEq
      exact hne hEq
  · intro hall heq
    obtain ⟨f, hf, hflen⟩ := S.exists_orderedFactorization_maxFactLength hal_mem
    have hf1 := alpha_fact_mid_eq_zero h3 hf
    have hsum := (mem_orderedFactorizations_iff S).mp hf
    rw [fin3_sum' h3, hf1, zero_mul, add_zero] at hsum
    let g : Fin S.embeddingDimension → ℕ :=
      Pi.single ⟨0, by omega⟩ (f ⟨0, by omega⟩ + 1) + Pi.single ⟨1, by omega⟩ 0 +
        Pi.single ⟨2, by omega⟩ (f ⟨2, by omega⟩)
    have hg : g ∈ S.orderedFactorizations (alpha S * S.orderedMinGen ⟨1, by omega⟩) := by
      refine mkFact3_mem h3 ?_
      rw [add_mul, one_mul, zero_mul, add_zero]
      omega
    have hga := mkFact3_apply h3 (f ⟨0, by omega⟩ + 1) 0 (f ⟨2, by omega⟩)
    have hg_lt := hall g hg hga.2.1
    dsimp only [g] at hg_lt
    rw [hga.1, hga.2.2] at hg_lt
    have hge_al : alpha S ≤ S.maxFactLength (alpha S * S.orderedMinGen ⟨1, by omega⟩) := by
      have hm : (Pi.single ⟨0, by omega⟩ 0 + Pi.single ⟨1, by omega⟩ (alpha S) +
          Pi.single ⟨2, by omega⟩ 0 : Fin S.embeddingDimension → ℕ) ∈
          S.orderedFactorizations (alpha S * S.orderedMinGen ⟨1, by omega⟩) :=
            mkFact3_mem h3 (by ring)
      have hle := S.orderedFactLength_le_maxFactLength hm
      rw [mkFact3_length h3] at hle; omega
    have hfl : S.maxFactLength (alpha S * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨0,
        by omega⟩) =
        f ⟨0, by omega⟩ + f ⟨2, by omega⟩ := by
      rw [← hflen, orderedFactLength_def, fin3_sum' h3, hf1, add_zero]
    omega

/-- If `α(S) = 2` or `α(S) = n_0`, then `L(α(S) n_1) = L(α(S) n_1 - n_0) + 1`. -/
theorem maxLength_alpha_eq_of_eq_two_or_minGen_zero {S : AddSubmonoid ℕ}
    (h3 : S.embeddingDimension = 3)
    (h : alpha S = 2 ∨ alpha S = S.orderedMinGen ⟨0, by omega⟩) :
    S.maxFactLength (alpha S * S.orderedMinGen ⟨1, by omega⟩) =
      S.maxFactLength (alpha S * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨0,
        by omega⟩) + 1 := by
  by_contra hne
  have hall := (maxLength_alpha_ne_iff h3).mp hne
  rcases h with h2 | hn0
  · obtain ⟨hal_le, hal_mem⟩ := alpha_spec h3
    obtain ⟨f, hf⟩ := (S.nonempty_orderedFactorizations_iff).mpr hal_mem
    have hf1 := alpha_fact_mid_eq_zero h3 hf
    have hsum := (mem_orderedFactorizations_iff S).mp hf
    rw [fin3_sum' h3, hf1, zero_mul, add_zero] at hsum
    let g : Fin S.embeddingDimension → ℕ :=
      Pi.single ⟨0, by omega⟩ (f ⟨0, by omega⟩ + 1) + Pi.single ⟨1, by omega⟩ 0 +
        Pi.single ⟨2, by omega⟩ (f ⟨2, by omega⟩)
    have hg : g ∈ S.orderedFactorizations (alpha S * S.orderedMinGen ⟨1, by omega⟩) := by
      refine mkFact3_mem h3 ?_
      rw [add_mul, one_mul, zero_mul, add_zero]; omega
    have hga := mkFact3_apply h3 (f ⟨0, by omega⟩ + 1) 0 (f ⟨2, by omega⟩)
    have hglt := hall g hg hga.2.1
    dsimp only [g] at hglt
    rw [hga.1, hga.2.2] at hglt
    have hf0 : f ⟨0, by omega⟩ = 0 := by omega
    have hf2 : f ⟨2, by omega⟩ = 0 := by omega
    rw [hf0, hf2, zero_mul, zero_mul, add_zero, h2] at hsum
    have h01 : S.orderedMinGen ⟨0, by omega⟩ < S.orderedMinGen ⟨1, by omega⟩ :=
      S.orderedMinGen_strictMono (Fin.mk_lt_mk.mpr (by omega))
    omega
  · let g : Fin S.embeddingDimension → ℕ :=
      Pi.single ⟨0, by omega⟩ (S.orderedMinGen ⟨1, by omega⟩) + Pi.single ⟨1, by omega⟩ 0 +
        Pi.single ⟨2, by omega⟩ 0
    have hg : g ∈ S.orderedFactorizations (alpha S * S.orderedMinGen ⟨1, by omega⟩) :=
      mkFact3_mem h3 (by rw [hn0]; ring)
    have hga := mkFact3_apply h3 (S.orderedMinGen ⟨1, by omega⟩) 0 0
    have hglt := hall g hg hga.2.1
    dsimp only [g] at hglt
    rw [hga.1, hga.2.2] at hglt
    have h01 : S.orderedMinGen ⟨0, by omega⟩ < S.orderedMinGen ⟨1, by omega⟩ :=
      S.orderedMinGen_strictMono (Fin.mk_lt_mk.mpr (by omega))
    omega

/-- Upper bound `α(S) ≤ n_0`. -/
theorem alpha_le_minGen_zero {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3) :
    alpha S ≤ S.orderedMinGen ⟨0, by omega⟩ := by
  refine alpha_le h3 (Nat.le_mul_of_pos_right _ (S.orderedMinGen_pos _)) ?_
  have hsub : S.orderedMinGen ⟨0, by omega⟩ * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨0,
      by omega⟩ =
      (S.orderedMinGen ⟨1, by omega⟩ - 1) * S.orderedMinGen ⟨0, by omega⟩ := by
    rw [Nat.sub_mul, one_mul, mul_comm]
  rw [hsub, ← smul_eq_mul]
  exact nsmul_mem (S.orderedMinGen_mem _) _

/-- Every factorization `(a, b, c) ∈ Z(β(S) n_1 - n_2)` has middle coordinate `b = 0`. -/
theorem beta_fact_mid_eq_zero {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3)
    {f : Fin S.embeddingDimension → ℕ}
    (hf : f ∈ S.orderedFactorizations (beta S * S.orderedMinGen ⟨1,
      by omega⟩ - S.orderedMinGen ⟨2, by omega⟩)) :
    f ⟨1, by omega⟩ = 0 := by
  by_contra hne
  have hsum := (mem_orderedFactorizations_iff S).mp hf
  rw [fin3_sum' h3] at hsum
  obtain ⟨hbe_le, _⟩ := beta_spec h3
  have hb_lt : f ⟨1, by omega⟩ < beta S := by
    by_contra hge
    push Not at hge
    have : beta S * S.orderedMinGen ⟨1, by omega⟩ ≤ f ⟨1, by omega⟩ * S.orderedMinGen ⟨1,
        by omega⟩ :=
      Nat.mul_le_mul_right _ hge
    have hpos := S.orderedMinGen_pos ⟨2, by omega⟩
    omega
  have hle' : S.orderedMinGen ⟨2, by omega⟩ ≤
      (beta S - f ⟨1, by omega⟩) * S.orderedMinGen ⟨1, by omega⟩ := by
    rw [Nat.sub_mul]
    have h1 := Nat.mul_le_mul_right (S.orderedMinGen ⟨1, by omega⟩) (le_of_lt hb_lt)
    omega
  have hmem' : (beta S - f ⟨1, by omega⟩) * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨2,
      by omega⟩ ∈
      S := by
    have heq : (beta S - f ⟨1, by omega⟩) * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨2,
        by omega⟩ =
        f ⟨0, by omega⟩ * S.orderedMinGen ⟨0, by omega⟩ + f ⟨2, by omega⟩ * S.orderedMinGen ⟨2,
          by omega⟩ := by
      rw [Nat.sub_mul]
      have h1 := Nat.mul_le_mul_right (S.orderedMinGen ⟨1, by omega⟩) (le_of_lt hb_lt)
      omega
    rw [heq]
    exact add_mem (by rw [← smul_eq_mul]; exact nsmul_mem (S.orderedMinGen_mem _) _)
      (by rw [← smul_eq_mul]; exact nsmul_mem (S.orderedMinGen_mem _) _)
  have hle_be := beta_le h3 hle' hmem'
  omega

/-- If `ℓ(β(S) n_1) ≠ ℓ(β(S) n_1 - n_2) + 1`, then `ℓ(β(S) n_1) = β(S)`
(using the corrected shift `- n_2`; see `README.md#formalization-notes` Item 3). -/
theorem minimalLength_beta_eq_of_ne {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3)
    (hne : S.minimalLength (beta S * S.orderedMinGen ⟨1, by omega⟩) ≠
      S.minimalLength (beta S * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨2,
        by omega⟩) + 1) :
    S.minimalLength (beta S * S.orderedMinGen ⟨1, by omega⟩) = beta S := by
  obtain ⟨hbe_le, hbe_mem⟩ := beta_spec h3
  have h01 : S.orderedMinGen ⟨0, by omega⟩ < S.orderedMinGen ⟨1, by omega⟩ :=
    S.orderedMinGen_strictMono (Fin.mk_lt_mk.mpr (by omega))
  have h_el : (⟨S.embeddingDimension - 1, by omega⟩ : Fin S.embeddingDimension) = ⟨2, by omega⟩ :=
    Fin.ext (show S.embeddingDimension - 1 = 2 by omega)
  have hmem_be : beta S * S.orderedMinGen ⟨1, by omega⟩ ∈ S := by
    rw [← smul_eq_mul]; exact nsmul_mem (S.orderedMinGen_mem _) _
  obtain ⟨f, hf, hflen⟩ := S.exists_orderedFactorization_minimalLength hmem_be
  have hf2 : f ⟨2, by omega⟩ = 0 := by
    by_contra hpos
    have hEq := minimalLength_add_minGen_last_eq_of_pos (by omega) hbe_mem
      (by rwa [h_el, Nat.sub_add_cancel hbe_le]) (h_el.symm ▸ Nat.pos_of_ne_zero hpos)
      (by rwa [h_el, Nat.sub_add_cancel hbe_le])
    rw [h_el, Nat.sub_add_cancel hbe_le] at hEq
    exact hne hEq
  have hf_sum := (mem_orderedFactorizations_iff S).mp hf
  rw [fin3_sum' h3, hf2, zero_mul, add_zero] at hf_sum
  have hge_be : beta S ≤ S.minimalLength (beta S * S.orderedMinGen ⟨1, by omega⟩) := by
    rw [← hflen, orderedFactLength_def, fin3_sum' h3, hf2, add_zero]
    nlinarith
  have hle_be : S.minimalLength (beta S * S.orderedMinGen ⟨1, by omega⟩) ≤ beta S := by
    have hm : (Pi.single ⟨0, by omega⟩ 0 + Pi.single ⟨1, by omega⟩ (beta S) +
        Pi.single ⟨2, by omega⟩ 0 : Fin S.embeddingDimension → ℕ) ∈
        S.orderedFactorizations (beta S * S.orderedMinGen ⟨1, by omega⟩) := mkFact3_mem h3 (by ring)
    have hle := S.minimalLength_le_orderedFactLength hm
    rw [mkFact3_length h3] at hle; omega
  omega

/-- `ℓ(β(S) n_1) ≠ ℓ(β(S) n_1 - n_2) + 1` if and only if every factorization
`(a, 0, c) ∈ Z(β(S) n_1)` satisfies `a + c > β(S)`. -/
theorem minimalLength_beta_ne_iff {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3) :
    S.minimalLength (beta S * S.orderedMinGen ⟨1, by omega⟩) ≠
      S.minimalLength (beta S * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨2, by omega⟩) + 1 ↔
      ∀ f ∈ S.orderedFactorizations (beta S * S.orderedMinGen ⟨1, by omega⟩),
        f ⟨1, by omega⟩ = 0 → beta S < f ⟨0, by omega⟩ + f ⟨2, by omega⟩ := by
  obtain ⟨hbe_le, hbe_mem⟩ := beta_spec h3
  have h01 : S.orderedMinGen ⟨0, by omega⟩ < S.orderedMinGen ⟨1, by omega⟩ :=
    S.orderedMinGen_strictMono (Fin.mk_lt_mk.mpr (by omega))
  have h_el : (⟨S.embeddingDimension - 1, by omega⟩ : Fin S.embeddingDimension) = ⟨2, by omega⟩ :=
    Fin.ext (show S.embeddingDimension - 1 = 2 by omega)
  constructor
  · intro hne f hf hf1
    have hl := minimalLength_beta_eq_of_ne h3 hne
    have hsum := (mem_orderedFactorizations_iff S).mp hf
    rw [fin3_sum' h3, hf1, zero_mul, add_zero] at hsum
    by_cases hf2 : f ⟨2, by omega⟩ = 0
    · rw [hf2, zero_mul, add_zero] at hsum
      have hpos : 0 < beta S := by have := two_le_beta h3; omega
      nlinarith
    · have hle := S.minimalLength_le_orderedFactLength hf
      rw [orderedFactLength_def, fin3_sum' h3, hf1, add_zero, hl] at hle
      by_contra hnot
      have heq : f ⟨0, by omega⟩ + f ⟨2, by omega⟩ = beta S := by omega
      have hlen : orderedFactLength f = S.minimalLength (beta S * S.orderedMinGen ⟨1,
          by omega⟩) := by
        rw [orderedFactLength_def, fin3_sum' h3, hf1, add_zero, hl, heq]
      have hEq := minimalLength_add_minGen_last_eq_of_pos (by omega) hbe_mem
        (by rwa [h_el, Nat.sub_add_cancel hbe_le]) (h_el.symm ▸ Nat.pos_of_ne_zero hf2)
        (by rwa [h_el, Nat.sub_add_cancel hbe_le])
      rw [h_el, Nat.sub_add_cancel hbe_le] at hEq
      exact hne hEq
  · intro hall heq
    obtain ⟨f, hf, hflen⟩ := S.exists_orderedFactorization_minimalLength hbe_mem
    have hf1 := beta_fact_mid_eq_zero h3 hf
    have hsum := (mem_orderedFactorizations_iff S).mp hf
    rw [fin3_sum' h3, hf1, zero_mul, add_zero] at hsum
    let g : Fin S.embeddingDimension → ℕ :=
      Pi.single ⟨0, by omega⟩ (f ⟨0, by omega⟩) + Pi.single ⟨1, by omega⟩ 0 +
        Pi.single ⟨2, by omega⟩ (f ⟨2, by omega⟩ + 1)
    have hg : g ∈ S.orderedFactorizations (beta S * S.orderedMinGen ⟨1, by omega⟩) := by
      refine mkFact3_mem h3 ?_
      rw [add_mul, one_mul, zero_mul, add_zero]; omega
    have hga := mkFact3_apply h3 (f ⟨0, by omega⟩) 0 (f ⟨2, by omega⟩ + 1)
    have hggt := hall g hg hga.2.1
    dsimp only [g] at hggt
    rw [hga.1, hga.2.2] at hggt
    have hle_be : S.minimalLength (beta S * S.orderedMinGen ⟨1, by omega⟩) ≤ beta S := by
      have hm : (Pi.single ⟨0, by omega⟩ 0 + Pi.single ⟨1, by omega⟩ (beta S) +
          Pi.single ⟨2, by omega⟩ 0 : Fin S.embeddingDimension → ℕ) ∈
          S.orderedFactorizations (beta S * S.orderedMinGen ⟨1, by omega⟩) :=
            mkFact3_mem h3 (by ring)
      have hle := S.minimalLength_le_orderedFactLength hm
      rw [mkFact3_length h3] at hle; omega
    have hfl : S.minimalLength (beta S * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨2,
        by omega⟩) =
        f ⟨0, by omega⟩ + f ⟨2, by omega⟩ := by
      rw [← hflen, orderedFactLength_def, fin3_sum' h3, hf1, add_zero]
    omega

/-- If `β(S) = n_2`, then `ℓ(β(S) n_1) = ℓ(β(S) n_1 - n_2) + 1`. -/
theorem minimalLength_beta_eq_of_eq_minGen_two {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3)
    (h : beta S = S.orderedMinGen ⟨2, by omega⟩) :
    S.minimalLength (beta S * S.orderedMinGen ⟨1, by omega⟩) =
      S.minimalLength (beta S * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨2,
        by omega⟩) + 1 := by
  by_contra hne
  have hall := (minimalLength_beta_ne_iff h3).mp hne
  let g : Fin S.embeddingDimension → ℕ :=
    Pi.single ⟨0, by omega⟩ 0 + Pi.single ⟨1, by omega⟩ 0 +
      Pi.single ⟨2, by omega⟩ (S.orderedMinGen ⟨1, by omega⟩)
  have hg : g ∈ S.orderedFactorizations (beta S * S.orderedMinGen ⟨1, by omega⟩) :=
    mkFact3_mem h3 (by rw [h]; ring)
  have hga := mkFact3_apply h3 0 0 (S.orderedMinGen ⟨1, by omega⟩)
  have hggt := hall g hg hga.2.1
  dsimp only [g] at hggt
  rw [hga.1, hga.2.2] at hggt
  have h12 : S.orderedMinGen ⟨1, by omega⟩ < S.orderedMinGen ⟨2, by omega⟩ :=
    S.orderedMinGen_strictMono (Fin.mk_lt_mk.mpr (by omega))
  omega

/-- Upper bound `β(S) ≤ n_2`. -/
theorem beta_le_minGen_two {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3) :
    beta S ≤ S.orderedMinGen ⟨2, by omega⟩ := by
  refine beta_le h3 (Nat.le_mul_of_pos_right _ (S.orderedMinGen_pos _)) ?_
  have hsub : S.orderedMinGen ⟨2, by omega⟩ * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨2,
      by omega⟩ =
      (S.orderedMinGen ⟨1, by omega⟩ - 1) * S.orderedMinGen ⟨2, by omega⟩ := by
    rw [Nat.sub_mul, one_mul, mul_comm]
  rw [hsub, ← smul_eq_mul]
  exact nsmul_mem (S.orderedMinGen_mem _) _

end LongestFacts

/-! ### `0`-matrix characterization for three Betti elements (`Thm:Longest0Matrix`) -/

section LongestZeroMatrix

/-- For a numerical semigroup of embedding dimension `3` with `|Betti(S)| = 3`, `α(S) = c_1`. -/
theorem alpha_eq_minRelMult_one {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3)
    (hB : S.factBettiElements.ncard = 3) :
    alpha S = S.minRelMult ⟨1, by omega⟩ := by
  obtain ⟨h01, h02, h12⟩ := fin3_ne_triple h3
  have hr10_pos : 0 < S.minRelCoeff ⟨1, by omega⟩ ⟨0, by omega⟩ :=
    minRelCoeff_pos_of_card_bettiElements_eq_three h3 hB h01.symm
  have hrel1 := minRelMult_mul_minGen_eq_add h3 h01.symm h12 h02
  apply le_antisymm
  · refine alpha_le h3 ?_ ?_
    · have : S.orderedMinGen ⟨0, by omega⟩ ≤ S.minRelCoeff ⟨1, by omega⟩ ⟨0, by omega⟩ *
          S.orderedMinGen ⟨0, by omega⟩ := Nat.le_mul_of_pos_left _ hr10_pos
      omega
    · have hsub : S.minRelMult ⟨1, by omega⟩ * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨0,
      by omega⟩ =
          (S.minRelCoeff ⟨1, by omega⟩ ⟨0, by omega⟩ - 1) * S.orderedMinGen ⟨0, by omega⟩ +
            S.minRelCoeff ⟨1, by omega⟩ ⟨2, by omega⟩ * S.orderedMinGen ⟨2, by omega⟩ := by
        rw [Nat.sub_mul, one_mul]
        have : S.orderedMinGen ⟨0, by omega⟩ ≤ S.minRelCoeff ⟨1, by omega⟩ ⟨0, by omega⟩ *
            S.orderedMinGen ⟨0, by omega⟩ := Nat.le_mul_of_pos_left _ hr10_pos
        omega
      change S.minRelMult ⟨1, by omega⟩ * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨0,
        by omega⟩ ∈ S
      rw [hsub]
      exact add_mem (by rw [← smul_eq_mul]; exact nsmul_mem (S.orderedMinGen_mem _) _)
        (by rw [← smul_eq_mul]; exact nsmul_mem (S.orderedMinGen_mem _) _)
  · obtain ⟨hal_le, hal_mem⟩ := alpha_spec h3
    obtain ⟨f, hf⟩ := (S.nonempty_orderedFactorizations_iff).mpr hal_mem
    have hf1 := alpha_fact_mid_eq_zero h3 hf
    have hsum := (mem_orderedFactorizations_iff S).mp hf
    rw [fin3_sum' h3, hf1, zero_mul, add_zero] at hsum
    have hg : (Pi.single ⟨0, by omega⟩ (f ⟨0, by omega⟩ + 1) + Pi.single ⟨1, by omega⟩ 0 +
        Pi.single ⟨2, by omega⟩ (f ⟨2, by omega⟩) :
        Fin S.embeddingDimension →
          ℕ) ∈ S.orderedFactorizations (alpha S * S.orderedMinGen ⟨1, by omega⟩) := by
      refine mkFact3_mem h3 ?_
      rw [add_mul, one_mul, zero_mul, add_zero]; omega
    have hg1 : (Pi.single ⟨0, by omega⟩ (f ⟨0, by omega⟩ + 1) + Pi.single ⟨1, by omega⟩ 0 +
        Pi.single ⟨2, by omega⟩ (f ⟨2, by omega⟩) :
        Fin S.embeddingDimension → ℕ) ⟨1, by omega⟩ = 0 := by simp
    have hal_pos : 0 < alpha S := by have := two_le_alpha h3; omega
    exact S.minRelMult_le hal_pos hg hg1

/-- For `|Betti(S)| = 3`, `β(S) = c_1`. -/
theorem beta_eq_minRelMult_one {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3)
    (hB : S.factBettiElements.ncard = 3) :
    beta S = S.minRelMult ⟨1, by omega⟩ := by
  obtain ⟨h01, h02, h12⟩ := fin3_ne_triple h3
  have hr12_pos : 0 < S.minRelCoeff ⟨1, by omega⟩ ⟨2, by omega⟩ :=
    minRelCoeff_pos_of_card_bettiElements_eq_three h3 hB h12
  have hrel1 := minRelMult_mul_minGen_eq_add h3 h01.symm h12 h02
  apply le_antisymm
  · refine beta_le h3 ?_ ?_
    · have : S.orderedMinGen ⟨2, by omega⟩ ≤ S.minRelCoeff ⟨1, by omega⟩ ⟨2, by omega⟩ *
          S.orderedMinGen ⟨2, by omega⟩ := Nat.le_mul_of_pos_left _ hr12_pos
      omega
    · have hsub : S.minRelMult ⟨1, by omega⟩ * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨2,
      by omega⟩ =
          S.minRelCoeff ⟨1, by omega⟩ ⟨0, by omega⟩ * S.orderedMinGen ⟨0, by omega⟩ +
            (S.minRelCoeff ⟨1, by omega⟩ ⟨2, by omega⟩ - 1) * S.orderedMinGen ⟨2, by omega⟩ := by
        rw [Nat.sub_mul, one_mul]
        have : S.orderedMinGen ⟨2, by omega⟩ ≤ S.minRelCoeff ⟨1, by omega⟩ ⟨2, by omega⟩ *
            S.orderedMinGen ⟨2, by omega⟩ := Nat.le_mul_of_pos_left _ hr12_pos
        omega
      change S.minRelMult ⟨1, by omega⟩ * S.orderedMinGen ⟨1, by omega⟩ - S.orderedMinGen ⟨2,
        by omega⟩ ∈ S
      rw [hsub]
      exact add_mem (by rw [← smul_eq_mul]; exact nsmul_mem (S.orderedMinGen_mem _) _)
        (by rw [← smul_eq_mul]; exact nsmul_mem (S.orderedMinGen_mem _) _)
  · obtain ⟨hbe_le, hbe_mem⟩ := beta_spec h3
    obtain ⟨f, hf⟩ := (S.nonempty_orderedFactorizations_iff).mpr hbe_mem
    have hf1 := beta_fact_mid_eq_zero h3 hf
    have hsum := (mem_orderedFactorizations_iff S).mp hf
    rw [fin3_sum' h3, hf1, zero_mul, add_zero] at hsum
    have hg : (Pi.single ⟨0, by omega⟩ (f ⟨0, by omega⟩) + Pi.single ⟨1, by omega⟩ 0 +
        Pi.single ⟨2, by omega⟩ (f ⟨2, by omega⟩ + 1) :
        Fin S.embeddingDimension →
          ℕ) ∈ S.orderedFactorizations (beta S * S.orderedMinGen ⟨1, by omega⟩) := by
      refine mkFact3_mem h3 ?_
      rw [add_mul, one_mul, zero_mul, add_zero]; omega
    have hg1 : (Pi.single ⟨0, by omega⟩ (f ⟨0, by omega⟩) + Pi.single ⟨1, by omega⟩ 0 +
        Pi.single ⟨2, by omega⟩ (f ⟨2, by omega⟩ + 1) :
        Fin S.embeddingDimension → ℕ) ⟨1, by omega⟩ = 0 := by simp
    have hbe_pos : 0 < beta S := by have := two_le_beta h3; omega
    exact S.minRelMult_le hbe_pos hg hg1

/-- For `S` of embedding dimension `3` with `|Betti(S)| = 3` and associated `0`-matrix
`A = associatedZeroMatrix hS`, the identity `L(x + n_0) = L(x) + 1` holds for all `x ∈ S` if and
only if `A 0 1 + A 2 1 ≤ A 1 0 + A 1 2` (i.e. `r_{12} + r_{32} ≤ r_{21} + r_{23}`). -/
theorem forall_maxLength_eq_iff_zeroMatrix {S : AddSubmonoid ℕ} (hS : IsThreeBettiEdimThree S) :
    (∀ x ∈ S, S.maxFactLength (x + S.orderedMinGen ⟨0, by have := hS.2.1; omega⟩) =
      S.maxFactLength x + 1) ↔
      associatedZeroMatrix hS 0 1 + associatedZeroMatrix hS 2 1 ≤
        associatedZeroMatrix hS 1 0 + associatedZeroMatrix hS 1 2 := by
  have h3 := hS.2.1
  have hB := hS.2.2
  have h2 : 2 ≤ S.embeddingDimension := by omega
  obtain ⟨h01, h02, h12⟩ := fin3_ne_triple h3
  have hal := alpha_eq_minRelMult_one h3 hB
  have hcol := columnAdd h3 hB h01.symm h12 h02
  have hf0 : finCongr h3.symm (0 : Fin 3) = ⟨0, by omega⟩ := Fin.ext rfl
  have hf1 : finCongr h3.symm (1 : Fin 3) = ⟨1, by omega⟩ := Fin.ext rfl
  have hf2 : finCongr h3.symm (2 : Fin 3) = ⟨2, by omega⟩ := Fin.ext rfl
  simp only [associatedZeroMatrix_apply, hf0, hf1, hf2]
  have hiff : (∀ x ∈ S, S.maxFactLength (x + S.orderedMinGen ⟨0,
      by omega⟩) = S.maxFactLength x + 1) ↔
      ¬ (∀ f ∈ S.orderedFactorizations (alpha S * S.orderedMinGen ⟨1, by omega⟩),
        f ⟨1, by omega⟩ = 0 → f ⟨0, by omega⟩ + f ⟨2, by omega⟩ < alpha S) := by
    rw [← maxLength_alpha_ne_iff h3, ← exists_maxLength_ne_iff_alpha h3]
    push Not; rfl
  rw [hiff]
  have hforall_iff : (∀ f ∈ S.orderedFactorizations (alpha S * S.orderedMinGen ⟨1, by omega⟩),
      f ⟨1, by omega⟩ = 0 → f ⟨0, by omega⟩ + f ⟨2, by omega⟩ < alpha S) ↔
      S.minRelCoeff ⟨1, by omega⟩ ⟨0, by omega⟩ + S.minRelCoeff ⟨1, by omega⟩ ⟨2, by omega⟩ <
        S.minRelMult ⟨1, by omega⟩ := by
    rw [hal]
    constructor
    · intro h
      exact h (S.minRelFactorization ⟨1, by omega⟩)
        (S.minRelFactorization_mem h2 ⟨1, by omega⟩)
        (S.minRelFactorization_self ⟨1, by omega⟩)
    · intro hlt f hf hf1
      have huniq := minRelFactorization_unique h3 hB ⟨1, by omega⟩ hf hf1
      rw [huniq]; exact hlt
  rw [hforall_iff, hcol]
  omega

/-- For `S` of embedding dimension `3` with `|Betti(S)| = 3` and associated `0`-matrix
`A = associatedZeroMatrix hS`, the identity `ℓ(x + n_2) = ℓ(x) + 1` holds for all `x ∈ S` if and
only if `A 1 0 + A 1 2 ≤ A 0 1 + A 2 1` (i.e. `r_{12} + r_{32} ≥ r_{21} + r_{23}`). -/
theorem forall_minimalLength_eq_iff_zeroMatrix {S : AddSubmonoid ℕ} (hS : IsThreeBettiEdimThree S) :
    (∀ x ∈ S, S.minimalLength (x + S.orderedMinGen ⟨2, by have := hS.2.1; omega⟩) =
      S.minimalLength x + 1) ↔
      associatedZeroMatrix hS 1 0 + associatedZeroMatrix hS 1 2 ≤
        associatedZeroMatrix hS 0 1 + associatedZeroMatrix hS 2 1 := by
  have h3 := hS.2.1
  have hB := hS.2.2
  have h2 : 2 ≤ S.embeddingDimension := by omega
  obtain ⟨h01, h02, h12⟩ := fin3_ne_triple h3
  have hbe := beta_eq_minRelMult_one h3 hB
  have hcol := columnAdd h3 hB h01.symm h12 h02
  have hf0 : finCongr h3.symm (0 : Fin 3) = ⟨0, by omega⟩ := Fin.ext rfl
  have hf1 : finCongr h3.symm (1 : Fin 3) = ⟨1, by omega⟩ := Fin.ext rfl
  have hf2 : finCongr h3.symm (2 : Fin 3) = ⟨2, by omega⟩ := Fin.ext rfl
  simp only [associatedZeroMatrix_apply, hf0, hf1, hf2]
  have hiff : (∀ x ∈ S, S.minimalLength (x + S.orderedMinGen ⟨2,
      by omega⟩) = S.minimalLength x + 1) ↔
      ¬ (∀ f ∈ S.orderedFactorizations (beta S * S.orderedMinGen ⟨1, by omega⟩),
        f ⟨1, by omega⟩ = 0 → beta S < f ⟨0, by omega⟩ + f ⟨2, by omega⟩) := by
    rw [← minimalLength_beta_ne_iff h3, ← exists_minimalLength_ne_iff_beta h3]
    push Not; rfl
  rw [hiff]
  have hforall_iff : (∀ f ∈ S.orderedFactorizations (beta S * S.orderedMinGen ⟨1, by omega⟩),
      f ⟨1, by omega⟩ = 0 → beta S < f ⟨0, by omega⟩ + f ⟨2, by omega⟩) ↔
      S.minRelMult ⟨1, by omega⟩ < S.minRelCoeff ⟨1, by omega⟩ ⟨0, by omega⟩ +
        S.minRelCoeff ⟨1, by omega⟩ ⟨2, by omega⟩ := by
    rw [hbe]
    constructor
    · intro h
      exact h (S.minRelFactorization ⟨1, by omega⟩)
        (S.minRelFactorization_mem h2 ⟨1, by omega⟩)
        (S.minRelFactorization_self ⟨1, by omega⟩)
    · intro hlt f hf hf1
      have huniq := minRelFactorization_unique h3 hB ⟨1, by omega⟩ hf hf1
      rw [huniq]; exact hlt
  rw [hforall_iff, hcol]
  omega

end LongestZeroMatrix

end Papers.arxiv_2209_12113
