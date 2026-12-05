module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanzhong Li, Lvzhou Li, "Optimal exact
   quantum algorithm for the promised element distinctness problem", arXiv:2211.05443,
   https://arxiv.org/abs/2211.05443, DOI: https://doi.org/10.1016/j.tcs.2024.114551. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Papers.arxiv_2211_05443.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduction to the 5-Dimensional Invariant Subspace

This module formalizes Section 3.1 (Eqs. (14)–(18)) from Guanzhong Li and Lvzhou Li, *Optimal
exact quantum algorithm for the promised element distinctness problem* (`arXiv:2211.05443`).

## Main definitions

* `Papers.arxiv_2211_05443.etaClass`, `Papers.arxiv_2211_05443.etaSet`: the five vertex groups
  `η_0^0, η_0^1, η_1^0, η_1^1, η_2^0` partitioning `QJVertex N r` relative to a colliding pair
  `K = {i₁, i₂}`.
* `Papers.arxiv_2211_05443.etaKet`, `Papers.arxiv_2211_05443.embedH0`: the orthonormal basis
  of the 5-dimensional invariant subspace `ℋ₀` and its isometric embedding `ℂ⁵ → ℂ^V`.
* `Papers.arxiv_2211_05443.matA`, `Papers.arxiv_2211_05443.matB`,
  `Papers.arxiv_2211_05443.uA5`, `Papers.arxiv_2211_05443.uB5`,
  `Papers.arxiv_2211_05443.u5`, `Papers.arxiv_2211_05443.rT5`: reduced `5 × 3` and `5 × 5`
  matrices (Eqs. (16)–(18)).

## Main results

* `Papers.arxiv_2211_05443.card_etaSet`: exact cardinalities of the five vertex groups (Eq. (14)).
* `Papers.arxiv_2211_05443.inner_target_psiZero`: target overlap
  `⟨T | ψ₀⟩ = √(r(r - 1) / (N(N - 1)))` (Eq. (15)).
* `Papers.arxiv_2211_05443.walkUA_embedH0`, `Papers.arxiv_2211_05443.walkUB_embedH0`,
  `Papers.arxiv_2211_05443.walkStep_embedH0`, `Papers.arxiv_2211_05443.markOp_embedH0`:
  exact action of `U_A(θ₁)`, `U_B(θ₂)`, `u`, and `R_T(α)` on `ℋ₀` (Eqs. (16)–(18)).
-/

public section

namespace Papers.arxiv_2211_05443

open Finset Cslib.Quantum
open scoped Matrix

/-! ### Five Vertex Groups `η_l^j` and Combinatorial Cardinalities (Eq. (14)) -/

/-- Classification of a quasi-Johnson vertex `(S, y)` into one of the five groups
`η_0^0` (`0`), `η_0^1` (`1`), `η_1^0` (`2`), `η_1^1` (`3`), `η_2^0` (`4`) relative to the
colliding pair `K = {i₁, i₂}`. -/
@[expose] def etaClass {N r : ℕ} (i₁ i₂ : Fin N) (v : QJVertex N r) : Fin 5 :=
  let K : Finset (Fin N) := {i₁, i₂}
  match (v.subset ∩ K).card with
  | 0 => if v.elem ∈ K then 1 else 0
  | 1 => if v.elem ∈ K then 3 else 2
  | _ => 4

/-- The vertex group `η_c` (`c : Fin 5`) as a `Finset (QJVertex N r)`. -/
def etaSet {N : ℕ} (r : ℕ) (i₁ i₂ : Fin N) (c : Fin 5) : Finset (QJVertex N r) :=
  univ.filter fun v ↦ etaClass i₁ i₂ v = c

/-- Membership characterization for `etaSet`. -/
theorem mem_etaSet {N r : ℕ} {i₁ i₂ : Fin N} {c : Fin 5} {v : QJVertex N r} :
    v ∈ etaSet r i₁ i₂ c ↔ etaClass i₁ i₂ v = c := by
  simp [etaSet]

/-- Target vertices (`etaClass i₁ i₂ v = 4`) contain both colliding indices in `v.subset`. -/
theorem card_inter_eq_two_of_etaClass_eq_four {N r : ℕ} {i₁ i₂ : Fin N} {v : QJVertex N r}
    (h4 : etaClass i₁ i₂ v = 4) : (v.subset ∩ ({i₁, i₂} : Finset (Fin N))).card = 2 := by
  have hle : (v.subset ∩ ({i₁, i₂} : Finset (Fin N))).card ≤ 2 :=
    (card_le_card inter_subset_right).trans card_le_two
  simp only [etaClass] at h4
  cases h : (v.subset ∩ ({i₁, i₂} : Finset (Fin N))).card with
  | zero => rw [h] at h4; split_ifs at h4 <;> simp at h4
  | succ k =>
    cases k with
    | zero => rw [h] at h4; split_ifs at h4 <;> simp at h4
    | succ m' => omega

private lemma card_inter_pair_le {N : ℕ} (S : Finset (Fin N)) (i₁ i₂ : Fin N) :
    (S ∩ ({i₁, i₂} : Finset (Fin N))).card ≤ 2 :=
  (card_le_card inter_subset_right).trans (card_le_two)

private lemma notMem_pair_of_card_inter_eq_two {N r : ℕ} {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂)
    (v : QJVertex N r) (h : (v.subset ∩ ({i₁, i₂} : Finset (Fin N))).card = 2) :
    v.elem ∉ ({i₁, i₂} : Finset (Fin N)) := by
  have hK : ({i₁, i₂} : Finset (Fin N)).card = 2 := card_pair hne
  have heq : v.subset ∩ ({i₁, i₂} : Finset (Fin N)) = {i₁, i₂} :=
    eq_of_subset_of_card_le inter_subset_right (by omega)
  intro hmem
  have hmem' : v.elem ∈ v.subset ∩ ({i₁, i₂} : Finset (Fin N)) := by rwa [heq]
  exact v.elem_notMem (mem_inter.mp hmem').1

/-- Explicit cardinality formula for each of the five groups `η_0^0, η_0^1, η_1^0, η_1^1, η_2^0`
(Eq. (14), `eq:set_size`). -/
def etaCardFormula (N r : ℕ) : Fin 5 → ℕ
  | 0 => (N - 2).choose r * (N - r - 2)
  | 1 => (N - 2).choose r * 2
  | 2 => 2 * (N - 2).choose (r - 1) * (N - r - 1)
  | 3 => 2 * (N - 2).choose (r - 1)
  | 4 => (N - 2).choose (r - 2) * (N - r)

/-- Helper: number of `r`-subsets `S ⊆ Fin N` intersecting a 2-element set `K = {i₁, i₂}` in
exactly `l` elements (`l = 0, 1, 2`). -/
private theorem card_subsets_inter_pair {N r : ℕ} {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂)
    (l : ℕ) (hlr : l ≤ r) :
    (univ.filter fun S : RSubset N r ↦
        (S.1 ∩ ({i₁, i₂} : Finset (Fin N))).card = l).card =
      Nat.choose 2 l * (N - 2).choose (r - l) := by
  let K : Finset (Fin N) := {i₁, i₂}
  have hK : K.card = 2 := card_pair hne
  let Kc : Finset (Fin N) := univ \ K
  have hKc : Kc.card = N - 2 := by
    dsimp only [Kc]
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hK]
  have hbij : (univ.filter fun S : RSubset N r ↦ (S.1 ∩ K).card = l).card =
      (powersetCard l K ×ˢ powersetCard (r - l) Kc).card := by
    refine Finset.card_bij (fun S _ ↦ (S.1 ∩ K, S.1 \ K)) ?_ ?_ ?_
    · intro S hS
      have hS' : (S.1 ∩ K).card = l := (mem_filter.mp hS).2
      rw [mem_product, mem_powersetCard, mem_powersetCard]
      refine ⟨⟨inter_subset_right, hS'⟩, ⟨?_, ?_⟩⟩
      · intro x hx; rw [mem_sdiff] at hx ⊢; exact ⟨mem_univ x, hx.2⟩
      · have hsum := card_sdiff_add_card_inter S.1 K
        rw [S.2, hS'] at hsum
        dsimp only
        omega
    · intro S₁ _ S₂ _ h
      have h1 : S₁.1 ∩ K = S₂.1 ∩ K := congrArg Prod.fst h
      have h2 : S₁.1 \ K = S₂.1 \ K := congrArg Prod.snd h
      apply Subtype.ext
      rw [← sdiff_union_inter S₁.1 K, ← sdiff_union_inter S₂.1 K, h1, h2]
    · intro ⟨A, B⟩ hAB
      rw [mem_product, mem_powersetCard, mem_powersetCard] at hAB
      have hdisj : Disjoint A B := by
        rw [disjoint_left]
        intro x hxA hxB
        exact (mem_sdiff.mp (hAB.2.1 hxB)).2 (hAB.1.1 hxA)
      have hcard : (A ∪ B).card = r := by
        rw [card_union_of_disjoint hdisj, hAB.1.2, hAB.2.2]; omega
      have hinter : (A ∪ B) ∩ K = A := by
        ext x; simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨hxA | hxB, hxK⟩
          · exact hxA
          · exact absurd hxK (mem_sdiff.mp (hAB.2.1 hxB)).2
        · intro hxA; exact ⟨Or.inl hxA, hAB.1.1 hxA⟩
      have hsdiff : (A ∪ B) \ K = B := by
        ext x; simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨hxA | hxB, hxK⟩
          · exact absurd (hAB.1.1 hxA) hxK
          · exact hxB
        · intro hxB; exact ⟨Or.inr hxB, (mem_sdiff.mp (hAB.2.1 hxB)).2⟩
      refine ⟨⟨A ∪ B, hcard⟩, mem_filter.mpr ⟨mem_univ _, by rw [hinter, hAB.1.2]⟩, ?_⟩
      exact Prod.ext hinter hsdiff
  rw [hbij, card_product, card_powersetCard, card_powersetCard, hK, hKc]

/-- Exact fiber counts inside an `A`-clique `{w | w.subset = S}` relative to `K = {i₁, i₂}`. -/
private theorem card_cliqueA_in_pair {N r : ℕ} {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂)
    (S : RSubset N r) :
    (univ.filter fun w : QJVertex N r ↦
        w.subset = S.1 ∧ w.elem ∈ ({i₁, i₂} : Finset (Fin N))).card =
      2 - (S.1 ∩ ({i₁, i₂} : Finset (Fin N))).card := by
  let K : Finset (Fin N) := {i₁, i₂}
  have hK : K.card = 2 := card_pair hne
  have hbij : (univ.filter fun w : QJVertex N r ↦ w.subset = S.1 ∧ w.elem ∈ K).card =
      (K \ S.1).card := by
    refine Finset.card_bij (fun w _ ↦ w.elem) ?_ ?_ ?_
    · intro w hw
      have hw' := (mem_filter.mp hw).2
      exact mem_sdiff.mpr ⟨hw'.2, hw'.1 ▸ w.elem_notMem⟩
    · intro w₁ hw₁ w₂ hw₂ h
      have hw₁' := (mem_filter.mp hw₁).2
      have hw₂' := (mem_filter.mp hw₂).2
      exact QJVertex.ext (hw₁'.1.trans hw₂'.1.symm) h
    · intro y hy
      rw [mem_sdiff] at hy
      exact ⟨⟨S.1, S.2, y, hy.2⟩, mem_filter.mpr ⟨mem_univ _, rfl, hy.1⟩, rfl⟩
  rw [hbij]
  have hsum := card_sdiff_add_card_inter K S.1
  rw [inter_comm, hK] at hsum
  dsimp only [K] at hsum ⊢
  omega

private theorem card_cliqueA_not_in_pair {N r : ℕ} {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂)
    (S : RSubset N r) :
    (univ.filter fun w : QJVertex N r ↦
        w.subset = S.1 ∧ w.elem ∉ ({i₁, i₂} : Finset (Fin N))).card =
      N - r - (2 - (S.1 ∩ ({i₁, i₂} : Finset (Fin N))).card) := by
  let K : Finset (Fin N) := {i₁, i₂}
  have hsplit : (univ.filter fun w : QJVertex N r ↦ w.subset = S.1) =
      (univ.filter fun w : QJVertex N r ↦ w.subset = S.1 ∧ w.elem ∈ K) ∪
      (univ.filter fun w : QJVertex N r ↦ w.subset = S.1 ∧ w.elem ∉ K) := by
    ext w; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
  have hdisj : Disjoint
      (univ.filter fun w : QJVertex N r ↦ w.subset = S.1 ∧ w.elem ∈ K)
      (univ.filter fun w : QJVertex N r ↦ w.subset = S.1 ∧ w.elem ∉ K) := by
    rw [disjoint_left]; intro w h1 h2
    exact (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2
  have htot := card_cliqueA S
  rw [hsplit, card_union_of_disjoint hdisj, card_cliqueA_in_pair hne S] at htot
  dsimp only [K] at htot
  omega

/-- **Eq. (14) (`eq:set_size`)**: Exact cardinalities of the five vertex groups
`η_0^0, η_0^1, η_1^0, η_1^1, η_2^0`. -/
theorem card_etaSet {N : ℕ} (r : ℕ) {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) (hr : 2 ≤ r) (c : Fin 5) :
    (etaSet r i₁ i₂ c).card = etaCardFormula N r c := by
  let K : Finset (Fin N) := {i₁, i₂}
  have hgroup : ∀ (l : ℕ) (P : QJVertex N r → Prop) [DecidablePred P] (d : ℕ),
      (∀ S : RSubset N r, (S.1 ∩ K).card = l →
        (univ.filter fun w : QJVertex N r ↦ w.subset = S.1 ∧ P w).card = d) →
      (univ.filter fun w : QJVertex N r ↦ (w.subset ∩ K).card = l ∧ P w).card =
        (univ.filter fun S : RSubset N r ↦ (S.1 ∩ K).card = l).card * d := by
    intro l P _ d hfib
    have hmap : (univ.filter fun w : QJVertex N r ↦ (w.subset ∩ K).card = l ∧ P w) =
        (univ.filter fun S : RSubset N r ↦ (S.1 ∩ K).card = l).biUnion
          (fun S ↦ univ.filter fun w : QJVertex N r ↦ w.subset = S.1 ∧ P w) := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_biUnion]
      constructor
      · intro hw; exact ⟨⟨w.subset, w.card_subset⟩, hw.1, rfl, hw.2⟩
      · rintro ⟨S, hSl, hS, hwP⟩; exact ⟨hS ▸ hSl, hwP⟩
    rw [hmap, card_biUnion]
    · rw [sum_congr rfl fun S hS ↦ hfib S (mem_filter.mp hS).2, sum_const, smul_eq_mul]
    · intro S₁ _ S₂ _ hneS
      change Disjoint _ _
      rw [disjoint_left]
      intro w hw₁ hw₂
      exact hneS (Subtype.ext ((mem_filter.mp hw₁).2.1.symm.trans (mem_filter.mp hw₂).2.1))
  have heta : ∀ (w : QJVertex N r),
      (etaClass i₁ i₂ w = 0 ↔ (w.subset ∩ K).card = 0 ∧ w.elem ∉ K) ∧
      (etaClass i₁ i₂ w = 1 ↔ (w.subset ∩ K).card = 0 ∧ w.elem ∈ K) ∧
      (etaClass i₁ i₂ w = 2 ↔ (w.subset ∩ K).card = 1 ∧ w.elem ∉ K) ∧
      (etaClass i₁ i₂ w = 3 ↔ (w.subset ∩ K).card = 1 ∧ w.elem ∈ K) ∧
      (etaClass i₁ i₂ w = 4 ↔ (w.subset ∩ K).card = 2) := by
    intro w
    have hle : (w.subset ∩ K).card ≤ 2 := card_inter_pair_le w.subset i₁ i₂
    cases h : (w.subset ∩ K).card with
    | zero =>
      by_cases hm : w.elem ∈ K <;>
        simp [etaClass, K, h, hm]
    | succ k =>
      cases k with
      | zero =>
        by_cases hm : w.elem ∈ K <;>
          simp [etaClass, K, h, hm]
      | succ m =>
        have hm0 : m = 0 := by omega
        subst hm0
        simp [etaClass, K, h]
  fin_cases c
  · -- c = 0
    change (etaSet r i₁ i₂ 0).card = etaCardFormula N r 0
    have hset : etaSet r i₁ i₂ 0 =
        univ.filter fun w : QJVertex N r ↦ (w.subset ∩ K).card = 0 ∧ w.elem ∉ K := by
      ext w; simp only [etaSet, mem_filter, mem_univ, true_and]; exact (heta w).1
    rw [hset, hgroup 0 (fun w ↦ w.elem ∉ K) (N - r - 2) (fun S hS ↦ by
      rw [card_cliqueA_not_in_pair hne S, hS])]
    rw [card_subsets_inter_pair hne 0 (by omega)]
    simp [etaCardFormula]
  · -- c = 1
    change (etaSet r i₁ i₂ 1).card = etaCardFormula N r 1
    have hset : etaSet r i₁ i₂ 1 =
        univ.filter fun w : QJVertex N r ↦ (w.subset ∩ K).card = 0 ∧ w.elem ∈ K := by
      ext w; simp only [etaSet, mem_filter, mem_univ, true_and]; exact (heta w).2.1
    rw [hset, hgroup 0 (fun w ↦ w.elem ∈ K) 2 (fun S hS ↦ by
      rw [card_cliqueA_in_pair hne S, hS])]
    rw [card_subsets_inter_pair hne 0 (by omega)]
    simp [etaCardFormula]
  · -- c = 2
    change (etaSet r i₁ i₂ 2).card = etaCardFormula N r 2
    have hset : etaSet r i₁ i₂ 2 =
        univ.filter fun w : QJVertex N r ↦ (w.subset ∩ K).card = 1 ∧ w.elem ∉ K := by
      ext w; simp only [etaSet, mem_filter, mem_univ, true_and]; exact (heta w).2.2.1
    rw [hset, hgroup 1 (fun w ↦ w.elem ∉ K) (N - r - 1) (fun S hS ↦ by
      rw [card_cliqueA_not_in_pair hne S, hS])]
    rw [card_subsets_inter_pair hne 1 (by omega)]
    simp [etaCardFormula]
  · -- c = 3
    change (etaSet r i₁ i₂ 3).card = etaCardFormula N r 3
    have hset : etaSet r i₁ i₂ 3 =
        univ.filter fun w : QJVertex N r ↦ (w.subset ∩ K).card = 1 ∧ w.elem ∈ K := by
      ext w; simp only [etaSet, mem_filter, mem_univ, true_and]; exact (heta w).2.2.2.1
    rw [hset, hgroup 1 (fun w ↦ w.elem ∈ K) 1 (fun S hS ↦ by
      rw [card_cliqueA_in_pair hne S, hS])]
    rw [card_subsets_inter_pair hne 1 (by omega)]
    simp [etaCardFormula]
  · -- c = 4
    change (etaSet r i₁ i₂ 4).card = etaCardFormula N r 4
    have hset : etaSet r i₁ i₂ 4 =
        univ.filter fun w : QJVertex N r ↦ (w.subset ∩ K).card = 2 ∧ True := by
      ext w; simp only [etaSet, mem_filter, mem_univ, true_and, and_true]; exact (heta w).2.2.2.2
    rw [hset, hgroup 2 (fun _ ↦ True) (N - r) (fun S _ ↦ by
      simpa using card_cliqueA S)]
    rw [card_subsets_inter_pair hne 2 (by omega)]
    simp [etaCardFormula]

/-- Every vertex group `η_c` is nonempty when `2 ≤ r` and `r + 3 ≤ N`. -/
theorem etaCardFormula_pos {N r : ℕ} (hr : 2 ≤ r) (hN : r + 3 ≤ N) (c : Fin 5) :
    0 < etaCardFormula N r c := by
  fin_cases c <;> dsimp only [etaCardFormula]
  · exact Nat.mul_pos (Nat.choose_pos (by omega)) (by omega)
  · exact Nat.mul_pos (Nat.choose_pos (by omega)) (by decide)
  · exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.choose_pos (by omega))) (by omega)
  · exact Nat.mul_pos (by decide) (Nat.choose_pos (by omega))
  · exact Nat.mul_pos (Nat.choose_pos (by omega)) (by omega)

/-- Exact binomial ratios linking the five group cardinalities. -/
theorem etaCard_ratio_0_1 {N r : ℕ} (hN : r + 2 ≤ N) :
    (etaCardFormula N r 0 : ℝ) * 2 = (etaCardFormula N r 1 : ℝ) * ((N - r : ℝ) - 2) := by
  dsimp only [etaCardFormula]
  have hsub : ((N - r - 2 : ℕ) : ℝ) = (N - r : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
  push_cast
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  ring

theorem etaCard_ratio_2_3 {N r : ℕ} (hN : r + 2 ≤ N) :
    (etaCardFormula N r 2 : ℝ) = (etaCardFormula N r 3 : ℝ) * ((N - r : ℝ) - 1) := by
  dsimp only [etaCardFormula]
  push_cast
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  ring

theorem etaCard_ratio_2_1 {N r : ℕ} (hr : 2 ≤ r) (hN : r + 2 ≤ N) :
    (etaCardFormula N r 2 : ℝ) = (r : ℝ) * (etaCardFormula N r 1 : ℝ) := by
  dsimp only [etaCardFormula]
  have hchoose : (N - 2).choose r * r = (N - 2).choose (r - 1) * (N - r - 1) := by
    have h1 := Nat.choose_succ_right_eq (N - 2) (r - 1)
    have hr1 : r - 1 + 1 = r := by omega
    have hsub : N - 2 - (r - 1) = N - r - 1 := by omega
    rw [hr1, hsub] at h1
    exact h1
  have hchooseR : ((N - 2).choose r : ℝ) * r = ((N - 2).choose (r - 1) : ℝ) * (N - r - 1 : ℕ) := by
    exact_mod_cast hchoose
  push_cast
  linear_combination -2 * hchooseR

theorem etaCard_ratio_4_3 {N r : ℕ} (hr : 2 ≤ r) (hN : r + 2 ≤ N) :
    2 * (etaCardFormula N r 4 : ℝ) = ((r : ℝ) - 1) * (etaCardFormula N r 3 : ℝ) := by
  dsimp only [etaCardFormula]
  have hchoose : (N - 2).choose (r - 1) * (r - 1) = (N - 2).choose (r - 2) * (N - r) := by
    have h1 := Nat.choose_succ_right_eq (N - 2) (r - 2)
    have hr1 : r - 2 + 1 = r - 1 := by omega
    have hsub : N - 2 - (r - 2) = N - r := by omega
    rw [hr1, hsub] at h1
    exact h1
  have hchooseR :
      ((N - 2).choose (r - 1) : ℝ) * ((r - 1 : ℕ) : ℝ) =
        ((N - 2).choose (r - 2) : ℝ) * ((N - r : ℕ) : ℝ) := by
    exact_mod_cast hchoose
  push_cast
  rw [Nat.cast_sub (by omega : 1 ≤ r)] at hchooseR
  push_cast at hchooseR
  linear_combination -2 * hchooseR

theorem etaCard_ratio_4_total {N r : ℕ} (hr : 2 ≤ r) (hN : r + 2 ≤ N) :
    (etaCardFormula N r 4 : ℝ) / (Fintype.card (QJVertex N r) : ℝ) =
      ((r : ℝ) * ((r : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  rw [card_qjVertex]
  dsimp only [etaCardFormula]
  have h1 : N.choose r * r = (N - 1).choose (r - 1) * N := by
    have h := Nat.add_one_mul_choose_eq (N - 1) (r - 1)
    have hN1 : N - 1 + 1 = N := by omega
    have hr1 : r - 1 + 1 = r := by omega
    rw [hN1, hr1] at h
    linarith
  have h2 : (N - 1).choose (r - 1) * (r - 1) = (N - 2).choose (r - 2) * (N - 1) := by
    have h := Nat.add_one_mul_choose_eq (N - 2) (r - 2)
    have hN2 : N - 2 + 1 = N - 1 := by omega
    have hr2 : r - 2 + 1 = r - 1 := by omega
    rw [hN2, hr2] at h
    linarith
  have hcomb : N.choose r * (r * (r - 1)) = (N - 2).choose (r - 2) * (N * (N - 1)) := by
    calc N.choose r * (r * (r - 1)) = (N.choose r * r) * (r - 1) := by ring
      _ = ((N - 1).choose (r - 1) * N) * (r - 1) := by rw [h1]
      _ = ((N - 1).choose (r - 1) * (r - 1)) * N := by ring
      _ = ((N - 2).choose (r - 2) * (N - 1)) * N := by rw [h2]
      _ = (N - 2).choose (r - 2) * (N * (N - 1)) := by ring
  have hcombR : (N.choose r : ℝ) * ((r : ℝ) * ((r : ℝ) - 1)) =
      ((N - 2).choose (r - 2) : ℝ) * ((N : ℝ) * ((N : ℝ) - 1)) := by
    have hR : (N.choose r : ℝ) * ((r : ℝ) * ((r - 1 : ℕ) : ℝ)) =
        ((N - 2).choose (r - 2) : ℝ) * ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) := by
      exact_mod_cast hcomb
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 1 ≤ N)] at hR
    simpa using hR
  have hNr_pos : (0 : ℝ) < (N - r : ℕ) := Nat.cast_pos.mpr (by omega)
  have hC_pos : (0 : ℝ) < N.choose r := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
    linarith
  push_cast
  rw [div_eq_div_iff (mul_ne_zero hC_pos.ne' hNr_pos.ne') (mul_ne_zero hN_pos.ne' hN1_pos.ne')]
  linear_combination -((N - r : ℕ) : ℝ) * hcombR

/-! ### Orthonormal Basis of `ℋ₀` and Target Overlap (Eq. (15)) -/

/-- Equal-superposition basis state `|η_c⟩` (`c : Fin 5`) of the 5-dimensional subspace `ℋ₀`. -/
noncomputable def etaKet {N : ℕ} (r : ℕ) (i₁ i₂ : Fin N) (c : Fin 5) :
    EuclideanSpace ℂ (QJVertex N r) :=
  WithLp.toLp 2 fun v ↦
    if etaClass i₁ i₂ v = c then (((Real.sqrt (etaCardFormula N r c : ℝ))⁻¹ : ℝ) : ℂ) else 0

/-- Coordinate formula for `etaKet`. -/
theorem etaKet_apply {N : ℕ} (r : ℕ) (i₁ i₂ : Fin N) (c : Fin 5) (v : QJVertex N r) :
    (etaKet r i₁ i₂ c).ofLp v =
      if etaClass i₁ i₂ v = c then (((Real.sqrt (etaCardFormula N r c : ℝ))⁻¹ : ℝ) : ℂ) else 0 := by
  simp [etaKet]

/-- The five states `etaKet r i₁ i₂ c` (`c : Fin 5`) are orthonormal when `i₁ ≠ i₂`, `2 ≤ r`, and
`r + 3 ≤ N`. -/
theorem inner_etaKet {N : ℕ} (r : ℕ) {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) (hr : 2 ≤ r) (hN : r + 3 ≤ N)
    (c₁ c₂ : Fin 5) :
    inner ℂ (etaKet r i₁ i₂ c₁) (etaKet r i₁ i₂ c₂) = if c₁ = c₂ then 1 else 0 := by
  rw [PiLp.inner_apply]
  by_cases h : c₁ = c₂
  · subst h
    simp only [↓reduceIte, etaKet_apply]
    have hterm : ∀ v : QJVertex N r,
        inner ℂ
          (if etaClass i₁ i₂ v = c₁ then (((Real.sqrt (etaCardFormula N r c₁ : ℝ))⁻¹ : ℝ) : ℂ)
            else 0)
          (if etaClass i₁ i₂ v = c₁ then (((Real.sqrt (etaCardFormula N r c₁ : ℝ))⁻¹ : ℝ) : ℂ)
            else 0) =
          if etaClass i₁ i₂ v = c₁ then (((etaCardFormula N r c₁ : ℝ)⁻¹ : ℝ) : ℂ) else 0 := by
      intro v
      split_ifs
      · simp only [RCLike.inner_apply, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      · simp
    simp_rw [hterm, ← sum_filter]
    have hfilt : (univ.filter fun v : QJVertex N r ↦ etaClass i₁ i₂ v = c₁) = etaSet r i₁ i₂ c₁ :=
      rfl
    rw [hfilt, sum_const, card_etaSet r hne hr c₁, nsmul_eq_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (etaCardFormula_pos hr hN c₁).ne'),
      Complex.ofReal_one]
  · simp only [h, ↓reduceIte, etaKet_apply]
    refine sum_eq_zero fun v _ ↦ ?_
    by_cases hv : etaClass i₁ i₂ v = c₁
    · simp only [hv, h, ↓reduceIte, inner_zero_right]
    · simp only [hv, ↓reduceIte, inner_zero_left]

/-- Norm of each basis state `etaKet r i₁ i₂ c` is `1`. -/
theorem norm_etaKet {N : ℕ} (r : ℕ) {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) (hr : 2 ≤ r) (hN : r + 3 ≤ N)
    (c : Fin 5) : ‖etaKet r i₁ i₂ c‖ = 1 := by
  have h := inner_etaKet r hne hr hN c c
  simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap] at h
  have hR : ‖etaKet r i₁ i₂ c‖ ^ 2 = 1 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hR)

/-- Isometric linear embedding `ℂ⁵ → ℂ^V` onto the 5-dimensional invariant subspace `ℋ₀`. -/
noncomputable def embedH0 {N : ℕ} (r : ℕ) (i₁ i₂ : Fin N) :
    EuclideanSpace ℂ (Fin 5) →ₗ[ℂ] EuclideanSpace ℂ (QJVertex N r) where
  toFun w := ∑ c : Fin 5, w.ofLp c • etaKet r i₁ i₂ c
  map_add' w₁ w₂ := by
    simp only [WithLp.ofLp_add, Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' α w := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, smul_sum]

/-- Coordinate formula for `embedH0 w` at any vertex `v`. -/
theorem embedH0_apply {N : ℕ} (r : ℕ) (i₁ i₂ : Fin N) (w : EuclideanSpace ℂ (Fin 5))
    (v : QJVertex N r) :
    (embedH0 r i₁ i₂ w).ofLp v =
      w.ofLp (etaClass i₁ i₂ v) *
        (((Real.sqrt (etaCardFormula N r (etaClass i₁ i₂ v) : ℝ))⁻¹ : ℝ) : ℂ) := by
  change (∑ c : Fin 5, w.ofLp c • etaKet r i₁ i₂ c).ofLp v = _
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, etaKet_apply,
    mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]

/-- `embedH0` preserves inner products on `ℂ⁵`. -/
theorem inner_embedH0 {N : ℕ} (r : ℕ) {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) (hr : 2 ≤ r)
    (hN : r + 3 ≤ N) (w₁ w₂ : EuclideanSpace ℂ (Fin 5)) :
    inner ℂ (embedH0 r i₁ i₂ w₁) (embedH0 r i₁ i₂ w₂) = inner ℂ w₁ w₂ := by
  change inner ℂ (∑ c : Fin 5, w₁.ofLp c • etaKet r i₁ i₂ c)
      (∑ d : Fin 5, w₂.ofLp d • etaKet r i₁ i₂ d) = _
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    inner_etaKet r hne hr hN, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun c _ ↦ ?_
  simp only [RCLike.inner_apply]

/-- `embedH0` is an isometry on `ℂ⁵`. -/
theorem norm_embedH0 {N : ℕ} (r : ℕ) {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) (hr : 2 ≤ r)
    (hN : r + 3 ≤ N) (w : EuclideanSpace ℂ (Fin 5)) :
    ‖embedH0 r i₁ i₂ w‖ = ‖w‖ := by
  have h := inner_embedH0 r hne hr hN w w
  simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap] at h
  have hR : ‖embedH0 r i₁ i₂ w‖ ^ 2 = ‖w‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hR

/-- Coordinates of `|ψ₀⟩` in the 5-dimensional orthonormal basis `etaKet`. -/
noncomputable def psiZero5 (N r : ℕ) : EuclideanSpace ℂ (Fin 5) :=
  WithLp.toLp 2 fun c ↦
    ((Real.sqrt ((etaCardFormula N r c : ℝ) / (Fintype.card (QJVertex N r) : ℝ)) : ℝ) : ℂ)

/-- Coordinate formula for `psiZero5`. -/
theorem psiZero5_apply (N r : ℕ) (c : Fin 5) :
    (psiZero5 N r).ofLp c =
      ((Real.sqrt ((etaCardFormula N r c : ℝ) / (Fintype.card (QJVertex N r) : ℝ)) : ℝ) : ℂ) := by
  simp [psiZero5]

/-- `|ψ₀⟩ ∈ ℋ₀`: `embedH0 r i₁ i₂ (psiZero5 N r) = psiZero N r`. -/
theorem embedH0_psiZero5 {N : ℕ} (r : ℕ) (i₁ i₂ : Fin N) (hr : 2 ≤ r) (hN : r + 3 ≤ N) :
    embedH0 r i₁ i₂ (psiZero5 N r) = psiZero N r := by
  ext v
  rw [embedH0_apply, psiZero5_apply, psiZero_apply]
  rw [← Complex.ofReal_mul]
  congr 1
  have hc_pos : 0 < (etaCardFormula N r (etaClass i₁ i₂ v) : ℝ) :=
    Nat.cast_pos.mpr (etaCardFormula_pos hr hN (etaClass i₁ i₂ v))
  rw [Real.sqrt_div (Nat.cast_nonneg _), div_eq_mul_inv, mul_assoc,
    mul_comm (Real.sqrt (Fintype.card (QJVertex N r) : ℝ))⁻¹, ← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hc_pos).ne', one_mul]

/-- **Eq. (15) (`eq:psi_0`)**: Target overlap
`⟨T | ψ₀⟩ = √(r (r - 1) / (N (N - 1)))`. -/
theorem inner_target_psiZero {N : ℕ} (r : ℕ) {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) (hr : 2 ≤ r)
    (hN : r + 3 ≤ N) :
    inner ℂ (etaKet r i₁ i₂ 4) (psiZero N r) =
      ((Real.sqrt (((r : ℝ) * ((r : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1))) : ℝ) : ℂ) := by
  have he4 : etaKet r i₁ i₂ 4 =
      embedH0 r i₁ i₂ (WithLp.toLp 2 fun c : Fin 5 ↦ if c = 4 then 1 else 0) := by
    ext v
    by_cases hv : etaClass i₁ i₂ v = 4 <;> simp [etaKet_apply, embedH0_apply, hv]
  rw [he4, ← embedH0_psiZero5 r i₁ i₂ hr hN, inner_embedH0 r hne hr hN, PiLp.inner_apply]
  simp only [RCLike.inner_apply, apply_ite, map_one, map_zero,
    mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, psiZero5_apply]
  rw [etaCard_ratio_4_total (N := N) hr (by omega)]

/-! ### Reduced `5 × 3` and `5 × 5` Walk Operators on `ℋ₀` (Eqs. (16)–(18)) -/

/-- The `5 × 3` matrix `A` from Eq. (16) (`A ∘ A` has columns matching `A`-clique weights). -/
@[expose] noncomputable def matA (N r : ℕ) : Matrix (Fin 5) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => ((Real.sqrt (1 - 2 / (N - r : ℝ)) : ℝ) : ℂ)
    | 1, 0 => ((Real.sqrt (2 / (N - r : ℝ)) : ℝ) : ℂ)
    | 2, 1 => ((Real.sqrt (1 - 1 / (N - r : ℝ)) : ℝ) : ℂ)
    | 3, 1 => ((Real.sqrt (1 / (N - r : ℝ)) : ℝ) : ℂ)
    | 4, 2 => 1
    | _, _ => 0

/-- The `5 × 3` matrix `B` from Eq. (16) (`B ∘ B` has columns matching `B`-clique weights). -/
@[expose] noncomputable def matB (r : ℕ) : Matrix (Fin 5) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 1, 1 => ((Real.sqrt (1 / ((r : ℝ) + 1)) : ℝ) : ℂ)
    | 2, 1 => ((Real.sqrt (1 - 1 / ((r : ℝ) + 1)) : ℝ) : ℂ)
    | 3, 2 => ((Real.sqrt (2 / ((r : ℝ) + 1)) : ℝ) : ℂ)
    | 4, 2 => ((Real.sqrt (1 - 2 / ((r : ℝ) + 1)) : ℝ) : ℂ)
    | _, _ => 0

/-- Reduced `5 × 5` diffusion operator `U_A(θ₁) = I - (1 - e^{i θ₁}) A A†` (Eq. (16)). -/
@[expose] noncomputable def uA5 (N r : ℕ) (θ₁ : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  1 - (1 - Complex.exp (Complex.I * θ₁)) • (matA N r * (matA N r)ᴴ)

/-- Reduced `5 × 5` diffusion operator `U_B(θ₂) = I - (1 - e^{i θ₂}) B B†` (Eq. (16)). -/
@[expose] noncomputable def uB5 (r : ℕ) (θ₂ : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  1 - (1 - Complex.exp (Complex.I * θ₂)) • (matB r * (matB r)ᴴ)

/-- Reduced `5 × 5` quantum walk step `u = U_B(θ₂) U_A(θ₁)` on `ℋ₀` (Eq. (16), `eq:u`). -/
@[expose] noncomputable def u5 (N r : ℕ) (θ₁ θ₂ : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  uB5 r θ₂ * uA5 N r θ₁

/-- Reduced `5 × 5` marking operator `R_T(α) = diag(1, 1, 1, 1, e^{i α})` on `ℋ₀`
(Eq. (18), `eq:Rt`). -/
@[expose] noncomputable def rT5 (α : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.diagonal ![1, 1, 1, 1, Complex.exp (Complex.I * α)]

/-- Entry formula for `matA`. -/
theorem matA_apply (N r : ℕ) (i : Fin 5) (j : Fin 3) :
    matA N r i j =
      match i.val, j.val with
      | 0, 0 => ((Real.sqrt (1 - 2 / (N - r : ℝ)) : ℝ) : ℂ)
      | 1, 0 => ((Real.sqrt (2 / (N - r : ℝ)) : ℝ) : ℂ)
      | 2, 1 => ((Real.sqrt (1 - 1 / (N - r : ℝ)) : ℝ) : ℂ)
      | 3, 1 => ((Real.sqrt (1 / (N - r : ℝ)) : ℝ) : ℂ)
      | 4, 2 => 1
      | _, _ => 0 := by
  simp [matA]

/-- Entry formula for `matB`. -/
theorem matB_apply (r : ℕ) (i : Fin 5) (j : Fin 3) :
    matB r i j =
      match i.val, j.val with
      | 0, 0 => 1
      | 1, 1 => ((Real.sqrt (1 / ((r : ℝ) + 1)) : ℝ) : ℂ)
      | 2, 1 => ((Real.sqrt (1 - 1 / ((r : ℝ) + 1)) : ℝ) : ℂ)
      | 3, 2 => ((Real.sqrt (2 / ((r : ℝ) + 1)) : ℝ) : ℂ)
      | 4, 2 => ((Real.sqrt (1 - 2 / ((r : ℝ) + 1)) : ℝ) : ℂ)
      | _, _ => 0 := by
  simp [matB]

/-- Action of `uA5` on a vector `v : Fin 5 → ℂ`. -/
theorem uA5_mulVec (N r : ℕ) (θ₁ : ℝ) (v : Fin 5 → ℂ) :
    uA5 N r θ₁ *ᵥ v =
      v - (1 - Complex.exp (Complex.I * θ₁)) • ((matA N r * (matA N r)ᴴ) *ᵥ v) := by
  rw [uA5, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]

/-- Action of `uB5` on a vector `v : Fin 5 → ℂ`. -/
theorem uB5_mulVec (r : ℕ) (θ₂ : ℝ) (v : Fin 5 → ℂ) :
    uB5 r θ₂ *ᵥ v =
      v - (1 - Complex.exp (Complex.I * θ₂)) • ((matB r * (matB r)ᴴ) *ᵥ v) := by
  rw [uB5, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]

/-- Product factorization `u5 N r θ₁ θ₂ = uB5 r θ₂ * uA5 N r θ₁`. -/
theorem u5_eq_mul (N r : ℕ) (θ₁ θ₂ : ℝ) :
    u5 N r θ₁ θ₂ = uB5 r θ₂ * uA5 N r θ₁ := by
  simp [u5]

/-- Coordinate action of `rT5 α` on a vector `v : Fin 5 → ℂ`. -/
theorem rT5_mulVec_apply (α : ℝ) (v : Fin 5 → ℂ) (c : Fin 5) :
    (rT5 α *ᵥ v) c = (![1, 1, 1, 1, Complex.exp (Complex.I * α)] c) * v c := by
  rw [rT5, Matrix.mulVec_diagonal]

private def cliqueACount (N r l : ℕ) (c : Fin 5) : ℕ :=
  match l, c.val with
  | 0, 0 => N - r - 2
  | 0, 1 => 2
  | 1, 2 => N - r - 1
  | 1, 3 => 1
  | 2, 4 => N - r
  | _, _ => 0

private def levelA (c : Fin 5) : ℕ :=
  match c.val with
  | 0 | 1 => 0
  | 2 | 3 => 1
  | _ => 2

private theorem levelA_eq_card_inter {N r : ℕ} {i₁ i₂ : Fin N} (v : QJVertex N r) :
    (v.subset ∩ ({i₁, i₂} : Finset (Fin N))).card = levelA (etaClass i₁ i₂ v) := by
  have hle := card_inter_pair_le v.subset i₁ i₂
  simp only [etaClass]
  cases h : (v.subset ∩ ({i₁, i₂} : Finset (Fin N))).card with
  | zero => by_cases hm : v.elem ∈ ({i₁, i₂} : Finset (Fin N)) <;> simp [hm, levelA]
  | succ k =>
    cases k with
    | zero => by_cases hm : v.elem ∈ ({i₁, i₂} : Finset (Fin N)) <;> simp [hm, levelA]
    | succ m =>
      have hm0 : m = 0 := by omega
      subst hm0; simp [levelA]

private theorem card_cliqueA_class {N r : ℕ} {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂)
    (v : QJVertex N r) (c' : Fin 5) :
    (univ.filter fun w : QJVertex N r ↦ w.subset = v.subset ∧ etaClass i₁ i₂ w = c').card =
      cliqueACount N r (levelA (etaClass i₁ i₂ v)) c' := by
  have hl : (v.subset ∩ ({i₁, i₂} : Finset (Fin N))).card = levelA (etaClass i₁ i₂ v) :=
    levelA_eq_card_inter v
  generalize levelA (etaClass i₁ i₂ v) = l at hl ⊢
  have hcard_in := card_cliqueA_in_pair hne (⟨v.subset, v.card_subset⟩ : RSubset N r)
  have hcard_out := card_cliqueA_not_in_pair hne (⟨v.subset, v.card_subset⟩ : RSubset N r)
  dsimp only at hcard_in hcard_out
  rw [hl] at hcard_in hcard_out
  have hsub_l : ∀ w : QJVertex N r, w.subset = v.subset →
      (w.subset ∩ ({i₁, i₂} : Finset (Fin N))).card = l := fun w hw ↦ hw ▸ hl
  have hle : l ≤ 2 := hl ▸ card_inter_pair_le v.subset i₁ i₂
  fin_cases c' <;> rcases Nat.le_succ_iff.mp hle with (hl1 | rfl)
  all_goals
    try rcases Nat.le_succ_iff.mp hl1 with (hl0 | rfl)
    try rcases Nat.le_zero.mp hl0 with rfl
  all_goals dsimp only [cliqueACount]
  -- 15 cases: (c' ∈ 0..4) × (l ∈ 0..2)
  · -- c'=0, l=0
    convert hcard_out using 2; ext w; simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hw, hc⟩; refine ⟨hw, ?_⟩
      simp only [etaClass, hsub_l w hw] at hc
      by_cases hm : w.elem ∈ ({i₁, i₂} : Finset (Fin N))
      · simp [hm] at hc
      · exact hm
    · rintro ⟨hw, hm⟩; exact ⟨hw, by simp [etaClass, hsub_l w hw, hm]⟩
  · -- c'=0, l=1
    change _ = 0; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro w hw
    rcases (mem_filter.mp hw).2 with ⟨hws, hwc⟩; simp only [etaClass, hsub_l w hws] at hwc
    by_cases hm : w.elem ∈ ({i₁, i₂} : Finset (Fin N)) <;> simp [hm] at hwc
  · -- c'=0, l=2
    change _ = 0; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro w hw
    rcases (mem_filter.mp hw).2 with ⟨hws, hwc⟩; simp [etaClass, hsub_l w hws] at hwc
  · -- c'=1, l=0
    convert hcard_in using 2; ext w; simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hw, hc⟩; refine ⟨hw, ?_⟩
      simp only [etaClass, hsub_l w hw] at hc
      by_cases hm : w.elem ∈ ({i₁, i₂} : Finset (Fin N))
      · exact hm
      · simp [hm] at hc
    · rintro ⟨hw, hm⟩; exact ⟨hw, by simp [etaClass, hsub_l w hw, hm]⟩
  · -- c'=1, l=1
    change _ = 0; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro w hw
    rcases (mem_filter.mp hw).2 with ⟨hws, hwc⟩; simp only [etaClass, hsub_l w hws] at hwc
    by_cases hm : w.elem ∈ ({i₁, i₂} : Finset (Fin N)) <;> simp [hm] at hwc
  · -- c'=1, l=2
    change _ = 0; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro w hw
    rcases (mem_filter.mp hw).2 with ⟨hws, hwc⟩; simp [etaClass, hsub_l w hws] at hwc
  · -- c'=2, l=0
    change _ = 0; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro w hw
    rcases (mem_filter.mp hw).2 with ⟨hws, hwc⟩; simp only [etaClass, hsub_l w hws] at hwc
    by_cases hm : w.elem ∈ ({i₁, i₂} : Finset (Fin N)) <;> simp [hm] at hwc
  · -- c'=2, l=1
    convert hcard_out using 2; ext w; simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hw, hc⟩; refine ⟨hw, ?_⟩
      simp only [etaClass, hsub_l w hw] at hc
      by_cases hm : w.elem ∈ ({i₁, i₂} : Finset (Fin N))
      · simp [hm] at hc
      · exact hm
    · rintro ⟨hw, hm⟩; exact ⟨hw, by simp [etaClass, hsub_l w hw, hm]⟩
  · -- c'=2, l=2
    change _ = 0; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro w hw
    rcases (mem_filter.mp hw).2 with ⟨hws, hwc⟩; simp [etaClass, hsub_l w hws] at hwc
  · -- c'=3, l=0
    change _ = 0; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro w hw
    rcases (mem_filter.mp hw).2 with ⟨hws, hwc⟩; simp only [etaClass, hsub_l w hws] at hwc
    by_cases hm : w.elem ∈ ({i₁, i₂} : Finset (Fin N)) <;> simp [hm] at hwc
  · -- c'=3, l=1
    convert hcard_in using 2; ext w; simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hw, hc⟩; refine ⟨hw, ?_⟩
      simp only [etaClass, hsub_l w hw] at hc
      by_cases hm : w.elem ∈ ({i₁, i₂} : Finset (Fin N))
      · exact hm
      · simp [hm] at hc
    · rintro ⟨hw, hm⟩; exact ⟨hw, by simp [etaClass, hsub_l w hw, hm]⟩
  · -- c'=3, l=2
    change _ = 0; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro w hw
    rcases (mem_filter.mp hw).2 with ⟨hws, hwc⟩; simp [etaClass, hsub_l w hws] at hwc
  · -- c'=4, l=0
    change _ = 0; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro w hw
    rcases (mem_filter.mp hw).2 with ⟨hws, hwc⟩; simp only [etaClass, hsub_l w hws] at hwc
    by_cases hm : w.elem ∈ ({i₁, i₂} : Finset (Fin N)) <;> simp [hm] at hwc
  · -- c'=4, l=1
    change _ = 0; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro w hw
    rcases (mem_filter.mp hw).2 with ⟨hws, hwc⟩; simp only [etaClass, hsub_l w hws] at hwc
    by_cases hm : w.elem ∈ ({i₁, i₂} : Finset (Fin N)) <;> simp [hm] at hwc
  · -- c'=4, l=2
    convert card_cliqueA (⟨v.subset, v.card_subset⟩ : RSubset N r) using 2
    ext w; simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hw, _⟩; exact hw
    · intro hw; exact ⟨hw, by simp [etaClass, hsub_l w hw]⟩

private theorem projA_matrix_entry {N r : ℕ} (hr : 2 ≤ r) (hN : r + 3 ≤ N) (c₁ c₂ : Fin 5) :
    (((N - r : ℝ)⁻¹ *
      ((cliqueACount N r (levelA c₁) c₂ : ℝ) *
        (Real.sqrt (etaCardFormula N r c₂ : ℝ))⁻¹) : ℝ) : ℂ) =
      (matA N r * (matA N r)ᴴ) c₁ c₂ *
        (((Real.sqrt (etaCardFormula N r c₁ : ℝ))⁻¹ : ℝ) : ℂ) := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) - r := by
    have : (r : ℝ) + 3 ≤ N := by exact_mod_cast hN
    linarith
  have hNr2_pos : (0 : ℝ) < (N : ℝ) - r - 2 := by
    have : (r : ℝ) + 3 ≤ N := by exact_mod_cast hN
    linarith
  have hNr1_pos : (0 : ℝ) < (N : ℝ) - r - 1 := by linarith
  have hr01 := etaCard_ratio_0_1 (by omega : r + 2 ≤ N)
  have hr23 := etaCard_ratio_2_3 (by omega : r + 2 ≤ N)
  have hp0 : (0 : ℝ) < etaCardFormula N r 0 := Nat.cast_pos.mpr (etaCardFormula_pos hr hN 0)
  have hp1 : (0 : ℝ) < etaCardFormula N r 1 := Nat.cast_pos.mpr (etaCardFormula_pos hr hN 1)
  have hp2 : (0 : ℝ) < etaCardFormula N r 2 := Nat.cast_pos.mpr (etaCardFormula_pos hr hN 2)
  have hp3 : (0 : ℝ) < etaCardFormula N r 3 := Nat.cast_pos.mpr (etaCardFormula_pos hr hN 3)
  have h12 : (1 : ℝ) - 2 / ((N : ℝ) - r) = ((N : ℝ) - r - 2) / ((N : ℝ) - r) := by
    field_simp [hNr_pos.ne']
  have h11 : (1 : ℝ) - 1 / ((N : ℝ) - r) = ((N : ℝ) - r - 1) / ((N : ℝ) - r) := by
    field_simp [hNr_pos.ne']
  have hsq01 : Real.sqrt (etaCardFormula N r 0 : ℝ) * Real.sqrt 2 =
      Real.sqrt (etaCardFormula N r 1 : ℝ) * Real.sqrt ((N : ℝ) - r - 2) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (Nat.cast_nonneg _), hr01]
  have hsq23 : Real.sqrt (etaCardFormula N r 2 : ℝ) =
      Real.sqrt (etaCardFormula N r 3 : ℝ) * Real.sqrt ((N : ℝ) - r - 1) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), hr23]
  have hsqNr : Real.sqrt ((N : ℝ) - r) * Real.sqrt ((N : ℝ) - r) = (N : ℝ) - r :=
    Real.mul_self_sqrt hNr_pos.le
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsqNr2 : Real.sqrt ((N : ℝ) - r - 2) * Real.sqrt ((N : ℝ) - r - 2) = (N : ℝ) - r - 2 :=
    Real.mul_self_sqrt hNr2_pos.le
  have hsqNr1 : Real.sqrt ((N : ℝ) - r - 1) * Real.sqrt ((N : ℝ) - r - 1) = (N : ℝ) - r - 1 :=
    Real.mul_self_sqrt hNr1_pos.le
  have h0ne : Real.sqrt (etaCardFormula N r 0 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
  have h1ne : Real.sqrt (etaCardFormula N r 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp1).ne'
  have h2ne : Real.sqrt (etaCardFormula N r 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp2).ne'
  have h3ne : Real.sqrt (etaCardFormula N r 3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp3).ne'
  have hNr_sq_ne : Real.sqrt ((N : ℝ) - r) ≠ 0 := (Real.sqrt_pos.mpr hNr_pos).ne'
  fin_cases c₁ <;> fin_cases c₂ <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, matA,
      cliqueACount, levelA, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      Complex.star_def, Complex.conj_ofReal, map_zero, map_one, mul_zero, zero_mul, add_zero,
      zero_add, mul_one, one_mul, Nat.cast_zero, Complex.ofReal_zero, ← Complex.ofReal_mul,
      Complex.ofReal_inj]
  · -- (0, 0)
    rw [h12, Real.mul_self_sqrt (div_nonneg hNr2_pos.le hNr_pos.le),
      Nat.cast_sub (by omega : 2 ≤ N - r), Nat.cast_sub (by omega : r ≤ N)]
    push_cast; field_simp [hNr_pos.ne']
  · -- (0, 1)
    rw [h12, Real.sqrt_div hNr2_pos.le, Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2)]
    push_cast; field_simp [hNr_pos.ne', h0ne, h1ne, hNr_sq_ne]
    rw [Real.sq_sqrt hNr_pos.le]
    linear_combination ((N : ℝ) - r) * Real.sqrt 2 * hsq01 -
      ((N : ℝ) - r) * Real.sqrt (etaCardFormula N r 0 : ℝ) * hsq2
  · -- (1, 0)
    rw [h12, Real.sqrt_div hNr2_pos.le, Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2),
      Nat.cast_sub (by omega : 2 ≤ N - r), Nat.cast_sub (by omega : r ≤ N)]
    push_cast; field_simp [hNr_pos.ne', h0ne, h1ne, hNr_sq_ne]
    rw [Real.sq_sqrt hNr_pos.le]
    linear_combination -((N : ℝ) - r) * Real.sqrt ((N : ℝ) - r - 2) * hsq01 -
      ((N : ℝ) - r) * Real.sqrt (etaCardFormula N r 1 : ℝ) * hsqNr2
  · -- (1, 1)
    rw [Real.mul_self_sqrt (div_nonneg (by positivity) hNr_pos.le)]
    push_cast; field_simp [hNr_pos.ne']
  · -- (2, 2)
    rw [h11, Real.mul_self_sqrt (div_nonneg hNr1_pos.le hNr_pos.le),
      Nat.cast_sub (by omega : 1 ≤ N - r), Nat.cast_sub (by omega : r ≤ N)]
    push_cast; field_simp [hNr_pos.ne']
  · -- (2, 3)
    rw [h11, Real.sqrt_div hNr1_pos.le, Real.sqrt_div zero_le_one, Real.sqrt_one]
    push_cast; field_simp [hNr_pos.ne', h2ne, h3ne, hNr_sq_ne]
    rw [Real.sq_sqrt hNr_pos.le]
    linear_combination ((N : ℝ) - r) * hsq23
  · -- (3, 2)
    rw [h11, Real.sqrt_div hNr1_pos.le, Real.sqrt_div zero_le_one, Real.sqrt_one,
      Nat.cast_sub (by omega : 1 ≤ N - r), Nat.cast_sub (by omega : r ≤ N)]
    push_cast; field_simp [hNr_pos.ne', h2ne, h3ne, hNr_sq_ne]
    rw [Real.sq_sqrt hNr_pos.le]
    linear_combination -((N : ℝ) - r) * Real.sqrt ((N : ℝ) - r - 1) * hsq23 -
      ((N : ℝ) - r) * Real.sqrt (etaCardFormula N r 3 : ℝ) * hsqNr1
  · -- (3, 3)
    rw [Real.mul_self_sqrt (div_nonneg zero_le_one hNr_pos.le)]
    push_cast; field_simp [hNr_pos.ne']
  · -- (4, 4)
    rw [Nat.cast_sub (by omega : r ≤ N)]; field_simp [hNr_pos.ne']

/-- Exact action of `projA` on each basis state `etaKet r i₁ i₂ c`. -/
theorem projA_etaKet {N : ℕ} (r : ℕ) {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) (hr : 2 ≤ r) (hN : r + 3 ≤ N)
    (c : Fin 5) :
    projA N r (etaKet r i₁ i₂ c) =
      embedH0 r i₁ i₂ (WithLp.toLp 2 fun c' ↦ (matA N r * (matA N r)ᴴ) c' c) := by
  ext v
  rw [projA_apply, embedH0_apply]
  have hsum_filt : ∑ w : QJVertex N r with w.subset = v.subset, (etaKet r i₁ i₂ c).ofLp w =
      ∑ w : QJVertex N r with w.subset = v.subset ∧ etaClass i₁ i₂ w = c,
        (((Real.sqrt (etaCardFormula N r c : ℝ))⁻¹ : ℝ) : ℂ) := by
    simp_rw [etaKet_apply, ← sum_filter, filter_filter]
  rw [hsum_filt, sum_const, card_cliqueA_class hne v c, nsmul_eq_mul, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  exact projA_matrix_entry hr hN (etaClass i₁ i₂ v) c

/-- Exact fiber counts inside a `B`-clique `{w | insert w.elem w.subset = T}` relative to
`K = {i₁, i₂}`. -/
private theorem card_cliqueB_in_pair {N r : ℕ} {i₁ i₂ : Fin N} (T : RPlusOneSubset N r) :
    (univ.filter fun w : QJVertex N r ↦
        insert w.elem w.subset = T.1 ∧ w.elem ∈ ({i₁, i₂} : Finset (Fin N))).card =
      (T.1 ∩ ({i₁, i₂} : Finset (Fin N))).card := by
  let K : Finset (Fin N) := {i₁, i₂}
  refine Finset.card_bij (fun w _ ↦ w.elem) ?_ ?_ ?_
  · intro w hw
    have hw' := (mem_filter.mp hw).2
    exact mem_inter.mpr ⟨hw'.1 ▸ mem_insert_self _ _, hw'.2⟩
  · intro w₁ hw₁ w₂ hw₂ h
    have hw₁' := (mem_filter.mp hw₁).2
    have hw₂' := (mem_filter.mp hw₂).2
    have hsub : w₁.subset = w₂.subset := by
      have h1 := (erase_insert w₁.elem_notMem).symm
      have h2 := (erase_insert w₂.elem_notMem).symm
      rw [h1, h2, hw₁'.1, hw₂'.1, h]
    exact QJVertex.ext hsub h
  · intro y hy
    rw [mem_inter] at hy
    have hcard : (T.1.erase y).card = r := by rw [card_erase_of_mem hy.1, T.2]; omega
    exact ⟨⟨T.1.erase y, hcard, y, notMem_erase y T.1⟩,
      mem_filter.mpr ⟨mem_univ _, insert_erase hy.1, hy.2⟩, rfl⟩

private theorem card_cliqueB_not_in_pair {N r : ℕ} {i₁ i₂ : Fin N} (T : RPlusOneSubset N r) :
    (univ.filter fun w : QJVertex N r ↦
        insert w.elem w.subset = T.1 ∧ w.elem ∉ ({i₁, i₂} : Finset (Fin N))).card =
      r + 1 - (T.1 ∩ ({i₁, i₂} : Finset (Fin N))).card := by
  let K : Finset (Fin N) := {i₁, i₂}
  have hsplit : (univ.filter fun w : QJVertex N r ↦ insert w.elem w.subset = T.1) =
      (univ.filter fun w : QJVertex N r ↦ insert w.elem w.subset = T.1 ∧ w.elem ∈ K) ∪
      (univ.filter fun w : QJVertex N r ↦ insert w.elem w.subset = T.1 ∧ w.elem ∉ K) := by
    ext w; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
  have hdisj : Disjoint
      (univ.filter fun w : QJVertex N r ↦ insert w.elem w.subset = T.1 ∧ w.elem ∈ K)
      (univ.filter fun w : QJVertex N r ↦ insert w.elem w.subset = T.1 ∧ w.elem ∉ K) := by
    rw [disjoint_left]; intro w h1 h2
    exact (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2
  have htot := card_cliqueB T
  rw [hsplit, card_union_of_disjoint hdisj, card_cliqueB_in_pair T] at htot
  dsimp only [K] at htot ⊢
  omega

private def cliqueBCount (r m : ℕ) (c : Fin 5) : ℕ :=
  match m, c.val with
  | 0, 0 => r + 1
  | 1, 1 => 1
  | 1, 2 => r
  | 2, 3 => 2
  | 2, 4 => r - 1
  | _, _ => 0

private def levelB (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 0
  | 1 | 2 => 1
  | _ => 2

private theorem card_aug_inter_pair {N r : ℕ} {i₁ i₂ : Fin N} (w : QJVertex N r) :
    (insert w.elem w.subset ∩ ({i₁, i₂} : Finset (Fin N))).card =
      (w.subset ∩ ({i₁, i₂} : Finset (Fin N))).card +
        (if w.elem ∈ ({i₁, i₂} : Finset (Fin N)) then 1 else 0) := by
  let K : Finset (Fin N) := {i₁, i₂}
  change (insert w.elem w.subset ∩ K).card =
    (w.subset ∩ K).card + (if w.elem ∈ K then 1 else 0)
  by_cases hm : w.elem ∈ K
  · have heq : insert w.elem w.subset ∩ K = insert w.elem (w.subset ∩ K) := by
      ext x; simp only [mem_inter, mem_insert]
      constructor
      · rintro ⟨rfl | hx, hxK⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hxK⟩
      · rintro (rfl | ⟨hx, hxK⟩)
        · exact ⟨Or.inl rfl, hm⟩
        · exact ⟨Or.inr hx, hxK⟩
    have hnm : w.elem ∉ w.subset ∩ K := fun h ↦ w.elem_notMem (mem_inter.mp h).1
    rw [heq, card_insert_of_notMem hnm]; simp [hm]
  · have heq : insert w.elem w.subset ∩ K = w.subset ∩ K := by
      ext x; simp only [mem_inter, mem_insert]
      constructor
      · rintro ⟨rfl | hx, hxK⟩
        · exact absurd hxK hm
        · exact ⟨hx, hxK⟩
      · rintro ⟨hx, hxK⟩; exact ⟨Or.inr hx, hxK⟩
    rw [heq]; simp [hm]

private theorem levelB_eq_card_aug_inter {N r : ℕ} {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂)
    (v : QJVertex N r) :
    (insert v.elem v.subset ∩ ({i₁, i₂} : Finset (Fin N))).card = levelB (etaClass i₁ i₂ v) := by
  have hle := card_inter_pair_le v.subset i₁ i₂
  rw [card_aug_inter_pair]
  simp only [etaClass]
  cases h : (v.subset ∩ ({i₁, i₂} : Finset (Fin N))).card with
  | zero => by_cases hm : v.elem ∈ ({i₁, i₂} : Finset (Fin N)) <;> simp [hm, levelB]
  | succ k =>
    cases k with
    | zero => by_cases hm : v.elem ∈ ({i₁, i₂} : Finset (Fin N)) <;> simp [hm, levelB]
    | succ m =>
      have hm0 : m = 0 := by omega
      subst hm0
      have hnm := notMem_pair_of_card_inter_eq_two hne v h
      simp [hnm, levelB]

private theorem card_cliqueB_class {N r : ℕ} {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂)
    (v : QJVertex N r) (c' : Fin 5) :
    (univ.filter fun w : QJVertex N r ↦
        insert w.elem w.subset = insert v.elem v.subset ∧ etaClass i₁ i₂ w = c').card =
      cliqueBCount r (levelB (etaClass i₁ i₂ v)) c' := by
  have hm : (insert v.elem v.subset ∩ ({i₁, i₂} : Finset (Fin N))).card =
      levelB (etaClass i₁ i₂ v) := levelB_eq_card_aug_inter hne v
  generalize levelB (etaClass i₁ i₂ v) = m at hm ⊢
  have haug_v : (insert v.elem v.subset).card = r + 1 := by
    rw [card_insert_of_notMem v.elem_notMem, v.card_subset]
  let T : RPlusOneSubset N r := ⟨insert v.elem v.subset, haug_v⟩
  have hcard_in := card_cliqueB_in_pair (i₁ := i₁) (i₂ := i₂) T
  have hcard_out := card_cliqueB_not_in_pair (i₁ := i₁) (i₂ := i₂) T
  dsimp only [T] at hcard_in hcard_out
  rw [hm] at hcard_in hcard_out
  have hsub_m : ∀ w : QJVertex N r, insert w.elem w.subset = insert v.elem v.subset →
      (w.subset ∩ ({i₁, i₂} : Finset (Fin N))).card +
        (if w.elem ∈ ({i₁, i₂} : Finset (Fin N)) then 1 else 0) = m := fun w hw ↦ by
    rw [← card_aug_inter_pair w, hw, hm]
  have hle : m ≤ 2 := hm ▸ card_inter_pair_le (insert v.elem v.subset) i₁ i₂
  fin_cases c' <;> rcases Nat.le_succ_iff.mp hle with (hm1 | rfl)
  all_goals
    try rcases Nat.le_succ_iff.mp hm1 with (hm0 | rfl)
    try rcases Nat.le_zero.mp hm0 with rfl
  all_goals dsimp only [cliqueBCount]
  -- 15 cases: (c' ∈ 0..4) × (m ∈ 0..2)
  · -- c'=0, m=0
    convert card_cliqueB T using 2; ext w; simp only [mem_filter, mem_univ, true_and, T]
    constructor
    · rintro ⟨hw, _⟩; exact hw
    · intro hw
      have h0 := hsub_m w hw
      have hnm : w.elem ∉ ({i₁, i₂} : Finset (Fin N)) := by
        by_contra h; simp only [h, ↓reduceIte] at h0; omega
      have hc0 : (w.subset ∩ ({i₁, i₂} : Finset (Fin N))).card = 0 := by
        simp only [hnm, ↓reduceIte] at h0; omega
      exact ⟨hw, by simp [etaClass, hc0, hnm]⟩
  · -- c'=0, m=1
    change _ = 0; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro w hw
    rcases (mem_filter.mp hw).2 with ⟨hws, hwc⟩; have h1 := hsub_m w hws
    simp only [etaClass] at hwc
    by_cases hmem : w.elem ∈ ({i₁, i₂} : Finset (Fin N))
    · simp only [hmem, ↓reduceIte] at h1
      have h0 : (w.subset ∩ ({i₁, i₂} : Finset (Fin N))).card = 0 := by omega
      rw [h0] at hwc; simp [hmem] at hwc
    · simp only [hmem, ↓reduceIte, add_zero] at h1; rw [h1] at hwc; simp [hmem] at hwc
  · -- c'=0, m=2
    change _ = 0; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro w hw
    rcases (mem_filter.mp hw).2 with ⟨hws, hwc⟩; have h2 := hsub_m w hws
    simp only [etaClass] at hwc
    by_cases hmem : w.elem ∈ ({i₁, i₂} : Finset (Fin N))
    · simp only [hmem, ↓reduceIte] at h2
      have h1 : (w.subset ∩ ({i₁, i₂} : Finset (Fin N))).card = 1 := by omega
      rw [h1] at hwc; simp [hmem] at hwc
    · simp only [hmem, ↓reduceIte, add_zero] at h2; rw [h2] at hwc; simp at hwc
  · -- c'=1, m=0
    change _ = 0; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro w hw
    rcases (mem_filter.mp hw).2 with ⟨hws, hwc⟩; have h0 := hsub_m w hws
    simp only [etaClass] at hwc
    by_cases hmem : w.elem ∈ ({i₁, i₂} : Finset (Fin N))
    · simp only [hmem, ↓reduceIte] at h0; omega
    · simp only [hmem, ↓reduceIte, add_zero] at h0; rw [h0] at hwc; simp [hmem] at hwc
  · -- c'=1, m=1
    convert hcard_in using 2; ext w; simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hw, hc⟩; have h1 := hsub_m w hw
      by_cases hm' : w.elem ∈ ({i₁, i₂} : Finset (Fin N))
      · exact ⟨hw, hm'⟩
      · have hc1 : (w.subset ∩ ({i₁, i₂} : Finset (Fin N))).card = 1 := by
          simp only [hm', ↓reduceIte] at h1; omega
        simp [etaClass, hc1, hm'] at hc
    · rintro ⟨hw, hm'⟩; have h1 := hsub_m w hw
      have hc0 : (w.subset ∩ ({i₁, i₂} : Finset (Fin N))).card = 0 := by
        simp only [hm', ↓reduceIte] at h1; omega
      exact ⟨hw, by simp [etaClass, hc0, hm']⟩
  · -- c'=1, m=2
    change _ = 0; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro w hw
    rcases (mem_filter.mp hw).2 with ⟨hws, hwc⟩; have h2 := hsub_m w hws
    simp only [etaClass] at hwc
    by_cases hmem : w.elem ∈ ({i₁, i₂} : Finset (Fin N))
    · simp only [hmem, ↓reduceIte] at h2
      have h1 : (w.subset ∩ ({i₁, i₂} : Finset (Fin N))).card = 1 := by omega
      rw [h1] at hwc; simp [hmem] at hwc
    · simp only [hmem, ↓reduceIte, add_zero] at h2; rw [h2] at hwc; simp at hwc
  · -- c'=2, m=0
    change _ = 0; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro w hw
    rcases (mem_filter.mp hw).2 with ⟨hws, hwc⟩; have h0 := hsub_m w hws
    simp only [etaClass] at hwc
    by_cases hmem : w.elem ∈ ({i₁, i₂} : Finset (Fin N))
    · simp only [hmem, ↓reduceIte] at h0; omega
    · simp only [hmem, ↓reduceIte, add_zero] at h0; rw [h0] at hwc; simp [hmem] at hwc
  · -- c'=2, m=1
    have hcout : r + 1 - 1 = r := by omega
    rw [hcout] at hcard_out
    convert hcard_out using 2; ext w; simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hw, hc⟩; have h1 := hsub_m w hw
      by_cases hm' : w.elem ∈ ({i₁, i₂} : Finset (Fin N))
      · have hc0 : (w.subset ∩ ({i₁, i₂} : Finset (Fin N))).card = 0 := by
          simp only [hm', ↓reduceIte] at h1; omega
        simp [etaClass, hc0, hm'] at hc
      · exact ⟨hw, hm'⟩
    · rintro ⟨hw, hm'⟩; have h1 := hsub_m w hw
      have hc1 : (w.subset ∩ ({i₁, i₂} : Finset (Fin N))).card = 1 := by
        simp only [hm', ↓reduceIte] at h1; omega
      exact ⟨hw, by simp [etaClass, hc1, hm']⟩
  · -- c'=2, m=2
    change _ = 0; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro w hw
    rcases (mem_filter.mp hw).2 with ⟨hws, hwc⟩; have h2 := hsub_m w hws
    simp only [etaClass] at hwc
    by_cases hmem : w.elem ∈ ({i₁, i₂} : Finset (Fin N))
    · simp only [hmem, ↓reduceIte] at h2
      have h1 : (w.subset ∩ ({i₁, i₂} : Finset (Fin N))).card = 1 := by omega
      rw [h1] at hwc; simp [hmem] at hwc
    · simp only [hmem, ↓reduceIte, add_zero] at h2; rw [h2] at hwc; simp at hwc
  · -- c'=3, m=0
    change _ = 0; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro w hw
    rcases (mem_filter.mp hw).2 with ⟨hws, hwc⟩; have h0 := hsub_m w hws
    simp only [etaClass] at hwc
    by_cases hmem : w.elem ∈ ({i₁, i₂} : Finset (Fin N))
    · simp only [hmem, ↓reduceIte] at h0; omega
    · simp only [hmem, ↓reduceIte, add_zero] at h0; rw [h0] at hwc; simp [hmem] at hwc
  · -- c'=3, m=1
    change _ = 0; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro w hw
    rcases (mem_filter.mp hw).2 with ⟨hws, hwc⟩; have h1 := hsub_m w hws
    simp only [etaClass] at hwc
    by_cases hmem : w.elem ∈ ({i₁, i₂} : Finset (Fin N))
    · simp only [hmem, ↓reduceIte] at h1
      have h0 : (w.subset ∩ ({i₁, i₂} : Finset (Fin N))).card = 0 := by omega
      rw [h0] at hwc; simp [hmem] at hwc
    · simp only [hmem, ↓reduceIte, add_zero] at h1; rw [h1] at hwc; simp [hmem] at hwc
  · -- c'=3, m=2
    convert hcard_in using 2; ext w; simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hw, hc⟩; have h2 := hsub_m w hw
      by_cases hm' : w.elem ∈ ({i₁, i₂} : Finset (Fin N))
      · exact ⟨hw, hm'⟩
      · have hc2 : (w.subset ∩ ({i₁, i₂} : Finset (Fin N))).card = 2 := by
          simp only [hm', ↓reduceIte] at h2; omega
        simp [etaClass, hc2] at hc
    · rintro ⟨hw, hm'⟩; have h2 := hsub_m w hw
      have hc1 : (w.subset ∩ ({i₁, i₂} : Finset (Fin N))).card = 1 := by
        simp only [hm', ↓reduceIte] at h2; omega
      exact ⟨hw, by simp [etaClass, hc1, hm']⟩
  · -- c'=4, m=0
    change _ = 0; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro w hw
    rcases (mem_filter.mp hw).2 with ⟨hws, hwc⟩; have h0 := hsub_m w hws
    simp only [etaClass] at hwc
    by_cases hmem : w.elem ∈ ({i₁, i₂} : Finset (Fin N))
    · simp only [hmem, ↓reduceIte] at h0; omega
    · simp only [hmem, ↓reduceIte, add_zero] at h0; rw [h0] at hwc; simp [hmem] at hwc
  · -- c'=4, m=1
    change _ = 0; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro w hw
    rcases (mem_filter.mp hw).2 with ⟨hws, hwc⟩; have h1 := hsub_m w hws
    simp only [etaClass] at hwc
    by_cases hmem : w.elem ∈ ({i₁, i₂} : Finset (Fin N))
    · simp only [hmem, ↓reduceIte] at h1
      have h0 : (w.subset ∩ ({i₁, i₂} : Finset (Fin N))).card = 0 := by omega
      rw [h0] at hwc; simp [hmem] at hwc
    · simp only [hmem, ↓reduceIte, add_zero] at h1; rw [h1] at hwc; simp [hmem] at hwc
  · -- c'=4, m=2
    have hcout : r + 1 - 2 = r - 1 := by omega
    rw [hcout] at hcard_out
    convert hcard_out using 2; ext w; simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hw, hc⟩; have h2 := hsub_m w hw
      by_cases hm' : w.elem ∈ ({i₁, i₂} : Finset (Fin N))
      · have hc1 : (w.subset ∩ ({i₁, i₂} : Finset (Fin N))).card = 1 := by
          simp only [hm', ↓reduceIte] at h2; omega
        simp [etaClass, hc1, hm'] at hc
      · exact ⟨hw, hm'⟩
    · rintro ⟨hw, hm'⟩; have h2 := hsub_m w hw
      have hc2 : (w.subset ∩ ({i₁, i₂} : Finset (Fin N))).card = 2 := by
        simp only [hm', ↓reduceIte] at h2; omega
      exact ⟨hw, by simp [etaClass, hc2]⟩

private theorem projB_matrix_entry {N r : ℕ} (hr : 2 ≤ r) (hN : r + 3 ≤ N) (c₁ c₂ : Fin 5) :
    ((((r : ℝ) + 1)⁻¹ *
      ((cliqueBCount r (levelB c₁) c₂ : ℝ) *
        (Real.sqrt (etaCardFormula N r c₂ : ℝ))⁻¹) : ℝ) : ℂ) =
      (matB r * (matB r)ᴴ) c₁ c₂ *
        (((Real.sqrt (etaCardFormula N r c₁ : ℝ))⁻¹ : ℝ) : ℂ) := by
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrm1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hr21 := etaCard_ratio_2_1 hr (by omega : r + 2 ≤ N)
  have hr43 := etaCard_ratio_4_3 hr (by omega : r + 2 ≤ N)
  have hp1 : (0 : ℝ) < etaCardFormula N r 1 := Nat.cast_pos.mpr (etaCardFormula_pos hr hN 1)
  have hp2 : (0 : ℝ) < etaCardFormula N r 2 := Nat.cast_pos.mpr (etaCardFormula_pos hr hN 2)
  have hp3 : (0 : ℝ) < etaCardFormula N r 3 := Nat.cast_pos.mpr (etaCardFormula_pos hr hN 3)
  have hp4 : (0 : ℝ) < etaCardFormula N r 4 := Nat.cast_pos.mpr (etaCardFormula_pos hr hN 4)
  have h11 : (1 : ℝ) - 1 / ((r : ℝ) + 1) = (r : ℝ) / ((r : ℝ) + 1) := by
    field_simp [hr1_pos.ne']; ring
  have h12 : (1 : ℝ) - 2 / ((r : ℝ) + 1) = ((r : ℝ) - 1) / ((r : ℝ) + 1) := by
    field_simp [hr1_pos.ne']; ring
  have hsq21 : Real.sqrt (etaCardFormula N r 2 : ℝ) =
      Real.sqrt (r : ℝ) * Real.sqrt (etaCardFormula N r 1 : ℝ) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), hr21]
  have hsq43 : Real.sqrt 2 * Real.sqrt (etaCardFormula N r 4 : ℝ) =
      Real.sqrt ((r : ℝ) - 1) * Real.sqrt (etaCardFormula N r 3 : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul hrm1_pos.le, hr43]
  have hsqr1 : Real.sqrt ((r : ℝ) + 1) * Real.sqrt ((r : ℝ) + 1) = (r : ℝ) + 1 :=
    Real.mul_self_sqrt hr1_pos.le
  have hsqr : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) := Real.mul_self_sqrt hr_pos.le
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsqrm1 : Real.sqrt ((r : ℝ) - 1) * Real.sqrt ((r : ℝ) - 1) = (r : ℝ) - 1 :=
    Real.mul_self_sqrt hrm1_pos.le
  have h1ne : Real.sqrt (etaCardFormula N r 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp1).ne'
  have h2ne : Real.sqrt (etaCardFormula N r 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp2).ne'
  have h3ne : Real.sqrt (etaCardFormula N r 3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp3).ne'
  have h4ne : Real.sqrt (etaCardFormula N r 4 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp4).ne'
  have hr1_sq_ne : Real.sqrt ((r : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hr1_pos).ne'
  fin_cases c₁ <;> fin_cases c₂ <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, matB,
      cliqueBCount, levelB, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      Complex.star_def, Complex.conj_ofReal, map_zero, map_one, mul_zero, zero_mul, add_zero,
      zero_add, mul_one, one_mul, Nat.cast_zero, Complex.ofReal_zero, ← Complex.ofReal_mul,
      Complex.ofReal_inj]
  · -- (0, 0)
    push_cast; field_simp [hr1_pos.ne']
  · -- (1, 1)
    rw [Real.mul_self_sqrt (div_nonneg zero_le_one hr1_pos.le)]
    push_cast; field_simp [hr1_pos.ne']
  · -- (1, 2)
    rw [h11, Real.sqrt_div hr_pos.le, Real.sqrt_div zero_le_one, Real.sqrt_one]
    push_cast; field_simp [hr1_pos.ne', h1ne, h2ne, hr1_sq_ne]
    rw [Real.sq_sqrt hr1_pos.le]
    linear_combination -((r : ℝ) + 1) * Real.sqrt (r : ℝ) * hsq21 -
      ((r : ℝ) + 1) * Real.sqrt (etaCardFormula N r 1 : ℝ) * hsqr
  · -- (2, 1)
    rw [h11, Real.sqrt_div hr_pos.le, Real.sqrt_div zero_le_one, Real.sqrt_one]
    push_cast; field_simp [hr1_pos.ne', h1ne, h2ne, hr1_sq_ne]
    rw [Real.sq_sqrt hr1_pos.le]
    linear_combination ((r : ℝ) + 1) * hsq21
  · -- (2, 2)
    rw [h11, Real.mul_self_sqrt (div_nonneg hr_pos.le hr1_pos.le)]
    field_simp [hr1_pos.ne']
  · -- (3, 3)
    rw [Real.mul_self_sqrt (div_nonneg (by positivity) hr1_pos.le)]
    push_cast; field_simp [hr1_pos.ne']
  · -- (3, 4)
    rw [h12, Real.sqrt_div hrm1_pos.le, Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2),
      Nat.cast_sub (by omega : 1 ≤ r)]
    push_cast; field_simp [hr1_pos.ne', h3ne, h4ne, hr1_sq_ne]
    rw [Real.sq_sqrt hr1_pos.le]
    linear_combination -((r : ℝ) + 1) * Real.sqrt ((r : ℝ) - 1) * hsq43 -
      ((r : ℝ) + 1) * Real.sqrt (etaCardFormula N r 3 : ℝ) * hsqrm1
  · -- (4, 3)
    rw [h12, Real.sqrt_div hrm1_pos.le, Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2)]
    push_cast; field_simp [hr1_pos.ne', h3ne, h4ne, hr1_sq_ne]
    rw [Real.sq_sqrt hr1_pos.le]
    linear_combination ((r : ℝ) + 1) * Real.sqrt 2 * hsq43 -
      ((r : ℝ) + 1) * Real.sqrt (etaCardFormula N r 4 : ℝ) * hsq2
  · -- (4, 4)
    rw [h12, Real.mul_self_sqrt (div_nonneg hrm1_pos.le hr1_pos.le),
      Nat.cast_sub (by omega : 1 ≤ r)]
    push_cast; field_simp [hr1_pos.ne']

/-- Exact action of `projB` on each basis state `etaKet r i₁ i₂ c`. -/
theorem projB_etaKet {N : ℕ} (r : ℕ) {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) (hr : 2 ≤ r) (hN : r + 3 ≤ N)
    (c : Fin 5) :
    projB N r (etaKet r i₁ i₂ c) =
      embedH0 r i₁ i₂ (WithLp.toLp 2 fun c' ↦ (matB r * (matB r)ᴴ) c' c) := by
  ext v
  rw [projB_apply, embedH0_apply]
  have hsum_filt : ∑ w : QJVertex N r with insert w.elem w.subset = insert v.elem v.subset,
        (etaKet r i₁ i₂ c).ofLp w =
      ∑ w : QJVertex N r with
          insert w.elem w.subset = insert v.elem v.subset ∧ etaClass i₁ i₂ w = c,
        (((Real.sqrt (etaCardFormula N r c : ℝ))⁻¹ : ℝ) : ℂ) := by
    simp_rw [etaKet_apply, ← sum_filter, filter_filter]
  rw [hsum_filt, sum_const, card_cliqueB_class hne v c, nsmul_eq_mul, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  exact projB_matrix_entry hr hN (etaClass i₁ i₂ v) c

/-- **Eq. (16) (`U_A`)**: `walkUA` preserves `ℋ₀` and acts by `uA5 N r θ₁`. -/
theorem walkUA_embedH0 {N : ℕ} (r : ℕ) {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) (hr : 2 ≤ r)
    (hN : r + 3 ≤ N) (θ₁ : ℝ) (w : EuclideanSpace ℂ (Fin 5)) :
    walkUA (by omega : r < N) θ₁ (embedH0 r i₁ i₂ w) =
      embedH0 r i₁ i₂ (WithLp.toLp 2 (uA5 N r θ₁ *ᵥ w.ofLp)) := by
  have hprojA_lin : projA N r (embedH0 r i₁ i₂ w) =
      embedH0 r i₁ i₂ (WithLp.toLp 2 ((matA N r * (matA N r)ᴴ) *ᵥ w.ofLp)) := by
    ext v
    rw [projA_apply, embedH0_apply]
    change ((N - r : ℝ)⁻¹ : ℂ) * ∑ u : QJVertex N r with u.subset = v.subset,
        (∑ c : Fin 5, w.ofLp c • etaKet r i₁ i₂ c).ofLp u = _
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    rw [sum_comm, mul_sum]
    have hterm : ∀ c : Fin 5, ((N - r : ℝ)⁻¹ : ℂ) *
        ∑ u : QJVertex N r with u.subset = v.subset, w.ofLp c * (etaKet r i₁ i₂ c).ofLp u =
        w.ofLp c * (projA N r (etaKet r i₁ i₂ c)).ofLp v := by
      intro c; rw [projA_apply, ← mul_sum]; ring
    simp_rw [hterm, projA_etaKet r hne hr hN, embedH0_apply, ← mul_assoc]
    rw [← sum_mul]
    congr 1
    simp only [Matrix.mulVec, dotProduct]
    refine sum_congr rfl fun c _ ↦ mul_comm _ _
  ext v
  rw [walkUA_apply, hprojA_lin, embedH0_apply, embedH0_apply, embedH0_apply]
  simp only [uA5, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Eq. (16) (`U_B`)**: `walkUB` preserves `ℋ₀` and acts by `uB5 r θ₂`. -/
theorem walkUB_embedH0 {N : ℕ} (r : ℕ) {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) (hr : 2 ≤ r)
    (hN : r + 3 ≤ N) (θ₂ : ℝ) (w : EuclideanSpace ℂ (Fin 5)) :
    walkUB N r θ₂ (embedH0 r i₁ i₂ w) =
      embedH0 r i₁ i₂ (WithLp.toLp 2 (uB5 r θ₂ *ᵥ w.ofLp)) := by
  have hprojB_lin : projB N r (embedH0 r i₁ i₂ w) =
      embedH0 r i₁ i₂ (WithLp.toLp 2 ((matB r * (matB r)ᴴ) *ᵥ w.ofLp)) := by
    ext v
    rw [projB_apply, embedH0_apply]
    change ((r + 1 : ℝ)⁻¹ : ℂ) *
        ∑ u : QJVertex N r with insert u.elem u.subset = insert v.elem v.subset,
          (∑ c : Fin 5, w.ofLp c • etaKet r i₁ i₂ c).ofLp u = _
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    rw [sum_comm, mul_sum]
    have hterm : ∀ c : Fin 5, ((r + 1 : ℝ)⁻¹ : ℂ) *
        ∑ u : QJVertex N r with insert u.elem u.subset = insert v.elem v.subset,
          w.ofLp c * (etaKet r i₁ i₂ c).ofLp u =
        w.ofLp c * (projB N r (etaKet r i₁ i₂ c)).ofLp v := by
      intro c; rw [projB_apply, ← mul_sum]; ring
    simp_rw [hterm, projB_etaKet r hne hr hN, embedH0_apply, ← mul_assoc]
    rw [← sum_mul]
    congr 1
    simp only [Matrix.mulVec, dotProduct]
    refine sum_congr rfl fun c _ ↦ mul_comm _ _
  ext v
  rw [walkUB_apply, hprojB_lin, embedH0_apply, embedH0_apply, embedH0_apply]
  simp only [uB5, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Eq. (16) (`eq:u`)**: One staggered walk step `u = U_B(θ₂) U_A(θ₁)` acts on `ℋ₀` by
`u5 N r θ₁ θ₂`. -/
theorem walkStep_embedH0 {N : ℕ} (r : ℕ) {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) (hr : 2 ≤ r)
    (hN : r + 3 ≤ N) (θ₁ θ₂ : ℝ) (w : EuclideanSpace ℂ (Fin 5)) :
    walkStep (by omega : r < N) θ₁ θ₂ (embedH0 r i₁ i₂ w) =
      embedH0 r i₁ i₂ (WithLp.toLp 2 (u5 N r θ₁ θ₂ *ᵥ w.ofLp)) := by
  rw [walkStep_apply, walkUA_embedH0 r hne hr hN, walkUB_embedH0 r hne hr hN, u5_eq_mul,
    Matrix.mulVec_mulVec]

/-- Iterated walk step `u ^ k` acts on `ℋ₀` by `(u5 N r θ₁ θ₂) ^ k`. -/
theorem walkStep_iterate_embedH0 {N : ℕ} (r : ℕ) {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) (hr : 2 ≤ r)
    (hN : r + 3 ≤ N) (θ₁ θ₂ : ℝ) (k : ℕ) (w : EuclideanSpace ℂ (Fin 5)) :
    (walkStep (by omega : r < N) θ₁ θ₂)^[k] (embedH0 r i₁ i₂ w) =
      embedH0 r i₁ i₂ (WithLp.toLp 2 ((u5 N r θ₁ θ₂ ^ k) *ᵥ w.ofLp)) := by
  induction k generalizing w with
  | zero => simp [Matrix.one_mulVec]
  | succ k ih =>
    rw [Function.iterate_succ_apply, walkStep_embedH0 r hne hr hN, ih]
    simp only [pow_succ, Matrix.mulVec_mulVec]

/-- **Eq. (18) (`eq:Rt`)**: Under a unique colliding pair `(i₁, i₂)`, `markOp x α` preserves `ℋ₀`
and acts by `rT5 α = diag(1, 1, 1, 1, e^{i α})`. -/
theorem markOp_embedH0 {N M : ℕ} (r : ℕ) {x : Fin N → Fin M} {i₁ i₂ : Fin N}
    (huniq : IsUniqueCollidingPair x i₁ i₂) (α : ℝ) (w : EuclideanSpace ℂ (Fin 5)) :
    markOp x α (embedH0 r i₁ i₂ w) =
      embedH0 r i₁ i₂ (WithLp.toLp 2 (rT5 α *ᵥ w.ofLp)) := by
  have hcoll_iff : ∀ v : QJVertex N r,
      hasCollisionOnSubset x v.subset ↔ etaClass i₁ i₂ v = 4 := by
    intro v
    have hK2 : ({i₁, i₂} : Finset (Fin N)).card = 2 := card_pair huniq.1.ne
    constructor
    · rintro ⟨a, ha, b, hb, hne, heq⟩
      have hpair : i₁ ∈ v.subset ∧ i₂ ∈ v.subset := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨rfl, rfl⟩ := huniq.2.2 a b hlt heq; exact ⟨ha, hb⟩
        · obtain ⟨rfl, rfl⟩ := huniq.2.2 b a hgt heq.symm; exact ⟨hb, ha⟩
      have hinter : v.subset ∩ ({i₁, i₂} : Finset (Fin N)) = {i₁, i₂} := by
        ext z; simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · exact And.right
        · rintro (rfl | rfl)
          · exact ⟨hpair.1, Or.inl rfl⟩
          · exact ⟨hpair.2, Or.inr rfl⟩
      simp [etaClass, hinter, hK2]
    · intro h4
      have hle := card_inter_pair_le v.subset i₁ i₂
      have hcard2 : (v.subset ∩ ({i₁, i₂} : Finset (Fin N))).card = 2 := by
        simp only [etaClass] at h4
        cases h : (v.subset ∩ ({i₁, i₂} : Finset (Fin N))).card with
        | zero => rw [h] at h4; split_ifs at h4 <;> simp at h4
        | succ k =>
          cases k with
          | zero => rw [h] at h4; split_ifs at h4 <;> simp at h4
          | succ m => omega
      have heq : v.subset ∩ ({i₁, i₂} : Finset (Fin N)) = {i₁, i₂} :=
        eq_of_subset_of_card_le inter_subset_right (by omega)
      have hi₁ : i₁ ∈ v.subset := by
        have hm : i₁ ∈ v.subset ∩ ({i₁, i₂} : Finset (Fin N)) := by
          rw [heq]; exact mem_insert_self i₁ {i₂}
        exact (mem_inter.mp hm).1
      have hi₂ : i₂ ∈ v.subset := by
        have hm : i₂ ∈ v.subset ∩ ({i₁, i₂} : Finset (Fin N)) := by
          rw [heq]; exact mem_insert_of_mem (mem_singleton_self i₂)
        exact (mem_inter.mp hm).1
      exact ⟨i₁, hi₁, i₂, hi₂, huniq.1.ne, huniq.2.1⟩
  ext v
  simp only [markOp_apply, embedH0_apply, rT5, Matrix.mulVec_diagonal, hcoll_iff v]
  generalize etaClass i₁ i₂ v = c
  fin_cases c <;> simp [mul_assoc]

end Papers.arxiv_2211_05443
