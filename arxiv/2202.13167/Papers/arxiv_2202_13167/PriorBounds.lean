module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaser Rowshan, "The $m$-bipartite Ramsey
   number of the $K_{2,2}$ versus $K_{6,6}$", arXiv:2202.13167,
   https://arxiv.org/abs/2202.13167. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13167.Defs

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.IntervalCases

/-!
# Section 1 Background $m$-Bipartite Ramsey Numbers

This module formalizes the three prior-work background theorems cited in Section 1 of Yaser
Rowshan, *The $m$-bipartite Ramsey number of the $K_{2,2}$ versus $K_{6,6}$* (`arXiv:2202.13167`),
computing $BR_m(K_{2,2}, K_{3,3})$, $BR_m(K_{3,3}, K_{3,3})$, and $BR_m(K_{2,2}, K_{5,5})$ for
$m \le 8$, under standard Lean axioms.

## Main declarations

- `mBipartiteRamseyNumber₂_k22_k33_eq_top_of_le_three`, `mBipartiteRamseyNumber₂_four_k22_k33`,
  `mBipartiteRamseyNumber₂_five_k22_k33`, `mBipartiteRamseyNumber₂_six_k22_k33`,
  `mBipartiteRamseyNumber₂_seven_k22_k33`, `mBipartiteRamseyNumber₂_eight_k22_k33`,
  `mBipartiteRamseyNumber₂_k22_k33`: exact evaluation of $BR_m(K_{2,2}, K_{3,3})$ for $m \le 8$.
- `mBipartiteRamseyNumber₂_k33_k33_eq_top_of_le_four`, `mBipartiteRamseyNumber₂_five_k33_k33`,
  `mBipartiteRamseyNumber₂_six_k33_k33`, `mBipartiteRamseyNumber₂_seven_k33_k33`,
  `mBipartiteRamseyNumber₂_eight_k33_k33`, `mBipartiteRamseyNumber₂_k33_k33`: exact evaluation of
  $BR_m(K_{3,3}, K_{3,3})$ for $m \le 8$.
- `mBipartiteRamseyNumber₂_k22_k55_eq_top_of_le_five`, `mBipartiteRamseyNumber₂_six_k22_k55`,
  `mBipartiteRamseyNumber₂_seven_k22_k55`, `mBipartiteRamseyNumber₂_eight_k22_k55`,
  `mBipartiteRamseyNumber₂_k22_k55`: exact evaluation of $BR_m(K_{2,2}, K_{5,5})$ for $m \le 8$.

## Source correspondence

Source file: `BI.tex` (`arXiv:2202.13167`):

- Section 1 (`BI.tex` lines 107–120): `mBipartiteRamseyNumber₂_k22_k33_eq_top_of_le_three`,
  `mBipartiteRamseyNumber₂_four_k22_k33`, `mBipartiteRamseyNumber₂_five_k22_k33`,
  `mBipartiteRamseyNumber₂_six_k22_k33`, `mBipartiteRamseyNumber₂_seven_k22_k33`,
  `mBipartiteRamseyNumber₂_eight_k22_k33`, and `mBipartiteRamseyNumber₂_k22_k33`.
- Section 1 (`BI.tex` lines 122–134): `mBipartiteRamseyNumber₂_k33_k33_eq_top_of_le_four`,
  `mBipartiteRamseyNumber₂_five_k33_k33`, `mBipartiteRamseyNumber₂_six_k33_k33`,
  `mBipartiteRamseyNumber₂_seven_k33_k33`, `mBipartiteRamseyNumber₂_eight_k33_k33`, and
  `mBipartiteRamseyNumber₂_k33_k33`.
- Section 1 (`BI.tex` lines 135–147): `mBipartiteRamseyNumber₂_k22_k55_eq_top_of_le_five`,
  `mBipartiteRamseyNumber₂_six_k22_k55`, `mBipartiteRamseyNumber₂_seven_k22_k55`,
  `mBipartiteRamseyNumber₂_eight_k22_k55`, and `mBipartiteRamseyNumber₂_k22_k55`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_13167

open Finset
open scoped SimpleGraph

/-! ### 1. Shared Ramsey Bridges and Extremal Construction Helpers -/

section SharedHelpers

private lemma isEdgeRamsey₂_completeBipartiteGraph_of_not_free {m b s t : ℕ}
    (h : ∀ G ≤ completeBipartiteGraph (Fin m) (Fin b),
      ¬ (completeBipartiteGraph (Fin s) (Fin s) ⊑ G) →
      ¬ (completeBipartiteGraph (Fin t) (Fin t) ⊑ bipartiteCompl G) → False) :
    (completeBipartiteGraph (Fin m) (Fin b)).IsEdgeRamsey₂
      (completeBipartiteGraph (Fin s) (Fin s))
      (completeBipartiteGraph (Fin t) (Fin t)) := by
  rw [isEdgeRamsey₂_iff_forall_le]
  intro G hG; by_contra hnot; rw [not_or] at hnot
  exact h G hG hnot.1 (by simpa [bipartiteCompl_def] using hnot.2)

private lemma completeBipartiteGraph_same_isContained_iff_exists_subset_card_ge {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X] {G : SimpleGraph (X ⊕ Y)}
    (hG : G ≤ completeBipartiteGraph X Y) {k : ℕ} :
    completeBipartiteGraph (Fin k) (Fin k) ⊑ G ↔
      ∃ A : Finset X, A.card = k ∧
        k ≤ (Finset.univ.filter fun y : Y ↦ A ⊆ rightNeighborFinset G y).card := by
  classical
  rw [completeBipartiteGraph_same_isContained_iff hG]
  refine ⟨fun ⟨A, B, hA, hB, hAB⟩ ↦ ⟨A, hA, ?_⟩, fun ⟨A, hA, hcard⟩ ↦ ?_⟩
  · have hsub : B ⊆ Finset.univ.filter fun y : Y ↦ A ⊆ rightNeighborFinset G y := fun y hy ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ y,
        fun x hx ↦ mem_rightNeighborFinset.mpr (hAB x hx y hy)⟩
    exact hB ▸ Finset.card_le_card hsub
  · obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hcard
    exact ⟨A, B, hA, hBcard, fun a ha b hb ↦
      mem_rightNeighborFinset.mp ((Finset.mem_filter.mp (hBsub hb)).2 ha)⟩

private lemma card_filter_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (p : β → Prop) [DecidablePred p] [DecidablePred (fun x ↦ p (e x))] :
    (Finset.univ.filter fun x : α ↦ p (e x)).card = (Finset.univ.filter p).card := by
  refine Finset.card_bij (fun x _ ↦ e x) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx
  · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact ⟨e.symm y, by simp [hy], e.apply_symm_apply y⟩

private lemma not_bipartiteCompl_graphOfRightSets {Y : Type*} [Fintype Y]
    {m b t : ℕ} (e : Y ≃ Fin b) (B : Y → Finset (Fin m))
    (ht : ∀ A : Finset (Fin m), A.card = t →
      (Finset.univ.filter fun y : Y ↦ Disjoint (B y) A).card < t) :
    ¬ (completeBipartiteGraph (Fin t) (Fin t) ⊑
        (completeBipartiteGraph (Fin m) (Fin b) \
          graphOfRightSets (fun y ↦ B (e.symm y)))) := by
  classical
  rw [← bipartiteCompl_def,
    completeBipartiteGraph_same_isContained_bipartiteCompl_iff_exists_disjoint_card_ge]
  rintro ⟨A, hA, hle⟩
  simp_rw [rightNeighborFinset_graphOfRightSets] at hle
  rw [card_filter_equiv e.symm (fun y ↦ Disjoint (B y) A)] at hle
  exact (ht A hA).not_ge hle

private lemma not_isEdgeRamsey₂_of_graphOfRightSets {Y : Type*} [Fintype Y]
    {m b s t : ℕ} (hY : Fintype.card Y = b) (B : Y → Finset (Fin m))
    (hs : ∀ A : Finset (Fin m), A.card = s →
      (Finset.univ.filter fun y : Y ↦ A ⊆ B y).card < s)
    (ht : ∀ A : Finset (Fin m), A.card = t →
      (Finset.univ.filter fun y : Y ↦ Disjoint (B y) A).card < t) :
    ¬ (completeBipartiteGraph (Fin m) (Fin b)).IsEdgeRamsey₂
      (completeBipartiteGraph (Fin s) (Fin s))
      (completeBipartiteGraph (Fin t) (Fin t)) := by
  classical
  let e : Y ≃ Fin b := Fintype.equivFinOfCardEq hY
  let B' : Fin b → Finset (Fin m) := fun y ↦ B (e.symm y)
  let G : SimpleGraph (Fin m ⊕ Fin b) := graphOfRightSets B'
  have hG : G ≤ completeBipartiteGraph (Fin m) (Fin b) :=
    graphOfRightSets_le_completeBipartiteGraph B'
  rw [← isTwoColorableTo_iff_not_isEdgeRamsey₂, isTwoColorableTo_def]
  refine ⟨G, hG, ?_, not_bipartiteCompl_graphOfRightSets e B ht⟩
  rw [completeBipartiteGraph_same_isContained_iff_exists_subset_card_ge hG]
  rintro ⟨A, hA, hle⟩
  simp_rw [G, rightNeighborFinset_graphOfRightSets, B'] at hle
  rw [card_filter_equiv e.symm (fun y ↦ A ⊆ B y)] at hle
  exact (hs A hA).not_ge hle

private lemma not_isEdgeRamsey₂_k22_of_graphOfRightSets {Y : Type*} [Fintype Y]
    {m b t : ℕ} (hY : Fintype.card Y = b) (B : Y → Finset (Fin m))
    (h22 : ∀ y₁ y₂ : Y, y₁ ≠ y₂ → (B y₁ ∩ B y₂).card ≤ 1)
    (ht : ∀ A : Finset (Fin m), A.card = t →
      (Finset.univ.filter fun y : Y ↦ Disjoint (B y) A).card < t) :
    ¬ (completeBipartiteGraph (Fin m) (Fin b)).IsEdgeRamsey₂
      (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin t) (Fin t)) := by
  classical
  let e : Y ≃ Fin b := Fintype.equivFinOfCardEq hY
  let B' : Fin b → Finset (Fin m) := fun y ↦ B (e.symm y)
  let G : SimpleGraph (Fin m ⊕ Fin b) := graphOfRightSets B'
  have hG : G ≤ completeBipartiteGraph (Fin m) (Fin b) :=
    graphOfRightSets_le_completeBipartiteGraph B'
  rw [← isTwoColorableTo_iff_not_isEdgeRamsey₂, isTwoColorableTo_def]
  refine ⟨G, hG, ?_, not_bipartiteCompl_graphOfRightSets e B ht⟩
  rw [not_k22_isContained_iff_forall_card_inter_right_le_one hG]
  intro y₁ y₂ hne; simp_rw [G, rightNeighborFinset_graphOfRightSets, B']
  exact h22 (e.symm y₁) (e.symm y₂) (fun h ↦ hne (e.symm.injective h))

private lemma mBipartiteRamseyNumber₂_eq_coe_pair {W₀ W₁ : Type*} {H₀ : SimpleGraph W₀}
    {H₁ : SimpleGraph W₁} {m₁ m₂ b : ℕ} (hm : m₁ ≤ m₂) (hb : 1 ≤ b)
    (hupper : (completeBipartiteGraph (Fin m₁) (Fin b)).IsEdgeRamsey₂ H₀ H₁)
    (hlower : ¬ (completeBipartiteGraph (Fin m₂) (Fin (b - 1))).IsEdgeRamsey₂ H₀ H₁) :
    mBipartiteRamseyNumber₂ m₁ H₀ H₁ = (b : ℕ∞) ∧
      mBipartiteRamseyNumber₂ m₂ H₀ H₁ = (b : ℕ∞) := by
  have hle1 : mBipartiteRamseyNumber₂ m₁ H₀ H₁ ≤ (b : ℕ∞) :=
    mBipartiteRamseyNumber₂_le_coe_iff.mpr hupper
  have hlt2 : ((b - 1 : ℕ) : ℕ∞) < mBipartiteRamseyNumber₂ m₂ H₀ H₁ :=
    coe_lt_mBipartiteRamseyNumber₂_iff.mpr hlower
  have hge2 : (b : ℕ∞) ≤ mBipartiteRamseyNumber₂ m₂ H₀ H₁ := by
    have hsucc : ((b - 1 + 1 : ℕ) : ℕ∞) ≤ mBipartiteRamseyNumber₂ m₂ H₀ H₁ :=
      Order.add_one_le_of_lt hlt2
    rwa [Nat.sub_add_cancel hb] at hsucc
  have hanti := mBipartiteRamseyNumber₂_anti_left (H₀ := H₀) (H₁ := H₁) hm
  exact ⟨le_antisymm hle1 (hge2.trans hanti), le_antisymm (hanti.trans hle1) hge2⟩

private lemma card_sdiff_univ_fin {m : ℕ} (A : Finset (Fin m)) :
    (Finset.univ \ A).card = m - A.card := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
  rw [Finset.card_univ, Fintype.card_fin] at h; omega

private lemma sum_erase_one_le {α : Type*} [Fintype α] (f : α → ℕ) {L M : ℕ}
    (hf : ∀ y : α, L ≤ f y) (hsum : ∑ y : α, f y ≤ M) (y₀ : α) :
    f y₀ + (Fintype.card α - 1) * L ≤ M := by
  classical
  have h := Finset.add_sum_erase Finset.univ f (Finset.mem_univ y₀)
  have hrest : (Fintype.card α - 1) * L ≤ ∑ y ∈ Finset.univ.erase y₀, f y := by
    calc
      (Fintype.card α - 1) * L = ∑ _y ∈ Finset.univ.erase y₀, L := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ y₀), mul_comm]
      _ ≤ ∑ y ∈ Finset.univ.erase y₀, f y := Finset.sum_le_sum fun y _ ↦ hf y
  omega

private lemma card_inter_le_one_of_card_two_ne {α : Type*} [DecidableEq α] {S T : Finset α}
    (hS : S.card = 2) (hT : T.card = 2) (hne : S ≠ T) : (S ∩ T).card ≤ 1 := by
  by_contra! hgt
  have hST_eq : S ∩ T = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  exact hne (Finset.eq_of_subset_of_card_le (hST_eq ▸ Finset.inter_subset_right) (by omega))

private lemma not_isEdgeRamsey₂_k22_powersetTwo_add_prod {m r b : ℕ}
    (hb : b = m.choose 2 + m * r) (hr : r < m - 1) :
    ¬ (completeBipartiteGraph (Fin m) (Fin b)).IsEdgeRamsey₂
      (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin (m - 1)) (Fin (m - 1))) := by
  let P2 := (Finset.univ.powersetCard 2 : Finset (Finset (Fin m)))
  let Y := ↥P2 ⊕ (Fin m × Fin r)
  have hY : Fintype.card Y = b := by simp [Y, P2, hb]
  let B : Y → Finset (Fin m) := Sum.elim (fun S ↦ S.1) (fun p ↦ {p.1})
  refine not_isEdgeRamsey₂_k22_of_graphOfRightSets hY B ?_ ?_
  · rintro (S₁ | ⟨x₁, i₁⟩) (S₂ | ⟨x₂, i₂⟩) hne
    · exact card_inter_le_one_of_card_two_ne (Finset.mem_powersetCard.mp S₁.2).2
        (Finset.mem_powersetCard.mp S₂.2).2 (fun h ↦ hne (congrArg Sum.inl (Subtype.ext h)))
    · exact (Finset.card_le_card Finset.inter_subset_right).trans (by dsimp [B]; simp)
    · exact (Finset.card_le_card Finset.inter_subset_left).trans (by dsimp [B]; simp)
    · exact (Finset.card_le_card Finset.inter_subset_left).trans (by dsimp [B]; simp)
  · intro A hA
    have hsdiff : (Finset.univ \ A).card = 1 := by rw [card_sdiff_univ_fin, hA]; omega
    obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hsdiff
    have hsub : Finset.univ.filter (fun y : Y ↦ Disjoint (B y) A) ⊆
        (Finset.univ.image fun i : Fin r ↦ Sum.inr (x₀, i)) := by
      rintro (S | ⟨x, i⟩) hy <;> rw [Finset.mem_filter] at hy
      · have hSsub : S.1 ⊆ Finset.univ \ A := fun z hz ↦
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, Finset.disjoint_left.mp hy.2 hz⟩
        have hScard := (Finset.mem_powersetCard.mp S.2).2
        have := Finset.card_le_card hSsub; omega
      · have hxs : x ∈ Finset.univ \ A := Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ x, Finset.disjoint_left.mp hy.2 (Finset.mem_singleton_self x)⟩
        rw [hx₀, Finset.mem_singleton] at hxs; subst hxs
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at hle; omega

private lemma card_powersetCard_two_fin {m : ℕ} :
    (Finset.univ.powersetCard 2 : Finset (Finset (Fin m))).card = m.choose 2 := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_sdiff_powersetCard_two {m : ℕ} {T : Finset (Fin m)} (hT : T ⊆ Finset.univ) :
    (Finset.univ.powersetCard 2 \ T.powersetCard 2).card = m.choose 2 - T.card.choose 2 := by
  have hadd := Finset.card_sdiff_add_card_eq_card (Finset.powersetCard_mono hT (n := 2))
  rw [card_powersetCard_two_fin, Finset.card_powersetCard] at hadd; omega

end SharedHelpers

/-! ### 2. $BR_m(K_{2,2}, K_{3,3})$ for $m \le 8$ -/

section Theorem11

/-- Non-existence of $BR_m(K_{2,2}, K_{3,3})$ for $m \le 3$. -/
theorem mBipartiteRamseyNumber₂_k22_k33_eq_top_of_le_three {m : ℕ} (hm : m ≤ 3) :
    mBipartiteRamseyNumber₂ m (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 3) (Fin 3)) = ⊤ :=
  mBipartiteRamseyNumber₂_completeBipartiteGraph_eq_top_of_le (by decide) (by decide) hm

/-- Exact value $BR_4(K_{2,2}, K_{3,3}) = 15$. -/
theorem mBipartiteRamseyNumber₂_four_k22_k33 :
    mBipartiteRamseyNumber₂ 4 (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 3) (Fin 3)) = 15 := by
  change mBipartiteRamseyNumber₂ 4 _ _ = ((15 : ℕ) : ℕ∞)
  rw [mBipartiteRamseyNumber₂_eq_coe_iff_of_one_le (by decide : 1 ≤ 15)]
  refine ⟨?_, not_isEdgeRamsey₂_k22_powersetTwo_add_prod (m := 4) (r := 2) (by decide) (by decide)⟩
  refine isEdgeRamsey₂_completeBipartiteGraph_of_not_free fun G hG h22 h33 ↦ ?_
  have hc2 : ∑ y : Fin 15, (rightNeighborFinset G y).card.choose 2 ≤ 6 :=
    (sum_choose_card_rightNeighborFinset_le hG h22).trans (by decide)
  have hc3 : ∑ y : Fin 15, (4 - (rightNeighborFinset G y).card).choose 3 ≤ 8 :=
    (sum_choose_sub_card_rightNeighborFinset_le h33).trans (by decide)
  have hpt : ∀ y : Fin 15, 1 ≤ (rightNeighborFinset G y).card.choose 2 +
      (4 - (rightNeighborFinset G y).card).choose 3 := fun y ↦ by
    have hle : (rightNeighborFinset G y).card ≤ 4 := (Finset.card_le_univ _).trans (by simp)
    interval_cases (rightNeighborFinset G y).card <;> decide
  have hsum : 15 ≤ ∑ y : Fin 15, ((rightNeighborFinset G y).card.choose 2 +
      (4 - (rightNeighborFinset G y).card).choose 3) :=
    (by simp : 15 = ∑ _y : Fin 15, 1).trans_le (Finset.sum_le_sum fun y _ ↦ hpt y)
  rw [Finset.sum_add_distrib] at hsum; omega

private lemma upper_five_k22_k33 :
    (completeBipartiteGraph (Fin 5) (Fin 12)).IsEdgeRamsey₂
      (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  classical
  refine isEdgeRamsey₂_completeBipartiteGraph_of_not_free fun G hG h22 h33 ↦ ?_
  let B : Fin 12 → Finset (Fin 5) := rightNeighborFinset G
  have hc2 : ∑ y : Fin 12, (B y).card.choose 2 ≤ 10 :=
    (sum_choose_card_rightNeighborFinset_le hG h22).trans (by decide)
  have hc3 : ∑ y : Fin 12, (5 - (B y).card).choose 3 ≤ 20 :=
    (sum_choose_sub_card_rightNeighborFinset_le h33).trans (by decide)
  let f : Fin 12 → ℕ := fun y ↦ 3 * (B y).card.choose 2 + (5 - (B y).card).choose 3
  have hw : ∀ d : ℕ, d ≤ 5 → 4 ≤ 3 * d.choose 2 + (5 - d).choose 3 := fun d hd ↦ by
    interval_cases d <;> decide
  have hw_bad : ∀ d : ℕ, d ≤ 5 → d ≠ 1 → d ≠ 2 →
      7 ≤ 3 * d.choose 2 + (5 - d).choose 3 := fun d hd h1 h2 ↦ by
    interval_cases d <;> first | exact (h1 rfl).elim | exact (h2 rfl).elim | decide
  have hsum50 : ∑ y : Fin 12, f y ≤ 50 := by
    simp only [f, Finset.sum_add_distrib, ← Finset.mul_sum]; omega
  have hdeg12 : ∀ y : Fin 12, (B y).card = 1 ∨ (B y).card = 2 := fun y₀ ↦ by
    by_contra! hne
    have hbig := hw_bad (B y₀).card ((Finset.card_le_univ _).trans (by simp)) hne.1 hne.2
    have h44 := sum_erase_one_le f
      (fun y ↦ hw _ ((Finset.card_le_univ _).trans (by simp))) hsum50 y₀
    dsimp [f] at h44; simp only [Fintype.card_fin] at h44; omega
  let Y₁ := Finset.univ.filter fun y : Fin 12 ↦ (B y).card = 1
  let Y₂ := Finset.univ.filter fun y : Fin 12 ↦ (B y).card = 2
  have hpart : Y₁.card + Y₂.card = 12 := by
    have hdisj : Disjoint Y₁ Y₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hun : Y₁ ∪ Y₂ = Finset.univ := by
      ext y; simp only [Y₁, Y₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact hdeg12 y
    rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
  have hc2_eq : Y₂.card = ∑ y : Fin 12, (B y).card.choose 2 := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun y _ ↦ by rcases hdeg12 y with h | h <;> simp [h]
  have hc3_eq : 4 * Y₁.card + Y₂.card = ∑ y : Fin 12, (5 - (B y).card).choose 3 := by
    have hsplit : ∑ y : Fin 12, (5 - (B y).card).choose 3 =
        ∑ y : Fin 12, (if (B y).card = 1 then 4 else 0) +
          ∑ y : Fin 12, (if (B y).card = 2 then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by rcases hdeg12 y with h | h <;> simp [h]
    rw [hsplit, ← Finset.sum_filter, ← Finset.sum_filter]
    simp [Y₁, Y₂, Finset.sum_const, smul_eq_mul, mul_comm]
  have hY₁ : Y₁.card = 2 := by omega
  have hY₂ : Y₂.card = 10 := by omega
  have hB_inj : Set.InjOn B ↑Y₂ := fun y₁ hy₁ y₂ hy₂ hEq ↦ by
    by_contra hne
    have hinter := (not_k22_isContained_iff_forall_card_inter_right_le_one hG).mp h22 y₁ y₂ hne
    have hcard : (rightNeighborFinset G y₁ ∩ rightNeighborFinset G y₂).card = 2 := by
      change (B y₁ ∩ B y₂).card = 2; rw [hEq, Finset.inter_self]
      exact (Finset.mem_filter.mp hy₂).2
    omega
  have himg_eq : Y₂.image B = (Finset.univ.powersetCard 2 : Finset (Finset (Fin 5))) := by
    refine Finset.eq_of_subset_of_card_le (fun S hS ↦ ?_)
      (by rw [Finset.card_image_of_injOn hB_inj, hY₂, card_powersetCard_two_fin]; decide)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hy).2⟩
  obtain ⟨y₁, y₂, hy₁₂, hY₁_eq⟩ := Finset.card_eq_two.mp hY₁
  have hy₁_mem : y₁ ∈ Y₁ := by rw [hY₁_eq]; simp
  have hy₂_mem : y₂ ∈ Y₁ := by rw [hY₁_eq]; simp
  obtain ⟨x₁, hx₁⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hy₁_mem).2
  obtain ⟨x₂, hx₂⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hy₂_mem).2
  have hT_ex : ∃ T : Finset (Fin 5), T.card = 2 ∧ x₁ ∈ T ∧ x₂ ∈ T := by
    by_cases hx : x₁ = x₂
    · obtain ⟨x₃, hx₃⟩ := Finset.card_pos.mp
        (by simp : 0 < (Finset.univ.erase x₁ : Finset (Fin 5)).card)
      exact ⟨{x₁, x₃}, Finset.card_pair (Finset.mem_erase.mp hx₃).1.symm, by simp, by simp [hx]⟩
    · exact ⟨{x₁, x₂}, Finset.card_pair hx, by simp, by simp⟩
  obtain ⟨T, hTcard, hx₁T, hx₂T⟩ := hT_ex
  obtain ⟨y₃, hy₃, hBy₃⟩ := Finset.mem_image.mp
    (himg_eq ▸ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩)
  have hy₃₁ : y₃ ≠ y₁ := fun h ↦ by
    have := (Finset.mem_filter.mp hy₁_mem).2; have := (Finset.mem_filter.mp hy₃).2
    subst h; omega
  have hy₃₂ : y₃ ≠ y₂ := fun h ↦ by
    have := (Finset.mem_filter.mp hy₂_mem).2; have := (Finset.mem_filter.mp hy₃).2
    subst h; omega
  let A : Finset (Fin 5) := Finset.univ \ T
  have hAcard : A.card = 3 := by dsimp [A]; rw [card_sdiff_univ_fin, hTcard]
  have hdisj_sub : ({y₁, y₂, y₃} : Finset (Fin 12)) ⊆
      Finset.univ.filter fun y : Fin 12 ↦ Disjoint (B y) A := fun y hy ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · rw [hx₁, Finset.disjoint_singleton_left]; simp [A, hx₁T]
    · rcases Finset.mem_insert.mp hy' with rfl | hy''
      · rw [hx₂, Finset.disjoint_singleton_left]; simp [A, hx₂T]
      · rw [Finset.mem_singleton.mp hy'', hBy₃]; exact disjoint_sdiff_self_right
  have h3card : ({y₁, y₂, y₃} : Finset (Fin 12)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hy₁₂, hy₃₁.symm]), Finset.card_pair hy₃₂.symm]
  exact h33 (completeBipartiteGraph_same_isContained_bipartiteCompl_iff_exists_disjoint_card_ge.mpr
    ⟨A, hAcard, h3card ▸ Finset.card_le_card hdisj_sub⟩)

private def block611 : Fin 2 ⊕ (Fin 3 × Fin 3) → Finset (Fin 6)
  | Sum.inl 0 => {0, 1, 2}
  | Sum.inl 1 => {3, 4, 5}
  | Sum.inr (a, b) => {⟨a.1, by omega⟩, ⟨b.1 + 3, by omega⟩}

private lemma block611_inter_le_one :
    ∀ y₁ y₂ : Fin 2 ⊕ (Fin 3 × Fin 3), y₁ ≠ y₂ → (block611 y₁ ∩ block611 y₂).card ≤ 1 := by
  decide

private lemma block611_disjoint_lt_three :
    ∀ A ∈ (Finset.univ.powersetCard 3 : Finset (Finset (Fin 6))),
      (Finset.univ.filter fun y : Fin 2 ⊕ (Fin 3 × Fin 3) ↦ Disjoint (block611 y) A).card < 3 := by
  decide

private lemma lower_six_eleven_k22_k33 :
    ¬ (completeBipartiteGraph (Fin 6) (Fin 11)).IsEdgeRamsey₂
      (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 3) (Fin 3)) :=
  not_isEdgeRamsey₂_k22_of_graphOfRightSets
    (by simp : Fintype.card (Fin 2 ⊕ (Fin 3 × Fin 3)) = 11)
    block611 block611_inter_le_one fun A hA ↦
    block611_disjoint_lt_three A (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hA⟩)

/-- Exact value $BR_5(K_{2,2}, K_{3,3}) = 12$. -/
theorem mBipartiteRamseyNumber₂_five_k22_k33 :
    mBipartiteRamseyNumber₂ 5 (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 3) (Fin 3)) = 12 :=
  (mBipartiteRamseyNumber₂_eq_coe_pair (by decide : 5 ≤ 6) (by decide : 1 ≤ 12)
    upper_five_k22_k33 lower_six_eleven_k22_k33).1

/-- Exact value $BR_6(K_{2,2}, K_{3,3}) = 12$. -/
theorem mBipartiteRamseyNumber₂_six_k22_k33 :
    mBipartiteRamseyNumber₂ 6 (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 3) (Fin 3)) = 12 :=
  (mBipartiteRamseyNumber₂_eq_coe_pair (by decide : 5 ≤ 6) (by decide : 1 ≤ 12)
    upper_five_k22_k33 lower_six_eleven_k22_k33).2

private lemma exists_pair_inter_union_card_le_one {G : SimpleGraph (Fin 7 ⊕ Fin 9)}
    {U : Finset (Fin 7)} {Y₁ : Finset (Fin 9)} (hcard : Y₁.card < U.card) (hU3 : 3 ≤ U.card)
    (h1 : ∀ x ∈ U, (Y₁ ∩ leftNeighborFinset G x).card ≤ 1) :
    ∃ x₂ ∈ U, ∃ x₃ ∈ U, x₂ ≠ x₃ ∧
      (Y₁ ∩ (leftNeighborFinset G x₂ ∪ leftNeighborFinset G x₃)).card ≤ 1 := by
  classical
  by_cases hex : ∃ x₂ ∈ U, (Y₁ ∩ leftNeighborFinset G x₂).card = 0
  · obtain ⟨x₂, hx₂, h0⟩ := hex
    obtain ⟨x₃, hx₃⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx₂]; omega)
    have hx₃U : x₃ ∈ U := (Finset.mem_erase.mp hx₃).2
    refine ⟨x₂, hx₂, x₃, hx₃U, (Finset.mem_erase.mp hx₃).1.symm, ?_⟩
    rw [Finset.inter_union_distrib_left]
    exact (Finset.card_union_le _ _).trans (by have := h1 x₃ hx₃U; omega)
  · push Not at hex
    have hcard1 : ∀ x ∈ U, (Y₁ ∩ leftNeighborFinset G x).card = 1 := fun x hx ↦ by
      have hpos : 0 < (Y₁ ∩ leftNeighborFinset G x).card := Nat.pos_of_ne_zero (hex x hx)
      have hle := h1 x hx; omega
    let f : Fin 7 → Fin 9 := fun x ↦
      if h : (Y₁ ∩ leftNeighborFinset G x).Nonempty then h.choose else 0
    have hf_map : ∀ x ∈ U, f x ∈ Y₁ := fun x hx ↦ by
      have hne : (Y₁ ∩ leftNeighborFinset G x).Nonempty :=
        Finset.card_pos.mp (by rw [hcard1 x hx]; decide)
      simp only [f, hne, ↓reduceDIte]; exact (Finset.mem_inter.mp hne.choose_spec).1
    obtain ⟨x₂, hx₂, x₃, hx₃, hx₂₃, hfx⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hf_map
    have hf_eq : ∀ x ∈ U, Y₁ ∩ leftNeighborFinset G x = {f x} := fun x hx ↦ by
      have hne : (Y₁ ∩ leftNeighborFinset G x).Nonempty :=
        Finset.card_pos.mp (by rw [hcard1 x hx]; decide)
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (hcard1 x hx)
      have hmem : f x ∈ Y₁ ∩ leftNeighborFinset G x := by
        simp only [f, hne, ↓reduceDIte]; exact hne.choose_spec
      rw [hy, Finset.mem_singleton] at hmem; rw [hy, hmem]
    refine ⟨x₂, hx₂, x₃, hx₃, hx₂₃, ?_⟩
    rw [Finset.inter_union_distrib_left, hf_eq x₂ hx₂, hf_eq x₃ hx₃, hfx, Finset.union_self]
    simp

private lemma maxDegreeLeft_le_four_of_k22_k33_free {G : SimpleGraph (Fin 7 ⊕ Fin 9)}
    (hG : G ≤ completeBipartiteGraph (Fin 7) (Fin 9))
    (h22 : ¬ (completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G))
    (h33 : ¬ (completeBipartiteGraph (Fin 3) (Fin 3) ⊑ bipartiteCompl G)) :
    maxDegreeLeft G ≤ 4 := by
  classical
  have hmax_le5 : maxDegreeLeft G ≤ 5 := by
    by_contra! hgt
    rcases k22_or_completeBipartite_bipartiteCompl_of_maxDegreeLeft_ge (k := 3)
        (by simp) hG hgt with h | h
    · exact h22 h
    · exact h33 h
  have hinterL := (not_k22_isContained_iff_forall_card_inter_le_one hG).mp h22
  by_contra! hgt
  have hmax5 : maxDegreeLeft G = 5 := by omega
  obtain ⟨x₁, hx₁⟩ := exists_card_leftNeighborFinset_eq_maxDegreeLeft G
  let Y₁ := leftNeighborFinset G x₁; let X' := Finset.univ.erase x₁
  have hY₁ : Y₁.card = 5 := hx₁.trans hmax5; have hX' : X'.card = 6 := by simp [X']
  obtain ⟨x₂, hx₂, x₃, hx₃, hx₂₃, hle1⟩ := exists_pair_inter_union_card_le_one (G := G)
    (by omega : Y₁.card < X'.card) (by omega)
    (fun x hx ↦ hinterL x₁ x (Finset.mem_erase.mp hx).1.symm)
  obtain ⟨x₄, hx₄⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx₂₃.symm, hx₃⟩),
      Finset.card_erase_of_mem hx₂, hX']; decide : 0 < ((X'.erase x₂).erase x₃).card)
  have hx₄₃ : x₄ ≠ x₃ := (Finset.mem_erase.mp hx₄).1
  have hx₄' := (Finset.mem_erase.mp hx₄).2
  have hx₄₂ : x₄ ≠ x₂ := (Finset.mem_erase.mp hx₄').1
  have hx₄X' : x₄ ∈ X' := (Finset.mem_erase.mp hx₄').2
  let S : Finset (Fin 7) := {x₂, x₃, x₄}
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hx₂₃, hx₄₂.symm]), Finset.card_pair hx₄₃.symm]
  have hbi : Y₁ ∩ S.biUnion (leftNeighborFinset G) =
      (Y₁ ∩ (leftNeighborFinset G x₂ ∪ leftNeighborFinset G x₃)) ∪
        (Y₁ ∩ leftNeighborFinset G x₄) := by simp [S, Finset.inter_union_distrib_left]
  have hle2 : (Y₁ ∩ S.biUnion (leftNeighborFinset G)).card ≤ 2 := by
    rw [hbi]
    have h14 : (Y₁ ∩ leftNeighborFinset G x₄).card ≤ 1 :=
      hinterL x₁ x₄ (Finset.mem_erase.mp hx₄X').1.symm
    exact (Finset.card_union_le _ _).trans (by omega)
  exact h33 (completeBipartiteGraph_same_isContained_bipartiteCompl_of_card_inter_add_le
    (W := Y₁) hScard (by omega))

private lemma upper_seven_k22_k33 :
    (completeBipartiteGraph (Fin 7) (Fin 9)).IsEdgeRamsey₂
      (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  classical
  refine isEdgeRamsey₂_completeBipartiteGraph_of_not_free fun G hG h22 h33 ↦ ?_
  have hinterL := (not_k22_isContained_iff_forall_card_inter_le_one hG).mp h22
  have hmax_le4 := maxDegreeLeft_le_four_of_k22_k33_free hG h22 h33
  have hc3 : ∑ y : Fin 9, (7 - (rightNeighborFinset G y).card).choose 3 ≤ 70 :=
    (sum_choose_sub_card_rightNeighborFinset_le h33).trans (by decide)
  have hpt : ∀ d : ℕ, d ≤ 7 → 22 ≤ (7 - d).choose 3 + 6 * d := fun d hd ↦ by
    interval_cases d <;> decide
  have hE : 22 ≤ ∑ x : Fin 7, (leftNeighborFinset G x).card := by
    have hsum : 198 ≤ ∑ y : Fin 9,
        ((7 - (rightNeighborFinset G y).card).choose 3 + 6 * (rightNeighborFinset G y).card) :=
      (by simp : 198 = ∑ _y : Fin 9, 22).trans_le
        (Finset.sum_le_sum fun y _ ↦ hpt _ ((Finset.card_le_univ _).trans (by simp)))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      ← sum_card_leftNeighborFinset_eq_sum_card_rightNeighborFinset] at hsum; omega
  have hex_x₁ : ∃ x₁ : Fin 7, (leftNeighborFinset G x₁).card = 4 := by
    by_contra! hno
    have hle3 : ∀ x : Fin 7, (leftNeighborFinset G x).card ≤ 3 := fun x ↦ by
      have := (card_leftNeighborFinset_le_maxDegreeLeft G x).trans hmax_le4; have := hno x; omega
    have hsum_le := (Finset.sum_le_sum fun x _ ↦ hle3 x).trans (by simp : (∑ _x : Fin 7, 3) ≤ 21)
    omega
  obtain ⟨x₁, hx₁⟩ := hex_x₁
  let Y₁ := leftNeighborFinset G x₁; have hY₁card : Y₁.card = 4 := hx₁
  let Y' := Finset.univ \ Y₁
  have hY'card : Y'.card = 5 := by dsimp [Y']; rw [card_sdiff_univ_fin, hY₁card]
  let X' := Finset.univ.erase x₁; have hX'card : X'.card = 6 := by simp [X']
  have hhit2 : ∀ S : Finset (Fin 7), S.card = 3 →
      2 ≤ (Y₁ ∩ S.biUnion (leftNeighborFinset G)).card := fun S hS ↦ by
    by_contra! hlt
    exact h33 (completeBipartiteGraph_same_isContained_bipartiteCompl_of_card_inter_add_le
      (W := Y₁) hS (by omega))
  have hall_hit : ∀ x ∈ X', (Y₁ ∩ leftNeighborFinset G x).card = 1 := fun x₂ hx₂ ↦ by
    have hle1 : (Y₁ ∩ leftNeighborFinset G x₂).card ≤ 1 :=
      hinterL x₁ x₂ (Finset.mem_erase.mp hx₂).1.symm
    by_contra! hne1; have h0 : (Y₁ ∩ leftNeighborFinset G x₂).card = 0 := by omega
    let X'' := X'.erase x₂
    have hX''card : X''.card = 5 := by rw [Finset.card_erase_of_mem hx₂, hX'card]
    obtain ⟨x₃, hx₃, x₄, hx₄, hx₃₄, hle1'⟩ := exists_pair_inter_union_card_le_one (G := G)
      (by omega : Y₁.card < X''.card) (by omega)
      (fun x hx ↦ hinterL x₁ x (Finset.mem_erase.mp (Finset.erase_subset _ _ hx)).1.symm)
    let S : Finset (Fin 7) := {x₂, x₃, x₄}
    have hScard : S.card = 3 := by
      rw [Finset.card_insert_of_notMem
        (by simp [(Finset.mem_erase.mp hx₃).1.symm, (Finset.mem_erase.mp hx₄).1.symm]),
        Finset.card_pair hx₃₄]
    have hbi : Y₁ ∩ S.biUnion (leftNeighborFinset G) =
        (Y₁ ∩ leftNeighborFinset G x₂) ∪
          (Y₁ ∩ (leftNeighborFinset G x₃ ∪ leftNeighborFinset G x₄)) := by
      simp [S, Finset.inter_union_distrib_left]
    have hle_bi : (Y₁ ∩ S.biUnion (leftNeighborFinset G)).card ≤ 1 := by
      rw [hbi]; exact (Finset.card_union_le _ _).trans (by omega)
    have := hhit2 S hScard; omega
  let f : Fin 7 → Fin 9 := fun x ↦
    if h : (Y₁ ∩ leftNeighborFinset G x).Nonempty then h.choose else 0
  have hf_eq : ∀ x ∈ X', Y₁ ∩ leftNeighborFinset G x = {f x} := fun x hx ↦ by
    have hne : (Y₁ ∩ leftNeighborFinset G x).Nonempty :=
      Finset.card_pos.mp (by rw [hall_hit x hx]; decide)
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (hall_hit x hx)
    have hmem : f x ∈ Y₁ ∩ leftNeighborFinset G x := by
      simp only [f, hne, ↓reduceDIte]; exact hne.choose_spec
    rw [hy, Finset.mem_singleton] at hmem; rw [hy, hmem]
  have hf_map : ∀ x ∈ X', f x ∈ Y₁ := fun x hx ↦ by
    have hne : (Y₁ ∩ leftNeighborFinset G x).Nonempty :=
      Finset.card_pos.mp (by rw [hall_hit x hx]; decide)
    simp only [f, hne, ↓reduceDIte]; exact (Finset.mem_inter.mp hne.choose_spec).1
  let fib : Fin 9 → Finset (Fin 7) := fun y ↦ X'.filter fun x ↦ f x = y
  have hfib_le2 : ∀ y ∈ Y₁, (fib y).card ≤ 2 := fun y _ ↦ by
    by_contra! hgt
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hgt
    have hSX' : S ⊆ X' := hSsub.trans (Finset.filter_subset _ _)
    have hbi : Y₁ ∩ S.biUnion (leftNeighborFinset G) ⊆ {y} := by
      rw [Finset.inter_biUnion]; intro z hz
      obtain ⟨x, hxS, hzx⟩ := Finset.mem_biUnion.mp hz
      rw [hf_eq x (hSX' hxS), Finset.mem_singleton] at hzx
      rw [hzx, (Finset.mem_filter.mp (hSsub hxS)).2, Finset.mem_singleton]
    have hle1 : (Y₁ ∩ S.biUnion (leftNeighborFinset G)).card ≤ 1 :=
      (Finset.card_le_card hbi).trans (by simp)
    have := hhit2 S hScard; omega
  have hfib_sum : ∑ y ∈ Y₁, (fib y).card = 6 := by
    rw [← hX'card]; exact (Finset.card_eq_sum_card_fiberwise hf_map).symm
  let Ybig := Y₁.filter fun y ↦ 2 ≤ (fib y).card
  have hYbig_ge2 : 2 ≤ Ybig.card := by
    by_contra! hlt
    have hleY₁ : Ybig.card ≤ Y₁.card :=
      Finset.card_le_card (Finset.filter_subset (fun y ↦ 2 ≤ (fib y).card) Y₁)
    have hsplit : ∑ y ∈ Y₁, (fib y).card =
        ∑ y ∈ Ybig, (fib y).card + ∑ y ∈ Y₁ \ Ybig, (fib y).card := by
      rw [← Finset.sum_sdiff (Finset.filter_subset (fun y ↦ 2 ≤ (fib y).card) Y₁), add_comm]
    have h1 : ∑ y ∈ Ybig, (fib y).card ≤ 2 * Ybig.card :=
      (Finset.sum_le_sum (s := Ybig) fun y hy ↦ show (fib y).card ≤ 2 from
        hfib_le2 y (Finset.mem_filter.mp hy).1).trans (by simp [mul_comm])
    have hcard : (Y₁ \ Ybig).card = Y₁.card - Ybig.card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset (fun y ↦ 2 ≤ (fib y).card) Y₁)
    have h2 : ∑ y ∈ Y₁ \ Ybig, (fib y).card ≤ Y₁.card - Ybig.card :=
      (Finset.sum_le_sum (s := Y₁ \ Ybig) fun y hy ↦ show (fib y).card ≤ 1 from by
        have hmem := Finset.mem_sdiff.mp hy
        have hnot : ¬ (2 ≤ (fib y).card) := fun h ↦ hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, h⟩)
        omega).trans (by simp [hcard])
    omega
  obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq hYbig_ge2
  obtain ⟨y₁, y₂, hy₁₂, hWeq⟩ := Finset.card_eq_two.mp hWcard
  obtain ⟨A₁, hA₁sub, hA₁card⟩ := Finset.exists_subset_card_eq
    (Finset.mem_filter.mp (hWsub (by rw [hWeq]; simp : y₁ ∈ W))).2
  obtain ⟨a₁, a₂, ha₁₂, hA₁eq⟩ := Finset.card_eq_two.mp hA₁card
  obtain ⟨B₁, hB₁sub, hB₁card⟩ := Finset.exists_subset_card_eq
    (Finset.mem_filter.mp (hWsub (by rw [hWeq]; simp : y₂ ∈ W))).2
  obtain ⟨b₁, b₂, hb₁₂, hB₁eq⟩ := Finset.card_eq_two.mp hB₁card
  have ha₁_fib : a₁ ∈ fib y₁ := hA₁sub (by rw [hA₁eq]; simp)
  have ha₂_fib : a₂ ∈ fib y₁ := hA₁sub (by rw [hA₁eq]; simp)
  have hb₁_fib : b₁ ∈ fib y₂ := hB₁sub (by rw [hB₁eq]; simp)
  have hb₂_fib : b₂ ∈ fib y₂ := hB₁sub (by rw [hB₁eq]; simp)
  have ha_ne_b : ∀ a ∈ ({a₁, a₂} : Finset (Fin 7)), ∀ b ∈ ({b₁, b₂} : Finset (Fin 7)), a ≠ b :=
    fun a ha b hb hab ↦ by
      have hfa : f a = y₁ := (Finset.mem_insert.mp ha).elim
        (fun h ↦ h ▸ (Finset.mem_filter.mp ha₁_fib).2)
        fun h ↦ (Finset.mem_singleton.mp h) ▸ (Finset.mem_filter.mp ha₂_fib).2
      have hfb : f b = y₂ := (Finset.mem_insert.mp hb).elim
        (fun h ↦ h ▸ (Finset.mem_filter.mp hb₁_fib).2)
        fun h ↦ (Finset.mem_singleton.mp h) ▸ (Finset.mem_filter.mp hb₂_fib).2
      exact hy₁₂ (hfa.symm.trans (hab ▸ hfb))
  let N' : Fin 7 → Finset (Fin 9) := fun x ↦ Y' ∩ leftNeighborFinset G x
  have hdisj_of_same_fib : ∀ u v : Fin 7, u ≠ v → u ∈ X' → v ∈ X' → f u = f v →
      Disjoint (N' u) (N' v) := fun u v huv hu hv hfeq ↦ by
    rw [Finset.disjoint_left]; intro w hwu hwv
    have h1 : f u ∈ leftNeighborFinset G u :=
      (Finset.mem_inter.mp (by rw [hf_eq u hu]; exact Finset.mem_singleton_self _)).2
    have h2 : f u ∈ leftNeighborFinset G v :=
      (Finset.mem_inter.mp (by rw [hf_eq v hv, ← hfeq]; exact Finset.mem_singleton_self _)).2
    have hne_wy : w ≠ f u := fun h ↦
      (Finset.mem_sdiff.mp (h ▸ (Finset.mem_inter.mp hwu).1)).2 (hf_map u hu)
    have h2sub : ({w, f u} : Finset (Fin 9)) ⊆ leftNeighborFinset G u ∩ leftNeighborFinset G v :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp hwu).2, (Finset.mem_inter.mp hwv).2⟩,
        Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨h1, h2⟩)⟩
    have hle1 := hinterL u v huv
    have h2le := (Finset.card_pair hne_wy) ▸ Finset.card_le_card h2sub; omega
  have hcover : ∀ u v z : Fin 7, u ≠ v → z ≠ u → z ≠ v → u ∈ X' → v ∈ X' → z ∈ X' →
      f u = f v → N' u ∪ N' v ∪ N' z = Y' := fun u v z huv hzu hzv hu hv hz hfeq ↦ by
    let S : Finset (Fin 7) := {u, v, z}
    have hScard : S.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [huv, hzu.symm]), Finset.card_pair hzv.symm]
    have hge7 : 7 ≤ (S.biUnion (leftNeighborFinset G)).card := by
      by_contra! hlt
      exact h33 (completeBipartiteGraph_same_isContained_bipartiteCompl_of_card_biUnion_add_le
        hScard (by simp only [Fintype.card_fin]; omega))
    have hY₁_part : (Y₁ ∩ S.biUnion (leftNeighborFinset G)).card ≤ 2 := by
      have hbi : Y₁ ∩ S.biUnion (leftNeighborFinset G) =
          (Y₁ ∩ leftNeighborFinset G u) ∪ (Y₁ ∩ leftNeighborFinset G v) ∪
            (Y₁ ∩ leftNeighborFinset G z) := by simp [S, Finset.inter_union_distrib_left]
      rw [hbi, hf_eq u hu, hf_eq v hv, hf_eq z hz, hfeq, Finset.union_self]
      exact (Finset.card_union_le _ _).trans (by simp)
    have hY'_part : (Y' ∩ S.biUnion (leftNeighborFinset G)).card +
        (Y₁ ∩ S.biUnion (leftNeighborFinset G)).card = (S.biUnion (leftNeighborFinset G)).card := by
      have hdisj : Disjoint (Y' ∩ S.biUnion (leftNeighborFinset G))
          (Y₁ ∩ S.biUnion (leftNeighborFinset G)) := Finset.disjoint_left.mpr fun w hw1 hw2 ↦
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw1).1).2 (Finset.mem_inter.mp hw2).1
      have hun : (Y' ∩ S.biUnion (leftNeighborFinset G)) ∪
          (Y₁ ∩ S.biUnion (leftNeighborFinset G)) = S.biUnion (leftNeighborFinset G) := by
        ext w; simp only [Y', Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
          true_and]; tauto
      rw [← Finset.card_union_of_disjoint hdisj, hun]
    have hbi' : Y' ∩ S.biUnion (leftNeighborFinset G) = N' u ∪ N' v ∪ N' z := by
      simp [S, N', Finset.inter_union_distrib_left]
    refine Finset.eq_of_subset_of_card_le (Finset.union_subset (Finset.union_subset
      Finset.inter_subset_left Finset.inter_subset_left) Finset.inter_subset_left) ?_
    rw [← hbi']; omega
  have ha₁X' := (Finset.mem_filter.mp ha₁_fib).1; have ha₂X' := (Finset.mem_filter.mp ha₂_fib).1
  have hb₁X' := (Finset.mem_filter.mp hb₁_fib).1; have hb₂X' := (Finset.mem_filter.mp hb₂_fib).1
  have hfa₁₂ : f a₁ = f a₂ :=
    (Finset.mem_filter.mp ha₁_fib).2.trans (Finset.mem_filter.mp ha₂_fib).2.symm
  have hfb₁₂ : f b₁ = f b₂ :=
    (Finset.mem_filter.mp hb₁_fib).2.trans (Finset.mem_filter.mp hb₂_fib).2.symm
  have hdisj_b := hdisj_of_same_fib b₁ b₂ hb₁₂ hb₁X' hb₂X' hfb₁₂
  have hY'_pair : ∀ u₁ u₂ v₁ v₂ : Fin 7, u₁ ≠ u₂ → u₁ ∈ X' → u₂ ∈ X' → v₁ ∈ X' → v₂ ∈ X' →
      f u₁ = f u₂ → f v₁ = f v₂ → v₁ ≠ v₂ → v₁ ≠ u₁ → v₁ ≠ u₂ → v₂ ≠ u₁ → v₂ ≠ u₂ →
      N' u₁ ∪ N' u₂ = Y' := fun u₁ u₂ v₁ v₂ hu hu₁ hu₂ hv₁ hv₂ hfu hfv hv hv11 hv12 hv21 hv22 ↦ by
    refine Finset.Subset.antisymm
      (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left) fun w hw ↦ ?_
    by_contra hnot
    exact Finset.disjoint_left.mp (hdisj_of_same_fib v₁ v₂ hv hv₁ hv₂ hfv)
      ((Finset.mem_union.mp ((hcover u₁ u₂ v₁ hu hv11 hv12 hu₁ hu₂ hv₁ hfu).symm ▸ hw)).resolve_left
        hnot)
      ((Finset.mem_union.mp ((hcover u₁ u₂ v₂ hu hv21 hv22 hu₁ hu₂ hv₂ hfu).symm ▸ hw)).resolve_left
        hnot)
  have hY'_eq_a := hY'_pair a₁ a₂ b₁ b₂ ha₁₂ ha₁X' ha₂X' hb₁X' hb₂X' hfa₁₂ hfb₁₂ hb₁₂
    (ha_ne_b a₁ (by simp) b₁ (by simp)).symm (ha_ne_b a₂ (by simp) b₁ (by simp)).symm
    (ha_ne_b a₁ (by simp) b₂ (by simp)).symm (ha_ne_b a₂ (by simp) b₂ (by simp)).symm
  have hY'_eq_b := hY'_pair b₁ b₂ a₁ a₂ hb₁₂ hb₁X' hb₂X' ha₁X' ha₂X' hfb₁₂ hfa₁₂ ha₁₂
    (ha_ne_b a₁ (by simp) b₁ (by simp)) (ha_ne_b a₁ (by simp) b₂ (by simp))
    (ha_ne_b a₂ (by simp) b₁ (by simp)) (ha_ne_b a₂ (by simp) b₂ (by simp))
  have hsum_b : 5 ≤ (N' b₁).card + (N' b₂).card := by
    rw [← Finset.card_union_of_disjoint hdisj_b, hY'_eq_b, hY'card]
  have hcontra : ∀ b ∈ ({b₁, b₂} : Finset (Fin 7)), 3 ≤ (N' b).card → False := fun b hb h3 ↦ by
    have hsub : N' b ⊆ (N' b ∩ N' a₁) ∪ (N' b ∩ N' a₂) := fun w hw ↦ by
      rcases Finset.mem_union.mp (hY'_eq_a ▸ (Finset.mem_inter.mp hw).1) with hw1 | hw2
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hw, hw1⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hw, hw2⟩))
    have hle_i : ∀ a ∈ ({a₁, a₂} : Finset (Fin 7)), (N' b ∩ N' a).card ≤ 1 := fun a ha ↦
      (Finset.card_le_card (Finset.inter_subset_inter Finset.inter_subset_right
        Finset.inter_subset_right)).trans (hinterL b a (ha_ne_b a ha b hb).symm)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have := hle_i a₁ (by simp); have := hle_i a₂ (by simp); omega
  by_cases h31 : 3 ≤ (N' b₁).card
  · exact hcontra b₁ (by simp) h31
  · exact hcontra b₂ (by simp) (by omega)

private def fanoBlock : Fin 8 → Finset (Fin 8)
  | 0 => {0, 1, 3}
  | 1 => {1, 2, 4}
  | 2 => {2, 3, 5}
  | 3 => {3, 4, 6}
  | 4 => {4, 5, 0}
  | 5 => {5, 6, 1}
  | 6 => {6, 0, 2}
  | 7 => {7}

private lemma fanoBlock_inter_le_one :
    ∀ y₁ y₂ : Fin 8, y₁ ≠ y₂ → (fanoBlock y₁ ∩ fanoBlock y₂).card ≤ 1 := by decide

private lemma fanoBlock_union3_ge_six :
    ∀ y₁ y₂ y₃ : Fin 8, y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
      6 ≤ (fanoBlock y₁ ∪ fanoBlock y₂ ∪ fanoBlock y₃).card := by decide

private lemma lower_eight_eight_k22_k33 :
    ¬ (completeBipartiteGraph (Fin 8) (Fin 8)).IsEdgeRamsey₂
      (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  refine not_isEdgeRamsey₂_k22_of_graphOfRightSets (Fintype.card_fin 8) fanoBlock
    fanoBlock_inter_le_one ?_
  intro A hA; by_contra! hge3
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge3
  obtain ⟨y₁, y₂, y₃, hy₁₂, hy₁₃, hy₂₃, hSeq⟩ := Finset.card_eq_three.mp hScard
  have hdisj : ∀ y ∈ S, Disjoint (fanoBlock y) A := fun y hy ↦ (Finset.mem_filter.mp (hSsub hy)).2
  have hU_sub : fanoBlock y₁ ∪ fanoBlock y₂ ∪ fanoBlock y₃ ⊆ Finset.univ \ A := fun x hx ↦ by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxA ↦ ?_⟩
    rcases Finset.mem_union.mp hx with hx12 | hx3
    · rcases Finset.mem_union.mp hx12 with hx1 | hx2
      · exact Finset.disjoint_left.mp (hdisj y₁ (by rw [hSeq]; simp)) hx1 hxA
      · exact Finset.disjoint_left.mp (hdisj y₂ (by rw [hSeq]; simp)) hx2 hxA
    · exact Finset.disjoint_left.mp (hdisj y₃ (by rw [hSeq]; simp)) hx3 hxA
  have hs := card_sdiff_univ_fin A; rw [hA] at hs
  have hle5 : (fanoBlock y₁ ∪ fanoBlock y₂ ∪ fanoBlock y₃).card ≤ 5 :=
    (Finset.card_le_card hU_sub).trans (by omega)
  have hge6 := fanoBlock_union3_ge_six y₁ y₂ y₃ hy₁₂ hy₁₃ hy₂₃
  omega

/-- Exact value $BR_7(K_{2,2}, K_{3,3}) = 9$. -/
theorem mBipartiteRamseyNumber₂_seven_k22_k33 :
    mBipartiteRamseyNumber₂ 7 (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 3) (Fin 3)) = 9 :=
  (mBipartiteRamseyNumber₂_eq_coe_pair (by decide : 7 ≤ 8) (by decide : 1 ≤ 9)
    upper_seven_k22_k33 lower_eight_eight_k22_k33).1

/-- Exact value $BR_8(K_{2,2}, K_{3,3}) = 9$. -/
theorem mBipartiteRamseyNumber₂_eight_k22_k33 :
    mBipartiteRamseyNumber₂ 8 (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 3) (Fin 3)) = 9 :=
  (mBipartiteRamseyNumber₂_eq_coe_pair (by decide : 7 ≤ 8) (by decide : 1 ≤ 9)
    upper_seven_k22_k33 lower_eight_eight_k22_k33).2

/-- Combined piecewise evaluation of $BR_m(K_{2,2}, K_{3,3})$ for all $m \le 8$. -/
theorem mBipartiteRamseyNumber₂_k22_k33 {m : ℕ} (hm : m ≤ 8) :
    mBipartiteRamseyNumber₂ m (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 3) (Fin 3)) =
      if m ≤ 3 then ⊤ else if m = 4 then 15 else if m ≤ 6 then 12 else 9 := by
  interval_cases m <;>
    simp [mBipartiteRamseyNumber₂_k22_k33_eq_top_of_le_three, mBipartiteRamseyNumber₂_four_k22_k33,
      mBipartiteRamseyNumber₂_five_k22_k33, mBipartiteRamseyNumber₂_six_k22_k33,
      mBipartiteRamseyNumber₂_seven_k22_k33, mBipartiteRamseyNumber₂_eight_k22_k33]

end Theorem11

/-! ### 3. $BR_m(K_{3,3}, K_{3,3})$ for $m \le 8$ -/

section Theorem12

private lemma card_filter_fin_le_two {m : ℕ} (P : Fin m → Prop) [DecidablePred P]
    (f : Fin m → Fin 2) (hinj : ∀ a b : Fin m, P a → P b → f a = f b → a = b) :
    (Finset.univ.filter P).card ≤ 2 := by
  have hinjOn : Set.InjOn f ↑(Finset.univ.filter P) := fun a ha b hb hab ↦
    hinj a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab
  calc
    (Finset.univ.filter P).card = ((Finset.univ.filter P).image f).card :=
      (Finset.card_image_of_injOn hinjOn).symm
    _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_univ _
    _ = 2 := by simp

/-- Non-existence of $BR_m(K_{3,3}, K_{3,3})$ for $m \le 4$. -/
theorem mBipartiteRamseyNumber₂_k33_k33_eq_top_of_le_four {m : ℕ} (hm : m ≤ 4) :
    mBipartiteRamseyNumber₂ m (completeBipartiteGraph (Fin 3) (Fin 3))
      (completeBipartiteGraph (Fin 3) (Fin 3)) = ⊤ := by
  rw [mBipartiteRamseyNumber₂_eq_top_iff]; intro b
  rw [← isTwoColorableTo_iff_not_isEdgeRamsey₂, isTwoColorableTo_def]
  let G : SimpleGraph (Fin m ⊕ Fin b) :=
    graphOfLeftSets fun x ↦ if x.1 < 2 then Finset.univ else ∅
  have hG : G ≤ completeBipartiteGraph (Fin m) (Fin b) :=
    graphOfLeftSets_le_completeBipartiteGraph _
  refine ⟨G, hG, ?_, ?_⟩
  · rw [completeBipartiteGraph_same_isContained_iff hG]
    rintro ⟨A, B, hA, hB, hAB⟩
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    have hsub : A ⊆ Finset.univ.filter fun x : Fin m ↦ x.1 < 2 := fun x hx ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
      have hadj : G.Adj (Sum.inl x) (Sum.inr y₀) := hAB x hx y₀ hy₀
      rw [show G = graphOfLeftSets fun x ↦ if x.1 < 2 then Finset.univ else ∅ from rfl,
        graphOfLeftSets_adj_inl_inr] at hadj
      split_ifs at hadj with hx2
      · exact hx2
      · exact (Finset.notMem_empty y₀ hadj).elim
    have hcard := card_filter_fin_le_two (fun x : Fin m ↦ x.1 < 2)
      (fun x ↦ ⟨min x.1 1, by omega⟩) (fun a b _ _ hab ↦
        Fin.ext (by have : min a.1 1 = min b.1 1 := congrArg Fin.val hab; omega))
    have hle := (Finset.card_le_card hsub).trans hcard; omega
  · rw [← bipartiteCompl_def, completeBipartiteGraph_same_isContained_bipartiteCompl_iff]
    rintro ⟨A, B, hA, hB, hAB⟩
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    have hsub : A ⊆ Finset.univ.filter fun x : Fin m ↦ 2 ≤ x.1 := fun x hx ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
      have hnadj := hAB x hx y₀ hy₀; by_contra! hlt
      exact hnadj (by
        rw [show G = graphOfLeftSets fun x ↦ if x.1 < 2 then Finset.univ else ∅ from rfl,
          graphOfLeftSets_adj_inl_inr]; simp [hlt])
    have hcard := card_filter_fin_le_two (fun x : Fin m ↦ 2 ≤ x.1)
      (fun x ↦ ⟨min (x.1 - 2) 1, by omega⟩) (fun a b _ _ hab ↦ Fin.ext (by
        have : min (a.1 - 2) 1 = min (b.1 - 2) 1 := congrArg Fin.val hab
        have := lt_of_lt_of_le a.isLt hm; have := lt_of_lt_of_le b.isLt hm; omega))
    have hle := (Finset.card_le_card hsub).trans hcard; omega

private lemma upper_five_k33_k33 :
    (completeBipartiteGraph (Fin 5) (Fin 41)).IsEdgeRamsey₂
      (completeBipartiteGraph (Fin 3) (Fin 3))
      (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  refine isEdgeRamsey₂_completeBipartiteGraph_of_not_free fun G hG h33 h33' ↦ ?_
  have hc1 : ∑ y : Fin 41, (rightNeighborFinset G y).card.choose 3 ≤ 20 :=
    (sum_choose_card_rightNeighborFinset_le hG h33).trans (by decide)
  have hc2 : ∑ y : Fin 41, (5 - (rightNeighborFinset G y).card).choose 3 ≤ 20 :=
    (sum_choose_sub_card_rightNeighborFinset_le h33').trans (by decide)
  have hpt : ∀ d : ℕ, d ≤ 5 → 1 ≤ d.choose 3 + (5 - d).choose 3 := fun d hd ↦ by
    interval_cases d <;> decide
  have hsum : 41 ≤ ∑ y : Fin 41, ((rightNeighborFinset G y).card.choose 3 +
      (5 - (rightNeighborFinset G y).card).choose 3) :=
    (by simp : 41 = ∑ _y : Fin 41, 1).trans_le
      (Finset.sum_le_sum fun y _ ↦ hpt _ ((Finset.card_le_univ _).trans (by simp)))
  rw [Finset.sum_add_distrib] at hsum; omega

private lemma lower_six_forty_k33_k33 :
    ¬ (completeBipartiteGraph (Fin 6) (Fin 40)).IsEdgeRamsey₂
      (completeBipartiteGraph (Fin 3) (Fin 3))
      (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  let P3 := (Finset.univ.powersetCard 3 : Finset (Finset (Fin 6)))
  let Y := ↥P3 × Fin 2
  have hY : Fintype.card Y = 40 := by
    simp only [Y, P3, Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]; decide
  let B : Y → Finset (Fin 6) := fun p ↦ p.1.1
  refine not_isEdgeRamsey₂_of_graphOfRightSets hY B ?_ ?_
  · intro A hA
    by_cases hAmem : A ∈ P3
    · have hsub : Finset.univ.filter (fun y : Y ↦ A ⊆ B y) ⊆
          (Finset.univ.image fun i : Fin 2 ↦ (⟨A, hAmem⟩, i)) := by
        rintro ⟨S, i⟩ hy
        have hsub' : A ⊆ S.1 := (Finset.mem_filter.mp hy).2
        have hEq : A = S.1 := Finset.eq_of_subset_of_card_le hsub'
          (by have := (Finset.mem_powersetCard.mp S.2).2; omega)
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, Prod.ext (Subtype.ext hEq) rfl⟩
      have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
      rw [Finset.card_univ, Fintype.card_fin] at hle; omega
    · have hemp : Finset.univ.filter (fun y : Y ↦ A ⊆ B y) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; rintro ⟨S, _⟩ _ hAS
        have hAS' : A ⊆ S.1 := hAS
        exact hAmem ((Finset.eq_of_subset_of_card_le hAS'
          (by have := (Finset.mem_powersetCard.mp S.2).2; omega)) ▸ S.2)
      rw [hemp, Finset.card_empty]; decide
  · intro A hA
    let T := Finset.univ \ A
    have hTcard : T.card = 3 := by dsimp [T]; rw [card_sdiff_univ_fin, hA]
    have hTmem : T ∈ P3 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩
    have hsub : Finset.univ.filter (fun y : Y ↦ Disjoint (B y) A) ⊆
        (Finset.univ.image fun i : Fin 2 ↦ (⟨T, hTmem⟩, i)) := by
      rintro ⟨S, i⟩ hy
      have hST : S.1 ⊆ T := fun x hx ↦ Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ x, Finset.disjoint_left.mp (Finset.mem_filter.mp hy).2 hx⟩
      have hEq : S.1 = T := Finset.eq_of_subset_of_card_le hST
        (by have := (Finset.mem_powersetCard.mp S.2).2; omega)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, Prod.ext (Subtype.ext hEq.symm) rfl⟩
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at hle; omega

/-- Exact value $BR_5(K_{3,3}, K_{3,3}) = 41$. -/
theorem mBipartiteRamseyNumber₂_five_k33_k33 :
    mBipartiteRamseyNumber₂ 5 (completeBipartiteGraph (Fin 3) (Fin 3))
      (completeBipartiteGraph (Fin 3) (Fin 3)) = 41 :=
  (mBipartiteRamseyNumber₂_eq_coe_pair (by decide : 5 ≤ 6) (by decide : 1 ≤ 41)
    upper_five_k33_k33 lower_six_forty_k33_k33).1

/-- Exact value $BR_6(K_{3,3}, K_{3,3}) = 41$. -/
theorem mBipartiteRamseyNumber₂_six_k33_k33 :
    mBipartiteRamseyNumber₂ 6 (completeBipartiteGraph (Fin 3) (Fin 3))
      (completeBipartiteGraph (Fin 3) (Fin 3)) = 41 :=
  (mBipartiteRamseyNumber₂_eq_coe_pair (by decide : 5 ≤ 6) (by decide : 1 ≤ 41)
    upper_five_k33_k33 lower_six_forty_k33_k33).2

private lemma upper_seven_k33_k33 :
    (completeBipartiteGraph (Fin 7) (Fin 29)).IsEdgeRamsey₂
      (completeBipartiteGraph (Fin 3) (Fin 3))
      (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  refine isEdgeRamsey₂_completeBipartiteGraph_of_not_free fun G hG h33 h33' ↦ ?_
  have hc1 : ∑ y : Fin 29, (rightNeighborFinset G y).card.choose 3 ≤ 70 :=
    (sum_choose_card_rightNeighborFinset_le hG h33).trans (by decide)
  have hc2 : ∑ y : Fin 29, (7 - (rightNeighborFinset G y).card).choose 3 ≤ 70 :=
    (sum_choose_sub_card_rightNeighborFinset_le h33').trans (by decide)
  have hpt : ∀ d : ℕ, d ≤ 7 → 5 ≤ d.choose 3 + (7 - d).choose 3 := fun d hd ↦ by
    interval_cases d <;> decide
  have hsum : 145 ≤ ∑ y : Fin 29, ((rightNeighborFinset G y).card.choose 3 +
      (7 - (rightNeighborFinset G y).card).choose 3) :=
    (by simp : 145 = ∑ _y : Fin 29, 5).trans_le
      (Finset.sum_le_sum fun y _ ↦ hpt _ ((Finset.card_le_univ _).trans (by simp)))
  rw [Finset.sum_add_distrib] at hsum; omega

private lemma fin2_dot_sub :
    ∀ u a b : Fin 2 × Fin 2 × Fin 2,
      u.1 * (a.1 - b.1) + u.2.1 * (a.2.1 - b.2.1) + u.2.2 * (a.2.2 - b.2.2) =
        (u.1 * a.1 + u.2.1 * a.2.1 + u.2.2 * a.2.2) -
          (u.1 * b.1 + u.2.1 * b.2.1 + u.2.2 * b.2.2) := by
  decide

private lemma fin2_cross_unique :
    ∀ w₁ w₂ u : Fin 2 × Fin 2 × Fin 2,
      w₁ ≠ (0, 0, 0) → w₂ ≠ (0, 0, 0) → w₁ ≠ w₂ → u ≠ (0, 0, 0) →
      u.1 * w₁.1 + u.2.1 * w₁.2.1 + u.2.2 * w₁.2.2 = 0 →
      u.1 * w₂.1 + u.2.1 * w₂.2.1 + u.2.2 * w₂.2.2 = 0 →
      u = (w₁.2.1 * w₂.2.2 - w₁.2.2 * w₂.2.1,
           w₁.2.2 * w₂.1 - w₁.1 * w₂.2.2,
           w₁.1 * w₂.2.1 - w₁.2.1 * w₂.1) := by
  decide

private lemma fin2_triple_sub_ne_zero {a b : Fin 2 × Fin 2 × Fin 2} (hne : a ≠ b) :
    (b.1 - a.1, b.2.1 - a.2.1, b.2.2 - a.2.2) ≠ (0, 0, 0) := fun h ↦ hne.symm
  (Prod.ext (sub_eq_zero.mp (congrArg Prod.fst h))
    (Prod.ext (sub_eq_zero.mp (congrArg (fun p ↦ p.2.1) h))
      (sub_eq_zero.mp (congrArg (fun p ↦ p.2.2) h))))

private lemma lower_eight_twentyeight_k33_k33 :
    ¬ (completeBipartiteGraph (Fin 8) (Fin 28)).IsEdgeRamsey₂
      (completeBipartiteGraph (Fin 3) (Fin 3))
      (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  let U := {u : Fin 2 × Fin 2 × Fin 2 // u ≠ (0, 0, 0)}
  have hUcard : Fintype.card U = 7 := by decide
  have hVcard : Fintype.card (Fin 2 × Fin 2 × Fin 2) = 8 := by decide
  let e : Fin 8 ≃ Fin 2 × Fin 2 × Fin 2 := (Fintype.equivFinOfCardEq hVcard).symm
  let Y := U × Fin 2 × Fin 2
  have hY : Fintype.card Y = 28 := by simp [Y, hUcard]
  let dot : (Fin 2 × Fin 2 × Fin 2) → (Fin 2 × Fin 2 × Fin 2) → Fin 2 :=
    fun u v ↦ u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2
  let B : Y → Finset (Fin 8) := fun y ↦ Finset.univ.filter fun x : Fin 8 ↦ dot y.1.1 (e x) = y.2.1
  have huniq : ∀ A : Finset (Fin 8), A.card = 3 → ∀ y₁ y₂ : Y,
      A ⊆ B y₁ → A ⊆ B y₂ → y₁.1 = y₂.1 ∧ y₁.2.1 = y₂.2.1 := by
    intro A hA y₁ y₂ h1 h2
    have hA' : (A.image e).card = 3 := by
      rw [Finset.card_image_of_injective _ e.injective, hA]
    obtain ⟨v₁, v₂, v₃, hv₁₂, hv₁₃, hv₂₃, hAeq⟩ := Finset.card_eq_three.mp hA'
    have hmem : ∀ v ∈ ({v₁, v₂, v₃} : Finset (Fin 2 × Fin 2 × Fin 2)),
        dot y₁.1.1 v = y₁.2.1 ∧ dot y₂.1.1 v = y₂.2.1 := fun v hv ↦ by
      obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp (hAeq ▸ hv)
      exact ⟨(Finset.mem_filter.mp (h1 hxA)).2, (Finset.mem_filter.mp (h2 hxA)).2⟩
    obtain ⟨h1v1, h2v1⟩ := hmem v₁ (by simp)
    obtain ⟨h1v2, h2v2⟩ := hmem v₂ (by simp)
    obtain ⟨h1v3, h2v3⟩ := hmem v₃ (by simp)
    dsimp [dot] at h1v1 h1v2 h1v3 h2v1 h2v2 h2v3
    let w₁ : Fin 2 × Fin 2 × Fin 2 := (v₂.1 - v₁.1, v₂.2.1 - v₁.2.1, v₂.2.2 - v₁.2.2)
    let w₂ : Fin 2 × Fin 2 × Fin 2 := (v₃.1 - v₁.1, v₃.2.1 - v₁.2.1, v₃.2.2 - v₁.2.2)
    have hw₁₂ : w₁ ≠ w₂ := fun h ↦ hv₂₃
      (Prod.ext (sub_left_injective (congrArg Prod.fst h))
        (Prod.ext (sub_left_injective (congrArg (fun p ↦ p.2.1) h))
          (sub_left_injective (congrArg (fun p ↦ p.2.2) h))))
    have hu₁ := fin2_cross_unique w₁ w₂ y₁.1.1
      (fin2_triple_sub_ne_zero hv₁₂) (fin2_triple_sub_ne_zero hv₁₃) hw₁₂ y₁.1.2
      (by dsimp [w₁]; rw [fin2_dot_sub, h1v2, h1v1, sub_self])
      (by dsimp [w₂]; rw [fin2_dot_sub, h1v3, h1v1, sub_self])
    have hu₂ := fin2_cross_unique w₁ w₂ y₂.1.1
      (fin2_triple_sub_ne_zero hv₁₂) (fin2_triple_sub_ne_zero hv₁₃) hw₁₂ y₂.1.2
      (by dsimp [w₁]; rw [fin2_dot_sub, h2v2, h2v1, sub_self])
      (by dsimp [w₂]; rw [fin2_dot_sub, h2v3, h2v1, sub_self])
    have hu_eq : y₁.1 = y₂.1 := Subtype.ext (hu₁.trans hu₂.symm)
    exact ⟨hu_eq, by rw [← h1v1, ← h2v1, hu_eq]⟩
  refine not_isEdgeRamsey₂_of_graphOfRightSets hY B ?_ ?_
  · intro A hA
    let F := Finset.univ.filter fun y : Y ↦ A ⊆ B y; change F.card < 3
    rcases F.eq_empty_or_nonempty with hemp | ⟨y₀, hy₀⟩
    · rw [hemp, Finset.card_empty]; decide
    · have hsub : F ⊆ Finset.univ.image fun i : Fin 2 ↦ (y₀.1, y₀.2.1, i) := fun y hy ↦ by
        obtain ⟨h1, h2⟩ := huniq A hA y y₀ (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hy₀).2
        exact Finset.mem_image.mpr
          ⟨y.2.2, Finset.mem_univ y.2.2, Prod.ext h1.symm (Prod.ext h2.symm rfl)⟩
      have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
      rw [Finset.card_univ, Fintype.card_fin] at hle; omega
  · intro A hA
    let F := Finset.univ.filter fun y : Y ↦ Disjoint (B y) A; change F.card < 3
    have hdisj_sub : ∀ y : Y, Disjoint (B y) A → A ⊆ B (y.1, y.2.1 + 1, y.2.2) := by
      intro y hdis x hxA
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
      have hne : dot y.1.1 (e x) ≠ y.2.1 := fun h ↦
        Finset.disjoint_right.mp hdis hxA (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
      have h01 : ∀ a b : Fin 2, a ≠ b → a = b + 1 := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> simp_all
      exact h01 _ _ hne
    rcases F.eq_empty_or_nonempty with hemp | ⟨y₀, hy₀⟩
    · rw [hemp, Finset.card_empty]; decide
    · have hsub : F ⊆ Finset.univ.image fun i : Fin 2 ↦ (y₀.1, y₀.2.1, i) := fun y hy ↦ by
        obtain ⟨h1, h2⟩ := huniq A hA (y.1, y.2.1 + 1, y.2.2) (y₀.1, y₀.2.1 + 1, y₀.2.2)
          (hdisj_sub y (Finset.mem_filter.mp hy).2)
          (hdisj_sub y₀ (Finset.mem_filter.mp hy₀).2)
        exact Finset.mem_image.mpr
          ⟨y.2.2, Finset.mem_univ y.2.2, Prod.ext h1.symm (Prod.ext (add_right_cancel h2).symm rfl)⟩
      have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
      rw [Finset.card_univ, Fintype.card_fin] at hle; omega

/-- Exact value $BR_7(K_{3,3}, K_{3,3}) = 29$. -/
theorem mBipartiteRamseyNumber₂_seven_k33_k33 :
    mBipartiteRamseyNumber₂ 7 (completeBipartiteGraph (Fin 3) (Fin 3))
      (completeBipartiteGraph (Fin 3) (Fin 3)) = 29 :=
  (mBipartiteRamseyNumber₂_eq_coe_pair (by decide : 7 ≤ 8) (by decide : 1 ≤ 29)
    upper_seven_k33_k33 lower_eight_twentyeight_k33_k33).1

/-- Exact value $BR_8(K_{3,3}, K_{3,3}) = 29$. -/
theorem mBipartiteRamseyNumber₂_eight_k33_k33 :
    mBipartiteRamseyNumber₂ 8 (completeBipartiteGraph (Fin 3) (Fin 3))
      (completeBipartiteGraph (Fin 3) (Fin 3)) = 29 :=
  (mBipartiteRamseyNumber₂_eq_coe_pair (by decide : 7 ≤ 8) (by decide : 1 ≤ 29)
    upper_seven_k33_k33 lower_eight_twentyeight_k33_k33).2

/-- Combined piecewise evaluation of $BR_m(K_{3,3}, K_{3,3})$ for all $m \le 8$. -/
theorem mBipartiteRamseyNumber₂_k33_k33 {m : ℕ} (hm : m ≤ 8) :
    mBipartiteRamseyNumber₂ m (completeBipartiteGraph (Fin 3) (Fin 3))
      (completeBipartiteGraph (Fin 3) (Fin 3)) =
      if m ≤ 4 then ⊤ else if m ≤ 6 then 41 else 29 := by
  interval_cases m <;>
    simp [mBipartiteRamseyNumber₂_k33_k33_eq_top_of_le_four, mBipartiteRamseyNumber₂_five_k33_k33,
      mBipartiteRamseyNumber₂_six_k33_k33, mBipartiteRamseyNumber₂_seven_k33_k33,
      mBipartiteRamseyNumber₂_eight_k33_k33]

end Theorem12

/-! ### 4. $BR_m(K_{2,2}, K_{5,5})$ for $m \le 8$ -/

section Theorem13

/-- Non-existence of $BR_m(K_{2,2}, K_{5,5})$ for $m \le 5$. -/
theorem mBipartiteRamseyNumber₂_k22_k55_eq_top_of_le_five {m : ℕ} (hm : m ≤ 5) :
    mBipartiteRamseyNumber₂ m (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 5) (Fin 5)) = ⊤ :=
  mBipartiteRamseyNumber₂_completeBipartiteGraph_eq_top_of_le (by decide) (by decide) hm

/-- Exact value $BR_6(K_{2,2}, K_{5,5}) = 40$. -/
theorem mBipartiteRamseyNumber₂_six_k22_k55 :
    mBipartiteRamseyNumber₂ 6 (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 5) (Fin 5)) = 40 := by
  change mBipartiteRamseyNumber₂ 6 _ _ = ((40 : ℕ) : ℕ∞)
  rw [mBipartiteRamseyNumber₂_eq_coe_iff_of_one_le (by decide : 1 ≤ 40)]
  refine ⟨?_, not_isEdgeRamsey₂_k22_powersetTwo_add_prod (m := 6) (r := 4) (by decide) (by decide)⟩
  refine isEdgeRamsey₂_completeBipartiteGraph_of_not_free fun G hG h22 h55 ↦ ?_
  have hc2 : ∑ y : Fin 40, (rightNeighborFinset G y).card.choose 2 ≤ 15 :=
    (sum_choose_card_rightNeighborFinset_le hG h22).trans (by decide)
  have hc5 : ∑ y : Fin 40, (6 - (rightNeighborFinset G y).card).choose 5 ≤ 24 :=
    (sum_choose_sub_card_rightNeighborFinset_le h55).trans (by decide)
  have hpt : ∀ d : ℕ, d ≤ 6 → 1 ≤ d.choose 2 + (6 - d).choose 5 := fun d hd ↦ by
    interval_cases d <;> decide
  have hsum : 40 ≤ ∑ y : Fin 40, ((rightNeighborFinset G y).card.choose 2 +
      (6 - (rightNeighborFinset G y).card).choose 5) :=
    (by simp : 40 = ∑ _y : Fin 40, 1).trans_le
      (Finset.sum_le_sum fun y _ ↦ hpt _ ((Finset.card_le_univ _).trans (by simp)))
  rw [Finset.sum_add_distrib] at hsum; omega

private lemma sum_fin7_le_eight_of_pair_le_three {p : Fin 7 → ℕ}
    (h : ∀ a b : Fin 7, a ≠ b → p a + p b ≤ 3) : ∑ x : Fin 7, p x ≤ 8 := by
  by_cases hex : ∃ z : Fin 7, 2 ≤ p z
  · obtain ⟨z, hz⟩ := hex
    have hother : ∀ w ∈ Finset.univ.erase z, p w ≤ 3 - p z := fun w hw ↦ by
      have := h z w (Finset.mem_erase.mp hw).1.symm; omega
    have hsplit := Finset.add_sum_erase Finset.univ p (Finset.mem_univ z)
    have hsum_er : ∑ w ∈ Finset.univ.erase z, p w ≤ 6 * (3 - p z) :=
      (Finset.sum_le_sum hother).trans (by simp [mul_comm])
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp
      (by simp : 0 < (Finset.univ.erase z : Finset (Fin 7)).card)
    have hle3 : p z ≤ 3 := by have := h z w₀ (Finset.mem_erase.mp hw₀).1.symm; omega
    omega
  · push Not at hex
    have hle7 : ∑ x : Fin 7, p x ≤ 7 :=
      (Finset.sum_le_sum fun x _ ↦ show p x ≤ 1 from by have := hex x; omega).trans (by simp)
    omega

private lemma sum_fin7_le_nine_of_missing_one {p : Fin 7 → ℕ} {u₀ v₀ : Fin 7} (huv : u₀ ≠ v₀)
    (huv4 : p u₀ + p v₀ ≤ 4)
    (h : ∀ a b : Fin 7, a ≠ b → ({a, b} : Finset (Fin 7)) ≠ {u₀, v₀} → p a + p b ≤ 3) :
    ∑ x : Fin 7, p x ≤ 9 := by
  by_cases h3 : p u₀ + p v₀ ≤ 3
  · refine (sum_fin7_le_eight_of_pair_le_three fun a b hab ↦ ?_).trans (by decide)
    by_cases hpair : ({a, b} : Finset (Fin 7)) = {u₀, v₀}
    · have ha : a ∈ ({u₀, v₀} : Finset (Fin 7)) := hpair ▸ by simp
      have hb : b ∈ ({u₀, v₀} : Finset (Fin 7)) := hpair ▸ by simp
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact (hab rfl).elim
      · rw [Finset.mem_singleton.mp hb']; exact h3
      · rw [Finset.mem_singleton.mp ha', add_comm]; exact h3
      · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb'] at hab; exact (hab rfl).elim
    · exact h a b hab hpair
  · let R := (Finset.univ.erase u₀).erase v₀
    have hRcard : R.card = 5 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have h1 := Finset.add_sum_erase Finset.univ p (Finset.mem_univ u₀)
    have h2 := Finset.add_sum_erase (Finset.univ.erase u₀) p
      (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v₀⟩)
    have hRbound : ∀ z ∈ R, p z + p u₀ ≤ 3 ∧ p z + p v₀ ≤ 3 := fun z hz ↦ by
      have hzv : z ≠ v₀ := (Finset.mem_erase.mp hz).1
      have hzu : z ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
      have hneq_u : ({z, u₀} : Finset (Fin 7)) ≠ {u₀, v₀} := fun heq ↦ by
        have : z ∈ ({u₀, v₀} : Finset (Fin 7)) := heq ▸ by simp
        simp [hzu, hzv] at this
      have hneq_v : ({z, v₀} : Finset (Fin 7)) ≠ {u₀, v₀} := fun heq ↦ by
        have : z ∈ ({u₀, v₀} : Finset (Fin 7)) := heq ▸ by simp
        simp [hzu, hzv] at this
      exact ⟨h z u₀ hzu hneq_u, h z v₀ hzv hneq_v⟩
    change p u₀ + (∑ x ∈ Finset.univ.erase u₀, p x) = ∑ x : Fin 7, p x at h1
    change p v₀ + (∑ x ∈ R, p x) = ∑ x ∈ Finset.univ.erase u₀, p x at h2
    by_cases h22 : p u₀ = 2 ∧ p v₀ = 2
    · have hsumR : ∑ z ∈ R, p z ≤ 5 :=
        (Finset.sum_le_sum fun z hz ↦ show p z ≤ 1 from
          by have := (hRbound z hz).1; omega).trans (by simp [hRcard])
      omega
    · have hge3 : 3 ≤ p u₀ ∨ 3 ≤ p v₀ := by omega
      have hsumR : ∑ z ∈ R, p z = 0 := Finset.sum_eq_zero fun z hz ↦ by
        obtain ⟨hzu, hzv⟩ := hRbound z hz; rcases hge3 with h | h <;> omega
      omega

private lemma sum_fin7_le_ten_of_triple {p : Fin 7 → ℕ} {T₀ : Finset (Fin 7)} (hT₀ : T₀.card = 3)
    (hp_all4 : ∀ a b : Fin 7, a ≠ b → p a + p b ≤ 4)
    (hp_not_sub : ∀ a b : Fin 7, a ≠ b → ¬ ({a, b} ⊆ T₀) → p a + p b ≤ 3) :
    ∑ x : Fin 7, p x ≤ 10 := by
  let R := Finset.univ \ T₀
  have hRcard : R.card = 4 := by dsimp [R]; rw [card_sdiff_univ_fin, hT₀]
  by_cases hex : ∃ z ∈ R, 2 ≤ p z
  · obtain ⟨z, hzR, hz2⟩ := hex
    have hz_not_T : z ∉ T₀ := (Finset.mem_sdiff.mp hzR).2
    have hother : ∀ w : Fin 7, w ≠ z → p w + p z ≤ 3 := fun w hwz ↦
      hp_not_sub w z hwz fun hsub ↦ hz_not_T (hsub (by simp))
    have hsplit := Finset.add_sum_erase Finset.univ p (Finset.mem_univ z)
    have hsum_er : ∑ w ∈ Finset.univ.erase z, p w ≤ 6 * (3 - p z) :=
      (Finset.sum_le_sum fun w hw ↦ show p w ≤ 3 - p z from
        by have := hother w (Finset.mem_erase.mp hw).1; omega).trans (by simp [mul_comm])
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp
      (by simp : 0 < (Finset.univ.erase z : Finset (Fin 7)).card)
    have hz3 : p z ≤ 3 := by have := hother w₀ (Finset.mem_erase.mp hw₀).1; omega
    omega
  · push Not at hex
    have hRsum : ∑ z ∈ R, p z ≤ 4 :=
      (Finset.sum_le_sum fun z hz ↦ show p z ≤ 1 from by have := hex z hz; omega).trans
        (by simp [hRcard])
    obtain ⟨t₁, t₂, t₃, ht₁₂, ht₁₃, ht₂₃, hTeq⟩ := Finset.card_eq_three.mp hT₀
    have hTsum : ∑ t ∈ T₀, p t ≤ 6 := by
      rw [hTeq, Finset.sum_insert (by simp [ht₁₂, ht₁₃]), Finset.sum_pair ht₂₃]
      have h12 := hp_all4 t₁ t₂ ht₁₂; have h23 := hp_all4 t₂ t₃ ht₂₃
      have h31 := hp_all4 t₃ t₁ ht₁₃.symm; omega
    have hsplit : ∑ x : Fin 7, p x = ∑ t ∈ T₀, p t + ∑ z ∈ R, p z := by
      rw [← Finset.sum_sdiff (Finset.subset_univ T₀), add_comm]
    omega

private lemma degree_weight_k22_k55 {k : ℕ} (hk : k ≤ 7) :
    6 ≤ 5 * k.choose 2 + (7 - k).choose 5 := by
  interval_cases k <;> decide

private lemma degree_weight_bad_k22_k55 {k : ℕ} (hk : k ≤ 7) (hbad : k = 0 ∨ 4 ≤ k) :
    21 ≤ 5 * k.choose 2 + (7 - k).choose 5 := by
  interval_cases k <;> rcases hbad with h | h <;> first | contradiction | omega | decide

private lemma degree_one_two_three_of_sums (d : Fin 30 → ℕ) (hd_le : ∀ y, d y ≤ 7)
    (hc2 : ∑ y : Fin 30, (d y).choose 2 ≤ 21) (hc5 : ∑ y : Fin 30, (7 - d y).choose 5 ≤ 84) :
    (∀ y : Fin 30, (d y = 1 ∨ d y = 2) ∨ d y = 3) ∧
      (Finset.univ.filter fun y : Fin 30 ↦ d y = 3).card ≤ 1 := by
  let f : Fin 30 → ℕ := fun y ↦ 5 * (d y).choose 2 + (7 - d y).choose 5
  have hsum189 : ∑ y : Fin 30, f y ≤ 189 := by
    simp only [f, Finset.sum_add_distrib, ← Finset.mul_sum]; omega
  have hf_ge6 : ∀ y : Fin 30, 6 ≤ f y := fun y ↦ degree_weight_k22_k55 (hd_le y)
  have hdeg : ∀ y : Fin 30, (d y = 1 ∨ d y = 2) ∨ d y = 3 := fun y₀ ↦ by
    by_contra! hne
    have hbig := degree_weight_bad_k22_k55 (hd_le y₀) (by omega)
    have h174 := sum_erase_one_le f hf_ge6 hsum189 y₀
    dsimp [f] at h174; simp only [Fintype.card_fin] at h174; omega
  refine ⟨hdeg, ?_⟩
  by_contra! hgt
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hgt
  obtain ⟨y₁, y₂, hy₁₂, hSeq⟩ := Finset.card_eq_two.mp hScard
  have hy₁ : d y₁ = 3 := (Finset.mem_filter.mp (hSsub (by rw [hSeq]; simp))).2
  have hy₂ : d y₂ = 3 := (Finset.mem_filter.mp (hSsub (by rw [hSeq]; simp))).2
  have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ y₁)
  have h2 := Finset.add_sum_erase (Finset.univ.erase y₁) f
    (Finset.mem_erase.mpr ⟨hy₁₂.symm, Finset.mem_univ y₂⟩)
  have hcard : ((Finset.univ.erase y₁).erase y₂ : Finset (Fin 30)).card = 28 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy₁₂.symm, Finset.mem_univ y₂⟩),
      Finset.card_erase_of_mem (Finset.mem_univ y₁), Finset.card_univ, Fintype.card_fin]
  have hrest : 168 ≤ ∑ y ∈ (Finset.univ.erase y₁).erase y₂, f y :=
    (by simp [hcard] : 168 = ∑ _y ∈ (Finset.univ.erase y₁).erase y₂, 6).trans_le
      (Finset.sum_le_sum fun y _ ↦ hf_ge6 y)
  have hf3 : ∀ y, d y = 3 → f y = 15 := fun y hy ↦ by dsimp [f]; rw [hy]; decide
  have h15_1 := hf3 y₁ hy₁; have h15_2 := hf3 y₂ hy₂; omega

private lemma card_powersetTwo_filter_subset_sum {B : Fin 30 → Finset (Fin 7)}
    (hS_bound : ∀ S ∈ (Finset.univ.powersetCard 2 : Finset (Finset (Fin 7))),
      (Finset.univ.filter fun y : Fin 30 ↦ B y ⊆ S).card ≤ 4) :
    6 * (Finset.univ.filter fun y : Fin 30 ↦ (B y).card = 1).card +
      (Finset.univ.filter fun y : Fin 30 ↦ (B y).card = 2).card ≤ 84 := by
  let Y₁ := Finset.univ.filter fun y : Fin 30 ↦ (B y).card = 1
  let Y₂ := Finset.univ.filter fun y : Fin 30 ↦ (B y).card = 2
  let P2 := (Finset.univ.powersetCard 2 : Finset (Finset (Fin 7)))
  have h84 : ∑ S ∈ P2, (Finset.univ.filter fun y : Fin 30 ↦ B y ⊆ S).card ≤ 84 := by
    calc
      ∑ S ∈ P2, (Finset.univ.filter fun y : Fin 30 ↦ B y ⊆ S).card
        ≤ ∑ _S ∈ P2, 4 := Finset.sum_le_sum fun S hS ↦ hS_bound S hS
      _ = 84 := by
        rw [Finset.sum_const, smul_eq_mul]; dsimp [P2]; rw [card_powersetCard_two_fin]; decide
  have hY₁₂ : ∑ S ∈ P2, ((Y₁ ∪ Y₂).filter fun y : Fin 30 ↦ B y ⊆ S).card ≤ 84 :=
    (Finset.sum_le_sum fun S _ ↦ Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans h84
  have hswap : ∑ S ∈ P2, ((Y₁ ∪ Y₂).filter fun y : Fin 30 ↦ B y ⊆ S).card =
      ∑ y ∈ Y₁ ∪ Y₂, (P2.filter fun S ↦ B y ⊆ S).card := by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  rw [hswap, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)] at hY₁₂
  have hY₁sum : ∑ y ∈ Y₁, (P2.filter fun S ↦ B y ⊆ S).card = 6 * Y₁.card := by
    have heach : ∀ y ∈ Y₁, (P2.filter fun S ↦ B y ⊆ S).card = 6 := fun y hy ↦ by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hy).2
      have hfilt : P2.filter (fun S ↦ B y ⊆ S) =
          (Finset.univ.erase x).image fun z : Fin 7 ↦ {x, z} := by
        ext S; simp only [P2, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image,
          Finset.mem_erase, Finset.mem_univ, and_true, hx, Finset.singleton_subset_iff]
        refine ⟨fun ⟨⟨_, hScard⟩, hxS⟩ ↦ ?_, fun ⟨z, hzx, hSeq⟩ ↦ ?_⟩
        · obtain ⟨z, w, hzw, rfl⟩ := Finset.card_eq_two.mp hScard
          rcases Finset.mem_insert.mp hxS with rfl | hw
          · exact ⟨w, hzw.symm, rfl⟩
          · have hxw : x = w := Finset.mem_singleton.mp hw
            exact ⟨z, hxw ▸ hzw, by rw [hxw, Finset.pair_comm]⟩
        · subst hSeq; exact ⟨⟨Finset.subset_univ _, Finset.card_pair hzx.symm⟩, by simp⟩
      rw [hfilt, Finset.card_image_of_injOn]
      · simp
      · intro z₁ hz₁ z₂ _ hEq
        have h2 : z₁ ∈ (fun z ↦ ({x, z} : Finset (Fin 7))) z₂ :=
          hEq ▸ (by simp : z₁ ∈ (fun z ↦ ({x, z} : Finset (Fin 7))) z₁)
        rcases Finset.mem_insert.mp h2 with rfl | h2'
        · exact ((Finset.mem_erase.mp hz₁).1 rfl).elim
        · exact Finset.mem_singleton.mp h2'
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
  have hY₂sum : ∑ y ∈ Y₂, (P2.filter fun S ↦ B y ⊆ S).card = Y₂.card := by
    have heach : ∀ y ∈ Y₂, (P2.filter fun S ↦ B y ⊆ S).card = 1 := fun y hy ↦ by
      have h2 : (B y).card = 2 := (Finset.mem_filter.mp hy).2
      have hfilt : P2.filter (fun S ↦ B y ⊆ S) = {B y} := by
        ext S; simp only [P2, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_singleton]
        exact ⟨fun ⟨_, hsub⟩ ↦ (Finset.eq_of_subset_of_card_le hsub (by omega)).symm,
          fun h ↦ ⟨⟨Finset.subset_univ _, h ▸ h2⟩, h ▸ Finset.Subset.rfl⟩⟩
      rw [hfilt, Finset.card_singleton]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hY₁sum, hY₂sum] at hY₁₂; exact hY₁₂

private lemma upper_seven_k22_k55 :
    (completeBipartiteGraph (Fin 7) (Fin 30)).IsEdgeRamsey₂
      (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 5) (Fin 5)) := by
  classical
  refine isEdgeRamsey₂_completeBipartiteGraph_of_not_free fun G hG h22 h55 ↦ ?_
  let B : Fin 30 → Finset (Fin 7) := rightNeighborFinset G
  obtain ⟨hdeg123, hY₃_le1⟩ := degree_one_two_three_of_sums (fun y ↦ (B y).card)
    (fun y ↦ (Finset.card_le_univ _).trans (by simp))
    ((sum_choose_card_rightNeighborFinset_le hG h22).trans (by decide))
    ((sum_choose_sub_card_rightNeighborFinset_le h55).trans (by decide))
  let Y₁ := Finset.univ.filter fun y : Fin 30 ↦ (B y).card = 1
  let Y₂ := Finset.univ.filter fun y : Fin 30 ↦ (B y).card = 2
  let Y₃ := Finset.univ.filter fun y : Fin 30 ↦ (B y).card = 3
  change Y₃.card ≤ 1 at hY₃_le1
  have hpart : Y₁.card + Y₂.card + Y₃.card = 30 := by
    have hd12 : Disjoint Y₁ Y₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hd123 : Disjoint (Y₁ ∪ Y₂) Y₃ := Finset.disjoint_left.mpr fun y h12 h3 ↦ by
      have h3c := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have := (Finset.mem_filter.mp h1).2; omega
      · have := (Finset.mem_filter.mp h2).2; omega
    have hun : Y₁ ∪ Y₂ ∪ Y₃ = Finset.univ := by
      ext y; simp only [Y₁, Y₂, Y₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact hdeg123 y
    rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123, hun,
      Finset.card_univ, Fintype.card_fin]
  have hinterR := (not_k22_isContained_iff_forall_card_inter_right_le_one hG).mp h22
  have hB_inj : Set.InjOn B ↑Y₂ := fun y₁ hy₁ y₂ hy₂ hEq ↦ by
    by_contra hne
    have h1 := hinterR y₁ y₂ hne
    have h2 : (rightNeighborFinset G y₁ ∩ rightNeighborFinset G y₂).card = 2 := by
      change (B y₁ ∩ B y₂).card = 2; rw [hEq, Finset.inter_self]
      exact (Finset.mem_filter.mp hy₂).2
    omega
  let p : Fin 7 → ℕ := fun x ↦ (Y₁.filter fun y ↦ B y = {x}).card
  have hp_sum : ∑ x : Fin 7, p x = Y₁.card := by
    let f : Fin 30 → Fin 7 := fun y ↦
      if h : (B y).card = 1 then (Finset.card_eq_one.mp h).choose else 0
    have hf_eq : ∀ y ∈ Y₁, B y = {f y} := fun y hy ↦ by
      have h1 : (B y).card = 1 := (Finset.mem_filter.mp hy).2
      simp only [f, h1, ↓reduceDIte]; exact (Finset.card_eq_one.mp h1).choose_spec
    have hfib : ∀ x : Fin 7, p x = (Y₁.filter fun y ↦ f y = x).card := fun x ↦ by
      refine congrArg Finset.card (Finset.ext fun y ↦ ?_)
      simp only [Finset.mem_filter, and_congr_right_iff]; intro hy; rw [hf_eq y hy]
      exact ⟨fun h ↦ Finset.singleton_injective h, fun h ↦ by rw [h]⟩
    simp_rw [hfib]; exact (Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)).symm
  have hS_bound : ∀ S ∈ (Finset.univ.powersetCard 2 : Finset (Finset (Fin 7))),
      (Finset.univ.filter fun y : Fin 30 ↦ B y ⊆ S).card ≤ 4 := fun S hS ↦ by
    let A := Finset.univ \ S
    have hAcard : A.card = 5 := by
      dsimp [A]; rw [card_sdiff_univ_fin, (Finset.mem_powersetCard.mp hS).2]
    by_contra! hgt
    have hdisj_eq : (Finset.univ.filter fun y : Fin 30 ↦ Disjoint (B y) A) =
        Finset.univ.filter fun y : Fin 30 ↦ B y ⊆ S := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, A]
      rw [Finset.disjoint_left, Finset.subset_iff]
      exact ⟨fun h x hx ↦ by_contra fun hxS ↦ h hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩),
        fun h x hx hxA ↦ (Finset.mem_sdiff.mp hxA).2 (h hx)⟩
    rw [← hdisj_eq] at hgt
    exact h55
      (completeBipartiteGraph_same_isContained_bipartiteCompl_iff_exists_disjoint_card_ge.mpr
        ⟨A, hAcard, hgt⟩)
  have hpair_bound : ∀ a b : Fin 7, a ≠ b →
      p a + p b + (if ({a, b} : Finset (Fin 7)) ∈ Y₂.image B then 1 else 0) ≤ 4 := by
    intro a b hab; let S : Finset (Fin 7) := {a, b}
    have h4 := hS_bound S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hab⟩)
    let F₁a := Y₁.filter fun y ↦ B y = {a}; let F₁b := Y₁.filter fun y ↦ B y = {b}
    let F₂ := Y₂.filter fun y ↦ B y = S
    have hdab : Disjoint F₁a F₁b := Finset.disjoint_filter.mpr fun y _ h1 h2 ↦
      hab (Finset.singleton_injective (h1.symm.trans h2))
    have hd12 : Disjoint (F₁a ∪ F₁b) F₂ := Finset.disjoint_left.mpr fun y h1 h2 ↦ by
      have hy2 : (B y).card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      rcases Finset.mem_union.mp h1 with h | h <;>
        · have := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2; omega
    have hsub : F₁a ∪ F₁b ∪ F₂ ⊆ Finset.univ.filter fun y : Fin 30 ↦ B y ⊆ S := fun y hy ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩
      rcases Finset.mem_union.mp hy with h1 | h2
      · rcases Finset.mem_union.mp h1 with ha | hb
        · rw [(Finset.mem_filter.mp ha).2]; simp [S]
        · rw [(Finset.mem_filter.mp hb).2]; simp [S]
      · rw [(Finset.mem_filter.mp h2).2]
    have hF₂ : F₂.card = (if S ∈ Y₂.image B then 1 else 0) := by
      split_ifs with hmem
      · obtain ⟨y₀, hy₀, hBy₀⟩ := Finset.mem_image.mp hmem
        have hF₂eq : F₂ = {y₀} := by
          ext y; simp only [F₂, Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨hy, hBy⟩ ↦ hB_inj hy hy₀ (hBy.trans hBy₀.symm), fun h ↦ h ▸ ⟨hy₀, hBy₀⟩⟩
        rw [hF₂eq, Finset.card_singleton]
      · dsimp [F₂]; rw [Finset.filter_eq_empty_iff.mpr fun y hy hBy ↦
          hmem (Finset.mem_image.mpr ⟨y, hy, hBy⟩), Finset.card_empty]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd12, Finset.card_union_of_disjoint hdab, hF₂] at hle
    exact hle.trans h4
  have hsum_deg : 6 * Y₁.card + Y₂.card ≤ 84 := card_powersetTwo_filter_subset_sum hS_bound
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hY₃_le1 with hY₃_0 | hY₃_1
  · have hsum30 : Y₁.card + Y₂.card = 30 := by omega
    have hsubP2 : Y₂.image B ⊆ (Finset.univ.powersetCard 2 : Finset (Finset (Fin 7))) := fun S hS ↦
      let ⟨_, hy, h⟩ := Finset.mem_image.mp hS
      h ▸ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hy).2⟩
    have hY₂_le21 : Y₂.card ≤ 21 := by
      rw [← Finset.card_image_of_injOn hB_inj]
      exact (Finset.card_le_card hsubP2).trans (by rw [card_powersetCard_two_fin]; decide)
    by_cases hY₂_21 : Y₂.card = 21
    · have himg_eq : Y₂.image B = (Finset.univ.powersetCard 2 : Finset (Finset (Fin 7))) :=
        Finset.eq_of_subset_of_card_le hsubP2
          (by rw [Finset.card_image_of_injOn hB_inj, hY₂_21, card_powersetCard_two_fin]; decide)
      have hle8 : ∑ x : Fin 7, p x ≤ 8 := sum_fin7_le_eight_of_pair_le_three fun a b hab ↦ by
        have hmem : ({a, b} : Finset (Fin 7)) ∈ Y₂.image B :=
          himg_eq ▸ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hab⟩
        have hb := hpair_bound a b hab; simp only [hmem, ↓reduceIte] at hb; omega
      omega
    · have hY₂_20 : Y₂.card = 20 := by omega
      have hdiff1 :
          ((Finset.univ.powersetCard 2 : Finset (Finset (Fin 7))) \ Y₂.image B).card = 1 := by
        have h := Finset.card_sdiff_add_card_eq_card hsubP2
        rw [card_powersetCard_two_fin, Finset.card_image_of_injOn hB_inj, hY₂_20] at h
        change _ + 20 = 21 at h; omega
      obtain ⟨S₀, hS₀⟩ := Finset.card_eq_one.mp hdiff1
      have hS₀_mem : S₀ ∈ (Finset.univ.powersetCard 2 : Finset (Finset (Fin 7))) \ Y₂.image B := by
        rw [hS₀]; exact Finset.mem_singleton_self _
      obtain ⟨u₀, v₀, huv₀, hS₀eq⟩ := Finset.card_eq_two.mp
        (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hS₀_mem).1).2
      have hle9 : ∑ x : Fin 7, p x ≤ 9 := sum_fin7_le_nine_of_missing_one huv₀
        (by have := hpair_bound u₀ v₀ huv₀; omega) fun a b hab hneq ↦ by
          have hmemP : ({a, b} : Finset (Fin 7)) ∈ Finset.univ.powersetCard 2 :=
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hab⟩
          have hmemY₂ : ({a, b} : Finset (Fin 7)) ∈ Y₂.image B := by
            by_contra hnot
            have hmemd : ({a, b} : Finset (Fin 7)) ∈
                (Finset.univ.powersetCard 2 : Finset (Finset (Fin 7))) \ Y₂.image B :=
              Finset.mem_sdiff.mpr ⟨hmemP, hnot⟩
            rw [hS₀, Finset.mem_singleton, hS₀eq] at hmemd; exact hneq hmemd
          have hb := hpair_bound a b hab; simp only [hmemY₂, ↓reduceIte] at hb; omega
      omega
  · obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.mp hY₃_1
    have hy₀_mem : y₀ ∈ Y₃ := by rw [hy₀]; exact Finset.mem_singleton_self _
    let T₀ := B y₀; have hT₀card : T₀.card = 3 := (Finset.mem_filter.mp hy₀_mem).2
    have hY₂_sub : Y₂.image B ⊆ Finset.univ.powersetCard 2 \ T₀.powersetCard 2 := by
      intro S hS; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hS
      rw [Finset.mem_sdiff, Finset.mem_powersetCard, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, (Finset.mem_filter.mp hy).2⟩, fun ⟨hST₀, hScard⟩ ↦ ?_⟩
      have hne : y ≠ y₀ := fun h ↦ by
        have := (Finset.mem_filter.mp hy).2; have := (Finset.mem_filter.mp hy₀_mem).2
        subst h; omega
      have hinter := hinterR y y₀ hne; change (B y ∩ T₀).card ≤ 1 at hinter
      rw [Finset.inter_eq_left.mpr hST₀, hScard] at hinter; omega
    have hY₂_le18 : Y₂.card ≤ 18 := by
      rw [← Finset.card_image_of_injOn hB_inj]
      have hle := Finset.card_le_card hY₂_sub
      rw [card_sdiff_powersetCard_two (Finset.subset_univ T₀), hT₀card] at hle
      exact hle.trans (by decide)
    have hY₂_18 : Y₂.card = 18 := by omega
    have himg_eq : Y₂.image B = Finset.univ.powersetCard 2 \ T₀.powersetCard 2 :=
      Finset.eq_of_subset_of_card_le hY₂_sub (by
        rw [Finset.card_image_of_injOn hB_inj, hY₂_18,
          card_sdiff_powersetCard_two (Finset.subset_univ T₀), hT₀card]; decide)
    have hle10 : ∑ x : Fin 7, p x ≤ 10 := sum_fin7_le_ten_of_triple (p := p) hT₀card
      (fun a b hab ↦ by have := hpair_bound a b hab; omega) fun a b hab hnsub ↦ by
        have hmem : ({a, b} : Finset (Fin 7)) ∈ Y₂.image B := by
          rw [himg_eq, Finset.mem_sdiff, Finset.mem_powersetCard, Finset.mem_powersetCard]
          exact ⟨⟨Finset.subset_univ _, Finset.card_pair hab⟩, fun ⟨h, _⟩ ↦ hnsub h⟩
        have hb := hpair_bound a b hab; simp only [hmem, ↓reduceIte] at hb; omega
    omega

private lemma lower_eight_twentynine_k22_k55 :
    ¬ (completeBipartiteGraph (Fin 8) (Fin 29)).IsEdgeRamsey₂
      (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 5) (Fin 5)) := by
  let P2 := (Finset.univ.powersetCard 2 : Finset (Finset (Fin 8)))
  let Y := ↥P2 ⊕ Unit
  have hY : Fintype.card Y = 29 := by
    simp only [Y, P2, Fintype.card_sum, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, Fintype.card_unit]; decide
  let B : Y → Finset (Fin 8) := Sum.elim (fun S ↦ S.1) (fun _ ↦ {0})
  refine not_isEdgeRamsey₂_k22_of_graphOfRightSets hY B ?_ ?_
  · rintro (S₁ | _) (S₂ | _) hne
    · exact card_inter_le_one_of_card_two_ne (Finset.mem_powersetCard.mp S₁.2).2
        (Finset.mem_powersetCard.mp S₂.2).2 (fun h ↦ hne (congrArg Sum.inl (Subtype.ext h)))
    · exact (Finset.card_le_card Finset.inter_subset_right).trans (by dsimp [B]; simp)
    · exact (Finset.card_le_card Finset.inter_subset_left).trans (by dsimp [B]; simp)
    · exact (hne rfl).elim
  · intro A hA
    let T := Finset.univ \ A
    have hTcard : T.card = 3 := by dsimp [T]; rw [card_sdiff_univ_fin, hA]
    let S := Finset.univ.filter fun y : Y ↦ Disjoint (B y) A; change S.card < 5
    let S₁ := S.filter fun y : Y ↦ ∃ x, y = Sum.inl x
    have hS₁ : S₁.card ≤ 3 := by
      let img := (T.powersetCard 2).attach.image fun P : ↥(T.powersetCard 2) ↦
        (Sum.inl ⟨P.1, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp P.2).2⟩⟩ : Y)
      have hsub : S₁ ⊆ img := fun y hy ↦ by
        obtain ⟨hyS, x, rfl⟩ := Finset.mem_filter.mp hy
        have hxT : x.1 ⊆ T := fun z hz ↦ Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ z, Finset.disjoint_left.mp (Finset.mem_filter.mp hyS).2 hz⟩
        exact Finset.mem_image.mpr ⟨⟨x.1, Finset.mem_powersetCard.mpr
          ⟨hxT, (Finset.mem_powersetCard.mp x.2).2⟩⟩, Finset.mem_attach _ _,
          congrArg Sum.inl (Subtype.ext rfl)⟩
      have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
      rw [Finset.card_attach, Finset.card_powersetCard, hTcard] at hle; exact hle.trans (by decide)
    have hsub : S ⊆ S₁ ∪ {Sum.inr ()} := by
      rintro (x | ⟨⟩) hy
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hy, x, rfl⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self _))
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_singleton] at hle; omega

/-- Exact value $BR_7(K_{2,2}, K_{5,5}) = 30$. -/
theorem mBipartiteRamseyNumber₂_seven_k22_k55 :
    mBipartiteRamseyNumber₂ 7 (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 5) (Fin 5)) = 30 :=
  (mBipartiteRamseyNumber₂_eq_coe_pair (by decide : 7 ≤ 8) (by decide : 1 ≤ 30)
    upper_seven_k22_k55 lower_eight_twentynine_k22_k55).1

/-- Exact value $BR_8(K_{2,2}, K_{5,5}) = 30$. -/
theorem mBipartiteRamseyNumber₂_eight_k22_k55 :
    mBipartiteRamseyNumber₂ 8 (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 5) (Fin 5)) = 30 :=
  (mBipartiteRamseyNumber₂_eq_coe_pair (by decide : 7 ≤ 8) (by decide : 1 ≤ 30)
    upper_seven_k22_k55 lower_eight_twentynine_k22_k55).2

/-- Combined piecewise evaluation of $BR_m(K_{2,2}, K_{5,5})$ for all $m \le 8$. -/
theorem mBipartiteRamseyNumber₂_k22_k55 {m : ℕ} (hm : m ≤ 8) :
    mBipartiteRamseyNumber₂ m (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 5) (Fin 5)) =
      if m ≤ 5 then ⊤ else if m = 6 then 40 else 30 := by
  interval_cases m <;>
    simp [mBipartiteRamseyNumber₂_k22_k55_eq_top_of_le_five, mBipartiteRamseyNumber₂_six_k22_k55,
      mBipartiteRamseyNumber₂_seven_k22_k55, mBipartiteRamseyNumber₂_eight_k22_k55]

end Theorem13

end Papers.arxiv_2202_13167
